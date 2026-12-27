import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R2
-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8259ec092c35fed91c64e17534becb7416e26e5c/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean (via LTS Wiki)
-- Credit: @sturdy4days for the original single-frequency argument through twelve and its Lean machinery.

/- Integer coordinates of an icosahedral shell and central site, after
rounding and a translation. The 78 integer lower bounds add up to 44,326,752
in units of one millionth of the score. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1408-L1428
-- Credit: @drdedge for the integer-coordinate comparison in strip_bound.
-- The trial configuration below rounds the best scaling of a regular icosahedron with a central site.
namespace LJTrials
open OMA.S_lennard_jones_cluster_minimal_pair_distance
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Integer squared lengths for competitors on the grid of spacing 1/10000. -/
def gridSq (a b : ℕ) := (a-b)^2 + (b-a)^2

def gridD {n : ℕ} (X Y Z : Fin n → ℕ) (i j : Fin n) :=
  gridSq (X i) (X j) + gridSq (Y i) (Y j) + gridSq (Z i) (Z j)

/-- Round each contribution to the score down to a millionth. -/
def credit (d : ℕ) := 4 * 10^6 * 10^24 * (d^3 - 10^24) / d^6

theorem gridSq_real (a b : ℕ) : (gridSq a b : ℝ) = ((a:ℝ)-b)^2 := by
  rcases le_total a b with h | h
  · rw [gridSq, Nat.sub_eq_zero_of_le h, zero_pow (by decide : 2 ≠ 0), zero_add,
      Nat.cast_pow, Nat.cast_sub h]
    ring
  · rw [gridSq, Nat.sub_eq_zero_of_le h, zero_pow (by decide : 2 ≠ 0), add_zero,
      Nat.cast_pow, Nat.cast_sub h]

theorem credit_le {d : ℕ} {r : ℝ} (hd : 10^8 ≤ d) (hr : r^2 = d / 10^8) :
    (credit d : ℝ) ≤ 10^6 * (-4 * pairEnergy r) := by
  have h3 : 10^24 ≤ d^3 := Nat.pow_le_pow_left hd 3
  have hw : credit d * d^6 ≤ 4 * 10^6 * 10^24 * (d^3 - 10^24) :=
    Nat.div_mul_le_self _ _
  have h := Nat.cast_le (α := ℝ) |>.mpr hw
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3] at h
  push_cast at h
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [pairEnergy, show r^12 = (r^2)^6 by rw [← pow_mul],
    show r^6 = (r^2)^3 by rw [← pow_mul], hr]
  field_simp
  linarith only [h]

/-- Verify injectivity and the score simultaneously using integer arithmetic. -/
def certificate {n : ℕ} (T : ℕ) (X Y Z : Fin n → ℕ) : Prop :=
  (∀ i j, i < j → 10^8 ≤ gridD X Y Z i j) ∧
    T * 10000 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, credit (gridD X Y Z i j)

theorem trial {n T : ℕ} (X Y Z : Fin n → ℕ) (h : certificate T X Y Z)
    (x : Fin n → E) (hx : IsOptimal x) : (T:ℝ) / 100 ≤ -4 * energy x := by
  let y := fun i : Fin n => (WithLp.toLp 2 ![(X i:ℝ)/10000,(Y i:ℝ)/10000,
    (Z i:ℝ)/10000] : E)
  have hd (i j : Fin n) : dist (y i) (y j)^2 = (gridD X Y Z i j : ℝ) / 10^8 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, y, Real.dist_eq, sq_abs,
      gridD, gridSq_real]
    ring
  have hne (i j : Fin n) (hij : i < j) : y i ≠ y j := by
    have hp : 0 < (gridD X Y Z i j : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 10^8) (h.1 i j hij)
    have hd' : 0 < dist (y i) (y j)^2 := (hd i j).symm ▸ div_pos hp (by norm_num)
    exact fun e => by simp [e] at hd'
  have hy : Function.Injective y := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun hij => hne j i hij e.symm)
      (le_of_not_gt fun hij => hne i j hij e)
  have hl : (T:ℝ) * 10000 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, (credit (gridD X Y Z i j) : ℝ) := by
    exact_mod_cast h.2
  have hu : (∑ i, ∑ j ∈ Finset.Ioi i, (credit (gridD X Y Z i j) : ℝ)) ≤
      10^6 * (-4 * energy y) := by
    simp only [energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    exact credit_le (h.1 i j (Finset.mem_Ioi.mp hj)) (hd i j)
  linarith only [hl, hu, hx.2 y hy]

set_option maxHeartbeats 2000000 in
theorem trial13 (x : Fin 13 → E) (hx : IsOptimal x) : (4432:ℝ)/100 ≤ -4 * energy x := by
  exact trial (T := 4432)
    ![9203,9203,9203,9203,9203,0,18406,0,18406,3515,3515,14891,14891]
    ![9203,3515,3515,14891,14891,9203,9203,9203,9203,0,18406,0,18406]
    ![9203,0,18406,0,18406,3515,3515,14891,14891,9203,9203,9203,9203]
    (by unfold certificate; decide +kernel) x hx

end LJTrials

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R2.H1 := by
  exact LJTrials.trial13
