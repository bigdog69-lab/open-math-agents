import Mathlib

/-!
# Two frequencies for a thirteen-particle Lennard-Jones cluster
@bigdog69-lab with OpenAI Codex. 27 December 2026.

LJFixed.thirteen: distinct stationary points with E ≤ −11.08 have strict separation.
LJFixed.optimal_thirteen: every global minimizer satisfies the energy hypothesis
and has strict separation. We make no assumption of icosahedral optimality.

Source for energy, IsOptimal and the prior Lean proof used throughout:
https://github.com/lefttosolve2/open-math-agents/tree/8259ec092c35fed91c64e17534becb7416e26e5c
See NOTICE for attribution. No external data are read by this proof.
-/

/-!
# Minimal pair distance in optimal Lennard-Jones clusters

Source: M. K.-H. Kiessling and D. J. Wales, A note on the minimal pairwise distance in optimal
Lennard-Jones N-body clusters, Section 2.3, inequality (12), https://arxiv.org/abs/2511.15008

The energy is equations (1) and (2) of the paper. A cluster is a tuple of N distinct points of R^3
and is optimal when no other tuple of N distinct points has smaller energy. The conjecture says that
every pair distance in an optimal cluster is at least 1.
-/

namespace OMA.S_lennard_jones_cluster_minimal_pair_distance

/-- Lennard-Jones pair energy `r⁻¹² - r⁻⁶`, equation (1). -/
noncomputable def pairEnergy (r : ℝ) : ℝ := (r ^ 12)⁻¹ - (r ^ 6)⁻¹

/-- Total energy of a cluster, equation (2): the sum over unordered pairs `i < j`. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairEnergy (dist (x i) (x j))

/-- A global minimiser of the energy among configurations of distinct points. -/
def IsOptimal {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧
    ∀ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y → energy x ≤ energy y

end OMA.S_lennard_jones_cluster_minimal_pair_distance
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


namespace LJForce
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open scoped RealInnerProductSpace
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/proofs/lennard-jones-cluster-minimal-pair-distance.R2.H1.lean (via LTS Wiki)
-- Credit: @bigdog69-lab
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L79-L165
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371363
-- uses note #3163129
open Filter Topology
/-- Derivative of one interaction under arbitrary velocities at both endpoints.
Computing with the squared distance avoids differentiating the square root. -/
theorem pair_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b u v : E) (hab : a ≠ b) :
    HasDerivAt (fun t : ℝ => pairEnergy (dist (a + t • u) (b + t • v)))
      (6 * ((dist a b ^ 6 - 2) * ⟪a - b, u - v⟫ / dist a b ^ 14)) 0 := by
  have hr : 0 < dist a b := dist_pos.mpr hab
  have hdiff : HasDerivAt (fun t : ℝ => a - b + t • (u - v)) (u - v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u - v)).const_add (a - b)
  let s := fun t : ℝ => dist (a + t • u) (b + t • v) ^ 2
  have hs : HasDerivAt s (2 * ⟪a - b, u - v⟫) 0 := by
    simpa only [s, dist_eq_norm, add_sub_add_comm, ← smul_sub, zero_smul, add_zero] using hdiff.norm_sq
  have hz : s 0 = dist a b ^ 2 := by simp only [s, zero_smul, add_zero]
  have hp : 0 < s 0 := hz.symm ▸ pow_pos hr 2
  have h6 := (hs.fun_pow 6).fun_inv (pow_pos hp _).ne'
  have h3 := (hs.fun_pow 3).fun_inv (pow_pos hp _).ne'
  have h := h6.sub h3
  have hfunc : (fun t : ℝ => pairEnergy (dist (a + t • u) (b + t • v))) =
      fun t => (s t ^ 6)⁻¹ - (s t ^ 3)⁻¹ := by
    funext t
    simp only [s, pairEnergy, ← pow_mul]
  rw [hfunc]
  convert h using 1 <;> try rfl
  rw [hz]
  norm_num
  field_simp
  ring

/-- For finitely many distinct sites, assigning any velocities keeps
the sites distinct on some open time interval about zero. -/
theorem injective_near_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x u : Fin N → E)
    (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun i => x i + t • u i) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≠ j → x i + t • u i ≠ x j + t • u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hc : ContinuousAt (fun t : ℝ => (x i + t • u i) - (x j + t • u j)) 0 := by
      fun_prop
    have h0 : (x i + (0 : ℝ) • u i) - (x j + (0 : ℝ) • u j) ≠ 0 := by
      simpa only [zero_smul, add_zero, sub_ne_zero] using hx.ne hij
    filter_upwards [hc.eventually_ne h0] with t ht _
    exact sub_ne_zero.mp ht
  filter_upwards [he] with t ht
  intro i j h
  exact Classical.byContradiction fun hne => ht i j hne h

/-- The first variation vanishes for every velocity field. -/
theorem directional_force {N : ℕ} (x u : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
      (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0 := by
  let f := fun t : ℝ => energy (fun i => x i + t • u i)
  have hl : IsLocalMin f 0 := by
    filter_upwards [injective_near_zero x u hx.1] with t ht
    simpa only [f, zero_smul, add_zero] using hx.2 _ ht
  have hd : HasDerivAt f
      (6 * ∑ i, ∑ j ∈ Finset.Ioi i,
        (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) 0 := by
    simp only [f, energy, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
    exact pair_deriv _ _ _ _ (hx.1.ne (Finset.mem_Ioi.mp hj).ne)
  exact (mul_eq_zero.mp (hl.hasDerivAt_eq_zero hd)).resolve_left (by norm_num)

end LJForce
-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8259ec092c35fed91c64e17534becb7416e26e5c/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean (via LTS Wiki)
-- Credit: @sturdy4days for the original single-frequency argument through twelve and its Lean machinery.

/-!
# Separation for stationary thirteen-particle clusters at score at least 44.32

The two end sites move apart along their axis. Use a clipped axial field
and transverse dilation at the other sites. Two positive kernels arise
from averages of plane waves over the unit sphere, at frequencies 3 and
39/10. Each has its own three displaced copies per site and symmetric set
of axial centres. Separate groups of charges at the two frequencies yield
a single force inequality. Scale interpolation also handles shorter bonds.

The one-site and two-site bounds use rational coefficients. Large arguments
are handled analytically. The compact charts are certified by 3,172 closed
rectangles with corner and curvature estimates. The hexadecimal trees
select subdivisions. The kernel recomputes the inequalities at their leaves.
-/

namespace LJForce
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Normalized force coefficient at squared separation r. -/
noncomputable def C (q r : ℝ) : ℝ := (q * r ^ 3 - 2) / ((2 - q) * r ^ 7)

noncomputable def work (q : ℝ) (x y u v : E) : ℝ :=
  C q (dist x y ^ 2) * ⟪x-y, u-v⟫


/-- Collision-free equilibrium. All subsequent identities need only
vanishing first variation, with no use of comparison to other configurations. -/
def Stationary {N : ℕ} (x : Fin N → E) : Prop :=
  Function.Injective x ∧ (∀ u : Fin N → EuclideanSpace ℝ (Fin 3),
      (∑ i, ∑ j ∈ Finset.Ioi i,
        (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0)

theorem pair_sum {N : ℕ} (f : Fin N → Fin N → ℝ) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) = ∑ i, ∑ j, f i j := by
  have hi : ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    exact fun i => Finset.ext fun j => by simp
  have hs : (∑ i, ∑ j, if i < j then f j i else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, hi, Finset.sum_filter]
  rw [hs]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst j
    simp [hd]
  · simp [h, h.not_gt]

theorem work_swap (q : ℝ) (x y u v : E) : work q x y u v = work q y x v u := by
  unfold work
  rw [dist_comm x y, ← neg_sub y x, ← neg_sub v u, inner_neg_neg]

theorem work_self (q : ℝ) (x u : E) : work q x x u u = 0 := by
  simp [work]

theorem work_anchor (q : ℝ) (hq : q ≤ 1) (e : E) (he : ‖e‖ = 1) :
    work q 0 e 0 e = -1 := by
  have ht : 0 < 2 - q := by linarith
  unfold work C
  rw [dist_zero_left, zero_sub, inner_neg_neg, real_inner_self_eq_norm_sq, he]
  simp only [one_pow, mul_one]
  field_simp
  ring

/-- Scale the stationarity identity so that a shortest pair contributes exactly
minus one for each orientation, for velocities zero and e. -/
theorem normalized_force {N : ℕ} (x : Fin N → E) (hx : Stationary x) (i : Fin N)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (u : Fin N → E) :
    let y := fun a => d⁻¹ • (x a - x i)
    (∑ a, ∑ b, work (d^6) (y a) (y b) (u a) (u b)) = 0 := by
  intro y
  have hh : 0 < 2 - d^6 := by linarith only [pow_le_one₀ hd.le hd1 (n := 6)]
  have hsub (a b : Fin N) : y a - y b = d⁻¹ • (x a - x b) := by
    simp only [y, ← smul_sub, sub_sub_sub_cancel_right]
  have hdxy (a b : Fin N) : dist (y a) (y b) = dist (x a) (x b) / d := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      ← dist_eq_norm, div_eq_inv_mul]
  have hzero := congrArg (fun t : ℝ => (2 * d^13 / (2-d^6)) * t) (hx.2 u)
  simp only [mul_zero, Finset.mul_sum] at hzero
  rw [← pair_sum (fun a b => work (d^6) (y a) (y b) (u a) (u b))
      (fun _ => work_self _ _ _)]
  apply Eq.trans _ hzero
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
  have hr : 0 < dist (x a) (x b) := dist_pos.mpr (hx.1.ne (Finset.mem_Ioi.mp hb).ne)
  rw [work_swap _ (y b) (y a), ← two_mul]
  unfold work C
  rw [hdxy, hsub, real_inner_smul_left, ← pow_mul, ← pow_mul]
  norm_num
  field_simp

theorem sum_off_anchors {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (F : Fin N → Fin N → ℝ) (hsymm : ∀ a b, F a b = F b a)
    (hd : ∀ a, F a a = 0) (hij' : F i j = -1)
    (hzero : (∑ a, ∑ b, F a b) = 0) :
    let s := (Finset.univ.erase i).erase j
    (∑ a ∈ s, ∑ b ∈ s, F a b) + 2 * (∑ a ∈ s, (F a i + F a j)) = 2 := by
  intro s
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have split (f : Fin N → ℝ) :
      (∑ a, f a) = (∑ a ∈ s, f a) + f j + f i := by
    unfold s
    rw [Finset.sum_erase_add _ f hj, Finset.sum_erase_add _ f (Finset.mem_univ i)]
  have hj' : F j i = -1 := (hsymm j i).trans hij'
  have hs (a) : (∑ b ∈ s, F a b) = ∑ b ∈ s, F b a :=
    Finset.sum_congr rfl fun b _ => hsymm a b
  rw [split] at hzero
  simp_rw [split] at hzero
  simp only [Finset.sum_add_distrib, hd, hij', hj', hs i, hs j] at hzero
  rw [Finset.sum_add_distrib]
  linarith only [hzero]

theorem external_balance {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (y : Fin N → E) (hi : y i = 0) (hj : ‖y j‖ = 1)
    (q : ℝ) (hq : q ≤ 1)
    (balance : ∀ u : Fin N → E, (∑ a, ∑ b, work q (y a) (y b) (u a) (u b)) = 0) :
    let s := (Finset.univ.erase i).erase j
    ∀ u : Fin N → E,
      (∑ a ∈ s, ∑ b ∈ s, work q (y a) (y b) (u a) (u b)) +
      2 * (∑ a ∈ s, (work q (y a) 0 (u a) 0 + work q (y a) (y j) (u a) (y j))) = 2 := by
  intro s u
  let v : Fin N → E := fun a => if a = i then 0 else if a = j then y j else u a
  have vi : v i = 0 := by simp [v]
  have vj : v j = y j := by simp [v, hij.symm]
  have vs (a) (ha : a ∈ s) : v a = u a := by
    simp only [v, if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1,
      if_neg (Finset.mem_erase.mp ha).1]
  have hbond : work q (y i) (y j) (v i) (v j) = -1 := by
    rw [hi, vi, vj, work_anchor q hq _ hj]
  have h := sum_off_anchors i j hij (fun a b => work q (y a) (y b) (v a) (v b))
    (fun a b => work_swap _ _ _ _ _) (fun a => work_self _ _ _) hbond (balance v)
  apply Eq.trans _ h
  refine congrArg₂ (· + ·) ?_ (congrArg (fun t : ℝ => 2 * t) ?_)
  · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [vs a ha, vs b hb]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [vs a ha, hi, vi, vj]

end LJForce

namespace LJEnergy
open LJForce
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open scoped RealInnerProductSpace

/-- Four times the negative pair energy at squared distance t. It vanishes
on the distinguished unit bond as well as on the diagonal. -/
noncomputable def score (t : ℝ) : ℝ := 4 * (1/t^3 - 1/t^6)

theorem score_zero : score 0 = 0 := by norm_num [score]
theorem score_one : score 1 = 0 := by norm_num [score]

/-- The additional score condition uses the physical lower bound L before
the normalization of the shortest pair. The diagonal in the last sum is zero. -/
def Exclusion (N : ℕ) (L : ℝ) : Prop :=
  ∀ (s : Finset (Fin N)) (y : Fin N → E) (e : E) (q : ℝ),
    s.card = N - 2 → ‖e‖ = 1 → 0 < q → q ≤ 1 →
    (∀ a ∈ s, 1 ≤ ‖y a‖ ^ 2) →
    (∀ a ∈ s, 1 ≤ dist (y a) e ^ 2) →
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ dist (y a) (y b) ^ 2) →
    q * (2-q) * L ≤ (∑ a ∈ s, (score (‖y a‖ ^ 2) + score (dist (y a) e ^ 2))) +
      1/2 * (∑ a ∈ s, ∑ b ∈ s, score (dist (y a) (y b) ^ 2)) →
    (∀ u : Fin N → E,
      (∑ a ∈ s, ∑ b ∈ s, work q (y a) (y b) (u a) (u b)) +
      2 * (∑ a ∈ s, (work q (y a) 0 (u a) 0 + work q (y a) e (u a) e)) = 2) →
    False

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean
-- Credit: @drdedge
-- Source: https://github.com/bigdog69-lab/open-math-agents/blob/8ede9e1b6b8698614200f8037f4e22609429ccd8/research/chemistry/lennard-jones/Eight.md
-- Source: https://github.com/DelicateNorman/pc-90225-contact/blob/092b156f2ac7e49d48ef57785c4a7576e072077b/submission/proof.md
-- uses note #3163129

theorem optimal_virial {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : Stationary x) :
    2 * (∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 12)⁻¹) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 6)⁻¹ := by
  refine (sub_eq_zero.mp ?_).symm
  rw [← hx.2 x]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hr : 0 < dist (x i) (x j) := dist_pos.mpr (hx.1.ne (Finset.mem_Ioi.mp hj).ne)
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
  field_simp

/-- The dilation equation and the score identity use unordered pairs. -/
theorem normalized_virial {N : ℕ} (x y : Fin N → E) (hx : Stationary x) (d : ℝ)
    (hdist : ∀ a b, dist (y a) (y b) = dist (x a) (x b) / d) :
    (∑ a, ∑ b ∈ Finset.Ioi a, 1/(dist (y a) (y b) ^ 2)^6) =
      d^6/2 * (∑ a, ∑ b ∈ Finset.Ioi a, 1/(dist (y a) (y b) ^ 2)^3) ∧
    (∑ a, ∑ b ∈ Finset.Ioi a, score (dist (y a) (y b) ^ 2)) =
      d^6 * (2-d^6) * (-4 * energy x) := by
  let U := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (x a) (x b) ^ 12)⁻¹
  let V := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (x a) (x b) ^ 6)⁻¹
  have hv : 2*U = V := optimal_virial x hx
  have he : energy x = U - V := by simp only [energy, pairEnergy, Finset.sum_sub_distrib, U, V]
  have ha : (∑ a, ∑ b ∈ Finset.Ioi a, 1/(dist (y a) (y b) ^ 2)^6) = d^12 * U := by
    unfold U
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdist, ← pow_mul, div_pow, one_div, inv_div, div_eq_mul_inv]
  have hb : (∑ a, ∑ b ∈ Finset.Ioi a, 1/(dist (y a) (y b) ^ 2)^3) = d^6 * V := by
    unfold V
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdist, ← pow_mul, div_pow, one_div, inv_div, div_eq_mul_inv]
  simp only [score, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [ha, hb, he, ← hv]
  constructor <;> ring

theorem split_score {N : ℕ} (i j : Fin N) (hij : i ≠ j) (F : Fin N → Fin N → ℝ)
    (hsymm : ∀ a b, F a b = F b a) (hd : ∀ a, F a a = 0) (hij' : F i j = 0) :
    let s := (Finset.univ.erase i).erase j
    (∑ a ∈ s, (F a i + F a j)) + 1/2 * (∑ a ∈ s, ∑ b ∈ s, F a b) =
      ∑ a, ∑ b ∈ Finset.Ioi a, F a b := by
  intro s
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have split (f : Fin N → ℝ) :
      (∑ a, f a) = (∑ a ∈ s, f a) + f j + f i := by
    unfold s
    rw [Finset.sum_erase_add _ f hj, Finset.sum_erase_add _ f (Finset.mem_univ i)]
  have hj' : F j i = 0 := (hsymm j i).trans hij'
  have hs (a) : (∑ b ∈ s, F a b) = ∑ b ∈ s, F b a :=
    Finset.sum_congr rfl fun b _ => hsymm a b
  have hsum : (∑ a, ∑ b, F a b) = 2 * (∑ a, ∑ b ∈ Finset.Ioi a, F a b) := by
    rw [← pair_sum F hd]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm b a, two_mul]
  rw [split] at hsum
  conv_lhs at hsum => simp only [split]
  simp only [Finset.sum_add_distrib, hd, hij', hj', hs i, hs j] at hsum
  rw [Finset.sum_add_distrib]
  linarith only [hsum]

theorem external_score {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (x y : Fin N → E) (hx : Stationary x) (hi : y i = 0) (hj : ‖y j‖ = 1)
    (d : ℝ) (hdist : ∀ a b, dist (y a) (y b) = dist (x a) (x b) / d) :
    let s := (Finset.univ.erase i).erase j
    (∑ a ∈ s, (score (‖y a‖ ^ 2) + score (dist (y a) (y j) ^ 2))) +
    1/2 * (∑ a ∈ s, ∑ b ∈ s, score (dist (y a) (y b) ^ 2)) =
      d^6 * (2-d^6) * (-4 * energy x) := by
  intro s
  have h := split_score i j hij (fun a b => score (dist (y a) (y b) ^ 2))
    (fun a b => by rw [dist_comm]) (fun a => by simp [score_zero])
    (by rw [hi, dist_zero_left, hj, one_pow, score_one])
  apply Eq.trans _ (normalized_virial x y hx d hdist).2
  simpa only [hi, dist_zero_right] using h

theorem shortest {N : ℕ} {L : ℝ} (h : Exclusion N L) (x : Fin N → E)
    (hx : Stationary x) (hL : L ≤ -4 * energy x) (i j : Fin N) (hij : i ≠ j)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    1 < dist (x i) (x j) := by
  by_contra! h1
  let d := dist (x i) (x j)
  let y := fun a => d⁻¹ • (x a - x i)
  let s := (Finset.univ.erase i).erase j
  have hd : 0 < d := dist_pos.mpr (hx.1.ne hij)
  have hi : y i = 0 := by simp [y]
  have hdist (a b) : dist (y a) (y b) = dist (x a) (x b) / d := by
    simp only [y, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
  have hj : ‖y j‖ = 1 := by
    have hdist' := hdist i j
    rw [hi, dist_zero_left] at hdist'
    exact hdist'.trans (div_self hd.ne')
  have sep (a b) (hab : a ≠ b) : 1 ≤ dist (y a) (y b) ^ 2 := by
    rw [hdist]
    exact one_le_pow₀ ((one_le_div hd).mpr (hmin a b hab))
  have hs : s.card = N - 2 := by
    have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    unfold s
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hq : d^6 ≤ 1 := pow_le_one₀ hd.le h1
  refine h s y (y j) (d^6) hs hj (pow_pos hd 6) hq ?_ ?_ (fun a _ b _ => sep a b) ?_
    (external_balance i j hij y hi hj _ hq (normalized_force x hx i d hd h1))
  · intro a ha
    have hsep := sep a i (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    rwa [hi, dist_zero_right] at hsep
  · exact fun a ha => sep a j (Finset.mem_erase.mp ha).1
  · have hdq : 0 < 2 - d^6 := by linarith only [hq]
    exact (mul_le_mul_of_nonneg_left hL (mul_nonneg (pow_nonneg hd.le 6) hdq.le)).trans_eq
      (external_score i j hij x y hx hi hj d hdist).symm


end LJEnergy

/- Work and energy after rescaling to unit shortest separation -/

namespace LJEnergy
open LJForce

/-- Combine a score multiplier and a nonnegative quadratic form
with the two-site and one-site estimates. The constant and one-site terms of the form
are H and D, leaving P for interactions between external sites. -/
theorem energy_budget {ι : Type*} (s : Finset ι) (A S U D : ι → ℝ)
    (W T P : ι → ι → ℝ) (H β L m : ℝ)
    (hm : (s.card : ℝ) = m) (hm0 : 0 < m)
    (hdiag : ∀ i ∈ s, W i i = 0 ∧ T i i = 0)
    (hkernel : 0 ≤ (∑ i ∈ s, ∑ j ∈ s, P i j) + 2 * (∑ i ∈ s, D i) + H)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W i j + β * T i j + P i j ≤ U i + U j)
    (hsite : ∀ i ∈ s, A i + β * (S i - L/m) + ((s.card : ℝ)-1) * U i +
      D i + P i i / 2 + H/(2*m) < 1/m) :
    (∑ i ∈ s, A i) + 1/2 * (∑ i ∈ s, ∑ j ∈ s, W i j) +
      β * ((∑ i ∈ s, S i) + 1/2 * (∑ i ∈ s, ∑ j ∈ s, T i j) - L) < 1 := by
  classical
  have hs : s.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (hm0.trans_eq hm.symm : (0 : ℝ) < s.card)
  have hoff (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      W i j + β * T i j + P i j ≤ U i + U j + if i = j then P i i - 2 * U i else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, (hdiag i hi).1, (hdiag i hi).2]
      exact le_of_eq (by ring)
    · rw [if_neg h, add_zero]
      exact hpair i hi j hj h
  have hp := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hoff i hi)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq,
    ← Finset.mul_sum] at hp
  have hd : (∑ i ∈ s, if i ∈ s then P i i - 2 * U i else 0) =
      (∑ i ∈ s, P i i) - 2 * ∑ i ∈ s, U i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => if_pos hi
  rw [hd, hm] at hp
  have ha := Finset.sum_lt_sum_of_nonempty hs hsite
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm] at ha
  rw [show m * L / m = L by field_simp, show m * H / (2*m) = H/2 by field_simp,
    show m * 1 / m = 1 by field_simp] at ha
  linarith only [ha, hp, hkernel]

end LJEnergy

namespace LJInterp
open LJForce LJEnergy

/-- The external sites contribute once per bond. -/
noncomputable def total {N : ℕ} (s : Finset (Fin N)) (y u : Fin N → E) (e : E) (q : ℝ) : ℝ :=
  (∑ i ∈ s, (work q (y i) 0 (u i) 0 + work q (y i) e (u i) e)) +
    1/2 * (∑ i ∈ s, ∑ j ∈ s, work q (y i) (y j) (u i) (u j))

noncomputable def normalizedScore {N : ℕ} (s : Finset (Fin N)) (y : Fin N → E) (e : E) : ℝ :=
  (∑ i ∈ s, (score (‖y i‖ ^ 2) + score (dist (y i) e ^ 2))) +
    1/2 * (∑ i ∈ s, ∑ j ∈ s, score (dist (y i) (y j) ^ 2))

noncomputable def mix (q : ℝ) : ℝ := q/(2-q)

theorem C_mix {q : ℝ} (hq : q ≤ 1) (t : ℝ) :
    C q t = mix q * C 1 t + (1 - mix q) * C 0 t := by
  have hd : 0 < 2-q := by linarith only [hq]
  by_cases ht : t = 0
  · simp [C, ht]
  unfold C mix
  field_simp
  ring

theorem work_mix {q : ℝ} (hq : q ≤ 1) (x y u v : E) :
    work q x y u v = mix q * work 1 x y u v + (1 - mix q) * work 0 x y u v := by
  unfold work
  rw [C_mix hq]
  ring

theorem total_mix {N : ℕ} (s : Finset (Fin N)) (y u : Fin N → E) (e : E)
    {q : ℝ} (hq : q ≤ 1) :
    total s y u e q = mix q * total s y u e 1 + (1 - mix q) * total s y u e 0 := by
  simp only [total, work_mix hq, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The loss in the score lower bound is absorbed by the weight of the
purely repulsive case. After clearing denominators the slack is a square. -/
theorem mix_loss {q : ℝ} (hq : q ≤ 1) :
    mix q * (1-q)^2 ≤ (1 - mix q)/8 := by
  have hd : 0 < 2-q := by linarith only [hq]
  have hp : mix q * (2-q) = q := div_mul_cancel₀ _ hd.ne'
  apply le_of_mul_le_mul_right _ hd
  rw [mul_right_comm (mix q), hp, div_mul_eq_mul_div, sub_mul, hp]
  linear_combination mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (2*q-1))/4

theorem interpolate {N : ℕ} (s : Finset (Fin N)) (y u : Fin N → E) (e : E)
    {q L β : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hscore : q * (2-q) * L ≤ normalizedScore s y e)
    (hzero : total s y u e 0 ≤ 1 - β*L/8)
    (hone : total s y u e 1 + β * (normalizedScore s y e - L) < 1) :
    total s y u e q < 1 := by
  have hd : 0 < 2-q := by linarith only [hq']
  have hp : 0 < mix q := div_pos hq hd
  have hp' : mix q ≤ 1 := (div_le_one hd).mpr (by linarith only [hq'])
  have hs := mul_le_mul_of_nonneg_left hscore (mul_nonneg hp.le hβ)
  have ht := mul_lt_mul_of_pos_left hone hp
  have hz := mul_le_mul_of_nonneg_left hzero (sub_nonneg.mpr hp')
  have hl := mul_le_mul_of_nonneg_right (mix_loss hq') (mul_nonneg hβ hL)
  rw [total_mix s y u e hq']
  linarith only [hs, ht, hz, hl]

end LJInterp

/- Positive semidefiniteness of the radial sinc kernel in three dimensions -/

namespace LJSinc
open LJForce Filter MeasureTheory Measure Metric Real Set WithLp
open scoped RealInnerProductSpace Topology

/-- Integrate a plane wave over a ball by slicing perpendicular to its axis. -/
theorem ball_cos (u : E) {t : ℝ} (ht : 0 < t) :
    (∫ y in ball 0 t, cos ⟪u, y⟫) =
      ∫ x in (-t)..t, π * ((t ^ 2 - x ^ 2) * cos (‖u‖ * x)) := by
  let D := WithLp 2 (ℝ × ℂ)
  have hd : Module.finrank ℝ D = 3 := by
    unfold D
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, Module.finrank_prod,
      Complex.finrank_real_complex, Module.finrank_self]
  let g : D ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ D).reindex (finCongr hd)).repr
  let a : D := toLp 2 (‖u‖, (0 : ℂ))
  have ha : ‖g a‖ = ‖u‖ := by
    rw [g.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖(‖u‖ : ℝ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = _
    simp
  let f := g.trans (Submodule.reflection (ℝ ∙ (g a - u))ᗮ)
  have hfa : f a = u := Submodule.reflection_sub ha
  let F : (ℝ × ℂ) ≃ᵐ E := (MeasurableEquiv.toLp 2 _).trans f.toMeasurableEquiv
  have hF : MeasurePreserving F := by
    unfold F
    exact MeasurePreserving.trans (WithLp.volume_preserving_toLp ℝ ℂ) f.measurePreserving
  have hball (x : ℝ) (y : ℂ) :
      F (x, y) ∈ ball 0 t ↔ ‖y‖ ^ 2 < t ^ 2 - x ^ 2 := by
    change f (toLp 2 (x, y)) ∈ ball 0 t ↔ _
    rw [mem_ball, dist_zero_right, f.norm_map, ← sq_lt_sq₀ (norm_nonneg _) ht.le,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 < t ^ 2 ↔ _
    rw [Real.norm_eq_abs, sq_abs]
    constructor <;> intro h <;> linarith
  have hinner (x : ℝ) (y : ℂ) : ⟪u, F (x, y)⟫ = ‖u‖ * x := by
    change ⟪u, f (toLp 2 (x, y))⟫ = _
    calc
      _ = ⟪a, toLp 2 (x, y)⟫ := by rw [← f.inner_map_map, hfa]
      _ = _ := by
        change ⟪(‖u‖ : ℝ), x⟫ + ⟪(0 : ℂ), y⟫ = _
        rw [Real.inner_apply, inner_zero_left, add_zero]
  let φ := (ball (0 : E) t).indicator (fun y => cos ⟪u, y⟫)
  have hφ : Integrable φ := by
    have hc : Continuous (fun y : E => cos ⟪u, y⟫) := by fun_prop
    exact ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hf : Integrable (φ ∘ F) (volume.prod volume) :=
    hF.integrable_comp_of_integrable hφ
  let J (x : ℝ) := π * ((t ^ 2 - x ^ 2) * cos (‖u‖ * x))
  have hs (x : ℝ) : (∫ y : ℂ, (φ ∘ F) (x, y)) = (Ioo (-t) t).indicator J x := by
    let r := √(t ^ 2 - x ^ 2)
    have heq : (fun y : ℂ => (φ ∘ F) (x, y)) =
        (ball 0 r).indicator (fun _ : ℂ => cos (‖u‖ * x)) := by
      funext y
      simp only [Function.comp_apply, φ, Set.indicator, hball, hinner, mem_ball,
        dist_zero_right, r, Real.lt_sqrt (norm_nonneg _)]
    rw [heq, integral_indicator measurableSet_ball, setIntegral_const]
    by_cases hx : x ∈ Ioo (-t) t
    · have hx' : 0 < t ^ 2 - x ^ 2 := by
        have hy : |x| < t := abs_lt.mpr hx
        have hz := (sq_lt_sq₀ (abs_nonneg _) ht.le).mpr hy
        rw [sq_abs] at hz
        exact sub_pos.mpr hz
      rw [Set.indicator_of_mem hx, Measure.real, Complex.volume_ball, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        ENNReal.coe_toReal, NNReal.coe_real_pi, Real.sq_sqrt hx'.le, smul_eq_mul]
      unfold J
      ring
    · have hr : r = 0 := by
        apply Real.sqrt_eq_zero_of_nonpos
        have hx' : t ≤ |x| := le_of_not_gt (fun h => hx (abs_lt.mp h))
        have hz := (sq_le_sq₀ ht.le (abs_nonneg _)).mpr hx'
        rw [sq_abs] at hz
        exact sub_nonpos.mpr hz
      simp [hr, Set.indicator_of_notMem hx]
  calc
    _ = ∫ y, φ y := (integral_indicator measurableSet_ball).symm
    _ = ∫ v, (φ ∘ F) v := (hF.integral_comp' φ).symm
    _ = ∫ x, ∫ y : ℂ, (φ ∘ F) (x, y) := integral_prod _ hf
    _ = ∫ x, (Ioo (-t) t).indicator J x := integral_congr_ae (Eventually.of_forall hs)
    _ = ∫ x in Ioo (-t) t, J x := integral_indicator measurableSet_Ioo
    _ = _ := by rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- Moving both endpoints of a symmetric interval. -/
theorem symmetric_interval {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun a : ℝ => ∫ x in (-a)..a, g x) (g t + g (-t)) t := by
  have hd (u : ℝ) : HasDerivAt (fun a : ℝ => ∫ x in (0 : ℝ)..a, g x) (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hn : HasDerivAt (fun a : ℝ => -a) (-1) t := (hasDerivAt_id' t).neg
  have h := (hd t).sub ((hd (-t)).comp t hn)
  refine (h.congr_deriv (by ring : g t - g (-t) * (-1) = g t + g (-t))).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun a => ?_
  change (∫ x in (-a)..a, g x) = (∫ x in (0 : ℝ)..a, g x) - ∫ x in (0 : ℝ)..(-a), g x
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- Differentiating the ball integral gives the sphere kernel. -/
theorem ball_cos_deriv (u : E) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun t : ℝ => ∫ y in ball 0 t, cos ⟪u, y⟫)
      (4 * π * k ^ 2 * sinc (k * ‖u‖)) k := by
  let g (x : ℝ) := cos (‖u‖ * x)
  let f (x : ℝ) := x ^ 2 * g x
  have hg : Continuous g := by unfold g; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have hint : (∫ x in (-k)..k, g x) = 2 * k * sinc (k * ‖u‖) := by
    unfold g
    by_cases hu : ‖u‖ = 0
    · simp [hu]
      ring
    · rw [intervalIntegral.integral_comp_mul_left cos hu, integral_cos, mul_neg, sin_neg,
        smul_eq_mul, sinc_of_ne_zero (mul_ne_zero hk.ne' hu), mul_comm ‖u‖ k]
      field_simp
      ring
  have hd := ((((hasDerivAt_id' k).fun_pow 2).mul (symmetric_interval hg k)).sub
    (symmetric_interval hf k)).const_mul π
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [f]
    rw [hint]
    norm_num
    ring
  · filter_upwards [Ioi_mem_nhds hk] with t ht
    change (∫ y in ball 0 t, cos ⟪u, y⟫) =
      π * (t ^ 2 * (∫ x in (-t)..t, g x) - ∫ x in (-t)..t, f x)
    have htg : Continuous (fun x => t ^ 2 * g x) := continuous_const.mul hg
    rw [ball_cos u ht, intervalIntegral.integral_const_mul π,
      ← intervalIntegral.integral_const_mul (t ^ 2) g,
      ← intervalIntegral.integral_sub (htg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    simp only [f, g, sub_mul]

/-- Positivity of the three-dimensional sinc kernel follows by differentiating
the squared Fourier sum over nested frequency balls. -/
theorem sinc_psd_pos {ι : Type*} (s : Finset ι) (p : ι → E) (w : ι → ℝ)
    {k : ℝ} (hk : 0 < k) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * sinc (k * dist (p i) (p j)) := by
  let H (i j : ι) (y : E) := w i * w j * cos ⟪p i - p j, y⟫
  let V (y : E) := ∑ i ∈ s, ∑ j ∈ s, H i j y
  have hv (y : E) : 0 ≤ V y := by
    let a (i) := w i * cos ⟪p i, y⟫
    let b (i) := w i * sin ⟪p i, y⟫
    apply (add_nonneg (sq_nonneg (∑ i ∈ s, a i)) (sq_nonneg (∑ i ∈ s, b i))).trans_eq
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold a b H
    rw [inner_sub_left, cos_sub]
    ring
  let B (t : ℝ) := ∫ y in ball 0 t, V y
  have hint (t : ℝ) {g : E → ℝ} (hg : Continuous g) : IntegrableOn g (ball 0 t) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).mono_set
      ball_subset_closedBall
  have hmono : Monotone B := by
    intro a b hab
    exact setIntegral_mono_set (hint b (g := V) (by unfold V H; fun_prop))
      (Eventually.of_forall hv) (ball_subset_ball hab).eventuallyLE
  have heq : B = fun t => ∑ i ∈ s, ∑ j ∈ s,
      (w i * w j) * ∫ y in ball 0 t, cos ⟪p i - p j, y⟫ := by
    funext t
    unfold B V
    rw [integral_finsetSum s (fun i _ => hint t (g := fun y => ∑ j ∈ s, H i j y)
      (by unfold H; fun_prop))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum s (fun j _ => hint t (g := H i j) (by unfold H; fun_prop))]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hd : HasDerivAt B (∑ i ∈ s, ∑ j ∈ s,
      (w i * w j) * (4 * π * k ^ 2 * sinc (k * ‖p i - p j‖))) k := by
    rw [heq]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (ball_cos_deriv (p i - p j) hk).const_mul (w i * w j)
  have hp : 0 ≤ deriv B k := hmono.deriv_nonneg
  rw [hd.deriv] at hp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4 * π * k ^ 2)
  apply hp.trans_eq
  simp only [Finset.mul_sum, dist_eq_norm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sinc_psd {ι : Type*} (s : Finset ι) (p : ι → E) (w : ι → ℝ) (k : ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * sinc (k * dist (p i) (p j)) := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simpa only [neg_mul, sinc_neg] using sinc_psd_pos s p w (neg_pos.mpr h)
  · simpa only [zero_mul, sinc_zero, mul_one, sq, Finset.sum_mul_sum] using
      sq_nonneg (∑ i ∈ s, w i)
  · exact sinc_psd_pos s p w h

end LJSinc

/- Displaced copies and a fixed axial field -/

namespace LJGroup
open LJForce

/-- Nonnegativity on all finite weighted samples. The same location may
be sampled several times, with independent weights. -/
def Positive (K : E → E → ℝ) : Prop :=
  ∀ (ι : Type) (t : Finset ι) (x : ι → E) (w : ι → ℝ),
    0 ≤ ∑ i ∈ t, ∑ j ∈ t, w i * w j * K (x i) (x j)

variable {α β γ : Type} [Fintype β] [Fintype γ]

/-- Split a nonnegative quadratic sum over site copies and fixed centers.
The sample values may carry their weights as additional data. -/
theorem split {U : Type} (F : U → U → ℝ) (hsym : ∀ a b, F a b = F b a)
    (hF : ∀ (ι : Type) (t : Finset ι) (v : ι → U),
      0 ≤ ∑ i ∈ t, ∑ j ∈ t, F (v i) (v j))
    (s : Finset α) (X : α → β → U) (Z : γ → U) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, ∑ b, ∑ c, F (X i b) (X j c)) +
      2 * (∑ i ∈ s, ∑ b, ∑ c, F (X i b) (Z c)) + ∑ b, ∑ c, F (Z b) (Z c) := by
  have hp := hF ((α × β) ⊕ γ) ((s ×ˢ Finset.univ).disjSum Finset.univ)
    (Sum.elim (fun p => X p.1 p.2) Z)
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
    Finset.sum_product] at hp
  have hcross : (∑ c, ∑ i ∈ s, ∑ b, F (Z c) (X i b)) =
      ∑ i ∈ s, ∑ b, ∑ c, F (X i b) (Z c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => hsym _ _
  have hcopies : (∑ i ∈ s, ∑ b, ∑ j ∈ s, ∑ c, F (X i b) (X j c)) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ b, ∑ c, F (X i b) (X j c) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcross, hcopies] at hp
  linarith only [hp]

/-- Multiple simultaneous weight assignments give the products of the
weight vectors summed over the family, one coefficient per kernel entry. -/
theorem grouped_cov {δ : Type} (K : E → E → ℝ) (hK : Positive K)
    (hsym : ∀ x y, K x y = K y x) (s : Finset α) (X : α → β → E) (Z : γ → E)
    (t : Finset δ) (A : δ → α → β → ℝ) (B : δ → γ → ℝ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, ∑ b, ∑ c,
      (∑ k ∈ t, A k i b * A k j c) * K (X i b) (X j c)) +
      2 * (∑ i ∈ s, ∑ b, ∑ c, (∑ k ∈ t, A k i b * B k c) * K (X i b) (Z c)) +
      ∑ b, ∑ c, (∑ k ∈ t, B k b * B k c) * K (Z b) (Z c) := by
  refine split (U := E × (δ → ℝ))
    (fun u v => (∑ k ∈ t, u.2 k * v.2 k) * K u.1 v.1) ?_ ?_ s
    (fun i b => (X i b, fun k => A k i b)) (fun c => (Z c, fun k => B k c))
  · intro u v
    rw [hsym]
    exact congrArg (· * K v.1 u.1) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  · intro ι r v
    have hp := Finset.sum_nonneg (s := t) fun k _ =>
      hK ι r (fun i => (v i).1) (fun i => (v i).2 k)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm] at hp
    refine hp.trans_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

end LJGroup

namespace LJShift
open LJForce
open scoped RealInnerProductSpace

/-- Signed distance from the midpoint plane on the axis through 0 and e. -/
noncomputable def z (e y : E) : ℝ := ⟪y, e⟫ - 1/2

/-- The sinc kernel as a function of squared separation. -/
noncomputable def S (k t : ℝ) := Real.sinc (k * Real.sqrt t)

variable {α β γ δ : Type} [Fintype β] [Fintype γ]

/-- Site copies displaced parallel to the axis. Each displacement and
weight may depend on the signed height of the original site. -/
noncomputable def P (k : ℝ) (X : ℝ → β → ℝ) (t : Finset δ) (A : δ → ℝ → β → ℝ)
    (v w d : ℝ) : ℝ :=
  ∑ b, ∑ c, (∑ l ∈ t, A l v b * A l w c) *
    S k (d + 2 * (v-w) * (X v b - X w c) + (X v b - X w c)^2)

/-- Interaction between the copies of a site and fixed axial centers. -/
noncomputable def D (k : ℝ) (X : ℝ → β → ℝ) (Z : γ → ℝ) (t : Finset δ)
    (A : δ → ℝ → β → ℝ) (B : δ → γ → ℝ) (v u : ℝ) : ℝ :=
  ∑ b, ∑ c, (∑ l ∈ t, A l v b * B l c) *
    S k (u + 2 * (v+1/2) * (X v b - (1/2 + Z c)) + (X v b - (1/2 + Z c))^2)

/-- The constant contribution from the fixed centers. -/
noncomputable def H (k : ℝ) (Z : γ → ℝ) (t : Finset δ) (B : δ → γ → ℝ) : ℝ :=
  ∑ b, ∑ c, (∑ l ∈ t, B l b * B l c) * S k ((Z b - Z c)^2)

theorem P_diag (k : ℝ) (X : ℝ → β → ℝ) (t : Finset δ) (A : δ → ℝ → β → ℝ)
    (v : ℝ) : P k X t A v v 0 =
      ∑ b, ∑ c, (∑ l ∈ t, A l v b * A l v c) * S k ((X v b - X v c)^2) := by
  simp only [P, sub_self, mul_zero, zero_mul, zero_add]

theorem shift_sq {e : E} (he : ‖e‖ = 1) (x y : E) (a b : ℝ) :
    dist (x + a • e) (y + b • e) ^ 2 =
      dist x y ^ 2 + 2 * (z e x - z e y) * (a-b) + (a-b)^2 := by
  rw [dist_eq_norm, add_sub_add_comm, ← sub_smul, norm_add_sq_real,
    real_inner_smul_right, inner_sub_left, norm_smul, he, mul_one, Real.norm_eq_abs,
    sq_abs, ← dist_eq_norm]
  unfold z
  ring

theorem mixed_sq {e : E} (he : ‖e‖ = 1) (y : E) (a b : ℝ) :
    dist (y + a • e) (b • e) ^ 2 = ‖y‖ ^ 2 + 2 * (z e y + 1/2) * (a-b) + (a-b)^2 := by
  have hz : z e 0 = -(1/2) := by simp [z]
  simpa only [zero_add, dist_zero_right, hz, sub_neg_eq_add] using shift_sq he y 0 a b

theorem center_sq {e : E} (he : ‖e‖ = 1) (a b : ℝ) :
    dist ((1/2 + a) • e) ((1/2 + b) • e) ^ 2 = (a-b)^2 := by
  rw [dist_eq_norm, ← sub_smul, add_sub_add_left_eq_sub, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs]

/-- For the diagonal i = j the first sum uses P at squared distance zero.
The off-diagonal terms depend only on two signed heights and one squared
distance. Each mixed term uses one height and the squared norm. -/
theorem shift_psd (k : ℝ) (s : Finset α) (y : α → E) (e : E) (he : ‖e‖ = 1)
    (X : ℝ → β → ℝ) (Z : γ → ℝ) (t : Finset δ)
    (A : δ → ℝ → β → ℝ) (B : δ → γ → ℝ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, P k X t A (z e (y i)) (z e (y j)) (dist (y i) (y j)^2)) +
      2 * (∑ i ∈ s, D k X Z t A B (z e (y i)) (‖y i‖^2)) + H k Z t B := by
  have hK : LJGroup.Positive (fun a b => S k (dist a b ^ 2)) := by
    intro ι r p w
    simpa only [S, Real.sqrt_sq dist_nonneg] using LJSinc.sinc_psd r p w k
  have hp := LJGroup.grouped_cov (fun a b => S k (dist a b ^ 2)) hK
    (fun a b => by rw [dist_comm]) s (fun i b => y i + X (z e (y i)) b • e)
    (fun c => (1/2 + Z c) • e) t (fun l i b => A l (z e (y i)) b) B
  simp only [shift_sq he, mixed_sq he, center_sq he] at hp
  exact hp

end LJShift

namespace LJInterp
open LJForce LJShift
open scoped RealInnerProductSpace

/-- Saturate the centered axial coordinate beyond either outer plane. -/
noncomputable def clip (t : ℝ) : ℝ := max (-3/2) (min (3/2) t)

/-- The transverse component dilates uniformly and the axial component
is a clipped affine function of the centered axial coordinate. -/
noncomputable def velocity (a k : ℝ) (e y : E) : E :=
  k • y + (1/2 + a * clip (z e y) - k * (z e y + 1/2)) • e

end LJInterp

namespace LJInterp
open LJForce LJShift
open scoped RealInnerProductSpace

theorem clip_mid {t : ℝ} (hl : -3/2 ≤ t) (hr : t ≤ 3/2) : clip t = t := by
  rw [clip, min_eq_right hr, max_eq_right hl]

theorem clip_low {t : ℝ} (ht : t ≤ -3/2) : clip t = -3/2 := by
  rw [clip, max_eq_left ((min_le_right _ _).trans ht)]

theorem clip_high {t : ℝ} (ht : 3/2 ≤ t) : clip t = 3/2 := by
  rw [clip, min_eq_left ht, max_eq_right (by norm_num : (-3 : ℝ)/2 ≤ 3/2)]

theorem clip_neg (t : ℝ) : clip (-t) = -clip t := by
  rcases le_total t (-3/2) with h | h
  · rw [clip_low h, clip_high (by linarith : 3/2 ≤ -t)]
    ring
  rcases le_total (3/2) t with h' | h'
  · rw [clip_high h', clip_low (by linarith : -t ≤ -3/2)]
    ring
  rw [clip_mid h h', clip_mid (by linarith : -3/2 ≤ -t) (by linarith)]

theorem clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_product (x y : ℝ) : 0 ≤ (clip x - clip y) * (x - y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (clip_mono h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (clip_mono h)) (sub_nonneg.mpr h)

theorem C_zero (t : ℝ) : C 0 t = -1 / t^7 := by
  by_cases ht : t = 0
  · simp [C, ht]
  unfold C
  field_simp
  ring

theorem proj_sq {e : E} (he : ‖e‖ = 1) (x : E) : ⟪x,e⟫^2 ≤ ‖x‖^2 := by
  apply sq_le_sq.mpr
  simpa only [he, mul_one, abs_of_nonneg (norm_nonneg x)] using abs_real_inner_le_norm x e

/-- The transverse dilation and the monotone axial profile both have
nonnegative work before multiplication by the repulsive coefficient. -/
theorem pair_repulsive {e : E} (he : ‖e‖ = 1) {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (x y : E) : work 0 x y (velocity a k e x) (velocity a k e y) ≤ 0 := by
  have hproj : ⟪x-y,e⟫ = z e x - z e y := by
    rw [inner_sub_left, z, z]
    ring
  have hs := proj_sq he (x-y)
  rw [hproj] at hs
  rw [work, C_zero]
  apply mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num)
    (pow_nonneg (sq_nonneg (dist x y)) 7))
  rw [velocity, velocity, add_sub_add_comm, ← smul_sub, ← sub_smul, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hproj]
  linear_combination mul_nonneg hk (sub_nonneg.mpr hs) +
    mul_nonneg ha (clip_product (z e x) (z e y))

/-- One endpoint's repulsive work at axial coordinate t and squared distance s. -/
noncomputable def ray (a k t s : ℝ) : ℝ :=
  -1/s^7 * (k*(s-t^2) + t*(1/2 + a * clip (t-1/2)))

theorem ray_nonpos {a k t s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/3) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (hts : t^2 ≤ s) : ray a k t s ≤ 0 := by
  have hclip : -3/2 ≤ clip (t-1/2) := le_max_left _ _
  have hc : 0 ≤ 1/2 + a * clip (t-1/2) := by
    linarith only [ha', mul_le_mul_of_nonneg_left hclip ha]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ((sq_nonneg _).trans hts) 7))
    (add_nonneg (mul_nonneg hk (sub_nonneg.mpr hts)) (mul_nonneg ht hc))

theorem depth_quadratic {a k b : ℝ} (hka : k < a)
    (hquad : (1-a)^2 ≤ 16*(a-k)*(k+b)) (x : ℝ) :
    x*(1/2 - a*(x+1/2)) - k*(1-x^2) ≤ b := by
  apply le_of_mul_le_mul_left _ (show 0 < 16*(a-k) by linarith only [hka])
  linear_combination hquad + sq_nonneg (4*(a-k)*x-(1-a))

/-- At depth at most one complete a square. Beyond that depth the clipped
speed is constant and inverse seventh powers absorb the axial distance. -/
theorem ray_upper {a k b x s : ℝ} (hk : 0 ≤ k) (hka : k < a)
    (hb : 0 ≤ b) (hab : 1/2 - 3/2*a ≤ b) (hquad : (1-a)^2 ≤ 16*(a-k)*(k+b))
    (hx : 0 ≤ x) (hs : 1 ≤ s) (hxs : x^2 ≤ s) : ray a k (-x) s ≤ b := by
  have hs0 := zero_lt_one.trans_le hs
  rw [ray, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < s^7)]
  rcases le_total x 1 with hx1 | hx1
  · rw [clip_mid (by linarith only [hx1] : -3/2 ≤ -x-1/2) (by linarith only [hx])]
    linear_combination depth_quadratic hka hquad x + mul_le_mul_of_nonneg_left hs hk +
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=7) hs) hb
  · rw [clip_low (by linarith only [hx1] : -x-1/2 ≤ -3/2)]
    have hxl : x ≤ s^7 := calc
      x ≤ x^2 := le_self_pow₀ hx1 (by decide)
      _ ≤ s := hxs
      _ ≤ s^7 := le_self_pow₀ hs (by decide)
    linear_combination mul_nonneg hk (sub_nonneg.mpr hxs) +
      mul_le_mul_of_nonneg_right hab hx + mul_le_mul_of_nonneg_left hxl hb

theorem ray_eq (a k : ℝ) (e y : E) :
    work 0 y 0 (velocity a k e y) 0 = ray a k ⟪y,e⟫ (‖y‖^2) := by
  rw [work, C_zero, dist_zero_right, sub_zero, sub_zero, velocity, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, z, ray]
  ring

theorem velocity_reflect {e : E} (he : ‖e‖ = 1) (a k : ℝ) (y : E) :
    velocity a k e (e-y) = e - velocity a k e y := by
  have hz : z e (e-y) = -z e y := by
    rw [z, z, inner_sub_left, real_inner_self_eq_norm_sq, he]
    ring
  rw [velocity, velocity, hz, clip_neg]
  module

theorem ray_other {e : E} (he : ‖e‖ = 1) (a k : ℝ) (y : E) :
    work 0 y e (velocity a k e y) e = ray a k (1-⟪y,e⟫) (dist y e ^ 2) := by
  have h := ray_eq a k e (e-y)
  rw [velocity_reflect he, inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow,
    ← dist_eq_norm, dist_comm e y] at h
  rw [← h, work, work, sub_zero, sub_zero, dist_zero_right, ← dist_eq_norm,
    dist_comm e y, ← neg_sub y e, ← neg_sub (velocity a k e y) e, inner_neg_neg]

theorem site_repulsive {e : E} (he : ‖e‖ = 1) {a k b : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1/3) (hk : 0 ≤ k) (hka : k < a) (hb : 0 ≤ b) (hab : 1/2 - 3/2*a ≤ b)
    (hquad : (1-a)^2 ≤ 16*(a-k)*(k+b)) (y : E) (h0 : 1 ≤ ‖y‖^2) (h1 : 1 ≤ dist y e ^ 2) :
    work 0 y 0 (velocity a k e y) 0 + work 0 y e (velocity a k e y) e ≤ b := by
  rw [ray_eq, ray_other he]
  have hs := proj_sq he y
  have ht := proj_sq he (e-y)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow, ← dist_eq_norm, dist_comm e y] at ht
  have hr {s t : ℝ} (hst : t^2 ≤ s) (hs1 : 1 ≤ s) : ray a k t s ≤ b := by
    rcases le_total 0 t with hx | hx
    · exact (ray_nonpos ha ha' hk hx hst).trans hb
    · simpa only [neg_neg] using
        ray_upper hk hka hb hab hquad (neg_nonneg.mpr hx) hs1 (by simpa only [neg_sq] using hst)
  rcases le_total 0 ⟪y,e⟫ with ht0 | ht0
  · exact (add_le_add (ray_nonpos ha ha' hk ht0 hs) (hr ht h1)).trans (zero_add b).le
  · exact (add_le_add (hr hs h0)
      (ray_nonpos ha ha' hk (by linarith only [ht0] : 0 ≤ 1-⟪y,e⟫) ht)).trans (add_zero b).le

end LJInterp

/- Interpolation between the repulsive and unit-scale force laws -/

namespace LJInterp
open LJForce LJEnergy

/-- A certificate at full scale and the elementary purely repulsive estimate
exclude a normalized stationary configuration at every intermediate scale. -/
theorem exclude {N : ℕ} (s : Finset (Fin N)) (y : Fin N → E) (e : E)
    (q L a k b β : ℝ) (U D : Fin N → ℝ) (P : Fin N → Fin N → ℝ) (H : ℝ)
    (hn : 3 ≤ N) (hcard : s.card = N - 2) (he : ‖e‖ = 1) (hq : 0 < q) (hq' : q ≤ 1)
    (h0 : ∀ i ∈ s, 1 ≤ ‖y i‖ ^ 2)
    (h1 : ∀ i ∈ s, 1 ≤ dist (y i) e ^ 2)
    (hscore : q * (2-q) * L ≤ (∑ i ∈ s, (score (‖y i‖ ^ 2) + score (dist (y i) e ^ 2))) +
      1/2 * (∑ i ∈ s, ∑ j ∈ s, score (dist (y i) (y j) ^ 2)))
    (hbal : ∀ u : Fin N → E,
      (∑ i ∈ s, ∑ j ∈ s, work q (y i) (y j) (u i) (u j)) +
      2 * (∑ i ∈ s, (work q (y i) 0 (u i) 0 + work q (y i) e (u i) e)) = 2)
    (ha : 0 ≤ a) (ha' : a ≤ 1/3) (hk : 0 ≤ k) (hka : k < a)
    (hb : 0 ≤ b) (hab : 1/2 - 3/2*a ≤ b) (hquad : (1-a)^2 ≤ 16*(a-k)*(k+b))
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hlimit : b*((N : ℝ)-2) + β*L/8 ≤ 1)
    (hkernel : 0 ≤ (∑ i ∈ s, ∑ j ∈ s, P i j) + 2 * (∑ i ∈ s, D i) + H)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      work 1 (y i) (y j) (velocity a k e (y i)) (velocity a k e (y j)) +
        β * score (dist (y i) (y j) ^ 2) + P i j ≤ U i + U j)
    (hsite : ∀ i ∈ s, work 1 (y i) 0 (velocity a k e (y i)) 0 +
        work 1 (y i) e (velocity a k e (y i)) e +
        β * (score (‖y i‖ ^ 2) + score (dist (y i) e ^ 2) - L / ((N : ℝ)-2)) +
        ((s.card : ℝ)-1) * U i + D i + P i i / 2 + H / (2*((N : ℝ)-2)) <
          1 / ((N : ℝ)-2)) : False := by
  let u := fun i => velocity a k e (y i)
  have hm : (s.card : ℝ) = (N : ℝ) - 2 := by
    rw [hcard, Nat.cast_sub (by omega)]
    norm_num
  have hm0 : (0 : ℝ) < (N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < N by omega))
  have hone : total s y u e 1 + β * (normalizedScore s y e - L) < 1 :=
    energy_budget s (fun i => work 1 (y i) 0 (u i) 0 + work 1 (y i) e (u i) e)
      (fun i => score (‖y i‖ ^ 2) + score (dist (y i) e ^ 2)) U D
      (fun i j => work 1 (y i) (y j) (u i) (u j))
      (fun i j => score (dist (y i) (y j) ^ 2)) P H β L _ hm hm0
      (fun i _ => ⟨work_self _ _ _, by simp [score_zero]⟩) hkernel hpair hsite
  have hzero : total s y u e 0 ≤ 1 - β*L/8 := by
    have hp : (∑ i ∈ s, ∑ j ∈ s, work 0 (y i) (y j) (u i) (u j)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => pair_repulsive he ha hk _ _
    have hs : (∑ i ∈ s, (work 0 (y i) 0 (u i) 0 + work 0 (y i) e (u i) e)) ≤
        ∑ _i ∈ s, b := Finset.sum_le_sum fun i hi =>
      site_repulsive he ha ha' hk hka hb hab hquad _ (h0 i hi) (h1 i hi)
    rw [Finset.sum_const, nsmul_eq_mul, hm] at hs
    unfold total
    linarith only [hs, hp, hlimit]
  have h := interpolate s y u e hq hq' hβ hL hscore hzero hone
  unfold total at h
  linarith only [h, hbal u]

end LJInterp

namespace LJScalar
open LJForce LJShift LJInterp LJEnergy
open scoped RealInnerProductSpace

theorem projection {e : E} (he : ‖e‖ = 1) (y : E) :
    (z e y + 1/2)^2 ≤ ‖y‖^2 := by
  have h := abs_real_inner_le_norm y e
  rw [he, mul_one] at h
  rw [z, sub_add_cancel, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem gap_projection {e : E} (he : ‖e‖ = 1) (x y : E) :
    (z e x - z e y)^2 ≤ dist x y ^ 2 := by
  rw [dist_eq_norm]
  simpa only [z, inner_sub_left, sub_add_cancel, sub_sub_sub_cancel_right] using
    projection he (x-y)

theorem far_sq {e : E} (he : ‖e‖ = 1) (y : E) :
    dist y e ^ 2 = ‖y‖^2 - 2 * z e y := by
  rw [dist_eq_norm, norm_sub_sq_real, he, z]
  ring

/-- Velocity along the distinguished axis at signed height v. -/
noncomputable def axial (a v : ℝ) := 1/2 + a * clip v

/-- Pair work for signed heights v,w and squared distance d. -/
noncomputable def pair (a k v w d : ℝ) :=
  C 1 d * (k*d + (v-w) * (a * (clip v - clip w) - k * (v-w)))

/-- Total work against both anchors at signed height v and squared norm u. -/
noncomputable def site (a k v u : ℝ) :=
  C 1 u * (k*u + (v+1/2) * (axial a v - k*(v+1/2))) +
  C 1 (u - 2*v) * (k*(u - 2*v) + (v-1/2) * (axial a v - 1 - k*(v-1/2)))

theorem pair_eq (a k : ℝ) (e x y : E) :
    work 1 x y (velocity a k e x) (velocity a k e y) =
      pair a k (z e x) (z e y) (dist x y ^ 2) := by
  have hdiff : velocity a k e x - velocity a k e y =
      k • (x-y) + (a * (clip (z e x) - clip (z e y)) - k * (z e x - z e y)) • e := by
    unfold velocity
    module
  have hp : ⟪x-y, e⟫ = z e x - z e y := by
    rw [inner_sub_left, z, z, sub_sub_sub_cancel_right]
  rw [work, hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← dist_eq_norm, hp, pair]
  ring

theorem site_eq (a k : ℝ) {e : E} (he : ‖e‖ = 1) (y : E) :
    work 1 y 0 (velocity a k e y) 0 + work 1 y e (velocity a k e y) e =
      site a k (z e y) (‖y‖ ^ 2) := by
  have hdiff : velocity a k e y - e =
      k • (y-e) + (axial a (z e y) - 1 - k * (z e y - 1/2)) • e := by
    unfold velocity axial
    module
  have hp : ⟪y, e⟫ = z e y + 1/2 := by rw [z, sub_add_cancel]
  have hp' : ⟪y-e, e⟫ = z e y - 1/2 := by
    rw [inner_sub_left, hp, real_inner_self_eq_norm_sq, he]
    ring
  have h0 : ⟪y, velocity a k e y⟫ =
      k*‖y‖^2 + (z e y + 1/2) * (axial a (z e y) - k*(z e y + 1/2)) := by
    rw [velocity, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp, axial]
    ring
  have h1 : ⟪y-e, velocity a k e y - e⟫ =
      k*dist y e ^ 2 + (z e y - 1/2) * (axial a (z e y) - 1 - k*(z e y - 1/2)) := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm, hp']
    ring
  simp only [work, sub_zero, dist_zero_right, h0, h1, far_sq he, site]

variable {ι κ δ : Type} [Fintype ι] [Fintype κ]


end LJScalar

/- Sum of two independent positive spherical kernels.  They do not have
to use the same frequency, or any proportionality between their weights. -/
namespace LJScalar
open LJForce LJShift LJInterp LJEnergy
open scoped RealInnerProductSpace
variable {ι κ δ : Type} [Fintype ι] [Fintype κ]

/-- The copy interaction requires only the two heights and squared separation. -/
def PairBound (a k β f g : ℝ) (U : ℝ → ℝ) (X : ℝ → ι → ℝ)
    (t : Finset δ) (A A₂ : δ → ℝ → ι → ℝ) : Prop :=
  ∀ v w d : ℝ, 1 ≤ d → (v-w)^2 ≤ d →
    pair a k v w d + β * score d + P f X t A v w d + P g X t A₂ v w d ≤ U v + U w

/-- At a site it suffices to check its signed height v and its squared distance
u to the first anchor. The second squared distance is u−2v. -/
def SiteBound (m L a k β f g : ℝ) (U : ℝ → ℝ) (X : ℝ → ι → ℝ)
    (Z : κ → ℝ) (t : Finset δ) (A A₂ : δ → ℝ → ι → ℝ) (B B₂ : δ → κ → ℝ) : Prop :=
  ∀ v u : ℝ, 1 ≤ u → (v+1/2)^2 ≤ u → 1 ≤ u - 2*v →
    site a k v u + β * (score u + score (u - 2*v) - L/m) + (m-1) * U v +
      (D f X Z t A B v u + D g X Z t A₂ B₂ v u) + (P f X t A v v 0 + P g X t A₂ v v 0) / 2 + (H f Z t B + H g Z t B₂) / (2*m) < 1/m

/-- A scalar certificate at q=1, together with the elementary parameter
bounds for interpolation, excludes every putative shortest bond. -/
theorem sufficient {N : ℕ} (L a k b β f g : ℝ) (U : ℝ → ℝ)
    (X : ℝ → ι → ℝ) (Z : κ → ℝ) (t : Finset δ) (A A₂ : δ → ℝ → ι → ℝ) (B B₂ : δ → κ → ℝ)
    (hn : 3 ≤ N) (ha : 0 ≤ a) (ha' : a ≤ 1/3) (hk : 0 ≤ k) (hka : k < a)
    (hb : 0 ≤ b) (hab : 1/2 - 3/2*a ≤ b) (hquad : (1-a)^2 ≤ 16*(a-k)*(k+b))
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hlimit : b*((N:ℝ)-2) + β*L/8 ≤ 1)
    (hpair : PairBound a k β f g U X t A A₂)
    (hsite : SiteBound ((N:ℝ)-2) L a k β f g U X Z t A A₂ B B₂) : LJEnergy.Exclusion N L := by
  intro s y e q hcard he hq hq' h0 h1 hp hscore hbal
  refine LJInterp.exclude s y e q L a k b β
    (fun i => U (z e (y i)))
    (fun i => D f X Z t A B (z e (y i)) (‖y i‖ ^ 2) +
      D g X Z t A₂ B₂ (z e (y i)) (‖y i‖ ^ 2))
    (fun i j => P f X t A (z e (y i)) (z e (y j)) (dist (y i) (y j)^2) +
      P g X t A₂ (z e (y i)) (z e (y j)) (dist (y i) (y j)^2))
    (H f Z t B + H g Z t B₂) hn hcard he hq hq' h0 h1 hscore hbal ha ha' hk hka hb hab hquad hβ hL
    hlimit ?_ ?_ ?_
  · simp only [Finset.sum_add_distrib]
    linarith only [shift_psd f s y e he X Z t A B, shift_psd g s y e he X Z t A₂ B₂]
  · intro i hi j hj hij
    rw [pair_eq, ← add_assoc]
    exact hpair _ _ _ (hp i hi j hj hij) (gap_projection he _ _)
  · intro i hi
    have hm : (s.card : ℝ) = (N:ℝ)-2 := by
      rw [hcard, Nat.cast_sub (by omega)]
      norm_num
    rw [site_eq a k he, far_sq he, hm, dist_self, zero_pow (by decide : 2 ≠ 0)]
    exact hsite _ _ (h0 i hi) (projection he _) ((h1 i hi).trans_eq (far_sq he _))

end LJScalar

/- Reduction to heights and squared distances -/

namespace LJCharts

/-- The two input legs are clipped heights. Holding their unclipped difference
or sum fixed leaves an expression affine in each individual leg. -/
def BiAffine (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, ∀ x y, F x y = a + b*x + c*y + d*x*y

theorem edge {F : ℝ → ℝ → ℝ} (hf : BiAffine F) {x p t q : ℝ}
    (hl : p ≤ t) (hu : t ≤ q) (hp : F x p ≤ 0) (hq : F x q ≤ 0) : F x t ≤ 0 := by
  rcases lt_or_eq_of_le (hl.trans hu) with h | h
  · have he : (q-p)*F x t = (q-t)*F x p + (t-p)*F x q := by
      obtain ⟨a,b,c,d,hf⟩ := hf
      rw [hf,hf,hf]
      ring
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr h)
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hp)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hq)
  · exact (le_antisymm hl (hu.trans_eq h.symm)) ▸ hp

/-- The middle Bernstein coefficient is the average of the two mixed
corner values. The individual mixed values need no bound. -/
theorem ramp {F : ℝ → ℝ → ℝ} (hf : BiAffine F) {d x h : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ h) (h0 : F d 0 ≤ 0) (h1 : F (d+h) h ≤ 0)
    (hm : (F d h + F (d+h) 0) / 2 ≤ 0) : F (d+x) x ≤ 0 := by
  rcases lt_or_eq_of_le (hx.trans hu) with hh | hh
  · have he : h^2 * F (d+x) x = (h-x)^2 * F d 0 + x^2 * F (d+h) h +
        (h-x)*x * (F d h + F (d+h) 0) := by
      obtain ⟨a,b,c,e,hf⟩ := hf
      simp only [hf]
      ring
    apply nonpos_of_mul_nonpos_right _ (pow_pos hh 2)
    rw [he]
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h0)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hu) hx)
        (by linarith only [hm]))
  · rw [show x = 0 by linarith, add_zero]
    exact h0

/-- The five checks when the two particles lie on the same side. -/
def Same (R d : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (d ≤ R → F d 0 ≤ 0) ∧
  (d ≤ R → F R (R-d) ≤ 0) ∧
  F R R ≤ 0 ∧
  (R ≤ d → F R 0 ≤ 0) ∧
  (d ≤ R → (F d (R-d) + F R 0)/2 ≤ 0)

theorem same {R x y : ℝ} {F : ℝ → ℝ → ℝ} (hf : BiAffine F)
    (hy : 0 ≤ y) (hxy : y ≤ x) (h : Same R (x-y) F) :
    F (min R x) (min R y) ≤ 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  rcases le_total x R with hx | hx
  · rw [min_eq_right hx, min_eq_right (hxy.trans hx)]
    have hd : x-y ≤ R := by linarith
    have hr := ramp hf (d := x-y) (h := R-(x-y)) hy (by linarith) (h0 hd)
      (by rw [add_sub_cancel]; exact h1 hd)
      (by rw [add_sub_cancel]; exact h4 hd)
    rwa [sub_add_cancel] at hr
  rw [min_eq_left hx]
  rcases le_total R y with hR | hR
  · rw [min_eq_left hR]
    exact h2
  rw [min_eq_right hR]
  rcases le_total (x-y) R with hd | hd
  · exact edge hf (by linarith : R-(x-y) ≤ y) hR (h1 hd) h2
  · exact edge hf hy hR (h3 hd) h2

/-- With opposite signs, symmetry puts the possible interior extremum
at the midpoint of the line of fixed total height. -/
theorem falling {F : ℝ → ℝ → ℝ} (hf : BiAffine F) (hs : ∀ x y, F x y = F y x)
    {x y p : ℝ} (hpx : p ≤ x) (hpy : p ≤ y)
    (h0 : F (x+y-p) p ≤ 0) (hm : F ((x+y)/2) ((x+y)/2) ≤ 0) : F x y ≤ 0 := by
  by_cases h : x = y
  · subst y
    rwa [show (x+x)/2 = x by ring] at hm
  have ht : 0 < x+y-2*p := by
    rcases lt_or_gt_of_ne h with h | h <;> linarith
  have he : (x+y-2*p)^2 * (F x y + F y x) =
      (x-y)^2 * (F (x+y-p) p + F p (x+y-p)) +
      8*(x-p)*(y-p) * F ((x+y)/2) ((x+y)/2) := by
    obtain ⟨a,b,c,d,hf⟩ := hf
    simp only [hf]
    ring
  rw [hs y x, hs p (x+y-p)] at he
  have hh : F x y + F x y ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (pow_pos ht 2)
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (add_nonpos h0 h0))
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hpx)) (sub_nonneg.mpr hpy)) hm)
  linarith only [hh]

/-- The five checks for particles on opposite sides. -/
def Opp (R d : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (d ≤ R → F d 0 ≤ 0) ∧
  (R ≤ d → d ≤ 2*R → F R (d-R) ≤ 0) ∧
  (d ≤ 2*R → F (d/2) (d/2) ≤ 0) ∧
  (R ≤ d → F R 0 ≤ 0) ∧
  (2*R ≤ d → F R R ≤ 0)

theorem opposite {R x y : ℝ} {F : ℝ → ℝ → ℝ} (hf : BiAffine F)
    (hs : ∀ x y, F x y = F y x) (hR0 : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Opp R (x+y) F) : F (min R x) (min R y) ≤ 0 := by
  obtain ⟨h5,h6,h7,h8,h9⟩ := h
  have clipped {u : ℝ} (hu : 0 ≤ u) (hk : u ≤ x+y-R) :
      F R (min R u) ≤ 0 := by
    have hR : R ≤ x+y := by linarith
    rcases le_total (x+y) (2*R) with hd | hd
    · rw [min_eq_right (by linarith : u ≤ R)]
      exact edge hf hu hk (h8 hR) (h6 hR hd)
    · have hl : 0 ≤ min R u := le_min hR0 hu
      exact edge hf hl (min_le_left _ _) (h8 hR) (h9 hd)
  rcases le_total R x with hX | hX
  · rw [min_eq_left hX]
    exact clipped hy (by linarith)
  rcases le_total R y with hY | hY
  · rw [min_eq_left hY, hs]
    exact clipped hx (by linarith)
  rw [min_eq_right hX, min_eq_right hY]
  have hd : x+y ≤ 2*R := by linarith
  rcases le_total (x+y) R with hR | hR
  · exact falling hf hs hx hy (by rw [sub_zero]; exact h5 hR) (h7 hd)
  · refine falling hf hs (p := x+y-R) (by linarith) (by linarith) ?_ (h7 hd)
    rw [sub_sub_cancel]
    exact h6 hR hd

open LJForce LJInterp LJEnergy LJScalar LJShift

variable {ι δ : Type}

/-- We orient every copy of a particle outwards along the axis. -/
noncomputable def side (v : ℝ) := if 0 ≤ v then (1:ℝ) else -1

noncomputable def depth (v : ℝ) := min (3/2) |v|

noncomputable def shift (r : ι → ℝ) (v : ℝ) (i : ι) := side v * r i

noncomputable def charge (p q : δ → ι → ℝ) (l : δ) (v : ℝ) (i : ι) :=
  p l i + q l i * depth v

noncomputable def allowance (u₀ u₁ v : ℝ) := u₀ + u₁ * depth v

/-- The two legs x,y are clipped absolute heights. -/
noncomputable def cov (t : Finset δ) (p q : δ → ι → ℝ) (x y : ℝ) (i j : ι) :=
  ∑ l ∈ t, (p l i + q l i * x) * (p l j + q l j * y)

/-- Contribution independent of the copies. σ is 1 for particles on the
same side, and −1 for opposite sides. d is their absolute axial separation. -/
noncomputable def base (a k β u₀ u₁ σ d s x y : ℝ) :=
  C 1 s * (k*s + d * (a * (x - σ*y) - k*d)) + β * score s -
    (2*u₀ + u₁*(x+y))

theorem cov_swap (t : Finset δ) (p q : δ → ι → ℝ) (v w : ℝ) (i j : ι) :
    cov t p q v w i j = cov t p q w v j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype ι]

noncomputable def residual (a k β f u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q : δ → ι → ℝ) (σ d s x y : ℝ) :=
  base a k β u₀ u₁ σ d s x y +
    ∑ i, ∑ j, cov t p q x y i j *
      S f (s + 2*d*(r i - σ*r j) + (r i - σ*r j)^2)

/-- Each of the ten remaining checks has just two real arguments d and s. -/
def Covers (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ d s : ℝ, 0 ≤ d → 1 ≤ s → d^2 ≤ s →
    Same (3/2) d (F 1 d s) ∧ Opp (3/2) d (F (-1) d s)

theorem side_sq (v : ℝ) : side v ^ 2 = 1 := by
  unfold side
  split <;> norm_num

theorem orient (v : ℝ) : side v * |v| = v := by
  unfold side
  split
  next h => rw [abs_of_nonneg h, one_mul]
  next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul, neg_neg]

theorem orient_clip (v : ℝ) : clip v = side v * depth v := by
  rcases le_total 0 v with h | h
  · rw [side, if_pos h, one_mul, depth, abs_of_nonneg h, clip]
    exact max_eq_right (le_min (by norm_num) (by linarith))
  rcases eq_or_lt_of_le h with rfl | hn
  · norm_num [clip, side, depth]
  have hm : clip (-v) = min (3/2) (-v) := by
    rw [clip, max_eq_right (le_min (by norm_num) (by linarith))]
  rw [side, if_neg (not_le_of_gt hn), neg_one_mul, depth, abs_of_neg hn]
  simpa only [neg_neg, hm] using clip_neg (-v)

theorem BiAffine.add {F G : ℝ → ℝ → ℝ} (hf : BiAffine F) (hg : BiAffine G) :
    BiAffine (fun x y => F x y + G x y) := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  obtain ⟨e,f,g,h,hg⟩ := hg
  exact ⟨a+e,b+f,c+g,d+h, fun x y => by simp only [hf, hg]; ring⟩

theorem BiAffine.scale {F : ℝ → ℝ → ℝ} (hf : BiAffine F) (u : ℝ) :
    BiAffine (fun x y => F x y * u) := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  exact ⟨a*u,b*u,c*u,d*u, fun x y => by simp only [hf]; ring⟩

theorem BiAffine.sum {κ : Type} (t : Finset κ) (F : κ → ℝ → ℝ → ℝ)
    (h : ∀ i, BiAffine (F i)) : BiAffine (fun x y => ∑ i ∈ t, F i x y) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,fun x y => by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem residual_affine (a k β f u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q : δ → ι → ℝ) (σ d s : ℝ) : BiAffine (residual a k β f u₀ u₁ r t p q σ d s) := by
  have hb : BiAffine (base a k β u₀ u₁ σ d s) := by
    refine ⟨C 1 s * (k*s - k*d*d) + β*score s - 2*u₀, C 1 s * d * a - u₁,
      -C 1 s * d * a * σ - u₁, 0, fun x y => ?_⟩
    unfold base
    ring
  have hc (i j : ι) : BiAffine (fun x y => cov t p q x y i j) := by
    unfold cov
    apply BiAffine.sum t (fun l x y => (p l i + q l i * x) * (p l j + q l j * y))
    intro l
    exact ⟨p l i*p l j, q l i*p l j, p l i*q l j, q l i*q l j, fun x y => by ring⟩
  exact hb.add (BiAffine.sum _ _ (fun i => BiAffine.sum _ _ (fun j =>
    (hc i j).scale (S f (s+2*d*(r i - σ*r j)+(r i - σ*r j)^2)))))

theorem opp_symmetric (a k β f u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q : δ → ι → ℝ) (d s v w : ℝ) :
    residual a k β f u₀ u₁ r t p q (-1) d s v w =
      residual a k β f u₀ u₁ r t p q (-1) d s w v := by
  unfold residual
  congr 1
  · unfold base
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [cov_swap, show r i - -1*r j = r j - -1*r i by ring]

theorem P_swap (f : ℝ) (X : ℝ → ι → ℝ) (t : Finset δ) (A : δ → ℝ → ι → ℝ)
    (v w s : ℝ) : P f X t A v w s = P f X t A w v s := by
  unfold P
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show s + 2*(v-w)*(X v i - X w j) + (X v i - X w j)^2 =
      s + 2*(w-v)*(X w j - X v i) + (X w j - X v i)^2 by ring]
  exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem cancel_side (v x y : ℝ) : (side v*x)*(side v*y) = x*y := by
  rw [show (side v*x)*(side v*y) = side v ^ 2 * (x*y) by ring, side_sq, one_mul]

theorem gap_oriented (v w σ d s x y : ℝ) (hw : side w = side v*σ) (hd : v-w = side v*d) :
    s + 2*(v-w)*(side v*x - side w*y) + (side v*x - side w*y)^2 =
      s + 2*d*(x-σ*y) + (x-σ*y)^2 := by
  rw [hd, hw, show side v*x - side v*σ*y = side v*(x-σ*y) by ring, mul_assoc,
    cancel_side, mul_pow, side_sq, one_mul, mul_assoc]

theorem residual_eq (a k β f u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q : δ → ι → ℝ) (v w σ d s : ℝ) (hw : side w = side v*σ) (hd : v-w = side v*d) :
    pair a k v w s + β * score s + P f (shift r) t (charge p q) v w s -
      (allowance u₀ u₁ v + allowance u₀ u₁ w) =
      residual a k β f u₀ u₁ r t p q σ d s (depth v) (depth w) := by
  have hp : pair a k v w s = C 1 s * (k*s + d * (a * (depth v - σ*depth w) - k*d)) := by
    rw [pair, hd, orient_clip, orient_clip, hw,
      show a * (side v * depth v - side v * σ * depth w) - k * (side v * d) =
        side v * (a*(depth v - σ*depth w) - k*d) by ring, cancel_side]
  have hK : P f (shift r) t (charge p q) v w s =
      ∑ i, ∑ j, cov t p q (depth v) (depth w) i j *
        S f (s + 2*d*(r i - σ*r j) + (r i - σ*r j)^2) := by
    unfold P
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [cov, charge, shift, gap_oriented v w σ d s (r i) (r j) hw hd]
  rw [hp, hK]
  unfold residual base allowance
  ring


noncomputable def together (a k β f g u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q p₂ q₂ : δ → ι → ℝ) (σ d s x y : ℝ) :=
  residual a k β f u₀ u₁ r t p q σ d s x y +
  residual 0 0 0 g 0 0 r t p₂ q₂ σ d s x y

theorem together_eq (a k β f g u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q p₂ q₂ : δ → ι → ℝ) (v w σ d s : ℝ) (hw : side w = side v*σ) (hd : v-w = side v*d) :
    pair a k v w s + β * score s + P f (shift r) t (charge p q) v w s +
      P g (shift r) t (charge p₂ q₂) v w s - (allowance u₀ u₁ v + allowance u₀ u₁ w) =
      together a k β f g u₀ u₁ r t p q p₂ q₂ σ d s (depth v) (depth w) := by
  rw [together, ← residual_eq a k β f u₀ u₁ r t p q v w σ d s hw hd,
    ← residual_eq 0 0 0 g 0 0 r t p₂ q₂ v w σ d s hw hd]
  simp only [pair, allowance]
  ring

theorem together_affine (a k β f g u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q p₂ q₂ : δ → ι → ℝ) (σ d s : ℝ) :
    BiAffine (together a k β f g u₀ u₁ r t p q p₂ q₂ σ d s) :=
  (residual_affine a k β f u₀ u₁ r t p q σ d s).add
    (residual_affine 0 0 0 g 0 0 r t p₂ q₂ σ d s)

theorem together_symmetric (a k β f g u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q p₂ q₂ : δ → ι → ℝ) (d s v w : ℝ) :
    together a k β f g u₀ u₁ r t p q p₂ q₂ (-1) d s v w =
      together a k β f g u₀ u₁ r t p q p₂ q₂ (-1) d s w v := by
  exact congrArg₂ (· + ·) (opp_symmetric a k β f u₀ u₁ r t p q d s v w)
    (opp_symmetric 0 0 0 g 0 0 r t p₂ q₂ d s v w)
/-- The ten two-variable inequalities imply the bound for any two sites. -/
theorem pairBound (a k β f g u₀ u₁ : ℝ) (r : ι → ℝ) (t : Finset δ)
    (p q p₂ q₂ : δ → ι → ℝ) (h : Covers (together a k β f g u₀ u₁ r t p q p₂ q₂)) :
    PairBound a k β f g (allowance u₀ u₁) (shift r) t (charge p q) (charge p₂ q₂) := by
  have main (v w s : ℝ) (hs : 1 ≤ s) (hd : (v-w)^2 ≤ s) (hle : |w| ≤ |v|) :
      pair a k v w s + β * score s + P f (shift r) t (charge p q) v w s +
        P g (shift r) t (charge p₂ q₂) v w s ≤
        allowance u₀ u₁ v + allowance u₀ u₁ w := by
    apply sub_nonpos.mp
    have cases : side w = side v * 1 ∨ side w = side v * (-1) := by
      unfold side
      split_ifs <;> norm_num
    have bound {d : ℝ} (hvd : v-w = side v*d) : d^2 ≤ s := by
      rwa [hvd, mul_pow, side_sq, one_mul] at hd
    rcases cases with hσ | hσ
    · have hvd : v-w = side v*(|v|-|w|) := by
        rw [mul_one] at hσ
        rw [mul_sub, orient, ← hσ, orient]
      rw [together_eq a k β f g u₀ u₁ r t p q p₂ q₂ v w 1 _ _ hσ hvd]
      exact same (together_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (abs_nonneg w) hle
        (h _ s (sub_nonneg.mpr hle) hs (bound hvd)).1
    · have hvd : v-w = side v*(|v|+|w|) := by
        rw [mul_neg_one] at hσ
        rw [mul_add, orient]
        have hw := orient w
        rw [hσ, neg_mul] at hw
        linarith only [hw]
      rw [together_eq a k β f g u₀ u₁ r t p q p₂ q₂ v w (-1) _ _ hσ hvd]
      exact opposite (together_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        (together_symmetric _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (by norm_num) (abs_nonneg v) (abs_nonneg w)
        (h _ s (add_nonneg (abs_nonneg v) (abs_nonneg w)) hs (bound hvd)).2
  intro v w s hs hd
  rcases le_total |w| |v| with hle | hle
  · exact main v w s hs hd hle
  · rw [show pair a k v w s = pair a k w v s by unfold pair; ring, P_swap f, P_swap g,
      add_comm (allowance u₀ u₁ v)]
    exact main w v s hs (by rwa [show (w-v)^2 = (v-w)^2 by ring]) hle

end LJCharts

namespace LJCharts
open LJShift LJScalar LJForce LJEnergy

/-- Copies on either side of a site, half a unit apart. -/
noncomputable def offsets : Fin 3 → ℝ := ![-1/2,0,1/2]

/-- Collecting the three by three interactions by their net displacement
gives offsets −1, −1/2, 0, 1/2, 1 in this order. -/
noncomputable def buckets (σ : ℝ) (M : Fin 3 → Fin 3 → ℝ) : Fin 5 → ℝ :=
  if σ = 1 then
    ![M 0 2, M 0 1 + M 1 2, M 0 0 + M 1 1 + M 2 2, M 1 0 + M 2 1, M 2 0]
  else
    ![M 0 0, M 0 1 + M 1 0, M 0 2 + M 1 1 + M 2 0, M 1 2 + M 2 1, M 2 2]

noncomputable def five (f d s : ℝ) (w : Fin 5 → ℝ) :=
  w 0 * S f (s - 2*d + 1) + w 1 * S f (s - d + 1/4) + w 2 * S f s +
  w 3 * S f (s + d + 1/4) + w 4 * S f (s + 2*d + 1)

theorem collect (σ d s f : ℝ) (hσ : σ = 1 ∨ σ = -1) (M : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, M i j * S f (s + 2*d*(offsets i - σ*offsets j) +
      (offsets i - σ*offsets j)^2)) = five f d s (buckets σ M) := by
  rcases hσ with rfl | rfl <;>
    norm_num [Fin.sum_univ_three, offsets, five, buckets, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four] <;> ring_nf

variable {δ : Type}

noncomputable def gram (t : Finset δ) (p q : δ → Fin 3 → ℝ) (i j : Fin 3) :=
  ∑ l ∈ t, p l i * q l j

theorem cov_expand (t : Finset δ) (p q : δ → Fin 3 → ℝ) (x y : ℝ) (i j : Fin 3) :
    cov t p q x y i j = gram t p p i j + gram t q p i j * x +
      gram t p q i j * y + gram t q q i j * (x*y) := by
  simp only [cov, gram, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Coefficients independent of heights are computed by just four
applications of buckets to the matrices of weight inner products. -/
noncomputable def coeffs (t : Finset δ) (p q : δ → Fin 3 → ℝ) (σ x y xy : ℝ) (j : Fin 5) :=
  buckets σ (gram t p p) j + buckets σ (gram t q p) j * x +
  buckets σ (gram t p q) j * y + buckets σ (gram t q q) j * xy

set_option maxHeartbeats 800000 in
theorem bucket_cov (t : Finset δ) (p q : δ → Fin 3 → ℝ) (σ x y : ℝ) :
    buckets σ (cov t p q x y) = coeffs t p q σ x y (x*y) := by
  funext j
  unfold coeffs buckets
  split <;> fin_cases j <;> simp [cov_expand] <;> ring

/-- One common formula for the ten checks. The last argument is the product
of the clipped heights, except in the middle Bernstein coefficient. -/
noncomputable def eval (a k β f u₀ u₁ : ℝ) (t : Finset δ) (p q : δ → Fin 3 → ℝ)
    (σ d s x y xy : ℝ) : ℝ :=
  -2*u₀ - u₁*(x+y) + C 1 s * (a*d*(x-σ*y) - k*d*d) +
  (k+4*β)/s^3 - (2*k+4*β)/s^6 + five f d s (coeffs t p q σ x y xy)

theorem evaluate (a k β f u₀ u₁ : ℝ) (t : Finset δ) (p q : δ → Fin 3 → ℝ)
    (σ d s x y : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : 1 ≤ s) :
    residual a k β f u₀ u₁ offsets t p q σ d s x y =
      eval a k β f u₀ u₁ t p q σ d s x y (x*y) := by
  rw [residual, collect σ d s f hσ, bucket_cov, eval]
  congr 1
  have hs' : 0 < s := by linarith only [hs]
  unfold base C score
  field_simp
  ring

theorem mixed (a k β f u₀ u₁ : ℝ) (t : Finset δ) (p q : δ → Fin 3 → ℝ) (d s : ℝ) :
    (eval a k β f u₀ u₁ t p q 1 d s d (3/2-d) (d*(3/2-d)) +
      eval a k β f u₀ u₁ t p q 1 d s (3/2) 0 0) / 2 =
      eval a k β f u₀ u₁ t p q 1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2) := by
  have havg : coeffs t p q 1 ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2) =
      fun j => (coeffs t p q 1 d (3/2-d) (d*(3/2-d)) j + coeffs t p q 1 (3/2) 0 0 j)/2 := by
    funext j
    unfold coeffs
    ring
  unfold eval
  rw [havg]
  unfold five
  ring

/-- Each row is the check of one function of d,s. -/
def Ten (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ d s : ℝ, 0 ≤ d → 1 ≤ s → d^2 ≤ s →
    (d ≤ 3/2 → F 1 d s d 0 0 ≤ 0) ∧
    (d ≤ 3/2 → F 1 d s (3/2) (3/2-d) (3/2*(3/2-d)) ≤ 0) ∧
    F 1 d s (3/2) (3/2) (3/2*(3/2)) ≤ 0 ∧
    (3/2 ≤ d → F 1 d s (3/2) 0 0 ≤ 0) ∧
    (d ≤ 3/2 → F 1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2) ≤ 0) ∧
    (d ≤ 3/2 → F (-1) d s d 0 0 ≤ 0) ∧
    (3/2 ≤ d → d ≤ 3 → F (-1) d s (3/2) (d-3/2) (3/2*(d-3/2)) ≤ 0) ∧
    (d ≤ 3 → F (-1) d s (d/2) (d/2) (d/2*(d/2)) ≤ 0) ∧
    (3/2 ≤ d → F (-1) d s (3/2) 0 0 ≤ 0) ∧
    (3 ≤ d → F (-1) d s (3/2) (3/2) (3/2*(3/2)) ≤ 0)

end LJCharts

namespace LJCharts
open LJShift LJScalar LJForce LJEnergy
variable {δ : Type}

/-- Merging two finite families of charges at different frequencies
adds their contributions to the *same* force test. -/
noncomputable def duo (a k β f g u₀ u₁ : ℝ) (t : Finset δ) (p q p₂ q₂ : δ → Fin 3 → ℝ)
    (σ d s x y xy : ℝ) :=
  eval a k β f u₀ u₁ t p q σ d s x y xy + eval 0 0 0 g 0 0 t p₂ q₂ σ d s x y xy

theorem duo_eq (a k β f g u₀ u₁ : ℝ) (t : Finset δ) (p q p₂ q₂ : δ → Fin 3 → ℝ)
    (σ d s x y : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : 1 ≤ s) :
    together a k β f g u₀ u₁ offsets t p q p₂ q₂ σ d s x y =
      duo a k β f g u₀ u₁ t p q p₂ q₂ σ d s x y (x*y) := by
  rw [together, evaluate _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ hs,
    evaluate _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ hs, duo]

theorem mixed₂ (a k β f g u₀ u₁ : ℝ) (t : Finset δ) (p q p₂ q₂ : δ → Fin 3 → ℝ) (d s : ℝ) :
    (duo a k β f g u₀ u₁ t p q p₂ q₂ 1 d s d (3/2-d) (d*(3/2-d)) +
      duo a k β f g u₀ u₁ t p q p₂ q₂ 1 d s (3/2) 0 0) / 2 =
      duo a k β f g u₀ u₁ t p q p₂ q₂ 1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2) := by
  unfold duo
  linarith only [mixed a k β f u₀ u₁ t p q d s, mixed 0 0 0 g 0 0 t p₂ q₂ d s]

theorem ten_suffice (a k β f g u₀ u₁ : ℝ) (t : Finset δ) (p q p₂ q₂ : δ → Fin 3 → ℝ)
    (h : Ten (duo a k β f g u₀ u₁ t p q p₂ q₂)) :
    PairBound a k β f g (allowance u₀ u₁) (shift offsets) t (charge p q) (charge p₂ q₂) := by
  apply pairBound
  intro d s hd hs hds
  have hsame := fun x y => duo_eq a k β f g u₀ u₁ t p q p₂ q₂ 1 d s x y (Or.inl rfl) hs
  have hopp := fun x y => duo_eq a k β f g u₀ u₁ t p q p₂ q₂ (-1) d s x y (Or.inr rfl) hs
  have h' := h d s hd hs hds
  unfold Same Opp
  simp only [hsame, hopp, mul_zero, mixed₂, and_assoc, show (2:ℝ)*(3/2) = 3 by norm_num]
  exact h'

theorem mirror (a k β f u₀ u₁ : ℝ) (t : Finset δ) (p q : δ → Fin 3 → ℝ)
    (hm : ∀ l ∈ t, p l 0 = p l 2) (d s x : ℝ) :
    eval a k β f u₀ u₁ t p q (-1) d s x 0 0 = eval a k β f u₀ u₁ t p q 1 d s x 0 0 := by
  have hcol (i : Fin 3) : cov t p q x 0 i 0 = cov t p q x 0 i 2 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hm l hl, mul_zero, mul_zero]
  have hb : buckets (-1) (cov t p q x 0) = buckets 1 (cov t p q x 0) := by
    norm_num [buckets, hcol]
  have he (σ : ℝ) : buckets σ (cov t p q x 0) = coeffs t p q σ x 0 0 := by
    simpa only [mul_zero] using bucket_cov t p q σ x 0
  unfold eval
  rw [← he, ← he, hb, mul_zero, mul_zero]

/-- Mirror symmetry at height zero identifies two opposite-side checks
with their counterparts on the same side. -/
def Eight (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ d s : ℝ, 0 ≤ d → 1 ≤ s → d^2 ≤ s →
    (d ≤ 3/2 → F 1 d s d 0 0 ≤ 0) ∧
    (d ≤ 3/2 → F 1 d s (3/2) (3/2-d) (3/2*(3/2-d)) ≤ 0) ∧
    F 1 d s (3/2) (3/2) (3/2*(3/2)) ≤ 0 ∧
    (3/2 ≤ d → F 1 d s (3/2) 0 0 ≤ 0) ∧
    (d ≤ 3/2 → F 1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2) ≤ 0) ∧
    (3/2 ≤ d → d ≤ 3 → F (-1) d s (3/2) (d-3/2) (3/2*(d-3/2)) ≤ 0) ∧
    (d ≤ 3 → F (-1) d s (d/2) (d/2) (d/2*(d/2)) ≤ 0) ∧
    (3 ≤ d → F (-1) d s (3/2) (3/2) (3/2*(3/2)) ≤ 0)

theorem eight_suffice (a k β f g u₀ u₁ : ℝ) (t : Finset δ) (p q p₂ q₂ : δ → Fin 3 → ℝ)
    (hm : ∀ l ∈ t, p l 0 = p l 2) (hm₂ : ∀ l ∈ t, p₂ l 0 = p₂ l 2)
    (h : Eight (duo a k β f g u₀ u₁ t p q p₂ q₂)) :
    PairBound a k β f g (allowance u₀ u₁) (shift offsets) t (charge p q) (charge p₂ q₂) := by
  apply ten_suffice
  intro d s hd hs hds
  obtain ⟨h0,h1,h2,h3,h4,h6,h7,h9⟩ := h d s hd hs hds
  refine ⟨h0,h1,h2,h3,h4,?_,h6,h7,?_,h9⟩
  · simp only [duo, mirror a k β f u₀ u₁ t p q hm, mirror 0 0 0 g 0 0 t p₂ q₂ hm₂]
    exact h0
  · simp only [duo, mirror a k β f u₀ u₁ t p q hm, mirror 0 0 0 g 0 0 t p₂ q₂ hm₂]
    exact h3

end LJCharts

/- Linear interpolation on intervals and rectangles -/

namespace LJChord
open Set

/-- The point a fraction t of the way from x to y. -/
noncomputable def chord (x y t : ℝ) : ℝ := (1-t)*x + t*y

/-- Uniform estimates on a closed interval, including the interpolation error
on every subinterval and in both orientations. -/
structure Bound (f : ℝ → ℝ) (a b M L K : ℝ) : Prop where
  hab : a ≤ b
  hm : 0 ≤ M
  hl : 0 ≤ L
  hk : 0 ≤ K
  mag : ∀ x ∈ Icc a b, |f x| ≤ M
  lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x-y|
  err : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) 1,
    |f (chord x y t) - chord (f x) (f y) t| ≤ K * (y-x)^2 / 8

theorem chord_mem {a b x y t : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : chord x y t ∈ Icc a b := by
  exact (convex_Icc a b) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem chord_le {x y M t : ℝ} (hx : x ≤ M) (hy : y ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) : chord x y t ≤ M := by
  unfold chord
  linear_combination mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2) +
    mul_le_mul_of_nonneg_left hy ht.1

theorem abs_chord_le {x y M t : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) : |chord x y t| ≤ M := by
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_, chord_le (abs_le.mp hx).2 (abs_le.mp hy).2 ht⟩
  rw [show -chord x y t = chord (-x) (-y) t by unfold chord; ring]
  exact chord_le (neg_le.mp (abs_le.mp hx).1) (neg_le.mp (abs_le.mp hy).1) ht

theorem chord_comm (x y t : ℝ) : chord x y t = chord y x (1-t) := by
  unfold chord
  ring

theorem chord_self (x t : ℝ) : chord x x t = x := by
  unfold chord
  ring

theorem chord_param {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, x = chord a b t := by
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · subst b
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, (le_antisymm hx.2 hx.1).trans (chord_self a 0).symm⟩
  have hp := sub_pos.mpr h
  refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hx.2 a)⟩, ?_⟩
  unfold chord
  field_simp
  ring

theorem product_difference {x y u v A B C D : ℝ}
    (hx : |x-u| ≤ A) (hy : |y| ≤ B) (hu : |u| ≤ C) (hv : |y-v| ≤ D) :
    |x*y-u*v| ≤ A*B + C*D := by
  rw [show x*y-u*v = (x-u)*y + u*(y-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))

theorem parameter_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |t*(1-t)| ≤ 1/4 := by
  rw [abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  linarith only [sq_nonneg (2*t-1)]

/-- The mixed term is the covariance of the two endpoint values. -/
theorem product_chord {x y u v A B t : ℝ}
    (hx : |x-y| ≤ A) (hu : |u-v| ≤ B) (ht : t ∈ Icc (0:ℝ) 1) :
    |chord x y t * chord u v t - chord (x*u) (y*v) t| ≤ 1/4 * A * B := by
  rw [show chord x y t * chord u v t - chord (x*u) (y*v) t =
      -(t*(1-t)*(x-y)*(u-v)) by unfold chord; ring,
    abs_neg, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (parameter_bound ht) hx (abs_nonneg _) (by norm_num))
    hu (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans hx))

namespace Bound
variable {a b c d M L K M' L' K' : ℝ} {f g : ℝ → ℝ}

theorem congr (hf : Bound f a b M L K) (he : ∀ x ∈ Icc a b, f x = g x) :
    Bound g a b M L K := by
  refine ⟨hf.hab,hf.hm,hf.hl,hf.hk,?_,?_,?_⟩
  · intro x hx
    rw [← he x hx]
    exact hf.mag x hx
  · intro x hx y hy
    rw [← he x hx, ← he y hy]
    exact hf.lip x hx y hy
  · intro x hx y hy t ht
    rw [← he _ (chord_mem hx hy ht), ← he x hx, ← he y hy]
    exact hf.err x hx y hy t ht

theorem const (v : ℝ) (hab : a ≤ b) : Bound (fun _ => v) a b |v| 0 0 := by
  refine ⟨hab,abs_nonneg _,le_rfl,le_rfl,?_,?_,?_⟩
  · exact fun _ _ => le_rfl
  · intros
    simp
  · intros
    simp [chord_self]

theorem add (hf : Bound f a b M L K) (hg : Bound g a b M' L' K') :
    Bound (fun x => f x + g x) a b (M+M') (L+L') (K+K') := by
  refine ⟨hf.hab, add_nonneg hf.hm hg.hm, add_nonneg hf.hl hg.hl,
    add_nonneg hf.hk hg.hk, ?_, ?_, ?_⟩
  · intro x hx
    exact (abs_add_le _ _).trans (add_le_add (hf.mag x hx) (hg.mag x hx))
  · intro x hx y hy
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.lip x hx y hy) (hg.lip x hx y hy))
  · intro x hx y hy t ht
    rw [show chord (f x+g x) (f y+g y) t = chord (f x) (f y) t + chord (g x) (g y) t by
      unfold chord; ring, add_sub_add_comm, add_mul, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hf.err x hx y hy t ht) (hg.err x hx y hy t ht))

theorem mul (hf : Bound f a b M L K) (hg : Bound g a b M' L' K') :
    Bound (fun x => f x * g x) a b (M*M') (L*M'+M*L') (K*M'+2*L*L'+M*K') := by
  have hL := hf.hl
  have hL' := hg.hl
  have hM := hf.hm
  have hM' := hg.hm
  have hK := hf.hk
  have hK' := hg.hk
  refine ⟨hf.hab, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul (hf.mag x hx) (hg.mag x hx) (abs_nonneg _) hM
  · intro x hx y hy
    apply (product_difference (hf.lip x hx y hy) (hg.mag x hx)
      (hf.mag y hy) (hg.lip x hx y hy)).trans_eq
    ring
  · intro x hx y hy t ht
    have h := product_difference (hf.err x hx y hy t ht) (hg.mag _ (chord_mem hx hy ht))
      (abs_chord_le (hf.mag x hx) (hf.mag y hy) ht) (hg.err x hx y hy t ht)
    have h' := product_chord (hf.lip x hx y hy) (hg.lip x hx y hy) ht
    apply (abs_sub_le _ _ _).trans ((add_le_add h h').trans_eq ?_)
    rw [show 1/4 * (L * |x-y|) * (L' * |x-y|) = 1/4 * L * L' * |x-y|^2 by ring,
      sq_abs]
    ring

theorem const_mul (hf : Bound f a b M L K) (v : ℝ) :
    Bound (fun x => v * f x) a b (|v| * M) (|v| * L) (|v| * K) := by
  simpa only [zero_mul, mul_zero, zero_add] using (const v hf.hab).mul hf

theorem comp (hf : Bound f c d M L K) (hg : Bound g a b M' L' K')
    (hrange : ∀ x ∈ Icc a b, g x ∈ Icc c d) :
    Bound (fun x => f (g x)) a b M (L*L') (K*L'^2+L*K') := by
  refine ⟨hg.hab, hf.hm, mul_nonneg hf.hl hg.hl, add_nonneg
    (mul_nonneg hf.hk (sq_nonneg _)) (mul_nonneg hf.hl hg.hk), ?_, ?_, ?_⟩
  · exact fun x hx => hf.mag _ (hrange x hx)
  · intro x hx y hy
    rw [mul_assoc]
    exact (hf.lip _ (hrange x hx) _ (hrange y hy)).trans
      (mul_le_mul_of_nonneg_left (hg.lip x hx y hy) hf.hl)
  · intro x hx y hy t ht
    have hx' := hrange x hx
    have hy' := hrange y hy
    have h := (hf.lip _ (hrange _ (chord_mem hx hy ht)) _ (chord_mem hx' hy' ht)).trans
      (mul_le_mul_of_nonneg_left (hg.err x hx y hy t ht) hf.hl)
    have hs : (g y-g x)^2 ≤ L'^2 * (y-x)^2 := by
      simpa only [mul_pow, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (hg.lip y hy x hx) 2
    have h' := (hf.err _ hx' _ hy' t ht).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hf.hk) (by norm_num))
    apply (abs_sub_le _ _ _).trans ((add_le_add h h').trans_eq ?_)
    ring

end Bound

/-- The exact departure of a quadratic from its chord. -/
theorem quadratic_identity (A B C x y t : ℝ) :
    (A+B*chord x y t+C*(chord x y t)^2) -
      chord (A+B*x+C*x^2) (A+B*y+C*y^2) t = -(C*(t*(1-t))*(y-x)^2) := by
  unfold chord
  ring

theorem quadratic_err (A B C x y : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |(A+B*chord x y t+C*(chord x y t)^2) -
      chord (A+B*x+C*x^2) (A+B*y+C*y^2) t| ≤ 2 * |C| * (y-x)^2/8 := by
  rw [quadratic_identity, abs_neg, abs_mul, abs_mul, abs_pow, sq_abs]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (parameter_bound ht) (abs_nonneg C)) (sq_nonneg (y-x))).trans_eq
  ring

theorem quadratic_lip (A B C : ℝ) {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |(A+B*x+C*x^2) - (A+B*y+C*y^2)| ≤
      max |B+2*C*a| |B+2*C*b| * |x-y| := by
  have hm : (x+y)/2 ∈ Icc a b := ⟨by linarith only [hx.1,hy.1], by linarith only [hx.2,hy.2]⟩
  obtain ⟨t,ht,hmid⟩ := chord_param hm
  have he : B+C*(x+y) = chord (B+2*C*a) (B+2*C*b) t := by
    unfold chord at hmid ⊢
    linear_combination 2*C*hmid
  rw [show (A+B*x+C*x^2) - (A+B*y+C*y^2) = (B+C*(x+y))*(x-y) by ring, he, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_chord_le (le_max_left _ _) (le_max_right _ _) ht) (abs_nonneg _)

/-- Endpoint samples and the exact quadratic deviation control any interval. -/
theorem quadratic (A B C : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Bound (fun x => A+B*x+C*x^2) a b
      (max |A+B*a+C*a^2| |A+B*b+C*b^2| + |C| * (b-a)^2/4)
      (max |B+2*C*a| |B+2*C*b|) (2 * |C|) := by
  refine ⟨hab, by positivity, by positivity, by positivity, ?_,
    fun _ hx _ hy => quadratic_lip A B C hx hy, fun x _ y _ _ ht => quadratic_err A B C x y ht⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := chord_param hx
  let u := chord (A+B*a+C*a^2) (A+B*b+C*b^2) t
  have hu : |u| ≤ max |A+B*a+C*a^2| |A+B*b+C*b^2| :=
    abs_chord_le (le_max_left _ _) (le_max_right _ _) ht
  have he := quadratic_err A B C a b ht
  have h := add_le_add he hu
  apply le_trans _ (h.trans_eq (by ring))
  have h' := abs_sub_le (A+B*chord a b t+C*(chord a b t)^2) u 0
  rw [sub_zero, sub_zero] at h'
  exact h'

/-- A one-sided interpolation estimate and two endpoint comparisons suffice
when only an upper bound is needed. -/
theorem upper_of_chord {f : ℝ → ℝ} {a b x M E : ℝ} (hx : x ∈ Icc a b)
    (herr : ∀ t ∈ Icc (0 : ℝ) 1, f (chord a b t) - chord (f a) (f b) t ≤ E)
    (ha : f a ≤ M) (hb : f b ≤ M) : f x ≤ M+E := by
  obtain ⟨t,ht,rfl⟩ := chord_param hx
  linarith only [herr t ht, chord_le ha hb ht]

/-- Each coordinate contributes its own error. Interpolation on the two
horizontal edges followed by a vertical segment uses no mixed derivative. -/
theorem rectangle_upper_of_le {f : ℝ → ℝ → ℝ} {a b c d x y M E F : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (herrX : ∀ v ∈ Icc c d, ∀ t ∈ Icc (0 : ℝ) 1,
      f (chord a b t) v - chord (f a v) (f b v) t ≤ E)
    (herrY : ∀ u ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
      f u (chord c d t) - chord (f u c) (f u d) t ≤ F)
    (hac : f a c ≤ M) (had : f a d ≤ M) (hbc : f b c ≤ M) (hbd : f b d ≤ M) :
    f x y ≤ M + E + F := by
  have hcd := hy.1.trans hy.2
  exact upper_of_chord (f := f x) hy (herrY x hx)
    (upper_of_chord (f := fun u => f u c) hx (herrX c (left_mem_Icc.mpr hcd)) hac hbc)
    (upper_of_chord (f := fun u => f u d) hx (herrX d (right_mem_Icc.mpr hcd)) had hbd)

theorem rectangle_upper {f : ℝ → ℝ → ℝ} {a b c d x y M Kx Ky : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (herrX : ∀ v ∈ Icc c d, ∀ t ∈ Icc (0 : ℝ) 1,
      |f (chord a b t) v - chord (f a v) (f b v) t| ≤ Kx*(b-a)^2/8)
    (herrY : ∀ u ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
      |f u (chord c d t) - chord (f u c) (f u d) t| ≤ Ky*(d-c)^2/8)
    (hac : f a c ≤ M) (had : f a d ≤ M) (hbc : f b c ≤ M) (hbd : f b d ≤ M) :
    f x y ≤ M + Kx*(b-a)^2/8 + Ky*(d-c)^2/8 :=
  rectangle_upper_of_le hx hy
    (fun v hv t ht => (le_abs_self _).trans (herrX v hv t ht))
    (fun u hu t ht => (le_abs_self _).trans (herrY u hu t ht)) hac had hbc hbd

end LJChord

/- Controlling the sinc function and its derivatives -/

namespace LJSinc
open Filter MeasureTheory Real Set
open scoped Topology

/-- Two numerators that vanish to third and fifth order at zero. -/
noncomputable def M (x : ℝ) : ℝ := sin x - x * cos x
noncomputable def N (x : ℝ) : ℝ := (3 - x ^ 2) * sin x - 3 * x * cos x

theorem M_deriv (x : ℝ) : HasDerivAt M (x * sin x) x := by
  refine ((Real.hasDerivAt_sin x).sub
    ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv ?_
  ring

theorem N_deriv (x : ℝ) : HasDerivAt N (x * M x) x := by
  refine (((((hasDerivAt_id' x).fun_pow 2).const_sub 3).mul (Real.hasDerivAt_sin x)).sub
    (((hasDerivAt_id' x).const_mul 3).mul (Real.hasDerivAt_cos x))).congr_deriv ?_
  unfold M
  norm_num
  ring

theorem M_bound {x : ℝ} (hx : 0 ≤ x) : |M x| ≤ x ^ 3 / 3 := by
  have hc : Continuous (fun t : ℝ => t * sin t) := by fun_prop
  have hd : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
  have he : (∫ t in (0 : ℝ)..x, t * sin t) = M x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => M_deriv t)
      (hc.intervalIntegrable _ _)]
    simp [M]
  rw [← he]
  apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
  calc
    _ ≤ ∫ t in (0 : ℝ)..x, t ^ 2 := by
      apply intervalIntegral.integral_mono_on hx (hc.abs.intervalIntegrable _ _)
        (hd.intervalIntegrable _ _)
      intro t ht
      rw [abs_mul, abs_of_nonneg ht.1, sq]
      exact mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonneg ht.1] using
        (Real.abs_sin_le_abs (x := t))) ht.1
    _ = _ := by rw [integral_pow]; norm_num

theorem N_bound {x : ℝ} (hx : 0 ≤ x) : |N x| ≤ x ^ 5 / 15 := by
  have hc : Continuous (fun t : ℝ => t * M t) := by unfold M; fun_prop
  have hd : Continuous (fun t : ℝ => (1/3 : ℝ) * t ^ 4) := by fun_prop
  have he : (∫ t in (0 : ℝ)..x, t * M t) = N x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => N_deriv t)
      (hc.intervalIntegrable _ _)]
    simp [N]
  rw [← he]
  apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
  calc
    _ ≤ ∫ t in (0 : ℝ)..x, (1/3 : ℝ) * t ^ 4 := by
      apply intervalIntegral.integral_mono_on hx (hc.abs.intervalIntegrable _ _)
        (hd.intervalIntegrable _ _)
      intro t ht
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (M_bound ht.1) ht.1).trans_eq (by ring)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring

theorem N_bound_far (x : ℝ) : |N x| ≤ x ^ 2 + 3 := by
  let K := (3 - x ^ 2) * cos x + 3 * x * sin x
  have h : (N x) ^ 2 + K ^ 2 =
      ((3 - x ^ 2) ^ 2 + (3*x)^2) * (sin x ^ 2 + cos x ^ 2) := by
    unfold N K
    ring
  rw [sin_sq_add_cos_sq, mul_one] at h
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  linarith only [h, sq_nonneg K, sq_nonneg x]

noncomputable def wave (k s : ℝ) : ℝ := sinc (k * √s)
noncomputable def waveD (k s : ℝ) : ℝ := -(k^2 * M (k * √s)) / (2 * (k * √s)^3)
noncomputable def waveDD (k s : ℝ) : ℝ := k^4 * N (k * √s) / (4 * (k * √s)^5)

theorem scaled_sqrt_deriv {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (fun t => k * √t) (k ^ 2 / (2 * (k * √s))) s := by
  refine ((Real.hasDerivAt_sqrt hs.ne').const_mul k).congr_deriv ?_
  field_simp

theorem wave_deriv {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (wave k) (waveD k s) s := by
  have ht := scaled_sqrt_deriv hk hs
  have hpos : 0 < k * √s := by positivity
  refine ((ht.sin.div ht hpos.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold waveD M
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hs] with t ht'
    have hp : 0 < t := ht'
    exact sinc_of_ne_zero (by positivity : k * √t ≠ 0)

theorem waveD_deriv {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (waveD k) (waveDD k s) s := by
  have ht := scaled_sqrt_deriv hk hs
  have hm := (M_deriv (k * √s)).comp s ht
  refine ((((hm.const_mul (k^2)).neg).div ((ht.fun_pow 3).const_mul 2)
    (by positivity)).congr_deriv ?_)
  simp only [Function.comp_apply, waveDD, M, N]
  norm_num
  field_simp
  ring

theorem waveDD_bound {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    |waveDD k s| ≤ k ^ 4 / 60 := by
  have hp : 0 < k * √s := by positivity
  rw [waveDD, abs_div, abs_mul, abs_of_pos (by positivity : 0 < k^4),
    abs_of_pos (by positivity : 0 < 4 * (k * √s)^5)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (N_bound hp.le) (by positivity : 0 ≤ k^4))
    (by positivity)).trans_eq ?_
  field_simp
  ring

/-- A sharper bound for larger arguments. The squared Euclidean norm of
the two trigonometric coefficients avoids a separate term in s⁻². -/
theorem waveDD_far {k s b : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hb : 0 < b) (hbs : b ≤ k * √s) :
    |waveDD k s| ≤ k ^ 4 * (1 / (4 * b^3) + 3 / (4 * b^5)) := by
  let x := k * √s
  have hp : 0 < x := hb.trans_le hbs
  change |k^4 * N x / (4 * x^5)| ≤ _
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < k^4),
    abs_of_pos (by positivity : 0 < 4 * x^5)]
  calc
    _ ≤ k^4 * (x^2 + 3) / (4 * x^5) := by gcongr; exact N_bound_far x
    _ = k^4 * (1 / (4 * x^3) + 3 / (4 * x^5)) := by field_simp
    _ ≤ _ := by
      change b ≤ x at hbs
      gcongr

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H1.lean#L562-L595 (via LTS Wiki)
theorem interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a  ≤  b) (hM : 0  ≤  M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8  ≤ 
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        convert hd using 1 <;> first | rfl | (simp only [id_eq]; ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0  ≤  M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]

end LJSinc

/- Curvature of the rational force and energy functions -/

namespace LJCurve
open LJForce LJEnergy Filter Set
open scoped Topology

/-- Force times squared distance, as used for transverse dilations. -/
noncomputable def h (s : ℝ) : ℝ := s * C 1 s
noncomputable def CD (s : ℝ) : ℝ := 14/s^8 - 4/s^5
noncomputable def CDD (s : ℝ) : ℝ := 20/s^6 - 112/s^9
noncomputable def hD (s : ℝ) : ℝ := 12/s^7 - 3/s^4
noncomputable def hDD (s : ℝ) : ℝ := 12/s^5 - 84/s^8
noncomputable def scoreD (s : ℝ) : ℝ := 24/s^7 - 12/s^4
noncomputable def scoreDD (s : ℝ) : ℝ := 48/s^5 - 168/s^8

theorem C_expand (s : ℝ) : C 1 s = 1/s^4 - 2/s^7 := by
  by_cases hs : s = 0
  · simp [C, hs]
  unfold C
  field_simp
  ring

theorem h_expand (s : ℝ) : h s = 1/s^3 - 2/s^6 := by
  by_cases hs : s = 0
  · simp [h, hs]
  rw [h, C_expand]
  field_simp

theorem score_expand (s : ℝ) : score s = 4/s^3 - 4/s^6 := by
  rw [score, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one]

theorem fraction_deriv {s : ℝ} (hs : 0 < s) (c : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ => c/x^n) (-(c*n)/s^(n+1)) s := by
  cases n with
  | zero => simpa using (hasDerivAt_const s c)
  | succ n =>
    refine ((hasDerivAt_const s c).div ((hasDerivAt_id' s).fun_pow (n+1))
      (by positivity)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, pow_succ, mul_one, zero_mul, zero_sub]
    field_simp

theorem C_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt (C 1) (CD s) s := by
  rw [show C 1 = fun x => 1/x^4 - 2/x^7 by funext x; exact C_expand x]
  refine ((fraction_deriv hs 1 4).fun_sub (fraction_deriv hs 2 7)).congr_deriv ?_
  norm_num [CD]
  ring

theorem CD_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt CD (CDD s) s := by
  refine ((fraction_deriv hs 14 8).fun_sub (fraction_deriv hs 4 5)).congr_deriv ?_
  norm_num [CDD]
  ring

theorem h_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt h (hD s) s := by
  rw [show h = fun x => 1/x^3 - 2/x^6 by funext x; exact h_expand x]
  refine ((fraction_deriv hs 1 3).fun_sub (fraction_deriv hs 2 6)).congr_deriv ?_
  norm_num [hD]
  ring

theorem hD_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt hD (hDD s) s := by
  refine ((fraction_deriv hs 12 7).fun_sub (fraction_deriv hs 3 4)).congr_deriv ?_
  norm_num [hDD]
  ring

theorem score_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt score (scoreD s) s := by
  rw [show score = fun x => 4/x^3 - 4/x^6 by funext x; exact score_expand x]
  refine ((fraction_deriv hs 4 3).fun_sub (fraction_deriv hs 4 6)).congr_deriv ?_
  norm_num [scoreD]
  ring

theorem scoreD_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt scoreD (scoreDD s) s := by
  refine ((fraction_deriv hs 24 7).fun_sub (fraction_deriv hs 12 4)).congr_deriv ?_
  norm_num [scoreDD]
  ring

/-- For both signs, retain cancellation between the inverse powers. The
positive branch uses an upper bound on A - B/s³. On a finite interval
this can use its actual value at the right endpoint. -/
theorem diff_bound {a s A B D : ℝ} (n : ℕ) (ha : 0 < a) (has : a ≤ s)
    (hA : 0 ≤ A) (hD : A - B/s^3 ≤ D) :
    |A/s^n - B/s^(n+3)| ≤ max (D/a^n) ((B-A*a^3)/a^(n+3)) := by
  have hs := ha.trans_le has
  rcases le_total (A/s^n) (B/s^(n+3)) with hle | hge
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    apply le_max_of_le_right
    have he : B/s^(n+3) - A/s^n = (B-A*s^3)/s^(n+3) := by
      rw [pow_add]
      field_simp
    have hnum : 0 ≤ B-A*s^3 := by
      have hh := sub_nonneg.mpr hle
      rw [he] at hh
      simpa only [zero_mul] using (le_div_iff₀ (pow_pos hs _)).mp hh
    rw [he]
    apply (div_le_div_of_nonneg_left hnum (pow_pos ha _) (pow_le_pow_left₀ ha.le has _)).trans
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le has 3) hA) _)
      (pow_nonneg ha.le _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    apply le_max_of_le_left
    have he : A/s^n - B/s^(n+3) = (A-B/s^3)/s^n := by
      rw [pow_add]
      field_simp
    have hnum : 0 ≤ A-B/s^3 := by
      have hh := sub_nonneg.mpr hge
      rw [he] at hh
      simpa only [zero_mul] using (le_div_iff₀ (pow_pos hs _)).mp hh
    rw [he]
    apply (div_le_div_of_nonneg_left hnum (pow_pos ha _) (pow_le_pow_left₀ ha.le has _)).trans
    exact div_le_div_of_nonneg_right hD (pow_nonneg ha.le _)

theorem diff_far {a s A B : ℝ} (n : ℕ) (ha : 0 < a) (has : a ≤ s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |A/s^n - B/s^(n+3)| ≤ max (A/a^n) ((B-A*a^3)/a^(n+3)) :=
  diff_bound n ha has hA (sub_le_self _ (div_nonneg hB (pow_nonneg (ha.trans_le has).le 3)))

theorem score_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ score s := by
  have hs0 := zero_lt_one.trans_le hs
  rw [score_expand]
  field_simp
  linarith only [one_le_pow₀ hs (n:=3)]

theorem score_bound {s : ℝ} (hs : 1 ≤ s) : |score s| ≤ 1 := by
  have hs0 := zero_lt_one.trans_le hs
  rw [abs_of_nonneg (score_nonneg hs), score_expand]
  field_simp
  linear_combination sq_nonneg (s^3-2)

theorem score_far {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s) :
    |score s| ≤ min 1 (4/a^3) := by
  have ha0 := zero_lt_one.trans_le ha
  have hs0 := ha0.trans_le has
  apply le_min (score_bound (ha.trans has))
  rw [abs_of_nonneg (score_nonneg (ha.trans has)), score_expand]
  exact (sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos ha0 _) (pow_le_pow_left₀ ha0.le has _))

theorem force_decay {a s : ℝ} (n : ℕ) (ha : 1 ≤ a) (has : a ≤ s) :
    |1/s^n - 2/s^(n+3)| ≤ 1/a^n := by
  have ha0 := zero_lt_one.trans_le ha
  refine (diff_far n ha0 has (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 2)).trans (max_le le_rfl ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  linear_combination 2 * mul_nonneg (sub_nonneg.mpr (one_le_pow₀ ha (n:=3))) (pow_nonneg ha0.le n)

theorem C_far {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s) :
    |C 1 s| ≤ 1/a^4 := by
  rw [C_expand]
  exact force_decay 4 ha has

theorem h_far {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s) :
    |h s| ≤ 1/a^3 := by
  rw [h_expand]
  exact force_decay 3 ha has

/-- Transfer pointwise derivative estimates to differences on a convex interval. -/
theorem difference_of_bound {f f₁ : ℝ → ℝ} {I : Set ℝ} {x y M : ℝ}
    (hI : Convex ℝ I) (hx : x ∈ I) (hy : y ∈ I)
    (hd : ∀ s ∈ I, HasDerivAt f (f₁ s) s) (hM : ∀ s ∈ I, |f₁ s| ≤ M) :
    |f x - f y| ≤ M * |x-y| := by
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f₁)
    (C := M) (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => by simpa only [Real.norm_eq_abs] using hM s hs) hy hx
  simpa only [Real.norm_eq_abs] using h

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H1.lean#L562-L595 (via LTS Wiki)
/-- The same chord estimate used for sinc, applied on an interval bounded
away from the singularity at zero. -/
theorem interpolation_of_bound {f f₁ f₂ : ℝ → ℝ} {a b M t : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M) (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ {x : ℝ}, 0 < x → HasDerivAt f (f₁ x) x)
    (hdd : ∀ {x : ℝ}, 0 < x → HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ s ∈ Ioo a b, |f₂ s| ≤ M) :
    |f ((1 - t) * a + t * b) - ((1 - t) * f a + t * f b)| ≤ M * (b - a)^2 / 8 := by
  have ha0 := zero_lt_one.trans_le ha
  have h₀ : ContinuousOn f (Icc a b) :=
    fun _ hx => (hd (ha0.trans_le hx.1)).continuousAt.continuousWithinAt
  have h₁ (s) (hs : s ∈ Ioo a b) : HasDerivAt f (f₁ s) s := hd (ha0.trans hs.1)
  have h₂ (s) (hs : s ∈ Ioo a b) : HasDerivAt f₁ (f₂ s) s := hdd (ha0.trans hs.1)
  have hl := LJSinc.interpolation_lower_bound f f₁ f₂ a b M t hab hM ht h₀ h₁ h₂
    (fun s hs => (abs_le.mp (hbound s hs)).2)
  have hu := LJSinc.interpolation_lower_bound (-f) (-f₁) (-f₂) a b M t hab hM ht h₀.neg
    (fun s hs => (h₁ s hs).neg) (fun s hs => (h₂ s hs).neg)
    (fun s hs => neg_le.mp (abs_le.mp (hbound s hs)).1)
  simp only [Pi.neg_apply] at hu
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

end LJCurve

/- Rational enclosures of the sinc function -/

namespace LJSinc
open MeasureTheory Real

noncomputable def poly (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * s ^ i / (Nat.factorial (2 * i + 1) : ℝ)

noncomputable def term (i : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)

noncomputable def partialSin (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), term i x

theorem term_integral (i : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, (x - t) * term i t) = - term (i + 1) x := by
  let n := 2 * i + 1
  have hr (t : ℝ) : (x - t) * term i t =
      ((-1 : ℝ) ^ i / (n.factorial : ℝ)) * (x * t ^ n - t ^ (n + 1)) := by
    change (x - t) * ((-1) ^ i * t ^ n / (n.factorial : ℝ)) = _
    rw [pow_succ]
    ring
  have hf : Continuous (fun t : ℝ => x * t ^ n) := by fun_prop
  have hg : Continuous (fun t : ℝ => t ^ (n + 1)) := by fun_prop
  simp_rw [hr]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, zero_pow (Nat.succ_ne_zero n),
    zero_pow (Nat.succ_ne_zero (n+1)), term, show 2*(i+1)+1 = n+1+1 by unfold n; omega,
    Nat.factorial_succ (n+1), Nat.factorial_succ n, pow_succ (-1 : ℝ) i,
    pow_succ x (n+1)]
  have hpos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  push_cast
  field_simp
  ring

theorem partialSin_step (n : ℕ) (x : ℝ) :
    partialSin (n+1) x = x - ∫ t in (0 : ℝ)..x, (x - t) * partialSin n t := by
  have hc (i : ℕ) : Continuous (fun t : ℝ => (x - t) * term i t) := by
    unfold term
    fun_prop
  unfold partialSin
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _),
    Finset.sum_range_succ' (fun i => term i x) (n+1)]
  simp_rw [term_integral, Finset.sum_neg_distrib]
  have hzero : term 0 x = x := by simp [term]
  rw [hzero]
  ring

theorem sin_integral (x : ℝ) :
    sin x = x - ∫ t in (0 : ℝ)..x, (x - t) * sin t := by
  have hd (t : ℝ) : HasDerivAt (fun y => -((x - y) * cos y + sin y)) ((x - t) * sin t) t := by
    refine ((((hasDerivAt_id' t).const_sub x).mul (Real.hasDerivAt_cos t)).add
      (Real.hasDerivAt_sin t)).neg.congr_deriv ?_
    ring
  have hc : Continuous (fun y => (x - y) * sin y) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp

/-- The two successive Taylor polynomials bound sine on the whole positive half-line.
Twice integrating against the positive kernel (x - t) reverses each inequality. -/
theorem partialSin_bounds (n : ℕ) :
    (∀ x : ℝ, 0 ≤ x → sin x ≤ partialSin (2*n) x) ∧
    (∀ x : ℝ, 0 ≤ x → partialSin (2*n+1) x ≤ sin x) := by
  have hmono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ x, 0 ≤ x → f x ≤ g x) {x : ℝ} (hx : 0 ≤ x) :
      x - (∫ t in (0 : ℝ)..x, (x - t) * g t) ≤
        x - (∫ t in (0 : ℝ)..x, (x - t) * f t) := by
    have hi (u : ℝ → ℝ) (hu : Continuous u) : Continuous (fun t => (x - t) * u t) :=
      (continuous_const.sub continuous_id).mul hu
    apply sub_le_sub_left
    exact intervalIntegral.integral_mono_on hx ((hi f hf).intervalIntegrable _ _)
      ((hi g hg).intervalIntegrable _ _) fun t ht =>
        mul_le_mul_of_nonneg_left (hfg t ht.1) (sub_nonneg.mpr ht.2)
  have hc (m : ℕ) : Continuous (partialSin m) := by unfold partialSin term; fun_prop
  have hup (m : ℕ) (hh : ∀ x, 0 ≤ x → sin x ≤ partialSin m x) :
      ∀ x, 0 ≤ x → partialSin (m+1) x ≤ sin x := by
    intro x hx
    rw [partialSin_step, sin_integral x]
    exact hmono continuous_sin (hc m) hh hx
  have hlo (m : ℕ) (hh : ∀ x, 0 ≤ x → partialSin m x ≤ sin x) :
      ∀ x, 0 ≤ x → sin x ≤ partialSin (m+1) x := by
    intro x hx
    rw [partialSin_step, sin_integral x]
    exact hmono (hc m) continuous_sin hh hx
  induction n with
  | zero =>
    have h0 : ∀ x, 0 ≤ x → sin x ≤ partialSin 0 x :=
      fun x hx => by simpa [partialSin, term] using Real.sin_le hx
    exact ⟨h0, hup 0 h0⟩
  | succ n ih =>
    have h1 : ∀ x, 0 ≤ x → sin x ≤ partialSin (2 * (n + 1)) x := by
      rw [show 2 * (n + 1) = 2*n+1+1 by omega]
      exact hlo _ ih.2
    exact ⟨h1, hup _ h1⟩

theorem partialSin_poly (n : ℕ) (x : ℝ) :
    partialSin n x = x * poly n (x ^ 2) := by
  unfold partialSin poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term, pow_succ, pow_mul]
  ring

/-- A global alternating upper bound and an explicit bound on the error. -/
theorem sinc_bounds (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    sinc x ≤ poly (2*n) (x ^ 2) ∧
    poly (2*n) (x ^ 2) - sinc x ≤
      (x ^ 2) ^ (2*n+1) / (Nat.factorial (2*(2*n+1)+1) : ℝ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · have hz (m : ℕ) : poly m 0 = 1 := by
      unfold poly
      rw [Finset.sum_range_succ']
      simp
    simp [hz]
  have h1 := (partialSin_bounds n).1 x hpos.le
  have h2 := (partialSin_bounds n).2 x hpos.le
  rw [partialSin_poly] at h1 h2
  rw [sinc_of_ne_zero hpos.ne']
  refine ⟨(div_le_iff₀' hpos).mpr h1, ?_⟩
  have hn : (-1 : ℝ) ^ (2*n+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have he : poly (2*n+1) (x ^ 2) = poly (2*n) (x ^ 2) -
      (x ^ 2) ^ (2*n+1) / (Nat.factorial (2*(2*n+1)+1) : ℝ) := by
    unfold poly
    rw [Finset.sum_range_succ, hn]
    ring
  rw [he] at h2
  exact (sub_le_comm).mpr ((le_div_iff₀' hpos).mpr h2)

theorem sinc_tail {x b : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    |sinc x| ≤ b⁻¹ := by
  have hp : 0 < x := hb.trans_le hx
  rw [sinc_of_ne_zero hp.ne', abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (abs_sin_le_one x) hp.le).trans
    ((one_div_le_one_div_of_le hb hx).trans_eq (one_div b))

theorem sinc_sq_tail {k s b : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hb : 0 < b)
    (hx : b ^ 2 ≤ k ^ 2 * s) : |sinc (k * √s)| ≤ b⁻¹ := by
  apply sinc_tail hb
  apply (sq_le_sq₀ hb.le (by positivity)).mp
  rwa [mul_pow, Real.sq_sqrt hs]

end LJSinc

namespace LJSinc
open Real

/-- Numerator of one plus the upper Taylor polynomial at a/b, with
denominator b^(2n) (4n+1)!. The shift keeps all intermediate values nonnegative. -/
def num (a b : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 =>
    ((num a b n * b * (4*n+2) * (4*n+3)) * b * (4*n+4) * (4*n+5)
    + a^(2*n+2)) - a^(2*n+1) * b * (4*n+4) * (4*n+5)

def den (b n : ℕ) : ℕ := b ^ (2*n) * (4*n+1).factorial

/-- Integer approximation to Q·(1 + sinc(√(a/b))). -/
def table (Q n a b : ℕ) : ℕ := Q * num a b n / den b n

theorem poly_step (x : ℝ) (n : ℕ) :
    poly (2*(n+1)) x = poly (2*n) x -
      x^(2*n+1) / ((4*n+3).factorial : ℝ) +
      x^(2*n+2) / ((4*n+5).factorial : ℝ) := by
  have h1 : (-1 : ℝ)^(2*n+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h2 : (-1 : ℝ)^(2*n+2) = 1 := by rw [pow_succ, h1]; norm_num
  unfold poly
  rw [show 2*(n+1) = 2*n+2 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ (n := 2*n+1), h1, h2,
    show 2*(2*n+1)+1 = 4*n+3 by omega, show 2*(2*n+2)+1 = 4*n+5 by omega]
  ring

theorem den_pos {b : ℕ} (hb : 0 < b) (n : ℕ) : 0 < den b n :=
  Nat.mul_pos (pow_pos hb _) (Nat.factorial_pos _)

theorem num_eq (a b : ℕ) (hb : 0 < b) (n : ℕ) :
    (num a b n : ℝ) = den b n * (1 + poly (2*n) ((a:ℝ)/b)) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  induction n with
  | zero => norm_num [num, den, poly]
  | succ n ih =>
    let A := ((num a b n * b * (4*n+2) * (4*n+3)) * b * (4*n+4) * (4*n+5) + a^(2*n+2))
    let B := a^(2*n+1) * b * (4*n+4) * (4*n+5)
    have eq : (A : ℝ) - (B : ℝ) = den b (n+1) * (1 + poly (2*(n+1)) ((a:ℝ)/b)) := by
      unfold A B
      push_cast
      rw [ih, poly_step]
      unfold den
      rw [show 4*(n+1)+1 = 4*n+5 by omega, Nat.factorial_succ (4*n+4),
        Nat.factorial_succ (4*n+3), Nat.factorial_succ (4*n+2), Nat.factorial_succ (4*n+1),
        show 2*(n+1) = 2*n+2 by omega, div_pow, div_pow]
      have hfact : 0 < ((4*n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      push_cast
      field_simp
      ring
    have hn : 0 ≤ 1 + poly (2*(n+1)) ((a:ℝ)/b) := by
      have hx : 0 ≤ (a:ℝ)/b := by positivity
      have h := (sinc_bounds (n+1) √((a:ℝ)/b) (sqrt_nonneg _)).1
      rw [sq_sqrt hx] at h
      linarith only [h, neg_one_le_sinc √((a:ℝ)/b)]
    have hle : (B:ℝ) ≤ (A:ℝ) := by
      rw [← sub_nonneg, eq]
      exact mul_nonneg (Nat.cast_nonneg _) hn
    change ((A - B : ℕ) : ℝ) = _
    rw [Nat.cast_sub (by exact_mod_cast hle : B ≤ A)]
    exact eq

/-- The integer division places the true sinc value within one unit of
the tabulated value when the alternating remainder is at most one unit. -/
theorem table_bound {Q n a b B : ℕ} (hQ : 0 < Q) (hb : 0 < b)
    (ha : a ≤ B * b) (hB : Q * B^(2*n+1) ≤ (2*(2*n+1)+1).factorial) :
    |sinc √((a:ℝ)/b) - ((table Q n a b : ℝ) / Q - 1)| ≤ 1 / (Q : ℝ) := by
  let z : ℝ := (a:ℝ)/b
  let p := poly (2*n) z
  let d := den b n
  let u := table Q n a b
  have hd : 0 < (d : ℝ) := by exact_mod_cast den_pos hb n
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hpos : 0 < (b : ℝ) := by exact_mod_cast hb
  have hlo : (u:ℝ) ≤ (Q:ℝ) * (1 + p) := by
    apply le_of_mul_le_mul_right _ hd
    have h : u * d ≤ Q * num a b n := Nat.div_mul_le_self _ _
    have h' : (u:ℝ) * d ≤ (Q:ℝ) * num a b n := by exact_mod_cast h
    rw [num_eq a b hb n] at h'
    exact h'.trans_eq (by unfold p d z; ring)
  have hhi : (Q:ℝ) * (1 + p) < u + 1 := by
    apply lt_of_mul_lt_mul_left _ hd.le
    have h : Q * num a b n < d * (u + 1) := Nat.lt_mul_div_succ _ (den_pos hb n)
    have h' : (Q:ℝ) * num a b n < d * ((u:ℝ) + 1) := by exact_mod_cast h
    rw [num_eq a b hb n] at h'
    exact lt_of_eq_of_lt (by unfold p d z; ring) h'
  have hz : 0 ≤ z := by unfold z; positivity
  have hp : z ≤ B := by
    apply (div_le_iff₀ hpos).mpr
    exact_mod_cast ha
  have he := sinc_bounds n (√z) (sqrt_nonneg z)
  rw [sq_sqrt hz] at he
  have hf : 0 < ((2*(2*n+1)+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have herr : p - sinc √z ≤ 1 / (Q:ℝ) := by
    refine he.2.trans ((div_le_div_iff₀ hf hq).mpr ?_)
    rw [one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hp _) hq.le).trans
      (by exact_mod_cast hB)
  have hs : sinc √z ≤ p := he.1
  change |sinc √z - ((u : ℝ) / Q - 1)| ≤ 1 / (Q:ℝ)
  rw [le_div_iff₀ hq] at herr
  rw [abs_le]
  constructor
  · field_simp
    linarith only [hhi, mul_le_mul_of_nonneg_left hs hq.le, hlo, herr]
  · field_simp
    linarith only [hhi, mul_le_mul_of_nonneg_left hs hq.le, hlo, herr]

/-- Evaluate a knot i/M with frequency r/d using only natural arithmetic. -/
def knot (Q n r d M i : ℕ) : ℕ := table Q n (r^2 * i) (d^2 * M)

theorem knot_bound {Q n r d M i B : ℕ} (hQ : 0 < Q) (hd : 0 < d) (hM : 0 < M)
    (hi : r^2 * i ≤ B * (d^2 * M)) (hB : Q * B^(2*n+1) ≤ (2*(2*n+1)+1).factorial) :
    |sinc (((r:ℝ)/d) * √((i:ℝ)/M)) - ((knot Q n r d M i : ℝ) / Q - 1)| ≤ 1 / (Q : ℝ) := by
  have h := table_bound hQ (by positivity : 0 < d^2 * M) hi hB
  rw [show ((↑(r^2 * i) : ℝ) / ↑(d^2 * M)) = ((r:ℝ)/d)^2 * ((i:ℝ)/M) by
    push_cast; rw [div_pow, div_mul_div_comm], sqrt_mul (sq_nonneg _),
    sqrt_sq (by positivity : 0 ≤ (r:ℝ)/d)] at h
  exact h

end LJSinc

namespace LJSinc
open Real Set

theorem waveD_bound {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    |waveD k s| ≤ k ^ 2 / 6 := by
  have hp : 0 < k * √s := by positivity
  rw [waveD, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < k^2),
    abs_of_pos (by positivity : 0 < 2 * (k * √s)^3)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (M_bound hp.le) (by positivity : 0 ≤ k^2))
    (by positivity)).trans_eq ?_
  field_simp
  ring

theorem waveD_far {k s b : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hb : 0 < b) (hbs : b ≤ k * √s) :
    |waveD k s| ≤ k ^ 2 * (1 / (2 * b^2) + 1 / (2 * b^3)) := by
  let x := k * √s
  have hp : 0 < x := hb.trans_le hbs
  have hM : |M x| ≤ x + 1 := by
    have h : |x * cos x| ≤ x := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_of_le_one_right hp.le (abs_cos_le_one x)
    exact (abs_sub _ _).trans (by linarith only [abs_sin_le_one x, h])
  change |-(k^2 * M x) / (2 * x^3)| ≤ _
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < k^2),
    abs_of_pos (by positivity : 0 < 2 * x^3)]
  calc
    _ ≤ k^2 * (x + 1) / (2 * x^3) := by gcongr
    _ = k^2 * (1 / (2 * x^2) + 1 / (2 * x^3)) := by field_simp
    _ ≤ _ := by
      change b ≤ x at hbs
      gcongr

end LJSinc

namespace LJSinc
open MeasureTheory Real Set LJChord

/-- A closed-interval certificate only needs derivatives in the open interval. -/
theorem chord_of_derivatives {f f₁ f₂ : ℝ → ℝ} {a b U L K : ℝ} (hab : a ≤ b)
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hK : 0 ≤ K) (hc : ContinuousOn f (Icc a b))
    (h₁ : ∀ s ∈ Ioo a b, HasDerivAt f (f₁ s) s)
    (h₂ : ∀ s ∈ Ioo a b, HasDerivAt f₁ (f₂ s) s)
    (hm : ∀ s ∈ Icc a b, |f s| ≤ U)
    (hl : ∀ s ∈ Ioo a b, |f₁ s| ≤ L) (hk : ∀ s ∈ Ioo a b, |f₂ s| ≤ K) :
    Bound f a b U L K := by
  have hsub {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  have lip {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |f y - f x| ≤ L * |y-x| := by
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f f₁ hxy
      (hc.mono (Icc_subset_Icc hx.1 hy.2)) (fun _ ht => h₁ _ (hsub hx hy ht))
    have h := hl _ (hsub hx hy hs)
    rwa [he, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy.ne'))] at h
  have err {x y t : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hxy : x ≤ y) (ht : t ∈ Icc (0 : ℝ) 1) :
      |f (chord x y t) - chord (f x) (f y) t| ≤ K * (y-x)^2 / 8 := by
    have hc' := hc.mono (Icc_subset_Icc hx.1 hy.2)
    have hd := interpolation_lower_bound f f₁ f₂ x y K t hxy hK ht hc'
      (fun _ hs => h₁ _ (hsub hx hy hs)) (fun _ hs => h₂ _ (hsub hx hy hs))
      (fun _ hs => (abs_le.mp (hk _ (hsub hx hy hs))).2)
    have hu := interpolation_lower_bound (-f) (-f₁) (-f₂) x y K t hxy hK ht hc'.neg
      (fun _ hs => (h₁ _ (hsub hx hy hs)).neg) (fun _ hs => (h₂ _ (hsub hx hy hs)).neg)
      (fun _ hs => neg_le.mp (abs_le.mp (hk _ (hsub hx hy hs))).1)
    simp only [Pi.neg_apply] at hu
    unfold chord
    exact abs_le.mpr ⟨by linarith only [hd], by linarith only [hu]⟩
  refine ⟨hab, hU, hL, hK, hm, ?_, ?_⟩
  · intro x hx y hy
    rcases le_total y x with h | h
    · exact lip hy hx h
    · rw [abs_sub_comm, abs_sub_comm x]
      exact lip hx hy h
  · intro x hx y hy t ht
    rcases le_total x y with h | h
    · exact err hx hy h ht
    · rw [chord_comm x y, chord_comm (f x) (f y), ← neg_sub x y, neg_sq]
      exact err hy hx h ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

end LJSinc

/- Fixed-point arithmetic and its real interpretation -/

namespace LJMesh

/-- Coefficients are signed integers. Only the input is on a grid. -/
structure Poly where
  a : ℤ
  b : ℤ
  c : ℤ

noncomputable def Poly.atR (p : Poly) (x : ℝ) : ℝ :=
  p.a + p.b * x + p.c * x^2

noncomputable def Poly.slope (p : Poly) (x : ℝ) : ℝ :=
  p.b + 2 * p.c * x

/-- The grid uses 4096 subdivisions per unit on the axis, and its
square as denominator in the second coordinate. -/
def R : ℕ := 4096
def R2 : ℕ := Nat.mul R R
noncomputable def axis (x : ℕ) : ℝ := (x : ℝ) / R
noncomputable def rad (y : ℕ) : ℝ := (y : ℝ) / R2

theorem Rpos : 0 < (R:ℝ) := by norm_num [R]
theorem R2pos : 0 < (R2:ℝ) := by norm_num [R2, R, Nat.mul_eq]
theorem R2eq : (R2:ℝ) = (R:ℝ)^2 := by
  change (((R * R : ℕ) : ℝ)) = (R:ℝ)^2
  rw [Nat.cast_mul, sq]

theorem axis_mono : Monotone axis := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) Rpos.le
theorem rad_mono : Monotone rad := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) R2pos.le

/-- Positive and negative contributions in Horner form. -/
def half (x a b c : ℕ) : ℕ :=
  Nat.add (Nat.mul a R2) (Nat.mul x (Nat.add (Nat.mul b R) (Nat.mul c x)))

def Poly.plus (p : Poly) (x : ℕ) : ℕ := half x p.a.toNat p.b.toNat p.c.toNat
def Poly.minus (p : Poly) (x : ℕ) : ℕ := half x (-p.a).toNat (-p.b).toNat (-p.c).toNat

def Poly.dplus (p : Poly) (x : ℕ) : ℕ :=
  Nat.add (Nat.mul p.b.toNat R) (Nat.mul (Nat.mul 2 p.c.toNat) x)
def Poly.dminus (p : Poly) (x : ℕ) : ℕ :=
  Nat.add (Nat.mul (-p.b).toNat R) (Nat.mul (Nat.mul 2 (-p.c).toNat) x)

theorem int_split (z : ℤ) : (z.toNat:ℝ) - ((-z).toNat:ℝ) = (z:ℝ) := by
  have h : (z.toNat:ℤ) - ((-z).toNat:ℤ) = z := by omega
  exact_mod_cast h

theorem half_real (x a b c : ℕ) : (half x a b c:ℝ) =
    a * (R:ℝ)^2 + x * (b * (R:ℝ) + c * (x:ℝ)) := by
  change ((↑(a * R2 + x * (b * R + c * x)) : ℝ)) = _
  push_cast
  rw [R2eq]

theorem Poly.eval_eq (p : Poly) (x : ℕ) :
    (p.plus x:ℝ) - (p.minus x:ℝ) = R2 * p.atR (axis x) := by
  have hr := Rpos
  rw [plus, minus, half_real, half_real, atR, axis, R2eq, ← int_split p.a,
    ← int_split p.b, ← int_split p.c]
  field_simp
  ring

theorem Poly.slope_eq (p : Poly) (x : ℕ) :
    (p.dplus x:ℝ) - (p.dminus x:ℝ) = R * p.slope (axis x) := by
  have hr := Rpos
  change (↑(p.b.toNat * R + 2 * p.c.toNat * x) : ℝ) -
    ↑((-p.b).toNat * R + 2 * (-p.c).toNat * x) = _
  push_cast
  rw [slope, axis, ← int_split p.b, ← int_split p.c]
  field_simp
  ring

end LJMesh

namespace LJMesh
open LJForce LJEnergy LJCurve LJSinc

/-- All arguments are on a grid with denominator T. Q is the precision
used for enclosing the transcendental and rational function values. -/
def T : ℕ := Nat.mul 4 R2
def Q : ℕ := 10000000

theorem Tpos : 0 < (T:ℝ) := by
  exact_mod_cast (show 0 < T by decide)
theorem Qpos : 0 < (Q:ℝ) := by
  exact_mod_cast (show 0 < Q by decide)

def invLo (j c n : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul Q c) (Nat.pow T n)) (Nat.pow j n)
def invHi (j c n : ℕ) := Nat.add (invLo j c n) 1

theorem inv_bounds (j c n : ℕ) (hj : 0 < j) :
    (invLo j c n : ℝ) ≤ Q * (c / ((j:ℝ)/T)^n) ∧
    Q * (c / ((j:ℝ)/T)^n) ≤ (invLo j c n : ℝ) + 1 := by
  have hp := Tpos
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hjn := pow_pos hj' n
  let m := Q*c*T^n
  have eq : Q * (c / ((j:ℝ)/T)^n) = m / (j:ℝ)^n := by
    unfold m
    push_cast
    rw [div_pow, div_div_eq_mul_div]
    ring
  rw [eq, le_div_iff₀ hjn, div_le_iff₀ hjn]
  constructor
  · have h : invLo j c n * j^n ≤ m := Nat.div_mul_le_self _ _
    exact_mod_cast h
  · have h : m ≤ (invLo j c n + 1) * j^n := by
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ m (pow_pos hj n)).le
    exact_mod_cast h

theorem inv_upper (j c n : ℕ) (hj : 0 < j) :
    c / ((j:ℝ)/T)^n ≤ (invHi j c n:ℝ) / Q := by
  rw [le_div_iff₀ Qpos, mul_comm]
  change _ ≤ (↑(invLo j c n + 1) : ℝ)
  push_cast
  exact (inv_bounds j c n hj).2

theorem inv_diff (j c n d m : ℕ) (hj : 0 < j) :
    |Q * (c / ((j:ℝ)/T)^n - d / ((j:ℝ)/T)^m) -
      ((invLo j c n:ℝ) - (invLo j d m:ℝ))| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := inv_bounds j c n hj
  obtain ⟨h₃,h₄⟩ := inv_bounds j d m hj
  rw [mul_sub]
  exact abs_le.mpr ⟨by linarith only [h₁,h₄], by linarith only [h₂,h₃]⟩


end LJMesh
namespace LJSinc
def gain (b n : Nat) : Nat :=
  let t := Nat.add 2 (Nat.mul 4 n)
  Nat.mul (Nat.mul (Nat.mul b b) (Nat.mul t (Nat.add t 1)))
    (Nat.mul (Nat.add t 2) (Nat.add t 3))
def fee (b n : Nat) : Nat :=
  let t := Nat.add 4 (Nat.mul 4 n)
  Nat.mul b (Nat.mul t (Nat.add t 1))
def numFast (a b : Nat) : Nat → Nat
  | 0 => 2
  | n+1 =>
    let p := Nat.pow a (Nat.add (Nat.mul 2 n) 1)
    Nat.sub (Nat.add (Nat.mul (numFast a b n) (gain b n)) (Nat.mul p a))
      (Nat.mul p (fee b n))
def fact : Nat → Nat
| 0 => 1
| n+1 => Nat.mul (Nat.succ n) (fact n)
def knotFast (Q n r d M i : Nat) : Nat :=
  let b := Nat.mul (Nat.mul d d) M
  let a := Nat.mul (Nat.mul r r) i
  let den := Nat.mul (Nat.pow b (Nat.mul 2 n)) (fact (Nat.add (Nat.mul 4 n) 1))
  Nat.div (Nat.mul Q (numFast a b n)) den

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fact, Nat.factorial_succ, ih]
    rfl

theorem numFast_eq (a b n : ℕ) : numFast a b n = num a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numFast, num, ih]
    change num a b n * (b*b*((2+4*n)*(2+4*n+1))*((2+4*n+2)*(2+4*n+3))) +
      (a^(2*n+1))*a - a^(2*n+1)*(b*((4+4*n)*(4+4*n+1))) = _
    rw [show 2*n+2 = 2*n+1+1 by omega, pow_succ a (2*n+1)]
    congr 1 <;> ring

theorem knotFast_eq (Q n r d M i : ℕ) : knotFast Q n r d M i = knot Q n r d M i := by
  unfold knotFast knot table den
  rw [← numFast_eq, ← fact_eq, sq r, sq d]
  rfl

end LJSinc

namespace LJMesh
open LJForce LJEnergy LJCurve LJSinc

theorem ble_nat {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := Nat.le_of_ble_eq_true h

/-- Shorter series suffice for the arguments closest to the origin. -/
def tabL (j : ℕ) : ℕ :=
  if Nat.ble j (Nat.mul 8 T) then knot Q 8 30 10 T j
  else if Nat.ble j (Nat.mul 32 T) then knot Q 14 30 10 T j
  else if Nat.ble j (Nat.mul 80 T) then knot Q 20 30 10 T j
  else knot Q 36 30 10 T j

theorem tabL_error (j : ℕ) (hj : j ≤ 280*T) :
    |(Q:ℝ)*wave (30/10) (j/T) - ((tabL j:ℝ)-Q)| ≤ 1 := by
  have bounded (n m : ℕ) (h : j ≤ m*T)
      (hf : Q * (9*m)^(2*n+1) ≤ (2*(2*n+1)+1).factorial) :
      |(Q:ℝ)*wave (30/10) (j/T) - ((knot Q n 30 10 T j:ℝ)-Q)| ≤ 1 := by
    have h₁ : 30^2 * j ≤ 9*m*(10^2 * T) := by
      calc
        _ ≤ 30^2*(m*T) := Nat.mul_le_mul_left _ h
        _ ≤ 900*(m*T) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    have h₂ := knot_bound (show 0 < Q by decide) (by decide : 0 < 10)
      (show 0 < T by decide) h₁ hf
    have hq := Qpos
    push_cast at h₂
    unfold wave
    rw [le_div_iff₀ hq] at h₂
    refine le_trans (le_of_eq ?_) h₂
    rw [show (Q:ℝ)*Real.sinc (30/10 * Real.sqrt ((j:ℝ)/T)) -
        ((knot Q n 30 10 T j:ℝ)-Q) =
      (Real.sinc (30/10 * Real.sqrt ((j:ℝ)/T)) -
        ((knot Q n 30 10 T j:ℝ)/Q-1))*Q by field_simp,
      abs_mul, abs_of_pos hq]
  unfold tabL
  split
  · exact bounded 8 8 (ble_nat ‹_›) (by decide +kernel)
  split
  · exact bounded 14 32 (ble_nat ‹_›) (by decide +kernel)
  split
  · exact bounded 20 80 (ble_nat ‹_›) (by decide +kernel)
  · exact bounded 36 280 hj (by decide +kernel)


/-- Shorter series suffice for the arguments closest to the origin. -/
def tabH (j : ℕ) : ℕ :=
  if Nat.ble j (Nat.mul 8 T) then knot Q 10 39 10 T j
  else if Nat.ble j (Nat.mul 32 T) then knot Q 17 39 10 T j
  else if Nat.ble j (Nat.mul 80 T) then knot Q 26 39 10 T j
  else knot Q 47 39 10 T j

theorem tabH_error (j : ℕ) (hj : j ≤ 280*T) :
    |(Q:ℝ)*wave (39/10) (j/T) - ((tabH j:ℝ)-Q)| ≤ 1 := by
  have bounded (n m : ℕ) (h : j ≤ m*T)
      (hf : Q * (16*m)^(2*n+1) ≤ (2*(2*n+1)+1).factorial) :
      |(Q:ℝ)*wave (39/10) (j/T) - ((knot Q n 39 10 T j:ℝ)-Q)| ≤ 1 := by
    have h₁ : 39^2 * j ≤ 16*m*(10^2 * T) := by
      calc
        _ ≤ 39^2*(m*T) := Nat.mul_le_mul_left _ h
        _ ≤ 1600*(m*T) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    have h₂ := knot_bound (show 0 < Q by decide) (by decide : 0 < 10)
      (show 0 < T by decide) h₁ hf
    have hq := Qpos
    push_cast at h₂
    unfold wave
    rw [le_div_iff₀ hq] at h₂
    refine le_trans (le_of_eq ?_) h₂
    rw [show (Q:ℝ)*Real.sinc (39/10 * Real.sqrt ((j:ℝ)/T)) -
        ((knot Q n 39 10 T j:ℝ)-Q) =
      (Real.sinc (39/10 * Real.sqrt ((j:ℝ)/T)) -
        ((knot Q n 39 10 T j:ℝ)/Q-1))*Q by field_simp,
      abs_mul, abs_of_pos hq]
  unfold tabH
  split
  · exact bounded 10 8 (ble_nat ‹_›) (by decide +kernel)
  split
  · exact bounded 17 32 (ble_nat ‹_›) (by decide +kernel)
  split
  · exact bounded 26 80 (ble_nat ‹_›) (by decide +kernel)
  · exact bounded 47 280 hj (by decide +kernel)


end LJMesh
namespace LJSinc

def advance (a j v : Nat) : Nat :=
  let p := Nat.pow a (Nat.add (Nat.mul 2 j) 1)
  Nat.sub (Nat.add (Nat.mul v (gain 6710886400 j)) (Nat.mul p a)) (Nat.mul p (fee 6710886400 j))

end LJSinc
namespace LJSinc

def ratedL (n : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  Nat.div (Nat.mul 10000000 (f (Nat.mul 900 i)))
    (Nat.mul (Nat.pow 6710886400 (Nat.mul 2 n)) (fact (Nat.add (Nat.mul 4 n) 1)))

def nL8 (a : Nat) : Nat :=
  advance a 7 (advance a 6 
    (advance a 5 (advance a 4 (advance a 3 (advance a 2 (advance a 1 (advance a 0 2)))))))
def zL8 := ratedL 8 nL8

theorem zL8_eq (i : ℕ) : zL8 i = knotFast 10000000 8 30 10 67108864 i := by rfl

def nL14 (a : Nat) : Nat :=
  advance a 13 (advance a 12 
    (advance a 11 (advance a 10 (advance a 9 (advance a 8 (nL8 a))))))
def zL14 := ratedL 14 nL14

theorem zL14_eq (i : ℕ) : zL14 i = knotFast 10000000 14 30 10 67108864 i := by rfl

def nL20 (a : Nat) : Nat :=
  advance a 19 (advance a 18 
    (advance a 17 (advance a 16 (advance a 15 (advance a 14 (nL14 a))))))
def zL20 := ratedL 20 nL20

theorem zL20_eq (i : ℕ) : zL20 i = knotFast 10000000 20 30 10 67108864 i := by rfl

def nL36 (a : Nat) : Nat :=
  advance a 35 (advance a 34 (advance a 33 (advance a 32 (advance a 31 (advance a 30 
    (advance a 29 (advance a 28 (advance a 27 (advance a 26 (advance a 25 (advance a 24 
    (advance a 23 (advance a 22 (advance a 21 (advance a 20 (nL20 a))))))))))))))))
def zL36 := ratedL 36 nL36

theorem zL36_eq (i : ℕ) : zL36 i = knotFast 10000000 36 30 10 67108864 i := by rfl

end LJSinc

namespace LJSinc

def ratedH (n : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  Nat.div (Nat.mul 10000000 (f (Nat.mul 1521 i)))
    (Nat.mul (Nat.pow 6710886400 (Nat.mul 2 n)) (fact (Nat.add (Nat.mul 4 n) 1)))

def nH10 (a : Nat) : Nat :=
  advance a 9 (advance a 8 (advance a 7 (advance a 6 
    (advance a 5 (advance a 4 (advance a 3 (advance a 2 (advance a 1 (advance a 0 2)))))))))
def zH10 := ratedH 10 nH10

theorem zH10_eq (i : ℕ) : zH10 i = knotFast 10000000 10 39 10 67108864 i := by rfl

def nH17 (a : Nat) : Nat :=
  advance a 16 (advance a 15 (advance a 14 (advance a 13 (advance a 12 
    (advance a 11 (advance a 10 (nH10 a)))))))
def zH17 := ratedH 17 nH17

theorem zH17_eq (i : ℕ) : zH17 i = knotFast 10000000 17 39 10 67108864 i := by rfl

def nH26 (a : Nat) : Nat :=
  advance a 25 (advance a 24 
    (advance a 23 (advance a 22 (advance a 21 (advance a 20 (advance a 19 (advance a 18 
    (advance a 17 (nH17 a)))))))))
def zH26 := ratedH 26 nH26

theorem zH26_eq (i : ℕ) : zH26 i = knotFast 10000000 26 39 10 67108864 i := by rfl

def nH47 (a : Nat) : Nat :=
  advance a 46 (advance a 45 (advance a 44 (advance a 43 (advance a 42 
    (advance a 41 (advance a 40 (advance a 39 (advance a 38 (advance a 37 (advance a 36 
    (advance a 35 (advance a 34 (advance a 33 (advance a 32 (advance a 31 (advance a 30 
    (advance a 29 (advance a 28 (advance a 27 (advance a 26 (nH26 a)))))))))))))))))))))
def zH47 := ratedH 47 nH47

theorem zH47_eq (i : ℕ) : zH47 i = knotFast 10000000 47 39 10 67108864 i := by rfl

end LJSinc
namespace LJMesh
open LJForce LJEnergy LJCurve LJSinc

inductive Kind where
  | fixed | sincL | sincH | force | dilation | energy

noncomputable def Kind.fn : Kind → ℝ → ℝ
  | .fixed => fun _ => 1
  | .sincL => wave (30/10)
  | .sincH => wave (39/10)
  | .force => C 1
  | .dilation => h
  | .energy => score

def Kind.floor : Kind → ℕ
  | .sincL | .sincH | .fixed => 0
  | _ => T

def fastL (j : ℕ) : ℕ :=
  if Nat.ble j (Nat.mul 8 T) then zL8 j
  else if Nat.ble j (Nat.mul 32 T) then zL14 j
  else if Nat.ble j (Nat.mul 80 T) then zL20 j
  else zL36 j

theorem fastL_eq (j : ℕ) : fastL j = tabL j := by
  simp only [fastL, tabL, zL8_eq, zL14_eq, zL20_eq, zL36_eq, knotFast_eq]
  rfl


def fastH (j : ℕ) : ℕ :=
  if Nat.ble j (Nat.mul 8 T) then zH10 j
  else if Nat.ble j (Nat.mul 32 T) then zH17 j
  else if Nat.ble j (Nat.mul 80 T) then zH26 j
  else zH47 j

theorem fastH_eq (j : ℕ) : fastH j = tabH j := by
  simp only [fastH, tabH, zH10_eq, zH17_eq, zH26_eq, zH47_eq, knotFast_eq]
  rfl

def Kind.pos (f : Kind) (j : ℕ) : ℕ :=
  match f with
  | .fixed => Q
  | .sincL => fastL j
  | .sincH => fastH j
  | .force => invLo j 1 4
  | .dilation => invLo j 1 3
  | .energy => invLo j 4 3

def Kind.neg (f : Kind) (j : ℕ) : ℕ :=
  match f with
  | .fixed => 0
  | .sincL | .sincH => Q
  | .force => invLo j 2 7
  | .dilation => invLo j 2 6
  | .energy => invLo j 4 6

theorem Kind.approx (f : Kind) (j : ℕ) (hl : f.floor ≤ j) (hr : j ≤ 280*T) :
    |(Q:ℝ) * f.fn (j/T) - ((f.pos j:ℝ) - (f.neg j:ℝ))| ≤ 1 := by
  have hp : 0 < T := by decide
  cases f with
  | fixed => simp [fn, pos, neg]
  | sincL => simpa only [fn, pos, neg, fastL_eq] using tabL_error j hr
  | sincH => simpa only [fn, pos, neg, fastH_eq] using tabH_error j hr
  | force =>
      rw [fn, C_expand, pos, neg]
      simpa only [Nat.cast_one, Nat.cast_ofNat] using inv_diff j 1 4 2 7 (lt_of_lt_of_le hp hl)
  | dilation =>
      rw [fn, h_expand, pos, neg]
      simpa only [Nat.cast_one, Nat.cast_ofNat] using inv_diff j 1 3 2 6 (lt_of_lt_of_le hp hl)
  | energy =>
      rw [fn, score_expand, pos, neg]
      simpa only [Nat.cast_ofNat] using inv_diff j 4 3 4 6 (lt_of_lt_of_le hp hl)

end LJMesh

namespace LJMesh

/-- Each term is a quadratic polynomial times a one-variable function.
Its argument is another quadratic divided by four, plus the ordinate. -/
structure Arc where
  p : Poly
  f : Kind
  g : Poly

noncomputable def Arc.arg (a : Arc) (x y : ℝ) := a.g.atR x / 4 + y
noncomputable def Arc.val (a : Arc) (x y : ℝ) :=
  a.p.atR x * a.f.fn (a.arg x y)

def Arc.top (a : Arc) (x y : ℕ) := Nat.add (a.g.plus x) (Nat.mul 4 y)
def Arc.index (a : Arc) (x y : ℕ) := Nat.sub (a.top x y) (a.g.minus x)

def Arc.valid (a : Arc) (x y : ℕ) :=
  let j := a.index x y
  Nat.ble (a.g.minus x) (a.top x y) && Nat.ble a.f.floor j && Nat.ble j (Nat.mul 280 T)

def Arc.pay (a : Arc) (x y : ℕ) :=
  let j := a.index x y
  Nat.add (Nat.mul (a.p.plus x) (Nat.add (a.f.pos j) 1))
    (Nat.mul (a.p.minus x) (Nat.add (a.f.neg j) 1))

def Arc.credit (a : Arc) (x y : ℕ) :=
  let j := a.index x y
  Nat.add (Nat.mul (a.p.plus x) (a.f.neg j))
    (Nat.mul (a.p.minus x) (a.f.pos j))

theorem Arc.valid_spec {a : Arc} {x y : ℕ} (h : a.valid x y) :
    a.arg (axis x) (rad y) = (a.index x y : ℝ) / T ∧
    a.f.floor ≤ a.index x y ∧ a.index x y ≤ 280*T := by
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  refine ⟨?_,ble_nat h₂,ble_nat h₃⟩
  have hq := ble_nat h₁
  change a.g.atR (axis x) / 4 + (y:ℝ) / R2 =
    ↑(a.top x y - a.g.minus x) / ((↑(4 * R2 : ℕ)):ℝ)
  rw [Nat.cast_sub hq, show a.top x y = a.g.plus x + 4*y by rfl]
  push_cast
  have hp := R2pos
  have ha := a.g.eval_eq x
  field_simp
  linarith only [ha]

theorem Arc.value_bound {a : Arc} {x y : ℕ} (h : a.valid x y) :
    (R2:ℝ)*Q*a.val (axis x) (rad y) ≤ (a.pay x y:ℝ) - a.credit x y := by
  obtain ⟨he,hlo,hhi⟩ := valid_spec h
  have h' := abs_le.mp (a.f.approx (a.index x y) hlo hhi)
  rw [val, he, show a.pay x y =
    a.p.plus x * (a.f.pos (a.index x y) + 1) +
      a.p.minus x * (a.f.neg (a.index x y) + 1) by rfl,
    show a.credit x y =
    a.p.plus x * a.f.neg (a.index x y) + a.p.minus x * a.f.pos (a.index x y) by rfl]
  push_cast
  have heq := a.p.eval_eq x
  rw [show (R2:ℝ)*Q*(a.p.atR (axis x)*a.f.fn ((a.index x y:ℝ)/T)) =
    ((a.p.plus x:ℝ) - a.p.minus x)*(Q*a.f.fn ((a.index x y:ℝ)/T)) by rw [heq]; ring]
  linear_combination
    mul_le_mul_of_nonneg_left h'.2 (Nat.cast_nonneg (α:=ℝ) (a.p.plus x)) +
    mul_le_mul_of_nonneg_left h'.1 (Nat.cast_nonneg (α:=ℝ) (a.p.minus x))

end LJMesh

/- Bounding every point of a rectangle from corner values and curvature -/

namespace LJMesh
open LJChord Set

/-- Absolute difference without any signed arithmetic in the checker. -/
def gap (u v : ℕ) := Nat.add (Nat.sub u v) (Nat.sub v u)

theorem gap_eq (u v : ℕ) : (gap u v:ℝ) = |(u:ℝ) - v| := by
  change (↑(u-v+(v-u)) : ℝ) = _
  rcases le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

def Poly.sz (p : Poly) (x : ℕ) := gap (p.plus x) (p.minus x)
def Poly.dsz (p : Poly) (x : ℕ) := gap (p.dplus x) (p.dminus x)
def Poly.mag (p : Poly) (l r : ℕ) :=
  Nat.add (Nat.mul 4 (max (p.sz l) (p.sz r)))
    (Nat.mul p.c.natAbs (Nat.pow (Nat.sub r l) 2))
def Poly.lip (p : Poly) (l r : ℕ) := max (p.dsz l) (p.dsz r)
def Poly.curv (p : Poly) := Nat.mul 2 p.c.natAbs

theorem Poly.sz_eq (p : Poly) (x : ℕ) :
    (p.sz x:ℝ) = R2 * |p.atR (axis x)| := by
  rw [sz, gap_eq, p.eval_eq, abs_mul, abs_of_pos R2pos]

theorem Poly.dsz_eq (p : Poly) (x : ℕ) :
    (p.dsz x:ℝ) = R * |p.slope (axis x)| := by
  rw [dsz, gap_eq, p.slope_eq, abs_mul, abs_of_pos Rpos]

theorem natAbs_real (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem Poly.curv_eq (p : Poly) : (p.curv:ℝ) = 2 * |(p.c:ℝ)| := by
  change (↑(2 * p.c.natAbs : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_ofNat, natAbs_real]

theorem Poly.lip_eq (p : Poly) (l r : ℕ) :
    (p.lip l r:ℝ) / R = max |p.slope (axis l)| |p.slope (axis r)| := by
  have hp := Rpos
  rw [lip, Nat.cast_max, dsz_eq, dsz_eq, ← mul_max_of_nonneg _ _ hp.le]
  field_simp

theorem Poly.mag_eq (p : Poly) {l r : ℕ} (h : l ≤ r) :
    (p.mag l r:ℝ) / (4*R2) =
      max |p.atR (axis l)| |p.atR (axis r)| +
        |(p.c:ℝ)| * (axis r - axis l)^2 / 4 := by
  change (↑(4 * max (p.sz l) (p.sz r) + p.c.natAbs * (r-l)^2 : ℕ):ℝ) / (4*R2) = _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h,
    Nat.cast_ofNat, Nat.cast_max, sz_eq, sz_eq, ← mul_max_of_nonneg _ _ R2pos.le,
    natAbs_real]
  have hp := Rpos
  rw [show axis r - axis l = ((r:ℝ)-l)/R by rw [axis, axis, sub_div], R2eq]
  field_simp

theorem Poly.bound (p : Poly) {l r : ℕ} (h : l ≤ r) :
    Bound p.atR (axis l) (axis r) ((p.mag l r:ℝ)/(4*R2)) ((p.lip l r:ℝ)/R) p.curv := by
  rw [p.mag_eq h, p.lip_eq, p.curv_eq]
  exact quadratic p.a p.b p.c (axis_mono h)

end LJMesh

namespace LJMesh
open LJChord Set

/-- The argument of each function is either affine or an increasing
quadratic on its rectangle. Its minimum is therefore at a corner. -/
def Poly.regular (p : Poly) (l : ℕ) : Bool :=
  Nat.beq p.c.natAbs 0 ||
    (Nat.ble (-p.c).toNat 0 && Nat.ble (p.dminus l) (p.dplus l))

theorem Poly.low {p : Poly} {l r : ℕ} (hp : p.regular l)
    {x : ℝ} (hx : x ∈ Icc (axis l) (axis r)) :
    min (p.atR (axis l)) (p.atR (axis r)) ≤ p.atR x := by
  simp only [regular, Bool.or_eq_true, Bool.and_eq_true] at hp
  rcases hp with h | ⟨hc,hd⟩
  · have h0 : p.c.natAbs = 0 := Nat.eq_of_beq_eq_true h
    have hz : p.c = 0 := Int.natAbs_eq_zero.mp h0
    simp only [atR, hz, Int.cast_zero, zero_mul, add_zero]
    rcases le_total 0 (p.b:ℝ) with h | h
    · exact min_le_of_left_le (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 h) _)
    · exact min_le_of_right_le (add_le_add_right (mul_le_mul_of_nonpos_left hx.2 h) _)
  apply min_le_of_left_le
  have hc' : (0:ℝ) ≤ p.c := by
    have h := ble_nat hc
    exact_mod_cast (show 0 ≤ p.c by omega)
  have hd' : 0 ≤ p.slope (axis l) := by
    have h := sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr (ble_nat hd))
    rw [p.slope_eq] at h
    exact nonneg_of_mul_nonneg_right h Rpos
  unfold slope at hd'
  unfold atR
  linear_combination mul_nonneg hd' (sub_nonneg.mpr hx.1) +
    mul_nonneg hc' (sq_nonneg (x - axis l))

def Arc.lo (a : Arc) (l r b : ℕ) := min (a.index l b) (a.index r b)

theorem Arc.floor_le {a : Arc} {l r b : ℕ} (h₀ : a.valid l b) (h₁ : a.valid r b) :
    a.f.floor ≤ a.lo l r b :=
  le_min (a.valid_spec h₀).2.1 (a.valid_spec h₁).2.1

theorem Arc.arg_lower {a : Arc} {l r b : ℕ} (h₀ : a.valid l b) (h₁ : a.valid r b)
    (hs : a.g.regular l) {x y : ℝ} (hx : x ∈ Icc (axis l) (axis r)) (hy : rad b ≤ y) :
    (a.lo l r b:ℝ)/T ≤ a.arg x y := by
  have h := a.g.low hs hx
  have hmin : min (a.arg (axis l) (rad b)) (a.arg (axis r) (rad b)) ≤ a.arg x y := by
    unfold arg
    rcases le_total (a.g.atR (axis l)) (a.g.atR (axis r)) with hle | hle
    · rw [min_eq_left hle] at h
      exact min_le_of_left_le (add_le_add (div_le_div_of_nonneg_right h (by norm_num)) hy)
    · rw [min_eq_right hle] at h
      exact min_le_of_right_le (add_le_add (div_le_div_of_nonneg_right h (by norm_num)) hy)
  rw [(a.valid_spec h₀).1, (a.valid_spec h₁).1] at hmin
  rw [lo, Nat.cast_min, ← min_div_div_right Tpos.le]
  exact hmin

end LJMesh

namespace LJFeed
open Set LJChord LJCurve LJForce LJEnergy

/-- Turn estimates on a half-line into a certificate on any closed
subinterval. The lower bound x need not coincide with a sampled endpoint. -/
theorem of_far {f f₁ f₂ : ℝ → ℝ} {x a b M L K : ℝ}
    (hx : 1 ≤ x) (hxa : x ≤ a) (hab : a ≤ b)
    (hd : ∀ {s : ℝ}, 0 < s → HasDerivAt f (f₁ s) s)
    (hdd : ∀ {s : ℝ}, 0 < s → HasDerivAt f₁ (f₂ s) s)
    (hm : ∀ s, x ≤ s → |f s| ≤ M) (hl : ∀ s, x ≤ s → |f₁ s| ≤ L)
    (hk : ∀ s, x ≤ s → |f₂ s| ≤ K) : Bound f a b M L K := by
  have hx0 := zero_lt_one.trans_le hx
  have hk0 := (abs_nonneg _).trans (hk x le_rfl)
  have herr {u v t : ℝ} (hu : x ≤ u) (huv : u ≤ v) (ht : t ∈ Icc (0 : ℝ) 1) :
      |f (chord u v t) - chord (f u) (f v) t| ≤ K * (v-u)^2 / 8 :=
    interpolation_of_bound (hx.trans hu) huv hk0 ht hd hdd (fun s hs => hk s (hu.trans hs.1.le))
  refine ⟨hab, (abs_nonneg _).trans (hm x le_rfl), (abs_nonneg _).trans (hl x le_rfl), hk0,
    fun s hs => hm s (hxa.trans hs.1), ?_, ?_⟩
  · intro u hu v hv
    exact difference_of_bound (convex_Ici x) (hxa.trans hu.1) (hxa.trans hv.1)
      (fun _ hs => hd (hx0.trans_le hs)) hl
  · intro u hu v hv t ht
    rcases le_total u v with huv | hvu
    · exact herr (hxa.trans hu.1) huv ht
    · rw [chord_comm u v, chord_comm (f u) (f v), ← neg_sub u v, neg_sq]
      exact herr (hxa.trans hv.1) hvu ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

end LJFeed

namespace LJMesh
open LJChord LJSinc Real

/-- Newton's iteration is only a candidate. The square test below is the certificate. -/
def rootGuess (j : Nat) : Nat :=
  let step := fun n => Nat.div (Nat.add n (Nat.div j n)) 2
  step (step (step (step (step (step (step (step 140000)))))))

def rootBelow (j : Nat) : Nat :=
  let n := rootGuess j
  if Nat.ble (Nat.mul n n) j then n else 0

/-- The cap also covers the case of an argument arbitrarily close to zero. -/
def capped (b c n d : Nat) : Nat :=
  match b with
  | 0 => c
  | _+1 => min c (Nat.add 1 (Nat.div (Nat.mul Q n) d))

theorem rootBelow_sq (j : ℕ) : rootBelow j ^ 2 ≤ j := by
  unfold rootBelow
  dsimp only
  split
  · rw [sq]
    exact ble_nat ‹_›
  · simp

theorem capped_bound {b c n d : ℕ} {x : ℝ}
    (hc : x ≤ (c:ℝ)/Q) (hr : 0 < b → 0 < d ∧ x ≤ (n:ℝ)/d) :
    x ≤ (capped b c n d : ℝ)/Q := by
  cases b with
  | zero => exact hc
  | succ b =>
    obtain ⟨hd, hx⟩ := hr (Nat.succ_pos _)
    change x ≤ (↑(min c (1+Q*n/d)) : ℝ)/Q
    rw [Nat.cast_min, ← min_div_div_right Qpos.le]
    refine le_min hc (hx.trans ?_)
    rw [div_le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d) Qpos]
    have h : n*Q ≤ (1+Q*n/d)*d := by
      rw [mul_comm n Q, mul_comm _ d, add_comm 1]
      exact (Nat.lt_mul_div_succ _ hd).le
    exact_mod_cast h

def sincBL (j : Nat) : Nat := Nat.mul 30 (rootBelow j)

def sincMagL (j : Nat) : Nat :=
  let b := sincBL j
  capped b Q 81920 b

def sincLipL (j : Nat) : Nat :=
  let b := sincBL j
  capped b 15000000
    (Nat.mul (Nat.mul 900 (Nat.pow 81920 2)) (Nat.add b 81920))
    (Nat.mul 200 (Nat.pow b 3))

def sincCvL (j : Nat) : Nat :=
  let b := sincBL j
  capped b 13500000
    (Nat.mul (Nat.mul 810000 (Nat.pow 81920 3))
      (Nat.add (Nat.mul b b) (Nat.mul 3 (Nat.pow 81920 2))))
    (Nat.mul 40000 (Nat.pow b 5))

theorem sinc_arg_lowerL {j : ℕ} {s : ℝ} (hs : (j:ℝ)/T ≤ s) :
    (sincBL j:ℝ)/81920 ≤ 30/10 * √s := by
  have hs0 := (div_nonneg (Nat.cast_nonneg _) Tpos.le).trans hs
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt hs0]
  change (↑(30 * rootBelow j : ℕ) / (81920:ℝ))^2 ≤ _
  have h : (rootBelow j:ℝ)^2 ≤ j := by exact_mod_cast rootBelow_sq j
  have hs' : (j:ℝ)/67108864 ≤ s := hs
  push_cast
  linarith only [h, hs']

theorem sinc_mag_boundL {j : ℕ} {s : ℝ} (hs : (j:ℝ)/T ≤ s) :
    |wave (30/10) s| ≤ (sincMagL j:ℝ)/Q := by
  apply capped_bound (b := sincBL j) (c := Q) (n := 81920) (d := sincBL j)
  · rw [div_self Qpos.ne']
    exact abs_sinc_le_one _
  intro hb
  have hb' : 0 < (sincBL j:ℝ)/81920 := by positivity
  refine ⟨hb, (sinc_tail hb' (sinc_arg_lowerL hs)).trans_eq ?_⟩
  rw [inv_div, Nat.cast_ofNat]

theorem sinc_lip_boundL {b : ℕ} {s : ℝ} (hs0 : 0 < s) (hbs : (b:ℝ)/81920 ≤ 30/10 * √s) :
    |waveD (30/10) s| ≤ (↑(capped b 15000000 (900 * 81920^2 * (b+81920)) (200 * b^3)) : ℝ)/Q := by
  have hk : (0:ℝ) < 30/10 := by norm_num
  apply capped_bound
  · exact (waveD_bound hk hs0).trans (by norm_num [Q])
  intro hb
  have hb' : 0 < (b:ℝ)/81920 := by positivity
  refine ⟨by positivity, (waveD_far hk hs0 hb' hbs).trans_eq ?_⟩
  push_cast
  field_simp
  ring

theorem sinc_cv_boundL {b : ℕ} {s : ℝ} (hs0 : 0 < s) (hbs : (b:ℝ)/81920 ≤ 30/10 * √s) :
    |waveDD (30/10) s| ≤ (↑(capped b 13500000 (810000 * 81920^3 * (b*b + 3 * 81920^2)) (40000 * b^5)) : ℝ)/Q := by
  have hk : (0:ℝ) < 30/10 := by norm_num
  apply capped_bound
  · exact (waveDD_bound hk hs0).trans (by norm_num [Q])
  intro hb
  have hb' : 0 < (b:ℝ)/81920 := by positivity
  refine ⟨by positivity, (waveDD_far hk hs0 hb' hbs).trans_eq ?_⟩
  push_cast
  field_simp
  ring

theorem sincBoundL (j : ℕ) (z : ℝ) (hz : (j:ℝ)/T ≤ z) :
    Bound (wave (30/10)) ((j:ℝ)/T) z ((sincMagL j:ℝ)/Q)
      ((sincLipL j:ℝ)/Q) ((sincCvL j:ℝ)/Q) := by
  have hk : (0:ℝ) < 30/10 := by norm_num
  have h0 := div_nonneg (Nat.cast_nonneg (α := ℝ) j) Tpos.le
  exact chord_of_derivatives hz (by positivity) (by positivity) (by positivity)
    (by unfold wave; fun_prop)
    (fun _ hs => wave_deriv hk (h0.trans_lt hs.1))
    (fun _ hs => waveD_deriv hk (h0.trans_lt hs.1))
    (fun _ hs => sinc_mag_boundL hs.1)
    (fun _ hs => sinc_lip_boundL (h0.trans_lt hs.1) (sinc_arg_lowerL hs.1.le))
    (fun _ hs => sinc_cv_boundL (h0.trans_lt hs.1) (sinc_arg_lowerL hs.1.le))

def sincBH (j : Nat) : Nat := Nat.mul 39 (rootBelow j)

def sincMagH (j : Nat) : Nat :=
  let b := sincBH j
  capped b Q 81920 b

def sincLipH (j : Nat) : Nat :=
  let b := sincBH j
  capped b 25350000
    (Nat.mul (Nat.mul 1521 (Nat.pow 81920 2)) (Nat.add b 81920))
    (Nat.mul 200 (Nat.pow b 3))

def sincCvH (j : Nat) : Nat :=
  let b := sincBH j
  capped b 38557350
    (Nat.mul (Nat.mul 2313441 (Nat.pow 81920 3))
      (Nat.add (Nat.mul b b) (Nat.mul 3 (Nat.pow 81920 2))))
    (Nat.mul 40000 (Nat.pow b 5))

theorem sinc_arg_lowerH {j : ℕ} {s : ℝ} (hs : (j:ℝ)/T ≤ s) :
    (sincBH j:ℝ)/81920 ≤ 39/10 * √s := by
  have hs0 := (div_nonneg (Nat.cast_nonneg _) Tpos.le).trans hs
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt hs0]
  change (↑(39 * rootBelow j : ℕ) / (81920:ℝ))^2 ≤ _
  have h : (rootBelow j:ℝ)^2 ≤ j := by exact_mod_cast rootBelow_sq j
  have hs' : (j:ℝ)/67108864 ≤ s := hs
  push_cast
  linarith only [h, hs']

theorem sinc_mag_boundH {j : ℕ} {s : ℝ} (hs : (j:ℝ)/T ≤ s) :
    |wave (39/10) s| ≤ (sincMagH j:ℝ)/Q := by
  apply capped_bound (b := sincBH j) (c := Q) (n := 81920) (d := sincBH j)
  · rw [div_self Qpos.ne']
    exact abs_sinc_le_one _
  intro hb
  have hb' : 0 < (sincBH j:ℝ)/81920 := by positivity
  refine ⟨hb, (sinc_tail hb' (sinc_arg_lowerH hs)).trans_eq ?_⟩
  rw [inv_div, Nat.cast_ofNat]

theorem sinc_lip_boundH {b : ℕ} {s : ℝ} (hs0 : 0 < s) (hbs : (b:ℝ)/81920 ≤ 39/10 * √s) :
    |waveD (39/10) s| ≤ (↑(capped b 25350000 (1521 * 81920^2 * (b+81920)) (200 * b^3)) : ℝ)/Q := by
  have hk : (0:ℝ) < 39/10 := by norm_num
  apply capped_bound
  · exact (waveD_bound hk hs0).trans (by norm_num [Q])
  intro hb
  have hb' : 0 < (b:ℝ)/81920 := by positivity
  refine ⟨by positivity, (waveD_far hk hs0 hb' hbs).trans_eq ?_⟩
  push_cast
  field_simp
  ring

theorem sinc_cv_boundH {b : ℕ} {s : ℝ} (hs0 : 0 < s) (hbs : (b:ℝ)/81920 ≤ 39/10 * √s) :
    |waveDD (39/10) s| ≤ (↑(capped b 38557350 (2313441 * 81920^3 * (b*b + 3 * 81920^2)) (40000 * b^5)) : ℝ)/Q := by
  have hk : (0:ℝ) < 39/10 := by norm_num
  apply capped_bound
  · exact (waveDD_bound hk hs0).trans (by norm_num [Q])
  intro hb
  have hb' : 0 < (b:ℝ)/81920 := by positivity
  refine ⟨by positivity, (waveDD_far hk hs0 hb' hbs).trans_eq ?_⟩
  push_cast
  field_simp
  ring

theorem sincBoundH (j : ℕ) (z : ℝ) (hz : (j:ℝ)/T ≤ z) :
    Bound (wave (39/10)) ((j:ℝ)/T) z ((sincMagH j:ℝ)/Q)
      ((sincLipH j:ℝ)/Q) ((sincCvH j:ℝ)/Q) := by
  have hk : (0:ℝ) < 39/10 := by norm_num
  have h0 := div_nonneg (Nat.cast_nonneg (α := ℝ) j) Tpos.le
  exact chord_of_derivatives hz (by positivity) (by positivity) (by positivity)
    (by unfold wave; fun_prop)
    (fun _ hs => wave_deriv hk (h0.trans_lt hs.1))
    (fun _ hs => waveD_deriv hk (h0.trans_lt hs.1))
    (fun _ hs => sinc_mag_boundH hs.1)
    (fun _ hs => sinc_lip_boundH (h0.trans_lt hs.1) (sinc_arg_lowerH hs.1.le))
    (fun _ hs => sinc_cv_boundH (h0.trans_lt hs.1) (sinc_arg_lowerH hs.1.le))

end LJMesh

namespace LJMesh
open LJChord LJForce LJEnergy LJCurve LJSinc

/-- For A/sⁿ − B/sⁿ⁺³ keep cancellation on the negative branch.
The positive branch is bounded by A/sⁿ alone. -/
def invSharp (j A B n : ℕ) : ℕ :=
  let u := invLo j A n
  max (Nat.add u 1) (Nat.sub (invHi j B (Nat.add n 3)) u)

theorem invSharp_bound (j A B n : ℕ) (hj : 0 < j) {s : ℝ} (hs : (j:ℝ)/T ≤ s) :
    |(A:ℝ)/s^n - B/s^(n+3)| ≤ (invSharp j A B n:ℝ)/Q := by
  let a := (j:ℝ)/T
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hj) Tpos
  refine (diff_far n ha hs (Nat.cast_nonneg A) (Nat.cast_nonneg B)).trans (max_le ?_ ?_)
  · exact (inv_upper j A n hj).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) Qpos.le)
  · have hm : invHi j B (n+3) ≤ invSharp j A B n + invLo j A n :=
      Nat.sub_le_iff_le_add.mp (le_max_right _ _)
    have hc : (invHi j B (n+3):ℝ) ≤ (invSharp j A B n:ℝ) + invLo j A n := by
      exact_mod_cast hm
    have hu : (invLo j A n:ℝ)/Q ≤ A/a^n := by
      rw [div_le_iff₀ Qpos, mul_comm]
      exact (inv_bounds j A n hj).1
    rw [show ((B:ℝ) - A*a^3)/a^(n+3) = B/a^(n+3) - A/a^n by
      rw [pow_add]
      field_simp]
    apply (sub_le_sub (inv_upper j B (n+3) hj) hu).trans
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hc) Qpos.le

/-- Integer upper bounds in units of 1/Q on an interval starting at j/T. -/
def Kind.mg (f : Kind) (j : ℕ) : ℕ :=
  match f with
  | .fixed => Q
  | .sincL => sincMagL j
  | .sincH => sincMagH j
  | .force => invHi j 1 4
  | .dilation => invHi j 1 3
  | .energy => invHi j 4 3

def Kind.lp (f : Kind) (j : ℕ) : ℕ :=
  match f with
  | .fixed => 0
  | .sincL => sincLipL j
  | .sincH => sincLipH j
  | .force => invSharp j 4 14 5
  | .dilation => invSharp j 3 12 4
  | .energy => invSharp j 12 24 4

def Kind.cv (f : Kind) (j : ℕ) : ℕ :=
  match f with
  | .fixed => 0
  | .sincL => sincCvL j
  | .sincH => sincCvH j
  | .force => invSharp j 20 112 6
  | .dilation => invSharp j 12 84 5
  | .energy => invSharp j 48 168 5

/-- The integer data simultaneously bound the magnitude, the Lipschitz
constant and the curvature on every closed interval with this left endpoint. -/
theorem Kind.bound (f : Kind) (j : ℕ) (lo : f.floor ≤ j) (z : ℝ) (hz : (j:ℝ)/T ≤ z) :
    LJChord.Bound f.fn ((j:ℝ)/T) z ((f.mg j:ℝ)/Q) ((f.lp j:ℝ)/Q) ((f.cv j:ℝ)/Q) := by
  have hp : 0 < T := by decide
  cases f with
  | fixed =>
    rw [fn, mg, lp, cv, div_self Qpos.ne', Nat.cast_zero, zero_div]
    simpa only [abs_one] using Bound.const 1 hz
  | sincL => exact sincBoundL j z hz
  | sincH => exact sincBoundH j z hz
  | force =>
    have hj := hp.trans_le lo
    have hx : 1 ≤ (j : ℝ)/T := (one_le_div Tpos).mpr (Nat.cast_le.mpr lo)
    rw [fn, mg, lp, cv]
    refine LJFeed.of_far hx le_rfl hz C_deriv CD_deriv ?_ ?_ ?_
    · intro s hs
      apply (C_far hx hs).trans
      simpa only [Nat.cast_one] using inv_upper j 1 4 hj
    · intro s hs
      rw [CD, abs_sub_comm]
      simpa only [Nat.cast_ofNat, Nat.reduceAdd] using invSharp_bound j 4 14 5 hj hs
    · intro s hs
      rw [CDD]
      simpa only [Nat.cast_ofNat, Nat.reduceAdd] using invSharp_bound j 20 112 6 hj hs
  | dilation =>
    have hj := hp.trans_le lo
    have hx : 1 ≤ (j : ℝ)/T := (one_le_div Tpos).mpr (Nat.cast_le.mpr lo)
    rw [fn, mg, lp, cv]
    refine LJFeed.of_far hx le_rfl hz h_deriv hD_deriv ?_ ?_ ?_
    · intro s hs
      apply (h_far hx hs).trans
      simpa only [Nat.cast_one] using inv_upper j 1 3 hj
    · intro s hs
      rw [hD, abs_sub_comm]
      simpa only [Nat.cast_ofNat, Nat.reduceAdd] using invSharp_bound j 3 12 4 hj hs
    · intro s hs
      rw [hDD]
      simpa only [Nat.cast_ofNat, Nat.reduceAdd] using invSharp_bound j 12 84 5 hj hs
  | energy =>
    have hj := hp.trans_le lo
    have hx : 1 ≤ (j : ℝ)/T := (one_le_div Tpos).mpr (Nat.cast_le.mpr lo)
    rw [fn, mg, lp, cv]
    refine LJFeed.of_far hx le_rfl hz score_deriv scoreD_deriv ?_ ?_ ?_
    · intro s hs
      apply ((score_far hx hs).trans (min_le_right _ _)).trans
      simpa only [Nat.cast_ofNat] using inv_upper j 4 3 hj
    · intro s hs
      rw [scoreD, abs_sub_comm]
      simpa only [Nat.cast_ofNat, Nat.reduceAdd] using invSharp_bound j 12 24 4 hj hs
    · intro s hs
      rw [scoreDD]
      simpa only [Nat.cast_ofNat, Nat.reduceAdd] using invSharp_bound j 48 168 5 hj hs

end LJMesh

namespace LJMesh
open LJChord Set

def R4 : ℕ := Nat.mul R2 R2
def Arc.xcurv (a : Arc) (l r b : ℕ) : ℕ :=
  let j := a.lo l r b
  let d := a.g.lip l r
  let L := a.f.lp j
  let A := Nat.mul (Nat.mul 64 R4) (Nat.mul a.p.curv (a.f.mg j))
  let B := Nat.mul (Nat.mul 32 R2) (Nat.mul (Nat.mul (a.p.lip l r) L) d)
  let C := Nat.add (Nat.mul (a.f.cv j) (Nat.mul d d))
    (Nat.mul (Nat.mul 4 R2) (Nat.mul L a.g.curv))
  Nat.add (Nat.add A B) (Nat.mul (a.p.mag l r) C)

def Arc.ycurv (a : Arc) (l r b : ℕ) : ℕ :=
  Nat.mul (a.p.mag l r) (a.f.cv (a.lo l r b))

end LJMesh

namespace LJMesh
open LJChord Set

/-- In the horizontal direction the argument is quadratic, hence both
terms of the composition estimate contribute to the curvature. -/
theorem Arc.errX {a : Arc} {l r b : ℕ} (hlr : l ≤ r) (h₀ : a.valid l b)
    (h₁ : a.valid r b) (hs : a.g.regular l) {y t : ℝ} (hy : rad b ≤ y)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |a.val (chord (axis l) (axis r) t) y - chord (a.val (axis l) y) (a.val (axis r) y) t|
      ≤ ((a.xcurv l r b:ℝ)/(64*R4*Q)) * (axis r-axis l)^2/8 := by
  have ha := axis_mono hlr
  have hg' := ((a.g.bound hlr).const_mul (1/4)).add (Bound.const y ha)
  simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4), add_zero] at hg'
  have hg := hg'.congr (g := fun x => a.arg x y) (by
    intro x _
    unfold arg
    ring)
  let z : ℝ := 1/4 * ((a.g.mag l r:ℝ)/(4*R2)) + |y|
  have hrange (x : ℝ) (hx : x ∈ Icc (axis l) (axis r)) :
      a.arg x y ∈ Icc ((a.lo l r b:ℝ)/T) z :=
    ⟨arg_lower h₀ h₁ hs hx hy, (le_abs_self _).trans (hg.mag x hx)⟩
  have hz := hrange (axis l) (left_mem_Icc.mpr ha)
  have hf := a.f.bound _ (floor_le h₀ h₁) z (hz.1.trans hz.2)
  have h := (a.p.bound hlr).mul (hf.comp hg hrange)
  apply (h.err _ (left_mem_Icc.mpr ha) _ (right_mem_Icc.mpr ha) t ht).trans_eq
  simp only [xcurv, R4, Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, R2eq]
  have hp := Rpos
  have hq := Qpos
  field_simp
  ring

/-- In the vertical direction the polynomial factor is constant and the
argument is a translation. These preserve the interpolation weights. -/
theorem Arc.errY {a : Arc} {l r b u : ℕ} (hlr : l ≤ r) (hbu : b ≤ u)
    (h₀ : a.valid l b) (h₁ : a.valid r b) (hs : a.g.regular l) {x t : ℝ}
    (hx : x ∈ Icc (axis l) (axis r)) (ht : t ∈ Icc (0:ℝ) 1) :
    |a.val x (chord (rad b) (rad u) t) - chord (a.val x (rad b)) (a.val x (rad u)) t|
      ≤ ((a.ycurv l r b:ℝ)/(4*R2*Q)) * (rad u-rad b)^2/8 := by
  have hv := arg_lower h₀ h₁ hs hx (le_refl (rad b))
  have hvw : a.arg x (rad b) ≤ a.arg x (rad u) :=
    add_le_add le_rfl (rad_mono hbu)
  have hf := a.f.bound _ (floor_le h₀ h₁) _ (hv.trans hvw)
  have he := hf.err _ ⟨hv,hvw⟩ _ ⟨hv.trans hvw,le_rfl⟩ t ht
  have hp := (a.p.bound hlr).mag x hx
  rw [show a.val x (chord (rad b) (rad u) t) - chord (a.val x (rad b)) (a.val x (rad u)) t =
      a.p.atR x * (a.f.fn (chord (a.arg x (rad b)) (a.arg x (rad u)) t) -
        chord (a.f.fn (a.arg x (rad b))) (a.f.fn (a.arg x (rad u))) t) by
    unfold val
    rw [show a.arg x (chord (rad b) (rad u) t) =
      chord (a.arg x (rad b)) (a.arg x (rad u)) t by unfold arg chord; ring]
    unfold chord
    ring, abs_mul]
  apply (mul_le_mul hp he (abs_nonneg _) ((abs_nonneg _).trans hp)).trans_eq
  rw [show a.arg x (rad u) - a.arg x (rad b) = rad u - rad b by unfold arg; ring]
  simp only [ycurv, Nat.mul_eq, Nat.cast_mul]
  have hr := R2pos
  have hq := Qpos
  field_simp

end LJMesh

/- Verification of a binary partition into rectangles -/

namespace LJMesh
open Set

/-- At a leaf, check the current rectangle. A nonzero node stores the
direction in its low bit, then 16 bits for the length of the left code,
then the left and right codes. The children share the midpoint. -/
def verify (ok : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, l, r, b, t => ok l r b t
  | depth+1, code, l, r, b, t =>
    bif Nat.beq code 0 then ok l r b t else
      let packed := Nat.div code 2
      let base := Nat.pow 2 (Nat.mod packed 65536)
      let data := Nat.div packed 65536
      let left := Nat.mod data base
      let right := Nat.div data base
      bif Nat.beq (Nat.mod code 2) 0 then
        let m := Nat.div (Nat.add l r) 2
        verify ok depth left l m b t && verify ok depth right m r b t
      else
        let m := Nat.div (Nat.add b t) 2
        verify ok depth left l r b m && verify ok depth right l r m t

theorem split_midpoint {i j : ℕ} (h : i ≤ j) :
    i ≤ Nat.div (Nat.add i j) 2 ∧ Nat.div (Nat.add i j) 2 ≤ j := by
  change i ≤ (i+j)/2 ∧ (i+j)/2 ≤ j
  omega

/-- Every accepted tree proves the desired strict inequality throughout
the rectangle. Soundness does not require the code to be canonical. -/
theorem verify_sound (ok : ℕ → ℕ → ℕ → ℕ → Bool) (F : ℝ → ℝ → ℝ)
    (leaf : ∀ l r b t : ℕ, l ≤ r → b ≤ t → ok l r b t = true →
      ∀ x ∈ Icc (axis l) (axis r), ∀ y ∈ Icc (rad b) (rad t), F x y < 0)
    (depth code l r b t : ℕ) (hlr : l ≤ r) (hbt : b ≤ t)
    (hv : verify ok depth code l r b t = true) :
    ∀ x ∈ Icc (axis l) (axis r), ∀ y ∈ Icc (rad b) (rad t), F x y < 0 := by
  induction depth generalizing code l r b t with
  | zero => exact leaf l r b t hlr hbt hv
  | succ depth ih =>
    cases hz : Nat.beq code 0 with
    | true =>
      apply leaf l r b t hlr hbt
      simpa only [verify, hz, cond_true] using hv
    | false =>
      cases hd : Nat.beq (Nat.mod code 2) 0 with
      | true =>
        simp only [verify, hz, cond_false, hd, cond_true, Bool.and_eq_true] at hv
        let m := Nat.div (Nat.add l r) 2
        obtain ⟨hlm, hmr⟩ := split_midpoint hlr
        intro x hx y hy
        rcases le_total x (axis m) with h | h
        · exact ih _ l m b t hlm hbt hv.1 x ⟨hx.1, h⟩ y hy
        · exact ih _ m r b t hmr hbt hv.2 x ⟨h, hx.2⟩ y hy
      | false =>
        simp only [verify, hz, cond_false, hd, Bool.and_eq_true] at hv
        let m := Nat.div (Nat.add b t) 2
        obtain ⟨hbm, hmt⟩ := split_midpoint hbt
        intro x hx y hy
        rcases le_total y (rad m) with h | h
        · exact ih _ l r b m hlr hbm hv.1 x hx y ⟨hy.1, h⟩
        · exact ih _ l r m t hlr hmt hv.2 x hx y ⟨h, hy.2⟩

end LJMesh

namespace LJMesh
open LJChord Set

noncomputable def total : List Arc → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: s, x, y => a.val x y + total s x y

def collect (g : Arc → ℕ) : List Arc → ℕ
  | [] => 0
  | a :: s => Nat.add (g a) (collect g s)

def valid (l r b t : ℕ) : List Arc → Bool
  | [] => true
  | a :: s => a.g.regular l && a.valid l b && a.valid l t &&
      a.valid r b && a.valid r t && valid l r b t s

def norm : ℕ := Nat.mul 512 R4

def allowance (s : List Arc) (l r b t : ℕ) : ℕ :=
  Nat.add
    (Nat.mul (collect (fun a => a.xcurv l r b) s) (Nat.pow (Nat.sub r l) 2))
    (Nat.mul (Nat.mul 16 (collect (fun a => a.ycurv l r b) s)) (Nat.pow (Nat.sub t b) 2))

def corner (s : List Arc) (err x y : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add err 1)
    (Nat.mul norm (collect (fun a => a.pay x y) s)))
    (Nat.mul norm (collect (fun a => a.credit x y) s))

def check (s : List Arc) (l r b t : ℕ) : Bool :=
  let err := allowance s l r b t
  valid l r b t s && corner s err l b && corner s err l t &&
    corner s err r b && corner s err r t

end LJMesh

namespace LJMesh

def Pass (s : List Arc) (l r : ℕ) : Prop :=
  ∀ x ∈ Set.Icc (axis l) (axis r), ∀ y ∈ Set.Icc (rad 0) (rad 2147483648), total s x y < 0

end LJMesh

namespace LJMesh
open LJChord Set

theorem valid_each {s : List Arc} {l r b t : ℕ} (hv : valid l r b t s) :
    ∀ a ∈ s, a.g.regular l ∧ a.valid l b ∧ a.valid l t ∧ a.valid r b ∧ a.valid r t := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [valid, Bool.and_eq_true] at hv
    obtain ⟨⟨⟨⟨⟨hs,h₀⟩,h₁⟩,h₂⟩,h₃⟩,h⟩ := hv
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hs,h₀,h₁,h₂,h₃⟩
    · exact ih h c hc

theorem total_value {s : List Arc} {x y : ℕ} (hv : ∀ a ∈ s, a.valid x y) :
    (R2:ℝ)*Q*total s (axis x) (rad y) ≤
      (collect (fun a => a.pay x y) s:ℝ) - collect (fun a => a.credit x y) s := by
  induction s with
  | nil => simp [total, collect]
  | cons a s ih =>
    simp only [total, collect, Nat.add_eq, Nat.cast_add]
    rw [mul_add, add_sub_add_comm]
    exact add_le_add (a.value_bound (hv a List.mem_cons_self))
      (ih fun c hc => hv c (List.mem_cons_of_mem _ hc))

/-- The same summation argument applies to both coordinate directions. -/
theorem total_error {s : List Arc} (g : Arc → ℕ) {x y x₀ y₀ x₁ y₁ v D w : ℝ}
    (h : ∀ a ∈ s,
      |a.val x y - chord (a.val x₀ y₀) (a.val x₁ y₁) v| ≤ ((g a:ℝ)/D)*w^2/8) :
    |total s x y - chord (total s x₀ y₀) (total s x₁ y₁) v| ≤
      ((collect g s:ℝ)/D)*w^2/8 := by
  induction s with
  | nil => simp [total, collect, chord]
  | cons a s ih =>
    simp only [total, collect, Nat.add_eq, Nat.cast_add]
    rw [show chord (a.val x₀ y₀ + total s x₀ y₀) (a.val x₁ y₁ + total s x₁ y₁) v =
      chord (a.val x₀ y₀) (a.val x₁ y₁) v +
        chord (total s x₀ y₀) (total s x₁ y₁) v by unfold chord; ring,
      add_sub_add_comm, add_div, add_mul, add_div]
    exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
      (ih fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem scale_pos : 0 < (norm:ℝ)*R2*Q := by
  have h : 0 < (norm:ℝ) := by exact_mod_cast (show 0 < norm by decide)
  exact mul_pos (mul_pos h R2pos) Qpos

/-- A corner comparison reserves one unit in the integer scale in
addition to the full interpolation allowance. -/
theorem corner_upper {s : List Arc} {err x y : ℕ} (hv : ∀ a ∈ s, a.valid x y)
    (hc : corner s err x y) :
    total s (axis x) (rad y) ≤ -((err:ℝ)+1) / ((norm:ℝ)*R2*Q) := by
  have h : err+1 + norm * collect (fun a => a.pay x y) s ≤
      norm * collect (fun a => a.credit x y) s := ble_nat hc
  have hr := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hr
  rw [le_div_iff₀ scale_pos]
  linear_combination (norm:ℝ) * total_value hv + hr

theorem allowance_eq (s : List Arc) {l r b t : ℕ} (hlr : l ≤ r) (hbt : b ≤ t) :
    (allowance s l r b t:ℝ)/((norm:ℝ)*R2*Q) =
      ((collect (fun a => a.xcurv l r b) s:ℝ)/(64*R4*Q)) * (axis r-axis l)^2/8 +
      ((collect (fun a => a.ycurv l r b) s:ℝ)/(4*R2*Q)) * (rad t-rad b)^2/8 := by
  have hpow (m : ℕ) : Nat.pow m 2 = m^2 := rfl
  simp only [allowance, norm, axis, rad, R4, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, hpow,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hlr,
    Nat.cast_sub hbt, R2eq]
  have hp := Rpos
  have hq := Qpos
  field_simp
  ring

/-- Integer checks on the corners and the two curvatures imply a strict
upper bound on the full real rectangle, including all four edges. -/
theorem leaf (s : List Arc) (l r b t : ℕ) (hlr : l ≤ r) (hbt : b ≤ t)
    (hv : check s l r b t = true) :
    ∀ x ∈ Icc (axis l) (axis r), ∀ y ∈ Icc (rad b) (rad t), total s x y < 0 := by
  intro x hx y hy
  simp only [check, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨h,hlb⟩,hlt⟩,hrb⟩,hrt⟩ := hv
  have ha := valid_each h
  have h₀ : ∀ a ∈ s, a.valid l b := fun a ha' => (ha a ha').2.1
  have h₁ : ∀ a ∈ s, a.valid r b := fun a ha' => (ha a ha').2.2.2.1
  have h₂ : ∀ a ∈ s, a.valid l t := fun a ha' => (ha a ha').2.2.1
  have h₃ : ∀ a ∈ s, a.valid r t := fun a ha' => (ha a ha').2.2.2.2
  have hX (w : ℝ) (hw : w ∈ Icc (rad b) (rad t)) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :=
    total_error (s := s) (fun a => a.xcurv l r b)
      (fun a hc => a.errX hlr (h₀ a hc) (h₁ a hc) (ha a hc).1 hw.1 hv)
  have hY (w : ℝ) (hw : w ∈ Icc (axis l) (axis r)) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :=
    total_error (s := s) (fun a => a.ycurv l r b)
      (fun a hc => a.errY hlr hbt (h₀ a hc) (h₁ a hc) (ha a hc).1 hw hv)
  have hub := rectangle_upper (f := total s) hx hy hX hY
    (corner_upper h₀ hlb) (corner_upper h₂ hlt) (corner_upper h₁ hrb) (corner_upper h₃ hrt)
  apply hub.trans_lt
  rw [add_assoc, ← allowance_eq s hlr hbt, ← add_div]
  exact div_neg_of_neg_of_pos (by linarith) scale_pos

end LJMesh

namespace LJMesh
open Set

def Box (s : List Arc) (l r b t : ℕ) : Prop :=
  ∀ x ∈ Icc (axis l) (axis r), ∀ y ∈ Icc (rad b) (rad t), total s x y < 0

theorem tile {s : List Arc} {l r b t : ℕ} (depth code : ℕ)
    (hlr : l ≤ r) (hbt : b ≤ t) (h : verify (check s) depth code l r b t = true) :
    Box s l r b t :=
  verify_sound (check s) (total s) (leaf s) depth code l r b t hlr hbt h

theorem joinX {s : List Arc} {l r b t : ℕ} (m : ℕ)
    (h₁ : Box s l m b t) (h₂ : Box s m r b t) : Box s l r b t := by
  intro x hx y hy
  rcases le_total x (axis m) with h | h
  · exact h₁ x ⟨hx.1,h⟩ y hy
  · exact h₂ x ⟨h,hx.2⟩ y hy

theorem joinY {s : List Arc} {l r b t : ℕ} (m : ℕ)
    (h₁ : Box s l r b m) (h₂ : Box s l r m t) : Box s l r b t := by
  intro x hx y hy
  rcases le_total y (rad m) with h | h
  · exact h₁ x hx y ⟨hy.1,h⟩
  · exact h₂ x hx y ⟨h,hy.2⟩

end LJMesh

namespace LJFixed
open LJCharts LJShift

noncomputable def centers : Fin 3 → ℝ := ![0,1/2,1]

noncomputable def Z : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim centers (fun j => -centers j)

theorem S_zero (r : ℝ) : S r 0 = 1 := by simp [S]

/-- Squared distance to whichever anchor is nearest. -/
noncomputable def near (v u : ℝ) := u - v - |v|

noncomputable def arg (d u r : ℝ) := u + (1+2*r)*d + r^2 - 1/4

theorem mixed_arg (v u r b : ℝ) :
    u + 2*(v+1/2)*(side v*r - (1/2+b)) + (side v*r - (1/2+b))^2 =
      arg |v| (near v u) (r - side v*b) := by
  unfold side arg near
  split
  next h => rw [abs_of_nonneg h]; ring
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

namespace Low
noncomputable def p (h i : Fin 3) : ℝ :=
  ((![![9106,-241356,9106],
     ![0,0,0],
     ![0,0,0]] : Fin 3 → Fin 3 → ℤ) h i : ℝ) / 1000000

noncomputable def q (h i : Fin 3) : ℝ :=
  ((![![126331,-143413,125745],
     ![0,0,0],
     ![0,0,0]] : Fin 3 → Fin 3 → ℤ) h i : ℝ) / 1000000

noncomputable def B (h i : Fin 3) : ℝ :=
  ((![![-179099,47820,-24078],
     ![0,0,0],
     ![0,0,0]] : Fin 3 → Fin 3 → ℤ) h i : ℝ) / 1000000

theorem symmetric : ∀ l ∈ (Finset.univ : Finset (Fin 3)), p l 0 = p l 2 := by
  intro l _
  fin_cases l <;> rfl

noncomputable def weights (l : Fin 3) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (B l) (B l)

set_option maxHeartbeats 900000 in
theorem gram_pp : gram Finset.univ p p =
    ![![82919236/10^12,-2197787736/10^12,82919236/10^12],
     ![-2197787736/10^12,58252718736/10^12,-2197787736/10^12],
     ![82919236/10^12,-2197787736/10^12,82919236/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, p, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_pq : gram Finset.univ p q =
    ![![1150370086/10^12,-1305918778/10^12,1145033970/10^12],
     ![-30490744836/10^12,34613588028/10^12,-30349310220/10^12],
     ![1150370086/10^12,-1305918778/10^12,1145033970/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, p, q, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_qp : gram Finset.univ q p =
    ![![1150370086/10^12,-30490744836/10^12,1150370086/10^12],
     ![-1305918778/10^12,34613588028/10^12,-1305918778/10^12],
     ![1145033970/10^12,-30349310220/10^12,1145033970/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, q, p, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_qq : gram Finset.univ q q =
    ![![15959521561/10^12,-18117507703/10^12,15885491595/10^12],
     ![-18117507703/10^12,20567288569/10^12,-18033467685/10^12],
     ![15885491595/10^12,-18033467685/10^12,15811805025/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, q, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_pB : gram Finset.univ p B =
    ![![-1630875494/10^12,435448920/10^12,-219254268/10^12],
     ![43226618244/10^12,-11541643920/10^12,5811369768/10^12],
     ![-1630875494/10^12,435448920/10^12,-219254268/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, p, B, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_qB : gram Finset.univ q B =
    ![![-22625755769/10^12,6041148420/10^12,-3041797818/10^12],
     ![25685124887/10^12,-6858009660/10^12,3453098214/10^12],
     ![-22520803755/10^12,6013125900/10^12,-3027688110/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, q, B, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_BB : gram Finset.univ B B =
    ![![32076451801/10^12,-8564514180/10^12,4312345722/10^12],
     ![-8564514180/10^12,2286752400/10^12,-1151409960/10^12],
     ![4312345722/10^12,-1151409960/10^12,579750084/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, B, Matrix.cons_val_two]

theorem D_center (f v u : ℝ) :
    D f (shift offsets) Z Finset.univ (charge p q) weights v u =
      ∑ i, ∑ j, (gram Finset.univ p B i j + gram Finset.univ q B i j * depth v) *
        (S f (arg |v| (near v u) (offsets i - centers j)) +
         S f (arg |v| (near v u) (offsets i + centers j))) := by
  unfold D
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (∑ l, charge p q l v i * B l j) =
      gram Finset.univ p B i j + gram Finset.univ q B i j * depth v := by
    rw [gram, gram, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by unfold charge; ring
  simp only [weights, Z, Sum.elim_inl, Sum.elim_inr, shift, mixed_arg, h]
  unfold side
  split <;> simp only [one_mul, neg_one_mul, neg_neg, sub_neg_eq_add] <;> ring

theorem H_center (f : ℝ) :
    H f Z Finset.univ weights / 2 =
      ∑ i, ∑ j, gram Finset.univ B B i j *
        (S f ((centers i - centers j)^2) + S f ((centers i + centers j)^2)) := by
  simp only [H, weights, Z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_neg_eq_add, show (-centers i - centers j)^2 = (centers i + centers j)^2 by ring,
    show (-centers i - -centers j)^2 = (centers i - centers j)^2 by ring]
  unfold gram
  ring

theorem P_center (f v : ℝ) :
    P f (shift offsets) Finset.univ (charge p q) v v 0 =
      five f 0 0 (coeffs Finset.univ p q 1 (depth v) (depth v) (depth v * depth v)) := by
  have hr (i j : Fin 3) : (shift offsets v i - shift offsets v j)^2 =
      (offsets i - offsets j)^2 := by
    rw [shift, shift, ← mul_sub, mul_pow, side_sq, one_mul]
  have hp := collect 1 0 0 f (Or.inl rfl) (cov Finset.univ p q (depth v) (depth v))
  rw [bucket_cov] at hp
  simp only [P_diag, hr, one_mul, mul_zero, zero_mul, zero_add, cov, charge] at hp ⊢
  exact hp

theorem knot_approx (i v : ℕ) (hi : i ≤ 16)
    (hv : LJSinc.knot (10^15) 11 30 10 4 i = v) :
    |S (30/10) ((i:ℝ)/4) - ((v:ℝ)/10^15 - 1)| ≤ 1/10^15 := by
  have h := LJSinc.knot_bound (Q := 10^15) (n := 11) (r := 30) (d := 10)
    (B := 36) (M := 4) (i := i) (by decide) (by decide) (by decide)
    (by omega) (by decide +kernel)
  rw [hv] at h
  simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using h

theorem knot1 :
    |S (30/10) (1/4) - (664996657736036/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 1 1664996657736036 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem knot2 :
    |S (30/10) 1 - (47040002686622/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 4 1047040002686622 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem knot3 :
    |S (30/10) (9/4) - (-217228915036689/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 9 782771084963311 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem knot4 :
    |S (30/10) 4 - (-46569249699821/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 16 953430750300179 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 1200000 in
theorem H_value (f : ℝ) :
    H f Z Finset.univ weights / 2 =
      (67019406086 - 36560876640*S f (1/4) + 19536135288*S f 1 - 2302819920*S f (9/4) + 579750084*S f 4) / 10^12 := by
  rw [H_center, gram_BB]
  norm_num [Fin.sum_univ_three, centers, Matrix.cons_val_two, S_zero]
  ring

theorem H_upper :
    H (30/10) Z Finset.univ weights / 2 ≤ 44098765720 / 10^12 := by
  rw [H_value]
  linarith only [(abs_le.mp knot1).1, (abs_le.mp knot2).2, (abs_le.mp knot3).1, (abs_le.mp knot4).2]

noncomputable def diag0 (f : ℝ) :=
  (58418557208 - 8791150944*S f (1/4) + 165838472*S f 1) / (2*10^12)

noncomputable def diag1 (f : ℝ) :=
  (73817984168 - 126903785224*S f (1/4) + 4590808112*S f 1) / (2*10^12)

noncomputable def diag2 (f : ℝ) :=
  (52338615155 - 72301950776*S f (1/4) + 31770983190*S f 1) / (2*10^12)

set_option maxHeartbeats 1000000 in
theorem P_value (f v : ℝ) :
    P f (shift offsets) Finset.univ (charge p q) v v 0 / 2 =
      diag0 f + diag1 f * depth v + diag2 f * (depth v)^2 := by
  rw [P_center]
  norm_num [five, coeffs, buckets, gram_pp, gram_qp, gram_pq, gram_qq, diag0, diag1, diag2,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, S_zero]
  ring

theorem P_upper (v : ℝ) :
    P (30/10) (shift offsets) Finset.univ (charge p q) v v 0 / 2 ≤
      (26290136128 - 5178328617*depth v + 2876283338*(depth v)^2) / 10^12 := by
  have hg : 0 ≤ depth v := le_min (by norm_num) (abs_nonneg v)
  have h0 : diag0 (30/10) ≤ 26290136128 / 10^12 := by
    unfold diag0
    linarith only [(abs_le.mp knot1).1, (abs_le.mp knot2).2]
  have h1 : diag1 (30/10) ≤ -5178328617 / 10^12 := by
    unfold diag1
    linarith only [(abs_le.mp knot1).1, (abs_le.mp knot2).2]
  have h2 : diag2 (30/10) ≤ 2876283338 / 10^12 := by
    unfold diag2
    linarith only [(abs_le.mp knot1).1, (abs_le.mp knot2).2]
  rw [P_value]
  linarith only [h0, mul_le_mul_of_nonneg_right h1 hg,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (depth v))]

noncomputable def waves (d u g : ℝ) :=
  (-219254268 - 3041797818*g) / 10^12 * S (30/10) (u-2*d+2) +
  (6246818688 + 9494246634*g) / 10^12 * S (30/10) (u-d+3/4) +
  (-15022649176 - 55137209308*g) / 10^12 * S (30/10) u +
  (87324134328 + 63424524094*g) / 10^12 * S (30/10) (u+d-1/4) +
  (-15022649176 - 54941414988*g) / 10^12 * S (30/10) (u+2*d) +
  (6246818688 + 9466224114*g) / 10^12 * S (30/10) (u+3*d+3/4) +
  (-219254268 - 3027688110*g) / 10^12 * S (30/10) (u+4*d+2)

set_option maxHeartbeats 1200000 in
theorem D_value (v u : ℝ) :
    D (30/10) (shift offsets) Z Finset.univ (charge p q) weights v u =
      waves |v| (near v u) (depth v) := by
  rw [D_center, gram_pB, gram_qB]
  norm_num [Fin.sum_univ_three, centers, offsets, Matrix.cons_val_two, arg, waves]
  ring_nf

set_option maxHeartbeats 1700000 in
theorem chart_same (x y xy : ℝ) :
    coeffs Finset.univ p q (1) x y xy =
    ![(82919236 + 1150370086*x + 1145033970*y + 15885491595*xy)/10^12,
      (-4395575472 - 31796663614*x - 31655228998*y - 36150975388*xy)/10^12,
      (58418557208 + 36908992084*x + 36908992084*y + 52338615155*xy)/10^12,
      (-4395575472 - 31655228998*x - 31796663614*y - 36150975388*xy)/10^12,
      (82919236 + 1145033970*x + 1150370086*y + 15885491595*xy)/10^12] := by
  funext i
  fin_cases i <;> norm_num [coeffs, buckets, gram_pp, gram_qp, gram_pq, gram_qq,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

set_option maxHeartbeats 1700000 in
theorem chart_opp (x y xy : ℝ) :
    coeffs Finset.univ p q (-1) x y xy =
    ![(82919236 + 1150370086*x + 1150370086*y + 15959521561*xy)/10^12,
      (-4395575472 - 31796663614*x - 31796663614*y - 36235015406*xy)/10^12,
      (58418557208 + 36908992084*x + 36908992084*y + 52338271759*xy)/10^12,
      (-4395575472 - 31655228998*x - 31655228998*y - 36066935370*xy)/10^12,
      (82919236 + 1145033970*x + 1145033970*y + 15811805025*xy)/10^12] := by
  funext i
  fin_cases i <;> norm_num [coeffs, buckets, gram_pp, gram_qp, gram_pq, gram_qq,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

end Low

namespace High
noncomputable def p (h i : Fin 3) : ℝ :=
  ((![![47360,20605,47360],
     ![-53856,497185,-53856],
     ![0,0,0]] : Fin 3 → Fin 3 → ℤ) h i : ℝ) / 1000000

noncomputable def q (h i : Fin 3) : ℝ :=
  ((![![-70092,16806,-15060],
     ![69439,-107882,83896],
     ![0,0,0]] : Fin 3 → Fin 3 → ℤ) h i : ℝ) / 1000000

noncomputable def B (h i : Fin 3) : ℝ :=
  ((![![39161,11429,37517],
     ![-64947,626720,-116474],
     ![0,0,0]] : Fin 3 → Fin 3 → ℤ) h i : ℝ) / 1000000

theorem symmetric : ∀ l ∈ (Finset.univ : Finset (Fin 3)), p l 0 = p l 2 := by
  intro l _
  fin_cases l <;> rfl

noncomputable def weights (l : Fin 3) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (B l) (B l)

set_option maxHeartbeats 900000 in
theorem gram_pp : gram Finset.univ p p =
    ![![5143438336/10^12,-25800542560/10^12,5143438336/10^12],
     ![-25800542560/10^12,247617490250/10^12,-25800542560/10^12],
     ![5143438336/10^12,-25800542560/10^12,5143438336/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, p, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_pq : gram Finset.univ p q =
    ![![-7059263904/10^12,6606025152/10^12,-5231544576/10^12],
     ![33079783555/10^12,-53291024540/10^12,41401521460/10^12],
     ![-7059263904/10^12,6606025152/10^12,-5231544576/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, p, q, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_qp : gram Finset.univ q p =
    ![![-7059263904/10^12,33079783555/10^12,-7059263904/10^12],
     ![6606025152/10^12,-53291024540/10^12,6606025152/10^12],
     ![-5231544576/10^12,41401521460/10^12,-5231544576/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, q, p, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_qq : gram Finset.univ q q =
    ![![9734663185/10^12,-8669184350/10^12,6881239864/10^12],
     ![-8669184350/10^12,11920967560/10^12,-9303966632/10^12],
     ![6881239864/10^12,-9303966632/10^12,7265342416/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, q, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_pB : gram Finset.univ p B =
    ![![5352450592/10^12,-33211354880/10^12,8049628864/10^12],
     ![-31483761790/10^12,311831277745/10^12,-57136087905/10^12],
     ![5352450592/10^12,-33211354880/10^12,8049628864/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, p, B, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_qB : gram Finset.univ q B =
    ![![-7254727545/10^12,42717728612/10^12,-10717479650/10^12],
     ![7664752020/10^12,-67419731266/10^12,13195958770/10^12],
     ![-6038558172/10^12,52407180380/10^12,-10336708724/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, q, B, Matrix.cons_val_two]

set_option maxHeartbeats 900000 in
theorem gram_BB : gram Finset.univ B B =
    ![![5751696730/10^12,-40256012771/10^12,9033840115/10^12],
     ![-40256012771/10^12,392908580441/10^12,-72567803487/10^12],
     ![9033840115/10^12,-72567803487/10^12,14973717965/10^12]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Fin.sum_univ_three, B, Matrix.cons_val_two]

theorem D_center (f v u : ℝ) :
    D f (shift offsets) Z Finset.univ (charge p q) weights v u =
      ∑ i, ∑ j, (gram Finset.univ p B i j + gram Finset.univ q B i j * depth v) *
        (S f (arg |v| (near v u) (offsets i - centers j)) +
         S f (arg |v| (near v u) (offsets i + centers j))) := by
  unfold D
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (∑ l, charge p q l v i * B l j) =
      gram Finset.univ p B i j + gram Finset.univ q B i j * depth v := by
    rw [gram, gram, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by unfold charge; ring
  simp only [weights, Z, Sum.elim_inl, Sum.elim_inr, shift, mixed_arg, h]
  unfold side
  split <;> simp only [one_mul, neg_one_mul, neg_neg, sub_neg_eq_add] <;> ring

theorem H_center (f : ℝ) :
    H f Z Finset.univ weights / 2 =
      ∑ i, ∑ j, gram Finset.univ B B i j *
        (S f ((centers i - centers j)^2) + S f ((centers i + centers j)^2)) := by
  simp only [H, weights, Z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_neg_eq_add, show (-centers i - centers j)^2 = (centers i + centers j)^2 by ring,
    show (-centers i - -centers j)^2 = (centers i - centers j)^2 by ring]
  unfold gram
  ring

theorem P_center (f v : ℝ) :
    P f (shift offsets) Finset.univ (charge p q) v v 0 =
      five f 0 0 (coeffs Finset.univ p q 1 (depth v) (depth v) (depth v * depth v)) := by
  have hr (i j : Fin 3) : (shift offsets v i - shift offsets v j)^2 =
      (offsets i - offsets j)^2 := by
    rw [shift, shift, ← mul_sub, mul_pow, side_sq, one_mul]
  have hp := collect 1 0 0 f (Or.inl rfl) (cov Finset.univ p q (depth v) (depth v))
  rw [bucket_cov] at hp
  simp only [P_diag, hr, one_mul, mul_zero, zero_mul, zero_add, cov, charge] at hp ⊢
  exact hp

theorem knot_approx (i v : ℕ) (hi : i ≤ 16)
    (hv : LJSinc.knot (10^15) 11 39 10 4 i = v) :
    |S (39/10) ((i:ℝ)/4) - ((v:ℝ)/10^15 - 1)| ≤ 1/10^15 := by
  have h := LJSinc.knot_bound (Q := 10^15) (n := 11) (r := 39) (d := 10)
    (B := 61) (M := 4) (i := i) (by decide) (by decide) (by decide)
    (by omega) (by decide +kernel)
  rw [hv] at h
  simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using h

theorem knot1 :
    |S (39/10) (1/4) - (476389597437881/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 1 1476389597437881 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem knot2 :
    |S (39/10) 1 - (-176350297226660/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 4 823649702773340 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem knot3 :
    |S (39/10) (9/4) - (-71754532964079/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 9 928245467035921 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem knot4 :
    |S (39/10) 4 - (128018377612128/10^15)| ≤ 1/10^15 := by
  have h := knot_approx 16 1128018377612128 (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 1200000 in
theorem H_value (f : ℝ) :
    H f Z Finset.univ weights / 2 =
      (419385691866 - 306159658058*S f (1/4) + 429043940901*S f 1 - 145135606974*S f (9/4) + 14973717965*S f 4) / 10^12 := by
  rw [H_center, gram_BB]
  norm_num [Fin.sum_univ_three, centers, Matrix.cons_val_two, S_zero]
  ring

theorem H_upper :
    H (39/10) Z Finset.univ weights / 2 ≤ 210203437887 / 10^12 := by
  rw [H_value]
  linarith only [(abs_le.mp knot1).1, (abs_le.mp knot2).2, (abs_le.mp knot3).1, (abs_le.mp knot4).2]

noncomputable def diag0 (f : ℝ) :=
  (257904366922 - 103202170240*S f (1/4) + 10286876672*S f 1) / (2*10^12)

noncomputable def diag1 (f : ℝ) :=
  (-131163666040 + 175386710638*S f (1/4) - 24581616960*S f 1) / (2*10^12)

noncomputable def diag2 (f : ℝ) :=
  (28920973161 - 35946301964*S f (1/4) + 13762479728*S f 1) / (2*10^12)

set_option maxHeartbeats 1000000 in
theorem P_value (f v : ℝ) :
    P f (shift offsets) Finset.univ (charge p q) v v 0 / 2 =
      diag0 f + diag1 f * depth v + diag2 f * (depth v)^2 := by
  rw [P_center]
  norm_num [five, coeffs, buckets, gram_pp, gram_qp, gram_pq, gram_qq, diag0, diag1, diag2,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, S_zero]
  ring

theorem P_upper (v : ℝ) :
    P (39/10) (shift offsets) Finset.univ (charge p q) v v 0 / 2 ≤
      (103462916415 - 21638143053*depth v + 4684755725*(depth v)^2) / 10^12 := by
  have hg : 0 ≤ depth v := le_min (by norm_num) (abs_nonneg v)
  have h0 : diag0 (39/10) ≤ 103462916415 / 10^12 := by
    unfold diag0
    linarith only [(abs_le.mp knot1).1, (abs_le.mp knot2).2]
  have h1 : diag1 (39/10) ≤ -21638143053 / 10^12 := by
    unfold diag1
    linarith only [(abs_le.mp knot1).2, (abs_le.mp knot2).1]
  have h2 : diag2 (39/10) ≤ 4684755725 / 10^12 := by
    unfold diag2
    linarith only [(abs_le.mp knot1).1, (abs_le.mp knot2).2]
  rw [P_value]
  linarith only [h0, mul_le_mul_of_nonneg_right h1 hg,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (depth v))]

noncomputable def waves (d u g : ℝ) :=
  (8049628864 - 10717479650*g) / 10^12 * S (39/10) (u-2*d+2) +
  (-90347442785 + 55913687382*g) / 10^12 * S (39/10) (u-d+3/4) +
  (330585807793 - 92265895080*g) / 10^12 * S (39/10) u +
  (-129390233340 + 110454413032*g) / 10^12 * S (39/10) (u+d-1/4) +
  (330585807793 - 90214327260*g) / 10^12 * S (39/10) (u+2*d) +
  (-90347442785 + 65603139150*g) / 10^12 * S (39/10) (u+3*d+3/4) +
  (8049628864 - 10336708724*g) / 10^12 * S (39/10) (u+4*d+2)

set_option maxHeartbeats 1200000 in
theorem D_value (v u : ℝ) :
    D (39/10) (shift offsets) Z Finset.univ (charge p q) weights v u =
      waves |v| (near v u) (depth v) := by
  rw [D_center, gram_pB, gram_qB]
  norm_num [Fin.sum_univ_three, centers, offsets, Matrix.cons_val_two, arg, waves]
  ring_nf

set_option maxHeartbeats 1700000 in
theorem chart_same (x y xy : ℝ) :
    coeffs Finset.univ p q (1) x y xy =
    ![(5143438336 - 7059263904*x - 5231544576*y + 6881239864*xy)/10^12,
      (-51601085120 + 39685808707*x + 48007546612*y - 17973150982*xy)/10^12,
      (257904366922 - 65581833020*x - 65581833020*y + 28920973161*xy)/10^12,
      (-51601085120 + 48007546612*x + 39685808707*y - 17973150982*xy)/10^12,
      (5143438336 - 5231544576*x - 7059263904*y + 6881239864*xy)/10^12] := by
  funext i
  fin_cases i <;> norm_num [coeffs, buckets, gram_pp, gram_qp, gram_pq, gram_qq,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

set_option maxHeartbeats 1700000 in
theorem chart_opp (x y xy : ℝ) :
    coeffs Finset.univ p q (-1) x y xy =
    ![(5143438336 - 7059263904*x - 7059263904*y + 9734663185*xy)/10^12,
      (-51601085120 + 39685808707*x + 39685808707*y - 17338368700*xy)/10^12,
      (257904366922 - 65581833020*x - 65581833020*y + 25683447288*xy)/10^12,
      (-51601085120 + 48007546612*x + 48007546612*y - 18607933264*xy)/10^12,
      (5143438336 - 5231544576*x - 5231544576*y + 7265342416*xy)/10^12] := by
  funext i
  fin_cases i <;> norm_num [coeffs, buckets, gram_pp, gram_qp, gram_pq, gram_qq,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

end High

end LJFixed

namespace LJFixed
open LJMesh LJForce LJShift LJEnergy

/-- Integer coefficients for work, score and the ten shifted interactions.
A factor of four clears halves from the clipped velocity and the middle
coefficient. Each vector of charges has denominator one million. -/
structure PairRow where
  q : Poly
  g : Poly
  wL0 : Poly
  wL1 : Poly
  wL2 : Poly
  wL3 : Poly
  wL4 : Poly
  wH0 : Poly
  wH1 : Poly
  wH2 : Poly
  wH3 : Poly
  wH4 : Poly

noncomputable def PairRow.val (r : PairRow) (d s : ℝ) :=
  r.q.atR d + r.g.atR d * C 1 s +
  209504000000 * LJCurve.h s + 242856000000 * score s +
  r.wL0.atR d * S (30/10) (s-2*d+1) +
  r.wL1.atR d * S (30/10) (s-d+1/4) +
  r.wL2.atR d * S (30/10) s +
  r.wL3.atR d * S (30/10) (s+d+1/4) +
  r.wL4.atR d * S (30/10) (s+2*d+1) +
  r.wH0.atR d * S (39/10) (s-2*d+1) +
  r.wH1.atR d * S (39/10) (s-d+1/4) +
  r.wH2.atR d * S (39/10) s +
  r.wH3.atR d * S (39/10) (s+d+1/4) +
  r.wH4.atR d * S (39/10) (s+2*d+1)

def row0 : PairRow :=
  ⟨⟨-97520000000, -12420000000, 0⟩, ⟨0, 0, 1045060000000⟩,
   ⟨331676944, 4601480344, 0⟩, ⟨-17582301888, -127186654456, 0⟩,
   ⟨233674228832, 147635968336, 0⟩, ⟨-17582301888, -126620915992, 0⟩,
   ⟨331676944, 4580135880, 0⟩, ⟨20573753344, -28237055616, 0⟩,
   ⟨-206404340480, 158743234828, 0⟩, ⟨1031617467688, -262327332080, 0⟩,
   ⟨-206404340480, 192030186448, 0⟩, ⟨20573753344, -20926178304, 0⟩⟩

def row1 : PairRow :=
  ⟨⟨-134780000000, 12420000000, 0⟩, ⟨0, 0, 1045060000000⟩,
   ⟨157073525635, -99893085450, 0⟩, ⟨-723652436052, 343526768320, 0⟩,
   ⟨1147629670235, -461667659266, 0⟩, ⟨-723652436052, 344092506784, 0⟩,
   ⟨157073525635, -99914429914, 0⟩, ⟨8760061240, -20361260880, 0⟩,
   ⟨157997432596, -84191280556, 0⟩, ⟨504924229897, 88801493114, 0⟩,
   ⟨157997432596, -50904328936, 0⟩, ⟨8760061240, -13050383568, 0⟩⟩

def row2 : PairRow :=
  ⟨⟨-134780000000, 0, 0⟩, ⟨0, 0, -209504000000⟩,
   ⟨157073525635, 0, 0⟩, ⟨-723652436052, 0, 0⟩,
   ⟨1147629670235, 0, 0⟩, ⟨-723652436052, 0, 0⟩,
   ⟨157073525635, 0, 0⟩, ⟨8760061240, 0, 0⟩,
   ⟨157997432596, 0, 0⟩, ⟨504924229897, 0, 0⟩,
   ⟨157997432596, 0, 0⟩, ⟨8760061240, 0, 0⟩⟩

def row3 : PairRow :=
  ⟨⟨-116150000000, 0, 0⟩, ⟨0, 1881846000000, -209504000000⟩,
   ⟨7233897460, 0, 0⟩, ⟨-208362283572, 0, 0⟩,
   ⟨455128181336, 0, 0⟩, ⟨-207513675876, 0, 0⟩,
   ⟨7201880764, 0, 0⟩, ⟨-21781830080, 0, 0⟩,
   ⟨31710511762, 0, 0⟩, ⟨638126469568, 0, 0⟩,
   ⟨81640939192, 0, 0⟩, ⟨-10815514112, 0, 0⟩⟩

def row4 : PairRow :=
  ⟨⟨-116150000000, 0, 0⟩, ⟨0, 0, 1045060000000⟩,
   ⟨7217889112, 47667147017, -31770983190⟩, ⟨-207937979724, -108735795396, 72301950776⟩,
   ⟨455128181336, 157015845465, -104677230310⟩, ⟨-207937979724, -108170056932, 72301950776⟩,
   ⟨7217889112, 47645802553, -31770983190⟩, ⟨-16298672096, 16988280936, -13762479728⟩,
   ⟨56675725477, -70562928756, 35946301964⟩, ⟨638126469568, 86762919483, -57841946322⟩,
   ⟨56675725477, -37275977136, 35946301964⟩, ⟨-16298672096, 24299158248, -13762479728⟩⟩

def row6 : PairRow :=
  ⟨⟨-97520000000, -12420000000, 0⟩, ⟨0, 0, 1045060000000⟩,
   ⟨-143304017105, 100358609710, 0⟩, ⟨308532836766, -344596746892, 0⟩,
   ⟨-237370216999, 461665598890, 0⟩, ⟨307020116442, -343022528212, 0⟩,
   ⟨-141974568281, 99450966030, 0⟩, ⟨-67038215321, 30170923494, 0⟩,
   ⟨-50359022180, 54713022628, 0⟩, ⟨800466442096, -108226648352, 0⟩,
   ⟨-38932941104, 80382586864, 0⟩, ⟨-44814328400, 22665876192, 0⟩⟩

def row7 : PairRow :=
  ⟨⟨-97520000000, -12420000000, 0⟩, ⟨0, 0, 1045060000000⟩,
   ⟨331676944, 4601480344, 15959521561⟩, ⟨-17582301888, -127186654456, -36235015406⟩,
   ⟨233674228832, 147635968336, 52338271759⟩, ⟨-17582301888, -126620915992, -36066935370⟩,
   ⟨331676944, 4580135880, 15811805025⟩, ⟨20573753344, -28237055616, 9734663185⟩,
   ⟨-206404340480, 158743234828, -17338368700⟩, ⟨1031617467688, -262327332080, 25683447288⟩,
   ⟨-206404340480, 192030186448, -18607933264⟩, ⟨20573753344, -20926178304, 7265342416⟩⟩

def row9 : PairRow :=
  ⟨⟨-134780000000, 0, 0⟩, ⟨0, 3763692000000, -209504000000⟩,
   ⟨157771812025, 0, 0⟩, ⟨-725257403910, 0, 0⟩,
   ⟨1147626579671, 0, 0⟩, ⟨-722047468194, 0, 0⟩,
   ⟨156378329809, 0, 0⟩, ⟨23474555161, 0, 0⟩,
   ⟨113780045704, 0, 0⟩, ⟨475786497040, 0, 0⟩,
   ⟨202214819488, 0, 0⟩, ⟨23183300176, 0, 0⟩⟩

def pairRow : ℕ → PairRow
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 6 => row6
  | 7 => row7
  | _ => row9

/-- On the lower interval of d use s = 1 + y. On the upper interval use
s = d² + y. Each of the ten wave arguments shifts s by a linear function. -/
def pairArcs (i : ℕ) (hi : Bool) : List Arc :=
  let r := pairRow i
  let g : Poly := if hi then ⟨0,0,4⟩ else ⟨4,0,0⟩
  [⟨r.q, .fixed, ⟨0,0,0⟩⟩,
   ⟨r.g, .force, g⟩,
   ⟨⟨209504000000,0,0⟩, .dilation, g⟩,
   ⟨⟨242856000000,0,0⟩, .energy, g⟩,
   ⟨r.wL0, .sincL, if hi then ⟨4,-8,4⟩ else ⟨8,-8,0⟩⟩,
   ⟨r.wL1, .sincL, if hi then ⟨1,-4,4⟩ else ⟨5,-4,0⟩⟩,
   ⟨r.wL2, .sincL, g⟩,
   ⟨r.wL3, .sincL, if hi then ⟨1,4,4⟩ else ⟨5,4,0⟩⟩,
   ⟨r.wL4, .sincL, if hi then ⟨4,8,4⟩ else ⟨8,8,0⟩⟩,
   ⟨r.wH0, .sincH, if hi then ⟨4,-8,4⟩ else ⟨8,-8,0⟩⟩,
   ⟨r.wH1, .sincH, if hi then ⟨1,-4,4⟩ else ⟨5,-4,0⟩⟩,
   ⟨r.wH2, .sincH, g⟩,
   ⟨r.wH3, .sincH, if hi then ⟨1,4,4⟩ else ⟨5,4,0⟩⟩,
   ⟨r.wH4, .sincH, if hi then ⟨4,8,4⟩ else ⟨8,8,0⟩⟩]

def siteQ (j : Bool) : Poly :=
  if j then ⟨-149589005149, 0, 0⟩ else ⟨-243039526696, 16934113320, 30244156252⟩

def siteG0 (j : Bool) : Poly :=
  if j then ⟨6701000000, 91350000000, -209504000000⟩ else ⟨947624000000, -2417778000000, 1045060000000⟩

def siteG1 (j : Bool) : Poly :=
  if j then ⟨1888547000000, 3672342000000, -209504000000⟩ else ⟨947624000000, 2417778000000, 1045060000000⟩

def siteL0 (j : Bool) : Poly :=
  if j then ⟨-19127803980, 0, 0⟩ else ⟨-877017072, -12167191272, 0⟩

def siteL1 (j : Bool) : Poly :=
  if j then ⟨81952754556, 0, 0⟩ else ⟨24987274752, 37976986536, 0⟩

def siteL2 (j : Bool) : Poly :=
  if j then ⟨-390913852552, 0, 0⟩ else ⟨-60090596704, -220548837232, 0⟩

def siteL3 (j : Bool) : Poly :=
  if j then ⟨729843681876, 0, 0⟩ else ⟨349296537312, 253698096376, 0⟩

def siteL4 (j : Bool) : Poly :=
  if j then ⟨-389739086632, 0, 0⟩ else ⟨-60090596704, -219765659952, 0⟩

def siteL5 (j : Bool) : Poly :=
  if j then ⟨81784619436, 0, 0⟩ else ⟨24987274752, 37864896456, 0⟩

def siteL6 (j : Bool) : Poly :=
  if j then ⟨-19043145732, 0, 0⟩ else ⟨-877017072, -12110752440, 0⟩

def siteH0 (j : Bool) : Poly :=
  if j then ⟨-32106362444, 0, 0⟩ else ⟨32198515456, -42869918600, 0⟩

def siteH1 (j : Bool) : Poly :=
  if j then ⟨-25907646848, 0, 0⟩ else ⟨-361389771140, 223654749528, 0⟩

def siteH2 (j : Bool) : Poly :=
  if j then ⟨768747860692, 0, 0⟩ else ⟨1322343231172, -369063580320, 0⟩

def siteH3 (j : Bool) : Poly :=
  if j then ⟨145165544832, 0, 0⟩ else ⟨-517560933360, 441817652128, 0⟩

def siteH4 (j : Bool) : Poly :=
  if j then ⟨781057267612, 0, 0⟩ else ⟨1322343231172, -360857309040, 0⟩

def siteH5 (j : Bool) : Poly :=
  if j then ⟨32229063760, 0, 0⟩ else ⟨-361389771140, 262412556600, 0⟩

def siteH6 (j : Bool) : Poly :=
  if j then ⟨-29821736888, 0, 0⟩ else ⟨32198515456, -41346834896, 0⟩

noncomputable def siteTerm (p : Poly) (d : ℝ) : ℝ := p.atR d / (4*10^12)

noncomputable def siteEval (j : Bool) (d u : ℝ) : ℝ :=
  siteTerm (siteQ j) d +
  siteTerm (siteG0 j) d * C 1 u +
  siteTerm (siteG1 j) d * C 1 (u+2*d) +
  52376/10^6 * (LJCurve.h u + LJCurve.h (u+2*d)) +
  60714/10^6 * (score u + score (u+2*d)) +
  siteTerm (siteL0 j) d * S (30/10) (u-2*d+2) +
  siteTerm (siteL1 j) d * S (30/10) (u-d+3/4) +
  siteTerm (siteL2 j) d * S (30/10) u +
  siteTerm (siteL3 j) d * S (30/10) (u+d-1/4) +
  siteTerm (siteL4 j) d * S (30/10) (u+2*d) +
  siteTerm (siteL5 j) d * S (30/10) (u+3*d+3/4) +
  siteTerm (siteL6 j) d * S (30/10) (u+4*d+2) +
  siteTerm (siteH0 j) d * S (39/10) (u-2*d+2) +
  siteTerm (siteH1 j) d * S (39/10) (u-d+3/4) +
  siteTerm (siteH2 j) d * S (39/10) u +
  siteTerm (siteH3 j) d * S (39/10) (u+d-1/4) +
  siteTerm (siteH4 j) d * S (39/10) (u+2*d) +
  siteTerm (siteH5 j) d * S (39/10) (u+3*d+3/4) +
  siteTerm (siteH6 j) d * S (39/10) (u+4*d+2)

def SitePass : Prop :=
  ∀ d u : ℝ, 0 ≤ d → 1 ≤ u → (d-1/2)^2 ≤ u →
    (d ≤ 3/2 → siteEval false d u < 0) ∧ (3/2 ≤ d → siteEval true d u < 0)

/-- Divide the ordinate into the two rectangular charts at d = 3/2.
The first polynomial of each arc uses scale 4·10¹², and its argument uses scale 4. -/
def siteArcs (hi : Bool) : List Arc :=
  let k : Poly := ⟨209504000000, 0, 0⟩
  let β : Poly := ⟨242856000000, 0, 0⟩
  let u : Poly := if hi then ⟨1, -4, 4⟩ else ⟨4, 0, 0⟩
  let v : Poly := if hi then ⟨1, 4, 4⟩ else ⟨4, 8, 0⟩
  [⟨siteQ hi, .fixed, ⟨0, 0, 0⟩⟩,
   ⟨siteG0 hi, .force, u⟩, ⟨siteG1 hi, .force, v⟩,
   ⟨k, .dilation, u⟩, ⟨k, .dilation, v⟩, ⟨β, .energy, u⟩, ⟨β, .energy, v⟩,
   ⟨siteL0 hi, .sincL, if hi then ⟨9, -12, 4⟩ else ⟨12, -8, 0⟩⟩,
   ⟨siteL1 hi, .sincL, if hi then ⟨4, -8, 4⟩ else ⟨7, -4, 0⟩⟩,
   ⟨siteL2 hi, .sincL, u⟩,
   ⟨siteL3 hi, .sincL, if hi then ⟨0, 0, 4⟩ else ⟨3, 4, 0⟩⟩,
   ⟨siteL4 hi, .sincL, v⟩,
   ⟨siteL5 hi, .sincL, if hi then ⟨4, 8, 4⟩ else ⟨7, 12, 0⟩⟩,
   ⟨siteL6 hi, .sincL, if hi then ⟨9, 12, 4⟩ else ⟨12, 16, 0⟩⟩,
   ⟨siteH0 hi, .sincH, if hi then ⟨9, -12, 4⟩ else ⟨12, -8, 0⟩⟩,
   ⟨siteH1 hi, .sincH, if hi then ⟨4, -8, 4⟩ else ⟨7, -4, 0⟩⟩,
   ⟨siteH2 hi, .sincH, u⟩,
   ⟨siteH3 hi, .sincH, if hi then ⟨0, 0, 4⟩ else ⟨3, 4, 0⟩⟩,
   ⟨siteH4 hi, .sincH, v⟩,
   ⟨siteH5 hi, .sincH, if hi then ⟨4, 8, 4⟩ else ⟨7, 12, 0⟩⟩,
   ⟨siteH6 hi, .sincH, if hi then ⟨9, 12, 4⟩ else ⟨12, 16, 0⟩⟩]

end LJFixed

namespace LJFixed
open LJCharts LJScalar LJShift LJEnergy LJForce LJMesh

noncomputable def siteConstant (g : ℝ) :=
  (-60759881674 + 4233528330*g + 7561039063*g^2) / 10^12

noncomputable def anchors (a k β d u g : ℝ) :=
  (-(d-1/2)*(1/2-a*g) - k*(d-1/2)^2)*C 1 u +
  ((d+1/2)*(1/2+a*g) - k*(d+1/2)^2)*C 1 (u+2*d) +
  k*(LJCurve.h u + LJCurve.h (u+2*d)) +
  β*(score u + score (u+2*d))

theorem anchors_value (a k β v u : ℝ) :
    site a k v u + β*(score u + score (u-2*v)) =
      anchors a k β |v| (near v u) (depth v) := by
  unfold site axial
  rw [orient_clip]
  unfold near side anchors LJCurve.h
  split
  next h => rw [abs_of_nonneg h]; ring_nf
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring_nf


noncomputable def siteAux (d u g : ℝ) :=
  siteConstant g + anchors (313641/10^6) (52376/10^6) (60714/10^6) d u g +
    Low.waves d u g + High.waves d u g

set_option maxHeartbeats 2800000 in
theorem aux_eval (j : Bool) (d u : ℝ) :
    siteAux d u (if j then 3/2 else d) = siteEval j d u := by
  cases j <;>
    norm_num [siteAux, siteConstant, anchors, Low.waves, High.waves, siteEval, siteTerm, Poly.atR, siteQ,
      siteG0, siteG1, siteL0, siteL1, siteL2, siteL3, siteL4, siteL5, siteL6, siteH0, siteH1, siteH2, siteH3, siteH4, siteH5, siteH6] <;> ring

theorem aux_negative (h : SitePass) (v u : ℝ) (hu : 1 ≤ u) (hp : (v+1/2)^2 ≤ u)
    (hv : 1 ≤ u-2*v) : siteAux |v| (near v u) (depth v) < 0 := by
  have hn : 1 ≤ near v u ∧ (|v|-1/2)^2 ≤ near v u := by
    unfold near
    rcases le_total 0 v with h0 | h0
    · rw [abs_of_nonneg h0]
      constructor <;> linarith only [hp, hv]
    · rw [abs_of_nonpos h0]
      constructor <;> linarith only [hp, hu]
  obtain ⟨hl, hr⟩ := h |v| (near v u) (abs_nonneg v) hn.1 hn.2
  unfold depth
  rcases le_total |v| (3/2) with hl' | hr'
  · rw [min_eq_right hl']
    exact (aux_eval false |v| (near v u)).trans_lt (hl hl')
  · rw [min_eq_left hr']
    exact (aux_eval true |v| (near v u)).trans_lt (hr hr')

end LJFixed

namespace LJFixed
open LJCharts LJScalar LJShift LJEnergy LJForce
open OMA.S_lennard_jones_cluster_minimal_pair_distance

theorem constant_upper (v : ℝ) :
    (P (30/10) (shift offsets) Finset.univ (charge Low.p Low.q) v v 0 +
      P (39/10) (shift offsets) Finset.univ (charge High.p High.q) v v 0) / 2 +
    (11-1) * (allowance (12190/10^6) (3105/10^6)) v +
    (H (30/10) Z Finset.univ Low.weights + H (39/10) Z Finset.univ High.weights) / (2*11) -
    60714/10^6 * ((4432/100)/11) - 1/11 ≤ siteConstant (depth v) := by
  unfold allowance siteConstant
  linarith only [Low.P_upper v, High.P_upper v, Low.H_upper, High.H_upper]

theorem site_suffice (h : SitePass) :
    SiteBound 11 (4432/100) (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10)
      (allowance (12190/10^6) (3105/10^6)) (shift offsets) Z Finset.univ
      (charge Low.p Low.q) (charge High.p High.q) Low.weights High.weights := by
  intro v u hu hp hv
  have hneg := aux_negative h v u hu hp hv
  unfold siteAux at hneg
  rw [Low.D_value, High.D_value]
  linarith only [hneg, constant_upper v,
    anchors_value (313641/10^6) (52376/10^6) (60714/10^6) v u]

def PairPass : Prop :=
  Eight (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6) Finset.univ Low.p Low.q High.p High.q)

theorem exclude13 (hp : PairPass) (hs : SitePass) : Exclusion 13 (4432/100) := by
  have he := eight_suffice _ _ _ _ _ _ _ _ _ _ _ _ Low.symmetric High.symmetric hp
  have hn : (13:ℝ)-2 = 11 := by norm_num
  apply sufficient (4432/100) (313641/10^6) (52376/10^6) (60320/10^6) (60714/10^6)
    (30/10) (39/10) (allowance (12190/10^6) (3105/10^6)) (shift offsets) Z Finset.univ
    (charge Low.p Low.q) (charge High.p High.q) Low.weights High.weights
  all_goals first | norm_num1; done | exact he | (push_cast; rw [hn]; exact site_suffice hs)
end LJFixed

namespace LJFixed
open LJCharts LJForce LJShift LJMesh LJEnergy
theorem energy_form (k β s : ℝ) (hs : 1 ≤ s) :
    (k+4*β)/s^3 - (2*k+4*β)/s^6 = k * LJCurve.h s + β * score s := by
  have hs' : 0 < s := by linarith only [hs]
  unfold LJCurve.h C score
  field_simp
  ring


set_option maxHeartbeats 1800000 in
theorem row0_eq (d s : ℝ) (hs : 1 ≤ s) :
    row0.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q 1 d s d 0 0) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_same, High.chart_same]
  norm_num [PairRow.val, row0, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

set_option maxHeartbeats 1800000 in
theorem row1_eq (d s : ℝ) (hs : 1 ≤ s) :
    row1.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q 1 d s (3/2) (3/2-d) (3/2*(3/2-d))) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_same, High.chart_same]
  norm_num [PairRow.val, row1, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

set_option maxHeartbeats 1800000 in
theorem row2_eq (d s : ℝ) (hs : 1 ≤ s) :
    row2.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q 1 d s (3/2) (3/2) (3/2*(3/2))) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_same, High.chart_same]
  norm_num [PairRow.val, row2, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

set_option maxHeartbeats 1800000 in
theorem row3_eq (d s : ℝ) (hs : 1 ≤ s) :
    row3.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q 1 d s (3/2) 0 0) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_same, High.chart_same]
  norm_num [PairRow.val, row3, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

set_option maxHeartbeats 1800000 in
theorem row4_eq (d s : ℝ) (hs : 1 ≤ s) :
    row4.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q 1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2)) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_same, High.chart_same]
  norm_num [PairRow.val, row4, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

set_option maxHeartbeats 1800000 in
theorem row6_eq (d s : ℝ) (hs : 1 ≤ s) :
    row6.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q (-1) d s (3/2) (d-3/2) (3/2*(d-3/2))) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_opp, High.chart_opp]
  norm_num [PairRow.val, row6, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

set_option maxHeartbeats 1800000 in
theorem row7_eq (d s : ℝ) (hs : 1 ≤ s) :
    row7.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q (-1) d s (d/2) (d/2) (d/2*(d/2))) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_opp, High.chart_opp]
  norm_num [PairRow.val, row7, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

set_option maxHeartbeats 1800000 in
theorem row9_eq (d s : ℝ) (hs : 1 ≤ s) :
    row9.val d s = 4*10^12 * (duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6)
      Finset.univ Low.p Low.q High.p High.q (-1) d s (3/2) (3/2) (3/2*(3/2))) := by
  rw [duo, eval, eval, add_sub_assoc, energy_form _ _ s hs, Low.chart_opp, High.chart_opp]
  norm_num [PairRow.val, row9, Poly.atR, five, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  ring

end LJFixed

/- Analytic estimates beyond the finite calculation -/

namespace LJTail
open LJCharts LJFixed LJForce LJEnergy LJCurve LJShift

theorem small_force {s v : ℝ} (hs : 90 ≤ s) (hv : v ≤ 10*s) :
    C 1 s * v ≤ 1/10000 := by
  have hs0 : 0 < s := by linarith
  have hc : 0 ≤ C 1 s := by
    unfold C
    exact div_nonneg (by linarith only [pow_le_pow_left₀ (by norm_num) hs 3])
      (by positivity)
  have htail := (le_abs_self _).trans (h_far (by norm_num : (1:ℝ) ≤ 90) hs)
  unfold h at htail
  linarith only [mul_le_mul_of_nonneg_left hv hc, htail]

theorem small_score {s : ℝ} (hs : 90 ≤ s) : score s ≤ 1/10000 :=
  (le_abs_self _).trans ((score_far (by norm_num) hs).trans
    ((min_le_right _ _).trans (by norm_num)))


theorem far_arg {d s z : ℝ} (hd : 0 ≤ d) (hs : 100 ≤ s) (hds : d^2 ≤ s)
    (hz : -1 ≤ z) : 81 ≤ s + 2*d*z + z^2 := by
  rcases le_total d 1 with h|h
  · nlinarith only [hs, h, sq_nonneg z, mul_le_mul_of_nonneg_left hz hd]
  · nlinarith only [hs, hds, sq_nonneg (d-10), sq_nonneg (z+1),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz)]

theorem offset_far {σ d s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hs : 100 ≤ s)
    (hds : d^2 ≤ s) (i j : Fin 3) :
    81 ≤ s + 2*d*(offsets i - σ*offsets j) + (offsets i - σ*offsets j)^2 := by
  apply far_arg hd hs hds
  rcases hσ with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    norm_num [offsets, Matrix.cons_val_two]

theorem small_pair_L {s : ℝ} (hs : 81 ≤ s) : |S (30/10) s| ≤ 1/27 := by
  rw [one_div]
  exact LJSinc.sinc_sq_tail (by norm_num) (by linarith only [hs]) (by norm_num)
    (by linarith only [hs])

theorem sum_L {σ d s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hs : 100 ≤ s)
    (hds : d^2 ≤ s) (x y : ℝ) :
    (∑ i, ∑ j, cov Finset.univ Low.p Low.q x y i j *
        S (30/10) (s + 2*d*(offsets i - σ*offsets j) + (offsets i - σ*offsets j)^2)) ≤
      (∑ i, ∑ j, |cov Finset.univ Low.p Low.q x y i j|) * (1/27) := by
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (small_pair_L (offset_far hσ hd hs hds i j)) (abs_nonneg _)

theorem small_pair_H {s : ℝ} (hs : 81 ≤ s) : |S (39/10) s| ≤ 1/35 := by
  rw [one_div]
  exact LJSinc.sinc_sq_tail (by norm_num) (by linarith only [hs]) (by norm_num)
    (by linarith only [hs])

theorem sum_H {σ d s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hs : 100 ≤ s)
    (hds : d^2 ≤ s) (x y : ℝ) :
    (∑ i, ∑ j, cov Finset.univ High.p High.q x y i j *
        S (39/10) (s + 2*d*(offsets i - σ*offsets j) + (offsets i - σ*offsets j)^2)) ≤
      (∑ i, ∑ j, |cov Finset.univ High.p High.q x y i j|) * (1/35) := by
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (small_pair_H (offset_far hσ hd hs hds i j)) (abs_nonneg _)

set_option maxHeartbeats 2800000 in
theorem corner_sum {x y : ℝ} (hx : x = 0 ∨ x = 3/2) (hy : y = 0 ∨ y = 3/2) :
    (∑ i, ∑ j, |cov Finset.univ Low.p Low.q x y i j|) * (1/27) +
    (∑ i, ∑ j, |cov Finset.univ High.p High.q x y i j|) * (1/35) ≤
      2*(12190/10^6) + (3105/10^6)*(x+y) - 1/2000 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [Fin.sum_univ_three, cov_expand, Low.gram_pp, Low.gram_qp, Low.gram_pq, Low.gram_qq,
      High.gram_pp, High.gram_qp, High.gram_pq, High.gram_qq, Matrix.cons_val_two]

theorem corner_residual {σ d s x y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d)
    (hs : 100 ≤ s) (hds : d^2 ≤ s) (hx : x = 0 ∨ x = 3/2) (hy : y = 0 ∨ y = 3/2) :
    together (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6) offsets Finset.univ Low.p Low.q High.p High.q σ d s x y ≤ 0 := by
  have hs' : 90 ≤ s := by linarith
  have hxy : x - σ*y ≤ 3 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rcases hσ with rfl | rfl <;> norm_num
  have hv : (52376/10^6)*s + d*((313641/10^6)*(x-σ*y) - (52376/10^6)*d) ≤ 10*s := by
    nlinarith only [mul_le_mul_of_nonneg_left hxy hd, hds, hs, sq_nonneg (d-1)]
  unfold together LJCharts.residual base
  linarith only [small_force hs' hv, small_score hs', sum_L hσ hd hs hds x y,
    sum_H hσ hd hs hds x y, corner_sum hx hy]

/-- Bi-affine interpolation only uses the four corner tests above. -/
theorem pair_tail {σ d s x y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d)
    (hs : 100 ≤ s) (hds : d^2 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 3/2)
    (hy : 0 ≤ y) (hy' : y ≤ 3/2) :
    duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6) Finset.univ Low.p Low.q High.p High.q σ d s x y (x*y) ≤ 0 := by
  rw [← duo_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ (by linarith only [hs])]
  let F := together (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6) offsets Finset.univ Low.p Low.q High.p High.q σ d s
  have hf : BiAffine F := together_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hf' : BiAffine (fun b a => F a b) := by
    obtain ⟨a,b,c,e,hf⟩ := hf
    exact ⟨a,c,b,e,fun u v => by simp only [hf]; ring⟩
  have h {r : ℝ} (hr : r = 0 ∨ r = 3/2) : F x r ≤ 0 :=
    edge hf' hx hx' (corner_residual hσ hd hs hds (Or.inl rfl) hr)
      (corner_residual hσ hd hs hds (Or.inr rfl) hr)
  exact edge hf hy hy' (h (Or.inl rfl)) (h (Or.inr rfl))

theorem pair_tail_zero {σ d s x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d)
    (hs : 100 ≤ s) (hds : d^2 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 3/2) :
    duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6) Finset.univ Low.p Low.q High.p High.q σ d s x 0 0 ≤ 0 := by
  simpa only [mul_zero] using pair_tail hσ hd hs hds hx hx' le_rfl (by norm_num)

theorem pair_tail_mixed {d s : ℝ} (hd : 0 ≤ d) (hs : 100 ≤ s) (hds : d^2 ≤ s)
    (hd' : d ≤ 3/2) :
    duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6) Finset.univ Low.p Low.q High.p High.q 1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2) ≤ 0 := by
  rw [← mixed₂]
  exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
    (pair_tail (Or.inl rfl) hd hs hds hd hd' (sub_nonneg.mpr hd') (sub_le_self _ hd))
    (pair_tail_zero (Or.inl rfl) hd hs hds (by norm_num) le_rfl)) (by norm_num)

end LJTail

namespace LJTail
open LJFixed LJMesh LJShift LJCurve LJForce LJEnergy

theorem small_sinc_L {s : ℝ} (hs : 71 ≤ s) : |S (30/10) s| ≤ 1/25 := by
  rw [one_div]
  exact LJSinc.sinc_sq_tail (by norm_num) (by linarith only [hs]) (by norm_num)
    (by linarith only [hs])

theorem small_sinc_H {s : ℝ} (hs : 71 ≤ s) : |S (39/10) s| ≤ 1/32 := by
  rw [one_div]
  exact LJSinc.sinc_sq_tail (by norm_num) (by linarith only [hs]) (by norm_num)
    (by linarith only [hs])

/-- Bound the fourteen sinc terms jointly at both ends of the
clipped height interval. The remaining quadratic is convex. -/
noncomputable def charge_sum (j : Bool) (d vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 : ℝ) :=
  siteTerm (siteQ j) d +
  siteTerm (siteL0 j) d * vL0 +
  siteTerm (siteL1 j) d * vL1 +
  siteTerm (siteL2 j) d * vL2 +
  siteTerm (siteL3 j) d * vL3 +
  siteTerm (siteL4 j) d * vL4 +
  siteTerm (siteL5 j) d * vL5 +
  siteTerm (siteL6 j) d * vL6 +
  siteTerm (siteH0 j) d * vH0 +
  siteTerm (siteH1 j) d * vH1 +
  siteTerm (siteH2 j) d * vH2 +
  siteTerm (siteH3 j) d * vH3 +
  siteTerm (siteH4 j) d * vH4 +
  siteTerm (siteH5 j) d * vH5 +
  siteTerm (siteH6 j) d * vH6

set_option maxHeartbeats 2400000 in
theorem charge_sum_bound {j : Bool} {d vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 : ℝ}
    (hd : 0 ≤ d) (hj : j = false → d ≤ 3/2)
    (hvL0 : |vL0| ≤ 1/25)
    (hvL1 : |vL1| ≤ 1/25)
    (hvL2 : |vL2| ≤ 1/25)
    (hvL3 : |vL3| ≤ 1/25)
    (hvL4 : |vL4| ≤ 1/25)
    (hvL5 : |vL5| ≤ 1/25)
    (hvL6 : |vL6| ≤ 1/25)
    (hvH0 : |vH0| ≤ 1/32)
    (hvH1 : |vH1| ≤ 1/32)
    (hvH2 : |vH2| ≤ 1/32)
    (hvH3 : |vH3| ≤ 1/32)
    (hvH4 : |vH4| ≤ 1/32)
    (hvH5 : |vH5| ≤ 1/32)
    (hvH6 : |vH6| ≤ 1/32) :
    charge_sum j d vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 ≤ -1/1000 := by
  rw [abs_le] at hvL0 hvL1 hvL2 hvL3 hvL4 hvL5 hvL6 hvH0 hvH1 hvH2 hvH3 hvH4 hvH5 hvH6
  have h0 : charge_sum false 0 vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 ≤ -1/1000 := by
    norm_num [charge_sum, siteTerm, siteQ, siteL0, siteL1, siteL2, siteL3, siteL4, siteL5, siteL6, siteH0, siteH1, siteH2, siteH3, siteH4, siteH5, siteH6, Poly.atR]
    linarith only [hvL0.1, hvL1.2, hvL2.1, hvL3.2, hvL4.1, hvL5.2, hvL6.1, hvH0.2, hvH1.1, hvH2.2, hvH3.1, hvH4.2, hvH5.1, hvH6.2]
  have h1 : charge_sum true d vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 ≤ -1/1000 := by
    norm_num [charge_sum, siteTerm, siteQ, siteL0, siteL1, siteL2, siteL3, siteL4, siteL5, siteL6, siteH0, siteH1, siteH2, siteH3, siteH4, siteH5, siteH6, Poly.atR]
    linarith only [hvL0.1, hvL1.2, hvL2.1, hvL3.2, hvL4.1, hvL5.2, hvL6.1, hvH0.1, hvH1.1, hvH2.2, hvH3.2, hvH4.2, hvH5.2, hvH6.1]
  cases j with
  | true => exact h1
  | false =>
    have hd' := sub_nonneg.mpr (hj rfl)
    have hcv : charge_sum false d vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 =
        (3/2-d)*(2/3)*charge_sum false 0 vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 +
        d*(2/3)*charge_sum true d vL0 vL1 vL2 vL3 vL4 vL5 vL6 vH0 vH1 vH2 vH3 vH4 vH5 vH6 -
        (30244156252/(4*10^12))*d*(3/2-d) := by
      norm_num [charge_sum, siteTerm, siteQ, siteL0, siteL1, siteL2, siteL3, siteL4, siteL5, siteL6, siteH0, siteH1, siteH2, siteH3, siteH4, siteH5, siteH6, Poly.atR]
      ring
    rw [hcv]
    linarith only [mul_le_mul_of_nonneg_left h0 hd', mul_le_mul_of_nonneg_left h1 hd,
      mul_nonneg hd hd']

theorem site_force {j : Bool} {d u : ℝ} (hd : 0 ≤ d) (hu : 90 ≤ u)
    (hdu : (d-1/2)^2 ≤ u) :
    siteTerm (siteG0 j) d * C 1 u + siteTerm (siteG1 j) d * C 1 (u+2*d) +
    52376/10^6 * (h u + h (u+2*d)) +
    60714/10^6 * (score u + score (u+2*d)) < 1/1000 := by
  have hv : 90 ≤ u+2*d := by linarith
  have he : siteTerm (siteG0 j) d ≤ 10*u ∧ siteTerm (siteG1 j) d ≤ 10*(u+2*d) := by
    cases j <;> norm_num [siteTerm, siteG0, siteG1, Poly.atR] <;> constructor <;>
      nlinarith only [hd, hu, hdu, sq_nonneg (d-1), sq_nonneg d]
  have h₀ := (le_abs_self _).trans (h_far (by norm_num) hu)
  have h₁ := (le_abs_self _).trans (h_far (by norm_num) hv)
  linarith only [small_force hu he.1, small_force hv he.2, h₀, h₁, small_score hu, small_score hv]

theorem site_tail {j : Bool} {d u : ℝ} (hd : 0 ≤ d) (hu : 90 ≤ u)
    (hdu : (d-1/2)^2 ≤ u) (hj : j = false → d ≤ 3/2) : siteEval j d u < 0 := by
  have h₀ : 71 ≤ u-2*d+2 := by nlinarith only [hu, hdu, sq_nonneg (d-10)]
  have h₁ : 71 ≤ u-d+3/4 := by linarith only [hu, h₀]
  have h₂ : 71 ≤ u := by linarith only [hu]
  have h₃ : 71 ≤ u+d-1/4 := by linarith only [hd, hu]
  have h₄ : 71 ≤ u+2*d := by linarith only [hd, hu]
  have h₅ : 71 ≤ u+3*d+3/4 := by linarith only [hd, hu]
  have h₆ : 71 ≤ u+4*d+2 := by linarith only [hd, hu]
  have hc := charge_sum_bound hd hj
    (small_sinc_L h₀) (small_sinc_L h₁) (small_sinc_L h₂) (small_sinc_L h₃) (small_sinc_L h₄) (small_sinc_L h₅) (small_sinc_L h₆)
    (small_sinc_H h₀) (small_sinc_H h₁) (small_sinc_H h₂) (small_sinc_H h₃) (small_sinc_H h₄) (small_sinc_H h₅) (small_sinc_H h₆)
  unfold charge_sum at hc
  unfold siteEval
  linarith only [site_force (j := j) hd hu hdu, hc]

theorem site_tail_both {d u : ℝ} (hd : 0 ≤ d) (hu : 90 ≤ u)
    (hdu : (d-1/2)^2 ≤ u) :
    (d ≤ 3/2 → siteEval false d u < 0) ∧ (3/2 ≤ d → siteEval true d u < 0) :=
  ⟨fun hd' => site_tail hd hu hdu (fun _ => hd'),
   fun _ => site_tail hd hu hdu (by simp)⟩

end LJTail

namespace LJTail
open LJCharts LJFixed

/-- The remaining pair inequalities occupy a bounded portion of the (d,s) plane. -/
theorem eight_of_bounded :
    let F := duo (313641/10^6) (52376/10^6) (60714/10^6) (30/10) (39/10) (12190/10^6) (3105/10^6) Finset.univ Low.p Low.q High.p High.q
    (∀ d s : ℝ, 0 ≤ d → 1 ≤ s → d^2 ≤ s → d ≤ 10 → s ≤ 100 →
      (d ≤ 3/2 → F 1 d s d 0 0 ≤ 0) ∧
      (d ≤ 3/2 → F 1 d s (3/2) (3/2-d) (3/2*(3/2-d)) ≤ 0) ∧
      F 1 d s (3/2) (3/2) (3/2*(3/2)) ≤ 0 ∧
      (3/2 ≤ d → F 1 d s (3/2) 0 0 ≤ 0) ∧
      (d ≤ 3/2 → F 1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2) ≤ 0) ∧
      (3/2 ≤ d → d ≤ 3 → F (-1) d s (3/2) (d-3/2) (3/2*(d-3/2)) ≤ 0) ∧
      (d ≤ 3 → F (-1) d s (d/2) (d/2) (d/2*(d/2)) ≤ 0) ∧
      (3 ≤ d → F (-1) d s (3/2) (3/2) (3/2*(3/2)) ≤ 0)) → Eight F := by
  intro F h d s hd hs hds
  rcases le_total s 100 with hsmall | hlarge
  · exact h d s hd hs hds (by nlinarith) hsmall
  have h₀ {x y : ℝ} := pair_tail (x := x) (y := y) (Or.inl rfl) hd hlarge hds
  have h₁ {x y : ℝ} := pair_tail (x := x) (y := y) (Or.inr rfl) hd hlarge hds
  have h₂ {x : ℝ} := pair_tail_zero (x := x) (Or.inl rfl) hd hlarge hds
  have hr : (0:ℝ) ≤ 3/2 := by norm_num
  refine ⟨fun h => h₂ hd h, fun h => h₀ hr le_rfl (sub_nonneg.mpr h) (sub_le_self _ hd),
    h₀ hr le_rfl hr le_rfl, fun _ => h₂ hr le_rfl, pair_tail_mixed hd hlarge hds,
    ?_, ?_, fun _ => h₁ hr le_rfl hr le_rfl⟩
  · intro h₃ h₄
    exact h₁ hr le_rfl (sub_nonneg.mpr h₃) (by linarith)
  · intro h₃
    exact h₁ (by linarith) (by linarith) (by linarith) (by linarith)

/-- The clipped site charts only need checking over their bounded pieces. -/
theorem site_of_bounded
    (h : ∀ d u : ℝ, 0 ≤ d → 1 ≤ u → (d-1/2)^2 ≤ u → d ≤ 10 → u ≤ 90 →
      (d ≤ 3/2 → siteEval false d u < 0) ∧ (3/2 ≤ d → siteEval true d u < 0)) :
    SitePass := by
  intro d u hd hu hdu
  rcases le_total u 90 with hsmall | hlarge
  · exact h d u hd hu hdu (by nlinarith) hsmall
  · exact site_tail_both hd hlarge hdu

end LJTail

namespace LJFixed
open LJMesh LJShift Set

set_option maxHeartbeats 3800000 in
theorem pair_total (i : ℕ) (hi : Bool) (d y : ℝ) :
    total (pairArcs i hi) d y = (pairRow i).val d ((if hi then d^2 else 1)+y) := by
  cases hi <;>
    norm_num [total, pairArcs, Arc.val, Arc.arg, Kind.fn, PairRow.val, Poly.atR, LJSinc.wave, LJShift.S] <;>
    ring_nf

theorem pair_nonpos {i l r : ℕ} {hi : Bool} {d s v : ℝ}
    (h : Pass (pairArcs i hi) l r) (hd : d ∈ Icc (axis l) (axis r))
    (hs : 1 ≤ s) (hds : d^2 ≤ s) (hs' : s ≤ 100)
    (he : (pairRow i).val d s = 4*10^12*v) : v ≤ 0 := by
  let z := if hi then d^2 else 1
  have hz : 0 ≤ z ∧ z ≤ s := by
    unfold z
    split
    · exact ⟨sq_nonneg _, hds⟩
    · exact ⟨zero_le_one, hs⟩
  have hy : s - z ∈ Icc (rad 0) (rad 2147483648) := by
    norm_num [mem_Icc, rad, R2, R, Nat.mul_eq]
    constructor <;> linarith only [hz.1, hz.2, hs']
  have hn := h d hd (s-z) hy
  rw [pair_total, show (if hi then d^2 else 1)+(s-z) = s by unfold z; ring, he] at hn
  linarith only [hn]

theorem pair_split {i r : ℕ} {d s v : ℝ}
    (h₀ : Pass (pairArcs i false) 0 4096) (h₁ : Pass (pairArcs i true) 4096 r)
    (hd : 0 ≤ d) (hd' : d ≤ axis r) (hs : 1 ≤ s) (hds : d^2 ≤ s) (hs' : s ≤ 100)
    (he : (pairRow i).val d s = 4*10^12*v) : v ≤ 0 := by
  rcases le_total d (axis 4096) with h | h
  · exact pair_nonpos h₀ ⟨by simpa only [axis, Nat.cast_zero, zero_div] using hd, h⟩ hs hds hs' he
  · exact pair_nonpos h₁ ⟨h, hd'⟩ hs hds hs' he

theorem pair_pass
    (h0l : Pass (pairArcs 0 false) 0 4096)
    (h0r : Pass (pairArcs 0 true) 4096 6144)
    (h1l : Pass (pairArcs 1 false) 0 4096)
    (h1r : Pass (pairArcs 1 true) 4096 6144)
    (h2l : Pass (pairArcs 2 false) 0 4096)
    (h2r : Pass (pairArcs 2 true) 4096 40960)
    (h3 : Pass (pairArcs 3 true) 6144 40960)
    (h4l : Pass (pairArcs 4 false) 0 4096)
    (h4r : Pass (pairArcs 4 true) 4096 6144)
    (h6 : Pass (pairArcs 6 true) 6144 12288)
    (h7l : Pass (pairArcs 7 false) 0 4096)
    (h7r : Pass (pairArcs 7 true) 4096 12288)
    (h9 : Pass (pairArcs 9 true) 12288 40960) : PairPass := by
  apply LJTail.eight_of_bounded
  intro d s hd hs hds hd10 hs100
  have h15 : axis 6144 = 3/2 := by norm_num [axis, R]
  have h30 : axis 12288 = 3 := by norm_num [axis, R]
  have h100 : axis 40960 = 10 := by norm_num [axis, R]
  have hu : d ≤ axis 40960 := hd10.trans_eq h100.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact pair_split h0l h0r hd (h.trans_eq h15.symm) hs hds hs100 (row0_eq d s hs)
  · intro h
    exact pair_split h1l h1r hd (h.trans_eq h15.symm) hs hds hs100 (row1_eq d s hs)
  · exact pair_split h2l h2r hd hu hs hds hs100 (row2_eq d s hs)
  · intro h
    exact pair_nonpos h3 ⟨h15.trans_le h, hu⟩ hs hds hs100 (row3_eq d s hs)
  · intro h
    exact pair_split h4l h4r hd (h.trans_eq h15.symm) hs hds hs100 (row4_eq d s hs)
  · intro h h'
    exact pair_nonpos h6 ⟨h15.trans_le h, h'.trans_eq h30.symm⟩ hs hds hs100 (row6_eq d s hs)
  · intro h
    exact pair_split h7l h7r hd (h.trans_eq h30.symm) hs hds hs100 (row7_eq d s hs)
  · intro h
    exact pair_nonpos h9 ⟨h30.trans_le h, hu⟩ hs hds hs100 (row9_eq d s hs)

end LJFixed

namespace LJFixed
open LJMesh

set_option maxHeartbeats 3800000 in
theorem total_site (hi : Bool) (d y : ℝ) :
    total (siteArcs hi) d y =
      4*10^12 * siteEval hi d ((if hi then (d-1/2)^2 else 1)+y) := by
  cases hi <;>
    norm_num [total, siteArcs, Arc.val, Arc.arg, Kind.fn, siteEval, siteTerm, Poly.atR,
      LJSinc.wave, LJShift.S] <;> ring_nf

theorem sitePass_of_mesh (h0 : Pass (siteArcs false) 0 6144)
    (h1 : Pass (siteArcs true) 6144 40960) : SitePass := by
  apply LJTail.site_of_bounded
  intro d u hd hu hdu hd10 hu90
  have bridge (hi : Bool) {l r : ℕ} (h : Pass (siteArcs hi) l r)
      (hd' : d ∈ Set.Icc (axis l) (axis r))
      (hlo : (if hi then (d-1/2)^2 else 1) ≤ u) : siteEval hi d u < 0 := by
    let w := if hi then (d-1/2)^2 else (1:ℝ)
    have hw : 0 ≤ w := by unfold w; split <;> positivity
    have hy : u-w ∈ Set.Icc (rad 0) (rad 2147483648) := by
      norm_num [Set.mem_Icc, rad, R2, R, Nat.mul_eq]
      exact ⟨hlo, by linarith only [hw, hu90]⟩
    have hp := h d hd' (u-w) hy
    rw [total_site, show (if hi then (d-1/2)^2 else 1) + (u-w) = u by
      change w + (u-w) = u
      ring] at hp
    exact neg_of_mul_neg_right hp (by norm_num)
  constructor
  · intro he
    apply bridge false h0 _ hu
    norm_num [Set.mem_Icc, axis, R]
    exact ⟨hd, he⟩
  · intro he
    apply bridge true h1 _ hdu
    norm_num [Set.mem_Icc, axis, R]
    exact ⟨he, hd10⟩

end LJFixed

namespace LJFixed
open LJMesh

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0a_1 : Box (pairArcs 0 false) 0 4096 0 33554432 :=
  tile 10 0xc0002c00020014d8000400298000a00260049e0001000a4009540005c0009e000400155000168000a002a003bf800120002580010004f40004e8000a002a0028802700216017cf000240001f800120002801400135000070000600280039805ec08de05b5
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0a_2 : Box (pairArcs 0 false) 0 4096 33554432 67108864 :=
  tile 6 0x17800100057800138000a00260026802520002e0004f0002000afc00090001400a0010b
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0a_3 : Box (pairArcs 0 false) 0 4096 67108864 134217728 :=
  tile 4 0x180010004e0049
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0a_4 : Box (pairArcs 0 false) 0 4096 134217728 268435456 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0a_5 : Box (pairArcs 0 false) 0 4096 268435456 536870912 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0a_6 : Box (pairArcs 0 false) 0 4096 536870912 1073741824 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0a_7 : Box (pairArcs 0 false) 0 4096 1073741824 2147483648 :=
  tile 3 0x3c000a0027
    (by decide) (by decide) (by decide +kernel)

theorem grid0a : Pass (pairArcs 0 false) 0 4096 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 (joinY 33554432 grid0a_1 grid0a_2) grid0a_3) grid0a_4) grid0a_5) grid0a_6) grid0a_7)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_1 : Box (pairArcs 0 true) 4096 5120 0 8388608 :=
  tile 8 0x3c000800270024600048000b60004001380130012b00016c00080027002660004f0002000afc00090001400a000e500cd00a67000240005b00020009c009800958000b40005001560004c00020014e00014000500270038402e980013c0008002bc00028000a004e80003c0008004f80003c0009e0004001580268041e04a2
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_2 : Box (pairArcs 0 true) 4096 5120 8388608 16777216 :=
  tile 6 0x20002de000400138012000de0094
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_3 : Box (pairArcs 0 true) 5120 6144 0 16777216 :=
  tile 7 0xf000240005bc000800270024001bc012800dd
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_4 : Box (pairArcs 0 true) 4096 6144 16777216 33554432 :=
  tile 5 0xa0002d00014005540005800030014001d60000f00027800100056009a
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_5 : Box (pairArcs 0 true) 4096 6144 33554432 67108864 :=
  tile 6 0x20002dc000500130013400e500014004d40005a0002800a800ef40005a0002800aa8000b400050015001dc021c0211
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_6 : Box (pairArcs 0 true) 4096 6144 67108864 134217728 :=
  tile 3 0x3c0008002b
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_7 : Box (pairArcs 0 true) 4096 6144 134217728 268435456 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_8 : Box (pairArcs 0 true) 4096 6144 268435456 536870912 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_9 : Box (pairArcs 0 true) 4096 6144 536870912 1073741824 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid0b_10 : Box (pairArcs 0 true) 4096 6144 1073741824 2147483648 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

theorem grid0b : Pass (pairArcs 0 true) 4096 6144 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 (joinY 33554432 (joinY 16777216 (joinX 5120 (joinY 8388608 grid0b_1 grid0b_2) grid0b_3) grid0b_4) grid0b_5) grid0b_6) grid0b_7) grid0b_8) grid0b_9) grid0b_10)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1a_1 : Box (pairArcs 1 false) 0 4096 0 33554432 :=
  tile 10 0x500017c000980010004e0072b00008005300014004c0093a0002c00050013001bc0129400058000a002680003800030014001cfc0009e00040015801dbc0009000168000a002a0039c00058000a0026b00020009fc0009e00040015801d801ca0174012a700006002880003a00024000500280026a0000fc0008002a003a806840bae0767
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1a_2 : Box (pairArcs 1 false) 0 4096 33554432 67108864 :=
  tile 5 0x20002c00050013580010004fe0004f0002000ac00ec00e5
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1a_3 : Box (pairArcs 1 false) 0 4096 67108864 134217728 :=
  tile 3 0x8000a0027
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1a_4 : Box (pairArcs 1 false) 0 4096 134217728 268435456 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1a_5 : Box (pairArcs 1 false) 0 4096 268435456 536870912 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1a_6 : Box (pairArcs 1 false) 0 4096 536870912 1073741824 :=
  tile 3 0xfc000a002b
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1a_7 : Box (pairArcs 1 false) 0 4096 1073741824 2147483648 :=
  tile 3 0xfc000a002b
    (by decide) (by decide) (by decide +kernel)

theorem grid1a : Pass (pairArcs 1 false) 0 4096 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 (joinY 33554432 grid1a_1 grid1a_2) grid1a_3) grid1a_4) grid1a_5) grid1a_6) grid1a_7)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_1 : Box (pairArcs 1 true) 4096 4608 0 8388608 :=
  tile 7 0xc000900016f0002000ac00a000998000b4000500155e00040015f8001200028014001860156f00027800100057e00048000a0050a0002e00040028c0001e0004f0002000ac01340217
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_2 : Box (pairArcs 1 true) 4608 5120 0 8388608 :=
  tile 7 0xf00020009c00918001300020009f000278001000560072006ee00040013e0004f0002000ac00e5e0004f0002000afc0009800040029003a0043404140351
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_3 : Box (pairArcs 1 true) 4096 5120 8388608 16777216 :=
  tile 6 0x20002de000400138012000de0094
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_4 : Box (pairArcs 1 true) 5120 6144 0 16777216 :=
  tile 7 0xf000240005bc000800270024001bc012800dd
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_5 : Box (pairArcs 1 true) 4096 6144 16777216 33554432 :=
  tile 5 0xa0002d00014005540005c00080051f000278001000560076
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_6 : Box (pairArcs 1 true) 4096 6144 33554432 67108864 :=
  tile 6 0x30002400050013580013000200136f0002000ac00a000e5
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_7 : Box (pairArcs 1 true) 4096 6144 67108864 134217728 :=
  tile 3 0xbc0008002b
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_8 : Box (pairArcs 1 true) 4096 6144 134217728 268435456 :=
  tile 3 0x38000a0027
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_9 : Box (pairArcs 1 true) 4096 6144 268435456 536870912 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_10 : Box (pairArcs 1 true) 4096 6144 536870912 1073741824 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid1b_11 : Box (pairArcs 1 true) 4096 6144 1073741824 2147483648 :=
  tile 3 0x3c000a0027
    (by decide) (by decide) (by decide +kernel)

theorem grid1b : Pass (pairArcs 1 true) 4096 6144 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 (joinY 33554432 (joinY 16777216 (joinX 5120 (joinY 8388608 (joinX 4608 grid1b_1 grid1b_2) grid1b_3) grid1b_4) grid1b_5) grid1b_6) grid1b_7) grid1b_8) grid1b_9) grid1b_10) grid1b_11)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2a_1 : Box (pairArcs 2 false) 0 4096 0 2147483648 :=
  tile 15 0x1f800140057e0005f0002f800170002d00017c0009c0001800a0009e009bf0002780010005700017c0008002b0026700014004d780010005540005f0002780010005600760061804d3c000900007000060028003940001c0001800a000e60153018b80f3408ca056d02da818040c9a0699
    (by decide) (by decide) (by decide +kernel)

theorem grid2a : Pass (pairArcs 2 false) 0 4096 :=
  grid2a_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_1 : Box (pairArcs 2 true) 4096 8704 0 134217728 :=
  tile 12 0x2c00080027a8000a002b002840005f0002000ac0099e0004b0000800534000500150026fc0009800058000400290039802f8038fc000500135000168000a002a003bd000168000a002ab00020009f0002600040013e00048000b78001000560050004c8038002960192010080a64073c063d
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_2 : Box (pairArcs 2 true) 8704 13312 0 134217728 :=
  tile 9 0x140005a0002800aa8000a00260024e0004a00028009800938001300020009ef0002000ac00a000bb00810064c03b4026b
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_3 : Box (pairArcs 2 true) 4096 13312 134217728 268435456 :=
  tile 5 0x3c0009c0005001300137c000940005a0002800a800ee00c2
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_4 : Box (pairArcs 2 true) 4096 13312 268435456 536870912 :=
  tile 5 0xa0002d000140055780010005760001000a4009c00c1
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_5 : Box (pairArcs 2 true) 13312 22528 0 536870912 :=
  tile 7 0xf00027800100057e0004f0002000ac00ed400058000a0026a0002d80010004e004c004cd000168000a002ac0009e00040015f80013c0008002b003b0042c034402f1
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_6 : Box (pairArcs 2 true) 4096 22528 536870912 1073741824 :=
  tile 6 0x5000168000a002aa0002de0004001580140013be0004b0002500017000200144013a00e8
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_7 : Box (pairArcs 2 true) 4096 22528 1073741824 2147483648 :=
  tile 5 0x1780010005778001000560050f00027800100057e0004f0002000ac00ec010f
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_8 : Box (pairArcs 2 true) 22528 40960 0 1073741824 :=
  tile 8 0x140005bc0008002b0028780013c0008002bf0002400058000a00260037802e802a780013c0008002ba0002d0001400560076f0002500016f0002000ac00a0009db00020009f8000a0026a0002d000140054007700728054804ba0388
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid2b_9 : Box (pairArcs 2 true) 22528 40960 1073741824 2147483648 :=
  tile 6 0x8000b00014004d40005a0002800a800ef0001700028009a8000bc000500138013001320128
    (by decide) (by decide) (by decide +kernel)

theorem grid2b : Pass (pairArcs 2 true) 4096 40960 :=
  (joinX 22528 (joinY 1073741824 (joinY 536870912 (joinX 13312 (joinY 268435456 (joinY 134217728 (joinX 8704 grid2b_1 grid2b_2) grid2b_3) grid2b_4) grid2b_5) grid2b_6) grid2b_7) (joinY 1073741824 grid2b_8 grid2b_9))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid3b_1 : Box (pairArcs 3 true) 6144 14848 0 134217728 :=
  tile 11 0x3c0009000168000a002a0039c00058000a0026a0002d80010004f700014004c004d0039003740204014b8000b80010004e0049003540005f0002000ac0099e00048000b400050015001ce0002e000500134000140005002780378037f000168000a002aa0002d0001400540077a0002c0001800a20000f00020013c01ca02100253815e80e1a079c
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid3b_2 : Box (pairArcs 3 true) 6144 14848 134217728 268435456 :=
  tile 4 0x28000b78001000560050
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid3b_3 : Box (pairArcs 3 true) 6144 14848 268435456 536870912 :=
  tile 4 0x17800100057d0001400560050
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid3b_4 : Box (pairArcs 3 true) 14848 23552 0 536870912 :=
  tile 6 0x28000b60001000a4009de0004e000280098009be00048000b400050015001cc017c0179
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid3b_5 : Box (pairArcs 3 true) 6144 23552 536870912 1073741824 :=
  tile 5 0x7800120002c00050013001bfc00090001700028009800de00ba
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid3b_6 : Box (pairArcs 3 true) 6144 23552 1073741824 2147483648 :=
  tile 5 0x5000170002500016f0002000ac00a0009d
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid3b_7 : Box (pairArcs 3 true) 23552 40960 0 2147483648 :=
  tile 8 0xf00027800100057e0004f0002000ac00ed0001600028009a8000b78001000560050004ec0005e00028009c0099e0004f0002000ae8000b78001000560051004e004d403d40339
    (by decide) (by decide) (by decide +kernel)

theorem grid3b : Pass (pairArcs 3 true) 6144 40960 :=
  (joinX 23552 (joinY 1073741824 (joinY 536870912 (joinX 14848 (joinY 268435456 (joinY 134217728 grid3b_1 grid3b_2) grid3b_3) grid3b_4) grid3b_5) grid3b_6) grid3b_7)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4a_1 : Box (pairArcs 4 false) 0 4096 0 67108864 :=
  tile 11 0x10001600028009a8000b400050015001dec00020014de00040015c0005001300257c0008002b00264000140001e00040027f800100055e00048000be00048000a00500061f80013c0008002a80009e00040015d000060029bc0008002b00280030002aa01ecf000240001e00040000c00940094e0000c0050004f00a8815240d260703
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4a_2 : Box (pairArcs 4 false) 0 4096 67108864 134217728 :=
  tile 3 0x8000a0027
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4a_3 : Box (pairArcs 4 false) 0 4096 134217728 268435456 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4a_4 : Box (pairArcs 4 false) 0 4096 268435456 536870912 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4a_5 : Box (pairArcs 4 false) 0 4096 536870912 1073741824 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4a_6 : Box (pairArcs 4 false) 0 4096 1073741824 2147483648 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

theorem grid4a : Pass (pairArcs 4 false) 0 4096 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 grid4a_1 grid4a_2) grid4a_3) grid4a_4) grid4a_5) grid4a_6)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_1 : Box (pairArcs 4 true) 4096 4608 0 8388608 :=
  tile 7 0x30002580010004f80013c0008002b00390038700020009ef0002000ac00a1e0004f0002000afc00090001400a000e900e2780013c0008002bf000240005002840001e00040027c0001e0004f0002000ac01340215
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_2 : Box (pairArcs 4 true) 4608 5120 0 8388608 :=
  tile 7 0x38000a00260024801ab000240005c0009e00040015801c8017780010004f80013c0008002b0039780013c0008002bf0002400050028003a403cc030b
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_3 : Box (pairArcs 4 true) 4096 5120 8388608 16777216 :=
  tile 6 0x20002de000400138012000de0094
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_4 : Box (pairArcs 4 true) 5120 6144 0 16777216 :=
  tile 7 0xf000240005bc000800270024001bc012800dd
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_5 : Box (pairArcs 4 true) 4096 6144 16777216 33554432 :=
  tile 5 0xa0002d00014005540005c00080051f000278001000560076
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_6 : Box (pairArcs 4 true) 4096 6144 33554432 67108864 :=
  tile 6 0x400058000a0026c00090001600028009800dfe0004f0002000ac00ec014f
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_7 : Box (pairArcs 4 true) 4096 6144 67108864 134217728 :=
  tile 3 0x8000a0027
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_8 : Box (pairArcs 4 true) 4096 6144 134217728 268435456 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_9 : Box (pairArcs 4 true) 4096 6144 268435456 536870912 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_10 : Box (pairArcs 4 true) 4096 6144 536870912 1073741824 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid4b_11 : Box (pairArcs 4 true) 4096 6144 1073741824 2147483648 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

theorem grid4b : Pass (pairArcs 4 true) 4096 6144 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 (joinY 33554432 (joinY 16777216 (joinX 5120 (joinY 8388608 (joinX 4608 grid4b_1 grid4b_2) grid4b_3) grid4b_4) grid4b_5) grid4b_6) grid4b_7) grid4b_8) grid4b_9) grid4b_10) grid4b_11)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid6b_1 : Box (pairArcs 6 true) 6144 9216 0 134217728 :=
  tile 9 0x20002e00050013780012f00020009c0090006f004a700014004d40005a0002800a800e7e0004a0002d00014005400770061005f6f0002000afa0002800aa0000e8000a002a003a8039b8000a002680003c0008004ff00027800100056007600aa80b3809b605dd
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid6b_2 : Box (pairArcs 6 true) 9216 12288 0 134217728 :=
  tile 8 0x400058000a0026bc0008002ba0002f80014004c004d0037002dc01b8014f
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid6b_3 : Box (pairArcs 6 true) 6144 12288 134217728 268435456 :=
  tile 4 0xc0002f0002000af000278001000560072
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid6b_4 : Box (pairArcs 6 true) 6144 12288 268435456 536870912 :=
  tile 4 0x400058000a0026a0002d0001400540077
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid6b_5 : Box (pairArcs 6 true) 6144 12288 536870912 1073741824 :=
  tile 4 0xa0002e000178001000560075
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid6b_6 : Box (pairArcs 6 true) 6144 12288 1073741824 2147483648 :=
  tile 4 0x1e0005a0002d0001400560077
    (by decide) (by decide) (by decide +kernel)

theorem grid6b : Pass (pairArcs 6 true) 6144 12288 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinX 9216 grid6b_1 grid6b_2) grid6b_3) grid6b_4) grid6b_5) grid6b_6)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7a_1 : Box (pairArcs 7 false) 0 4096 0 33554432 :=
  tile 9 0x100005800040029b00008005300014004c0093c000200148012a0002e0004f0002000aa8000b400050015001dfc000900012c00080027b0002d000140054007600728055b80003001440001f8001200028014001350000700006002800398067c08d205af
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7a_2 : Box (pairArcs 7 false) 0 4096 33554432 67108864 :=
  tile 6 0xa0002e00040026e0004e8000a002a0028802628000b000060028f0002000af80003001460001000a40130017b
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7a_3 : Box (pairArcs 7 false) 0 4096 67108864 134217728 :=
  tile 4 0x7800100056004d
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7a_4 : Box (pairArcs 7 false) 0 4096 134217728 268435456 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7a_5 : Box (pairArcs 7 false) 0 4096 268435456 536870912 :=
  tile 2 0x1e0005
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7a_6 : Box (pairArcs 7 false) 0 4096 536870912 1073741824 :=
  tile 3 0x7800060029
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7a_7 : Box (pairArcs 7 false) 0 4096 1073741824 2147483648 :=
  tile 3 0xfc000a002b
    (by decide) (by decide) (by decide +kernel)

theorem grid7a : Pass (pairArcs 7 false) 0 4096 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 (joinY 33554432 grid7a_1 grid7a_2) grid7a_3) grid7a_4) grid7a_5) grid7a_6) grid7a_7)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_1 : Box (pairArcs 7 true) 4096 5120 0 16777216 :=
  tile 9 0x100016f00020009c0090006f004a780010004e0048c000980010004f80013c0008002b0039003760002d000140055e0004f0002000afc00090001400a000e900be00b0f000240005a0002800a800e7c000500135000168000a002a003b80392c00020014d0001400550000780010009f0000780013c0008002b004d0071c0750071d
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_2 : Box (pairArcs 7 true) 5120 6144 0 16777216 :=
  tile 7 0xf000240005bc000800270024001bc012800dd
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_3 : Box (pairArcs 7 true) 4096 6144 16777216 33554432 :=
  tile 5 0x28000b4000500155000170002001460000f00027800100056009a
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_4 : Box (pairArcs 7 true) 4096 6144 33554432 67108864 :=
  tile 6 0xc0009700014004c004d0039500014004d40005a0002800a800ef40005a0002800aa8000b400050015001dc021c0215
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_5 : Box (pairArcs 7 true) 6144 8192 0 67108864 :=
  tile 8 0x40005e000280098009a006e8000b78001000560050f000250001600028009800e7e0004f0002000ac00ec0157c0009e00040015f800128000a002b003b5000168000a002aa0002e00040028803a404280447
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_6 : Box (pairArcs 7 true) 4096 8192 67108864 134217728 :=
  tile 4 0xa0002f800100056004c
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_7 : Box (pairArcs 7 true) 8192 12288 0 134217728 :=
  tile 11 0x28000b4000500155c0005001300137c0009700014004c004dc0009700014004c004dc0009e00040015d8000400290027002f40208019900f0009d405800355
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_8 : Box (pairArcs 7 true) 4096 12288 134217728 268435456 :=
  tile 5 0x7800120002c00050013001bfc00090001600028009800de00ba
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_9 : Box (pairArcs 7 true) 4096 12288 268435456 536870912 :=
  tile 5 0x28000b4000500155e00040015d000140054009d
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_10 : Box (pairArcs 7 true) 4096 12288 536870912 1073741824 :=
  tile 5 0x28000b80014004d80005e00040015f80014005400c1
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid7b_11 : Box (pairArcs 7 true) 4096 12288 1073741824 2147483648 :=
  tile 4 0x180005800040029f000278001000560077
    (by decide) (by decide) (by decide +kernel)

theorem grid7b : Pass (pairArcs 7 true) 4096 12288 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinX 8192 (joinY 67108864 (joinX 6144 (joinY 33554432 (joinY 16777216 (joinX 5120 grid7b_1 grid7b_2) grid7b_3) grid7b_4) grid7b_5) grid7b_6) grid7b_7) grid7b_8) grid7b_9) grid7b_10) grid7b_11)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid9b_1 : Box (pairArcs 9 true) 12288 26624 0 536870912 :=
  tile 8 0x2c00080027bc0008002b0028780013c0008002bf0002700014004c004d004c004c7c0009e00040015d000168000a002b003b780014004d7800100057d00014005600500061de00040015f800120002d0001400540073005f804c0050603b2
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid9b_2 : Box (pairArcs 9 true) 12288 26624 536870912 1073741824 :=
  tile 5 0x7800128000b400050015001dfc000940005f0002800a800ee00c2
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid9b_3 : Box (pairArcs 9 true) 12288 26624 1073741824 2147483648 :=
  tile 5 0x5000168000a002af00027800100057e0004f0002000ac00ec010f
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid9b_4 : Box (pairArcs 9 true) 26624 40960 0 2147483648 :=
  tile 8 0xf0002700014004c004da0002de0004001580144013940005a0002800aaf0002000afc0009e00040015801d801d3e0004e000280098009b40005a0002800aa8000b78001000560050004e804d403dc0391
    (by decide) (by decide) (by decide +kernel)

theorem grid9b : Pass (pairArcs 9 true) 12288 40960 :=
  (joinX 26624 (joinY 1073741824 (joinY 536870912 grid9b_1 grid9b_2) grid9b_3) grid9b_4)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_1 : Box (siteArcs false) 0 3072 0 33554432 :=
  tile 11 0x780013c0008002bf00024000500287800120002c0005001340005800090000780010009e00bd00a6c0005e000280098009a006eb00020009fc0009e00040015801df00027800100057000168000a002aa0002f80012000280140013a013080003c000be0004f0002000ac00ec00e7016600f4c09540665
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_2 : Box (siteArcs false) 3072 6144 0 33554432 :=
  tile 10 0x2c000be0004f0002000ac00ed40005a0002800ab0002c000500138012200028009e000280098012140005bc0008002b00285c0005001300133c000980010004e006e004a804a6f0002000ae8000a002a8000b8001300008005180005800040029a0002800a8017e0177011a010f40b420639
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_3 : Box (siteArcs false) 0 6144 33554432 67108864 :=
  tile 7 0x3c000900016c0008002700260025700020009ee000280098009a0072e00028009b8000300140013e8000b40005001540001e0004002780398038a02c2
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_4 : Box (siteArcs false) 0 6144 67108864 134217728 :=
  tile 5 0xc0002f00020009c0090006f
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_5 : Box (siteArcs false) 0 6144 134217728 268435456 :=
  tile 4 0xa0002e000178001000560075
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_6 : Box (siteArcs false) 0 6144 268435456 536870912 :=
  tile 4 0xb00008005340005c000a0051
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_7 : Box (siteArcs false) 0 6144 536870912 1073741824 :=
  tile 4 0xf0002c0005c000a004d
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid10a_8 : Box (siteArcs false) 0 6144 1073741824 2147483648 :=
  tile 4 0xf0002f80014004e004d
    (by decide) (by decide) (by decide +kernel)

theorem grid10a : Pass (siteArcs false) 0 6144 :=
  (joinY 1073741824 (joinY 536870912 (joinY 268435456 (joinY 134217728 (joinY 67108864 (joinY 33554432 (joinX 3072 grid10a_1 grid10a_2) grid10a_3) grid10a_4) grid10a_5) grid10a_6) grid10a_7) grid10a_8)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_1 : Box (siteArcs true) 6144 10496 0 134217728 :=
  tile 13 0x28000b600040013801338000a0026c0009780010005740005001500277c000940005b0002800a800ee00c200e4e00040013f400050015801428000b80013c0008002b0039780013c0008002be00028009b00020009e00028009a0002e0004e000280098009a0094006e805180362021e015b80e5c08e406cb
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_2 : Box (siteArcs true) 10496 14848 0 134217728 :=
  tile 9 0x1000168000a002aa0002d00016f00020009c0090006f004a003740204014f
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_3 : Box (siteArcs true) 6144 14848 134217728 268435456 :=
  tile 5 0x780013c0008002bf000240005a0002800a800e600be
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_4 : Box (siteArcs true) 6144 14848 268435456 536870912 :=
  tile 5 0x1e0004f000280098009b00017000260001000a400e200b8
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_5 : Box (siteArcs true) 14848 23552 0 536870912 :=
  tile 7 0xc0009e00040015f80013c0008002b003b7800120002c00050013001bf8000a0026bc0008002bbc0008002b00280030c0260020d
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_6 : Box (siteArcs true) 6144 23552 536870912 1073741824 :=
  tile 6 0x20002c00050013500016c000800270026002660002e0004bc0008002bf0002800a8013a010a
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_7 : Box (siteArcs true) 6144 23552 1073741824 2147483648 :=
  tile 5 0x1780010005778001000560050f00027800100057e0004f0002000ac00ec010f
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem grid11b_8 : Box (siteArcs true) 23552 40960 0 2147483648 :=
  tile 8 0x1e0004a0002d0001400540077f0002500017c000a002a003b8030a8000b400050015780013c0008002bf0002780010005600760087de00040015c0005a0002800ac00e5e0004f000280098009b40005f0002780010005600770061005f40504044b
    (by decide) (by decide) (by decide +kernel)

theorem grid11b : Pass (siteArcs true) 6144 40960 :=
  (joinX 23552 (joinY 1073741824 (joinY 536870912 (joinX 14848 (joinY 268435456 (joinY 134217728 (joinX 10496 grid11b_1 grid11b_2) grid11b_3) grid11b_4) grid11b_5) grid11b_6) grid11b_7) grid11b_8)

end LJFixed

namespace LJFixed
open LJForce OMA.S_lennard_jones_cluster_minimal_pair_distance

theorem all_pairs : PairPass :=
  pair_pass grid0a grid0b grid1a grid1b grid2a grid2b grid3b
    grid4a grid4b grid6b grid7a grid7b grid9b

theorem all_sites : SitePass :=
  sitePass_of_mesh grid10a grid11b


/-- Exclusion at the trial energy for any stationary 13-particle configuration. -/
theorem thirteen (x : Fin 13 → E) (hx : Stationary x) (hL : 4432/100 ≤ -4 * energy x)
    (i j : Fin 13) (hij : i ≠ j) : 1 < dist (x i) (x j) := by
  let pairs := (Finset.univ : Finset (Fin 13 × Fin 13)).filter (fun p => p.1 ≠ p.2)
  have hp : (i,j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  obtain ⟨z,hz,hm⟩ := pairs.exists_min_image (fun p => dist (x p.1) (x p.2)) ⟨_,hp⟩
  have short (a b : Fin 13) (hab : a ≠ b) : dist (x z.1) (x z.2) ≤ dist (x a) (x b) :=
    hm (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩)
  have hne : z.1 ≠ z.2 := (Finset.mem_filter.mp hz).2
  exact (LJEnergy.shortest (exclude13 all_pairs all_sites) x hx
    hL z.1 z.2 hne short).trans_le (short i j hij)

end LJFixed

namespace LJFixed
open OMA.S_lennard_jones_cluster_minimal_pair_distance

/-- Strict separation in every global minimum of order thirteen. -/
theorem optimal_thirteen (x : Fin 13 → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin 13) (hij : i ≠ j) : 1 < dist (x i) (x j) := by
  apply thirteen x ⟨hx.1, fun u => LJForce.directional_force x u hx⟩ (LJTrials.trial13 x hx) i j hij

end LJFixed

#print axioms LJTrials.trial13
#print axioms LJFixed.exclude13
#print axioms LJFixed.thirteen
#print axioms LJFixed.optimal_thirteen
