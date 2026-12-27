import Mathlib

/-!
# A kernel certificate for fourteen Lennard-Jones particles
@bigdog69-lab with OpenAI Codex. 27 December 2026.

This file gives a CONDITIONAL theorem. Its remaining hypotheses are
  LJFourteen.PairPass LJFourteen.packet.K LJFourteen.charge
  LJFourteen.SitePass LJFourteen.packet.K LJFourteen.charge
The accompanying separate arithmetic verifier treats those inequalities.
There is no interface importing external results into Lean.

Under these hypotheses, LJFourteen.stationary14 gives strict separation
at score at least 47.84, and LJFourteen.order14 gives strict separation
for every minimizer of order fourteen. The trial bound and positivity
of the kernel have no such hypotheses. See NOTICE for attribution.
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1408-L1428
-- Credit: @drdedge for the integer-coordinate comparison in strip_bound.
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

theorem C_zero (t : ℝ) : C 0 t = -1 / t^7 := by
  by_cases ht : t = 0
  · simp [C, ht]
  unfold C
  field_simp
  ring

theorem proj_sq {e : E} (he : ‖e‖ = 1) (x : E) : ⟪x,e⟫^2 ≤ ‖x‖^2 := by
  apply sq_le_sq.mpr
  simpa only [he, mul_one, abs_of_nonneg (norm_nonneg x)] using abs_real_inner_le_norm x e

end LJInterp

namespace LJFourteen
open LJForce LJEnergy LJShift LJInterp
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open scoped RealInnerProductSpace
noncomputable section

def L : ℝ := 4784/100
def k : ℝ := 25160003/10^9
def β : ℝ := 52535698/10^9
def b : ℝ := 57144/10^6

-- The score used in the two endpoint estimates.
set_option maxHeartbeats 4000000 in
theorem trial14 (x : Fin 14 → E) (hx : IsOptimal x) : L ≤ -4 * energy x := by
  exact LJTrials.trial (T := 4784)
    ![10000,10002,797,4313,10007,19207,4322,9989,786,15677,9944,19198,15664,20108]
    ![10000,4313,10002,797,4322,10007,19207,15677,9989,786,15664,9944,19198,20107]
    ![10000,797,4313,10002,19207,4322,10007,786,15677,9989,19198,15664,9944,20108]
    (by unfold LJTrials.certificate; decide +kernel) x hx

def ramp (l r t : ℝ) := max 0 (min 1 ((8*t-l)/(r-l)))
theorem rMono (l r : ℝ) (hl : l < r) : Monotone (ramp l r) := by
  intro x y h
  unfold ramp
  have hpos := sub_pos.mpr hl
  gcongr

theorem rLo (l r t : ℝ) (hl : l < r) (h : 8*t ≤ l) : ramp l r t = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (sub_nonneg.mpr hl.le))

theorem rHi (l r t : ℝ) (hl : l < r) (h : r ≤ 8*t) : ramp l r t = 1 := by
  have h₁ : 1 ≤ (8*t-l)/(r-l) := (one_le_div (sub_pos.mpr hl)).mpr (by linarith only [h])
  rw [ramp, min_eq_left h₁, max_eq_right zero_le_one]

theorem rMid (l r t : ℝ) (hl : l < r) (h₀ : l ≤ 8*t) (h₁ : 8*t ≤ r) :
    ramp l r t = (8*t-l)/(r-l) := by
  rw [ramp, min_eq_right ((div_le_one (sub_pos.mpr hl)).mpr (by linarith only [h₁])),
    max_eq_right (div_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hl.le))]

def profile (v : ℝ) : ℝ :=
  (40459002 * ramp 0 1 v +
   32806098 * ramp 1 2 v +
   35397462 * ramp 2 3 v +
   20798077 * ramp 3 4 v +
   47016163 * ramp 4 5 v +
   48981261 * ramp 5 6 v +
   68720827 * ramp 6 7 v +
   59783179 * ramp 7 8 v +
   34086462 * ramp 8 9 v +
   30309629 * ramp 9 10 v +
   11804295 * ramp 10 11 v +
   12694513 * ramp 11 12 v +
   1 * ramp 12 14 v +
   27 * ramp 16 20 v) / 10^9

set_option maxHeartbeats 2000000 in
theorem mono : Monotone profile := by
  intro x y h
  unfold profile
  gcongr
  all_goals exact rMono _ _ (by norm_num) h

theorem left_zero {v : ℝ} (hv : v ≤ 0) : profile v = 0 := by
  unfold profile
  rw [
rLo 0 1 v (by norm_num) (by linarith only [hv]),
    rLo 1 2 v (by norm_num) (by linarith only [hv]),
    rLo 2 3 v (by norm_num) (by linarith only [hv]),
    rLo 3 4 v (by norm_num) (by linarith only [hv]),
    rLo 4 5 v (by norm_num) (by linarith only [hv]),
    rLo 5 6 v (by norm_num) (by linarith only [hv]),
    rLo 6 7 v (by norm_num) (by linarith only [hv]),
    rLo 7 8 v (by norm_num) (by linarith only [hv]),
    rLo 8 9 v (by norm_num) (by linarith only [hv]),
    rLo 9 10 v (by norm_num) (by linarith only [hv]),
    rLo 10 11 v (by norm_num) (by linarith only [hv]),
    rLo 11 12 v (by norm_num) (by linarith only [hv]),
    rLo 12 14 v (by norm_num) (by linarith only [hv]),
    rLo 16 20 v (by norm_num) (by linarith only [hv])]
  norm_num

theorem profile_high {v : ℝ} (hv : 5/2 ≤ v) : profile v = 442856996/10^9 := by
  unfold profile
  rw [
rHi 0 1 v (by norm_num) (by linarith only [hv]),
    rHi 1 2 v (by norm_num) (by linarith only [hv]),
    rHi 2 3 v (by norm_num) (by linarith only [hv]),
    rHi 3 4 v (by norm_num) (by linarith only [hv]),
    rHi 4 5 v (by norm_num) (by linarith only [hv]),
    rHi 5 6 v (by norm_num) (by linarith only [hv]),
    rHi 6 7 v (by norm_num) (by linarith only [hv]),
    rHi 7 8 v (by norm_num) (by linarith only [hv]),
    rHi 8 9 v (by norm_num) (by linarith only [hv]),
    rHi 9 10 v (by norm_num) (by linarith only [hv]),
    rHi 10 11 v (by norm_num) (by linarith only [hv]),
    rHi 11 12 v (by norm_num) (by linarith only [hv]),
    rHi 12 14 v (by norm_num) (by linarith only [hv]),
    rHi 16 20 v (by norm_num) (by linarith only [hv])]
  norm_num

theorem profile_lower (x : ℝ) : 0 ≤ profile x := by
  rcases le_total x 0 with h|h
  · exact (left_zero h).ge
  · exact (left_zero le_rfl).ge.trans (mono h)

theorem profile_upper (x : ℝ) : profile x ≤ 1/2 := by
  rcases le_total x (5/2) with h|h
  · exact (mono h).trans (by rw [profile_high le_rfl]; norm_num)
  · rw [profile_high h]
    norm_num

def speed (t : ℝ) : ℝ := profile t - profile (-t)

theorem speed_odd (t : ℝ) : speed (-t) = -speed t := by
  simp only [speed, neg_neg]
  ring

theorem speed_mono : Monotone speed :=
  fun _ _ h => sub_le_sub (mono h) (mono (neg_le_neg h))

theorem speed_lower (t : ℝ) : -1/2 ≤ speed t := by
  unfold speed
  linarith only [profile_lower t,profile_upper (-t)]

theorem speed_high : 1/2 - speed (3/2) ≤ b := by
  rw [speed, left_zero (v := -(3/2)) (by norm_num)]
  norm_num [profile,ramp,b, max_def, min_def]

set_option maxHeartbeats 2200000 in
theorem interval0 (x : ℝ) (hl : 0/8 ≤ x) (hu : x ≤ 1/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 4 5 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 5 6 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 6 7 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 7 8 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 8 9 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 9 10 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 10 11 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 11 12 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(1:ℝ)/8)]

set_option maxHeartbeats 2200000 in
theorem interval1 (x : ℝ) (hl : 1/8 ≤ x) (hu : x ≤ 2/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 4 5 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 5 6 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 6 7 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 7 8 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 8 9 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 9 10 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 10 11 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 11 12 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(1:ℝ)/4)]

set_option maxHeartbeats 2200000 in
theorem interval2 (x : ℝ) (hl : 2/8 ≤ x) (hu : x ≤ 3/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 4 5 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 5 6 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 6 7 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 7 8 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 8 9 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 9 10 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 10 11 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 11 12 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(3:ℝ)/8)]

set_option maxHeartbeats 2200000 in
theorem interval3 (x : ℝ) (hl : 3/8 ≤ x) (hu : x ≤ 4/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 4 5 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 5 6 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 6 7 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 7 8 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 8 9 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 9 10 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 10 11 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 11 12 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(385170647:ℝ)/906210858)]

set_option maxHeartbeats 2200000 in
theorem interval4 (x : ℝ) (hl : 4/8 ≤ x) (hu : x ≤ 5/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 4 5 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 5 6 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 6 7 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 7 8 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 8 9 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 9 10 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 10 11 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 11 12 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(282383779:ℝ)/495063386)]

set_option maxHeartbeats 2200000 in
theorem interval5 (x : ℝ) (hl : 5/8 ≤ x) (hu : x ≤ 6/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 4 5 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 5 6 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 6 7 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 7 8 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 8 9 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 9 10 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 10 11 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 11 12 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(5:ℝ)/8)]

set_option maxHeartbeats 2200000 in
theorem interval6 (x : ℝ) (hl : 6/8 ≤ x) (hu : x ≤ 7/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 4 5 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 5 6 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 6 7 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 7 8 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 8 9 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 9 10 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 10 11 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 11 12 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(7:ℝ)/8)]

set_option maxHeartbeats 2200000 in
theorem interval7 (x : ℝ) (hl : 7/8 ≤ x) (hu : x ≤ 8/8) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rw [speed, left_zero (v := -(x+1/2)) (by linarith only [hl])]
  unfold profile
  rw [
rHi 0 1 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 1 2 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 2 3 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 3 4 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 4 5 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 5 6 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 6 7 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 7 8 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 8 9 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 9 10 (x+1/2) (by norm_num) (by linarith only [hl]),
    rHi 10 11 (x+1/2) (by norm_num) (by linarith only [hl]),
    rMid 11 12 (x+1/2) (by norm_num) (by linarith only [hl]) (by linarith only [hu]),
    rLo 12 14 (x+1/2) (by norm_num) (by linarith only [hu]),
    rLo 16 20 (x+1/2) (by norm_num) (by linarith only [hu])]
  unfold b k
  linarith only [hl, hu, sq_nonneg (x-(1:ℝ)/1)]

theorem depth (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 1) :
    x*(1/2-speed (x+1/2)) - k*(1-x^2) ≤ b := by
  rcases le_total x (1/8) with h0|h0
  · exact interval0 x (by simpa only [zero_div] using hl) h0
  rcases le_total x (2/8) with h1|h1
  · exact interval1 x h0 h1
  rcases le_total x (3/8) with h2|h2
  · exact interval2 x h1 h2
  rcases le_total x (4/8) with h3|h3
  · exact interval3 x h2 h3
  rcases le_total x (5/8) with h4|h4
  · exact interval4 x h3 h4
  rcases le_total x (6/8) with h5|h5
  · exact interval5 x h4 h5
  rcases le_total x (7/8) with h6|h6
  · exact interval6 x h5 h6
  exact interval7 x h6 (by linarith only [hu])

end
end LJFourteen

-- Generalizing the velocity lemmas of sturdy4days to a monotone polyline.
namespace LJFourteen
open LJForce LJEnergy LJShift LJInterp
open scoped RealInnerProductSpace
noncomputable section

theorem kpos : 0 ≤ k := by norm_num [k]
theorem bpos : 0 ≤ b := by norm_num [b]
theorem betapos : 0 ≤ β := by norm_num [β]
theorem limit : b*12 + β * L / 8 ≤ 1 := by norm_num [b, β, L]

def vel (e y : E) : E :=
  k • y + (1/2 + speed (z e y) - k * (z e y + 1/2)) • e

theorem product (x y : ℝ) : 0 ≤ (speed x - speed y) * (x-y) := by
  rcases le_total x y with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (speed_mono h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (speed_mono h)) (sub_nonneg.mpr h)

theorem pairZero {e : E} (he : ‖e‖ = 1)
    (x y : E) : work 0 x y (vel e x) (vel e y) ≤ 0 := by
  have hproj : ⟪x-y,e⟫ = z e x - z e y := by
    rw [inner_sub_left, z, z]
    ring
  have hs := proj_sq he (x-y)
  rw [hproj] at hs
  rw [work, C_zero]
  apply mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num)
    (pow_nonneg (sq_nonneg (dist x y)) 7))
  rw [vel, vel, add_sub_add_comm, ← smul_sub, ← sub_smul, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hproj]
  linear_combination mul_nonneg kpos (sub_nonneg.mpr hs) + product (z e x) (z e y)

def ray14 (t s : ℝ) : ℝ :=
  -1/s^7 * (k*(s-t^2) + t*(1/2 + speed (t-1/2)))

theorem rayNonpos {t s : ℝ} (ht : 0 ≤ t) (hts : t^2 ≤ s) : ray14 t s ≤ 0 := by
  have hc : 0 ≤ 1/2 + speed (t-1/2) := by linarith only [speed_lower (t-1/2)]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ((sq_nonneg _).trans hts) 7))
    (add_nonneg (mul_nonneg kpos (sub_nonneg.mpr hts)) (mul_nonneg ht hc))

theorem rayLe {x s : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) (hxs : x^2 ≤ s) :
    ray14 (-x) s ≤ b := by
  have hs0 := zero_lt_one.trans_le hs
  rw [ray14, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < s^7),
    show -x-1/2 = -(x+1/2) by ring, speed_odd]
  rcases le_total x 1 with hx1|hx1
  · linear_combination depth x hx hx1 + mul_le_mul_of_nonneg_left hs kpos +
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=7) hs) bpos
  · have hxl : x ≤ s^7 := calc
      x ≤ x^2 := le_self_pow₀ hx1 (by decide)
      _ ≤ s := hxs
      _ ≤ s^7 := le_self_pow₀ hs (by decide)
    have h : 1/2 - speed (x+1/2) ≤ b :=
      (sub_le_sub_left (speed_mono (by linarith only [hx1] : (3:ℝ)/2 ≤ x+1/2)) _).trans speed_high
    linear_combination mul_nonneg kpos (sub_nonneg.mpr hxs) +
      mul_le_mul_of_nonneg_right h hx + mul_le_mul_of_nonneg_left hxl bpos

theorem ray_eq14 (e y : E) :
    work 0 y 0 (vel e y) 0 = ray14 ⟪y,e⟫ (‖y‖^2) := by
  rw [work, C_zero, dist_zero_right, sub_zero, sub_zero, vel, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, z, ray14]
  ring

theorem vel_reflect {e : E} (he : ‖e‖ = 1) (y : E) :
    vel e (e-y) = e - vel e y := by
  have hz : z e (e-y) = -z e y := by
    rw [z, z, inner_sub_left, real_inner_self_eq_norm_sq, he]
    ring
  rw [vel, vel, hz, speed_odd]
  module

theorem ray_other14 {e : E} (he : ‖e‖ = 1) (y : E) :
    work 0 y e (vel e y) e = ray14 (1-⟪y,e⟫) (dist y e ^ 2) := by
  have h := ray_eq14 e (e-y)
  rw [vel_reflect he, inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow,
    ← dist_eq_norm, dist_comm e y] at h
  rw [← h, work, work, sub_zero, sub_zero, dist_zero_right, ← dist_eq_norm,
    dist_comm e y, ← neg_sub y e, ← neg_sub (vel e y) e, inner_neg_neg]

theorem siteZero {e : E} (he : ‖e‖ = 1) (y : E)
    (h0 : 1 ≤ ‖y‖^2) (h1 : 1 ≤ dist y e ^ 2) :
    work 0 y 0 (vel e y) 0 + work 0 y e (vel e y) e ≤ b := by
  rw [ray_eq14, ray_other14 he]
  have hs := proj_sq he y
  have ht := proj_sq he (e-y)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow, ← dist_eq_norm, dist_comm e y] at ht
  have hr {s t : ℝ} (hst : t^2 ≤ s) (hs1 : 1 ≤ s) : ray14 t s ≤ b := by
    rcases le_total 0 t with hx | hx
    · exact (rayNonpos hx hst).trans bpos
    · simpa only [neg_neg] using
        rayLe (neg_nonneg.mpr hx) hs1 (by simpa only [neg_sq] using hst)
  rcases le_total 0 ⟪y,e⟫ with ht0 | ht0
  · exact (add_le_add (rayNonpos ht0 hs) (hr ht h1)).trans (zero_add b).le
  · exact (add_le_add (hr hs h0)
      (rayNonpos (by linarith only [ht0] : 0 ≤ 1-⟪y,e⟫) ht)).trans (add_zero b).le

end
end LJFourteen

namespace LJFourteen
open LJForce LJEnergy LJShift LJInterp
open scoped RealInnerProductSpace
noncomputable section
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
noncomputable def axial (v : ℝ) := 1/2 + speed v

/-- Pair work for signed heights v,w and squared distance d. -/
noncomputable def pair (v w d : ℝ) :=
  C 1 d * (k*d + (v-w) * (speed v - speed w - k * (v-w)))

/-- Total work against both anchors at signed height v and squared norm u. -/
noncomputable def site (v u : ℝ) :=
  C 1 u * (k*u + (v+1/2) * (axial v - k*(v+1/2))) +
  C 1 (u - 2*v) * (k*(u - 2*v) + (v-1/2) * (axial v - 1 - k*(v-1/2)))

theorem pair_eq (e x y : E) :
    work 1 x y (vel e x) (vel e y) =
      pair (z e x) (z e y) (dist x y ^ 2) := by
  have hdiff : vel e x - vel e y =
      k • (x-y) + (speed (z e x) - speed (z e y) - k * (z e x - z e y)) • e := by
    unfold vel
    module
  have hp : ⟪x-y, e⟫ = z e x - z e y := by
    rw [inner_sub_left, z, z, sub_sub_sub_cancel_right]
  rw [work, hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← dist_eq_norm, hp, pair]
  ring

theorem site_eq {e : E} (he : ‖e‖ = 1) (y : E) :
    work 1 y 0 (vel e y) 0 + work 1 y e (vel e y) e =
      site (z e y) (‖y‖ ^ 2) := by
  have hdiff : vel e y - e =
      k • (y-e) + (axial (z e y) - 1 - k * (z e y - 1/2)) • e := by
    unfold vel axial
    module
  have hp : ⟪y, e⟫ = z e y + 1/2 := by rw [z, sub_add_cancel]
  have hp' : ⟪y-e, e⟫ = z e y - 1/2 := by
    rw [inner_sub_left, hp, real_inner_self_eq_norm_sq, he]
    ring
  have h0 : ⟪y, vel e y⟫ =
      k*‖y‖^2 + (z e y + 1/2) * (axial (z e y) - k*(z e y + 1/2)) := by
    rw [vel, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp, axial]
    ring
  have h1 : ⟪y-e, vel e y - e⟫ =
      k*dist y e ^ 2 + (z e y - 1/2) * (axial (z e y) - 1 - k*(z e y - 1/2)) := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm, hp']
    ring
  simp only [work, sub_zero, dist_zero_right, h0, h1, far_sq he, site]

/-- A symmetric kernel after choosing the axis. The two arguments of D
are the signed height and squared distance from the anchor at zero.
The arguments of P are two signed heights and the squared distance. -/
structure Kernel where
  P : ℝ → ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ
  H : ℝ

def Good (K : Kernel) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (y : ι → E) (e : E), ‖e‖ = 1 →
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, K.P (z e (y i)) (z e (y j)) (dist (y i) (y j)^2)) +
      2*(∑ i ∈ s, K.D (z e (y i)) (‖y i‖^2)) + K.H

def PairPass (K : Kernel) (U : ℝ → ℝ) : Prop :=
  ∀ v w s : ℝ, 1 ≤ s → (v-w)^2 ≤ s →
    pair v w s + β * score s + K.P v w s ≤ U v + U w

def SitePass (K : Kernel) (U : ℝ → ℝ) : Prop :=
  ∀ v u : ℝ, 1 ≤ u → (v+1/2)^2 ≤ u → 1 ≤ u - 2*v →
    site v u + β * (score u + score (u-2*v) - L/12) +
      11 * U v + K.D v u + K.P v v 0 / 2 + K.H / 24 < 1/12

/-- The scalar inequalities and positivity of the kernel imply strict exclusion. -/
theorem exclusion (K : Kernel) (U : ℝ → ℝ) (hk : Good K)
    (hp : PairPass K U) (hs : SitePass K U) : Exclusion 14 L := by
  intro s y e q hcard he hq hq' h0 h1 hsep hscore hbal
  let u := fun i => vel e (y i)
  have hm : (s.card : ℝ) = 12 := by norm_num [hcard]
  have hone : total s y u e 1 + β * (normalizedScore s y e - L) < 1 := by
    refine energy_budget s (fun i => work 1 (y i) 0 (u i) 0 + work 1 (y i) e (u i) e)
      (fun i => score (‖y i‖ ^ 2) + score (dist (y i) e ^ 2))
      (fun i => U (z e (y i))) (fun i => K.D (z e (y i)) (‖y i‖^2))
      (fun i j => work 1 (y i) (y j) (u i) (u j))
      (fun i j => score (dist (y i) (y j) ^ 2))
      (fun i j => K.P (z e (y i)) (z e (y j)) (dist (y i) (y j)^2))
      K.H β L 12 hm (by norm_num)
      (fun i _ => ⟨work_self _ _ _, by simp [score_zero]⟩) (hk s y e he) ?_ ?_
    · intro i hi j hj hij
      unfold u
      rw [pair_eq]
      exact hp _ _ _ (hsep i hi j hj hij) (gap_projection he _ _)
    · intro i hi
      unfold u
      rw [site_eq he, far_sq he, hm, dist_self, zero_pow (by decide : 2 ≠ 0)]
      norm_num
      exact hs _ _ (h0 i hi) (projection he _) ((h1 i hi).trans_eq (far_sq he _))
  have hzero : total s y u e 0 ≤ 1 - β*L/8 := by
    have hpp : (∑ i ∈ s, ∑ j ∈ s, work 0 (y i) (y j) (u i) (u j)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => pairZero he _ _
    have hss : (∑ i ∈ s, (work 0 (y i) 0 (u i) 0 + work 0 (y i) e (u i) e)) ≤
        ∑ _i ∈ s, b := Finset.sum_le_sum fun i hi => siteZero he _ (h0 i hi) (h1 i hi)
    rw [Finset.sum_const, nsmul_eq_mul, hm] at hss
    unfold total
    linarith only [hpp,hss,limit]
  have h := interpolate s y u e hq hq' betapos (by norm_num [L]) hscore hzero hone
  unfold total at h
  linarith only [h, hbal u]

open OMA.S_lennard_jones_cluster_minimal_pair_distance
/-- A general kernel suffices if it meets both local inequalities. -/
theorem stationary_of_kernel (K : Kernel) (U : ℝ → ℝ) (hk : Good K)
    (hp : PairPass K U) (hs : SitePass K U)
    (x : Fin 14 → E) (hx : Stationary x) (hL : L ≤ -4 * energy x)
    (i j : Fin 14) (hij : i ≠ j) : 1 < dist (x i) (x j) := by
  let pairs := (Finset.univ : Finset (Fin 14 × Fin 14)).filter (fun p => p.1 ≠ p.2)
  have hp0 : (i,j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  obtain ⟨z,hz,hm⟩ := pairs.exists_min_image (fun p => dist (x p.1) (x p.2)) ⟨_,hp0⟩
  have short (a b : Fin 14) (hab : a ≠ b) : dist (x z.1) (x z.2) ≤ dist (x a) (x b) :=
    hm (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩)
  have hne : z.1 ≠ z.2 := (Finset.mem_filter.mp hz).2
  exact (LJEnergy.shortest (exclusion K U hk hp hs) x hx
    hL z.1 z.2 hne short).trans_le (short i j hij)

end
end LJFourteen

namespace LJPlane
open LJForce LJGroup Filter Topology
open scoped RealInnerProductSpace
noncomputable section

theorem constant_one : Positive (fun _ _ => 1) := by
  intro ι t x w
  rw [Finset.sum_comm]
  simpa only [sq, Finset.sum_mul, Finset.mul_sum, mul_one] using sq_nonneg (∑ i ∈ t, w i)

theorem add {K H : E → E → ℝ} (hk : Positive K) (hh : Positive H) :
    Positive (fun x y => K x y + H x y) := by
  intro ι t x w
  simpa only [mul_add, Finset.sum_add_distrib] using add_nonneg (hk ι t x w) (hh ι t x w)

theorem scale {K : E → E → ℝ} (hk : Positive K) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun x y => c * K x y) := by
  intro ι t x w
  have h := mul_nonneg hc (hk ι t x w)
  simp only [Finset.mul_sum] at h
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem weighted {K : E → E → ℝ} (hk : Positive K) (f : E → ℝ) :
    Positive (fun x y => f x * f y * K x y) := by
  intro ι t x w
  exact (hk ι t x (fun i => w i * f (x i))).trans_eq
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem inner_mul {K : E → E → ℝ} (hk : Positive K) :
    Positive (fun x y => ⟪x,y⟫ * K x y) := by
  have h (i : Fin 3) := weighted hk (fun x => x i)
  have h' := add (h 0) (add (h 1) (h 2))
  have heq : (fun x y : E => ⟪x,y⟫ * K x y) =
      fun x y : E => x 0 * y 0 * K x y + (x 1 * y 1 * K x y + x 2 * y 2 * K x y) := by
    funext x y
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    ring
  rw [heq]
  exact h'

theorem inner_pow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Positive (fun x y => (1+a*⟪x,y⟫)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant_one
  | succ n ih =>
    have h := add ih (scale (inner_mul ih) ha)
    have heq : (fun x y : E => (1+a*⟪x,y⟫)^(n+1)) =
        fun x y : E => (1+a*⟪x,y⟫)^n + a * (⟪x,y⟫ * (1+a*⟪x,y⟫)^n) := by
      funext x y
      ring
    rw [heq]
    exact h

theorem inner_exp {a : ℝ} (ha : 0 ≤ a) :
    Positive (fun x y => Real.exp (a*⟪x,y⟫)) := by
  intro ι t x w
  have lim (i j : ι) : Tendsto (fun n : ℕ =>
      w i * w j * (1+(a/n)*⟪x i,x j⟫)^n) atTop (𝓝 (w i * w j * Real.exp (a*⟪x i,x j⟫))) := by
    simpa only [div_mul_eq_mul_div] using
      (Real.tendsto_one_add_div_pow_exp (a*⟪x i,x j⟫)).const_mul (w i * w j)
  have h := tendsto_finsetSum t fun i _ => tendsto_finsetSum t fun j _ => lim i j
  exact ge_of_tendsto' h fun n => inner_pow (div_nonneg ha (Nat.cast_nonneg n)) n ι t x w

/-- Positive definiteness of the Gaussian in three dimensions. -/
theorem damp {g : ℝ} (hg : 0 ≤ g) :
    Positive (fun x y => Real.exp (-g * dist x y ^ 2)) := by
  have h := weighted (inner_exp (show 0 ≤ 2*g by positivity)) (fun x => Real.exp (-g*‖x‖^2))
  have heq : (fun x y : E => Real.exp (-g * dist x y ^ 2)) =
      fun x y : E => Real.exp (-g*‖x‖^2) * Real.exp (-g*‖y‖^2) * Real.exp (2*g*⟪x,y⟫) := by
    funext x y
    rw [← Real.exp_add, ← Real.exp_add, dist_eq_norm, norm_sub_sq_real]
    congr 1
    ring
  rw [heq]
  exact h

theorem phase_mul {K : E → E → ℝ} (hk : Positive K) (f : E → ℝ) :
    Positive (fun x y => Real.cos (f x - f y) * K x y) := by
  have h := add (weighted hk (fun x => Real.cos (f x))) (weighted hk (fun x => Real.sin (f x)))
  simpa only [Real.cos_sub, add_mul] using h

end
end LJPlane

namespace LJPlane
open LJForce LJGroup Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

/-- Circular average. We use squared transverse distance as the second input. -/
def disk (p s : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..(2*π), cos (p * √s * cos t)) / (2*π)

theorem disk_zero (p : ℝ) : disk p 0 = 1 := by
  have ho : 2*π ≠ 0 := by positivity
  simp [disk, ho]

theorem angle (p a b : ℝ) :
    disk p (a^2+b^2) =
      (∫ t in (0:ℝ)..(2*π), cos (p * (a*cos t + b*sin t))) / (2*π) := by
  let u : ℂ := ⟨a,b⟩
  have hn : √(a^2+b^2) = ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u), Complex.sq_norm, Complex.normSq_apply]
    simp [u,sq]
  let F := fun t : ℝ => cos (p * ‖u‖ * cos t)
  have hF : Function.Periodic F (2*π) := by intro t; simp only [F,cos_add_two_pi]
  have heq : (fun t : ℝ => cos (p * (a*cos t + b*sin t))) = fun t => F (t-u.arg) := by
    funext t
    have hc : ‖u‖ * cos u.arg = a := Complex.norm_mul_cos_arg u
    have hs : ‖u‖ * sin u.arg = b := Complex.norm_mul_sin_arg u
    unfold F
    rw [cos_sub]
    congr 1
    linear_combination -(p*cos t)*hc - (p*sin t)*hs
  rw [disk, hn, heq, intervalIntegral.integral_comp_sub_right F u.arg]
  simpa only [zero_add,add_zero,zero_sub,sub_eq_add_neg,add_comm _ (-u.arg),F] using
    congrArg (· / (2*π)) (hF.intervalIntegral_add_eq 0 (-u.arg))

theorem transverse {e : E} (he : ‖e‖=1) :
    ∃ a b : E → ℝ, ∀ x y : E,
      dist x y ^ 2 - ⟪x-y,e⟫^2 = (a x-a y)^2+(b x-b y)^2 := by
  let w : E := EuclideanSpace.single 0 1
  have hw : ‖e‖ = ‖w‖ := by simp [he,w]
  obtain ⟨f,hf⟩ : ∃ f : E ≃ₗᵢ[ℝ] E, f e = w :=
    ⟨_, Submodule.reflection_sub hw⟩
  refine ⟨fun x => f x 1,fun x => f x 2,?_⟩
  intro x y
  have hi : ⟪x-y,e⟫ = f (x-y) 0 := by
    rw [← f.inner_map_map, hf]
    simp [w,EuclideanSpace.inner_single_right]
  have h := real_inner_self_eq_norm_sq (f (x-y))
  rw [f.norm_map] at h
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply] at h
  rw [dist_eq_norm,hi,← h, map_sub]
  simp only [PiLp.sub_apply]
  ring

theorem averaged {K : E → E → ℝ} (hk : Positive K) (a b : E → ℝ) (p : ℝ) :
    Positive (fun x y => disk p ((a x-a y)^2+(b x-b y)^2) * K x y) := by
  intro ι s x w
  let phase := fun t : ℝ => fun y : E => p*(a y*cos t + b y*sin t)
  let f := fun i j : ι => fun t : ℝ =>
    w i*w j * (cos (phase t (x i) - phase t (x j)) * K (x i) (x j))
  have hf (i j : ι) : Continuous (f i j) := by unfold f phase; fun_prop
  have h : 0 ≤ ∫ t in (0:ℝ)..(2*π), ∑ i ∈ s, ∑ j ∈ s, f i j t := by
    apply intervalIntegral.integral_nonneg (by positivity)
    exact fun t _ => phase_mul hk (phase t) ι s x w
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun t => ∑ j ∈ s, f i j t) by fun_prop).intervalIntegrable _ _)] at h
  apply (div_nonneg h (by positivity : 0 ≤ 2*π)).trans_eq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf i j).intervalIntegrable _ _), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd (t : ℝ) :
      phase t (x i) - phase t (x j) =
        p*((a (x i)-a (x j))*cos t + (b (x i)-b (x j))*sin t) := by
    unfold phase; ring
  simp only [f, hd, angle, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  ring

def wave (p g s t : ℝ) := disk p (s-t^2) * exp (-g*s)

theorem wave_pos (p : ℝ) {e : E} (he : ‖e‖=1) {g : ℝ} (hg : 0 ≤ g) :
    Positive (fun x y => wave p g (dist x y ^ 2) ⟪x-y,e⟫) := by
  obtain ⟨a,b,h⟩ := transverse he
  simp only [wave,h]
  exact averaged (damp hg) a b p

end
end LJPlane

namespace LJFourteen
open LJForce LJEnergy LJShift LJPlane Real
open scoped RealInnerProductSpace
noncomputable section

def plusK (K L : Kernel) : Kernel where
  P v w s := K.P v w s + L.P v w s
  D v u := K.D v u + L.D v u
  H := K.H + L.H

theorem good_plus {K L : Kernel} (hK : Good K) (hL : Good L) : Good (plusK K L) := by
  intro ι t y e he
  simp only [plusK, Finset.sum_add_distrib]
  linarith only [hK t y e he, hL t y e he]

def sphere {ι κ δ : Type} [Fintype ι] [Fintype κ]
    (f : ℝ) (X : ℝ → ι → ℝ) (Z : κ → ℝ) (T : Finset δ)
    (A : δ → ℝ → ι → ℝ) (B : δ → κ → ℝ) : Kernel where
  P := LJShift.P f X T A
  D := LJShift.D f X Z T A B
  H := LJShift.H f Z T B

theorem good_sphere {ι κ δ : Type} [Fintype ι] [Fintype κ]
    (f : ℝ) (X : ℝ → ι → ℝ) (Z : κ → ℝ) (T : Finset δ)
    (A : δ → ℝ → ι → ℝ) (B : δ → κ → ℝ) :
    Good (sphere f X Z T A B) := by
  intro α t y e he
  exact LJShift.shift_psd f t y e he X Z T A B

def planar (p g : ℝ) (A B : ℝ → ℝ) (h : ℝ) : Kernel where
  P v w s := (A v*A w+B v*B w)*wave p g s (v-w)
  D v u := A v*h*wave p g (u-v-1/4) v
  H := h*h

theorem at_mid {e : E} (he : ‖e‖=1) (x : E) :
    dist x ((1/2:ℝ) • e)^2 = ‖x‖^2 - z e x - 1/4 := by
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,norm_smul,he,z]
  norm_num
  ring

theorem phase_gap (e x y : E) : ⟪x-y,e⟫ = z e x - z e y := by
  rw [inner_sub_left,z,z]
  ring

theorem at_center {e : E} (he : ‖e‖=1) : z e ((1/2 : ℝ) • e) = 0 := by
  rw [z,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
  norm_num

theorem good_planar (p g : ℝ) (hg : 0 ≤ g) (A B : ℝ → ℝ) (h : ℝ) :
    Good (planar p g A B h) := by
  intro ι t y e he
  have hsym (x w : E) : wave p g (dist x w^2) ⟪x-w,e⟫ =
      wave p g (dist w x^2) ⟪w-x,e⟫ := by
    rw [wave,wave,dist_comm,← neg_sub x w,inner_neg_left,neg_sq]
  have hz : wave p g 0 0 = 1 := by simp [wave,disk_zero]
  have h0 := LJGroup.grouped_cov _ (wave_pos p he hg) hsym t
    (fun i (_ : Unit) => y i) (fun _ : Unit => (1/2:ℝ) • e)
    (Finset.univ : Finset (Fin 2)) (fun m i _ => if m = 0 then A (z e (y i)) else B (z e (y i)))
    (fun m _ => if m = 0 then h else 0)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  simp only [phase_gap, at_mid he, at_center he] at h0
  simpa [planar,Fin.sum_univ_two,hz] using h0

/-- One real and one imaginary component, rotated by the axial phase. -/
def spiral (p g q : ℝ) (a b : ℝ → ℝ) (h : ℝ) : Kernel :=
  planar p g (fun v => a v*cos (q*v)-b v*sin (q*v))
             (fun v => a v*sin (q*v)+b v*cos (q*v)) h

theorem good_spiral (p g q : ℝ) (hg : 0 ≤ g) (a b : ℝ → ℝ) (h : ℝ) :
    Good (spiral p g q a b h) :=
  good_planar p g hg _ _ _

theorem spiral_pair (p g q : ℝ) (a b : ℝ → ℝ) (h v w s : ℝ) :
    (spiral p g q a b h).P v w s =
      ((a v*a w + b v*b w)*cos (q*(v-w)) + (a v*b w-b v*a w)*sin (q*(v-w))) *
        wave p g s (v-w) := by
  simp only [spiral,planar,mul_sub q v w,Real.cos_sub,Real.sin_sub]
  ring

end
end LJFourteen

namespace LJFourteen
open LJForce LJEnergy
open OMA.S_lennard_jones_cluster_minimal_pair_distance
noncomputable section

/-- Linear interpolation with flat continuation at the right endpoint.
The abscissas are measured in eighths. -/
def sweep (x l a : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => a
  | (r,b) :: rest =>
      if x ≤ r then a + (b-a)*((x-l)/(r-l)) else sweep x r b rest

def curve (values : List ℤ) (v : ℝ) : ℝ :=
  match values with
  | [] => 0
  | a :: rest =>
    let abscissas : List ℝ := [1,2,3,4,5,6,7,8,9,10,11,12,14,16,20]
    sweep (8*|v|) 0 a (abscissas.zip (rest.map (fun t => (t : ℝ)))) / 10^9

def side (v : ℝ) : ℝ := if v < 0 then -1 else 1

structure Valid where
  K : Kernel
  good : Good K

def together (a b : Valid) : Valid := ⟨plusK a.K b.K, good_plus a.good b.good⟩

/-- Three mobile copies and five fixed centers. -/
def sphereRow (f h0 h1 h2 : ℝ) (a b c : List ℤ) : Valid :=
  let X := fun v => ![-side v/2, (0:ℝ), side v/2]
  let Z := ![(-1:ℝ),-1/2,0,1/2,1]
  let T := (Finset.univ : Finset Unit)
  let A := fun (_ : Unit) v => ![curve a v, curve b v, curve c v]
  let B := fun (_ : Unit) => ![h2,h1,2*h0,h1,h2]
  ⟨sphere f X Z T A B, good_sphere f X Z T A B⟩

/-- Rotating complex weight and a fixed real weight at the midpoint. -/
def polarRow (f t g h : ℝ) (hg : 0 ≤ g) (a b : List ℤ) : Valid :=
  let p := f * Real.sqrt (1-t^2)
  let q := f*t
  let B := fun v => side v * curve b v
  ⟨spiral p g q (curve a) B h, good_spiral p g q hg (curve a) B h⟩

def charge : ℝ → ℝ := curve
  [6998181,7514333,7903357,9196188,9827565,10884406,11186363,11739372,
   11885013,12239216,12484007,13443576,14132989,14929034,15328155,15618208]

def term1 : Valid :=
  sphereRow (29/10) (-21230281/10^9) (9847695/10^9) (-31006171/10^9)
    [-33011521,-20945290,-8879059,-1825478,5228103,8548790,11869476,8708120,
     5546764,-12412900,-30372564,5837715,42047993,42047993,42047993,42047993]
    [11395849,-3023766,-17443380,-25024335,-32605289,-28342273,-24079256,-9939974,
     4199309,25416842,46634375,22705915,-1222546,-1222546,-1222546,-1222546]
    [-33011521,-30971609,-28931698,-29273826,-29615953,-24330160,-19044366,-16222695,
     -13401023,-21449385,-29497747,-17453541,-5409335,-5409335,-5409335,-5409335]

def term2 : Valid :=
  sphereRow (29/10) (145340219/10^9) (-216036986/10^9) (46733706/10^9)
    [10556317,-8718990,-27994297,-32842180,-37690064,-21167196,-4644327,3184890,
     11014107,-19538227,-50090561,-40669306,-31248051,-31248051,-31248051,-31248051]
    [-49883912,-16878174,16127564,36583481,57039397,55669200,54299003,21149676,
     -11999650,38990723,89981096,94353336,98725577,98725577,98725577,98725577]
    [10556317,-9814746,-30185809,-49477277,-68768746,-70628507,-72488269,-37090309,
     -1692349,-37644943,-73597536,-60227394,-46857252,-46857252,-46857252,-46857252]

def term3 : Valid :=
  sphereRow (29/10) (-145991976/10^9) (410567336/10^9) (-60474671/10^9)
    [-26267782,-42743923,-59220063,-103102908,-146985752,-189851252,-232716753,-243158732,
     -253600712,-238356622,-223112533,-219788345,-216464158,-216464158,-216464158,-216464158]
    [361223582,379305367,397387153,391311517,385235881,381682606,378129332,344041169,
     309953006,288732004,267511002,228612758,189714514,189714514,189714514,189714514]
    [-26267782,-25767379,-25266976,-35791202,-46315427,-63940696,-81565965,-85202262,
     -88838558,-88051572,-87264585,-77615671,-67966756,-67966756,-67966756,-67966756]

def term4 : Valid :=
  sphereRow (18/5) (-40776361/10^9) (-225638829/10^9) (39514428/10^9)
    [68870635,42690846,16511058,-18555881,-53622820,-78936422,-104250023,-120030952,
     -135811881,-125469468,-115127055,-133523490,-151919926,-151919926,-151919926,-151919926]
    [-276153580,-259185890,-242218201,-224394196,-206570192,-192678738,-178787283,-191024292,
     -203261300,-225784964,-248308628,-202173093,-156037559,-156037559,-156037559,-156037559]
    [68870635,60446937,52023239,32747603,13471966,5897184,-1677597,15613355,
     32904308,34303835,35703362,16213664,-3276033,-3276033,-3276033,-3276033]

def term5 : Valid :=
  sphereRow (83/20) (-2421788/10^9) (112324431/10^9) (-2239526/10^9)
    [31977067,16757980,1538892,-8276156,-18091205,-10979618,-3868032,-5114245,
     -6360457,-2739741,880975,-41201807,-83284588,-83284588,-83284588,-83284588]
    [59232165,69719176,80206186,74922795,69639403,68593110,67546816,59243977,
     50941137,43991120,37041103,78415881,119790659,119790659,119790659,119790659]
    [31977067,27480638,22984210,28764576,34544942,32579284,30613626,25415230,
     20216834,31395352,42573870,19767446,-3038979,-3038979,-3038979,-3038979]

def term6 : Valid :=
  sphereRow (83/20) (-90855362/10^9) (23374069/10^9) (-122995180/10^9)
    [-123924415,-133609181,-143293947,-132816283,-122338618,-78916388,-35494158,-26633990,
     -17773821,-23358237,-28942654,-35222415,-41502176,-41502176,-41502176,-41502176]
    [30491504,32912242,35332980,52667840,70002700,47725081,25447462,12272874,
     -901714,1737451,4376617,12871802,21366988,21366988,21366988,21366988]
    [-123924415,-136231529,-148538644,-146241777,-143944910,-136748554,-129552198,-115253261,
     -100954325,-105786106,-110617887,-114736177,-118854467,-118854467,-118854467,-118854467]

def term7 : Valid :=
  polarRow (59/20) (0/1) (1/25) (44312448/10^9) (by norm_num)
    [37056487,33203340,29350192,25497045,21643897,14354967,7066038,-222892,
     -7511821,-8190538,-8869255,-9547972,-10226689,-10226689,-10226689,-10226689]
    [0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0]

def term8 : Valid :=
  polarRow (59/20) (2/5) (1/25) (58172720/10^9) (by norm_num)
    [54639348,53142108,51644868,50147627,48650387,37111395,25572403,14033411,
     2494419,-6807551,-16109520,-25411489,-34713459,-34713459,-34713459,-34713459]
    [0,6564471,13128943,19693414,26257886,25752898,25247910,24742923,
     24237935,26117245,27996555,29875866,31755176,31755176,31755176,31755176]

def term9 : Valid :=
  polarRow (59/20) (13/20) (1/25) (37247705/10^9) (by norm_num)
    [39288586,44801896,50315206,55828517,61341827,47960185,34578544,21196902,
     7815261,7856760,7898259,7939759,7981258,7981258,7981258,7981258]
    [0,6058844,12117688,18176532,24235376,24384373,24533371,24682369,
     24831366,30499359,36167352,41835345,47503338,47503338,47503338,47503338]

def term10 : Valid :=
  polarRow (59/20) (17/20) (1/25) (-59573525/10^9) (by norm_num)
    [66074387,46922935,27771483,8620032,-10531420,-2039157,6453107,14945370,
     23437633,4164796,-15108041,-34380878,-53653715,-53653715,-53653715,-53653715]
    [0,9751728,19503455,29255183,39006911,34702368,30397825,26093282,
     21788739,21505799,21222859,20939920,20656980,20656980,20656980,20656980]

def term11 : Valid :=
  polarRow (71/20) (2/5) (1/25) (230071113/10^9) (by norm_num)
    [184465366,170971258,157477150,143983042,130488935,119206440,107923946,96641451,
     85358957,69931345,54503734,39076122,23648510,23648510,23648510,23648510]
    [0,6409965,12819930,19229895,25639860,31316297,36992734,42669171,
     48345608,44023173,39700738,35378303,31055868,31055868,31055868,31055868]

def term12 : Valid :=
  polarRow (71/20) (13/20) (1/25) (67744023/10^9) (by norm_num)
    [70139273,68970911,67802550,66634188,65465827,52205620,38945413,25685205,
     12424998,14974170,17523341,20072513,22621685,22621685,22621685,22621685]
    [0,-1125433,-2250865,-3376298,-4501731,5129912,14761555,24393197,
     34024840,36309835,38594831,40879827,43164823,43164823,43164823,43164823]

def term13 : Valid :=
  polarRow (71/20) (17/20) (1/25) (-209468/10^9) (by norm_num)
    [64968271,59710875,54453480,49196085,43938690,42831724,41724758,40617792,
     39510826,34840830,30170834,25500838,20830841,20830841,20830841,20830841]
    [0,4914915,9829831,14744746,19659661,16741472,13823283,10905094,
     7986904,15502564,23018223,30533882,38049541,38049541,38049541,38049541]

def term14 : Valid :=
  polarRow (79/20) (0/1) (1/25) (0/10^9) (by norm_num)
    [0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0]
    [0,16952787,33905573,50858360,67811147,66443502,65075857,63708212,
     62340567,63728989,65117412,66505834,67894257,67894257,67894257,67894257]

def term15 : Valid :=
  polarRow (79/20) (2/5) (1/25) (65519654/10^9) (by norm_num)
    [60052091,62377215,64702338,67027462,69352586,69825115,70297644,70770173,
     71242702,68348468,65454235,62560001,59665767,59665767,59665767,59665767]
    [0,9670850,19341700,29012549,38683399,34286855,29890311,25493767,
     21097223,14995569,8893915,2792260,-3309394,-3309394,-3309394,-3309394]

def term16 : Valid :=
  polarRow (79/20) (17/20) (1/25) (9563134/10^9) (by norm_num)
    [27244025,26426646,25609266,24791887,23974507,22413719,20852930,19292142,
     17731353,18243700,18756047,19268394,19780741,19780741,19780741,19780741]
    [0,-92819,-185638,-278457,-371277,-416386,-461496,-506605,
     -551715,567096,1685906,2804717,3923528,3923528,3923528,3923528]

def term17 : Valid :=
  polarRow (21/5) (0/1) (1/25) (387189523/10^9) (by norm_num)
    [217716248,205631504,193546761,181462017,169377273,155496804,141616336,127735867,
     113855398,91778432,69701466,47624500,25547534,25547534,25547534,25547534]
    [0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0]

def term18 : Valid :=
  polarRow (21/5) (2/5) (1/25) (107681082/10^9) (by norm_num)
    [73243747,84143726,95043705,105943684,116843663,111862879,106882094,101901310,
     96920526,91326009,85731492,80136975,74542458,74542458,74542458,74542458]
    [0,9907612,19815225,29722837,39630450,25198759,10767067,-3664624,
     -18096315,-26173555,-34250795,-42328036,-50405276,-50405276,-50405276,-50405276]

def term19 : Valid :=
  polarRow (21/5) (13/20) (1/25) (90355122/10^9) (by norm_num)
    [81616307,77491497,73366687,69241877,65117067,60123012,55128956,50134901,
     45140845,41528171,37915496,34302821,30690146,30690146,30690146,30690146]
    [0,-1651287,-3302575,-4953862,-6605149,-11222714,-15840279,-20457845,
     -25075410,-20042824,-15010238,-9977652,-4945067,-4945067,-4945067,-4945067]

def term20 : Valid :=
  polarRow (21/5) (17/20) (1/25) (38638334/10^9) (by norm_num)
    [76864993,74832215,72799438,70766660,68733883,64405930,60077977,55750024,
     51422071,53133991,54845912,56557832,58269753,58269753,58269753,58269753]
    [0,-4259412,-8518824,-12778236,-17037648,-13953143,-10868638,-7784133,
     -4699627,-7151805,-9603983,-12056161,-14508339,-14508339,-14508339,-14508339]

def term21 : Valid :=
  polarRow (6/1) (4/5) (3/250) (4801308/10^9) (by norm_num)
    [-5817157,-4179835,-2542514,-6426451,-10310387,4555185,19420758,4429785,
     -10561188,-21464389,-32367589,-11762977,8841635,8841635,8841635,8841635]
    [0,-1380980,-2761960,-5839261,-8916562,-1999446,4917669,11128885,
     17340101,16375425,15410750,8177334,943917,943917,943917,943917]

def term22 : Valid :=
  polarRow (6/1) (4/5) (3/250) (-31969059/10^9) (by norm_num)
    [-17377744,-16131807,-14885869,-4439073,6007723,7331305,8654888,9460527,
     10266166,5048625,-168917,-621183,-1073449,-1073449,-1073449,-1073449]
    [0,-4316905,-8633811,-15366052,-22098292,-24704143,-27309993,-14820661,
     -2331328,-2292128,-2252929,3863360,9979649,9979649,9979649,9979649]

def term23 : Valid :=
  polarRow (6/1) (4/5) (3/250) (-49393665/10^9) (by norm_num)
    [-74953688,-69734520,-64515351,-53890005,-43264659,-30680455,-18096252,11515646,
     41127543,49682767,58237991,49568297,40898603,40898603,40898603,40898603]
    [0,6656561,13313123,23523116,33733110,62711620,91690129,76883254,
     62076378,41836259,21596140,-1030119,-23656377,-23656377,-23656377,-23656377]

def term24 : Valid :=
  polarRow (1/1) (1/1) (3/250) (487820/10^9) (by norm_num)
    [-1234722,-709147,-183572,-939387,-1695202,-60334,1574533,501828,
     -570878,1165103,2901083,2907104,2913124,2913124,2913124,2913124]
    [0,676657,1353314,-1017870,-3389054,-2859317,-2329580,-1856876,
     -1384171,400979,2186128,1214845,243561,243561,243561,243561]

def term25 : Valid :=
  polarRow (1/1) (1/1) (3/250) (-10454252/10^9) (by norm_num)
    [-6106430,-3590457,-1074484,7503322,16081127,11546540,7011953,3575499,
     139046,1068081,1997117,-779539,-3556194,-3556194,-3556194,-3556194]
    [0,11311127,22622254,20922550,19222845,3949266,-11324312,-10013044,
     -8701775,-986445,6728886,2593835,-1541215,-1541215,-1541215,-1541215]

def term26 : Valid :=
  polarRow (1/1) (1/1) (3/250) (83220204/10^9) (by norm_num)
    [-66585731,-67687513,-68789295,-50861608,-32933922,-9659182,13615559,20589053,
     27562548,21584158,15605768,-941223,-17488214,-17488214,-17488214,-17488214]
    [0,3887149,7774299,19417169,31060040,18591368,6122695,-16272879,
     -38668453,-47858991,-57049528,-51311888,-45574247,-45574247,-45574247,-45574247]

def term27 : Valid :=
  polarRow (35/4) (3/10) (3/250) (5179542/10^9) (by norm_num)
    [-1303159,-1008230,-713301,1054224,2821749,8580922,14340096,16318843,
     18297590,4244723,-9808144,3005989,15820122,15820122,15820122,15820122]
    [0,-6543220,-13086440,-5113597,2859245,540571,-1778103,-14173378,
     -26568653,-21636883,-16705113,-7634184,1436746,1436746,1436746,1436746]

def term28 : Valid :=
  polarRow (35/4) (3/10) (3/250) (-77423720/10^9) (by norm_num)
    [-63305372,-41823632,-20341892,-15861550,-11381208,-21358114,-31335020,-26775219,
     -22215418,-19283053,-16350689,-7872526,605637,605637,605637,605637]
    [0,16596063,33192127,21832751,10473374,-14607250,-39687875,-41888539,
     -44089203,-27802861,-11516520,-8511594,-5506667,-5506667,-5506667,-5506667]

/-- Six spherical and twenty-two polar contributions. -/
def packet : Valid :=
  [term2, term3, term4, term5, term6, term7,
   term8, term9, term10, term11, term12, term13,
   term14, term15, term16, term17, term18, term19,
   term20, term21, term22, term23, term24, term25,
   term26, term27, term28].foldl together term1

theorem packet_good : Good packet.K := packet.good

/-- Strict separation at stationarity above the threshold, conditional
on precisely the two inequalities in the independent certificate. -/
theorem stationary14 (hp : PairPass packet.K charge) (hs : SitePass packet.K charge)
    (x : Fin 14 → E) (hx : Stationary x) (hL : L ≤ -4 * energy x)
    (i j : Fin 14) (hij : i ≠ j) : 1 < dist (x i) (x j) :=
  stationary_of_kernel packet.K charge packet_good hp hs x hx hL i j hij

/-- The two remaining scalar inequalities are checked outside Lean. -/
theorem order14 (hp : PairPass packet.K charge) (hs : SitePass packet.K charge)
    (x : Fin 14 → E) (hx : IsOptimal x)
    (i j : Fin 14) (hij : i ≠ j) : 1 < dist (x i) (x j) :=
  stationary14 hp hs x ⟨hx.1, fun u => LJForce.directional_force x u hx⟩ (trial14 x hx) i j hij

end
end LJFourteen

#print axioms LJFourteen.trial14
#print axioms LJFourteen.packet_good
#print axioms LJFourteen.exclusion
#print axioms LJFourteen.stationary14
#print axioms LJFourteen.order14
