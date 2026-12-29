import OMAReductions.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1

-- Reduction by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Original problem formalized by @nlhoahiep.
-- Kinetic duality as in L. Schimmer, arXiv:2203.06051, section 2.

/- Quantitative necessary conditions for a minimal failure.

Write u for the mass of all active orbitals in a cell, m for that of
a single orbital and d = 6π². Calibrate b by w b³ = d u, where w is
the volume. Use b² m as the weight of that orbital on the cell.

H1 is an explicit scalar analytic input. For context see also
https://github.com/bigdog69-lab/open-math-agents/tree/879a3bd4fc17a72caf42202b8d3951b7f4e2a8cd/research/chemistry/lieb-thirring
The formal argument only assumes H1 and proves all uses of it.

Applying H1 on disjoint cells gives a 21/20 price for any singleton.
Selecting one orbital per cell also works when that selection captures
at least 34/35 of the weighted mass. In the remaining case, minimality
supplies the price after deleting each orbital. H2, a finite inequality,
then forces lower bounds on the weighted averages of 1-m/u both
individually and in aggregate. H3 is restricted to those families.
The companion proof discharges H2. The many-body question remains open. -/

namespace OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H2_R1

open OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1
open OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-- A scalar Gagliardo–Nirenberg inequality with an explicit five percent
margin. The margin is for a single normalized orbital only. -/
def H1 : Prop :=
  ∀ f : E3 → ℂ, (MemLp f 2 ∧
    ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) →
    inner2 f f = 1 → Integrable (fun x => ‖f x‖^(10/3 : ℝ)) ∧
    (21/20)*(3/5)*(6*Real.pi^2)^(2/3 : ℝ) * (∫ x, ‖f x‖^(10/3 : ℝ)) ≤ dirichlet f

/-- A finite test for simultaneous concentration. Cells are indexed by J.
The singleton kinetic bounds have factor 21/20, and the bounds after
deleting one index have factor one. At a strict failure, the weighted
fraction shared with other indices exceeds 3/103 for every index and
1/21 in aggregate. A massless cell has weight zero. -/
def H2 : Prop :=
  ∀ (n : ℕ) (J : Finset ℝ) (w : ℝ → ℝ) (m : ℝ → Fin n → ℝ)
    (T : Fin n → ℝ) (d : ℝ) (S : Finset (Fin n)) (b : ℝ → ℝ),
    0 < d → (∀ k ∈ J, 0 ≤ w k) → (∀ k ∈ J, ∀ i, 0 ≤ m k i) →
    (∀ k ∈ J, 0 ≤ b k) → (∀ k ∈ J, w k*b k^3 = d*(∑ i ∈ S, m k i)) →
    (∀ i ∈ S, ∀ a : ℝ → ℝ, (∀ k ∈ J, 0 ≤ a k) →
      (∀ k ∈ J, w k*a k^3 = d*m k i) →
      21*(3*(∑ k ∈ J, w k*a k^5)) ≤ 20*(5*d*T i)) →
    (∀ i ∈ S, ∀ c : ℝ → ℝ, (∀ k ∈ J, 0 ≤ c k) →
      (∀ k ∈ J, w k*c k^3 = d*(∑ j ∈ S.erase i, m k j)) →
      3*(∑ k ∈ J, w k*c k^5) ≤ 5*d*∑ j ∈ S.erase i, T j) →
    5*d*(∑ i ∈ S, T i) < 3*(∑ k ∈ J, w k*b k^5) →
    (∀ i ∈ S, 3*(∑ k ∈ J, b k^2*m k i) <
      103*(∑ k ∈ J, b k^2*m k i*(1-m k i/(∑ j ∈ S, m k j)))) ∧
    (∑ i ∈ S, ∑ k ∈ J, b k^2*m k i) <
      21*(∑ i ∈ S, ∑ k ∈ J, b k^2*m k i*(1-m k i/(∑ j ∈ S, m k j)))

/-- The remaining kinetic estimate in the presence of substantial
overlap. Each nontrivial cut crosses a cell. No choice of an index on
each cell captures 34/35 of the weighted mass. In addition, averaging
the fraction of mass due to other indices with weights b² times local
mass gives more than 3/103 for each index and more than 1/21 overall.
The inequalities are stated without dividing by total weights. -/
def H3 : Prop :=
  ∀ (n : ℕ) (φ : Fin n → E3 → ℂ),
    (∀ j, MemLp (φ j) 2 ∧
      ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad (φ j) g) →
    (∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0) →
    ∀ (J : Finset ℝ) (E : ℝ → Set E3),
      (∀ k ∈ J, MeasurableSet (E k)) → (∀ k ∈ J, volume (E k) ≠ ∞) →
      (↑J : Set ℝ).PairwiseDisjoint E →
      ∀ (S : Finset (Fin n)) (b : ℝ → ℝ), 2 ≤ S.card →
      (∀ k ∈ J, 0 ≤ b k) →
      (∀ k ∈ J, volume.real (E k)*b k^3 =
        (6*Real.pi^2)*(∑ i ∈ S, ∫ x in E k, ‖φ i x‖^2)) →
      (∀ j ∈ S, dirichlet (φ j) < ∑ k ∈ J, b k^2*(∫ x in E k, ‖φ j x‖^2)) →
      (∀ U : Finset (Fin n), U ⊂ S → U.Nonempty → ∃ k ∈ J,
        0 < (∑ i ∈ U, ∫ x in E k, ‖φ i x‖^2) ∧
        0 < ∑ i ∈ S \ U, ∫ x in E k, ‖φ i x‖^2) →
      (∀ p : ℝ → Fin n, (∀ k ∈ J, p k ∈ S) →
        35*(6*Real.pi^2)*(∑ k ∈ J, b k^2*(∫ x in E k, ‖φ (p k) x‖^2)) <
          34*(∑ k ∈ J, volume.real (E k)*b k^5)) →
      (∀ i ∈ S, 3*(∑ k ∈ J, b k^2*(∫ x in E k, ‖φ i x‖^2)) <
        103*(∑ k ∈ J, b k^2*(∫ x in E k, ‖φ i x‖^2)*(1-(∫ x in E k, ‖φ i x‖^2)/(∑ j ∈ S, (∫ x in E k, ‖φ j x‖^2))))) →
      (∑ i ∈ S, ∑ k ∈ J, b k^2*(∫ x in E k, ‖φ i x‖^2)) <
        21*(∑ i ∈ S, ∑ k ∈ J, b k^2*(∫ x in E k, ‖φ i x‖^2)*(1-(∫ x in E k, ‖φ i x‖^2)/(∑ j ∈ S, (∫ x in E k, ‖φ j x‖^2)))) →
      3*(∑ k ∈ J, volume.real (E k)*b k^5) ≤
        5*(6*Real.pi^2)*∑ i ∈ S, dirichlet (φ i)

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Scalar Young inequality with the sharp pointwise constant. -/
lemma point_compare {d b t : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    5*d*b^2*t^2 - 2*b^5 ≤ 3*d*d^(2/3 : ℝ)*t^(10/3 : ℝ) := by
  let c := (d*t^2) ^ ((3 : ℕ)⁻¹ : ℝ)
  have hn : 0 ≤ d*t^2 := by positivity
  have he : 1*c^3 = d*t^2 := by
    rw [one_mul]
    exact Real.rpow_inv_natCast_pow hn (by decide)
  have hg := cell_gain (w := 1) zero_le_one hb (Real.rpow_nonneg hn _) he
  rw [mul_one, mul_one] at hg
  refine hg.trans_eq ?_
  rw [← Real.rpow_mul_natCast hn, Real.mul_rpow hd.le (sq_nonneg t),
    ← Real.rpow_natCast_mul ht,
    show (↑(3 : ℕ) : ℝ)⁻¹ * ↑(5 : ℕ) = 5/3 by norm_num,
    show (↑(2 : ℕ) : ℝ)*(5/3) = 10/3 by norm_num,
    show (5/3 : ℝ) = 1 + 2/3 by norm_num, Real.rpow_add hd, Real.rpow_one]
  ring

lemma local_compare {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) {f : X → ℝ}
    (hn : ∀ x, 0 ≤ f x)
    (hf : Integrable (fun x => f x^2) μ)
    (hf' : Integrable (fun x => (f x)^(10/3 : ℝ)) μ)
    {E : Set X} (he : μ E ≠ ∞) :
    5*d*b^2*(∫ x in E, f x^2 ∂μ) - 2*(μ.real E*b^5) ≤
      3*d*d^(2/3 : ℝ)*(∫ x in E, f x^(10/3 : ℝ) ∂μ) := by
  have hi : IntegrableOn (fun _ => 2*b^5) E μ := integrableOn_const he
  have h := integral_mono
    ((hf.integrableOn.const_mul (5*d*b^2)).sub hi)
    (hf'.integrableOn.const_mul (3*d*d^(2/3 : ℝ))) (fun x => point_compare hd hb (hn x))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hf.integrableOn.const_mul (5*d*b^2)) hi, integral_const_mul,
    setIntegral_const, smul_eq_mul, integral_const_mul] at h
  rwa [show 2*(μ.real E*b^5) = μ.real E*(2*b^5) by ring]
end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {ι κ : Type}

/-- Select one nonnegative integrand on each disjoint cell. -/
lemma assigned_sum (S : Finset ι) (J : Finset κ) (E : κ → Set X)
    (he : ∀ k ∈ J, MeasurableSet (E k)) (hj : (↑J : Set κ).PairwiseDisjoint E)
    (p : κ → ι) (hp : ∀ k ∈ J, p k ∈ S) (G : ι → X → ℝ)
    (hn : ∀ i x, 0 ≤ G i x) (hi : ∀ i, Integrable (G i) μ) :
    (∑ k ∈ J, ∫ x in E k, G (p k) x ∂μ) ≤ ∑ i ∈ S, ∫ x, G i x ∂μ := by
  calc
    _ ≤ ∑ k ∈ J, ∑ i ∈ S, ∫ x in E k, G i x ∂μ := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact Finset.single_le_sum (f := fun i => ∫ x in E k, G i x ∂μ)
        (fun i _ => integral_nonneg (hn i)) (hp k hk)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← integral_biUnion_finset J he hj (fun _ _ => (hi i).integrableOn)]
      exact setIntegral_le_integral (hi i) (.of_forall (hn i))

/-- Weighted overlap criterion. A single selected orbital in each cell
may account for as little as 34/35 of the total attraction in aggregate. -/
lemma share_bound {d : ℝ} (hd : 0 < d) (f : ι → X → ℝ) (T : ι → ℝ)
    (hn : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Integrable (fun x => (f i x)^2) μ)
    (hg : ∀ i, Integrable (fun x => (f i x)^(10/3 : ℝ)) μ)
    (hgn : ∀ i, (21/20)*(3/5)*d^(2/3 : ℝ)*(∫ x, (f i x)^(10/3 : ℝ) ∂μ) ≤ T i)
    (S : Finset ι) (J : Finset κ) (E : κ → Set X)
    (he : ∀ k ∈ J, MeasurableSet (E k)) (hj : (↑J : Set κ).PairwiseDisjoint E)
    (hz : ∀ k ∈ J, μ (E k) ≠ ∞)
    (b : κ → ℝ) (hb : ∀ k ∈ J, 0 ≤ b k)
    (p : κ → ι) (hp : ∀ k ∈ J, p k ∈ S)
    (hshare : 34*(∑ k ∈ J, μ.real (E k)*b k^5) ≤
      35*d*∑ k ∈ J, b k^2*(∫ x in E k, (f (p k) x)^2 ∂μ)) :
    3*(∑ k ∈ J, μ.real (E k)*b k^5) ≤ 5*d*∑ i ∈ S, T i := by
  have ha := assigned_sum S J E he hj p hp (fun i x => (f i x)^(10/3 : ℝ))
    (fun i x => Real.rpow_nonneg (hn i x) _) hg
  let c := 3*d*d^(2/3 : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hu :
      5*d*(∑ k ∈ J, b k^2*(∫ x in E k, (f (p k) x)^2 ∂μ)) -
        2*(∑ k ∈ J, μ.real (E k)*b k^5) ≤ c*(∑ i ∈ S, ∫ x, (f i x)^(10/3 : ℝ) ∂μ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hc)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_assoc]
    exact local_compare hd (hb k hk) (hn (p k)) (hf (p k)) (hg (p k)) (hz k hk)
  have ht : (21/20)*(c*(∑ i ∈ S, ∫ x, (f i x)^(10/3 : ℝ) ∂μ)) ≤ 5*d*∑ i ∈ S, T i := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hgn i) (by positivity : 0 ≤ 5*d))
    unfold c
    ring
  linarith only [hu, ht, hshare]
end

section
variable {ι κ : Type} [DecidableEq ι] {d : ℝ}
  (J : Finset κ) (w : κ → ℝ) (m : κ → ι → ℝ) (T : ι → ℝ)

/-- It suffices to prove a kinetic estimate at the calibrated slopes of
strictly bound, inseparable families. All other cases follow by deletion
and splitting. At a strict failure the induction hypothesis supplies
a calibrated inequality on every single deletion. -/
lemma enhanced_master (hd : 0 < d) (hw : ∀ k ∈ J, 0 ≤ w k)
    (hm : ∀ k ∈ J, ∀ i, 0 ≤ m k i)
    (hz : ∀ k ∈ J, w k = 0 → ∀ i, m k i = 0)
    (kinetic : ∀ (S : Finset ι) (b : κ → ℝ), S.Nonempty →
      (∀ k ∈ J, 0 ≤ b k) →
      (∀ k ∈ J, w k*b k^3 = d*(∑ i ∈ S, m k i)) →
      (∀ j ∈ S, T j < ∑ k ∈ J, b k^2*m k j) →
      (∀ U : Finset ι, U ⊂ S → U.Nonempty →
      ∃ k ∈ J, 0 < (∑ i ∈ U, m k i) ∧ 0 < ∑ i ∈ S \ U, m k i) →
      (∀ i ∈ S, ∀ c : κ → ℝ, (∀ k ∈ J, 0 ≤ c k) →
        (∀ k ∈ J, w k*c k^3 = d*(∑ j ∈ S.erase i, m k j)) →
        3*(∑ k ∈ J, w k*c k^5) ≤ 5*d*∑ j ∈ S.erase i, T j) →
      5*d*(∑ i ∈ S, T i) < 3*(∑ k ∈ J, w k*b k^5) →
      3*(∑ k ∈ J, w k*b k^5) ≤ 5*d*∑ i ∈ S, T i)
    (S : Finset ι) :
    ∀ r : κ → ℝ, (∀ k ∈ J, 0 ≤ r k) →
      ∑ k ∈ J, (5*d*r k^2*(∑ i ∈ S, m k i) - 2*w k*r k^5) ≤ 5*d*∑ i ∈ S, T i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r hr
    rcases S.eq_empty_or_nonempty with hS|hS
    · subst S
      rw [Finset.sum_empty, mul_zero]
      refine Finset.sum_nonpos fun k hk => ?_
      rw [Finset.sum_empty, mul_zero, sub_nonpos]
      have := hr k hk
      have := hw k hk
      positivity
    have ex : ∀ k ∈ J, ∃ b : ℝ, 0 ≤ b ∧ w k*b^3 = d*∑ i ∈ S, m k i :=
      fun k hk => cell_cubic hd (hw k hk) (Finset.sum_nonneg fun i _ => hm k hk i)
        (fun h => Finset.sum_eq_zero fun i _ => hz k hk h i)
    choose! b hb he using ex
    have heq : (∑ k ∈ J, (5*d*b k^2*(∑ i ∈ S, m k i) - 2*w k*b k^5)) = 3*∑ k ∈ J, w k*b k^5 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [cell_equality (he k hk), mul_assoc]
    have upper : (∑ k ∈ J, (5*d*r k^2*(∑ i ∈ S, m k i) - 2*w k*r k^5)) ≤ 3*∑ k ∈ J, w k*b k^5 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← mul_assoc]
      exact cell_gain (hw k hk) (hr k hk) (hb k hk) (he k hk)
    refine le_trans upper ?_
    by_contra! fail
    have h := fail
    rw [← heq] at h
    refine fail.not_ge (kinetic S b hS hb he (cell_bind J w m T hd S b hb ih h)
      (cell_cut J w m T S hm b hb ih h) ?_ fail)
    intro i hi c hc hec
    refine le_trans ?_ (ih _ (Finset.erase_ssubset hi) c hc)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [cell_equality (hec k hk), mul_assoc]
end

/-- The scalar margin survives discretization, since a calibrated
cell gives equality in the optimal price for its integrated mass. -/
lemma calibrated_scalar (hc : H1) (f : E3 → ℂ)
    (hf : OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions.H1 f)
    (hn : inner2 f f = 1) (J : Finset ℝ) (E : ℝ → Set E3)
    (he : ∀ k ∈ J, MeasurableSet (E k)) (hz : ∀ k ∈ J, volume (E k) ≠ ∞)
    (hj : (↑J : Set ℝ).PairwiseDisjoint E)
    (b : ℝ → ℝ) (hb : ∀ k ∈ J, 0 ≤ b k)
    (hcal : ∀ k ∈ J, volume.real (E k)*b k^3 = (6*Real.pi^2)*(∫ x in E k, ‖f x‖^2)) :
    21*(3*(∑ k ∈ J, volume.real (E k)*b k^5)) ≤ 20*(5*(6*Real.pi^2)*dirichlet f) := by
  have h := hc f hf hn
  let d := 6*Real.pi^2
  have hd : 0 < d := by unfold d; positivity
  have sum : (∑ k ∈ J, ∫ x in E k, ‖f x‖^(10/3 : ℝ)) ≤ ∫ x, ‖f x‖^(10/3 : ℝ) := by
    rw [← integral_biUnion_finset J he hj (fun _ _ => h.1.integrableOn)]
    exact setIntegral_le_integral h.1 (.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have u : 3*(∑ k ∈ J, volume.real (E k)*b k^5) ≤
      3*d*d^(2/3 : ℝ)*(∫ x, ‖f x‖^(10/3 : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 3*d*d^(2/3 : ℝ)))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    refine le_trans (le_of_eq ?_) (local_compare hd (hb k hk)
      (fun x => norm_nonneg (f x)) hf.1.norm.integrable_sq h.1 (hz k hk))
    rw [← mul_assoc, ← cell_equality (hcal k hk), mul_assoc 2]
  refine le_trans (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 21)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ 5*d)) (by norm_num : (0:ℝ) ≤ 20))
  unfold d
  ring

theorem main : H1 → H2 → H3 → OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1.H2 := by
  intro scalar test mixed n φ hφ ortho J E hmeas hfin hsep V a _ ha hcal _ _
  let d := 6*Real.pi^2
  let w := fun k => volume.real (E k)
  let m := fun k i => ∫ x in E k, ‖φ i x‖^2
  let T := fun i => dirichlet (φ i)
  have hd : 0 < d := by unfold d; positivity
  have hw : ∀ k ∈ J, 0 ≤ w k := fun _ _ => measureReal_nonneg
  have hn : ∀ k ∈ J, ∀ i, 0 ≤ m k i :=
    fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
  have hz : ∀ k ∈ J, w k = 0 → ∀ i, m k i = 0 :=
    fun k hk h i => setIntegral_measure_zero (fun x => ‖φ i x‖^2)
      ((measureReal_eq_zero_iff (hfin k hk)).mp h)
  refine le_trans ?_ (enhanced_master J w m T hd hw hn hz ?_ V a ha)
  · change 3*(∑ k ∈ J, w k*a k^5) ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [cell_equality (show w k*a k^3 = d*(∑ i ∈ V, m k i) from hcal k hk), mul_assoc]
  intro S b hS hb he bind cut del fail
  have single := fun i => calibrated_scalar scalar (φ i) (hφ i)
    (by simpa using ortho i i) J E hmeas hfin hsep
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.sum_singleton] at he ⊢
    have pos : 0 ≤ ∑ k ∈ J, w k*b k^5 :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (pow_nonneg (hb k hk) _)
    have hh : 21*(3*(∑ k ∈ J, w k*b k^5)) ≤ 20*(5*d*T i) := single i b hb he
    linarith only [pos, hh]
  have hcS : 2 ≤ S.card := by
    have : 0 < S.card := Finset.card_pos.mpr hS
    omega
  obtain ⟨per_index, overall⟩ := test n J w m T d S b hd hw hn hb he
    (fun i _ => single i) del fail
  refine mixed n φ hφ ortho J E hmeas hfin hsep S b hcS hb he bind cut ?_ per_index overall
  intro p hp
  apply lt_of_not_ge
  intro hshare
  have g := fun i => scalar (φ i) (hφ i) (by simpa using ortho i i)
  exact fail.not_ge (share_bound hd
    (fun i x => ‖φ i x‖) T (fun _ _ => norm_nonneg _)
    (fun i => (hφ i).1.norm.integrable_sq) (fun i => (g i).1) (fun i => (g i).2)
    S J E hmeas hsep hfin b hb p hp hshare)

end OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H2_R1
