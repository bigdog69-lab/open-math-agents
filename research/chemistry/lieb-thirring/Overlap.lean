import Reduction

-- Further consequences by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Scalar is an explicit assumption throughout the last three theorems.
-- The variational and numerical proof of Scalar is in the accompanying
-- research note and is not formalized in this file.

namespace OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1

open OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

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

/-- This analytic input is proved in the accompanying paper, using
the sharp scalar variational theorem and a validated ODE calculation.
It is an explicit hypothesis of the Lean results in this file. -/
def Scalar : Prop :=
  ∀ f : E3 → ℂ, OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions.H1 f →
    inner2 f f = 1 → Integrable (fun x => ‖f x‖^(10/3 : ℝ)) ∧
    (21/20)*(3/5)*(6*Real.pi^2)^(2/3 : ℝ) * (∫ x, ‖f x‖^(10/3 : ℝ)) ≤ dirichlet f

/-- The one-orbital obligation follows from the scalar input. -/
theorem single_of_scalar (hc : Scalar) : H1 := by
  intro f hf hgrad hnorm J E hmeas hfin hsep b hb hcal
  have h := hc f ⟨hf, hgrad⟩ hnorm
  have hd : 0 < 6*Real.pi^2 := by positivity
  have hf' : Integrable (fun x => ‖f x‖^2) := hf.norm.integrable_sq
  have hs : 34*(∑ k ∈ J, volume.real (E k)*b k^5) ≤
      35*(6*Real.pi^2)*∑ k ∈ J, b k^2*(∫ x in E k, ‖f x‖^2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have eq : 35*(6*Real.pi^2)*(b k^2*(∫ x in E k, ‖f x‖^2)) =
        35*(volume.real (E k)*b k^5) := by
      calc
        _ = 35*b k^2*((6*Real.pi^2)*(∫ x in E k, ‖f x‖^2)) := by ring
        _ = _ := by rw [← hcal k hk]; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg measureReal_nonneg (pow_nonneg (hb k hk) 5))
  have z := share_bound hd (fun (_ : Unit) x => ‖f x‖) (fun _ => dirichlet f)
    (fun _ _ => norm_nonneg _) (fun _ => hf') (fun _ => h.1) (fun _ => h.2)
    {()} J E hmeas hsep hfin b hb (fun _ => ()) (by simp) hs
  simpa only [Finset.sum_singleton] using z

/-- Remaining many-orbital condition after using the scalar margin.
No choice of an orbital per cell can capture 34/35 of the weighted mass. -/
def Mixed : Prop :=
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
      3*(∑ k ∈ J, volume.real (E k)*b k^5) ≤
        5*(6*Real.pi^2)*∑ i ∈ S, dirichlet (φ i)

/-- The complementary case of the overlap condition costs only Scalar. -/
theorem many_of_mixed (hc : Scalar) (hm : Mixed) : H2 := by
  intro n φ hφ ortho J E hmeas hfin hsep S b hS hb hcal hbind hcut
  apply Classical.byContradiction
  intro hfail
  apply hfail
  refine hm n φ hφ ortho J E hmeas hfin hsep S b hS hb hcal hbind hcut ?_
  intro p hp
  apply lt_of_not_ge
  intro ha
  have g := fun i => hc (φ i) (hφ i) (by simpa using ortho i i)
  exact hfail (share_bound (by positivity : 0 < 6*Real.pi^2)
    (fun i x => ‖φ i x‖) (fun i => dirichlet (φ i)) (fun _ _ => norm_nonneg _)
    (fun i => (hφ i).1.norm.integrable_sq) (fun i => (g i).1) (fun i => (g i).2)
    S J E hmeas hsep hfin b hb p hp ha)

theorem remaining (hc : Scalar) (hm : Mixed) :
    type_of% @OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions.main :=
  OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1.main (single_of_scalar hc) (many_of_mixed hc hm)

end OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1
