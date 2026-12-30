import OMAStatements.S_ionization_energy_exceeds_electron_affinity
import Mathlib

/-!
Condition E′ for atomic electron transfer.
Reduction and proofs by @bigdog69-lab with OpenAI Codex (GPT-6).
Question of Anapolitanos and Sigal, as formulated by Anapolitanos and Hofacker
in arXiv:2611.20206, p. 4. The kinetic coefficient there is one,
so the energies here are twice theirs by dilation.
Statement by @nlhoahiep. Related Lean work on the Coulomb form in
atomic-ionization-energies-convexity.R1.H1 was useful background.

Write I for the energy cost to remove an electron from the donor,
A for the energy saved by adding one to the acceptor. We prove

* A ≤ Z₂²/4 for all the acceptors in the question (affinity).
* I = Z₁²/2 for d = 1 (zero_atom, one_atom).
* I ≥ Z₁²/2 - Z₁√2/2 + 1/8 > 1/2 for d = 2 (two_cost).

In particular E′ holds whenever the first estimate is strictly below
the appropriate donor bound. These are unconditional statements about
the project's exact C¹ compactly supported antisymmetric trial class.

The two remaining questions are necessary as well as sufficient. H1 is
the hydrogen donor test at acceptor charges at least two. H2 only tests
donors with at least three electrons and cost below half a Hartree and
at most the proved acceptor ceiling. In particular no spectral or
regularity hypothesis remains to be checked to use the bounds above.
-/

namespace OMA.R_ionization_energy_exceeds_electron_affinity_R1

open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

/-- Hydrogen as donor. Charge-one acceptors are already covered. -/
def H1 : Prop :=
  ∀ Z a : ℕ, 2 ≤ Z → Z ≤ a →
    atomEnergy a Z - atomEnergy (a+1) Z < 1/2

/-- Weakly bound donors for which neither of the two upper estimates suffices. -/
def H2 : Prop :=
  ∀ Z₁ Z₂ d a : ℕ, 1 ≤ Z₁ → 1 ≤ Z₂ → 3 ≤ d → d ≤ Z₁ → Z₂ ≤ a →
    atomEnergy (d-1) Z₁ - atomEnergy d Z₁ < 1/2 →
    atomEnergy (d-1) Z₁ - atomEnergy d Z₁ ≤ (Z₂:ℝ)^2/4 →
    atomEnergy a Z₂ - atomEnergy (a+1) Z₂ <
      atomEnergy (d-1) Z₁ - atomEnergy d Z₁

-- I. Integration by parts and sharp square completion.
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma compact_grad {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : HasCompactSupport f) (v : E) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] F => A v) (by simp)

lemma cont_grad {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) (v : E) :
    Continuous (fun x => fderiv ℝ f x v) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma compact_sq {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F]
    {f : X → F} (hf : HasCompactSupport f) : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
  hf.comp_left (g := fun y : F => ‖y‖ ^ 2) (by simp)

lemma mass_cross {f : E → ℂ} (hf : ContDiff ℝ 1 f) (x v : E) (z : ℝ) :
    -(z * fderiv ℝ (fun y => ‖f y‖^2) x v) - z^2 * ‖f x‖^2 =
      ‖fderiv ℝ f x v‖^2 - ‖z • f x + fderiv ℝ f x v‖^2 := by
  have d := (hf.differentiable one_ne_zero x).hasFDerivAt.norm_sq.fderiv
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [d, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul]
  ring

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma mass_int {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (compact_sq hc)

lemma grad_int {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2) :=
  ((cont_grad hf v).norm.pow 2).integrable_of_hasCompactSupport (compact_sq (compact_grad hc v))

lemma mass_weight {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) : Integrable (fun x => w x * ‖f x‖ ^ 2) :=
  (hw.mul (hf.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    ((compact_sq hc).mul_left (f:=w))

variable [FiniteDimensional ℝ E]

/-- One direction of the square completion. There are no boundary terms. -/
lemma field_component {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : E) {q : E → ℝ} (hq : ContDiff ℝ 1 q) :
    (∫ x, (fderiv ℝ q x v - (q x)^2) * ‖f x‖^2) =
      (∫ x, ‖fderiv ℝ f x v‖^2) - ∫ x, ‖q x • f x + fderiv ℝ f x v‖^2 := by
  have a := mass_weight hf hc (cont_grad hq v)
  have b : Integrable (fun x => (q x)^2 * ‖f x‖^2) := mass_weight hf hc (hq.continuous.pow 2)
  have c : Integrable (fun x => q x * fderiv ℝ (fun y => ‖f y‖^2) x v) :=
    (hq.continuous.mul (cont_grad (hf.norm_sq ℂ) v)).integrable_of_hasCompactSupport
      ((compact_grad (compact_sq hc) v).mul_left (f:=q))
  have nc : Integrable (fun x => -(q x * fderiv ℝ (fun y => ‖f y‖^2) x v)) := c.neg
  have p := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=q) (g:=fun x => ‖f x‖^2) (v:=v) a c (mass_weight hf hc hq.continuous)
    (fun x _ => hq.differentiable one_ne_zero x) (fun x _ => (hf.norm_sq ℂ).differentiable one_ne_zero x)
  simp_rw [sub_mul]
  rw [integral_sub a b, show (∫ x, fderiv ℝ q x v * ‖f x‖^2) =
    -(∫ x, q x * fderiv ℝ (fun y => ‖f y‖^2) x v) by rw [p, neg_neg],
    ← integral_neg, ← integral_sub nc b]
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  have he (x : E) : ‖fderiv ℝ f x v‖^2 -
      (-(q x * fderiv ℝ (fun y => ‖f y‖^2) x v) - (q x)^2 * ‖f x‖^2) =
        ‖q x • f x + fderiv ℝ f x v‖^2 := by
    rw [mass_cross hf x v (q x)]
    ring
  rw [← integral_sub (grad_int hf hc v) (nc.sub' b)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (he x).symm)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Square completion for a radial field g(x) A(x) in three directions. -/
lemma radial_identity {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E)
    (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {g dg : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hd : ∀ x a, fderiv ℝ g x (v a) = dg x * A x a) :
    Integrable (fun x => (3*g x + ‖A x‖^2 * (dg x - (g x)^2)) * ‖f x‖^2) ∧
    (∫ x, (3*g x + ‖A x‖^2 * (dg x - (g x)^2)) * ‖f x‖^2) =
      (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) -
      (∑ a, ∫ x, ‖(g x * A x a) • f x + fderiv ℝ f x (v a)‖^2) := by
  let q := fun (a : Fin 3) (x : E) => g x * A x a
  have qd (a : Fin 3) : ContDiff ℝ 1 (q a) :=
    hg.mul ((EuclideanSpace.proj a).comp A).contDiff
  have qr (a : Fin 3) (x : E) :
      fderiv ℝ (q a) x (v a) - (q a x)^2 =
        g x + (A x a)^2 * (dg x - (g x)^2) := by
    let W : E →L[ℝ] ℝ := (EuclideanSpace.proj a).comp A
    have h := (hg.differentiable one_ne_zero x).hasFDerivAt.mul W.hasFDerivAt
    change (fderiv ℝ (g * (W : E → ℝ)) x (v a)) - (g x * A x a)^2 = _
    rw [h.fderiv, add_apply, smul_apply,
      smul_apply, hd]
    change g x * (A (v a) a) + (A x a) * (dg x * A x a) - _ = _
    rw [hv, PiLp.single_apply, if_pos rfl]
    ring
  let b := fun (a : Fin 3) (x : E) => fderiv ℝ (q a) x (v a) - (q a x)^2
  have h (x : E) :
      (3*g x + ‖A x‖^2 * (dg x - (g x)^2)) * ‖f x‖^2 =
      ∑ a, b a x * ‖f x‖^2 := by
    rw [← Finset.sum_mul]
    simp only [b, qr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq (A x),
      Real.norm_eq_abs, sq_abs]
    norm_num
  simp_rw [h]
  have hi (a : Fin 3) : Integrable (fun x => b a x * ‖f x‖^2) :=
    mass_weight hf hc ((cont_grad (qd a) (v a)).sub ((qd a).continuous.pow 2))
  refine ⟨integrable_finsetSum _ (fun a _ => hi a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hi a)]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun a _ => field_component hf hc (v a) (qd a))

lemma radial_field {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E)
    (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {g dg : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hd : ∀ x a, fderiv ℝ g x (v a) = dg x * A x a) :
    Integrable (fun x => (3*g x + ‖A x‖^2 * (dg x - (g x)^2)) * ‖f x‖^2) ∧
    (∫ x, (3*g x + ‖A x‖^2 * (dg x - (g x)^2)) * ‖f x‖^2) ≤
      ∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2 := by
  obtain ⟨hi, he⟩ := radial_identity hf hc A v hv hg hd
  refine ⟨hi, he.le.trans (sub_le_self _ ?_)⟩
  exact Finset.sum_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)

end

-- Regularized radial fields and an integrable majorant for the Coulomb form.
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


lemma pow2_pos {ε : ℝ} (hε : 0 < ε) (y : E3) : 0 < ‖y‖^2+ε := by positivity

lemma rp {ε : ℝ} (hε : 0 < ε) (y : E3) : 0 < √(‖y‖^2+ε) :=
  Real.sqrt_pos.2 (pow2_pos hε y)

lemma rad_smooth {ε : ℝ} (hε : 0 < ε) (A : E →L[ℝ] E3) :
    ContDiff ℝ 1 (fun x => √(‖A x‖^2 + ε)) :=
  ((A.contDiff.norm_sq ℝ).add contDiff_const).sqrt fun x => (pow2_pos hε (A x)).ne'

lemma rad_d {ε : ℝ} (hε : 0 < ε) (A : E →L[ℝ] E3) (x v : E) :
    fderiv ℝ (fun y => √(‖A y‖^2 + ε)) x v = inner ℝ (A x) (A v) / √(‖A x‖^2+ε) := by
  have d := ((A.hasFDerivAt.norm_sq).add_const ε).sqrt (pow2_pos hε (A x)).ne'
  rw [d.fderiv, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, two_smul]
  ring

lemma rad_d1 {ε : ℝ} (hε : 0 < ε) (A : E →L[ℝ] E3) (x v : E) (a : Fin 3)
    (hv : A v = EuclideanSpace.single a 1) :
    fderiv ℝ (fun y => √(‖A y‖^2 + ε)) x v = A x a / √(‖A x‖^2+ε) := by
  rw [rad_d hε A, hv, EuclideanSpace.inner_single_right]
  simp

lemma fd_mul {u v : E → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x w : E) :
    fderiv ℝ (fun y => u y * v y) x w =
      u x * fderiv ℝ v x w + v x * fderiv ℝ u x w := by
  have h := (hu.differentiable one_ne_zero x).hasFDerivAt.mul
    (hv.differentiable one_ne_zero x).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv

lemma fd_div {u v : E → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hp : ∀ x, 0 < v x) (x w : E) :
    fderiv ℝ (fun y => u y / v y) x w =
      (v x * fderiv ℝ u x w - u x * fderiv ℝ v x w) / (v x)^2 := by
  have h := fd_mul hv (hu.div hv (fun y => (hp y).ne')) x w
  change fderiv ℝ (fun y => v y * (u y / v y)) x w =
    v x * fderiv ℝ (fun y => u y / v y) x w + u x / v x * fderiv ℝ v x w at h
  rw [show (fun y => v y * (u y / v y)) = u from funext fun y => mul_div_cancel₀ (u y) (hp y).ne'] at h
  have h0 := hp x
  field_simp
  rw [h]
  field_simp
  ring

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


lemma simple_field_bound {r u t : ℝ} (hr : 0 < r) (hu : u ≤ r^2) (ht : 0 ≤ t) :
    2*t*(1/r) - t^2 ≤ 3*(t/r) + u * (-t/r^3 - (t/r)^2) := by
  calc
    _ = 3*(t/r) + r^2 * (-t/r^3 - (t/r)^2) := by field_simp; ring
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul_of_nonpos_right hu
      exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
        (sq_nonneg _))

lemma frac_d {r : E → ℝ} (hr : ContDiff ℝ 1 r) (hp : ∀ y, 0 < r y) (t : ℝ) (x v : E) :
    fderiv ℝ (fun y => t / r y) x v = -t / (r x)^2 * fderiv ℝ r x v := by
  rw [fd_div contDiff_const hr hp, fderiv_const_apply, zero_apply]
  ring

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma smooth_radial {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun x => (1 / √(‖A x‖^2 + ε)) * ‖f x‖^2) :=
  mass_weight hf hc (continuous_const.div (rad_smooth he A).continuous (fun x => (rp he (A x)).ne'))

variable [FiniteDimensional ℝ E]

lemma kato_reg {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    2*t*(∫ x, (1 / √(‖A x‖^2 + ε)) * ‖f x‖^2) - t^2 * (∫ x, ‖f x‖^2) ≤
      ∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2 := by
  let r := fun x => √(‖A x‖^2 + ε)
  have hr : ContDiff ℝ 1 r := rad_smooth he A
  have hp : ∀ x, 0 < r x := fun x => rp he _
  let g := fun x => t / r x
  have hg : ContDiff ℝ 1 g := contDiff_const.div hr fun x => (hp x).ne'
  have hd (x : E) (a : Fin 3) : fderiv ℝ g x (v a) = -t / (r x)^3 * A x a := by
    rw [frac_d hr hp, show fderiv ℝ r x (v a) = A x a / r x from rad_d1 he A x _ a (hv a)]
    have h := hp x
    field_simp
  obtain ⟨hi, hpv⟩ := radial_field hf hc A v hv (dg := fun x => -t / (r x)^3) hg hd
  have h1 := (smooth_radial hf hc A he).const_mul (2*t)
  have h2 := (mass_int hf hc).const_mul (t^2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2]
  refine (integral_mono (h1.sub h2) hi ?_).trans hpv
  intro x
  change 2*t*((1/r x)*‖f x‖^2) - t^2*‖f x‖^2 ≤ _
  rw [← mul_assoc, ← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : ‖A x‖^2 ≤ (r x)^2 := by
    dsimp [r]
    rw [Real.sq_sqrt (pow2_pos he _).le]
    exact le_add_of_nonneg_right he.le
  exact simple_field_bound (hp x) h ht

end

section
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


lemma kernel_null (A : E →L[ℝ] E3) (v : Fin 3 → E)
    (hv : ∀ a, A (v a) = EuclideanSpace.single a 1) :
    ∀ᵐ x : E, 0 < ‖A x‖ := by
  have ne : LinearMap.ker A.toLinearMap ≠ ⊤ := by
    intro h
    have H : v 0 ∈ LinearMap.ker A.toLinearMap := by rw [h]; exact Submodule.mem_top
    change A (v 0) = 0 at H
    have := congrArg (fun y : E3 => y 0) H
    simp [hv] at this
  simp only [norm_pos_iff, ae_iff, ne_eq, not_not]
  exact Measure.addHaar_submodule volume _ ne

lemma ep (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity

/-- Only the three-dimensional image of the projection matters, even on configuration space. -/
lemma coulomb_limit {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1) :
    Integrable (fun x => 1 / ‖A x‖ * ‖f x‖^2) ∧
    Tendsto (fun n : ℕ => ∫ x, 1 / √(‖A x‖^2 + 1 / ((n:ℝ)+1)) * ‖f x‖^2)
      atTop (nhds (∫ x, 1 / ‖A x‖ * ‖f x‖^2)) := by
  let U := fun (n : ℕ) (x : E) => 1 / √(‖A x‖^2 + 1 / ((n:ℝ)+1)) * ‖f x‖^2
  let G := fun x => 1 / ‖A x‖ * ‖f x‖^2
  have hi (n : ℕ) : Integrable (U n) := smooth_radial hf hc A (ep n)
  have hnn (n : ℕ) (x : E) : 0 ≤ U n x := by unfold U; positivity
  have hm (x : E) : Monotone (fun n => U n x) := by
    intro m n hmn
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply div_le_div_of_nonneg_left zero_le_one (rp (ep n) (A x))
    apply Real.sqrt_le_sqrt
    gcongr
  have ht : ∀ᵐ x, Tendsto (fun n => U n x) atTop (nhds (G x)) := by
    filter_upwards [kernel_null A v hv] with x hx
    have ht' : Tendsto (fun n : ℕ => √(‖A x‖^2 + 1 / ((n:ℝ)+1))) atTop (nhds ‖A x‖) := by
      have h := (tendsto_const_nhds (x:=‖A x‖^2)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, add_zero, Real.sqrt_sq hx.le] using
        (Real.continuous_sqrt.tendsto _).comp h
    exact (tendsto_const_nhds.div ht' hx.ne').mul tendsto_const_nhds
  have hg : Integrable G := by
    refine ⟨((measurable_const.div A.continuous.norm.measurable).mul
      (hf.continuous.norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => by change 0 ≤ G x; unfold G; positivity))]
    let B := (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) + ∫ x, ‖f x‖^2
    have l : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (U n x)) atTop
        (nhds (∫⁻ x, ENNReal.ofReal (G x))) := by
      apply lintegral_tendsto_of_tendsto_of_monotone
      · exact fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi n).aemeasurable
      · exact Eventually.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (hm x h)
      · exact ht.mono fun _ h => (ENNReal.continuous_ofReal.tendsto _).comp h
    refine lt_of_le_of_lt (le_of_tendsto l (Eventually.of_forall fun n => ?_))
      (ENNReal.ofReal_lt_top (r:=B))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hnn n))]
    apply ENNReal.ofReal_le_ofReal
    have hb := kato_reg hf hc A v hv (show (0:ℝ) ≤ 1 by norm_num) (ep n)
    have hu : 0 ≤ ∫ x, U n x := integral_nonneg (hnn n)
    dsimp only [B, U] at *
    linarith only [hb, hu]
  exact ⟨hg, integral_tendsto_of_tendsto_of_monotone hi hg (Eventually.of_forall hm) ht⟩

lemma atomic_bound {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {t : ℝ} (ht : 0 ≤ t) :
    2*t*(∫ x, (1 / ‖A x‖) * ‖f x‖^2) - t^2 * (∫ x, ‖f x‖^2) ≤
      ∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2 := by
  exact le_of_tendsto ((tendsto_const_nhds.mul (coulomb_limit hf hc A v hv).2).sub
    tendsto_const_nhds) (Eventually.of_forall fun n => kato_reg hf hc A v hv ht (ep n))

end

-- II. Screening two electrons at once. Distinct projections may share spectators.
section
/-- Cost of the two coupled radial fields. The identity is homogeneous in the radii. -/
lemma field_cost {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (1 - r * ((4*r+s)/(4*(r+s)^2)))^2 + (1 - s * ((4*s+r)/(4*(s+r)^2)))^2 ≤ 1 := by
  rw [add_comm s r]
  have ha : 0 < r+s := by positivity
  let u := r*s/(r+s)^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : u ≤ 1/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).2
    nlinarith [sq_nonneg (r-s)]
  calc
    _ = 1 - u/2 + 9*u^2/8 := by unfold u; field_simp; ring
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hv hu]

lemma field_term {r s u z : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : u ≤ r^2) (hz : 0 ≤ z) :
    z * (2/r - 3*((4*r+s)/(4*(r+s)^2)) - r*s/(2*(r+s)^3)) -
        z^2 * (1 - r*((4*r+s)/(4*(r+s)^2)))^2 ≤
      3*(z*(1/r - (4*r+s)/(4*(r+s)^2))) +
      u * (z*(-1/r^3 - (s-2*r)/(2*r*(r+s)^3)) - (z*(1/r - (4*r+s)/(4*(r+s)^2)))^2) := by
  have h : 0 < r+s := by positivity
  have hd : -1/r^3 - (s-2*r)/(2*r*(r+s)^3) ≤ 0 := by
    rw [sub_nonpos]
    field_simp
    nlinarith only [show r^3 ≤ (r+s)^3 by gcongr; linarith, show 0 ≤ r^2 * s by positivity]
  let g := z * (1/r - (4*r+s)/(4*(r+s)^2))
  let w := z * (-1/r^3 - (s-2*r)/(2*r*(r+s)^3)) - g^2
  have hw : w ≤ 0 := sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hz hd).trans (sq_nonneg _))
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonpos_right hu hw) (3*g))
  dsimp only [g, w]
  have eq : r^2*(z*(1/r - (4*r+s)/(4*(r+s)^2)))^2 =
      z^2*(1-r*((4*r+s)/(4*(r+s)^2)))^2 := by
    rw [← mul_pow, ← mul_pow, show r*(z*(1/r - (4*r+s)/(4*(r+s)^2))) =
      z*(1-r*((4*r+s)/(4*(r+s)^2))) by field_simp]
  rw [mul_sub (r^2), eq, ← add_sub_assoc]
  apply sub_le_sub _ le_rfl
  apply le_of_sub_nonneg
  calc
    (0:ℝ) ≤ z*r^2/(r+s)^3 := by positivity
    _ = _ := by field_simp; ring

lemma screen_sum {r s d z : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (ht : d ≤ r + s) (hz : 0 ≤ z) :
    2*z*(1/r+1/s) - 4*z*(1/d) - z^2 ≤
      (z * (2/r - 3*((4*r+s)/(4*(r+s)^2)) - r*s/(2*(r+s)^3)) -
        z^2 * (1 - r*((4*r+s)/(4*(r+s)^2)))^2) +
      (z * (2/s - 3*((4*s+r)/(4*(s+r)^2)) - s*r/(2*(s+r)^3)) -
        z^2 * (1 - s*((4*s+r)/(4*(s+r)^2)))^2) := by
  have e := mul_le_mul_of_nonneg_left (field_cost hr hs) (sq_nonneg z)
  have w : 3*((4*r+s)/(4*(r+s)^2)) + r*s/(2*(r+s)^3) +
      (3*((4*s+r)/(4*(s+r)^2)) + s*r/(2*(s+r)^3)) ≤ 4*(1/d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hd ht) (by norm_num : (0:ℝ) ≤ 4))
    rw [add_comm s r]
    field_simp
    nlinarith [sq_nonneg (r-s)]
  simp only [div_eq_mul_inv] at e w ⊢
  linarith only [mul_le_mul_of_nonneg_left w hz, e]

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


lemma fd_add {u v : E → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x w : E) :
    fderiv ℝ (fun y => u y + v y) x w = fderiv ℝ u x w + fderiv ℝ v x w := by
  have h := (hu.differentiable one_ne_zero x).hasFDerivAt.add
    (hv.differentiable one_ne_zero x).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv

lemma fd_sub {u v : E → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x w : E) :
    fderiv ℝ (fun y => u y - v y) x w = fderiv ℝ u x w - fderiv ℝ v x w := by
  have h := (hu.differentiable one_ne_zero x).hasFDerivAt.sub
    (hv.differentiable one_ne_zero x).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv

lemma fd_const {u : E → ℝ} (hu : ContDiff ℝ 1 u) (t : ℝ) (x w : E) :
    fderiv ℝ (fun y => t * u y) x w = t * fderiv ℝ u x w := by
  have h := (hu.differentiable one_ne_zero x).hasFDerivAt.const_mul t
  exact congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv

lemma fd_sq {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x w : E) :
    fderiv ℝ (fun y => (u y)^2) x w = 2*u x * fderiv ℝ u x w := by
  simp only [sq]
  rw [fd_mul hu hu]
  ring

lemma phi_d {r s : E → ℝ} (hr : ContDiff ℝ 1 r) (hs : ContDiff ℝ 1 s)
    (hp : ∀ x, 0 < r x) (hq : ∀ x, 0 < s x)
    (x v : E) (hsd : fderiv ℝ s x v = 0) :
    fderiv ℝ (fun y => (4*r y+s y)/(4*(r y+s y)^2)) x v =
      (s x-2*r x)/(2*(r x+s x)^3) * fderiv ℝ r x v := by
  have ha : ContDiff ℝ 1 (fun y => 4*r y) := contDiff_const.mul hr
  have hb : ContDiff ℝ 1 (fun y => (r y+s y)^2) := (hr.add hs).pow 2
  have h0 (y) : 0 < 4*(r y+s y)^2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (add_pos (hp y) (hq y)))
  rw [fd_div (ha.add hs) (contDiff_const.mul hb) h0, fd_add ha hs, fd_const hr,
    fd_const hb, fd_sq (hr.add hs), fd_add hr hs, hsd]
  have hv := add_pos (hp x) (hq x)
  field_simp
  ring

lemma screen_smooth {r s : E → ℝ} (hr : ContDiff ℝ 1 r) (hs : ContDiff ℝ 1 s)
    (hp : ∀ x, 0 < r x) (hq : ∀ x, 0 < s x) (z : ℝ) :
    ContDiff ℝ 1 (fun x => z*(1/r x - (4*r x+s x)/(4*(r x+s x)^2))) :=
  contDiff_const.mul ((contDiff_const.div hr (fun x => (hp x).ne')).sub
    (((contDiff_const.mul hr).add hs).div (contDiff_const.mul ((hr.add hs).pow 2))
      (fun x => (mul_pos (by norm_num : (0:ℝ) < 4) (sq_pos_of_pos (add_pos (hp x) (hq x)))).ne')))

lemma screen_diff {r s : E → ℝ} (hr : ContDiff ℝ 1 r) (hs : ContDiff ℝ 1 s)
    (hp : ∀ x, 0 < r x) (hq : ∀ x, 0 < s x) (z : ℝ) (x v : E)
    {a : ℝ} (hrd : fderiv ℝ r x v = a / r x) (hsd : fderiv ℝ s x v = 0) :
    fderiv ℝ (fun y => z*(1/r y - (4*r y+s y)/(4*(r y+s y)^2))) x v =
      z*(-1/(r x)^3 - (s x - 2*r x)/(2*r x*(r x+s x)^3)) * a := by
  have ha : ContDiff ℝ 1 (fun y => 1/r y) := contDiff_const.div hr (fun y => (hp y).ne')
  have hb : ContDiff ℝ 1 (fun y => (4*r y+s y)/(4*(r y+s y)^2)) :=
    ((contDiff_const.mul hr).add hs).div (contDiff_const.mul ((hr.add hs).pow 2))
      (fun y => (mul_pos (by norm_num : (0:ℝ) < 4) (sq_pos_of_pos (add_pos (hp y) (hq y)))).ne')
  rw [fd_const (ha.sub hb), fd_sub ha hb, phi_d hr hs hp hq x v hsd, frac_d hr hp, hrd]
  have h := hp x
  have h' := add_pos h (hq x)
  field_simp

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


lemma screen_one {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A B : E →L[ℝ] E3) (v : Fin 3 → E)
    (hv : ∀ a, A (v a) = EuclideanSpace.single a 1) (hw : ∀ a, B (v a) = 0)
    {z ε : ℝ} (hz : 0 ≤ z) (he : 0 < ε) :
    ∃ P : E → ℝ, Integrable P ∧ (∫ x, P x) ≤ (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) ∧
      ∀ x, let r := √(‖A x‖^2 + ε)
           let s := √(‖B x‖^2 + ε)
           (z * (2/r - 3*((4*r+s)/(4*(r+s)^2)) - r*s/(2*(r+s)^3)) -
             z^2 * (1 - r*((4*r+s)/(4*(r+s)^2)))^2) * ‖f x‖^2 ≤ P x := by
  let r := fun x => √(‖A x‖^2 + ε)
  let s := fun x => √(‖B x‖^2 + ε)
  have hr : ContDiff ℝ 1 r := rad_smooth he A
  have hs : ContDiff ℝ 1 s := rad_smooth he B
  have hp : ∀ x, 0 < r x := fun x => rp he _
  have hq : ∀ x, 0 < s x := fun x => rp he _
  let dg := fun x => z*(-1/(r x)^3 - (s x - 2*r x)/(2*r x*(r x+s x)^3))
  have hi := radial_field hf hc A v hv (dg:=dg) (screen_smooth hr hs hp hq z)
    (fun x a => screen_diff hr hs hp hq z x (v a) (rad_d1 he A x _ a (hv a))
      (by dsimp only [s]; rw [rad_d he B, hw]; simp))
  refine ⟨_, hi.1, hi.2, fun x => ?_⟩
  have h : ‖A x‖^2 ≤ (r x)^2 := by
    dsimp [r]
    rw [Real.sq_sqrt (pow2_pos he _).le]
    exact le_add_of_nonneg_right he.le
  exact mul_le_mul_of_nonneg_right (field_term (hp x) (hq x) h hz) (sq_nonneg _)

lemma soft_norm {ε : ℝ} (he : 0 < ε) (y : E3) : ‖y‖ ≤ √(‖y‖^2+ε) :=
  (Real.sqrt_sq (norm_nonneg y)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right he.le))

end

section
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


/-- Two independent triples of directions with arbitrary spectators. -/
lemma screen_pair {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A B : E →L[ℝ] E3) (v w : Fin 3 → E)
    (hv : ∀ a, A (v a) = EuclideanSpace.single a 1) (hw : ∀ a, B (w a) = EuclideanSpace.single a 1)
    (hu : ∀ a, A (w a) = 0) (ht : ∀ a, B (v a) = 0)
    {z : ℝ} (hz : 0 ≤ z) :
    2*z*((∫ x, 1 / ‖A x‖ * ‖f x‖^2) + (∫ x, 1 / ‖B x‖ * ‖f x‖^2)) -
      4*z*(∫ x, 1 / ‖A x - B x‖ * ‖f x‖^2) - z^2*(∫ x, ‖f x‖^2) ≤
    (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) + (∑ a, ∫ x, ‖fderiv ℝ f x (w a)‖^2) := by
  have hab (a) : (A-B) (v a) = EuclideanSpace.single a 1 := by
    rw [sub_apply, hv, ht, sub_zero]
  have hd : Integrable (fun x => 1 / ‖A x - B x‖ * ‖f x‖^2) :=
    (coulomb_limit hf hc (A-B) v hab).1
  have lim := (coulomb_limit hf hc A v hv).2.add (coulomb_limit hf hc B w hw).2
  apply le_of_tendsto (((tendsto_const_nhds.mul lim).sub tendsto_const_nhds).sub tendsto_const_nhds)
  refine Eventually.of_forall fun n => ?_
  let ε := 1/((n:ℝ)+1)
  have he : 0 < ε := ep n
  obtain ⟨P,hp,kp,lp⟩ := screen_one hf hc A B v hv ht hz he
  obtain ⟨Q,hq,kq,lq⟩ := screen_one hf hc B A w hw hu hz he
  have h1 := smooth_radial hf hc A he
  have h2 := smooth_radial hf hc B he
  have h3 := (h1.fun_add h2).const_mul (2*z)
  have h4 := hd.const_mul (4*z)
  have h5 := (mass_int hf hc).const_mul (z^2)
  apply le_trans _ (add_le_add kp kq)
  rw [← integral_add h1 h2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h3 h4, ← integral_sub (h3.sub' h4) h5, ← integral_add hp hq]
  apply integral_mono_ae ((h3.sub' h4).sub h5) (hp.add hq)
  filter_upwards [kernel_null (A-B) v hab] with x hx
  have hu' := (norm_sub_le (A x) (B x)).trans
    (add_le_add (soft_norm he (A x)) (soft_norm he (B x)))
  have a := mul_le_mul_of_nonneg_right (screen_sum (rp he (A x)) (rp he (B x)) hx hu' hz)
    (sq_nonneg ‖f x‖)
  refine le_trans ?_ (add_le_add (lp x) (lq x))
  rw [add_mul] at a
  refine le_trans ?_ a
  change 2*z*(1 / √(‖A x‖^2+ε) * ‖f x‖^2 + 1 / √(‖B x‖^2+ε) * ‖f x‖^2) -
      4*z*(1 / ‖A x - B x‖ * ‖f x‖^2) - z^2*‖f x‖^2 ≤ _
  rw [sub_apply]
  exact le_of_eq (by ring)

end

-- III. The spin sum, pair counting and the variational inequalities.
section
/-- Sum the two-electron inequality over all ordered pairs. -/
lemma pair_sum {N : ℕ} {z m : ℝ} (hz : 0 < z) (hn : z ≤ N-1)
    (e : Fin N → ℝ) (W : Fin N → Fin N → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hp : ∀ i j, i ≠ j → 0 ≤ e i + e j + 2*z*(W i j + W j i) + z^2/2*m) :
    -(N:ℝ)*z^2/4*m ≤ (∑ i, e i) + 2*∑ i, ∑ j, W i j := by
  let d := z^2/2*m
  have h (i : Fin N) : 2*e i+d ≤ ∑ j, (e i+e j + 2*z*(W i j + W j i)+d) := by
    have a (j : Fin N) :
        (if i = j then 2*e i+d else 0) ≤ e i + e j + 2*z*(W i j+W j i)+d := by
      split
      next h =>
        subst j
        linarith only [mul_nonneg hz.le (hw i i)]
      next h => exact hp i j h
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => a j)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at sum
  rw [Finset.sum_comm (f:=fun i j => W j i)] at sum
  have ha : 0 ≤ ∑ i, ∑ j, W i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw i j
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)-1 from hz.trans_le hn)
  dsimp only [d] at sum
  linarith only [sum, mul_le_mul_of_nonneg_right hn ha]

lemma omit_one {n : ℕ} (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∑ j, f (i.succAbove j) = (∑ j, f j) - f i := by
  rw [Fin.sum_univ_succAbove f i]
  ring

lemma omit_pair {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℝ) (hw : ∀ i, w i i = 0)
    (i : Fin (n+1)) :
    ∑ j, ∑ k, w (i.succAbove j) (i.succAbove k) =
      (∑ j, ∑ k, w j k) - (∑ j, w i j) - ∑ j, w j i := by
  simp_rw [omit_one (w _) i]
  rw [Finset.sum_sub_distrib, omit_one (fun j => ∑ k, w j k) i,
    omit_one (fun j => w j i) i, hw, sub_zero]

end

section
variable {N : ℕ} {f : (Fin N → E3) → ℂ}

lemma radial_i (i : Fin N) (a : Fin 3) :
    (ContinuousLinearMap.proj i : (Fin N → E3) →L[ℝ] E3)
      (Pi.single i (EuclideanSpace.single a (1:ℝ))) = EuclideanSpace.single a 1 :=
  Pi.single_eq_same i _

lemma radial_j {i j : Fin N} (h : i ≠ j) (a : Fin 3) :
    (ContinuousLinearMap.proj i : (Fin N → E3) →L[ℝ] E3)
      (Pi.single j (EuclideanSpace.single a (1:ℝ))) = 0 :=
  Pi.single_eq_of_ne h _

lemma uint (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) :
    Integrable (fun x => 1 / ‖x i‖ * ‖f x‖^2) :=
  (coulomb_limit hf hc (ContinuousLinearMap.proj i) _ (radial_i i)).1

lemma wint (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i j : Fin N) :
    Integrable (fun x => if i < j then 1 / dist (x i) (x j) * ‖f x‖^2 else 0) := by
  by_cases h : i < j
  · simp only [if_pos h, dist_eq_norm]
    let A : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj i
    let B : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj j
    let v : Fin 3 → (Fin N → E3) := fun a => Pi.single i (EuclideanSpace.single a 1)
    have d (a) : (A-B) (v a) = EuclideanSpace.single a 1 := by
      dsimp only [A, B, v]
      rw [sub_apply, radial_i, radial_j h.ne', sub_zero]
    have r := (coulomb_limit hf hc (A-B) v d).1
    simp only [A, B, sub_apply, ContinuousLinearMap.proj_apply] at r
    exact r
  · simp only [if_neg h]
    exact integrable_zero _ _ _

lemma kint (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) :
    Integrable (fun x => ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) :=
  integrable_finsetSum _ (fun _ _ => grad_int hf hc _)

lemma kint_all (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun x => (1/2:ℝ)*∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) :=
  (integrable_finsetSum _ (fun i _ => kint hf hc i)).const_mul _

lemma expand_atom (z : ℝ) (x : Fin N → E3) :
    coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2 =
      -(z*(∑ i, 1 / ‖x i‖ * ‖f x‖^2)) + ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) * ‖f x‖^2 else 0 := by
  unfold coulomb
  simp only [Fin.sum_univ_one, dist_zero_right, add_mul, Finset.sum_mul, ite_mul,
    zero_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma atom_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z : ℝ) :
    Integrable (fun x => coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2) := by
  simp_rw [expand_atom]
  exact ((integrable_finsetSum _ (fun i _ => uint hf hc i)).const_mul z).neg.add
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => wint hf hc i j)))

lemma atom_eval (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z : ℝ) :
    (∫ x, coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2) =
    -(z*∑ i, ∫ x, 1 / ‖x i‖ * ‖f x‖^2) + ∑ i, ∑ j, ∫ x, if i < j then 1 / dist (x i) (x j) * ‖f x‖^2 else 0 := by
  simp_rw [expand_atom]
  have hu := integrable_finsetSum Finset.univ (fun i _ => uint hf hc i)
  have hw (i) := integrable_finsetSum Finset.univ (fun j _ => wint hf hc i j)
  have hu' : Integrable (fun x => -(z*∑ i, 1 / ‖x i‖ * ‖f x‖^2)) := (hu.const_mul z).neg
  rw [integral_add hu' (integrable_finsetSum _ (fun i _ => hw i)), integral_neg,
    integral_const_mul, integral_finsetSum _ (fun i _ => uint hf hc i),
    integral_finsetSum _ (fun i _ => hw i)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => wint hf hc i j))

lemma kinetic_eval (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, (1/2:ℝ)*∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) =
      (1/2:ℝ)*∑ i, ∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2 := by
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => kint hf hc i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun a _ => grad_int hf hc _)

end

section
variable {N : ℕ} {f : (Fin N → E3) → ℂ}

lemma wpos (f : (Fin N → E3) → ℂ) (i j : Fin N) :
    0 ≤ ∫ x : (Fin N → E3), if i < j then 1 / dist (x i) (x j) * ‖f x‖^2 else 0 := by
  apply integral_nonneg
  intro x
  split <;> positivity

lemma sum_rep (f : (Fin N → E3) → ℂ) {i j : Fin N} (h : i ≠ j) :
    (∫ x : (Fin N → E3), if i < j then 1 / dist (x i) (x j) * ‖f x‖^2 else 0) +
    (∫ x : (Fin N → E3), if j < i then 1 / dist (x j) (x i) * ‖f x‖^2 else 0) =
    ∫ x : (Fin N → E3), 1 / ‖x i - x j‖ * ‖f x‖^2 := by
  rcases lt_or_gt_of_ne h with h1|h1
  · simp only [if_pos h1, if_neg h1.not_gt, integral_zero, add_zero, dist_eq_norm]
  · simp only [if_neg h1.not_gt, if_pos h1, integral_zero, zero_add]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [dist_comm, dist_eq_norm])

lemma scalar_screen (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {z : ℝ} (hz : 0 < z) (hn : z ≤ N-1) :
    -(N:ℝ)*z^2/4*(∫ x, ‖f x‖^2) ≤
      (∫ x, (1/2:ℝ)*∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
      (∫ x, coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2) + (∫ x, coulomb (fun _ : Fin 1 => (0:ℝ)) (fun _ => 0) x * ‖f x‖^2) := by
  let K (i : Fin N) := ∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2
  let U (i : Fin N) := ∫ x : (Fin N → E3), 1 / ‖x i‖ * ‖f x‖^2
  let W (i j : Fin N) := ∫ x : (Fin N → E3), if i < j then 1 / dist (x i) (x j) * ‖f x‖^2 else 0
  have hp (i j : Fin N) (h : i ≠ j) :
      0 ≤ (1/2*K i - z*U i) + (1/2*K j - z*U j) + 2*z*(W i j + W j i) + z^2/2*(∫ x, ‖f x‖^2) := by
    have ht : 2*z*(U i + U j) - 4*z*(W i j + W j i) - z^2*(∫ x, ‖f x‖^2) ≤ K i + K j := by
      dsimp only [W]
      rw [sum_rep f h]
      exact screen_pair hf hc (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj j) _ _
        (radial_i i) (radial_i j) (radial_j h) (radial_j h.symm) hz.le
    linarith only [ht]
  have h := pair_sum hz hn (fun i => 1/2*K i - z*U i) W (wpos f) hp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [kinetic_eval hf hc, atom_eval hf hc, atom_eval hf hc]
  change _ ≤ (1/2)*(∑ i, K i) + (-(z*(∑ i, U i)) + ∑ i, ∑ j, W i j) +
    (-(0*(∑ i, U i)) + ∑ i, ∑ j, W i j)
  linarith only [h]

lemma scalar_lower (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {z : ℝ} (hz : 0 ≤ z) :
    -(N:ℝ)*z^2/2*(∫ x, ‖f x‖^2) ≤
      (∫ x, (1/2:ℝ)*∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
      (∫ x, coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2) := by
  let K (i : Fin N) := ∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2
  let U (i : Fin N) := ∫ x : (Fin N → E3), 1 / ‖x i‖ * ‖f x‖^2
  let W (i j : Fin N) := ∫ x : (Fin N → E3), if i < j then 1 / dist (x i) (x j) * ‖f x‖^2 else 0
  have h (i : Fin N) : 2*z*U i - z^2*(∫ x, ‖f x‖^2) ≤ K i :=
    atomic_bound hf hc (ContinuousLinearMap.proj i) _ (radial_i i) hz
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ha
  have hw : 0 ≤ ∑ i, ∑ j, W i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => wpos f i j
  rw [kinetic_eval hf hc, atom_eval hf hc]
  change _ ≤ (1/2)*(∑ i, K i) + (-(z*(∑ i, U i)) + ∑ i, ∑ j, W i j)
  linarith only [ha, hw]

end

section
variable {N Z : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}

lemma spin_lower (h : Admissible ψ) (Z : ℕ) :
    -(N:ℝ)*(Z:ℝ)^2/2 * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ := by
  unfold normSq kinetic potential
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ =>
    scalar_lower (h.1 s).1 (h.1 s).2 (Nat.cast_nonneg Z)

lemma screened_trial (hz : 0 < Z) (hn : Z < N) (h : Admissible ψ) :
    -(N:ℝ)*(Z:ℝ)^2/4 * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ + potential (fun _ : Fin 1 => 0) (fun _ => 0) ψ := by
  have ha : (Z:ℝ) ≤ (N:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast Nat.succ_le_of_lt hn
  unfold normSq kinetic potential
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ =>
    scalar_screen (h.1 s).1 (h.1 s).2 (Nat.cast_pos.mpr hz) ha

lemma norm_nonneg_all (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) :
    0 ≤ normSq ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

lemma trial_bound {b : ℝ}
    (h : ∀ φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible φ → normSq φ ≠ 0 →
      b * normSq φ ≤ kinetic φ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) φ) :
    ∀ e ∈ {e : ℝ | ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
      e = (kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ) / normSq ψ}, b ≤ e := by
  rintro _ ⟨φ,hφ,hp,rfl⟩
  exact (le_div_iff₀ ((norm_nonneg_all φ).lt_of_ne hp.symm)).2 (h φ hφ hp)

lemma trial_upper (h : Admissible ψ) (hp : normSq ψ ≠ 0) (Z : ℕ) :
    atomEnergy N Z * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ := by
  rw [← le_div_iff₀ ((norm_nonneg_all ψ).lt_of_ne hp.symm)]
  unfold atomEnergy groundEnergy
  refine csInf_le ?_ ⟨ψ,h,hp,rfl⟩
  exact ⟨-(N:ℝ)*(Z:ℝ)^2/2, trial_bound (fun _ h _ => spin_lower h Z)⟩

lemma trial_upper_all (h : Admissible ψ) (Z : ℕ) :
    atomEnergy N Z * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ := by
  by_cases hp : normSq ψ = 0
  · have hb := spin_lower h Z
    rwa [hp, mul_zero] at hb ⊢
  exact trial_upper h hp Z

end

-- IV. Removal. Slice in any label, including its spin, and use all remaining directions.
section
variable {n : ℕ}

lemma insert_perm {X : Type} (i : Fin (n+1)) (a : X) (y : Fin n → X)
    (σ : Equiv.Perm (Fin n)) :
    (i.insertNth (α:=fun _ => X) a y) ∘ (σ.extendDomain (finSuccAboveEquiv i)) =
    i.insertNth (α:=fun _ => X) a (y ∘ σ) := by
  funext j
  rw [Function.comp_apply]
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l,rfl⟩
  · rw [Equiv.Perm.extendDomain_apply_not_subtype σ (finSuccAboveEquiv j) (show ¬ j ≠ j from not_not.mpr rfl),
      Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · have he : (σ.extendDomain (finSuccAboveEquiv i)) (i.succAbove l) = i.succAbove (σ l) :=
      Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv i) l
    rw [he, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rfl

lemma slice_diff (i : Fin (n+1)) (a : E3) :
    ContDiff ℝ 1 (i.insertNth (α:=fun _ => E3) a) := by
  rw [contDiff_pi]
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l,rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact contDiff_const
  · simp only [Fin.insertNth_apply_succAbove]
    exact contDiff_apply ℝ E3 l

lemma slice_support (i : Fin (n+1)) (a : E3) {f : (Fin (n+1) → E3) → ℂ}
    (hc : HasCompactSupport f) :
    HasCompactSupport (f ∘ (i.insertNth (α:=fun _ => E3) a)) := by
  let out := fun x : Fin (n+1) → E3 => x ∘ i.succAbove
  have c : Continuous out := continuous_pi fun j => continuous_apply (i.succAbove j)
  apply HasCompactSupport.of_support_subset_isCompact ((show IsCompact (tsupport f) from hc).image c)
  intro x hx
  exact ⟨i.insertNth (α:=fun _ => E3) a x, subset_tsupport f hx, Fin.insertNth_comp_succAbove i a x⟩

lemma slice_admissible {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ} (h : Admissible ψ)
    (i : Fin (n+1)) (b : Fin 2) (a : E3) :
    Admissible (fun s => ψ (i.insertNth (α:=fun _ => Fin 2) b s) ∘
      (i.insertNth (α:=fun _ => E3) a)) := by
  constructor
  · intro s
    exact ⟨(h.1 _).1.comp (slice_diff i a), slice_support i a (h.1 _).2⟩
  intro σ s x
  have he := h.2 (σ.extendDomain (finSuccAboveEquiv i))
    (i.insertNth (α:=fun _ => Fin 2) b s) (i.insertNth (α:=fun _ => E3) a x)
  rw [insert_perm, insert_perm, Equiv.Perm.sign_extendDomain] at he
  exact he

lemma insert_vector (i : Fin (n+1)) (a : E3) (x : Fin n → E3) (j : Fin n) (u : E3) :
    fderiv ℝ (i.insertNth (α:=fun _ => E3) a) x (Pi.single j u) =
      Pi.single (i.succAbove j) u := by
  let F := i.insertNth (α:=fun _ => E3) a
  funext l
  have h := congrArg (fun M : (Fin n → E3) →L[ℝ] E3 => M (Pi.single j u))
    (fderiv_apply ((slice_diff i a).differentiable one_ne_zero x) l)
  change fderiv ℝ (fun y => F y l) x (Pi.single j u) =
    fderiv ℝ F x (Pi.single j u) l at h
  change fderiv ℝ F x (Pi.single j u) l = _
  rw [← h]
  unfold F
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨k,rfl⟩
  · simp only [Fin.insertNth_apply_same, fderiv_const_apply, zero_apply,
      Pi.single_eq_of_ne (l.ne_succAbove j)]
  · simp only [Fin.insertNth_apply_succAbove]
    rw [show (fun x : Fin n → E3 => x k) = (ContinuousLinearMap.proj k :
      (Fin n → E3) →L[ℝ] E3) from rfl, ContinuousLinearMap.fderiv]
    change (Pi.single j u : Fin n → E3) k = (Pi.single (i.succAbove j) u : Fin (n+1) → E3) (i.succAbove k)
    simp only [Pi.single_apply, Fin.succAbove_right_inj]

lemma slice_grad {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f)
    (i : Fin (n+1)) (a : E3) (x : Fin n → E3) (j : Fin n) (u : E3) :
    fderiv ℝ (f ∘ (i.insertNth (α:=fun _ => E3) a)) x (Pi.single j u) =
    fderiv ℝ f (i.insertNth (α:=fun _ => E3) a x) (Pi.single (i.succAbove j) u) := by
  rw [fderiv_comp x (hf.differentiable one_ne_zero _) ((slice_diff i a).differentiable one_ne_zero x),
    ContinuousLinearMap.comp_apply, insert_vector]

end

section
variable {n : ℕ}

lemma fubini_one (i : Fin (n+1)) {F : (Fin (n+1) → E3) → ℝ}
    (hi : Integrable F)
    (h : ∀ a : E3, 0 ≤ ∫ x, F (i.insertNth (α:=fun _ => E3) a x)) :
    0 ≤ ∫ x, F x := by
  let J := MeasurableEquiv.piFinSuccAbove (fun _ => E3) i
  have mp := (volume_preserving_piFinSuccAbove (fun _ => E3) i).symm J
  have ht : Integrable (F ∘ J.symm) (volume.prod volume) :=
    (mp.integrable_comp_emb J.symm.measurableEmbedding).2 hi
  rw [← mp.integral_comp' F]
  change 0 ≤ ∫ y, (F ∘ J.symm) y ∂volume.prod volume
  rw [integral_prod _ ht]
  apply integral_nonneg
  exact h

lemma fubini_spin (i : Fin (n+1)) {F : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℝ}
    (hi : ∀ s, Integrable (F s))
    (h : ∀ (b : Fin 2) (a : E3),
      let s := fun t => (i.insertNth (α:=fun _ => Fin 2) b t)
      let y := i.insertNth (α:=fun _ => E3) a
      (∀ t, Integrable (fun x => F (s t) (y x))) ∧ 0 ≤ ∑ t, ∫ x, F (s t) (y x)) :
    0 ≤ ∑ s, ∫ x, F s x := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin 2) i), Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro b _
  let s := fun t => (i.insertNth (α:=fun _ => Fin 2) b t)
  have ht (t) := hi (s t)
  change 0 ≤ ∑ t, ∫ x, F (s t) x
  rw [← integral_finsetSum _ (fun t _ => ht t)]
  apply fubini_one i (integrable_finsetSum _ (fun t _ => ht t))
  intro a
  have ha := h b a
  dsimp only at ha
  rw [integral_finsetSum _ (fun t _ => ha.1 t)]
  exact ha.2

end

section
variable {n : ℕ}

lemma omit_all (u : Fin (n+1) → ℝ) :
    ∑ i : Fin (n+1), ∑ j, u (i.succAbove j) = (n:ℝ)*∑ i, u i := by
  simp_rw [omit_one u]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

lemma omit_pairs (w : Fin (n+1) → Fin (n+1) → ℝ) (hw : ∀ i, w i i = 0) :
    ∑ i : Fin (n+1), ∑ j, ∑ k, w (i.succAbove j) (i.succAbove k) =
      ((n:ℝ)-1) * ∑ j, ∑ k, w j k := by
  simp_rw [omit_pair w hw]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Finset.sum_comm (f:=fun i j => w j i)]
  ring

lemma sum_coulomb (z : ℝ) (x : Fin (n+1) → E3) :
    (∑ i : Fin (n+1), coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove)) =
      (n:ℝ)*coulomb (fun _ : Fin 1 => z) (fun _ => 0) x -
        coulomb (fun _ : Fin 1 => 0) (fun _ => 0) x := by
  let w (i j : Fin (n+1)) := if i < j then 1 / dist (x i) (x j) else 0
  have hw (i) : w i i = 0 := if_neg (lt_irrefl i)
  have align (i : Fin (n+1)) (j k : Fin n) :
      (if j < k then 1 / dist (x (i.succAbove j)) (x (i.succAbove k)) else 0) =
        w (i.succAbove j) (i.succAbove k) := by
    simp only [w, Fin.succAbove_lt_succAbove_iff]
  simp only [coulomb, Fin.sum_univ_one, Function.comp_apply, zero_div, neg_zero, Finset.sum_const_zero,
    zero_add, align, Finset.sum_add_distrib]
  rw [omit_all (fun i => -(z / dist (x i) 0)), omit_pairs w hw]
  unfold w
  ring

variable {f : (Fin (n+1) → E3) → ℂ}

lemma omit_vint (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z : ℝ) (i : Fin (n+1)) :
    Integrable (fun x => coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove) * ‖f x‖^2) := by
  simp only [coulomb, Fin.sum_univ_one, Function.comp_apply, dist_zero_right, add_mul,
    Finset.sum_mul, ite_mul, zero_mul]
  apply Integrable.fun_add
  · apply integrable_finsetSum
    intro j _
    have h : ∀ x : Fin (n+1) → E3,
        -(z / ‖x (i.succAbove j)‖)*‖f x‖^2 = -z*(1 / ‖x (i.succAbove j)‖*‖f x‖^2) :=
      fun _ => by ring
    simp_rw [h]
    exact (uint hf hc (i.succAbove j)).const_mul _
  · apply integrable_finsetSum
    intro j _
    apply integrable_finsetSum
    intro k _
    simpa only [Fin.succAbove_lt_succAbove_iff] using wint hf hc (i.succAbove j) (i.succAbove k)

lemma omit_integrable (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z E : ℝ) (i : Fin (n+1)) :
    Integrable (fun x => (1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove) * ‖f x‖^2 - E * ‖f x‖^2) :=
  (((integrable_finsetSum Finset.univ fun j _ =>
    kint hf hc (i.succAbove j)).const_mul (1/2)).add (omit_vint hf hc z i)).sub
      ((mass_int hf hc).const_mul E)

lemma omit_total (f : (Fin (n+1) → E3) → ℂ) (z E : ℝ) (x : Fin (n+1) → E3) :
    (∑ i : Fin (n+1), ((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove) * ‖f x‖^2 - E * ‖f x‖^2)) =
    (n:ℝ) * ((1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
      coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2) -
      coulomb (fun _ : Fin 1 => 0) (fun _ => 0) x * ‖f x‖^2 - ((n:ℝ)+1)*E * ‖f x‖^2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    omit_all (fun i => ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2),
    sum_coulomb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

end

section
variable {n N : ℕ}

lemma residual {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z E : ℝ) :
    Integrable (fun x => (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2 - E*‖f x‖^2) ∧
    (∫ x, (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2 - E*‖f x‖^2) =
      (∫ x, (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) + (∫ x, coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2) - E*(∫ x, ‖f x‖^2) := by
  have h1 := kint_all hf hc
  have h2 := atom_int hf hc z
  have h3 := (mass_int hf hc).const_mul E
  refine ⟨(h1.add h2).sub h3, ?_⟩
  rw [integral_sub (h1.fun_add h2) h3, integral_add h1 h2, integral_const_mul, integral_const_mul]

lemma slice_residual {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f)
    (i : Fin (n+1)) (a : E3) (z E : ℝ) :
    (fun y => let x := i.insertNth (α:=fun _ => E3) a y
              (1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) +
                coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove) * ‖f x‖^2 - E * ‖f x‖^2) =
    (fun x => let f := f ∘ (i.insertNth (α:=fun _ => E3) a)
              (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
                coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2 - E*‖f x‖^2) := by
  funext x
  dsimp only
  simp only [slice_grad hf, Function.comp_apply, Fin.insertNth_comp_succAbove]

end

section
variable {n N : ℕ}

lemma variational_residual {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ} (h : Admissible ψ) (Z : ℕ) :
    (∀ s, Integrable (fun x => (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x * ‖ψ s x‖^2 - atomEnergy N Z * ‖ψ s x‖^2)) ∧
    0 ≤ ∑ s, ∫ x, (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x * ‖ψ s x‖^2 - atomEnergy N Z * ‖ψ s x‖^2 := by
  have hr (s) := residual (h.1 s).1 (h.1 s).2 (Z:ℝ) (atomEnergy N Z)
  refine ⟨fun s => (hr s).1, ?_⟩
  have ev := Finset.sum_congr (s₁:=Finset.univ) rfl fun s _ => (hr s).2
  rw [ev, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact sub_nonneg.mpr (trial_upper_all h Z)

lemma omit_positive {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ} (h : Admissible ψ) (Z : ℕ) (i : Fin (n+1)) :
    0 ≤ ∑ s, ∫ x, (1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove) * ‖ψ s x‖^2 - atomEnergy n Z * ‖ψ s x‖^2 := by
  refine fubini_spin i (fun s => omit_integrable (h.1 s).1 (h.1 s).2 (Z:ℝ)
    (atomEnergy n Z) i) ?_
  intro b a
  dsimp only
  have hr := variational_residual (slice_admissible h i b a) Z
  have eq (t) := slice_residual (h.1 (i.insertNth (α:=fun _ => Fin 2) b t)).1 i a
    (Z:ℝ) (atomEnergy n Z)
  dsimp only at eq
  simp_rw [eq]
  exact hr

end

section
variable {n : ℕ}

lemma one_removal {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z E : ℝ) :
    (∑ i : Fin (n+1), ∫ x, (1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) +
        coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove) * ‖f x‖^2 - E * ‖f x‖^2) =
      (n:ℝ)*((∫ x, (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) + (∫ x, coulomb (fun _ : Fin 1 => z) (fun _ => 0) x * ‖f x‖^2)) -
      (∫ x, coulomb (fun _ : Fin 1 => 0) (fun _ => 0) x * ‖f x‖^2) - ((n:ℝ)+1)*E*(∫ x, ‖f x‖^2) := by
  rw [← integral_finsetSum _ (fun i _ => omit_integrable hf hc z E i)]
  simp_rw [omit_total]
  have h := ((kint_all hf hc).fun_add (atom_int hf hc z)).const_mul (n:ℝ)
  rw [integral_sub (h.sub' (atom_int hf hc 0)) ((mass_int hf hc).const_mul (((n:ℝ)+1)*E)),
    integral_sub h (atom_int hf hc 0), integral_const_mul,
    integral_add (kint_all hf hc) (atom_int hf hc z), integral_const_mul (((n:ℝ)+1)*E)]

lemma removed_trial {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ} (h : Admissible ψ) (Z : ℕ) :
    ((n:ℝ)+1)*atomEnergy n Z * normSq ψ ≤
      (n:ℝ)*(kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ) - potential (fun _ : Fin 1 => 0) (fun _ => 0) ψ := by
  have hp := Finset.sum_nonneg (s:=Finset.univ) fun i _ => omit_positive h Z i
  rw [Finset.sum_comm] at hp
  have eq (s) := one_removal (h.1 s).1 (h.1 s).2 (Z:ℝ) (atomEnergy n Z)
  simp_rw [eq] at hp
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hp
  exact sub_nonneg.mp hp

lemma affinity_trial {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ} (h : Admissible ψ) {Z : ℕ} (hz : 0 < Z) (hn : Z ≤ n) :
    (atomEnergy n Z - (Z:ℝ)^2/4) * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ := by
  have h1 := removed_trial h Z
  have h2 := screened_trial hz (Nat.lt_succ_of_le hn) h
  push_cast at h2
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(n:ℝ)+1 by positivity)
  linarith only [h1,h2]

end

-- V. Nonempty trial classes and the acceptor estimate.
section
variable {N : ℕ}

lemma antisymmetric_sum (u : (Fin N → E3) → ℂ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → E3) :
    (∑ τ : Equiv.Perm (Fin N), (Equiv.Perm.sign τ : ℤ) * u ((x ∘ σ) ∘ τ)) =
      (Equiv.Perm.sign σ : ℤ) * ∑ τ : Equiv.Perm (Fin N), (Equiv.Perm.sign τ : ℤ) * u (x ∘ τ) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft σ⁻¹), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have e : (x ∘ σ) ∘ ⇑(σ⁻¹ * τ : Equiv.Perm (Fin N)) = x ∘ τ := by
    funext i
    simp
  change ((Equiv.Perm.sign (σ⁻¹ * τ) : ℤ) : ℂ) * u ((x ∘ σ) ∘ ⇑(σ⁻¹ * τ : Equiv.Perm (Fin N))) = _
  rw [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_assoc]

lemma packet_center (N : ℕ) :
    ∃ c : Fin N → E3, ∀ i j, i ≠ j → 1 ≤ ‖c i - c j‖^2 := by
  let v : E3 := EuclideanSpace.single 0 1
  refine ⟨fun i => (i.val:ℝ) • v, fun i j h => ?_⟩
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, show ‖v‖ = 1 by
    simp [v], mul_one, sq_abs]
  rcases lt_or_gt_of_ne h with ha|ha
  · have hd : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt ha
    nlinarith
  · have hd : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt ha
    nlinarith

lemma pack_norm {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {c : Fin N → E3} (h : f c ≠ 0) : 0 < ∫ x, ‖f x‖^2 :=
  integral_pos_of_integrable_nonneg_nonzero (hf.continuous.norm.pow 2) (mass_int hf hc)
    (fun _ => sq_nonneg _) (x:=c) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

lemma pack_test (c : Fin N → E3) :
    ∃ u : (Fin N → E3) → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ u c = 1 ∧
      ∀ x, (∃ i, 1 ≤ ‖x i - c i‖^2) → u x = 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let p := fun x : Fin N → E3 => ∑ i, ‖x i - c i‖^2
  have hu (x) (h : ∃ i, 1 ≤ ‖x i - c i‖^2) : b (p x) = 0 := by
    obtain ⟨i,hi⟩ := h
    have hp : 1 ≤ p x := hi.trans
      (Finset.single_le_sum (f:=fun j => ‖x j-c j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    apply b.zero_of_le_dist
    rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hp)]
  refine ⟨fun x => (b (p x) : ℂ), ?_, ?_, ?_, ?_⟩
  · have hb : ContDiff ℝ 1 b := b.contDiff (n:=1)
    have hp : ContDiff ℝ 1 p :=
      ContDiff.sum fun i _ => ((contDiff_apply ℝ E3 i).sub contDiff_const).norm_sq ℝ
    exact Complex.ofRealCLM.contDiff.comp (hb.comp hp)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c 1)
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change ‖x i - c i‖ ≤ 1
    by_contra! hn
    have hz := hu x ⟨i, by nlinarith⟩
    exact hx (by simp [hz])
  · have he : p c = 0 := by simp [p]
    dsimp only
    rw [he, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  · intro x h
    dsimp only
    rw [hu x h, Complex.ofReal_zero]

end

section
lemma support_sum {X I : Type} [TopologicalSpace X] {g : I → X → ℂ}
    (s : Finset I) (h : ∀ i, HasCompactSupport (g i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport, tsupport, Function.support]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- A signed sum of disjoint packets supplies a nonzero trial at every particle count. -/
lemma has_trial (N : ℕ) : ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
    Admissible ψ ∧ normSq ψ ≠ 0 := by
  classical
  obtain ⟨c,hc⟩ := packet_center N
  obtain ⟨u,hu,hs,he,hz⟩ := pack_test c
  let f (x : Fin N → E3) := ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) * u (x ∘ σ)
  have hf : ContDiff ℝ 1 f := by
    apply ContDiff.sum
    intro σ _
    exact contDiff_const.mul (hu.comp (contDiff_pi.mpr (fun i => contDiff_apply ℝ E3 (σ i))))
  have hs' : HasCompactSupport f := by
    apply support_sum
    intro σ
    let out := fun x : Fin N → E3 => x ∘ σ.symm
    have hd : Continuous out := continuous_pi fun i => continuous_apply (σ.symm i)
    apply HasCompactSupport.of_support_subset_isCompact ((show IsCompact (tsupport u) from hs).image hd)
    intro x hx
    have hi : u (x ∘ σ) ≠ 0 := by
      intro h
      exact hx (by simp [h])
    refine ⟨x ∘ σ, subset_tsupport u hi, ?_⟩
    funext i
    simp only [out, Function.comp_apply, Equiv.apply_symm_apply]
  have hv : f c ≠ 0 := by
    unfold f
    rw [Finset.sum_eq_single_of_mem (1:Equiv.Perm (Fin N)) (Finset.mem_univ _) ?_]
    · simp [he]
    intro σ _ h
    have h' : ∃ i, σ i ≠ i := by
      by_contra! h'
      exact h (Equiv.ext h')
    obtain ⟨i,hi⟩ := h'
    rw [hz (c ∘ σ) ⟨i,hc _ _ hi⟩, mul_zero]
  refine ⟨fun _ => f, ⟨fun _ => ⟨hf,hs'⟩, fun σ _ x => antisymmetric_sum u σ x⟩, ?_⟩
  exact (Finset.sum_pos (fun _ _ => pack_norm hf hs' hv) Finset.univ_nonempty).ne'

theorem affinity {n Z : ℕ} (hz : 0 < Z) (hn : Z ≤ n) :
    atomEnergy n Z - atomEnergy (n+1) Z ≤ (Z:ℝ)^2/4 := by
  rw [sub_le_comm]
  obtain ⟨ψ,h,hp⟩ := has_trial (n+1)
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,ψ,h,hp,rfl⟩
  exact trial_bound (fun _ h' _ => affinity_trial h' hz hn)

end

-- VI. The one-electron donor. A regularized exponential times a smooth cutoff.
section
/-- Smooth approximation from below in the potential estimate, with a small slack in charge. -/
lemma screen_upper {z k u r s : ℝ} (hk : 0 < k) (hu : 0 < u) (hr : 0 < r)
    (hs : 0 < s) (he : s^2 = r^2 + u^2) (hz : k^2*u ≤ z-k) :
    3*(k/s) + r^2*(-k/s^3 - (k/s)^2) ≤ 2*z*(1/r) - k^2 := by
  have hrs : r ≤ s := by nlinarith
  have a : (2*k/s + k*u^2/s^3) ≤ 2*k/r := by
    have h : 2*s^2 - r*(s+r) ≥ 0 := by nlinarith [mul_le_mul_of_nonneg_right hrs hs.le]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrs) h, congrArg (fun x => r*x) he]
  have b : k^2 * u^2/s^2 ≤ (z-k)/r := by
    apply le_trans _ (div_le_div_of_nonneg_right hz hr.le)
    field_simp
    nlinarith [sq_nonneg (u-r)]
  have c : 3*(k/s) + r^2*(-k/s^3 - (k/s)^2) =
      2*k/s + k*u^2/s^3 - k^2 + k^2*u^2/s^2 := by
    rw [show u^2 = s^2-r^2 by linarith only [he]]
    field_simp
    ring
  rw [c]
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b, show 0 ≤ (z-k)*r⁻¹ from mul_nonneg ((by positivity : 0 ≤ k^2*u).trans hz)
    (by positivity)]

end

section
lemma donor_fit {z L C : ℝ} (hz : 0 < z) (hL : -z^2 < L) (hC : 0 ≤ C) :
    ∃ k u t : ℝ, 0 < k ∧ 0 < u ∧ 0 < t ∧ k^2 * u ≤ z-k ∧ C*t^2 - k^2 < L := by
  have h : √(max (-L) 0) < z := by
    apply (Real.sqrt_lt' hz).mpr
    exact max_lt (by linarith) (sq_pos_of_pos hz)
  obtain ⟨k,hk,hk'⟩ := exists_between h
  have hk0 := (Real.sqrt_nonneg _).trans_lt hk
  have h1 : 0 < L+k^2 := by
    have hl := (Real.sqrt_lt' hk0).mp hk
    linarith only [(le_max_left (-L) 0).trans_lt hl]
  let t := √((L+k^2)/(C+1))
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos h1 (by positivity))
  refine ⟨k,(z-k)/k^2,t,hk0,div_pos (sub_pos.mpr hk') (by positivity),ht,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by positivity : k^2 ≠ 0)]
  · have et : t^2 * (C+1) = L+k^2 := by
      unfold t
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
    nlinarith only [et, sq_pos_of_pos ht]

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


lemma compact_scale {F : Type} [NormedAddCommGroup F] {b : E → F}
    (hb : HasCompactSupport b) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (fun x : E => b (t • x)) := by
  have hi : Continuous (fun x : E => t⁻¹ • x) := continuous_const.smul continuous_id
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport b) from hb).image hi)
  intro x hx
  exact ⟨t • x, subset_tsupport b hx, inv_smul_smul₀ ht.ne' x⟩

variable [FiniteDimensional ℝ E]

lemma make_cutoff (A : E →L[ℝ] E3) (hA : ∀ x : E, ‖A x‖ = ‖x‖) :
    ∃ (b : E → ℝ) (M : ℝ), ContDiff ℝ 1 b ∧ HasCompactSupport b ∧ b 0 = 1 ∧
      ∀ x v, ‖v‖ ≤ 1 → ‖fderiv ℝ b x v‖ ≤ M * ‖b ((1/2:ℝ) • x)‖ := by
  let B : ContDiffBump (0:E3) := ⟨1,2,by norm_num,by norm_num⟩
  let b : E → ℝ := fun x => B (A x)
  have hb : ContDiff ℝ 1 b := (B.contDiff (n:=1)).comp A.contDiff
  have hs : tsupport b ⊆ Metric.closedBall 0 2 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hn
    apply hx
    exact B.zero_of_le_dist (by rw [dist_zero_right, hA]; exact hn.le)
  have hc : HasCompactSupport b :=
    (isCompact_closedBall (0:E) 2).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hb.continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have eq (x : E) (hx : ‖x‖ ≤ 1) : b x = 1 :=
    B.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, hA]; exact hx)
  refine ⟨b,M,hb,hc,eq _ (by simp), fun x v hv => ?_⟩
  by_cases h : x ∈ tsupport b
  · have hh := hs h
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    have ha : ‖(1/2:ℝ) • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    rw [eq _ ha, norm_one, mul_one]
    apply le_trans ((fderiv ℝ b x).le_opNorm v)
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (hM x)
  · rw [fderiv_of_notMem_tsupport ℝ h, zero_apply, norm_zero]
    exact mul_nonneg hM0 (norm_nonneg _)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


lemma reverse_kato {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {z k u : ℝ} (hk : 0 < k) (hu : 0 < u) (hz : k^2*u ≤ z-k) :
    (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) - 2*z*(∫ x, 1 / ‖A x‖ * ‖f x‖^2) +
      k^2*(∫ x, ‖f x‖^2) ≤
    ∑ a, ∫ x, ‖(k / √(‖A x‖^2 + u^2) * A x a) • f x + fderiv ℝ f x (v a)‖^2 := by
  have he := sq_pos_of_pos hu
  let r := fun x => √(‖A x‖^2 + u^2)
  let g := fun x => k / r x
  have hr : ContDiff ℝ 1 r := rad_smooth he A
  have hp : ∀ x, 0 < r x := fun x => rp he _
  have hg : ContDiff ℝ 1 g := contDiff_const.div hr fun x => (hp x).ne'
  have hd (x : E) (a : Fin 3) : fderiv ℝ g x (v a) = -k / (r x)^3 * A x a := by
    rw [frac_d hr hp, show fderiv ℝ r x (v a) = A x a / r x from rad_d1 he A x _ a (hv a)]
    have h := hp x
    field_simp
  obtain ⟨hi, hm⟩ := radial_identity hf hc A v hv (dg := fun x => -k / (r x)^3) hg hd
  have c := (coulomb_limit hf hc A v hv).1.const_mul (2*z)
  have b := (mass_int hf hc).const_mul (k^2)
  have h : (∫ x, (3*g x + ‖A x‖^2 * (-k / (r x)^3 - (g x)^2)) * ‖f x‖^2) ≤
      2*z*(∫ x, 1 / ‖A x‖ * ‖f x‖^2) - k^2*(∫ x, ‖f x‖^2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub c b]
    apply integral_mono_ae hi (c.sub b)
    filter_upwards [kernel_null A v hv] with x hx
    have hs : (r x)^2 = ‖A x‖^2 + u^2 := Real.sq_sqrt (pow2_pos he _).le
    have he' := mul_le_mul_of_nonneg_right (screen_upper hk hu hx (hp x) hs hz) (sq_nonneg ‖f x‖)
    rw [sub_mul, mul_assoc (2*z)] at he'
    exact he'
  rw [hm] at h
  unfold g r at h
  linarith only [h]

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- Use a slowly varying cutoff. The derivative of the exponential cancels exactly. -/
lemma cutoff_residual (A : E →L[ℝ] E3) {b : E → ℝ} (hb : ContDiff ℝ 1 b)
    {u t k : ℝ} (hu : 0 < u) (_ht : 0 < t) (_hk : 0 < k)
    (x v : E) (a : Fin 3) (hv : A v = EuclideanSpace.single a 1) :
    let r := fun y => √(‖A y‖^2 + u^2)
    let f := fun y => ((Real.exp (-k*r y)*b (t • y) : ℝ):ℂ)
    (k / r x * A x a) • f x + fderiv ℝ f x v =
      ((Real.exp (-k*r x) * (t * fderiv ℝ b (t • x) v) : ℝ):ℂ) := by
  intro r f
  let p := fun y => Real.exp (-k*r y)
  let D := t • ContinuousLinearMap.id ℝ E
  have hr : ContDiff ℝ 1 r := rad_smooth (sq_pos_of_pos hu) A
  have hp : ContDiff ℝ 1 p := (contDiff_const.mul hr).exp
  have dp : fderiv ℝ p x v = p x * (-k * (A x a / r x)) := by
    have hd := (((hr.differentiable one_ne_zero x).hasFDerivAt.const_mul (-k)).exp).fderiv
    have he : fderiv ℝ p x v = p x * (-k * fderiv ℝ r x v) :=
      congrArg (fun L : E →L[ℝ] ℝ => L v) hd
    rw [he, show fderiv ℝ r x v = A x a / r x from rad_d1 (sq_pos_of_pos hu) A x v a hv]
  have hd : ContDiff ℝ 1 (b ∘ D) := hb.comp D.contDiff
  have dd : fderiv ℝ (b ∘ D) x v = t * fderiv ℝ b (t • x) v := by
    rw [fderiv_comp x (hb.differentiable one_ne_zero _) (D.differentiableAt),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    exact map_smul (fderiv ℝ b (t • x)) t v
  let H := fun y => p y * b (D y)
  have hH : ContDiff ℝ 1 H := hp.mul hd
  have df : fderiv ℝ f x v = ((fderiv ℝ H x v : ℝ):ℂ) := by
    have he := (Complex.ofRealCLM.hasFDerivAt.comp x
        (hH.differentiable one_ne_zero x).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℂ => L v) he
  rw [df]
  have he : fderiv ℝ H x v = p x*(t * fderiv ℝ b (t • x) v) +
      b (D x) * (p x * (-k * (A x a / r x))) := by
    rw [show H = (fun y => p y * (b ∘ D) y) from rfl, fd_mul hp hd, dd, dp]
    rfl
  rw [he]
  change (k/r x * A x a) • ((p x*b (D x) : ℝ):ℂ) + _ = ((p x * (t * fderiv ℝ b (t • x) v) : ℝ):ℂ)
  rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  ring

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


lemma scale_mass {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {w : E → ℂ} (hw : Continuous w) (hs : HasCompactSupport w)
    {c : ℝ} (h : ∀ x, ‖w x‖ ≤ c * ‖f ((1/2:ℝ) • x)‖) :
    (∫ x, ‖w x‖^2) ≤
      c^2 * |((1/2:ℝ) ^ Module.finrank ℝ E)⁻¹| * ∫ x, ‖f x‖^2 := by
  have hi := (integrable_comp_smul_iff volume (fun x => ‖f x‖^2)
    (by norm_num : (1/2:ℝ) ≠ 0)).mpr (mass_int hf hc)
  have hj := hi.const_mul (c^2)
  have ht : (∫ x, ‖w x‖^2) ≤ ∫ x, c^2 * ‖f ((1/2:ℝ) • x)‖^2 := by
    apply integral_mono ((hw.norm.pow 2).integrable_of_hasCompactSupport (compact_sq hs)) hj
    intro x
    change ‖w x‖^2 ≤ c^2 * ‖f ((1/2:ℝ) • x)‖^2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => ‖f x‖^2)] at ht
  simpa only [smul_eq_mul, mul_assoc] using ht

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


lemma cutoff_side (A : E →L[ℝ] E3) {b : E → ℝ} (hb : ContDiff ℝ 1 b)
    {M : ℝ} (hd : ∀ x v, ‖v‖ ≤ 1 → ‖fderiv ℝ b x v‖ ≤ M * ‖b ((1/2:ℝ) • x)‖)
    {u t k : ℝ} (hu : 0 < u) (ht : 0 < t) (hk : 0 < k)
    (v : E) (a : Fin 3) (hv : A v = EuclideanSpace.single a 1) (hv' : ‖v‖ ≤ 1) :
    let r := fun y => √(‖A y‖^2 + u^2)
    let f := fun y => ((Real.exp (-k*r y)*b (t • y) : ℝ):ℂ)
    ContDiff ℝ 1 f → HasCompactSupport f →
    (∫ x, ‖(k / r x * A x a) • f x + fderiv ℝ f x v‖^2) ≤
      (t*M)^2 * |((1/2:ℝ) ^ Module.finrank ℝ E)⁻¹| * ∫ x, ‖f x‖^2 := by
  intro r f hf hc
  let q := fun x => k / r x * A x a
  have hr : ContDiff ℝ 1 r := rad_smooth (sq_pos_of_pos hu) A
  have hq : Continuous q :=
    (continuous_const.div hr.continuous (fun x => (rp (sq_pos_of_pos hu) (A x)).ne')).mul
      ((EuclideanSpace.proj a).comp A).continuous
  have hg : Continuous (fun x => q x • f x + fderiv ℝ f x v) :=
    (hq.smul hf.continuous).add (cont_grad hf v)
  have hs : HasCompactSupport (fun x => q x • f x + fderiv ℝ f x v) :=
    (hc.smul_left (f:=q)).add (compact_grad hc v)
  apply scale_mass hf hc hg hs
  intro x
  have he : q x • f x + fderiv ℝ f x v =
      ((Real.exp (-k*r x) * (t * fderiv ℝ b (t • x) v) : ℝ):ℂ) :=
    cutoff_residual A hb hu ht hk x v a hv
  rw [he]
  let y := (1/2:ℝ) • x
  have hy : r y ≤ r x := by
    have h0 : ‖A y‖ ≤ ‖A x‖ := by
      dsimp only [y]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [norm_nonneg (A x)]
    unfold r
    gcongr
  have hm : ‖Real.exp (-k*r x)‖ ≤ ‖Real.exp (-k*r y)‖ := by
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (by linarith))
  have hvd : ‖fderiv ℝ b (t • x) v‖ ≤ M * ‖b (t • y)‖ := by
    dsimp only [y]
    rw [smul_comm t]
    exact hd _ _ hv'
  unfold f
  rw [Complex.norm_real, Complex.norm_real, norm_mul, norm_mul t, norm_mul,
    Real.norm_eq_abs t, abs_of_pos ht]
  apply le_trans (mul_le_mul_of_nonneg_right hm (mul_nonneg ht.le (norm_nonneg _)))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvd ht.le) (norm_nonneg _))
  dsimp only [y]
  exact le_of_eq (by ring)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


/-- Rayleigh trials arbitrarily close to the one-particle limit at any real charge. -/
lemma donor_trial (A : E →L[ℝ] E3) (hA : ∀ x : E, ‖A x‖ = ‖x‖)
    (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {z L : ℝ} (hz : 0 < z) (hL : -z^2 < L) :
    ∃ f : E → ℂ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ f 0 ≠ 0 ∧
      (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) - 2*z*(∫ x, 1 / ‖A x‖ * ‖f x‖^2) <
        L * ∫ x, ‖f x‖^2 := by
  obtain ⟨b,M,hb,hc,h0,hd⟩ := make_cutoff A hA
  let D := |((1/2:ℝ) ^ Module.finrank ℝ E)⁻¹|
  have hD : 0 ≤ D := abs_nonneg _
  obtain ⟨k,u,t,hk,hu,ht,hz',hl⟩ := donor_fit hz hL (by positivity : (0:ℝ) ≤ 3*M^2*D)
  let r := fun y => √(‖A y‖^2 + u^2)
  let f := fun y => ((Real.exp (-k*r y)*b (t • y) : ℝ):ℂ)
  have hr : ContDiff ℝ 1 r := rad_smooth (sq_pos_of_pos hu) A
  have hf : ContDiff ℝ 1 f :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul hr).exp).mul
      (hb.comp (contDiff_const.smul contDiff_id)))
  have hs : HasCompactSupport f :=
    ((compact_scale hc ht).mul_left (f:=fun x => Real.exp (-k*r x))).comp_left
      (g:=fun x : ℝ => (x:ℂ)) (by simp)
  have hn : f 0 ≠ 0 := by simp [f,h0]
  refine ⟨f,hf,hs,hn,?_⟩
  have hp : 0 < ∫ x, ‖f x‖^2 :=
    integral_pos_of_integrable_nonneg_nonzero (hf.continuous.norm.pow 2) (mass_int hf hs)
      (fun _ => sq_nonneg _) (x:=0) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have hnv (a) : ‖v a‖ ≤ 1 := by rw [← hA, hv]; simp
  have e (a : Fin 3) : (∫ x, ‖(k / r x * A x a) • f x + fderiv ℝ f x (v a)‖^2) ≤
      (t*M)^2 * D * (∫ x, ‖f x‖^2) :=
    cutoff_side A hb hd hu ht hk _ a (hv a) (hnv a) hf hs
  have w := Finset.sum_le_sum (s:=Finset.univ) fun a _ => e a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w
  have hw := (reverse_kato hf hs A v hv hk hu hz').trans w
  rw [show ((3:ℕ):ℝ) = 3 by norm_num] at hw
  linarith only [hw, mul_lt_mul_of_pos_right hl hp]

end

section
lemma lower_atom (N Z : ℕ) : -(N:ℝ)*(Z:ℝ)^2/2 ≤ atomEnergy N Z := by
  obtain ⟨ψ,h,hp⟩ := has_trial N
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,ψ,h,hp,rfl⟩
  exact trial_bound (fun _ h' _ => spin_lower h' Z)

lemma zero_atom (Z : ℕ) : atomEnergy 0 Z = 0 := by
  have hL := lower_atom 0 Z
  norm_num at hL
  obtain ⟨ψ,h,hp⟩ := has_trial 0
  have hU := trial_upper h hp Z
  simp [kinetic,potential,coulomb] at hU
  apply le_antisymm _ hL
  apply le_of_mul_le_mul_right _ ((norm_nonneg_all ψ).lt_of_ne hp.symm)
  rw [zero_mul]
  exact hU

lemma proj_iso (x : Fin 1 → E3) :
    ‖(ContinuousLinearMap.proj (0:Fin 1) : (Fin 1 → E3) →L[ℝ] E3) x‖ = ‖x‖ := by
  change ‖x 0‖ = ‖x‖
  apply le_antisymm (norm_le_pi_norm x 0)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Subsingleton.elim i 0]

lemma one_upper (Z : ℕ) {f : (Fin 1 → E3) → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    2*atomEnergy 1 Z * (∫ x, ‖f x‖^2) ≤
    (∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (Pi.single (0:Fin 1) (EuclideanSpace.single a 1))‖^2) -
      2*(Z:ℝ)*(∫ x : Fin 1 → E3, 1 / ‖x 0‖*‖f x‖^2) := by
  let ψ := fun _ : Fin 1 → Fin 2 => f
  have h : Admissible ψ := by
    refine ⟨fun _ => ⟨hf,hc⟩, ?_⟩
    intro σ s x
    have he : σ = 1 := Equiv.ext fun i => Subsingleton.elim _ _
    simp [he,ψ]
  have e := trial_upper_all h Z
  unfold kinetic potential normSq at e
  dsimp only [ψ] at e
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat] at e
  rw [kinetic_eval hf hc, atom_eval hf hc] at e
  simp only [Fin.sum_univ_one, lt_self_iff_false, if_false, integral_zero, add_zero] at e
  linarith only [e]

end

section
/-- The sharp Coulomb ground energy in exactly the admissible class used by the project. -/
theorem one_atom {Z : ℕ} (hz : 0 < Z) : atomEnergy 1 Z = -(Z:ℝ)^2/2 := by
  have h := lower_atom 1 Z
  norm_num at h
  apply le_antisymm _ (by linarith only [h])
  by_contra! hu
  have hx : -(Z:ℝ)^2 < 2*atomEnergy 1 Z := by linarith only [hu]
  let A : (Fin 1 → E3) →L[ℝ] E3 := ContinuousLinearMap.proj (0:Fin 1)
  let v : Fin 3 → (Fin 1 → E3) := fun i => Pi.single (0:Fin 1) (EuclideanSpace.single i 1)
  have ha : ∀ a, A (v a) = EuclideanSpace.single a 1 := radial_i 0
  have hT := donor_trial (E:=Fin 1 → E3) (z:=(Z:ℝ)) (L:=2*atomEnergy 1 Z) A
    proj_iso v ha (Nat.cast_pos.mpr hz) hx
  obtain ⟨f,hf,hc,_,hut⟩ := hT
  dsimp only [A,v,ContinuousLinearMap.proj_apply] at hut
  have hup := one_upper Z hf hc
  exact not_le_of_gt hut hup

theorem transfer_region {Z₁ Z₂ a : ℕ} (h₁ : 0 < Z₁) (h₂ : 0 < Z₂)
    (ha : Z₂ ≤ a) (h : Z₂^2 < 2*Z₁^2) :
    atomEnergy 1 Z₁ + atomEnergy a Z₂ < atomEnergy 0 Z₁ + atomEnergy (a+1) Z₂ := by
  rw [one_atom h₁, zero_atom]
  have he : (Z₂:ℝ)^2 < 2*(Z₁:ℝ)^2 := by exact_mod_cast h
  linarith only [affinity h₂ ha, he]

end

-- VII. The singlet product trial. We estimate repulsion in the relative coordinate.
section
lemma tensor_int {g h : E3 → ℝ} (hg : Integrable g) (hh : Integrable h) :
    Integrable (fun x : Fin 2 → E3 => g (x 0)*h (x 1)) :=
  ((volume_preserving_finTwoArrow E3).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).2 (hg.mul_prod hh)

lemma tensor_eval (g h : E3 → ℝ) :
    (∫ x : Fin 2 → E3, g (x 0) * h (x 1)) = (∫ y, g y) * (∫ y, h y) := by
  have ht := (volume_preserving_finTwoArrow E3).integral_comp'
    (fun p : E3 × E3 => g p.1 * h p.2)
  exact ht.trans (integral_prod_mul g h)

lemma tensor_support {f : E3 → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x : Fin 2 → E3 => f (x 0) * f (x 1)) := by
  let u := fun p : E3 × E3 => fun i : Fin 2 => if i = 0 then p.1 else p.2
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    by_cases h : i=0
    · simp only [u, if_pos h]; exact continuous_fst
    · simp only [u, if_neg h]; exact continuous_snd
  have hc : IsCompact (tsupport f) := hf
  apply HasCompactSupport.of_support_subset_isCompact ((hc.prod hc).image hu)
  intro x hx
  have he : f (x 0) * f (x 1) ≠ 0 := hx
  refine ⟨(x 0,x 1), ⟨subset_tsupport f (left_ne_zero_of_mul he),
    subset_tsupport f (right_ne_zero_of_mul he)⟩, ?_⟩
  exact funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)

lemma tensor_smooth {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun x : Fin 2 → E3 => f (x 0)*f (x 1)) :=
  (hf.comp (contDiff_apply ℝ E3 (0:Fin 2))).mul (hf.comp (contDiff_apply ℝ E3 (1:Fin 2)))

lemma tensor_d {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (x v : Fin 2 → E3) :
    fderiv ℝ (fun y : Fin 2 → E3 => f (y 0)*f (y 1)) x v =
    f (x 0)*fderiv ℝ f (x 1) (v 1) + f (x 1)*fderiv ℝ f (x 0) (v 0) := by
  have d (i : Fin 2) := ((hf.differentiable one_ne_zero (x i)).hasFDerivAt.comp x
    (ContinuousLinearMap.proj i : (Fin 2 → E3) →L[ℝ] E3).hasFDerivAt)
  exact congrArg (fun M : (Fin 2 → E3) →L[ℝ] ℂ => M v) ((d 0).mul (d 1)).fderiv

lemma split_cost (a b c d : ℂ) :
    ‖(1/2:ℝ) • (a*d - b*c)‖^2 =
    (1/4:ℝ)*(‖a‖^2*‖d‖^2 + ‖c‖^2*‖b‖^2 -
      2*((a.re*c.re+a.im*c.im)*(b.re*d.re+b.im*d.im) +
      (a.re*c.im-a.im*c.re)*(b.re*d.im-b.im*d.re))) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

end

section
lemma flip_perm (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have ha (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  have h := σ.injective.ne (by decide : (0:Fin 2) ≠ 1)
  rcases ha (σ 0) with h0|h0
  · have h1 : σ 1 = 1 := (ha _).resolve_left (fun e => h (h0.trans e.symm))
    exact Or.inl (Equiv.ext (Fin.forall_fin_two.mpr ⟨h0,h1⟩))
  · have h1 : σ 1 = 0 := (ha _).resolve_right (fun e => h (h0.trans e.symm))
    exact Or.inr (Equiv.ext (Fin.forall_fin_two.mpr
      ⟨h0.trans (Equiv.swap_apply_left 0 1).symm, h1.trans (Equiv.swap_apply_right 0 1).symm⟩))

lemma singlet_upper {f : (Fin 2 → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : ∀ x, f (x ∘ Equiv.swap 0 1) = f x) (Z : ℕ) :
    atomEnergy 2 Z * (∫ x, ‖f x‖^2) ≤
      (∫ x, (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) + (∫ x, coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x * ‖f x‖^2) := by
  let c (s : Fin 2 → Fin 2) : ℝ := (s 0).val - ((s 1).val:ℝ)
  let ψ := fun (s : Fin 2 → Fin 2) (x : Fin 2 → E3) => c s • f x
  have ha : Admissible ψ := by
    refine ⟨fun s => ⟨(show ContDiff ℝ 1 (fun _ : Fin 2 → E3 => c s) from contDiff_const).smul hf, hc.smul_left (f:=fun _ => c s)⟩, ?_⟩
    intro σ s x
    rcases flip_perm σ with h|h
    · subst σ; simp [ψ]
    · subst σ
      have he : c (s ∘ Equiv.swap 0 1) = -c s := by
        simp only [c, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      simp [ψ,he,hs,Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
  have hp : 0 < ∑ s, (c s)^2 := by
    have e : c id = -1 := by simp [c]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun s => (c s)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ id))
    rw [e]; norm_num
  have m (s x) : ‖ψ s x‖^2 = (c s)^2 * ‖f x‖^2 := by
    simp only [ψ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have d (s x v) : ‖fderiv ℝ (ψ s) x v‖^2 = (c s)^2 * ‖fderiv ℝ f x v‖^2 := by
    change ‖fderiv ℝ (c s • f) x v‖^2 = _
    rw [fderiv_const_smul (hf.differentiable one_ne_zero x), smul_apply,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have k (s x) : (1/2:ℝ)*(∑ i, ∑ a : Fin 3,
      ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a 1))‖^2) =
      (c s)^2*((1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) := by
    simp only [d, ← Finset.mul_sum]
    ring
  have p (s x) : coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x * ‖ψ s x‖^2 =
      (c s)^2*(coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x * ‖f x‖^2) := by
    rw [m, mul_left_comm]
  have hu := trial_upper_all ha Z
  unfold kinetic potential normSq at hu
  simp_rw [k,p,m] at hu
  simp_rw [integral_const_mul ((c _)^2)] at hu
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at hu
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, mul_add]
  exact hu

end

section
lemma tensor_kinetic {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    let F := fun x : Fin 2 → E3 => f (x 0)*f (x 1)
    (∫ x, (1/2:ℝ)*(∑ i, ∑ a : Fin 3, ‖fderiv ℝ F x
        (Pi.single i (EuclideanSpace.single a 1))‖^2)) =
    (∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖^2)*(∫ x, ‖f x‖^2) := by
  intro F
  let D (v : E3) (x : E3) := ‖fderiv ℝ f x v‖^2
  let m := fun x => ‖f x‖^2
  have h0 (v : E3) : (∫ x, ‖fderiv ℝ F x (Pi.single 0 v)‖^2) =
      (∫ y, ‖fderiv ℝ f y v‖^2)*(∫ x, ‖f x‖^2) := by
    apply Eq.trans _ (tensor_eval (D v) m)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [F, D, m]
    rw [tensor_d hf]
    simp [mul_pow,mul_comm]
  have h1 (v : E3) : (∫ x, ‖fderiv ℝ F x (Pi.single 1 v)‖^2) =
      (∫ x, ‖f x‖^2)*(∫ y, ‖fderiv ℝ f y v‖^2) := by
    apply Eq.trans _ (tensor_eval m (D v))
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [F, D, m]
    rw [tensor_d hf]
    simp [mul_pow]
  have hF : ContDiff ℝ 1 F := tensor_smooth hf
  rw [kinetic_eval hF (tensor_support hc), Fin.sum_univ_two]
  simp_rw [h0,h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma tensor_nuclear {f : E3 → ℂ} :
    let F := fun x : Fin 2 → E3 => f (x 0)*f (x 1)
    (∑ i : Fin 2, ∫ x : Fin 2 → E3, 1/‖x i‖ * ‖F x‖^2) =
       2*(∫ x : E3, 1 / ‖x‖ * ‖f x‖^2)*(∫ x, ‖f x‖^2) := by
  intro F
  let m := fun x => ‖f x‖^2
  let p := fun x => 1 / ‖x‖ * ‖f x‖^2
  have h0 : (∫ x : Fin 2 → E3, 1 / ‖x 0‖ * ‖F x‖^2) = (∫ y, p y)*(∫ y, m y) := by
    apply Eq.trans _ (tensor_eval p m)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F,p,m]
    rw [norm_mul, mul_pow,mul_assoc]
  have h1 : (∫ x : Fin 2 → E3, 1 / ‖x 1‖ * ‖F x‖^2) = (∫ y, m y)*(∫ y, p y) := by
    apply Eq.trans _ (tensor_eval m p)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F,p,m]
    rw [norm_mul, mul_pow,mul_left_comm]
  rw [Fin.sum_univ_two,h0,h1]
  dsimp only [p,m]
  ring

end

section
lemma split_integral {f g : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hs : HasCompactSupport g) :
    (∫ x : Fin 2 → E3, ‖(1/2:ℝ) • (f (x 0)*g (x 1) - f (x 1)*g (x 0))‖^2) ≤
      (1/2:ℝ)*(∫ x, ‖g x‖^2)*(∫ x, ‖f x‖^2) := by
  let u (y) := (f y).re*(g y).re+(f y).im*(g y).im
  let w (y) := (f y).re*(g y).im-(f y).im*(g y).re
  have hi : Integrable u := by
    refine (show Continuous u from ((Complex.continuous_re.comp hf.continuous).mul (Complex.continuous_re.comp hg)).add
      ((Complex.continuous_im.comp hf.continuous).mul (Complex.continuous_im.comp hg))).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport f) from hc)
    intro x hx
    apply subset_tsupport f
    intro he
    exact hx (by simp [u,he])
  have hj : Integrable w := by
    refine (show Continuous w from ((Complex.continuous_re.comp hf.continuous).mul (Complex.continuous_im.comp hg)).sub
      ((Complex.continuous_im.comp hf.continuous).mul (Complex.continuous_re.comp hg))).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport f) from hc)
    intro x hx
    apply subset_tsupport f
    intro he
    exact hx (by simp [w,he])
  have ha := mass_int hf hc
  have hb : Integrable (fun x => ‖g x‖^2) :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (compact_sq hs)
  have H := (tensor_int ha hb).fun_add (tensor_int hb ha)
  have G := ((tensor_int hi hi).fun_add (tensor_int hj hj)).const_mul 2
  simp_rw [split_cost]
  rw [integral_const_mul, integral_sub H G, integral_const_mul, integral_add (tensor_int ha hb)
    (tensor_int hb ha), integral_add (tensor_int hi hi) (tensor_int hj hj),
    tensor_eval (fun x => ‖f x‖^2) (fun x => ‖g x‖^2),
    tensor_eval (fun x => ‖g x‖^2) (fun x => ‖f x‖^2), tensor_eval u u, tensor_eval w w]
  nlinarith only [sq_nonneg (∫ x, u x), sq_nonneg (∫ x, w x)]

lemma split_tensor {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (a : Fin 3) :
    let v := EuclideanSpace.single a (1:ℝ)
    let y : Fin 2 → E3 := (1/2:ℝ) • (Pi.single 1 v - Pi.single 0 v)
    (∫ x, ‖fderiv ℝ (fun z : Fin 2 → E3 => f (z 0)*f (z 1)) x y‖^2) ≤
      (1/2:ℝ)*(∫ x, ‖fderiv ℝ f x v‖^2)*(∫ x, ‖f x‖^2) := by
  intro v y
  have h (x : Fin 2 → E3) : fderiv ℝ (fun z : Fin 2 → E3 => f (z 0)*f (z 1)) x y =
      (1/2:ℝ) • (f (x 0)*fderiv ℝ f (x 1) v - f (x 1)*fderiv ℝ f (x 0) v) := by
    unfold y
    rw [map_smul, map_sub, tensor_d hf, tensor_d hf]
    simp
  simp_rw [h]
  have hi := split_integral (g:=fun x => fderiv ℝ f x v) hf hc (cont_grad hf v) (compact_grad hc v)
  exact hi

lemma split_screen {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    2*t*(∫ x : Fin 2 → E3, 1/dist (x 0) (x 1) * ‖f (x 0)*f (x 1)‖^2) -
      t^2*(∫ x, ‖f x‖^2)^2 ≤
    (1/2:ℝ)*(∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖^2)*(∫ x, ‖f x‖^2) := by
  let A : (Fin 2 → E3) →L[ℝ] E3 := (ContinuousLinearMap.proj (1:Fin 2) : (Fin 2 → E3) →L[ℝ] E3) - ContinuousLinearMap.proj (0:Fin 2)
  let v := fun a : Fin 3 => EuclideanSpace.single a (1:ℝ)
  let y := fun a : Fin 3 => (1/2:ℝ) • (Pi.single 1 (v a) - Pi.single 0 (v a) : Fin 2 → E3)
  have hy (a) : A (y a) = v a := by
    unfold A y
    rw [map_smul, map_sub, sub_apply, sub_apply]
    simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1), zero_sub, sub_zero, sub_neg_eq_add]
    rw [← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]
  have h := atomic_bound (tensor_smooth hf) (tensor_support hc) A y hy ht.le
  have eq (x : Fin 2 → E3) : ‖A x‖ = dist (x 0) (x 1) := by
    rw [dist_comm, dist_eq_norm]
    rfl
  have e : (∫ x : Fin 2 → E3, ‖f (x 0) * f (x 1)‖^2) = (∫ x, ‖f x‖^2)^2 := by
    simp_rw [norm_mul, mul_pow]
    rw [tensor_eval (fun x => ‖f x‖^2) (fun x => ‖f x‖^2), sq (∫ x, ‖f x‖^2)]
  simp_rw [eq,e] at h
  refine h.trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => split_tensor hf hc a

end

section
lemma two_trial {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (Z : ℕ) :
    atomEnergy 2 Z * (∫ x, ‖f x‖^2)^2 ≤
    ((∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖^2) -
       2*(Z:ℝ)*(∫ x, 1/‖x‖ * ‖f x‖^2)) * (∫ x, ‖f x‖^2) +
        ∫ x : Fin 2 → E3, 1/dist (x 0) (x 1) * ‖f (x 0)*f (x 1)‖^2 := by
  let F := fun x : Fin 2 → E3 => f (x 0)*f (x 1)
  have hF : ContDiff ℝ 1 F := tensor_smooth hf
  have hFc : HasCompactSupport F := tensor_support hc
  have hs (x) : F (x ∘ Equiv.swap 0 1) = F x := by simp [F, mul_comm]
  have hu := singlet_upper hF hFc hs Z
  have em : (∫ x, ‖F x‖^2) = (∫ x, ‖f x‖^2)^2 := by
    simp only [F,norm_mul,mul_pow]
    rw [tensor_eval (fun x => ‖f x‖^2) (fun x => ‖f x‖^2), sq (∫ x, ‖f x‖^2)]
  have ep : (∑ i : Fin 2, ∑ j, ∫ x : Fin 2 → E3,
      if i < j then 1 / dist (x i) (x j) * ‖F x‖^2 else 0) =
      ∫ x : Fin 2 → E3, 1 / dist (x 0) (x 1) * ‖f (x 0)*f (x 1)‖^2 := by
    simp only [Fin.sum_univ_two, lt_self_iff_false, if_false,
      if_pos (by decide : (0:Fin 2) < 1), if_neg (by decide : ¬(1:Fin 2) < 0),
      integral_zero, add_zero, zero_add, F]
  rw [em, atom_eval hF hFc, ep] at hu
  dsimp only [F] at hu
  have he := tensor_kinetic hf hc
  have hn := tensor_nuclear (f:=f)
  dsimp only at he hn
  rw [he, hn] at hu
  linarith only [hu]

end

section
lemma two_alg {e z t m K U W : ℝ} (ht : 0 < t) (hm : 0 < m)
    (he : e*m^2 ≤ (K-2*z*U)*m + W)
    (hw : 2*t*W - t^2*m^2 ≤ (1/2)*K*m) :
    let A := 1 + 1/(4*t)
    (e-t/2)/A * m ≤ K - 2*(z/A)*U := by
  intro A
  have hA : 0 < A := by unfold A; positivity
  have hc : W ≤ 1/(4*t)*K*m + t/2*m^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*t by positivity)
    have eq : 2*t*(1/(4*t)*K*m + t/2*m^2) = (1/2)*K*m + t^2*m^2 := by
      field_simp
      ring
    rw [eq]; linarith only [hw]
  apply le_of_mul_le_mul_left _ hA
  apply le_of_mul_le_mul_right _ hm
  rw [show A*((e-t/2)/A*m) = (e-t/2)*m by field_simp,
    show A*(K - 2*(z/A)*U) = A*K-2*z*U by field_simp]
  unfold A
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc,he]

lemma opt_two {z : ℝ} (hz : 2 ≤ z) :
    ∃ t : ℝ, 0 < t ∧
      -(z^2)/(1+1/(4*t))+t/2 = -z^2+z*√2/2-1/8 := by
  have h : 1 ≤ √(2:ℝ) := by norm_num
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  let t := (2*√2*z-1)/4
  have ht : 0 < t := by unfold t; nlinarith
  refine ⟨t,ht,?_⟩
  have h0 : 0 < z := by linarith
  field_simp
  dsimp only [t]
  nlinarith only [congrArg (fun a => z^2 * a) hs]

lemma pair_donor_floor {z : ℝ} (hz : 2 ≤ z) :
    1/2 < z^2/2-z*√2/2+1/8 := by
  have ha : √(2:ℝ) ≤ 3/2 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ z)]

end

section
lemma two_rayleigh {Z : ℕ} (hz : 0 < Z) {t : ℝ} (ht : 0 < t) :
    atomEnergy 2 Z ≤ -((Z:ℝ)^2)/(1+1/(4*t)) + t/2 := by
  let A : ℝ := 1 + 1/(4*t)
  have ha : 0 < A := by unfold A; positivity
  have h : (atomEnergy 2 Z - t / 2)/A ≤ -((Z:ℝ)/A)^2 := by
    by_contra! hL
    let v : Fin 3 → E3 := fun a => EuclideanSpace.single a 1
    have hq : 0 < (Z:ℝ)/A := div_pos (Nat.cast_pos.mpr hz) ha
    obtain ⟨f,hf,hc,hn,hlt⟩ := donor_trial (E:=E3) (ContinuousLinearMap.id ℝ E3)
      (fun _ => rfl) v (fun _ => rfl) hq hL
    have hm : 0 < ∫ x, ‖f x‖^2 :=
      integral_pos_of_integrable_nonneg_nonzero (hf.continuous.norm.pow 2) (mass_int hf hc)
        (fun _ => sq_nonneg _) (x:=0) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    have e := two_alg ht hm (two_trial hf hc Z) (split_screen hf hc ht)
    exact not_le_of_gt hlt e
  have he := (div_le_iff₀ ha).mp h
  have ea : -((Z:ℝ)/A)^2 * A = -((Z:ℝ)^2)/A := by field_simp
  rw [ea] at he
  exact sub_le_iff_le_add.mp he

theorem two_energy {Z : ℕ} (hz : 2 ≤ Z) :
    atomEnergy 2 Z ≤ -(Z:ℝ)^2+(Z:ℝ)*√2/2-1/8 := by
  have hr : (2:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hz
  obtain ⟨t,ht,he⟩ := opt_two hr
  rw [← he]
  exact two_rayleigh (by omega) ht

end

lemma two_cost {Z : ℕ} (hz : 2 ≤ Z) :
    1/2 < (Z:ℝ)^2/2-(Z:ℝ)*√2/2+1/8 ∧
    (Z:ℝ)^2/2-(Z:ℝ)*√2/2+1/8 ≤ atomEnergy 1 Z - atomEnergy 2 Z := by
  refine ⟨pair_donor_floor (by exact_mod_cast hz), ?_⟩
  rw [one_atom (by omega : 0 < Z)]
  linarith only [two_energy hz]

theorem transfer_region_two {Z₁ Z₂ a : ℕ} (h₁ : 2 ≤ Z₁) (h₂ : 0 < Z₂)
    (ha : Z₂ ≤ a) (h : (Z₂:ℝ)^2/4 < (Z₁:ℝ)^2/2-(Z₁:ℝ)*√2/2+1/8) :
    atomEnergy 2 Z₁ + atomEnergy a Z₂ < atomEnergy 1 Z₁ + atomEnergy (a+1) Z₂ := by
  linarith only [affinity h₂ ha, h, (two_cost h₁).2]

lemma comparison (h1 : H1) (h2 : H2) (Z₁ Z₂ d a : ℕ) (hz : 1 ≤ Z₁) (hw : 1 ≤ Z₂)
    (hd : 1 ≤ d) (hD : d ≤ Z₁) (ha : Z₂ ≤ a) :
    atomEnergy d Z₁ + atomEnergy a Z₂ < atomEnergy (d-1) Z₁ + atomEnergy (a+1) Z₂ := by
  have hA := affinity hw ha
  have hH : atomEnergy a Z₂ - atomEnergy (a+1) Z₂ < 1/2 := by
    by_cases h : 2 ≤ Z₂
    · exact h1 Z₂ a h ha
    have : Z₂ = 1 := by omega
    subst Z₂
    norm_num at hA
    linarith only [hA]
  rcases (show d=1 ∨ d=2 ∨ 3 ≤ d by omega) with h|h|h
  · subst d
    have e : (1:ℝ) ≤ (Z₁:ℝ) := by exact_mod_cast hz
    rw [one_atom hz, show (1:ℕ)-1=0 by rfl, zero_atom]
    nlinarith only [hH, e, sq_nonneg ((Z₁:ℝ)-1)]
  · subst d
    have hh := (two_cost hD).1.trans_le (two_cost hD).2
    rw [show (2:ℕ)-1=1 by rfl]
    linarith only [hH,hh]
  by_cases hi : atomEnergy (d-1) Z₁ - atomEnergy d Z₁ < 1/2
  · by_cases hc : atomEnergy (d-1) Z₁ - atomEnergy d Z₁ ≤ (Z₂:ℝ)^2/4
    · linarith only [h2 Z₁ Z₂ d a hz hw h hD ha hi hc]
    linarith only [hA,hc]
  linarith only [hH,hi]

theorem main : H1 → H2 → type_of% @OMA.S_ionization_energy_exceeds_electron_affinity.main := by
  exact comparison

end OMA.R_ionization_energy_exceeds_electron_affinity_R1
