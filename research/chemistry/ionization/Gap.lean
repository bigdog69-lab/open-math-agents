import OMAReductions.R_atomic_ionization_energies_convexity_R1
import Mathlib

/-!
Atomic convexity for neutral atoms and cations.
Reduction and proofs by @bigdog69-lab with OpenAI Codex (GPT-6).

We remove N = 2 unconditionally from the parent step. For all integral Z ≥ 2,
strict_two proves

    E(1,Z) + E(3,Z) - 2 E(2,Z) ≥ 1089/500000 + (59/250) (Z-2) > 0.

This includes neutral helium. The two-electron comparison was known,
see Briet, Duclos and Hogreve (1987), doi 10.1007/BF00955202.
See also OpenRSI-Foundation/physics-commons, issue 379.
The point of this proof is a direct argument in the stated trial class.

The lower bound on E(3,Z) does not need the Pauli principle. A smooth
three-body vector field combines radial and transverse screenings.
Each edge pays for its divergence out of the pair repulsion and the
two regularization surpluses (coupled_edges). A sum over the two cyclic
orientations of the triangle bounds the total cost (triangle_cost).
The upper bound on E(2,Z) uses a singlet. We control its repulsion by
a cubic angular majorant and three nonnegative product moments. The
trace-free quadratic moment still works for regularized directions.

We reuse square completion, cutoff and product trial arguments from our
electron transfer work (commit c7cd564de8f8877f9c0bf547f0b450243c1d9740).
The file is self-contained relative to the parent and Mathlib.
The split at three electrons separates neutral lithium from charges
covered in the literature by OpenRSI-Foundation/physics-commons issue 390.
We use neither that report nor any informal bound as an input.
-/

namespace OMA.R_atomic_ionization_energies_convexity_R1_H2_R1

open BigOperators MeasureTheory
open OMA.S_atomic_ionization_energies_convexity

/-- The neutral lithium comparison. -/
def H1 : Prop :=
  2 * atomEnergy 3 3 ≤ atomEnergy 2 3 + atomEnergy 4 3

/-- Three-electron cations. -/
def H2 : Prop :=
  ∀ Z : ℕ, 4 ≤ Z →
    2 * atomEnergy 3 Z ≤ atomEnergy 2 Z + atomEnergy 4 Z

/-- The remaining electron numbers, including neutrality. -/
def H3 : Prop :=
  ∀ Z N : ℕ, 4 ≤ N → N ≤ Z →
    2 * atomEnergy N Z ≤ atomEnergy (N - 1) Z + atomEnergy (N + 1) Z

-- Square completion and Coulomb limits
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

end

-- Energy forms and existence of trials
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

end

-- Cutoff trials at arbitrary positive charge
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

end

-- Product trials with antisymmetric spin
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

-- Polynomial estimates for the two variational comparisons
section
/-- Polynomial tangent for the angular part of the singlet product. -/
lemma cubic_chord {u v : ℝ} (hv : 0 ≤ v) (eq : u = 1-2*v^2) :
    v ≤ (5674609 - 2776275*u - 925101*u^2 - 531441*u^3) / 7962624 := by
  rw [eq]
  have h : 0 ≤ 8*(9*v-8)^2*(9*v-4)^2*(81*v^2+216*v+176) := by positivity
  linarith only [h]

lemma field_slope {D L : ℝ} (hd : 0 < D) (hl : 0 < L) :
    (5*(66/125) + 4*(3/10) - 7*(3/10)*(D/L)^2)/L ≤ 2 / D := by
  have h : 0 ≤ ((32/25)*D-L)^2*((32/25)*D+2*L) := by positivity
  field_simp
  linarith only [h, show 0 ≤ D^3 from by positivity]

lemma radial_mass {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    let p := t*(1-t)
    let h := (66/125)*t + (3/10)*p*(2*t-1)
    let j := (66/125)*(1-t) + (3/10)*p*(2*(1-t)-1)
    let l := (21/10)*p^2
    0 ≤ h ∧ h ≤ 66/125 ∧ 0 ≤ j ∧ h+j=66/125 ∧ 0 ≤ l ∧ l ≤ 21/160 ∧
    2*l^2 ≤ h*j := by
  intro p h j l
  have hs : 0 ≤ 1-t := by linarith
  have hp : 0 ≤ p := mul_nonneg ht hs
  have hp1 : p ≤ 1/4 := by unfold p; nlinarith only [sq_nonneg (2*t-1)]
  have hp2 := pow_le_pow_left₀ hp hp1 2
  have hh : 0 ≤ h := by
    unfold h p
    linarith only [mul_nonneg ht hp, sq_nonneg t, ht, hp,
      show p ≤ t by unfold p; nlinarith]
  have hj : 0 ≤ j := by
    unfold j
    linarith only [mul_nonneg hs hp, hs, hp, show p ≤ 1-t by unfold p; nlinarith]
  have eq : h+j=66/125 := by unfold h j; ring
  have hc : 0 ≤ (66/125:ℝ)^2 - (66/125)*(3/10) - (3/10)^2*p := by linarith only [hp1]
  refine ⟨hh, by linarith, hj, eq, by unfold l; positivity, by unfold l; linarith, ?_⟩
  have hmain : 4*(66/125:ℝ)^2*p^2 ≤ h*j := by
    have ha := mul_nonneg hp (mul_nonneg (show 0 ≤ 1-4*p by linarith) hc)
    unfold h j p
    unfold p at ha
    linarith only [ha]
  refine le_trans ?_ hmain
  unfold l
  linarith only [mul_le_mul_of_nonneg_left hp2 (sq_nonneg p),sq_nonneg p]

lemma energy_arithmetic {z : ℝ} (hz : 2 ≤ z) :
    -(z^2)/2 - (3*z^2-6*(66/125)*z+5*(66/125)^2)/2 - 2*(-(z-337/1000)^2) =
      1089/500000 + (59/250)*(z-2) ∧ 0 < 1089/500000 + (59/250)*(z-2) := by
  constructor
  · ring
  · linarith

end

section
lemma dir_prod (n m : Fin 3 → ℝ) :
    (∑ a, n a*m a) = (∑ a, m a*n a) :=
  Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma dir_diff (n m : Fin 3 → ℝ) :
    (∑ a, (n a-m a)^2) =
    (∑ a, (n a)^2)+(∑ a, (m a)^2)-2*(∑ a, n a*m a) := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

lemma dir_unit {v : E3} {r : ℝ} (hr : 0 < r) (hv : ‖v‖^2 ≤ r^2) :
    (∑ a, (v a/r)^2) ≤ 1 := by
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  apply (div_le_one (by positivity)).2
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hv

lemma dot_bound {n m : Fin 3 → ℝ}
    (hn : ∑ a, (n a)^2 ≤ 1) (hm : ∑ a, (m a)^2 ≤ 1) :
    (∑ a, n a*m a) ≤ 1 := by
  have h : 0 ≤ ∑ a, (n a-m a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [dir_diff] at h
  linarith

lemma dir_dist {v w : E3} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hv : ‖v‖^2 ≤ r^2) (hw : ‖w‖^2 ≤ s^2) :
    (dist v w)^2 ≤ (r+s)^2 - 2*r*s*(1+∑ a, (v a/r)*(w a/s)) := by
  have e : dist v w ^ 2 = ∑ a, (v a-w a)^2 := by
    simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [e,dir_diff]
  have h : r*s*(∑ a, (v a/r)*(w a/s)) = ∑ a, v a*w a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    field_simp
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hv hw
  linarith only [hv,hw,h]

lemma shear_sq (n m : Fin 3 → ℝ) (u t z : ℝ)
    (hu : u = ∑ a, n a*m a) :
    (∑ a, (z*n a+t*(m a-u*n a))^2) =
      z^2*(∑ a, (n a)^2)+2*z*t*u*(1-∑ a, (n a)^2) +
      t^2*((∑ a, (m a)^2) - 2*u^2+u^2*(∑ a, (n a)^2)) := by
  have he : ∀ a, (z*n a+t*(m a-u*n a))^2 =
      z^2*(n a)^2+2*z*t*(n a*m a) - 2*z*t*u*(n a)^2 +
        t^2*(m a)^2 - 2*t^2*u*(n a*m a)+ t^2*u^2*(n a)^2 :=
    fun a => by ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hu]
  ring

lemma shear_bound {n m : Fin 3 → ℝ} (hn : ∑ a, (n a)^2 ≤ 1) (hm : ∑ a, (m a)^2 ≤ 1)
    {z t u : ℝ} (ht : 0 ≤ t) (hz : 2*t ≤ z)
    (hu : u = ∑ a, n a*m a) :
    (∑ a, (z*n a+t*(m a-u*n a))^2) ≤ z^2+t^2 := by
  have h : u ≤ 1 := hu ▸ dot_bound hn hm
  rw [shear_sq n m u t z hu]
  have hc : 0 ≤ 1-∑ a, (n a)^2 := by linarith
  have hu' : 2*z*t*u ≤ z^2 := by
    have h0 : 0 ≤ z := by linarith
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*z*t by positivity),
      mul_le_mul_of_nonneg_left hz h0]
  have hm' : ((∑ a, (m a)^2)-2*u^2+u^2*(∑ a, (n a)^2)) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg u),hm,sq_nonneg u]
  linarith only [mul_le_mul_of_nonneg_right hu' hc,
    mul_le_mul_of_nonneg_left hm' (sq_nonneg t)]

end

section
/-- At a vertex, split the transverse terms by convexity. -/
lemma double_shear {n m w : Fin 3 → ℝ}
    (hn : ∑ a, (n a)^2 ≤ 1) (hm : ∑ a, (m a)^2 ≤ 1) (hw : ∑ a, (w a)^2 ≤ 1)
    {Z h j l k u v : ℝ} (hZ : 2 ≤ Z)
    (hh : h ≤ 66/125) (hj : j ≤ 66/125)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hl' : l ≤ 21/160) (hk' : k ≤ 21/160)
    (hu : u = ∑ a, n a*m a) (hv : v = ∑ a, n a*w a) :
    (∑ a, (Z*n a - (h*n a-l*(m a-u*n a)) - (j*n a-k*(w a-v*n a)))^2)
      ≤ (Z-h-j)^2+2*l^2+2*k^2 := by
  let z := Z-h-j
  have ha := shear_bound hn hm (t:=2*l) (z:=z) (by positivity)
    (by unfold z; linarith) hu
  have hb := shear_bound hn hw (t:=2*k) (z:=z) (by positivity)
    (by unfold z; linarith) hv
  have e (a : Fin 3) :
      2*(Z*n a-(h*n a-l*(m a-u*n a))-(j*n a-k*(w a-v*n a)))^2 ≤
        (z*n a+2*l*(m a-u*n a))^2+(z*n a+2*k*(w a-v*n a))^2 := by
    unfold z
    linarith only [sq_nonneg (l*(m a-u*n a)-k*(w a-v*n a))]
  have hc := Finset.sum_le_sum (s:=Finset.univ) fun a _ => e a
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hc
  change _ ≤ z^2 + _ + _
  linarith only [ha,hb,hc]

/-- Two cyclic orientations pay for the difference from the transitive bound. -/
lemma triangle_count {a b d e f g c : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : a+b=c) (hy : d+e=c) (hz : f+g=c) :
    a*d + b*f + e*g ≤ c^2 := by
  have eq : c^3 = c*(a*d + b*f + e*g) + a*f*e + b*d*g := by
    rw [show b = c-a by linarith, show e = c-d by linarith, show g = c-f by linarith]
    ring
  apply le_of_mul_le_mul_left _ hc
  linarith only [eq, show 0 ≤ a*f*e by positivity, show 0 ≤ b*d*g by positivity]

lemma triangle_cost {a b d e f g c l k j : ℝ} (Z : ℝ)
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : a+b=c) (hy : d+e=c) (hz : f+g=c)
    (hl : 2*l^2 ≤ a*b) (hk : 2*k^2 ≤ d*e) (hj : 2*j^2 ≤ f*g) :
    ((Z-a-d)^2+2*l^2+2*k^2)+((Z-b-f)^2+2*l^2+2*j^2)+((Z-e-g)^2+2*k^2+2*j^2)
      ≤ 3*Z^2-6*c*Z+5*c^2 := by
  have ht := triangle_count hc ha hb hd he hf hg hx hy hz
  have hs : a+b+d+e+f+g=3*c := by linarith only [hx,hy,hz]
  linarith only [ht, hl, hk, hj, congrArg (fun r => Z*r) hs,
    congrArg (fun r => r^2) hx, congrArg (fun r => r^2) hy, congrArg (fun r => r^2) hz]

end

section
lemma soft_reserve {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : u ≤ 1) :
    let p := t*(1-t)
    let h := (66/125)*t+(3/10)*p*(2*t-1)
    let l := (21/10)*p^2
    let g := 66/125+(3/10)*(6*p-1)
    h-g*p + 4*t*l*u ≤ 1 := by
  intro p h l g
  have hh : h ≤ 66/125 := (radial_mass ht ht').2.1
  have hp : 0 ≤ p := mul_nonneg ht (by linarith)
  have hq : p ≤ 1/4 := by unfold p; linarith only [sq_nonneg (2*t-1)]
  have he : 0 ≤ g := by unfold g; linarith only [hp]
  have hm : t*p ≤ 1/6 := by
    unfold p
    linarith only [show 0 ≤ (3*t-2)^2*(3*t+1) by positivity]
  have hb : t*l ≤ 21/240 := by
    unfold l
    linarith only [mul_le_mul hm hq hp (by norm_num)]
  have hl : 0 ≤ l := by unfold l; positivity
  linarith only [hh,hb,mul_nonneg he hp,mul_le_mul_of_nonneg_left hu (mul_nonneg ht hl)]

lemma div_edge {r s D u : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : 0 < D)
    (he : D^2 ≤ (r+s)^2-2*r*s*(1+u)) :
    let t := r/(r+s)
    let p := t*(1-t)
    let h := (66/125)*t+(3/10)*p*(2*t-1)
    let j := (66/125)*(1-t)+(3/10)*p*(2*(1-t)-1)
    let l := (21/10)*p^2
    let g := 66/125+(3/10)*(6*p-1)
    (2*h+g*p+2*l*u)/r + (2*j+g*p+2*l*u)/s ≤ 2/D := by
  intro t p h j l g
  have hL := add_pos hr hs
  apply le_trans _ (field_slope hd hL)
  have eq : (2*h+g*p+2*l*u)/r + (2*j+g*p+2*l*u)/s =
      (5*(66/125)-3*(3/10)+14*(3/10)*(r*s/(r+s)^2)*(1+u))/(r+s) := by
    unfold h j g l p t
    field_simp
    ring
  rw [eq]
  apply div_le_div_of_nonneg_right _ hL.le
  field_simp
  linarith only [he]

end

-- Regularized radial and transverse derivatives
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma scaled_diff (A : E →L[ℝ] E3) {ε : ℝ} (he : 0 < ε)
    (v : Fin 3 → E) (ha : ∀ a, A (v a) = EuclideanSpace.single a 1) :
    let r := fun x => √(‖A x‖^2+ε)
    let n := fun (a : Fin 3) x => A x a / r x
    (∀ a, ContDiff ℝ 1 (n a)) ∧
    (∀ x a b, fderiv ℝ (n b) x (v a) =
      ((if b=a then 1 else 0)-n a x*n b x)/r x) ∧
    (∀ x, (∑ a, (n a x)^2) ≤ 1) := by
  intro r n
  have hr : ContDiff ℝ 1 r := rad_smooth he A
  have hp : ∀ x, 0 < r x := fun x => rp he _
  refine ⟨fun a => ((EuclideanSpace.proj a).comp A).contDiff.div hr
    (fun x => (hp x).ne'),?_,?_⟩
  · intro x a b
    let W : E →L[ℝ] ℝ := (EuclideanSpace.proj b).comp A
    change fderiv ℝ (fun y => W y / r y) x (v a) = _
    have e : fderiv ℝ r x (v a) = n a x := rad_d1 he A x _ a (ha a)
    rw [fd_div W.contDiff hr hp, W.hasFDerivAt.fderiv, e]
    change (r x * A (v a) b - A x b * n a x) / (r x)^2 = _
    rw [ha, PiLp.single_apply]
    have h := hp x
    unfold n
    field_simp
  · intro x
    refine dir_unit (hp x) ?_
    unfold r
    rw [Real.sq_sqrt (pow2_pos he _).le]
    exact le_add_of_nonneg_right he.le

lemma scaled_zero (A : E →L[ℝ] E3) {ε : ℝ} (he : 0 < ε) {v : E} (ha : A v = 0)
    (x : E) (a : Fin 3) :
    fderiv ℝ (fun y => A y a / √(‖A y‖^2+ε)) x v = 0 := by
  let W : E →L[ℝ] ℝ := (EuclideanSpace.proj a).comp A
  change fderiv ℝ (fun y => W y / √(‖A y‖^2+ε)) x v = 0
  rw [fd_div W.contDiff (rad_smooth he A) (fun y => rp he _), W.hasFDerivAt.fderiv,
    rad_d he A, show W v = 0 by change A v a = 0; rw [ha]; rfl, ha]
  simp

lemma dot_diff {n m : Fin 3 → E → ℝ} (hn : ∀ a, ContDiff ℝ 1 (n a))
    (hm : ∀ a, ContDiff ℝ 1 (m a)) (x v : E) (a : Fin 3) {r : ℝ}
    (hd : ∀ b, fderiv ℝ (n b) x v = ((if b=a then 1 else 0)-n a x*n b x)/r)
    (hz : ∀ b, fderiv ℝ (m b) x v = 0) :
    fderiv ℝ (fun y => ∑ b, n b y*m b y) x v =
        (m a x-n a x*(∑ b, n b x*m b x))/r := by
  let F := fun b y => n b y*m b y
  have hh (b : Fin 3) : DifferentiableAt ℝ (F b) x :=
    ((hn b).mul (hm b)).differentiable one_ne_zero _
  rw [fderiv_fun_sum (A:=F) (fun b _ => hh b), sum_apply]
  have h (b) : fderiv ℝ (F b) x v =
      ((if b=a then m b x else 0)-n a x*(n b x*m b x))/r := by
    unfold F
    rw [fd_mul (hn b) (hm b), hd, hz]
    split <;> ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma profile_d {r s : E → ℝ} (hr : ContDiff ℝ 1 r) (hs : ContDiff ℝ 1 s)
    (hp : ∀ x, 0 < r x) (hq : ∀ x, 0 < s x) :
    let t := fun x => r x/(r x+s x)
    let p := fun x => t x*(1-t x)
    let h := fun x => (66/125)*t x+(3/10)*p x*(2*t x-1)
    let l := fun x => (21/10)*(p x)^2
    ContDiff ℝ 1 h ∧ ContDiff ℝ 1 l ∧
    ∀ x v, fderiv ℝ s x v = 0 →
      fderiv ℝ h x v = (66/125+(3/10)*(6*p x-1))*p x*fderiv ℝ r x v/r x ∧
      fderiv ℝ l x v = 2*l x*(1-2*t x)*fderiv ℝ r x v/r x := by
  intro t p h l
  have hL (x) : 0 < r x+s x := add_pos (hp x) (hq x)
  have ht : ContDiff ℝ 1 t := hr.div (hr.add hs) (fun x => (hL x).ne')
  have hm : ContDiff ℝ 1 (fun y => 1-t y) := contDiff_const.sub ht
  have hf : ContDiff ℝ 1 p := ht.mul hm
  have hg : ContDiff ℝ 1 (fun y => 2*t y-1) :=
    (contDiff_const.mul ht).sub contDiff_const
  have hc : ContDiff ℝ 1 (fun y => (3/10)*p y) := contDiff_const.mul hf
  refine ⟨(contDiff_const.mul ht).add (hc.mul hg),contDiff_const.mul (hf.pow 2),?_⟩
  intro x v hd
  have hr' := hp x
  have ht' : fderiv ℝ t x v = p x*fderiv ℝ r x v/r x := by
    have h1 := hL x
    unfold p t
    rw [fd_div hr (hr.add hs) hL, fd_add hr hs, hd]
    field_simp
    ring
  have hf' : fderiv ℝ p x v = (1-2*t x)*p x*fderiv ℝ r x v/r x := by
    change fderiv ℝ (fun y => t y*(1-t y)) x v = _
    rw [fd_mul ht hm, fd_sub contDiff_const ht, fderiv_const_apply, zero_apply, ht']
    ring
  constructor
  · unfold h
    rw [fd_add (contDiff_const.mul ht) (hc.mul hg), fd_mul hc hg,
      fd_sub (contDiff_const.mul ht) contDiff_const, fderiv_const_apply, zero_apply,
      fd_const ht, fd_const ht, fd_const hf, ht', hf']
    unfold p
    ring
  · unfold l
    rw [fd_const (hf.pow 2),fd_sq hf, hf']
    ring

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma transverse_div {n m : Fin 3 → E → ℝ} (hn : ∀ a, ContDiff ℝ 1 (n a))
    (hm : ∀ a, ContDiff ℝ 1 (m a))
    {h l u : E → ℝ} (hh : ContDiff ℝ 1 h) (hl : ContDiff ℝ 1 l) (hu : ContDiff ℝ 1 u)
    (x : E) (v : Fin 3 → E) {t b r : ℝ} (hr : 0 < r)
    (hx : u x = ∑ a, n a x*m a x)
    (hd : ∀ a, fderiv ℝ (n a) x (v a) = (1-n a x*n a x)/r)
    (hz : ∀ a, fderiv ℝ (m a) x (v a) = 0)
    (hw : ∀ a, fderiv ℝ u x (v a) = (m a x-n a x*u x)/r)
    (hi : ∀ a, fderiv ℝ h x (v a) = b*n a x/r)
    (hj : ∀ a, fderiv ℝ l x (v a) = 2*l x*(1-2*t)*n a x/r) :
    r*(∑ a, fderiv ℝ (fun y => h y*n a y-l y*(m a y-u y*n a y)) x (v a)) =
      2*h x+b+2*l x*u x+(1-∑ a, (n a x)^2)*(h x-b+4*t*l x*u x) := by
  have he (a : Fin 3) :
      r*fderiv ℝ (fun y => h y*n a y-l y*(m a y-u y*n a y)) x (v a) =
        (h x+l x*u x)+(b-h x-4*t*l x*u x)*(n a x)^2+
        ((4*t-1)*l x)*(n a x*m a x) := by
    have hc := (hm a).sub (hu.mul (hn a))
    rw [fd_sub (hh.mul (hn a)) (hl.mul hc), fd_mul hh (hn a), fd_mul hl hc,
      fd_sub (hm a) (hu.mul (hn a)), fd_mul hu (hn a), hd, hz, hw, hi, hj]
    field_simp
    ring
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hx]
  norm_num
  ring

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma single_edge (A B : E →L[ℝ] E3) (v : Fin 3 → E)
    (ha : ∀ a, A (v a) = EuclideanSpace.single a 1) (hb : ∀ a, B (v a) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : Fin 3 → E → ℝ, (∀ a, ContDiff ℝ 1 (H a)) ∧
    ∀ x, let r := √(‖A x‖^2+ε)
         let s := √(‖B x‖^2+ε)
         let n := fun (a : Fin 3) => A x a / r
         let m := fun (a : Fin 3) => B x a / s
         let u := ∑ a, n a*m a
         let t := r/(r+s)
         let p := t*(1-t)
         let h := (66/125)*t+(3/10)*p*(2*t-1)
         let l := (21/10)*p^2
         let g := 66/125+(3/10)*(6*p-1)
         (∀ a, H a x = h*n a-l*(m a-u*n a)) ∧
         (∑ a, fderiv ℝ (H a) x (v a)) ≤
          (2*h+g*p+2*l*u)/r+(1-∑ a, (n a)^2)/r := by
  let r := fun x => √(‖A x‖^2+ε)
  let s := fun x => √(‖B x‖^2+ε)
  let n := fun (a : Fin 3) x => A x a / r x
  let m := fun (a : Fin 3) x => B x a / s x
  let u := fun x => ∑ a, n a x*m a x
  let t := fun x => r x/(r x+s x)
  let p := fun x => t x*(1-t x)
  let h := fun x => (66/125)*t x+(3/10)*p x*(2*t x-1)
  let l := fun x => (21/10)*(p x)^2
  let g := fun x => 66/125+(3/10)*(6*p x-1)
  have hr : ContDiff ℝ 1 r := rad_smooth he A
  have hs : ContDiff ℝ 1 s := rad_smooth he B
  have hp : ∀ x, 0 < r x := fun x => rp he _
  have hq : ∀ x, 0 < s x := fun x => rp he _
  obtain ⟨hn,hd,hw⟩ := scaled_diff A he v ha
  have hm (a) : ContDiff ℝ 1 (m a) :=
    ((EuclideanSpace.proj a).comp B).contDiff.div hs (fun x => (hq x).ne')
  have hu : ContDiff ℝ 1 u := ContDiff.sum
    (f:=fun a y => n a y*m a y) (fun a _ => (hn a).mul (hm a))
  obtain ⟨hh,hl,hi⟩ := profile_d hr hs hp hq
  refine ⟨fun a y => h y*n a y-l y*(m a y-u y*n a y),
    fun a => (hh.mul (hn a)).sub (hl.mul ((hm a).sub (hu.mul (hn a)))),fun x => ⟨fun a => rfl, ?_⟩⟩
  have dm (a b) : fderiv ℝ (m b) x (v a) = 0 := scaled_zero B he (hb a) x b
  have ds (a) : fderiv ℝ s x (v a) = 0 := by
    unfold s
    rw [rad_d he B,hb]
    simp
  have w := transverse_div (n:=n) (m:=m) (h:=h) (l:=l) hn hm hh hl hu x v
    (t:=t x) (b:=g x*p x) (hp x) rfl
    (fun a => by have hh' := hd x a a; rw [if_pos rfl] at hh'; exact hh')
    (fun a => dm a a) (fun a => dot_diff hn hm x (v a) a (hd x a) (dm a))
    (fun a => (hi x _ (ds a)).1.trans (by rw [rad_d1 he A x (v a) a (ha a)]))
    (fun a => (hi x _ (ds a)).2.trans (by rw [rad_d1 he A x (v a) a (ha a)]))
  have hn' : (∑ a, (n a x)^2) ≤ 1 := hw x
  have hm' : (∑ a, (m a x)^2) ≤ 1 := by
    refine dir_unit (hq x) ?_
    unfold s
    rw [Real.sq_sqrt (pow2_pos he _).le]
    exact le_add_of_nonneg_right he.le
  have ht := div_nonneg (hp x).le (add_pos (hp x) (hq x)).le
  have ht' : t x ≤ 1 := (div_le_one (add_pos (hp x) (hq x))).2
    (le_add_of_nonneg_right (hq x).le)
  have he' : h x - g x*p x + 4*t x*l x*u x ≤ 1 :=
    soft_reserve ht ht' (dot_bound hn' hm')
  rw [← add_div]
  apply (le_div_iff₀ (hp x)).2
  rw [mul_comm,w]
  exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hn')) _

end

-- Coupling the screening fields at the ends of each edge
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma coupled_edges (A B : E →L[ℝ] E3) (v w : Fin 3 → E)
    (ha : ∀ a, A (v a) = EuclideanSpace.single a 1) (hb : ∀ a, B (v a) = 0)
    (hc : ∀ a, B (w a) = EuclideanSpace.single a 1) (hd : ∀ a, A (w a) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ H J : Fin 3 → E → ℝ, (∀ a, ContDiff ℝ 1 (H a)) ∧ (∀ a, ContDiff ℝ 1 (J a)) ∧
    ∀ x, A x ≠ B x →
      let r := √(‖A x‖^2+ε)
      let s := √(‖B x‖^2+ε)
      let n := fun (a : Fin 3) => A x a / r
      let m := fun (a : Fin 3) => B x a / s
      (∑ a, fderiv ℝ (H a) x (v a)) + (∑ a, fderiv ℝ (J a) x (w a)) ≤
        2/‖A x-B x‖+(1-∑ a, (n a)^2)/r+(1-∑ a, (m a)^2)/s ∧
      ∃ h j l : ℝ, 0 ≤ h ∧ 0 ≤ j ∧ h+j=66/125 ∧ 0 ≤ l ∧ l ≤ 21/160 ∧ 2*l^2 ≤ h*j ∧
        (∀ a, H a x = h*n a-l*(m a-(∑ b, n b*m b)*n a)) ∧
        (∀ a, J a x = j*m a-l*(n a-(∑ b, m b*n b)*m a)) := by
  obtain ⟨H,hH,eH⟩ := single_edge A B v ha hb he
  obtain ⟨J,hJ,eJ⟩ := single_edge B A w hc hd he
  refine ⟨H,J,hH,hJ,?_⟩
  intro x hne r s n m
  let t := r/(r+s)
  let p := t*(1-t)
  let h := (66/125)*t+(3/10)*p*(2*t-1)
  let j := (66/125)*(1-t)+(3/10)*p*(2*(1-t)-1)
  let l := (21/10)*p^2
  let g := 66/125+(3/10)*(6*p-1)
  let u := ∑ a, n a*m a
  have hr : 0 < r := rp he _
  have hs : 0 < s := rp he _
  have ht : 0 ≤ t := div_nonneg hr.le (add_pos hr hs).le
  have ht' : t ≤ 1 := (div_le_one (add_pos hr hs)).2 (le_add_of_nonneg_right hs.le)
  have hq : s/(s+r) = 1-t := by
    unfold t
    rw [add_comm s r]
    have hL := add_pos hr hs
    field_simp
    ring
  have hh := (eH x).1
  have e1 : (∑ a, fderiv ℝ (H a) x (v a)) ≤
      (2*h+g*p+2*l*u)/r+(1-∑ a, (n a)^2)/r := (eH x).2
  have e2 := eJ x
  change (let q := s/(s+r)
          let o := q*(1-q)
          let y := (66/125)*q+(3/10)*o*(2*q-1)
          let k := (21/10)*o^2
          let z := 66/125+(3/10)*(6*o-1)
          (∀ a, J a x = y*m a-k*(n a-(∑ b, m b*n b)*m a)) ∧
          (∑ a, fderiv ℝ (J a) x (w a)) ≤
           (2*y+z*o+2*k*(∑ b, m b*n b))/s+(1-∑ a, (m a)^2)/s) at e2
  rw [hq] at e2
  have ho : (1-t)*(1-(1-t)) = p := by unfold p; ring
  dsimp only at e2
  rw [ho] at e2
  constructor
  · have ha' : ‖A x‖^2 ≤ r^2 := by
      unfold r
      rw [Real.sq_sqrt (pow2_pos he _).le]
      exact le_add_of_nonneg_right he.le
    have hb' : ‖B x‖^2 ≤ s^2 := by
      unfold s
      rw [Real.sq_sqrt (pow2_pos he _).le]
      exact le_add_of_nonneg_right he.le
    have e : (dist (A x) (B x))^2 ≤ (r+s)^2-2*r*s*(1+u) := dir_dist hr hs ha' hb'
    have hw : (2*h+g*p+2*l*u)/r+(2*j+g*p+2*l*u)/s ≤ 2/dist (A x) (B x) :=
      div_edge hr hs (dist_pos.mpr hne) e
    rw [dist_eq_norm] at hw
    have ef : (∑ a, fderiv ℝ (J a) x (w a)) ≤
        (2*j+g*p+2*l*u)/s+(1-∑ a, (m a)^2)/s := by
      unfold u
      rw [dir_prod n m]
      exact e2.2
    linarith only [hw, e1, ef]
  · obtain ⟨h1,_,h2,h3,h4,h5,h6⟩ := radial_mass ht ht'
    exact ⟨h,j,l,h1,h2,h3,h4,h5,h6,hh,e2.1⟩

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma three_directions {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : Fin 3 → E) {q : Fin 3 → E → ℝ} (hq : ∀ a, ContDiff ℝ 1 (q a)) :
    let P := fun x => (∑ a, fderiv ℝ (q a) x (v a))-(∑ a, (q a x)^2)
    Integrable (fun x => P x*‖f x‖^2) ∧
      (∫ x, P x*‖f x‖^2) ≤ ∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2 := by
  intro P
  have hi (a : Fin 3) :
      Integrable (fun x => (fderiv ℝ (q a) x (v a)-(q a x)^2)*‖f x‖^2) :=
    mass_weight hf hc ((cont_grad (hq a) (v a)).sub ((hq a).continuous.pow 2))
  unfold P
  simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun a _ => hi a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hi a)]
  apply Finset.sum_le_sum
  intro a _
  rw [field_component hf hc (v a) (hq a)]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

lemma at_vertex {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E)
    (ha : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {H J : Fin 3 → E → ℝ} (hH : ∀ a, ContDiff ℝ 1 (H a))
    (hJ : ∀ a, ContDiff ℝ 1 (J a))
    {ε Z : ℝ} (he : 0 < ε) (hZ : 2 ≤ Z) :
    ∃ P : E → ℝ, Integrable (fun x => P x*‖f x‖^2) ∧
      (∫ x, P x*‖f x‖^2) ≤ (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) ∧
      ∀ x, let r := √(‖A x‖^2+ε)
           let n := fun (a : Fin 3) => A x a / r
           ∀ {m w : Fin 3 → ℝ} {h j l k : ℝ},
             (∑ a, (m a)^2) ≤ 1 → (∑ a, (w a)^2) ≤ 1 →
             h ≤ 66/125 → j ≤ 66/125 → 0 ≤ l → 0 ≤ k → l ≤ 21/160 → k ≤ 21/160 →
             (∀ a, H a x = h*n a-l*(m a-(∑ b, n b*m b)*n a)) →
             (∀ a, J a x = j*n a-k*(w a-(∑ b, n b*w b)*n a)) →
             2*Z/r+2*((1-∑ a, (n a)^2)/r) - (∑ a, fderiv ℝ (H a) x (v a)) -
               (∑ a, fderiv ℝ (J a) x (v a)) - ((Z-h-j)^2+2*l^2+2*k^2) ≤ P x := by
  let r := fun x => √(‖A x‖^2+ε)
  let n := fun (a : Fin 3) x => A x a / r x
  let q := fun a x => Z*n a x-H a x-J a x
  obtain ⟨hn,hd,hw⟩ := scaled_diff A he v ha
  have hq (a) : ContDiff ℝ 1 (q a) :=
    ((contDiff_const.mul (hn a)).sub (hH a)).sub (hJ a)
  have hP := three_directions hf hc v hq
  refine ⟨_,hP.1,hP.2,?_⟩
  intro x _ _ m w h j l k hm hw' hh hj hl hk hl' hk' ha' hb'
  have hnx : (∑ a, (n a x)^2) ≤ 1 := hw x
  have h1 : (∑ a, (q a x)^2) ≤ (Z-h-j)^2+2*l^2+2*k^2 := by
    unfold q
    simp_rw [ha',hb']
    exact double_shear hnx hm hw' hZ hh hj hl hk hl' hk' rfl rfl
  have h2 (a : Fin 3) : fderiv ℝ (q a) x (v a) =
      Z*((1-(n a x)^2)/r x)-fderiv ℝ (H a) x (v a)-fderiv ℝ (J a) x (v a) := by
    have dh : fderiv ℝ (n a) x (v a) = (1-n a x*n a x)/r x := by
      have hy := hd x a a
      rw [if_pos rfl] at hy
      exact hy
    unfold q
    rw [fd_sub ((contDiff_const.mul (hn a)).sub (hH a)) (hJ a),
      fd_sub (contDiff_const.mul (hn a)) (hH a), fd_const (hn a), dh, sq]
  refine sub_le_sub ?_ h1
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  refine sub_le_sub_right ?_ _
  have hr : 0 < r x := rp he _
  refine sub_le_sub_right ?_ _
  change 2*Z/r x+2*((1-∑ a, (n a x)^2)/r x) ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hZ (sub_nonneg.mpr hnx)]

end

-- Pointwise and integrated bounds for three electrons
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Screening all three repulsions. Pointwise comparison away from the diagonals. -/
lemma triple_point {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A B C : E →L[ℝ] E3) (v w y : Fin 3 → E)
    (ha : ∀ a, A (v a) = EuclideanSpace.single a 1)
    (hb : ∀ a, B (w a) = EuclideanSpace.single a 1)
    (hg : ∀ a, C (y a) = EuclideanSpace.single a 1)
    (hab : ∀ a, A (w a) = 0) (hac : ∀ a, A (y a) = 0)
    (hba : ∀ a, B (v a) = 0) (hbc : ∀ a, B (y a) = 0)
    (hca : ∀ a, C (v a) = 0) (hcb : ∀ a, C (w a) = 0)
    {ε Z : ℝ} (he : 0 < ε) (hZ : 2 ≤ Z) :
    ∃ P : E → ℝ, Integrable (fun x => P x*‖f x‖^2) ∧
      (∫ x, P x*‖f x‖^2) ≤ (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) +
        (∑ a, ∫ x, ‖fderiv ℝ f x (w a)‖^2) + (∑ a, ∫ x, ‖fderiv ℝ f x (y a)‖^2) ∧
      ∀ x, A x ≠ B x → A x ≠ C x → B x ≠ C x →
        2*Z*(1/√(‖A x‖^2+ε)+1/√(‖B x‖^2+ε)+1/√(‖C x‖^2+ε)) -
          2*(1/‖A x-B x‖+1/‖A x-C x‖+1/‖B x-C x‖) -
          (3*Z^2-6*(66/125)*Z+5*(66/125)^2) ≤ P x := by
  obtain ⟨H,J,cH,cJ,z1⟩ := coupled_edges A B v w ha hba hb hab he
  obtain ⟨L,K,cL,cK,z2⟩ := coupled_edges A C v y ha hca hg hac he
  obtain ⟨U,V,cU,cV,z3⟩ := coupled_edges B C w y hb hcb hg hbc he
  obtain ⟨P,hP,kP,pP⟩ := at_vertex hf hc A v ha cH cL he hZ
  obtain ⟨Q,hQ,kQ,pQ⟩ := at_vertex hf hc B w hb cJ cU he hZ
  obtain ⟨R,hR,kR,pR⟩ := at_vertex hf hc C y hg cK cV he hZ
  refine ⟨fun x => P x + Q x + R x, ?_, ?_, ?_⟩
  · simp_rw [add_mul]
    exact (hP.add hQ).add hR
  · simp_rw [add_mul]
    rw [integral_add (hP.fun_add hQ) hR, integral_add hP hQ]
    exact add_le_add (add_le_add kP kQ) kR
  intro x ab ac bc
  obtain ⟨e1,a,b,l,a0,b0,ab',l0,l1,l2,hH,hJ⟩ := z1 x ab
  obtain ⟨e2,d,e,k,d0,e0,de,k0,k1,k2,hL,hK⟩ := z2 x ac
  obtain ⟨e3,i,j,q,i0,j0,ij,q0,q1,q2,hU,hV⟩ := z3 x bc
  have hA := (scaled_diff A he v ha).2.2 x
  have hB := (scaled_diff B he w hb).2.2 x
  have hC := (scaled_diff C he y hg).2.2 x
  have h1 := pP x (h:=a) (j:=d) (l:=l) (k:=k) hB hC
    (by linarith only [ab',b0]) (by linarith only [de,e0]) l0 k0 l1 k1 hH hL
  have h2 := pQ x (h:=b) (j:=i) (l:=l) (k:=q) hA hC
    (by linarith only [ab',a0]) (by linarith only [ij,j0]) l0 q0 l1 q1 hJ hU
  have h3 := pR x (h:=e) (j:=j) (l:=k) (k:=q) hA hB
    (by linarith only [de,d0]) (by linarith only [ij,i0]) k0 q0 k1 q1 hK hV
  have ht := triangle_cost Z (by norm_num : (0:ℝ)<66/125)
    a0 b0 d0 e0 i0 j0 ab' de ij l2 k2 q2
  simp only [div_eq_mul_inv,one_mul] at h1 h2 h3 e1 e2 e3 ⊢
  linarith only [ht,h1,h2,h3,e1,e2,e3]

end

section
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma triangle_integral {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A B C : E →L[ℝ] E3) (v w y : Fin 3 → E)
    (ha : ∀ a, A (v a) = EuclideanSpace.single a 1)
    (hb : ∀ a, B (w a) = EuclideanSpace.single a 1)
    (hg : ∀ a, C (y a) = EuclideanSpace.single a 1)
    (hab : ∀ a, A (w a) = 0) (hac : ∀ a, A (y a) = 0)
    (hba : ∀ a, B (v a) = 0) (hbc : ∀ a, B (y a) = 0)
    (hca : ∀ a, C (v a) = 0) (hcb : ∀ a, C (w a) = 0)
    {Z : ℝ} (hZ : 2 ≤ Z) :
    2*Z*((∫ x, 1/‖A x‖*‖f x‖^2)+(∫ x, 1/‖B x‖*‖f x‖^2)+(∫ x, 1/‖C x‖*‖f x‖^2)) -
      2*((∫ x, 1/‖A x-B x‖*‖f x‖^2)+(∫ x, 1/‖A x-C x‖*‖f x‖^2)+
        (∫ x, 1/‖B x-C x‖*‖f x‖^2)) -
      (3*Z^2-6*(66/125)*Z+5*(66/125)^2)*(∫ x, ‖f x‖^2) ≤
      (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) +
        (∑ a, ∫ x, ‖fderiv ℝ f x (w a)‖^2) + (∑ a, ∫ x, ‖fderiv ℝ f x (y a)‖^2) := by
  have rab (a) : (A-B) (v a) = EuclideanSpace.single a 1 := by
    rw [sub_apply, ha, hba, sub_zero]
  have rac (a) : (A-C) (v a) = EuclideanSpace.single a 1 := by
    rw [sub_apply, ha, hca, sub_zero]
  have rbc (a) : (B-C) (w a) = EuclideanSpace.single a 1 := by
    rw [sub_apply, hb, hcb, sub_zero]
  have d : Integrable (fun x => 1/‖A x-B x‖*‖f x‖^2) :=
    (coulomb_limit hf hc (A-B) v rab).1
  have e : Integrable (fun x => 1/‖A x-C x‖*‖f x‖^2) :=
    (coulomb_limit hf hc (A-C) v rac).1
  have g : Integrable (fun x => 1/‖B x-C x‖*‖f x‖^2) :=
    (coulomb_limit hf hc (B-C) w rbc).1
  have lim := ((coulomb_limit hf hc A v ha).2.add
    (coulomb_limit hf hc B w hb).2).add (coulomb_limit hf hc C y hg).2
  apply le_of_tendsto (((tendsto_const_nhds.mul lim).sub tendsto_const_nhds).sub tendsto_const_nhds)
  refine Eventually.of_forall fun n => ?_
  let ε := 1/((n:ℝ)+1)
  have he : 0 < ε := ep n
  obtain ⟨P,hp,kp,lp⟩ := triple_point hf hc A B C v w y ha hb hg hab hac hba hbc hca hcb he hZ
  have h1 := smooth_radial hf hc A he
  have h2 := smooth_radial hf hc B he
  have h3 := smooth_radial hf hc C he
  have h4 := ((h1.fun_add h2).fun_add h3).const_mul (2*Z)
  have h5 := ((d.fun_add e).fun_add g).const_mul 2
  have h6 := (mass_int hf hc).const_mul (3*Z^2-6*(66/125)*Z+5*(66/125)^2)
  apply le_trans _ kp
  rw [← integral_add h1 h2, ← integral_add (h1.fun_add h2) h3,
    ← integral_add d e, ← integral_add (d.fun_add e) g,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h4 h5, ← integral_sub (h4.sub' h5) h6]
  apply integral_mono_ae ((h4.sub' h5).sub h6) hp
  filter_upwards [kernel_null (A-B) v rab,kernel_null (A-C) v rac,
    kernel_null (B-C) w rbc] with x hx hy hz
  have h := lp x (sub_ne_zero.mp (norm_pos_iff.mp hx))
    (sub_ne_zero.mp (norm_pos_iff.mp hy)) (sub_ne_zero.mp (norm_pos_iff.mp hz))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg ‖f x‖))
  exact le_of_eq (by simp only [Pi.sub_apply]; ring)

end

section
lemma triple_form {f : (Fin 3 → E3) → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {Z : ℝ} (hZ : 2 ≤ Z) :
    -(3*Z^2-6*(66/125)*Z+5*(66/125)^2)/2 * (∫ x, ‖f x‖^2) ≤
      (∫ x, (1/2:ℝ)*∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) +
      (∫ x, coulomb (fun _ : Fin 1 => Z) (fun _ => 0) x * ‖f x‖^2) := by
  have h := triangle_integral hf hc _ _ _ _ _ _ (radial_i (0:Fin 3)) (radial_i 1)
    (radial_i 2) (radial_j (by decide)) (radial_j (by decide))
    (radial_j (by decide)) (radial_j (by decide)) (radial_j (by decide))
    (radial_j (by decide)) hZ
  rw [kinetic_eval hf hc,atom_eval hf hc]
  simp only [Fin.sum_univ_three, dist_eq_norm, ContinuousLinearMap.proj_apply,
    show (0:Fin 3) < 1 by decide,show (0:Fin 3) < 2 by decide,show (1:Fin 3) < 2 by decide,
    show ¬ (1:Fin 3) < 0 by decide,show ¬ (2:Fin 3) < 0 by decide,show ¬ (2:Fin 3) < 1 by decide,
    lt_self_iff_false, if_true, if_false, integral_zero, add_zero,zero_add] at h ⊢
  linarith only [h]

/-- The estimate holds for any spin sectors, without using exchange. -/
lemma third_lower {Z : ℕ} (hZ : 2 ≤ Z) :
    -(3*(Z:ℝ)^2-6*(66/125)*Z+5*(66/125)^2)/2 ≤ atomEnergy 3 Z := by
  obtain ⟨φ,h,hp⟩ := has_trial 3
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,φ,h,hp,rfl⟩
  apply trial_bound
  intro ψ hψ _
  unfold normSq kinetic potential
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ =>
    triple_form (hψ.1 s).1 (hψ.1 s).2 (by exact_mod_cast hZ)

end

-- A direction estimate and the product angular moments
section
/-- The correction for short directions preserves the trace-free quadratic moment. -/
lemma chord_projection {n m P : Fin 3 → ℝ}
    (hn : ∑ a, (n a)^2 ≤ 1) (hm : ∑ a, (m a)^2 ≤ 1)
    (hP : ∑ a, (P a)^2 ≤ 1) :
    let u := ∑ a, n a*m a
    let ν := ∑ a, (n a)^2
    let μ := ∑ a, (m a)^2
    (∑ a, P a*(n a-m a))/2 ≤
      337/500-(2776275*u+925101*(u^2-ν*μ/3)+531441*u^3)/7962624 := by
  intro u ν μ
  let q := ∑ a, P a*(n a-m a)
  let v := √((1-u)/2)
  have hq : q^2 ≤ ν+μ-2*u := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P (fun a => n a-m a)
    refine h.trans ?_
    have hle := mul_le_mul_of_nonneg_right hP
      (show 0 ≤ ∑ a, (n a-m a)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [one_mul,dir_diff] at hle
    rw [dir_diff]
    exact hle
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have h1 : u ≤ 1 := dot_bound hn hm
  have h2 : -1 ≤ u := by
    have e := dot_bound hn (m:=fun a => -m a) (by simpa using hm)
    simp only [mul_neg, Finset.sum_neg_distrib] at e
    unfold u
    linarith
  have eq : u=1-2*v^2 := by
    unfold v
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-u)/2)]
    ring
  have hv1 : v ≤ 1 := by nlinarith only [h2,eq]
  have hn1 : ν ≤ 1 := hn
  have hm1 : μ ≤ 1 := hm
  have ha : q/2 ≤ v := by nlinarith only [hv,hq,hn1,hm1,eq]
  have hb : q/2 ≤ v-(1-ν*μ)/8 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2-v-q/2 by linarith),
      hq,eq,mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hm1)]
  change q/2 ≤ _
  linarith only [hb, cubic_chord hv eq, mul_le_mul hn1 hm1
    (show 0 ≤ μ from Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]

end

section
lemma trace_free (n m : Fin 3 → ℝ) :
    (∑ p : Fin 3 × Fin 3,
      (n p.1*n p.2 - if p.1=p.2 then (∑ a, (n a)^2)/3 else 0) *
      (m p.1*m p.2 - if p.1=p.2 then (∑ a, (m a)^2)/3 else 0)) =
    (∑ a, n a*m a)^2-(∑ a, (n a)^2)*(∑ a, (m a)^2)/3 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  norm_num [show (0:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 1 by decide]
  ring

lemma tensor_cube (n m : Fin 3 → ℝ) :
    (∑ p : Fin 3 × Fin 3 × Fin 3, (n p.1*n p.2.1*n p.2.2)*(m p.1*m p.2.1*m p.2.2)) =
    (∑ a, n a*m a)^3 := by
  simp only [Fintype.sum_prod_type]
  rw [pow_succ, sq, Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Positivity for a common real tensor observable on two independent copies. -/
lemma tensor_moment {ι : Type} [Fintype ι] {f : E3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (g : ι → E3 → ℝ) (hg : ∀ i, Continuous (g i)) :
    let F := fun x : Fin 2 → E3 => f (x 0)*f (x 1)
    let M := fun x : Fin 2 → E3 => ∑ i, g i (x 1)*g i (x 0)
    Integrable (fun x => M x*‖F x‖^2) ∧ 0 ≤ ∫ x, M x*‖F x‖^2 := by
  intro F M
  let G := fun i y => g i y*‖f y‖^2
  have hi (i) : Integrable (G i) := mass_weight hf hc (hg i)
  have he (x : Fin 2 → E3) : M x*‖F x‖^2 = ∑ i, G i (x 0)*G i (x 1) := by
    unfold M F
    rw [Finset.sum_mul,norm_mul,mul_pow]
    exact Finset.sum_congr rfl fun i _ => by unfold G; ring
  simp_rw [he]
  have h (i) := tensor_int (hi i) (hi i)
  refine ⟨integrable_finsetSum _ (fun i _ => h i),?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  exact Finset.sum_nonneg fun i _ => by rw [tensor_eval (G i) (G i)]; exact mul_self_nonneg _

end

section
/-- A uniform angular envelope for a product trial. No spherical symmetry is assumed. -/
lemma angular_mean {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {n : E3 → Fin 3 → ℝ} (hn : ∀ a, Continuous fun x => n x a)
    (hs : ∀ x, (∑ a, (n x a)^2) ≤ 1) :
    ∃ G : (Fin 2 → E3) → ℝ, Integrable G ∧
      (∫ x, G x) ≤ (337/500)*(∫ x, ‖f x‖^2)^2 ∧
      ∀ x : Fin 2 → E3, ∀ P : Fin 3 → ℝ, (∑ a, (P a)^2) ≤ 1 →
        (∑ a, P a*(n (x 1) a-n (x 0) a))/2 * ‖f (x 0)*f (x 1)‖^2 ≤ G x := by
  let F := fun x : Fin 2 → E3 => f (x 0)*f (x 1)
  let u := fun x : Fin 2 → E3 => ∑ a, n (x 1) a*n (x 0) a
  let d := fun x => ∑ a, (n x a)^2
  let q := fun x : Fin 2 → E3 => (u x)^2-d (x 1)*d (x 0)/3
  let w := fun x : Fin 2 → E3 => (u x)^3
  let h := fun (p : Fin 3 × Fin 3) (x : E3) =>
    n x p.1*n x p.2-(if p.1=p.2 then d x/3 else 0)
  have hd : Continuous d := continuous_finsetSum _ fun i _ => (hn i).pow 2
  have hh (p) : Continuous (h p) := by
    unfold h
    apply ((hn p.1).mul (hn p.2)).sub
    by_cases e : p.1=p.2
    · simp only [if_pos e]
      exact hd.div_const _
    · simp only [if_neg e]; exact continuous_const
  have hm := tensor_moment hf hc (fun a x => n x a) hn
  have ht := tensor_moment hf hc h hh
  have hw := tensor_moment hf hc (fun (p : Fin 3 × Fin 3 × Fin 3) x =>
      n x p.1*n x p.2.1*n x p.2.2)
    (fun p => ((hn p.1).mul (hn p.2.1)).mul (hn p.2.2))
  dsimp only [h,d] at ht
  simp_rw [trace_free] at ht
  dsimp only at hw
  simp_rw [tensor_cube] at hw
  let a := (2776275/7962624:ℝ)
  let b := (925101/7962624:ℝ)
  let c := (531441/7962624:ℝ)
  have h1 : Integrable (fun x => u x*‖F x‖^2) := hm.1
  have h2 : Integrable (fun x => q x*‖F x‖^2) := ht.1
  have h3 : Integrable (fun x => w x*‖F x‖^2) := hw.1
  have h0 := (mass_int (tensor_smooth hf) (tensor_support hc)).const_mul (337/500)
  have e : (∫ x, ‖F x‖^2) = (∫ x, ‖f x‖^2)^2 := by
    simp_rw [F,norm_mul, mul_pow]
    rw [tensor_eval (fun x => ‖f x‖^2) (fun x => ‖f x‖^2), sq (∫ x, ‖f x‖^2)]
  refine ⟨fun x => (337/500)*‖F x‖^2 - a*(u x*‖F x‖^2) - b*(q x*‖F x‖^2) -
    c*(w x*‖F x‖^2), ((h0.sub (h1.const_mul a)).sub (h2.const_mul b)).sub
      (h3.const_mul c),?_,?_⟩
  · rw [integral_sub ((h0.sub' (h1.const_mul a)).sub' (h2.const_mul b)) (h3.const_mul c),
      integral_sub (h0.sub' (h1.const_mul a)) (h2.const_mul b), integral_sub h0 (h1.const_mul a),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e]
    refine (sub_le_self _ (mul_nonneg (by unfold c; norm_num) hw.2)).trans ?_
    refine (sub_le_self _ (mul_nonneg (by unfold b; norm_num) ht.2)).trans ?_
    exact sub_le_self _ (mul_nonneg (by unfold a; norm_num) hm.2)
  · intro x P hP
    have hx : (∑ i, P i*(n (x 1) i-n (x 0) i))/2 ≤
        337/500-(2776275*u x+925101*q x+531441*w x)/7962624 :=
      chord_projection (hs _) (hs _) hP
    refine (mul_le_mul_of_nonneg_right hx (sq_nonneg ‖F x‖)).trans ?_
    unfold a b c
    exact le_of_eq (by ring)

end

-- Relative derivatives with a displaced test field
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma kato_remainder {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    2*t*(∫ x, (1 / √(‖A x‖^2 + ε)) * ‖f x‖^2) - t^2 * (∫ x, ‖f x‖^2) ≤
      (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) -
      (∑ a, ∫ x, ‖(t / √(‖A x‖^2+ε) * A x a) • f x + fderiv ℝ f x (v a)‖^2) := by
  let r := fun x => √(‖A x‖^2 + ε)
  have hr : ContDiff ℝ 1 r := rad_smooth he A
  have hp : ∀ x, 0 < r x := fun x => rp he _
  let g := fun x => t / r x
  have hg : ContDiff ℝ 1 g := contDiff_const.div hr fun x => (hp x).ne'
  have hd (x : E) (a : Fin 3) : fderiv ℝ g x (v a) = -t / (r x)^3 * A x a := by
    rw [frac_d hr hp, show fderiv ℝ r x (v a) = A x a / r x from rad_d1 he A x _ a (hv a)]
    have h := hp x
    field_simp
  obtain ⟨hi, hpv⟩ := radial_identity hf hc A v hv (dg := fun x => -t / (r x)^3) hg hd
  have h1 := (smooth_radial hf hc A he).const_mul (2*t)
  have h2 := (mass_int hf hc).const_mul (t^2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2]
  refine (integral_mono (h1.sub h2) hi ?_).trans hpv.le
  intro x
  change 2*t*((1/r x)*‖f x‖^2) - t^2*‖f x‖^2 ≤ _
  rw [← mul_assoc, ← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : ‖A x‖^2 ≤ (r x)^2 := by
    dsimp [r]
    rw [Real.sq_sqrt (pow2_pos he _).le]
    exact le_add_of_nonneg_right he.le
  exact simple_field_bound (hp x) h ht

lemma with_grad_int {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {u : E → ℝ} (hu : Continuous u) (v : E) :
    Integrable (fun x => ‖u x • f x + fderiv ℝ f x v‖^2) :=
  (((hu.smul hf.continuous).add (cont_grad hf v)).norm.pow 2).integrable_of_hasCompactSupport
    (compact_sq ((hc.smul_left (f:=u)).add (compact_grad hc v)))

lemma shift_square (a b : ℝ) (f g : ℂ) :
    ‖g‖^2 - ‖a • f+g‖^2 ≤ ‖b • f+g‖^2 + 2*a*b*‖f‖^2 := by
  have h := sq_nonneg ‖(a+b) • f+g‖
  simp only [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at h ⊢
  linarith only [h]

lemma cost_shift (hf : E → ℂ) (x : E) (v : Fin 3 → E) (q p : Fin 3 → ℝ) :
    (∑ a, ‖fderiv ℝ hf x (v a)‖^2) -
      (∑ a, ‖q a • hf x + fderiv ℝ hf x (v a)‖^2) ≤
    (∑ a, ‖p a • hf x + fderiv ℝ hf x (v a)‖^2) +
      2*(∑ a, q a*p a)*‖hf x‖^2 := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [← mul_assoc 2]
    exact shift_square _ _ _ _

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma shift_integral {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : Fin 3 → E) {q p : Fin 3 → E → ℝ}
    (hq : ∀ a, Continuous (q a)) (hp : ∀ a, Continuous (p a))
    {G : E → ℝ} (hg : Integrable G)
    (hb : ∀ x, 2*(∑ a, q a x*p a x)*‖f x‖^2 ≤ G x) :
    (∑ a, ∫ x, ‖fderiv ℝ f x (v a)‖^2) -
      (∑ a, ∫ x, ‖q a x • f x + fderiv ℝ f x (v a)‖^2) ≤
    (∑ a, ∫ x, ‖p a x • f x + fderiv ℝ f x (v a)‖^2) + ∫ x, G x := by
  have h1 (a) := grad_int hf hc (v a)
  have h2 (a) := with_grad_int hf hc (hq a) (v a)
  have h3 (a) := with_grad_int hf hc (hp a) (v a)
  have ha := integrable_finsetSum Finset.univ fun a _ => h1 a
  have hq' := integrable_finsetSum Finset.univ fun a _ => h2 a
  have hp' := integrable_finsetSum Finset.univ fun a _ => h3 a
  rw [← integral_finsetSum _ (fun a _ => h1 a), ← integral_finsetSum _ (fun a _ => h2 a),
    ← integral_finsetSum _ (fun a _ => h3 a), ← integral_sub ha hq', ← integral_add hp' hg]
  apply integral_mono (ha.sub hq') (hp'.add hg)
  intro x
  exact (cost_shift f x v (fun a => q a x) (fun a => p a x)).trans
    (add_le_add le_rfl (hb x))

/-- A relative derivative tested against a smooth field displaced by p. -/
lemma shifted_coulomb {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (A : E →L[ℝ] E3) (v : Fin 3 → E)
    (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {p : Fin 3 → E → ℝ} (hp : ∀ a, Continuous (p a))
    {G : E → ℝ} (hg : Integrable G)
    (hb : ∀ x, ∀ P : Fin 3 → ℝ, (∑ a, (P a)^2) ≤ 1 →
      (∑ a, P a*p a x)*‖f x‖^2 ≤ G x)
    {t : ℝ} (ht : 0 < t) :
    2*t*(∫ x, 1/‖A x‖ * ‖f x‖^2) - t^2*(∫ x, ‖f x‖^2) ≤
      (∑ a, ∫ x, ‖p a x • f x + fderiv ℝ f x (v a)‖^2) + 2*t*(∫ x, G x) := by
  have lim := (coulomb_limit hf hc A v hv).2
  apply le_of_tendsto ((tendsto_const_nhds.mul lim).sub tendsto_const_nhds)
  refine Filter.Eventually.of_forall fun n => ?_
  let ε := 1/((n:ℝ)+1)
  have he : 0 < ε := ep n
  let q := fun a x => t / √(‖A x‖^2+ε) * A x a
  have hq (a) : Continuous (q a) :=
    (continuous_const.div (rad_smooth he A).continuous
      (fun x => (rp he (A x)).ne')).mul ((EuclideanSpace.proj a).comp A).continuous
  refine (kato_remainder hf hc A v hv ht.le he).trans ?_
  rw [← integral_const_mul]
  apply shift_integral hf hc v hq hp (hg.const_mul (2*t))
  intro x
  have h := hb x _ ((scaled_diff A he v hv).2.2 x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t))
  have hq' (a) : q a x*p a x = t*(A x a / √(‖A x‖^2+ε)*p a x) := by unfold q; ring
  simp_rw [hq']
  rw [← Finset.mul_sum]
  exact le_of_eq (by ring)

end

section
lemma displaced_split {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (a : Fin 3) {u : E3 → ℝ} (hu : Continuous u) :
    let v := EuclideanSpace.single a (1:ℝ)
    let y : Fin 2 → E3 := (1/2:ℝ) • (Pi.single 1 v - Pi.single 0 v)
    let F := fun x : Fin 2 → E3 => f (x 0)*f (x 1)
    (∫ x, ‖((u (x 1) - u (x 0))/2) • F x + fderiv ℝ F x y‖^2) ≤
      (1/2:ℝ)*(∫ x, ‖u x • f x + fderiv ℝ f x v‖^2)*(∫ x, ‖f x‖^2) := by
  intro v y F
  let g := fun x => u x • f x + fderiv ℝ f x v
  have hg : Continuous g := (hu.smul hf.continuous).add (cont_grad hf v)
  have hgc : HasCompactSupport g :=
    (hc.smul_left (f:=u)).add (compact_grad hc v)
  have eq (x : Fin 2 → E3) : fderiv ℝ F x y =
      (1/2:ℝ) • (f (x 0)*fderiv ℝ f (x 1) v - f (x 1)*fderiv ℝ f (x 0) v) := by
    unfold F y
    rw [map_smul, map_sub, tensor_d hf, tensor_d hf]
    simp
  have e (x : Fin 2 → E3) : ((u (x 1)-u (x 0))/2) • F x + fderiv ℝ F x y =
      (1/2:ℝ) • (f (x 0)*g (x 1)-f (x 1)*g (x 0)) := by
    rw [eq]
    simp only [F,g, Complex.real_smul]
    push_cast
    ring
  simp_rw [e]
  exact split_integral hf hc hg hgc

end

section
lemma angle_trial {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t)
    {ε : ℝ} (he : 0 < ε) :
    2*t*(∫ x : Fin 2 → E3, 1/dist (x 0) (x 1) * ‖f (x 0)*f (x 1)‖^2) -
      t^2*(∫ x, ‖f x‖^2)^2 ≤
    (1/2:ℝ)*(∑ a : Fin 3, ∫ x : E3, ‖(z / √(‖x‖^2 + ε) * x a) • f x +
      fderiv ℝ f x (EuclideanSpace.single a 1)‖^2)*(∫ x, ‖f x‖^2) +
      2*t*(z*((337/500)*(∫ x, ‖f x‖^2)^2)) := by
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
  let r := fun x : E3 => √(‖x‖^2+ε)
  let n := fun (x : E3) (a : Fin 3) => x a / r x
  let u := fun (a : Fin 3) (x : E3) => z / r x * x a
  let p := fun (a : Fin 3) (x : Fin 2 → E3) => (u a (x 1)-u a (x 0))/2
  have hr : Continuous r := (rad_smooth he (ContinuousLinearMap.id ℝ E3)).continuous
  have hr' : ∀ x, 0 < r x := fun x => rp he _
  have hn (a : Fin 3) : Continuous (fun x => n x a) :=
    (EuclideanSpace.proj a).continuous.div hr (fun x => (hr' x).ne')
  have hu (a) : Continuous (u a) :=
    (continuous_const.div hr (fun x => (hr' x).ne')).mul (EuclideanSpace.proj a).continuous
  have hp (a) : Continuous (p a) :=
    (((hu a).comp (continuous_apply 1)).sub ((hu a).comp (continuous_apply 0))).div_const 2
  have hs (x : E3) : (∑ a, (n x a)^2) ≤ 1 := by
    apply dir_unit (hr' x)
    unfold r
    rw [Real.sq_sqrt (pow2_pos he _).le]
    exact le_add_of_nonneg_right he.le
  obtain ⟨G,hG,hG',hG''⟩ := angular_mean hf hc hn hs
  have hb (x : Fin 2 → E3) (P : Fin 3 → ℝ) (hP : (∑ a, (P a)^2) ≤ 1) :
      (∑ a, P a*p a x)*‖f (x 0)*f (x 1)‖^2 ≤ z*G x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hG'' x P hP) hz.le)
    have e (a) : P a*p a x = (z/2)*(P a*(n (x 1) a-n (x 0) a)) := by
      unfold p u n
      ring
    simp_rw [e]
    rw [← Finset.mul_sum]
    exact le_of_eq (by ring)
  have h := shifted_coulomb (tensor_smooth hf) (tensor_support hc) A y hy hp
    (hG.const_mul z) hb ht
  have eq (x : Fin 2 → E3) : ‖A x‖ = dist (x 0) (x 1) := by
    rw [dist_comm, dist_eq_norm]
    rfl
  have e : (∫ x : Fin 2 → E3, ‖f (x 0) * f (x 1)‖^2) = (∫ x, ‖f x‖^2)^2 := by
    simp_rw [norm_mul, mul_pow]
    rw [tensor_eval (fun x => ‖f x‖^2) (fun x => ‖f x‖^2), sq (∫ x, ‖f x‖^2)]
  simp_rw [eq,e] at h
  rw [integral_const_mul] at h
  refine h.trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG' hz.le) (by positivity)))
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => displaced_split hf hc a (hu a)

end

-- Pass to the Coulomb limit and choose the trial charge
section
lemma angle_variation {E Z z t m K U W : ℝ} (ht : 0 < t) (hm : 0 < m)
    (he : E*m^2 ≤ (K-2*Z*U)*m + W)
    (hw : 2*t*W - t^2*m^2 ≤
      (1/2)*(K-(2*z*U-z^2*m))*m + 2*t*(z*((337/500)*m^2))) :
    let A := 1 + 1/(4*t)
    let Y := Z+z/(4*t)
    (E-t/2-z*(337/500)-z^2/(4*t))/A * m ≤ K - 2*(Y/A)*U := by
  intro A Y
  have hA : 0 < A := by unfold A; positivity
  have hc : W ≤ 1/(4*t)*(K-(2*z*U-z^2*m))*m + t/2*m^2 + z*((337/500)*m^2) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*t by positivity)
    have eq : 2*t*(1/(4*t)*(K-(2*z*U-z^2*m))*m + t/2*m^2 + z*((337/500)*m^2)) =
        (1/2)*(K-(2*z*U-z^2*m))*m + t^2*m^2 + 2*t*(z*((337/500)*m^2)) := by
      field_simp
      ring
    rw [eq]
    linarith only [hw]
  apply le_of_mul_le_mul_left _ hA
  apply le_of_mul_le_mul_right _ hm
  rw [show A*((E-t/2-z*(337/500)-z^2/(4*t))/A*m) =
      (E-t/2-z*(337/500)-z^2/(4*t))*m by field_simp,
    show A*(K-2*(Y/A)*U) = A*K-2*Y*U by field_simp]
  unfold A Y
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc,he]

lemma angle_threshold {E Z z t : ℝ} (hz : z=Z-337/1000)
    (ht : 0 < t) (he : t=E+z^2) :
    let A := 1 + 1/(4*t)
    let Y := Z+z/(4*t)
    (-(Y/A)^2) < (E-t/2-z*(337/500)-z^2/(4*t))/A := by
  intro A Y
  have hA : 0 < A := by unfold A; positivity
  apply (lt_div_iff₀ hA).mpr
  have h1 : -(Y/A)^2*A ≤ z^2*A-2*z*Y := by
    have h2 : 0 ≤ (Y/A-z)^2*A := mul_nonneg (sq_nonneg _) hA.le
    have eq : (Y/A)*A=Y := div_mul_cancel₀ _ hA.ne'
    linarith only [h2, congrArg (fun a => z*a) eq]
  apply h1.trans_lt
  have eq := congrArg (fun b => z*b) hz
  unfold A Y
  simp only [div_eq_mul_inv]
  linarith only [eq,he,ht]

end

section
open Filter

lemma angle_repulsion {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    2*t*(∫ x : Fin 2 → E3, 1/dist (x 0) (x 1) * ‖f (x 0)*f (x 1)‖^2) -
      t^2*(∫ x, ‖f x‖^2)^2 ≤
    (1/2:ℝ)*((∑ a : Fin 3, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖^2) -
      (2*z*(∫ x, 1/‖x‖*‖f x‖^2)-z^2*(∫ x, ‖f x‖^2)))*(∫ x, ‖f x‖^2) +
      2*t*(z*((337/500)*(∫ x, ‖f x‖^2)^2)) := by
  let v := fun a : Fin 3 => EuclideanSpace.single a (1:ℝ)
  let A := ContinuousLinearMap.id ℝ E3
  have hv : ∀ a, A (v a) = EuclideanSpace.single a 1 := fun _ => rfl
  have lim := (coulomb_limit hf hc A v hv).2
  apply ge_of_tendsto (((tendsto_const_nhds.mul (tendsto_const_nhds.sub
    ((tendsto_const_nhds.mul lim).sub tendsto_const_nhds))).mul tendsto_const_nhds).add
      tendsto_const_nhds)
  refine Eventually.of_forall fun n => ?_
  refine (angle_trial hf hc hz ht (ep n)).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_sub_comm.mp (kato_remainder hf hc A v hv hz.le (ep n)))
      (by norm_num)) (integral_nonneg fun _ => sq_nonneg _)

end

section
/-- Upper bound from a product singlet. The one-body trial is chosen after fixing t. -/
lemma second_upper {Z : ℕ} (hZ : 2 ≤ Z) :
    atomEnergy 2 Z ≤ -((Z:ℝ)-337/1000)^2 := by
  by_contra! h
  let z := (Z:ℝ)-337/1000
  have hz : 0 < z := by
    have hx : 2 ≤ (Z:ℝ) := by exact_mod_cast hZ
    unfold z
    linarith
  let t := atomEnergy 2 Z + z^2
  have ht : 0 < t := by unfold t z; linarith only [h]
  let A := 1 + 1/(4*t)
  let Y := (Z:ℝ)+z/(4*t)
  have hA : 0 < A := by unfold A; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hL : -(Y/A)^2 < (atomEnergy 2 Z-t/2-z*(337/500)-z^2/(4*t))/A :=
    angle_threshold rfl ht rfl
  let v := fun a : Fin 3 => EuclideanSpace.single a (1:ℝ)
  obtain ⟨f,hf,hc,hn,hlt⟩ := donor_trial (E:=E3) (ContinuousLinearMap.id ℝ E3)
    (fun _ => rfl) v (fun _ => rfl) (div_pos hY hA) hL
  have hm : 0 < ∫ x, ‖f x‖^2 :=
    integral_pos_of_integrable_nonneg_nonzero (hf.continuous.norm.pow 2) (mass_int hf hc)
      (fun _ => sq_nonneg _) (x:=0) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  exact not_le_of_gt hlt (angle_variation ht hm (two_trial hf hc Z) (angle_repulsion hf hc hz ht))

/-- Strict convexity at N = 2 with an explicit positive gap, including Z = 2. -/
theorem strict_two {Z : ℕ} (hZ : 2 ≤ Z) :
    0 < 1089/500000 + (59/250)*((Z:ℝ)-2) ∧
    1089/500000 + (59/250)*((Z:ℝ)-2) ≤
      atomEnergy 1 Z + atomEnergy 3 Z - 2*atomEnergy 2 Z := by
  obtain ⟨eq,h⟩ := energy_arithmetic (by exact_mod_cast hZ : 2 ≤ (Z:ℝ))
  rw [one_atom (by omega : 0 < Z)]
  exact ⟨h,by linarith only [eq, third_lower hZ, second_upper hZ]⟩

end

theorem main : H1 → H2 → H3 → OMA.R_atomic_ionization_energies_convexity_R1.H2 := by
  intro h1 h2 h3 Z N _ hn hz
  rcases (show N=2 ∨ N=3 ∨ 4 ≤ N by omega) with rfl|rfl|h
  · change 2*atomEnergy 2 Z ≤ atomEnergy 1 Z + atomEnergy 3 Z
    obtain ⟨a,b⟩ := strict_two hz
    linarith only [a,b]
  · change 2*atomEnergy 3 Z ≤ atomEnergy 2 Z + atomEnergy 4 Z
    rcases eq_or_lt_of_le hz with h|h
    · subst Z
      exact h1
    · exact h2 Z h
  · exact h3 Z N h hz

end OMA.R_atomic_ionization_energies_convexity_R1_H2_R1
