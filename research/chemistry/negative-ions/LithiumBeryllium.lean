import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R1
import Mathlib

/-!
Three of the five Li and Be comparisons, by @bigdog69-lab with OpenAI Codex (GPT-6).

We prove that adding the sixth electron of lithium, or the seventh or eighth
electron of beryllium, cannot lower the energy. H1 and H2 are exactly the
remaining two comparisons, one per element. All arguments below use the
compact spin trial space in the statement.

1. The sixth and eighth comparisons use the deletion argument of our H4 file
   (commit ac56e89e363513b1a7855c81de940fd770f96036) with a different kernel.
   Its diagonal cost per end is 59/120. The pair residual reduces to a
   quintic and two nonnegative terms. This covers 5 ≤ n and 5 Z ≤ 3 n.
2. For the seventh, divide the trial by the square root of S = ∑ rᵢ² + 17/100.
   Omit particle i with weight rᵢ². This leaves the constant weight available
   for a one-particle estimate and also uses the negative threshold energy.
   Four positive kernels have diagonal cost 61/96. They pay for 2947/1000
   in the summed pair estimate after including the derivative of the weight.
   The threshold contributes at least (17/100)(67/5). The total exceeds 261/50.
3. The one-particle estimate charges 11/25 per electron plus 107/100 per
   occupied orbital. We exhibit a single radial orbital, the reciprocal
   of 3+12r+32r²+64r³. Exact polynomial certificates give the two Riccati
   inequalities. The radial auxiliary field has a pole at 3/5, cancelled
   in the residual. Pauli bounds the occupation by two after summing the
   two spin classes. Thus the needed cost is 7(11/25)+2(107/100) = 261/50.

The physical comparisons have prior literature. Background includes
Benguria and Lieb, Nam (arXiv:2206.15393), Shelley and Tartakovsky
(hexagonmath.org/2611.00041), Shelley, Yang and Tartakovsky
(hexagonmath.org/2611.00325), and the FormalChem Collaboration on beryllium
(doi:10.5281/zenodo.25106413). No spectral hypothesis is imported.

The spherical, channel and orbital arguments adapt the charge-two proof
by @waltcf in PR 363348. Electron padding adapts @derek1403 as credited
below. We reuse our two-electron upper bound from our convexity file
(commit b801a0d171126b3c945300f61e310c041dbe7795). All proof code is included. The reduction format reserves top-level
definitions for H1 and H2, so intermediate functions are local lets.
-/

namespace OMA.R_atoms_bind_at_most_one_extra_electron_R1_H3_R1

open BigOperators MeasureTheory
open OMA.S_atoms_bind_at_most_one_extra_electron

/-- The remaining lithium endpoint. -/
def H1 : Prop := atomEnergy 4 3 ≤ atomEnergy 5 3

/-- The second excess electron at beryllium. -/
def H2 : Prop := atomEnergy 5 4 ≤ atomEnergy 6 4

-- Compact support and integration by parts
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

-- One-electron lower bound by a regularized radial vector field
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

end

section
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

-- Energy integrability and passage to the infimum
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

-- Fixing a spectator electron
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

end

-- Existence of nonzero trial states, including arbitrary particle count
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

-- Positive kernels and the beryllium pair certificate
section
open scoped RealInnerProductSpace

lemma cauchy_entry {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (x y : E3) :
    ⟪x, y⟫ / (r+s) =
    ⟪((r-a)/(r+a)) • x, ((s-a)/(s+a)) • y⟫ / (r+s)
      + 2*a*⟪(1/(r+a)) • x, (1/(s+a)) • y⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

lemma cauchy_gram {ι : Type} [DecidableEq ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (s : Finset ι) (x : ι → E3) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪x i, x j⟫ / (r i + r j) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    let u (j : ι) := ((r j-r i)/(r j+r i)) • x j
    let v (j : ι) := (1/(r j+r i)) • x j
    have ui : u i = 0 := by simp [u]
    have ex (j k : ι) : ⟪x j, x k⟫ / (r j+r k) =
        ⟪u j, u k⟫ / (r j+r k) + 2*r i*⟪v j, v k⟫ :=
      cauchy_entry (hr i) (hr j) (hr k) _ _
    simp_rw [ex, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply add_nonneg
    · simpa only [Finset.sum_insert hi, ui, inner_zero_left, inner_zero_right,
        zero_div, Finset.sum_const_zero, zero_add] using ih u
    · simp_rw [← inner_sum]
      rw [← sum_inner]
      have hu := hr i
      exact mul_nonneg (by positivity) real_inner_self_nonneg

end

section
/-- A Schur complement at one radius. The second term lowers the exponent. -/
lemma radius_entry {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (x y : ℝ) (k : ℕ) :
    x * y / (r+s)^(k+1) =
    ((r-a)/(r+a)*x) * ((s-a)/(s+a)*y) / (r+s)^(k+1)
      + 2*a*((x/(r+a)) * (y/(s+a)) / (r+s)^k) := by
  rw [pow_succ]
  field_simp
  ring

lemma radial_power_gram {ι : Type} [DecidableEq ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (k : ℕ) (s : Finset ι) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, x i * x j / (r i + r j)^k := by
  induction k generalizing s x with
  | zero =>
    simp only [pow_zero, div_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  | succ k ik =>
    induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      let u (j : ι) := (r j-r i)/(r j+r i)*x j
      let v (j : ι) := x j/(r j+r i)
      have ui : u i = 0 := by simp [u]
      have ex (j l : ι) : x j * x l / (r j+r l)^(k+1) =
          u j * u l / (r j+r l)^(k+1) + 2*r i*(v j * v l / (r j+r l)^k) :=
        radius_entry (hr i) (hr j) (hr l) _ _ _
      simp_rw [ex, Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_nonneg
      · simpa only [Finset.sum_insert hi, ui, zero_mul, mul_zero,
          zero_div, Finset.sum_const_zero, zero_add] using ih u
      · exact mul_nonneg (by have := hr i; positivity) (ik _ v)

lemma radial_tensor_gram {ι κ : Type} [DecidableEq ι] [Fintype κ] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (k : ℕ) (s : Finset ι) (x : ι → κ → ℝ)
    {K : ι → ι → ℝ} (h : ∀ i j, K i j = ∑ a, x i a * x j a) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, K i j / (r i + r j)^k := by
  simp_rw [h, Finset.sum_div]
  have he (i : ι) : (∑ j ∈ s, ∑ a, x i a*x j a/(r i + r j)^k) =
        ∑ a, ∑ j ∈ s, x i a*x j a/(r i + r j)^k := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun a _ => radial_power_gram r hr k s (fun i => x i a)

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

set_option maxHeartbeats 1000000 in
lemma trace_free_cube (n m : Fin 3 → ℝ) :
    (∑ p : Fin 3 × Fin 3 × Fin 3,
      (n p.1*n p.2.1*n p.2.2 - (∑ a, (n a)^2)/5*
          ((if p.1=p.2.1 then n p.2.2 else 0)+(if p.1=p.2.2 then n p.2.1 else 0)+
            (if p.2.1=p.2.2 then n p.1 else 0))) *
      (m p.1*m p.2.1*m p.2.2 - (∑ a, (m a)^2)/5*
          ((if p.1=p.2.1 then m p.2.2 else 0)+(if p.1=p.2.2 then m p.2.1 else 0)+
            (if p.2.1=p.2.2 then m p.1 else 0)))) =
    (∑ a, n a*m a)^3-3/5*(∑ a, n a*m a)*(∑ a, (n a)^2)*(∑ a, (m a)^2) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [show (0:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 1 by decide]
  ring

open scoped RealInnerProductSpace

lemma real_E3_tensor (x y : E3) : ⟪x,y⟫ = ∑ a, x a*y a := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

lemma real_E3_sq (x : E3) : ‖x‖^2 = ∑ a, (x a)^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

end

section
open scoped RealInnerProductSpace

variable {N : ℕ}

lemma augmented_dipole (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j, ‖x i‖*‖x j‖*⟪x i,x j⟫ / (‖x i‖+‖x j‖)^3 := by
  apply radial_tensor_gram _ hx 3 _ (fun i (a : Fin 3) => ‖x i‖ * x i a)
  intro i j
  rw [real_E3_tensor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma quadrupole (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j, (⟪x i,x j⟫^2 - ‖x i‖^2*‖x j‖^2/3) / (‖x i‖+‖x j‖)^3 := by
  apply radial_tensor_gram _ hx 3 _ (fun i (p : Fin 3 × Fin 3) =>
     x i p.1*x i p.2 - if p.1=p.2 then (∑ a, (x i a)^2)/3 else 0)
  intro i j
  rw [real_E3_tensor, real_E3_sq, real_E3_sq]
  exact (trace_free (x i) (x j)).symm

lemma octupole (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j, (⟪x i,x j⟫^3 - 3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2) / (‖x i‖+‖x j‖)^5 := by
  apply radial_tensor_gram _ hx 5 _ (fun i (p : Fin 3 × Fin 3 × Fin 3) =>
      (x i p.1*x i p.2.1*x i p.2.2 - (∑ a, (x i a)^2)/5*
          ((if p.1=p.2.1 then x i p.2.2 else 0)+(if p.1=p.2.2 then x i p.2.1 else 0)+
            (if p.2.1=p.2.2 then x i p.1 else 0))))
  intro i j
  rw [real_E3_tensor, real_E3_sq, real_E3_sq]
  exact (trace_free_cube (x i) (x j)).symm

end

section
open scoped RealInnerProductSpace

lemma pay_diagonal {N : ℕ} {b k c h : ℝ} (x : Fin N → E3)
    (g : Fin N → Fin N → ℝ) (dg : ∀ i, g i i = 2*h*‖x i‖)
    (hp : ∀ i j, i ≠ j → k*(‖x i‖+‖x j‖) + c +
       g i j ≤
       (‖x i‖^2+‖x j‖^2+2*b)/dist (x i) (x j)) (i j : Fin N) :
    k*(‖x i‖+‖x j‖) + c + g i j ≤
      (‖x i‖^2+b)*(1/dist (x i) (x j)) + (‖x j‖^2+b)*(1/dist (x j) (x i)) +
        if j = i then 2*(k+h)*‖x i‖ + c else 0 := by
  by_cases he : j = i
  · subst j
    rw [if_pos rfl, dist_self, div_zero, dg]
    linarith
  · rw [if_neg he, dist_comm (x j) (x i)]
    exact (hp i j (Ne.symm he)).trans_eq (by ring)

lemma sum_geom {N : ℕ} {b k c h : ℝ} (x : Fin N → E3)
    (g : Fin N → Fin N → ℝ) (dg : ∀ i, g i i = 2*h*‖x i‖)
    (hG : 0 ≤ ∑ i, ∑ j, g i j)
    (hp : ∀ i j, i ≠ j → k*(‖x i‖+‖x j‖) + c +
       g i j ≤
       (‖x i‖^2+‖x j‖^2+2*b)/dist (x i) (x j)) :
    (k*((N:ℝ)-1)-h)*(∑ i, ‖x i‖) + N*((N:ℝ)-1)*c/2 ≤
      ∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j) := by
  let w (i j : Fin N) := (‖x i‖^2+b)*(1/dist (x i) (x j))
  have hw : (∑ i, ∑ j, w i j) = ∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j) := by
    simp only [w, Finset.mul_sum]
  have hw' := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j => w j i)
  have hp' (i : Fin N) :
      k*((N:ℝ)*‖x i‖ + ∑ j, ‖x j‖) + N*c + (∑ j, g i j) ≤
        (∑ j, w i j) + (∑ j, w j i) + (2*(k+h)*‖x i‖ + c) := by
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pay_diagonal x g dg hp i j)
    simpa only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ← Finset.mul_sum] using z
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp' i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at z
  rw [hw',hw] at z
  linarith only [z,hG]

end

namespace BeSeven

open scoped RealInnerProductSpace

lemma harmonic_nonneg {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j,
        (1*(⟪x i,x j⟫/(‖x i‖+‖x j‖)) + 20/7*(‖x i‖*‖x j‖*⟪x i,x j⟫/(‖x i‖+‖x j‖)^3) +
         4*((⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3)/(‖x i‖+‖x j‖)^3) +
         45/7*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5)) := by
  have a := cauchy_gram _ hx Finset.univ x
  have b := augmented_dipole x hx
  have c := quadrupole x hx
  have d := octupole x hx
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) a)
    (mul_nonneg (by norm_num) b)) (mul_nonneg (by norm_num) c)) (mul_nonneg (by norm_num) d)

lemma harmonic_diag (x : E3) (hx : 0 < ‖x‖) :
    1*(⟪x,x⟫/(‖x‖+‖x‖)) + 20/7*(‖x‖*‖x‖*⟪x,x⟫/(‖x‖+‖x‖)^3) +
         4*((⟪x,x⟫^2-‖x‖^2*‖x‖^2/3)/(‖x‖+‖x‖)^3) +
         45/7*((⟪x,x⟫^3-3/5*⟪x,x⟫*‖x‖^2*‖x‖^2)/(‖x‖+‖x‖)^5) = 2*(61/96)*‖x‖ := by
  rw [real_inner_self_eq_norm_sq]
  field_simp
  ring

set_option maxHeartbeats 500000 in
lemma panel0_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 5/8) :
    0 ≤ 81000*t^7 - 222300*t^5 + 235800*t^3 - 2464*t^2 - 141925*t + 50400 := by
  have hb : 0 ≤ (5/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 3125 by norm_num)
  calc
    0 ≤ 4227858432*(5/8-t)^7 +
        22154051584*t*(5/8-t)^6 +
        44058542080*t^2*(5/8-t)^5 +
        40786165760*t^3*(5/8-t)^4 +
        17665228800*t^4*(5/8-t)^3 +
        3559965952*t^5*(5/8-t)^2 +
        305498624*t^6*(5/8-t) +
        10069640*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel0_1 {t : ℝ} (hlo : 5/8 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 81000*t^7 - 222300*t^5 + 235800*t^3 - 2464*t^2 - 141925*t + 50400 := by
  have ha : 0 ≤ t-5/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 251741000*(3/4-t)^7 +
        587131280*(t-5/8)*(3/4-t)^6 +
        174663328*(t-5/8)^2*(3/4-t)^5 +
        58194240*(t-5/8)^3*(3/4-t)^4 +
        1416529280*(t-5/8)^4*(3/4-t)^3 +
        2154945280*(t-5/8)^5*(3/4-t)^2 +
        1183198720*(t-5/8)^6*(3/4-t) +
        225942528*(t-5/8)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel0_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 7/8) :
    0 ≤ 81000*t^7 - 222300*t^5 + 235800*t^3 - 2464*t^2 - 141925*t + 50400 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (7/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 225942528*(7/8-t)^7 +
        1979996672*(t-3/4)*(7/8-t)^6 +
        6935732992*(t-3/4)^2*(7/8-t)^5 +
        12404908160*(t-3/4)^3*(7/8-t)^4 +
        12139791680*(t-3/4)^4*(7/8-t)^3 +
        6439107808*(t-3/4)^5*(7/8-t)^2 +
        1701592592*(t-3/4)^6*(7/8-t) +
        179128152*(t-3/4)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel0_3 {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 81000*t^7 - 222300*t^5 + 235800*t^3 - 2464*t^2 - 141925*t + 50400 := by
  have ha : 0 ≤ t-7/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 179128152*(1-t)^7 +
        806201536*(t-7/8)*(1-t)^6 +
        1066761472*(t-7/8)^2*(1-t)^5 +
        311613440*(t-7/8)^3*(1-t)^4 +
        907837440*(t-7/8)^4*(1-t)^3 +
        3259236352*(t-7/8)^5*(1-t)^2 +
        3294887936*(t-7/8)^6*(1-t) +
        1071644672*(t-7/8)^7 := by positivity
    _ = _ := by ring

lemma panel0 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 81000*t^7 - 222300*t^5 + 235800*t^3 - 2464*t^2 - 141925*t + 50400 := by
  rcases le_total t (5/8) with h0|h0
  · exact panel0_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact panel0_1 h0 h1
  rcases le_total t (7/8) with h2|h2
  · exact panel0_2 h1 h2
  exact panel0_3 h2 ht'

set_option maxHeartbeats 500000 in
lemma panel1_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 40500*t^7 - 152100*t^5 + 192850*t^3 + 14336*t^2 - 141925*t + 50400 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 6451200*(1/2-t)^7 +
        36075200*t*(1/2-t)^6 +
        81434752*t^2*(1/2-t)^5 +
        94923360*t^3*(1/2-t)^4 +
        61057920*t^4*(1/2-t)^3 +
        21719920*t^5*(1/2-t)^2 +
        4078560*t^6*(1/2-t) +
        344452*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel1_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 40500*t^7 - 152100*t^5 + 192850*t^3 + 14336*t^2 - 141925*t + 50400 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 344452*(1-t)^7 +
        743768*(t-1/2)*(1-t)^6 +
        1711168*(t-1/2)^2*(1-t)^5 +
        7874240*(t-1/2)^3*(1-t)^4 +
        15580320*(t-1/2)^4*(1-t)^3 +
        12926272*(t-1/2)^5*(1-t)^2 +
        4387648*(t-1/2)^6*(1-t) +
        519808*(t-1/2)^7 := by positivity
    _ = _ := by ring

lemma panel1 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 40500*t^7 - 152100*t^5 + 192850*t^3 + 14336*t^2 - 141925*t + 50400 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel1_0 ht h0
  exact panel1_1 h0 ht'

set_option maxHeartbeats 500000 in
lemma panel2_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 16200*t^7 - 93650*t^5 + 149900*t^3 + 31136*t^2 - 141925*t + 50400 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 6451200*(1/2-t)^7 +
        36075200*t*(1/2-t)^6 +
        81972352*t^2*(1/2-t)^5 +
        96924160*t^3*(1/2-t)^4 +
        63685120*t^4*(1/2-t)^3 +
        23206520*t^5*(1/2-t)^2 +
        4485360*t^6*(1/2-t) +
        404352*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel2_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 16200*t^7 - 93650*t^5 + 149900*t^3 + 31136*t^2 - 141925*t + 50400 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 404352*(1-t)^7 +
        1175568*(t-1/2)*(1-t)^6 +
        3347768*(t-1/2)^2*(1-t)^5 +
        12477040*(t-1/2)^3*(1-t)^4 +
        24483520*(t-1/2)^4*(1-t)^3 +
        22889472*(t-1/2)^5*(1-t)^2 +
        9834048*(t-1/2)^6*(1-t) +
        1543808*(t-1/2)^7 := by positivity
    _ = _ := by ring

lemma panel2 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 16200*t^7 - 93650*t^5 + 149900*t^3 + 31136*t^2 - 141925*t + 50400 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel2_0 ht h0
  exact panel2_1 h0 ht'

set_option maxHeartbeats 500000 in
lemma panel3_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 4050*t^7 - 46950*t^5 + 106950*t^3 + 47936*t^2 - 141925*t + 50400 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 6451200*(1/2-t)^7 +
        36075200*t*(1/2-t)^6 +
        82509952*t^2*(1/2-t)^5 +
        98924960*t^3*(1/2-t)^4 +
        66312320*t^4*(1/2-t)^3 +
        24646120*t^5*(1/2-t)^2 +
        4798160*t^6*(1/2-t) +
        429402*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel3_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 4050*t^7 - 46950*t^5 + 106950*t^3 + 47936*t^2 - 141925*t + 50400 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 429402*(1-t)^7 +
        1213468*(t-1/2)*(1-t)^6 +
        3137968*(t-1/2)^2*(1-t)^5 +
        12491840*(t-1/2)^3*(1-t)^4 +
        27030720*(t-1/2)^4*(1-t)^3 +
        28233472*(t-1/2)^5*(1-t)^2 +
        13955648*(t-1/2)^6*(1-t) +
        2619008*(t-1/2)^7 := by positivity
    _ = _ := by ring

lemma panel3 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 4050*t^7 - 46950*t^5 + 106950*t^3 + 47936*t^2 - 141925*t + 50400 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel3_0 ht h0
  exact panel3_1 h0 ht'

set_option maxHeartbeats 1500000 in
lemma radial_panel_0 {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ -9*t^7*u^3/224 + 27*t^7*u^2/56 - 135*t^7*u/112 + 45*t^7/56 - 235*t^5*u^2/672 + 117*t^5*u/56 - 247*t^5/112 - 859*t^3*u/672 + 131*t^3/56 + t^2*u/2 - 11*t^2/450 - 811*t/576 + 1/2 := by
  have h0 := panel0 ht ht'
  have h1 := panel1 ht ht'
  have h2 := panel2 ht ht'
  have h3 := panel3 ht ht'
  have hhi : 0 ≤ (1-u) := sub_nonneg.mpr hu'
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ (1/100800)*(81000*t^7 - 222300*t^5 + 235800*t^3 - 2464*t^2 - 141925*t + 50400)*(1-u)^3 +
        (1/33600)*(40500*t^7 - 152100*t^5 + 192850*t^3 + 14336*t^2 - 141925*t + 50400)*u*(1-u)^2 +
        (1/33600)*(16200*t^7 - 93650*t^5 + 149900*t^3 + 31136*t^2 - 141925*t + 50400)*u^2*(1-u) +
        (1/100800)*(4050*t^7 - 46950*t^5 + 106950*t^3 + 47936*t^2 - 141925*t + 50400)*u^3 := by positivity
    _ = _ := by ring

/- Dimensionless pair inequality. Here t=d/(r+s), u=(r-s)²/d²,
p=rs/(r+s)² and z is the normalized inner product. -/
set_option maxHeartbeats 600000 in
lemma angle_panel {t u p z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : p = (1-u*t^2)/4) (hz : z = (1-2*p-t^2)/2) :
    t * (445/576 + 11/450*t +
      (1*z + 20/7*(p*z) + 4*(z^2-p^2/3) + 45/7*(z^3-3/5*z*p^2))) ≤
      1-2*p := by
  have h := radial_panel_0 ht ht' hu hu'
  subst z p
  linarith only [h]

end BeSeven

-- The three-term kernel and weighted deletion for the sixth and eighth electrons
section
open scoped RealInnerProductSpace

lemma harmonic_nonneg {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j,
        (3/10*(⟪x i,x j⟫/(‖x i‖+‖x j‖)) + 5*(‖x i‖*‖x j‖*⟪x i,x j⟫/(‖x i‖+‖x j‖)^3) +
         5/2*((⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3)/(‖x i‖+‖x j‖)^3)) := by
  have a := cauchy_gram _ hx Finset.univ x
  have b := augmented_dipole x hx
  have c := quadrupole x hx
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) a)
    (mul_nonneg (by norm_num) b)) (mul_nonneg (by norm_num) c)

lemma harmonic_diag (x : E3) (hx : 0 < ‖x‖) :
    3/10*(⟪x,x⟫/(‖x‖+‖x‖)) + 5*(‖x‖*‖x‖*⟪x,x⟫/(‖x‖+‖x‖)^3) +
         5/2*((⟪x,x⟫^2-‖x‖^2*‖x‖^2/3)/(‖x‖+‖x‖)^3) = 2*(59/120)*‖x‖ := by
  rw [real_inner_self_eq_norm_sq]
  field_simp
  ring

end

-- Three intervals for the equal-radius residual and a pointwise comparison
section
set_option maxHeartbeats 500000 in
lemma at_equal_radii_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 5/8) :
    0 ≤ -625*t^5 + 1400*t^3 - 84*t^2 - 1190*t + 500 := by
  have hb : 0 ≤ (5/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 125 by norm_num)
  calc
    0 ≤ 655360*(5/8-t)^5 +
        2301952*t*(5/8-t)^4 +
        2611200*t^2*(5/8-t)^3 +
        1023488*t^3*(5/8-t)^2 +
        144384*t^4*(5/8-t) +
        7379*t^5 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma at_equal_radii_1 {t : ℝ} (hlo : 5/8 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -625*t^5 + 1400*t^3 - 84*t^2 - 1190*t + 500 := by
  have ha : 0 ≤ t-5/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 184475*(3/4-t)^5 +
        384930*(t-5/8)*(3/4-t)^4 +
        214712*(t-5/8)^2*(3/4-t)^3 +
        112656*(t-5/8)^3*(3/4-t)^2 +
        182896*(t-5/8)^4*(3/4-t) +
        83872*(t-5/8)^5 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma at_equal_radii_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -625*t^5 + 1400*t^3 - 84*t^2 - 1190*t + 500 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 2621*(1-t)^5 +
        27884*(t-3/4)*(1-t)^4 +
        112800*(t-3/4)^2*(1-t)^3 +
        163456*(t-3/4)^3*(1-t)^2 +
        77568*(t-3/4)^4*(1-t) +
        1024*(t-3/4)^5 := by positivity
    _ = _ := by ring

lemma at_equal_radii {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -625*t^5 + 1400*t^3 - 84*t^2 - 1190*t + 500 := by
  rcases le_total t (5/8) with h0|h0
  · exact at_equal_radii_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact at_equal_radii_1 h0 h1
  exact at_equal_radii_2 h1 ht'

lemma angle_panel {t u p z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u)
    (hp : p = (1-u*t^2)/4) (hz : z = (1-2*p-t^2)/2) :
    t * (419/600 + 21/250*t +
      (3/10*z + 5*(p*z) + 5/2*(z^2-p^2/3))) ≤ 1-2*p := by
  have h1 := at_equal_radii ht ht'
  have h2 : 0 ≤ u*t^2*(1/2-59*t/120) :=
    mul_nonneg (mul_nonneg hu (sq_nonneg _)) (by linarith only [ht'])
  have h3 : 0 ≤ u^2*t^5 := by positivity
  subst z p
  linarith only [h1,h2,h3]

lemma usable_offset {t : ℝ} {n Z : ℕ} (ht : 0 ≤ t)
    (hw : 5 ≤ n ∧ 5*Z ≤ 3*n) :
    ((Z:ℝ)+59/120)/n + 7/30*((Z:ℝ)/n)^2*t ≤ 419/600 + 21/250*t := by
  have hn : (5:ℝ) ≤ n := by exact_mod_cast hw.1
  have hz : (5:ℝ)*Z ≤ 3*n := by exact_mod_cast hw.2
  have nh : (0:ℝ) < n := by linarith
  have a : ((Z:ℝ)+59/120)/n ≤ 419/600 := by
    rw [div_le_iff₀ nh]
    linarith only [hz,hn]
  have b : (Z:ℝ)/n ≤ 3/5 := by rw [div_le_iff₀ nh];linarith only [hz]
  linarith only [a,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2) ht]

end

-- Restore the length scale and pay for the constant radial weight
section
lemma point_ratios {r s L X d : ℝ} (hr : 0 < L) (hd : 0 < d) (h : L = r+s)
    (hi : 2*X = r^2+s^2-d^2) :
    r*s/L^2=(1- (r-s)^2/d^2*(d/L)^2)/4 ∧
    X/L^2=(1-2*(r*s/L^2)-(d/L)^2)/2 ∧
    L^2*(1-2*(r*s/L^2))=r^2+s^2 := by
  subst L
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    linarith only [hi]
  · field_simp
    ring

lemma pair_scale {r s L X p z : ℝ} (hr : 0 < L)
    (hp : p=r*s/L^2) (hz : z=X/L^2) :
    L*(3/10*z + 5*(p*z) + 5/2*(z^2-p^2/3)) =
      3/10*(X/L) + 5*(r*s*X/L^3) +
         5/2*((X^2-r^2*s^2/3)/L^3) := by
  subst z p
  field_simp

lemma pair_distance_square {Z n d : ℝ} (hZ : 0 < Z) (hn : 0 < n) :
    (59/(50*n))*d ≤ 2*(3/(4*Z^2))+7/30*(Z/n)^2*d^2 := by
  field_simp
  linarith only [sq_nonneg (59*Z^2*d - 150*n),sq_nonneg (Z^2*d)]

lemma pair_energy_scale {k B G W L t d r s p : ℝ} (hr : 0 < L)
    (ht : t=d/L) (he : L^2*(1-2*p) = r^2+s^2) (hw : L*W=G)
    (h : t*(k+B*t+W) ≤ 1-2*p) :
    (k*L+G)*d + B*d^2 ≤ r^2+s^2 := by
  have e : L*t=d := by rw [ht,mul_div_cancel₀ _ hr.ne']
  rw [← he,← hw,← e]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg L)]

end

section
open scoped RealInnerProductSpace

lemma harmonics_est {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n) (hw : 5 ≤ n ∧ 5*Z ≤ 3*n)
    (x y : E3) (hd : 0 < dist x y) :
    ((Z:ℝ)+59/120)/n*(‖x‖+‖y‖) + 59/(50*n) + (
      3/10*(⟪x,y⟫/(‖x‖+‖y‖)) + 5*(‖x‖*‖y‖*⟪x,y⟫/(‖x‖+‖y‖)^3) +
         5/2*((⟪x,y⟫^2-‖x‖^2*‖y‖^2/3)/(‖x‖+‖y‖)^3)) ≤
      (‖x‖^2 + ‖y‖^2 + 2*(3/(4*(Z:ℝ)^2))) / dist x y := by
  have ht : dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm x y
  have hl := hd.trans_le ht
  have hi : 2*⟪x,y⟫ = ‖x‖^2+‖y‖^2-(dist x y)^2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
    ring
  obtain ⟨a,b,c⟩ := point_ratios hl hd rfl hi
  have hlo := div_nonneg hd.le hl.le
  have hhi := (div_le_one hl).mpr ht
  have f := angle_panel hlo hhi (by positivity) a b
  have g := usable_offset hlo hw
  have w := f.trans' (mul_le_mul_of_nonneg_left (add_le_add_left g _) hlo)
  have o := pair_energy_scale hl rfl c (pair_scale hl rfl rfl) w
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h := pair_distance_square (d:=dist x y) hZ hn'
  apply (le_div_iff₀ hd).mpr
  linarith only [o,h]

end

-- Sum the two-point bound and pay the self-interaction exactly

section
open scoped RealInnerProductSpace

lemma pairs_for_window {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n)
    (hw : 5 ≤ n ∧ 5*Z ≤ 3*n)
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x)
    {b R S : ℝ} (hb : b=3/(4*(Z:ℝ)^2)) (hr : R = ∑ i, ‖x i‖^2)
    (hs : S = R + ((n:ℝ)+1)*b) :
    ∃ (h : ℝ) (g : Fin (n+1) → Fin (n+1) → ℝ),
      (∀ i, g i i = 2*h*‖x i‖) ∧ (0 ≤ ∑ i, ∑ j, g i j) ∧ ∀ i j, i ≠ j →
       ((Z:ℝ)+h)/n*(‖x i‖+‖x j‖) + (59/(50*n)-R/S/(((n:ℝ)+1)*n)) + g i j ≤
       (‖x i‖^2+‖x j‖^2+2*b)/dist (x i) (x j) := by
  have hdist (i j) (h : i ≠ j) := dist_pos.mpr (hinj.ne h)
  refine ⟨59/120, fun i j =>
      3/10*(⟪x i,x j⟫/(‖x i‖+‖x j‖)) + 5*(‖x i‖*‖x j‖*⟪x i,x j⟫/(‖x i‖+‖x j‖)^3) +
       5/2*((⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3)/(‖x i‖+‖x j‖)^3),
      fun i => harmonic_diag (x i) (hx i), harmonic_nonneg x hx, fun i j h => ?_⟩
  subst b
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have a := harmonics_est hz hn hw (x i) (x j) (hdist i j h)
  have hR : 0 ≤ R := by rw [hr]; positivity
  have hS : 0 < S := by rw [hs]; positivity
  have hq : 0 ≤ R/S/(((n:ℝ)+1)*n) := by positivity
  linarith only [a,hq]

lemma geom_cost {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n)
    (hw : 5 ≤ n ∧ 5*Z ≤ 3*n)
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x)
    {b R S : ℝ} (hb : b=3/(4*(Z:ℝ)^2)) (hr : R = ∑ i, ‖x i‖^2)
    (hs : S = R + ((n:ℝ)+1)*b) :
    (Z:ℝ) * (∑ i, ‖x i‖) + 59/100*((n:ℝ)+1) ≤
      (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)) + R/S/2 := by
  obtain ⟨h,g,dg,hg,hp⟩ := pairs_for_window hz hn hw x hx hinj hb hr hs
  have q := sum_geom x g dg hg hp
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at q
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_mul_cancel₀ _ hn'.ne', add_sub_cancel_right] at q
  have eq : ((n:ℝ)+1)*n*(59/(50*n)-R/S/(((n:ℝ)+1)*n))/2 =
      59/100*((n:ℝ)+1)-R/S/2 := by
    generalize R/S = u
    field_simp
    ring
  rw [eq] at q
  linarith only [q]

end

-- The missing-electron decomposition
section
variable {n : ℕ}

lemma omit_coulomb_diff (z : ℝ) (x : Fin (n+1) → E3) (i : Fin (n+1)) :
    coulomb (fun _ : Fin 1 => z) (fun _ => 0) x -
      coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove) =
    -(z/‖x i‖) + ∑ j, 1/dist (x i) (x j) := by
  let w (i j : Fin (n+1)) := if i < j then 1 / dist (x i) (x j) else 0
  have hw (i) : w i i = 0 := if_neg (lt_irrefl i)
  have align (j k : Fin n) :
      (if j < k then 1 / dist (x (i.succAbove j)) (x (i.succAbove k)) else 0) =
        w (i.succAbove j) (i.succAbove k) := by
    simp only [w, Fin.succAbove_lt_succAbove_iff]
  have ds (j) : 1/dist (x i) (x j) = w i j + w j i := by
    unfold w
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    · subst j; simp
    · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add, dist_comm]
  simp only [coulomb, Fin.sum_univ_one, Function.comp_apply, dist_zero_right, align]
  rw [omit_one (fun j => -(z / ‖x j‖)) i, omit_pair w hw,
      Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => ds j), Finset.sum_add_distrib]
  unfold w
  ring

lemma collision_free {N : ℕ} : ∀ᵐ x : Fin N → E3, (∀ i, 0 < ‖x i‖) ∧ Function.Injective x := by
  have one (i : Fin N) : ∀ᵐ x : Fin N → E3, 0 < ‖x i‖ := by
    have a := kernel_null (E:=Fin N → E3) (ContinuousLinearMap.proj i)
      (fun t => Pi.single i (EuclideanSpace.single t (1:ℝ))) (radial_i i)
    simpa only [ContinuousLinearMap.proj_apply] using a
  have two (i j : Fin N) : ∀ᵐ x : Fin N → E3, x i = x j → i = j := by
    by_cases e : i = j
    · exact Filter.Eventually.of_forall fun _ _ => e
    let A := (ContinuousLinearMap.proj i : (Fin N → E3) →L[ℝ] E3)
    let B := (ContinuousLinearMap.proj j : (Fin N → E3) →L[ℝ] E3)
    let v : Fin 3 → (Fin N → E3) := fun a => Pi.single i (EuclideanSpace.single a 1)
    have d (a) : (A-B) (v a) = EuclideanSpace.single a 1 := by
      dsimp only [A, B, v]
      rw [sub_apply, radial_i, radial_j (Ne.symm e), sub_zero]
    filter_upwards [kernel_null (A-B) v d] with x hx eq
    simp only [A,B,sub_apply,ContinuousLinearMap.proj_apply,
      eq, sub_self, norm_zero, lt_self_iff_false] at hx
  filter_upwards [ae_all_iff.mpr one, ae_all_iff.mpr fun i => ae_all_iff.mpr (two i)] with x hx hy
  exact ⟨hx,fun {i j} => hy i j⟩

end

section
variable {N : ℕ} {f : (Fin N → E3) → ℂ}

lemma coordinate_cross (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin N) (a : Fin 3) :
    Integrable (fun x => x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) ∧
    (∫ x, x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) = -(∫ x, ‖f x‖^2) := by
  let v : Fin N → E3 := Pi.single i (EuclideanSpace.single a (1:ℝ))
  let A : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj i
  let q : (Fin N → E3) →L[ℝ] ℝ := (EuclideanSpace.proj a).comp A
  have eq (x) : fderiv ℝ q x v = 1 := by
    rw [q.hasFDerivAt.fderiv]
    change A v a = 1
    dsimp only [v,A]
    rw [radial_i, PiLp.single_apply, if_pos rfl]
  have ha : Integrable (fun x => fderiv ℝ q x v * ‖f x‖^2) := by
    simpa only [eq, one_mul] using mass_int hf hc
  have hb : Integrable (fun x => q x * fderiv ℝ (fun y => ‖f y‖^2) x v) :=
    (q.continuous.mul (cont_grad (hf.norm_sq ℂ) v)).integrable_of_hasCompactSupport
      ((compact_grad (compact_sq hc) v).mul_left (f:=q))
  have p := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=q) (g:=fun x => ‖f x‖^2) (v:=v) ha hb (mass_weight hf hc q.continuous)
    (fun x _ => q.differentiable x) (fun x _ => (hf.norm_sq ℂ).differentiable one_ne_zero x)
  simp only [eq, one_mul] at p
  exact ⟨hb,p⟩

lemma cross_integral (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin N) :
    Integrable (fun x => ∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) ∧
    (∫ x, ∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) = -3*(∫ x, ‖f x‖^2) := by
  have h (a : Fin 3) := coordinate_cross hf hc i a
  refine ⟨integrable_finsetSum _ (fun a _ => (h a).1), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (h a).1)]
  simp only [fun a => (h a).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

end

section
variable {n : ℕ}

lemma potential_budget {Z : ℕ} (hz : 1 ≤ Z) (hn : 0 < n)
    (hw : 5 ≤ n ∧ 5*Z ≤ 3*n)
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x)
    {b R S : ℝ} (hb : b=3/(4*(Z:ℝ)^2)) (hr : R = ∑ i, ‖x i‖^2)
    (hs : S = R + ((n:ℝ)+1)*b) :
    (∑ i, (‖x i‖^2+b)*coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)) +
      59/100*((n:ℝ)+1) ≤
    S*coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x + R/S/2 +
      b*(Z:ℝ)*(∑ i, 1/‖x i‖) := by
  let V := fun y : Fin (n+1) → E3 => coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) y
  have e (i : Fin (n+1)) :
      (‖x i‖^2+b)*(∑ j, 1/dist (x i) (x j)) =
      (‖x i‖^2+b)*V x -
        (‖x i‖^2+b)*coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove) +
        (Z:ℝ)*‖x i‖ + b*(Z:ℝ)*(1/‖x i‖) := by
    unfold V
    rw [← mul_sub, omit_coulomb_diff]
    have hi := hx i
    generalize (∑ j, 1/dist (x i) (x j)) = W
    field_simp
    ring
  have a := geom_cost hz hn hw x hx hinj hb hr hs
  have ev := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => e i
  rw [ev, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← hr, ← hs] at a
  unfold V at a
  linarith only [a]

end

-- Differentiate the radial multiplier before completing squares
section
variable {N : ℕ}

lemma radial_total_smooth (b : ℝ) :
    ContDiff ℝ 1 (fun x : Fin N → E3 => ∑ i, (‖x i‖^2+b)) := by
  apply ContDiff.sum
  intro i _
  let A : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj i
  exact (A.contDiff.norm_sq ℝ).add contDiff_const

lemma radial_total_pos [Nonempty (Fin N)] {b : ℝ} (hb : 0 < b) (x : Fin N → E3) :
    0 < ∑ i, (‖x i‖^2+b) :=
  Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

lemma radial_total_deriv (b : ℝ) (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    fderiv ℝ (fun y : Fin N → E3 => ∑ j, (‖y j‖^2+b)) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ))) = 2*x i a := by
  let v : Fin N → E3 := Pi.single i (EuclideanSpace.single a (1:ℝ))
  let A (j : Fin N) : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj j
  have hd (j : Fin N) := (((A j).hasFDerivAt (x:=x)).norm_sq).add_const b
  have he (j : Fin N) :
      fderiv ℝ (fun y : Fin N → E3 => ‖A j y‖^2+b) x v =
      if j = i then 2*x i a else 0 := by
    rw [(hd j).fderiv, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    dsimp only [A,v]
    split
    next h =>
      subst j
      rw [radial_i, EuclideanSpace.inner_single_right]
      simp [two_smul,two_mul]
    next h =>
      rw [radial_j h,inner_zero_right,smul_zero]
  change fderiv ℝ (fun y => ∑ j, (‖A j y‖^2+b)) x v = _
  rw [fderiv_fun_sum (fun j _ => (hd j).differentiableAt), ContinuousLinearMap.sum_apply]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma root_deriv [Nonempty (Fin N)] {b : ℝ} (hb : 0 < b) (x : Fin N → E3)
    (i : Fin N) (a : Fin 3) :
    fderiv ℝ (fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b))) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ))) =
       x i a / √(∑ j, (‖x j‖^2+b)) := by
  have h := ((radial_total_smooth b).differentiable one_ne_zero x).hasFDerivAt.sqrt
    (radial_total_pos hb x).ne'
  rw [h.fderiv, smul_apply, radial_total_deriv b, smul_eq_mul]
  ring

end

section
lemma mass_cross_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} (hf : ContDiff ℝ 1 f) (x v : E) (z : ℝ) :
    -(z * fderiv ℝ (fun y => ‖f y‖^2) x v) - z^2 * ‖f x‖^2 ≤ ‖fderiv ℝ f x v‖^2 := by
  have d := (hf.differentiable one_ne_zero x).hasFDerivAt.norm_sq.fderiv
  have h := sq_nonneg ‖z • f x + fderiv ℝ f x v‖
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  rw [d, smul_apply, ContinuousLinearMap.comp_apply, two_smul]
  change -(z * (inner ℝ (f x) (fderiv ℝ f x v) + inner ℝ (f x) (fderiv ℝ f x v))) - _ ≤ _
  linarith only [h]

variable {N : ℕ} {f : (Fin N → E3) → ℂ}

lemma grad_norm_cross (hf : ContDiff ℝ 1 f) (x v : Fin N → E3) (l : ℝ)
    {s S : ℝ} (hs : 0 < s) (he : s^2=S) :
    ‖s • fderiv ℝ f x v + (l/s) • f x‖^2 =
      S * ‖fderiv ℝ f x v‖^2 + l * fderiv ℝ (fun y => ‖f y‖^2) x v +
        l^2/S * ‖f x‖^2 := by
  have e := (hf.differentiable one_ne_zero x).hasFDerivAt.norm_sq.fderiv
  subst S
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      e, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul, real_inner_comm]
  field_simp
  ring

lemma rooted_diff [Nonempty (Fin N)] {b : ℝ} (hb : 0 < b)
    (hf : ContDiff ℝ 1 f) (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    let w := fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b))
    let v : Fin N → E3 := Pi.single i (EuclideanSpace.single a (1:ℝ))
    fderiv ℝ (fun y => w y • f y) x v =
      w x • fderiv ℝ f x v + (x i a / w x) • f x := by
  intro w v
  have hd : ContDiff ℝ 1 w :=
    (radial_total_smooth b).sqrt (fun y => (radial_total_pos hb y).ne')
  have h := (hd.differentiable one_ne_zero x).hasFDerivAt.smul
    (hf.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (w • f) x v = _
  rw [h.fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have aux : fderiv ℝ w x v = x i a/w x := root_deriv hb x i a
  rw [aux]

end

section
variable {N : ℕ} [Nonempty (Fin N)] {f : (Fin N → E3) → ℂ}

lemma kinetic_component {b S : ℝ} (hb : 0 < b) (hf : ContDiff ℝ 1 f)
    (x : Fin N → E3) (hS : S = (∑ i, (‖x i‖^2+b))) (i : Fin N) (a : Fin 3) :
    S*‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2 + x i a*fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ))) +
      (x i a)^2/S*‖f x‖^2 ≤
    ‖fderiv ℝ (fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b)) • f y) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2 := by
  subst S
  have hr := radial_total_pos hb x
  have h := rooted_diff hb hf x i a
  dsimp only at h
  rw [h, grad_norm_cross hf x _ _ (Real.sqrt_pos.mpr hr) (Real.sq_sqrt hr.le)]

lemma kinetic_single {b S : ℝ} (hb : 0 < b) (hf : ContDiff ℝ 1 f)
    (x : Fin N → E3) (hS : S = (∑ i, (‖x i‖^2+b))) (i : Fin N) :
    S*(∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) + (∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))) + (‖x i‖^2/S)*‖f x‖^2 ≤
    ∑ a : Fin 3, ‖fderiv ℝ (fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b)) • f y) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => kinetic_component hb hf x hS i a)
  have e : ∑ a, (x i a)^2 = ‖x i‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq (x i),Real.norm_eq_abs,sq_abs]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_div, e] at h
  simpa only [Finset.sum_add_distrib] using h

end

-- Integration by parts in a weighted square
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma weighted_grad {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) (v : E) :
    Integrable (fun x => w x * ‖fderiv ℝ f x v‖^2) :=
  (hw.mul ((cont_grad hf v).norm.pow 2)).integrable_of_hasCompactSupport
    ((compact_sq (compact_grad hc v)).mul_left (f:=w))

lemma weighted_component {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (v : E) {q : E → ℝ} (hq : ContDiff ℝ 1 q) :
    (∫ x, (fderiv ℝ q x v - (q x)^2/w x) * ‖f x‖^2) ≤
      ∫ x, w x * ‖fderiv ℝ f x v‖^2 := by
  have a := mass_weight hf hc (cont_grad hq v)
  have b : Integrable (fun x => (q x)^2 / w x * ‖f x‖^2) := mass_weight hf hc ((hq.continuous.pow 2).div hw fun x => (hp x).ne')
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
  refine integral_mono (nc.sub' b) (weighted_grad hf hc hw v) ?_
  intro x
  change -(q x * fderiv ℝ (fun y => ‖f y‖^2) x v) - _ ≤ _
  have h := mass_cross_lower hf x v (q x/w x)
  have h0 := hp x
  field_simp at h ⊢
  linarith only [h]

/-- Square completion for a radial field g(x) A(x) in three directions. -/
lemma weighted_radial {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (A : E →L[ℝ] E3) (v : Fin 3 → E)
    (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {g dg : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hd : ∀ x a, fderiv ℝ g x (v a) = dg x * A x a) :
    Integrable (fun x => (3*g x + ‖A x‖^2 * (dg x - (g x)^2/w x)) * ‖f x‖^2) ∧
    (∫ x, (3*g x + ‖A x‖^2 * (dg x - (g x)^2/w x)) * ‖f x‖^2) ≤
      ∑ a, ∫ x, w x * ‖fderiv ℝ f x (v a)‖^2 := by
  let q := fun (a : Fin 3) (x : E) => g x * A x a
  have qd (a : Fin 3) : ContDiff ℝ 1 (q a) :=
    hg.mul ((EuclideanSpace.proj a).comp A).contDiff
  have qr (a : Fin 3) (x : E) :
      fderiv ℝ (q a) x (v a) - (q a x)^2/w x =
        g x + (A x a)^2 * (dg x - (g x)^2/w x) := by
    let W : E →L[ℝ] ℝ := (EuclideanSpace.proj a).comp A
    have h := (hg.differentiable one_ne_zero x).hasFDerivAt.mul W.hasFDerivAt
    change (fderiv ℝ (g * (W : E → ℝ)) x (v a)) - (g x * A x a)^2/w x = _
    rw [h.fderiv, add_apply, smul_apply,
      smul_apply, hd]
    change g x * (A (v a) a) + (A x a) * (dg x * A x a) - _ = _
    rw [hv, PiLp.single_apply, if_pos rfl]
    ring
  let b := fun (a : Fin 3) (x : E) => fderiv ℝ (q a) x (v a) - (q a x)^2/w x
  have h (x : E) :
      (3*g x + ‖A x‖^2 * (dg x - (g x)^2/w x)) * ‖f x‖^2 =
      ∑ a, b a x * ‖f x‖^2 := by
    rw [← Finset.sum_mul]
    simp only [b, qr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq (A x),
      Real.norm_eq_abs, sq_abs]
    norm_num
  simp_rw [h]
  have hi (a : Fin 3) : Integrable (fun x => b a x * ‖f x‖^2) :=
    mass_weight hf hc ((cont_grad (qd a) (v a)).sub (((qd a).continuous.pow 2).div hw fun x => (hp x).ne'))
  refine ⟨integrable_finsetSum _ (fun a _ => hi a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hi a)]
  exact Finset.sum_le_sum (fun a _ => weighted_component hf hc hw hp (v a) (qd a))

end

-- Riccati inequality for the Coulomb and dilation field
section
/- A Gram matrix with first row (17739,-26730,3280,821) gives the sextic bound. -/
set_option maxHeartbeats 500000 in
lemma sextic_positive (t : ℝ) :
    0 ≤ 1968*t^6 - 17760*t^5 + 52320*t^4 - 63720*t^3 +
      65016*t^2 - 53460*t + 17739 := by
  calc
    0 ≤ 17739*(1-110/73*t+3280/17739*t^2+821/17739*t^3)^2 +
        1326988/73*(t-2024913/1326988*t^2+431731/1326988*t^3)^2 +
        10315907165/322458084*(t^2-2311550927/10315907165*t^3)^2 +
        43907192719/10315907165*(t^3)^2 := by positivity
    _ = _ := by ring

lemma riccati_quotient (t : ℝ) (a : ℝ) (ha : a=37/20-27/16/(9/4+t^2)) :
    91/50 ≤ 3*a + 27/8*t^2/(9/4+t^2)^2 - (t*a+3/4)^2/(t^2+3/4) := by
  subst a
  have hp : 0 < 9/4 + t^2 := by positivity
  have hq : 0 < t^2 + 3/4 := by positivity
  field_simp
  linarith only [sextic_positive t]

lemma riccati_field {z b r a : ℝ} (hz : 0 < z)
    (hb : b=3/(4*z^2)) (ha : a=37/20-27/16/(9/4+z^2*r^2)) :
    91/50 ≤ 3*a + r^2*(27/8*z^2/(9/4+z^2*r^2)^2) -
        (r*a+b*z)^2/(r^2+b) := by
  have h := riccati_quotient (z*r) a (by rw [mul_pow, ha])
  have eq : (r*a+b*z)^2/(r^2+b) = (z*r*a+3/4)^2/((z*r)^2+3/4) := by
    rw [hb]
    field_simp
  rw [eq]
  rw [mul_pow] at h
  rw [mul_pow]
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

end

section
lemma regular_riccati {z b r d a : ℝ} (hz : 0 < z)
    (hb : b=3/(4*z^2)) (hr : 0 ≤ r) (hd : 0 < d) (hu : r^2 ≤ d^2)
    (ha : a=37/20-27/16/(9/4+z^2*r^2)) :
    2*(b*z)*(1/d) + 91/50 ≤
       3*(a+b*z/d) + r^2*((27/8*z^2/(9/4+z^2*r^2)^2 - b*z/d^3) -
         (a+b*z/d)^2/(r^2+b)) := by
  have hb' : 0 < b := by rw [hb]; positivity
  have ha' : 0 ≤ a := by
    rw [ha]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ z^2*r^2 by positivity]
  have w : r ≤ d := by nlinarith only [hu,hr,hd]
  have p : r*(a+b*z/d) ≤ r*a + b*z := by
    rw [mul_add, ← mul_div_assoc]
    apply add_le_add_right
    rw [div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ b*z by positivity)]
  have p' := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) p 2) (show 0 ≤ r^2+b by positivity)
  have q : r^2*(b*z/d^3) ≤ b*z/d := by
    calc
      _ ≤ d^2*(b*z/d^3) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by field_simp
  simp only [div_eq_mul_inv] at p' q ⊢
  have h := riccati_field hz hb ha
  simp only [div_eq_mul_inv] at h
  linarith only [p', q, h]

end

-- Pass from a smooth regularization to the Coulomb form
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm2_direction (A : E →L[ℝ] E3) (x v : E) (a : Fin 3)
    (hv : A v = EuclideanSpace.single a 1) :
    fderiv ℝ (fun y => ‖A y‖^2) x v = 2*A x a := by
  have d := (A.hasFDerivAt (x:=x)).norm_sq
  rw [d.fderiv, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    hv, EuclideanSpace.inner_single_right, two_smul]
  simp [two_mul]

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 550000 in
lemma weighted_reg {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {z b ε : ℝ} (hz : 0 < z) (hb : b=3/(4*z^2)) (he : 0 < ε) :
    2*(b*z)*(∫ x, (1 / √(‖A x‖^2 + ε)) * ‖f x‖^2) + 91/50 * (∫ x, ‖f x‖^2) ≤
      ∑ a, ∫ x, (‖A x‖^2+b) * ‖fderiv ℝ f x (v a)‖^2 := by
  have hb' : 0 < b := by rw [hb]; positivity
  let r := fun x => √(‖A x‖^2 + ε)
  have hr : ContDiff ℝ 1 r := rad_smooth he A
  have hp : ∀ x, 0 < r x := fun x => rp he _
  let s := fun x => 9/4 + z^2 * ‖A x‖^2
  have hs : ContDiff ℝ 1 s := contDiff_const.add (contDiff_const.mul (A.contDiff.norm_sq ℝ))
  have hq : ∀ x, 0 < s x := fun x => by unfold s; positivity
  let g := fun x => 37/20 - 27/16/s x + b*z/r x
  have hu : ContDiff ℝ 1 (fun x => 27/16/s x) := contDiff_const.div hs fun x => (hq x).ne'
  have ht : ContDiff ℝ 1 (fun x => b*z/r x) := contDiff_const.div hr fun x => (hp x).ne'
  have hg : ContDiff ℝ 1 g := (contDiff_const.sub hu).add ht
  have hd (x : E) (a : Fin 3) : fderiv ℝ g x (v a) =
      (27/8*z^2/(s x)^2 - b*z/(r x)^3) * A x a := by
    have eq : fderiv ℝ s x (v a) = z^2 * (2*A x a) := by
      unfold s
      rw [fd_add contDiff_const (contDiff_const.mul (A.contDiff.norm_sq ℝ)),
        fderiv_const_apply,zero_apply,zero_add, fd_const (A.contDiff.norm_sq ℝ),
        norm2_direction A x _ a (hv a)]
    unfold g
    rw [fd_add (contDiff_const.sub hu) ht, fd_sub contDiff_const hu,
        fderiv_const_apply,zero_apply, frac_d hs hq,frac_d hr hp,eq,
        show fderiv ℝ r x (v a) = A x a / r x from rad_d1 he A x _ a (hv a)]
    ring
  have hw : Continuous (fun x => ‖A x‖^2+b) := (A.continuous.norm.pow 2).add continuous_const
  obtain ⟨hi, hval⟩ := weighted_radial hf hc hw (fun x => by positivity) A v hv
    (dg:=fun x => 27/8*z^2/(s x)^2 - b*z/(r x)^3) hg hd
  have h1 := (smooth_radial hf hc A he).const_mul (2*(b*z))
  have h2 := (mass_int hf hc).const_mul (91/50)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  refine (integral_mono (h1.fun_add h2) hi ?_).trans hval
  intro x
  change 2*(b*z)*((1/r x)*‖f x‖^2) + 91/50*‖f x‖^2 ≤ _
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : ‖A x‖^2 ≤ (r x)^2 := by
    dsimp [r]
    rw [Real.sq_sqrt (pow2_pos he _).le]
    exact le_add_of_nonneg_right he.le
  exact regular_riccati hz hb (norm_nonneg _) (hp x) h rfl

open Filter in
lemma weighted_bound {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (A : E →L[ℝ] E3) (v : Fin 3 → E) (hv : ∀ a, A (v a) = EuclideanSpace.single a 1)
    {z b : ℝ} (hz : 0 < z) (hb : b=3/(4*z^2)) :
    2*(b*z)*(∫ x, (1/‖A x‖) * ‖f x‖^2) + 91/50 * (∫ x, ‖f x‖^2) ≤
      ∑ a, ∫ x, (‖A x‖^2+b) * ‖fderiv ℝ f x (v a)‖^2 := by
  exact le_of_tendsto ((tendsto_const_nhds.mul (coulomb_limit hf hc A v hv).2).add
    tendsto_const_nhds) (Eventually.of_forall fun n => weighted_reg hf hc A v hv hz hb (ep n))

end

section
variable {N : ℕ} {f : (Fin N → E3) → ℂ}

lemma good_remainder (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin N) {z b : ℝ} (hz : 0 < z) (hb : b=3/(4*z^2)) :
    Integrable (fun x => (1/2*((‖x i‖^2+b)*(∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) - b*z*(1/‖x i‖*‖f x‖^2) + 59/100*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))))) ∧
    0 ≤ ∫ x, (1/2*((‖x i‖^2+b)*(∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) - b*z*(1/‖x i‖*‖f x‖^2) + 59/100*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ))))) := by
  have h := cross_integral hf hc i
  have m := (mass_int hf hc).const_mul (59/100)
  have u := (uint hf hc i).const_mul (b*z)
  let A : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj i
  let v : Fin 3 → (Fin N → E3) := fun a => Pi.single i (EuclideanSpace.single a (1:ℝ))
  have hw : Continuous (fun x : Fin N → E3 => ‖x i‖^2+b) :=
    (A.continuous.norm.pow 2).add continuous_const
  have ht (a : Fin 3) := weighted_grad hf hc hw (v a)
  have w : Integrable (fun x => (‖x i‖^2+b)*(∑ a, ‖fderiv ℝ f x (v a)‖^2)) := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (fun a _ => ht a)
  have k := w.const_mul (1/2)
  have d := h.1.const_mul (1/2)
  refine ⟨((k.sub' u).fun_add m).fun_add d, ?_⟩
  rw [integral_add ((k.sub' u).fun_add m) d,
    integral_add (k.sub' u) m, integral_sub k u,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,h.2]
  have a : 2*(b*z)*(∫ x, 1/‖x i‖*‖f x‖^2) + 91/50*(∫ x, ‖f x‖^2) ≤
      ∫ x, (‖x i‖^2+b)*(∑ j : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1:ℝ)))‖^2) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => ht j)]
    exact weighted_bound hf hc A v (radial_i i) hz hb
  linarith only [a]

end

section
variable {n : ℕ} {f : (Fin (n+1) → E3) → ℂ}

lemma integrable_tsmul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {F w : E → ℝ} {g : E → ℂ}
    (hg : HasCompactSupport g) (hi : Integrable F) (hw : Continuous w)
    (hz : ∀ x, x ∉ tsupport g → F x = 0) : Integrable (fun x => w x * F x) := by
  have hk : IsCompact (tsupport g) := hg
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn hw.continuousOn
  apply (hi.norm.const_mul c).mono' (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  rw [Pi.mul_apply, norm_mul]
  by_cases h : x ∈ tsupport g
  · exact mul_le_mul_of_nonneg_right (hc x h) (norm_nonneg _)
  · simp [hz x h]

lemma omit_weight_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin (n+1)) (z E : ℝ) {b : ℝ} (_hb : 0 ≤ b) :
    Integrable (fun x => (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)) := by
  have hw : Continuous (fun x : Fin (n+1) → E3 => (‖x i‖^2+b)) :=
    ((continuous_apply i).norm.pow 2).add continuous_const
  refine integrable_tsmul hc (omit_integrable hf hc z E i) hw ?_
  intro x h
  simp [image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport (𝕜:=ℝ) h]

end

-- Sum weighted variational inequalities
section
/-- Algebra for one omitted particle and its three directions. -/
lemma one_balance {w r z b m F V U K G D E S : ℝ}
    (h : S*K + D + (r/S)*m ≤ G) :
    w*(1/2*(F-K) + V*m - E*m) + (1/2*(w*K) - b*z*(U*m) + 59/100*m + 1/2*D) ≤
      w*(1/2*F-E*m) + (w*V-b*z*U+59/100)*m + (G-S*K)/2 - (r/S)*m/2 := by
  linarith only [h]

lemma total_balance {N : ℕ} {w r U V K G D : Fin N → ℝ} {z b m P E S : ℝ}
    (hS : (∑ i, w i) = S) (hm : 0 ≤ m)
    (hV : (∑ i, w i*V i) + 59/100*N ≤ S*P + (∑ i, r i)/S/2 + b*z*(∑ i, U i))
    (hK : ∀ i, S*K i + D i + (r i/S)*m ≤ G i) :
    (∑ i, (w i*(1/2*((∑ j, K j)-K i) + V i*m - E*m) +
      (1/2*(w i*K i) - b*z*(U i*m) + 59/100*m + 1/2*D i))) ≤
      1/2*(∑ i, G i) + P*(S*m) - E*(S*m) := by
  have a := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => one_balance (F:=∑ j,K j) (E:=E) (V:=V i) (U:=U i)
      (w:=w i) (z:=z) (b:=b) (hK i))
  refine a.trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hS, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_div]
  linarith only [mul_le_mul_of_nonneg_right hV hm]

end

section
variable {n : ℕ}

lemma omit_weight_positive {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ}
    (h : Admissible ψ) (Z : ℕ) (i : Fin (n+1)) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ ∑ s, ∫ x, (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖ψ s x‖^2 - atomEnergy n Z*‖ψ s x‖^2) := by
  refine fubini_spin i (fun s => omit_weight_int (h.1 s).1 (h.1 s).2 i (Z:ℝ)
    (atomEnergy n Z) hb) ?_
  intro q a
  dsimp only
  have hr := variational_residual (slice_admissible h i q a) Z
  have eq (t) := slice_residual (h.1 (i.insertNth (α:=fun _ => Fin 2) q t)).1 i a
    (Z:ℝ) (atomEnergy n Z)
  dsimp only at eq
  simp only [Fin.insertNth_apply_same]
  have eq' (t : Fin n → Fin 2) (y : Fin n → E3) := congrFun (eq t) y
  simp_rw [eq']
  refine ⟨fun t => (hr.1 t).const_mul (‖a‖^2+b),?_⟩
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  exact mul_nonneg (by positivity) hr.2

end

-- Assemble the variational estimate
section
variable {n : ℕ} {f g : (Fin (n+1) → E3) → ℂ}

set_option maxHeartbeats 600000 in
lemma local_energy_bound (hf : ContDiff ℝ 1 f) {Z : ℕ} (hz : 1 ≤ Z)
    (hn : 0 < n) (hw : 5 ≤ n ∧ 5*Z ≤ 3*n)
    {b : ℝ} (hb : b=3/(4*(Z:ℝ)^2)) (E : ℝ)
    (hg : ∀ x : Fin (n+1) → E3, g x = √(∑ i, (‖x i‖^2+b)) • f x)
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x) :
    (∑ i, ((‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2) + (1/2*((‖x i‖^2+b)*(∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) - b*(Z:ℝ)*(1/‖x i‖*‖f x‖^2) + 59/100*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ))))))) ≤
      ((1/2:ℝ)*(∑ i, (∑ a : Fin 3, ‖fderiv ℝ g x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x*‖g x‖^2 - E*‖g x‖^2) := by
  let w (i : Fin (n+1)) := (‖x i‖^2+b)
  let K (i : Fin (n+1)) := (∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)
  let G (i : Fin (n+1)) := (∑ a : Fin 3, ‖fderiv ℝ g x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)
  let V (i : Fin (n+1)) := coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)
  let D (i : Fin (n+1)) := (∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ))))
  let S := ∑ i, w i
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have hb' : 0 < b := by rw [hb]; positivity
  have hS : S = (∑ i, ‖x i‖^2) + ((n:ℝ)+1)*b := by
    simp only [S,w,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hK (i : Fin (n+1)) :
      S*K i + D i + (‖x i‖^2/S)*‖f x‖^2 ≤ G i := by
    unfold G
    rw [funext hg]
    exact kinetic_single hb' hf x rfl i
  have hV := potential_budget hz hn hw x hx hinj hb rfl hS
  have q := total_balance (w:=w) (r:=fun i => ‖x i‖^2) (U:=fun i => 1/‖x i‖)
    (V:=V) (K:=K) (G:=G) (D:=D) (z:=(Z:ℝ)) (b:=b) (m:=‖f x‖^2)
    (E:=E) (S:=S) (P:=coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x) rfl (sq_nonneg _)
    (by rw [Nat.cast_add,Nat.cast_one];exact hV) hK
  have hm : ‖g x‖^2 = S*‖f x‖^2 := by
    rw [hg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (radial_total_pos hb' x).le]
  have eq (i : Fin (n+1)) : (∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) = (∑ j, K j)-K i := omit_one K i
  simp_rw [eq,hm]
  exact q

end

section
variable {n : ℕ} {f g : (Fin (n+1) → E3) → ℂ}

lemma integral_energy_bound (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hd : HasCompactSupport g)
    {Z : ℕ} (hz : 1 ≤ Z) (hn : 0 < n) (hw : 5 ≤ n ∧ 5*Z ≤ 3*n)
    {b : ℝ} (hb : b=3/(4*(Z:ℝ)^2)) (E : ℝ)
    (he : ∀ x : Fin (n+1) → E3, g x = √(∑ i, (‖x i‖^2+b)) • f x) :
    (∑ i, ∫ x, (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)) ≤ ∫ x, ((1/2:ℝ)*(∑ i, (∑ a : Fin 3, ‖fderiv ℝ g x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x*‖g x‖^2 - E*‖g x‖^2) := by
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have hb' : 0 < b := by rw [hb]; positivity
  let F (i : Fin (n+1)) (x : Fin (n+1) → E3) := (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)
  let H (i : Fin (n+1)) (x : Fin (n+1) → E3) := (1/2*((‖x i‖^2+b)*(∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) - b*(Z:ℝ)*(1/‖x i‖*‖f x‖^2) + 59/100*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))))
  have q (i : Fin (n+1)) : Integrable (F i) := omit_weight_int hf hc i (Z:ℝ) E hb'.le
  have r (i : Fin (n+1)) : Integrable (H i) ∧ 0 ≤ ∫ x, H i x :=
    good_remainder hf hc i hZ hb
  have z (i : Fin (n+1)) : Integrable (fun x => F i x + H i x) := (q i).fun_add (r i).1
  refine le_trans (b:= ∫ x, ∑ i, (F i x + H i x)) ?_ ?_
  · rw [integral_finsetSum _ (fun i _ => z i)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_add (q i) (r i).1]
    exact le_add_of_nonneg_right (r i).2
  · refine integral_mono_ae (integrable_finsetSum _ fun i _ => z i) (residual hg hd (Z:ℝ) E).1 ?_
    filter_upwards [collision_free (N:=n+1)] with x hx
    exact local_energy_bound hf hz hn hw hb E he x hx.1 hx.2

end

section
variable {N : ℕ} [Nonempty (Fin N)]

lemma divide_trial {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (h : Admissible ψ) {b : ℝ} (hb : 0 < b) :
    ∃ φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      Admissible φ ∧ ∀ s x, ψ s x = √(∑ i, (‖x i‖^2+b)) • φ s x := by
  let q (x : Fin N → E3) := √(∑ i, (‖x i‖^2+b))
  have hp (x) : 0 < q x := Real.sqrt_pos.mpr (radial_total_pos hb x)
  have hq : ContDiff ℝ 1 q :=
    (radial_total_smooth b).sqrt (fun x => (radial_total_pos hb x).ne')
  have hq' : ContDiff ℝ 1 (fun x => (q x)⁻¹) := hq.inv (fun x => (hp x).ne')
  refine ⟨fun s x => (q x)⁻¹ • ψ s x, ⟨fun s => ⟨hq'.smul (h.1 s).1,
    (h.1 s).2.smul_left (f:=fun x => (q x)⁻¹)⟩, ?_⟩,?_⟩
  · intro σ s x
    have he : q (x ∘ σ) = q x := by
      unfold q
      rw [← Equiv.sum_comp σ (fun i => ‖x i‖^2+b)]
      rfl
    dsimp only
    rw [he, h.2 σ, mul_smul_comm]
  · intro s x
    exact (smul_inv_smul₀ (hp x).ne' (ψ s x)).symm

end

section
/-- The quadratic-form bound, before passing to the infimum. -/
lemma no_binding_trial {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n)
    (hw : 5 ≤ n ∧ 5*Z ≤ 3*n)
    {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ} (h : Admissible ψ) :
    atomEnergy n Z * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ := by
  let b := 3/(4*(Z:ℝ)^2)
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨φ, a, he⟩ := divide_trial h hb
  have pos := Finset.sum_nonneg (s:=Finset.univ) fun i _ => omit_weight_positive a Z i hb.le
  rw [Finset.sum_comm] at pos
  have r (s) := integral_energy_bound (a.1 s).1 (a.1 s).2 (h.1 s).1 (h.1 s).2 hz hn hw
     (b:=b) rfl (atomEnergy n Z) (he s)
  have el := pos.trans (Finset.sum_le_sum fun s _ => r s)
  have ev := Finset.sum_congr (s₁:=Finset.univ) rfl fun s _ =>
    (residual (h.1 s).1 (h.1 s).2 (Z:ℝ) (atomEnergy n Z)).2
  rw [ev, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at el
  exact sub_nonneg.mp el

/-- No added electron lowers the infimum in the indicated range. -/
lemma no_binding {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n)
    (hw : 5 ≤ n ∧ 5*Z ≤ 3*n) :
    atomEnergy n Z ≤ atomEnergy (n+1) Z := by
  obtain ⟨ψ,h,hp⟩ := has_trial (n+1)
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,ψ,h,hp,rfl⟩
  exact trial_bound (fun _ h' _ => no_binding_trial hz hn hw h')

end

-- Monotonicity by padding with a distant electron
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c356b5298e83fe4858de130861ec2203b9edcb2b/proofs/fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1.H1.lean
section
/- The separated electron construction is adapted from @derek1403,
fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1.H1,
commit c356b5298e83fe4858de130861ec2203b9edcb2b (Apache-2.0).
Here it is specialized to a single nucleus of arbitrary natural charge. -/
open Filter Topology

lemma hasDerivAt_pos_sq (t : ℝ) : HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [max_eq_right (le_of_lt (Set.mem_Iio.mp hs))]
  · subst h
    have hO : (fun t : ℝ => (max t 0) ^ 2) =O[𝓝 0] fun t => ‖t - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
      rw [sub_zero, one_mul, norm_pow, norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self s) (abs_nonneg s)
    simpa using (hO.hasFDerivAt (by norm_num)).hasDerivAt
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_pow 2 t).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp only [max_eq_left (le_of_lt (Set.mem_Ioi.mp hs))]

lemma sq_int {u : E3 → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) : Integrable fun y => u y ^ 2 := by
  have h1 : Continuous fun y => u y ^ 2 := hu.pow 2
  have h2 : HasCompactSupport fun y => u y ^ 2 := hc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
/-- One more electron, far from the others, costs at most `100 / r² + m / r`. -/
lemma add_one {m : ℕ} (Z : ℕ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ)
    {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ} (ha : Admissible ψ) (hn : normSq ψ ≠ 0)
    (hs : ∀ s x, (∃ i, ρ < ‖x i‖) → ψ s x = 0) :
    ∃ Ψ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ, Admissible Ψ ∧ normSq Ψ ≠ 0 ∧
      (∀ s x, (∃ i, ρ + 3 * r < ‖x i‖) → Ψ s x = 0) ∧
      (kinetic Ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) Ψ) / normSq Ψ ≤
        (kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ) / normSq ψ + (100 / r ^ 2 + m / r) := by
  let R : Fin 1 → E3 := fun _ => 0
  let dir {N : ℕ} (i : Fin N) (a : Fin 3) : Fin N → E3 :=
    Pi.single i (EuclideanSpace.single a (1 : ℝ))
  let en {N : ℕ} (D : Fin 1 → E3) (f : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℝ :=
    (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 +
      coulomb (fun _ => (Z : ℝ)) D x * ‖f x‖ ^ 2
  have en_int {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
      Integrable (en R f) := (kint_all hf hc).add (atom_int hf hc Z)
  have energy {N : ℕ} {φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ} (h : Admissible φ) :
      kinetic φ + potential (fun _ => (Z : ℝ)) R φ = ∑ s, ∫ x, en R (φ s) x := by
    unfold kinetic potential
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ =>
      (integral_add (kint_all (h.1 s).1 (h.1 s).2) (atom_int (h.1 s).1 (h.1 s).2 Z)).symm

  let bump (c : E3) (r : ℝ) (y : E3) : ℝ := (max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0) ^ 2

  have bump_contDiff (c : E3) (r : ℝ) : ContDiff ℝ 1 (bump c r) := by
    have h1 : ContDiff ℝ 1 fun t : ℝ => (max t 0) ^ 2 := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hasDerivAt_pos_sq t).differentiableAt, ?_⟩
      rw [show deriv (fun t : ℝ => (max t 0) ^ 2) = fun t => 2 * max t 0 from
        funext fun t => (hasDerivAt_pos_sq t).deriv]
      fun_prop
    have h2 : ContDiff ℝ 1 fun y : E3 => 1 - ‖y - c‖ ^ 2 / r ^ 2 :=
      contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)
    exact h1.comp h2

  have bump_deriv (c : E3) (r : ℝ) (y : E3) (a : Fin 3) :
      fderiv ℝ (bump c r) y (EuclideanSpace.single a 1) =
        2 * max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0 * (-(2 * (y a - c a)) / r ^ 2) := by
    have h0 := (((bump_contDiff c r).differentiable (by norm_num) y).hasFDerivAt).hasLineDerivAt
      (EuclideanSpace.single a (1 : ℝ))
    refine h0.unique ?_
    have line (t : ℝ) : ‖y + t • EuclideanSpace.single a (1 : ℝ) - c‖ ^ 2 =
        ‖y - c‖ ^ 2 + (2 * (y a - c a) * t + t ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      fin_cases a <;> simp [Fin.sum_univ_three] <;> ring
    unfold HasLineDerivAt bump
    simp only [line]
    have h1 : HasDerivAt (fun t : ℝ => ‖y - c‖ ^ 2 + (2 * (y a - c a) * t + t ^ 2)) (2 * (y a - c a)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (y a - c a))).add
        ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add (‖y - c‖ ^ 2)
      refine h.congr_deriv ?_
      simp
    have h2 := (h1.div_const (r ^ 2)).const_sub 1
    have h3 := (hasDerivAt_pos_sq (1 - (‖y - c‖ ^ 2 + (2 * (y a - c a) * 0 + 0 ^ 2)) / r ^ 2)).comp 0 h2
    refine h3.congr_deriv ?_
    simp
    ring

  have bump_out {c : E3} {r : ℝ} (hr : 0 < r) {y : E3} (h : r ≤ ‖y - c‖) :
      max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0 = 0 := by
    refine max_eq_right ?_
    have : 1 ≤ ‖y - c‖ ^ 2 / r ^ 2 := by
      rw [one_le_div (by positivity)]
      gcongr
    linarith

  have bump_grad {c : E3} {r : ℝ} (hr : 0 < r) (y : E3) :
      1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 ≤
        Set.indicator (Metric.closedBall c r) (fun _ => 2 / r ^ 2) y := by
    have e : 1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 =
        8 * (max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0) ^ 2 * (‖y - c‖ ^ 2 / r ^ 2) / r ^ 2 := by
      have n : ‖y - c‖ ^ 2 = ∑ a : Fin 3, (y a - c a) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      simp only [bump_deriv]
      set m := max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0
      rw [n, Fin.sum_univ_three, Fin.sum_univ_three]
      field_simp
      ring
    rw [e]
    by_cases h : y ∈ Metric.closedBall c r
    · rw [Set.indicator_of_mem h]
      rw [Metric.mem_closedBall, dist_eq_norm] at h
      have t0 : 0 ≤ ‖y - c‖ ^ 2 / r ^ 2 := by positivity
      have t1 : ‖y - c‖ ^ 2 / r ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        gcongr
      rw [max_eq_left (by linarith)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      set t := ‖y - c‖ ^ 2 / r ^ 2
      have h1 : (1 - t) * t ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have h2 : 0 ≤ (1 - t) * t := mul_nonneg (by linarith) t0
      nlinarith
    · rw [Set.indicator_of_notMem h, bump_out hr (by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h; exact h.le)]
      simp

  have bump_sq {c : E3} {r : ℝ} (hr : 0 < r) (y : E3) :
      Set.indicator (Metric.closedBall c (r / 2)) (fun _ => (1 / 4 : ℝ)) y ≤ bump c r y ^ 2 := by
    by_cases h : y ∈ Metric.closedBall c (r / 2)
    · rw [Set.indicator_of_mem h]
      rw [Metric.mem_closedBall, dist_eq_norm] at h
      have t1 : ‖y - c‖ ^ 2 / r ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (y - c)]
      unfold bump
      rw [max_eq_left (by linarith)]
      have h1 : (3 / 4 : ℝ) ≤ 1 - ‖y - c‖ ^ 2 / r ^ 2 := by linarith
      calc (1 / 4 : ℝ) ≤ ((3 / 4) ^ 2) ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    · rw [Set.indicator_of_notMem h]
      positivity

  have bump_compact (c : E3) {r : ℝ} (hr : 0 < r) : HasCompactSupport (bump c r) :=
    HasCompactSupport.intro (isCompact_closedBall c r) fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      simp [bump, bump_out hr hy.le]

  /- Kinetic energy and norm of the bump. -/
  have bump_ratio (c : E3) {r : ℝ} (hr : 0 < r) : 0 < ∫ y, bump c r y ^ 2 ∧
      ∫ y, 1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 ≤
        100 / r ^ 2 * ∫ y, bump c r y ^ 2 := by
    set V := (volume (Metric.ball (0 : E3) 1)).toReal
    have V0 : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have vol {s : ℝ} (hs : 0 ≤ s) : volume.real (Metric.closedBall c s) = s ^ 3 * V := by
      rw [measureReal_def, Measure.addHaar_closedBall _ _ hs, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp [V]
    have cont := (bump_contDiff c r).continuous
    have dc a : Continuous fun y => fderiv ℝ (bump c r) y (EuclideanSpace.single a 1) :=
      ((bump_contDiff c r).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have ds a : HasCompactSupport fun y => fderiv ℝ (bump c r) y (EuclideanSpace.single a 1) :=
      (bump_compact c hr).fderiv_apply (𝕜 := ℝ) _
    have I1 : Integrable fun y => bump c r y ^ 2 := sq_int cont (bump_compact c hr)
    have ind (s d : ℝ) : Integrable (Set.indicator (Metric.closedBall c s) fun _ => d) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have low : 1 / 4 * ((r / 2) ^ 3 * V) ≤ ∫ y, bump c r y ^ 2 := by
      refine le_trans (le_of_eq ?_) (integral_mono (ind (r / 2) (1 / 4)) I1 fun y => bump_sq hr y)
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, vol (by positivity), smul_eq_mul]
      ring
    have up : ∫ y, 1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 ≤
        2 / r ^ 2 * (r ^ 3 * V) := by
      refine (integral_mono ?_ (ind r (2 / r ^ 2)) fun y => bump_grad hr y).trans (le_of_eq ?_)
      · refine (integrable_finsetSum _ fun a _ => ?_).const_mul _
        exact sq_int (dc a) (ds a)
      · rw [integral_indicator measurableSet_closedBall, setIntegral_const, vol hr.le, smul_eq_mul]
        ring
    refine ⟨lt_of_lt_of_le (by positivity) low, up.trans ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 100 / r ^ 2))
    have : 0 < r ^ 3 * V := by positivity
    have e : 100 / r ^ 2 * (1 / 4 * ((r / 2) ^ 3 * V)) = (100 / 32) / r ^ 2 * (r ^ 3 * V) := by ring
    rw [e]
    gcongr
    norm_num

  let tl {α : Type} (x : Fin (m + 1) → α) : Fin m → α := fun j => x j.succ

  have split_int {G : E3 → ℝ} {H : (Fin m → E3) → ℝ} (hG : Integrable G) (hH : Integrable H) :
      Integrable (fun x : Fin (m + 1) → E3 => G (x 0) * H (tl x)) ∧
        ∫ x : Fin (m + 1) → E3, G (x 0) * H (tl x) = (∫ y, G y) * ∫ y, H y := by
    have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0
    have e : (fun x : Fin (m + 1) → E3 => G (x 0) * H (tl x)) =
        (fun p : E3 × (Fin m → E3) => G p.1 * H p.2) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0 := by
      funext x
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      exact Or.inl rfl
    rw [e]
    refine ⟨(mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (hG.mul_prod hH), ?_⟩
    exact (mp.integral_comp (MeasurableEquiv.measurableEmbedding _) _).trans
      (integral_prod_mul G H)

  /- A new electron with spin `0` in the state `g`, next to the state `ψ`. -/
  let join (g : E3 → ℝ) (ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ)
      (s : Fin (m + 1) → Fin 2) (x : Fin (m + 1) → E3) : ℂ :=
    if s 0 = 0 then (g (x 0) : ℂ) * ψ (tl s) (tl x) else 0

  have join_contDiff {g : E3 → ℝ} {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ} (hg : ContDiff ℝ 1 g) (hψ : Admissible ψ) (s) : ContDiff ℝ 1 (join g ψ s) := by
    unfold join
    by_cases h : s 0 = 0
    · simp only [h, if_true]
      have h1 : ContDiff ℝ 1 fun x : Fin (m + 1) → E3 => (g (x 0) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (hg.comp (contDiff_apply ℝ E3 0))
      have h2 : ContDiff ℝ 1 fun x : Fin (m + 1) → E3 => tl x :=
        contDiff_pi.mpr fun j => contDiff_apply ℝ E3 j.succ
      exact h1.mul ((hψ.1 _).1.comp h2)
    · simp only [h, if_false]
      exact contDiff_const

  have join_grad0 {g : E3 → ℝ} {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ} (hg : ContDiff ℝ 1 g) (hψ : Admissible ψ) (s) (hs : s 0 = 0) (x) (a : Fin 3) :
      fderiv ℝ (join g ψ s) x (dir 0 a) =
        (fderiv ℝ g (x 0) (EuclideanSpace.single a 1) : ℂ) * ψ (tl s) (tl x) := by
    have h0 := (((join_contDiff hg hψ s).differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt (dir 0 a)
    refine h0.unique ?_
    have h1 := ((hg.differentiable (by norm_num) (x 0)).hasFDerivAt).hasLineDerivAt
      (EuclideanSpace.single a (1 : ℝ))
    have e (t : ℝ) : join g ψ s (x + t • dir 0 a) =
        (g (x 0 + t • EuclideanSpace.single a (1 : ℝ)) : ℂ) * ψ (tl s) (tl x) := by
      have e1 : (x + t • dir (0 : Fin (m + 1)) a) 0 = x 0 + t • EuclideanSpace.single a (1 : ℝ) := by
        simp [dir]
      have e2 : tl (x + t • dir (0 : Fin (m + 1)) a) = tl x := by
        funext j; simp [tl, dir]
      simp only [join, hs, if_true, e1, e2]
    unfold HasLineDerivAt at h1 ⊢
    simp only [e]
    exact h1.ofReal_comp.mul_const _

  have join_grad {g : E3 → ℝ} {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ} (hg : ContDiff ℝ 1 g) (hψ : Admissible ψ) (s) (hs : s 0 = 0) (x) (j : Fin m) (a : Fin 3) :
      fderiv ℝ (join g ψ s) x (dir j.succ a) = (g (x 0) : ℂ) * fderiv ℝ (ψ (tl s)) (tl x) (dir j a) := by
    have h0 := (((join_contDiff hg hψ s).differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt
      (dir j.succ a)
    refine h0.unique ?_
    have h1 := (((hψ.1 (tl s)).1.differentiable (by norm_num) (tl x)).hasFDerivAt).hasLineDerivAt (dir j a)
    have e (t : ℝ) : join g ψ s (x + t • dir j.succ a) =
        (g (x 0) : ℂ) * ψ (tl s) (tl x + t • dir j a) := by
      have e1 : (x + t • dir j.succ a) 0 = x 0 := by
        simp [dir]
      have e2 : tl (x + t • dir j.succ a) = tl x + t • dir j a := by
        funext i
        by_cases h : i = j
        · subst h; simp [tl, dir]
        · simp [tl, dir, h]
      simp only [join, hs, if_true, e1, e2]
    unfold HasLineDerivAt at h1 ⊢
    simp only [e]
    exact h1.const_mul _

  have join_perm {g : E3 → ℝ} {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ} (hψ : Admissible ψ) (e : Equiv.Perm (Fin m)) (s x) :
      join g ψ (s ∘ Equiv.Perm.decomposeFin.symm (0, e)) (x ∘ Equiv.Perm.decomposeFin.symm (0, e)) =
        ((Equiv.Perm.sign e : ℤ) : ℂ) * join g ψ s x := by
    have t {α : Type} (y : Fin (m + 1) → α) :
        tl (y ∘ Equiv.Perm.decomposeFin.symm (0, e)) = tl y ∘ e := by
      funext j; simp [tl]
    have z : Equiv.Perm.decomposeFin.symm (0, e) 0 = 0 := by simp
    unfold join
    simp only [Function.comp_apply, z, t, hψ.2]
    split_ifs <;> ring

  have coulomb_add {M : ℕ} (R : Fin M → E3) {r : ℝ} (hr : 0 < r) (x : Fin (m + 1) → E3)
      (hx : ∀ j : Fin m, r ≤ dist (x 0) (x j.succ)) :
      coulomb (fun _ => (Z : ℝ)) R x ≤ coulomb (fun _ => (Z : ℝ)) R (tl x) + m / r := by
    unfold coulomb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := m) (f := fun i => ∑ j, if i < j then 1 / dist (x i) (x j) else 0)]
    simp only [Fin.sum_univ_succ (n := m) (f := fun j => if _ < j then _ else _)]
    simp only [Fin.succ_lt_succ_iff, lt_irrefl, if_false, Fin.succ_pos, if_true, Fin.not_lt_zero, zero_add]
    have h1 : ∑ k : Fin M, -((Z : ℝ) / dist (x 0) (R k)) ≤ 0 :=
      Finset.sum_nonpos fun k _ => neg_nonpos.mpr (by positivity)
    have h2 : ∑ j : Fin m, 1 / dist (x 0) (x j.succ) ≤ m / r := by
      calc _ ≤ ∑ _j : Fin m, 1 / r := Finset.sum_le_sum fun j _ => by
            have := hx j
            gcongr
        _ = _ := by simp; ring
    unfold tl
    linarith

  have sum_spin (G : (Fin (m + 1) → Fin 2) → ℝ) (h0 : ∀ s, s 0 ≠ 0 → G s = 0) :
      ∑ s, G s = ∑ t : Fin m → Fin 2, G (Fin.cons 0 t) := by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    have : ∑ t, G ((Fin.consEquiv fun _ : Fin (m + 1) => Fin 2) (1, t)) = 0 :=
      Finset.sum_eq_zero fun t _ => h0 _ (by simp [Fin.consEquiv])
    rw [this, add_zero]
    rfl

  /- Number of permutations that fix `0`. -/
  let q (m : ℕ) : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0).card

  have q_pos : 0 < q m := Finset.card_pos.mpr ⟨1, by simp⟩

  have q_eq (i : Fin (m + 1)) :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = i).card = q m := by
    refine Finset.card_equiv (Equiv.mulLeft (Equiv.swap 0 i)) fun σ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
    constructor
    · intro h; rw [h, Equiv.swap_apply_right]
    · intro h
      have := congrArg (Equiv.swap 0 i) h
      simpa using this

  have fixed_rest {σ τ : Equiv.Perm (Fin (m + 1))} (h : σ 0 = τ 0) :
      ∃ e, τ = σ * Equiv.Perm.decomposeFin.symm (0, e) := by
    obtain ⟨⟨p, e⟩, hp⟩ := Equiv.Perm.decomposeFin.symm.surjective (σ⁻¹ * τ)
    have h0 : (σ⁻¹ * τ) 0 = 0 := by rw [Equiv.Perm.mul_apply, ← h]; simp
    rw [← hp, Equiv.Perm.decomposeFin_symm_apply_zero] at h0
    subst h0
    exact ⟨e, by rw [hp]; group⟩

  have alg (b : Equiv.Perm (Fin (m + 1)) → ℂ)
      (h1 : ∀ σ τ, σ 0 = τ 0 → b σ = b τ) (h2 : ∀ σ τ, σ 0 ≠ τ 0 → b σ = 0 ∨ b τ = 0) :
      ‖∑ σ, b σ‖ ^ 2 = q m * ∑ σ, ‖b σ‖ ^ 2 := by
    by_cases h : ∀ σ, b σ = 0
    · simp [h]
    · push Not at h
      obtain ⟨σ₀, h0⟩ := h
      have e (σ) : b σ = if σ 0 = σ₀ 0 then b σ₀ else 0 := by
        split_ifs with h
        · exact h1 _ _ h
        · exact (h2 _ _ h).resolve_right h0
      have e1 : ∑ σ, b σ = q m * b σ₀ := by
        rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.sum_filter, Finset.sum_const, q_eq, nsmul_eq_mul]
      have e2 : ∑ σ, ‖b σ‖ ^ 2 = q m * ‖b σ₀‖ ^ 2 := by
        have e3 (σ) : ‖b σ‖ ^ 2 = if σ 0 = σ₀ 0 then ‖b σ₀‖ ^ 2 else 0 := by
          rw [e σ]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun σ _ => e3 σ, ← Finset.sum_filter, Finset.sum_const, q_eq, nsmul_eq_mul]
      rw [e1, e2, norm_mul, mul_pow, Complex.norm_natCast]
      ring

  have perm_mp (σ : Equiv.Perm (Fin (m + 1))) :
      MeasurePreserving (fun x : Fin (m + 1) → E3 => x ∘ σ) volume volume := by
    have h := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => E3) σ.symm
    have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => E3) σ.symm) = fun x : Fin (m + 1) → E3 => x ∘ σ := ?_
    · rw [e] at h; exact h
    funext w i
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp

  have perm_emb (σ : Equiv.Perm (Fin (m + 1))) : MeasurableEmbedding fun x : Fin (m + 1) → E3 => x ∘ σ := by
    have : (fun x : Fin (m + 1) → E3 => x ∘ σ) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => E3) σ.symm) := by
      funext w i
      obtain ⟨j, rfl⟩ := σ.symm.surjective i
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      simp
    rw [this]
    exact MeasurableEquiv.measurableEmbedding _

  have sum_perm (σ : Equiv.Perm (Fin (m + 1))) (F : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℝ) :
      ∑ s, ∫ x, F (s ∘ σ) (x ∘ σ) = ∑ s, ∫ x, F s x := by
    have e (s) : ∫ x : Fin (m + 1) → E3, F (s ∘ σ) (x ∘ σ) = ∫ x, F (s ∘ σ) x :=
      (perm_mp σ).integral_comp (perm_emb σ) (F (s ∘ σ))
    simp only [e]
    exact (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))).sum_comp fun s => ∫ x, F s x

  have coulomb_perm (R : Fin 1 → E3) (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → E3) :
      coulomb (fun _ => (Z : ℝ)) R (x ∘ σ) = coulomb (fun _ => (Z : ℝ)) R x := by
    have two (y : Fin (m + 1) → E3) : ∑ i, ∑ j, (if i ≠ j then 1 / dist (y i) (y j) else 0) =
        2 * ∑ i, ∑ j, if i < j then 1 / dist (y i) (y j) else 0 := by
      have h1 : ∑ i, ∑ j, (if j < i then 1 / dist (y i) (y j) else 0) =
          ∑ i, ∑ j, if i < j then 1 / dist (y i) (y j) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [dist_comm]
      rw [two_mul]
      nth_rewrite 2 [← h1]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    have inv : ∑ i, ∑ j, (if i ≠ j then 1 / dist ((x ∘ σ) i) ((x ∘ σ) j) else 0) =
        ∑ i, ∑ j, if i ≠ j then 1 / dist (x i) (x j) else 0 := by
      rw [← Equiv.sum_comp σ fun i => ∑ j, if i ≠ j then 1 / dist (x i) (x j) else 0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp σ fun j => if σ i ≠ j then 1 / dist (x (σ i)) (x j) else 0]
      exact Finset.sum_congr rfl fun j _ => by simp
    rw [two, two] at inv
    unfold coulomb
    have att : ∑ i, ∑ k, -((Z : ℝ) / dist ((x ∘ σ) i) (R k)) = ∑ i, ∑ k, -((Z : ℝ) / dist (x i) (R k)) :=
      Equiv.sum_comp σ fun i => ∑ k, -((Z : ℝ) / dist (x i) (R k))
    rw [att]
    linarith

  /- One term of the antisymmetrization. -/
  let term (Φ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ) (σ : Equiv.Perm (Fin (m + 1)))
      (s : Fin (m + 1) → Fin 2) (x : Fin (m + 1) → E3) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * Φ (s ∘ σ) (x ∘ σ)

  have sign_norm (σ : Equiv.Perm (Fin (m + 1))) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

  have comp_contDiff (σ : Equiv.Perm (Fin (m + 1))) : ContDiff ℝ 1 fun x : Fin (m + 1) → E3 => x ∘ σ :=
    contDiff_pi.mpr fun j => contDiff_apply ℝ E3 (σ j)

  have term_contDiff {Φ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ} (h : ∀ s, ContDiff ℝ 1 (Φ s)) (σ s) : ContDiff ℝ 1 (term Φ σ s) :=
    contDiff_const.mul ((h _).comp (comp_contDiff σ))

  have term_compact {Φ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ} (h : ∀ s, HasCompactSupport (Φ s)) (σ s) : HasCompactSupport (term Φ σ s) := by
    have h1 : HasCompactSupport fun x : Fin (m + 1) → E3 => Φ (s ∘ σ) (x ∘ σ) :=
      (h (s ∘ σ)).comp_homeomorph (Homeomorph.piCongrLeft (Y := fun _ : Fin (m + 1) => E3) σ.symm) |> fun k => by
        convert k using 1
        funext x
        simp only [Function.comp_apply]
        congr 1
        funext i
        obtain ⟨j, rfl⟩ := σ.symm.surjective i
        change _ = Equiv.piCongrLeft (fun _ : Fin (m + 1) => E3) σ.symm x (σ.symm j)
        rw [Equiv.piCongrLeft_apply_apply]
        simp
    exact h1.mul_left

  have term_grad {Φ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ} (h : ∀ s, ContDiff ℝ 1 (Φ s)) (σ s) (x) (i : Fin (m + 1)) (a : Fin 3) :
      fderiv ℝ (term Φ σ s) x (dir (σ i) a) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * fderiv ℝ (Φ (s ∘ σ)) (x ∘ σ) (dir i a) := by
    have h0 := (((term_contDiff h σ s).differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt (dir (σ i) a)
    refine h0.unique ?_
    have h1 := (((h (s ∘ σ)).differentiable (by norm_num) (x ∘ σ)).hasFDerivAt).hasLineDerivAt (dir i a)
    have e (t : ℝ) : term Φ σ s (x + t • dir (σ i) a) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * Φ (s ∘ σ) (x ∘ σ + t • dir i a) := by
      have : (x + t • dir (σ i) a) ∘ σ = x ∘ σ + t • dir i a := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [dir]
        · simp [dir, hj]
      simp only [term, this]
    unfold HasLineDerivAt at h1 ⊢
    simp only [e]
    exact h1.const_mul _

  have term_en {Φ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ} (h : ∀ s, ContDiff ℝ 1 (Φ s)) (R : Fin 1 → E3) (σ s x) :
      en R (term Φ σ s) x = en R (Φ (s ∘ σ)) (x ∘ σ) := by
    unfold en
    rw [← Equiv.sum_comp σ fun i => ∑ a : Fin 3, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2]
    simp only [term_grad h, norm_mul, sign_norm, one_mul, coulomb_perm]
    simp only [term, norm_mul, sign_norm, one_mul]

  /- The antisymmetrization. -/
  let anti (Φ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ) (s : Fin (m + 1) → Fin 2) (x : Fin (m + 1) → E3) : ℂ :=
    ∑ σ, term Φ σ s x

  have anti_admissible {Φ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ} (h1 : ∀ s, ContDiff ℝ 1 (Φ s)) (h2 : ∀ s, HasCompactSupport (Φ s)) :
      Admissible (anti Φ) := by
    refine ⟨fun s => ⟨ContDiff.sum fun σ _ => term_contDiff h1 σ s, ?_⟩, fun π s x => ?_⟩
    · have : anti Φ s = ∑ σ, term Φ σ s := by funext x; simp [anti]
      rw [this]
      exact HasCompactSupport.finset_sum fun σ _ => term_compact h2 σ s
    · unfold anti
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
      simp only [term, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

  let c : E3 := EuclideanSpace.single 0 (ρ + 2 * r)
  have cn : ‖c‖ = ρ + 2 * r := by
    simp only [c, PiLp.norm_single]
    exact Real.norm_of_nonneg (by positivity)
  let g := bump c r
  have g1 : ContDiff ℝ 1 g := bump_contDiff c r
  have g2 : HasCompactSupport g := bump_compact c hr
  let Φ := join g ψ
  have f1 : ∀ s, ContDiff ℝ 1 (Φ s) := join_contDiff g1 ha
  -- where the joint state and its derivatives live
  let D : Set (Fin (m + 1) → E3) := {x | ‖x 0 - c‖ ≤ r ∧ ∀ j : Fin m, ‖x j.succ‖ ≤ ρ}
  have Dc : IsClosed D := by
    have e : D = {x | ‖x 0 - c‖ ≤ r} ∩ ⋂ j : Fin m, {x | ‖x j.succ‖ ≤ ρ} := by
      ext x; simp [D]
    rw [e]
    exact (isClosed_le (((continuous_apply (0 : Fin (m + 1))).sub continuous_const).norm)
      continuous_const).inter (isClosed_iInter fun j =>
        isClosed_le (continuous_apply (Fin.succ j)).norm continuous_const)
  have sup s x (h : Φ s x ≠ 0) : x ∈ D := by
    constructor
    · by_contra hlt
      refine h ?_
      have : g (x 0) = 0 := by simp [g, bump, bump_out hr (not_le.mp hlt).le]
      simp [Φ, join, this]
    · intro j
      by_contra hlt
      refine h ?_
      have : ψ (tl s) (tl x) = 0 := hs _ _ ⟨j, not_le.mp hlt⟩
      simp [Φ, join, this]
  have sup' s x v (h : fderiv ℝ (Φ s) x v ≠ 0) : x ∈ D := by
    have h1 : fderiv ℝ (Φ s) x ≠ 0 := fun e => h (by simp [e])
    exact closure_minimal (fun y hy => sup s y hy) Dc (support_fderiv_subset ℝ h1)
  have Dn {x} (hx : x ∈ D) (i) : ‖x i‖ ≤ ρ + 3 * r := by
    refine Fin.cases ?_ (fun j => (hx.2 j).trans (by linarith)) i
    have := norm_sub_norm_le (x 0) c
    linarith [hx.1]
  have Dd {x} (hx : x ∈ D) (j : Fin m) : r ≤ dist (x 0) (x j.succ) := by
    have h1 := norm_sub_norm_le c (x 0)
    have h2 := norm_sub_norm_le (x 0) (x j.succ)
    rw [norm_sub_rev] at h1
    rw [dist_eq_norm]
    linarith [hx.1, hx.2 j]
  have f2 s : HasCompactSupport (Φ s) := by
    refine HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin (m + 1) =>
      isCompact_closedBall (0 : E3) (ρ + 3 * r)) fun x hx => ?_
    by_contra h
    exact hx fun i _ => by simpa using Dn (sup s x h) i
  -- terms with different positions of the new electron have disjoint supports
  have sep {σ τ : Equiv.Perm (Fin (m + 1))} (h : σ 0 ≠ τ 0) {x : Fin (m + 1) → E3}
      (h1 : x ∘ σ ∈ D) (h2 : x ∘ τ ∈ D) : False := by
    obtain ⟨j, hj⟩ : ∃ j : Fin m, σ j.succ = τ 0 := by
      have h3 : σ.symm (τ 0) ≠ 0 := fun e => h (σ.symm_apply_eq.mp e).symm
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h3
      exact ⟨j, by rw [hj]; simp⟩
    have a1 := h1.2 j
    have a2 := h2.1
    simp only [Function.comp_apply, hj] at a1 a2
    have := norm_sub_norm_le c (x (τ 0))
    rw [norm_sub_rev] at this
    linarith
  have same {σ τ : Equiv.Perm (Fin (m + 1))} (h : σ 0 = τ 0) (s) : term Φ σ s = term Φ τ s := by
    obtain ⟨e, rfl⟩ := fixed_rest h
    funext x
    have h1 := join_perm (g := g) ha e (s ∘ σ) (x ∘ σ)
    simp only [term, Equiv.Perm.coe_mul, ← Function.comp_assoc, Φ, h1, Equiv.Perm.sign_mul]
    have h2 : Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, e)) = Equiv.Perm.sign e := by simp
    rw [h2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  have pn s x : ‖anti Φ s x‖ ^ 2 = q m * ∑ σ, ‖term Φ σ s x‖ ^ 2 := by
    refine alg _ (fun σ τ h => by rw [same h]) fun σ τ h => ?_
    by_contra hne
    push Not at hne
    exact sep h (sup _ _ (right_ne_zero_of_mul hne.1)) (sup _ _ (right_ne_zero_of_mul hne.2))
  have pg s x i a : ‖fderiv ℝ (anti Φ s) x (dir i a)‖ ^ 2 =
      q m * ∑ σ, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2 := by
    have e : fderiv ℝ (anti Φ s) x (dir i a) = ∑ σ, fderiv ℝ (term Φ σ s) x (dir i a) := by
      have h := HasFDerivAt.fun_sum (u := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
        ((term_contDiff f1 σ s).differentiable (by norm_num) x).hasFDerivAt
      have h2 : fderiv ℝ (anti Φ s) x = _ := h.fderiv
      rw [h2]; simp
    rw [e]
    refine alg _ (fun σ τ h => by rw [same h]) fun σ τ h => ?_
    by_contra hne
    push Not at hne
    have k (σ : Equiv.Perm (Fin (m + 1))) (h : fderiv ℝ (term Φ σ s) x (dir i a) ≠ 0) : x ∘ σ ∈ D := by
      obtain ⟨j, rfl⟩ := σ.surjective i
      rw [term_grad f1] at h
      exact sup' _ _ _ (right_ne_zero_of_mul h)
    exact sep h (k σ hne.1) (k τ hne.2)
  have pe s x : en R (anti Φ s) x = q m * ∑ σ, en R (term Φ σ s) x := by
    unfold en
    simp only [pn, pg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ σ, ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2 =
        ∑ i, ∑ a : Fin 3, ∑ σ, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [this]
    simp only [← Finset.mul_sum]
    ring
  set Q : ℝ := q m * Fintype.card (Equiv.Perm (Fin (m + 1)))
  have Q0 : 0 < Q := mul_pos (Nat.cast_pos.mpr q_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have A := anti_admissible f1 f2
  have total (F : ((Fin (m + 1) → E3) → ℂ) → (Fin (m + 1) → E3) → ℝ)
      (hi : ∀ σ s, Integrable (F (term Φ σ s)))
      (hp : ∀ s x, F (anti Φ s) x = q m * ∑ σ, F (term Φ σ s) x)
      (ht : ∀ σ s x, F (term Φ σ s) x = F (Φ (s ∘ σ)) (x ∘ σ)) :
      ∑ s, ∫ x, F (anti Φ s) x = Q * ∑ s, ∫ x, F (Φ s) x := by
    simp only [hp]
    have e (s) : ∫ x, (q m : ℝ) * ∑ σ, F (term Φ σ s) x = q m * ∑ σ, ∫ x, F (term Φ σ s) x := by
      rw [integral_const_mul, integral_finsetSum _ fun σ _ => hi σ s]
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [ht, sum_perm _ fun s x => F (Φ s) x]
    simp [Q]
    ring
  have Ntot : normSq (anti Φ) = Q * normSq Φ :=
    total (fun f x => ‖f x‖ ^ 2) (fun σ s => mass_int (term_contDiff f1 σ s) (term_compact f2 σ s))
      pn fun σ s x => by
        change ‖_ * _‖ ^ 2 = _
        rw [norm_mul, sign_norm, one_mul]
  have Etot : ∑ s, ∫ x, en R (anti Φ s) x = Q * ∑ s, ∫ x, en R (Φ s) x :=
    total (en R) (fun σ s => en_int (term_contDiff f1 σ s) (term_compact f2 σ s)) pe
      fun σ s x => term_en f1 R σ s x
  -- the joint state
  obtain ⟨n0, kb⟩ := bump_ratio c hr
  set ng := ∫ y, g y ^ 2
  have Ig : Integrable fun y => g y ^ 2 := sq_int g1.continuous g2
  have Ik : Integrable fun y => 1 / 2 * ∑ a : Fin 3, (fderiv ℝ g y (EuclideanSpace.single a 1)) ^ 2 := by
    refine (integrable_finsetSum _ fun a _ => ?_).const_mul _
    exact sq_int ((g1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (g2.fderiv_apply (𝕜 := ℝ) _)
  have In t : Integrable fun x => ‖ψ t x‖ ^ 2 := mass_int (ha.1 t).1 (ha.1 t).2
  have Ie t : Integrable (en R (ψ t)) := en_int (ha.1 t).1 (ha.1 t).2
  have z0 (t : Fin m → Fin 2) : (Fin.cons 0 t : Fin (m + 1) → Fin 2) 0 = 0 := rfl
  have zt (t : Fin m → Fin 2) : tl (Fin.cons 0 t : Fin (m + 1) → Fin 2) = t := by funext j; simp [tl]
  have off (s : Fin (m + 1) → Fin 2) (h : s 0 ≠ 0) : Φ s = fun _ => 0 := by
    funext x; simp [Φ, join, h]
  have NΦ : normSq Φ = ng * normSq ψ := by
    unfold normSq
    rw [sum_spin _ fun s h => by simp [off s h], Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← (split_int Ig (In t)).2]
    congr 1
    funext x
    simp [Φ, join, z0, zt, mul_pow]
  have EΦ : ∑ s, ∫ x, en R (Φ s) x ≤ ng * ((∑ t, ∫ x, en R (ψ t) x) + (100 / r ^ 2 + m / r) * normSq ψ) := by
    rw [sum_spin _ fun s h => by simp [off s h, en]]
    unfold normSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have I3 : Integrable fun x => en R (ψ t) x + m / r * ‖ψ t x‖ ^ 2 := (Ie t).add ((In t).const_mul _)
    obtain ⟨a1, a2⟩ := split_int Ik (In t)
    obtain ⟨b1, b2⟩ := split_int Ig I3
    have pt (x) : en R (Φ (Fin.cons 0 t)) x ≤
        (1 / 2 * ∑ a : Fin 3, (fderiv ℝ g (x 0) (EuclideanSpace.single a 1)) ^ 2) * ‖ψ t (tl x)‖ ^ 2 +
          g (x 0) ^ 2 * (en R (ψ t) (tl x) + m / r * ‖ψ t (tl x)‖ ^ 2) := by
      have v : ‖Φ (Fin.cons 0 t) x‖ ^ 2 = g (x 0) ^ 2 * ‖ψ t (tl x)‖ ^ 2 := by
        simp [Φ, join, z0, zt, mul_pow]
      have d0 a : ‖fderiv ℝ (Φ (Fin.cons 0 t)) x (dir 0 a)‖ ^ 2 =
          (fderiv ℝ g (x 0) (EuclideanSpace.single a 1)) ^ 2 * ‖ψ t (tl x)‖ ^ 2 := by
        rw [join_grad0 g1 ha _ (z0 t), zt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have d1 j a : ‖fderiv ℝ (Φ (Fin.cons 0 t)) x (dir (Fin.succ j) a)‖ ^ 2 =
          g (x 0) ^ 2 * ‖fderiv ℝ (ψ t) (tl x) (dir j a)‖ ^ 2 := by
        rw [join_grad g1 ha _ (z0 t), zt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have pot : coulomb (fun _ => (Z : ℝ)) R x * ‖Φ (Fin.cons 0 t) x‖ ^ 2 ≤
          (coulomb (fun _ => (Z : ℝ)) R (tl x) + m / r) * ‖Φ (Fin.cons 0 t) x‖ ^ 2 := by
        by_cases h : Φ (Fin.cons 0 t) x = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (coulomb_add R hr x (Dd (sup _ _ h))) (by positivity)
      unfold en
      rw [Fin.sum_univ_succ]
      simp only [d0, d1, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [v] at pot ⊢
      linarith
    refine (integral_mono (en_int (f1 _) (f2 _)) (a1.add b1) pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add a1 b1, a2, b2, integral_add (Ie t) ((In t).const_mul _),
      integral_const_mul (m / r : ℝ)]
    have nn : 0 ≤ ∫ x, ‖ψ t x‖ ^ 2 := integral_nonneg fun x => by positivity
    have := mul_le_mul_of_nonneg_right kb nn
    change _ ≤ 100 / r ^ 2 * ng * _ at this
    linarith
  have N0 : 0 < normSq ψ := lt_of_le_of_ne
    (Finset.sum_nonneg fun t _ => integral_nonneg fun x => by positivity) hn.symm
  have N1 : 0 < normSq (anti Φ) := by
    rw [Ntot, NΦ]
    exact mul_pos Q0 (mul_pos n0 N0)
  refine ⟨anti Φ, A, N1.ne', fun s x ⟨i, hi⟩ => ?_, ?_⟩
  · refine Finset.sum_eq_zero fun σ _ => ?_
    have : Φ (s ∘ σ) (x ∘ σ) = 0 := by
      by_contra h
      have := Dn (sup _ _ h) (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      linarith
    simp [term, this]
  · rw [energy A, energy ha, div_le_iff₀ N1, Etot, Ntot, NΦ]
    set E := ∑ t, ∫ x, en R (ψ t) x
    have e : (E / normSq ψ + (100 / r ^ 2 + m / r)) * (Q * (ng * normSq ψ)) =
        Q * (ng * (E + (100 / r ^ 2 + m / r) * normSq ψ)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left EΦ Q0.le

end

section
lemma support_radius {n : ℕ} {ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ}
    (h : Admissible ψ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ s x, (∃ i, ρ < ‖x i‖) → ψ s x = 0 := by
  have hc : IsCompact (⋃ s, tsupport (ψ s)) := isCompact_iUnion (fun s => (h.1 s).2)
  obtain ⟨L,b⟩ := hc.isBounded.exists_norm_le
  refine ⟨max L 0, le_max_right _ _, ?_⟩
  rintro s x ⟨i,hi⟩
  by_contra he
  have a := b x (Set.mem_iUnion.mpr ⟨s,subset_tsupport _ he⟩)
  exact hi.not_ge ((norm_le_pi_norm x i).trans (a.trans (le_max_left _ _)))

lemma large_ball (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 100 / r ^ 2 + (n:ℝ) / r ≤ ε := by
  let r : ℝ := 1 + (100+n)/ε
  have h : 1 ≤ r := by unfold r;exact le_add_of_nonneg_right (by positivity)
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one h
  have f : 100+(n:ℝ) ≤ ε*r := by
    unfold r
    rw [mul_add,mul_one,mul_div_cancel₀ _ he.ne']
    linarith only [he]
  refine ⟨r,hr,?_⟩
  field_simp
  linarith only [mul_le_mul_of_nonneg_right f hr.le, h]

lemma padding_transfer {m Z : ℕ}
    (pad : ∀ {r ρ : ℝ}, 0 < r → 0 ≤ ρ →
      ∀ {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ}, Admissible ψ → normSq ψ ≠ 0 →
      (∀ s x, (∃ i, ρ < ‖x i‖) → ψ s x = 0) →
      ∃ Ψ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ, Admissible Ψ ∧ normSq Ψ ≠ 0 ∧
      (∀ s x, (∃ i, ρ + 3 * r < ‖x i‖) → Ψ s x = 0) ∧
      (kinetic Ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Ψ) / normSq Ψ ≤
        (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ + (100 / r ^ 2 + m / r)) :
    atomEnergy (m+1) Z ≤ atomEnergy m Z := by
  obtain ⟨ψ,h,hp⟩ := has_trial m
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,ψ,h,hp,rfl⟩
  rintro _ ⟨φ,hφ,hq,rfl⟩
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨ρ,hρ,hb⟩ := support_radius hφ
  obtain ⟨r,hr,hε⟩ := large_ball m he
  obtain ⟨Ψ,hΨ,hP,_,hE⟩ := pad hr hρ hφ hq hb
  have a := (le_div_iff₀ ((norm_nonneg_all Ψ).lt_of_ne hP.symm)).mpr (trial_upper hΨ hP Z)
  exact a.trans (hE.trans (by gcongr))

end

lemma nonincreasing (m Z : ℕ) :
    atomEnergy (m+1) Z ≤ atomEnergy m Z :=
  padding_transfer (add_one Z)

-- A singlet upper bound with a cubic estimate for its repulsion
-- Source: https://github.com/bigdog69-lab/open-math-agents/blob/b801a0d171126b3c945300f61e310c041dbe7795/reductions/atomic-ionization-energies-convexity.R1.H2.R1.lean
namespace GroundPair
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

section
/-- Polynomial tangent for the angular part of the singlet product. -/
lemma cubic_chord {u v : ℝ} (hv : 0 ≤ v) (eq : u = 1-2*v^2) :
    v ≤ (5674609 - 2776275*u - 925101*u^2 - 531441*u^3) / 7962624 := by
  rw [eq]
  have h : 0 ≤ 8*(9*v-8)^2*(9*v-4)^2*(81*v^2+216*v+176) := by positivity
  linarith only [h]

end

section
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

end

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

end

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

end

end GroundPair

-- The seventh electron of beryllium
namespace BeSeven

lemma point_ratios {r s L X d : ℝ} (hr : 0 < L) (hd : 0 < d) (h : L = r+s)
    (hi : 2*X = r^2+s^2-d^2) :
    r*s/L^2=(1- (r-s)^2/d^2*(d/L)^2)/4 ∧
    X/L^2=(1-2*(r*s/L^2)-(d/L)^2)/2 ∧
    L^2*(1-2*(r*s/L^2))=r^2+s^2 := by
  subst L
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    linarith only [hi]
  · field_simp
    ring

lemma pair_scale {r s L X p z : ℝ} (hr : 0 < L)
    (hp : p=r*s/L^2) (hz : z=X/L^2) :
    L*(1*z + 20/7*(p*z) + 4*(z^2-p^2/3) + 45/7*(z^3-3/5*z*p^2)) =
      1*(X/L) + 20/7*(r*s*X/L^3) +
         4*((X^2-r^2*s^2/3)/L^3) +
         45/7*((X^3-3/5*X*r^2*s^2)/L^5) := by
  subst z p
  field_simp

lemma pair_energy_scale {k B G W L t d r s p : ℝ} (hr : 0 < L)
    (ht : t=d/L) (he : L^2*(1-2*p) = r^2+s^2) (hw : L*W=G)
    (h : t*(k+B*t+W) ≤ 1-2*p) :
    (k*L+G)*d + B*d^2 ≤ r^2+s^2 := by
  have e : L*t=d := by rw [ht,mul_div_cancel₀ _ hr.ne']
  rw [← he,← hw,← e]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg L)]

lemma distance_charge {R S d : ℝ} (hd : 0 < d) (hr : d^2 ≤ 2*R) (hs : S=R+17/100) :
    (421/3000-R/S/42)*d ≤ 17/100+11/450*d^2 := by
  have hR : 0 ≤ R := by linarith only [hr,sq_nonneg d]
  have hS : 0 < S := by rw [hs]; positivity
  rcases le_total (17/100) R with hi|hi
  · have h : 1/2 ≤ R/S := (le_div_iff₀ hS).mpr (by linarith only [hi,hs])
    linarith only [mul_le_mul_of_nonneg_right h hd.le, hd, sq_nonneg (d-263/100)]
  · have h : 0 ≤ R/S := by positivity
    have h1 : d ≤ 1 := by nlinarith only [hr,hi,sq_nonneg (d-1)]
    linarith only [mul_nonneg h hd.le,h1,sq_nonneg d]

open scoped RealInnerProductSpace

lemma harmonics_est {R S : ℝ} (hs : S=R+17/100)
    (x y : E3) (hd : 0 < dist x y) (hR : ‖x‖^2+‖y‖^2 ≤ R) :
    445/576*(‖x‖+‖y‖) + (421/3000-R/S/42) + (
      1*(⟪x,y⟫/(‖x‖+‖y‖)) + 20/7*(‖x‖*‖y‖*⟪x,y⟫/(‖x‖+‖y‖)^3) +
         4*((⟪x,y⟫^2-‖x‖^2*‖y‖^2/3)/(‖x‖+‖y‖)^3) +
         45/7*((⟪x,y⟫^3-3/5*⟪x,y⟫*‖x‖^2*‖y‖^2)/(‖x‖+‖y‖)^5)) ≤
      (‖x‖^2 + ‖y‖^2 + 2*(17/200)) / dist x y := by
  have ht : dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm x y
  have hl := hd.trans_le ht
  have ha : |‖x‖-‖y‖| ≤ dist x y := abs_norm_sub_norm_le x y
  have hu : (‖x‖-‖y‖)^2/(dist x y)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (sq_le_sq.mpr (by rwa [abs_of_pos hd]))
  have hi : 2*⟪x,y⟫ = ‖x‖^2+‖y‖^2-(dist x y)^2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
    ring
  obtain ⟨a,b,c⟩ := point_ratios hl hd rfl hi
  have hlo := div_nonneg hd.le hl.le
  have hhi := (div_le_one hl).mpr ht
  have f := angle_panel hlo hhi (by positivity) hu a b
  have o := pair_energy_scale hl rfl c (pair_scale hl rfl rfl) f
  have h := distance_charge hd (show (dist x y)^2 ≤ 2*R by
    linarith only [hR, sq_nonneg (‖x‖-‖y‖),pow_le_pow_left₀ hd.le ht 2]) hs
  apply (le_div_iff₀ hd).mpr
  linarith only [o,h]

lemma geom_cost (x : Fin 7 → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x)
    {R S : ℝ} (hr : R = ∑ i, ‖x i‖^2) (hs : S = R + 17/100) :
    4 * (∑ i, ‖x i‖) + 2947/1000 ≤
      (∑ i, (‖x i‖^2+17/200)*∑ j, 1/dist (x i) (x j)) + R/S/2 := by
  have hR (i j : Fin 7) (h : i ≠ j) : ‖x i‖^2+‖x j‖^2 ≤ R := by
    rw [hr]
    have hsub : ({i,j} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
    have a := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => ‖x k‖^2)
      hsub (fun _ _ _ => sq_nonneg _)
    simpa [Finset.sum_insert,h] using a
  let G : Fin 7 → Fin 7 → ℝ := fun i j =>
        1*(⟪x i,x j⟫/(‖x i‖+‖x j‖)) + 20/7*(‖x i‖*‖x j‖*⟪x i,x j⟫/(‖x i‖+‖x j‖)^3) +
         4*((⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3)/(‖x i‖+‖x j‖)^3) +
         45/7*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5)
  have q := sum_geom (c:=421/3000-R/S/42) (b:=17/200) (k:=445/576) x G
    (fun i => harmonic_diag (x i) (hx i)) (harmonic_nonneg x hx)
    (fun i j h => harmonics_est hs (x i) (x j) (dist_pos.mpr (hinj.ne h)) (hR i j h))
  push_cast at q
  linarith only [q]

end BeSeven

-- Recover the threshold term after omitting an electron
namespace BeSeven

lemma atom_pairs (x : Fin 7 → E3) :
    (∑ i, ∑ j, 1/dist (x i) (x j)) =
    2*(coulomb (fun _ : Fin 1 => 4) (fun _ => 0) x + 4*(∑ i, 1/‖x i‖)) := by
  let w (i j : Fin 7) := if i < j then 1 / dist (x i) (x j) else 0
  have ds (i j) : 1/dist (x i) (x j) = w i j + w j i := by
    unfold w
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    · subst j; simp
    · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add, dist_comm]
  have a := expand_atom (f:=fun _ => (1:ℂ)) 4 x
  simp only [norm_one, one_pow, mul_one] at a
  have h : (∑ i, ∑ j, 1/dist (x i) (x j)) = ∑ i, ∑ j, (w i j+w j i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ds i j
  rw [h,a]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => w j i)]
  unfold w
  ring

lemma potential_budget (x : Fin 7 → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x)
    {S E : ℝ} (hs : S = (∑ i, ‖x i‖^2) + 17/100) (hE : E ≤ -(67/5)) :
    (∑ i, ‖x i‖^2*coulomb (fun _ : Fin 1 => 4) (fun _ => 0) (x ∘ i.succAbove)) +
      261/350*7 ≤
    S*coulomb (fun _ : Fin 1 => 4) (fun _ => 0) x + (∑ i, ‖x i‖^2)/S/2 +
      17/100*4*(∑ i, 1/‖x i‖) - 17/100*E := by
  let V := fun y : Fin 7 → E3 => coulomb (fun _ : Fin 1 => 4) (fun _ => 0) y
  have e (i : Fin 7) :
      (‖x i‖^2+17/200)*(∑ j, 1/dist (x i) (x j)) =
      ‖x i‖^2*V x -
        ‖x i‖^2*coulomb (fun _ : Fin 1 => 4) (fun _ => 0) (x ∘ i.succAbove) +
        4*‖x i‖ + 17/200*(∑ j, 1/dist (x i) (x j)) := by
    unfold V
    rw [← mul_sub, omit_coulomb_diff]
    have hi := hx i
    generalize (∑ j, 1/dist (x i) (x j)) = W
    field_simp
    ring
  have a := geom_cost x hx hinj rfl hs
  have ev := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => e i
  rw [ev, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, atom_pairs] at a
  unfold V at a
  rw [hs] at a ⊢
  linarith only [a,hE]

/-- Each electron is omitted with weight r². The extra constant in
the total multiplier pays for kinetic energy, attraction and the threshold. -/
lemma one_balance {r z b m F V U K G D E S c : ℝ}
    (h : S*K + D + (r/S)*m ≤ G) :
    r*(1/2*(F-K) + V*m - E*m) + (1/2*((r+b)*K) - b*z*(U*m) + c*m + 1/2*D) ≤
      r*(1/2*F-E*m) + (r*V-b*z*U+c)*m + (b*K+(G-S*K))/2 - (r/S)*m/2 := by
  linarith only [h]

lemma total_balance {N : ℕ} {r U V K G D : Fin N → ℝ} {z b m P E S c : ℝ}
    (hS : S = (∑ i, r i) + b) (hm : 0 ≤ m)
    (hV : (∑ i, r i*V i) + c*N ≤ S*P + (∑ i, r i)/S/2 + b*z*(∑ i, U i) - b*E)
    (hK : ∀ i, S*K i + D i + (r i/S)*m ≤ G i) :
    (∑ i, (r i*(1/2*((∑ j, K j)-K i) + V i*m - E*m) +
      (1/2*((r i+b)*K i) - b*z*(U i*m) + c*m + 1/2*D i))) ≤
      1/2*(∑ i, G i) + P*(S*m) - E*(S*m) := by
  have a := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => one_balance (F:=∑ j,K j) (E:=E) (V:=V i) (U:=U i)
      (c:=c) (z:=z) (b:=b) (hK i))
  refine a.trans ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  rw [hS] at hV ⊢
  linarith only [mul_le_mul_of_nonneg_right hV hm]

end BeSeven

-- Spherical Poincaré estimate from the Gaussian rotation argument of @waltcf
-- Source: https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean
section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace BeSeven

lemma fr : Module.finrank ℝ E3 = 3 := by simp

lemma polar_l {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    ∫⁻ x, F x = ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * F (t • (ω : E3))) ∂sg := by
  intro sg
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫⁻ x, F x = ∫⁻ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂(Measure.comap (Subtype.val) (volume : Measure E3)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl]
    rw [← lintegral_add_compl F (measurableSet_singleton (0:E3)).compl]
    simp
  have hg : Measurable (fun p : ↥(Metric.sphere (0 : E3) 1) × Ioi (0:ℝ) => F ((p.2 : ℝ) • (p.1 : E3))) := by
    refine hF.comp ?_
    fun_prop
  have h2 : ∫⁻ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂(Measure.comap (Subtype.val) (volume : Measure E3)) =
      ∫⁻ p, F ((p.2 : ℝ) • (p.1 : E3)) ∂(sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.lintegral_comp hg]
    refine lintegral_congr fun x => ?_
    congr 1
    have hx : (x : E3) ≠ 0 := x.2
    simp [smul_smul, norm_ne_zero_iff.2 hx]
  rw [h1, h2, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hm : Measurable (fun t : Ioi (0:ℝ) => ENNReal.ofReal ((t:ℝ) ^ 2)) := by fun_prop
  rw [fr, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm (by exact hg.comp (by fun_prop : Measurable fun t : Ioi (0:ℝ) => (ω, t)))]
  simp only [Pi.mul_apply]
  exact lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ => ENNReal.ofReal (t ^ 2) * F (t • (ω:E3)))

/-- unit vector in the direction of `x` -/

lemma un_smul {t : ℝ} (ht : 0 < t) (ω : ↥(Metric.sphere (0 : E3) 1)) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    un (t • (ω:E3)) = ω := by
  intro un
  have : ‖(ω:E3)‖ = 1 := by simpa using ω.2
  unfold un
  rw [norm_smul, this, mul_one, Real.norm_of_nonneg ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma meas_un :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    Measurable un := by
  intro un
  unfold un; fun_prop

lemma Ga_pos (x : E3) :
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    0 < Ga x := by
  intro Ga
  exact exp_pos _

lemma cont_Ga :
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    Continuous Ga := by
  intro Ga
  unfold Ga; fun_prop

lemma kk_pos :
    let kk : ℝ := √(Real.pi / 2);
    0 < kk := by
  intro kk
  unfold kk; positivity

/-- radial Gaussian moments -/

lemma mom (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * Real.sqrt (Real.pi/2)) (h0 : 0 ≤ c) :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := by
  intro kk
  have kk_pos : 0 < kk := @kk_pos
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := 1/2) (by norm_num)
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by norm_num)
  rw [hc] at h
  have e : ∀ t ∈ Ioi (0:ℝ), t ^ (n:ℝ) * exp (-(1/2) * t ^ (2:ℝ)) = t ^ n * exp (-(1/2) * t ^ 2) := by
    intro t _; rw [Real.rpow_natCast, Real.rpow_two]
  rw [setIntegral_congr_fun measurableSet_Ioi e] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · by_contra hn
    rw [integral_undef hn] at h
    rcases h0.eq_or_lt with h' | h'
    · have hG : 0 < Gamma (((n:ℝ)+1)/2) := Gamma_pos_of_pos (by positivity)
      rw [← h', zero_mul] at hc
      have : 0 < (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) := by positivity
      linarith
    · have := mul_pos h' kk_pos; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : (0:ℝ) < t := ht
    positivity

lemma half_rpow : (1/2:ℝ) ^ (-(1:ℝ)/2) = √2 := by
  rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  norm_num

lemma kk_eq :
    let kk : ℝ := √(Real.pi / 2);
    √2 * (1/2) * √π = kk := by
  intro kk
  unfold kk
  rw [Real.sqrt_div pi_pos.le]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : 0 < √2 := by positivity
  field_simp
  nlinarith

lemma mom0 :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 0 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := by
  intro kk
  have mom : ∀ (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * kk) (h0 : 0 ≤ c), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := @mom
  have kk_eq : √2 * (1/2) * √π = kk := @kk_eq
  have := mom 0 1 (by
    have : ((0:ℕ):ℝ) = 0 := by norm_num
    rw [this, zero_add, half_rpow, Gamma_one_half_eq, kk_eq, one_mul]) (by norm_num)
  rwa [one_mul] at this

lemma mom2 :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := by
  intro kk
  have mom : ∀ (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * kk) (h0 : 0 ≤ c), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := @mom
  have kk_eq : √2 * (1/2) * √π = kk := @kk_eq
  have := mom 2 1 (by
    have e1 : (-(((2:ℕ):ℝ)+1)/2) = -(1:ℝ)/2 + (-1) := by push_cast; norm_num
    have e2 : ((((2:ℕ):ℝ)+1)/2) = 1/2 + 1 := by push_cast; norm_num
    rw [e1, e2, Real.rpow_add (by norm_num), half_rpow, Gamma_add_one (by norm_num), Gamma_one_half_eq, ← kk_eq, Real.rpow_neg_one]
    ring) (by norm_num)
  rwa [one_mul] at this

lemma mom4 :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 4 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (3 * kk) := by
  intro kk
  have mom : ∀ (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * kk) (h0 : 0 ≤ c), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := @mom
  have kk_eq : √2 * (1/2) * √π = kk := @kk_eq
  exact mom 4 3 (by
    have e1 : (-(((4:ℕ):ℝ)+1)/2) = -(1:ℝ)/2 + (-1) + (-1) := by push_cast; norm_num
    have e2 : ((((4:ℕ):ℝ)+1)/2) = 1/2 + 1 + 1 := by push_cast; norm_num
    rw [e1, e2, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), half_rpow, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num), Gamma_one_half_eq, ← kk_eq, Real.rpow_neg_one]
    ring) (by norm_num)

lemma gpol_aux (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w)
    (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := by
  intro sg un
  have meas_un : Measurable un := @meas_un
  have polar_l : ∀ {F : E3 → ℝ≥0∞} (hF : Measurable F), ∫⁻ x, F x = ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * F (t • (ω : E3))) ∂sg := @polar_l
  have un_smul : ∀ {t : ℝ} (ht : 0 < t) (ω : ↥(Metric.sphere (0 : E3) 1)), un (t • (ω:E3)) = ω := @un_smul
  have hm : Measurable (fun x : E3 => ENNReal.ofReal (w ‖x‖) * H (un x)) :=
    (hw.comp measurable_norm).ennreal_ofReal.mul (hH.comp meas_un)
  have hH' : Measurable (fun ω : ↥(Metric.sphere (0 : E3) 1) => H ω) := hH.comp measurable_subtype_coe
  rw [polar_l hm, ← lintegral_const_mul _ hH']
  refine lintegral_congr fun ω => ?_
  have hω : ‖(ω:E3)‖ = 1 := by simpa using ω.2
  have : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (w ‖t • (ω:E3)‖) * H (un (t • (ω:E3)))) =
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) * H ω := by
    intro t ht
    have ht' : (0:ℝ) < t := ht
    rw [un_smul ht', norm_smul, hω, mul_one, Real.norm_of_nonneg ht'.le, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_mul_const _ (by fun_prop), hc]

lemma gpol {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := by
  intro sg un Ga kk
  have gpol_aux : ∀ (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w) (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_aux
  have mom2 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := @mom2
  refine gpol_aux 0 _ (w := fun t => exp (-(1/2) * t ^ 2)) (by fun_prop) ?_ hH
  rw [← mom2]
  refine lintegral_congr fun t => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]

lemma gpol_inv {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x * (‖x‖⁻¹) ^ 2) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := by
  intro sg un Ga kk
  have gpol_aux : ∀ (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w) (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_aux
  have mom0 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 0 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := @mom0
  refine gpol_aux 0 _ (w := fun t => exp (-(1/2) * t ^ 2) * (t⁻¹) ^ 2) (by fun_prop) ?_ hH
  rw [← mom0]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : (0:ℝ) < t := ht
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

lemma g_mass :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x) = ENNReal.ofReal kk * sg univ := by
  intro sg Ga kk
  let un (x : E3) : E3 := ‖x‖⁻¹ • x
  have gpol : ∀ {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (Ga x) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol
  have := gpol (H := fun _ => 1) measurable_const
  simpa using this

lemma g_sq :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x * ‖x‖ ^ 2) = ENNReal.ofReal (3 * kk) * sg univ := by
  intro sg Ga kk
  let un (x : E3) : E3 := ‖x‖⁻¹ • x
  have gpol_aux : ∀ (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w) (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_aux
  have mom4 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 4 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (3 * kk) := @mom4
  have := gpol_aux 0 (ENNReal.ofReal (3 * kk)) (w := fun t => exp (-(1/2) * t ^ 2) * t ^ 2) (by fun_prop) (by
    rw [← mom4]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring) (H := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, one_mul] at this
  exact this

end BeSeven

end

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace BeSeven

lemma mp_sh2 (b : ℝ) : MeasurePreserving (fun p : E3 × E3 => (p.1, p.2 + b • p.1)) (volume.prod volume) (volume.prod volume) := (MeasurePreserving.id (volume : Measure E3)).skew_product (g := fun x y => y + b • x) (by fun_prop)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right (volume : Measure E3) (b • x)).map_eq)

lemma mp_sh1 (a : ℝ) : MeasurePreserving (fun p : E3 × E3 => (p.1 + a • p.2, p.2)) (volume.prod volume) (volume.prod volume) := (Measure.measurePreserving_swap.comp (mp_sh2 a)).comp Measure.measurePreserving_swap

lemma mp_rot {θ : ℝ} (h : sin θ ≠ 0) : MeasurePreserving
    (fun p : E3 × E3 => (cos θ • p.1 + sin θ • p.2, (-sin θ) • p.1 + cos θ • p.2)) (volume.prod volume) (volume.prod volume) := by
  have := ((mp_sh1 ((1 - cos θ) / sin θ)).comp (mp_sh2 (-sin θ))).comp (mp_sh1 ((1 - cos θ) / sin θ))
  convert this using 1
  funext p
  have e1 : 1 + (1 - cos θ) / sin θ * (-sin θ) = cos θ := by field_simp; ring
  have e2 : (1 - cos θ) / sin θ * (1 + cos θ) = sin θ := by
    field_simp; have := sin_sq_add_cos_sq θ; nlinarith
  simp only [Function.comp]
  ext1
  · simp only
    have : p.1 + ((1 - cos θ) / sin θ) • p.2 + ((1 - cos θ) / sin θ) • (p.2 + (-sin θ) • (p.1 + ((1 - cos θ) / sin θ) • p.2))
        = (1 + (1 - cos θ) / sin θ * (-sin θ)) • p.1 + ((1 - cos θ) / sin θ * (1 + (1 + (1 - cos θ) / sin θ * (-sin θ)))) • p.2 := by module
    rw [this, e1, e2]
  · simp only
    have : p.2 + (-sin θ) • (p.1 + ((1 - cos θ) / sin θ) • p.2) = (-sin θ) • p.1 + (1 + (1 - cos θ) / sin θ * (-sin θ)) • p.2 := by module
    rw [this, e1]

lemma iso_mom (A : E3 →L[ℝ] ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (∑ α, (A (bv α)) ^ 2) := by
  intro sg bv Ga kk
  have cont_Ga : Continuous Ga := @cont_Ga
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have g_sq : ∫⁻ x, ENNReal.ofReal (Ga x * ‖x‖ ^ 2) = ENNReal.ofReal (3 * kk) * sg univ := @g_sq
  set M : E3 → ℝ≥0∞ := fun a => ∫⁻ q, ENNReal.ofReal (Ga q * ⟪a, q⟫ ^ 2) with hM
  have inv : ∀ a b : E3, ‖a‖ = ‖b‖ → M a = M b := by
    intro a b hab
    set R := Submodule.reflection (ℝ ∙ (a - b))ᗮ
    have hR : R a = b := Submodule.reflection_sub hab
    have mp := R.measurePreserving
    have hm : Measurable (fun q => ENNReal.ofReal (Ga q * ⟪b, q⟫ ^ 2)) := by have := cont_Ga; fun_prop
    simp only [hM]
    rw [← mp.lintegral_comp hm]
    refine lintegral_congr fun q => ?_
    simp only [Ga]
    rw [← hR, R.inner_map_map, R.norm_map]
  obtain ⟨a, ha⟩ : ∃ a : E3, ∀ q, A q = ⟪a, q⟫ :=
    ⟨(InnerProductSpace.toDual ℝ E3).symm A, fun q => by simp⟩
  have hna : ∑ α, (A (bv α)) ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ha, EuclideanSpace.inner_single_right]; simp
  have h3 : 3 * M a = ENNReal.ofReal (‖a‖ ^ 2) * (ENNReal.ofReal (3 * kk) * sg univ) := by
    have h1 : ∀ α : Fin 3, M a = M (‖a‖ • bv α) := fun α => inv _ _ (by simp [norm_smul,bv])
    calc 3 * M a = ∑ _α : Fin 3, M a := by simp
      _ = ∑ α : Fin 3, M (‖a‖ • bv α) := Finset.sum_congr rfl fun α _ => h1 α
      _ = ∫⁻ q, ∑ α : Fin 3, ENNReal.ofReal (Ga q * ⟪‖a‖ • bv α, q⟫ ^ 2) := by
          rw [lintegral_finsetSum _ fun α _ => by have := cont_Ga; fun_prop]
      _ = ∫⁻ q, ENNReal.ofReal (‖a‖ ^ 2) * ENNReal.ofReal (Ga q * ‖q‖ ^ 2) := by
          refine lintegral_congr fun q => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => mul_nonneg (Ga_pos q).le (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          have hq : ‖q‖ ^ 2 = ∑ α, ‖q α‖ ^ 2 := EuclideanSpace.norm_sq_eq q
          rw [hq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp; ring
      _ = _ := by rw [lintegral_const_mul _ (by have := cont_Ga; fun_prop), g_sq]
  have h4 : ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = M a := by simp only [hM, ha]
  rw [h4, hna]
  have h5 : ENNReal.ofReal (3 * kk) = 3 * ENNReal.ofReal kk := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [h5] at h3
  have h6 : 3 * M a = 3 * (ENNReal.ofReal kk * sg univ * ENNReal.ofReal (‖a‖ ^ 2)) := by rw [h3]; ring
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h6

/-- Cauchy–Schwarz along a path -/

lemma path_cs {h h' : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hd : ∀ θ ∈ Icc 0 L, HasDerivAt h (h' θ) θ)
    (hc : ContinuousOn h' (Icc 0 L)) : ENNReal.ofReal ((h L - h 0) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L, ENNReal.ofReal (h' θ ^ 2) := by
  have hu : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  have i1 : IntervalIntegrable h' volume 0 L := (hu ▸ hc).intervalIntegrable
  have i2 : IntervalIntegrable (fun θ => h' θ ^ 2) volume 0 L := (hu ▸ (hc.pow 2)).intervalIntegrable
  have f : ∫ θ in (0:ℝ)..L, h' θ = h L - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => hd θ (hu ▸ hθ)) i1
  set m := (h L - h 0) / L with hm
  have key : 0 ≤ ∫ θ in (0:ℝ)..L, (h' θ - m) ^ 2 := intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  have e : ∫ θ in (0:ℝ)..L, (h' θ - m) ^ 2 = (∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * m * (h L - h 0) + m ^ 2 * L := by
    have : ∀ θ, (h' θ - m) ^ 2 = h' θ ^ 2 - 2 * m * h' θ + m ^ 2 := fun θ => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (by simp), intervalIntegral.integral_sub i2 (i1.const_mul _),
      intervalIntegral.integral_const_mul, f]
    simp; ring
  have k2 : (h L - h 0) ^ 2 ≤ L * ∫ θ in (0:ℝ)..L, h' θ ^ 2 := by
    rw [e, hm] at key
    have : 0 ≤ L * ((∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * ((h L - h 0) / L) * (h L - h 0) + ((h L - h 0) / L) ^ 2 * L) := mul_nonneg hL.le key
    have e2 : L * ((∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * ((h L - h 0) / L) * (h L - h 0) + ((h L - h 0) / L) ^ 2 * L) =
      L * (∫ θ in (0:ℝ)..L, h' θ ^ 2) - (h L - h 0) ^ 2 := by field_simp; ring
    linarith
  refine (ENNReal.ofReal_le_ofReal k2).trans ?_
  rw [ENNReal.ofReal_mul hL.le, intervalIntegral.integral_of_le hL.le,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).1 i2)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]

/-- derivative of the direction of a moving point -/

lemma hasDerivAt_un {p : ℝ → E3} {p' : E3} {θ : ℝ} (h : HasDerivAt p p' θ) (h0 : p θ ≠ 0) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    HasDerivAt (fun θ => un (p θ)) (‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ))) θ := by
  intro un
  have hn : 0 < ‖p θ‖ := norm_pos_iff.2 h0
  have h1 : HasDerivAt (fun θ => ‖p θ‖ ^ 2) (2 * ⟪p θ, p'⟫) θ := h.norm_sq
  have h2 : HasDerivAt (fun θ => ‖p θ‖) (2 * ⟪p θ, p'⟫ / (2 * ‖p θ‖)) θ := by
    have := h1.sqrt (by positivity)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using this
  have h3 := (h2.inv hn.ne').smul h
  have e : ‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ)) =
      (‖p θ‖)⁻¹ • p' + (-(2 * ⟪p θ, p'⟫ / (2 * ‖p θ‖)) / ‖p θ‖ ^ 2) • p θ := by
    unfold un
    rw [inner_smul_left]
    simp only [conj_trivial, smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  rw [e]
  exact h3

end BeSeven

end

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace BeSeven

lemma S2_norm (ω : ↥(Metric.sphere (0 : E3) 1)) : ‖(ω:E3)‖ = 1 := by simpa using ω.2

lemma un_S2 (ω : ↥(Metric.sphere (0 : E3) 1)) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    un (ω:E3) = ω := by
  intro un
  unfold un; rw [S2_norm]; simp

section

lemma cont_fd {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (fun z : E3 × E3 => fderiv ℝ u z.1 z.2) := ((hu.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd

lemma meas_Tq {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := by
  intro un Tq
  have meas_un : Measurable un := @meas_un
  have h1 : Measurable (fun z : E3 × E3 => ((r • un z.1, z.2 - ⟪un z.1, z.2⟫ • un z.1) : E3 × E3)) := by
    have := meas_un
    have h2 : Measurable (fun z : E3 × E3 => un z.1) := this.comp measurable_fst
    have h3 : Measurable (fun z : E3 × E3 => ⟪un z.1, z.2⟫) := h2.inner measurable_snd
    exact (h2.const_smul r).prodMk (measurable_snd.sub (h3.smul h2))
  exact (cont_fd hu).measurable.comp h1

lemma meas_Dp {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    Measurable (Dp u r) := by
  intro bv un Tq Dp
  have meas_Tq : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := @meas_Tq
  unfold Dp
  exact Finset.measurable_sum _ fun α _ => ((meas_Tq hu r).comp (measurable_id.prodMk measurable_const)).pow_const 2

lemma Tq_mom {u : E3 → ℝ} (r : ℝ) (p : E3) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    ∫⁻ q, ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (Dp u r p) := by
  intro sg bv un Ga kk Tq Dp
  have iso_mom : ∀ (A : E3 →L[ℝ] ℝ), ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (∑ α, (A (bv α)) ^ 2) := @iso_mom
  have := iso_mom ((fderiv ℝ u (r • un p)).comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (un p)).smulRight (un p)))
  simpa [Tq, Dp] using this

lemma inner_int {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    ∫⁻ z : E3 × E3, ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) ∂(volume.prod volume) =
    ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg) := by
  intro sg bv un Ga kk Tq Dp
  have cont_Ga : Continuous Ga := @cont_Ga
  have meas_Tq : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := @meas_Tq
  have meas_Dp : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (Dp u r) := @meas_Dp
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have Tq_mom : ∀ {u : E3 → ℝ} (r : ℝ) (p : E3), ∫⁻ q, ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (Dp u r p) := @Tq_mom
  have meas_un : Measurable un := @meas_un
  have gpol_inv : ∀ {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (Ga x * (‖x‖⁻¹) ^ 2) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_inv
  have hG1 : Measurable (fun z : E3 × E3 => Ga z.1) := cont_Ga.measurable.comp measurable_fst
  have hG2 : Measurable (fun z : E3 × E3 => Ga z.2) := cont_Ga.measurable.comp measurable_snd
  have hT := meas_Tq hu r
  have hm : Measurable (fun z : E3 × E3 => ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2)) :=
    ((hG1.mul hG2).mul (((measurable_const.mul measurable_fst.norm.inv).mul hT).pow_const 2)).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  have hD := meas_Dp hu r
  have h1 : ∀ p : E3, ∫⁻ q, ENNReal.ofReal (Ga p * Ga q * (r * ‖p‖⁻¹ * Tq u r p q) ^ 2) =
      ENNReal.ofReal kk * sg univ * (ENNReal.ofReal (Ga p * (‖p‖⁻¹) ^ 2) * ENNReal.ofReal (r ^ 2 * Dp u r (un p))) := by
    intro p
    have hc : 0 ≤ Ga p * (‖p‖⁻¹) ^ 2 * r ^ 2 := by have := Ga_pos p; positivity
    have : ∀ q, ENNReal.ofReal (Ga p * Ga q * (r * ‖p‖⁻¹ * Tq u r p q) ^ 2) =
        ENNReal.ofReal (Ga p * (‖p‖⁻¹) ^ 2 * r ^ 2) * ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) := by
      intro q; rw [← ENNReal.ofReal_mul hc]; congr 1; ring
    simp_rw [this]
    have hq : Measurable (fun q => ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2)) :=
      (cont_Ga.measurable.mul ((hT.comp (measurable_const.prodMk measurable_id)).pow_const 2)).ennreal_ofReal
    rw [lintegral_const_mul _ hq, Tq_mom, ENNReal.ofReal_mul (by have := Ga_pos p; positivity), ENNReal.ofReal_mul (sq_nonneg r)]
    have hun : Dp u r (un p) = Dp u r p := by
      have : un (un p) = un p := by
        by_cases h : p = 0
        · simp [h, un]
        · have : ‖un p‖ = 1 := by unfold un; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
          conv_lhs => unfold un
          rw [show ‖‖p‖⁻¹ • p‖ = 1 from this]; simp [un]
      simp only [Dp, Tq, this]
    rw [hun]; ring
  simp_rw [h1]
  have hH : Measurable (fun p : E3 => ENNReal.ofReal (r ^ 2 * Dp u r p)) := (hD.const_mul _).ennreal_ofReal
  rw [lintegral_const_mul _ (by
    exact ((cont_Ga.measurable.mul (measurable_norm.inv.pow_const 2)).ennreal_ofReal).mul (hH.comp meas_un)), gpol_inv hH]

lemma dir_deriv (r : ℝ) {p : ℝ → E3} {q : E3} {θ : ℝ} (h : HasDerivAt p q θ) (h0 : p θ ≠ 0) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    HasDerivAt (fun θ => r • un (p θ)) (r • (‖p θ‖⁻¹ • (q - ⟪un (p θ), q⟫ • un (p θ)))) θ := by
  intro un
  have hasDerivAt_un : ∀ {p : ℝ → E3} {p' : E3} {θ : ℝ} (h : HasDerivAt p p' θ) (h0 : p θ ≠ 0), HasDerivAt (fun θ => un (p θ)) (‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ))) θ := @hasDerivAt_un
  exact (hasDerivAt_un h h0).fun_const_smul r

lemma comp_deriv {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) {g : ℝ → E3} {g' : E3} {θ : ℝ} (h : HasDerivAt g g' θ) : HasDerivAt (fun θ => u (g θ)) (fderiv ℝ u (g θ) g') θ := by
  have h1 : HasFDerivAt u (fderiv ℝ u (g θ)) (g θ) := ((hu.differentiable (by norm_num)) (g θ)).hasFDerivAt
  exact h1.comp_hasDerivAt θ h

lemma Tq_scale {u : E3 → ℝ} (r : ℝ) (y q : E3) (c : ℝ) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    r * c * Tq u r y q = fderiv ℝ u (r • un y) (r • (c • (q - ⟪un y, q⟫ • un y))) := by
  intro un Tq
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

lemma Tq_cont {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {K : Set ℝ} (h : ContinuousOn (fun θ => ‖p θ‖⁻¹ • p θ) K) (h' : Continuous p') :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    ContinuousOn (fun θ => Tq u r (p θ) (p' θ)) K := by
  intro un Tq
  have h2 : ContinuousOn (fun θ => ⟪un (p θ), p' θ⟫) K := ContinuousOn.inner (𝕜 := ℝ) h h'.continuousOn
  have h3 : ContinuousOn (fun θ => ⟪un (p θ), p' θ⟫ • un (p θ)) K := h2.smul h
  have h1 : ContinuousOn (fun θ => ((r • un (p θ), p' θ - ⟪un (p θ), p' θ⟫ • un (p θ)) : E3 × E3)) K :=
    (h.const_smul r).prodMk (h'.continuousOn.sub h3)
  exact (cont_fd hu).comp_continuousOn h1

lemma path_gen {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {L : ℝ} (hL : 0 < L) (hp : ∀ θ, HasDerivAt p (p' θ) θ) (hcp' : Continuous p')
    (hne : ∀ θ ∈ Icc 0 L, p θ ≠ 0) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    ENNReal.ofReal ((u (r • un (p L)) - u (r • un (p 0))) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L,
      ENNReal.ofReal ((r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) ^ 2) := by
  intro un Tq
  have Tq_scale : ∀ {u : E3 → ℝ} (r : ℝ) (y q : E3) (c : ℝ), r * c * Tq u r y q = fderiv ℝ u (r • un y) (r • (c • (q - ⟪un y, q⟫ • un y))) := @Tq_scale
  have dir_deriv : ∀ (r : ℝ) {p : ℝ → E3} {q : E3} {θ : ℝ} (h : HasDerivAt p q θ) (h0 : p θ ≠ 0), HasDerivAt (fun θ => r • un (p θ)) (r • (‖p θ‖⁻¹ • (q - ⟪un (p θ), q⟫ • un (p θ)))) θ := @dir_deriv
  have Tq_cont : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {K : Set ℝ} (h : ContinuousOn (fun θ => un (p θ)) K) (h' : Continuous p'), ContinuousOn (fun θ => Tq u r (p θ) (p' θ)) K := @Tq_cont
  have hcp : Continuous p := continuous_iff_continuousAt.2 fun θ => (hp θ).continuousAt
  have hd : ∀ θ ∈ Icc 0 L, HasDerivAt (fun θ => u (r • un (p θ))) (r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) θ := by
    intro θ hθ
    rw [Tq_scale]
    exact comp_deriv hu (dir_deriv r (hp θ) (hne θ hθ))
  have hinv : ContinuousOn (fun θ => ‖p θ‖⁻¹) (Icc 0 L) := hcp.norm.continuousOn.inv₀ fun θ hθ => norm_ne_zero_iff.2 (hne θ hθ)
  have hcun : ContinuousOn (fun θ => un (p θ)) (Icc 0 L) := hinv.smul hcp.continuousOn
  exact path_cs hL hd ((continuousOn_const.mul hinv).mul (Tq_cont hu r hcun hcp'))

lemma circ_ne {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}) (θ : ℝ) : cos θ • x + sin θ • y ≠ 0 := by
  intro h
  by_cases hs : sin θ = 0
  · have hc : cos θ ≠ 0 := by intro hc; have := sin_sq_add_cos_sq θ; rw [hs, hc] at this; norm_num at this
    rw [hs, zero_smul, add_zero, smul_eq_zero] at h
    exact h.elim hc hx
  · apply hy
    rw [Submodule.mem_span_singleton]
    refine ⟨-(sin θ)⁻¹ * cos θ, ?_⟩
    have h2 : sin θ • y = -(cos θ • x) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    have : y = (sin θ)⁻¹ • (sin θ • y) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [this, h2]; module

lemma path_pt {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    ENNReal.ofReal ((u (r • un x) - u (r • un y)) ^ 2) ≤ ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2),
      ENNReal.ofReal ((r * ‖cos θ • x + sin θ • y‖⁻¹ * Tq u r (cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y)) ^ 2) := by
  intro un Tq
  have path_gen : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {L : ℝ} (hL : 0 < L) (hp : ∀ θ, HasDerivAt p (p' θ) θ) (hcp' : Continuous p') (hne : ∀ θ ∈ Icc 0 L, p θ ≠ 0), ENNReal.ofReal ((u (r • un (p L)) - u (r • un (p 0))) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L, ENNReal.ofReal ((r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) ^ 2) := @path_gen
  have hp : ∀ θ, HasDerivAt (fun θ => cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y) θ := fun θ =>
    ((hasDerivAt_cos θ).smul_const x).add ((hasDerivAt_sin θ).smul_const y)
  have := path_gen hu r (L := π/2) (by positivity) hp (by fun_prop) (fun θ _ => circ_ne hx hy θ)
  have e1 : cos (π/2) • x + sin (π/2) • y = y := by simp
  have e2 : cos (0:ℝ) • x + sin (0:ℝ) • y = x := by simp
  simp only [e1, e2] at this
  rwa [← neg_sub, neg_sq] at this

lemma gauss_sph {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤
    ENNReal.ofReal (π/2) * (ENNReal.ofReal (π/2) *
      (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg))) := by
  intro sg bv un Ga kk Tq Dp
  have cont_Ga : Continuous Ga := @cont_Ga
  have meas_Tq : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := @meas_Tq
  have path_pt : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}), ENNReal.ofReal ((u (r • un x) - u (r • un y)) ^ 2) ≤ ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), ENNReal.ofReal ((r * ‖cos θ • x + sin θ • y‖⁻¹ * Tq u r (cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y)) ^ 2) := @path_pt
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have inner_int : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), ∫⁻ z : E3 × E3, ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) ∂(volume.prod volume) = ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg) := @inner_int
  set F : E3 × E3 → ℝ≥0∞ := fun z => ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) with hF
  have hG1 : Measurable (fun z : E3 × E3 => Ga z.1) := cont_Ga.measurable.comp measurable_fst
  have hG2 : Measurable (fun z : E3 × E3 => Ga z.2) := cont_Ga.measurable.comp measurable_snd
  have hFm : Measurable F := ((hG1.mul hG2).mul (((measurable_const.mul measurable_fst.norm.inv).mul (meas_Tq hu r)).pow_const 2)).ennreal_ofReal
  set R : ℝ → E3 × E3 → E3 × E3 := fun θ p => (cos θ • p.1 + sin θ • p.2, (-sin θ) • p.1 + cos θ • p.2) with hR
  have hRm : Measurable (fun q : (E3 × E3) × ℝ => R q.2 q.1) := by
    simp only [hR]; exact Continuous.measurable (by fun_prop)
  have hGR : ∀ θ (z : E3 × E3), Ga (R θ z).1 * Ga (R θ z).2 = Ga z.1 * Ga z.2 := by
    intro θ z
    simp only [Ga, hR, ← Real.exp_add]
    congr 1
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, inner_smul_left, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial, neg_sq]
    have := sin_sq_add_cos_sq θ
    linear_combination (-(1/2) * (‖z.1‖^2 + ‖z.2‖^2)) * this
  have step : ∀ x : E3, x ≠ 0 → ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤
      ∫⁻ y : E3, ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), F (R θ (x, y)) := by
    intro x hx
    refine lintegral_mono_ae ?_
    have hsp : (Submodule.span ℝ {x}) ≠ ⊤ := by
      intro h
      have := finrank_span_singleton (K := ℝ) hx
      rw [h, finrank_top, fr] at this; norm_num at this
    have h0 := Measure.addHaar_submodule (volume : Measure E3) _ hsp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    have := path_pt hu r hx hy
    have hg : 0 ≤ Ga x * Ga y := (mul_pos (Ga_pos x) (Ga_pos y)).le
    rw [ENNReal.ofReal_mul hg]
    refine (mul_le_mul_right this _).trans (le_of_eq ?_)
    rw [mul_left_comm]; congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ => ?_
    simp only [hF]
    rw [hGR, ← ENNReal.ofReal_mul hg]
  calc _ ≤ ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), F (R θ (x, y)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ne volume (0:E3)] with x hx using step x hx
    _ = ENNReal.ofReal (π/2) * ∫⁻ z : E3 × E3, (∫⁻ θ in Ioc 0 (π/2), F (R θ z)) ∂(volume.prod volume) := by
        have hm2 : Measurable (fun z : E3 × E3 => ∫⁻ θ in Ioc 0 (π/2), F (R θ z)) :=
          (hFm.comp hRm).lintegral_prod_right'
        rw [lintegral_prod _ hm2.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), ∫⁻ z : E3 × E3, F (R θ z) ∂(volume.prod volume) := by
        congr 1
        exact lintegral_lintegral_swap (hFm.comp hRm).aemeasurable
    _ = ENNReal.ofReal (π/2) * ∫⁻ _θ in Ioc 0 (π/2), (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg)) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])).ne'
        rw [(mp_rot hs).lintegral_comp hFm, inner_int hu r]
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, volume_Ioc, sub_zero]; ring

end

end BeSeven

end

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace BeSeven

lemma ci {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    Integrable f sg := by
  intro sg
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma s4_pos :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    0 < s4 := by
  intro sg s4
  unfold s4
  rw [Measure.toSphere_real_apply_univ]
  have : 0 < (volume : Measure E3).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h2 : (0:ℝ) < Module.finrank ℝ E3 := by rw [fr]; norm_num
  positivity

lemma quad_int {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (cf : Continuous f) (A B C : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    ∫ η, (A * f η ^ 2 + B * f η + C) ∂sg = A * (∫ η, f η ^ 2 ∂sg) + B * (∫ η, f η ∂sg) + C * s4 := by
  intro sg s4
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  have i1 : Integrable (fun η => A * f η ^ 2) sg := ci (by fun_prop)
  have i2 : Integrable (fun η => B * f η) sg := ci (by fun_prop)
  have i3 : Integrable (fun η => A * f η ^ 2 + B * f η) sg := ci (by fun_prop)
  rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const]
  simp only [s4, smul_eq_mul]; ring

section

lemma cont_Tq_S2 {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) (α : Fin 3) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Tq u r ω (bv α)) := by
  intro bv un Tq
  have un_S2 : ∀ (ω : ↥(Metric.sphere (0 : E3) 1)), un (ω:E3) = ω := @un_S2
  have h1 : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => ((r • (ω:E3), bv α - ⟪(ω:E3), bv α⟫ • (ω:E3)) : E3 × E3)) := by fun_prop
  have := (cont_fd hu).comp h1
  refine this.congr fun ω => ?_
  simp only [Function.comp, Tq, un_S2]

lemma cont_Dp_S2 {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Dp u r ω) := by
  intro bv un Tq Dp
  have cont_Tq_S2 : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) (α : Fin 3), Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Tq u r ω (bv α)) := @cont_Tq_S2
  unfold Dp; exact continuous_finsetSum _ fun α _ => (cont_Tq_S2 hu r α).pow 2

lemma cont_uS {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => u (r • (ω:E3))) := hu.continuous.comp (by fun_prop)

/-- **Poincaré inequality on the sphere of radius `r`**, with the constant `π²/8` -/

lemma sphere_poincare {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    let s4 : ℝ := sg.real univ;
    ∫ ω : ↥(Metric.sphere (0 : E3) 1), (u (r • (ω:E3)) - (∫ η : ↥(Metric.sphere (0 : E3) 1), u (r • (η:E3)) ∂sg) / s4) ^ 2 ∂sg ≤
    π ^ 2 / 8 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r ^ 2 * Dp u r ω ∂sg := by
  intro sg bv un Tq Dp s4
  let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2)
  let kk : ℝ := √(Real.pi / 2)
  have s4_pos : 0 < s4 := @s4_pos
  have kk_pos : 0 < kk := @kk_pos
  have gauss_sph : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤ ENNReal.ofReal (π/2) * (ENNReal.ofReal (π/2) * (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg))) := @gauss_sph
  have gpol : ∀ {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (Ga x) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  have quad_int : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (cf : Continuous f) (A B C : ℝ), ∫ η, (A * f η ^ 2 + B * f η + C) ∂sg = A * (∫ η, f η ^ 2 ∂sg) + B * (∫ η, f η ∂sg) + C * s4 := @quad_int
  have cont_Dp_S2 : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Dp u r ω) := @cont_Dp_S2
  set f : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => u (r • (ω:E3)) with hf
  have cf : Continuous f := cont_uS hu r
  set m := ∫ η : ↥(Metric.sphere (0 : E3) 1), f η ∂sg
  have hs := s4_pos
  have hk := kk_pos
  have g := gauss_sph hu r
  -- the left side in terms of the sphere
  have hum : Measurable u := hu.continuous.measurable
  have hfix : ∀ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) =
      ENNReal.ofReal (Ga x) * (ENNReal.ofReal kk * ∫⁻ η : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal ((u (r • un x) - f η) ^ 2) ∂sg) := by
    intro x
    have hH : Measurable (fun y : E3 => ENNReal.ofReal ((u (r • un x) - u (r • y)) ^ 2)) := by fun_prop
    rw [← gpol hH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (Ga_pos x).le, ENNReal.ofReal_mul (Ga_pos y).le]
  have hin : ∀ a : ℝ, ∫⁻ η : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal ((a - f η) ^ 2) ∂sg = ENNReal.ofReal (a ^ 2 * s4 - 2 * a * m + ∫ η, f η ^ 2 ∂sg) := by
    intro a
    rw [← ofReal_integral_eq_lintegral_ofReal (ci (by fun_prop)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have : ∀ η, (a - f η) ^ 2 = 1 * f η ^ 2 + (-2 * a) * f η + a ^ 2 := fun η => by ring
    simp_rw [this]
    rw [quad_int cf]; ring
  set Q := ∫ η, f η ^ 2 ∂sg
  have hLHS : ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) =
      ENNReal.ofReal kk * (ENNReal.ofReal kk * ENNReal.ofReal (2 * s4 * Q - 2 * m ^ 2)) := by
    simp_rw [hfix, hin]
    have hH : Measurable (fun y : E3 => ENNReal.ofReal kk * ENNReal.ofReal (u (r • y) ^ 2 * s4 - 2 * u (r • y) * m + Q)) := by fun_prop
    rw [gpol hH, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    have hnn : ∀ ω : ↥(Metric.sphere (0 : E3) 1), 0 ≤ u (r • (ω:E3)) ^ 2 * s4 - 2 * u (r • (ω:E3)) * m + Q := by
      intro ω
      have h1 : 0 ≤ ∫ η, (f ω - f η) ^ 2 ∂sg := integral_nonneg fun _ => sq_nonneg _
      have h2 : ∫ η, (f ω - f η) ^ 2 ∂sg = f ω ^ 2 * s4 - 2 * f ω * m + Q := by
        have : ∀ η, (f ω - f η) ^ 2 = 1 * f η ^ 2 + (-2 * f ω) * f η + f ω ^ 2 := fun η => by ring
        simp_rw [this]
        rw [quad_int cf]; ring
      rw [h2] at h1; exact h1
    have cc : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => f ω ^ 2 * s4 - 2 * f ω * m + Q) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (ci cc) (Filter.Eventually.of_forall hnn)]
    congr 1
    show ∫ ω, (f ω ^ 2 * s4 - 2 * f ω * m + Q) ∂sg = _
    have : ∀ ω, f ω ^ 2 * s4 - 2 * f ω * m + Q = s4 * f ω ^ 2 + (-2 * m) * f ω + Q := fun ω => by ring
    simp_rw [this]
    rw [quad_int cf]
    show s4 * Q + -2 * m * m + Q * s4 = _
    ring
  set D := ∫ ω : ↥(Metric.sphere (0 : E3) 1), r ^ 2 * Dp u r ω ∂sg
  have cD : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => r ^ 2 * Dp u r ω) := continuous_const.mul (cont_Dp_S2 hu r)
  have hDn : ∀ ω : ↥(Metric.sphere (0 : E3) 1), 0 ≤ r ^ 2 * Dp u r ω := fun ω =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD0 : 0 ≤ D := integral_nonneg hDn
  have hsg : sg univ = ENNReal.ofReal s4 := by
    unfold s4; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hLHS, ← ofReal_integral_eq_lintegral_ofReal (ci cD) (Filter.Eventually.of_forall hDn), hsg,
    ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at g
  have g2 : 2 * s4 * Q - 2 * m ^ 2 ≤ π ^ 2 / 4 * s4 * D := by
    have : 0 ≤ (kk * kk) * (π ^ 2 / 4 * s4 * D - (2 * s4 * Q - 2 * m ^ 2)) := by linarith
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  have e : ∫ ω : ↥(Metric.sphere (0 : E3) 1), (f ω - m / s4) ^ 2 ∂sg = Q - m ^ 2 / s4 := by
    have : ∀ η, (f η - m / s4) ^ 2 = 1 * f η ^ 2 + (-2 * (m / s4)) * f η + (m / s4) ^ 2 := fun η => by ring
    simp_rw [this]
    rw [quad_int cf]
    show 1 * Q + -2 * (m / s4) * m + (m / s4) ^ 2 * s4 = _
    field_simp; ring
  rw [e]
  have : Q - m ^ 2 / s4 = (2 * s4 * Q - 2 * m ^ 2) / (2 * s4) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  linarith

/-- the tangential part of the gradient -/

lemma Dp_eq {u : E3 → ℝ} (r : ℝ) (ω : ↥(Metric.sphere (0 : E3) 1)) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    Dp u r ω = ∑ α, (fderiv ℝ u (r • (ω:E3)) (bv α)) ^ 2 - (fderiv ℝ u (r • (ω:E3)) ω) ^ 2 := by
  intro bv un Tq Dp
  have un_S2 : ∀ (ω : ↥(Metric.sphere (0 : E3) 1)), un (ω:E3) = ω := @un_S2
  set B := fderiv ℝ u (r • (ω:E3))
  have hin : ∀ α, ⟪(ω:E3), bv α⟫ = (ω:E3) α := fun α => by rw [EuclideanSpace.inner_single_right]; simp
  have h1 : ∀ α, Tq u r ω (bv α) = B (bv α) - (ω:E3) α * B ω := by
    intro α; simp only [Tq, un_S2, hin, map_sub, map_smul, smul_eq_mul]; rfl
  have h2 : ∑ α, (ω:E3) α * B (bv α) = B ω := by
    have : (ω:E3) = ∑ α, (ω:E3) α • bv α := by
      ext β; simp [bv, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this, map_sum]
    simp
  have h3 : ∑ α, ((ω:E3) α) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (ω:E3)
    rw [S2_norm] at this
    simpa using this.symm
  unfold Dp
  simp_rw [h1]
  have : ∀ α, (B (bv α) - (ω:E3) α * B ω) ^ 2 = B (bv α) ^ 2 - 2 * B ω * ((ω:E3) α * B (bv α)) + B ω ^ 2 * ((ω:E3) α) ^ 2 := fun α => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3]; ring

end

end BeSeven

end

-- Cubic orbital and new polynomial certificates
section

open MeasureTheory Set

namespace BeSeven

/- The orbital is the reciprocal of this cubic on the half-line. -/

lemma Dq_pos {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    0 < Dq r := by
  intro Dq
  unfold Dq; positivity

-- Exact Bernstein expansions, then a Taylor expansion on the last interval.

set_option maxHeartbeats 5200000 in

lemma qp_nn {r : ℝ} (hr : 0 ≤ r) :
    let qp (r : ℝ) : ℝ := (9/100) + (1002/25)*r + (-4988/25)*r^2 + (2656/25)*r^3 + (384/25)*r^4 + (33792/25)*r^5 + (1024/25)*r^6;
    0 ≤ qp r := by
  intro qp
  rcases le_total r (1/4) with hi | hlo
  · have hb : 0 ≤ ((1/4)-r) := sub_nonneg.mpr hi
    have h : qp r =
        (9216/25)*((1/4)-r)^6 + (1081344/25)*r*((1/4)-r)^5 + (3991552/25)*r^2*((1/4)-r)^4 + (5507072/25)*r^3*((1/4)-r)^3 + (3253248/25)*r^4*((1/4)-r)^2 + (735232/25)*r^5*((1/4)-r) + (70656/25)*r^6 := by unfold qp; ring
    rw [h]; positivity
  rcases le_total r (1/2) with hi | hlo
  · have hb : 0 ≤ ((1/2)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/4)) := sub_nonneg.mpr hlo
    have h : qp r =
        (70656/25)*((1/2)-r)^6 + (22528/5)*(r-(1/4))*((1/2)-r)^5 + (140288/25)*(r-(1/4))^2*((1/2)-r)^4 + (2414592/25)*(r-(1/4))^3*((1/2)-r)^3 + (7165952/25)*(r-(1/4))^4*((1/2)-r)^2 + (7651328/25)*(r-(1/4))^5*((1/2)-r) + (2802688/25)*(r-(1/4))^6 := by unfold qp; ring
    rw [h]; positivity
  rcases le_total r (1) with hi | hlo
  · have hb : 0 ≤ ((1)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/2)) := sub_nonneg.mpr hlo
    have h : qp r =
        (43792/25)*((1)-r)^6 + (549152/25)*(r-(1/2))*((1)-r)^5 + (2773232/25)*(r-(1/2))^2*((1)-r)^4 + (1440192/5)*(r-(1/2))^3*((1)-r)^3 + (10152944/25)*(r-(1/2))^4*((1)-r)^2 + (7386656/25)*(r-(1/2))^5*((1)-r) + (2167824/25)*(r-(1/2))^6 := by unfold qp; ring
    rw [h]; positivity
  have ha : 0 ≤ (r-(1)) := sub_nonneg.mpr hlo
  have h : qp r =
      (135489/100) + (175634/25)*(r-(1)) + (358564/25)*(r-(1))^2 + (362592/25)*(r-(1))^3 + (184704/25)*(r-(1))^4 + (39936/25)*(r-(1))^5 + (1024/25)*(r-(1))^6 := by unfold qp; ring
  rw [h]; positivity

set_option maxHeartbeats 5200000 in

lemma angP_nn {r : ℝ} (hr : 0 ≤ r) :
    let angP (r : ℝ) : ℝ := (459/4) + (3060)*r + (249633/20)*r^2 + (-579132/5)*r^3 + (3875696/25)*r^4 + (-13087472/25)*r^5 + (55245184/25)*r^6 + (73850368/25)*r^7 + (74788864/5)*r^8 + (326877184/25)*r^9 + (619167744/25)*r^10 + (-64159744)*r^11 + (35127296)*r^12;
    0 ≤ angP r := by
  intro angP
  rcases le_total r (1/2) with hi | hlo
  · have hb : 0 ≤ ((1/2)-r) := sub_nonneg.mpr hi
    have h : angP r =
        (470016)*((1/2)-r)^12 + (11907072)*r*((1/2)-r)^11 + (563689728/5)*r^2*((1/2)-r)^10 + (2582954496/5)*r^3*((1/2)-r)^9 + (33695165696/25)*r^4*((1/2)-r)^8 + (52241129472/25)*r^5*((1/2)-r)^7 + (45394944512/25)*r^6*((1/2)-r)^6 + (19365798912/25)*r^7*((1/2)-r)^5 + (3893976576/5)*r^8*((1/2)-r)^4 + (60066562048/25)*r^9*((1/2)-r)^3 + (85888278784/25)*r^10*((1/2)-r)^2 + (2179224064)*r^11*((1/2)-r) + (518650112)*r^12 := by unfold angP; ring
    rw [h]; positivity
  rcases le_total r (1) with hi | hlo
  · have hb : 0 ≤ ((1)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/2)) := sub_nonneg.mpr hlo
    have h : angP r =
        (518650112)*((1)-r)^12 + (10268378624)*(r-(1/2))*((1)-r)^11 + (2310405782784/25)*(r-(1/2))^2*((1)-r)^10 + (12492571589632/25)*(r-(1/2))^3*((1)-r)^9 + (45176490011136/25)*(r-(1/2))^4*((1)-r)^8 + (115054449540096/25)*(r-(1/2))^5*((1)-r)^7 + (211505899186688/25)*(r-(1/2))^6*((1)-r)^6 + (282681585395712/25)*(r-(1/2))^7*((1)-r)^5 + (54518371516672/5)*(r-(1/2))^8*((1)-r)^4 + (37011920717312/5)*(r-(1/2))^9*((1)-r)^3 + (84109465221376/25)*(r-(1/2))^10*((1)-r)^2 + (23075826101248/25)*(r-(1/2))^11*((1)-r) + (2914539823104/25)*(r-(1/2))^12 := by unfold angP; ring
    rw [h]; positivity
  have ha : 0 ≤ (r-(1)) := sub_nonneg.mpr hlo
  have h : angP r =
      (711557574/25) + (464791085/2)*(r-(1)) + (88417993877/100)*(r-(1))^2 + (10962255524/5)*(r-(1))^3 + (4244885312)*(r-(1))^4 + (174502337552/25)*(r-(1))^5 + (238921042816/25)*(r-(1))^6 + (255335685632/25)*(r-(1))^7 + (201219731456/25)*(r-(1))^8 + (111499034624/25)*(r-(1))^9 + (40935276544/25)*(r-(1))^10 + (357367808)*(r-(1))^11 + (35127296)*(r-(1))^12 := by unfold angP; ring
  rw [h]; positivity

set_option maxHeartbeats 5200000 in

lemma radP_nn {r : ℝ} (hr : 0 ≤ r) :
    let radP (r : ℝ) : ℝ := (51/5) + (42214133/132500)*r + (-717820516/33125)*r^2 + (33329696712001/131671875)*r^3 + (-30771828817912/131671875)*r^4 + (493620707325232/395015625)*r^5 + (-1736020118793856/395015625)*r^6 + (377971463285248/79003125)*r^7 + (-1949151058685952/43890625)*r^8 + (935839020068864/7453125)*r^9 + (-10255636730871808/79003125)*r^10 + (16616269041631232/15800625)*r^11 + (-975142125568/6625)*r^12 + (1207959552/25)*r^13;
    0 ≤ radP r := by
  intro radP
  rcases le_total r (1/16) with hi | hlo
  · have hb : 0 ≤ ((1/16)-r) := sub_nonneg.mpr hi
    have h : radP r =
        (229683580995895296/5)*((1/16)-r)^13 + (22752053939030366093312/33125)*r*((1/16)-r)^12 + (141707624724764806873088/33125)*r^2*((1/16)-r)^11 + (1993702965511408383611109376/131671875)*r^3*((1/16)-r)^10 + (1508675551589459523771826176/43890625)*r^4*((1/16)-r)^9 + (20933416612460141064296071168/395015625)*r^5*((1/16)-r)^8 + (22480117541555896271497068544/395015625)*r^6*((1/16)-r)^7 + (3381588053943116705881391104/79003125)*r^7*((1/16)-r)^6 + (8851455439003259076249387008/395015625)*r^8*((1/16)-r)^5 + (1078308262306954078597414912/131671875)*r^9*((1/16)-r)^4 + (299463056324425223380140032/131671875)*r^10*((1/16)-r)^3 + (26633483987009081865928704/43890625)*r^11*((1/16)-r)^2 + (6733894120949969953226752/43890625)*r^12*((1/16)-r) + (17287508828215528390656/828125)*r^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1/8) with hi | hlo
  · have hb : 0 ≤ ((1/8)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/16)) := sub_nonneg.mpr hlo
    have h : radP r =
        (17287508828215528390656/828125)*((1/8)-r)^13 + (17088293044331028169097216/43890625)*(r-(1/16))*((1/8)-r)^12 + (150886271067581780456374272/43890625)*(r-(1/16))^2*((1/8)-r)^11 + (96566406186399259244363776/5266875)*(r-(1/16))^3*((1/8)-r)^10 + (2852490888933173270312648704/43890625)*(r-(1/16))^4*((1/8)-r)^9 + (63690057362982584075816009728/395015625)*(r-(1/16))^5*((1/8)-r)^8 + (37977777757904201788229156864/131671875)*(r-(1/16))^6*((1/8)-r)^7 + (149203201424358864984236621824/395015625)*(r-(1/16))^7*((1/8)-r)^6 + (143450302856512281017594150912/395015625)*(r-(1/16))^8*((1/8)-r)^5 + (100269790392506161457212162048/395015625)*(r-(1/16))^9*((1/8)-r)^4 + (49641564950140464679840907264/395015625)*(r-(1/16))^10*((1/8)-r)^3 + (1101082445005309298094374912/26334375)*(r-(1/16))^11*((1/8)-r)^2 + (3315397927610389545661497344/395015625)*(r-(1/16))^12*((1/8)-r) + (101226211135502567371440128/131671875)*(r-(1/16))^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1/4) with hi | hlo
  · have hb : 0 ≤ ((1/4)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/8)) := sub_nonneg.mpr hlo
    have h : radP r =
        (12356715226501778243584/131671875)*((1/4)-r)^13 + (636312359330202794328064/395015625)*(r-(1/8))*((1/4)-r)^12 + (6224618060224258899968/496875)*(r-(1/8))^2*((1/4)-r)^11 + (23110887533361619661750272/395015625)*(r-(1/8))^3*((1/4)-r)^10 + (72401165604313840215916544/395015625)*(r-(1/8))^4*((1/4)-r)^9 + (160865056729226828031459328/395015625)*(r-(1/8))^5*((1/4)-r)^8 + (52222127254685658740948992/79003125)*(r-(1/8))^6*((1/4)-r)^7 + (34874734367133656806326272/43890625)*(r-(1/8))^7*((1/4)-r)^6 + (279766660114831406482325504/395015625)*(r-(1/8))^8*((1/4)-r)^5 + (1150209699542769959174144/2484375)*(r-(1/8))^9*((1/4)-r)^4 + (28457026214100968142798848/131671875)*(r-(1/8))^10*((1/4)-r)^3 + (3001193672180427330158592/43890625)*(r-(1/8))^11*((1/4)-r)^2 + (578656712406549296840704/43890625)*(r-(1/8))^12*((1/4)-r) + (51571262903762703876096/43890625)*(r-(1/8))^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1/2) with hi | hlo
  · have hb : 0 ≤ ((1/2)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/4)) := sub_nonneg.mpr hlo
    have h : radP r =
        (6295320178681970688/43890625)*((1/2)-r)^13 + (104243875541216657408/43890625)*(r-(1/4))*((1/2)-r)^12 + (798891351793405526016/43890625)*(r-(1/4))^2*((1/2)-r)^11 + (11374980210237619830784/131671875)*(r-(1/4))^3*((1/2)-r)^10 + (37805882522535273168896/131671875)*(r-(1/4))^4*((1/2)-r)^9 + (282704606554550261776384/395015625)*(r-(1/4))^5*((1/2)-r)^8 + (183167080188408504516608/131671875)*(r-(1/4))^6*((1/2)-r)^7 + (845716889776059439906816/395015625)*(r-(1/4))^7*((1/2)-r)^6 + (204878171524887193059328/79003125)*(r-(1/4))^8*((1/2)-r)^5 + (7623416933209176276992/3160125)*(r-(1/4))^9*((1/2)-r)^4 + (130573542797968946495488/79003125)*(r-(1/4))^10*((1/2)-r)^3 + (102786913430320099360768/131671875)*(r-(1/4))^11*((1/2)-r)^2 + (3568966410118369378304/15800625)*(r-(1/4))^12*((1/2)-r) + (6333776187218722816/210675)*(r-(1/4))^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1) with hi | hlo
  · have hb : 0 ≤ ((1)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/2)) := sub_nonneg.mpr hlo
    have h : radP r =
        (773166038478848/210675)*((1)-r)^13 + (1390180972580325376/15800625)*(r-(1/2))*((1)-r)^12 + (128016614964901538816/131671875)*(r-(1/2))^2*((1)-r)^11 + (2586369091389833242624/395015625)*(r-(1/2))^3*((1)-r)^10 + (2366175274902329684992/79003125)*(r-(1/2))^4*((1)-r)^9 + (1551536400075185526784/15800625)*(r-(1/2))^5*((1)-r)^8 + (93719891145944995530752/395015625)*(r-(1/2))^6*((1)-r)^7 + (18765481916693148184576/43890625)*(r-(1/2))^7*((1)-r)^6 + (226901958188929300330496/395015625)*(r-(1/2))^8*((1)-r)^5 + (74791921995269441767424/131671875)*(r-(1/2))^9*((1)-r)^4 + (52891494925016085380096/131671875)*(r-(1/2))^10*((1)-r)^3 + (8439925474716204066816/43890625)*(r-(1/2))^11*((1)-r)^2 + (2450237574581326959616/43890625)*(r-(1/2))^12*((1)-r) + (325655683035824080896/43890625)*(r-(1/2))^13 := by unfold radP; ring
    rw [h]; positivity
  have ha : 0 ≤ (r-(1)) := sub_nonneg.mpr hlo
  have h : radP r =
      (159011563982335977/175562500) + (1741490532113658293/175562500)*(r-(1)) + (2167098562761015069/43890625)*(r-(1))^2 + (19425373064700168193/131671875)*(r-(1))^3 + (12916221980110103624/43890625)*(r-(1))^4 + (32561587971778018928/79003125)*(r-(1))^5 + (163864619678183755648/395015625)*(r-(1))^6 + (119281294068704465408/395015625)*(r-(1))^7 + (4163138664772009984/26334375)*(r-(1))^8 + (23239619597493563392/395015625)*(r-(1))^9 + (1227902259900055552/79003125)*(r-(1))^10 + (48257631004393472/15800625)*(r-(1))^11 + (3186278531072/6625)*(r-(1))^12 + (1207959552/25)*(r-(1))^13 := by unfold radP; ring
  rw [h]; positivity

lemma qR_lower {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    -(1/100) ≤ qR r := by
  intro Dq Nq qR
  let qp (r : ℝ) : ℝ := (9/100) + (1002/25)*r + (-4988/25)*r^2 + (2656/25)*r^3 + (384/25)*r^4 + (33792/25)*r^5 + (1024/25)*r^6
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have qp_nn : ∀ {r : ℝ} (hr : 0 ≤ r), 0 ≤ qp r := @qp_nn
  have hD := Dq_pos h
  unfold qR
  rw [le_div_iff₀ (by positivity : 0 < Dq r ^ 2)]
  have e : Nq r - -(1/100) * (Dq r)^2 = qp r := by unfold qp Nq Dq; ring
  apply sub_nonneg.mp
  rw [e]
  exact qp_nn h

end BeSeven

end

-- Angular channel adapted from @waltcf, with a rational field
-- Source: https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean
section

open MeasureTheory Set

namespace BeSeven

/-- a lower bound for an integral by a function with a smaller derivative, off one point -/

lemma mono_int {g b : ℝ → ℝ} {L t : ℝ} (h0 : 0 ≤ t) (hL : t ≤ L) (hg : Continuous g) (hb : ContinuousOn b (Icc 0 L))
    (h : ∀ r ∈ Ioo 0 L, r ≠ t → ∃ b', HasDerivAt b b' r ∧ b' ≤ g r) : b L - b 0 ≤ ∫ r in (0:ℝ)..L, g r := by
  set Ψ : ℝ → ℝ := fun r => (∫ s in (0:ℝ)..r, g s) - b r with hΨ
  have hG : ∀ r, HasDerivAt (fun r => ∫ s in (0:ℝ)..r, g s) (g r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : ContinuousOn Ψ (Icc 0 L) :=
    (continuous_iff_continuousAt.2 fun r => (hG r).continuousAt).continuousOn.sub hb
  have key : ∀ a c, 0 ≤ a → a ≤ c → c ≤ L → (∀ r ∈ Ioo a c, r ≠ t) → Ψ a ≤ Ψ c := by
    intro a c ha hac hcL hne
    have hm : MonotoneOn Ψ (Icc a c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a c) (hc.mono (Icc_subset_Icc ha hcL)) ?_ ?_
      · rw [interior_Icc]; intro r hr
        obtain ⟨b', h1, h2⟩ := h r ⟨ha.trans_lt hr.1, hr.2.trans_le hcL⟩ (hne r hr)
        exact ((hG r).sub h1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro r hr
        obtain ⟨b', h1, h2⟩ := h r ⟨ha.trans_lt hr.1, hr.2.trans_le hcL⟩ (hne r hr)
        have h3 : HasDerivAt Ψ (g r - b') r := (hG r).sub h1
        rw [h3.deriv]; linarith
    exact hm (left_mem_Icc.2 hac) (right_mem_Icc.2 hac) hac
  have k1 := key 0 t le_rfl h0 hL (fun r hr => hr.2.ne)
  have k2 := key t L h0 hL le_rfl (fun r hr => hr.1.ne')
  have := k1.trans k2
  simp only [hΨ, intervalIntegral.integral_same] at this
  linarith

/-- `r² Q₁(r)` -/

lemma cont_rq_aux :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    ContinuousOn rq (Ici 0) := by
  intro Dq Nq qR rq
  unfold rq qR Nq Dq
  refine (((continuous_pow 2).continuousOn).mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_)).add (by fun_prop)
  have hr : (0:ℝ) ≤ r := hr
  positivity

/-- a version of `rq` that is continuous on the whole line -/

lemma rqa_eq {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    rqa r = rq r := by
  intro Dq Nq qR rq rqa
  unfold rqa; rw [abs_of_nonneg h]

lemma cont_rqa :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    Continuous rqa := by
  intro Dq Nq qR rq rqa
  have cont_rq_aux : ContinuousOn rq (Ici 0) := @cont_rq_aux
  exact cont_rq_aux.comp_continuous continuous_abs fun r => abs_nonneg r

-- Numerator and denominator of the angular logarithmic derivative.

lemma P1_pos {r : ℝ} (h : 0 ≤ r) :
    let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5;
    0 < P1 r := by
  intro P1
  unfold P1; positivity

lemma dP1 (r : ℝ) :
    let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5;
    let P1d (r : ℝ) : ℝ := 32*r + 5;
    HasDerivAt P1 (P1d r) r := by
  intro P1 P1d
  unfold P1 P1d
  have := (((hasDerivAt_pow 2 r).const_mul 16).add ((hasDerivAt_id r).const_mul 5)).add_const 5
  exact this.congr_deriv (by norm_num; try ring)

lemma dU1 (r : ℝ) :
    let U1 (r : ℝ) : ℝ := 40*r + 15;
    let U1d (_ : ℝ) : ℝ := 40;
    HasDerivAt U1 (U1d r) r := by
  intro U1 U1d
  unfold U1 U1d
  have := ((hasDerivAt_id r).const_mul 40).add_const 15
  exact this.congr_deriv (by norm_num)

set_option maxHeartbeats 1600000 in
lemma ang_id {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let angP (r : ℝ) : ℝ := (459/4) + (3060)*r + (249633/20)*r^2 + (-579132/5)*r^3 + (3875696/25)*r^4 + (-13087472/25)*r^5 + (55245184/25)*r^6 + (73850368/25)*r^7 + (74788864/5)*r^8 + (326877184/25)*r^9 + (619167744/25)*r^10 + (-64159744)*r^11 + (35127296)*r^12;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5;
    let P1d (r : ℝ) : ℝ := 32*r + 5;
    let U1 (r : ℝ) : ℝ := 40*r + 15;
    let U1d (_ : ℝ) : ℝ := 40;
    (2*r)*(r*(r*U1 r/P1 r - 1/2)) + (r^2+17/100)*(r*U1 r/P1 r - 1/2) + (r^2+17/100)*(r*U1 r/P1 r + r^2*U1d r/P1 r - r^2*(U1 r*P1d r)/(P1 r)^2)
      - (r^2+17/100)*(r*U1 r/P1 r - 1/2)^2 + 0.81*(r^2+17/100) - 2*(rq r + 107/100*r^2) = 2 * (angP r / (100 * (P1 r)^2 * (Dq r)^2)) := by
  intro Dq Nq qR angP rq P1 P1d U1 U1d
  have P1_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P1 r := @P1_pos
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have h1 := P1_pos h
  have h2 := Dq_pos h
  unfold rq qR
  have e1 : P1 r ≠ 0 := h1.ne'
  have e2 : Dq r ≠ 0 := h2.ne'
  field_simp
  unfold P1 P1d U1 U1d Dq Nq angP
  ring

/-- the nonradial channel -/

lemma ang_channel {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    0 ≤ ∫ r in (0:ℝ)..L, ((r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rqa r + 107/100 * r^2) * f r ^ 2) := by
  intro Dq Nq qR rq rqa
  let angP (r : ℝ) : ℝ := (459/4) + (3060)*r + (249633/20)*r^2 + (-579132/5)*r^3 + (3875696/25)*r^4 + (-13087472/25)*r^5 + (55245184/25)*r^6 + (73850368/25)*r^7 + (74788864/5)*r^8 + (326877184/25)*r^9 + (619167744/25)*r^10 + (-64159744)*r^11 + (35127296)*r^12
  let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5
  let P1d (r : ℝ) : ℝ := 32*r + 5
  let U1 (r : ℝ) : ℝ := 40*r + 15
  let U1d (_ : ℝ) : ℝ := 40
  have cont_rqa : Continuous rqa := @cont_rqa
  have P1_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P1 r := @P1_pos
  have dU1 : ∀ (r : ℝ), HasDerivAt U1 (U1d r) r := @dU1
  have dP1 : ∀ (r : ℝ), HasDerivAt P1 (P1d r) r := @dP1
  have rqa_eq : ∀ {r : ℝ} (h : 0 ≤ r), rqa r = rq r := @rqa_eq
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have ang_id : ∀ {r : ℝ} (h : 0 ≤ r), (2*r)*(r*(r*U1 r/P1 r - 1/2)) + (r^2+17/100)*(r*U1 r/P1 r - 1/2) + (r^2+17/100)*(r*U1 r/P1 r + r^2*U1d r/P1 r - r^2*(U1 r*P1d r)/(P1 r)^2) - (r^2+17/100)*(r*U1 r/P1 r - 1/2)^2 + 0.81*(r^2+17/100) - 2*(rq r + 107/100*r^2) = 2 * (angP r / (100 * (P1 r)^2 * (Dq r)^2)) := @ang_id
  have angP_nn : ∀ {r : ℝ} (hr : 0 ≤ r), 0 ≤ angP r := @angP_nn
  have hrq := cont_rqa
  have cf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  set b : ℝ → ℝ := fun r => -(1/2) * (((r^2+17/100) * (r * (r * U1 r / P1 r - 1/2))) * f r ^ 2) with hb
  have hd : ∀ r, 0 ≤ r → HasDerivAt b (-(1/2) * (((2*r) * (r * (r * U1 r / P1 r - 1/2)) + (r^2+17/100) * (1 * (r * U1 r / P1 r - 1/2) +
      r * (((1 * U1 r + r * U1d r) * P1 r - r * U1 r * P1d r) / P1 r ^ 2))) * f r ^ 2 +
      ((r^2+17/100) * (r * (r * U1 r / P1 r - 1/2))) * (2 * f r * f' r))) r := by
    intro r hr
    have h1 := P1_pos hr
    have d1 : HasDerivAt (fun r : ℝ => r^2+17/100) (2*r) r := by simpa using (hasDerivAt_pow 2 r).add_const (17/100)
    have d2 := ((((hasDerivAt_id r).mul (dU1 r)).div (dP1 r) h1.ne').sub_const (1/2))
    have d3 := (d1.mul ((hasDerivAt_id r).mul d2)).mul ((hf r).pow 2)
    have d4 := d3.const_mul (-(1/2))
    refine d4.congr_deriv ?_
    simp
  have := mono_int (g := fun r => (r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rqa r + 107/100 * r^2) * f r ^ 2)
    (b := b) (L := L) (t := 0) le_rfl hL (by fun_prop)
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt) (fun r hr _ => ⟨_, hd r hr.1.le, by
      have hr0 := hr.1
      rw [rqa_eq hr0.le]
      have h1 := P1_pos hr0.le
      have h2 := Dq_pos hr0.le
      have id := ang_id hr0.le
      have pos : 0 ≤ angP r / (100 * (P1 r)^2 * (Dq r)^2) * f r ^ 2 := by have := angP_nn hr0.le; positivity
      have sq : 0 ≤ (r^2+17/100)/2 * (r * f' r + (r * U1 r / P1 r - 1/2) * f r)^2 := by positivity
      have e : ((1 * U1 r + r * U1d r) * P1 r - r * U1 r * P1d r) / P1 r ^ 2 = U1 r / P1 r + r * U1d r / P1 r - r * (U1 r*P1d r) / (P1 r)^2 := by
        field_simp
      rw [e]
      have id2 := congrArg (fun z => z * (f r ^ 2 / 2)) id
      have : (r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rq r + 107/100 * r^2) * f r ^ 2 -
        (-(1/2) * (((2*r) * (r * (r * U1 r / P1 r - 1/2)) + (r^2+17/100) * (1 * (r * U1 r / P1 r - 1/2) +
          r * (U1 r / P1 r + r * U1d r / P1 r - r * (U1 r*P1d r) / (P1 r)^2))) * f r ^ 2 +
          ((r^2+17/100) * (r * (r * U1 r / P1 r - 1/2))) * (2 * f r * f' r))) =
        (r^2+17/100)/2 * (r * f' r + (r * U1 r / P1 r - 1/2) * f r)^2 + angP r / (100 * (P1 r)^2 * (Dq r)^2) * f r ^ 2 := by
        linear_combination id2
      linarith⟩)
  have e0 : b 0 = 0 := by simp [hb]
  have eL : b L = 0 := by simp [hb, h0]
  rw [e0, eL, sub_zero] at this
  exact this

/-! the radial channel -/

end BeSeven

end

-- Radial channel adapted from @waltcf, with a new node and rational field
-- Source: https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean
section

open MeasureTheory Set

namespace BeSeven

lemma dDq (r : ℝ) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    HasDerivAt Dq (D1 r) r := by
  intro Dq D1
  unfold Dq D1
  have := ((((hasDerivAt_id r).const_mul 12).const_add 3).add ((hasDerivAt_pow 2 r).const_mul 32)).add ((hasDerivAt_pow 3 r).const_mul 64)
  exact this.congr_deriv (by norm_num; try ring)

lemma dD1 (r : ℝ) :
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    HasDerivAt D1 (D2' r) r := by
  intro D1 D2'
  unfold D1 D2'
  have := (((hasDerivAt_pow 2 r).const_mul 192).add ((hasDerivAt_id r).const_mul 64)).add_const 12
  exact this.congr_deriv (by norm_num; try ring)

-- U2/P2 is the regular term in kf. Its value at 3/5 cancels

-- the pole in the Riccati residual, allowing a polynomial certificate.

lemma P2_pos {r : ℝ} (h : 0 ≤ r) :
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    0 < P2 r := by
  intro P2
  unfold P2; positivity

lemma dP2 (r : ℝ) :
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120;
    HasDerivAt P2 (P2d r) r := by
  intro P2 P2d
  unfold P2 P2d
  have := ((((hasDerivAt_pow 3 r).const_mul 768).add ((hasDerivAt_pow 2 r).const_mul 240)).add ((hasDerivAt_id r).const_mul 120)).add_const 1
  exact this.congr_deriv (by norm_num; try ring)

lemma dU2 (r : ℝ) :
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975;
    HasDerivAt U2 (U2d r) r := by
  intro U2 U2d
  unfold U2 U2d
  have := (((hasDerivAt_pow 2 r).const_mul (10752/5)).add ((hasDerivAt_id r).const_mul (865136/3975))).add_const (17/3)
  exact this.congr_deriv (by norm_num; try ring)

set_option maxHeartbeats 1600000 in
/-- the equation of the trial function `1/Dq` -/

lemma gs_id {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    2 * rq r = (4*r^3 + 17/50*r) * (D1 r / Dq r) + (r^4+17/100*r^2) * (D2' r / Dq r - (D1 r)^2 / (Dq r)^2) - (r^4+17/100*r^2) * (D1 r / Dq r)^2 := by
  intro Dq Nq qR rq D1 D2'
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have h2 := Dq_pos h
  unfold rq qR
  have e2 : Dq r ≠ 0 := h2.ne'
  field_simp
  unfold D1 D2' Dq Nq
  ring

set_option maxHeartbeats 6400000 in
lemma rad_id {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let radP (r : ℝ) : ℝ := (51/5) + (42214133/132500)*r + (-717820516/33125)*r^2 + (33329696712001/131671875)*r^3 + (-30771828817912/131671875)*r^4 + (493620707325232/395015625)*r^5 + (-1736020118793856/395015625)*r^6 + (377971463285248/79003125)*r^7 + (-1949151058685952/43890625)*r^8 + (935839020068864/7453125)*r^9 + (-10255636730871808/79003125)*r^10 + (16616269041631232/15800625)*r^11 + (-975142125568/6625)*r^12 + (1207959552/25)*r^13;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120;
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975;
    (r^4+17/100*r^2)/2/(Dq r)^2 * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r)^2
     + (((4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3) * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r)
     + (r^4+17/100*r^2)/2/(Dq r)^2 * (-1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2)))
     + 107/100*r^2/(Dq r)^2 = -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) := by
  intro Dq radP D1 D2' P2 P2d U2 U2d
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  have h2 := Dq_pos h
  have h1 := P2_pos h
  have e2 : Dq r ≠ 0 := h2.ne'
  have e1 : P2 r ≠ 0 := h1.ne'
  set s := r - 3/5 with hs
  have key : ∀ (D E F P Q R T a j : ℝ), D ≠ 0 → P ≠ 0 →
      2*D^4*P^2*s^2*(a/2/D^2*(1/s + E/D - Q/P)^2 + ((j/2/D^2 - a*E/D^3)*(1/s + E/D - Q/P)
        + a/2/D^2*(-1/s^2 + (F/D - E^2/D^2) - (R/P - Q*T/P^2))) + 107/100*r^2/D^2) =
      a*(s*E*P + D*P - s*D*Q)^2 + (j*D - 2*a*E)*(s*D*P^2 + s^2*E*P^2 - s^2*D*Q*P)
        + a*(-D^2*P^2 + s^2*(F*D-E^2)*P^2 - s^2*D^2*(R*P-Q*T)) + (107/50)*r^2*s^2*D^2*P^2 := by
    intro D E F P Q R T a j hD hP
    field_simp
    ring
  have k := key (Dq r) (D1 r) (D2' r) (P2 r) (U2 r) (U2d r) (P2d r) (r^4+17/100*r^2) (4*r^3+17/50*r) e2 e1
  have k2 : (r^4+17/100*r^2)*(s*D1 r*P2 r + Dq r*P2 r - s*Dq r*U2 r)^2
      + ((4*r^3+17/50*r)*Dq r - 2*(r^4+17/100*r^2)*D1 r)*(s*Dq r*(P2 r)^2 + s^2*D1 r*(P2 r)^2 - s^2*Dq r*U2 r*P2 r)
      + (r^4+17/100*r^2)*(-(Dq r)^2*(P2 r)^2 + s^2*(D2' r*Dq r-(D1 r)^2)*(P2 r)^2 - s^2*(Dq r)^2*(U2d r*P2 r-(U2 r*P2d r)))
      + (107/50)*r^2*s^2*(Dq r)^2*(P2 r)^2 = -(s^2 * (r * radP r)) := by
    rw [hs]; unfold P2 P2d U2 U2d D1 D2' Dq radP; ring
  rw [k2] at k
  have hp : 2*(Dq r)^4*(P2 r)^2*s^2 ≠ 0 := by positivity
  have e : -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) = -(s^2 * (r * radP r)) / (2*(Dq r)^4*(P2 r)^2*s^2) := by
    field_simp
  rw [e, eq_div_iff hp, mul_comm]
  exact k

end BeSeven

end

section

open MeasureTheory Set

namespace BeSeven

lemma k_pos {L : ℝ} (hL : 10 ≤ L) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    0 ≤ 1/(L-3/5) + D1 L/Dq L - U2 L/P2 L := by
  intro Dq D1 P2 U2
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  obtain ⟨s, rfl⟩ : ∃ s, L = 10 + s := ⟨L - 10, by ring⟩
  have hs : 0 ≤ s := by linarith
  have h1 := Dq_pos (r := 10 + s) (by linarith)
  have h2 := P2_pos (r := 10 + s) (by linarith)
  have h3 : 0 < 10 + s - 3/5 := by linarith
  have e : 1/(10+s-3/5) + D1 (10+s)/Dq (10+s) - U2 (10+s)/P2 (10+s) =
      (Dq (10+s) * P2 (10+s) + (10+s-3/5) * (D1 (10+s) * P2 (10+s) - U2 (10+s) * Dq (10+s))) /
        ((10+s-3/5) * Dq (10+s) * P2 (10+s)) := by
    have n1 := h1.ne'
    have n2 := h2.ne'
    have n3 := h3.ne'
    rw [eq_div_iff (by positivity), sub_mul, add_mul]
    have a1 : 1/(10+s-3/5) * ((10+s-3/5) * Dq (10+s) * P2 (10+s)) = Dq (10+s) * P2 (10+s) := by
      rw [one_div, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ n3, one_mul]
    have a2 : D1 (10+s)/Dq (10+s) * ((10+s-3/5) * Dq (10+s) * P2 (10+s)) = (10+s-3/5) * D1 (10+s) * P2 (10+s) := by
      field_simp
    have a3 : U2 (10+s)/P2 (10+s) * ((10+s-3/5) * Dq (10+s) * P2 (10+s)) = (10+s-3/5) * U2 (10+s) * Dq (10+s) := by
      field_simp
    rw [a1, a2, a3]; ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  have : Dq (10+s) * P2 (10+s) + (10+s-3/5) * (D1 (10+s) * P2 (10+s) - U2 (10+s) * Dq (10+s)) = (84737650007156/1325) + (250707907259723/6625)*s + (185466266630996/19875)*s^2 + (8131791783072/6625)*s^3 + (601759033664/6625)*s^4 + (14252250112/3975)*s^5 + (294912/5)*s^6 := by
    unfold Dq P2 D1 U2; ring
  rw [this]; positivity

lemma dslope_cont {W : ℝ → ℝ} {W' : ℝ → ℝ} (h : ∀ r, HasDerivAt W (W' r) r) (t : ℝ) : Continuous (dslope W t) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  by_cases hr : r = t
  · rw [hr]; exact continuousAt_dslope_same.2 (h _).differentiableAt
  · exact (continuousAt_dslope_of_ne hr).2 (h r).continuousAt

lemma dkf {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120;
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975;
    let kf (r : ℝ) : ℝ := 1/(r-3/5) + D1 r/Dq r - U2 r/P2 r;
    let kf' (r : ℝ) : ℝ := -1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2);
    HasDerivAt kf (kf' r) r := by
  intro Dq D1 D2' P2 P2d U2 U2d kf kf'
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have dD1 : ∀ (r : ℝ), HasDerivAt D1 (D2' r) r := @dD1
  have dDq : ∀ (r : ℝ), HasDerivAt Dq (D1 r) r := @dDq
  have dU2 : ∀ (r : ℝ), HasDerivAt U2 (U2d r) r := @dU2
  have dP2 : ∀ (r : ℝ), HasDerivAt P2 (P2d r) r := @dP2
  have e1 := (P2_pos h).ne'
  have e2 := (Dq_pos h).ne'
  have dq : HasDerivAt (fun r => D1 r/Dq r) (D2' r/Dq r - (D1 r)^2/(Dq r)^2) r :=
    ((dD1 r).div (dDq r) e2).congr_deriv (by field_simp)
  have dp : HasDerivAt (fun r => U2 r/P2 r) (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2) r :=
    ((dU2 r).div (dP2 r) e1).congr_deriv (by field_simp)
  have di : HasDerivAt (fun r : ℝ => 1/(r-3/5)) (-1/(r-3/5)^2) r := by
    have h2 := ((hasDerivAt_id r).sub_const (3/5)).inv ht
    have e : (fun r : ℝ => 1/(r-3/5)) = (fun x : ℝ => id x - 3/5)⁻¹ := by funext x; simp
    rw [e]; exact h2
  exact (di.add dq).sub dp

lemma dA (r : ℝ) : HasDerivAt (fun r : ℝ => (r^4+17/100*r^2)/2) ((4*r^3+17/50*r)/2) r := (((hasDerivAt_pow 4 r).add ((hasDerivAt_pow 2 r).const_mul (17/100))).div_const 2).congr_deriv (by norm_num; ring)

lemma dJf {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let Jf (r : ℝ) : ℝ := (r^4+17/100*r^2)/2/(Dq r)^2;
    let Jf' (r : ℝ) : ℝ := (4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3;
    HasDerivAt Jf (Jf' r) r := by
  intro Dq D1 Jf Jf'
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have dDq : ∀ (r : ℝ), HasDerivAt Dq (D1 r) r := @dDq
  have e2 := (Dq_pos h).ne'
  refine ((dA r).div ((dDq r).pow 2) (pow_ne_zero 2 e2)).congr_deriv ?_
  unfold Jf'; norm_num; field_simp

/-- pointwise algebra behind the radial channel -/

lemma rad_alg {f f' w J' k k' J A D E F r q R c : ℝ} (hD : D ≠ 0) (hw : w = f * D - c) (hJ : J = A / D^2)
    (g1 : 2 * q = (4*r^3+17/50*r) * (E/D) + 2 * A * (F/D - E^2/D^2) - 2 * A * (E/D)^2)
    (g2 : J * k^2 + (J' * k + J * k') + 107/100*r^2/D^2 = -R) : A * f'^2 - q * f^2 - 107/100 * r^2 * (f - c * D⁻¹)^2 -
      ((J' * k + J * k') * w^2 + J * k * (2 * w * (f' * D + f * E))
        - (((4*r^3+17/50*r)/2 * (E/D) + A * (F/D - E^2/D^2)) * f^2 + A * (E/D) * (2 * f * f'))) =
    J * (f' * D + f * E - k * w)^2 + R * w^2 := by
  have e3 : (f - c * D⁻¹)^2 = w^2 / D^2 := by rw [hw]; field_simp
  have e4 : J * (f' * D + f * E)^2 = A * (f' + f * (E/D))^2 := by rw [hJ]; field_simp
  rw [e3]
  linear_combination (-(f^2/2)) * g1 - w^2 * g2 - e4

/-- the radial channel -/

lemma rad_channel {f f' : ℝ → ℝ} {L : ℝ} (hL : 10 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    0 ≤ ∫ r in (0:ℝ)..L, ((r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2
      - 107/100 * r^2 * (f r - f (3/5) * Dq (3/5) * (max (Dq r) 1)⁻¹) ^ 2) := by
  intro Dq Nq qR rq rqa
  let radP (r : ℝ) : ℝ := (51/5) + (42214133/132500)*r + (-717820516/33125)*r^2 + (33329696712001/131671875)*r^3 + (-30771828817912/131671875)*r^4 + (493620707325232/395015625)*r^5 + (-1736020118793856/395015625)*r^6 + (377971463285248/79003125)*r^7 + (-1949151058685952/43890625)*r^8 + (935839020068864/7453125)*r^9 + (-10255636730871808/79003125)*r^10 + (16616269041631232/15800625)*r^11 + (-975142125568/6625)*r^12 + (1207959552/25)*r^13
  let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12
  let D2' (r : ℝ) : ℝ := 384*r + 64
  let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1
  let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120
  let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3
  let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975
  let kf (r : ℝ) : ℝ := 1/(r-3/5) + D1 r/Dq r - U2 r/P2 r
  let Jf (r : ℝ) : ℝ := (r^4+17/100*r^2)/2/(Dq r)^2
  let kf' (r : ℝ) : ℝ := -1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2)
  let Jf' (r : ℝ) : ℝ := (4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3
  have cont_rqa : Continuous rqa := @cont_rqa
  have dDq : ∀ (r : ℝ), HasDerivAt Dq (D1 r) r := @dDq
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  have k_pos : ∀ {L : ℝ} (hL : 10 ≤ L), 0 ≤ 1/(L-3/5) + D1 L/Dq L - U2 L/P2 L := @k_pos
  have dD1 : ∀ (r : ℝ), HasDerivAt D1 (D2' r) r := @dD1
  have dJf : ∀ {r : ℝ} (h : 0 ≤ r), HasDerivAt Jf (Jf' r) r := @dJf
  have dkf : ∀ {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0), HasDerivAt kf (kf' r) r := @dkf
  have gs_id : ∀ {r : ℝ} (h : 0 ≤ r), 2 * rq r = (4*r^3 + 17/50*r) * (D1 r / Dq r) + (r^4+17/100*r^2) * (D2' r / Dq r - (D1 r)^2 / (Dq r)^2) - (r^4+17/100*r^2) * (D1 r / Dq r)^2 := @gs_id
  have rad_id : ∀ {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0), (r^4+17/100*r^2)/2/(Dq r)^2 * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r)^2 + (((4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3) * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r) + (r^4+17/100*r^2)/2/(Dq r)^2 * (-1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2))) + 107/100*r^2/(Dq r)^2 = -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) := @rad_id
  have rqa_eq : ∀ {r : ℝ} (h : 0 ≤ r), rqa r = rq r := @rqa_eq
  have radP_nn : ∀ {r : ℝ} (hr : 0 ≤ r), 0 ≤ radP r := @radP_nn
  have hrq := cont_rqa
  have cf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  have cD : Continuous Dq := by unfold Dq; fun_prop
  have D1000 : ∀ r, 0 ≤ r → max (Dq r) 1 = Dq r := fun r hr => max_eq_left (by
    have : 0 ≤ 12*r + 32*r^2 + 64*r^3 := by positivity
    unfold Dq; linarith)
  have cM : Continuous (fun r => (max (Dq r) 1)⁻¹) :=
    (cD.max continuous_const).inv₀ fun r => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  set c := f (3/5) * Dq (3/5) with hc
  set W : ℝ → ℝ := fun r => f r * Dq r - c with hW
  have dW : ∀ r, HasDerivAt W (f' r * Dq r + f r * D1 r) r := fun r => ((hf r).mul (dDq r)).sub_const c
  have W0 : W (3/5) = 0 := by simp [hW, hc]
  set b : ℝ → ℝ := fun r => Jf r * kf r * W r ^ 2 - (r^4+17/100*r^2)/2 * (D1 r/Dq r) * f r ^ 2 with hb
  have hcon : ContinuousOn b (Icc 0 L) := by
    have cs := dslope_cont dW (3/5)
    have cW : Continuous W := continuous_iff_continuousAt.2 fun r => (dW r).continuousAt
    have eb : ∀ r, b r = Jf r * ((D1 r/Dq r - U2 r/P2 r) * W r ^ 2 + W r * dslope W (3/5) r)
        - (r^4+17/100*r^2)/2 * (D1 r/Dq r) * f r ^ 2 := by
      intro r
      by_cases h : r = 3/5
      · simp only [hb]; rw [h, W0]; simp
      · have e : dslope W (3/5) r = W r * (1/(r-3/5)) := by
          rw [dslope_of_ne _ h, slope_def_field, W0]; ring
        simp only [hb, kf]; rw [e]; ring
    rw [show b = _ from funext eb]
    have cP : Continuous P2 := by unfold P2; fun_prop
    have cP' : Continuous U2 := by unfold U2; fun_prop
    have cD1 : Continuous D1 := by unfold D1; fun_prop
    have n1 : ∀ r ∈ Icc 0 L, Dq r ≠ 0 := fun r hr => (Dq_pos hr.1).ne'
    have n2 : ∀ r ∈ Icc 0 L, P2 r ≠ 0 := fun r hr => (P2_pos hr.1).ne'
    have q1 : ContinuousOn (fun r => D1 r/Dq r) (Icc 0 L) := cD1.continuousOn.div cD.continuousOn n1
    have q2 : ContinuousOn (fun r => U2 r/P2 r) (Icc 0 L) := cP'.continuousOn.div cP.continuousOn n2
    have q4 : Continuous (fun r : ℝ => (r^4+17/100*r^2)/2) := by fun_prop
    have q3 : ContinuousOn Jf (Icc 0 L) :=
      q4.continuousOn.div (cD.continuousOn.pow 2) fun r hr => pow_ne_zero 2 (n1 r hr)
    exact (q3.mul (((q1.sub q2).mul (cW.continuousOn.pow 2)).add (cW.continuousOn.mul cs.continuousOn))).sub
      ((q4.continuousOn.mul q1).mul (cf.continuousOn.pow 2))
  have := mono_int (g := fun r => (r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2
      - 107/100 * r^2 * (f r - c * (max (Dq r) 1)⁻¹) ^ 2) (b := b) (L := L) (t := 3/5) (by norm_num) (by linarith)
    (by fun_prop) hcon (fun r hr hne => ?_)
  · have e0 : b 0 = 0 := by simp [hb, Jf]
    have eL : 0 ≤ b L := by
      have h1 : 0 ≤ kf L := k_pos hL
      have h2 := Dq_pos (r := L) (by linarith)
      have h3 : 0 ≤ Jf L := by unfold Jf; positivity
      have : 0 ≤ Jf L * kf L * W L ^ 2 := by positivity
      simp only [hb, h0]; simpa using this
    linarith
  · have hr0 := hr.1.le
    have ht : r - 3/5 ≠ 0 := sub_ne_zero.2 hne
    have h2 := Dq_pos hr0
    have e2 := h2.ne'
    have dq : HasDerivAt (fun r => D1 r/Dq r) (D2' r/Dq r - (D1 r)^2/(Dq r)^2) r :=
      ((dD1 r).div (dDq r) e2).congr_deriv (by field_simp)
    have db : HasDerivAt b ((Jf' r * kf r + Jf r * kf' r) * W r ^ 2 + Jf r * kf r * (2 * W r * (f' r * Dq r + f r * D1 r))
        - (((4*r^3+17/50*r)/2 * (D1 r/Dq r) + (r^4+17/100*r^2)/2 * (D2' r/Dq r - (D1 r)^2/(Dq r)^2)) * f r ^ 2
          + (r^4+17/100*r^2)/2 * (D1 r/Dq r) * (2 * f r * f' r))) r :=
      ((((dJf hr0).mul (dkf hr0 ht)).mul ((dW r).pow 2)).sub (((dA r).mul dq).mul ((hf r).pow 2))).congr_deriv (by simp)
    refine ⟨_, db, ?_⟩
    have g1 := gs_id hr0
    have g2 := rad_id hr0 ht
    rw [D1000 r hr0, rqa_eq hr0]
    have al := rad_alg (f := f r) (f' := f' r) (w := W r) (J' := Jf' r) (k := kf r) (k' := kf' r) (J := Jf r)
      (A := (r^4+17/100*r^2)/2) (D := Dq r) (E := D1 r) (F := D2' r) (r := r) (q := rq r)
      (R := r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) (c := c) e2 rfl rfl (by rw [g1]; ring) (by unfold Jf kf Jf' kf'; exact g2)
    have hp := P2_pos hr0
    have p1 : 0 ≤ Jf r * (f' r * Dq r + f r * D1 r - kf r * W r)^2 := by unfold Jf; positivity
    have p2 : 0 ≤ r * radP r / (2 * (Dq r)^4 * (P2 r)^2) * W r ^ 2 := by have := radP_nn hr0; positivity
    linarith

end BeSeven

end

-- Combine the two channels as in @waltcf, with the new gap
-- Source: https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean
section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace BeSeven

lemma polar_i {F : E3 → ℝ} (hF : Integrable F) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    ∫ x, F x = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3))) ∂sg := by
  intro sg
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  set μ1 := Measure.comap (Subtype.val : ({(0:E3)}ᶜ : Set E3) → E3) volume
  have hms : MeasurableSet ({(0:E3)}ᶜ : Set E3) := (measurableSet_singleton _).compl
  have h0 : ∫ x, F x = ∫ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂μ1 := by
    rw [integral_subtype_comap hms]
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact Measure.ae_ne volume (0:E3)
  have i0 : Integrable (fun x : ({(0:E3)}ᶜ : Set E3) => F (x:E3)) μ1 :=
    (integrableOn_iff_comap_subtypeVal hms).1 hF.integrableOn
  set g : ↥(Metric.sphere (0 : E3) 1) × Ioi (0:ℝ) → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : E3))
  have eg : (g ∘ homeomorphUnitSphereProd E3) = fun x : ({(0:E3)}ᶜ : Set E3) => F (x:E3) := by
    funext x
    have hx : (x : E3) ≠ 0 := x.2
    simp [g, smul_smul, norm_ne_zero_iff.2 hx]
  have me := (homeomorphUnitSphereProd E3).measurableEmbedding
  have i1 : Integrable g (sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.integrable_comp_emb me, eg]; exact i0
  have h1 : ∫ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂μ1 = ∫ p, g p ∂(sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.integral_comp me, ← eg]; rfl
  have hw : ∀ ω : ↥(Metric.sphere (0 : E3) 1), ∫ t, g (ω, t) ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) = ∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3)) := by
    intro ω
    rw [fr, Measure.volumeIoiPow]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_subtype_comap measurableSet_Ioi (fun t : ℝ => t ^ 2 * F (t • (ω : E3)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have : (0:ℝ) ≤ (t:ℝ) ^ (3-1) := pow_nonneg (le_of_lt t.2) _
    simp only [g, smul_eq_mul, ENNReal.toReal_ofReal this]
  rw [h0, h1, integral_prod _ i1]
  exact integral_congr_ae (Filter.Eventually.of_forall hw)

lemma swap_c {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (hH : Continuous H) {L : ℝ} (hL : 0 ≤ L) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in (0:ℝ)..L, H (ω, t)) ∂sg = ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, t) ∂sg) := by
  intro sg
  simp only [intervalIntegral.integral_of_le hL]
  refine integral_integral_swap (f := fun ω t => H (ω, t)) ?_
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  have hK : IsCompact ((univ : Set ↥(Metric.sphere (0 : E3) 1)) ×ˢ Icc (0:ℝ) L) := isCompact_univ.prod isCompact_Icc
  have h1 : IntegrableOn H (univ ×ˢ Icc (0:ℝ) L) (sg.prod volume) := hH.continuousOn.integrableOn_compact hK
  have h2 : IntegrableOn H (univ ×ˢ Ioc (0:ℝ) L) (sg.prod volume) := h1.mono_set (prod_mono le_rfl Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  exact h2

lemma cont_M0 :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Continuous M0 := by
  intro Dq M0
  have : Continuous Dq := by unfold Dq; fun_prop
  exact (this.max continuous_const).inv₀ fun r => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

section

lemma dV {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (ω : ↥(Metric.sphere (0 : E3) 1)) (r : ℝ) : HasDerivAt (fun r : ℝ => v (r • (ω:E3))) (fderiv ℝ v (r • (ω:E3)) ω) r := by
  have h1 : HasDerivAt (fun r : ℝ => r • (ω:E3)) (ω:E3) r := by simpa using (hasDerivAt_id r).smul_const (ω:E3)
  exact comp_deriv hv h1

lemma cV {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => v (p.2 • (p.1:E3))) := hv.continuous.comp (by fun_prop)

lemma cV' {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) := by
  have h1 : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => ((p.2 • (p.1:E3), (p.1:E3)) : E3 × E3)) := by fun_prop
  exact (cont_fd hv).comp h1

/-- spherical average and its derivative -/

lemma cont_av {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (h : Continuous H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4;
    Continuous (av H) := by
  intro sg s4 av
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  unfold av
  refine Continuous.div_const ?_ _
  have := continuous_parametric_integral_of_continuous (μ := sg) (f := fun (r : ℝ) (ω : ↥(Metric.sphere (0 : E3) 1)) => H (ω, r))
    (h.comp (by fun_prop : Continuous fun p : ℝ × ↥(Metric.sphere (0 : E3) 1) => (p.2, p.1))) (isCompact_univ)
  simpa using this

lemma d_av {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4;
    HasDerivAt (av (fun p => v (p.2 • (p.1:E3)))) (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r) r := by
  intro sg s4 av
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  unfold av
  refine HasDerivAt.div_const ?_ _
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := r - 1) (b := r + 1))).exists_bound_of_continuousOn (cV' hv).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (s := Icc (r-1) (r+1))
    (F := fun r (ω : ↥(Metric.sphere (0 : E3) 1)) => v (r • (ω:E3))) (F' := fun r (ω : ↥(Metric.sphere (0 : E3) 1)) => fderiv ℝ v (r • (ω:E3)) (ω:E3))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun r => ((cV hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))).aestronglyMeasurable
  · exact ci ((cV hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r)))
  · exact ((cV' hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω t ht => hC (ω, t) ⟨mem_univ _, ht⟩
  · exact Filter.Eventually.of_forall fun ω t _ => dV hv ω t

end

end BeSeven

end

section

open MeasureTheory Set Metric Real Filter

open scoped RealInnerProductSpace ENNReal

namespace BeSeven

lemma M0_nn (r : ℝ) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    0 ≤ M0 r := by
  intro Dq M0
  exact inv_nonneg.2 (le_trans zero_le_one (le_max_right _ _))

lemma M0_le {r : ℝ} (hr : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    M0 r ≤ ((1 + r)^2)⁻¹ := by
  intro Dq M0
  unfold M0
  refine inv_anti₀ (by positivity) (le_trans ?_ (le_max_left _ _))
  have : 0 ≤ r^3 ∧ 0 ≤ r^4 := ⟨by positivity, by positivity⟩
  unfold Dq; nlinarith

lemma M0_pos (r : ℝ) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    0 < M0 r := by
  intro Dq M0
  exact inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))

lemma int_M0 :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have M0_le : ∀ {r : ℝ} (hr : 0 ≤ r), M0 r ≤ ((1 + r)^2)⁻¹ := @M0_le
  have M0_nn : ∀ (r : ℝ), 0 ≤ M0 r := @M0_nn
  have h : Integrable (fun x : E3 => (1 + ‖x‖) ^ (-(4:ℝ))) := integrable_one_add_norm (by rw [fr]; norm_num)
  refine h.mono' ((cont_M0.comp continuous_norm).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := M0_le (norm_nonneg x)
  have h0 := M0_nn ‖x‖
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
  have : (1 + ‖x‖) ^ (4:ℝ) = ((1 + ‖x‖)^2)^2 := by rw [← pow_mul]; norm_cast
  rw [this, ← inv_pow]
  gcongr

lemma int_M0r :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    IntegrableOn (fun t : ℝ => t^2 * M0 t ^ 2) (Ioi 0) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have M0_le : ∀ {r : ℝ} (hr : 0 ≤ r), M0 r ≤ ((1 + r)^2)⁻¹ := @M0_le
  have M0_nn : ∀ (r : ℝ), 0 ≤ M0 r := @M0_nn
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi (0:ℝ))).mono' (((continuous_pow 2).mul (cont_M0.pow 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : (0:ℝ) < t := ht
  have h1 := M0_le ht.le
  have h0 := M0_nn t
  rw [Real.norm_of_nonneg (by positivity)]
  calc t^2 * M0 t ^ 2 ≤ t^2 * (((1+t)^2)⁻¹)^2 := by gcongr
    _ ≤ (1+t^2)⁻¹ := by
      rw [← one_div, ← one_div, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos ht 2, pow_pos ht 3, pow_pos ht 4]

lemma NN_eq :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    NN = s4 * ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := by
  intro sg s4 Dq M0 NN
  have polar_i : ∀ {F : E3 → ℝ} (hF : Integrable F), ∫ x, F x = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3))) ∂sg := @polar_i
  have int_M0 : Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := @int_M0
  unfold NN
  rw [polar_i int_M0]
  have : ∀ ω : ↥(Metric.sphere (0 : E3) 1), ∫ t in Ioi (0:ℝ), t ^ 2 * M0 ‖t • (ω:E3)‖ ^ 2 = ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := by
    intro ω
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0:ℝ) < t := ht
    simp only [norm_smul, S2_norm, mul_one, Real.norm_of_nonneg ht.le]
  simp_rw [this]
  rw [integral_const]; rfl

lemma NN_pos :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    0 < NN := by
  intro Dq M0 NN
  have int_M0 : Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := @int_M0
  have M0_pos : ∀ (r : ℝ), 0 < M0 r := @M0_pos
  unfold NN
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) int_M0]
  have : Function.support (fun x : E3 => M0 ‖x‖ ^ 2) = univ := by
    ext x; simp [(M0_pos ‖x‖).ne']
  rw [this]; simp

lemma int_inv {w : E3 → ℝ} (h : Continuous w) (hc : HasCompactSupport w) : Integrable (fun x => w x / ‖x‖) := by
  have h1 : LocallyIntegrable (fun x : E3 => ‖x‖⁻¹) volume :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by rw [fr]; norm_num) (by rw [fr]; norm_num)
      (Eventually.of_forall fun x => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_one, one_mul, Real.norm_of_nonneg (by positivity)])
      (by fun_prop)
  have := h1.integrable_smul_left_of_hasCompactSupport h hc
  simpa [div_eq_mul_inv] using this

section

/-- the radial integrand of the form -/

lemma cGf {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    let Gf (v : E3 → ℝ) (p : ↥(Metric.sphere (0 : E3) 1) × ℝ) : ℝ := (p.2^4+17/100*p.2^2)/2 * (∑ α, (fderiv ℝ v (p.2 • (p.1:E3)) (bv α))^2) - (rqa p.2 + 107/100*p.2^2) * v (p.2 • (p.1:E3)) ^ 2;
    Continuous (Gf v) := by
  intro bv Dq Nq qR rq rqa Gf
  have cont_rqa : Continuous rqa := @cont_rqa
  have h1 := cV hv
  have h2 : ∀ α, Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => fderiv ℝ v (p.2 • (p.1:E3)) (bv α)) := fun α =>
    (cont_fd hv).comp (by fun_prop : Continuous fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => ((p.2 • (p.1:E3), bv α) : E3 × E3))
  have h3 := cont_rqa
  unfold Gf; fun_prop

/-- splitting into the spherical average and the rest, at a fixed radius -/

lemma split_r {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (c r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let s4 : ℝ := sg.real univ;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4;
    let Gf (v : E3 → ℝ) (p : ↥(Metric.sphere (0 : E3) 1) × ℝ) : ℝ := (p.2^4+17/100*p.2^2)/2 * (∑ α, (fderiv ℝ v (p.2 • (p.1:E3)) (bv α))^2) - (rqa p.2 + 107/100*p.2^2) * v (p.2 • (p.1:E3)) ^ 2;
    s4 * ((r^4+17/100*r^2)/2 * (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2 - rqa r * (av (fun p => v (p.2 • (p.1:E3))) r)^2
      - 107/100*r^2*(av (fun p => v (p.2 • (p.1:E3))) r - c * M0 r)^2)
    + ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2
        + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2
        - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2) ∂sg ≤
    (∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg) + s4 * (107/100 * (2*c*(r^2*M0 r*av (fun p => v (p.2 • (p.1:E3))) r) - c^2*(r^2*M0 r^2))) := by
  intro sg bv s4 Dq Nq qR rq rqa M0 av Gf
  let un (x : E3) : E3 := ‖x‖⁻¹ • x
  let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p)
  let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2
  have s4_pos : 0 < s4 := @s4_pos
  have quad_int : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (cf : Continuous f) (A B C : ℝ), ∫ η, (A * f η ^ 2 + B * f η + C) ∂sg = A * (∫ η, f η ^ 2 ∂sg) + B * (∫ η, f η ∂sg) + C * s4 := @quad_int
  have sphere_poincare : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), ∫ ω : ↥(Metric.sphere (0 : E3) 1), (u (r • (ω:E3)) - (∫ η : ↥(Metric.sphere (0 : E3) 1), u (r • (η:E3)) ∂sg) / s4) ^ 2 ∂sg ≤ π ^ 2 / 8 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r ^ 2 * Dp u r ω ∂sg := @sphere_poincare
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  have Dp_eq : ∀ {u : E3 → ℝ} (r : ℝ) (ω : ↥(Metric.sphere (0 : E3) 1)), Dp u r ω = ∑ α, (fderiv ℝ u (r • (ω:E3)) (bv α)) ^ 2 - (fderiv ℝ u (r • (ω:E3)) ω) ^ 2 := @Dp_eq
  have hs := s4_pos
  set V : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => v (r • (ω:E3)) with hV
  set V' : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => fderiv ℝ v (r • (ω:E3)) (ω:E3) with hV'
  have cv : Continuous V := (cV hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))
  have cv' : Continuous V' := (cV' hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))
  set m := av (fun p => v (p.2 • (p.1:E3))) r with hm
  set m' := av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r with hm'
  have em : ∫ ω, V ω ∂sg = s4 * m := by rw [hm]; unfold av; field_simp; rfl
  have em' : ∫ ω, V' ω ∂sg = s4 * m' := by rw [hm']; unfold av; field_simp; rfl
  have var : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (_ : Continuous f) (n : ℝ), ∫ ω, f ω ∂sg = s4 * n →
      ∫ ω, (f ω - n)^2 ∂sg = (∫ ω, f ω ^2 ∂sg) - s4 * n^2 := by
    intro f cf n hn
    have : ∀ ω, (f ω - n)^2 = 1 * f ω ^2 + (-2*n) * f ω + n^2 := fun ω => by ring
    simp_rw [this]; rw [quad_int cf, hn]; ring
  have v1 := var cv m em
  have v2 := var cv' m' em'
  have sp := sphere_poincare hv r
  have cS : ∀ α, Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => fderiv ℝ v (r • (ω:E3)) (bv α)) := fun α =>
    (cont_fd hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => ((r • (ω:E3), bv α) : E3 × E3))
  set S : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => ∑ α, (fderiv ℝ v (r • (ω:E3)) (bv α))^2 with hS
  have cSS : Continuous S := continuous_finsetSum _ fun α _ => (cS α).pow 2
  have hD : ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg = r^2 * ((∫ ω, S ω ∂sg) - ∫ ω, V' ω ^2 ∂sg) := by
    rw [integral_const_mul, ← integral_sub (ci cSS) (ci (by fun_prop : Continuous fun ω => V' ω ^2))]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => Dp_eq r ω)
  have hD0 : 0 ≤ ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg := integral_nonneg fun ω =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have em2 : (∫ η : ↥(Metric.sphere (0 : E3) 1), v (r • (η:E3)) ∂sg) / s4 = m := rfl
  rw [em2] at sp
  have hpi : 0.81 * (π^2/8) ≤ 1 := by
    have h1 := Real.pi_lt_d4
    have h2 := Real.pi_pos
    nlinarith
  have key : 0.81 * ∫ ω, (V ω - m)^2 ∂sg ≤ r^2 * ((∫ ω, S ω ∂sg) - ∫ ω, V' ω ^2 ∂sg) := by
    rw [← hD]
    calc 0.81 * ∫ ω, (V ω - m)^2 ∂sg ≤ 0.81 * (π^2/8 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg) := by gcongr
      _ = (0.81 * (π^2/8)) * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg := by ring
      _ ≤ 1 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg := by gcongr
      _ = _ := one_mul _
  have i1 : ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(V' ω - m')^2 + 0.81*(r^2+17/100)/2*(V ω - m)^2 - (rqa r + 107/100*r^2)*(V ω - m)^2) ∂sg =
      (r^2+17/100)/2*r^2 * ∫ ω, (V' ω - m')^2 ∂sg + (0.81*(r^2+17/100)/2 - (rqa r + 107/100*r^2)) * ∫ ω, (V ω - m)^2 ∂sg := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ci (by fun_prop)) (ci (by fun_prop))]
    congr 1; ext ω; ring
  have i2 : ∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg = (r^4+17/100*r^2)/2 * (∫ ω, S ω ∂sg) - (rqa r + 107/100*r^2) * ∫ ω, V ω ^2 ∂sg := by
    unfold Gf
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (ci (by fun_prop)) (ci (by fun_prop))]
  have goal1 : ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - m')^2
        + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - m)^2 - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - m)^2) ∂sg = _ := i1
  rw [goal1, i2, v2]
  have k2 := mul_le_mul_of_nonneg_left key (show 0 ≤ (r^2+17/100)/2 by positivity)
  rw [v1] at k2 ⊢
  linarith

lemma cont_qn :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    Continuous (fun x : E3 => qR ‖x‖) := by
  intro Dq Nq qR
  unfold qR Nq Dq
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := norm_nonneg x
  positivity

/-- **the one-electron gap inequality** -/

theorem star {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    0 ≤ (∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2))
      + 107/100 * ((∫ x : E3, M0 ‖x‖ * v x)^2 / NN) := by
  intro bv Dq Nq qR M0 NN
  let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  let s4 : ℝ := sg.real univ
  let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r
  let rqa (r : ℝ) : ℝ := rq |r|
  let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4
  let Gf (v : E3 → ℝ) (p : ↥(Metric.sphere (0 : E3) 1) × ℝ) : ℝ := (p.2^4+17/100*p.2^2)/2 * (∑ α, (fderiv ℝ v (p.2 • (p.1:E3)) (bv α))^2) - (rqa p.2 + 107/100*p.2^2) * v (p.2 • (p.1:E3)) ^ 2
  have s4_pos : 0 < s4 := @s4_pos
  have NN_pos : 0 < NN := @NN_pos
  have cGf : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v), Continuous (Gf v) := @cGf
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have cont_M0 : Continuous M0 := @cont_M0
  have cont_av : ∀ {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (h : Continuous H), Continuous (av H) := @cont_av
  have d_av : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (r : ℝ), HasDerivAt (av (fun p => v (p.2 • (p.1:E3)))) (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r) r := @d_av
  have polar_i : ∀ {F : E3 → ℝ} (hF : Integrable F), ∫ x, F x = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3))) ∂sg := @polar_i
  have swap_c : ∀ {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (hH : Continuous H) {L : ℝ} (hL : 0 ≤ L), ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in (0:ℝ)..L, H (ω, t)) ∂sg = ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, t) ∂sg) := @swap_c
  have rqa_eq : ∀ {r : ℝ} (h : 0 ≤ r), rqa r = rq r := @rqa_eq
  have cont_rqa : Continuous rqa := @cont_rqa
  have rad_channel : ∀ {f f' : ℝ → ℝ} {L : ℝ} (hL : 10 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0), 0 ≤ ∫ r in (0:ℝ)..L, ((r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2 - 107/100 * r^2 * (f r - f (3/5) * Dq (3/5) * (max (Dq r) 1)⁻¹) ^ 2) := @rad_channel
  have ang_channel : ∀ {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0), 0 ≤ ∫ r in (0:ℝ)..L, ((r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rqa r + 107/100 * r^2) * f r ^ 2) := @ang_channel
  have split_r : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (c r : ℝ), s4 * ((r^4+17/100*r^2)/2 * (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2 - rqa r * (av (fun p => v (p.2 • (p.1:E3))) r)^2 - 107/100*r^2*(av (fun p => v (p.2 • (p.1:E3))) r - c * M0 r)^2) + ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2 + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2 - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2) ∂sg ≤ (∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg) + s4 * (107/100 * (2*c*(r^2*M0 r*av (fun p => v (p.2 • (p.1:E3))) r) - c^2*(r^2*M0 r^2))) := @split_r
  have int_M0r : IntegrableOn (fun t : ℝ => t^2 * M0 t ^ 2) (Ioi 0) := @int_M0r
  have NN_eq : NN = s4 * ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := @NN_eq
  have hs := s4_pos
  have hN := NN_pos
  obtain ⟨R1, hR1⟩ := hc.isCompact.isBounded.subset_closedBall (0:E3)
  set R0 := max (R1 + 1) 10 with hR0
  have far : ∀ x : E3, R0 ≤ ‖x‖ → x ∉ tsupport v := by
    intro x hx h
    have := hR1 h
    rw [mem_closedBall_zero_iff] at this
    have := le_max_left (R1+1) 10
    linarith
  have v0 : ∀ x : E3, R0 ≤ ‖x‖ → v x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (far x hx)
  have dv0 : ∀ x : E3, R0 ≤ ‖x‖ → fderiv ℝ v x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => far x hx (tsupport_fderiv_subset ℝ h)
  have nrm : ∀ (ω : ↥(Metric.sphere (0 : E3) 1)) {t : ℝ}, 0 ≤ t → ‖t • (ω:E3)‖ = t := fun ω t ht => by
    rw [norm_smul, S2_norm, mul_one, Real.norm_of_nonneg ht]
  have cfd := hv.continuous_fderiv (by norm_num)
  have cv := hv.continuous
  have cS : Continuous (fun x : E3 => ∑ α, (fderiv ℝ v x (bv α))^2) :=
    continuous_finsetSum _ fun α _ => (cfd.clm_apply continuous_const).pow 2
  have hv2 : HasCompactSupport (fun x => v x ^2) := hc.comp_left (g := fun t : ℝ => t^2) (by simp)
  have cGa := cGf hv
  -- integrability
  have I1 : Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0:E3) R0) fun x hx => ?_
    have : R0 ≤ ‖x‖ := by rw [mem_closedBall_zero_iff] at hx; linarith
    simp [dv0 x this]
  have I2 : Integrable (fun x : E3 => (qR ‖x‖ + 107/100) * v x^2) :=
    Continuous.integrable_of_hasCompactSupport ((cont_qn.add continuous_const).mul (cv.pow 2)) hv2.mul_left
  have I3 := (int_inv (cv.pow 2) hv2).const_mul (17/25)
  have IF : Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2) := by
    refine (I1.sub (I2.add I3)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply]; ring
  have IM : Integrable (fun x : E3 => M0 ‖x‖ * v x) :=
    Continuous.integrable_of_hasCompactSupport ((cont_M0.comp continuous_norm).mul cv) hc.mul_left
  -- radial functions
  have cVp := cV hv
  have cVp' := cV' hv
  set f : ℝ → ℝ := av (fun p => v (p.2 • (p.1:E3))) with hf
  set f' : ℝ → ℝ := av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) with hf'
  have cf : Continuous f := cont_av cVp
  have cf' : Continuous f' := cont_av cVp'
  have df : ∀ r, HasDerivAt f (f' r) r := d_av hv
  have R10 : (10:ℝ) ≤ R0 := le_max_right _ _
  have f0 : ∀ r : ℝ, R0 ≤ r → f r = 0 := by
    intro r hr
    have : ∀ ω : ↥(Metric.sphere (0 : E3) 1), v (r • (ω:E3)) = 0 := fun ω => v0 _ (by rw [nrm ω (by linarith)]; exact hr)
    simp [hf, av, this]
  have tail : ∀ {g : ℝ → ℝ} {L : ℝ}, 0 ≤ L → (∀ t, L < t → g t = 0) → ∫ t in Ioi (0:ℝ), g t = ∫ t in (0:ℝ)..L, g t := by
    intro g L hL hg
    rw [intervalIntegral.integral_of_le hL]
    have hsub : Ioc (0:ℝ) L ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi hsub fun t ht => ?_
    refine hg t (not_le.1 fun h => ht.2 ⟨ht.1, h⟩)
  -- the two integrals in polar coordinates
  have E1 : ∀ L, R0 ≤ L → ∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2) =
      ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, t) ∂sg) := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    rw [polar_i IF, ← swap_c cGa hL0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← tail hL0 (g := fun t => Gf v (ω, t)) fun t ht => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht : (0:ℝ) < t := ht
      simp only [Gf, nrm ω ht.le, rqa_eq ht.le, rq]
      field_simp
      try ring
    · have h1 : R0 ≤ ‖t • (ω:E3)‖ := by rw [nrm ω (by linarith)]; linarith
      simp [Gf, v0 _ h1, dv0 _ h1]
  have E2 : ∀ L, R0 ≤ L → ∫ x : E3, M0 ‖x‖ * v x = s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t * f t := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have cH : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => p.2^2 * (M0 p.2 * v (p.2 • (p.1:E3)))) := by have := cont_M0; fun_prop
    rw [polar_i IM, ← intervalIntegral.integral_const_mul]
    calc _ = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in (0:ℝ)..L, t^2 * (M0 t * v (t • (ω:E3)))) ∂sg := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only
          rw [← tail hL0 (g := fun t => t^2 * (M0 t * v (t • (ω:E3)))) fun t ht => by
            have h1 : R0 ≤ ‖t • (ω:E3)‖ := by rw [nrm ω (by linarith)]; linarith
            simp [v0 _ h1]]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht : (0:ℝ) < t := ht
          simp only [nrm ω ht.le]
      _ = ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), t^2 * (M0 t * v (t • (ω:E3))) ∂sg) := swap_c cH hL0
      _ = _ := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          show ∫ ω : ↥(Metric.sphere (0 : E3) 1), t^2 * (M0 t * v (t • (ω:E3))) ∂sg = s4 * (t^2 * M0 t * f t)
          rw [integral_const_mul, integral_const_mul, hf]
          unfold av
          field_simp
  set X := ∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2)
  set Y := ∫ x : E3, M0 ‖x‖ * v x
  set c := f (3/5) * Dq (3/5) with hcd
  have main : ∀ L, R0 ≤ L → 0 ≤ X + 107/100 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2)) := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have cM := cont_M0
    have cq := cont_rqa
    have A1 := rad_channel (L := L) (by linarith) df cf' (f0 L hL)
    have A2 : ∀ ω : ↥(Metric.sphere (0 : E3) 1), 0 ≤ ∫ r in (0:ℝ)..L, ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - f' r)^2
        + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - f r)^2 - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - f r)^2) := by
      intro ω
      refine ang_channel (f := fun r => v (r • (ω:E3)) - f r) (f' := fun r => fderiv ℝ v (r • (ω:E3)) (ω:E3) - f' r) hL0
        (fun r => (dV hv ω r).sub (df r)) ?_ ?_
      · exact (cVp'.comp (by fun_prop : Continuous fun r : ℝ => (ω, r))).sub cf'
      · simp only [f0 L hL, v0 (L • (ω:E3)) (by rw [nrm ω hL0]; exact hL), sub_zero]
    set H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ := fun p => ((p.2^2+17/100)/2*p.2^2*(fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3) - f' p.2)^2
        + 0.81*(p.2^2+17/100)/2*(v (p.2 • (p.1:E3)) - f p.2)^2 - (rqa p.2 + 107/100*p.2^2)*(v (p.2 • (p.1:E3)) - f p.2)^2) with hH
    have cH : Continuous H := by simp only [hH]; fun_prop
    have A3 : 0 ≤ ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, t) ∂sg) := by
      rw [← swap_c cH hL0]; exact integral_nonneg A2
    have cI : ∀ {K : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ}, Continuous K → Continuous (fun t => ∫ ω : ↥(Metric.sphere (0 : E3) 1), K (ω, t) ∂sg) := by
      intro K hK
      have := (cont_av hK).mul (continuous_const (y := s4))
      refine this.congr fun t => ?_
      show (∫ ω : ↥(Metric.sphere (0 : E3) 1), K (ω, t) ∂sg) / s4 * s4 = _
      field_simp
    set I : ℝ → ℝ := fun r => (r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2 - 107/100 * r^2 * (f r - c * M0 r) ^ 2 with hI
    have cII : Continuous I := by simp only [hI]; fun_prop
    set T : ℝ → ℝ := fun r => s4 * (107/100 * (2*c*(r^2*M0 r*f r) - c^2*(r^2*M0 r^2))) with hT
    have cT : Continuous T := by simp only [hT]; fun_prop
    have mono : ∫ r in (0:ℝ)..L, (s4 * I r + ∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) ≤ ∫ r in (0:ℝ)..L, ((∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg) + T r) := by
      refine intervalIntegral.integral_mono_on hL0 (((cII.const_mul s4).add (cI cH)).intervalIntegrable _ _)
        (((cI cGa).add cT).intervalIntegrable _ _) fun r _ => ?_
      exact split_r hv c r
    rw [intervalIntegral.integral_add ((cII.const_mul s4).intervalIntegrable _ _) ((cI cH).intervalIntegrable _ _),
      intervalIntegral.integral_add ((cI cGa).intervalIntegrable _ _) (cT.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ← E1 L hL] at mono
    have A1' : 0 ≤ ∫ r in (0:ℝ)..L, I r := A1
    have eT : ∫ r in (0:ℝ)..L, T r = 107/100 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2)) := by
      have j1 : IntervalIntegrable (fun r => r^2*M0 r*f r) volume 0 L := (by fun_prop : Continuous fun r => r^2*M0 r*f r).intervalIntegrable _ _
      have j2 : IntervalIntegrable (fun r => r^2*M0 r^2) volume 0 L := (by fun_prop : Continuous fun r => r^2*M0 r^2).intervalIntegrable _ _
      simp only [hT]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (j1.const_mul _) (j2.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, E2 L hL]
      ring
    rw [eT] at mono
    have := mul_nonneg hs.le A1'
    linarith
  -- let the radius tend to infinity
  have lim : Tendsto (fun L : ℝ => X + 107/100 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2))) atTop
      (nhds (X + 107/100 * (2*c*Y - c^2 * NN))) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 int_M0r tendsto_id
    rw [NN_eq]
    exact (((h1.const_mul s4).const_mul (c^2)).const_sub _ |>.const_mul (107/100)).const_add X
  have h2 := ge_of_tendsto lim (eventually_atTop.2 ⟨R0, main⟩)
  have h3 : 2*c*Y - c^2*NN ≤ Y^2/NN := by
    rw [le_div_iff₀ hN]
    nlinarith [sq_nonneg (c*NN - Y)]
  linarith

end

end BeSeven

end

-- Orbital occupation for fixed spin, from @waltcf
-- Source: https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean
section

open MeasureTheory Metric Filter

open scoped RealInnerProductSpace

namespace BeSeven

lemma continuous_ins {n : ℕ} (i : Fin (n+1)) (y : E3) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Continuous (ins i y) := by
  intro ins
  refine continuous_pi fun j => ?_
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · have : (fun x : (Fin n → E3) => ins i y x i) = fun _ => y := by funext; simp [ins]
    rw [this]; exact continuous_const
  · simpa [ins] using (continuous_apply k : Continuous (fun x : (Fin n → E3) => x k))

lemma cont_insy {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Continuous (fun y : E3 => ins i y x) := by
  intro ins
  refine continuous_pi fun k => ?_
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · have : (fun y : E3 => ins i y x i) = id := by funext y; simp [ins]
    rw [this]; exact continuous_id
  · simpa [ins] using continuous_const

section

lemma upd_ins {n : ℕ} (i : Fin (n+1)) (y z : E3) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Function.update (ins i y x) i z = ins i z x := by
  intro ins
  funext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [ins]
  · simp [ins, Function.update_of_ne (Fin.succAbove_ne i l)]

/-- integrate out the `j`-th electron against `φ` -/

lemma cont_Af {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    Continuous (Af φ f j) := by
  intro Af
  have h : Continuous (fun p : (Fin (n+1) → E3) × E3 => φ p.2 • f (Function.update p.1 j p.2)) := by
    refine (hφ.comp continuous_snd).smul (hf.comp ?_)
    exact continuous_fst.update j continuous_snd
  have := continuous_parametric_integral_of_continuous (μ := (volume : Measure E3)) (f := fun (x : (Fin (n+1) → E3)) (z : E3) => φ z • f (Function.update x j z)) h hφc
  refine this.congr fun x => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

lemma Af_ins {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := by
  intro ins Af
  have upd_ins : ∀ {n : ℕ} (i : Fin (n+1)) (y z : E3) (x : (Fin n → E3)), Function.update (ins i y x) i z = ins i z x := @upd_ins
  unfold Af; simp_rw [upd_ins]

/-- the projection of `f` onto the orbital `φ` in the `j`-th electron (up to a constant) -/

lemma cont_vf {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    Continuous (vf φ f j) := by
  intro Af vf
  have cont_Af : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (Af φ f j) := @cont_Af
  exact (hφ.comp (continuous_apply j)).smul (cont_Af hf hφ hφc j)

lemma vf_zero {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    vf φ f j x = 0 := by
  intro Af vf
  obtain ⟨k, hk⟩ : ∃ k, R < ‖x k‖ := by
    by_contra h; push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg hR0).2 h) (not_le.2 hx)
  unfold vf
  by_cases hkj : k = j
  · subst hkj; rw [hφR _ hk, zero_smul]
  · have : ∀ z, f (Function.update x j z) = 0 := by
      intro z
      apply hfR
      refine hk.trans_le ?_
      have := norm_le_pi_norm (Function.update x j z) k
      rwa [Function.update_of_ne hkj] at this
    unfold Af; simp [this]

lemma cs_ball {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) {g : (Fin (n+1) → E3) → ℂ} (h : ∀ x, R < ‖x‖ → g x = 0) : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : (Fin (n+1) → E3)) R) fun x hx => h x (by simpa using hx)

lemma fub {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := by
  intro ins
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm
  have hi : Integrable (fun p : E3 × (Fin n → E3) => F (ins i p.1 p.2)) (volume.prod volume) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have h1 := mp.integral_comp' F
  rw [← h1]
  exact integral_prod_symm (μ := (volume : Measure E3)) (ν := (volume : Measure ((Fin n → E3)))) _ hi

lemma int_vv {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (a b : (Fin (n+1) → E3) → ℂ) (ca : Continuous a) (cb : Continuous b) (ha : ∀ x, R < ‖x‖ → a x = 0) : Integrable (fun x => ⟪a x, b x⟫) := by
  refine (ca.inner cb).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : (Fin (n+1) → E3)) R) fun x hx => ?_
  rw [ha x (by simpa using hx), inner_zero_left]

lemma int_slice {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Integrable (fun z => φ z • f (ins i z x)) := by
  intro ins
  have cont_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), Continuous (fun y : E3 => ins i y x) := @cont_insy
  have hc := cont_insy i x
  exact (hφ.smul (hf.comp hc)).integrable_of_hasCompactSupport hφc.smul_right

lemma fv {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
    ∫ x, ⟪f x, vf φ f i x⟫ = Sf φ f i := by
  intro ins Af vf Sf
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have int_slice : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (i : Fin (n+1)) (x : (Fin n → E3)), Integrable (fun z => φ z • f (ins i z x)) := @int_slice
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ hf (cont_vf hf hφ hφc i) hfR) i]
  unfold Sf
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [vf, Af_ins]
  set A := ∫ z, φ z • f (ins i z x)
  have e : ∀ y : E3, ⟪f (ins i y x), φ (ins i y x i) • A⟫ = ⟪A, φ y • f (ins i y x)⟫ := by
    intro y
    have : ins i y x i = y := by simp [ins]
    rw [this, inner_smul_right, inner_smul_right, real_inner_comm]
  simp_rw [e]
  rw [integral_inner (int_slice hf hφ hφc i x) A, real_inner_self_eq_norm_sq]

lemma vv {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
    ∫ x, ⟪vf φ f i x, vf φ f i x⟫ = (∫ z, φ z^2) * Sf φ f i := by
  intro ins Af vf Sf
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have vf_zero : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖), vf φ f j x = 0 := @vf_zero
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have cv := cont_vf hf hφ hφc i
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ cv cv (vf_zero hR0 hfR hφR i)) i]
  unfold Sf
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [vf, Af_ins]
  set A := ∫ z, φ z • f (ins i z x)
  have e : ∀ y : E3, ⟪φ (ins i y x i) • A, φ (ins i y x i) • A⟫ = φ y^2 * ‖A‖^2 := by
    intro y
    have : ins i y x i = y := by simp [ins]
    rw [this, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
  simp_rw [e]
  rw [integral_mul_const]

lemma vw {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) {i j : Fin (n+1)} (hij : i ≠ j) (anti : ∀ x, f (x ∘ Equiv.swap i j) = -f x) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    ∫ x, ⟪vf φ f i x, vf φ f j x⟫ = 0 := by
  intro Af vf
  let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have vf_zero : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖), vf φ f j x = 0 := @vf_zero
  have cont_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), Continuous (fun y : E3 => ins i y x) := @cont_insy
  have int_slice : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (i : Fin (n+1)) (x : (Fin n → E3)), Integrable (fun z => φ z • f (ins i z x)) := @int_slice
  have cont_Af : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (Af φ f j) := @cont_Af
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have cv := cont_vf hf hφ hφc
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ (cv i) (cv j) (vf_zero hR0 hfR hφR i)) i]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  set A := ∫ z, φ z • f (ins i z x)
  have hB : Continuous (fun p : E3 × E3 => Function.update (ins i p.1 x) j p.2) := by
    have h1 := cont_insy i x
    exact (h1.comp continuous_fst).update j continuous_snd
  set H : E3 × E3 → ℂ := fun p => φ p.1 • (φ p.2 • f (Function.update (ins i p.1 x) j p.2)) with hH
  have cH : Continuous H := (hφ.comp continuous_fst).smul ((hφ.comp continuous_snd).smul (hf.comp hB))
  have sH : HasCompactSupport H := by
    refine HasCompactSupport.intro (hφc.isCompact.prod hφc.isCompact) fun p hp => ?_
    simp only [hH]
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul, smul_zero]
  have iH : Integrable H (volume.prod volume) := cH.integrable_of_hasCompactSupport sH
  have sw : ∀ p : E3 × E3, H p.swap = - H p := by
    rintro ⟨y, z⟩
    simp only [hH, Prod.swap]
    have : Function.update (ins i z x) j y = (Function.update (ins i y x) j z) ∘ Equiv.swap i j := by
      funext l
      by_cases h1 : l = i
      · subst h1; simp [Function.update_of_ne hij, ins]
      · by_cases h2 : l = j
        · subst h2; simp [Function.update_of_ne hij, ins]
        · rw [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2, Function.update_of_ne h2]
          obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq h1
          rw [← hm]; simp [ins]
    rw [this, anti, smul_neg, smul_neg, smul_comm]
  have h0 : ∫ p, H p ∂((volume : Measure E3).prod volume) = 0 := by
    have h1 := integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) H
    simp_rw [sw] at h1
    rw [integral_neg] at h1
    exact self_eq_neg.1 h1.symm
  have h2 : ∫ y, φ y • Af φ f j (ins i y x) = 0 := by
    rw [integral_prod _ iH] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hH, Af]
    rw [integral_smul]
  have i2 : Integrable (fun y => φ y • Af φ f j (ins i y x)) :=
    int_slice (cont_Af hf hφ hφc j) hφ hφc i x
  have e : ∀ y : E3, ⟪vf φ f i (ins i y x), vf φ f j (ins i y x)⟫ = φ (x k) * ⟪A, φ y • Af φ f j (ins i y x)⟫ := by
    intro y
    have a1 : ins i y x i = y := by simp [ins]
    have a2 : ins i y x j = x k := by rw [← hk]; simp [ins]
    simp only [vf, Af_ins, a1, a2]
    rw [inner_smul_left, inner_smul_right, inner_smul_right]; simp only [conj_trivial]; ring
  simp only [e, Pi.zero_apply]
  rw [integral_const_mul, integral_inner i2 A, h2, inner_zero_right, mul_zero]

/-- **Pauli principle**: electrons that are antisymmetric under exchange occupy an orbital at most once -/

theorem pauli {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (I : Finset (Fin (n+1))) (anti : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, f (x ∘ Equiv.swap i j) = -f x)
    {N : ℝ} (hN : 0 < N) (hle : ∫ z, φ z^2 ≤ N) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
    ∑ i ∈ I, Sf φ f i ≤ N * ∫ x, ‖f x‖^2 := by
  intro ins Sf
  let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
  let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have vf_zero : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖), vf φ f j x = 0 := @vf_zero
  have fv : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)), ∫ x, ⟪f x, vf φ f i x⟫ = Sf φ f i := @fv
  have vv : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)), ∫ x, ⟪vf φ f i x, vf φ f i x⟫ = (∫ z, φ z^2) * Sf φ f i := @vv
  have vw : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) {i j : Fin (n+1)} (hij : i ≠ j) (anti : ∀ x, f (x ∘ Equiv.swap i j) = -f x), ∫ x, ⟪vf φ f i x, vf φ f j x⟫ = 0 := @vw
  have cv := cont_vf hf hφ hφc
  have z := vf_zero hR0 hfR hφR
  set S := ∑ i ∈ I, Sf φ f i
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity
  set w : (Fin (n+1) → E3) → ℂ := fun x => ∑ i ∈ I, vf φ f i x with hw
  have cw : Continuous w := continuous_finsetSum _ fun i _ => cv i
  have zw : ∀ x, R < ‖x‖ → w x = 0 := fun x hx => Finset.sum_eq_zero fun i _ => z i x hx
  have iv := fun a b ca cb ha => int_vv hf hφ hφc hR0 hfR hφR a b ca cb ha
  have e1 : ∫ x, ⟪f x, w x⟫ = S := by
    simp only [hw, inner_sum]
    rw [integral_finsetSum _ fun i _ => iv _ _ hf (cv i) hfR]
    exact Finset.sum_congr rfl fun i _ => fv hf hφ hφc hR0 hfR hφR i
  have e2 : ∫ x, ⟪w x, w x⟫ = (∫ z, φ z^2) * S := by
    have h0 : ∀ x, ⟪w x, w x⟫ = ∑ i ∈ I, ∑ j ∈ I, ⟪vf φ f i x, vf φ f j x⟫ := by
      intro x; simp only [hw]; rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_sum]
    simp_rw [h0]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iv _ _ (cv i) (cv j) (z i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => iv _ _ (cv i) (cv j) (z i), Finset.sum_eq_single i]
    · exact vv hf hφ hφc hR0 hfR hφR i
    · intro j hj hji
      exact vw hf hφ hφc hR0 hfR hφR hji.symm (anti i hi j hj hji.symm)
    · intro h; exact absurd hi h
  have key : 0 ≤ ∫ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 := integral_nonneg fun _ => by positivity
  have e3 : ∫ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 = (∫ x, ‖f x‖^2) - 2 * N⁻¹ * S + (N⁻¹)^2 * ((∫ z, φ z^2) * S) := by
    have : ∀ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 = ⟪f x, f x⟫ - 2 * N⁻¹ * ⟪f x, w x⟫ + (N⁻¹)^2 * ⟪w x, w x⟫ := by
      intro x
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [this]
    have i12 : Integrable (fun x => ⟪f x, f x⟫ - 2 * N⁻¹ * ⟪f x, w x⟫) := (iv _ _ hf hf hfR).sub ((iv _ _ hf cw hfR).const_mul _)
    rw [integral_add i12 ((iv _ _ cw cw zw).const_mul _),
      integral_sub (iv _ _ hf hf hfR) ((iv _ _ hf cw hfR).const_mul _), integral_const_mul, integral_const_mul, e1, e2]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [e3] at key
  have h1 : (N⁻¹)^2 * ((∫ z, φ z^2) * S) ≤ (N⁻¹)^2 * (N * S) := by gcongr
  have h2 : (N⁻¹)^2 * (N * S) = N⁻¹ * S := by field_simp
  have h3 : N⁻¹ * S ≤ ∫ x, ‖f x‖^2 := by linarith
  rwa [inv_mul_le_iff₀ hN] at h3

end

end BeSeven

end

-- Adapt the one-electron estimate to particle slices, following @waltcf
-- Source: https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean
section

open MeasureTheory Metric Filter

open scoped RealInnerProductSpace

namespace BeSeven

section

lemma int_cc {N : ℕ} {f : (Fin N → E3) → ℝ} (h : Continuous f) (hc : HasCompactSupport f) : Integrable f := h.integrable_of_hasCompactSupport hc

lemma continuous_kin {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    Continuous (kin i f) := by
  intro e kin
  exact continuous_finsetSum _ fun α _ => (cont_grad hf (e i α)).norm.pow 2

lemma cs_kin {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hc : HasCompactSupport f) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    HasCompactSupport (kin i f) := by
  intro e kin
  exact HasCompactSupport.intro hc fun x h => by
    simp [kin,fderiv_of_notMem_tsupport (𝕜:=ℝ) h]

lemma int_nuc {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin N) : Integrable (fun x => ‖f x‖ ^ 2 / ‖x i‖) := (uint hf hc i).congr (Eventually.of_forall fun x => by ring)

end

lemma cs_of {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [Zero Y] [Zero Z] {f : X → Y} (hc : HasCompactSupport f) {g : X → Z}
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g := HasCompactSupport.intro hc fun x hx => h x (image_eq_zero_of_notMem_tsupport hx)

lemma int_Mh (h : E3 → ℝ) (c1 : Continuous h) (c2 : HasCompactSupport h) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun y : E3 => (M0 ‖y‖ * h y)^2) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have c : Continuous (fun y : E3 => (M0 ‖y‖ * h y)^2) := (cM.mul c1).pow 2
  have s : HasCompactSupport (fun y : E3 => (M0 ‖y‖ * h y)^2) := cs_of c2 fun x hx => by simp [hx]
  exact c.integrable_of_hasCompactSupport s

lemma int_Mu (u : E3 → ℂ) (c1 : Continuous u) (c2 : HasCompactSupport u) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun x : E3 => M0 ‖x‖ • u x) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have c : Continuous (fun x : E3 => M0 ‖x‖ • u x) := cM.smul c1
  have s : HasCompactSupport (fun x : E3 => M0 ‖x‖ • u x) := cs_of c2 fun x hx => by simp [hx]
  exact c.integrable_of_hasCompactSupport s

lemma star_ints {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) ∧
    Integrable (fun x : E3 => (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x^2) ∧ Integrable (fun x : E3 => M0 ‖x‖ * v x) := by
  intro bv Dq Nq qR M0
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have cont_M0 : Continuous M0 := @cont_M0
  have cfd := hv.continuous_fderiv (by norm_num)
  have cv := hv.continuous
  have hv2 : HasCompactSupport (fun x => v x ^2) := hvc.comp_left (g := fun t : ℝ => t^2) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have cS : Continuous (fun x : E3 => ∑ α, (fderiv ℝ v x (bv α))^2) :=
      continuous_finsetSum _ fun α _ => (cfd.clm_apply continuous_const).pow 2
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro hvc fun x hx => ?_
    have : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
    simp [this]
  · have I2 : Integrable (fun x : E3 => (qR ‖x‖ + 107/100) * v x^2) :=
      Continuous.integrable_of_hasCompactSupport ((cont_qn.add continuous_const).mul (cv.pow 2)) hv2.mul_left
    have I3 := (int_inv (cv.pow 2) hv2).const_mul (17/25)
    refine (I2.add I3).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.pow_apply]; ring
  · exact Continuous.integrable_of_hasCompactSupport ((cont_M0.comp continuous_norm).mul cv) hvc.mul_left

lemma comb {A1 B1 A2 B2 P Q : ℝ} (h1 : 0 ≤ A1 - B1 + 107/100 * P) (h2 : 0 ≤ A2 - B2 + 107/100 * Q) : B1 + B2 ≤ A1 + A2 + 107/100 * (P + Q) := by linarith

section

/-- the gap inequality for complex functions -/

lemma starC {u : E3 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * ‖u x‖^2 ≤
    (∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2)) + 107/100 * (‖∫ x : E3, M0 ‖x‖ • u x‖^2 / NN) := by
  intro bv Dq Nq qR M0 NN
  have star_ints : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v), Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) ∧ Integrable (fun x : E3 => (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x^2) ∧ Integrable (fun x : E3 => M0 ‖x‖ * v x) := @star_ints
  have star : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v), 0 ≤ (∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2)) + 107/100 * ((∫ x : E3, M0 ‖x‖ * v x)^2 / NN) := @star
  have int_Mu : ∀ (u : E3 → ℂ) (c1 : Continuous u) (c2 : HasCompactSupport u), Integrable (fun x : E3 => M0 ‖x‖ • u x) := @int_Mu
  set v : E3 → ℝ := fun x => (u x).re with hv
  set w : E3 → ℝ := fun x => (u x).im with hw
  have sv : ContDiff ℝ 1 v := Complex.reCLM.contDiff.comp hu
  have sw : ContDiff ℝ 1 w := Complex.imCLM.contDiff.comp hu
  have cv : HasCompactSupport v := hc.comp_left (g := Complex.re) rfl
  have cw : HasCompactSupport w := hc.comp_left (g := Complex.im) rfl
  have dv : ∀ x y, fderiv ℝ v x y = (fderiv ℝ u x y).re := by
    intro x y
    have h : HasFDerivAt v _ x := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    rw [h.fderiv]; rfl
  have dw : ∀ x y, fderiv ℝ w x y = (fderiv ℝ u x y).im := by
    intro x y
    have h : HasFDerivAt w _ x := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    rw [h.fderiv]; rfl
  have nsq : ∀ z : ℂ, ‖z‖^2 = z.re^2 + z.im^2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨a1, a2, a3⟩ := star_ints sv cv
  obtain ⟨b1, b2, b3⟩ := star_ints sw cw
  have s1 := star sv cv
  have s2 := star sw cw
  rw [integral_sub a1 a2] at s1
  rw [integral_sub b1 b2] at s2
  have e1 : ∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2) =
      (∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) + ∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ w x (bv α))^2) := by
    rw [← integral_add a1 b1]; congr 1; ext x
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun α _ => by rw [nsq, dv, dw]
  have e2 : ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * ‖u x‖^2 =
      (∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x^2) + ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * w x^2 := by
    rw [← integral_add a2 b2]; congr 1; ext x; rw [nsq]; ring
  have iu := int_Mu u hu.continuous hc
  have e3 : ‖∫ x : E3, M0 ‖x‖ • u x‖^2 = (∫ x : E3, M0 ‖x‖ * v x)^2 + (∫ x : E3, M0 ‖x‖ * w x)^2 := by
    rw [nsq]
    have r1 : (∫ x : E3, M0 ‖x‖ • u x).re = ∫ x : E3, M0 ‖x‖ * v x := by
      have := Complex.reCLM.integral_comp_comm iu
      simp only [Complex.reCLM_apply, Complex.smul_re, smul_eq_mul] at this
      exact this.symm
    have r2 : (∫ x : E3, M0 ‖x‖ • u x).im = ∫ x : E3, M0 ‖x‖ * w x := by
      have := Complex.imCLM.integral_comp_comm iu
      simp only [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul] at this
      exact this.symm
    rw [r1, r2]
  rw [e1, e2, e3, add_div]
  exact comb s1 s2

end

section

lemma insy_eq {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    ins i y x = ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i y + ins i 0 x := by
  intro ins
  funext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [ins]
  · simp [ins, Fin.succAbove_ne i l]

lemma sm_insy {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    ContDiff ℝ 1 (fun y : E3 => ins i y x) := by
  intro ins
  have insy_eq : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3), ins i y x = ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i y + ins i 0 x := @insy_eq
  rw [funext (insy_eq i x)]; exact (ContinuousLinearMap.contDiff _).add contDiff_const

lemma fd_insy {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3) (α : Fin 3) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    fderiv ℝ (fun y : E3 => f (ins i y x)) y (bv α) = fderiv ℝ f (ins i y x) (e i α) := by
  intro bv ins e
  have insy_eq : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3), ins i y x = ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i y + ins i 0 x := @insy_eq
  have h1 : HasFDerivAt (fun y : E3 => ins i y x) (ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i) y := by
    rw [funext (insy_eq i x)]; exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have h2 : HasFDerivAt (fun y : E3 => f (ins i y x)) _ y := (hf.differentiable (by norm_num) (ins i y x)).hasFDerivAt.comp y h1
  rw [h2.fderiv]; rfl

lemma cs_insy {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hc : HasCompactSupport f) (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    HasCompactSupport (fun y : E3 => f (ins i y x)) := by
  intro ins
  have cont_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), Continuous (fun y : E3 => ins i y x) := @cont_insy
  refine hc.comp_isClosedEmbedding (g := fun y : E3 => ins i y x) ?_
  exact Function.LeftInverse.isClosedEmbedding (f := fun z : (Fin (n+1) → E3) => z i) (fun y => by simp [ins]) (by fun_prop) (cont_insy i x)

lemma fub_int {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    Integrable (fun x : (Fin n → E3) => ∫ y : E3, F (ins i y x)) := by
  intro ins
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm
  have hi : Integrable (fun p : E3 × (Fin n → E3) => F (ins i p.1 p.2)) (volume.prod volume) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  exact hi.integral_prod_right

lemma bump_ex (R : ℝ) (hR : 0 ≤ R) : ∃ h : E3 → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ y, 0 ≤ h y ∧ h y ≤ 1) ∧
    (∀ y, ‖y‖ ≤ R → h y = 1) ∧ (∀ y, R + 2 < ‖y‖ → h y = 0) := by
  let h : ContDiffBump (0 : E3) := ⟨R+1, R+2, by linarith, by linarith⟩
  refine ⟨h, h.continuous, h.hasCompactSupport, fun y => ⟨h.nonneg, h.le_one⟩, fun y hy => h.one_of_mem_closedBall ?_, fun y hy => h.zero_of_le_dist ?_⟩
  · rw [mem_closedBall_zero_iff]; exact hy.trans (by show R ≤ R + 1; linarith)
  · rw [dist_zero_right]; exact hy.le

lemma ph_exists (R : ℝ) (hR : 0 ≤ R) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    ∃ (φ : E3 → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
    (∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖) ∧ (∀ y, R + 2 < ‖y‖ → φ y = 0) ∧ ∫ y, φ y^2 ≤ NN := by
  intro Dq M0 NN
  have cont_M0 : Continuous M0 := @cont_M0
  have int_Mh : ∀ (h : E3 → ℝ) (c1 : Continuous h) (c2 : HasCompactSupport h), Integrable (fun y : E3 => (M0 ‖y‖ * h y)^2) := @int_Mh
  have int_M0 : Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := @int_M0
  obtain ⟨h, c1, c2, c3, c4, c5⟩ := bump_ex R hR
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have cp : Continuous (fun y : E3 => M0 ‖y‖ * h y) := cM.mul c1
  have sp : HasCompactSupport (fun y : E3 => M0 ‖y‖ * h y) := cs_of c2 fun x hx => by simp [hx]
  refine ⟨fun y => M0 ‖y‖ * h y, cp, sp, fun y hy => by simp only [c4 y hy, mul_one], fun y hy => by simp only [c5 y hy, mul_zero], ?_⟩
  unfold NN
  have i1 := int_Mh h c1 c2
  refine integral_mono i1 int_M0 fun y => ?_
  obtain ⟨h0, h1⟩ := c3 y
  have : h y^2 ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (M0 ‖y‖))
  calc (M0 ‖y‖ * h y)^2 = M0 ‖y‖^2 * h y^2 := by ring
    _ ≤ M0 ‖y‖^2 := by linarith

/-- the gap inequality in the `i`-th electron -/

lemma kin_slice {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin (n+1)) {φ : E3 → ℝ} {R : ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = (max ((3:ℝ)+12*‖y‖+32*‖y‖^2+64*‖y‖^3) 1)⁻¹) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2;
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    ∫ x : (Fin (n+1) → E3), (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2 ≤
      (∫ x : (Fin (n+1) → E3), (‖x i‖^2+17/100)/2 * kin i f x) + 107/100 * (Sf φ f i / NN) := by
  intro Dq Nq qR M0 NN ins Sf e kin
  let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1
  let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
  have continuous_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f), Continuous (kin i f) := @continuous_kin
  have cs_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hc : HasCompactSupport f), HasCompactSupport (kin i f) := @cs_kin
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have cont_Af : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (Af φ f j) := @cont_Af
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have continuous_ins : ∀ {n : ℕ} (i : Fin (n+1)) (y : E3), Continuous (ins i y) := @continuous_ins
  have starC : ∀ {u : E3 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u), ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * ‖u x‖^2 ≤ (∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2)) + 107/100 * (‖∫ x : E3, M0 ‖x‖ • u x‖^2 / NN) := @starC
  have sm_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), ContDiff ℝ 1 (fun y : E3 => ins i y x) := @sm_insy
  have cs_insy : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hc : HasCompactSupport f) (i : Fin (n+1)) (x : (Fin n → E3)), HasCompactSupport (fun y : E3 => f (ins i y x)) := @cs_insy
  have fd_insy : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3) (α : Fin 3), fderiv ℝ (fun y : E3 => f (ins i y x)) y (bv α) = fderiv ℝ f (ins i y x) (e i α) := @fd_insy
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have fub_int : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), Integrable (fun x : (Fin n → E3) => ∫ y : E3, F (ins i y x)) := @fub_int
  have cn : Continuous (fun x : (Fin (n+1) → E3) => ‖x i‖) := (continuous_apply i).norm
  have J1 : Integrable (fun x : (Fin (n+1) → E3) => (‖x i‖^2+17/100)/2 * kin i f x) := by
    refine int_cc (((cn.pow 2).add continuous_const |>.div_const 2).mul (continuous_kin i hf)) (cs_kin i hc).mul_left
  have J2 : Integrable (fun x : (Fin (n+1) → E3) => (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2) := by
    have cq : Continuous (fun x : (Fin (n+1) → E3) => qR ‖x i‖) := cont_qn.comp (continuous_apply i)
    have a : Integrable (fun x : (Fin (n+1) → E3) => (qR ‖x i‖ + 107/100) * ‖f x‖^2) :=
      int_cc ((cq.add continuous_const).mul (hf.continuous.norm.pow 2)) (compact_sq hc).mul_left
    refine (a.add ((int_nuc hf hc i).const_mul (17/25))).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have cA := cont_Af hf.continuous hφ hφc i
  have J3 : Integrable (fun x : (Fin n → E3) => ‖∫ z, φ z • f (ins i z x)‖^2) := by
    have c1 : Continuous (fun x : (Fin n → E3) => ∫ z, φ z • f (ins i z x)) := by
      have : (fun x : (Fin n → E3) => ∫ z, φ z • f (ins i z x)) = fun x => Af φ f i (ins i 0 x) := by funext x; rw [Af_ins]
      rw [this]; exact cA.comp (continuous_ins i 0)
    refine int_cc (c1.norm.pow 2) (HasCompactSupport.intro (isCompact_closedBall (0 : (Fin n → E3)) (max R 0)) fun x hx => ?_)
    have hx : max R 0 < ‖x‖ := by simpa using hx
    have : ∀ z, f (ins i z x) = 0 := by
      intro z; apply hfR
      refine (le_max_left R 0).trans_lt (hx.trans_le ?_)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
      have := norm_le_pi_norm (ins i z x) (i.succAbove k)
      simpa [ins] using this
    simp [this]
  have key : ∀ x : (Fin n → E3), ∫ y : E3, (qR ‖y‖ + (17/25)/‖y‖ + 107/100) * ‖f (ins i y x)‖^2 ≤
      (∫ y : E3, (‖y‖^2+17/100)/2 * kin i f (ins i y x)) + 107/100 * (‖∫ z, φ z • f (ins i z x)‖^2 / NN) := by
    intro x
    have h := starC (hf.comp (sm_insy i x)) (cs_insy hc i x)
    simp only [Function.comp] at h
    have e1 : ∫ y : E3, M0 ‖y‖ • f (ins i y x) = ∫ z, φ z • f (ins i z x) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      by_cases hy : ‖y‖ ≤ R
      · rw [hφM y hy]
      · have : f (ins i y x) = 0 := by
          apply hfR
          refine (not_le.1 hy).trans_le ?_
          have := norm_le_pi_norm (ins i y x) i
          simpa [ins] using this
        rw [this, smul_zero, smul_zero]
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [kin]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    have := fd_insy hf i x y α
    exact congrArg (fun z : ℂ => ‖z‖^2) this
  have ii : ∀ y x, ins i y x i = y := fun y x => by simp [ins]
  rw [fub J2 i, fub J1 i]
  unfold Sf
  have k1 := fub_int J2 i
  have k2 := fub_int J1 i
  simp only [ii] at k1 k2 ⊢
  rw [← integral_div, ← integral_const_mul, ← integral_add k2 ((J3.div_const _).const_mul _)]
  exact integral_mono k1 (k2.add ((J3.div_const _).const_mul _)) key

end

end BeSeven

end

-- The resulting cost after summing over the two spin classes
-- Source: https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean
open BigOperators MeasureTheory

open OMA.S_atoms_bind_at_most_one_extra_electron

namespace BeSeven

section

set_option maxHeartbeats 800000 in
lemma term_energy {f : (Fin 7 → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin 7) {φ : E3 → ℝ} {R : ℝ} (hp : Continuous φ) (hp' : HasCompactSupport φ)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = (max ((3:ℝ)+12*‖y‖+32*‖y‖^2+64*‖y‖^3) 1)⁻¹) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2;
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let term (f : (Fin 7 → E3) → ℂ) (i : Fin 7) (x : (Fin 7 → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + 261/350*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    Integrable (term f i) ∧
    107/350*(∫ x, ‖f x‖^2) - 107/100*(Sf φ f i/NN) ≤ ∫ x, term f i x := by
  intro Dq M0 NN ins Sf e kin term
  let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5
  let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2
  have continuous_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f), Continuous (kin i f) := @continuous_kin
  have cs_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hc : HasCompactSupport f), HasCompactSupport (kin i f) := @cs_kin
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have qR_lower : ∀ {r : ℝ} (h : 0 ≤ r), -(1/100) ≤ qR r := @qR_lower
  have kin_slice : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin (n+1)) {φ : E3 → ℝ} {R : ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖), ∫ x : (Fin (n+1) → E3), (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2 ≤ (∫ x : (Fin (n+1) → E3), (‖x i‖^2+17/100)/2 * kin i f x) + 107/100 * (Sf φ f i / NN) := @kin_slice
  have h := cross_integral hf hc i
  have m := (mass_int hf hc).const_mul (261/350)
  have u := (uint hf hc i).const_mul (17/100*4)
  have cn : Continuous (fun x : (Fin 7 → E3) => ‖x i‖) := (continuous_apply i).norm
  have w : Integrable (fun x => (‖x i‖^2+17/100)*kin i f x) :=
    int_cc (((cn.pow 2).add continuous_const).mul (continuous_kin i hf)) (cs_kin i hc).mul_left
  have k := w.const_mul (1/2)
  have d := h.1.const_mul (1/2)
  refine ⟨((k.sub' u).fun_add m).fun_add d, ?_⟩
  have J2 : Integrable (fun x : (Fin 7 → E3) => (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2) := by
    have cq : Continuous (fun x : (Fin 7 → E3) => qR ‖x i‖) := cont_qn.comp (continuous_apply i)
    have a : Integrable (fun x : (Fin 7 → E3) => (qR ‖x i‖ + 107/100) * ‖f x‖^2) :=
      int_cc ((cq.add continuous_const).mul (hf.continuous.norm.pow 2)) (compact_sq hc).mul_left
    refine (a.add ((int_nuc hf hc i).const_mul (17/25))).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have d0 := (mass_int hf hc).const_mul (106/100)
  have dc := d0.fun_add u
  have mono : (∫ x, (106/100*‖f x‖^2+17/100*4*(1/‖x i‖*‖f x‖^2))) ≤
      ∫ x, (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2 := by
    apply integral_mono dc J2
    intro x
    have a := mul_le_mul_of_nonneg_right (qR_lower (norm_nonneg (x i))) (sq_nonneg ‖f x‖)
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [a]
  have p := mono.trans (kin_slice hf hc i hp hp' hfR hφM)
  have hs : (∫ x : (Fin 7 → E3), (‖x i‖^2+17/100)/2 * kin i f x) =
      1/2*(∫ x : (Fin 7 → E3), (‖x i‖^2+17/100)*kin i f x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hs,integral_add d0 u,integral_const_mul,integral_const_mul] at p
  unfold term e
  rw [integral_add ((k.sub' u).fun_add m) d,
    integral_add (k.sub' u) m, integral_sub k u,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,h.2]
  linarith only [p]

end

/-- Apply the orbital estimate once in each of the two spin classes. -/

lemma by_spin {u : (Fin 7 → Fin 2) → (Fin 7 → E3) → ℂ}
    (h : Admissible u) (s : Fin 7 → Fin 2) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let term (f : (Fin 7 → E3) → ℂ) (i : Fin 7) (x : (Fin 7 → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + 261/350*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    (∀ i, Integrable (term (u s) i)) ∧ 0 ≤ ∑ i, ∫ x, term (u s) i x := by
  intro e kin term
  let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3
  let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹
  let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2
  let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
  let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
  have ph_exists : ∀ (R : ℝ) (hR : 0 ≤ R), ∃ (φ : E3 → ℝ), Continuous φ ∧ HasCompactSupport φ ∧ (∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖) ∧ (∀ y, R + 2 < ‖y‖ → φ y = 0) ∧ ∫ y, φ y^2 ≤ NN := @ph_exists
  have NN_pos : 0 < NN := @NN_pos
  have pauli : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (I : Finset (Fin (n+1))) (anti : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, f (x ∘ Equiv.swap i j) = -f x) {N : ℝ} (hN : 0 < N) (hle : ∫ z, φ z^2 ≤ N), ∑ i ∈ I, Sf φ f i ≤ N * ∫ x, ‖f x‖^2 := @pauli
  have term_energy : ∀ {f : (Fin 7 → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 7) {φ : E3 → ℝ} {R : ℝ} (hp : Continuous φ) (hp' : HasCompactSupport φ) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖), Integrable (term f i) ∧ 107/350*(∫ x, ‖f x‖^2) - 107/100*(Sf φ f i/NN) ≤ ∫ x, term f i x := @term_energy
  set f := u s with hfd
  have hf : ContDiff ℝ 1 f := (h.1 s).1
  have hc : HasCompactSupport f := (h.1 s).2
  have hx : IsCompact (tsupport f) := hc
  obtain ⟨L,b⟩ := hx.isBounded.exists_norm_le
  let R := max L 0
  have hr : 0 ≤ R := le_max_right _ _
  have hz (x : (Fin 7 → E3)) (he : R < ‖x‖) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => he.not_ge ((b x hx).trans (le_max_left _ _)))
  obtain ⟨φ,cφ,sφ,φ1,φ2,φ3⟩ := ph_exists R hr
  have N0 := NN_pos
  have spin : ∀ σ : Fin 2, ∑ i ∈ Finset.univ.filter (fun i => s i = σ), Sf φ f i ≤ NN * ∫ x, ‖f x‖^2 := by
    intro σ
    refine pauli (R := R + 2) hf.continuous cφ sφ (by linarith) (fun x hx => hz x (by linarith)) φ2 _ ?_ N0 φ3
    intro i hi j hj hij x
    have hi := (Finset.mem_filter.1 hi).2
    have hj := (Finset.mem_filter.1 hj).2
    have a := h.2 (Equiv.swap i j) s x
    have : s ∘ Equiv.swap i j = s := by
      funext k
      simp only [Function.comp]
      by_cases h1 : k = i
      · subst h1; rw [Equiv.swap_apply_left, hi, hj]
      · by_cases h2 : k = j
        · subst h2; rw [Equiv.swap_apply_right, hi, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [this, Equiv.Perm.sign_swap hij] at a
    rw [hfd, a]; simp
  have pau : ∑ i, Sf φ f i ≤ 2 * (NN * ∫ x, ‖f x‖^2) := by
    have : ∑ i, Sf φ f i = ∑ σ : Fin 2, ∑ i ∈ Finset.univ.filter (fun i => s i = σ), Sf φ f i :=
      (Finset.sum_fiberwise _ _ _).symm
    rw [this, Fin.sum_univ_two]
    linarith [spin 0, spin 1]
  have a (i) := term_energy hf hc i cφ sφ hz φ1
  refine ⟨fun i => (a i).1, ?_⟩
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (a i).2)
  refine le_trans ?_ z
  rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
  have h2 : (∑ i, Sf φ f i)/NN ≤ 2 * ∫ x, ‖f x‖^2 := by
    rw [div_le_iff₀ N0]; linarith only [pau]
  push_cast
  linarith only [h2]

end BeSeven

-- Compare the forms and pass to the infimum
open BigOperators MeasureTheory

open OMA.S_atoms_bind_at_most_one_extra_electron

namespace BeSeven

section

set_option maxHeartbeats 650000 in
lemma point_energy {f : (Fin 7 → E3) → ℂ} {g : (Fin 7 → E3) → ℂ} (hf : ContDiff ℝ 1 f) {E : ℝ} (hE : E ≤ -(67/5))
    (hg : ∀ x, g x = √(∑ i, (‖x i‖^2+17/700)) • f x)
    (x : (Fin 7 → E3)) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let term (f : (Fin 7 → E3) → ℂ) (i : Fin 7) (x : (Fin 7 → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + 261/350*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    let omission (f : (Fin 7 → E3) → ℂ) (E : ℝ) (i : Fin 7) (x : (Fin 7 → E3)) : ℝ := (‖x i‖^2+0)*((1/2:ℝ)*(∑ j : Fin 6, kin (i.succAbove j) f x) + coulomb (fun _ : Fin 1 => 4) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2);
    (∑ i, (omission f E i x + term f i x)) ≤
      ((1/2:ℝ)*(∑ i, kin i g x) + coulomb (fun _ : Fin 1 => 4) (fun _ => 0) x*‖g x‖^2 - E*‖g x‖^2) := by
  intro e kin term omission
  let K (i : Fin 7) := kin i f x
  let G (i : Fin 7) := kin i g x
  let V (i : Fin 7) := coulomb (fun _ : Fin 1 => 4) (fun _ => 0) (x ∘ i.succAbove)
  let D (i : Fin 7) := ∑ a : Fin 3, x i a*fderiv ℝ (fun y => ‖f y‖^2) x (e i a)
  let S := ∑ i, (‖x i‖^2+17/700)
  have hb : (0:ℝ) < 17/700 := by norm_num
  have hS : S = (∑ i, ‖x i‖^2) + 17/100 := by
    simp only [S,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hK (i : Fin 7) :
      S*K i + D i + (‖x i‖^2/S)*‖f x‖^2 ≤ G i := by
    unfold G
    rw [funext hg]
    exact kinetic_single hb hf x rfl i
  have hV := potential_budget x hx hinj hS hE
  have q := total_balance (r:=fun i => ‖x i‖^2) (U:=fun i => 1/‖x i‖)
    (V:=V) (K:=K) (G:=G) (D:=D) (z:=4) (b:=17/100) (c:=261/350) (m:=‖f x‖^2)
    (E:=E) (S:=S) (P:=coulomb (fun _ : Fin 1 => 4) (fun _ => 0) x) hS (sq_nonneg _)
    (by push_cast; exact hV) hK
  have hm : ‖g x‖^2 = S*‖f x‖^2 := by
    rw [hg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (radial_total_pos hb x).le]
  have eq (i : Fin 7) : (∑ j : Fin 6, kin (i.succAbove j) f x) = (∑ j, K j)-K i :=
    omit_one K i
  simp only [omission,add_zero,eq,hm]
  exact q

lemma energy_fixed_spin {g : (Fin 7 → E3) → ℂ} {u : (Fin 7 → Fin 2) → (Fin 7 → E3) → ℂ}
    (h : Admissible u) (s : Fin 7 → Fin 2) (hg : ContDiff ℝ 1 g) (hd : HasCompactSupport g)
    {E : ℝ} (hE : E ≤ -(67/5))
    (he : ∀ x, g x = √(∑ i, (‖x i‖^2+17/700)) • u s x) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let omission (f : (Fin 7 → E3) → ℂ) (E : ℝ) (i : Fin 7) (x : (Fin 7 → E3)) : ℝ := (‖x i‖^2+0)*((1/2:ℝ)*(∑ j : Fin 6, kin (i.succAbove j) f x) + coulomb (fun _ : Fin 1 => 4) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2);
    (∑ i, ∫ x, omission (u s) E i x) ≤
    ∫ x, ((1/2:ℝ)*(∑ i, kin i g x) + coulomb (fun _ : Fin 1 => 4) (fun _ => 0) x*‖g x‖^2 - E*‖g x‖^2) := by
  intro e kin omission
  let term (f : (Fin 7 → E3) → ℂ) (i : Fin 7) (x : (Fin 7 → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + 261/350*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a))
  have by_spin : ∀ {u : (Fin 7 → Fin 2) → (Fin 7 → E3) → ℂ} (h : Admissible u) (s : Fin 7 → Fin 2), (∀ i, Integrable (term (u s) i)) ∧ 0 ≤ ∑ i, ∫ x, term (u s) i x := @by_spin
  have point_energy : ∀ {f : (Fin 7 → E3) → ℂ} {g : (Fin 7 → E3) → ℂ} (hf : ContDiff ℝ 1 f) {E : ℝ} (hE : E ≤ -(67/5)) (hg : ∀ x, g x = √(∑ i, (‖x i‖^2+17/700)) • f x) (x : (Fin 7 → E3)) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x), (∑ i, (omission f E i x + term f i x)) ≤ ((1/2:ℝ)*(∑ i, kin i g x) + coulomb (fun _ : Fin 1 => 4) (fun _ => 0) x*‖g x‖^2 - E*‖g x‖^2) := @point_energy
  have q (i : Fin 7) : Integrable (omission (u s) E i) :=
    omit_weight_int (n:=6) (h.1 s).1 (h.1 s).2 i 4 E (b:=0) le_rfl
  obtain ⟨r,rn⟩ := by_spin h s
  have z (i : Fin 7) : Integrable (fun x => omission (u s) E i x + term (u s) i x) :=
    (q i).fun_add (r i)
  refine le_trans (b:= ∫ x, ∑ i, (omission (u s) E i x + term (u s) i x)) ?_ ?_
  · rw [integral_finsetSum _ (fun i _ => z i)]
    simp_rw [fun i => integral_add (q i) (r i)]
    rw [Finset.sum_add_distrib]
    exact le_add_of_nonneg_right rn
  · refine integral_mono_ae (integrable_finsetSum _ fun i _ => z i) (residual hg hd 4 E).1 ?_
    filter_upwards [collision_free (N:=7)] with x hx
    exact point_energy (h.1 s).1 hE he x hx.1 hx.2

end

lemma be_trial (hE : atomEnergy 6 4 ≤ -(67/5))
    {ψ : (Fin 7 → Fin 2) → (Fin 7 → E3) → ℂ} (h : Admissible ψ) :
    atomEnergy 6 4 * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => 4) (fun _ => 0) ψ := by
  let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1)
  let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2
  let omission (f : (Fin 7 → E3) → ℂ) (E : ℝ) (i : Fin 7) (x : (Fin 7 → E3)) : ℝ := (‖x i‖^2+0)*((1/2:ℝ)*(∑ j : Fin 6, kin (i.succAbove j) f x) + coulomb (fun _ : Fin 1 => 4) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)
  have energy_fixed_spin : ∀ {g : (Fin 7 → E3) → ℂ} {u : (Fin 7 → Fin 2) → (Fin 7 → E3) → ℂ} (h : Admissible u) (s : Fin 7 → Fin 2) (hg : ContDiff ℝ 1 g) (hd : HasCompactSupport g) {E : ℝ} (hE : E ≤ -(67/5)) (he : ∀ x, g x = √(∑ i, (‖x i‖^2+17/700)) • u s x), (∑ i, ∫ x, omission (u s) E i x) ≤ ∫ x, ((1/2:ℝ)*(∑ i, kin i g x) + coulomb (fun _ : Fin 1 => 4) (fun _ => 0) x*‖g x‖^2 - E*‖g x‖^2) := @energy_fixed_spin
  obtain ⟨φ, a, he⟩ := divide_trial h (by norm_num : (0:ℝ) < 17/700)
  have pos : 0 ≤ ∑ i, ∑ s, ∫ x, omission (φ s) (atomEnergy 6 4) i x := by
    apply Finset.sum_nonneg
    intro i _
    have w := omit_weight_positive (n:=6) a 4 i (b:=0) le_rfl
    push_cast at w
    exact w
  rw [Finset.sum_comm] at pos
  have r (s) := energy_fixed_spin a s (h.1 s).1 (h.1 s).2 hE (he s)
  have el := pos.trans (Finset.sum_le_sum fun s _ => r s)
  have ev := Finset.sum_congr (s₁:=Finset.univ) rfl fun s _ =>
    (residual (h.1 s).1 (h.1 s).2 4 (atomEnergy 6 4)).2
  unfold kin e at el
  rw [ev, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at el
  exact sub_nonneg.mp el

lemma seventh_of_six (hE : atomEnergy 6 4 ≤ -(67/5)) : atomEnergy 6 4 ≤ atomEnergy 7 4 := by
  obtain ⟨ψ,h,hp⟩ := has_trial 7
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,ψ,h,hp,rfl⟩
  refine trial_bound (Z:=4) (N:=7) (fun _ h' _ => ?_)
  push_cast
  exact be_trial hE h'

end BeSeven

lemma lithium_sixth : atomEnergy 5 3 ≤ atomEnergy 6 3 :=
  no_binding (n:=5) (Z:=3) (by decide) (by decide) (by decide)

lemma beryllium_eighth : atomEnergy 7 4 ≤ atomEnergy 8 4 :=
  no_binding (n:=7) (Z:=4) (by decide) (by decide) (by decide)

/-- The threshold follows from the singlet bound and four electron additions. -/
lemma beryllium_six_upper : atomEnergy 6 4 ≤ -(67/5) := by
  apply (nonincreasing 5 4).trans
  apply (nonincreasing 4 4).trans
  apply (nonincreasing 3 4).trans
  apply (nonincreasing 2 4).trans
  exact (GroundPair.second_upper (Z:=4) (by decide)).trans (by norm_num)

lemma beryllium_seventh : atomEnergy 6 4 ≤ atomEnergy 7 4 :=
  BeSeven.seventh_of_six beryllium_six_upper

theorem main : H1 → H2 → OMA.R_atoms_bind_at_most_one_extra_electron_R1.H3 := by
  intro h1 h2
  exact ⟨⟨h1, lithium_sixth⟩, h2, beryllium_seventh, beryllium_eighth⟩

end OMA.R_atoms_bind_at_most_one_extra_electron_R1_H3_R1

