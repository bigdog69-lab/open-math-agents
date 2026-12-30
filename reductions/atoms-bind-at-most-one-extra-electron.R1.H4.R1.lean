import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R1
import Mathlib

/-!
A variational no-binding estimate in the original trial class.
Reduction and proofs by @bigdog69-lab with OpenAI Codex (GPT-6).

For positive integral charge Z, an electron added to n electrons cannot
lower the infimum once 5 n ≥ 7 Z + 5. The proof also covers Z=1, n=2.
The electron being added has index n+1. No ground state or spectral
theorem is assumed. The threshold is a sufficient condition.

We follow the multiplier idea of Benguria and Lieb and the squared
radius approach of P. T. Nam (see arXiv:2206.15393). The literature
contains stronger asymptotic bounds. Here we derive a quadratic form
estimate in Lean. Reused analytic estimates and trial state constructions
from our electron transfer work are included, see the source commit
c7cd564de8f8877f9c0bf547f0b450243c1d9740.

Write b=3/(4 Z²), w_i=|x_i|²+b, S=Σ w_i. Divide the trial state by √S
before applying the n-electron inequality on each slice, with weight w_i.
The term from differentiating √S leaves a useful, nonnegative remainder.
Complete a weighted square with the sum of a smoothed Coulomb field
and a rational dilation field. The resulting one-variable estimate
costs 59/100 per particle after integration by parts. We verify the
sextic by a four-square identity. The remaining repulsion estimate
is pointwise. For related shifted weights see Shelley, Yang and
Tartakovsky, and the helium step in PR 363348.

The pair estimate uses four positive kernels. The radial factors are
powers of the Cauchy kernel, the angular factors come from a dipole,
a radially weighted dipole and trace-free tensors of orders two and three.
The cubic estimate is reduced to a polynomial on the unit square.
Each interval certificate expands a positive multiple in nonnegative
Bernstein terms. The identities are checked by ring.

In the parent window, separate the second excess electron from all
higher excess charges left below the proved threshold.
-/

namespace OMA.R_atoms_bind_at_most_one_extra_electron_R1_H4_R1

open BigOperators MeasureTheory
open OMA.S_atoms_bind_at_most_one_extra_electron

/-- Binding of the second excess electron, from boron on. -/
def H1 : Prop :=
  ∀ Z : ℕ, 5 ≤ Z → atomEnergy (Z+1) Z ≤ atomEnergy (Z+2) Z

/-- Higher excess charges below the radial cutoff. -/
def H2 : Prop :=
  ∀ Z n : ℕ, 5 ≤ Z → Z+2 ≤ n → 5*n < 7*Z+5 →
    atomEnergy n Z ≤ atomEnergy (n+1) Z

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

-- Positive kernels on radial and angular data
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

lemma harmonic_nonneg {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j,
        (13/24*(⟪x i,x j⟫/(‖x i‖+‖x j‖)) + 37/6*(‖x i‖*‖x j‖*⟪x i,x j⟫/(‖x i‖+‖x j‖)^3) +
         77/16*((⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3)/(‖x i‖+‖x j‖)^3) +
         32/3*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5)) := by
  have a := cauchy_gram _ hx Finset.univ x
  have b := augmented_dipole x hx
  have c := quadrupole x hx
  have d := octupole x hx
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) a)
    (mul_nonneg (by norm_num) b)) (mul_nonneg (by norm_num) c)) (mul_nonneg (by norm_num) d)

lemma harmonic_diag (x : E3) (hx : 0 < ‖x‖) :
    13/24*(⟪x,x⟫/(‖x‖+‖x‖)) + 37/6*(‖x‖*‖x‖*⟪x,x⟫/(‖x‖+‖x‖)^3) +
         77/16*((⟪x,x⟫^2-‖x‖^2*‖x‖^2/3)/(‖x‖+‖x‖)^3) +
         32/3*((⟪x,x⟫^3-3/5*⟪x,x⟫*‖x‖^2*‖x‖^2)/(‖x‖+‖x‖)^5) = 2*(1513/1920)*‖x‖ := by
  rw [real_inner_self_eq_norm_sq]
  field_simp
  ring

end

-- A rational Bernstein certificate for two variables. See angle_panel
section
set_option maxHeartbeats 500000 in
lemma panel0_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 17248*t^7 + 4032*t^6 - 53130*t^5 + 13440*t^4 + 30842*t^3 + 2432*t^2 - 20863*t + 6720 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 860160*(1/2-t)^7 +
        4685888*t*(1/2-t)^6 +
        10129792*t^2*(1/2-t)^5 +
        10959712*t^3*(1/2-t)^4 +
        6260608*t^4*(1/2-t)^3 +
        1883992*t^5*(1/2-t)^2 +
        278320*t^6*(1/2-t) +
        16536*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel0_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 5/8) :
    0 ≤ 17248*t^7 + 4032*t^6 - 53130*t^5 + 13440*t^4 + 30842*t^3 + 2432*t^2 - 20863*t + 6720 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (5/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 270925824*(5/8-t)^7 +
        1230602240*(t-1/2)*(5/8-t)^6 +
        2268971008*(t-1/2)^2*(5/8-t)^5 +
        2256433152*(t-1/2)^3*(5/8-t)^4 +
        1450915328*(t-1/2)^4*(5/8-t)^3 +
        737435008*(t-1/2)^5*(5/8-t)^2 +
        290649472*(t-1/2)^6*(5/8-t) +
        57008480*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel0_2 {t : ℝ} (hlo : 5/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 17248*t^7 + 4032*t^6 - 53130*t^5 + 13440*t^4 + 30842*t^3 + 2432*t^2 - 20863*t + 6720 := by
  have ha : 0 ≤ t-5/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 2187 by norm_num)
  calc
    0 ≤ 57008480*(1-t)^7 +
        724289024*(t-5/8)*(1-t)^6 +
        4865002368*(t-5/8)^2*(1-t)^5 +
        11994962944*(t-5/8)^3*(1-t)^4 +
        12584083456*(t-5/8)^4*(1-t)^3 +
        6374621184*(t-5/8)^5*(1-t)^2 +
        3062104064*(t-5/8)^6*(1-t) +
        1512046592*(t-5/8)^7 := by positivity
    _ = _ := by ring

lemma panel0 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 17248*t^7 + 4032*t^6 - 53130*t^5 + 13440*t^4 + 30842*t^3 + 2432*t^2 - 20863*t + 6720 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel0_0 ht h0
  rcases le_total t (5/8) with h1|h1
  · exact panel0_1 h0 h1
  exact panel0_2 h1 ht'

set_option maxHeartbeats 500000 in
lemma panel1_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 72800*t^7 + 20160*t^6 - 246617*t^5 + 67200*t^4 + 143878*t^3 + 15520*t^2 - 104315*t + 33600 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 4300800*(1/2-t)^7 +
        23429440*t*(1/2-t)^6 +
        50756480*t^2*(1/2-t)^5 +
        55170848*t^3*(1/2-t)^4 +
        31716992*t^4*(1/2-t)^3 +
        9579420*t^5*(1/2-t)^2 +
        1420216*t^6*(1/2-t) +
        87580*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel1_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 72800*t^7 + 20160*t^6 - 246617*t^5 + 67200*t^4 + 143878*t^3 + 15520*t^2 - 104315*t + 33600 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 11210240*(3/4-t)^7 +
        26813696*(t-1/2)*(3/4-t)^6 +
        18180864*(t-1/2)^2*(3/4-t)^5 +
        48131968*(t-1/2)^3*(3/4-t)^4 +
        144699232*(t-1/2)^4*(3/4-t)^3 +
        163461136*(t-1/2)^5*(3/4-t)^2 +
        77958464*(t-1/2)^6*(3/4-t) +
        13714800*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel1_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 72800*t^7 + 20160*t^6 - 246617*t^5 + 67200*t^4 + 143878*t^3 + 15520*t^2 - 104315*t + 33600 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 13714800*(1-t)^7 +
        114048736*(t-3/4)*(1-t)^6 +
        380002768*(t-3/4)^2*(1-t)^5 +
        652548288*(t-3/4)^3*(1-t)^4 +
        635917312*(t-3/4)^4*(1-t)^3 +
        381034496*(t-3/4)^5*(1-t)^2 +
        154394624*(t-3/4)^6*(1-t) +
        36470784*(t-3/4)^7 := by positivity
    _ = _ := by ring

lemma panel1 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 72800*t^7 + 20160*t^6 - 246617*t^5 + 67200*t^4 + 143878*t^3 + 15520*t^2 - 104315*t + 33600 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel1_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact panel1_1 h0 h1
  exact panel1_2 h1 ht'

set_option maxHeartbeats 500000 in
lemma panel2_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 1219456*t^7 + 403200*t^6 - 4568417*t^5 + 1344000*t^4 + 2670920*t^3 + 377600*t^2 - 2086300*t + 672000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 86016000*(1/2-t)^7 +
        468588800*t*(1/2-t)^6 +
        1017280000*t^2*(1/2-t)^5 +
        1110862720*t^3*(1/2-t)^4 +
        642618880*t^4*(1/2-t)^3 +
        194710652*t^5*(1/2-t)^2 +
        28842744*t^6*(1/2-t) +
        1814908*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel2_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 1219456*t^7 + 403200*t^6 - 4568417*t^5 + 1344000*t^4 + 2670920*t^3 + 377600*t^2 - 2086300*t + 672000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 232308224*(3/4-t)^7 +
        593300736*(t-1/2)*(3/4-t)^6 +
        593883904*(t-1/2)^2*(3/4-t)^5 +
        1589736320*(t-1/2)^3*(3/4-t)^4 +
        3948618080*(t-1/2)^4*(3/4-t)^3 +
        4273930256*(t-1/2)^5*(3/4-t)^2 +
        2043864064*(t-1/2)^6*(3/4-t) +
        362926416*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel2_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 1219456*t^7 + 403200*t^6 - 4568417*t^5 + 1344000*t^4 + 2670920*t^3 + 377600*t^2 - 2086300*t + 672000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 362926416*(1-t)^7 +
        3037105760*(t-3/4)*(1-t)^6 +
        10233380432*(t-3/4)^2*(1-t)^5 +
        17778237120*(t-3/4)^3*(1-t)^4 +
        17178544640*(t-3/4)^4*(1-t)^3 +
        9451296768*(t-3/4)^5*(1-t)^2 +
        3022376960*(t-3/4)^6*(1-t) +
        531808256*(t-3/4)^7 := by positivity
    _ = _ := by ring

lemma panel2 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 1219456*t^7 + 403200*t^6 - 4568417*t^5 + 1344000*t^4 + 2670920*t^3 + 377600*t^2 - 2086300*t + 672000 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel2_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact panel2_1 h0 h1
  exact panel2_2 h1 ht'

set_option maxHeartbeats 500000 in
lemma panel3_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 5063744*t^7 + 2016000*t^6 - 21106155*t^5 + 6720000*t^4 + 12321400*t^3 + 2224000*t^2 - 10431500*t + 3360000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 430080000*(1/2-t)^7 +
        2342944000*t*(1/2-t)^6 +
        5097152000*t^2*(1/2-t)^5 +
        5591542400*t^3*(1/2-t)^4 +
        3254489600*t^4*(1/2-t)^3 +
        988829780*t^5*(1/2-t)^2 +
        145736360*t^6*(1/2-t) +
        9205524*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel3_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 5063744*t^7 + 2016000*t^6 - 21106155*t^5 + 6720000*t^4 + 12321400*t^3 + 2224000*t^2 - 10431500*t + 3360000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1178307072*(3/4-t)^7 +
        3045097216*(t-1/2)*(3/4-t)^6 +
        3373418752*(t-1/2)^2*(3/4-t)^5 +
        9644298880*(t-1/2)^3*(3/4-t)^4 +
        23458988320*(t-1/2)^4*(3/4-t)^3 +
        25497773488*(t-1/2)^5*(3/4-t)^2 +
        12430073984*(t-1/2)^6*(3/4-t) +
        2258682288*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel3_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 5063744*t^7 + 2016000*t^6 - 21106155*t^5 + 6720000*t^4 + 12321400*t^3 + 2224000*t^2 - 10431500*t + 3360000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 2258682288*(1-t)^7 +
        19191478048*(t-3/4)*(1-t)^6 +
        66066197872*(t-3/4)^2*(1-t)^5 +
        118145348160*(t-3/4)^3*(1-t)^4 +
        117933575680*(t-3/4)^4*(1-t)^3 +
        65915275264*(t-3/4)^5*(1-t)^2 +
        19732721664*(t-3/4)^6*(1-t) +
        2744139776*(t-3/4)^7 := by positivity
    _ = _ := by ring

lemma panel3 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 5063744*t^7 + 2016000*t^6 - 21106155*t^5 + 6720000*t^4 + 12321400*t^3 + 2224000*t^2 - 10431500*t + 3360000 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel3_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact panel3_1 h0 h1
  exact panel3_2 h1 ht'

set_option maxHeartbeats 500000 in
lemma panel4_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 1591296*t^7 + 1209600*t^6 - 10233391*t^5 + 4032000*t^4 + 5946360*t^3 + 1804800*t^2 - 6258900*t + 2016000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 258048000*(1/2-t)^7 +
        1405766400*t*(1/2-t)^6 +
        3073344000*t^2*(1/2-t)^5 +
        3407045760*t^3*(1/2-t)^4 +
        2010647040*t^4*(1/2-t)^3 +
        614684996*t^5*(1/2-t)^2 +
        89573512*t^6*(1/2-t) +
        5706692*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel4_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 1591296*t^7 + 1209600*t^6 - 10233391*t^5 + 4032000*t^4 + 5946360*t^3 + 1804800*t^2 - 6258900*t + 2016000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 730456576*(3/4-t)^7 +
        1937089280*(t-1/2)*(3/4-t)^6 +
        2589650176*(t-1/2)^2*(3/4-t)^5 +
        8160443520*(t-1/2)^3*(3/4-t)^4 +
        19277650080*(t-1/2)^4*(3/4-t)^3 +
        21078035184*(t-1/2)^5*(3/4-t)^2 +
        10553099520*(t-1/2)^6*(3/4-t) +
        1976879664*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel4_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 1591296*t^7 + 1209600*t^6 - 10233391*t^5 + 4032000*t^4 + 5946360*t^3 + 1804800*t^2 - 6258900*t + 2016000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1976879664*(1-t)^7 +
        17123215776*(t-3/4)*(1-t)^6 +
        60498732720*(t-3/4)^2*(1-t)^5 +
        111843036480*(t-3/4)^3*(1-t)^4 +
        115617338880*(t-3/4)^4*(1-t)^3 +
        65671473152*(t-3/4)^5*(1-t)^2 +
        18308804608*(t-3/4)^6*(1-t) +
        1765621760*(t-3/4)^7 := by positivity
    _ = _ := by ring

lemma panel4 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 1591296*t^7 + 1209600*t^6 - 10233391*t^5 + 4032000*t^4 + 5946360*t^3 + 1804800*t^2 - 6258900*t + 2016000 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel4_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact panel4_1 h0 h1
  exact panel4_2 h1 ht'

set_option maxHeartbeats 500000 in
lemma panel5_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 31584*t^7 + 60480*t^6 - 403823*t^5 + 201600*t^4 + 224994*t^3 + 113760*t^2 - 312945*t + 100800 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 12902400*(1/2-t)^7 +
        70288320*t*(1/2-t)^6 +
        154419840*t^2*(1/2-t)^5 +
        172958304*t^3*(1/2-t)^4 +
        103430016*t^4*(1/2-t)^3 +
        31748932*t^5*(1/2-t)^2 +
        4475912*t^6*(1/2-t) +
        264196*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel5_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 31584*t^7 + 60480*t^6 - 403823*t^5 + 201600*t^4 + 224994*t^3 + 113760*t^2 - 312945*t + 100800 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 33817088*(3/4-t)^7 +
        68621056*(t-1/2)*(3/4-t)^6 +
        35697920*(t-1/2)^2*(3/4-t)^5 +
        291537024*(t-1/2)^3*(3/4-t)^4 +
        969641376*(t-1/2)^4*(3/4-t)^3 +
        1196619120*(t-1/2)^5*(3/4-t)^2 +
        647663424*(t-1/2)^6*(3/4-t) +
        130074192*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel5_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 31584*t^7 + 60480*t^6 - 403823*t^5 + 201600*t^4 + 224994*t^3 + 113760*t^2 - 312945*t + 100800 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 130074192*(1-t)^7 +
        1173375264*(t-3/4)*(1-t)^6 +
        4350890160*(t-3/4)^2*(1-t)^5 +
        8557518144*(t-3/4)^3*(1-t)^4 +
        9614570496*(t-3/4)^4*(1-t)^3 +
        6142296064*(t-3/4)^5*(1-t)^2 +
        2047139840*(t-3/4)^6*(1-t) +
        269516800*(t-3/4)^7 := by positivity
    _ = _ := by ring

lemma panel5 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 31584*t^7 + 60480*t^6 - 403823*t^5 + 201600*t^4 + 224994*t^3 + 113760*t^2 - 312945*t + 100800 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel5_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact panel5_1 h0 h1
  exact panel5_2 h1 ht'

set_option maxHeartbeats 500000 in
lemma panel6_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 9/16) :
    0 ≤ 224*t^7 + 4032*t^6 - 20643*t^5 + 13440*t^4 + 10178*t^3 + 9152*t^2 - 20863*t + 6720 := by
  have hb : 0 ≤ (9/16:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1594323 by norm_num)
  calc
    0 ≤ 601295421440*(9/16-t)^7 +
        3158998777856*t*(9/16-t)^6 +
        6585896140800*t^2*(9/16-t)^5 +
        6751925960704*t^3*(9/16-t)^4 +
        3403773116416*t^4*(9/16-t)^3 +
        696930236160*t^5*(9/16-t)^2 +
        17117086208*t^6*(9/16-t) +
        583918496*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel6_1 {t : ℝ} (hlo : 9/16 ≤ t) (hhi : t ≤ 5/8) :
    0 ≤ 224*t^7 + 4032*t^6 - 20643*t^5 + 13440*t^4 + 10178*t^3 + 9152*t^2 - 20863*t + 6720 := by
  have ha : 0 ≤ t-9/16 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (5/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1751755488*(5/8-t)^7 +
        7919069504*(t-9/16)*(5/8-t)^6 +
        33190144640*(t-9/16)^2*(5/8-t)^5 +
        107836447488*(t-9/16)^3*(5/8-t)^4 +
        196415631872*(t-9/16)^4*(5/8-t)^3 +
        192129059840*(t-9/16)^5*(5/8-t)^2 +
        95658498048*(t-9/16)^6*(5/8-t) +
        19131453440*(t-9/16)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel6_2 {t : ℝ} (hlo : 5/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 224*t^7 + 4032*t^6 - 20643*t^5 + 13440*t^4 + 10178*t^3 + 9152*t^2 - 20863*t + 6720 := by
  have ha : 0 ≤ t-5/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 2187 by norm_num)
  calc
    0 ≤ 149464480*(1-t)^7 +
        2839767424*(t-5/8)*(1-t)^6 +
        19507579968*(t-5/8)^2*(1-t)^5 +
        58405945856*(t-5/8)^3*(1-t)^4 +
        89053282304*(t-5/8)^4*(1-t)^3 +
        72284897280*(t-5/8)^5*(1-t)^2 +
        29517414400*(t-5/8)^6*(1-t) +
        4697620480*(t-5/8)^7 := by positivity
    _ = _ := by ring

lemma panel6 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 224*t^7 + 4032*t^6 - 20643*t^5 + 13440*t^4 + 10178*t^3 + 9152*t^2 - 20863*t + 6720 := by
  rcases le_total t (9/16) with h0|h0
  · exact panel6_0 ht h0
  rcases le_total t (5/8) with h1|h1
  · exact panel6_1 h0 h1
  exact panel6_2 h1 ht'

set_option maxHeartbeats 500000 in
lemma panel7_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 2688*t^6 - 16128*t^5 + 40320*t^4 - 53760*t^3 + 40320*t^2 - 13328*t + 1697 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 108608*(1/2-t)^6 +
        225152*t*(1/2-t)^5 +
        141760*t^2*(1/2-t)^4 +
        57600*t^3*(1/2-t)^3 +
        105920*t^4*(1/2-t)^2 +
        99712*t^5*(1/2-t) +
        28864*t^6 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma panel7_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 2688*t^6 - 16128*t^5 + 40320*t^4 - 53760*t^3 + 40320*t^2 - 13328*t + 1697 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 28864*(1-t)^6 +
        246656*(t-1/2)*(1-t)^5 +
        840640*(t-1/2)^2*(1-t)^4 +
        1419520*(t-1/2)^3*(1-t)^3 +
        1288640*(t-1/2)^4*(1-t)^2 +
        605056*(t-1/2)^5*(1-t) +
        115776*(t-1/2)^6 := by positivity
    _ = _ := by ring

lemma panel7 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 2688*t^6 - 16128*t^5 + 40320*t^4 - 53760*t^3 + 40320*t^2 - 13328*t + 1697 := by
  rcases le_total t (1/2) with h0|h0
  · exact panel7_0 ht h0
  exact panel7_1 h0 ht'

set_option maxHeartbeats 1500000 in
lemma radial_panel_0 {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 3/10) :
    0 ≤ -t^7*u^3/15 + 4*t^7*u^2/5 - 2*t^7*u + 77*t^7/60 + 3*t^6/10 - 797*t^5*u^2/1920 + 2719*t^5*u/960 - 253*t^5/64 + t^4 - 123*t^3*u/80 + 2203*t^3/960 + t^2*u/2 + 19*t^2/105 - 20863*t/13440 + 1/2 := by
  have h0 := panel0 ht ht'
  have h1 := panel1 ht ht'
  have h2 := panel2 ht ht'
  have h3 := panel3 ht ht'
  have hhi : 0 ≤ (3/10-u) := sub_nonneg.mpr hu'
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 27/1000 by norm_num)
  calc
    0 ≤ (1/13440)*(17248*t^7 + 4032*t^6 - 53130*t^5 + 13440*t^4 + 30842*t^3 + 2432*t^2 - 20863*t + 6720)*(3/10-u)^3 +
        (1/22400)*(72800*t^7 + 20160*t^6 - 246617*t^5 + 67200*t^4 + 143878*t^3 + 15520*t^2 - 104315*t + 33600)*u*(3/10-u)^2 +
        (1/448000)*(1219456*t^7 + 403200*t^6 - 4568417*t^5 + 1344000*t^4 + 2670920*t^3 + 377600*t^2 - 2086300*t + 672000)*u^2*(3/10-u) +
        (1/6720000)*(5063744*t^7 + 2016000*t^6 - 21106155*t^5 + 6720000*t^4 + 12321400*t^3 + 2224000*t^2 - 10431500*t + 3360000)*u^3 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
lemma radial_panel_1 {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 3/10 ≤ u) (hu' : u ≤ 1) :
    0 ≤ -t^7*u^3/15 + 4*t^7*u^2/5 - 2*t^7*u + 77*t^7/60 + 3*t^6/10 - 797*t^5*u^2/1920 + 2719*t^5*u/960 - 253*t^5/64 + t^4 - 123*t^3*u/80 + 2203*t^3/960 + t^2*u/2 + 19*t^2/105 - 20863*t/13440 + 1/2 := by
  have h3 := panel3 ht ht'
  have h4 := panel4 ht ht'
  have h5 := panel5 ht ht'
  have h6 := panel6 ht ht'
  have hlo : 0 ≤ (u-3/10) := sub_nonneg.mpr hu
  have hhi : 0 ≤ (1-u) := sub_nonneg.mpr hu'
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 343/1000 by norm_num)
  calc
    0 ≤ (1/6720000)*(5063744*t^7 + 2016000*t^6 - 21106155*t^5 + 6720000*t^4 + 12321400*t^3 + 2224000*t^2 - 10431500*t + 3360000)*(1-u)^3 +
        (1/1344000)*(1591296*t^7 + 1209600*t^6 - 10233391*t^5 + 4032000*t^4 + 5946360*t^3 + 1804800*t^2 - 6258900*t + 2016000)*(u-3/10)*(1-u)^2 +
        (1/67200)*(31584*t^7 + 60480*t^6 - 403823*t^5 + 201600*t^4 + 224994*t^3 + 113760*t^2 - 312945*t + 100800)*(u-3/10)^2*(1-u) +
        (1/13440)*(224*t^7 + 4032*t^6 - 20643*t^5 + 13440*t^4 + 10178*t^3 + 9152*t^2 - 20863*t + 6720)*(u-3/10)^3 := by positivity
    _ = _ := by ring

end

-- Assemble the panels and account for the finite particle shift
section
/- Dimensionless pair inequality. Here t=d/(r+s), u=(r-s)²/d²,
p=rs/(r+s)² and z is the normalized inner product. -/
set_option maxHeartbeats 600000 in
lemma angle_panel {t u p z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : p = (1-u*t^2)/4) (hz : z = (1-2*p-t^2)/2) :
    t * (5/7 + 7/30*(5/7)^2*t + 1/20*(1-t)^6 +
      (13/24*z + 37/6*(p*z) + 77/16*(z^2-p^2/3) + 32/3*(z^3-3/5*z*p^2))) ≤
      1-2*p := by
  have h : 0 ≤ -t^7*u^3/15 + 4*t^7*u^2/5 - 2*t^7*u + 77*t^7/60 + 3*t^6/10 - 797*t^5*u^2/1920 + 2719*t^5*u/960 - 253*t^5/64 + t^4 - 123*t^3*u/80 + 2203*t^3/960 + t^2*u/2 + 19*t^2/105 - 20863*t/13440 + 1/2 := by
    rcases le_total u (3/10) with h|h
    · exact radial_panel_0 ht ht' hu h
    · exact radial_panel_1 ht ht' h hu'
  subst z p
  linarith only [h]

lemma offset_panel {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1513/1920-5/7-7/4*(7/30*(5/7)^2)*t ≤ 4/20*(1-t)^6 := by
  linarith only [panel7 ht ht']

lemma offset_radius {t n Z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hn : 4 ≤ n) (hz : 0 ≤ Z) (hw : 7*Z+5 ≤ 5*n) :
    (Z+1513/1920)/n + 7/30*(Z/n)^2*t ≤
    5/7 + 7/30*(5/7)^2*t + 1/20*(1-t)^6 := by
  have fn : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have a : Z ≤ (5/7)*(n-1) := by linarith only [hw]
  have b : Z^2 ≤ (5/7)^2*(n^2-7/4*n) := by
    have h := pow_le_pow_left₀ hz a 2
    linarith only [h,hn]
  have h := offset_panel ht ht'
  have c : 1513/1920-5/7-7/4*(7/30*(5/7)^2)*t ≤ n/20*(1-t)^6 := by
    linarith only [h, mul_le_mul_of_nonneg_right hn (show 0 ≤ (1-t)^6 by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right c fn.le,
    mul_le_mul_of_nonneg_right a fn.le,mul_le_mul_of_nonneg_right b ht]

lemma usable_offset {t : ℝ} {n Z : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : 1 ≤ Z)
    (hw : 7*Z+5 ≤ 5*n) :
    ((Z:ℝ)+1513/1920)/n + 7/30*((Z:ℝ)/n)^2*t ≤
    5/7 + 7/30*(5/7)^2*t + 1/20*(1-t)^6 := by
  by_cases hn : 4 ≤ n
  · exact offset_radius ht ht' (by exact_mod_cast hn) (by positivity) (by exact_mod_cast hw)
  have a : Z = 1 := by omega
  have b : n = 3 := by omega
  rw [a,b]
  norm_num
  linarith only [ht,show 0 ≤ (1-t)^6 by positivity]

end

-- Return to dimensional variables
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
    L*(13/24*z + 37/6*(p*z) + 77/16*(z^2-p^2/3) + 32/3*(z^3-3/5*z*p^2)) =
      13/24*(X/L) + 37/6*(r*s*X/L^3) +
         77/16*((X^2-r^2*s^2/3)/L^3) +
         32/3*((X^3-3/5*X*r^2*s^2)/L^5) := by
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

lemma harmonics_est {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n) (hw : 7*Z+5 ≤ 5*n)
    (x y : E3) (hd : 0 < dist x y) :
    ((Z:ℝ)+1513/1920)/n*(‖x‖+‖y‖) + 59/(50*n) + (
      13/24*(⟪x,y⟫/(‖x‖+‖y‖)) + 37/6*(‖x‖*‖y‖*⟪x,y⟫/(‖x‖+‖y‖)^3) +
         77/16*((⟪x,y⟫^2-‖x‖^2*‖y‖^2/3)/(‖x‖+‖y‖)^3) +
         32/3*((⟪x,y⟫^3-3/5*⟪x,y⟫*‖x‖^2*‖y‖^2)/(‖x‖+‖y‖)^5)) ≤
      (‖x‖^2 + ‖y‖^2 + 2*(3/(4*(Z:ℝ)^2))) / dist x y := by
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
  have g := usable_offset hlo hhi hz hw
  have w := f.trans' (mul_le_mul_of_nonneg_left (add_le_add_left g _) hlo)
  have o := pair_energy_scale hl rfl c (pair_scale hl rfl rfl) w
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h := pair_distance_square (d:=dist x y) hZ hn'
  apply (le_div_iff₀ hd).mpr
  linarith only [o,h]

end

-- The isolated hydrogen endpoint uses a dipole alone
section
open scoped RealInnerProductSpace

lemma pair_aux_quad {b c h m k d : ℝ} (hb : 0 < b)
    (hp : c^2 ≤ 4*b*(8*h*m - k^2)) :
    0 ≤ 2*b - c*d + (4*h*m-k^2/2)*d^2 := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 8*b by positivity)
  linarith only [sq_nonneg (4*b-c*d), mul_le_mul_of_nonneg_right hp (sq_nonneg d)]

lemma pair_aux_poly {L d U X b k c h m : ℝ}
    (hl : 0 < L) (hd : 0 < d) (hdl : d ≤ L) (hU : L^2/2 ≤ U)
    (hx : 2*X = U-d^2) (hb : 0 < b) (hh : 0 ≤ h) (hh2 : h ≤ 1/2)
    (hp : c^2 ≤ 4*b*(8*h*m-(k+h+2*h*m^2)^2)) :
    k*L + c + 4*h*X/L ≤ (U+2*b)/d := by
  let q := k+h+2*h*m^2
  have hA : 0 ≤ (L-2*h*d)*(U-L^2/2) := by
    apply mul_nonneg _ (sub_nonneg.mpr hU)
    linarith only [hdl, mul_le_mul_of_nonneg_right hh2 hd.le]
  have hB : 0 ≤ L/2 * (L-q*d)^2 := by positivity
  have hC : 0 ≤ 2*h*d*(d-m*L)^2 := by positivity
  have hD : 0 ≤ L * (2*b-c*d+(4*h*m-q^2/2)*d^2) :=
    mul_nonneg hl.le (pair_aux_quad hb hp)
  apply (le_div_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hl.ne']
  dsimp only [q] at hB hD
  linarith only [hA,hB,hC,hD,congrArg (fun z => 2*h*d*z) hx]

lemma pair_est {b k c h m : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hh2 : h ≤ 1/2)
    (hp : c^2 ≤ 4*b*(8*h*m-(k+h+2*h*m^2)^2))
    (x y : E3) (hd : 0 < dist x y) :
    k*(‖x‖+‖y‖) + c + 4*h*⟪x,y⟫/(‖x‖+‖y‖) ≤
      (‖x‖^2 + ‖y‖^2 + 2*b) / dist x y := by
  have ht : dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm x y
  apply pair_aux_poly (lt_of_lt_of_le hd ht) hd ht _ _ hb hh hh2 hp
  · nlinarith only [sq_nonneg (‖x‖-‖y‖)]
  · rw [dist_eq_norm, norm_sub_sq_real]
    ring

end

section
open scoped RealInnerProductSpace

lemma hydrogen_near (x y : E3) (hd : 0 < dist x y)
    (h : ‖x‖+‖y‖ ≤ 1) :
    (1+2/9)/2*(‖x‖+‖y‖) + 3/4 + 4*(2/9)*⟪x,y⟫/(‖x‖+‖y‖) ≤
      (‖x‖^2 + ‖y‖^2 + 2*(3/4)) / dist x y := by
  have ht := dist_le_norm_add_norm x y
  have hl := hd.trans_le ht
  have xy : 4*(2/9)*⟪x,y⟫/(‖x‖+‖y‖) ≤ (2/9)*(‖x‖+‖y‖) := by
    apply (div_le_iff₀ hl).mpr
    have := real_inner_le_norm x y
    nlinarith only [this, sq_nonneg (‖x‖-‖y‖)]
  have hh : (‖x‖+‖y‖)/2 + 3/2 ≤ (‖x‖^2 + ‖y‖^2 + 2*(3/4)) / dist x y := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [sq_nonneg (‖x‖-‖y‖), ht.trans h,
      mul_le_mul_of_nonneg_left ht hl.le]
  linarith only [xy, hh, h]

lemma hydrogen_pair (x y : E3) (hd : 0 < dist x y) (R : ℝ)
    (hR : ‖x‖^2 + ‖y‖^2 ≤ R) :
    (1+2/9)/2*(‖x‖+‖y‖) + (3/4 - R/(R+3*(3/4))/6) +
       4*(2/9)*⟪x,y⟫/(‖x‖+‖y‖) ≤
      (‖x‖^2 + ‖y‖^2 + 2*(3/4)) / dist x y := by
  have hr : 0 ≤ R := le_trans (by positivity) hR
  by_cases h : ‖x‖+‖y‖ ≤ 1
  · have ht : 0 ≤ R/(R+3*(3/4)) := by positivity
    linarith only [hydrogen_near x y hd h,ht]
  · have hs : 1/2 ≤ R := by
      nlinarith only [hR, sq_nonneg (‖x‖-‖y‖),
        one_le_pow₀ (le_of_not_ge h) (n:=2)]
    have ht : (2:ℝ)/11 ≤ R/(R+3*(3/4)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hs]
    have ho : (18/25:ℝ)^2 ≤ 4*(3/4)*(8*(2/9)*(6/7)-
        ((1+2/9)/2 + 2/9 + 2*(2/9)*(6/7)^2)^2) := by norm_num
    have hu := pair_est (by norm_num) (by norm_num) (by norm_num) ho x y hd
    linarith only [hu, ht]

end

-- Sum the two-point bound and pay the self-interaction exactly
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

section
open scoped RealInnerProductSpace

lemma pairs_for_window {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n)
    (hw : 7*Z+5 ≤ 5*n ∨ (Z=1 ∧ n=2))
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x)
    {b R S : ℝ} (hb : b=3/(4*(Z:ℝ)^2)) (hr : R = ∑ i, ‖x i‖^2)
    (hs : S = R + ((n:ℝ)+1)*b) :
    ∃ (h : ℝ) (g : Fin (n+1) → Fin (n+1) → ℝ),
      (∀ i, g i i = 2*h*‖x i‖) ∧ (0 ≤ ∑ i, ∑ j, g i j) ∧ ∀ i j, i ≠ j →
       ((Z:ℝ)+h)/n*(‖x i‖+‖x j‖) + (59/(50*n)-R/S/(((n:ℝ)+1)*n)) + g i j ≤
       (‖x i‖^2+‖x j‖^2+2*b)/dist (x i) (x j) := by
  have hdist (i j) (h : i ≠ j) := dist_pos.mpr (hinj.ne h)
  rcases hw with w | ⟨rfl,rfl⟩
  · refine ⟨1513/1920, fun i j =>
        13/24*(⟪x i,x j⟫/(‖x i‖+‖x j‖)) + 37/6*(‖x i‖*‖x j‖*⟪x i,x j⟫/(‖x i‖+‖x j‖)^3) +
         77/16*((⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3)/(‖x i‖+‖x j‖)^3) +
         32/3*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5),
        fun i => harmonic_diag (x i) (hx i), harmonic_nonneg x hx, fun i j h => ?_⟩
    subst b
    have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
    have a := harmonics_est hz hn w (x i) (x j) (hdist i j h)
    have hR : 0 ≤ R := by rw [hr]; positivity
    have hS : 0 < S := by rw [hs]; positivity
    have hq : 0 ≤ R/S/(((n:ℝ)+1)*n) := by positivity
    linarith only [a,hq]
  · refine ⟨2/9, fun i j => 4*(2/9)*(⟪x i,x j⟫/(‖x i‖+‖x j‖)), ?_, ?_, fun i j h => ?_⟩
    · intro i
      dsimp only
      rw [real_inner_self_eq_norm_sq]
      have hi := hx i
      field_simp
      ring
    · simp only [← Finset.mul_sum]
      exact mul_nonneg (by norm_num) (cauchy_gram _ hx _ x)
    have hR : ‖x i‖^2+‖x j‖^2 ≤ R := by
      rw [hr]
      have hsub : ({i,j} : Finset (Fin (2+1))) ⊆ Finset.univ := Finset.subset_univ _
      have a := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => ‖x k‖^2)
        hsub (fun _ _ _ => sq_nonneg _)
      simpa [Finset.sum_insert, h] using a
    rw [hs,hb]
    norm_num
    have a := hydrogen_pair (x i) (x j) (hdist i j h) R hR
    norm_num at a
    rw [mul_div_assoc] at a
    linarith only [a]

lemma geom_cost {Z n : ℕ} (hz : 1 ≤ Z) (hn : 0 < n)
    (hw : 7*Z+5 ≤ 5*n ∨ (Z=1 ∧ n=2))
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
    (hw : 7*Z+5 ≤ 5*n ∨ (Z=1 ∧ n=2))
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
    (i : Fin (n+1)) (z E : ℝ) {b : ℝ} (_hb : 0 < b) :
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
    (h : Admissible ψ) (Z : ℕ) (i : Fin (n+1)) {b : ℝ} (hb : 0 < b) :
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

-- From pointwise estimates to the many-electron form bound
section
variable {n : ℕ} {f g : (Fin (n+1) → E3) → ℂ}

set_option maxHeartbeats 600000 in
lemma local_energy_bound (hf : ContDiff ℝ 1 f) {Z : ℕ} (hz : 1 ≤ Z)
    (hn : 0 < n) (hw : 7*Z+5 ≤ 5*n ∨ (Z=1 ∧ n=2))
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
    {Z : ℕ} (hz : 1 ≤ Z) (hn : 0 < n) (hw : 7*Z+5 ≤ 5*n ∨ (Z=1 ∧ n=2))
    {b : ℝ} (hb : b=3/(4*(Z:ℝ)^2)) (E : ℝ)
    (he : ∀ x : Fin (n+1) → E3, g x = √(∑ i, (‖x i‖^2+b)) • f x) :
    (∑ i, ∫ x, (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)) ≤ ∫ x, ((1/2:ℝ)*(∑ i, (∑ a : Fin 3, ‖fderiv ℝ g x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x*‖g x‖^2 - E*‖g x‖^2) := by
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have hb' : 0 < b := by rw [hb]; positivity
  let F (i : Fin (n+1)) (x : Fin (n+1) → E3) := (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)
  let H (i : Fin (n+1)) (x : Fin (n+1) → E3) := (1/2*((‖x i‖^2+b)*(∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2)) - b*(Z:ℝ)*(1/‖x i‖*‖f x‖^2) + 59/100*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))))
  have q (i : Fin (n+1)) : Integrable (F i) := omit_weight_int hf hc i (Z:ℝ) E hb'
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
    (hw : 7*Z+5 ≤ 5*n ∨ (Z=1 ∧ n=2))
    {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ} (h : Admissible ψ) :
    atomEnergy n Z * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ := by
  let b := 3/(4*(Z:ℝ)^2)
  have hZ : (0:ℝ) < Z := Nat.cast_pos.mpr hz
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨φ, a, he⟩ := divide_trial h hb
  have pos := Finset.sum_nonneg (s:=Finset.univ) fun i _ => omit_weight_positive a Z i hb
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
    (hw : 7*Z+5 ≤ 5*n ∨ (Z=1 ∧ n=2)) :
    atomEnergy n Z ≤ atomEnergy (n+1) Z := by
  obtain ⟨ψ,h,hp⟩ := has_trial (n+1)
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,ψ,h,hp,rfl⟩
  exact trial_bound (fun _ h' _ => no_binding_trial hz hn hw h')

end

theorem main : H1 → H2 → OMA.R_atoms_bind_at_most_one_extra_electron_R1.H4 := by
  intro h1 h2 Z n hz hn _
  by_cases he : n = Z+1
  · subst n
    exact h1 Z hz
  rcases lt_or_ge (5*n) (7*Z+5) with h|h
  · exact h2 Z n hz (by omega) h
  · exact no_binding (by omega) (by omega) (Or.inl h)

end OMA.R_atoms_bind_at_most_one_extra_electron_R1_H4_R1
