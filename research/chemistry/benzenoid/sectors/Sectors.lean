import Mathlib

/-!
# Analytic inequalities for isolated interior vertices and pairs

bigdog69-lab with OpenAI Codex. Lean 4.33.1 and Mathlib 0df444a.
These statements verify parts of the accompanying determinant proof.
The combinatorial hypotheses and applications are given in the paper.
-/

/-!
A sharp bound on off-diagonal cofactors of t I + i A, used in the
zero-flux comparison for benzenoids. No invertibility hypothesis is needed.
-/
namespace HexFlux
open Matrix Complex
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

private theorem entry_bound {W : Matrix ι ι ℂ} {z : ℂ}
    (h : Wᴴ * W = ((z • (1 : Matrix ι ι ℂ))ᴴ * (z • (1 : Matrix ι ι ℂ))))
    (a b : ι) : ‖W a b‖ ≤ ‖z‖ := by
  have hcol : (∑ j, ‖W j b‖^2) = ‖z‖^2 := by
    have hh := congrArg (fun X : Matrix ι ι ℂ => (X b b).re) h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.re_sum,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hh
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply, mul_comm] at hh ⊢
    conv_rhs at hh => rw [Finset.sum_eq_single b (fun x _ hxb => by simp [hxb]) (by simp)]
    simpa [Complex.mul_re, mul_comm] using hh
  have hh : ‖W a b‖^2 ≤ ‖z‖^2 := hcol ▸
    Finset.single_le_sum (f := fun j => ‖W j b‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ a)
  exact le_of_sq_le_sq hh (norm_nonneg z)

theorem cofactor_bound {t : ℝ} (ht : 0 ≤ t) (M : Matrix ι ι ℂ)
    (h : Mᴴ + M = ((2:ℂ) * t) • (1 : Matrix ι ι ℂ))
    {a b : ι} (hab : a ≠ b) : 2*t*‖M.adjugate a b‖ ≤ ‖M.det‖ := by
  have hm : Mᴴ = ((2:ℂ) * t) • (1 : Matrix ι ι ℂ) - M := eq_sub_of_add_eq h
  have hnormal : M * Mᴴ = Mᴴ * M := by
    rw [hm, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hw : (Mᴴ * M.adjugate)ᴴ * (Mᴴ * M.adjugate) =
      (M.det • (1 : Matrix ι ι ℂ))ᴴ * (M.det • (1 : Matrix ι ι ℂ)) := by
    conv_rhs => rw [← M.mul_adjugate]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul]
    simp only [mul_assoc]
    rw [← mul_assoc M Mᴴ, hnormal, mul_assoc]
  have he := entry_bound hw a b
  rw [hm, sub_mul, Matrix.smul_mul, one_mul, M.mul_adjugate] at he
  simpa [Matrix.one_apply, hab, norm_mul, Real.norm_eq_abs, abs_of_nonneg ht] using he

theorem magnetic_bound {t : ℝ} (ht : 0 ≤ t) {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    {a b : ι} (hab : a ≠ b) :
    2*t*‖(((t:ℂ) • (1 : Matrix ι ι ℂ) + I • A).adjugate a b)‖ ≤
      ‖((t:ℂ) • (1 : Matrix ι ι ℂ) + I • A).det‖ := by
  apply cofactor_bound ht _ _ hab
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_smul, ha.eq,
    star_def, conj_ofReal, conj_I, neg_smul, two_mul, add_smul]
  abel

end HexFlux

namespace HexFlux
open Complex

/-- Loss of the negative rim can be charged to two positive cycles. -/
theorem circle_loss {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1 - (x*y).re ≤ 2 * ((1-x.re) + (1-y.re)) := by
  have h1 := congrArg (· ^ 2) hx
  have h2 := congrArg (· ^ 2) hy
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2
  rw [Complex.mul_re]
  nlinarith only [h1,h2,sq_nonneg (x.re + y.re - 2),sq_nonneg (x.im - y.im)]

theorem rim {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {a b d : ℝ} (hd : 0 ≤ d) (ha : 2*d ≤ a) (hb : 2*d ≤ b) :
    a*x.re + b*y.re - d*(x*y).re ≤ a + b - d := by
  have h1 := sub_nonneg.mpr ((re_le_norm x).trans_eq hx)
  have h2 := sub_nonneg.mpr ((re_le_norm y).trans_eq hy)
  linarith only [mul_le_mul_of_nonneg_right ha h1, mul_le_mul_of_nonneg_right hb h2,
    mul_le_mul_of_nonneg_left (circle_loss hx hy) hd]

/-- A path correction when the through path leaves one isolated vertex. -/
theorem chord {s d : ℝ} (hd : 0 ≤ d) (hs : 2*d ≤ s)
    {x : ℂ} (hx : ‖x‖ = 1) :
    ‖(s:ℂ) - d*x‖ ≤ s-d + 2*d*(1-x.re) := by
  have hx2 := congrArg (· ^ 2) hx
  rw [Complex.sq_norm, Complex.normSq_apply] at hx2
  have h1 := sub_nonneg.mpr ((re_le_norm x).trans_eq hx)
  have h2 := mul_nonneg (by linarith only [hd] : 0 ≤ 2*d) h1
  apply le_of_sq_le_sq _ (add_nonneg (by linarith only [hd,hs]) h2)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]
  linarith only [congrArg (fun u : ℝ => d*d*u) hx2, mul_nonneg h2 (sub_nonneg.mpr hs),
    sq_nonneg (2*d*(1-x.re))]

theorem through_path {s d a b : ℝ} (hd : 0 ≤ d) (hs : 2*d ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(s:ℂ) + a*u + b*v - d*(u*v)‖ ≤ s+a+b-d + 2*d*(1-(u*v).re) := by
  have hw : ‖u*v‖ = 1 := by rw [norm_mul,hu,hv,mul_one]
  calc
    _ = ‖((s:ℂ) - d*(u*v)) + (a*u + b*v)‖ := by congr 1; ring
    _ ≤ ‖(s:ℂ) - d*(u*v)‖ + ‖a*u + b*v‖ := norm_add_le _ _
    _ ≤ _ := by
      have h := norm_add_le ((a:ℂ)*u) ((b:ℂ)*v)
      rw [norm_mul, norm_mul, hu, hv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at h
      linarith only [h, chord hd hs hw]

end HexFlux


/-!
Scalar consequences of a two-edge cut. The determinants, minors and
transfers in the graph expansion are represented by numbers. The
combinatorial expansion itself is given in the accompanying proof.
-/
namespace HexFlux
open Complex

/-- With two edges through the cut, even a transfer exceeding its value
at zero can be paid for by the loss from the undisturbed determinant. -/
theorem replace {t T T₀ X Y Z X₀ Y₀ Z₀ R L M N c₀ : ℝ} {c r phase : ℂ}
    (hph : ‖phase‖ = 1)
    (hT : T ≤ T₀) (hX : X ≤ X₀) (hY : Y ≤ Y₀) (hZ : Z ≤ Z₀)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hR : 2*t*‖r‖ ≤ R)
    (hc : ‖c‖ ≤ c₀ + t*(T₀-T)) :
    T*R + X*L + Y*M + Z*N + 2*(phase*c*r).re ≤
    T₀*R + X₀*L + Y₀*M + Z₀*N + 2*c₀*‖r‖ := by
  have h := Complex.re_le_norm (phase*c*r)
  rw [norm_mul,norm_mul,hph,one_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_right hc (norm_nonneg r),
    mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hT),
    mul_le_mul_of_nonneg_right hX hL,mul_le_mul_of_nonneg_right hY hM,
    mul_le_mul_of_nonneg_right hZ hN]

theorem clear_opposite_corner {s t m a b T T₀ : ℝ}
    (ht : 0 ≤ t) (hm : 0 ≤ m) (hs : 2*(t*m) ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hT : 2*m*(1-(u*v).re) ≤ T₀-T) :
    ‖(s:ℂ) + a*u + b*v - (↑(t*m):ℂ)*(u*v)‖ ≤ s+a+b-t*m + t*(T₀-T) := by
  have h := through_path (mul_nonneg ht hm) hs ha hb hu hv
  linarith only [h, mul_le_mul_of_nonneg_left hT ht]

theorem clear_edge {s d a b V V₀ : ℝ}
    (hd : 0 ≤ d) (hs : 2*d ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : 0 ≤ V)
    {u v w z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hloss : 2*d*(1-(u*v).re) ≤ V₀-V) :
    ‖w*V + z*((s:ℂ) + a*u + b*v - d*(u*v))‖ ≤ V₀+s+a+b-d := by
  have h := norm_add_le (w*V) (z*((s:ℂ) + a*u + b*v - d*(u*v)))
  rw [norm_mul,norm_mul,hw,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hV,
    one_mul,one_mul] at h
  linarith only [h,through_path hd hs ha hb hu hv,hloss]

end HexFlux


namespace HexFlux
open Complex
open scoped ComplexConjugate
noncomputable def drop (x : ℂ) : ℝ := 1 - x.re

lemma drop_nonneg {x : ℂ} (hx : ‖x‖ = 1) : 0 ≤ drop x :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq hx)

lemma drop_mul {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    drop (x*y) ≤ 2 * (drop x + drop y) := circle_loss hx hy

private lemma remove_factor {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    drop x ≤ 2*(drop (x*y) + drop y) := by
  have h := drop_mul (x := x*y) (y := conj y)
    (by rw [norm_mul,hx,hy,one_mul]) (by rw [RCLike.norm_conj,hy])
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hy] at h
  simpa [drop] using h

/-- The long and short paths in the two-centre bridge give two
ways of covering the same loss. Only their total unspent mass matters. -/
theorem two_routes {x y u : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hu : ‖u‖=1)
    {a b z g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hza : 2*a ≤ z) (hzb : 2*b ≤ z) (hk : 2*(a+b) ≤ z+g) :
    a*drop (u*x) + b*drop (u*y) ≤ z*drop u + g*drop (u*x*y) + 2*a*drop x + 2*b*drop y := by
  have p := drop_mul hu hx
  have q := drop_mul hu hy
  have pu : ‖u*x‖ = 1 := by rw [norm_mul,hu,hx,one_mul]
  have qu : ‖u*y‖ = 1 := by rw [norm_mul,hu,hy,one_mul]
  have r := remove_factor pu hy
  have s := remove_factor qu hx
  rw [mul_right_comm u y x] at s
  have hn := drop_nonneg hu
  have hf := drop_nonneg (x := u*x*y) (by rw [norm_mul,pu,hy,one_mul])
  rcases le_total (drop u) (drop (u*x*y)) with h|h
  · linarith only [mul_le_mul_of_nonneg_left p ha, mul_le_mul_of_nonneg_left q hb,
      mul_le_mul_of_nonneg_right hk hn,mul_le_mul_of_nonneg_left h hg]
  · have hv := mul_le_mul_of_nonneg_right hk hf
    rcases le_total a b with he|he
    · linarith only [hv, mul_le_mul_of_nonneg_left r ha, mul_le_mul_of_nonneg_left s ha,
        mul_le_mul_of_nonneg_left q (sub_nonneg.mpr he),
        mul_nonneg (show 0 ≤ z - 2*(b-a) by linarith only [ha,hzb]) (sub_nonneg.mpr h)]
    · linarith only [hv, mul_le_mul_of_nonneg_left r hb, mul_le_mul_of_nonneg_left s hb,
        mul_le_mul_of_nonneg_left p (sub_nonneg.mpr he),
        mul_nonneg (show 0 ≤ z - 2*(a-b) by linarith only [hb,hza]) (sub_nonneg.mpr h)]

end HexFlux


/-! The negative contributions from the two twelve-cycles share resources
when a short sector is the way back to the parent cell. This proves the scalar
estimate for all t, all nonnegative weights and arbitrary complex phases. -/
namespace HexFlux
open Complex

theorem cost {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1)
    {d p q : ℝ} (hd : 0 ≤ d) (hp : 2*d ≤ p) (hq : 2*d ≤ q) :
    d*drop (x*y) ≤ p*drop x + q*drop y := by
  linarith only [mul_le_mul_of_nonneg_left (drop_mul hx hy) hd,
    mul_le_mul_of_nonneg_right hp (drop_nonneg hx), mul_le_mul_of_nonneg_right hq (drop_nonneg hy)]

theorem bridge {x y u v : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hu : ‖u‖=1) (hv : ‖v‖=1)
    {l r t d s m : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hs : 2*t*l ≤ s) (hm : 2*t*r ≤ m) :
    let a := t*l*d*m
    let b := t*r*d*s
    let z := d*s*m
    let g := (1+t^2)*l*r*d
    a*drop (u*v*x) + b*drop (u*v*y) ≤
      z*drop (u*v) + g*drop (u*v*x*y) + 2*a*drop x + 2*b*drop y +
      2*a*drop (u*x) + 4*t*a*drop v := by
  intro a b z g
  have hs' : 0 ≤ s := le_trans (by positivity) hs
  have hm' : 0 ≤ m := le_trans (by positivity) hm
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  have hza : 2*a ≤ z := by
    unfold a z
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ d*m by positivity)]
  have hzb : 2*b ≤ z := by
    unfold b z
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ d*s by positivity)]
  have uv : ‖u*v‖ = 1 := by rw [norm_mul,hu,hv,mul_one]
  have ux : ‖u*x‖ = 1 := by rw [norm_mul,hu,hx,mul_one]
  have uvxy : ‖u*v*x*y‖ = 1 := by rw [norm_mul,norm_mul,uv,hx,hy,one_mul,one_mul]
  rcases le_total t (1/2) with h|h
  · have hsmall : 0 ≤ 1-3*t^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
    have hk : 2*(a+b) ≤ z+g := by
      unfold a b z g
      linarith only [mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm)),
        mul_nonneg hsmall (show 0 ≤ d*l*r by positivity)]
    have h1 := two_routes hx hy uv ha hb hg hza hzb hk
    exact le_trans h1 (by
      linarith only [mul_nonneg (show 0 ≤ 2*a by positivity) (drop_nonneg ux),
        mul_nonneg (show 0 ≤ 4*t*a by positivity) (drop_nonneg hv)])
  · have h1 := cost ux hv ha (le_refl _) (show 2*a ≤ 4*t*a by
      linarith only [mul_le_mul_of_nonneg_right h ha])
    rw [mul_right_comm u x v] at h1
    have h2 := cost uv hy hb hzb (le_refl _)
    linarith only [h1,h2,mul_nonneg hg (drop_nonneg uvxy),
      mul_nonneg (show 0 ≤ 2*a by positivity) (drop_nonneg hx)]

end HexFlux

#print axioms HexFlux.cofactor_bound
#print axioms HexFlux.magnetic_bound
#print axioms HexFlux.circle_loss
#print axioms HexFlux.rim
#print axioms HexFlux.replace
#print axioms HexFlux.clear_opposite_corner
#print axioms HexFlux.clear_edge
#print axioms HexFlux.two_routes
#print axioms HexFlux.bridge
