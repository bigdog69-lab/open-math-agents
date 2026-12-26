import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @bigdog69-lab
/-!
# Crossing forces for a configuration of separated points

The variance bound is valid for every subfamily. Using it on the indices
whose prices exceed their discounts gives a row bound with one exception.
The force is convex as a function of squared distance beyond radius 1.36.
This file proves the row bound, the angular group bound and the axial force
estimate. The ten-particle argument also uses a separate finite search.
-/

/-!
A row of forces in a separated point set. The conclusions hold for every finite
subfamily. The functions g are lower bounds on the projected distances.
The argument uses no restriction on the ambient dimension.
-/
namespace LJRow
open Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

theorem normSum (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, x i‖^2 = ∑ i ∈ s, ∑ j ∈ s, ⟪x i, x j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  exact sum_congr rfl fun i _ => inner_sum s x (x i)

theorem linearRow (s : Finset ι) (g err : ι → ℝ) (d : ℝ) [DecidableEq ι] :
    (∑ i ∈ s, ∑ j ∈ s,
      (g i*g j + (err i + err j)/2 - d + if i = j then d else 0)) =
    (∑ i ∈ s, g i)^2 + s.card * (∑ i ∈ s, err i) - s.card * ((s.card : ℝ)-1)*d := by
  have hs (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, (g i*g j + (err i + err j)/2 - d + if i = j then d else 0)) =
      g i * (∑ j ∈ s, g j) + ((s.card : ℝ) * err i + (∑ j ∈ s, err j))/2 -
        s.card*d + d := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, sum_const,
      nsmul_eq_mul, sum_ite_eq, if_pos hi]
  rw [sum_congr rfl hs]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_div,
    sum_const, nsmul_eq_mul]
  ring

/-- The sum of squared distance excesses pays for at least k−1 rebates.
Only the lower bounds g need a small spread. -/
theorem variance (s : Finset ι) (x : ι → E) (e : E) (g : ι → ℝ) (D W : ℝ)
    (hn : s.Nonempty) (he : ‖e‖ = 1)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ ⟪e, x i⟫_ℝ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ ‖x i - x j‖^2)
    (hw : ∀ i ∈ s, ∀ j ∈ s, (g i - g j)^2 ≤ W) :
    ((s.card : ℝ)-1)*((D-W)/2) ≤ ∑ i ∈ s, (‖x i‖^2 - g i^2) := by
  classical
  let err := fun i => ‖x i‖^2 - g i^2
  let d := (D-W)/2
  have lower : (∑ i ∈ s, g i)^2 ≤ ‖∑ i ∈ s, x i‖^2 := by
    have le : (∑ i ∈ s, g i) ≤ ⟪e, ∑ i ∈ s, x i⟫_ℝ := by
      rw [inner_sum]
      exact sum_le_sum fun i hi => (hg i hi).2
    have hc := real_inner_le_norm e (∑ i ∈ s, x i)
    rw [he, one_mul] at hc
    exact pow_le_pow_left₀ (sum_nonneg fun i hi => (hg i hi).1) (le.trans hc) 2
  rw [normSum] at lower
  have upper : (∑ i ∈ s, ∑ j ∈ s, ⟪x i, x j⟫_ℝ) ≤
      ∑ i ∈ s, ∑ j ∈ s,
        (g i*g j + (err i + err j)/2 - d + if i = j then d else 0) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq]
      dsimp only [err]
      exact le_of_eq (by ring)
    rw [if_neg h]
    have sep := hd i hi j hj h
    rw [norm_sub_sq_real] at sep
    dsimp only [err,d]
    linarith only [sep,hw i hi j hj]
  rw [linearRow] at upper
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  apply le_of_mul_le_mul_left _ hcard
  change (s.card : ℝ)*(((s.card : ℝ)-1)*d) ≤ s.card * (∑ i ∈ s, err i)
  linarith only [lower, upper]

end
end LJRow

namespace LJRow
open Finset
variable {ι : Type*}

/-- It suffices to control excess on the subset that beats the discounted prices. -/
theorem restrictSum (s : Finset ι) (f b : ι → ℝ) (M : ℝ)
    (h : ∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, b i < f i) →
      ∑ i ∈ t, (f i - b i) ≤ M) :
    ∑ i ∈ s, f i ≤ (∑ i ∈ s, b i) + M := by
  classical
  let t := s.filter fun i => b i < f i
  have ht : t ⊆ s := filter_subset _ _
  have hle : ∑ i ∈ s, (f i - b i) ≤ ∑ i ∈ t, (f i - b i) := by
    unfold t
    rw [sum_filter]
    refine sum_le_sum fun i hi => ?_
    split
    · exact le_rfl
    · rename_i hn
      exact sub_nonpos.mpr (le_of_not_gt hn)
  rw [sum_sub_distrib] at hle
  have hm := h t ht fun i hi => (mem_filter.mp hi).2
  linarith only [hm,hle]

/-- If a chord bounds the cost until its lower endpoint, the total charge
is at most the sum of all discounted prices plus the largest single discount. -/
theorem convexRebate (s : Finset ι) (f b err : ι → ℝ) (d M : ℝ)
    (hd : 0 < d) (hm : 0 ≤ M)
    (he : ∀ t : Finset ι, t ⊆ s → t.Nonempty →
      ((t.card : ℝ)-1)*d ≤ ∑ i ∈ t, err i)
    (hline : ∀ i ∈ s, b i < f i → d * (f i - b i) ≤ M * (d - err i)) :
    ∑ i ∈ s, f i ≤ (∑ i ∈ s, b i) + M := by
  apply restrictSum
  intro t ht hpos
  rcases t.eq_empty_or_nonempty with h | h
  · simpa [h] using hm
  have hc := mul_le_mul_of_nonneg_left (he t ht h) hm
  have hh := sum_le_sum (s := t) fun i hi => hline i (ht hi) (hpos i hi)
  rw [← mul_sum,← mul_sum, sum_sub_distrib (f := fun _ => d),sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh,hc]

/-- A half-size distance increment works without a convexity assumption. -/
theorem coarseRebate (s : Finset ι) (f b err : ι → ℝ) (d M : ℝ)
    (hm : 0 ≤ M)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ err i + err j)
    (hcap : ∀ i ∈ s, f i - b i ≤ M)
    (hstep : ∀ i ∈ s, d/2 ≤ err i → f i ≤ b i) :
    ∑ i ∈ s, f i ≤ (∑ i ∈ s, b i) + M := by
  classical
  apply restrictSum
  intro t ht hpos
  rcases t.eq_empty_or_nonempty with h | h
  · simpa [h] using hm
  obtain ⟨i,hi⟩ := h
  have below : ∀ j ∈ t, err j < d/2 := fun j hj =>
    lt_of_not_ge fun hn => not_le_of_gt (hpos j hj) (hstep j (ht hj) hn)
  have ts : t = {i} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hi, fun j hj => ?_⟩
    by_contra ne
    linarith only [he j (ht hj) i (ht hi) ne, below i hi, below j hj]
  rw [ts,sum_singleton]
  exact hcap i (ht hi)

end LJRow

namespace LJRow
open Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

/-- A short pair of rays to sites at least 0.95 apart cannot be near parallel. -/
theorem directions (v w : E) (r s : ℝ)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hr : 11/10 ≤ r ∧ r ≤ 29/20) (hs : 11/10 ≤ s ∧ s ≤ 29/20)
    (h : (19/20 : ℝ)^2 ≤ ‖r • v - s • w‖^2) :
    ⟪v,w⟫_ℝ ≤ 4/5 := by
  have poly : (r-s)^2 + (2/5)*r*s < (19/20 : ℝ)^2 := by
    have a := mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)
    have b := mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)
    have c := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2)
    have d := mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hs.1)
    linarith only [a,b,c,d,hr.2,hs.2]
  rw [norm_sub_sq_real, norm_smul, norm_smul, hv, hw, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < r), abs_of_pos (by linarith : 0 < s)] at h
  apply le_of_mul_le_mul_left _ (show 0 < r*s by
    exact mul_pos (by linarith) (by linarith))
  linarith only [h,poly]

/-- Each unit ray has a nonnegative force amplitude at most 1/10.
Large amplitudes require the short-ray angular estimate. -/
theorem pairForce (v w : E) (p q : ℝ)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hp : 0 ≤ p ∧ p ≤ 1/10) (hq : 0 ≤ q ∧ q ≤ 1/10)
    (hd : 2/25 < p → 2/25 < q → ⟪v,w⟫_ℝ ≤ 4/5) :
    ⟪p • v,q • w⟫_ℝ ≤ 1/125 := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  have hprod := mul_nonneg hp.1 hq.1
  have h1 := real_inner_le_norm v w
  rw [hv,hw,one_mul] at h1
  rcases le_or_gt p (2/25) with h | h
  · exact (mul_le_mul_of_nonneg_left h1 hprod).trans (by
      rw [mul_one]
      exact (mul_le_mul h hq.2 hq.1 (by norm_num)).trans (by norm_num))
  rcases le_or_gt q (2/25) with k | k
  · exact (mul_le_mul_of_nonneg_left h1 hprod).trans (by
      rw [mul_one]
      exact (mul_le_mul hp.2 k hq.1 (by norm_num)).trans (by norm_num))
  exact (mul_le_mul_of_nonneg_left (hd h k) hprod).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul hp.2 hq.2 hq.1 (by norm_num))
      (by norm_num : (0:ℝ) ≤ 4/5)).trans (by norm_num))

theorem groupForce (s : Finset ι) (x : ι → E)
    (ha : ∀ i ∈ s, ‖x i‖ ≤ 1/10)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫_ℝ ≤ 1/125) :
    ‖∑ i ∈ s, x i‖^2 ≤ (s.card : ℝ)/100 + s.card*((s.card:ℝ)-1)/125 := by
  classical
  rw [normSum]
  have hrow : ∀ i ∈ s, (∑ j ∈ s, ⟪x i,x j⟫_ℝ) ≤ (s.card:ℝ)/125 + 1/500 := by
    intro i hi
    have ha' : ∀ j ∈ s, ⟪x i, x j⟫_ℝ ≤ 1/125 + if i = j then 1/500 else 0 := by
      intro j hj
      by_cases h : i = j
      · subst j
        rw [real_inner_self_eq_norm_sq,if_pos rfl]
        exact (pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2).trans (by norm_num)
      · rw [if_neg h,add_zero]
        exact hp i hi j hj h
    refine (sum_le_sum ha').trans ?_
    rw [sum_add_distrib,sum_ite_eq,if_pos hi,sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end LJRow

namespace LJRow

/-- A polynomial certificate for the force per unit of axial displacement. -/
theorem axialConstant (r : ℝ) : 1000 * (r^6 - 2) ≤ 81 * r^14 := by
  let z : ℝ := 1517/1000
  have aux (y : ℝ) (hy : 0 ≤ y) : 7*z^4*y^3 ≤ 3*y^7 + 4*z^7 := by
    have hz : 0 ≤ z := by unfold z; norm_num
    rw [← sub_nonneg]
    have e : 3*y^7 + 4*z^7 - 7*z^4*y^3 =
        (y-z)^2 * (3*y^5 + 6*y^4*z + 9*y^3*z^2 + 12*y^2*z^3 + 8*y*z^4 + 4*z^5) := by
      ring
    rw [e]
    positivity
  have l : 1000 ≤ 189*z^4 := by unfold z; norm_num
  have u : 108*z^7 ≤ 2000 := by unfold z; norm_num
  linarith only [aux (r^2) (sq_nonneg _), mul_le_mul_of_nonneg_right l (pow_nonneg (sq_nonneg r) 3), u]

end LJRow

namespace LJRow
open Set
noncomputable section

def radial (r : ℝ) := (r^6-2) / r^13

/-- Twice the derivative with respect to squared distance. -/
def slope2 (r : ℝ) := (26-7*r^6)/r^15

theorem radialD (x : ℝ) (hx : 0 < x) :
    HasDerivAt radial (x * slope2 x) x := by
  have hd := hasDerivAt_id' x
  have h := ((hd.fun_pow 6).sub_const (2:ℝ)).fun_div
    (hd.fun_pow 13) (by change x^13 ≠ 0; positivity)
  unfold radial
  convert! h using 1
  norm_num [slope2]
  field_simp
  ring

theorem slopeD (x : ℝ) (hx : 0 < x) :
    HasDerivAt slope2 ((63*x^6-390)/x^16) x := by
  have hd := hasDerivAt_id' x
  have h := (((hd.fun_pow 6).const_mul (7:ℝ)).const_sub (26:ℝ)).fun_div
    (hd.fun_pow 15) (by change x^15 ≠ 0; positivity)
  unfold slope2
  convert! h using 1
  norm_num
  field_simp
  ring

theorem slopeMono {a b : ℝ} (ha : 34/25 ≤ a) (hab : a ≤ b) :
    slope2 a ≤ slope2 b := by
  rcases hab.eq_or_lt with he | h
  · exact le_of_eq (congrArg _ he)
  have ha' : 0 < a := by linarith
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope slope2 (fun x => (63*x^6-390)/x^16)
    h (fun x hx => (slopeD x (ha'.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx => slopeD x (ha'.trans hx.1)
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 34/25) (ha.trans hc.1.le) 6
  have hx : 0 < c := ha'.trans hc.1
  have hp : 0 ≤ (63*c^6-390)/c^16 :=
    div_nonneg (by linarith only [hpow]) (by positivity)
  rw [he] at hp
  apply sub_nonneg.mp
  have heq := (le_div_iff₀ (sub_pos.mpr h)).mp hp
  simpa using heq

theorem secant {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ c ∈ Ioo a b, (b^2-a^2)*slope2 c = 2*(radial b-radial a) := by
  have hs (x : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope radial
    (fun x => x*slope2 x) h
    (fun x hx => (radialD x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => radialD x (ha.trans hx.1)) (fun x => x^2) (fun x => 2*x)
    (fun x _ => (hs x).continuousAt.continuousWithinAt) (fun x _ => hs x)
  refine ⟨c,hc,?_⟩
  apply mul_left_cancel₀ (ha.trans hc.1).ne'
  linarith only [he]

theorem radialDecreasing {a b : ℝ} (ha : 5/4 ≤ a) (hab : a ≤ b) :
    radial b ≤ radial a := by
  rcases hab.eq_or_lt with he | h
  · exact le_of_eq (congrArg _ he.symm)
  have ha' : 0 < a := by linarith
  obtain ⟨c,hc,he⟩ := secant ha' h
  have hc' : 0 < c := ha'.trans hc.1
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/4) (ha.trans hc.1.le) 6
  have hm : slope2 c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith only [hpow]) (by positivity)
  have h2 := sub_nonneg.mpr (pow_le_pow_left₀ ha'.le h.le 2)
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos h2 hm]

/-- The force sits below its chord when interpolating in squared distance. -/
theorem radialChord {a x b : ℝ} (ha : 34/25 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    (b^2-a^2)*radial x ≤ (b^2-x^2)*radial a + (x^2-a^2)*radial b := by
  rcases hax.eq_or_lt with h | h
  · subst x; exact le_of_eq (by ring)
  rcases hxb.eq_or_lt with k | k
  · subst b; exact le_of_eq (by ring)
  have ha' : 0 < a := by linarith
  obtain ⟨p,hp,ep⟩ := secant ha' h
  obtain ⟨q,hq,eq⟩ := secant (ha'.trans h) k
  have hm := slopeMono (ha.trans hp.1.le) (hp.2.trans hq.1).le
  have hx := sub_nonneg.mpr (pow_le_pow_left₀ ha'.le h.le 2)
  have hy := sub_nonneg.mpr (pow_le_pow_left₀ (ha'.trans h).le k.le 2)
  have hl := mul_le_mul_of_nonneg_left hm (mul_nonneg hx hy)
  have ep' := congrArg (fun z : ℝ => (b^2-x^2)*z) ep
  have eq' := congrArg (fun z : ℝ => (x^2-a^2)*z) eq
  linarith only [hl,ep',eq']

end
end LJRow

namespace LJRow
open Finset
open scoped InnerProductSpace

/-- A line between two upper prices is valid for the radial force.
Rounding up at both ends is allowed. -/
theorem pricedChord {g r b U d f A B M : ℝ}
    (hg : 34/25 ≤ g) (hr : g ≤ r) (hb : g ≤ b)
    (hd : b^2 - g^2 = d) (hu : 0 ≤ U)
    (hf : f ≤ U * radial r) (ha : U * radial g ≤ A) (hc : U * radial b ≤ B)
    (hm : A-B ≤ M) (hpos : B < f) :
    d*(f-B) ≤ M*(d-(r^2-g^2)) := by
  have below : r < b := by
    by_contra! h
    have he := radialDecreasing (by linarith : 5/4 ≤ b) h
    exact not_le_of_gt hpos (hf.trans ((mul_le_mul_of_nonneg_left he hu).trans hc))
  have hg0 : 0 ≤ g := by linarith
  have a := sub_nonneg.mpr (pow_le_pow_left₀ hg0 hr 2)
  have c := sub_nonneg.mpr (pow_le_pow_left₀ (hg0.trans hr) below.le 2)
  have dav := sub_nonneg.mpr (pow_le_pow_left₀ hg0 hb 2)
  subst d
  have h1 := mul_le_mul_of_nonneg_left (radialChord hg hr below.le) hu
  have h2 := mul_le_mul_of_nonneg_left hf dav
  have h3 := mul_le_mul_of_nonneg_left ha c
  have h4 := mul_le_mul_of_nonneg_left hc a
  have h5 := mul_le_mul_of_nonneg_right hm c
  linarith only [h1,h2,h3,h4,h5]

/-- Charge an entire row of crossing forces using separation and the spread
of projected lower bounds. D and W are squared quantities. -/
theorem pricedRow {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (x : ι → E) (e : E) (g f A B b : ι → ℝ) (D W U M : ℝ)
    (he : ‖e‖ = 1) (hgap : W < D) (hu : 0 ≤ U) (hm : 0 ≤ M)
    (hg : ∀ i ∈ s, 34/25 ≤ g i ∧ g i ≤ ⟪e, x i⟫_ℝ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ ‖x i - x j‖^2)
    (hw : ∀ i ∈ s, ∀ j ∈ s, (g i - g j)^2 ≤ W)
    (hb : ∀ i ∈ s, g i ≤ b i ∧ b i^2 - g i^2 = (D-W)/2)
    (hf : ∀ i ∈ s, f i ≤ U * radial ‖x i‖)
    (ha : ∀ i ∈ s, U * radial (g i) ≤ A i)
    (hc : ∀ i ∈ s, U * radial (b i) ≤ B i)
    (hl : ∀ i ∈ s, A i - B i ≤ M) :
    (∑ i ∈ s, f i) ≤ (∑ i ∈ s, B i) + M := by
  apply convexRebate s f B (fun i => ‖x i‖^2 - g i^2) ((D-W)/2) M (by linarith) hm
  · intro t ht hn
    refine variance t x e g D W hn he ?_ ?_ ?_
    · intro i hi
      exact ⟨by linarith only [(hg i (ht hi)).1],(hg i (ht hi)).2⟩
    · exact fun i hi j hj h => hd i (ht hi) j (ht hj) h
    · exact fun i hi j hj => hw i (ht hi) j (ht hj)
  · intro i hi h
    have hh := real_inner_le_norm e (x i)
    rw [he,one_mul] at hh
    exact pricedChord (hg i hi).1 ((hg i hi).2.trans hh) (hb i hi).1 (hb i hi).2
      hu (hf i hi) (ha i hi) (hc i hi) (hl i hi) h

end LJRow
