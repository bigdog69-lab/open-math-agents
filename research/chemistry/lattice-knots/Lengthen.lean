import Mathlib.Analysis.Convex.Segment
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases


namespace OMA.S_minimal_lattice_length_six_crossing_knots

/-- Lattice neighbours in `ℤ³`: `ℓ¹` distance 1. -/
def Adjacent (x y : Fin 3 → ℤ) : Prop :=
  ∑ k, |x k - y k| = 1

/-- Rooted oriented lattice polygons of length `n`: distinct points `w_0 = 0, …, w_(n-1)` with consecutive points
(including `w_(n-1)`, `w_0`) lattice neighbours. -/
def polygons (n : ℕ) : Set (Fin n → Fin 3 → ℤ) :=
  {w | 3 ≤ n ∧ Function.Injective w ∧ (∀ i : Fin n, i.val = 0 → w i = 0) ∧
    ∀ i, Adjacent (w i) (w (finRotate n i))}

/-- The closed polygonal curve through the integer points `P_0, …, P_(m-1)`. -/
def curve {m : ℕ} (P : Fin m → Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  ⋃ i, segment ℝ (fun k => (P i k : ℝ)) (fun k => (P (finRotate m i) k : ℝ))

/-- The mirror image `z ↦ -z`. -/
def mirror {m : ℕ} (P : Fin m → Fin 3 → ℤ) : Fin m → Fin 3 → ℤ :=
  fun i => ![P i 0, P i 1, -P i 2]

/-- `A` and `B` are ambient isotopic in `ℝ³`. -/
def AmbientIsotopic (A B : Set (Fin 3 → ℝ)) : Prop :=
  ∃ h : unitInterval → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
    Continuous (fun p : unitInterval × (Fin 3 → ℝ) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl (Fin 3 → ℝ) ∧ h 1 '' A = B

/-- The polygon `w` has the knot type of `K`, mirror images identified. -/
def HasType {n m : ℕ} (w : Fin n → Fin 3 → ℤ) (K : Fin m → Fin 3 → ℤ) : Prop :=
  AmbientIsotopic (curve w) (curve K) ∨ AmbientIsotopic (curve w) (curve (mirror K))


end OMA.S_minimal_lattice_length_six_crossing_knots

/-!
# Adding two edges to a lattice polygon

Proof of the lengthening step by @bigdog69-lab with OpenAI Codex (GPT-6).
Statement by @nlhoahiep. Reduction by @PRSadmin (PR 409391).

Choose one maximal consecutive run in a highest coordinate plane
that misses the root. Raise the run one unit and keep an extra copy
of each endpoint at its old height. Each of the two vertical edges
at the ends of the run now has a midpoint.

A sum of tent functions on the top plane determines an ambient isotopy.
Along every line normal to that plane it scales the upper half-line
based one unit below it. The lower half-line stays fixed.
-/

open OMA.S_minimal_lattice_length_six_crossing_knots

noncomputable section
namespace LatticeInsertion

abbrev Z3 := Fin 3 → ℤ
abbrev E := Fin 3 → ℝ

def realPoint (a : Z3) : E := fun j => a j

structure Frame where
  v : E
  level : E → ℝ
  hc : Continuous level
  move : ∀ x : E, ∀ t : ℝ, level (x + t • v) = level x + t

namespace Frame

variable (A : Frame)

/-- Projection along the chosen axis onto the upper face. -/
def cap (x : E) := x - A.level x • A.v

lemma cap_add (x : E) (r : ℝ) : A.cap (x + r • A.v) = A.cap x := by
  rw [cap, A.move, cap, add_smul]
  abel

def ramp (x : E) : ℝ := max 0 (1 + A.level x)

/-- Dilation above the plane one unit below the upper face.
The amount can vary from one vertical line to another. -/
def expand (b : E → ℝ) (x : E) : E :=
  x + ((b (A.cap x)-1) * A.ramp x) • A.v

lemma cap_expand (b : E → ℝ) (x : E) :
    A.cap (A.expand b x) = A.cap x := A.cap_add _ _

lemma ramp_expand (b : E → ℝ) (hb : ∀ x, 0 < b x) (x : E) :
    A.ramp (A.expand b x) = b (A.cap x) * A.ramp x := by
  unfold expand ramp
  rw [A.move]
  by_cases u : 0 ≤ 1 + A.level x
  · rw [max_eq_right u]
    have v : 1 + (A.level x + (b (A.cap x)-1)*(1+A.level x)) =
        b (A.cap x)*(1+A.level x) := by ring
    rw [v, max_eq_right (mul_nonneg (hb _).le u)]
  · rw [max_eq_left (le_of_not_ge u)]
    simp only [mul_zero, add_zero, max_eq_left (le_of_not_ge u)]

lemma undo (b c : E → ℝ) (hb : ∀ x, 0 < b x) (h : ∀ x, c x*b x=1) (x : E) :
    A.expand c (A.expand b x) = x := by
  rw [expand, A.cap_expand, A.ramp_expand b hb, expand, add_assoc, ← add_smul]
  have hz : (b (A.cap x)-1)*A.ramp x+(c (A.cap x)-1)*(b (A.cap x)*A.ramp x) = 0 := by
    calc
      _ = (c (A.cap x)*b (A.cap x)-1)*A.ramp x := by ring
      _ = 0 := by rw [h];ring
  rw [hz, zero_smul, add_zero]

lemma continuous_cap : Continuous A.cap := continuous_id.sub (A.hc.smul continuous_const)

lemma continuous_ramp : Continuous A.ramp :=
  continuous_const.max (continuous_const.add A.hc)

lemma continuous_expand {X : Type*} [TopologicalSpace X] (b : X → E → ℝ)
    (hb : Continuous (fun p : X × E => b p.1 p.2)) :
    Continuous (fun p : X × E => A.expand (b p.1) p.2) := by
  have hc := hb.comp (continuous_fst.prodMk (A.continuous_cap.comp continuous_snd))
  exact continuous_snd.add (((hc.sub continuous_const).mul
    (A.continuous_ramp.comp continuous_snd)).smul continuous_const)

def homeo (b : E → ℝ) (hc : Continuous b) (hb : ∀ x, 0 < b x) : E ≃ₜ E where
  toFun := A.expand b
  invFun := A.expand (fun x => (b x)⁻¹)
  left_inv := A.undo _ _ hb (fun x => inv_mul_cancel₀ (hb x).ne')
  right_inv := A.undo _ _ (fun x => inv_pos.mpr (hb x))
    (fun x => mul_inv_cancel₀ (hb x).ne')
  continuous_toFun := continuous_id.add ((((hc.comp A.continuous_cap).sub continuous_const).mul
    A.continuous_ramp).smul continuous_const)
  continuous_invFun := by
    have hi : Continuous (fun x => (b x)⁻¹) := hc.inv₀ (fun x => (hb x).ne')
    exact continuous_id.add ((((hi.comp A.continuous_cap).sub continuous_const).mul
      A.continuous_ramp).smul continuous_const)

/-- Use the inverse deformation and the given isotopy at the same time. -/
lemma transport (f : E → ℝ) (hc : Continuous f) (hf : ∀ x, 0 ≤ f x)
    {S U : Set E} (h : AmbientIsotopic S U) :
    AmbientIsotopic (A.expand (fun x => 1 + f x) '' S) U := by
  obtain ⟨g,hg,h₀,h₁⟩ := h
  let b (t : unitInterval) (x : E) : ℝ := 1 + t.val*f x
  have hb : ∀ t x, 0 < b t x := fun t x =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg t.property.1 (hf x))
  have hbc : ∀ t, Continuous (b t) :=
    fun _ => continuous_const.add (continuous_const.mul hc)
  let G (t : unitInterval) := A.homeo (b t) (hbc t) (hb t)
  refine ⟨fun t => (G t).symm.trans (g t), ?_, ?_, ?_⟩
  · have co : Continuous (fun p : unitInterval × E => b p.1 p.2) :=
      continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
        (hc.comp continuous_snd))
    have ci := A.continuous_expand (fun t x => (b t x)⁻¹)
      (co.inv₀ (fun p => (hb p.1 p.2).ne'))
    exact hg.comp (continuous_fst.prodMk ci)
  · apply Homeomorph.ext
    intro x
    change g 0 (A.expand (fun y => (b 0 y)⁻¹) x) = x
    rw [h₀]
    simp [expand, b]
  · have he : A.expand (fun x => 1 + f x) = ⇑(G 1) := by
      funext x
      change A.expand _ x = A.expand (b 1) x
      simp [b]
    rw [he, Set.image_image]
    simpa only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using h₁

end Frame

lemma adjacent_bound {x y : Z3} (hx : Adjacent x y) (j : Fin 3) :
    |x j - y j| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k => |x k - y k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact h.trans_eq hx

lemma adjacent_swap {x y : Z3} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at *
  simpa only [abs_sub_comm] using h

lemma adjacent_shift {x y : Z3} (h : Adjacent x y) (v : Z3) :
    Adjacent (x + v) (y + v) := by
  simpa only [Adjacent, Pi.add_apply, add_sub_add_right_eq_sub] using h

structure Axis where
  idx : Fin 3
  sign : ℤ
  unit : sign=1 ∨ sign= -1

namespace Axis

variable (a : Axis)

def v : Z3 := fun j => if j=a.idx then a.sign else 0
def ht (x : Z3) : ℤ := a.sign * x a.idx

lemma ss : a.sign * a.sign = 1 := by rcases a.unit with h|h <;> rw [h] <;> norm_num

lemma ht_v (x : Z3) : a.ht (x + a.v) = a.ht x + 1 := by
  simp [ht, v, mul_add, ss]

lemma ht_bound {x y : Z3} (h : Adjacent x y) :
    a.ht y ≤ a.ht x + 1 := by
  have p := abs_le.mp (adjacent_bound h a.idx)
  unfold ht
  rcases a.unit with e | e <;> rw [e] <;> linarith

lemma step (x : Z3) : Adjacent x (x+a.v) := by
  have ha : |a.sign| = 1 := by rcases a.unit with h|h <;> rw [h] <;> norm_num
  simp only [Adjacent, Pi.add_apply, sub_add_cancel_left, abs_neg]
  rw [Finset.sum_eq_single a.idx]
  · simp [v,ha]
  · intro j _ hj
    simp [v,hj]
  · simp

lemma forced {x y : Z3} (h : Adjacent x y) (e : a.ht y = a.ht x + 1) :
    y = x + a.v := by
  have hs : y a.idx = x a.idx + a.sign := by
    unfold ht at e
    rcases a.unit with g|g <;> rw [g] at e ⊢ <;> linarith
  have one : |x a.idx-y a.idx| = 1 := by
    rw [hs, sub_add_cancel_left, abs_neg]
    rcases a.unit with g|g <;> rw [g] <;> norm_num
  ext j
  by_cases hj : j = a.idx
  · simp [hj, v, hs]
  have r : ∑ i ∈ (Finset.univ.erase a.idx), |x i-y i| = 0 := by
    have hr := Finset.sum_erase_add _ (fun i => |x i-y i|) (Finset.mem_univ a.idx)
    rw [one, show ∑ i, |x i-y i| = 1 from h] at hr
    omega
  have he : |x j-y j| ≤ 0 := by
    rw [← r]
    exact Finset.single_le_sum (f := fun i => |x i - y i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  have hxy := abs_le.mp he
  simp [v,hj]
  linarith

def frame (M : ℤ) : Frame where
  v := realPoint a.v
  level := fun x => (a.sign:ℝ) * x a.idx - M
  hc := by fun_prop
  move := by
    intro x t
    have z : (a.sign:ℝ)*a.sign=1 := by exact_mod_cast a.ss
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realPoint, v, if_true]
    linear_combination t*z

lemma level_real (M : ℤ) (x : Z3) :
    (a.frame M).level (realPoint x) = (a.ht x:ℝ) - M := by
  simp [frame, realPoint, ht]

lemma real_lift (x : Z3) :
    realPoint (x+a.v) = realPoint x + realPoint a.v := by
  ext i
  simp [realPoint]

end Axis

lemma positive_axis {x : Z3} (hx : x ≠ 0) :
    ∃ a : Axis, 0 < a.ht x := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  rcases lt_or_gt_of_ne hj with h|h
  · exact ⟨⟨j,-1,Or.inr rfl⟩,by simp [Axis.ht,h]⟩
  · exact ⟨⟨j,1,Or.inl rfl⟩,by simp [Axis.ht,h]⟩

def blend (x y : E) (t : ℝ) : E := (1-t) • x + t • y

def taxicab (z : Z3) (x : E) : ℝ := ∑ i, |x i - (z i:ℝ)|

lemma taxi_lattice (z x : Z3) :
    taxicab z (realPoint x) = ((∑ i, |x i-z i| : ℤ) : ℝ) := by
  simp [taxicab,realPoint]

lemma taxi_distinct {z x : Z3} (h : z ≠ x) : 1 ≤ taxicab z (realPoint x) := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ z j := by
    by_contra! e
    exact h (funext e).symm
  have ha : 1 ≤ |x j-z j| :=
    (show 0 < |x j-z j| from abs_pos.mpr (sub_ne_zero.mpr hj))
  have hs := Finset.single_le_sum (f := fun i => |x i-z i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  rw [taxi_lattice]
  exact_mod_cast ha.trans hs

lemma taxi_edge {x y : Z3} (h : Adjacent x y) (z : Z3) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    taxicab z (blend (realPoint x) (realPoint y) t) =
      (1-t)*taxicab z (realPoint x) + t*taxicab z (realPoint y) := by
  simp only [taxicab, blend, realPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hj := abs_le.mp (adjacent_bound h j)
  have hz : (z j ≤ x j ∧ z j ≤ y j) ∨ (x j ≤ z j ∧ y j ≤ z j) := by omega
  have ha : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have e : (1-t)*(x j:ℝ) + t*(y j:ℝ) - (z j:ℝ) =
      (1-t)*((x j:ℝ)-z j)+t*((y j:ℝ)-z j) := by ring
  rw [e]
  rcases hz with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have f : 0 ≤ (x j:ℝ)-z j := sub_nonneg.mpr (by exact_mod_cast h₁)
    have g : 0 ≤ (y j:ℝ)-z j := sub_nonneg.mpr (by exact_mod_cast h₂)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg ha f) (mul_nonneg ht.1 g)),
      abs_of_nonneg f, abs_of_nonneg g]
  · have f : (x j:ℝ)-z j ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h₁)
    have g : (y j:ℝ)-z j ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h₂)
    rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha f)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 g)),abs_of_nonpos f, abs_of_nonpos g]
    ring

/-- On every lattice edge, this continuous hat interpolates its two endpoint values. -/
def hat (z : Z3) (x : E) := max 0 (1 - taxicab z x)

lemma hat_lattice (z x : Z3) : hat z (realPoint x) = if z=x then 1 else 0 := by
  split
  · subst x
    simp [hat, taxicab, realPoint]
  · exact max_eq_left (sub_nonpos.mpr (taxi_distinct ‹z ≠ x›))

lemma hat_edge {x y : Z3} (h : Adjacent x y) (z : Z3) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    hat z (blend (realPoint x) (realPoint y) t) =
      (1-t)*hat z (realPoint x)+t*hat z (realPoint y) := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hx : taxicab x (realPoint x) = 0 := by simp [taxicab,realPoint]
  have hy : taxicab y (realPoint y) = 0 := by simp [taxicab,realPoint]
  have hxy : taxicab x (realPoint y) = 1 := by
    rw [taxi_lattice, show ∑ i, |y i-x i| = 1 from adjacent_swap h]; norm_num
  have hyx : taxicab y (realPoint x) = 1 := by
    rw [taxi_lattice, show ∑ i, |x i-y i| = 1 from h]; norm_num
  unfold hat
  rw [taxi_edge h z t ht]
  by_cases e : z=x
  · subst z
    simp [hx,hxy,max_eq_right ht']
  by_cases d : z=y
  · subst z
    simp [hy,hyx,max_eq_right ht.1]
  have hz := taxi_distinct e
  have hz' := taxi_distinct d
  rw [max_eq_left (sub_nonpos.mpr hz), max_eq_left (sub_nonpos.mpr hz')]
  have le : 1 ≤ (1-t)*taxicab z (realPoint x)+t*taxicab z (realPoint y) :=
    calc
      1 = (1-t)*1+t*1 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hz ht')
        (mul_le_mul_of_nonneg_left hz' ht.1)
  simp [max_eq_left (sub_nonpos.mpr le)]

def mark (S : Finset Z3) (x : E) : ℝ := ∑ z ∈ S, hat z x

lemma mark_cont (S : Finset Z3) : Continuous (mark S) := by
  unfold mark hat taxicab
  fun_prop

lemma mark_pos (S : Finset Z3) (x : E) : 0 ≤ mark S x :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

lemma mark_lattice (S : Finset Z3) (x : Z3) :
    mark S (realPoint x) = if x ∈ S then 1 else 0 := by
  simp [mark,hat_lattice]

lemma mark_edge (S : Finset Z3) {x y : Z3} (h : Adjacent x y)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mark S (blend (realPoint x) (realPoint y) t) =
      (1-t)*mark S (realPoint x)+t*mark S (realPoint y) := by
  simp only [mark,hat_edge h _ _ ht,Finset.sum_add_distrib,Finset.mul_sum]

lemma blend_swap (x y : E) (t : ℝ) :
    blend y x (1-t) = blend x y t := by
  simp [blend,add_comm]

namespace Axis

variable (a : Axis) (M : ℤ) (S : Finset Z3)

def raiseV (x : Z3) : Z3 := if x ∈ S then x+a.v else x

def amount (x : E) : ℝ :=
  mark S ((a.frame M).cap x) * (a.frame M).ramp x

def liftMap := (a.frame M).expand (fun p => 1 + mark S p)

lemma liftMap_apply (x : E) :
    a.liftMap M S x = x + a.amount M S x • realPoint a.v := by
  simp only [liftMap, Frame.expand, add_sub_cancel_left, amount]
  rfl

lemma raised (x : Z3) : realPoint (a.raiseV S x) =
    realPoint x + mark S (realPoint x) • realPoint a.v := by
  rw [mark_lattice, raiseV]
  split <;> simp [real_lift]

lemma level_blend (x y : Z3) (t : ℝ) :
    (a.frame M).level (blend (realPoint x) (realPoint y) t) =
      (1-t)*((a.ht x:ℝ)-M)+t*((a.ht y:ℝ)-M) := by
  simp only [frame,blend,ht,realPoint,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Int.cast_mul]
  ring

lemma amount_up {x y : Z3} (h : Adjacent x y) (hx : a.ht x < M) (hy : a.ht y = M)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a.amount M S (blend (realPoint x) (realPoint y) t) = t*mark S (realPoint y) := by
  have hb := a.ht_bound h
  have he := a.forced h (by omega)
  have el : (a.frame M).level (realPoint y) = 0 := by rw [level_real,hy];ring
  have eb : blend (realPoint x) (realPoint y) t =
      realPoint y + (t-1) • (a.frame M).v := by
    rw [he, real_lift]
    change (1-t) • realPoint x + t • (realPoint x+realPoint a.v) =
      realPoint x+realPoint a.v+(t-1) • realPoint a.v
    module
  have ec : (a.frame M).cap (realPoint y) = realPoint y := by
    rw [Frame.cap, el];simp
  rw [amount, eb, Frame.cap_add, ec, Frame.ramp, Frame.move, el]
  rw [show (1:ℝ)+(0+(t-1)) = t by ring, max_eq_right ht.1, mul_comm]

lemma amount_edge (hs : ∀ z ∈ S, a.ht z = M) {x y : Z3}
    (h : Adjacent x y) (hx : a.ht x ≤ M) (hy : a.ht y ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a.amount M S (blend (realPoint x) (realPoint y) t) =
      (1-t)*mark S (realPoint x)+t*mark S (realPoint y) := by
  have zero (z : Z3) (hz : a.ht z < M) : mark S (realPoint z) = 0 := by
    rw [mark_lattice, if_neg (fun hz' => hz.ne (hs z hz'))]
  rcases hx.eq_or_lt with hx | hx
  · rcases hy.eq_or_lt with hy | hy
    · have he := a.level_blend M x y t
      rw [hx,hy] at he
      simp at he
      rw [amount,Frame.cap, Frame.ramp, he]
      simpa using mark_edge S h t ht
    · have h' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
      rw [zero y hy, ← blend_swap, a.amount_up M S (adjacent_swap h) hy hx _ h']
      ring
  · rw [zero x hx]
    rcases hy.eq_or_lt with hy|hy
    · rw [a.amount_up M S h hx hy t ht];ring
    · have h₁ : (a.ht x:ℝ)-M ≤ -1 := by exact_mod_cast (show a.ht x - M ≤ -1 by omega)
      have h₂ : (a.ht y:ℝ)-M ≤ -1 := by exact_mod_cast (show a.ht y - M ≤ -1 by omega)
      have he : 1+(a.frame M).level (blend (realPoint x) (realPoint y) t) ≤ 0 := by
        rw [level_blend]
        linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left h₂ ht.1]
      rw [zero y hy, amount, Frame.ramp, max_eq_left he]
      ring

def edge (x y : Z3) := segment ℝ (realPoint x) (realPoint y)

lemma lift_edge (hs : ∀ z ∈ S, a.ht z = M) {x y : Z3}
    (h : Adjacent x y) (hx : a.ht x ≤ M) (hy : a.ht y ≤ M) :
    a.liftMap M S '' edge x y = edge (a.raiseV S x) (a.raiseV S y) := by
  unfold edge
  rw [segment_eq_image,segment_eq_image,Set.image_image]
  apply Set.image_congr
  intro t ht
  change a.liftMap M S (blend (realPoint x) (realPoint y) t) =
    (1-t) • realPoint (a.raiseV S x) + t • realPoint (a.raiseV S y)
  rw [liftMap_apply, a.amount_edge M S hs h hx hy t ht, raised, raised, blend]
  module

end Axis

lemma next_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    have e : i = Fin.last m ↔ i.val = m := by
      rw [Fin.ext_iff]
      rfl
    simp only [e]
    split_ifs <;> omega

/-- One maximal run of vertices in an extreme plane, away from the root. -/
structure Run {n : ℕ} (w : Fin n → Z3) where
  axis : Axis
  M : ℤ
  bound : ∀ i, axis.ht (w i) ≤ M
  l : ℕ
  r : ℕ
  pos : 0 < l
  wide : l < r
  stop : r < n
  top : ∀ i : Fin n, l ≤ i.val → i.val ≤ r → axis.ht (w i) = M
  before : ∀ i : Fin n, i.val+1=l → axis.ht (w i) < M
  after : ∀ i : Fin n, i.val=r → axis.ht (w (finRotate n i)) < M

lemma exists_run {n : ℕ} {w : Fin n → Z3} (hw : w ∈ polygons n) :
    Nonempty (Run w) := by
  obtain ⟨hn,hinj,hroot,hedge⟩ := hw
  let z : Fin n := ⟨0,by omega⟩
  let u : Fin n := ⟨1,by omega⟩
  have he : w u ≠ 0 := by
    rw [←hroot z rfl]
    exact fun h => (show u ≠ z from fun e => absurd (congrArg Fin.val e) (show (1:ℕ) ≠ 0 by decide)) (hinj h)
  obtain ⟨a,ha⟩ := positive_axis he
  let f := fun i => a.ht (w i)
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) f
    ⟨u,Finset.mem_univ u⟩
  let M := f b
  have hmax : ∀ i, f i ≤ M := fun i => hb i (Finset.mem_univ _)
  have hpos : 0 < M := lt_of_lt_of_le ha (hmax u)
  have first_low (i : Fin n) (hi : i.val=0) : f i < M := by
    simp [f,hroot i hi,Axis.ht,hpos]
  let A := Finset.univ.filter (fun i : Fin n => f i = M)
  have hA : A.Nonempty := ⟨b,by simp [A,M]⟩
  let i := A.min' hA
  have hi : f i = M := (Finset.mem_filter.mp (A.min'_mem hA)).2
  have hl : 0 < i.val := Nat.pos_of_ne_zero (fun e => (first_low i e).ne hi)
  have before (j : Fin n) (hj : j.val+1=i.val) : f j < M := by
    refine lt_of_le_of_ne (hmax j) (fun e => ?_)
    have q : i.val ≤ j.val := Finset.min'_le A j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,e⟩)
    omega
  classical
  let B := Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧
    ∀ k : Fin n, i.val ≤ k.val → k.val ≤ j.val → f k = M)
  have hB : B.Nonempty := by
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,?_⟩⟩
    intro k h₁ h₂
    exact (congrArg f (Fin.ext (le_antisymm h₂ h₁))).trans hi
  let j := B.max' hB
  have hj : i.val ≤ j.val ∧ ∀ k : Fin n, i.val ≤ k.val → k.val ≤ j.val → f k = M :=
    (Finset.mem_filter.mp (B.max'_mem hB)).2
  have after (s : Fin n) (hs : s.val=j.val) : f (finRotate n s) < M := by
    rcases lt_or_ge (s.val+1) n with h|h
    · have hnxt : (finRotate n s).val=s.val+1 := by rw [next_val, if_pos h]
      refine lt_of_le_of_ne (hmax _) (fun e => ?_)
      have hm : finRotate n s ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
        intro k h₁ h₂
        rcases lt_or_ge j.val k.val with hk | hk
        · have eq : k=finRotate n s := Fin.ext (by omega)
          exact eq ▸ e
        · exact hj.2 k h₁ hk
      have le : (finRotate n s).val ≤ j.val := Finset.le_max' B _ hm
      omega
    · apply first_low
      rw [next_val,if_neg (not_lt.mpr h)]
  have wide : i.val < j.val := by
    refine lt_of_le_of_ne hj.1 (fun hij => ?_)
    let k : Fin n := ⟨i.val-1,by omega⟩
    have hk : k.val+1 = i.val := Nat.sub_add_cancel hl
    have nxt : finRotate n k = i := by
      apply Fin.ext
      rw [next_val,if_pos (by omega)]
      exact hk
    have hj' := after i hij
    have hk' := before k hk
    have hki := hedge k
    rw [nxt] at hki
    have hk1 := a.ht_bound hki
    have hk2 := a.ht_bound (adjacent_swap (hedge i))
    change f i ≤ f k + 1 at hk1
    change f i ≤ f (finRotate n i) + 1 at hk2
    have eq1 := a.forced hki (show f i = f k+1 by omega)
    have eq2 := a.forced (adjacent_swap (hedge i)) (show f i = f (finRotate n i)+1 by omega)
    have bad : k = finRotate n i := hinj (add_right_cancel (eq1.symm.trans eq2))
    have hb' := congrArg Fin.val bad
    rw [next_val] at hb'
    split_ifs at hb' <;> omega
  exact ⟨⟨a,M,hmax,i.val,j.val,hl,wide,j.isLt,hj.2,before,after⟩⟩

namespace Run
variable {n : ℕ} {w : Fin n → Z3} (A : Run w)

def selected : Finset Z3 :=
  (Finset.univ.filter fun i : Fin n => A.l ≤ i.val ∧ i.val ≤ A.r).image w

lemma mem_selected (inj : Function.Injective w) (i : Fin n) :
    w i ∈ A.selected ↔ A.l ≤ i.val ∧ i.val ≤ A.r := by
  simp [selected,inj.eq_iff]

lemma selected_top : ∀ z ∈ A.selected, A.axis.ht z = A.M := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact A.top i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2

def up (i : Fin n) := A.axis.raiseV A.selected (w i)

lemma up_if (inj : Function.Injective w) (i : Fin n) :
    A.up i = if A.l ≤ i.val ∧ i.val ≤ A.r then w i + A.axis.v else w i := by
  simp [up,Axis.raiseV,A.mem_selected inj]

/-- Read each retained end vertex twice in the longer polygon. -/
def back (j : Fin (n+2)) : Fin n :=
  ⟨if j.val ≤ A.l then j.val else if j.val ≤ A.r+1 then j.val-1 else j.val-2, by
    have := A.stop
    have := A.wide
    split_ifs <;> omega⟩

lemma back_val (j : Fin (n+2)) :
    (A.back j).val = if j.val ≤ A.l then j.val else if j.val ≤ A.r+1 then j.val-1 else j.val-2 := rfl

def newV (j : Fin (n+2)) :=
  if A.l+1 ≤ j.val ∧ j.val ≤ A.r+1 then w (A.back j) + A.axis.v else w (A.back j)

lemma new_root (rt : ∀ i : Fin n, i.val=0 → w i = 0)
    (j : Fin (n+2)) (hj : j.val=0) : A.newV j = 0 := by
  rw [newV, if_neg (by omega)]
  apply rt
  rw [back_val,if_pos (by omega),hj]

lemma moved_high (j : Fin (n+2)) (hj : A.l+1 ≤ j.val ∧ j.val ≤ A.r+1) :
    A.axis.ht (w (A.back j) + A.axis.v) = A.M + 1 := by
  rw [Axis.ht_v, A.top (A.back j)]
  all_goals rw [back_val]; split_ifs <;> omega

lemma different (j k : Fin (n+2)) (hj : A.l+1 ≤ j.val ∧ j.val ≤ A.r+1) :
    w (A.back j) + A.axis.v ≠ w (A.back k) := by
  intro eq
  have hm := A.moved_high j hj
  rw [eq] at hm
  have := A.bound (A.back k)
  omega

lemma new_injective (inj : Function.Injective w) : Function.Injective A.newV := by
  intro j k h
  have := A.wide
  unfold newV at h
  split_ifs at h with hj hk hk
  · have eq := congrArg Fin.val (inj (add_right_cancel h))
    rw [back_val,back_val] at eq
    apply Fin.ext
    split_ifs at eq <;> omega
  · exact (A.different j k hj h).elim
  · exact (A.different k j hk h.symm).elim
  · have eq := congrArg Fin.val (inj h)
    rw [back_val,back_val] at eq
    apply Fin.ext
    split_ifs at eq <;> omega

/-- The location of the shifted copy of an old vertex. -/
def g (i : Fin n) : Fin (n+2) :=
  ⟨if i.val < A.l then i.val else if i.val ≤ A.r then i.val+1 else i.val+2,
    by split_ifs <;> omega⟩

lemma g_val (i : Fin n) :
    (A.g i).val = if i.val < A.l then i.val else if i.val ≤ A.r then i.val+1 else i.val+2 := rfl

lemma at_g (inj : Function.Injective w) (i : Fin n) :
    A.newV (A.g i) = A.up i := by
  have := A.wide
  have bi : A.back (A.g i) = i := by
    apply Fin.ext
    rw [back_val,g_val]
    split_ifs <;> omega
  have c : A.l+1 ≤ (A.g i).val ∧ (A.g i).val ≤ A.r+1 ↔ A.l ≤ i.val ∧ i.val ≤ A.r := by
    rw [g_val]
    split_ifs <;> omega
  simp only [newV,bi,c,A.up_if inj]

def twice (i : Fin n) : Prop := i.val+1=A.l ∨ i.val=A.r

lemma cover (j : Fin (n+2)) :
    ∃ i : Fin n, j = A.g i ∨ (A.twice i ∧ j = finRotate (n+2) (A.g i)) := by
  have := A.wide
  have := A.pos
  have := A.stop
  by_cases h : j.val = A.l
  · let i : Fin n := ⟨A.l-1,by omega⟩
    have hi : i.val+1=A.l := Nat.sub_add_cancel A.pos
    refine ⟨i,Or.inr ⟨Or.inl hi,Fin.ext ?_⟩⟩
    rw [next_val,g_val]
    split_ifs <;> omega
  by_cases h' : j.val = A.r+2
  · let i : Fin n := ⟨A.r,A.stop⟩
    have hi : i.val=A.r := rfl
    refine ⟨i,Or.inr ⟨Or.inr hi,Fin.ext ?_⟩⟩
    rw [next_val,g_val]
    split_ifs <;> omega
  refine ⟨A.back j,Or.inl (Fin.ext ?_)⟩
  rw [g_val,back_val]
  split_ifs <;> omega

end Run

namespace Run
variable {n : ℕ} {w : Fin n → Z3} (A : Run w)

lemma single_next (i : Fin n) (h : ¬A.twice i) :
    finRotate (n+2) (A.g i) = A.g (finRotate n i) := by
  have := A.wide
  have := A.stop
  have := A.pos
  unfold twice at h
  apply Fin.ext
  simp only [next_val,g_val]
  split_ifs <;> omega

lemma double_next (i : Fin n) (h : A.twice i) :
    finRotate (n+2) (finRotate (n+2) (A.g i)) = A.g (finRotate n i) := by
  have := A.wide
  have := A.stop
  have := A.pos
  apply Fin.ext
  rcases h with h|h <;> simp only [next_val,g_val] <;> split_ifs <;> omega

lemma single_edge (inj : Function.Injective w) (i : Fin n)
    (step : Adjacent (w i) (w (finRotate n i))) (h : ¬A.twice i) :
    Adjacent (A.up i) (A.up (finRotate n i)) := by
  have := A.wide
  have := A.stop
  have := A.pos
  unfold twice at h
  have e : A.l ≤ (finRotate n i).val ∧ (finRotate n i).val ≤ A.r ↔
      A.l ≤ i.val ∧ i.val ≤ A.r := by
    rw [next_val]
    split_ifs <;> omega
  simp only [A.up_if inj, e]
  split
  · exact adjacent_shift step _
  · exact step

def mid (i : Fin n) := A.newV (finRotate (n+2) (A.g i))

lemma double_edge (inj : Function.Injective w) (i : Fin n)
    (step : Adjacent (w i) (w (finRotate n i))) (h : A.twice i) :
    ∃ x, A.mid i = x+A.axis.v ∧
      ((A.up i = x ∧ A.up (finRotate n i) = x+A.axis.v+A.axis.v) ∨
       (A.up (finRotate n i) = x ∧ A.up i = x+A.axis.v+A.axis.v)) := by
  have := A.wide
  have := A.stop
  have := A.pos
  rcases h with h|h
  · have hi : (finRotate n i).val = A.l := by
      rw [next_val,if_pos (by omega),h]
    have hj : (finRotate (n+2) (A.g i)).val = A.l := by
      rw [next_val,g_val,if_pos (show i.val < A.l by omega)]
      split_ifs <;> omega
    have back : A.back (finRotate (n+2) (A.g i)) = finRotate n i := by
      apply Fin.ext
      rw [back_val,hj,if_pos le_rfl,hi]
    have hu := A.top (finRotate n i) (by omega) (by omega)
    have hd := A.before i h
    have hb := A.axis.ht_bound step
    have hw := A.axis.forced step (by omega)
    refine ⟨w i,?_,Or.inl ⟨?_,?_⟩⟩
    · rw [mid,newV,if_neg (by omega),back,hw]
    · rw [A.up_if inj,if_neg (by omega)]
    · rw [A.up_if inj,if_pos (by omega),hw]
  · have hi : ¬ (A.l ≤ (finRotate n i).val ∧ (finRotate n i).val ≤ A.r) := by
      rw [next_val]
      split_ifs <;> omega
    have hj : (finRotate (n+2) (A.g i)).val = A.r+2 := by
      rw [next_val,g_val,if_neg (show ¬ i.val < A.l by omega),if_pos (le_of_eq h)]
      split_ifs <;> omega
    have back : A.back (finRotate (n+2) (A.g i)) = i := by
      apply Fin.ext
      rw [back_val,hj]
      split_ifs <;> omega
    have hu := A.top i (by omega) (by omega)
    have hd := A.after i h
    have hb := A.axis.ht_bound (adjacent_swap step)
    have hw := A.axis.forced (adjacent_swap step) (by omega)
    refine ⟨w (finRotate n i),?_,Or.inr ⟨?_,?_⟩⟩
    · rw [mid,newV,if_neg (by omega),back,hw]
    · rw [A.up_if inj,if_neg hi]
    · rw [A.up_if inj,if_pos (by omega),hw]

lemma two_steps (inj : Function.Injective w) (i : Fin n)
    (step : Adjacent (w i) (w (finRotate n i))) (h : A.twice i) :
    Adjacent (A.up i) (A.mid i) ∧ Adjacent (A.mid i) (A.up (finRotate n i)) := by
  obtain ⟨x,hm,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := A.double_edge inj i step h
  · rw [hm,h₁,h₂]
    exact ⟨A.axis.step _,A.axis.step _⟩
  · rw [hm,h₁,h₂]
    exact ⟨adjacent_swap (A.axis.step _),adjacent_swap (A.axis.step _)⟩

lemma new_polygon (hw : w ∈ polygons n) : A.newV ∈ polygons (n+2) := by
  obtain ⟨hn,inj,h0,steps⟩ := hw
  refine ⟨by omega,A.new_injective inj,A.new_root h0,fun j => ?_⟩
  obtain ⟨i,rfl|⟨h,rfl⟩⟩ := A.cover j
  · rw [A.at_g inj]
    by_cases h : A.twice i
    · exact (A.two_steps inj i (steps i) h).1
    · rw [A.single_next i h,A.at_g inj]
      exact A.single_edge inj i (steps i) h
  · rw [A.double_next i h,A.at_g inj]
    exact (A.two_steps inj i (steps i) h).2

end Run

namespace Axis
variable (a : Axis)

/-- Doubling a vertical edge only introduces a midpoint. -/
lemma subdivide (x : Z3) :
    edge x (x+a.v+a.v) = edge x (x+a.v) ∪ edge (x+a.v) (x+a.v+a.v) := by
  unfold edge
  simp only [real_lift,segment_eq_image]
  ext z
  constructor
  · rintro ⟨t,⟨h0,h1⟩,rfl⟩
    rcases le_total (2*t) 1 with h|h
    · left
      exact ⟨2*t,⟨by linarith,h⟩,by module⟩
    · right
      exact ⟨2*t-1,⟨by linarith,by linarith⟩,by module⟩
  · rintro (⟨t,⟨h0,h1⟩,rfl⟩|⟨t,⟨h0,h1⟩,rfl⟩)
    · exact ⟨t/2,⟨by linarith,by linarith⟩,by module⟩
    · exact ⟨(t+1)/2,⟨by linarith,by linarith⟩,by module⟩

lemma edge_swap (x y : Z3) : edge x y = edge y x :=
  segment_symm ℝ (realPoint x) (realPoint y)

lemma subdivide_down (x : Z3) :
    edge (x+a.v+a.v) x = edge (x+a.v+a.v) (x+a.v) ∪ edge (x+a.v) x := by
  rw [edge_swap, a.subdivide,Set.union_comm,edge_swap x (x+a.v),edge_swap (x+a.v) (x+a.v+a.v)]

end Axis

namespace Run
variable {n : ℕ} {w : Fin n → Z3} (A : Run w)

open Axis

def pathEdge (j : Fin (n+2)) :=
  edge (A.newV j) (A.newV (finRotate (n+2) j))

lemma on_single (inj : Function.Injective w) (i : Fin n) (h : ¬A.twice i) :
    edge (A.up i) (A.up (finRotate n i)) = A.pathEdge (A.g i) := by
  rw [pathEdge,A.single_next i h,A.at_g inj,A.at_g inj]

lemma on_double (inj : Function.Injective w) (i : Fin n)
    (step : Adjacent (w i) (w (finRotate n i))) (h : A.twice i) :
    edge (A.up i) (A.up (finRotate n i)) =
      A.pathEdge (A.g i) ∪ A.pathEdge (finRotate (n+2) (A.g i)) := by
  rw [pathEdge,pathEdge,A.double_next i h,A.at_g inj,A.at_g inj]
  change _ = edge (A.up i) (A.mid i) ∪ edge (A.mid i) (A.up (finRotate n i))
  obtain ⟨x,hm,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := A.double_edge inj i step h
  · rw [hm,h₁,h₂,A.axis.subdivide]
  · rw [hm,h₁,h₂,A.axis.subdivide_down]

lemma curve_up (hw : w ∈ polygons n) :
    (⋃ i, edge (A.up i) (A.up (finRotate n i))) = curve A.newV := by
  obtain ⟨_,inj,_,steps⟩ := hw
  change _ = ⋃ j, A.pathEdge j
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun i => ?_
    by_cases h : A.twice i
    · rw [A.on_double inj i (steps i) h]
      exact Set.union_subset (Set.subset_iUnion _ _) (Set.subset_iUnion _ _)
    · rw [A.on_single inj i h]
      exact Set.subset_iUnion _ _
  · refine Set.iUnion_subset fun j => ?_
    obtain ⟨i,rfl|⟨h,rfl⟩⟩ := A.cover j
    · apply Set.subset_iUnion_of_subset i
      by_cases h : A.twice i
      · rw [A.on_double inj i (steps i) h]
        exact Set.subset_union_left
      · rw [A.on_single inj i h]
    · apply Set.subset_iUnion_of_subset i
      rw [A.on_double inj i (steps i) h]
      exact Set.subset_union_right

lemma image_eq (hw : w ∈ polygons n) :
    A.axis.liftMap A.M A.selected '' curve w = curve A.newV := by
  change A.axis.liftMap _ _ '' (⋃ i, edge (w i) (w (finRotate n i))) = _
  rw [Set.image_iUnion,← A.curve_up hw]
  apply congrArg Set.iUnion
  funext i
  exact A.axis.lift_edge A.M A.selected A.selected_top (hw.2.2.2 i) (A.bound _) (A.bound _)

end Run

/-- Add two edges to a rooted simple polygon in the cubic lattice, preserving knot type. -/
theorem lengthen :
    ∀ (n : ℕ) (w : Fin n → Fin 3 → ℤ), w ∈ polygons n →
      ∀ (m : ℕ) (K : Fin m → Fin 3 → ℤ), HasType w K →
        ∃ w' : Fin (n + 2) → Fin 3 → ℤ, w' ∈ polygons (n + 2) ∧ HasType w' K := by
  intro n w hw m K h
  obtain ⟨A⟩ := exists_run hw
  refine ⟨A.newV,A.new_polygon hw,?_⟩
  unfold HasType
  rw [← A.image_eq hw]
  have t := fun {U} (hu : AmbientIsotopic (curve w) U) =>
    (A.axis.frame A.M).transport (mark A.selected) (mark_cont _) (mark_pos _) hu
  exact Or.imp t t h

end LatticeInsertion
end

#print axioms LatticeInsertion.lengthen
