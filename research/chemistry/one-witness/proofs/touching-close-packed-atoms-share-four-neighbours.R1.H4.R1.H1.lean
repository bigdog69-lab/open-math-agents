import OMAReductions.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1
-- Credit: @bigdog69-lab
/-
The nonpositive branch of the three-contact reduction in PR 377712.
Desk notes 3198862 and 3202093 describe the ten orders of the ring sites.
This independent certificate specializes our R2 stereographic chart and
integer angular-gap checker to the two possible radial ranges.
The code checks a binary cover of the boxes. A leaf uses a cyclic gap sum
above one turn, the number of ring sites or a smaller dihedral word.
The search program is outside the trusted proof. All integer certificates
are reduced by the Lean kernel.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin

/-! The radial corner test in the two-atom proof. -/
namespace CapGeometry

/-- Squared chordal distance at least one in stereographic coordinates.
The scale is s, radial parameters are p and q, c is the cosine of the azimuth gap. -/
def sep (s p q c : ℝ) : Prop :=
  0 ≤ 3*s^2*(p^2+q^2)-s^4-p^2*q^2-8*s^2*p*q*c

theorem sep_swap {s p q c : ℝ} (h : sep s p q c) : sep s q p c := by
  unfold sep at *
  convert h using 1
  ring

theorem endpoint {a b c l x r : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r)
    (hac : 0 ≤ a ∨ 0 ≤ c) (hx : 0 ≤ a*x^2 + b*x + c) :
    0 ≤ a*l^2 + b*l + c ∨ 0 ≤ a*r^2 + b*r + c := by
  rcases hlx.eq_or_lt with h|h
  · left
    rwa [h]
  rcases hxr.eq_or_lt with h'|h'
  · right
    rwa [← h']
  by_cases ha : 0 ≤ a
  · by_contra! hf
    have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr h') hf.1
    have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr h) hf.2
    have h3 := mul_nonneg (sub_nonneg.mpr (hlx.trans hxr)) hx
    have h4 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hlx))
      (mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr (hlx.trans hxr)))
    linarith only [h1,h2,h3,h4]
  · have hc := hac.resolve_left ha
    left
    have hp := lt_of_le_of_lt hl h
    apply nonneg_of_mul_nonneg_right _ hp
    have h1 := mul_nonneg hl hx
    have h2 := mul_nonneg (sub_nonneg.mpr hlx)
      (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (not_le.mp ha).le (mul_nonneg hp.le hl)).trans hc))
    linarith only [h1,h2]

theorem radial {s p q c a b : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (h : sep s p q c) : sep s a q c ∨ sep s b q c := by
  let A := 3*s^2-q^2
  let B := -8*s^2*q*c
  let C := s^2*(3*q^2-s^2)
  have hs (x : ℝ) : sep s x q c ↔ 0 ≤ A*x^2+B*x+C := by
    unfold sep A B C
    rw [show 3*s^2*(x^2+q^2)-s^4-x^2*q^2-8*s^2*x*q*c =
      (3*s^2-q^2)*x^2+(-8*s^2*q*c)*x+s^2*(3*q^2-s^2) by ring]
  have hAC : 0 ≤ A ∨ 0 ≤ C := by
    by_cases e : 0 ≤ A
    · exact Or.inl e
    right
    unfold C
    unfold A at e
    apply mul_nonneg (sq_nonneg _)
    linarith only [e,sq_nonneg s]
  rw [hs a,hs b]
  exact endpoint ha hap hpb hAC ((hs p).mp h)

theorem corners {s p q c a b d e : ℝ}
    (ha : 0 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (hd : 0 ≤ d) (hdq : d ≤ q) (hqe : q ≤ e)
    (h : sep s p q c) :
    (sep s a d c ∨ sep s a e c) ∨ (sep s b d c ∨ sep s b e c) := by
  exact (radial ha hap hpb h).imp
    (fun u => (radial hd hdq hqe (sep_swap u)).imp sep_swap sep_swap)
    (fun u => (radial hd hdq hqe (sep_swap u)).imp sep_swap sep_swap)
end CapGeometry

namespace CapGeometry
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Frame := OrthonormalBasis (Fin 3) ℝ Space

theorem axis (w : Space) (hw : ‖w‖ = 1) : ∃ b : Frame, b 0 = w := by
  let a : Fin 3 → Space := fun _ => w
  let s : Set (Fin 3) := {0}
  have hs : Orthonormal ℝ (s.domRestrict a) := by
    constructor
    · intro t
      exact hw
    · intro i j hij
      exfalso
      exact hij (Subtype.ext ((Set.mem_singleton_iff.mp i.property).trans
        (Set.mem_singleton_iff.mp j.property).symm))
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace hs
  exact ⟨b,hb 0 (by simp [s])⟩

theorem coords (b : Frame) (x y : Space) :
    ⟪x,y⟫ = ⟪x,b 0⟫*⟪y,b 0⟫ + ⟪x,b 1⟫*⟪y,b 1⟫ + ⟪x,b 2⟫*⟪y,b 2⟫ := by
  have h := b.sum_inner_mul_inner x y
  rw [Fin.sum_univ_three, real_inner_comm y (b 0), real_inner_comm y (b 1),
    real_inner_comm y (b 2)] at h
  exact h.symm

/-- An exact stereographic chart with a well-defined choice at the north pole. -/
theorem chart (b : Frame) {x : Space} (hx : ⟪x,x⟫ = 1) (h : -1 < ⟪x,b 0⟫)
    {s : ℝ} (hs : 0 < s) :
    ∃ p t : ℝ, 0 ≤ p ∧ -Real.pi < t ∧ t ≤ Real.pi ∧
      (s^2+p^2)*⟪x,b 0⟫ = s^2-p^2 ∧
      (s^2+p^2)*⟪x,b 1⟫ = 2*s*p*Real.cos t ∧
      (s^2+p^2)*⟪x,b 2⟫ = 2*s*p*Real.sin t := by
  let z : ℂ := ⟨⟪x,b 1⟫, ⟪x,b 2⟫⟩
  let a := ⟪x,b 0⟫
  have hh : a^2 + ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change ⟪x,b 0⟫^2+(⟪x,b 1⟫*⟪x,b 1⟫+⟪x,b 2⟫*⟪x,b 2⟫) = 1
    linarith only [coords b x x,hx]
  have ha : 0 < 1+a := by unfold a; linarith only [h]
  let p := s*‖z‖/(1+a)
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hs.le (norm_nonneg _)) ha.le
  have e : (s^2+p^2)*(1+a) = 2*s^2 := by
    unfold p
    field_simp
    linear_combination hh
  have m : (s^2+p^2)*‖z‖ = 2*s*p := by
    unfold p
    field_simp
    linear_combination ‖z‖ * hh
  refine ⟨p,z.arg,hp,Complex.neg_pi_lt_arg _,Complex.arg_le_pi _,?_,?_,?_⟩
  · change (s^2+p^2)*a = s^2-p^2
    linarith only [e]
  · change (s^2+p^2)*z.re = 2*s*p*Real.cos z.arg
    rw [← Complex.norm_mul_cos_arg z,← mul_assoc,m]
  · change (s^2+p^2)*z.im = 2*s*p*Real.sin z.arg
    rw [← Complex.norm_mul_sin_arg z,← mul_assoc,m]

theorem separation (b : Frame) {x y : Space} {s p q t u : ℝ}
    (h : 2*⟪x,y⟫ ≤ 1)
    (a : (s^2+p^2)*⟪x,b 0⟫ = s^2-p^2)
    (c : (s^2+p^2)*⟪x,b 1⟫ = 2*s*p*Real.cos t)
    (d : (s^2+p^2)*⟪x,b 2⟫ = 2*s*p*Real.sin t)
    (a' : (s^2+q^2)*⟪y,b 0⟫ = s^2-q^2)
    (c' : (s^2+q^2)*⟪y,b 1⟫ = 2*s*q*Real.cos u)
    (d' : (s^2+q^2)*⟪y,b 2⟫ = 2*s*q*Real.sin u) :
    sep s p q (Real.cos (t-u)) := by
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (s^2+p^2)*(s^2+q^2) by positivity)
  rw [coords b x y] at hh
  have t0 := congrArg₂ (fun (i j : ℝ) => i*j) a a'
  have t1 := congrArg₂ (fun (i j : ℝ) => i*j) c c'
  have t2 := congrArg₂ (fun (i j : ℝ) => i*j) d d'
  unfold sep
  rw [Real.cos_sub]
  linarith only [hh,t0,t1,t2]

end CapGeometry

/-! Transfer both conditions of drdedge's R2 to the closed radial boxes. -/
namespace CapGeometry
open scoped RealInnerProductSpace

theorem radial_bound {x p a : ℝ} (h : -a ≤ x)
    (hp : (1024^2+p^2)*x = 1024^2-p^2) :
    (1-a)*p^2 ≤ (1+a)*1024^2 := by
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 1024^2+p^2 by positivity)
  linarith only [hm,hp]

theorem toChart {n : ℕ} (w : Space) (hw : ‖w‖ = 1) (u : Fin n → Space)
    (hu : ∀ i, ⟪u i,u i⟫ = 1)
    (ht : ∀ i, -1 < ⟪u i,w⟫)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1) :
    ∃ p t : Fin n → ℝ,
      (∀ i, 0 ≤ p i ∧ -Real.pi < t i ∧ t i ≤ Real.pi ∧
        (1024^2+(p i)^2)*⟪u i,w⟫ = 1024^2-(p i)^2) ∧
      (∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) := by
  obtain ⟨b,hb⟩ := axis w hw
  have h (i) : -1 < ⟪u i,b 0⟫ := hb.symm ▸ ht i
  choose p t hp hd he h0 h1 h2 using
    fun i => chart b (hu i) (h i) (show (0:ℝ) < 1024 by norm_num)
  refine ⟨p,t,fun i => ⟨hp i,hd i,he i,?_⟩,?_⟩
  · rw [← hb]
    exact h0 i
  intro i j ij
  exact separation b (hc i j ij) (h0 i) (h1 i) (h2 i) (h0 j) (h1 j) (h2 j)

theorem norm_from_one {w : Space} (h : ⟪w,w⟫ = 1) : ‖w‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg w]

end CapGeometry

/-! A lower approximation of (1 + cos θ)/2 by natural-number arithmetic.
The full turn is 2^17 ticks, with 48 fractional bits of precision. -/
namespace CapGeometry

def step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656

def start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)

def bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592

noncomputable def tick : ℝ := 2 * Real.pi / 131072

theorem tick_pos : 0 < tick := by unfold tick; positivity

theorem step_correct {z : ℝ} {w : ℕ}
    (h : 2*(w:ℝ) ≤ 281474976710656*(1+Real.cos z)) :
    2*(step w : ℝ) ≤ 281474976710656*(1+Real.cos (2*z)) := by
  by_cases hw : 281474976710656 ≤ 2*w
  · have h0 : (0:ℝ) ≤ 2*(w:ℝ)-281474976710656 := by
      apply sub_nonneg.mpr
      exact_mod_cast hw
    have h1 : 2*(w:ℝ)-281474976710656 ≤ 281474976710656 * Real.cos z := by
      linarith only [h]
    have h2 := pow_le_pow_left₀ h0 h1 2
    have h3 := Nat.cast_div_le (α := ℝ) (m := (2*w-281474976710656)^2)
      (n := 281474976710656)
    unfold step
    apply le_trans (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2))
    rw [Nat.cast_pow, Nat.cast_sub hw, Real.cos_two_mul]
    push_cast
    linarith only [h2]
  · have hz : step w = 0 := by
      simp [step,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hw)]
    rw [hz,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (by linarith only [Real.neg_one_le_cos (2*z)])

theorem iterate_correct (i : ℕ) {z : ℝ} {w : ℕ}
    (h : 2*(w:ℝ) ≤ 281474976710656*(1+Real.cos z)) :
    2*((step^[i] w : ℕ) : ℝ) ≤ 281474976710656*(1+Real.cos (2^i*z)) := by
  induction i with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact step_correct ih

theorem start_correct (k : ℕ) :
    2*(start k : ℝ) ≤ 281474976710656*(1+Real.cos (k*tick/1024)) := by
  by_cases hw : 986961*k^2 / 6400000 + 1 ≤ 281474976710656
  · have hdiv : (986961:ℝ)*k^2 < 6400000*((↑(986961*k^2 / 6400000 : ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ (986961*k^2) (by decide : 0<6400000)
    have hpi : Real.pi^2 ≤ 986961/100000 := by
      nlinarith only [Real.pi_lt_d6,Real.pi_pos]
    have hmul := mul_le_mul_of_nonneg_left hpi (sq_nonneg (k:ℝ))
    have hcos := Real.one_sub_sq_div_two_le_cos (x := k*tick/1024)
    unfold start
    rw [Nat.cast_sub hw,Nat.cast_add,Nat.cast_one]
    norm_num only [Nat.cast_ofNat]
    unfold tick at *
    linarith only [hcos,hmul,hdiv]
  · rw [start,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hw),Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (by linarith only [Real.neg_one_le_cos (k*tick/1024)])

theorem bound_correct {k : ℕ} {t : ℝ}
    (h : Real.cos ((k:ℝ)*tick) - Real.cos t ≤ tick) :
    2*(bound k : ℝ) ≤ 281474976710656*(1+Real.cos t) := by
  have hc := iterate_correct 10 (start_correct k)
  rw [show (2:ℝ)^10 * (k*tick/1024) = k*tick by ring] at hc
  have ht : tick ≤ (8:ℝ)/131072 := by
    unfold tick
    linarith only [Real.pi_lt_four]
  unfold bound
  by_cases hw : 8589934592 ≤ step^[10] (start k)
  · rw [Nat.cast_sub hw]
    norm_num only [Nat.cast_ofNat]
    linarith only [hc,h,ht]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hw),Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (by linarith only [Real.neg_one_le_cos t])

end CapGeometry

namespace CapGeometry

noncomputable def cell (u : ℝ) : ℕ := ⌊(Real.pi-u)/tick⌋₊

def arc (a b : ℕ) : ℕ := min ((b-a)+(a-b)) (131072-((b-a)+(a-b)))

theorem cell_mem {u : ℝ} (hu : -Real.pi < u) (hv : u ≤ Real.pi) :
    cell u < 131072 ∧ cell u * tick ≤ Real.pi-u ∧ Real.pi-u < ((cell u:ℝ)+1)*tick := by
  have hn := div_nonneg (sub_nonneg.mpr hv) tick_pos.le
  refine ⟨(Nat.floor_lt hn).mpr ?_, (le_div_iff₀ tick_pos).mp (Nat.floor_le hn),
    (div_lt_iff₀ tick_pos).mp (Nat.lt_floor_add_one _)⟩
  rw [div_lt_iff₀ tick_pos,tick,Nat.cast_ofNat]
  linarith only [hu]

theorem arc_cos {a b : ℕ} (hab : a ≤ b) (hb : b < 131072) :
    Real.cos ((arc a b : ℝ)*tick) = Real.cos (((b:ℝ)-a)*tick) := by
  unfold arc
  rw [Nat.sub_eq_zero_of_le hab,Nat.add_zero]
  rcases le_total (b-a) (131072-(b-a)) with h|h
  · rw [min_eq_left h,Nat.cast_sub hab]
  rw [min_eq_right h,Nat.cast_sub ((Nat.sub_le b a).trans hb.le),Nat.cast_sub hab,
    Nat.cast_ofNat]
  rw [show (131072-((b:ℝ)-a))*tick = 2*Real.pi-((b:ℝ)-a)*tick by unfold tick; ring,
    Real.cos_two_pi_sub]

theorem arc_dist_ordered {t u : ℝ} (ht : -Real.pi < t ∧ t ≤ Real.pi)
    (hu : -Real.pi < u ∧ u ≤ Real.pi) (h : cell t ≤ cell u) :
    Real.cos ((arc (cell t) (cell u) : ℝ)*tick) - Real.cos (t-u) ≤ tick := by
  obtain ⟨_,ht1,ht2⟩ := cell_mem ht.1 ht.2
  obtain ⟨hb,hu1,hu2⟩ := cell_mem hu.1 hu.2
  rw [arc_cos h hb]
  apply (le_abs_self _).trans
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [abs_le]
  constructor <;> linarith only [ht1,ht2,hu1,hu2]

theorem angle_correct {t u : ℝ} (ht : -Real.pi < t ∧ t ≤ Real.pi)
    (hu : -Real.pi < u ∧ u ≤ Real.pi) :
    2*(bound (arc (cell t) (cell u)) : ℝ) ≤ 281474976710656*(1+Real.cos (t-u)) := by
  apply bound_correct
  rcases le_total (cell t) (cell u) with h|h
  · exact arc_dist_ordered ht hu h
  rw [show arc (cell t) (cell u) = arc (cell u) (cell t) by unfold arc; rw [add_comm],
    ← Real.cos_neg (t-u),neg_sub]
  exact arc_dist_ordered hu ht h

/-- Test one corner by integer arithmetic. -/
def allowed (x y c : ℕ) : Prop :=
  281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
    281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)

def boxes (x y a b : ℕ) : Prop :=
  let c := bound (arc a b)
  (allowed x y c ∨ allowed x (y+1) c) ∨ (allowed (x+1) y c ∨ allowed (x+1) (y+1) c)

theorem allowed_of_sep {x y w : ℕ} {c : ℝ}
    (h : 2*(w:ℝ) ≤ 281474976710656*(1+c)) (hxy : sep 1024 x y c) :
    allowed x y w := by
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ (x:ℝ)*y by positivity)
  unfold sep at hxy
  unfold allowed
  have hi : (281474976710656:ℝ)*(1024^4+(x:ℝ)^2*(y:ℝ)^2)+16*1024^2*x*y*w ≤
      281474976710656*(3*1024^2*((x:ℝ)^2+(y:ℝ)^2)+8*1024^2*x*y) := by
    linarith only [hmul,hxy]
  exact_mod_cast hi

theorem boxes_of_sep {t u p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : -Real.pi < t ∧ t ≤ Real.pi) (hu : -Real.pi < u ∧ u ≤ Real.pi)
    (hs : sep 1024 p q (Real.cos (t-u))) :
    boxes ⌊p⌋₊ ⌊q⌋₊ (cell t) (cell u) := by
  have hi (x : ℝ) : x ≤ ((⌊x⌋₊+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one x).le
  have h := corners (Nat.cast_nonneg _) (Nat.floor_le hp) (hi p)
    (Nat.cast_nonneg _) (Nat.floor_le hq) (hi q) hs
  have ha := angle_correct ht hu
  exact h.imp (Or.imp (allowed_of_sep ha) (allowed_of_sep ha))
    (Or.imp (allowed_of_sep ha) (allowed_of_sep ha))

end CapGeometry

/-! A counterexample to either spherical assertion gives an integer configuration. -/
namespace CapGeometry
open scoped RealInnerProductSpace

def fits {n : ℕ} (maximum : ℕ) (x a : Fin n → ℕ) : Prop :=
  (∀ i, x i < maximum ∧ a i < 131072) ∧ (∀ i j, i ≠ j → boxes (x i) (x j) (a i) (a j))

theorem round_fits {n maximum : ℕ} (p t : Fin n → ℝ)
    (h : ∀ i, 0 ≤ p i ∧ p i < maximum ∧ -Real.pi < t i ∧ t i ≤ Real.pi)
    (s : ∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) :
    fits maximum (fun i => ⌊p i⌋₊) (fun i => cell (t i)) :=
  ⟨fun i => ⟨(Nat.floor_lt (h i).1).mpr (h i).2.1,
    (cell_mem (h i).2.2.1 (h i).2.2.2).1⟩,fun i j hij =>
    boxes_of_sep (h i).1 (h j).1 (h i).2.2 (h j).2.2 (s i j hij)⟩

end CapGeometry

/-! One may start the circle anywhere and read it in either direction.
The endpoints 0 and 131072 may occur together when cutting through tied angles. -/
namespace CapGeometry

def ordered {n : ℕ} (a : Fin n → ℕ) : Prop :=
  Monotone a ∧ ∀ i, a i ≤ 131072

def roll {n : ℕ} (p i : Fin n) : Fin n :=
  ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩

theorem roll_injective {n : ℕ} (p : Fin n) : Function.Injective (roll p) := by
  intro i j eq
  have e := congrArg Fin.val eq
  simp only [roll] at e
  split at e <;> split at e <;> omega

def spin {n : ℕ} (p : Fin n) (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  a (roll p i) + (if p.val+i.val < n then 0 else 131072) - a p

theorem spin_range {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p i : Fin n) :
    spin p a i ≤ 131072 := by
  have h := ha.2 (roll p i)
  unfold spin
  split
  · omega
  · have h0 : roll p i ≤ p := by
      show (roll p i).val ≤ p.val
      simp only [roll]
      split <;> omega
    have h1 := ha.1 h0
    omega

theorem spin_ordered {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p : Fin n) :
    ordered (spin p a) := by
  refine ⟨?_,spin_range ha p⟩
  intro i j h
  have h1 := ha.2 (roll p i)
  have h2 : ∀ (_ : roll p i ≤ roll p j), a (roll p i) ≤ a (roll p j) := fun he => ha.1 he
  unfold spin
  split <;> split
  · have h' : roll p i ≤ roll p j := by
      show (roll p i).val ≤ (roll p j).val
      simp only [roll]
      split_ifs
      omega
    have := h2 h'
    omega
  · omega
  · omega
  · have h' : roll p i ≤ roll p j := by
      show (roll p i).val ≤ (roll p j).val
      simp only [roll]
      split_ifs
      omega
    have := h2 h'
    omega

theorem arc_le_aux {x y : ℕ} (h : x ≤ y) :
    arc x y = min (y-x) (131072-(y-x)) := by
  rw [arc,Nat.sub_eq_zero_of_le h,Nat.add_zero]

theorem arc_symm (x y : ℕ) : arc x y = arc y x := by
  unfold arc
  rw [add_comm (y-x)]

theorem arc_diff {x y u v : ℕ} (h : u+y=v+x) : arc u v = arc x y := by
  unfold arc
  rw [show v-u=y-x by omega,show u-v=x-y by omega]

theorem arc_cross {x y z : ℕ} (hy : y ≤ z) (hz : z ≤ x) (hx : x ≤ 131072) :
    arc (x+0-z) (y+131072-z) = arc x y := by
  rw [arc_le_aux (by omega : x+0-z ≤ y+131072-z),arc_symm x y,arc_le_aux (hy.trans hz)]
  rw [show y+131072-z-(x+0-z)=131072-(x-y) by omega, min_comm, Nat.sub_sub_self (by omega)]

theorem arc_spin {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p i j : Fin n) :
    arc (spin p a i) (spin p a j) = arc (a (roll p i)) (a (roll p j)) := by
  have hi := ha.2 (roll p i)
  have hj := ha.2 (roll p j)
  have hp := ha.2 p
  have high (k : Fin n) (h : p.val + k.val < n) : a p ≤ a (roll p k) := by
    apply ha.1
    show p.val ≤ (roll p k).val
    simp only [roll,if_pos h]
    omega
  have low (k : Fin n) (h : ¬p.val + k.val < n) : a (roll p k) ≤ a p := by
    apply ha.1
    show (roll p k).val ≤ p.val
    simp only [roll,if_neg h]
    omega
  unfold spin
  split <;> split
  · have := high i (by assumption)
    have := high j (by assumption)
    apply arc_diff
    omega
  · exact arc_cross (low j (by assumption)) (high i (by assumption)) hi
  · have h := arc_cross (low i (by assumption)) (high j (by assumption)) hj
    exact ((arc_symm _ _).trans h).trans (arc_symm _ _)
  · apply arc_diff
    omega

theorem reverse_ordered {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) :
    ordered (fun i : Fin n => 131072 - a i.rev) := by
  refine ⟨?_,fun _ => Nat.sub_le _ _⟩
  intro i j hij
  exact Nat.sub_le_sub_left (ha.1 (Fin.rev_le_rev.mpr hij)) _

theorem arc_reverse {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (i j : Fin n) :
    arc (131072-a i.rev) (131072-a j.rev) = arc (a i.rev) (a j.rev) := by
  have := ha.2 i.rev
  have := ha.2 j.rev
  rw [arc_symm (a i.rev)]
  apply arc_diff
  omega

/-- Minimize any integer score among cyclic shifts, reversals and choices of tie order. -/
theorem choose_order {n B : ℕ} {x a : Fin n → ℕ} (h : fits B x a)
    (score : (Fin n → ℕ) → ℕ) :
    ∃ (σ : Fin n → Fin n) (b : Fin n → ℕ), Function.Injective σ ∧ ordered b ∧
      (∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) ∧
      (∀ p : Fin n, score (x ∘ σ) ≤ score ((x ∘ σ) ∘ roll p) ∧
        score (x ∘ σ) ≤ score (fun i => (x ∘ σ) (roll p i.rev))) := by
  classical
  let P := fun v : ℕ => ∃ (σ : Fin n → Fin n) (b : Fin n → ℕ),
    Function.Injective σ ∧ ordered b ∧
    (∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) ∧ score (x ∘ σ) = v
  have init : ∃ v, P v := by
    let σ := Tuple.sort a
    exact ⟨_,σ,a ∘ σ,σ.injective,⟨Tuple.monotone_sort a,fun i => (h.1 (σ i)).2.le⟩,
      fun i j => rfl,rfl⟩
  obtain ⟨σ,b,hσ,hb,hc,hm⟩ := Nat.find_spec init
  refine ⟨σ,b,hσ,hb,hc,fun p => ?_⟩
  rw [hm]
  have hr (i j : Fin n) :
      arc (spin p b i) (spin p b j) = arc (a (σ (roll p i))) (a (σ (roll p j))) :=
    (arc_spin hb p i j).trans (hc _ _)
  constructor
  · exact Nat.find_min' init ⟨σ ∘ roll p,spin p b,hσ.comp (roll_injective p),
      spin_ordered hb p,hr,rfl⟩
  · have hrev : Function.Injective (fun i : Fin n => i.rev) := Fin.revPerm.injective
    exact Nat.find_min' init ⟨fun i => σ (roll p i.rev),fun i => 131072-spin p b i.rev,
      (hσ.comp (roll_injective p)).comp hrev,reverse_ordered (spin_ordered hb p),
      fun i j => (arc_reverse (spin_ordered hb p) i j).trans (hr _ _),rfl⟩

end CapGeometry

/-! Use the worst of the four corners on every interval containing a given radial cell.
A gap k can be certified by ruling out k−1, including at the polar endpoint. -/
namespace CapGeometry

theorem bound_decreasing : Antitone bound := by
  have hs : Monotone step := by
    intro a b h
    exact Nat.div_le_div_right (Nat.pow_le_pow_left
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h) _) 2)
  have h0 : Antitone start := by
    intro a b h
    apply Nat.sub_le_sub_left
    exact Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) _
  intro a b h
  exact Nat.sub_le_sub_right ((hs.iterate 10) (h0 h)) _

theorem sep_of_allowed {x y w : ℕ} (h : allowed x y w) :
    sep 1024 x y (2*(w:ℝ)/281474976710656-1) := by
  unfold allowed at h
  have hi : (281474976710656:ℝ)*(1024^4+(x:ℝ)^2*(y:ℝ)^2)+16*1024^2*x*y*w ≤
      281474976710656*(3*1024^2*((x:ℝ)^2+(y:ℝ)^2)+8*1024^2*x*y) := by
    exact_mod_cast h
  unfold sep
  linarith only [hi]

theorem window {x y l r s t w v : ℕ} (h : allowed x y w)
    (hl : l ≤ x) (hr : x ≤ r) (hs : s ≤ y) (ht : y ≤ t) (hv : v ≤ w) :
    (allowed l s v ∨ allowed l t v) ∨ (allowed r s v ∨ allowed r t v) := by
  have ha : allowed x y v := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _).trans h
  have h1 := corners (Nat.cast_nonneg l) (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hr)
    (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) (Nat.cast_le.mpr ht) (sep_of_allowed ha)
  have h2 : 2*(v:ℝ) ≤ 281474976710656*(1+(2*(v:ℝ)/281474976710656-1)) := by
    linarith
  exact h1.imp (Or.imp (allowed_of_sep h2) (allowed_of_sep h2))
    (Or.imp (allowed_of_sep h2) (allowed_of_sep h2))

def certify (l r s t k : ℕ) : Prop :=
  k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
    (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))

theorem certified_gap {x y a b l r s t k : ℕ} (h : boxes x y a b)
    (hl : l ≤ x) (hr : x < r) (hs : s ≤ y) (ht : y < t)
    (hc : certify l r s t k) : k ≤ arc a b := by
  by_contra! halt
  have hv := bound_decreasing (Nat.le_sub_one_of_lt halt)
  apply hc.resolve_left (by omega)
  rcases h with (h|h)|(h|h)
  · exact window h hl hr.le hs ht.le hv
  · exact window h hl hr.le (by omega) ht hv
  · exact window h (by omega) hr hs ht.le hv
  · exact window h (by omega) hr (by omega) ht hv

end CapGeometry

namespace CapGeometry

def directed {n : ℕ} (x b : Fin n → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)

theorem arc_le {n : ℕ} {b : Fin n → ℕ} (hb : ordered b) (i j : Fin n) :
    b i + arc (b i) (b j) ≤ b j + (if j < i then 131072 else 0) := by
  unfold arc
  split
  · rename_i h
    have h1 := hb.1 h.le
    have h2 := hb.2 i
    have h3 := min_le_right ((b j - b i) + (b i - b j))
      (131072-((b j - b i) + (b i - b j)))
    omega
  · rename_i h
    have h1 := hb.1 (le_of_not_gt h)
    have h2 := min_le_left ((b j-b i)+(b i-b j)) (131072-((b j-b i)+(b i-b j)))
    omega

theorem get_directed {n B : ℕ} {x a : Fin n → ℕ} (h : fits B x a)
    {σ : Fin n → Fin n} {b : Fin n → ℕ} (hσ : Function.Injective σ) (hb : ordered b)
    (hc : ∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) :
    directed (x ∘ σ) b := by
  intro i j hij l r s t k _ _ _ hl hr hs ht hv
  have h1 := certified_gap (h.2 (σ i) (σ j) (hσ.ne hij)) hl hr hs ht hv
  rw [← hc] at h1
  exact (Nat.add_le_add_left h1 _).trans (arc_le hb i j)

end CapGeometry

namespace CapGeometry
open scoped RealInnerProductSpace

/-- Enumerating the eleven sites and transporting the marked subset across any further ordering. -/
theorem enumerate_sites {S : Set Space} {u : Space} (n : S.ncard = 11)
    (m : {x ∈ S | ⟪x,u⟫ = 1/2}.ncard = 3) :
    ∃ g : Fin 11 → Space, Function.Injective g ∧ (∀ i, g i ∈ S) ∧
      ∀ σ : Fin 11 → Fin 11, Function.Injective σ →
      ∀ Q : Fin 11 → Prop, ∀ [DecidablePred Q],
        (∀ i, Q i ↔ ⟪g (σ i),u⟫ = 1/2) → (Finset.univ.filter Q).card = 3 := by
  classical
  have fs := Set.finite_of_ncard_pos (show 0 < S.ncard by omega)
  let := fs.fintype
  have size : Fintype.card S = 11 := by rw [Set.fintypeCard_eq_ncard,n]
  let e := (Fintype.equivFinOfCardEq size).symm
  let g (i : Fin 11) : Space := e i
  have ig : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨g,ig,fun i => (e i).property,?_⟩
  intro σ hσ Q _ he
  have image : (g ∘ σ) '' (↑(Finset.univ.filter Q) : Set (Fin 11)) =
      {x ∈ S | ⟪x,u⟫ = 1/2} := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(e (σ i)).property,(he i).mp (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨hx,h⟩
      obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
      obtain ⟨i,hi⟩ := Finite.surjective_of_injective hσ j
      have eg : g (σ i) = x := by rw [hi]; exact congrArg Subtype.val hj
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,(he i).mpr (by rw [eg]; exact h)⟩,eg⟩
  rw [← image,Set.ncard_image_of_injective _ (ig.comp hσ),Set.ncard_coe_finset] at m
  exact m

theorem top_ring {u y : Space} {p : ℝ} (hp : 0 ≤ p)
    (eq : (1024^2+p^2)*⟪y,-u⟫ = 1024^2-p^2)
    (m : ⟪y,u⟫ = 1/2) : ⌊p⌋₊ = 1773 := by
  rw [inner_neg_right,m] at eq
  have l : (1773 : ℝ) ≤ p := by nlinarith
  have r : p < (1774 : ℝ) := by nlinarith
  exact (Nat.floor_eq_iff hp).mpr ⟨by norm_num; exact l,by norm_num; exact r⟩

end CapGeometry

/-! A box is a list of one-byte interval identifiers packed in a natural number.
The only mutation needed in the verifier is replacing one identifier. -/
namespace RingsCheck

def byteAt (w i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight w (Nat.mul 8 i)) 255

def replaceAt (w i y : ℕ) : ℕ :=
  let s := Nat.mul 8 i
  Nat.add (Nat.sub w (Nat.shiftLeft (byteAt w i) s)) (Nat.shiftLeft y s)

theorem byteAt_eq (w i : ℕ) : byteAt w i = w / 256^i % 256 := by
  change ((w >>> (8*i)) &&& (2^8-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem replaceAt_eq (w i y : ℕ) :
    replaceAt w i y = w % (256^i) + (y + (w / 256^i / 256)*256) * 256^i := by
  change w - (byteAt w i <<< (8*i)) + (y <<< (8*i)) = _
  rw [byteAt_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul]
  change w - (w / 256^i % 256)*256^i + y*256^i = _
  have hw : w = w % 256^i + ((w / 256^i % 256) + (w / 256^i / 256)*256)*256^i := by
    rw [Nat.mod_add_div',Nat.mod_add_div']
  have he : w - (w / 256^i % 256)*256^i =
      w % 256^i + (w / 256^i / 256)*256 * 256^i := by
    rw [add_mul] at hw
    omega
  rw [he]
  ring

theorem replace_div (w i y : ℕ) :
    replaceAt w i y / 256^i = y + (w / 256^i / 256)*256 := by
  have h : 0 < 256^i := by positivity
  rw [replaceAt_eq,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt (Nat.mod_lt _ h),zero_add]

theorem value_eq (w i y : ℕ) (hy : y < 256) :
    byteAt (replaceAt w i y) i = y := by
  rw [byteAt_eq,replace_div,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]

theorem value_ne (w i y j : ℕ) (hy : y < 256) (hne : j ≠ i) :
    byteAt (replaceAt w i y) j = byteAt w j := by
  rw [byteAt_eq,byteAt_eq]
  rcases lt_or_gt_of_ne hne with h|h
  · have hm : replaceAt w i y % 256^i = w % 256^i := by
      rw [replaceAt_eq,Nat.add_mul_mod_self_right,Nat.mod_mod]
    have hd : 256^j * 256 ∣ 256^i := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ h
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self w,
        ← Nat.mod_mod_of_dvd _ hd,hm,Nat.mod_mod_of_dvd _ hd]
  · have hm : replaceAt w i y / 256^(i+1) = w / 256^(i+1) := by
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul w,replace_div,
        Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
      rw [Nat.div_eq_of_lt hy,zero_add]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    rw [hk,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul w,hm]

end RingsCheck

namespace RingsCheck

def step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656

def start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)

def bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592

def allowed (x y c : ℕ) : Prop :=
  281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
    281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)

def certify (l r s t k : ℕ) : Prop :=
  k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
    (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))

def roll {n : ℕ} (p i : Fin n) : Fin n :=
  ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩

def ordered {n : ℕ} (a : Fin n → ℕ) : Prop :=
  Monotone a ∧ ∀ i, a i ≤ 131072

def directed {n : ℕ} (x b : Fin n → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)

def root {n : ℕ} (cap quota : ℕ) (score : (Fin n → ℕ) → ℕ) (x b : Fin n → ℕ) : Prop :=
  (∀ i, x i < cap) ∧ (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ quota ∧
  (∀ p : Fin n, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) ∧
  ordered b ∧ directed x b

def label (threshold p : ℕ) : ℕ :=
  if p < threshold then 0 else 1

def score {n : ℕ} (threshold : ℕ) (x : Fin n → ℕ) : ℕ :=
  (List.ofFn (fun i => label threshold (x i))).foldl (fun b c => 4*b+c) 0

structure Config where
  cap : ℕ
  quota : ℕ
  threshold : ℕ
  lower : ℕ
  upper : ℕ

def value {n : ℕ} (C : Config) (x : Fin n → ℕ) : ℕ :=
  score C.threshold x / 4^(n-4)

def candidate {n : ℕ} (C : Config) (x b : Fin n → ℕ) : Prop :=
  root C.cap C.quota (score C.threshold) x b ∧
  (∀ i, x i < 1025 ∨ 1773 ≤ x i) ∧
  C.quota ≤ (Finset.univ.filter (fun i => 1162 ≤ x i)).card

structure Table where
  width : ℕ
  starts : ℕ
  stops : ℕ
  children : ℕ
  gaps : ℕ

def low (A : Table) (u : ℕ) := Nat.land (Nat.shiftRight A.starts (Nat.mul 12 u)) 4095

def high (A : Table) (u : ℕ) := Nat.land (Nat.shiftRight A.stops (Nat.mul 12 u)) 4095

def leftId (A : Table) (u : ℕ) := byteAt A.children (Nat.mul 2 u)

def rightId (A : Table) (u : ℕ) := byteAt A.children (Nat.add (Nat.mul 2 u) 1)

def weight (A : Table) (u v : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight A.gaps (Nat.mul 17 (Nat.add (Nat.mul A.width u) v))) 131071

def validChild (A : Table) (u : ℕ) : Prop :=
  high A u ≤ 2269 ∧ leftId A u < A.width ∧ rightId A u < A.width ∧
    low A (leftId A u) ≤ low A u ∧ (low A (rightId A u) ≤ high A (leftId A u) ∨
      (1025 ≤ high A (leftId A u) ∧ low A (rightId A u) ≤ 1773)) ∧
      high A u ≤ high A (rightId A u)

def approved (A : Table) (u v : ℕ) : Prop :=
  certify (low A u) (high A u) (low A v) (high A v) (weight A u v)

def valid (A : Table) : Prop :=
  0 < A.width ∧ A.width ≤ 256 ∧ low A 0 = 0 ∧
    (∀ u, u < A.width → validChild A u) ∧
      ∀ u, u < A.width → ∀ v, v < A.width → approved A u v

def inside {n : ℕ} (A : Table) (x : Fin n → ℕ) (w : ℕ) : Prop :=
  ∀ i : Fin n, byteAt w i.val < A.width ∧
    low A (byteAt w i.val) ≤ x i ∧ x i < high A (byteAt w i.val)

def safe (n : ℕ) (A : Table) (C : Config) (w : ℕ) : Prop :=
  ∀ x b : Fin n → ℕ, candidate C x b → inside A x w → False

end RingsCheck

namespace RingsCheck

def below (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => test k && below test k

theorem below_ok {test : ℕ → Bool} {k : ℕ} (h : below test k = true) :
    ∀ i, i < k → test i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [below,Bool.and_eq_true] at h
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|ht
    · exact h.1
    exact ih h.2 _ ht

def checkChild (A : Table) (i : ℕ) : Bool :=
  @decide (validChild A i) (by unfold validChild; infer_instance)

def checkPair (A : Table) (i j : ℕ) : Bool :=
  @decide (approved A i j) (by unfold approved certify allowed; infer_instance)

def soundRows (A : Table) (startRow count : ℕ) : Bool :=
  below (fun i => below (checkPair A (startRow + i)) A.width) count

def rows (A : Table) (first count : ℕ) : Prop :=
  ∀ i, first ≤ i → i < first + count → ∀ j, j < A.width → approved A i j

theorem rows_ok {A : Table} {first count : ℕ} (h : soundRows A first count = true) :
    rows A first count := by
  intro i h1 h2 j h3
  have hi := below_ok h (i-first) (by omega)
  have hh := below_ok hi j h3
  change checkPair A (first + (i-first)) j = true at hh
  rw [Nat.add_sub_of_le h1] at hh
  unfold checkPair at hh
  exact @of_decide_eq_true (approved A i j) (by unfold approved certify allowed; infer_instance) hh

theorem rows_join {A : Table} {a b c : ℕ}
    (h : rows A a b) (k : rows A (a+b) c) : rows A a (b+c) := by
  intro i hi hi'
  rcases lt_or_ge i (a+b) with l|l
  · exact h i hi l
  exact k i l (by omega)

def localOK (A : Table) : Bool :=
  decide (0 < A.width ∧ A.width ≤ 256 ∧ low A 0 = 0) && below (checkChild A) A.width

theorem validate {A : Table} (h : localOK A = true) (hz : rows A 0 A.width) :
    valid A := by
  rw [localOK,Bool.and_eq_true] at h
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true h.1
  refine ⟨ha,hb,hc,?_,fun u hu => hz u (Nat.zero_le u) (by simpa using hu)⟩
  intro u hu
  have ht := below_ok h.2 u hu
  unfold checkChild at ht
  exact @of_decide_eq_true (validChild A u) (by unfold validChild; infer_instance) ht

theorem weight_le (A : Table) (u v : ℕ) : weight A u v ≤ 131072 := by
  change ((A.gaps >>> (17 * (A.width*u+v))) &&& (2^17-1)) ≤ 2^17
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_lt _ (by decide : 0 < 2^17)).le

theorem interval_gap {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b) (i j : Fin n) :
    b i + weight A (byteAt w i.val) (byteAt w j.val) ≤
      b j + (if j ≤ i then 131072 else 0) := by
  have hi := hx i
  have hj := hx j
  by_cases he : i = j
  · subst j
    simp only [le_refl,if_true]
    exact Nat.add_le_add_left (weight_le _ _ _) _
  have hij := hd i j he _ _ _ _ _ (hv.2.2.2.1 _ hi.1).1 (hv.2.2.2.1 _ hj.1).1
    (weight_le A _ _) hi.2.1 hi.2.2 hj.2.1 hj.2.2 (hv.2.2.2.2 _ hi.1 _ hj.1)
  split_ifs at hij ⊢ <;> omega

end RingsCheck

/-! A bit mask chooses a cyclic subsequence. Read it backwards,
charging the wrap from the greatest selected index to the least once. -/
namespace RingsCheck

def tailBits (m : ℕ) : ℕ := Nat.sub m (Nat.shiftLeft 1 (Nat.log2 m))

theorem tail_lt {m : ℕ} (h : m ≠ 0) : tailBits m < 2^(Nat.log2 m) := by
  have he := Nat.lt_log2_self (n := m)
  rw [pow_succ] at he
  have hl := Nat.log2_self_le h
  change m - (1 <<< Nat.log2 m) < _
  rw [Nat.shiftLeft_eq,one_mul]
  omega

def walk (A : Table) (w f : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, m, last =>
    if Nat.beq m 0 then weight A f last else
    let c := byteAt w (Nat.log2 m)
    Nat.add (weight A c last) (walk A w f fuel (tailBits m) c)

def overTurn (A : Table) (n w m : ℕ) : Bool :=
  if Nat.beq m 0 then false else
  let c := byteAt w (Nat.log2 m)
  Nat.ble 131073 (walk A w c n (tailBits m) c)

theorem walk_le {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hb : ordered b) (hd : directed x b)
    (fuel : ℕ) (j i : Fin n) (hi : i ≤ j) (m : ℕ) (hm : m < 2^i.val) :
    b j + walk A w (byteAt w j.val) fuel m (byteAt w i.val) ≤ b i + 131072 := by
  induction fuel generalizing i m with
  | zero =>
    rw [walk]
    have := hb.2 j
    omega
  | succ fuel ih =>
    rw [walk]
    split
    · simpa only [if_pos hi] using interval_gap hv hx hd j i
    · rename_i h
      have hn : m ≠ 0 := by
        intro hz
        subst m
        exact h rfl
      have hk : Nat.log2 m < i.val := (Nat.log2_lt hn).mpr hm
      let k : Fin n := ⟨Nat.log2 m, hk.trans i.isLt⟩
      have hki : k < i := hk
      have h1 := ih k (hki.le.trans hi) (tailBits m) (tail_lt hn)
      have h2 := interval_gap hv hx hd k i
      rw [if_neg (not_le.mpr hki),Nat.add_zero] at h2
      change b j + (weight A (byteAt w k.val) (byteAt w i.val) +
        walk A w (byteAt w j.val) fuel (tailBits m) (byteAt w k.val)) ≤ b i + 131072
      omega

theorem overTurn_false {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hb : ordered b) (hd : directed x b)
    {m : ℕ} (hm : m < 2^n) (ho : overTurn A n w m = true) : False := by
  unfold overTurn at ho
  split at ho
  · contradiction
  · rename_i h
    have hn : m ≠ 0 := by
      intro hz
      subst m
      exact h rfl
    let j : Fin n := ⟨Nat.log2 m, (Nat.log2_lt hn).mpr hm⟩
    have h1 := walk_le hv hx hb hd n j j le_rfl (tailBits m) (tail_lt hn)
    change Nat.ble 131073 (walk A w (byteAt w j.val) n (tailBits m) (byteAt w j.val)) = true at ho
    rw [Nat.ble_eq] at ho
    omega

end RingsCheck

/-! Some contradictory cycles go around the circle more than once.
For each edge add a turn if the index increases. The resulting cost
is bounded by one turn plus the increase in longitude. -/
namespace RingsCheck

def fee (A : Table) (w i j : ℕ) : ℕ :=
  weight A (byteAt w i) (byteAt w j) + if i < j then 131072 else 0

def indexOf (n data : ℕ) : ℕ := Nat.mod (Nat.land data 15) n

def chain (A : Table) (n w first : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,last,_ => fee A w first last
  | k+1,last,data =>
    let j := indexOf n data
    fee A w j last + chain A n w first k j (Nat.shiftRight data 4)

def circuit (A : Table) (n w data : ℕ) : Bool :=
  let k := Nat.land data 15
  let first := indexOf n (Nat.shiftRight data 4)
  Nat.blt ((k+1)*131072) (chain A n w first k first (Nat.shiftRight data 8))

theorem fee_le {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b) (i j : Fin n) :
    b i + fee A w i.val j.val ≤ b j + 131072 := by
  have h := interval_gap hv hx hd i j
  unfold fee
  split_ifs at h ⊢ <;> omega

theorem chain_le {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b)
    (first last : Fin n) (k data : ℕ) :
    b first + chain A n w first.val k last.val data ≤ b last + (k+1)*131072 := by
  induction k generalizing last data with
  | zero => exact fee_le hv hx hd first last
  | succ k ih =>
    let j : Fin n := ⟨indexOf n data,Nat.mod_lt _ (Nat.zero_le first.val |>.trans_lt first.isLt)⟩
    have h1 := fee_le hv hx hd j last
    have h2 := ih j (Nat.shiftRight data 4)
    change b first + (fee A w j.val last.val +
      chain A n w first.val k j.val (Nat.shiftRight data 4)) ≤ _
    omega

theorem circuit_false {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b)
    (hn : 0 < n) (data : ℕ) (hc : circuit A n w data = true) : False := by
  let k := Nat.land data 15
  let j : Fin n := ⟨indexOf n (Nat.shiftRight data 4),Nat.mod_lt _ hn⟩
  have h := chain_le hv hx hd j j k (Nat.shiftRight data 8)
  change Nat.blt ((k+1)*131072)
    (chain A n w j.val k j.val (Nat.shiftRight data 8)) = true at hc
  rw [Nat.blt_eq] at hc
  omega

end RingsCheck

namespace RingsCheck

def leftBox (A : Table) (w i : ℕ) := replaceAt w i (leftId A (byteAt w i))
def rightBox (A : Table) (w i : ℕ) := replaceAt w i (rightId A (byteAt w i))

theorem keep_inside {n : ℕ} {A : Table} {x : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (i : Fin n) (v : ℕ)
    (hv' : v < A.width) (ha : low A v ≤ x i) (hb : x i < high A v) :
    inside A x (replaceAt w i.val v) := by
  have ht := hv'.trans_le hv.2.1
  intro j
  by_cases he : j = i
  · subst j
    rw [value_eq w i.val v ht]
    exact ⟨hv',ha,hb⟩
  rw [value_ne w _ v _ ht (fun h => he (Fin.ext h))]
  exact hx j

theorem split_inside {n : ℕ} {A : Table} {x : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hrange : ∀ j, x j < 1025 ∨ 1773 ≤ x j) {i : ℕ} (hi : i < n) :
    inside A x (leftBox A w i) ∨ inside A x (rightBox A w i) := by
  let j : Fin n := ⟨i,hi⟩
  obtain ⟨h0,h1,h2⟩ := hx j
  obtain ⟨_,hl,hr,ha,hb,hc⟩ := hv.2.2.2.1 (byteAt w i) h0
  rcases lt_or_ge (x j) (high A (leftId A (byteAt w i))) with h|h
  · exact Or.inl (keep_inside hv hx j _ hl (ha.trans h1) h)
  · have key : low A (rightId A (byteAt w i)) ≤ x j := by
      have hj := hrange j
      omega
    exact Or.inr (keep_inside hv hx j _ hr key (h2.trans_le hc))

theorem safe_split {n : ℕ} {A : Table} {C : Config} {w : ℕ}
    (hv : valid A) (i : ℕ) (hi : i < n)
    (hl : safe n A C (leftBox A w i)) (hr : safe n A C (rightBox A w i)) :
    safe n A C w := by
  intro x b h hx
  exact (split_inside hv hx h.2.1 hi).elim (hl x b h) (hr x b h)

theorem safe_all {n : ℕ} {A : Table} {C : Config}
    (hv : valid A) (hb : C.cap ≤ high A 0) (h : safe n A C 0) :
    ∀ x b : Fin n → ℕ, candidate C x b → False := by
  intro x b hc
  apply h x b hc
  intro i
  rw [byteAt_eq,Nat.zero_div,Nat.zero_mod,hv.2.2.1]
  exact ⟨hv.1,Nat.zero_le _,(hc.1.1 i).trans_le hb⟩

end RingsCheck

/-! Bounds on base-four radial words under rotations and reversal. -/
namespace RingsCheck

def loAt (A : Table) (w i : ℕ) : ℕ := low A (byteAt w i)

def hiAt (A : Table) (w i : ℕ) : ℕ := Nat.sub (high A (byteAt w i)) 1

def digits (t : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.mul 4 (digits t f n)) (label t (f n))

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (tally f n) (if Nat.ble 1162 (f n) then 1 else 0)

theorem label_mono (t : ℕ) {x y : ℕ} (h : x ≤ y) : label t x ≤ label t y := by
  unfold label
  split_ifs <;> omega

theorem score_step {n : ℕ} (t : ℕ) (f : Fin (n+1) → ℕ) :
    score t f = 4 * score t (fun i : Fin n => f i.castSucc) + label t (f (Fin.last n)) := by
  unfold score
  rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
  rfl

theorem digits_le {n : ℕ} (t : ℕ) (f : ℕ → ℕ) (x : Fin n → ℕ)
    (h : ∀ i : Fin n, f i.val ≤ x i) :
    digits t f n ≤ score t x := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [score_step,digits]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih (fun i => x i.castSucc) (fun i => h i.castSucc)))
      (label_mono t (h (Fin.last n)))

theorem le_digits {n : ℕ} (t : ℕ) (f : ℕ → ℕ) (x : Fin n → ℕ)
    (h : ∀ i : Fin n, x i ≤ f i.val) :
    score t x ≤ digits t f n := by
  induction n with
  | zero => simp [score,digits]
  | succ n ih =>
    rw [score_step,digits]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih (fun i => x i.castSucc) (fun i => h i.castSucc)))
      (label_mono t (h (Fin.last n)))

theorem tally_le {n : ℕ} (f : ℕ → ℕ) (x : Fin n → ℕ)
    (h : ∀ i : Fin n, f i.val ≤ x i) :
    tally f n ≤ (Finset.univ.filter (fun i => 1162 ≤ x i)).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,tally]
    refine Nat.add_le_add (ih (fun i => x i.castSucc) (fun i => h i.castSucc)) ?_
    have h1 : f n ≤ x (Fin.last n) := h (Fin.last n)
    simp only [Nat.ble_eq]
    split_ifs <;> omega

theorem le_tally {n : ℕ} (f : ℕ → ℕ) (x : Fin n → ℕ)
    (h : ∀ i : Fin n, x i ≤ f i.val) :
    (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ tally f n := by
  rw [Finset.card_filter]
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,tally]
    refine Nat.add_le_add (ih (fun i => x i.castSucc) (fun i => h i.castSucc)) ?_
    have h1 : x (Fin.last n) ≤ f n := h (Fin.last n)
    simp only [Nat.ble_eq]
    split_ifs <;> omega

def shifted (n p : ℕ) (rev : Bool) (i : ℕ) : ℕ :=
  let j := if rev then Nat.sub n (Nat.add i 1) else i
  let k := Nat.add p j
  if Nat.blt k n then k else Nat.sub k n

def rejectWord (A : Table) (C : Config) (n w p : ℕ) (rev : Bool) : Bool :=
  Nat.blt p n &&
    Nat.blt (digits C.threshold (fun i => hiAt A w (shifted n p rev i)) n)
      (digits C.threshold (loAt A w) n)

theorem word_ok {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ} {w : ℕ}
    (h : candidate C x b) (hx : inside A x w) (p : ℕ) (rev : Bool)
    (hr : rejectWord A C n w p rev = true) : False := by
  simp only [rejectWord,Bool.and_eq_true,Nat.blt_eq] at hr
  let q : Fin n := ⟨p,hr.1⟩
  have hmin := h.1.2.2.1 q
  have hl := digits_le C.threshold (loAt A w) x (fun i => (hx i).2.1)
  have hu (i : Fin n) : x i ≤ hiAt A w i.val := Nat.le_sub_one_of_lt (hx i).2.2
  cases rev with
  | false =>
    apply (not_lt_of_ge (hl.trans hmin.1)) (lt_of_le_of_lt ?_ hr.2)
    apply le_digits
    intro i
    simpa only [Function.comp_apply,shifted,Bool.false_eq_true,if_false,Nat.blt_eq,roll,q,
      Nat.add_eq,Nat.sub_eq] using hu (roll q i)
  | true =>
    apply (not_lt_of_ge (hl.trans hmin.2)) (lt_of_le_of_lt ?_ hr.2)
    apply le_digits
    intro i
    simpa only [shifted,if_true,Nat.blt_eq,roll,q,Fin.val_rev,Nat.add_eq,Nat.sub_eq] using
      hu (roll q i.rev)

def prune (A : Table) (C : Config) (n w kind arg : ℕ) : Bool :=
  if Nat.beq kind 12 then Nat.blt C.quota (tally (loAt A w) n)
  else if Nat.beq kind 13 then Nat.blt (tally (hiAt A w) n) C.quota
  else rejectWord A C n w (Nat.land arg 15) (Nat.ble 16 arg)

theorem prune_ok {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ} {w : ℕ}
    (h : candidate C x b) (hx : inside A x w) (kind arg : ℕ)
    (hp : prune A C n w kind arg = true) : False := by
  have lo (i : Fin n) : loAt A w i.val ≤ x i := (hx i).2.1
  have hi (i : Fin n) : x i ≤ hiAt A w i.val := Nat.le_sub_one_of_lt (hx i).2.2
  unfold prune at hp
  split at hp
  · rw [Nat.blt_eq] at hp
    exact (not_lt_of_ge ((tally_le _ _ lo).trans h.1.2.1)) hp
  split at hp
  · rw [Nat.blt_eq] at hp
    exact (not_lt_of_ge (h.2.2.trans (le_tally _ _ hi))) hp
  exact word_ok h hx _ _ hp

end RingsCheck

/-! Proofs are read from the low bits. On success the checker returns the
unconsumed part. Zero represents failure. Both branches must succeed. -/
namespace RingsCheck

def bitMask (n d : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight d 1) (Nat.sub (Nat.shiftLeft 1 n) 1)

theorem bitMask_lt (n d : ℕ) : bitMask n d < 2^n := by
  change ((d >>> 1) &&& ((1 <<< n)-1)) < _
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

def leaf (A : Table) (n w d : ℕ) : ℕ :=
  let m := bitMask n d
  let rest := Nat.shiftRight d (Nat.add n 1)
  if Nat.beq m 0 then
    if circuit A n w rest then
      Nat.shiftRight rest (Nat.mul 4 (Nat.add (Nat.land rest 15) 2))
    else 0
  else if overTurn A n w m then rest else 0

theorem leaf_empty (A : Table) (n w : ℕ) : leaf A n w 0 = 0 := by
  have hz (s : ℕ) : Nat.shiftRight 0 s = 0 := by
    change (0 >>> s) = 0
    rw [Nat.shiftRight_eq_div_pow,Nat.zero_div]
  simp only [leaf,hz,ite_self]

theorem leaf_sound {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ} {w : ℕ}
    (hn : 0 < n) (hv : valid A) (h : candidate C x b) (hx : inside A x w)
    (d : ℕ) : leaf A n w d = 0 := by
  obtain ⟨ho,hd⟩ := h.1.2.2.2
  unfold leaf
  dsimp only
  split
  · split
    · rename_i h1
      exact (circuit_false hv hx hd hn _ h1).elim
    · rfl
  · split
    · rename_i h1
      exact (overTurn_false hv hx ho hd (bitMask_lt _ _) h1).elim
    · rfl

def tree (A : Table) (C : Config) (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, w, d =>
    if Nat.beq (Nat.land d 1) 0 then leaf A n w d
    else
      let i := Nat.land (Nat.shiftRight d 1) 15
      let rest := Nat.shiftRight d 5
      if Nat.blt i n then
        tree A C n k (rightBox A w i) (tree A C n k (leftBox A w i) rest)
      else if prune A C n w i (Nat.land rest 31) then
        if Nat.beq i 15 then Nat.shiftRight rest 5 else rest
      else 0

theorem tree_empty (A : Table) (C : Config) (n k w : ℕ) : tree A C n k w 0 = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [tree,if_pos (by rfl : Nat.beq (Nat.land 0 1) 0 = true)]
    exact leaf_empty A n w

theorem tree_sound {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ}
    (hn : 0 < n) (hv : valid A) (h : candidate C x b)
    (k w d : ℕ) (hx : inside A x w) : tree A C n k w d = 0 := by
  induction k generalizing w d with
  | zero => rfl
  | succ k ih =>
    rw [tree]
    split
    · exact leaf_sound hn hv h hx d
    dsimp only
    split
    · rename_i hi
      rw [Nat.blt_eq] at hi
      rcases split_inside hv hx h.2.1 hi with hl|hr
      · rw [ih _ _ hl,tree_empty]
      · exact ih _ _ hr
    · split
      · rename_i hp
        exact (prune_ok h hx _ _ hp).elim
      · rfl

theorem checked {n : ℕ} {A : Table} {C : Config} {w : ℕ}
    (hn : 0 < n) (hv : valid A) (fuel d : ℕ) (ok : tree A C n fuel w d = 1) :
    safe n A C w := by
  intro x b h hx
  exact Nat.zero_ne_one ((tree_sound hn hv h _ _ _ hx).symm.trans ok)

end RingsCheck

namespace CapGeometry
open scoped RealInnerProductSpace

theorem nonpositive_from_check
    (done : ∀ x b : Fin 11 → ℕ, RingsCheck.candidate ⟨1774,3,1025,0,256⟩ x b → False)
    (u v : Space) (S : Set Space) (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (h : -⟪v,u⟫ ≤ 0)
    (n : S.ncard = 11) (m : {x ∈ S | ⟪x,u⟫ = 1/2}.ncard = 3)
    (sepS : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ⟪x,z⟫ ≤ 1/2)
    (row : ∀ x ∈ S, ‖x‖ = 1 ∧ ⟪x,u⟫ ≤ 1/2 ∧
      (⟪x,u⟫ ≠ 1/2 → ⟪x,u⟫ ≤ -⟪v,u⟫) ∧
      ⟪x,v⟫ - ⟪x,u⟫ * ⟪v,u⟫ ≤ (1-⟪x,u⟫)*(1+⟪v,u⟫)) : False := by
  obtain ⟨g,ig,hg,count⟩ := enumerate_sites n m
  have ax (i) : -(1/2:ℝ) ≤ ⟪g i,-u⟫ := by
    rw [inner_neg_right]
    exact neg_le_neg (row _ (hg i)).2.1
  obtain ⟨p,t,hp,hpair⟩ := toChart (-u) (by rw [norm_neg,hu]) g
    (fun i => by rw [real_inner_self_eq_norm_sq,(row _ (hg i)).1,one_pow])
    (fun i => lt_of_lt_of_le (by norm_num) (ax i))
    (fun i j hij => by linarith only [sepS _ (hg i) _ (hg j) (ig.ne hij)])
  have small (i) : p i < 1774 := by
    have hq := radial_bound (ax i) (hp i).2.2.2
    by_contra! hn
    nlinarith only [hq,hn]
  let x := fun i => ⌊p i⌋₊
  have fit : fits 1774 x (fun i => cell (t i)) :=
    round_fits p t (fun i => ⟨(hp i).1,by simpa using small i,(hp i).2.1,(hp i).2.2.1⟩) hpair
  have sepRing (i) : (x i < 1025 ∧ ⟪g i,u⟫ ≠ 1/2) ∨
      (x i = 1773 ∧ ⟪g i,u⟫ = 1/2) := by
    by_cases ie : ⟪g i,u⟫ = 1/2
    · exact Or.inr ⟨top_ring (hp i).1 (hp i).2.2.2 ie,ie⟩
    have neg : -(0:ℝ) ≤ ⟪g i,-u⟫ := by
      rw [inner_neg_right]
      exact neg_le_neg (((row _ (hg i)).2.2.1 ie).trans h)
    have sq := radial_bound neg (hp i).2.2.2
    refine Or.inl ⟨(Nat.floor_lt (hp i).1).mpr ?_,ie⟩
    norm_num
    by_contra! hn
    nlinarith only [sq,hn]
  obtain ⟨σ,b,hσ,hb,hc,hm⟩ := choose_order fit (RingsCheck.score 1025)
  have cnt := count σ hσ (fun i => 1162 ≤ (x ∘ σ) i) (fun i => by
    simp only [Function.comp_apply]
    rcases sepRing (σ i) with a|a
    · exact iff_of_false (by omega) a.2
    · exact iff_of_true (by omega) a.2)
  refine done (x ∘ σ) b ⟨⟨fun i => (fit.1 (σ i)).1,cnt.le,hm,hb,
    get_directed fit hσ hb hc⟩,?_,cnt.ge⟩
  intro i
  simp only [Function.comp_apply]
  rcases sepRing (σ i) with a|a <;> omega

end CapGeometry

namespace RingsCheck.Small
def sphereTable : Table := ⟨55,
  0x6ed3e83c03c03983703703703483203202f82f82f82d02a82a828028025823023022b22b22b22b2081e01e01b81b81901681681681401181180f00f00c80a00a00a0078050050028000000000000000000000,
  0x6ee4013e84013c03983c04013703483703203704012f82d02f82a82f82802582802302802f840122b20822b1e022b1b81901b822b1681401681181680f00c80f01680a00780a00500280500a016822b4016ee,
  0x363635353434353432323131323133302e2e2d2d2e2d2b2b2c2b2f2a2828272728272525262523232222232220202120241f291e1c1c1b1b1c1b19191a191717161617161815131312121312101011100e0e0d0d0e0d0f0c0a0a09090a0907070606070608050b0414031d023601,
  0x64492639127b493da471e21fa10fd087e8405c1e1b8f0dc6eb037581bac0c5e054262a130ffc87fe41bae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098e455502a9d154e8aa1a54c62a6315318a8c453dc29ee14cb8a65c532e2928944eca2764fe227f1138d4983c4c1e25e992f4c97a64bd324c0918c48c6241ed20f68f11068ce34671a338a19c1cde0e6f000000000000000000000000000000000000000000000000000000000000000000000000127b4aa74555b2a9d15524aa3a551d2a8e95358a8dc546e29f014f80a7c05327291c948e4a216510b27c7936c89b644d6e26b7135b89adc4b58242d9216c890244811fb50e1b070d8386c170d06ebc375e00000000000000000000000000000000000000000000000000000000000000000000000024f6954e8aa74553a2a8695318a98c54c62a3114f70a7b8532e299714cb8a4a2513b289d93f889fc44e35260f1307897a64bd325e992f4c930246312318907b483da3c441a338d19c68ce28670737839bc000000000000000000000000000000000000000000000000000000000000000000000000471e2a8695524aa1a55872ace9561caa1a55842aa715538a9ea54f52a7a951d4a78c53c6296f14b78a362502e281713fd89fec4ff627fb138f497804bc024429221488863e7a1f3d0f9e86c6c291a148d017440ba2000000000000000000000000000000000000000000000000000000000000000087e854c62a8e95318ab3a55df2ace95318ac1a56202b06957fcabfe54c62adc95528aa9454a82a5414f24a53e529f2939949cca4e65273288b13c4c9e264c6f2637923b8885e442f22178f6146704338210e08870400000000000000000000000000000000000000000000000000000000000000010fd0a98c551d2a631561cab3a55872a6315610aa9c554e2a7a953d4a98c547529e314f18a5bc52de28d8940b8a05c4ff627fb13fd89fec4e3d25e012f00910a488522218f9e87cf43e7a1b1b0a468523405d102e8800000000000000000000000000000000000000000000000000000000000000021fa15318aa3a54c62a8695318a98c54c62a3114f70a7b8532e299714cb8a4a2513b289d93f889fc44e35260f1307897a64bd325e992f4c930246312318907b483da3c441a338d19c68ce28670737839bc000000000000000000000000000000000000000000000000000000000000000000000000405c2a3115358a8c455842b0695610a8c4566a2b59959a8adc8566a2a3115bc8ad8656c32b34959a4abb255072a83953a0a9d054e82a3114f90a4b052582822141109aee49a624d31269888a43c861e430bff45ffa1427000000000000000000000000000000000000000000000000000000000000786e53dc2a3714f70aa9c56202aa714f70ad6657302b5995e60ad6653dc2bf496074afd258202bf495f80aed057682baa15d50aea853dc2b551564cab26540a2a05147a09de44ef2277912b24898044c01db90edc855f4000000000000000000000000000000000000000000000000000000000000f0dca7b8546e29ee15538ac1a554e29ee159a8ad66566a2b72159a8a7b856f22b6195b0cacd256692aec9541caa0e54e82a74153a0a7b853e4292c14960a088504426bb92698934c49a622290f218790c2ffd17fe8509c000000000000000000000000000000000000000000000000000000000001bac14cb8a7c0532e2a7a957fca9ea532e2b7215e60adc8583a2b7214cb8b18e593c2c6396654b18e59ce2ce116708b37459ba2c6394cb8b2d258c82c6415f20af90564a2a119508ca8465107263e931f48b2e45971d1b08ab8455c22ae000000000000000000000000000000000000000000000003758299714f80a65c54f52aff953d4a65c566a2b59959a8adc8566a299715bc8ad8656c32b34959a4abb255072a83953a0a9d054e8299714f90a4b052582822141109aee49a624d31269888a43c861e430bff45ffa14270000000000000000000000000000000000000000000000000000000000006eb0532e29f014cb8a9ea54c62a6314cb8a8c453dc29ee14cb8a65c532e2928944eca2764fe227f1138d4983c4c1e25e992f4c97a64bd324c0918c48c6241ed20f68f11068ce34671a338a19c1cde0e6f0000000000000000000000000000000000000000000000000000000000000000000000000c5e0a4a253272928951d4ab725475292895bc8afd256f22c6395bc8a4a259932d261664cb5da59932db916f60b6e45c172db91664ca4a25c1b2dfc96fe4b7025b812d5316510b28859442b9294fc0a7e04f03278191c3c715238a91c54836340000000000000000000000000000000000000000001509944eca472513b29e315528a78c513b2b6196074ad86593c2b61944ecb4985b4b2d26170dcb4985d0d2ee497434bcce5d0d2d26144ecbcf25ee02f3c97cacbcf25f012f3117988bcc45d352d9e96cf4b016580b296492648932449921b3500000000000000000000000000000000000000000002a13289d948e4a27653c62aa514f18a27656c32bf495b0cb18e56c3289d9664cb49859932d769664cb6e45bd82db91705cb6e45993289d9706cb7f25bf92dc096e04b54c59442ca216510ae4a53f029f813c0c9e06470f1c548e2a471520d8d00000000000000000000000000000000000000000003ff24fe2288593f88a5bc54a8296f13f88acd258202b3496654acd24fe22d76970dcb5da5d722d7697a74bf685e9d305b17a74b5da4fe2306a18670c1a86262306a18bf8c6cc62fe306a18d28c50462823075183a8bbfa58a62c53162989c1e32421921000000000000000000000000000000000007fe49fc4510b27f114b78a95052de27f1159a4afd256692c63959a49fc459932d261664cb5da59932db916f60b6e45c172db91664c9fc45c1b2dfc96fe4b7025b812d5316510b28859442b9294fc0a7e04f03278191c3c715238a91c548363400000000000000000000000000000000000000000006eb938d49f1e4e3528d894f24a3624e352aec95f80abb259ce2aec938d4b6e45d0d2db917a74b6e4602130cc98084c60660212db9138d4c65e645c319799684c65e66ce33ee99b38c65e68c434ba9a310d39c68c4348619c24ce126709313c15c84ae4224ac0000000000000000000000000000000000260f136c8983c502e294f940b8983c55072bb41541cb3845507260f16f60bb925bd82fda16f60c332637830cc99540c3325bd8260f1962cce44658b34771962cd5666c6f35599962cdc466fca37119c58cdc4672e53a229cb94dc46756b3ad89d5ace18800000000000000000000000000000000004c1e26d913078a05c529f281713078aa0e57682a8396708aa0e4c1e2db917434b6e45e9d2db918084c3326021318198084b6e44c1e319799170c65e65a1319799b38cfba66ce31979a310d2ea68c434e71a310d2186709338499c24c4f057212b90892b0000000000000000000000000000000000097a64d6e25e993fd8a4e64ff625e9953a0aea854e82cdd153a097a65c172f339705cc16c5c17318199540c60667a031819705c97a667ea34fa19fa8d89e67ea375a9c4a8dd6a67ea39db1d984e76c793c39db1f180fff27c6039db2119114ee84644a662c8952998846439db19fa897a60000000012f4c9adc4bd327fb149cc9fec4bd32a7415d50a9d059ba2a7412f4cb6e45d0d2db917a74b6e4602130cc98084c60660212db912f4cc65e645c319799684c65e66ce33ee99b38c65e68c434ba9a310d39c68c4348619c24ce126709313c15c84ae4224ac000000000000000000000000000000000025e9935b897a64ff6293993fd897a654e82baa153a0b18e54e825e99664cb49859932d769664cb6e45bd82db91705cb6e4599325e99706cb7f25bf92dc096e04b54c59442ca216510ae4a53f029f813c0c9e06470f1c548e2a471520d8d000000000000000000000000000000000000000000000004bd326b712f4c9fec527327fb12f4ca8c453dc29ee14cb8a65c4bd32928944eca2764fe227f1138d4983c4c1e25e992f4c97a64bd324c0918c48c6241ed20f68f11068ce34671a338a19c1cde0e6f0000000000000000000000000000000000000000000000000000000000000000000000000000093024b5824c0938f4a22c4e3d24c094f90ad5453e42cb494f9093025c1b2f3c9706cc1a85c1b31979962cc65e67ea31979706c9302683635279a0d8d97a6836379c1c714de7068363a369dce8e8da7a3f3a369f66502fa7d993a36a19591a4686564c7d2f23931f486563a369a0d8930200000000118c490b6463125e013c4c97804631292c1564ca4b058c8292c118c4b7f25ee02dfc98670b7f2645c339119170d3e8645c2dfc918c4d49e6cd535279bf2cd49e72e03b0e9cb80d49e79923eab9e64903207992433ea32350cfa79924a57a84d9295ebaca8000aeb29295e79923527918c40000000023189216c8c624bc0278992f008c6252582ac994960b1905258231896fe4bcf25bf9306a16fe4c65e658b319799fa8c65e5bf923189a0d8d49e6836365e9a0d8de7071c5379c1a0d8e8da773a3a369e8fce8da7d9940be9f664e8da86564691a195931f4bc8e4c7d21958e8da6836231880000000041ed2240907b4910a4c6f2442907b4a088540a282215f20a08841ed2dc097cacb70262622dc099684d1dc65a1362799684b70241ed365e9bf2cd97a736d365e9dd08f6b67742365e9ff4d09a47fd3454b9ff4d23249a9648c91ff4d4ef6bde653bdc00060003000153bd9ff4cd97a41ed00000000083da448120f69221498de488520f694110a81450442be41411083da5b812f3c96e04c1a85b8131979962cc65e67ea319796e0483da683635279a0d8d97a6836379c1c714de7068363a369dce8e8da7a3f3a369f66502fa7d993a36a19591a4686564c7d2f23931f486563a369a0d883da000000000f1107ed43c442221923b888863c4426bb947a09aee564a26bb8f110b54c5f012d5318bf8b54c66ce355999b38dd6a66ce2d530f110de7072e0379c1dd08de707bee40801efb8de70869f4684a1a7d294a869f4f14aac593c52869f5fbd400057ef500018000c00057ef4869f379c0f110000000001a338e1b068ce3e7a22178f9e868ce49a6277912698a84649a61a3396510bcc4594431b316510cfba6c6f33ee9c4a8cfba59441a339c714ec3a71c53dad9c7150200873340801c7151c5e96514717a80f51c5ead356030ab4d51c5eeb5b8000bad6e000300018000bad6d1c5e71c51a3380000000034671c360d19c7cf4442f1f3d0d19c934c4ef224d31508c934c34672ca217988b28862fe2ca219b38d56666ce375a99b38b2883467379c1cb80de707742379c1efb902007bee379c21a7d1a12869f4a52a1a7d3c52ab164f14a1a7d7ef500015fbd40006000300015fbd21a7cde70346700000000068ce386c1a338f9e8885e3e7a1a33926989de449a62a119269868ce59442f3116510c1a8594431979962cc65e67ea31979651068ce683635279a0d8d97a6836379c1c714de7068363a369dce8e8da7a3f3a369f66502fa7d993a36a19591a4686564c7d2f23931f486563a369a0d868ce000000000a19c5c3428671b1b0f6146c6c2867222912b2488a4510722290a19cae4a5d352b9298d28ae4a68c437119a310e76c68c42b928a19ce8da79923a369ff4ce8da869f4717a1a7ce8da96da509a25b695cac96da60723940981c896da8000c0006000300018000c0006000296da3a368a19c00000000073786ebc1cde291a19c10a4681cde3c8622600f21898fa3c86073794fc0b67a53f0314114fc0d2ea6fca34ba9d984d2ea53f007379dce8faae773a42691dce91a12965146849dce94268aeb1509a304814268e2598000b8965426900018000c0006000300018000c00054268773a07378000000000e6f0dd7839bc52343382148d039bc790c44c01e43131f4790c0e6f29f816cf4a7e0628229f81a310dc4668c439db1a310a7e00e6f3a369e648e8da7fd33a36a1a7d1c5e869f3a36a5b69426896da572b25b6981c8e502607225b6a000300018000c0006000300018000a5b68e8da0e6f00000000000000000000001744438205d100000bff476e42ffd22cb8bff400004f032c0593c0cc1d44f0334e71c58cd39c793c34e713c0c00007a3f40c81e8fd152e7a3f4a52a80f5294a7a3f572b304815cace195572b4000600030001572b40006000300018000c000600030001572b1e8fc000000000000000000000000002e8887040ba2000017fe8edc85ffa459717fe800009e06580b2781983a89e0668c437119a310e76c68c4278180000e8da79923a369ff4ce8da869f4717a1a7ce8da96da509a25b695cac96da60723940981c896da8000c0006000300018000c0006000296da3a3680000000000000000000000000000000000000000001427157d0509c746c1427000011c3ca592470f2efe91c3cd21872e534861f180d218470f00001f6650cfa7d9948c91f6653c52ad354f149f66581c8e25960724000581c900018000c000581c900018000c0006000300018000c000581c87d99000000000000000000000000000000000000000000000000000000008ab8000000001c5492648715258a61c5499c24e88a67093ffc99c247152000040bea323502fa9a9640beaac5980c2ab1640beb940a0002e5028000b940a000300018000b940a000300018000c0006000300018000b940902fa0000000000000000000000000000000000000000000000000000000115700000000038a924c90e2a4b14c38a933849cb94ce127c6033848e2a400007d99433e9f66523247d994f14ab4d53c527d9960723896581c9000160724000600030001607240006000300018000c00060003000160721f664000000000000000000000000000000000000000000000000000000022ae000000000715249921c549629871526709371199c24e76c67091c5480000e8da79923a369ff4ce8da869f4717a1a7ce8da96da509a25b695cac96da60723940981c896da8000c0006000300018000c0006000296da3a3680000000000000000000000000000000000000000000000000000000000000000000036346cd40d8d270783634c4f0756b313c21190c4f00d8d000021959295e865653bda19597ef4eb5b5fbd2195a000300018000c0006000300018000c0006000300018000c0006000300018000c0006000286560000000000000000000000000000000000000000000000000000000000000000000000000000000003242000015c84eb625721453b95c84000000004691a84d91a46bde64691c0006000300014691c0006000300018000c0006000300018000c0006000300018000c0006000300018000c00051a46000000000000000000000000000000000000000000000000000000000000000000000000000000000648400002b909d5acae4284642b9080000000086564a57a19594ef686565fbd3ad6d7ef486568000c0006000300018000c0006000300018000c0006000300018000c0006000300018000a19580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ac3862092b1299824ac00000000131f4baca4c7d4000531f500018000c000531f500018000c0006000300018000c0006000300018000c0006000300018000c0006000300014c7d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c8940000000000002f23a0002bc8e8000af23a000300018000af23a000300018000c0006000300018000c0006000300018000c0006000300018000c00060002bc8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a6600000000000004c7d2eb2931f500014c7d40006000300014c7d40006000300018000c0006000300018000c0006000300018000c0006000300018000c000531f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008464000000000000086564a57a19594ef686565fbd3ad6d7ef486568000c0006000300018000c0006000300018000c0006000300018000c0006000300018000a1958000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e76c0000000000000e8da79923a369ff4ce8da869f4717a1a7ce8da96da509a25b695cac96da60723940981c896da8000c0006000300018000c0006000296da3a3680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019fa80000000000001a0d8d49e6836365e9a0d8de7071c5379c1a0d8e8da773a3a369e8fce8da7d9940be9f664e8da86564691a195931f4bc8e4c7d21958e8da683600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025e9800000000000024c0918c48c6241ed20f68f11068ce34671a338a19c1cde0e6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 5000 in
theorem validData : valid sphereTable := by
  have block0 : rows sphereTable 0 8 := rows_ok (by decide +kernel)
  have block8 : rows sphereTable 8 8 := rows_ok (by decide +kernel)
  have block16 : rows sphereTable 16 8 := rows_ok (by decide +kernel)
  have block24 : rows sphereTable 24 8 := rows_ok (by decide +kernel)
  have block32 : rows sphereTable 32 8 := rows_ok (by decide +kernel)
  have block40 : rows sphereTable 40 8 := rows_ok (by decide +kernel)
  have block48 : rows sphereTable 48 7 := rows_ok (by decide +kernel)
  exact validate (by decide +kernel) (rows_join (rows_join block0 (rows_join block8 block16)) (rows_join (rows_join block24 block32) (rows_join block40 block48)))

def cfg : Config := ⟨1774,3,1025,0,256⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 6000 in
theorem excludes : ∀ x b : Fin 11 → ℕ, candidate cfg x b → False := by
  have p0 : safe 11 sphereTable cfg 0x101010101010101 :=
    checked (by decide) validData 17 0x1e7eefeebe6fe6ad7cfddbdd7cde7e5a53cfddfdcbcb5f3f71f253dddfddedcfdcf6b7bbbeb9d79edbcd5af9fbbf9af9acfcb4a4e7e7eefeebeefe6ad7dfdd7cde7e5f6f757379b9694f3f72f2f8f93cfdcbcbe3e49cfdedfedeecfecf6b7bdbedbdd9fdecd5afbdbfdbad9adef6e765aff5bcb9fd5cde6e5a53cfddfdd7cdbcd5af9fbbf9af9acfcb4a7bfba79bcbcbe3e49ce52f3f77f75f77f356befeebe6f3f2fb7bf7baf9adefee7e5ad29efeffef7effe7b5bdfdf7debcfede6ad7cfddfdd7cde7e5a53dddfddd2cd6f6b72b2d7cedc6c949cfcfddfdd7ddfcd5af9fbb7bab9bcdcb4a78fb9fb9797c7c939f9fbbfb9396be6ee2e4a78fb878e7297bebfebde9fe9ed6f7d7dd7bd3fbe9ab5f7d7fd75d35bdf5cf4b5fed7ed76d7937930c2f7fed7ad7537530c2f74f6b7bebfe9de9edf4d5ad29efaffaf7affa7b5bff5ef4fefa6fdd7ad3fb69ab5f7d75d379e97df5d74de7a5a53fd5fd5dd5deddec30bdffd5ed5eedeec30bcb3daded6fd67567b6b356be76ef66b66b3b2d2939f9fbbfbafbbf9ab5f7f75f379f97dbdd5cde6e5a53cfdcbcbe3e4f7f74f379797c7c939fbfbffbdf9ff9ed6f7f7df3a73db39ab5f37777357359b9694f1f73f32f2d8f927394a31f3f77f75f77f356befeebe6f3f2fb7baf9bcfcb4a7bf9ffbdf87f9ed6f7f7df0af3c379ab5f3f77f05f341f9694f777f77b77f73dadfeef6e7f7737ebbd79fdbcd5afbfbaf9bcfcbefeebe6f3f2d2939fbf9ffbdf87f9ed6f7f7df7bf3fbf9ab5f7f75f379f97fbde5cfeae6f372d29e7ee5e5f1f27bfba79bcbcbe3e49cfdedfedeedfecf6b7fdbdd9fdecdfb6f4a7f65356beeaeaa6f352fbabaa9bcd4b4a79eb9697c749e7ae5a5f1d24e72979f9bfbaf83f9ab5f3f76f75f379f9694f3f72f2f8f93dddd2cde565f1b24e7e3ee2e4f0f1f9fb9397c5c9e1e394bcfddfdd7ddfcd5afbfbaf9bcfcbedeea66f332d29e76e565f1b279db9597c6c939f8fb8b93c3c7e3ee2e4f0f1ca518fbfbffbdf87f9ed6f7f7df7bf3fbf9ab5f7f7ff75f35bdfdcfcb5fef7ef76e76f011046f7fef7ae7af01104637cf6b7bfbff85f9e1fcd5ad29efeffef7effe7b5bffdefcfefe6fdf7af3fb79ab5f7f75f379f97dfdd7cde7e5a53fddfdddd9ddc02411bdffdded9edc024118c93daded2fd21527869356be72ef20b268392d2939f9ebbebaebbe9ab5f7d75d379e97db5d54de6a5a53cf5cb4be3a4f7d74d379697c74939fbebfebde87e9ed6f7d7dd0a53c329ab5f35775055341a9694f1d73d02d2c0e927394bc7dcfdcbdcfcb4a79fb9797c7c9e6ee565f1b24e7e3ee2e4f0f1f9fb9397c5c9e1e394bcfddfdd7c1fcd5af9fbb78299a0ccb4a78db9d8159606c939f87b8f80b9203c72946308775dcf71 (by decide +kernel)
  have p1 : safe 11 sphereTable cfg 0x1013601010101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p2 : safe 11 sphereTable cfg 0x136013601010101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p3 : safe 11 sphereTable cfg 0x3636013601010101010102 :=
    checked (by decide) validData 19 0x1d7edfedbedfe6ad7bfdb7cdd7e5eef6df375f9694eff6ff6be6bf0cbfa2d6eff6de6df0c97a21bcd5af5fb7f82f9a0fcb4a77bb7bb5bb7b8279ab2ee2920977462d6ef66f70f7b37b87bd84dc38c77b9bb5dbbc0bcb692f1290497a31dde6ad7bfdb7cdd7e5eff6df375f96949cfbfdbfdafdaf412fe8b5bbfdb7db741dbedba093f13d0631dfe6ad7bfdb7cdd7e5eef6ed0777b7683bbc45418c76b9badcb4a75fb5797a7c9dfed9e6eaf2f4f9273efb6fb6bb6fb6c53565ec5f412f68c5addf6dfa0efb6fd077d89e8318efb376db72b5296ddb62ca24a5b492a31dca6ad7bd5b54dd6a5ef56d5375a9694ebd6ad2f4e93af5ab4bd3a49ce52ebf2ff6df07f356bd7eddedbe6ebf2d29d7ed5e5e9f277bb659baacbd3649cfa7da5c9d1e3ebf6a72f4b93a3c72975fb7fb6fb7f9ab5eff6df375f97bbdb4cdd665a53aedaacbd364ebb6ab2f4d9273e9f69727478fa7da5c9d1e394a31eff6ff6be6bf0410465fd16b77fb6f36f810823dbe2be2be6b49fa31dfe6ad7bfdbfdb7c92fe8edf35bbfdafcb5eee6ef011047bbc5bc5bcd6eee6ef01104718eee6ef0110465bc57cd2de8c76f36f8088232be8b5bbfdaf9afc0441193f443f9ab5a53bfdbfdbe472fe8ebe6bf0410465fddf85fc104119491ce5fd18b5bbfdbfcddfe2fe693f1291e31dfe6ede6df021047b7c5bc5a470425b497a31dde6ad7bfdb7cdd7e5eff6df375f9694ef66f7009047bdc5dc5dcd6ef66f700904718ef66f70090465dc524d2ee8c7e4ba4b5b35b865dcb884934048e02410826c4a4a2d6ee96e96e90212da4a510d26ad7ae5be4164d0725a5273ebd6fd6dd6fd356bdfadba6ebd2f76b6a9bad4b4a75eb5697a749dfad9a6ead2f4e9273efd6fd6bd6fd0413565f516b77eb6eb7281096d24a8865356bd6adea0aa68352d29d3ad7a05a581d24e72974fb5fb57b5f9694ebf6af2f4f93addaacbd3649cfa7da5c9d1e3ebf6a72f4b93a3c72975fb7fb6f83f9ab5ebf6ef05334199694e9b6bb02b2c0d9273e8f69f01724078e528c61 (by decide +kernel)
  have p4 : safe 11 sphereTable cfg 0x363601360101010101011d :=
    checked (by decide) validData 17 0x3afdbfdb7cbfcd5af5fb77b6f9bafcb4a75fb7fb5796bd7ed3e4a77bb7bb5bb5bb7bb679ab0f7745addeedaedaedde2de5b43cbd15de6ad7afdbfcb7cd57e5a5273ebf6ff6df6ff356bdfedbe6ebf2f77b6b9badcb4a75fb5797a7c9d7ed5e5e9f24e7df6df6d76d76df6d8e6ac3ded16b77db6db6db6db7d9ba9cb6876db6db7d9a49cb6edb6db6db6fb349396d0c63becd5af7db7db6b93ded1db66b77db5d96bdd6dd6ed6ed6dd62ae2ee4b63168775b75b758ab88b92d0b775b75b75b7ab7b8a168631dae6eb72d29d7edfedbe5de6ad7afdbfcb7cd57e5a53bfdb3cdd5e5e9f24e72975fb7fb6fb7f9ab5eff6df375f97bbdbbdbbc1ede8edf35bbfdafcb5a53bfdbfdafdafc1efe2fe0f7f462d6eff6df6df079789783cbd18eef356bd7edfedbe6ebf2d29deedeedee0f7747659addd6d565af5db4d92939f5fb7fb6fb7f9ab5ebf6ef6d7375b9694e9f6bf6af2f4f9273ebf6ff6a72d7adda5c94e9f68f1ce52efd6fd6bd6bd6bf0421061efa8b5bbf5b75b75b7c10441876eb6eb7e9a088b6edd6dd6df04110618c77e9ab5efd6fd6dd27bea3b74d6efd6bd2d7bb5bb5bbc1de618776b76b76b698a98254c30ef325adddaddadde0ef30c318eed6d36d30c3db454c54c3095234a9231dbada6da6187aea2d6efd6bd6b31730c3cf515fa6ad694efd6fd6fb1fbea3af5aedaec1084187bebbd8210612f48c5addfadfa6efd6fd377e8950f18efd376eb6db6d8208830edd6ed6eb1c1116d2548c7769ab5efd6dd375e97bf5b74dd7a5a53bd5bec5ec30ef56f517a35bbd5bedbec30c63bd5bec5ec3097a14a34bd231d96d96d96187a5a2d6eeb6ab6ab16b0c3cad15d66ad7aedbecb6cd5765a5273ebf6ff6df6ff356bdfedbe6ebf2f77b6b9badcb4a75fb5797a7c9dfed9e6eaf2f4f9273eff6ff6bf6bf13f0c3dfd16b77fb6fb6f8af861e4e8ae7356bd6edee5ae6ab72d29d3ed7e55e5a9f24e729463 (by decide +kernel)
  have p5 : safe 11 sphereTable cfg 0x3636013601010101010101 :=
    safe_split validData 0 (by decide) p3 p4
  have p6 : safe 11 sphereTable cfg 0x36013601010101010101 :=
    safe_split validData 10 (by decide) p2 p5
  have p7 : safe 11 sphereTable cfg 0x13601010101010101 :=
    safe_split validData 9 (by decide) p1 p6
  have p8 : safe 11 sphereTable cfg 0x363601010101010101 :=
    checked (by decide) validData 3 0xe55fadff3 (by decide +kernel)
  have p9 : safe 11 sphereTable cfg 0x3601010101010101 :=
    safe_split validData 8 (by decide) p7 p8
  have p10 : safe 11 sphereTable cfg 0x1010101010101 :=
    safe_split validData 7 (by decide) p0 p9
  have p11 : safe 11 sphereTable cfg 0x1010136010101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p12 : safe 11 sphereTable cfg 0x136010136010101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p13 : safe 11 sphereTable cfg 0x3636010136010101010103 :=
    checked (by decide) validData 20 0x1f7e37e37e8c73fbdf966fd1cfccfe10208cdfa2f7fbf7df7ff27df9eb37e27e893f463efc2fcf7f9e79f021047e79e78327e1821049fa31f7ef7e89bf445f9ef5af3fbdf979fc6fcbcfe37e5c639fdefcb37e8e7f67f0bf2c409eb33e8bdfefc4fd117e7e7f2d7eb9ebc04411fae7ae0cd7860441cdcd5c35e2028bd647c322208110631cdcf5c5e6f7af2c6044902209af19f3cd7a31cdce5cf3c1027c5627c3122081104cfa2f7fbf7bf2fdf966fc4fcb27e893f463efc2fcf7e7e67f0110464fd117e7ad694fbf7b91cdf8dfa39f86fc40411c63efd9fdefcb89bf473f33f84082337ef7c37e10208cc48e737e8c5eff7cf7effeff23fbf3fdf9fea4708cefb6f09789482339ff24df8df8d48e7793f24df9e4fc4a478c7dfbdfa26fd117e15239bf45eff3ccdc3f9f66f1c6084b0420f2e12f0210464bd18faf0af3deb5fbf1bf11f1191e31cfe17e59bf444f84c8e67d17bf3f97efdefc7f7239bf11f44dc8e47d18f9f09f3df9fcb4a7db3db804823f6cf6c19b70c04839d9ad86dc40517acdb8642410120c639d9ed8bceef6e58c048e024136e31279b7463cd9cdc3f12fec1ee19a92e3111278891c4482204f012380904c4a2f7fa97a92fd4966a44a512525929463ea42a4f7fe97a90212de4a511527ad79e5ee4465113278392d2939f3ebde89ea22f4ff3af3a2f9d14ce8ce8a4f5127a8c7de85e9ef5afde8de8de88a8b18e7d0bd2cdea39f59f42545599d45efcfa5fad7ad17da8a6b46b5136a2915463e55e54f32a88953df9d4b4a73eb36979749f7a37a21a8c7de8469efcda5e5d24e7f7a37a37a8c73ebde966f51cfa17a17a58813d66f517bfdebd2964f4494b27a8c7de85e9effcaf4a0425bc92a2294f5af3abda88aa2254f06a5a539759f40b4b03a49ce52e5f67f66f67f2d29cfecde5e5f273bb359796c939f2fb2b9393c7cfecce5e5727278e52e7f67f79f13f445f9eb5e7f7af11344499e0ccb4a72db3d8159606c939f27b2f80b9203c729463 (by decide +kernel)
  have p14 : safe 11 sphereTable cfg 0x3636010136010101010114 :=
    checked (by decide) validData 21 0xe7f67f79f19f13f463efc2fcf7ad66fc6fc6fc6fc18c7dfb3f04f8667d17bf3f97ebc6bd9bd9bc6fc6fc1591f25718e6f7af2cd7a39bd9bc2fc27cf589f25667d17bf3f96949bf1bf1bf1bf0631f7ecfccfe19bf45eff7e37e25e25e0ac9fa31f7e17e7bfcfb378e4bd115e7ad79fdefc47d113e783f2d29f6e36eceed6c36e21e8bf3b86b8c73bbdb966dd1ceecee16e16e0ac479eb36e31209b7462f7fb77ef7e907d79febcf5ed76d7277b927dc936e36e0bcdb9e4dc4dc125e5c63edc2dc2dc115e59b745effdcf5c05e5bf37864bc4a4125e8c7d78579ef5afdf8dfb3f8df9718fbf79f24dfa39fd9fcb33e8bdf9fcbf7e23e232091f463e7c27cf7e7f2d2939cdf8df8df8de8318fbf67f67d04dfa2f7fbf13f1bd13d44a4fd18fbf0bf3dfe7de75e79f99f983f3c797cf1e67c333e1c4bb79cf9cf84fc324a2ad3e78f33e33e08c9f864fc4f418c7dfbd28a6fd117e17a09bf45ef5afdfb3f8df979fd9fc6f415c639fdefcb37e8e7f67f67515667d17bf3f97ebded5ed9ed8336e19b70e25ddcd6cd5cd5c1915152bf5c79af1af04645c322e22e09151631f2e32e8997444b84b82254532e8bdf9dcb4a73fb379797c9f7e37ecfe21e090d0631f7ef7a29bf473f84782234131e8bdf9bcbcbe49cfeec6ed9edae86ec41117e7b0d718e7b7bb2cdda39ed9ec2ec2f4158843d66ec6f413768c5efff6ffafca587dd9feecfdb6dba0efb24fd926ec6f4179bb3c9d89d964f418c7dd85d85d962f413768bdfe6df9476dfec93ca0c7d29f1f3a3e670f328b994b34a29db13b1252d2674724a29a53c929649c324a292544928249518fa50a53deb5fb51b56751b52e31cea16a59b5473ab3a9665517bf3a97ed46d4455122a8c7ca84a9efcea5a539f59b4bcba4e7d66d2f2e927394b9fd9fc67c4fd117e7ad79fc6bc6bc47c44c38c7d784f8498667d17bf3f9694e7f66f2f2f926dc6dc6dc42c38c7dbb3b8458662d17bf359796c939f2fb2b9393c7cfecce5e5727278e52e7f67f79f19f13f449fa31f7e17e7bd6bf7e37ecfe37e5c63efde4c937e8e7f67f2ccfa2f7e7f2fd78d7889a244d18f930933df9ccb4a73db359796c9cf6cd65e5b24e7cbecae4e4f1f2fb2b9393c729463 (by decide +kernel)
  have p15 : safe 11 sphereTable cfg 0x3636010136010101010102 :=
    safe_split validData 0 (by decide) p13 p14
  have p16 : safe 11 sphereTable cfg 0x363601013601010101021d :=
    checked (by decide) validData 20 0xe7f1bf73f475f9fe7c67c1f3ef3e0f3f73f0631f7ed7e37e09bf45ef5acdfbdfb3fb3f8318fbf7bf07dfa39fd9fc1f3e8bdf9fcbf5e35e0faf7af0737b37b37b37b37b578d7b89a2f58c610c63ebd9bdebcb0faf4737b37b37b37b37bc98c98c99f158c610f9f45eff7ef7e27e0f3f463efdafcf7e7f2d6949bf7bf67f67f0631f7ef7e0fbf473fb3f83efc6fc1f7e8c5eff7ef7e0fbf7bf13f043cfdcfc18c7dfb5fb5f83efd17bf37b37b37821e5e25e0f2f463ebdabcf7ad79fdefdefc47c1e3e8c7cfb4f9efcfe5a53edc6dc1f6ef6e0e7767767767b0c218c7dbb3bbdb961f6e8e7767767767b0c21f168bdfeadeac4ac1e56e560c63eadaac6ac13568bdf9acb5e7b65b25273e7f67f19f79f73f463efdafcf7ad79fc6bdebdc5d18f976973df9dcb4a72fb3fb379797c939f3fbdfbdf89f83cfd18fbf6bf3df99cb5e7765725397d93c7394a6f5ef59f59f59fc120418631cfa37a5fbd473eb3eb3f8220830fbd45eff7afba3fa49bd3d7ef5bf5ef4ff7a7af9eb9e97cf4b8c7deb5eb5e97af4b37a8bdfe75e75e7c77c7fc78cb4f9f3e210441872eb2eb2fb918610efd7fd3fde9e904458220f9eb9eb9fb9186124418220c318fbd7bd47dea3af5af5afda8c308a20c11061f7a8bdeb5e7d1bd2f3ebde979f5af5ef440917ae31cfaf7a5fbd473eb9eb3e8de9711047afcea2f79bd73d475e9f9f4b5fad7ad7af1ef1b3133257ebcf88409061f5af5a0e6d7b32f378d9866ccb08409120483d5addadde0eb32c3eb5e4c64c10bc89224091224491324890604838c736b36bc9821f5af5a3660c5664c9f261fed1931930c3eb4bf5a5992463cb5e4c1f3a3260c4491e208f12448932449060483f3a8bdfef5ef4bf7a59b21324499164c918fbd0b23df9f59cc6cc30f3d475e9eb5a53ef5eec7f7a37437439f3eb3db3d8240830c63ef59f5ef4b8fbd473eb3db3d8220830fbd7bb0820c26e918bdfef5ef5f6df7476c7f7a79eb1c67f49f7a7c43b75b6c769b6c73d638c3ef46ec13741bf7e926e8f274274592a1e31f7af7a8fbd445d05d162a87f7a8bdfe759ac7cd6cd608411160883e5ae5625608220c24a918fad0aa3deb59bd7bd1ba11a2631cfa37a5fbd473eb3e97e7517bf3e97ef5ef47f763ebd6bb0120c3ef4ff7a79ba1c8d231f3a1347bf3e9694fb57bb1bb0c3ed5eec137609ba0cdd126ec73761eb56bb04dd1e429120489ba24850e42c72141e7b0e31ceaf6a5fbb7bb04262c737619ba18a3cdd231e6af168e7b67b042228f104788a1c458e2283cf61f8b45eff56f565fab2cd5095224a8b2548c7d58551efcd6cd635618795a3aacf5af3d8ddb8da3a6cf4f65a5273e7f7bf13e445f1fe7de7c5f3e299e19e149f224f918fbf0be3deb5fbf1be1be1161631cfe37e5fbf473fb3fb3b8abf3e8bdf9fcbf5ef5e2fb714d70d7226d8522c8c7cbbcb9fe5d112c7bf3b9694e7f66f2f2f926fdefc43918fbf08e3df9bcbcbe49ce6fdefc6f918e7f1bf2fdfa39fd9fc4fc30fbf45eff7ef4e593e1262c9f231f7e17c7bf33b338cf861e4e8ea73d6bcee36ee2e8e973d3b9694e5f67f26f2d2f927394a3 (by decide +kernel)
  have p17 : safe 11 sphereTable cfg 0x3636010136010101011d1d :=
    checked (by decide) validData 23 0x39fd9fc67dcfd1d7e7ad79fc6bdebd9bd9bdabdebdc7d17ac318e6f1af2fd7a39bd9bdcbc67c67cf8ac3e7d17bf3f9694e7f1bf73f475f9f9bcb5e7f65f2526ddedd9dd9ddaddedc42117ac318e771b72fdba39dd9ddcddedd11107ac3edd17bfdbbd797eddbbdebcf35e7af9bb9b97cbcb8c7dbb5bb5b97abcb36e8bdf9bdfbdebc6bcb78797a3abcf5af3f8dfb8fa3a7cf4fe5a5273e7f1bf73f475f9fe7de7d97d9fd99cb484be7da7db9c77c4fc49cb484be7cff3e7979fb938b18fbf6bf6a714dfa2f7ad66fdefd9fd9fcb8c73f8df97efd1cfecfe5f9f45efcfe5faf7b717d7b57b5b8bedcff6e7978bb8b8bc5c58c7cbb4bb4b8ba5c5f2e8bdf9dcb4a73fb379797c9cfecde5e5f24e7376f76cf6cf6d76f762088bd618c73d8dd97eed1cf6cf6e76f7688843d61f768bdfeedf6c7ec93767afddb7dbdd9feecf5f3b73b2f9d9718fbb6bb6bb2f5d966ed17bfcdbcdbcdbcdbedbfd92694694b79a52e399c50c4396d96c76c76cf34a79252f2e8fc94524e1843bedfecff767a49397c9c5e76e7627624a59252c92a249c327a3925149d92494b24e1f2547938a10c63eedeed1f768ebb7bb1bb1bb3e21f768bdeb5fbb7b7273dbdd979edaedeec41117ae31cf6f765fbb473db9dbddbdb9311087afcda2f79bb73b475d9f9ecb5fab7ab7ab1f51b5135257ed4f36e28621cd6cd63ea36a7843eddedc9591724db8bc5dc5dbd46d445517e752c8a8a454922e1f15478b8a10c63e5de5d1f2e8e977971971973e21f2e8bdf9dcb4a73fbdfbdfbd78fcfd18fbf6bf3df9bc7bc6bd99cb78797a3abcf5af3f8dfb8fa3a7cf4fe5a526fdefd9fd9fdafdefdc3d17ac318e7f1bf2fdfa39fd9fdcfc63c63cf8ac3e3d17bf379797c939ca5 (by decide +kernel)
  have p18 : safe 11 sphereTable cfg 0x363601013601010101011d :=
    safe_split validData 1 (by decide) p16 p17
  have p19 : safe 11 sphereTable cfg 0x3636010136010101010101 :=
    safe_split validData 0 (by decide) p15 p18
  have p20 : safe 11 sphereTable cfg 0x36010136010101010101 :=
    safe_split validData 10 (by decide) p12 p19
  have p21 : safe 11 sphereTable cfg 0x10136010101010101 :=
    safe_split validData 9 (by decide) p11 p20
  have p22 : safe 11 sphereTable cfg 0x101360136010101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p23 : safe 11 sphereTable cfg 0x3601360136010101010103 :=
    checked (by decide) validData 22 0x157c6fe9d7f2be2d5fa75f95fc20411abf4defbfe57c7abe3d5f91fa68fd39abe2bf4c5f9efabcafc4d5f57f246084b0420d9e55e29f25e8fc30420a3f4e76f9ef8af9318bf0c1082afd317e7bd6bafe57c5b7f2bf2dbf95f9739d7f57f0bf2d6afd3afeafe17e58813d6a7d37bd5f11fa62fcfafe5aeb72b72bf2bf06b5d6f56f57f57f0d6b18112408836b95b8abcb7aaf0c0882dbcdbcefcafc80537ac0892b9ceb72b72bf2bf06b5d6f56f0bf2d630224811055794f9eabd39d6e56e57e57e0d60449589f0c4882044153e9bdf5f95fc04411bff2bf3d5f9e8fd39abe0bf3d5fa62fcf7d7e57f0110468fd317e7ad694d7e57f37e2be4ebc8e11abf2bf4dbf9bc8f39d7f57e0bf37e0b91c2af931ad5fa75f95fc20411abf57e2bf081046a2473abf4e6f7dde5df3de5df5d91eff933bd238476f96fcef8af96e479da91c237dff27af3af9af3ac8f564708d5f2af2af15786355e1d5904f357c4abe25ef7cf7cf6475f249d5f95f9548e77a3f255f9e8fc8a479cdaf3af0578548233fbf255f3570578548233cd5f15717317e4abf4c5f8548eafd37bef72f7077bc3abcadc3d5f56f1c75f95fc34bc10960841adcadc3a2f0c10828bd345e2a2f4e6eb9ea4755c9aae4d57a62bcf7ad6af8afcdfd39d7f0bf2d5fa627c264753e9bdf5fcbafcafe1abe2c0892044177e5723abf3d5f9e87d39b9e7991d4f26a79353e989f3df5fcb4a6bb2db2bb35b35b06aa4aa419adebaeeb6eeeed6e9ab74debaee18c048e0241b6caec56e5bd5b8602416ee6ee7525524029bc048eb5ce6dd9dd95d9ad9ad835cc5b85b85c8211aebb2bb15485482b5d772b72c730123809055b9449eadd39b765767b67b60c5b86b5f770ebb2bb15496b1ee16e58e6224f112388904409e02470120a894defbacb6cb525bfab35b3549735525520cdf5b85eaeaee4f69056b97b937a4156e5520be75ac3ade28ebc935a47012380905f49549eaa4f4529cf5b3570a2dc315208b924048eaa5301208a93c5496aa531527bef4bb495481482024198212de8a531527ad75e55e55e404495a194c4c9e0e4b4a4e7afaafaafa2d7d151ea62f4fabaaba2f7d26aeaae8b5f55f454d5f57f2473042582105ce9ce8aa74f53a7a3d4e7575574517a48212c10822f4f17a3abd4c5e9ef5aebeabeaba8ab57a6fa9cebe85e96af53afaafa12a2ad4ea6f7d7d2eb6aba8b5d55d4b5811240882eb4ad4555a7aad3d0aa73adaaea2d750b52d75b4a54556a5cc0892044152a98953df5d4b4a6beab6975749afab7ad7a57a0120cdeb6fa9d7d0bd2d5ea6234f7d6d2eae9273d7d5bd6bd2bd005066f5b7d4fbeabe95e80282b9abd4ebe85e85e96204f5abd4defabaaba2d5d16ae8b5741aba38051402835f4947a44a5a3d4e62f4294b57a98bd3df795d94a9409410425805066f44a98a53d6baeaaeaaea0224ad0aa6254f06a5a535755f40b4b03a49ce52d5f57f56f57f2d29afeade5d5f26bbab59756c939eafaab9353c7afeace5d5726a78e52d7f57f55f57f0212d28fd317e7ad75fd5bd5cc04495a134c499e0ccb4a6adabd8159606c939ea7aaf80b9203c729463 (by decide +kernel)
  have p24 : safe 11 sphereTable cfg 0x3601360136010101010114 :=
    checked (by decide) validData 21 0x1afeafeebe53e9a9f4d4f91fa7357e17e7abf4c5f9ef5ad5f9bfa75f95fc357e9d7e09f0d4fa6f7b7f2fb7957a6abd355e6de6de0b6f0673adeede55e9aaf4d6abd3adeade17e13e7ac4f92b53e9bdf5fcb4a55f9bfa75f95fc357e9d7e57f0d5fa6f7d7f56e56f0eb78b5bc33abf22f22f0568fd398bf2af0af3ceafd317e7beb72b7875bc745e98af3d6bafe57e57e3a1f4c4f9e0fcb4a7bb95ba6add356e6ee6ee0b770673aeeeee56e9ab74d6add3aeeaee16e16e0ac479eb56e5120ab74e6f7fd63d70fdb9dba6ffee4ff70deb96b97b93356e55e5520adeb5c35ee4cfdbb5b15b86f56e55e5520ae7adc9d6e1ab74def5cfdc95ee4ab72b705eadcf46e46e0a2f2e73f6cf6e1bb70d5b95797356e9ab74c5b85b822bcb56e9bdf5b95bc3adc3d6f1c17975bc55523d6f0d17914828bd398af0a90557a62bcf7ad6afcafc957e6fe9cebf85f96afd3afeafe5a9f4defafe5f5f2bf2b9066afd343e4320a1f4e627c264153e989f3dedfcb4a4e757e6fe9d7f57d055fa75fd5f4157e9bdf5fd5f95f95795f49afa49575fc357e1951f95e91ea6547e9cd5f85f85e8a157e98bf3dfd7ddfde7dd79d7c353e1bdb28ab4b5f37f39f29f36715ed9455a66d7c3bbcbfcb3c53e1ae5156953eabc53e53a0a55e93598b2bd4f86a7c39d9e2dd23d2252d2573e1a9f2dd23d2252d257a9f29d05e8fc347e47a0ce7efde99e98374e1955f95395282598bf0d5fa6afd317e17a0abf4def5aebf95f95a8ab6fe57e5b7f37f2e73afe17eaea2ad5fa75fd5fd5d455a9f4defafe5f6f7777af76e76f0d5786f6aa2a56dbcadcad4175e55e56e2bd5a8a955e3ae6dbc3b5c55e1aaf3eb72b786ad4b56a4aad1caabc355e1ced72d72db0aedc376a095d786abcadcad412bd5795682f42e1a17217050a8b39f6f777796257e5c36de56e52e4ae625c352e9a974c4b84b82254552e9bdf5dcb4a6bfab79757c957e57a2abf37f4e6dfddf4157e9abf4ebf84782234151e9bdf5bcbabe49cfdecaed35769abb37b37b05be8339d7b77b2bb4d5da6b5769d7b57b0bb0bd056210f5abb2bd055da737bdedbee82f6ceecf9ffb27fd86f6cb6cb7419abb2bb2bd042f5b61afb267eedae8aec37abb2bb2bd0433d764ebb0d5da6f7b67ba0afb255d95e82f5767a3b23b2d1e8339fba7bb0ddd86aecaf419abb4d5da62ec2ecb17a0abb4defeb46b66ca0ceed16d97282f54a54a5be75747bf4bf61de52fbd15d86d94b57654a0cdf5d49afa3a6b38759456ca5aa5156d91d91296953a3a2515529e894b44e1a251512a6894144a9cfd2952a6a95354a98a53deb5d752b52d5a9ba9ba9339d750b52d5aa75d55d4b52a9bdf5d4baea56a56a4ad5a90aa685539f952954d4aa6a55312a7bdba9694b7d56d2eae935f4db4b6ba49ce52b7f37f29f23f4c5f9eb5d7f2af36f4eb7ab786abd313e1261a9f4defafe5a535fd5bcbabe4ab73774ebbabd86add3aee1161a8b4defad65d5b24e7abeaae4d4f1dbfab39755c9a9e394b5fd5fd57d5fcd8cb4a9f23f4d1fa73f7e57e9abf4d5fa62fcf7ad6afcafc157e6fe9cebf85f96afd3afeafe5a9f4defafe5d6f2b32b3256abc84d34269cfc9949a6a4d352698933dedccb4a5bdab59756c9af66d65b5b24e76beaae4d4f1eaf9ab92d3c729463 (by decide +kernel)
  have p25 : safe 11 sphereTable cfg 0x3601360136010101010102 :=
    safe_split validData 0 (by decide) p23 p24
  have p26 : safe 11 sphereTable cfg 0x360136013601010101031d :=
    checked (by decide) validData 19 0x2af55f4af41afaafaafe0a020c339b7d2bd2d5e95f273afaafaafe08820c35f4af4af410abe4e6f7dfd2bd3d5e9f5f57f4af4f57a786beabe91f9012614041867357a57c9dbd5bd2ede96af537beaeaaeaafaaf9210d7d57d57f37f242148222c1107575574d7cd7c9086beabe91f82148222c11075755748fc10a3e2511168f934049a232d1f0a88830441ce6d75574af419abd255196088357a57c9abe4e76f56f56fd68c308a20c1106157c9bdeb5d7d2bd2ebeade95e9ebafab7a57c4049bd739d7d57d2bd2d75f4af4b57c5244ce75f55f4ef4af5358823d75f4a74153c9cdef57aafaafa4d7d57d2673b7a7d7d2d75b55b55f55f415aeb6ab79598615665661ac204890241dad5ed2ef06d995982b0d6d2b22b22575b4abc1566585e04890241dad5ed3ef05d9961adaada5260855916f4249a024d091284c942418120e736daadaefa5b732b30c2badaada526086b695e96acc15cd49920483ada5645264ad4982a4c35249a923d492736daefaee64b730575b55b4af4b5a93066248f104789224499224830241a924defafa566566185f91591eac8f4649cd5e8591eac931647bebe9b99598614649dbd3d6b4a6be95d95e95d8eaec7186de95d15d0e75747b7a37a1dbd0f39d7d57d2bb37d2bb1d5da630ad5d275f55ecdec1104186beabd95d8220830aba4e6f7ddd5db3dd2dd2db1d7e9335d638c36f4aecaec177a57a5763cd558e357a285ebf496ba57a4abd4eaeaad8eaac15561aad14eaf4957a4beee9ed82f6837f44dbd2bb2ba0c2fbfa4aba3d1d11d168a879cdae9ae9ad8eeec975659dde92af4aecaacb3cd5e9558f357a4aba4c5d05d162a875749bdf5b55ac7ad6ad608411160883bdabda0deb22b0435b55ac75560bc111608834549cdd69558eab5355a9aaa4c551ef5ad5e95d1bd2736fa57a5aba4dbeabe96a6937bebe9757556c757608120edeadd8090615743aba3d0d27373a5363a9d4d4ea6a6931347bebe9694d755755ab6ab56b2ab066f5ad5d95d8215763abb0edaaba95d16f5760aba0d5d12aec75761b7a37a3aa2aa2024de82c75ae73aeaaeaed65569ad75ed5ec10a8b1d5d86ae8a28f5749cebaab5ab586baf60d7b57b042228f104788a1c458e2283af61a8a4defad6556556185f51551eaa8f4549cd558551eaa931547beb59b59558614549dab3d6baf65764349d9b3cbd96949cf5fcafcafc547c98be3eafab38aa7c10441b9e39e154f1ea78f47c9cddf9538aafd357e9abe4c5f1ef5ad5f95b8aaf8df939d7f2bf2d5f275fd5fd5dc55a9e4defafe5d6f557155782048375cb6e2aae3d571e85939b6f377293256a5d352c98963df5dcb4a6bfab79757c957e6fc9b7f2bf2d5f26238f7d6f2eaf9273abf37e4dbf95f96af93afe6fe47e1855f26f7dff2bf2a72deafcf47c44c5a3e4e6afca9cb57c98be3df59cd9ca7c30a264ed39eb5d772b72164ecb9e5dcb4a6afabf8b79657c939ca5 (by decide +kernel)
  have p27 : safe 11 sphereTable cfg 0x360136013601010101141d :=
    checked (by decide) validData 13 0x35fcafd5fc8fc1afeafe0ce76fcfabe53e0d5f55f23f04357d57c8fc147e98673b7e57e0abe4edf95f82afd37bd6b57eafe57e0d7f57f0673afeafe0d7f2bf055f273afeafe0a9e4defafe5d6f2af06b7ab7957821adeade75e55e7850f2619ceb79b7957a61ade55e0d6f2ae2e73ade6de53e53e7cc35bca7c153c9cdefafe57e0d7f23f06bfabf8339abf2be4edf9efafe5ad2957eafe57e0d7f57f0673afeafe0d7f2bf055f273afeafe0d7f2bf06bfabf8339bdf5fd5fcafc10d7f57f23f0435fd5fd5ac70ce76fcafc157c9dbf5bf055f26f7d6f56f56f0435bc8bc1adeadeade0867355e55c9daf3deb5d7f55f2bf06af90f8357d57d57c10ce6a7ca793b3e7bebf9694d772b706bbabb95b821aeeb6eaee56e0bd042619cebb9bb95ba61aee56e0d772b62e73aee6eeaee5160a8b3e61aee5160a8a4e6f7d6b2ab06b5915835ad5ac19cd55955276acaac15569bdf5acb5d7b55b25273d7f57f29f55f23f06afaaf8339abf2be4edf9ef5aebf957ab790b835bd5bc19cd4b94b2765cf7d772d29abeafeade5d5f24e7afeafe57e0d7f23f06bfabf8339abf2be4edf9eface5aebbaab929abea9e39ca5 (by decide +kernel)
  have p28 : safe 11 sphereTable cfg 0x360136013601010101021d :=
    safe_split validData 1 (by decide) p26 p27
  have p29 : safe 11 sphereTable cfg 0x3601360136010101011d1d :=
    checked (by decide) validData 22 0x6bfabf94faaf94f8357c8fc8fc147e98673b7e7ad75fcabd5bcabc1adeb5eade55e0bd082619cdb795796abd5bcabcabcb5ce75bcdbca7ca7cf9854f94fa737bebf9694d7f2bf57f56f1ebfab78f39dbf3eb796bafeabe4a55babb95b835dd6dd5dcadc17a084c339b772b72d5babb95b95b96b9cebb9bb9bb97b95b9731107cc35dcadcadc10d772b72b7055ba619cdefbee56e7ab73ebbafb95b9eadcf0d7757723722f2c282130ce6adcadcadcabcb9cedbadb976bcb56e9bdf5bcdbcbbcabcabcb7cc37bd5bc8bc8bc10beb7917917828bd30ce76bcf5aebf95faaf95f8357c87c87c143e98673b3e797f2d2939ebf95faafabf9357d5fc99cedf9f57d57d5fd67ca7cface2ad21abeabe47eb3e44e2ad4f9e90d5f55f23f2272d28fd30ce6afcafcf57e57eb7e57e47e985520a59cedfad38aafd37bd6b57eafeafe5d7f57f2e736fe57e5d7f2bf06bf95f9739b7f57f2d4f94f94a0b39bdf5fcbadeade56e55e56e2ab7152b0d6f56f2b75af217155b9e9586b7ab7abbabb8a85c95a104c339b6f29729714aa5d352eade56e56e2a1725739d9759716cb8aa5ca5d39bdf5dcb4a6bfab79757c9afeade5d5f24e7576af65760d7b5bb57b2bb05e81130ce6decaecb576af65765765ae73af66f66f66f65765ac421f30d7b2bb2bb0435ecaecaec1576986737befd95d9eaecfaf6bf65767abb3c35ed5ec8ec8ecb0a044c339abb2bb2bb2a42e73b76b765dbb2d5da6f7d5b35b55b2db2dd1d5295296f0cc35ecdecbecbecf5767cc35ec94d672eb38b66d76d76cb6cb7470bd1dafd91282b486adaad9529129610d7b2bb052f44e5d6716edaed9ed9168e8ec9086fd9356d56ca9410d7b23b052f4489a044d121689cb4482d6716736b65765760cd5d9229cb54e1aa7155d95226a9139dbb5bb3a52a52a53e6a9c50855226f7ad75ecaecbaf6b765767aebdaddabd95a1681137ae73af657656e4aebd95d975ecad0b9cebd9bdabd95d9731087aebd94d82a5139bdeaed5ed5dc9af6aee4ce76ecfaf65aeb5ab59ba97a95a95a8af9842adcadc95ab7255b8b5ad5acbd4ad4f086bbabb96b42e4ab716b5ab59ba821aee5d7757715685134089a14250b928505aae2ce6daca5ca5419ab72d4b92a5c352e2897254b86a5c552e5289a944e765d65ce54a54a54f9a9714215289bdf5dcb4a6bf95f9578f7fd7bc757e7d7f57f1d161739abf2bc4edf9efade6de5de53e55e3be61ade45e0a2c4e76bcf5aebf95faaf90f8287139d9f3cbf9694abf57f2bf06bfabfadf95e10226f586736fe57e5d7f2bf055e273afe6fe51e51e7cc2a3137beb79757c939ca5 (by decide +kernel)
  have p30 : safe 11 sphereTable cfg 0x360136013601010101011d :=
    safe_split validData 1 (by decide) p28 p29
  have p31 : safe 11 sphereTable cfg 0x3601360136010101010101 :=
    safe_split validData 0 (by decide) p25 p30
  have p32 : safe 11 sphereTable cfg 0x1360136010101010101 :=
    safe_split validData 10 (by decide) p22 p31
  have p33 : safe 11 sphereTable cfg 0x36360136010101010101 :=
    checked (by decide) validData 2 0x1cabf5 (by decide +kernel)
  have p34 : safe 11 sphereTable cfg 0x360136010101010101 :=
    safe_split validData 9 (by decide) p32 p33
  have p35 : safe 11 sphereTable cfg 0x136010101010101 :=
    safe_split validData 8 (by decide) p21 p34
  have p36 : safe 11 sphereTable cfg 0x3636010101010101 :=
    checked (by decide) validData 4 0x1cdbf3cabf5b7e71 (by decide +kernel)
  have p37 : safe 11 sphereTable cfg 0x36010101010101 :=
    safe_split validData 7 (by decide) p35 p36
  have p38 : safe 11 sphereTable cfg 0x10101010101 :=
    safe_split validData 6 (by decide) p10 p37
  have p39 : safe 11 sphereTable cfg 0x1010101360101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p40 : safe 11 sphereTable cfg 0x136010101360101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p41 : safe 11 sphereTable cfg 0x3636010101360101010103 :=
    checked (by decide) validData 23 0xfdf1df1df463f7df7d13be8f5e75f08104677d17bfffbef93f7c93be2be895f463f7c37cf7f9e79f0410465fc57c104d495f463f7df7d13be88df3ded6fef7ff1fef9a77c77d13de3de3be3b4ff8e7fc73be6c63f7df7df7de7cf4c4efa3d79df827c27c11f5e37af1a913e188104cfa2f7fdf15f446f9ff7df7c9fbe495f446f9ed6fce7cf011047f39f38339e181107673e7080a2f23e191104088318fce7ce47e7be7a23022481104e78cf9e73d18f4e79e0813e227c3122081104cfa2f7fdf7df37ef9a77c57d12be695f463f7c37cf7fde7df01104657d11be7b5a94fdf7d91cef8efa27fd8f98f893be190104ef8a77c969df2631fbefbefbefb239e277d1ebcebcebcf1c8c4fdfc37cdebe48c409e20413befbc3be10208cef92624739df462f7ffe7ff7ff7f91fef93f24708fef93af85fc6fc524708cff8ef92f3fe795f24af8a48f18fdf7df44efa237c32473be8bdfe79ef9f38ff3c49fcfbe78278271841342083d3853c1041194f463f3c33cf7b5bf7c77c47c46478c7efbefa277d113e132399f45effbe2be88df3fef8afa237cf6b7efbef8ff6473be23e89d91c8fa31f3e13e7bf6f82f9ad4a7eb3eb804823facfac19d70c0483b59f58405179d70c848202418c7eb3eb23f5df5d118091c048275c624f3ae8c7ab3c4bfb0eb9a664931a2c63d5de2c62d188c449e224710278091c448202413128bdff25f24df9269c914944a49a52518fc90c93dff25f25ed856412474f4e14a7861241392784934048e0241f927841363129288c93dadfb23b22328c7ec84c9efdb20b26b7ec88ca2264f0b26a5273fdd1dd47eebaebae8bd7453ba8bdff7457511ba7f9d79d17ce8a67467452ba895d463f74374f7b5bf7477477445458c7eebeea2775113a13a289524cea2f7fdd15d446e9ff7457511ba7b5bf35f345faa29cd1cd44ea8a45518f957953ccaa2254f7fd5155446a9e154d6a53b74375d7477517bfee8aea2374ff3a29a88cd3dadc7a4fdd1dd10d463f74234f7fcd14d44669e134d6e3d24e7fba3ba3ba8c7eebeea27751ebaebaffaffaf3a4a7ee9b11027c4eea2f7fdd7c534ae8a29a57518fdd0dd3dfe75e75ef5d74114deba4a7e29e104d8c4a2a2314f6b7ea8ea88aa31faa12a7bf6a82a9adfaa22a88953c2a9a94e3d6dd08d3c269a074939ca5c7edbe13e785f37e78e7a3f3c27cf7edf05f35a94edf0df75f1df45effbe2be88df3fcf8a7a233cf6b71f93f5c75d1fae1167bfe58a5a232cf0966b71d9273e3f63727178fb7c37c21cf7edf04735b8dc9c5e394bb7c37c37cf7fdf15f446f9fe7c57d11be7b5bf7c77d1fbe13e7bf6f82f9adf9e22688933c299a94e3b6db08b3c259a06c939f17b1f80b9203c729463 (by decide +kernel)
  have p42 : safe 11 sphereTable cfg 0x3636010101360101010214 :=
    checked (by decide) validData 14 0x237c37c57c77d17bf6f8cf8afa237cf6b76fbef84f9efdbe0be6b4e78e788f8898718fcf09f0930ccfa2f79df15f446f9ff7c57d11be7b5a94edf7df75f1df45effbe2be88df3fcf8a7a233cf6b71f9275c75c75c42c38c7ebbab8c58459f1116198b45ef39629688cb3fe58a5a232cf6b71d9273e3f63727178fb7c37dd7c77d17bcef8afa237cff3e28e88c73dadc6e4e2f1ca5dbefbeebe3be8bdff7c57d11be7f9f19f15f44afa31fbe1be7bdadfbe3be3be3fe22649d334e99a98c7efbc99277d1ebef3e13e7c4cfa2f79df15f446f9ff7c57d11be7b5bf3c73c44d12268c7c98499efda60a66b529db61b6eb63b68bde76c56d11b67f9b14b44659ed6e3b276dbed8459efd960966b71d9273e3f63727178f8fd8dc9c5e394a3 (by decide +kernel)
  have p43 : safe 11 sphereTable cfg 0x3636010101360101011d14 :=
    checked (by decide) validData 23 0x3b7c37dd7c77d17bcef8afa237cff3e33e2be8c7ef86f9ef6b4ef8ef8ef8ef8318fdf75f09f09f05267d17bf6fbef8afa237cf6b7e78e7b673678673cf23e891f1c8f9318fcf7cf44e7a3d39d3c333e889f3c4f8e27c913e789f1c4f9267d17bfef8afa237cffbe2be88df3dad4a4ef8ef8ef8ef8318fdf63f63f77f0ff0df34479ed0f5f24fd7c93be8bdff7c77c53c53c1695f463f7c37cf7f9f63f63f7bf7cf04f35e70f9f27cf92729e88cf3daddbefbe13e7bf6f82f9adfbe23e889f3c2f9a94fd71d76d66d70ceb9e43d12103c63f5df5d13ae8f567570fbbbbbbbf93e7c94fd734fb8ff8c78c482731e399f25275cd8c4479e22073ae31209d7462f7fd77f77f77f71b71f73cfb9f1887eb93f5c96eb66b60cdb866dc3dae49d71d705e75cf2ae2ae094f3631fae1ee1ee08d7246b9275d17bfcbbdbbdbbef93f7c94fb67567560d3d3c329e694f14a78718fcf7c905e13cd392394f14904a7a31f9e19e7bdadfbe3be3be23e49d90631fbef3e49df47afbcf8479f1ebe689f24cfa2f79df15f446f9ff7c57d11be7b5bf7c47c464123e8c7cf84f9efdbe0be6b52939cef8ef8ef8ee8318fdf75f75d17d75e77e75d19d1850853df14953d78d2be195f0e253be8bdff7c57c7745751295f463f7c37cf7f9f79d1bd79e7be7dd24e29a54f9e3ccf8667c3897bf3af3af0af8651456a7cf1e67c67c1195f0caf8ae8318fdf7c514efa237c37413be8bded6fdf1df1d71d504a7bdbbc7bc77c45c98bca7fc7dbe3be7b4f78f68f68a53fa39dd34247c723e1c63f7c77df54589df47afbcf0cf8627c27dd7c67d110e7944f862741ebc689f0caf8f9779504cbbca83112e7a44f8e27c333e8bdff7c57d11be7fdf7d514afa237cf6b7e7bfabeabea92d2ff67d67ce117148a8a969cf1cf04645c322e22e09151631f2e32e8997444b84b82254532e8bde75c55d11ae7fd7157446b9ed6a53b7df7dd7c77d17bfef8afa237cff3e29e88cf3dadc7e4fdf1df10f10f14868318fdf7dd14efa223c23c511a098f45ef39e29e88cf3fe78a7a233cf6b71f9273fdb1db6db6dd04ed9e41113ba39041631fb6fb689db47adbae83dedd69d747eb61f5b0d3f6cd3f6ff63fa32a484ca9293b66c62210f10829db1dd04eda317bffdbfebfebfdbfe829687ed93f6c9d74d7419bb0cdd87b6c93b63ba0bced9e56c56cd2ba0c63f6c36c36cd1ba09db45eff36f76f76f7a0fd5253ee86ec3eb42b61955252674728e194517a29b18fc57c535ff14d38a29bb15b145352674728a29c53ca29a51c328a294544a28251518fc50c53ded6fd51d56f51f510445e754d8c7ea8eaa27551eaa32af2a78843e265517bcea8aaa2354ffaa2aa88d53dadfaa3aa22a8915463e54254f7ed505535a94edd0dd75d1dd45ef3ba2ba88dd3fce8a6a2334f6b71e93b75f74234f7ecd04d35b8f4939ca5 (by decide +kernel)
  have p44 : safe 11 sphereTable cfg 0x3636010101360101010114 :=
    safe_split validData 1 (by decide) p42 p43
  have p45 : safe 11 sphereTable cfg 0x3636010101360101010102 :=
    safe_split validData 0 (by decide) p41 p44
  have p46 : safe 11 sphereTable cfg 0x363601010136010101031d :=
    checked (by decide) validData 19 0x13bafbadbadbadbe3be2048bc240830c63f747751fba8f5d75d75f75f1df44411f108820c3f7517bffe8ee927749fbaffaefa8f5d27ae92debaeba6f5d3631fbadbadba6edd34eea2f7f9d79d79f1bf1bf1df24e19a9f3e7c4210830ebd7bd3ffe9fd75d75d7496a4211a1083ebaebaebee86184a10610830c63f75f751fba8edd6dd6df6c30c23083084187eea2f7b5bfb47f473ba6eed6fd1ffe9ff74dfba6eed6fd1f6e9bb74dffafba3e44c7ee9af20489020e31fbafbafbaf3a7a63f751edaefa3f5d37ae9be75e749f3a8c4411e2083f3a8bde775d751dba7fdd7dd27ee93d751dba7b5bf35f347cc74c74c968409061f9af9a0ff37d334f98e99a10812240907b35f34fe26de62a669933c21224890244891244c922418120e31f9af260fcd79306264c9f261fcd1f31f30c2648ff9a6992463d35e4c1f3a3260c4491e208f12448932449060483f3a8bdff75f74dfba69d215244a91a54918fdd0d23dff75f4c74c30f5d476e9ed6a53f75f6c7fba3b43b439f6eb6d82768f20489020e31fbafbafbafb639e3f751ebaeb6eb6f168c4fd6dd6c1eb6084411e2083fbafb6104184ed1276918bdfff5ff5eedef46ec73ba49cb1c7ff4f887ee93af5aec6e9aec7d7638c3ff47e87fba4bffe9e56892b42b4694a1e31fbafba8fdd446d06d1a3287fba8bdfe75eedf2cff3649fcdbcd83e6c10842342107d35d2c52c1084184a5231f9a1947bdad3bafba3b42344c63f75f751fba8f5d75b0820c3d74d134489a1fcea2f79dd75d476e9ff75d751dba7b5bf75f747fb63fdd7db0120c276872348c7ce84d1efdba0b46b529faafb63b6187eabed8276c13b419da24ed8e76c3daadb609da3c852240913b4490a1c858e42830141c63f55f551fb6fb6084c58e76c33b431479da463d55e2d1eb6316884451e208f114388b1c45060283f168bdff2df2cdf9669ca14a44a51a52918fcb0ca3dff2df2c72c30f4b47659ed69db7db11a463f6c268f7edb05a35a76dc6d1d367e5b352939cef8ef23f7dd7dd7c5ebe2fdf45effbe2bc88de3fcfbcf8be7c533c33c295e44af231fbe1bc7bdadfbe3bc3bc22c2c63f7df7d1fbe889e09e144b13e7d17bcefbafa3b7cffbeebe8edf3dadf9ef9e2fd714e70e722758522c8c7cbbcb9fe5d112c7bcebbaba3b5cf0ac6b529dbefbeebefbe8bde77dd7d1dbe7f9f74f47679ed6e3f24efbef887231fbe11c7bce7ba7a3b3cf09c6b71f92739df7df1de463f7c77d1fbe8f5f75f15f0c3f7d17bfefbe39a578518d2bc8c7ef86f1eff3ef3e33e187a3a3b1cf6b4ebbeb88b231fae12c7bf6b82b1ad3aee2e8e973f2b9a94e3f0df68f3f279a8fc939ca5 (by decide +kernel)
  have p47 : safe 11 sphereTable cfg 0x363601010136010101141d :=
    checked (by decide) validData 13 0x277c77db7c37c18c7efbaf8af83f7d17bcefbafa3b7cff3e33e0f9f79f07afbaf8318fdf6df1df04efa2f7b5a77df7db7db7db7dc7c908631fbefbe0fdf47afbafb4fb4f8290f9f45ef3beebe8edf3fefbafa3b7cf6b7e78e783f3df3c1d9ed9e0fcf7cf05fc7d1e264c63f3df3c73d10fcf47a7ba783e7c67c1899f3cc993e7d17bfefbef8af83d7d18fdf6df3dff7c77c1ebe8edf3dad4a4efbefb6fb6fb6db6d8230c63f7df7c1fbe8f5f75f75b75b04e1fbe3be0fdf462f7fdf7df07efbef8af821ebeebe0c63f7db7db7c1fbe8bdfe7de7df2df2c1387a78a783d3d18fcf6cf3ded69df7df6df6df0631fbeebeebe0f9f45efdbe3beebe8edf3dadfbefbe23e0f1f463e7da7cf7edf65f35a94fd71d707ebbeb83b5db5c1faefae0bf85a3c2c78c7ebbeb8eba21fae8f5778b47abbc5a21d16798b1fc5a2f7fcb7cb14b07a5ba58318fcb6cb1cb04e5a2f7fcb7cb07a5a3b2cf6b76dbedbad8cda2f7edb1db15b446d9ed6e3b252738df7df15f7df45ef3beebe8edf3ccfbcfbafa31fbedbe7bdad3befbedbedbe0c63f7dd7dd7c1f3e8bdfb7c77dd7d1dbe7b5a73df3dc5d18f976973dfb5d95cd6a538fdb7df7da3cf7ecf64f35b8fc939cefbefb6fb6f8318fdf75f75f07efa2f7fdf7df15f07afa31fbedbe7bfcfbcf83d1d1d8e7b5bb5df5dd5c65d17bf6b8eb8aba235cf6b71b929c7ec5e39ca5 (by decide +kernel)
  have p48 : safe 11 sphereTable cfg 0x363601010136010101021d :=
    safe_split validData 1 (by decide) p46 p47
  have p49 : safe 11 sphereTable cfg 0x3636010101360101011d1d :=
    checked (by decide) validData 22 0x46fbef8afbefa2f79df75f476f9e67dd7d1dbe7b5a77c77db7dc7c98c7efbafb4f9267d17bf6f8ef8afa237cf6b4e7be7b67b67be7b8fa2f0c63f3de7cff9e8f4f74f19f19f3e21f3e8bde77dd7d1dbe79df75f476f9ed6a5277c77d8fc37c98c7efb1f8af93f7d17bcefbafa3b7cff3ef9e3f4f47679ed68df69f3f2f9b8fc949d77d76d76d77d710845e18c7eb8eba3f5d1eaeeaeeae3ee3ee32e4a4eb9b11107c43f5d17bfebbe79bf5dfddddd1eae4f5725bd5dd5cde9e6c63f5dbddb5c9dae49d745eff2ef2ef2ef2ef6eeae29e695725273cf39e6c4310f4f47679ed69df7df6df6df278f9318fdf75f75f274f93e7d17bf6f8efbafa3b7cf6b4efb8fa3a7cfcbe6a52739df1df6df6df63f6df1df0df1dc162f484b18fdf75f75f63f75f75f15f17f79f75f18744421ef494257cd8a425fbe8bde77dd7d1dbe7f9f79f63f79f19f1bf1df24e39a533e7c5212f9f69f17f15f1473521f3e7f9f3cbd7dd1c58c7efb6fb638a77d17bdad3befbedbedbefbedbedbedbe3be2088bc237cd2f17262f0c63f7df7d1fbe8f5f75f19f79717afbafbaf8cfa2210f094cb92fede197f1faf9b10f9f45ef3beebe8edf3fefbafa3b7cf6b7e7beb8bf3df5c7dc75c45c9684bc5dc5c5e2e2c63e5da5da5c5d2e2f9745efdae3aeeae8ed73dad4a46fbef8afbefa2f79df75f476f9e67dd3d1d9e7b5b8fc93befbedbedbe2edf1631fbeebeebe2f5f17c7a2f7ecf1cf74f47679ed6e3f24e73b6fb6db6db6fb62088bc318fdb1db47eda3d6dd6dd6c7ec7ec66c949db362210f887eda2f7ffb1db24ed93f6dfedded1eb64f5b25bd6dd6cdeb66c63f6db6db6cddb669db45eff36f36f36f36f763f67f5b75b15d1ca386514d38a7b4ad92938a6c4220a18875dbdd9ffecfeb6eb6eb64b5251cde8e2f5b77b75b14735218c7edbeda3f6d1db6df6db618e6a43f6d17bdadfb6fae4fdb6f77f73feb9bf5cd4edb6f76d7353b6cdfb6fae3a88a5e41112082c63f6df6df6de5c94c7eda3d6ddddd5cdeae6a7cdbcb93e6d188843c420be6d17bcedbada3b6cffb6fb64fd727ada3b6cf6b7e5bfbbeb8eb92d0ff77f737ebbeb92d22e49d7178bb8bb7ab6a9a754f22a89170c8a8a454922e1f15478b8a10c63e5de5d1f2e8e977971971973e21f2e8bde75dd5d1dae79d7757476b9ed6a5277df7db7db7c7dbe3c63f7dd7dd7c7ebe3fdf45effbefbef9e3f5f463f7db7cf7f9f79f1fe78fd3d1d9e7b5bb7df7da7cf7edf65f35a77dc7d1d3e7e5f35293befbedbedbefbee1e8bc318fdf78f3fefa3d7dd7c63c63cf887c7a2f79cf74f47679e73dd3d1d9e7b5b8fc939ca5 (by decide +kernel)
  have p50 : safe 11 sphereTable cfg 0x363601010136010101011d :=
    safe_split validData 1 (by decide) p48 p49
  have p51 : safe 11 sphereTable cfg 0x3636010101360101010101 :=
    safe_split validData 0 (by decide) p45 p50
  have p52 : safe 11 sphereTable cfg 0x36010101360101010101 :=
    safe_split validData 10 (by decide) p40 p51
  have p53 : safe 11 sphereTable cfg 0x10101360101010101 :=
    safe_split validData 9 (by decide) p39 p52
  have p54 : safe 11 sphereTable cfg 0x101360101360101010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p55 : safe 11 sphereTable cfg 0x3601360101360101010203 :=
    checked (by decide) validData 12 0xd3f5df09f3c2f9b73d73c3b9e1acf4c678678627cf59e989f3df77c17cd6a5377c37c37c22c35be9bdf4fc17c94be98df3e9fa9f82586949e98cf3dada7e4dd75d70eed86b5d31ae1ae78db0d6ba622cf7dcb5cb3525a632cf0966b69d9273d3f53726978f77c37c21cf7ddf04735b4dc9a5e394b77c37c37cf7d3f2df252fa637cfa7e0be0be484135297d31be7b5b77d74c95be989f093256fa627cf7ddf05f35b7cd74c04496a134c499e14cd4a69daed8459e12cd03649cf4bd4fc05c901e394a3 (by decide +kernel)
  have p56 : safe 11 sphereTable cfg 0x3601360101360101021d03 :=
    checked (by decide) validData 25 0x3778b783bba2add4c7e87ebaebae8ab7531ba0a46e9a91ba6add4c7eabe84e84e8a9abe18dd346e9e9aba38dd34409e20415ba9bdf7757745dba5bc5ba5ba0966f4ba98dd3e9ea9f29f0617494d3d73d73d142e9292f9f53f6df25e3b7ab7abba4add3c2e82e8a174d6a5d25d1669b3a3afd2fd056e96e82953a9bd4f83f82f9211cc209a104173a73a2a9d3d4e9e975398fd0dd041352b7531ba7bdadbbaddcddc1aed5ed5dd2dd15b7f470ceee9afbaadda5da5da0cefe8f754d796f6b77b7682bb937ade2de0dab7871ddd1d6e96e90a8b39f6e6ee6ee6ee0c4e8ef9f6d76d6ed3663f472fdd7d5176f36a8b31ba38dd05bdbc27c71be68ed095144e9e374d08d7697687a8a15ba68ed09d144a8a374d0cc4e8e374d5ba989d09d244a8aa7537beeeaee9e97531ba785d05d242a8a97531ba7b5bbb9bb83dea2efd1eeab6b36b06f6ef76d7346bd4bd4bd4d0afd1eea96a9ed9811240882f34b54559a7acd3d0aa73edcddcd2cd2c1be7dd45fdcfdc1eee6ee0e63d456f976f70973e63f3ad3c13a2cc4f867faadac1aa2cc6b86d52a5ea5ea0af5342a7475aa6cc0892044152a98953df755754d4aa98d53c2a9ad4a6ee86e86e8468eb7537be9e82e9297531ba7d3d53d04d1d2935319a7b5b4f49bbadba5ba0120cdeb74835398fd0dd0091d2374d5ba988d3df735734d49a98cd3c269ada7a49cf775775b75b7535ba980505ef5ba5ba9cfeebee8bf7451fadfa5fa2ed5252b74d98ff77f757246b9a91be68c6e8e37455ba98dd046e8e014500a0add4c7eabe87e8bd54354d48d5052374d1fa1fa10a28fd344a92978ff77f09725237cd1a7d37d0fd054a9295ba6add4e757471ba68853c6e8e2145102780514428201415ba9bdf6f57749bba4efd6dd276e92ff76b7a0ddd277da9e83b7497edf0c7b747bba78a58a0dc53d62a6d5ba7cc028a01414ba48a6a5d4e6374314d5ba98dd3df6f56f56f45baa4a7e29fb15b14d7fbf7bf5df3c2b929d8e78f9e8f6f4ef4af414aa4a554d2b14f58a7cc229a114508a084134028a014148a98c53dadbaabaa4dd5256a90aa731aa12a48953d6aa6254f7dd505535b7d575404496a154c4a9e154d4a69eaee8469e134d03a49ce5 (by decide +kernel)
  have p57 : safe 11 sphereTable cfg 0x36013601013601021d1d03 :=
    checked (by decide) validData 23 0x15fc5fcbbebbcbbebb208ceb78b79f65ce5b6537ade4ceb7893ade4deb7855bc2b5ab7895bc4adf2df4d9f99f99c8eb6493adf2673efc1fe1fe1f238f91c23fbc1be1be1b238d91c237bc2b7af06f96f06c8e364f08c6f9a9a7c5fc5bc6ad94cf778b7834adf0df0c6b7837cf1b21b239c335be9d7e57e26bf2af129bfc1fe48ff3eef1a37c96f7f75f247f87f8237c27c14adf4e637c5abe18df346204f1020adf2ff2df0813daa2473adf256fa737bedf2df9df2dfadc8f77c99db91c23bfcbfe7fc5fc5fc1cee48e11bd7f29f29f13bfcbfd31d39057f0abf853ade25f77cb78f4bbf3bf3b91dec9275fe5be4bd7f9e97c94be4923ce7ff83fc3fc3e4708d6f16f1a95fc5bc4cc6f92b7d31be1923adf4defb7cb7c4dbf5bf2474f9739738359c79e9fa9f8278271bedf2ef13778b78f7d3f05f042f92348413420836f96f8959e7a5f24209a93c30820a4f4d278a93d39bce7c91d6726b39359e98cf3ded6ade2df21f2191e736fc5fc5fc3cd6f16f0ed5fc5fc3cc6f9ab7d313e1323a9f4def5bc4be98df3c2f82c8e97d31be7b5abf8b7804496bdf2d91d6f9eb7cf43e9cdcf3cc8ea79353c9a9f4c4f9efbbe0be6b529bacdacdacdac98f7b36cb6c8e9dac6cd7b97b97c82b24d6ad9256c8eb5c35b24af92d9356c92b6535b20866fbaedaedeedaedb20b76c93b5c30ad72d72d9043378c048e0241bac5ae5ae7bd6b860241bac5ae5b20a014deb5c341208090673e6ce6ce6c1f3e14bde5de471b26fd927ec8e9decdec1ef6377b36b36b06d6ef90f91f7c9bb649db21b239f6c9a99af72f7357b9649ad5b25b20a56b86be4b64d5b238091d6c9215f25b268091c048eb6535b24867dddddc3e41eb24f591d3f5cdfae1ef70f7357b87c83be4ddb24ed90d91cfb7c54ed70d73dbb5c35c31cd6b97b96b9ab6490cc602470120ad72893d6ba73aec1ee1ee1f24847c82defc11e197bb07c9a3e4911278893cfddc3dc11f367fe0cd34a36491ae18d70dbde55e47ebc1323a7af0ad785ef613648c6c9a364d4d7657e08f0cabdc3dc224178f9057c92daec51a2af73675dc3dcd1af72f7247c923e415926b5bc87c82be531f26a99246c9a998893c448e204f0123889040482a2537bedb2fb2eb12fb9c2db75f73c77247b920f366f66d6267bdc359c2ec91f6482b24b2419beecaec8fb64b6537a4048e02415924929a493524a73dacd9c28d70c648236490123ac94c0482324d1927ac94c649efb6cb92b926bee70b6dd72cf1ec96c93564a6ff72b723dd926ec9fb64f7725720a59256c9e96535b27cd2124d092384134048e12410120a494c649ed6dd95d926ec92b64865398d9099244c9eb6531327beec82c9adbf2bb20224b50ca6264f0b26a527 (by decide +kernel)
  have p58 : safe 11 sphereTable cfg 0x360136010136011d1d1d03 :=
    checked (by decide) validData 23 0x56f16f96fa737bc6bc1be68df35eb7935bc9adf4eaf2ef1a37c37c118813c4082b7d37bedfaff9ebf8f5bc4adf25f4d2fa735bc5be98df3df6794f94f8b7894be9f82f82f82918413420829fc97c104d4a5f4e63fc37c104d4adf4c6f9ef6b57f17717f0ebf874ade356f1ab7cb7d37fe5fe4029bd6f9b39f7e77f36e2ee4db70adf87efe38ff3c235dcddc1de1de08debf8bf8d3afe1e7f7837c37cb7837cf1a24a46f9e11b5ef1b5b8bb835dc1afe1d7f0eb78d5bc6cd6fa75b957967967894b6cf0f778d13e189f04409f678713e1881054fa6f7ade25f4c6f9f778b78104d785f0c208297d31be7b5b739bb9bf87d9cd9c9b77737f0fbb9bb835bc3ade35abbcbfc759e5a20b6737dcf6cf6ef5ff1f6f9a04490224ecf0c2bbcbfc759e6cde3022481106e71679679ef59e181106e71679678280537a1f0d088204419cfb73b707fb9bb936fee6ee4fef1adf3cd3cd3c1cfef1a7ddc5de9eee3577a7bb9bb835de9ade35aa78a7c04410220a56f1a79f6f0ef37e7b67b678b36f2f0fcfb4f84f8731be69d779679aa7c798c0892044159e53e7acf4e7db9db9db831de1b6b737704f84882f6a9f0d4fa73bdcbdcbdc68d514a3bc31be6b44f9f678712248813ecf0e044913e1891040882a7d37beef2ef8777977c37ade1c089204417be4be6adf3d6f9e97d39ade0df3d6fa637cf7dde5de04135e17c30a20811052fa637cf6b529 (by decide +kernel)
  have p59 : safe 11 sphereTable cfg 0x36013601013601011d1d03 :=
    safe_split validData 3 (by decide) p57 p58
  have p60 : safe 11 sphereTable cfg 0x3601360101360101011d03 :=
    safe_split validData 2 (by decide) p56 p59
  have p61 : safe 11 sphereTable cfg 0x3601360101360101010103 :=
    safe_split validData 1 (by decide) p55 p60
  have p62 : safe 11 sphereTable cfg 0x3601360101360101010214 :=
    checked (by decide) validData 19 0x11be1be4be5be9bdf77ca7c97d31be7b5b77cb7ca7c27c17adf4c4f9efbbe0be6b56796790f9098739f4f7cf35e79ab3cb3c19acf4d67a627c24c353e9bdeb7c97d31be7adf05f052fa637cf6b529bbea7e1be4adf4e9f92f86f8295be9bdf4fcb7c94be98df3e9f94f94d86949e98cf3dada7e4ad72d72d720b0e73eaeeb61bd7356b96b8335ae9ad74d9b92d8458e9516988b3c478a22c7116088b0d45a6f7acb24b4c659eb2c12c149698cb3dada7649cf4fd4dc9a5e3ddf0df25f087056fa6f7adf25f4c6f9ea7c11c148e98c73dada6e4d2f1ca5bbe5be1be0adf4e9faafaafaaf8ed1be68823c6f8a20834adf4def5be5be0a5f4c6f9f4fd6fd77c95be5be0bd4f8ab0c30846a54f92fa697d39fdf2df4d6fa6b7d31be7bdad5be5be0adf2df3df2df21f4de84c94ce7dfcf7cd5fe5be6cc6f9ab7d35be9b6f35f35f4da37cd53e989f3c4f8a208313e089f1d4fa6f7adf25f4c6f9fb7cb4c95be9adf4d2fa637cf6b57996996992d59e4269a134e7e4ca4d35269a934c499efba60a66b529bb61b6a761b64adb4def5b64b698db3e9d94d9292d31967b5b4ec9bb65b61160adb4c459efb960966b59d9273b3f53726978f4fccdc965e394a3 (by decide +kernel)
  have p63 : safe 11 sphereTable cfg 0x3601360101360101031d14 :=
    checked (by decide) validData 29 0x76d9ee97eb6db6d96da73dba0a76e9af0adb4d6da6b6cf6cb6c81137ce6dedd69d69d6836f5a1fad87d6c34ffb7db7db7db7db2fb0d50dd15339bfee8214b5edbedbee8216afb2db2db2fb2d52dd15215b63bd7e96a96e8a95ba6856d8695b66cd6d96e8335b69f7b77a77b77a75a75a0dad4f7b0fbd87d69d69d6836f5b35b3553551433eaa0b7ad9adbaa82d1f570d29eba3b7b37b35b355355342d6c76b61b5b0d2d6cdecd54d5454856da6d74f74d6b66b69bdb0db05a56ba6ba688415ed7474ba3b8515c28af6b61b5ad92f8636ba3a5be9bd9bd87e82dd491fa2b7b0c6d86e82d6fa1fa088514428adec31b668853ded6f61b5535535505ad5454a5ae8e19b7b37b37d375242d6cd5415369b55054aa6a5c34b5d1d2b6cb6cb7410b53e9be9ae94ea6a7534b5d2dd4d6ea637414be1add1dad74d7421416a854d42a6a1c37a53d9bd9ad9ad9aa14150e1b5d1d2a15350a9a44282a14f2b5d1d2e8ea1c350a2a8515ebecbeca6ca5414a7d1d7d86a5494ce7ce9f69f69f6834fdb0d3f747fb61fdb359d87e87e9e374d0b3d1ded86d86d9e11b61b6785ed9a37477b618db35335b65b65b61b608dd1d6d8621417bd6d9ab6d39b4421e21055b65ba0adb4e6f7fdb7db3ded9ee9ee9e19bbb2bb2bd066becbf417abb0d6d96e8299ffb6fa2fb0debecbf419afb0f6d92b6d37bbb3bd05ed92b6cb7417adb3d3d93e8296c94b64ce7fedf6c97b64adb2dd066b6d35b698db0db346e82b6d37bfddbdd3ed3ed069f761fbb0fea929f3a3bbb3bd2bd1c2eecf6cf14f14d6bddd86f54f5414b9d1d3377677a77a9855e8eeecef4ed490adb2dd05eef4ef4b74f4ac515228aef4748a2ac535e386d7b64b69bd5056b86973a3a55d95d9f6e896c94b61adb3d229229ad57a3a55252a74748e1a451673e745f658a0ac5367cec367a3ac52c5366b6cf6cf7415ba9add3c2b14b14158a6b52f0886ac5155d92d9229a953a3a4515629e914d48e1a451522a6914148a9cd628629e314158a98c53ded6ed56d5256aa6b5535aa7ea5ea4089bd6a9b39f7575575527ba92dfaa6af52f52f5357a82f5aa6cc6a9ab5535aa9f7575575527ba92d6fa3b770dba9aa9aa92dd496b770dbe8edd419f5535535505aa8336ba3b570fca92d54d5416aa6b5505ae8ed5c36aa2b5d1dab86d54172a4cdbf54f5435419b54a94a9aa9aa9aa54912a4a954d4aa6a74752e1a85144e8e25c312a488505ea5537ad5366210f1082a954def5aa4aa98d53dea96a8221af5aa9a554c6a9ed6af52d52d525ab54855342a9cfca94aa6a55352a98953df754154d6a537743754f437495ba9bdeb7497531ba7d3d29d2526a6334f6b69e93774b7423415ba988d3df734134d6b3d24e7 (by decide +kernel)
  have p64 : safe 11 sphereTable cfg 0x3601360101360101141d14 :=
    checked (by decide) validData 23 0xadf2df2df2dd0673fbc5be5ba0cfef8637c35be9adf4f9fbaf1af87f7ccfdcf9d78d7c31be68873ca27c9e7e3a5f0d237417b79f8e967e6be6be6ba285ef86e8297c97ccfcd7c37cd1be68873d2f8692946e82f4be1b52f8e99b3f0ebf1af9af9af92f9ad6ba4ba6852e8e55be5ba0cd2f8e95be5ba0b52f99f9af9af92f9ad4be6a56fa621cf10e7946f86e8a17a5f0d2f8735be9bdf77d7741bbe7adf2dd056f9ef5be1a7f27d25d24a97c94be9cd6f86f86e8a15be98df3dfcfde78e7c3fbe5be7f3e73e6de6c617631a114d2ede279f0e9e7ed3e98dafe7e3a59f9cf9cf9ce8255be5be5ba0854f94f94f8228212b3f2df25628ab14d08a695aa7c37a9f1d3367e1dbe5be2bf2bf2bd142fbbc5be1a6cf2cf2cf06b1452a9f29f29d05628a57b54f8e953e5fa5ba4a9f29d05628ad53a3a9d1caf53e1a9f0e76789f4974914d495cf86a7c9f4974914d495ea7ca7417a5f0d2f92e8339bff3df3c77c50563a6d4adf4d6fa637c37415be9bded6eee2ef0d77a6b7db7416ede1d6f96a8b35be3adf0d6f96b96a8257be5be5be42e4cdebbcbb4bb452afd1d6e9a143e3a1f0e73edcedc6fa3b770cbf7df5df5412b5bf8edfc3fbe6aef2ef2ed2ed04255fe3adf2d515abbc35fe3adf366b7cb5cb5412cd6fa7db8dbcdfc79b5f75e35f0daf9af9b32b5af8ed7c3edc6de6da6da096637c374274f2b44e9e274713a789f0c3db8dbc27c79b773774c4a825f3c73e13e13e086627c3f2e72e989504ad12e7a46fbeb1eb9ea83328df0d5143f78d1be38df346f8627c27dd7cd7d31be68873c6f9a37cd10e7944b92513a0bdaa7ca74a7ca5c913a0bcaa7ca5454adf2d515aa7c753e1a9f4c4f84f9cf84282a7d310e7a9f4d4fa621cf289d04a25c97cc4f8e27c353e9bdf77cb7cf4be98df3f6f3ee96e96f82e82d7976f16b82a8254ede1f6f96b9235be5ae5aa096617c70be1a5f4c6f9ed6ef66d67cf6ce6ce0de96ecf0f7ab6a99a92de6e195679e797b96b96796a8a96bc2bd4b54b5496967b3c35ee5ae79e59e59e0cd679eb5454b66f3cf3c159e7acf3d7a96a90a92d5ae1ad53ca85c342e42e0a151673eeceee1fee7f615be589f2e1aef2973d4b94a82552e4a970e7e7827c353e9f962974d27fac1ae1ad74fcb14ba6968970d4ba6a5d312e12e2895054ba6f7ad72574c6b9eb5c15414ae98d73dad4a6efa9f86f92b7d3a7e4be1ba0a56fa6f7d3f2df252fa637cfa7e53e53a2a527a633cf6b69f92b7cb7455be41e41e2a0d0673fbcfbc2bdf0d6f96e94794682f0cc4786b7d35be988f08f144682a3d37bd67927a633cf59e09a0a4f4c679ed6d3f24e7 (by decide +kernel)
  have p65 : safe 11 sphereTable cfg 0x3601360101360101021d14 :=
    safe_split validData 2 (by decide) p63 p64
  have p66 : safe 11 sphereTable cfg 0x36013601013601011d1d14 :=
    checked (by decide) validData 24 0x6ef86fb9f92fa697d35be9bdeb7c97d31be7f3f29f4d4fa6a7c97d39adf0df3d6fa637cf7b5ab7cb7cb7cb7c19cdbf97fa7f7cd1be6adf4d6fa7e79e78953e989f3c4f8e27c713e189f0d4fa6f7ddf2df2df252fa637cf6b7679e797797fb6716786b3c349f679af0acf4d67a6b3cf3cb3c87d37ce6dbcdfdd39f38de9c2f4f0fa786e7cf49ff7bffbe7be7bf8b67067873089f3c293b7e706787f3cd6aef29f2cf2cf29f3d4882153e7a4eb3cd9acf29f3e6b3d3ede6de6de3cc778778237cd6b2f0d4fa627cf13e389f244f9e27c713e4a9f4def5be5be6a5f4c6f9ef7cb7c17cd7adf4d2fa637cf6b5295be5be5be5be0ce7cfccfd3fbe1be4a56fa6b7d3a7ea7ca7e1d3e269f867e7ee7e4be9a52f92f9334adf4defa7ea7ca7e1d3e269f8675be4adf24f24f05a97c94be9cc6f9678679e75be98df3df4fd4f94fc3a7c4d3f0cfcfdcfca7d34a9f29f266949e98cf3dadbbe5be13e13e0bd6fa627cf7ddf05f35ab7cb7c743e989f3c2f9a94ed73d72f76d62d70d6b869dae6bc2b5d35ae9ad73d72d720f4df39b777567567560dbd585eae1f570d3fddf5df59f5c37ae1852dfac1ae1fd735abdcbdcbdcd5be4adf157b96f86c82b5c02411127a891ceb7c94ad7356b96b9449e129d6b8695ae6cd6b96b97b96c96c8ea2474ad7356ba6f0cd6ba7dddddc9eecefcefc1a7bb87ddc3ebcebe1b5f0d296ee6ee6ee1fe11e388f1c479e56ee1b42ddcddcddc3dcd1ee685bf9bf87c823e470a5bf9bf9223c711e3bdadfc56ee1b5f35f3591dac8ed7c30a5f15af8694cd7b97b97f97c8295ee6a9f29905295ae6a8f28f28f28f08f144786109d4786a3d351e3a8f1d478af51e11e0a8f1d478ea3c751e2a8f4df3fee66e1ee08f705ffdcd7ee1ee1ee785fb87b87b8296bf70f705acdc366e1cc6b86b82dfae7be1be0f8f1fc78effbe4bd73d70d7046b8223c77bdf25ef8af5c398d7352b5cb5ca3c22417ad7356ba6f9b4479e22075ae5120ad74e6f7fd77d73deb9e79e79ed9bb72b72d7266bdcb5c97ab70d6b96b9299ff76f62f70debdcb5c99af70f6b92b5d37bb73d73d7052f5c95ae5ae0bd6b9e9dc9dc14ae4a572673feefae4bd7256b9679b35ae9ad74c7b87b8235c91ae4ad74deff6ef7e79ef9209fdd87f3c7fbe4a7e78aedcedcf5cf79e6bcf1def92972e72e5961bc6f3c59bb73b73b74d5b86177e76e77209d6b96c82f79e49e3b55f8af3cb2413adf3d9052979e2ab725f24f1d278e97c94acf3d279a93c549e1ce7f3cb3d379e6ecf3d67a6f09e6ac91d279248293d398cf0c90567a633cf7b5ab7cb7c95be5be43e4ad90673efe7be6aff2df36637cd5be9adf4faf1bf9af9b31be6a9f4c479e27c5110389f244f86a7d37bd6f92fa637cf5bedbe0b20ad94d6ca614be98df3dade7e5be5b20cd6fa687c864143e9cc4f84c82a7d313e7beef82f9ad4a4e7 (by decide +kernel)
  have p67 : safe 11 sphereTable cfg 0x3601360101360101011d14 :=
    safe_split validData 2 (by decide) p65 p66
  have p68 : safe 11 sphereTable cfg 0x3601360101360101010114 :=
    safe_split validData 1 (by decide) p62 p67
  have p69 : safe 11 sphereTable cfg 0x3601360101360101010102 :=
    safe_split validData 0 (by decide) p61 p68
  have p70 : safe 11 sphereTable cfg 0x360136010136010102031d :=
    checked (by decide) validData 15 0x56f96f26b7cb7c55bc9d3f53f152f8220835bc9bdeb7cb7c54bc98de3e9fa9f8aa7c10841b9e39e154f1ea78f4bc9cdef9638ab7d35be9ade4c6f1ef6b56f96b8ab78b7885859cdb797f8eddc57be5ae2b56f97b96b9a99aff1d6f9ab79313c13c2896254f26f7adf25e4eef9eb7cb7c95ae2a5e4eef9ed6af72d701225af3975c559c7ace3d0b273f2e52e0241854ba6a59312c7bd6b92b2775cf0ac6b529bbe1bc4be11c3ade4def5be4bc9ddf3d4f9678e9393b9e7b5b4fc95be5bc41c9cd6f9ef9c79ea3d37adf4d6f26238f7acf24e4ee79e138d6d3f24e75be5bc5bc9cdafaaf96f8337be6adf356fa6b793a7ea7e0d3f0e9f8297c110c1a5f0d6f26f7dbf2ff3d7f9eb7c94bc48c6a5e4e6bfcb7c95bc98de3df4fd4fc1a7e1d3f054f82118353e1a464ee39ed6ad72d62164e6b5ca5c95ac98963df75c158d6ad72164ecb9f55cd4a69f86fac79f53cd27e49ce5 (by decide +kernel)
  have p71 : safe 11 sphereTable cfg 0x36013601013601021d031d :=
    checked (by decide) validData 20 0x15fa5fabbabba5b65b6184eb74b74b6c73bd6e8ab7456add25ab749bba5b45b439d6d1ef68b6880937ce7df4becbf49ec71f478c3f74b6cf74b6c75b638c2f7456f5d2db2dd0db1c6d1e30add352bf4bec75ba5b63b56e96d8e99ada4ebeabe935f557494d3d5fd5fb1c7d1e7bba6ddd25b4ed4ec14b64b61b418d2110478820d7d16d0411ed5b44ada4e6f7dbd5bb3bd2bd2bb1d6e93357638c37f4becff4bf4bf419acb1c617afd2fd53b1d7d82bec35fa29d6e92f5ba5b63a6deadd9dd0615f45f43ada25ebe8f4b44a7a25a25250e96899cffe97d97e97d8ebec71856e96d8e95fa5963cd6e92b6931b41b468ca1d6d26f7dbd5bd26dd95d821a7ab9659679e9d9658217dbd5dd26ee96e9efb365360adb3c2908468420edeade936ec92c10d3d2ca1d6582fb3a4b43ada3d2d82908468420d2527359a59a7acb1d6526328f7b5ab74b68b6886899cdbe9bd8ebf535ba5b63b56e9ab693b3ab364b608820c226875349bdeb749693bba7add2db1d2d27774f6b57e96e80912dbbabb60241856d0eb68f4349cdce94d8ea75353a9a9a4c4d1efbba0b46b529baadeadead966b57a97a9bbd5bd415966aca4d6d8ed9beed92b6cb6c10adb1d6d87754be8b68d7adb056d06b6895b63adb0eea9ed82b68f4149a024d6d1282874163a0a0c050739f3b73b0e9d934ec7e760f3b0eed96d8e9dea5f49ef5357d27bd5bd415966ada4dab6cb6c74cd9d99d86b6c95b6985458eb6c35b45147ada4e75ed5ec3af60d7b26ad937ed62c71f41ddb26e59b72c16b8b38b0545a6111478823c450e22c7114180a0d4526f7dcb5cb3d6582b2c37945947a4a35651e92939acb0ca3d6526328f7dcb5cb2cb35eb2c10941acb0d252772cf6b56d96d10d2735b65364ada4c4d1efbb60b46b56d90d2766cfab66a527 (by decide +kernel)
  have p72 : safe 11 sphereTable cfg 0x360136010136011d1d031d :=
    checked (by decide) validData 23 0x56eaee96e83775774f7cb7cf404985010619cdee9ae96e9ab74d7add4d6ea6b74b7939d5d57d75d75f06aeaae8f57d57cd0afd29d2673abe2a5af9af92f9ab7d39843775f75f7c17be0d3d2dd256f8330b4411e2083aba5ba5be0856e9a208f5bc28820d6f2737bede97e9ebf4f5ba4dbd5fd3eee93774b7417ddd5dd25f042b78f4bc9a5e152f0680934bc2a020e735ba5bc9ddd5dd36ee9ab7537beceadeadeadf8377494b9f2bf2bf2df25330859ea9e97e833bbabba5be0856e9eb7494bc211a1083b3ab7ab7a4be0a5d2529fc97c90869ea9e96e9295fa5ba485e108d0841a7e27e0d2f12908d4866a5e15210610839cd7e96e9619a95ba5bc9ade4e777577577d70c308c20c210615bc9bded6afd2ed2fd1d7e8e95ba6add36f6afe8f774dbba6dfd2fd06ee9abf415ba6bef6afe8f774dbba6dfd5fd2ff057f8215fc9afe3d6f1af4049a020e73efa6da6da6da2cdb68adf476fa38576b769b69769abb450bd7e97e9a75fa3cfee9eebee9698699698630a56e96e8b35ba385af74dada5da0aed057e8ebf475ba6add3675b55b415da0afd1d7e82b74b74f6add356f1491339f7d77d07b6bb79378a1efa3b7d1db79bf8edfc7087aebcebce829ebaebaf3ad3a9a5af9cf94986e4c94867d7c5eba3b5f39f39325237c56be3843d7557c16be089e09e1c4f12313c289e14410620837b7eebeebef82f7c17be2bdd1dee9a16d6d56d56d06b78a5afa3a9d29d25b78410620837d7d37f04ea74a7c19d6f16be8ea7ca7ca4c97842a74a7499edd69d26aeaae8367497d5d29d074e93353a53a4ceae8f57475baabe4be08820c4106f53a5260a9d3d2b7ca7ca4c97854ea616add2dd0de09225ef5ba9b66208f1041e9d69d254e82a74153c9cdef5babba5ba7a5e2522673bba7ddd5dd2df2d324215ba784234210797597494ba0a5d052f273bba7b5b735bb5bf47d9ad9a9b5769769abf4bf453edd2d3256926b4cb4c94add1db37af32f30d6996986d08122409077357b4bb41bfa3af225670abc835e41ad22d225afbe65e60af33ee996982b4cf68409120483b9a5e45e46ad235f7ccf4cd5e65a66bc284934049a1225099284830241ce7db5db41fdadda9b7f6b76a7f74d6f9d69d69d067f74d3d6d56d2ed05778a5dda5da5dc2cdaa74a74a4c949f76b7682b4935a65a64a56e8eb74d6cfb99b982dcc1fe65e69af305aa4c95de2a934d799499e3f367360a9b4d4992a4d35e652678ceb4cb4c95a61b42a4c90241aed2fd29224eb3855e41ad2354992a4c15261a924d491ea4939f6d76d06ce8fe4c1726726087eebce9f74c1f264bd305ae747adaadeade0976eb6e82b4936d9d1d4e8f64c953a3a93054983312478823c491224c912418120d4926f7ddd5dd3d6982b4c37a45a47a5235691e94939add0d23d6926348f7ddd5dd2dd35eb4c10a41ad30d2927774f6b529 (by decide +kernel)
  have p73 : safe 11 sphereTable cfg 0x36013601013601011d031d :=
    safe_split validData 3 (by decide) p71 p72
  have p74 : safe 11 sphereTable cfg 0x360136010136010101031d :=
    safe_split validData 2 (by decide) p70 p73
  have p75 : safe 11 sphereTable cfg 0x360136010136010101141d :=
    checked (by decide) validData 18 0x2b7cb7d77c37c19cd6f96f274fc97c1a7e5be0ade4e6f7adf5df25f069f92f1339ddf3e9f94f834fd4fc97c10d3f53f25f052fa619ceef96f82b793bbe5be0adf4def6b56faef96f8377d77d77d77d77c3184339d7f5df36bf97f8215be6adf59f29f052b7c15bc9cecfacf82e7ca7d67d67c17cc2a7937bd6faef92f8297939ddf3d6f96f929793bbe7b5b73d73db3cbbcbfcbcc93dcf366f1acf05678373d73d7bd7fcbcc93dcf356782f1bcf2cf3c373d73d73cb38f78ee7ae796782b3cf7850f2684099cfe7be783b3da7da7c17cd7797faa794f82a4c349f67967a6db9e59e0b66dbca7dd3cd3c179e6a934d2779e6acf4c35bd67da7ca4c349ee79ab3ca7cf0acf056716706a78f9cfb79b783cbd4bc1e5e65e085ef9ad73e3d9f59359306c982a4d31a9f066a7cf5264a9f2920d4f2737bd6f96f9b77d77c14be0ddf5df0df3c2978d9cd6f96f2777cf7d5f55355305698235be0a5f2520d2f273bbe7b5a94adf5df2df06efaefaedaed8230ce74fd77c9bbe5be0adf042b7c5a7e5be4adf056f273a7ea7ea7e0a69fa9f8297c97c14a5f152f8a1a7ea7e5be0a56f82b78b6839cdefa7ea7e5fe0856f9377d77c97c10ddf2df056f82fa7ea7ea7e0852f1339ddf2df056f2777d77c15bc9bdf4fd4fd4fc10d3f53f054f94f82153e2a9f1534fd4fd4fc14a4f05271270e92839cd679672773cf7b5ab7d77cb7c1bbebbe0ce777cb7c15bc9d9f59f054f26f7ddf2df25e4eef9ed6d3f2df069f90f834fd4fd4fc10ce6a7ca793b3e7beefaaf9ad4a6ebaedaed82b6c11ad706ebaedaed8376c11ad72db0c375d76d76c1bb608eebaeb96b82b5cf785042682079cfebbeb83b5db6db6c11cd7b96daab96b82a2c33a76b96ba6dbae5ae0b66ddcb6db6cb6c151679d2f5cd5ae986bbaadaabaab82a2c33a6eb9ab5cb6c30ad7056b16b1eb6839cebbabb8356c9baeb96b9608db62cfb1e2d8b1d9b99b8296c97163b8f15459459f30d8b3d458fa2ca2c15141a8b05452737bee59659eb2c1b965967a4b06e5ae58372cb2c17a084d040f39acb2ca4ee596582b2d37bee5ae582b2cf59668cb1f259258292834960a4a4e772cf6b6ed96d96d2766c96c15369bdf76cb6c96d31b67b5b4ec949ce37d77c97cb7937bd6faef92f8297939ddf3d4fa9f92f834fd4fc19cd6f96f2777cf7b5ab7d77cb7c1bbebbe0ce777cb7c15bc9d9f59f054f26f7ddf2df25e4eef9ed6acf537217069ba9ba9b8219cd4b94b2765cf7dd755735a94d3f5df2df2de4ec79efb9ea9e6b69f9273adf5df2df06efaef8339ddf2df056f274fd4fc14be4be086c39e97c750e2d3f2df056f82b7939bdeb7cb7c3bbebbe0a5f069fa9f8297899cd6f96f2777cf7d9f59f05639eb1cd53e38c7169f9238291c148c9cee39ed6dd72d72d64ecb92b82a5d37beeb96b92ba635cf6b69b929a7ea5e39ca5 (by decide +kernel)
  have p76 : safe 11 sphereTable cfg 0x360136010136010101021d :=
    safe_split validData 1 (by decide) p74 p75
  have p77 : safe 11 sphereTable cfg 0x3601360101360101031d1d :=
    checked (by decide) validData 31 0xadb5db2db06edaedaed96d82f408986737b66b65b66adb35eb6d35b69adb6db2db2044c339d5b37b35b35b35b35adecd6cd6cd6b63b570d334b7b37b35b35b05ad8ea6ca6c19b570d2b6d56cd6cb6cd5b69b5b35b3543a6f4be3852f8ed7c34be1b5b2db4d6da6210f2a5f1d2f8621051082bda95f65f65364a6730ddb33b3db3db4d2becb6cd5b64cc2d108788416ad96d96d8215b66a873c420b56cb6cb6c15b69856d9aa10f50e7adc1d420a21059cdefb765f67afb3d6d936ed7ecfbb64ddb2db05f76d6ed7ecfbb64b6edaed96d82b6c10bd022681059cd6d96d96d9621b39ddb5db36ed9ab6d37becd9dd9dd9dda6f6c94abb2bb3dddadd95d92d9219adb2bb3bb2db3d2da6957e384414220ab1c36bded92d92d8334b69a5330b3b53b2fb066b6cb6cb1cd6adb252f088684416cdadd95d95d95d8297a5b25b24735a90d3b2fb069d96d92b6c14bd239a1105b364f64b64869d93d8376c96c14bd222681134886a4735220a11059cd7d96d8639a95b65889ac44e776d7ed76c31cd4856226f7b5abecbdcbdcbecbecb6cd6af7242bdd37a56d9ab6cdbb6beebae6a6ed9b76d7dcbdc1bae6a57d82b6cd7ddb5f75d735376cdbf6bb6bee4af504376cd5a85a84bde81134082ce7decdacdacdac39b6b0dbd8edec70aeb6eb36b2eb35758617afb2fb34ebec79fdb3db7d72d50d714295b65b61cd6d8e16bdb36b597582bac15f63afb1d6d9ab6cd9d6b56b057582bec75f60adb2d725ab6cd5a85a87a942673ef66d66d66d66d61cc2dacd6cd6cd6c19b6b36b4dba8296d61b66decdecded399dbd9be8270b770fadbad9ad9aa92d6cd54d5454cc2f6cd6ae6b66b672a4b5d1c421ed5c3095ad9ad9ae6c96b63b570e6d5c3108288415ed6cd7413b570c3e5de6ca5de5c5f2e52a095ed9a95c372e2b9b3dcd8f37363b953954c2172e1a5bf6df6cf6cf54f545485ea9ed9eda6e549785ed9af5c37b63bdb342dad6af63d770d4d94d92dacdacd6ca6c96b5b1dadec75369bd4da6a6ca6cf4d7b29d04ea5c30a9b29726756da5ca5cf52e9a6ab86b6ca6ca5ca6ca7c74be3a970d2b86a5c9088415ea6c94ae188414420aa6c77a972973d295c3536985ab6cb6d76cb6cb5410a9725eb6cd7adb4db31087884174d94b92a6c15360a944e6f7adb5db2db3eed96a10226f9ceed9f76cf6d76cf5414b69cc376c75b67844356b861105cb64ae4a5b052d8295139ddb3dad5ee5ee6ad72d725ab5c95ae2df75f72f73c375cb5cf6a17256b8b7dd7dcbd417dd72d43da85134089a14250b928505a6e2ce7e5dddcdd416ea0ff77f5057a82d0a9729506767de7ce74153a9854fa675ae6a97254b86a5c512e4a970d4b8aa5ca5135289cecbacb9ca94a94a9f352e2842a5137bd6baeb92b8295139dd73d6b92a2775cf6b5295bebbe5be0ddf5df1eef8f39adf2df1d6e274fd4fc74be4be4a4421e97c31082d3f2df056f82b7139bdeb7cb3c7bbeb9e3adf3e9fa9f8f77c99cd6f96e2777cf7abf2bf1ecf92b3cf0886a9f0c220b4fc93c749e0a4c4e773cf6b6ef96f96e2767cf7ddf55f35ab7d4fc87c14389cecf9f57cd4a56faef96f8377d77d77cb7c14089bc339b5f55f2df066f7cd5be6adf4f6f96f82b7139d8f58f38d28d28d3e697c50854626f7acf5cf24f0526273b9e7acf24c4ee79ed6d3f24e7 (by decide +kernel)
  have p78 : safe 11 sphereTable cfg 0x3601360101360101141d1d :=
    checked (by decide) validData 22 0x15be5bebbebbea7ebbe5be1be5b82cde9096735be5be5be5be7ce74fd4fcd7c97cf7c97ce1ce1ce1d3995e97d32b52f9af96f96f96f82210f7cd2f9a54be6cd2f8e97c34be3a5f0d21a7e5be0d3f2df2df4c339bdeb7d77cb7cfbbea7ebbe4be73bbe7d3f53f39f2df29f29f2c714ad7a9f39f59f25f29f2c715a19a9f3caa7cf9a9f1d4f86a7c753e1a434fc9fc97d67c91c553e7b521a7e4fe4be48e6a52fa619cd6f96f9eb7cb7d77cb7c97d30ac414b39ddf5c7156fa6f7b5ab7d77d77cb7c17ddf5df5ef2ef0577837bd7bcbbd7bc81054082cde1bfe1be69e77bc31fe3ddf35e19cdb797f8ebbd35be5ae2b53f8eb7cd5be53e52e2a77f97f97f96f9abd059856f9b39d5f37f35f354f94f9367c97ce7ca7d353e98843cb67c90bd2f8f34be186cb9cf9cb8aa5d3b2e7d970c29bbe7be7ae2adf4c377cd73eb3e4be0cecb92f4be3b6cf8ea7ca7ca5059cdef5bebbe4be0ddf5df3e73bbe7adf2d7252f92f92a0b39ddf3dad5ee5ae59e5ae2ad7152db9ebae5ee5ae42e4b4255eeb9e59e0acf05afbeebeebee5ee0bc375d75d75cb5c10bda841342e4ce6e5ce5c552e9a974d4bacb94b9082619cecbacb8b65c552e52e9cdefbae5ae4ae4ae9ceeb9ed6a5237d77c97cb7cb7cb7c59cdef5bebbe4be0d3f0df2673bbe7a9f24f24f24c1673b9e7b5b4fc95bebbe5be0ddf5df16ef8b39adf2df156f96f9479eb7059cec7ac78b63c551e51e9cdefb9e59e49e49e9cee79ed6d3f24e7 (by decide +kernel)
  have p79 : safe 11 sphereTable cfg 0x3601360101360101021d1d :=
    safe_split validData 2 (by decide) p77 p78
  have p80 : safe 11 sphereTable cfg 0x36013601013601011d1d1d :=
    checked (by decide) validData 21 0x8df5df25f2df2df4e6f7adf25f53f0df2673bbe7a9f53f29f069f92f92f8297d30ce777cf6b56f96faefaf787f8e37cd4ce6b7cb7cb7ca7cf9cd2facf9367c953e9bdf77cb7c97d31be7b5ab3d73cb3c1b9eb9eb9e59e0bd082619cde79a79679ab3cd7acf4d67a6b3db3cb3c84130ce767d67ce7ce7d353e9a9f3c2153e53e9cdef5bebbe4be0ddf5df3e73bbe7adf25f25f4e777cf6b5295be5bea7e1be4ce6b7cb7d4fcb7c99ce9f92f934fcb7c1a7e5be4ce6f7adf53f25f269faef9339ddf3e9f94f934fc93c1a7ea7e4be4a4f35339dcf3dad1beb3e7d5f369f9295aebae5ae0dd75d75d72d705e82130ce6f5cd5cb5cd5ae6bd6ba6b5d35aedae5ae41098673aae6ee6ee6fe4b5f2529dcddcbdd353e4a56b9addcddca3c9fc551e1b54f92951e9a8f3df30dd73373d73d74d2b5cb5ca3cf7cc2d11078881eab96b96b8215ae6a8f3d478aa3c7daedae0ad7054426b5d351e7a8f15440ea3c79cdefb6e5ee7af73d6b9375d6dd75c9b9e7b6eb96b82fbaeb6ebae4dcf3db75d75cb5c15ae085e82134103ce6b5cb5cb5cb3cd9cefbaeb9375c95ae9bdf65cedcedcedc35be4a55b9df9e79279258733acf1d6f92956e4ae4ae1a4f352f9299cee78a159e59e6bd679ab3c7b2e49e49e085679e93cd49e2a4f1d279a93c549e3e4f64f052782921349e9a4f35278a920749e3ce773cf6b56faef96f8377d77c9bbe4ce6b7ca7c95be5be5be4a9f3e73b3e73e53e1107cc2a7ca7d39bdf77cb7c97c97d39ddf3dad5bea7e5be0d3f21f21f050fa619cecf9f57cd4a4e7 (by decide +kernel)
  have p81 : safe 11 sphereTable cfg 0x3601360101360101011d1d :=
    safe_split validData 2 (by decide) p79 p80
  have p82 : safe 11 sphereTable cfg 0x360136010136010101011d :=
    safe_split validData 1 (by decide) p76 p81
  have p83 : safe 11 sphereTable cfg 0x3601360101360101010101 :=
    safe_split validData 0 (by decide) p69 p82
  have p84 : safe 11 sphereTable cfg 0x1360101360101010101 :=
    safe_split validData 10 (by decide) p54 p83
  have p85 : safe 11 sphereTable cfg 0x36360101360101010101 :=
    checked (by decide) validData 2 0x1cabf5 (by decide +kernel)
  have p86 : safe 11 sphereTable cfg 0x360101360101010101 :=
    safe_split validData 9 (by decide) p84 p85
  have p87 : safe 11 sphereTable cfg 0x101360101010101 :=
    safe_split validData 8 (by decide) p53 p86
  have p88 : safe 11 sphereTable cfg 0x3601360101010101 :=
    checked (by decide) validData 4 0x7394feb3cabf5afe71 (by decide +kernel)
  have p89 : safe 11 sphereTable cfg 0x1360101010101 :=
    safe_split validData 7 (by decide) p87 p88
  have p90 : safe 11 sphereTable cfg 0x36360101010101 :=
    checked (by decide) validData 5 0x39afe39afe7957eb5fce2f (by decide +kernel)
  have p91 : safe 11 sphereTable cfg 0x360101010101 :=
    safe_split validData 6 (by decide) p89 p90
  have p92 : safe 11 sphereTable cfg 0x101010101 :=
    safe_split validData 5 (by decide) p38 p91
  have p93 : safe 11 sphereTable cfg 0x1010101013601010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p94 : safe 11 sphereTable cfg 0x136010101013601010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p95 : safe 11 sphereTable cfg 0x3636010101013601010103 :=
    checked (by decide) validData 24 0xfef1ef1ef463fbdfbd13de8f6e76f0810467bd17bff7bf73f7bf78379a11fef2da7bc5bd12de8c7f78779eff5cf5e08208fd73d7065bc3082096f463fbdfbd13de88ef3ded6fff7ef1ff78e7bc7bd13be3be3de39cff9a7fcd3de3c63fbdfbdfbdebcf5c4f7a3db9af82fc315e38af1d62bc310209af45effde2de88ef3ff7bf797fbcb2de88ef3dadf9cf9e04208fe73e70673c30420f3e72e0212ce4bc324208210631f7cf5c3fbf7af1c6084b04209cf1af3ce7a31d7cd5c04259c5786284104209af45effdefde6fef34f78b7a25bcd2de8c7f78779effdcfde04208cb7a23bcf6b56bfdefd239ef1ef44fb8fb8f78ab3fe29ff14f79718fef7ef7ef7e91cf13de8f6e76e76e78e4627efe1fe11e087b7963102788104f78ff8fc8e7a4b3d259cf7a317bfff3ffbf7bf7bf70278610418b7e48e11fef2f7f0bf8fc8b78bc8e524768467fcf3de2de2de2d239dab3fe796f2cb78a48f18fef7ef44f7a23bc32473de8bdfeb9ed9ef85f5c5fae2cfebdf3c13c138c209a1041e9c29e08208ca7a31f9e19e7bdadfde3de25e2523c63fbdfbd13de88af0a91cd7a2f7fef16f44779ffbc5bd11de7b5bfbdfbc7fd239ef12f44f48e4bd18faf0af3dfbbc1bcd6ad7f99f9c024119f91e90091d7b99f98405179e70c848202418c7f33f323f9df9d118091c048279c624f3ce8c7b33c4bfb0d49663458c7b3bc58c5a3118893c448e204f012388904048262517bfe4be49bf24d392292894934a4a31f921927bfe4be4bdb3a70a5a4b0923f4e14a7861241392784934048e724f0120841363129288c93dadfd23d22528c7f48549efdd20d26b7f4894a22a4f0d26ad673fed1ed47f6bb6bb68bdb453da8bdffb45b511da7fad7ad17d68a6b46b452da896d463fb43b4f7b5bfb47b47b449458c7f6bf6a27b5115a15a28a52cd6a2f7fed16d44769ffb45b511da7b5bf35f345fca29cd1cd44f28a49518fa57a53cd2a2294f7fe516544729e194d6ad7bb43b5db47b517bff68b6a23b4ff5a29a88cd3daddda15a786d37768569e1b4d5aff68f6886a31fda11a7bfe68a6a2334f09a6b7768569e1b4d05a5ace7fda3da3da8c7f6bf6a27b51edaeda3da3da35a5acf69a014188813e27b517bff6be29a5b4514d2da8c7f68769eff5af5a37a2da08a6acd68e014538a780504209b1894544629ed6fe51e5125463f94294f7ee506535bf94495114a7865356bdda1da11a7bf768269adcda05a5af768469e134d05a59ce52eef0ef3f77bd78b7a23bcf6b7778579e1bcdf9e39e8fcf0af3dfbbc1bcd6ad7bbc3bddbc7bd17bff78b7a23bcff5e29e88cf3daddde15e786f37778579e1bcd5aff38f3a3f9c22cf7fcb14b44659e12cd6eeb0ab3c359a0acb59cf9bc1bdabc3bcf6b7778579e1bcdd9e14e7867356bc3e3eef0ef0873dfbbc11cd6ee70a73c339a09cb5e1f1ca5dde1de1de7bff78b7a23bcff5e2de88ef3dadfde3de8fef0af3dfbbc1bcd6fcf12344519e18cd5af758758459efdd60966b73581596bdd6116784b34159673e1f66f04734139603c729463 (by decide +kernel)
  have p96 : safe 11 sphereTable cfg 0x3636010101013601010214 :=
    checked (by decide) validData 14 0x8ef0ef16f1ef45efdde35e2de88ef3dadddefde15e7bf778379ad39e39e25e2461c63f3c2bc28c335e8bde7bc5bd11de7fef16f44779ed6ad7bbdfbddbc7bd17bff78b7a23bcff5e29e88cf3daddde15e786f34f7897a22bcf0de6ad679c79c79c42c38c7f3bbdbb58458eb116198b45ef39629688cb3fe58a5a232cf6b4758559e1acddd6156786b356b39f37b77b578779ed6eef0af3c379bb3c29cf0ce6ad787c7dde1deede3de8bde7bc5bd11de7faf14744639ed68e70a73c339bb9c29cf0ce6ad787c729777bf7bb78f7a2f7fef16f44779febc6bc5bd12de8c7f78779ef6b7f78f78f789f89f8e4bc725e3ae31fdef4659ef47bfbdf85f9f115e39af45ef3de2de88ef3ff78b7a23bcf6b7e78e7891a248d18fa30a33dfb8c18cd6ad7bac3addac7ad17bcf58b5a23acff5629688cb3dad1d6156786b37758559e1acd5af75bf58459efd960966b73581596b39f37837b578779ed68ef0af3c379bb3c29cf0ce6ad787c7cdedde08e6b73381396bc3e394a3 (by decide +kernel)
  have p97 : safe 11 sphereTable cfg 0x3636010101013601011d14 :=
    checked (by decide) validData 20 0x3bbc3bddbc7bd17bcf78b7a23bcff5e35e2de8c7f78779ef6b4f78f78f78f78318fef76f0af0af0566bd17bf77bf78b7a23bcf6b7e78e789f8978979678c7e7be7a273d117e15e15e59cd7a2f7fef16f44779ffbc5bd11de7b5ab59ef1ef1ef1ef0631fdeefeefeefeefe3fe888f3e270f6f2fb7967bd17bff78f78a78a782d2de8c7f78779eff5ef7ef7ef7e36e37e2c7df9f10faf2fd796729e88cf3dadddefde15e7bf778379adfde25e88af3c379ab5fe71e76e66e70cf39e43d12103c63f9df9d13ce8f667670fb33b387d9c3f1e29f77f61f70cd796b3ce198f163111e78881cf38c48279d18bdff9dfddf3df2472fe72dbbddb3db9c524129269cbb9c3dce59e71e705e79cf2ce2ce094f3631fce1ce1ce08cf34f3a2f7fa77a67a70fdb3b33b306be9e194f36273cf8fb77b77ef2d7f2c31fce1cf0ca13cd392394f14904a7a31f9e19e7bdadfde3de3de25e59e90631fdef5e59ef47b7bd78479f115e59af45ef3de2de88ef3ff78b7a23bcf6b7f7897894824bd18faf0af3dfbbc1bcd6ad6739ef1ef1ef1ed0631fdeedeefaedaedcefceda35a30a10a7be2b296f0cb78715f6d1ca7bd17bff78b78f68b6a252de8c7f78779eff5ef7af5af5cf7cfda59c534a6bc335e1c57eb472ebe76e76e16f0ca28ad5fae3fd70e6bc6bc1196f0cb78b68318fef7c514f7a23bc3b413de8bded6fef1ef1e71e504bbf87fc4fc7fc4f4124a5962f3fe19ef1ed12f12d0565393f0c978f18fef1ef7e51627bd1efcf7c17e17e38bd05f117eefe17e08a72ca3edc15e15a0ac5786717e18af1cd7a2f7fef16f44779ffbdf9452de88ef3dadf9efbafcafca5b7e68e5dbcdccd9cd9c1925156df9c7fce1ce78e782324e192712704928b18fa71a744d3a229c29c114a29a745ef3ce2ce88e73ff38b3a239cf6b56bddefdeede3de8bdffbc5bd11de7faf14f44679ed6eef0af3c379a7bc4bd115e786f356bfde3de21e21e290d0631fdefda29ef44478478a234131e8bde73c53d119e7fcf14f44679ed68ef0af3c379bbbc2bcf0de6ad673feb1eb6eb6ed04f59e41113da39041631fd6fd689eb47b5bb683da9dac3ed61f6d1cfdbfd0fd86694b59eb0cf68f188843c420a7ac7b413d68c5effd6ff6fdaf8a29ff596ddf6ddadd62da094534a7dd61eeb2cf58f682f3d6796b16b34b68318feb0eb0eb3476827ad17bfd5bd53dd3b53b507d14d5c4ddbd58b5ba29b158fe29f1f5ef8e2fc7147eb5eb5f14529fe29a71453762f62d65acd68e514538a794534a386514528a894504a2a31f8a18a7bdadfca3cadca3ca2088be31fca3ca89e547b28d2bd29e210f89a545ef3ca2ca88e53ff28b2a2394f6b7f28f2892a249518fa50a53dfb94194d6ad7bb43b5db47b517bcf68b6a23b4ff5a29a88cd3dad1da15a786d37768569e1b4d5af76bf68469efd9a09a6b73681696b39ca5 (by decide +kernel)
  have p98 : safe 11 sphereTable cfg 0x3636010101013601010114 :=
    safe_split validData 1 (by decide) p96 p97
  have p99 : safe 11 sphereTable cfg 0x3636010101013601010102 :=
    safe_split validData 0 (by decide) p95 p98
  have p100 : safe 11 sphereTable cfg 0x363601010101360101031d :=
    checked (by decide) validData 20 0x9ed7ed6ed6ed6ef1ef10245e120418631fda3da8fed47b6bb6bb7bb78f7a2208f88441061fda8bdffb5fb47f5fb5fb47bdfbc10831862709ed2dbfb5db45f5bb5bb45bc50c1083185a7b4f3da79c3db4b6f6d76d37b69b18fed6ed6ed37769a7b517bfd6bd6bd7bd7bd78d79fdbcb3866c621084187d6bd683ab5eb4ff5a7f6d2cdf8df8dd8e52c739af3cb79610842342107db5db5dbdd0c309420c210618c7f6bf6a3fb51ddaddadded86184610610830fed45ef6b7fe8f68e7b47ffaffaffaffa3fe09e20c2b8fed1ff68fbb5bb5bbc10ffd1fe1fe163fb47790244810718fed7ed7ed7ad3d71fda8f6d7ad7ad7a3042bf7af5a3fad462208f1041fad45ef3daeda8eed3ff6bf697fb4beda8eed3dadf9af9af9ef9ef9ef9e39639ce78b188411061f9af9a0ecd7cd3fe69ff8cd3be3be3d6392b1ce73cf3c66842088b0441ecd7236df12b1cb19a10fcd7a31a3042f244890244911648cb24418220e31f9af460fcd7a306268cbf461fcd1a31a30c2688f3448c7a6bd183eb468c188a23c411e288b14658a20c1107eb517bff6bf69bfb4d3c42c4896234b1231fda1c47bff6bf18f1861eda8eed3dad5aff6bf58ffb47a87a873eed6eb04f51e40912041c63fb5fb5fb5fac73c7f6a3db5daddade2d189fb5bb583dac108823c4107ff5fec208309ea2cf52317bffebfebfd8fd83fb5fb45ac10830b4e58e3fea7ffd1621fda5efd6fb1fa1fa1fa2cbd227e8f68c3ff5ff5fb4b3943b5fbb47a85a913fed3d7ff4f2d4596a16a34a50f18fed7ed47f6a23a83a8d1943fed45eff5af6af7a2fab2fd5967f56f560fab042108d0841f4d74b14b04210612948c7e68651ef6b4f6bf68f50951718fed7ed47f6a3db5dac208308aa2c550feb517bcf6bb6a3bb4ffdaeda8eed3dadfdafda3feb1ff6bf58110613d4392a463eb42a8f7eed06a35ab5fe57eb1eb0c27e87a87ac75efb0fb04f5164287216390a0c050718ffb7eb2ff5bf582131639eb0cf50c51e7a918f7b76b2cbd8b596111478823c450e22c7114180a0fc5a2f7fcb7cb37e59a7285291294694a463f2c328f7fcb7cb1cb0c3d2d1d967b5a7adfac4a918feb0aa3dfbac1a8d69eb72b47559f9acd5ace73de3dc8fef76f76f17b78bfbd17bff78b7223b8ff5ef5e2faf14d70d70a5b912dc8c7f78771ef6b7f78f70f70930b18fef7ef47f7a22b82b8514c5faf45ef3deede8eef3ff7bb7a3bbcf6b7e7be78bf9c539c39c89e61493231f4ef4e7fa744531ef3ceece8ee73c331ad5af77bf7bb7bf7a2f79ef76f47779febdd3d1d9e7b5a3bdabcfcde6eef6af3f379ab59ef7ef10e463fbc238f79cf74f47679e138d68ef6af3f379a0b8b59ce7bdfbc7b918fef1ef47f7a3dbddbc5bc30fef45effdef8e696e14634b7231fde1dc7bfd7bd78d7861e8e8ec73dad3cefce24c8c7f38531efdce0cc6b4f3b93a3a9cfcce6ad63bdfbc238f7eef04e35b9bc0b8b58ef68f3f279b8bcb39ca5 (by decide +kernel)
  have p101 : safe 11 sphereTable cfg 0x363601010101360101141d :=
    checked (by decide) validData 13 0x4f78f7b778778318fef76f16f07f7a2f79ef76f47779febc6bc1f5ef5e0f6f76f0631fdedde3de09ef45ef6b4f7bf7b77b77b97b9782b0c63fbdfbc1fde8f6f76f6af6af0561f5e8bde7bddbd1dde7fef76f47779ed6fcf1cf07e7be783b3db3c1f9ef9e0bf97a3c8cb8c7e7be78e7a21f9e8f4f74f07d78d783135e79a32fd7a2f7fef7ef16f07b7a31fdedde7bff78f783dbd1dde7b5ab59ef7ef6ef6ef6eb6eb04618c7f7bf783fbd1edeedeed6ed609c3fbc7bc1fde8c5effdefde0fef7ef16f043dbddbc18c7f7b77b7783fbd17bfd7bd7be5be58270f4f14f07a7a31f9ed9e7bdad3defdeddedde0c63fbddbddbc1f5e8bdfbbc7bddbd1dde7b5bfbdfbc4bc1e5e8c7d7b579efddecde6b56bfce3ce0fe77e70773b7383f9df9c17f0b47858f18fe77e71e7443f9d1ef6ed65f7b76b2c3a2cf3163f8b45eff96f962960f4b74b0631f96d9639609cb45eff96f960f4b47659ed6eeb7eb76b1ab45efdd63d62d688eb3dad3d6e568eab3f359ab59ce3bdfbc5bdfbd17bcf7bb7a3bbcf35ef5eede8c7f7b779ef6b4f7bf7b77b778318fef76f76f07d7a2f7eef1ef76f47779ed69cf7cf727463e9da9cf7ee766735ab58ef7ef16f7ef45efdde35ee9e8ecf3dadcde1ded5e7e6f356bddefded1e7bf67b279adcdec5e5ace73defdeddedde0c63fbddbddbc1fde8bdffbdfbc5bc1ede8c7f7b779eff5ef5e0f4747639ed6ee77e77671a745efdce3ce2ce88e73dad3cee4e8ea73f339ab5e6f6ef6af0cf3dadcde1de15e786f356bc3e39ca5 (by decide +kernel)
  have p102 : safe 11 sphereTable cfg 0x363601010101360101021d :=
    safe_split validData 1 (by decide) p100 p101
  have p103 : safe 11 sphereTable cfg 0x3636010101013601011d1d :=
    checked (by decide) validData 24 0x8ef7ef16f7ef45ef3deede8eef3cd7bb7a3bbcf6b4f78f7b77b979718fef76f6af2cd7a2f7eef1ef16f44779ed69cf7cf6cf73f72f72f2ce18c7e7bd79ff3d1e9ed7ed5e35e59c3ebd17bcf7bb7a3bbcf3deede8eef3dad5acf78f7b7b87f8a3bcb8c7f7bbb8bf8a5bcbfde8bde7bddbd1dde7faf7cf1fa7a3b3cf6b477b579f9bcd3dee5e8eaf3f379ab59e77e76e76e77e710845e18c7f38f3a3f9d1eceeceecefcefce31e31e394f386188883e21fce8bdff9df3cdfcee9e2ee29e29e3943d9cb6f6776737a79b18fe76e76e737679a79d17bfd3bd3bd3bd3ba78a78a78e529e19cf3621887a7a3b3cf6b4f7bf7b77b7797cbcb8c7f7bb7bb797abcbf5e8bdfbbc7bddbd1dde7b5a7bdcbd1d5e7e6f356b39cf78f7b77b7787fb778f78778f60b17ac23bc72c63fbddbddbc5fddbddbc5bc5fdebddbc61d11087bd650c5612de397f7a2f79ef76f47779febdebc6fdebc6bc6fc7bcb38e6962b09af1cbebdebdefc5bc51cd587d78e5edee8e2c63fbdbbdb1c53de8bded69ef7ef6ff6ff7ff6ef6ef6ef1ef10445e12f272e2f0eef1e31fdefde8fef47bfbbf8dfbd38bdbddbddbc6bd1108784a69cb7f5f0fbf9b10f6f1fd7a2f79ef76f47779ffbddbd1dde7b5bf3df9c5f9efcefbe3ce24e5b43f3c72f2772717938b18fa76a76a717538be9d17bf738f3bb3a3b9cf6b56b1defde2defde8bde7bddbd1dde79af74f47679ed68ef6af3f379bbbdabcfcde6ad67bdfbdbbdbbc5dde2c63fbddbddbc5ede2f8f45efd9e39ee9e8ecf3dadcde1ded5e7e6f356b39cf5bf5b75b75bf588222f0c63fac7ad1fd68f6b76b76b7eb7eb1eb0ff68e61c50c4421f10feb45effd6fd63f6fd63d6fd6fda09c715b1384f596dfd6ed62f6dd6df6dde394715a7acf3d679c3dacb6f6b76b37b59b18feb6eb6eb37759a7ad17bfd5bd5bd5bd58dd8bd8bd965acb59ad7ad14e51c3f8a28a694534e29e514d38a79470ca28a538a6c4220a188755b5db55b56b568bd14509cddbd58d6ba28a13bfa3861fd6f8e6fc735fdaddaddacb6aca39bd1c5ed6ed62f62da28a29cb596514d28e1f4547a38a10c63fadfad1fd68eeb7eb1eb1eb3e21fd68bded6feb7e72ff5bfdbfdbfd8f28f38a1ff61863fac7fd63af75b6db7d9bbac7dd63aff5bf38f222b790444820b18feb7eb7eb7a72d71fd68f6b7bb7a70fd58feac75fbb7ab1fd5a31108788417d5a2f79eb76b47759ffedfac7fd63f6b47759ed6fcb7cb7cb7e57e51e51652da794f3ce1c4f38a188765b65be59fb6db3479453fe53cf28a13ce187e5be58f2821f4e7bff3bf396d24e59e71793b93b6db729a4b4724a5ee534f29e495124e192514929649c3e4a8f2714218c7d3bd3a3e9d1d4ef4e34e34e7c43e9d17bcf3bb3a3b9cf3ceece8ee73dad5acf7bf7b77b778fbbc78c7f7bb7bb78fdbc7fde8bdffbdfbdf3c7ede8c7f7b779eff7ef5e5faf2fa7a3b3cf6b777bf7b579efddecde6b4f7b97a3abcfcde6ad67bdfbdbbdbfdbbc3bc758631fdef1e7fef47b7bbfbb78478eb0f8f45ef39ee9e8ecf3ce7ba7a3b3cf6b477b579f9bcd1ded5e7e6f356b39ca5 (by decide +kernel)
  have p104 : safe 11 sphereTable cfg 0x363601010101360101011d :=
    safe_split validData 1 (by decide) p102 p103
  have p105 : safe 11 sphereTable cfg 0x3636010101013601010101 :=
    safe_split validData 0 (by decide) p99 p104
  have p106 : safe 11 sphereTable cfg 0x36010101013601010101 :=
    safe_split validData 10 (by decide) p94 p105
  have p107 : safe 11 sphereTable cfg 0x10101013601010101 :=
    safe_split validData 9 (by decide) p93 p106
  have p108 : safe 11 sphereTable cfg 0x101360101013601010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p109 : safe 11 sphereTable cfg 0x3601360101013601010203 :=
    checked (by decide) validData 14 0x37bc3bcfbdeb5eb5e1daf0d37a63bcf6b6f78579e1bcdb9eb9e1dcf0d67a633c33c315e7acf4c579efbde0de6b56bbde1de1de1161aef4defbdebde7a6f4c779e13c13c30963a4f4c679ed6def0af3c379b7bc2bcf0de6ad779d79c3bd61ae74c738739e3ac35ce988b3df72d72cd49698cb3c259adbd6156786b341596b39eb7837ad78779ed6def0af3c379b73c29cf0ce6ad747c7bde1de10e7bef78239adbce14e7867341396ba3e394b7bc3bc3bcf7def2ef3d37a63bcfb5eb5edde5de0060cde104d7a6f4c779ed6def5e32d77a62bc28cb5de98af3df7bc1bcd6dcf5cf6a32a3003066084b7bd11a628cf0c66ad77ac3ac22cf7deb04b35b5ac0acb5deb08b3c259a0acb39e8fab78239a09cb01e394a3 (by decide +kernel)
  have p110 : safe 11 sphereTable cfg 0x3601360101013601021d03 :=
    checked (by decide) validData 24 0x6f7177077b455da98fd76d76d14769a3b4d1de1aed4c7682b1da3aed4c7eabe8568568abada3d6f0c769a3b4f5d6d1c769a204f1020aed4defbdabda2eed2ee2ed2ed04b37a6d4c769feb9af9ab9ab833eee2dfeb9af9ab9ab833eee2de3d7ad7a2fed7ed16f69e1b4d5ead6ad4cfaf5af45fdafda2ded3c369abd5ad5a99c65f5ed7edde5eaf1de3b7a77a0fa0ded2d769e1f41f450da5b5369368b35dad1d5e9569568275da5aad2ad055682b14f2aad4deabcabc1bc11450aaf4c239841342082eb4eb4555a7aad3d36a731fa1da0826ac768ebb531da7bdadbfadbcdbc1add5dd2fd36f68e19dfd35f795b75b9455ca9de506f29af2dfd6ff6fd057f26f5dc38ef68ebb4bb489459cfaf36f36f36f062b477cfaebaeb6e9b3eda3947e87e8a3b476f5f0af1c7f9a374294517a78fd34235ba5ba5ba2857e9a3b42f42b4758a514331fa68ad1d76a62b42b4b14a2aad4defbdabda7a6d4c769e1b41b4b0ca2a6d4c769ed6ede6de0f7f37f06dd9cd9c1eed1cff95b75b745dbabda39dfb94d2edf6e737678e3bba5ba5ba2bef29729ed59ab9a59a784eb7cb9cd59e3acf4c73042582105e69728ab34f59a7a254e7d79b79af9af837cfd2b52a65fbcfbc1fa5176f36f07a9459b7d3b5f8538b31fe56fd0e516639c36fad6ae0ad1662bc33aa52bd2bd055e8e15ca6aad1e6084b0420aa54c529efbcabca6a654c729e194d6ad77b43b43b423475da9bdf7b57b4f4da98ed3ed6ae68269a104d784d1d26a6334f6b6f68569e1b4dbda15a786d356b5fa5da0123ad76906a731fa1da0123ad76a6234f7dcd5cd3526a6334f09a6b6f68569e1b4d05a5ace7bdabdaddadda9aed4c0282f7aed2ed4e63f43f43f451ca1ca7afbfbb39639cd18e53563b471da2aed4c76823b4700a28050576a75f55f55f45ecaeca6afbf853963afa5fa2aa52e6394d5d6d1c769a214f1da388514409e014510a08050576a6f7dfd6fd3ef6b769ebbfadfa7ded6ed3d7bbc31eed1ef69e296283714f58a9b5769f300a280505369229a9b5398ed0c53576a63b4f7dbd7fd07d045143e8edbca5afe29fb15b14d7fbf7bf07d07e28a19cb5ec73c7ab4757a77a0fa0a652d36a6b55a3dc515629eb14f984534228a11410826805140282915318a7b5b795794bbca5ae52254e6394294f14a5ae54c529efbca0ca6b6f2af2b529528028330425bde895314a7865356bbda1da11a7bef68269adada05a5aef68469e134d05a59ce5 (by decide +kernel)
  have p111 : safe 11 sphereTable cfg 0x36013601010136021d1d03 :=
    checked (by decide) validData 27 0x15fc5ec5fc2afe14ebb8b5dc5aef2ef4dff97f900a6f5de5ce7df9dfdfb83bc31d208ef3c7c8e11bfe3fe7f97f92ce77dc5b7f70779770579e3a4708d7bf9bfcbd83fc51f27846bf8d5dc5dcddc1de15208de75aee2ee6ee0ef0a9046f3aee2d73ddcdfcdfc5fe18f7716bb8b3aef2ef166bbc3bc31aee0ef3c748748e70cd77a7db95d95f85edc5d7e14fdb8baec6ee1d6e36f0d63dc23c51ee088105f5d89dc3adc4de1ae63dc3fc51ee78813c409e1afc2d6e56e3575d8bfc5adc5de5de5de5123bced5d7e16b72b71ab9ceff07f863bcb1fe78ff347796deee1ee0f6f2db78778223c23c10aef4e63bc5ade18ef346204f1020aef2ff2f91d7496ba4b3aef4e6f7dfe5ff3fe5fe5ff5ff5f904239df91c23bfcbfe7fc5fc5fc1cefc8e11bef71f7177177af482798d77bcb5ec5ec2af63d7f0abf855dc5aee2deffd7f89fcffc924708dabfcf7de5de7ad3796bbcf4de4923ce7ff83fc3fc3bc3e4768f91c235dc5dc6ad7f1771731de5aef4c778648ebbd37bfd72db2df0beb8b3db65be16d72d72e72d72e70ed79d76d96f85b5cbdcb5cb5c49239daf5ce76f85b5cb5c7afdb827827821f5e5bb704f04f042abc1bc15a4f24f0e73b5e2daf0c773973973876dce16e782782082d1ace2ce1debb97b81bc35dc7b56f082684106db2df0b6b96b892473ad3796b3cf0826a4f0c208293c549e9a4f4e6f39f24759c9ace4d67a633cf7b5abb8bbc8bc8a479cfb73b7877977162a471527846bb8bb876aee2ae2e63bcd5de98af0a91d57a6f7aee26f4c779e1bc1a474de98ef3dadddcbdcbdc55c7be77b85dde5de9def0c6bb8d042582105f79748ebbcf5de7a2f4e6eb9ea4755c9aae4d57a62bcf7def06f35ab5df96f66fe177387be415f25f20cdf7a5ba5ba475d25d20cdeb0123809057c9748048ebbcc5ce5d20a014deb9c341208090673fecffcffc197fb3f497fb85fd25bee17f48ebdecdec5efe6fe0f91ce5decdecdecdec28e92c6fddc2ee92d770bba43a473ee93573eceef2ed2587f3bf38748216fe737f387b9dd9dd9c3bcb58e7347386b9d31ce68e735e3e5be4b1d258091c3b9c39c31cc6be4be4be415af9057487482ba475cc048e02415ce5127ae74e7dd95d8ddc31ee6f767760c7b8611f2112786bb07b8623c5112088905f3fec6f770f7347df823c31fa697b4ab71b48748276d238e907bb2bb1bb8731525be7db82a475f6e15b70bddc23c511e28ab2c63a4d1d26aebb1bb86be4d6ee11e2889044482faec5f26af70e6be4a24f9d7e08f0ca9dc3dc111e28d7c9b5b8da4da413b6f0db48edbc56d20aa92c749aaa531d26ae6224f11238813c048e22410120a894deffecbee1bce17e48f7d97d8bb9c2af724f1473bd25dc91ee483bd9bdc359c2ec91f6483ba4b5925920cde02470120ac92494d249a92539ff96e66e70e63a4b0123ac94c0482324f1926ac94c649efb6cb9c2bce16db8278a3b923fc93f64b649affd2fecb9c0923b7db86eb857923bae15f4973bd27ee93d76d8fa573812476a694d77385b9c2bcf04f3527a63b923ac93d649f309268491c209a024709208090524a6324f6b6f4af4977a4b5d24529cc74854962a4f5d298a93df7a41a4d6de95e96a92a9009066084b7bd14a62a4f0d26ad67 (by decide +kernel)
  have p112 : safe 11 sphereTable cfg 0x360136010101361d1d1d03 :=
    checked (by decide) validData 19 0x15dc5de5de9cdf73f70778778237aee4d7726bbd3adcbdc68ef0ef046204f1020aef4defbdebdc7dc5debde0de68663bde5b5771ebb8f5de4de9a6f4e6bb8bbd31de7bed72df3d73d7076b96b83bfc59c3bd5f9679678a79ccf7b8bddcddc5dc1aef4e6f7daf7af7ef3f779eabcabc35de7cde3082684106d71579579ef4de18410537a73bdcfdc5dc98c778610415de98ef3ded6afe2de2fe357f1ab5dc3aee1d77977a6ffcbfc80537aef1e73ebc1be6bc5bc9b5e156f262fcf08fb73b79773b70578608415dc9ac579e119eb70579771770579ebb8758af3c233ffe0ff3fe0ff14778ebf9308d770ed7dc6ede6ee1d6fa6b7c35bc5dc38df3c35b8bb833aee35771b35de9d5e57e36d70f7f8d17e18bf04409f6b8715e18810557a6f7aee26f4c779f7f8bf8104d7d6e1c378610414de98ef3dadb9cd9cd9cd9c98f6f36f3770e7d9c6cf6f36f16f07b79b7836eee2ee0ce75fc5dc3b56f96f9778e759e5c20b567a6b7cabcabc53acf35f39bee7b67b6f97f9bbbc704258212f6786159e59e59e7acf0c3378c10960841b9c59e59e7bd67860841b9c59e59e0a014de8bc344208210673f7cd7cd7c1cf5f15f15f0e357e9cfdfb5f85f87357e98eff2ff063fc36fae6ae4d57357157a6b9dae1ef71b6b87f5ed5e15e1cd57a6338212c1082b3cabcf59e9cedf2d701096715e18a1041082abd37bd7f1770109677de4de6aef3d779e9bd39aee0ef3d77a63bcf7d7e56e0212ce1bc30c208210537a63bcf6b56b (by decide +kernel)
  have p113 : safe 11 sphereTable cfg 0x36013601010136011d1d03 :=
    safe_split validData 3 (by decide) p111 p112
  have p114 : safe 11 sphereTable cfg 0x3601360101013601011d03 :=
    safe_split validData 2 (by decide) p110 p113
  have p115 : safe 11 sphereTable cfg 0x3601360101013601010103 :=
    safe_split validData 1 (by decide) p109 p114
  have p116 : safe 11 sphereTable cfg 0x3601360101013601010214 :=
    checked (by decide) validData 19 0x23bc3bc9bcbbd37bef7957937a63bcf6b6f797795785782f5de98af3df7bc1bcd6acf2cf22f2230e73f7e75ef5e1461aa34d6759e9acf4c5785186abd37bd77937a63bcf5de0de0a6f4c779ed6ad77bc3bcbac3ac13aef4f3bb37b3586bcfe2e6f2d3793b93d869acb3cd3793587311e2aef4defbde5de7a6f4c779faddabdaac35ebf175796abcb2cb2c13cd5795587309e2a4f4c679ed6def0af3c379abbc8bd315e786f356b5ce5ce5ce4161ce7fecfadfac22cf51699d6b9d35ce9a770f735359622c7516988b3c478a22c7116188b0545a6f7acb24b4c659eb2c12c149698cb3dad1d6156786b36f58559e1acd5ace7adebdeb5e1de7b5b7bc2bcf0de6dcf0a73c339ab5d1f1ef787793784382bbd37bd77937a63bcf55e08e0a474c639ed68e70a73c339b79c29cf0ce6ad747c7296f797787782bbd3ade6de4de9b4779a208f1de28820d77a6f7aef2ef0537a63bcf75ef5edde7bdd797797782b0cd7cd57957a730846aaf156186abc9bd34de9cff7977a6bbd35de98ef3ded6aef2ef057797797f9178e8bc74465ae73edeebe6de3be3356bbca8ca8c15cc779abbd35de9b5f37f36f1da3fcd57e98bf3c5f8a208317e08af1d57a6f7aef26f4c779fbbcb8cb5de9aef4d37a63bcf6b56fb6fb758eb7d35be9aeb1ceb8cd5c65acf147186b3c88d34469cd518518228cf54698a33df78c18cd6ad77ac3ad9ad9ac74d69a6b4d75a6f7aeb26b4c759faacb2c75569aab4d25a632cf6b4758559e1acdbd6156786b356bbd65d61160aeb4c459efb960966b6b581596b39eb7837ad78779ed68ef0af3c379b73c29cf0ce6ad747c7adebde08e6b6b381396b63e394a3 (by decide +kernel)
  have p117 : safe 11 sphereTable cfg 0x3601360101013601031d14 :=
    checked (by decide) validData 29 0xeeb3ed6eb6eb2eb4e7bb4178575a6bad35d67d65d64089be73ed4ed4ed46d659e7daddacd1f6a76a76a0dadb476da287f51bfa8ded6fd66beb347faddac3acdfd61bc6bacdacdacbb4bb4538575a6dac35d61aeb35759af5f65f65f65ca5ca2856b94b5aed1d768abb4d0aeb35758735d65da0cd75a7dedde9de8def61f7b0fb53b53b506ded66d66ca6ca2867d9416f6b36b76505a3ece1ad7db476f66f66f66fa6fa29c2decdecdf414fa3b7d15bd8616b6b365365342dac36d63b6b365365142dacd9419b6b0dad94d94d9416b65142b5b6b36b26f0da36da6da09e6decdecdecdec9f4a1453856becdecdeca94b0be6dec36d66ca0aab4db282a9535adb59b5a636da3aeb2eb2ed042d6f66fa6da6da6b6d36d2ed366d15a0b6f0db68eab535b7b36b36b354282a1c35b6d1d42a6a15310a0a853cab6da3a870d428a9b4750a2bd7d97d95d96a94b5aeb0d768f39feb0fb3eb0eb047586b7da3bdf587d9f5875823ac35bed1df31d668fd0ed0ed3d63b471da6857597587d97587582b1da388505ebacd5d69be6d1087884157597682bad39bdffadfacf7d67da7da7866facbecbb4b1453b57d9769769229a53cd7597682b9afb2ed7c56eb0c505eb15329f7587bacb5d69bdfd9f69f69229a53beb2d7597682f5d67a6b26b35368339bfb3ed7ed0c534a77d65aeb2ed066bad35d698eb0eb347682bad37bfddbdd3fd17eec3f761fe52d7eb477767f67767767f65bc5042d7ca5beb3de29e282f14f78a6b56ebcf1c578e28dd69d68279bbb3bb4ddd93d9dd8337f67f67addd86f94b5d67bbd2bd1df696b14548a2a4515629ad5baf3c715e38a355a75a55a094eaecaf474f648a48a6b53d96994b5a470d568e91459cfe295d9628335f658a0bf7d17d86bdd45d61af76b629ab3533ac70d628ab15358a58a0ac535af0886ac5155d93d93596b55a3a4515629e914d48e1a451522a6914148a9cd628629e314158a98c53ded6ee56e52d72a6b9535ca7ca5ca4089be73eca6ca6ca6b65067d95d94b5f670fb68fd945fca6ae53652a52d729ab9417aa52a5056b9c35da3ae515729b31ca6ae54d72a7d94d94d94d6ca0cfb29b29b282d9419b7d296d94d94d6ca5b6505b29b282d9536ca0b670db68ed9456ca0b5d2973f4e74e14e0cc7eb4eb42b4199ff29f28728336aa52a5365365345296a94114a0aa54d52a6a9c355a3a8514529621417aa54c53862b475ca6be6210f1082aa54def5ca4ca98e53df29728221af5ca9a654c729ed6be57e56a53d6d9528337adb2e5066b74b7415da39d729ab94b5ce1ae515729ab94b1ca2ae52254d12a7354a14a78a50552a6294f7de506535ab5ded0ed66d66d1d36a69b535da9bdebb49b531da7ead2cd1d56a6ab5349a98cd3dad1da15a786d36f68569e1b4d5aef697684682bb5311a7bee68269adada05a5ace7 (by decide +kernel)
  have p118 : safe 11 sphereTable cfg 0x3601360101013601141d14 :=
    checked (by decide) validData 22 0xaef2ef2ef2ed0673fdc5de5da0cff7863bc35de9aef4fb73f733f87f8e9bddb8dbc31de68873ca3bc3bc2145287370eb4de1de0e6f1ce3bc3b450bdb9bdc7dc7c7e3e3e6f1d378e51a6f36f0ef0ef3da16de4fe7de4de4fe6de1de68ef34439eb2bd6d6da1da1da7b4254de4de4da284f3cde1a7f36f27d2ad36f36f26f35a2b417ad368e55de5da0cd75b875de5da0b53793f9b79b79379ad5de98873c439e9bcd5a6f1ca3bc3b450bd37869bc39aef4defbdebdabda7957797682bbcf7aef0d379f69769e55de7a6f4e6bbc3bc3b450aef4c779eff5cd7cd7c3eff2ef2f5715787eb8ebc358e784734baf9af830da5841342dd5c3adeabcebcafcbbcabcabc11412b56f0baf2bf2ef2af2c715ab7bad2bd2ed2bd2ad2c228211456ade12ced735f3570eafcabc79eae2de757e75ed5ed5e9aaf4deb55e38f5786afd6f8afc3b7c3dee2ef0d76b96b96b8358a2955795795682b1452bdabb5c3aaf2bd2af2ad056ab472bd5786abc39dae2bd26d245356eb472baf0d5795e9369229ab55a395eabcab417a6f0d379368339fef7c67c60de38655de58e58a09663bc35de9aef4c7787682bbd37bdaddfcdfc5fe1afd4cbbb875fe5fa0cd7f86bbc75de5ce5ca095ff97f9779168289cb9bd178f39f5e75e35f0fb68e5ffefcefca095ad7c3ffe6fef1d6f96f96e96e8250aef2ef2ed04275be1aff2fd05ab7c35fe6aef1e6bbcb9cb9412cd77a7dbddb9dbc36de195b79af9b78ed74d7410b5f0db68e598bf7a73a74ca2bc717e17e08a514229cf5f7f77e7a62dbf865efc6fe1b7f3bf2dbf8edf42f416fa384adfc39b6f0af0ad14276bff0ff047e823bc717e17e38af1c5e82f6abf2bd2bf0bd05e55fe6aaf1c5f85f85f8e2f4128af1df317e18af1d57a6f7def2ef3d37a63bcfdfcffa5fa5fe0fa0b5e55fe1eee06f0cebfcb9cb9412cc3f861bc74de98ef3dadf9cdbcdbc3ee66ce6ce0d728ab6bd679e796f97f9679728ab6bc2b7cb7415ca6ae52cb3b9cdbcddc3eef1f6736707b9855ece35e75be5ce7ce59e1ce2bd6d59e38f6787738b3c359e7add2e52e52da559e59a09d6786b3c39dde3e75ce3cf0d128ab6dce1d6796782359e59a0bd138689c89c144a2ce7d79d787fbcf4cf4c195be98bf4e1abf2bf1d5395282554e5aa70e7f9839c35ce9fa62a74d6df5c15e1aaf4fd3153a6b38a70d53a6a9d314e14e28a50553a6f7ae72674c739eb9c19414ce98e73dad5aef79778778768a15de9e7e66e2f37979bc34de4da4de11a29c334de4da2cc4786bbd37bef79779e9bd31de7ebe2bf2bd067ab8bd5c5aaf2af146abcab45984f0d27a633cf6b6f78579e1bcd5de45e98af3c379ab5aef2ed15779079078a83419cdff9f79c7bc682a3d33ad77a6bbd311e11e288d0547a6f7acf24f4c679eb3c134149e98cf3dad1de15e786f36f78579e1bcd5ace7 (by decide +kernel)
  have p119 : safe 11 sphereTable cfg 0x3601360101013601021d14 :=
    safe_split validData 2 (by decide) p117 p118
  have p120 : safe 11 sphereTable cfg 0x36013601010136021d1d14 :=
    checked (by decide) validData 25 0xaef2ef2ef2ef0673ffefde5bef2d7b97f8abbcb9aef4d77a7dfdffcdfc3fc23cf688f1c7f82f6b6f0ef26f08f1c7782f6adb79378778779e16adbf9fb93b93b863dc17a7f15a9bc9bcdbc3bc23cf69c2b6de4de6ae6dfcbfd36de5aff4d3793796b5fe1de5b5378478223c23c13be6bbd37beffaff977bcb5fe5de5bd7796bbc93c93c16a6f4e63bcb3c33cf3aef4c779eff7ef9e59e7bbf0cf3c279a13c1d9e3b5eebdab9b3c13cd3eaf175786f5baf6ef6af6cf1daf5bbf2cf2bf04f05678ed7aaf2af3af2cf04f35e13add79579eb9ab72bf1557957a6b56e1abf155795796b9a4f4c679ed6def2ef0af0af05ebbd315e7bef78379ad5de5de3a2f4c579e1bcd5af739f3b7317386b9c378573a6b9d35ce7ce5ce41e9be73ecceccecc597b31b3bb33b31abfcdbcb2ee67662e70d73a622417b893ce198ff31bf98decefce6be7347f9dd9c39cdfce1bc6d9cb9cd9cd9cb9cb2bc3b98bdddd8bbcb5bd7f977965dcc5127a893ce1dcc5cedccdcc9aff2ef2caa2470bdab9cd9c3dcbdcbbcb58ff2ef2caa2470bc6b9cb9cbdcbdcbbcb5aff2ef2caa2475ce6ae70de19ae72e76e62e70d7386f0b57397397397387796a247585e35ce6ae70e6b9cb9cb9cb9cb9cb9ca3c51123957386f0ae74de19ae74fbbbbb3bb1bdb8b5f7f76e2cbd9dd9df9cf9c39c111e7bdad1f677670c6ddcddcddcdbcdbcda4111239ca16de6de6ad6dfcdbcb2b670dbb87b86dfcbfcd2b773770ef36f0e904448e728f7347b8616ee1b6f36f0e9042b6de1de2956ddcdbc23c23c70ac478a23c571e3b8f1ded9af73773772f70d778aa2470af7357ba6abcb5ae73672e73573a6151618d479478a55ce6a8f28f28f28f08f144786109d4786a3d351e3a8f1d478af51e11e0a8f1d478ea3c751e2a8f4df3fccfccf1c7f8f15ff9df9c23cf78ff387f9cd7ee7ee1ee0adff9ff87f82b2bf70f70f73c2fbcb7ce1bef15735ce5ce51e1120bd739ab9d37cda23cf1103ae72890573a737bff3bf39ef9cf3cf3cf6cdf39f39e79ab3cf6af72cf2e724905249a72cd7397396b9af72cf2cf2c905648272ee70f7396b9d37bf73cf3e724905249a72be72d7397382f5ce7a6726705279b39bf73cf3cf0c904e57ce5ae72cf366b9d35ce98e70e704679ab9d37bfdbbfb9e7be482d7ee7fcf37f796bf9e2bb73f73cf3cf3dafdcf79e6bef2d6e9ce9cb2c378de78b376e76e76e9ab70c2edcfdcb75e2bcf1ddb86bdcf79e792492985abbcfa415ade78a93c93c749e3a4f1d279ab3cf49e6a4f0d278b39fcf2cf4de79bb3cf59e9bc279ab24749e4920a4f4e633c324159e98cf3ded6aef2ef2d7797791796ba419cfb7bb796fbcd5de55e55e552085f31de6aef4d77a7db8dbcdbcd98ef3557a623cf15e28881c57962bc355e9bdebbc9bd31de7aef6ef0690574a6ba530a6f4c779ed6bef6ef6ef6ef2ef4e7ba410aef4debbd345e4520a2f4e62bc2a4155e98af3df7bc1bcd6ad67 (by decide +kernel)
  have p121 : safe 11 sphereTable cfg 0x360136010101361d1d1d14 :=
    checked (by decide) validData 18 0x37bc3bd9bcdbc3bc3bcf68537a69bd35de9bdebbc9bd31de7eaf3af2bf6ae2af0d57867d5e5bc2abd355e9aaf26f4e6bbc3bcf5de98ef3ded6aef2ef2ef2ef0673ede5be5de3cff79a3bcd5de9aef4c5f85f822bc715e3aaf4defbde5de5de5a6f4c779ed6ecf3cf2df6ce2cf0d67867d9e6bc2b3d359e9acf23f22f22f2cf39b5f7af74e7ce37a70bd3c3e9e1baf3d67fbef5ef9ef9cf9e1bcf0c2b3b7df05f87f3c76abf2af2cf2cf2af3d5082155e7acf359e55e7cd67a62fc2bc2bcb3aaf4def5de5de6a6f4c779e1fc1bc1bcb3aef4d37a63bcf6b56b (by decide +kernel)
  have p122 : safe 11 sphereTable cfg 0x36013601010136011d1d14 :=
    safe_split validData 3 (by decide) p120 p121
  have p123 : safe 11 sphereTable cfg 0x3601360101013601011d14 :=
    safe_split validData 2 (by decide) p119 p122
  have p124 : safe 11 sphereTable cfg 0x3601360101013601010114 :=
    safe_split validData 1 (by decide) p116 p123
  have p125 : safe 11 sphereTable cfg 0x3601360101013601010102 :=
    safe_split validData 0 (by decide) p115 p124
  have p126 : safe 11 sphereTable cfg 0x360136010101360102031d :=
    checked (by decide) validData 16 0x2bbcbb935de5de2aee4eb7af78411edade3a6f044106bb937bd779778a9b931dc7daf5bf2bf06f796108d7daf1d5782108375c75c2aae3d571e9b939bef2c71577a6bbd35dc98ee3ded6aef2e715771771130b39b5f35f15b78ebfcb9c56aef2bf2a715735fe6aef1d77262b82b8514c5aae4def5de4dc9def3d7797796b9c54dc9def3dadb9eb9ebbe5be0ae7341116f7dcf1d6782088379cbce2ace3d671e89939fa72a70220c2a9d354c98a63deb9c9993bce786635ab5def0ee26f08e1d7726f7aef26e4ef79eabcb3c749c9dcf3dad1deb5e7d6f36f7ad79f5bcd5ad779771072735de7de71e7a8f4d47a6f5dc988e3deb3c9393b9e784e35a3bd6bcfade682e2d673aef2ee2ee4e7fbcbbc3bc30aef4d77275bd7bd61cf6a6f0443069bc35dc9bdf7bd7bd71cd58e7b5779e9b8918d4dc9cd779639abb931dc7bed7ae39639af55e08460d57869193b8e7b5ab9cb9889939ae72a72d7326298f7de706635ab9c8993b4e7d67356b1debde11c7bef78271adade05c5ac77ac79f53cda5e59ce5 (by decide +kernel)
  have p127 : safe 11 sphereTable cfg 0x36013601010136021d031d :=
    checked (by decide) validData 19 0x57e97dafdafd96becf69d7696bb4bbda5d45d439d751efa8ba880937ce7df4dec9ec1fda1d608ea0c751edec71b7d142fb4ff4fec77d659dbfb4bacbb43ac71d478c2bdfa5f65f61f478c2bf4d5da5d6dd64d64d6185e75aed2eb2eb2ceb9d752f5057a82bf455fa2afd35769758eb9aea4ebaabe8bdb4baeaafa2d6d56d56d56b1da75d7557d16b6ab6ab6ab58ed3ae73afa2d6d56d357fd5fb43e877af50ea0fa1debe939df536fe8b7f4dbda5b6bdabdabd823ad65deb5eb0ea0c6d4d64d63842208f1041d7557d16b69750ebafa2afa34411ebec11041afa4d7516ba939bdf7f57ecff57f49ecbecbec31866bec7186fe97d9fd97e97d8ebecb98c2fbda5d67d65da4d63cc615af52f5157a9ebf455fa2aed2debb4bac75ded5eb26b05751f51f51eba8f68c37b572c7b9649608525067bda5aea3d351350e928d9cffe97d9fd9fe8658ed5f698c2bb4bac75aed2cb1e6bb4b5d498ea0ea34650eba937bedaade8b6b56b56b56ac779d76f45b5ab5a7aee6ae69f72c7b9a59a0bdf6ed6ed6ec11dab2d559658e159659658668de108468420edaade8b6b56b492873aede8b6b49a875aca5cd5cd1ee68b734f5d45b5e92d6ec92c14d658d2582b2cf084234210692939bcd2cb1d66a6b35359498ca3ded6aed2ea2ea22a2e73eda6d65d65da1563ac551e30aed2eb1dabb4bac79aed3575276b56ac9ac1104184550eaa937bd76935277b4f5da5d63a6a4ef69ed6ded6ed5ed2ad2ed2df37ded1575820883bdabd6044185750eba8f4549cdd69558eab5355a9aaa4c551efbda0d46b56bbf65f60deb2eb056bac75d61afa2ea2eb1d77ec3ec15d45a0a1d058e82830141ce75ed7ecdbf66afb06f5af58ebac15a8b1d7586ba8a28f5d49cebdabd837ecd4f60d6b5eb353582b11478823c450e22c7114180a0d4526f7dcb5cb3d6582b2c37945947a4a35651e92939acb0ca3d6526328f7dcb5cb2cb35eb2c10941acb0d252772cf6b5759751152735d65565aea4c551efbd60d46b575915276acfad66ad67 (by decide +kernel)
  have p128 : safe 11 sphereTable cfg 0x360136010102361d1d031d :=
    checked (by decide) validData 22 0x15fa5ba5fa6afd356bb475da3ded5fd2fd06f68f7b477ded3ef057697782fbda5c4bc65ad7697682f186f6af6af19f18217c41aef696f2f68ef5ba5da3aed1d6f1770f35de085770abb8d7a024d010739f5d35d35d35d166d7455ba6ba5ba6add15f30f6d36d76d36f2a33630c615aed2ed2ad3d7309eb69b69b69adb475da55a55a3ae6db4509ffe9fe9fe8afb475fa985768ed7da6d5d55d2dd06b69768272add2dd1435b4bb413aed35769b3abaaba0add06b68f7b4bb416aed2ad3c2bb4d5dc5445ce7db5db5dbc16da3b6f36f1c2dbc50f6d76d76f05b68edbcdbc70b6f142debaebaebe746185af821b5af5a75e084eeb4eb533fbd7bd7bf3a30c2efc10dad7ad3af042775a75a99dabfdaffaffe0bff05ff8afb470b6aeaaeaae8357c52d7d57d57d1435b476abd2ad1e76b4755a55e10418820deabc155a55a79d56a6abc555a5460aad3d5182b55a9857697687705116f5da9bdb310478820f56b5696ab4155a0aae4e6f7aed5ed2ed3d371311739ded3ef6af69779719610aed3c211a1083cdacda5a6d0536829b939ded3dadb9adbadbadba0eed1cebf4bb476ddd5dd5dd06f68e7b9ab9a0b56e96e8ebf4ddba5babba5ba0b66b74155a3aed35568e77cdeb7d77db7db7c15be9bd6f82bac73ae32e32d7196b8cb1acf15678ab8cdbc6bc65c60aa33deb8cd5c60ae30c6104458220ee6ae6ae6ae6ae78a57dcd2dd5dd2ad1cf734d786ee96e836b4ab415445445ad6f0aab473ace15711aa8837bee6ae782f3cb8c359e785e78b78cd5ba5ba5d63aeb1ceb8cd59e0aa33deb3c5bc65c65c61bd7182308222c11077357757757b4755479d711ab88d59c2beefaf5af5828ac13de335e78af8cdbbabba5be0aed35158e759e2ae3356782a8cf785112680934445a232d110608839cf6ebaeb6ea6a8c10f5d75d2a3043af4a8ca8c30cdff75f75e8c17460876e96f95186a8c30cdb575574b7415be295519518615ba5ba5ba69db3ffafc65c60ae30c2bf536fad7ad7a305d182175a3ead2af2a32d5186155a3cd5695695196b9aed7ed2e3056bb5369d519608835ba55a54459d670aa8835441ae2355196a8c15461aa24d511ea8939dbd3a33a3042eb4757a55a3cc511e208f14458a32c510608835449bdebf4bb438cb3be22e23d311ab88f4c49cd768711eb8931c47bebeab68319675c608620d71869893bda7b5ab (by decide +kernel)
  have p129 : safe 11 sphereTable cfg 0x36013601011d361d1d031d :=
    checked (by decide) validData 21 0xaed5ed2ed06f6af69f79779e80930a020c339bed7ed36d2ed35769a17aed4d76a6bb4bb939d6d76d76f06b6ab69b5bd5bcbbcbbc208f1b5a1adaada6aef0673ade2b6f36f26f3577a73086f6bf6bf782fbc15da5da6aef066168823c41075b4bb4bbc10aed34411ebb851041aee4e6f7ded5ed3ed2fd3ed5ed2ef2ef0420c615da7ccf30aed2dabb4f5da7ded5ed27d5ed26f26f2430c2106309d3696bb4f0b6f697682fbdabda4de085771e9b934dc2a6e0d01269b854041ce6bb4bb93bdabda6ded3576a6f7dad5bd7ad7ad06d6ad6837f573477ccf7b4bdda5fa5fa59a39d769737bfd6bd7836b56b4fb5eb5eb5eb5e58618def0ced78aef5ef5efc1f963fc32c305619a355e29df697bbcb0c3d861bd5e95e95d8eb2c75865861ac3346abc53aed2d769f37baf2bf3bf2ff3d658e75de5bdd7ad795793796155e0cd579eabcb0c37cd578a108423421076b56b56bd6bc90c3185369379218690c36aed78aafcafcaec749639d379610dbd5bd5bd06e6ae69f734539ef696bf57f4bf4159a39d7696bb855841bd5e95e95d8eb2c75865861a43346abc53aed2d769eabc10bc211a1083b5ab5abda7aee3de9f56f4bfcbf837a4b1ce9b4b4de085372680934dc5a4235219a9b8548418420e73fdafda7de0877697796186b0c30cd76976a735da5ac3342106bb4bb935dc9cef6af6af7ae186118418420c2bb937bdad (by decide +kernel)
  have p130 : safe 11 sphereTable cfg 0x360136010101361d1d031d :=
    safe_split validData 5 (by decide) p128 p129
  have p131 : safe 11 sphereTable cfg 0x36013601010136011d031d :=
    safe_split validData 3 (by decide) p127 p130
  have p132 : safe 11 sphereTable cfg 0x360136010101360101031d :=
    safe_split validData 2 (by decide) p126 p131
  have p133 : safe 11 sphereTable cfg 0x360136010101360102141d :=
    checked (by decide) validData 13 0x11debde4de5dc9bdebbd7bc9bc14dc9cef79eabd6bc9bc14dc48c2ce6bbcbb93bde7bdad5debde5de0def5ef0673bde5de0aee4ed7ad782ab937bef7977937277bcf6b567ae79138373c89c89d30ce6a9ca993b4e7bef3ab39ad5ac77af793797726f7def2af24e4ee79ed6d6f0ef5af3eb79ab5def2ef2ee4ec79efb9ea9e6b6b7a9796b39d77af7977837bd7bc19cef797782bb93adebde6a6f26f04361cf4de3a87177797782bb835de0aee4e6f7aef2ef0ef7af7829bc1bdebde1de0bd37069b8b9cd77977277bcf7daf5af05639eb1cd55e38c7172392382918348e0a464e771cf6b6f39739732769c99c154e9bdf79cb9c99d31ce7b5ab9d79c89c144c9ced39f59cd5aeb7af7ad78679ed6d6f0ef0af3c379ab5d1f1ce5 (by decide +kernel)
  have p134 : safe 11 sphereTable cfg 0x36013601010136011d141d :=
    checked (by decide) validData 20 0x577977af78778339aef2ee4eb7ab7b3797793787706f9b469bc14de0aef2ef4d772737bd77af7937837bd7bc3bcf0ce77bcfb5eb5ed5e57ed5eb5e5de5de0846b5eabc199ed797378d5782abc1b5eb5eb7eb5ebdebde5de0a4335af3daf2d5782f1baf2af3c29f96bd7fd73c77a4f05272693853a6e2d371a9bd34dc5a6f3673bde5de0aee4ef797782bbd37bdad5debde5de0def5ef5ef5ef5ef0c610ce75bd6bd6bc15d6f2ef05778215de6aef5af2af056bbc15dc9ced7ad782ebcabd6bd6bc17cc2ab937bd77af7937829b939def3d77977969b93bde7b5b73d73db3cb7db3cb3cb7cbbc75c658d678333dcf366f1acf05678373d73d77d73d73d6bcabc15c658de7b9e6acf05e379e59e786e7ae7ae79671ef1dcf5cf2cf05679ef0a2e4d101739fbf7af7a36a36a3066b3abf2af2af2a30d5186b3cd5f957bd19d78518615469acef3cd59e986dfad7b5795186b3acf2af3c2b3c159c59c1aae3e7377e75e3abf2af1e6abcf5465aaf2a20d572737bd779779b7bd7bc14de0def5ef0ef3c29b8d9cd77977277bcf7d6f56356305718235de0a6f2620d37273bde7b5ab5aef5ef2ef06f7af7af5af58230ce77bd7ad7ac13aef2eb2eb04e15de2aef2ef2eb1c6bb939d775f766f66f0737835bd7bd63c20837b537ac78e19d8b58b04ef6d7f57f053f835bcb2d6f66f26f26f26b0cf36aeb78addcfdd9bc9bc9bc30b8b1ded4ee4ee2cd3793782b4de2a6f143bdd5dcbddbddbdc17b47bbdbbc15eef15779479458670aef157782bb8ba839cdefbeebee7af72f7042bfc55de5def5ef2ef05f7bc9bc15de786fbafb9f7dd7bd7ed72cd3bc29f854dc5ce77bcbbc15dc9def5ef057726f7db75cf2cf3f57b5783abc155eb5e59e0846bc6b3cb3c128319e752cb2c13b5f6fd6fc157e0daf2cb6bd7bdabcabcb2c79b5ebb5e2eaf2af2af0c2abd3b6eb6e0acb3d659a755e55e0ad578aabc50daf5cf2cf0727b278293c16bee5ae58372cb2c17a4b34e93c549e0a4e24e1d250739acf2ce4ee79ef6b577af7977837bd7bc19cef797782bb93b5eb5e0aae4defbde5de4dc9def3dad5de5d63def5ef0517828b88b874541ce6abcab93b5e7bef7ab79ad5aef3af5af582bac11ae706f3af5af5837ac11ae72eb0c37ed7acbbf6bd6585042682079cffdbf5bc5b45b458333ad7d9759739459ea2c33ae6becbadbacbac151679d6b9d30dfb5eb6e76e705458675ae72eb0c2b9c15cc5cc7aea0e73af6bf66b7b57b27b066fec9ed3686c7ac7829fc12d6b5eb3535ac58458270aec59ea2c75165169a8a0d452737bee59659eb2c1b965967a4b06e5ae59f72cb2cf0a084d040f39acb2ca4ee596582b2d37bee5ae582b2cf59668cb1f259258292834960a4a4e772cf6b6f5975975276ac9ac15569bdf7acbac9ad31d67b5abad7ac8ac14549ced59f5acd5ace7 (by decide +kernel)
  have p135 : safe 11 sphereTable cfg 0x360136010101360101141d :=
    safe_split validData 2 (by decide) p133 p134
  have p136 : safe 11 sphereTable cfg 0x360136010101360101021d :=
    safe_split validData 1 (by decide) p132 p135
  have p137 : safe 11 sphereTable cfg 0x3601360101013602031d1d :=
    checked (by decide) validData 15 0x577af7977837bd7bc7bde3ce6bbcbbc75d89b7f57f57f27d0433ade5bef3ff1d7fa69bcb68843d37862105dde51e3aef057782bb139bdebbcb3c7bdeb9e3aef3d361360e930d9cd77976277bcf7dbf5bf5bd0436bcb59e78443557861105b7eb9e48e6bed79693c14989cee79ed6def2ef2ec4ed79efbdeade6b577af7917828b139daf3eb79ab5aef5ef2ef06f7affaf78778eb0ce7fbcfbcfbcfbcbbd39b8f3debbd30aef4f7797782bb139d8f58f38d28d28d3e69bc50854626f7acf5cf24f0526273b9e7acf24c4ee79ed68ef5af3eb79a3bd6bcfade6ad67 (by decide +kernel)
  have p138 : safe 11 sphereTable cfg 0x360136010102361d031d1d :=
    checked (by decide) validData 29 0x15f65b65f66afb356bac75d63deb5fb5fb5fb0c37ac7bd63aef5aed97d9b7ac77d63ad7597582f0deb5db5fb36f58f7ac75ddb5eb1ef386bacb9cb9455ca7ac2bb075c82ae4357217226b90f9bd022681059cfad9ad9ad9ad8736b61adb35b2db356d86f987b59b5bb59ae9b28ad94d6ca2aa70db38a15aeb2eb2ab3d7309eb5bb59b6976a616de3b6b36b1db39656d6184ffecfacfecfec37d63ad7da615d63b5f59b56cb9d5acbac154e5946b6cb6c30d6b2eb04ebacd5d66ceadaad82b6c1ad63deb2eb05abaca9cb0aeb35721721ea90b9cfb5bb59ad9bd9bd86d6d6385ad9bd9b58ed6d63cdb59b68276ce187b5bb59b59b296dacd94d9455cc2facd6ce6d66f66d63b6d1c256f66d63bbb2db386dac79b670c420a21057b6b36d04ed9c30b7d3bad9ad9ad9ad9ad873987d58ee94e9530fbb3bb3bb3bb3bb0e730fab1dd29d2a616bab3ad04e174e1adfdafd9f59f5a6e9cb108288415fd9a17be70df58edad6ad60aab2ab2dad9bd9b58ed6d63aab4dedacab413aab4d53861ad6ad60aeb2ab2a72bb2af1d378ea9c34ce1aa72c221057aab2d338621051082a670d558ef0b55d95d82aecaec17abb4d5386aac75aab2a72e77ecbecbec10aeb1d758ebad36cc421e2105d5654e5aab055582a9139bdebad7acbacfbd65c84089be73bd67dfb3fb5fb3e5053da730deb1d759e110d5ce18441735933969ac14d60a644e77acf6b56d96d9ab6d76cb6cb94b94b0adb4c276de72e7046b7cb9cb9cb941595778ebacd5be5ce54e795738ab5d66ae72e715738ab5be1adf0d7397396b9cb5ce5ae70d7386b9c52def2ef2ed04273ae72e72dab9cb5ce2dcb5cb5e52e5142b94b94b5ca5a252d7386b9450ae70c379cdb96b4e54e5bd6dad595582abc73ae7355396fbce1adb2db2ef1d778e754e7ae5042b9cd7a272d738b72d76d7bd79c555879ef39b79cdb4e1beedaf7af6828b413de535f29b76d76cb7415d66a2f1ceb9cd54e7aa505e89c344e185122681134485a272d120a09059ceadb6db5282a941f4e54a0aa505ea9530fe77e72e74d729529617ca68573a6db5ef5e75a0aad4c2abd33ae7355396a9c354e28a72d5386a9c554e5489aa44e769d69ce94a94a94f9aa714215489bdeb9d79c99c14c89cef39eb9c9913bce7b5ab (by decide +kernel)
  have p139 : safe 11 sphereTable cfg 0x36013601011d361d031d1d :=
    checked (by decide) validData 25 0x2bad7acbac1bd6bd6bd65d60bd022619cdf5bf59b59759abacd0bd75a6bad35d6dd65d640898673ad66d66d66d69b5b59b59adaddacdb413b5b586dac39d6b56b56b2eb35a14f66f66f61b6b2ab4d5386b5b6d36d2ad2e670d6b36b27b2fb2ab2d6a1cf50a2cc2a1c36de388414420af5d64f64f66d66d65d66cd55a6dbc75a6f1d69bc74f65f66d65d69aeb4d6b5de38843ca9bc3108288415ed4f65f65565ad778ebad5aca1415d66a8505ea14f2aeb0d7786baca1cf50e7a870cb3986f59f59fd9f59f786b7de388414420afacd7aeb2eb2eb05759af985a210f1082d6b2eb2eb042bacd50e788416b597597582bad30aeb35421ea1cf5d83a8414420b39bdf7ad7acfacbecfacbad7acbb4158e2b5759f33cc2bacb6aeb3d759f7ad7ac9ed7acfac9f49b4748e2b4274d65aeb3c2dbd65d60bef5af5af59358216deb5eb2eb05758217a044d020b39aeb2eb2eb2c43673bd6bd66deb3575a6f7dab3ab3ab3ab4deeaceacf75e3abb3ad1df596f14b14f6bc534aeacfacb78e7bc734aeac37561ced5ad5ad59f596b0dab2bb2ad5c514ebacb576bd65aad1ee29ab1456dab0ed58617dab5ab5ab26b2d61b5657655ab8a29d7596aed7acb55a3a4515229adb561dab0c2f9abb3bb3bf0df596b75a3bab2bb3bb26b2d7358e1bad1de28a557655a58a29d7596aecbecbacb5aad1de29ab14558e1b5eaecaf4af4755a39d3593d9368e914d6a6b2d3596b986615f6b767f6f7658a0b55da615f67acf1cebacb58e1aeb2ee3ae396282b1410aeb2d639eb1cd6bc221a1105b56b56b76b76b5a39c2aec9ecb57a48a48a2955e8e93473a4535238614d64d648e6b561bd6b8e6dc7357dafd97d82b3c73aeb2d6386f57657657e57a09d678e75d65aeb3c2f48e684416d593dad7ad68293413a6b2d23869acb0dfb5cf5c715661e7bd65deb2ee3876ed6ec9f414f65a4f1ce91c34d65aeb3d628217a444d0226910d48e6a4414220b39afb3fb3cf1d7da6bed358e2acf1cebacb18e6ac70d638abacb1135889cef5af59e29629629f358e2842b1137bdad (by decide +kernel)
  have p140 : safe 11 sphereTable cfg 0x360136010101361d031d1d :=
    safe_split validData 5 (by decide) p138 p139
  have p141 : safe 11 sphereTable cfg 0x3601360101013601031d1d :=
    safe_split validData 3 (by decide) p137 p140
  have p142 : safe 11 sphereTable cfg 0x3601360101013601141d1d :=
    checked (by decide) validData 25 0x577977af7af787faf79778779760b37ac23bc72ce6bbcbbcbbcbbcf9cd3f93fab7ab79b7ab79379b79579438421ef9a6f34a9bc34de386612a6f3ef26f38736f26f3669bd32bca9bd36a6f0d3786b4de3ad378ebbcbbd3dde5de5de985778f39bdebbd7bcbbcfbdebdebdebdebde6b5ef9cef79eafcafcbfcbbcb5fe5fe58e2957796abcb1c558e2b5abbcb55e1aaf0d6abc75aaf1ed7ad7ad795f9379239ab55e785d78e50daf5bf5af2af0576bc72aaf2af042fb5eb7ecde5daf1ca9fc9fd34fe49e39d37869bcb0a6f4d239b39aef2ef3d77977af7977937a615de3ac414b39def5c71577a6f7b5abbd7bd7bcbbcf0dff5ff5df2df056f8377d77cb7d77c81054082cde11debde458294f3bbe1dff35e1bde3ce6d7cdbc77fe6adf2ef1e6bfcd5de3aef2af2a7157bfcbfcbfcbbc75c82cc2bbc79ceaf9af9b78eafcafcabc77d5f26f36f2af0843e65b7e585378ea9cb7ceaf861afe6de77e74e2ad3fabf95f93f9df9df8eafd3108795e12a6f1e69fc30b53fadf9ff9df9e9fd3095378edb5e3aaf2af2a416737bd77af7937837bd7bcf9cef79ebbcb9cb4de4de4c82ce77bcf6b56f9739679738ab9c55b5678f73d79cb7cb9c89cb6bcf1c25b9ebbebce5ce0b6e78e559e59e085f77d77d77cb7c15be7bc379d79d79cb9c10bdb73d73c8bc145e084e881344e5ce6e9ce9c554e9aa74d53ad39539102619ced3ad38b69c554e54e9cdefbce5ce4ce4ce9cef39ed6ad63bd7bc9bcbbcbbcbbc59cdef5debde4de0def5ef3e73bde7aaf24f24f24c1673b9e7b5a3bd6bcfade6def5af3eb79ab5aef5ef2ef06f7af78b7bc59cd779778abbcbbca3cf5d82ce763d63c5b1e2a8f28f4e6f7dcf2cf24f24f4e773cf6b6b7877ad79f5bcd5ace7 (by decide +kernel)
  have p143 : safe 11 sphereTable cfg 0x3601360101013601021d1d :=
    safe_split validData 2 (by decide) p141 p142
  have p144 : safe 11 sphereTable cfg 0x36013601010136011d1d1d :=
    checked (by decide) validData 21 0x477af7937977977a737bd77937af78779f39def3d57ad7957836bc9bc9bc14de98673bde7b5abbcbbd7fc3bc71de3ce6bbcbbcbbcabcf9cd37ad7976bcb55e9bdf7bcbbc9bd31de7b5ab3d73cb3c1b9eb9eb9e59e0bd102619cde79d795f9579579670bd67a6b3d359ed9e59e44098673b5eb7eb5e55e59c2abcabd39bdebbd7bc9bc1bdebde7ce77bcf5de4de4de9cef79ed6ad6bbcbbd7dc3fc51de5ce6bbcbbcbbcbbcf9cd3f93b93f8a9fc53a6f2d3796bbcbbd3dfe5fe5fe985779739bdebbd7bcbbcfbdebdebdeb9e3b5f39def3d5f95b95f8aafc53aaf2d57976bd93c93c13a4f0727927927a619cee79ed68ef5af3eb79abbd7bc8bc1bdebde3def1e73b5e7d6f356b5cebce5ce0de75e75e72e705e82130ce6f9df9cd9cb9cd5ce685eb9d35ce9ae76e72e72084c339d673673673674dad9cd9cd71e71e395b386d9c39af73772770d378aa3c75ee9aaf2d6a3c551e51e1a8f1547a6a3cf7cc379cf9cfdcf9cf9c35b8f15f39af5ce5ce51e7be6168883c440f59cb9cb9c10ae735479ea3c551e3ee76e7057382a2135ce9a8f3d478aa20751e3ce6f7de75e75cf35679ed5ce7de75e75cf36e79edbce5ce0bef3af3ae79b73cf6de75e72e705738217a084d040f39ae72e72e72cf3673bcebce6dcf3573a6f7da73b73b73b70d7796b56e7ee79e59e7b5679abbcb5ab727724f353796b9cc373c559e59e6bd679ab3c7b6ebde4de0ad679e93cd49e2a4f1d279a93c549e3e4f64f052782921349e9a4f35278a920749e3ce773cf6b577af7977837bd7bcbbde5ce6bbcabcb5de5de5de7aaf2e73b5e75e55e1107cc2abcabd39bdf7bcbbc9bc9bd39def3dad5debde5de0def22f22f0517a619ced79f5bcd5ace7 (by decide +kernel)
  have p145 : safe 11 sphereTable cfg 0x3601360101013601011d1d :=
    safe_split validData 2 (by decide) p143 p144
  have p146 : safe 11 sphereTable cfg 0x360136010101360101011d :=
    safe_split validData 1 (by decide) p136 p145
  have p147 : safe 11 sphereTable cfg 0x3601360101013601010101 :=
    safe_split validData 0 (by decide) p125 p146
  have p148 : safe 11 sphereTable cfg 0x1360101013601010101 :=
    safe_split validData 10 (by decide) p108 p147
  have p149 : safe 11 sphereTable cfg 0x36360101013601010101 :=
    checked (by decide) validData 2 0x1cabf5 (by decide +kernel)
  have p150 : safe 11 sphereTable cfg 0x360101013601010101 :=
    safe_split validData 9 (by decide) p148 p149
  have p151 : safe 11 sphereTable cfg 0x101013601010101 :=
    safe_split validData 8 (by decide) p107 p150
  have p152 : safe 11 sphereTable cfg 0x101013601013601010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p153 : safe 11 sphereTable cfg 0x3601013601013601010203 :=
    checked (by decide) validData 15 0x16de4de996f45b79b7869bd32de8f2f32f0410669bd32de8b5adbcdbc345e992f44379bd3cd3c08419b4f4ce78e78653cd29e6b4f4c97a316de0de6b630d37a65bd10de6b56b6de6d61b6f4cb78b788586dbd38c7bf9bf9bf8258613cd0cc37969bd32de884f04f0c258e93d329e8b5adbc8bd325e886f34178178e0ac345e992f44379ab5b7b36b0091d6d9d33ce2d6196734b39ad9d32168c7e59e58048336968a4b4ca5a212cd6b6b22b4c95a21acd0565ace79de0de0de08e2a6f4cb7a2d6b6f22f4c97a21bcd69e04e2a274c93a219cd5ae4f8edbcdbd32de20e8c5b79f78239ad1d168e8b537a65bd108e6b5b3913a649d10ce68272d727c7295b79b7a65bc5bd18baf3af36f2e2fbcb7de5b6f4537a65bd1e5ee5e9b2f4c2182104d00618030537a65bd16b66f9bf9adfcd6de3b6f4c9789196dbd325e8c5bf8378e9bd32de886f35bd3dd3d369e982304109600c30060a234c91a218cd5adb59b5a65ac42d18b6b04b1d35a65ad10966b67581596b6d6416990b44259a0acb39e4fa778239a09cb01e394a3 (by decide +kernel)
  have p154 : safe 11 sphereTable cfg 0x3601013601013601021d03 :=
    checked (by decide) validData 20 0x5bf3b69b69b71b68adb450cd6db876da99ed1ed14b69a5b4d6da99ed16d10145adb538c7ce9ce9be9b7161b4d73a2867eb4eb4db81b450da6866fb4b3f6d36d36e36d14338a6d4cb6a3e75ef5ef45efa8f7d77d17b696b8f2e72e0f96b96a65e5ce5ce5c1cc67e7ef3eede8af978e373a67a67a2b6d36d056e7538b2d32d06d04279841342082e74e7514da3a6d4e65f45b4104d596d1db6a65b518b5af79d75d7456ba6bc6ba2b5d14338f7d37d3fd37d37d16219b5bf3be9be9be8332b5f73b69b69b71b68a19c5b71a76dc6da29db69b69128b39ede6dd17eebee8bfb4799dd04be8be8a5b47695f1df04bf9a7745f4d08dee9ee82df4d3ba2fa68665f4d25a3b6d4c9e8968e494525a3b2d4e31ffa7fa7fc0fa287d14336fc8b6e36d14e1b474da996d44368369619454da996d45adf3aebcebc1f5d75d14bd99d9836c7aebaf3ae8b3eda6f6d1cfd7dd9cde9e38dce9ae9ae8ad94d8b4d36d02d04109613cc1096084173a73a8b4d1d12a73dbcebc27a27a3c5bc9449512fde7de0faf3af06de4a2cc938ef8938af82d08d929ee9ae9ae82d0ccb2bb33b307d95359670db2a6d25ae5ce5c1f2d4cb69ab25e1b2d4ce084b0420b254c92a316cc6cc6b651532a659510ca6b56b6dc6da996d16d10d1db6a718bbe3bd15bf22db8db45586d2d36a65b51f5ae9a8b2d4c26821b4b082684f0c2082134709a2a4d4ca6a2d6b6d22d4c96a21b4d6dc05a2a2d4c96a21b4d5adbe9b68048eb6da41a9ccbe8b68048eb2da6b6d4c86a3179c79a2b4e45a6a2935329a884d35adb48b5325a886d341696b39fb6bb6a6db4db419805140282db4db53997d6fd6e52ffebf29733de3ca2967346594d596d1cb68adb532da096d1c028a01416da99ed1ed14b69a41512da39051480a2014520a080505b6a718fbd7fd2fbea3f95fb45eda8afddbde83df51fd6fda0f6d457dbc31f6d1dce9ce82fb476da8cc028a01414da48a6a6d4e65b4514d6da996d463e75f145e8ae8a6c7cfbce83d1d11f2d1de29e282d151984534228a104d00a2845040282915328a8b5bd94d9401419b652254e6794594d24a596535b2a649518b650653532a659510ca6b7b2bb2a6d95304a08050512a649510ca6ad6db4db532da21a8c5b68268e9b532da884d35b3b40b4b5b6d20d4c86a2134d05a59ce5 (by decide +kernel)
  have p155 : safe 11 sphereTable cfg 0x36010136010136021d1d03 :=
    checked (by decide) validData 22 0x5bf1bb1bf0adf853b6e2db716dbcdbd36ee6ee6de2adbf8adfc56de5ce7bf9bfddb85bc32d2096f44bc8e11ff67f71770df71b71a5e4708dff0b37ec6ec6bfe15ff0b3ddc2de6dc2d2396944237dc9afbb0bb8b78b48e5e4708dbf0adf932de5b5b7a7bb93d87fc5ddc5cfe14fbb8bfdc7ec3fe2fee2dff0a73fe89ef4ee356fbd399ef0cb78bc8b49672fe897f34b796d202890105b79f79b7880a2d61239db7a738c5db1db1db1db2635bb63ae3b63b647db9dba637ec6ec88793427595df0aef856ec76cf6e76c76c2bbe17dc8e176c98dbb1bb1bf0a55b5df1bf1656fc2c5bb1bb0add916ec9b7e15bf0b17dc7ec7ec7ee9cffb9fba637dc0d268691c2fb8b7dc29db71b71b71b7037861a411b4f17dc2b6e456fb8db915bbf3bf4dbfa2fbcdbd15a6f2db7a29bc92479cfbf0bf8bf8b78bc8ed2f23846df936dc6dc6acb796dbd32de2923b6f4e3176c76c76e9cfdb9dba6377c2bbe17db3db1dba73f6e76e98ddf1df3df86ef93895df0b175c75c5faf3af4c6eb8575c2bae15f717eb9eb8ebd39faf3af4c6eb8575c2bee2e3f39f3c379e79e79e3c5e78af3c379e9cfe73e71e68af24779e1bc94e613c30fce7ce3c94de48ef385792984906613c309fd71d79d78af3c7984f0c278610410820b57fb9fb8fbcfbcfbd18cdf7a73fde7de98df716fb857dc5afa73a786d38d38769e1cda70ad385e9c69e69e2841042083309e1b5a73a786d39369c6b4e15a722d38569c0926b5a70a769c69c3c7b73b786db8d24d2413cdb716db85e9ce9c1b4f34f15a78f309e184f0c208210416adb71b70378248ed6dc8b571082684105db9d79d7a2b4de5b4f44209a93c30820a4f1527a693d39b4e34e1ca7a2d3d329e8c5ad6dc6de45e4523ce7bb87bc7bc7bc5bcd59291c237dc9b6e36e1da5bcd6de992f1291d97a718b6e26f4cb7a21bc1a474de996f45ad7dc7dce5ce5e1b2e4e2cb918bee3ee3ee1d972313b6e34109608416de45e9b691db7a28bd39b2e32e1c97a2cbd325e8c5b7137a65bd10de6b56beeceee1b79379066df9de4de53397b4bb48eda4da419ac048e02416f26d20123adbc9bc96da4b4123a014c048ed9c341208090673decfec9f76377f3ff3ff073efc694bb8fc825dcd2fe2fe0946fe4de4d6f20cf74bbb3b70addd25ff63ee14f497da4d996904b49bdb85ed22d289cf78f48e5acd2d2096937b48b4a271b693691db483358091c0482d9cc2516ce9cf7b37b067dc3dfc29e91e91d6fe4fe4de45e516adf49733ce19791792cb496d21289091c80a2024721208090584a718fb67f62fbb23eddfddfe415f77447f39f247e9c8f4f74f1c65fd2ed28f691d6ee4ddcde418bb94dfb9fc82fe536f28ade48ed2516ee1b79349342f3cf24169a8bc91da4a2de4d24d095b49b48eda415cc048e02416924929a493524a736ecefc29670cbc825a4b0123b494c048252512926b494ca4a31f6cf6c2fce17db86f24f2419fe97e97693c936337d29ade70bd25d24d6929c4249a124708268091c24820241492994945aded26d20120cdb4914a732d2252592945b4a64a518b690693534a65a510d26b7b4bb4a6da5305208090514a64a510d26ad67 (by decide +kernel)
  have p156 : safe 11 sphereTable cfg 0x360101360101361d1d1d03 :=
    checked (by decide) validData 20 0x2db8dbcdbd39bee2ee3ee4df72716dc6b6e35b7a73b87bc32de2de6b480a240416de9c62fb8eb8fb8b7dc5b5b722db916de4de9a6f4e6db8dbd32de8c5df1d71d71d717175c75c8faf3af4c6eb8575c2acfeb9eb83f5ef5e58ddf3d73d71d7873f5cf5c75e18d6ebcebc599dd78736fcefcefe1b7e4da70a786d39339e3173c7dc7dc89db71b70379ad8ac209a104175e75e5baf36f4629bcb0826a6f0c20829bd39f6e76e0db71b7a732de584134b78610416de996f462d6b7e35e37e35bf1ab6dc3b6e1db79b7a6d7cd7cbbc73b7f35bf9adbc79cf6f0efb6f09f8af8af821195f44237bc7bc7dc39e6bb8bb8d5dc3bee4cfdf85fcdf84fd12de3846db876bde3ee1df70edb8d9b7e16f1dadbd3dbcdfc6f3e72e1d9fa739dc396f3497a24bc325e0901449786404165e9c62db89bd32de8bee36e0413629bd32de8b5af79d79d7c36bc6bc6ce2f79d79d7c36bc7bc65c89dafa738b6e75e35f0dafa7db8fbcdbd1982f0c109610420821056d7dc7dcfde1bee3ef0e6fb857dc2b2e12f0d9727189cee78df8df878b6e36e76e02f0db0a608415adb71adb873b41096084173e73e7de4de69ced3cd3d188212da786084147e47e0a2f1d109680530425a2f0d108208419cf6f36f07cf9cf839bde75e359fa733be27e2be0b59fa63efc6fc997f0dbcb9cb9cb915f2e1d971978108208415cc9789781082b65e98fb71b7265bc32de3b4e084b0420b4f32f45a7a7327e27e092f1c90964051042592f0c9082084165e9c62df8db8084b3b6f26f3537a69bd39b6e16f45b7a65bd18cfe4ee0212ce1bc30c208210537a65bd16b56b (by decide +kernel)
  have p157 : safe 11 sphereTable cfg 0x36010136010136011d1d03 :=
    safe_split validData 3 (by decide) p155 p156
  have p158 : safe 11 sphereTable cfg 0x3601013601013601011d03 :=
    safe_split validData 2 (by decide) p154 p157
  have p159 : safe 11 sphereTable cfg 0x3601013601013601010103 :=
    safe_split validData 1 (by decide) p153 p158
  have p160 : safe 11 sphereTable cfg 0x3601013601013601010214 :=
    checked (by decide) validData 19 0x12de2de4de6de9c62dbc9bd32de8b2f26f4cb7a2d6b6f36f4db79978978316de992f462dbc9bd32de886f35ad3cd3c8bc88c39cf67ba7ba786de9e6b4f34f066d3d369e992f1230d97a718b6f26f4cb7a2dbc1bc14de996f45ad5adb79b7a6ffc5fc12de596f35b7a79dd9bd9ac35e7f1737969bc9dc9ec34d659e69bc9ac3990f15b7a718b6f34b34b04e9bd32de8f373374d9ba6cfc565e65665e096184eb65e6561ac278a93d329e8b5adbc8bd325e886f35b7917a64bd10de6ad6d9cd9cd9c82c39cf73b7587d9cd6ce6ce0cdb3a6d9d33ee2ee6a6b2c858ec2d3216890f14858e42c12161b0b4e31696496994b45a58258292d32968b5a5ac4ad10d66b6b22b4c95a21acd5ace79de6de4de996f4597937a65bd16b5b7917a64bd10de6b4f2274c93a219cd5ae4f8edbcdbd32de4de20e0b6f4e316de4de996f45978238291d328e8b5a59c49d10ce6b672274c93a219cd5ae4f8e52b6f36f4db78b782dbd33de2de2048b5b7a718b6f36f0537a65bd175e75e75e6de6de0ae2dbd18bef36f457e7dcbcdbd18b2f4d97a610846b2f15a186cbc9bd34de9cdb78b7825bd16de996f462d6b6f36f05b79b791f91f8e8bc75a2f1e73dbe5de3f6f35f79b79b37de996f35b7a6b7c7fc7bc76b3f4cbf9a4fd127e29020c9f824bc765e9c62dbc9bd32de8b6f3632c37829bd32de8b5ad7dd7ddac76be9b5f4db58e76c66b632da78a58c369e4469a234e6c8c48c12468b234c91a316c64c6996344319ad5adb59b5a65ad9ad9ac74d69a6b4db5a718b6b26b4cb5a2ceccec16565b2b2d25a652d16b4b5895a21acd6d6456992b44359ab5b6b36b4db588582dad32168c5a5925a652d10966b67581596b39e77837997937a65bd16b4b7897a21bcd69e44e992744339ab5c9f1e779b7937a65bd108e6b67381396b33e394a3 (by decide +kernel)
  have p161 : safe 11 sphereTable cfg 0x3601013601013601031d14 :=
    checked (by decide) validData 31 0x7b5bb6bb6bb5bb682dac3eda3afb69b10b6b4db5a6dacdecfacfacfac14d66b56decdecd94b5b6b0c2dad14089b6d1d020b39eea6ea6ea2eb2cf3dd6dd668f7537537506d3da39ed143bac3dd61f6a6ea6ea0f7587da8dac39eea76a4cb68e5b450c775bb59a3ed61b7b53b507da8ded61f6b0dafacfacfb4fb4d09ed1cf68afac30b6b36d05afac36d66cdb59b68336d69efb6fa6ea6ea6ea0dabdf4dd65d65ca3ca286679415b775b75b759ad1eeb1ef0c6bdda3afb2fb2eb2e505759728f28a16adf5a6becbac79415d65d669e505768ed5ce1acf68e41052082c5758f78635aed1cfe8fd8fe827f473fa29fb44fd867ec33ca3ca6ad67b470cdfd9fd9f58f282b7d67f63fa09e52c2d7d69beb4d6fac37da3ccbd8bd8b58b28259c35acb68e5ec5ec5adbe85f4d2fa697f0cbf865b472da3904162b2da396f0d65b4720829041625f45b45b51596d1c25ac5b416b6b36b16b0cb68f12f62f62d65fa5fa997d34be9a5fc32fe196d1cb68e41058acb68e5bc3596d1c820a4105896b34be8b68b6a2b2da396d34336d66f66f62fa0b652d6db478b6b366d208890415b59b682dad39c63eedeb4eaceb4175a0bc537f69653feb2fbdbb69b59b682d14d29fb597177675a75675a0bed2ca77d65b7b36d36d34534a76d65c66eeceb4dac9b4178a694efacb9b7b36d76a34537b586d15329fb587dacb6d69c5dd9d69d69d59228337da594efacb6d66da0c5b5a29ac9acd4da0ce7deddb5db4dac5b41894534a7ed65b6b36d066dad36d6996b16b34b682dad38c5ddbddbde82eec377a985dda6fedff5f94b7fa985fda6f14f14178a9b5f29f282b5bbd3bd05d68efb4fb4159dddba29a2a616f668a0c7bd1bd86bed46d61afbeba29a2a6d69a396d2ced1c368a2b454da29a282d14d6c4221ad14573673a48a29da2a2914d48e1a45152282915348a9cda28a2a2514168a9945462d6f657652db2a6d9536ca7ca6ca4089c5b29b39ee52e52e53572833dcadca5afb2b72bb2a7d94b8b573b738a35dadda29f728af94f94b6ca6cdf2a6594d6ca9ee52e52e534f2833dca24a5af729729728279419ee52da49db9c51ae52e535729679415ca24a09252d6b94b9415ca9ae5057386bb475ca2ae52cf282d5ce24e58e64b5bb4bb44b41994ec94c94f94f94d24a59050592a7124e192d1e332ca2ca5ca5ca9965049282594d2ca69670cb68e594524a5905062594d24e192d1db2a71690444820ac9538c5b2932a659517ca6ca0886c5b2a699532ca8b5af94f6cf94164a64a0c5ae9ae82cb473b254e2d94d6ca5b670db28ad94d6ca596515b2912a689539b25125449282c95324a8c5b2932a659510ca6b56b6da6da996d66d66d1d36a69b536da9c62db49b532da8b3d33d059696cb4b49a994d45ad2da25a886d35b6916a64b510da6ad6db4db536da21a0b6d4c86a3169a49a994d44269ad9da05a5ace7 (by decide +kernel)
  have p162 : safe 11 sphereTable cfg 0x3601013601013601141d14 :=
    checked (by decide) validData 26 0xb6f36f36f36d0673ddc5de1f6f35b79b68332de1b6f4db7a7bb85bc5b5bb85b4d2de1c4a5bcdcfe2fe3a6f2ef1ef04b79a41d1299f16f1c39b875a6f16f07378e72de2da2862dcded3ed3e3e9f1f378e9bc728d3797793f93f9378b78b682bbc41412de69074629bd34de1a6f0d378e9bc72ad6d29ef16f16f45a7b45b45b5169429bc9bc9b4509e79bc37de7da0b6f36d05a7bc9bc9fc9bcb4de395a5bc5b450c537869bc39b6f4e3173ef3a0b9f4df79f68276de6de6da2862dbc373e4de3b6f4537a736de2de2da285b7a65bd18f9e73e7be3bd1fbf23ef8f14568a884535a5efcefc3b6f2d9799799f8378209ab285cf9e38ad1d108e6979f39f023861145287d2c209a1b4b082685ab8f9f79f1f978ee7d31b9f33f32f32f32d04ab8cdcf87cb9cbc3e5c3b2f32f32d143365e65a0cd9786cbc33b9f39f39d062cbccb413a6f0d379368339f6e77e16d145357db472f6f0db79a39a2825996f0db7a6dbd32de2da0b6f4e316b7bf3bf1bf86df532b7f4db79b68276fe1b6f1db79b39b28256be7be6be6be9c56e8256fe6fe5fa0b7d1cad6be1b6f36d22f22d05653b7f37d36d1cad47e1a2f1e73dbcdbc5be1eed1caf7cf7cf7412ccef86f7d3efeefcefe197f0cbdbc76fe6fa0ccbf86dfd36b7f17f165142d6de25e25a284edbd3dbc5be5be3cd778f78273be19df1dd14f68e15fedfcdcc5ce1ad7f97f9abfc799ff0cabbc73fe3fa3fa294f68e16b3f3dd3ff3fd05a565e392f12f2ef10505779acbd320e8b2f4d97a641d1292d04a49cb8ccbf8bf8bf8312fa0b7f4cb78e4fc4fc725e393d062d27e192f1d97a718b6f36736504a9bd32de8bff37f37f06f1c3e82d886f1d37a65bd16b7cf3af3af3af1ad7cd7413f662cbd99d7859cd9c08415b7a70ed9455b63e7de7de7c7e9e395cfa6373e6be69e6ca2b63373e1f5e76e1fb79bdbc7e9ce9c1f66156d3cd3419b4f0da786773e73e73a0c5a79a682744e1a2722705128b39ede75e75f0dbb79d78d3f262f9f393393865dbce7ce4ce4e195a7e4c59272e3b7dc9c51bdf32732504ad7cc9cc9412b59396c9c39f7e17f0fb28ad9d3e4c24e1b274c928ab6f2e72e12f0d7dbcd65e9b277253254c249d159c9386c9d364e992712704928ac9d38c5b3933a659d16ce0ca0a674cb3a2d6ad6dbcdbd36de2de2da285b7a79f99b8bcde5e6f0d379369378868a70cd379368b321e1b6f4e317defda0bef4db7a29bd32de8f3e33f33d066cfc367e9b2f72e32f0d96a615b2f32d15613c349e994f45ad6de45e992f44379adbc8bd325e886f356b6de6da2b6f20f20f15068339f7f76f36f10d1487a275b6f4db7a643c43c521a0b0f4e3169e49e994f45a78268293d329e8b5a5bc4bd10de6b6f22f4c97a21bcd5ace7 (by decide +kernel)
  have p163 : safe 11 sphereTable cfg 0x3601013601013601021d14 :=
    safe_split validData 2 (by decide) p161 p162
  have p164 : safe 11 sphereTable cfg 0x36010136010136011d1d14 :=
    checked (by decide) validData 23 0x5b79b7a65bd9bc7bc5bc5bd168537a69bd36de9c62dbc9bd32de8f2f72e32f0d9786165e9b2f4d97937a736de2de8b6f4cb7a316b5b79b79b79b78339eef76f35ef9778f37de996f35b7a64fc4fc125e392f1d97a718b6f26f4cb7a2dbcdbcb4de996f45ade9ee9c69e1b4f0c2d3d369e9b4f23f22f22f2cf39adf72e6ce74e37670bcbd15ecf0f67867e9ce7ee5ee5e59e3b3dd3cd1f4f0dacfccbcd3cf3cd3cd64208597a2b3cde7a7cf9cf83e9c3f4f0fa786d3d369e9b5a7a64fc4bc4bcb3b2f4e316de6de6a6f4cb7a21fc1bc1bcb3b6f4d37a65bd16b56b6de6de6de6de0ce7bbddb85bc36f6f35bb9bf8adbcb9b6f4db7a7bfc5fc5fc5fc189ff17f10f45a43c72fe0c5abbc5bc9bc43c72de0c5ab3de2de4de2de0c5ab5fe4ee2ee21e8853b869fc56a6f26f1ef16f10f45a70acf79379ab9bff1ef2dbf8b796d4de21e390f10f04319b6f4e3177e6ee6fe2c5bfa2fbcdbd16de8adb796dbc93c93c16a6f4e6dbc5bc53cd0b6f4cb7a31f7ee9ee9e69e3b5df8a7a213cd09e0f4f1db177e69e67e09e0b4f1db19bbf34f33f34f1db19faf72e74f04f34fcbc5e5e1c5979979e79a78279b109e6ebccbd19adf79f7a2dbc5bd18b2f04f04278278276ad27a653d16b5b79b7a6dbc4bc4bc18b6f4c97a316de4de996f44379ad6de6de3a2f4c97a21bcd5afb3bb31b386d9c30b674db3a6d9cf9cf9c9dc9fc54ce5b5339ad7ce7ce7ce0a6735a16ce8a0f4d040f39ee66e66e66e62cb3dcc5cedccdcc69ff2ef2cbf99d98de1289c331ee70f7387d99b99bfdb99b983dce197904fb98b2f667667670c738ee7767347d9c36f667660fb31bd98bece1f670daf9cbdcfdcbbcb5aff2ef2caf9cc2515d209df3a6f9c30b6736736736716f15848e5885af9c36ce6cdf39b39b36ce99f76f66ef2d7bfdbbcb2ee70f7387bddbd9bbcb5eff6ef2cbb9c7dc7fc5dce5b47b9c36ae72e734ff8f79655ce1be74d7386b9c33ee5ee5de5ad7f9779657ce9ae70d7386d3ee3fe29ef1ef1ef05a7bc33de29ef2d67dc7dc7dc33d209ef14f496b21e29cfb8fb8f4967a413ee19e92c848eb21e29c27dcbbc7bc13de0ac878a43c521039081e335ee7ee7de7de7de6b56fbcb5bff3ef2caf9d37ce1be74e65dc5fc52ce2ce096f15659c32ce197716f16f04878e43c7590f1625dc5fc52ce596744b38659cd2ce196710946259c3096716705a5dcdfc56ce2ce2ce0856d9d32ce197717704b78b7825bc1590f14878a42072103c66d9cd9cc3c42418b673633690f44840ed9cc2416ce9ce31f6ef7e74e7720ba74db3a2f3cd77209cbfddff8ffc36ce79e6bc904e57ce1aff33b322f9c37ce1addb9e79b39a482f24d395f39736ee69e69e6920b4904e5ece1f672db3a7176e79e79e74e4ce5cd248272be72db39b38316ce8a6726705279b39f7774f34f34f1490625241397b396d9cd3cd9b674db3a659c59c129e6b674e31f6c76e1bb74ddb86edd3fec7ee1bf74dfb86f3cd7ee79e6cdf796b79e2b4f7493494c3d3cde9e8b4f4e213cd6923a4f2490527a7329e2920b4f4ca7a316b5b79b796dbcdbc8bcb6d20ce7bbdbbcbede6bef32f2e6fbd32de6b6f4f771779779b37de996f3487a24bc5210392f0c9796cbd38c5b7937a65bd16de7de2de09e6c4348214de996f45adedc6de6d20cfb786dbc36de9a2f2290517a7325e2520b2f4c97a316de4de996f44379ad5ace7 (by decide +kernel)
  have p165 : safe 11 sphereTable cfg 0x3601013601013601011d14 :=
    safe_split validData 2 (by decide) p163 p164
  have p166 : safe 11 sphereTable cfg 0x3601013601013601010114 :=
    safe_split validData 1 (by decide) p160 p165
  have p167 : safe 11 sphereTable cfg 0x3601013601013601010102 :=
    safe_split validData 0 (by decide) p159 p166
  have p168 : safe 11 sphereTable cfg 0x360101360101360102031d :=
    checked (by decide) validData 16 0xb6f36e4db79b78adb933dc2dc2048b5b72718b6f36f1537265b9173e73e6de68e2c62cbccbc73842359782108373c73c8a6e1d372736de68e296e45b78edb932dc8c5ad6de6ce2b6e36e22616737be7be2bef1dbf9b38ad6fe6b6f1db7264f84b8724c292e1d972718b6f26e4cb722dbcdbcb6ce2a6e4cb722d6b5f35f15af9b78e76ce68222da782088373c73c8b4e1d13273e4e64e04418593a6c99324c8c5b39332659910cc6b56b6de6dc996e26f10e1db72718b6f26e4cb722cbcd3c749c994e45ad2de25c8cef35b7917264b919de6ad6dbcdb883939b6f1ee1ee35b79adbcd8b6e4c8723169e49c994e44271ad2de25c8cef341716b39db79b71b72735de5de6de6b5f7a6fbd36de6b6e4e778b70b71a40916a6f0483069bc36dc9c62ebcebcdbcb8bef2df796dbd14dc48c6a6e4e6dbcd1cd6dc996e462f1cf1c368e884635a39a11c565e08460d9786919328c8b5ad9cd9889939b673272db32649918b672664cb322198d6b672264c932339cd5acb78b70872316de4dc996e44271ad9de05c5acb78872333cd95e59ce5 (by decide +kernel)
  have p169 : safe 11 sphereTable cfg 0x36010136010136021d031d :=
    checked (by decide) validData 31 0xb7d37b37b37537d15be8adec19b7b45a76da5b6d2dbd1bd26da8b6d45bea5ed3fa1d3513d0edaf64f60a7b0429a8b6b6a45b526db856d41b6a45012680839cf7e97d97697d8ebec72f48bfb4c617fa9f7d37b37d17b1cbd2230b7d4dbbb4bacbb4bac77d698c2fb53eda5d66d62d488c2db536af769759b68b58e5a91185f6a6beea6f66ea2f48b7d14b51630b7d15bea6db4b6b6a4f76a7aa7e8b3f45dd659f7697fb5fec7e91fd659ff6967a87e873d45c5f69f50f39eeb6eb1d7582facfac3987768bd376967eda2f43b7babbd8336ea6fa2cfbd8bd0b59712f60b7b4c25f852f4196a2cb50b50e5a918b4812240837f46f42048b5b516da939c62ed4ed4ed530bbd3ad2caed4ed4ed418bbb05dd86777a2bbd15ba9da9da8aef456ea6da2adda9ba96d2c169619daef4df4b2b7d162dd4dd456ea8b7d15be8b17da7da7d67d689df582fac37da29db69b58f17da2b6d456db4dac75bba3aa3aa45dd0eb7747748cdbd1dd1bd16de936c5df1df065776776185dd06fa8fa936d48ad3516da914d44d46a4a1e73efa6f6ef62f4897b04bd0630b7d4db69b58eb6da5b6a4cb50b51a52876d49c63ef4ed4ed4ed4ed418cfda9da9d69d51d50675bba1e7177a77a77a8c4aef4efc52cddd83eb5eb4eb4ea8775a75475419e337da5fad3ad3cd1dd69d696f3477560c5d70b375608420c2106d75a75e2966eac1f96f96f961bcb07e587f34df9a2bcd15e51e52339bcb04ebfdafda7da7d43cdf69f6bf58efa933c5f696fb4b9bed15f582be9ae9a69a69a3b4d16736960f4d74d34d7b534b45a5a2d3c569e2b4b05a58210836cda582d3c59b4b04210610836f4b34b34b366d2c13b4d34b1e2db4db4db456d60b7a6ba69a69d59d596d2d16968b4f15a78ad2c169608420db36960b4f166d2c108418420dad351e966966966cda582d2d13adb6bb6bb69b682da939b6b05adb515c4211a10837747547548bba1d6ee8ee919bba3aa3aa1ddd0eb7749c5271df0657547548baa4dd70aeac17541bca1dd51250e92939baa3aa1dd516ea8775c2bab05d506ea937943c5d71272655a4b3bb24b3ab0d630a6a26a3ea3ea4536a612874da5b5370a9ac16ada51a51d51d516d28769a3b4d45a6a2d38569608420d252612876b4d45270a92c16b6a2e2108d0841a4a4e6d34d3516963b4a4ca52316b5b69b51b51151739eed2eb2eb2ed12b1d6fad3185f6a6db4dac76b6d35b5273b53ac4ac1096a3481224b85204192a1c9516ca938c5b6935265a916da6d63a6a4cb522d6bed7ed3ed3ed166cb518bed3ed32d462db453b6d341116dac10441bea36a0222dada914549cd96996a2cac7654992a462db49a932d4886a35ab5b7b37b2db59b58eb6d63b6b0dbd1b51b58eb6f46f45b6a2d050e82c7414180a0e739f6ef66f7b367d9fd82decd9efd2fb1fbd9b3ecfec16f66cdbf8a56f60ceb4eb1df582dacd5b0b1db586da8c2916d49ce7da7d825e85e8b6cff4ff04bf1a54f60ceb1eb04b51ab214890244850e42c7214180a0d852718f4b7bb3ba4ffd9fd26b79e7941b4e44afacb7963b4b466d2c1696194b1da582d2c36944949a4a35252736962948b4a4ca52317967961b4b44251ad2cd0963b4b042506d2c3494994a45ad6d66d44549cdb599596da932548c5b5935265a910d46b5b5915264a919d66ad67 (by decide +kernel)
  have p170 : safe 11 sphereTable cfg 0x360101360103361d1d031d :=
    checked (by decide) validData 24 0x17ba6ba6ba6ba69faebae9af8216ba9b62f74f74f74fb4d3f5d75d75f05af8216ba65a3cd9699699582165a99e3d74d74f74cb513cdaf83d74d74f74cb513cdb18236be28220c1106b8b6d75f3dd35d36d1db19716be2cdaf82f8dd8cd74db479c5b78ad8c104458c110608835b5f69f69f6a6faccaccac16560c42fb457da2b2d32d32d159582b8c4e773a6fa6fa3c5b69b69b196b3b411160883bbabbabdabda0ded14f7b473bdd3dd3dd3ed3e22222d6d9bed3ed04ef385387eebeebf69ee9f69af88b59ff68ef3853bdd3dd3dd45f68e70c7ee9ef0bf74fb4f88f8917c45adbfb5cb513bce14fd75cb4c88c88b5b2d1ced3856441c5ae9ee9f69afb4765a8bdd3ed3233230e277da3b23456769e2bdd3dd3ed32d3232e277da39d912230c6cebce9ce83173c2f7d37e163db5db456da0b6226235b116b3b5ef9ef9f19f1a237d639de79f186c8d18b633632dad3c57c66c68a232d1196d8c16c668c2088b0441ddd3de3de0e2f785bba7bc7bc1c6f6915167bda9da6b5170a8b853d9d27e16b6ab68276c48b66e9ef1ef06fa8765489da70ad88d6c46c6efaeeaf19a37ba7be0c6ef8af7c1bc67c60a6305f1a298cd6b5f35e0db19b147e2ddf5dd22305150e37be7bc1c6f69f782fb516bdd3ed3596a31bda7da8a6d35b6a2d45e2a2f1517828ac7385112680934445a232d110608839cf6eb6e96f8217bafba7ba5be084f37ba7ba3cfaeb9eb9e831ec6ec60f634daf9718616be2adf15b19718630b5d35d36d1cf3ebae460b233230e6c8c10441b23041106b6f7d76336305b18616fa9b796b96b9782cbc10b2d4f969969968b36460af96b96997821e5a6460ad96a71edaeda6de5de085b6a616da9f2d3233230e6c8c10441b23041106b6b2d32d44edb4db4d8cc8d15b6d1d6d3b232c1106d74cb4c88b3b4e159106c8836c46b232d9182c8c36448b224d91273dbadba0f3d4f6fb9189182327e2461856f8a4fc56469874ebbea7b8db8c12c66b634cb18212fc2b59ea7cb5cb5cbc1e5a892b1c9582125c2b2d4d96a67244890244911648cb24418220d912718b7d36d1632ced88988d4c49a624e6db458916c499624633f53b418cb3b63043106d8c34c4996245ad (by decide +kernel)
  have p171 : safe 11 sphereTable cfg 0x360101360114361d1d031d :=
    checked (by decide) validData 20 0x16fa6ba6fa6b7d356db476da3ddd3dd07ee9ee831bda3bdd75d35d063df4df416f6d1e37f55f4df416f7d37d062df51eda3b5ee9be9adf516da6de09db69b726d88d88b58c337577cfb8f78f78fb8d3ac6f7837be085ef0b7f57f4ff517fc9bfe0dff8217fc2b6feaff9ff2fe8ff82d1bfe0dff8219dabda7de7dc184f78213bfe16be93e9368e9fc10b7e453f269f856b5ef1f70ef7936bc8b7e3633b57b47b4d7de085f50e7b57b45bc10bea1d371ad6dc6dc9c5b70a74049a020e73dbadba5bedde5de0ae32d6e9be9ab7455da390245719635be08c217ba7ba7da39e6f74fb479aed2ed35768efb537da99fbe9bebbe97f97f8810640831862db4bb4bb4bbc12c41ae276fa985bea6db476b7d36d1daf74f7937da3b6d36d45adb4d6dc6445ce7b75b75b7c77c50adf043bb4bb5bb5cb4cbc15da5de092e2e335adf2ef1c2bbc509e76b76b7782bbc109f7eb7eb7fb7f8e15fe0aff1433b5bb5bbc15de084ebb4bb4bb4799dbfb5cf53b4725c2c7f6a73b47e7ae7a8f3d4d968eb7da65a5cdf69978810640838bef15f68efbc165a6460b2d459182b65a9867db5df5dfc1eda3b6d1cbf8b78e10b6d4cbf0bf065b872dc19020cb70b16da997e12e1cb7064083204196e14b71b16902448106cf4cf5365a3b2d1d972738c5b6af6af69f68217da0b6d36d2e2db514dc4c45ce6db4db536da2c45b6d4e317da6da0846c736b36969b414da0a6e4e6db4db532dc8c5ad (by decide +kernel)
  have p172 : safe 11 sphereTable cfg 0x360101360102361d1d031d :=
    safe_split validData 5 (by decide) p170 p171
  have p173 : safe 11 sphereTable cfg 0x36010136011d361d1d031d :=
    checked (by decide) validData 27 0x16daedaada6da8b6d466db416da0ced5ed57d57d26a26a4d35069a8bada59cf5b4b6a6e26e0cadbda7da4de6dc4dc98dadb514de4dc1a6e0e6d6da8d6f36e0d010732de296f15f71f71371a9b8d68cf79f79379ad085b71b72314049a020e737da5da7da9bed4e2db4d6da6b6d36e4e73b5bb5bbc15de0bed3ed3661edaddadde0f6d34b78212dc2b6d4db6a7bb5bbdbbc1204196f04810612dc2b6d4cb71a5b918b4812240837da6da2048b5b72738c5f69d69f696fb4b6b6d45b6a2ef56f56b56b4eb418bad05d51d516ea917541cdd70b6b56b4eb418dad15d682eb9319cf7b57b4fb410aef69f682b75a75a5bad05f696fb4b0b7d76d77d7ad7ad07b697eb45eda89dadb4db4eb4eb416da5b661eda59db696db418f6d36d0636f56f49a89a8d3a6e2d3f13d0e9a8719ef6975f4df89f89f836a6a26a34e76dc5c53eade93f836ac9ac13b7d36b1e29ac14d659d36969bc10b6e4537269b854dc1a024d370a80839cdb69b727db4df5df45fc1ed639db6965b832de085b6a640912dc29020db6a718bbd3ad3ad3ad2e2eb4eb4eb4b8bed2dd69d6a2ebc108418420daeb4575a2aceef4ef4ef4ef4ef4eec10bbd4cf1f5a75a75a5bad167eacead3756085a69a6a6d2cd2c1696085a68ad34589cedb5ebcefdeb4eb4db4b6da8bad3ad2da1a2d75e2baf15d783375e0baf14f375e0f6d37d76d3ad36d2db6a2db856860ccedbc59b4304211a308418420dab6faefaefa6fe085bea6d34d34d3456960b4e78c5ce9f69f6a276da6daeda6da6de2cda18210836b5b696db518ac211a1083b7ab7ab5ab5ab5a0acf6b4eb56f4ea879ded2dd713727eb4eb4148498dd712126108368420c2106db5a2c56eb853bbd3ad3bd5ab3aa0cf375a4da4da6a6f2430d218690cd6cd6ebc575a77a7543cdd69d69de9dd0eea879cd6ebc58bad3bd26a1e6fb4fb515bad3ed2d2126d0846842346eb85385d69de9de9d59d50673cdd7821f7a77af5a75a0baa3aa0e67f7af5a7549f6d44ffb4b75c7dc5a6e4fd69d683fb4fb415bae152126375c75c5a424c2106d75c28420c2106d5bae14eef4eb4ef4ea879bad3bd3aa1dd6a335baf15d69de9d50f36da584234211a375c29c2eb4eb4ebc15862e74fb49b49b4d99df70afb417da73a7da4da99df70afb416c536976749b49b4d3e6d26d073693682d8a6d2d370a9b414da5cd6ef5ef4ef4177a0bad3ad2da6a2ea93e9a8b4b04eeb853b6d36d36e4e6b77cf7a75c69c8f4d45a70a7f5af5e0b6e47b6a2db855bae7ad7af056d091e868b5d79d79613fbd7bd7ad7ad3ad05690933b4245a12276860842346eb8575c2baf04210610836b7d77d37d05a68e76dc2b6f05a10716daefaeda3b6e15adb416da5b6d057108468420e5eade92712506777c7543c5270a93933a6e2d3f13f13d0e9f8b49439c72f4ef8ef8369439db716db918a7d27f27e0d3e9a92c73a6d2d378214dc9a024d3716908d4866a6e15210610839cdbe9be9be9be9be9b696d59da68e7eda6de6861b430c2db538b6d2da19a10836da6dc9b6e4e65f9d35dfc5fc1296385a6a672dc597e17e17a1dbe96528738db6a65b916da8b6d2ca11a50cd2dc29420c2106db938c5ad (by decide +kernel)
  have p174 : safe 11 sphereTable cfg 0x360101360101361d1d031d :=
    safe_split validData 5 (by decide) p172 p173
  have p175 : safe 11 sphereTable cfg 0x36010136010136011d031d :=
    safe_split validData 3 (by decide) p169 p174
  have p176 : safe 11 sphereTable cfg 0x360101360101360101031d :=
    safe_split validData 2 (by decide) p168 p175
  have p177 : safe 11 sphereTable cfg 0x360101360101360102141d :=
    checked (by decide) validData 15 0x25bc9bcdbd34de6dc9c62dbcdbc9bc9b839a6e4e6dbcdbd32dc8c597a4fa4f9378274de0a6e24616736de6dc9b6f36f0db7a718b5adbd27c5bc76de0c9f49f17f0425bc79cdb799399386b6dc9c9f49f27f0429bc765c9c62dbc9b932dc8b6f26e4cb722d6b4f49f49f34f04e89c193e93e0a2e1d1396898344c2ce6c9cc99364e24c1b274e312ce2cc8ce735ab596f26f36f4d379b72718b6f26e4cb722cbc939329c8b5b3bc5bc4b919de6ad6dbcdbd27c5bc19cdb79b72727c9bc161e9c6253c539199e6b677a5796b39db79b79b7875bd5bc12de2de085b72281132de3a0416736de6de1b6e4e77a779b79b786d6a6f26f04241114de3b0715b79b7a6db836dc9ce316de6de1def5ef0df783dbcdbc18b6f4537829f89b881053a6e0d371739b6f36e4db79a39a5b836de0b6f4e3178e68e68e6c52392386919348e0a464e6d1cd1d328c8c5ad6ce6ce9ce2ce696706736ce6cc9ce7267353382c9d38c4b38b322d9c99d32ce8b5ad9cd9cd9c344c9cd93993a649918ce7356b9de2de2dc8b2f24f4ca7a2d6cef16f12f44379ab5c9f1ce5 (by decide +kernel)
  have p178 : safe 11 sphereTable cfg 0x36010136010136031d141d :=
    checked (by decide) validData 18 0x16f66d66ce6d61b6b0ceb6ce0de757b57b06b5ab3ab382e6c33adbdeddadfadd9cdac369d71ece6f66d66d63ac716f66d67d66ce2d61b4eb6ce885b39b58619f6aeeaee0d7b57b047deddec18b6bdabd9bd82b6f68b7b0435fddfd12fe09675ab5ab583dad1696b16b20b1d05a670ad042682079ce7da75bb39b3a6c2d19d619d6becbaddacdac161689d6f9d30b7b36b36736b0ceb6bfb3eb4e73e705858675f6735b39b58616ce0b6636645b50739cfb6fb4fb07bd9bdecdec16f69cda9dc9dc14f64f658d3b93b93b82b2873f9ff9bf9b34fe09675b35b3582dacdac39a6b2da9ac9acc2c7385642116163b0b30b4d8506c2939c62f2cf2c36968b4b46dbadd877dd7ec37f60aee58fd2dd2c36960c6e792782d3d1b9669689cb7ac9ac16d68dcb34b44eb6968a4b06dbabbaa5aa582d8a7a24a3477dd7dc1aeeaee0c53d06b49cb9ea9ea9e0c4e54d4bd6ad6ad60c4eb6946ec4f41b7a2e7d3c5ed65c52593b93d869ecb6968cd278a9acb0a084d040f39b4b34a4fa59a58842336960b4b4e317966966966c7259258292834960a4a4e6d2cd2d32948c5ad6d66d69d62d6696b06736d66d49ceb26b353582cad38c4b58b522dac9ad32d68b5adacdacdac34549cd95995a64a918ceb356b (by decide +kernel)
  have p179 : safe 11 sphereTable cfg 0x36010136010136141d141d :=
    checked (by decide) validData 25 0x5b7bbbbbb9bf8bdacb1f6f2db79b58616de2b6f067babbabbab5975dd5dc10b764c6dd95ddddcdd880839c4bb82dd839c5a5fd3fd3fc12fe08e779659deade2de6d41c5ab9de2d7737705bba2ddc12ee2ee0b760e65bc5bc1596f14b78a19ce7ba7b833bcb7de7d6185b79b79b58676b6f15b79b79b58e36dc9ce7bb3bb7ba7b83ddcddee9ee097634812311f7737705bba69bc9bd9bcc3cc3d199c73bc9bc12dc69024479dd9dc9dc121418d85a64211616990a44f19b67fa7f829fc19de59677b379379379358e39b573bc54ee4ee2a7705379359358275a6f26f0569bc54de287f7bb7bb79b782c2c78b5b782db8da839ce3176e77e2b7745b79b586b6fe2b6f2edbadbadf8aeec11def5eb3eb046b77e2def2fbbbbb9bb82dfc51b7707b79b782b6fe2b6f2e2dbdd2cd2c13c5379279258670db75775770636dd5dd10a764edb93b13b0634eecee4ec18c29d93cee9b6dfa5f825bdebd6bd608eb79371350e38def153726beeeeee0b7a0db7169d89d834f41a6e2e714ee4ee4f41cdbba29bcb4ec4f41a7635371730a7e15371739b6f34f34b0cedb936eeeee6ee2ec8cdbb8236fe2b6f36f16a0c6b6fe2b6f2db72718bb73b734b3b734b45a78ad1b4f479bb9b82cbcedcebc569e884234733cd3c13b37066cdccfc566e085a79a58676c59fa5fa5f832fc167e0b3f046565e75ee5ee5e65e69e6963baf3cb1da7a2108d6b2f2d978acbc565e0b2f04739c46f3cd3cd3cd8bcb34b34b36233b2f32b32b04e15b3f15f79f586dbcdac38bcf32f72f32f4d978238b4f34b0ced65e2b2f1576dd6bd6bc15baf3cf1c36bc5b9eb961bcb04febdeddedced839faf7af2fd782bf5e28dd783f3df2cf2c11bcb04f1cdebd6fd6fd60c469bc149e49eb5e49e0baf45379693cd4de5a6f2d279a349638d27a6d5f4f74b74f24b1fa582d1f6f2da78393d93c149e0a4b1db149e2a4f05271270e92839cda79a726d3c528369e9c62d6b6f36f36e36b1c73bd3bc5bc1696f16b1c25bc59ce779f782dbcd6dc9cef4ef26f05a9bc9ac70a6f15972718b6f26e4cb722dbc9b932dc8b5adbcdac7ade7de6deade5b6b58e3edeed6ed60f6b0471ade2b6f36b22f22b0e630b6f76b36b047145e2a2f05171170e8a839cd9799726cbc4a8365e9c625bc5b919de6b56b (by decide +kernel)
  have p180 : safe 11 sphereTable cfg 0x36010136010136021d141d :=
    safe_split validData 3 (by decide) p178 p179
  have p181 : safe 11 sphereTable cfg 0x360101360101361d1d141d :=
    checked (by decide) validData 24 0x16de6de9de9deadeede6dc9c5a5bc1196f06736de6dc9cef4ef66f36f26f16e0e3368d37829bc16de6de9b6e4e718b6f5ef3ef07b79b78316de8a6f053f13f2d79371370636dc8a6f05372674dc59d371739b6f36f4db79b79adbd38c797b979cf9cf9d79f79979e19e19e1a3165e88dab38d9799f99799f9d79a79a18211ad8b2f2cecbc51b2f04e365e5c5978acbc59b2f066cbc1b3eb5e75e0def39f59f5af3af04f79690cd1a4f1ecf8a773e0a6f4dabb3e29dcfbd79d782ebc1fdee5ee5ef3ee5ee5e0b2f0521a6718dacbc15b2f14f1e5ef5ef5e75e0afb797dbd173ef5ef5e75e0af97967ede8e4335219ade5e2f2f146cbc18b9f32f4429f96bd6fc93871faf3ae0fa7a3149e0a4e4d270a74dc5a6e3537a69b8b4de6ce6dbcdbd16dc9f6f36f16f466dbc16de9c62d6b6f4ef4ef067783dbcdbc16b6f066fa6f833bc79feafe2fe2de3c5b3bc76d9f19f05bfa25bc5bc1396f22e0d1711706b986739de9de0cef35f79b79a16de6b6f33f32f1d6dbc76dc9ce77a77833bcd5be67e4de67e5c673bc70cff37f36778e9bc5bc10a6f32f2c970970638b5972718b6f36f26f26e0e69b939b6f36f4cb72316de6de5a6e4cb722d6f4f74f39f39f3cf36f34f3630d6d38da79af9a79af9b78ed8cb1b4f04e369e6c5a78ad3c59b4f066d3c1b3eb9e79e0def36f36cfacfae7ae7825bcd44658eb78f67c53b9f39f2234c615b6cf8a773ef9e79e0bcf07b7ba7ba7bb18635b4f05ad3c53c7a79afa6fbaf9bdbc7f9ee9e8f630d6793e69e0f4f1dbd3c5e9e28da783173e69e886cfa4f8377d7bc79de6e2f22e0d733c5adec5e45c1ada79be9dec5e5e2f2cef78fb8fb8345c9a2e2ce3e9e69c1c64f9bf07dbcdb833b4e45b1b3e33e0b9f451fa68bc8bd345e59c28b934405ce7cfdcbdcbdcbc16461acecfccbccbcc8c36461acf35be65e69e6461b23456779e985bf9bf8adbcdbc73b3f34f1d919918635b66fb97b9799186b3f4f35a7997a2169e0bce3ce0da71ad38d9cf6f96f83a7d27c1d3e27e085bf9ad67e9f2f32f2f978978219de65e5f2f12f042dbcd6b2f1597a6765e8b232d9799106cb939c62dbcdbcd7fe7debc66c68acedbd14de0a7e26e2202cf39b6f36e4db79bf9b79319676de09620c6dbd38c677a71a7182d8c11b6f0537931069b939b6f36f4cb72316b56b (by decide +kernel)
  have p182 : safe 11 sphereTable cfg 0x36010136010136011d141d :=
    safe_split validData 3 (by decide) p180 p181
  have p183 : safe 11 sphereTable cfg 0x360101360101360101141d :=
    safe_split validData 2 (by decide) p177 p182
  have p184 : safe 11 sphereTable cfg 0x360101360101360101021d :=
    safe_split validData 1 (by decide) p176 p183
  have p185 : safe 11 sphereTable cfg 0x3601013601013602031d1d :=
    checked (by decide) validData 18 0x5b79b79b78f5bd5fcdf41ade596f2db68216d88a044cb78681059cdb79b78edb135de5de5de5de4de3cdadbcd6bef36f3669fc9fcdfcd6a6f2d379672088a6f0c820adbcc3c76d89b6c4e718b6f34f1edf9df82dfd17de6de8ad3796dbd14d84d83a4c36736de6d89b6f36f1da79adbd38c5e79a78221b1b5ef5e75e0c53796d3d148e6a4f0c220a93c749e0a4c4e6d3cd3d32988c5ad6de6de2de4585ce6dbcdb134de65e5b2f4e312de2d88cef35adbcdbd8bd8bc145e0cd17828b139b2f32f4c962319de6ad6dbd67ddbd16de8b6f04bf8be825bcb418396f1cb78683052de2ce6bbc9fcdbcb6bef4df7a6dbcdede6de0b6c4e69fc9f414de5b0f1d4f86c3d32188b0f44878e9bc32182a6f15862718b4f34f24f352627369e69e994c462d3c93132988b5a5bc9bcdbd32588c6779a5bc4b119de6ad67 (by decide +kernel)
  have p186 : safe 11 sphereTable cfg 0x360101360103361d031d1d :=
    checked (by decide) validData 24 0x17b67b6eb6eb664a64a5b251592a6c953085ada716ce6ce18e2f6cf6ccbcd9cc9cb2c5b59ad7cc9c564e2ae2dacd6ce6ce2b67156d7c36be1be73e73274593a312bef3ef32f46273b673672dad9cb6ce2ddb5df3e75e73e73e744332de715f78e7bce1bdb3db3eb35f396f9c57de39df3871fb6fbefcee4ee4e0c4bf9c57de39ded9ed9f79f38a77de39c2f9c36b6e566560b2f1ced9cd64e5b270e31bce7ce0be72eb39ad9d16bdb3db3db45f78e77ca0bdb3db3ef1cef94164e8c5b39b396d6ce1851396d9c59b6bce9ce2b6738776d79cf9416bdb3e5342f6cf94d8a270d138619b69ce1b5b35b042d90d8d9b5e73e505339a994109670db222d9116ddf5db3dc44b3bd39c56ddf0ef78ff7cf7059de3bec3596231adeace2f6f45b8bc3bbebb6bba0a2504af7cf7058deb3ed05f5a2d7b67d66b2b4637acfad14d66b6b45a8bc345e1a2f1d168213a244d0226890b44e5a2414120b39cdb6db325325442c9d3e4e64a0b2504a17b69f67767727325062d94b94b085b3a6de56e56e5a0b2d325143dacdb416b2d1d96a616569b2f1ced9cd64e5b270d938a49cb64e1b27159399226c9139edb6db127125143b9cb94169272c9386164e9f277271250593a6494109773b73b728259410b674db39ade56e56e5a0f2b44968216569b2f1cec9cb64e99244593a249cb64e192415938ac9138c5b39b39339a99139b673674cb22316ce4c8996445ad (by decide +kernel)
  have p187 : safe 11 sphereTable cfg 0x360101360114361d031d1d :=
    checked (by decide) validData 26 0x16f66b66f66b7b356dac76d63ddb3db06fd9fd82dbd63bdb75b35b063decdec16f6b1e37ed5ecdec16f7b37b062ded1ed63b5ed9bd9aded16d66d609c376d76cf6cf6c33ce185ed821bd63d6bd67d67c84489ce2b7b67d6384f38613dfb5fb3fb3fb3fb35f22730bfb04f38619d6bd6bd66beb04276dfb5fb06fd9fd9f21f21af9139c5fd93d9a13ce186bd93d9321322734f6084b38699056d6b5eb3eb45f5829acdbd67d64d84082b42fac14d86cc25bc3bd6bd67d64d63ca5b42fac10a6434a76cdb4fb4eb1db39c3ef6ece1b5b59bd9b386dac75b643642db22730c677af79f60f79a57da084f79f60a9b0d6b6c36c4e25bc37d84d86a044d0226db076d8894e81134082ce7b6db6cb6cbecbec36aeb1d7297296b94d5ca2ad7386b6cbecbec36adb0d758eb9cb2842f6cf6cfac73cded9f58f35d65d66aeb1df5a6fad33f7b37b77b2fb2fb0dbda6bec36f66862bacdacbacbac76d69c5676f6985bda6dac76b7b36b1daf6dfacfac13beb1db59b396d6d66b6436445921739edb2db2db2db2db0e615b65f65b65ca0adeda6b9cb9cb5f65d639242cab9cb9cb2082c4820a41058adb0db35ce1877597596d96e9728a15aeb32b32b456f8920a41052488c5735be1aeb2eb2e5056bacbadbadb9415ca0ad735de1b575b7397282b5d664e5cd75975a6490b890444822255ce184ebad3adbacbb4b9450856bbc73efb6fb2fb2eb1d729728ab0afb6fb2e5056fed36f66ae72e7357396becbac75f67f60cd7386490b2ae72e735739641058ae70c820a41058cd738619d65d65d65ca0ad7597597282bacd5cd7786bacb9cb9415b6b4c822241112ae70c275d65d64de3cced9d67d67d66568ac2f9c37d63beb4eb3eb32b2c2f9c37d63c5afad39b67b66768859d99d82ceccec18b59da6c9c36563b274d73dd6df6dd63aeb1d75972965acd5ca596534b68e15ce185b59b59b396b9ce76e72e716734b39a15f65fe3b6735b39ab9c39ae72fb2ff1e6590d2c86c5779779a70cfb6fb2fb2fb2eb1e6b94b096434b21a12d8390444ab9c34ce1aef1c820a41058f7b37b36b1cb28214ce1b6f1cb20ad6f66f66f60b670e2dac76f69b6b1e6d2088904159d99da6cac76563b244e718b6b5eb5e72df582dacd9cb8b6b46b59359322612ce1a6415320ad9114089a6c1d020a990d4c85ce6dacdad36d66ce5b6b4e317d66d60886c735933969ac14d60a644e6dacdad32c88c5ad (by decide +kernel)
  have p188 : safe 11 sphereTable cfg 0x360101360102361d031d1d :=
    safe_split validData 5 (by decide) p186 p187
  have p189 : safe 11 sphereTable cfg 0x36010136011d361d031d1d :=
    checked (by decide) validData 27 0x2daddad5acdad16d68cdb582dac19d6ad6ad6ad6886bdabdab78e7ad65c5b7ad7acfacfad10a7b57b27b05378e7ad64d60ad3d93d9368e74d6585b5ed5acfac9acd0acb78f5ed5acfac9acd0ad360e5ade1a0415020b36b6b17f5eb56b36b05b626d2de1acb78efac5ed5acdac15b5b786db07408995020a81059c5f58fd9f596fb49b47b472da3b4efac37d61a6b26b26b0d368f36b4219d6ed6ed60b5b59b59b62730c5022681059cdf59759f5a6fad38b6b35b59adaddacdac81130ce73acbacbacbad36aeb2eb36b35afad35d65d66aef1c820a41058aeb0d758730eeb6eb6eb17b6fb16d1cfbacb0b57d97d97596bac35afd2ed2cb68e72f62d6596d16d1cb68e72d6196b0da10b6b27f6ef27b2eb2eb35b59abacbacd2d86c537869bc34de3ad378e9bc30ad378ebed3acdecbacdacd6d66a670cb60eb0b6f0d65b07208894820a41058cfb59bdbbd9b78e7ed6596b16b16b0cb68f1085ad9d67d67d6685b59b59bdbb59b582b2d8390416316d69b6b35b3208890415f59b5983a2df36736736985b60ec1052082ce718beb3ab3eb2df596d6d68b6b45ddaddad79df9d78e9b13b56bd65dab0dd582f1cd408995d78e539ef5af59f58215deb3eb056eaceacb7560beb2df59616f6ed6ef6edeede68e2b4714a76b6b36b27b26f1da20b3687b59676d65b6b063dacdac18dbb5bb5af1cf7ad7ed7ed7bc738577ad7ac15d7b67b67b05b5fc9f056f85d6f26c14f5bc32de1b6c26c14a7ad6ad66d608575ed5ec1ad6ade1ad360e81054d83a041671ef66f86d83b6c14fdacb8a7b27b27f1d378e74d65a7b26b26b0d69b079a7b27b26f1ce9ec9b079a6b2da9ecdecdbc9b413b6b2ce9acb4f64d84d82ad360e81054d83a0416714d64d6685b59b59b61221b36d60ce214089a0416736d66d66d66886ce7daddaddacdac5ac5acd8cc25ac10b7b36f16c14b60a76d65b5b5a641112082b6b4e3173677677e3baf1df59f5a2b3b7b3bb3bf1dbda2d3c73b470db596dacb77668e68e2b4715a78ed1c53b470db596d1d168e6b62110d0882dbb5bb5bf5bf04f6bc73bbb3bb3bb27b27f1d239238291d36ae6ebcebc13baf0ce177677677a0baf1ce1f76f76f7ef7e09fd78febc33bbb3bb3bf1dd78e70bab3ab3ab05618bfb67b27b052386d7f65b9b053d93d9a9ecb4f60cd35935a6b4d64de48e2a4715a9bc37d60bef1f35935829acd4de3cd359675b7b77b77b05bd82dec1e9e69e09cedacb68ee8e2b4705a38ad1c568e1b5b596d1c91c168e2b4715a38ad1c368e8b6291cd0882dbb5bb073d976fc9f16fc72daf24c14f6bc335e1a6c2cf2eddecbf7e7782f7b453e16d3073f470e39acb4f64fe4f82a7b353e8293473a470d35969acb0a444d0226910d48e6a4414220b39b7b77b77b77d05be8216f69b4715a78e76d6594735a386d1c56d66889b444e7d1c5edd3dd34129a09cb596168e9f4774714505a3a65141095b596d1cd6d6994445b5a251cd68e194415a38ad1138c5ad (by decide +kernel)
  have p190 : safe 11 sphereTable cfg 0x360101360101361d031d1d :=
    safe_split validData 5 (by decide) p188 p189
  have p191 : safe 11 sphereTable cfg 0x3601013601013601031d1d :=
    safe_split validData 3 (by decide) p185 p190
  have p192 : safe 11 sphereTable cfg 0x3601013601013601141d1d :=
    checked (by decide) validData 25 0x16de6de2fe2fe9de9de3de6de2de6d82ce21296f16f16f56f36f05b62652de384a5bd1696f0cb786b2de3acb78f39b6f36f36f36f46734fe4fe9de9de5de7de4de3d83d83d86b5379a58cc254de4decde4de5de2de2de2088c5a9bd32a6f0c29bc709537a6d4de1a6f0d69bc75a6f1db79b7a6e7ce7ce7056d8395b78f39c62dbd67ce7c173e8bef36f44edbd1b7e4fe37e4f82a7c1661cde4de3de4d82a6c16615daf26f16f26c15379b3096f2cfdbddbc16de4de087378b7829b09b052ce339b6f36f4db79b79adbd38c5cf99f9cf9b79cf9a38ad8acacbc765e3d9f39f05cfa36bc9bccbc9bd36adcf827f3eede8b9f079799782765e4de9a4724714ad8dbf5af1e5fa5f8f2fd2bc73f6f4639bcb4fe4fe9a7f24f1ce9fc9fd34fe49e39db7a314de1a6f2c29bd348e6ce6dbcdbd16de6deede6de4de985b78ed1052ce6dfcdbc51cd5b6f1db7a718b5adbd67ce7c173e3b7f36f1e2dbc79be3be3de3bdf35f466fa6f8ef9ee0ad7d14089951f8257c3096f16f22c2ca79c66f8619fe3fe3fe39ef1dbf8bf8bf9be0a5996f1e25fc30b4bfabfaffabf9adfc13fe2fe6b7c16612fe2fe097f0625fc32fe194b78ed9de2de69e737be7de3b7f36715adfcd6de3b6f32f327157f7cf7cf70dfcd985bf9adbc79ce6f96f9778ef7d37d37cb7cbbc77be990444a4fc14be185378ec9cb8ce6f8619fe5fe5fe3aef1dff93f93fa7f93f93f8e9bc764e584a58a6f1e69fc30b53f97f93f93f8f36fe9b7f367f97f93f93f8f34fe985bf9a41112088c53f869fc32a6f1da9bccbcb3b2f32f32416738c5b79b7b379378334de0dff27f27f27c16612fe896f16f2ce5bc79cdb79b7a6dbcdbd38c5b79b3969bc9bc99059ccb79b79b7a718b5ae7cd7cd9cd9cb6b4f1cad3c7b3e73e0b9f07cf9afba79a782d8b9f06337d3bc7ede6b4f34f042d3c89c544e44e2cd679be9be3ddf3df05efa28fc89c599df0daf91f9138b38864f9cf91fa68fd30de71e722705139689d3094bf8b38ad93eece2b7f36714259cd8b677a77825bcdc5e5a2f22f4d179613a204d139739f277272df32732714ad9cd65e3b272c9386164e98593a6c9dc9cc9c88130ce7a7cb7db7c49c12aff2e714b39ad24e18593a6c9d165e3b272d93a6c9d124e5b273274e718b672671e71e714b3a259d19ccb39b39b3a718b672672674e659c59d18b5ab596f26f36f4d379b79b79b78b39c62dbcdbc93c93c569bf17f17f1625fd12de2de2acb79739b6f36f4db79b7a718b2f24f24f24c167329e69e69e9c62d696f26f36f4d37997a718cef35b79178b79160b3992f32f32f4e319de6ad6dbcdbcdbc52fe2de41e3ae736de6de2b6f36f30f45b60b39a7f26f10f1d6c3cc3d39c62d3c93c73c73c529e894f467329e69e69e9c62d3c93c93d3994f14f462d6cef16f12f12f4633bcd5ace7 (by decide +kernel)
  have p193 : safe 11 sphereTable cfg 0x3601013601013601021d1d :=
    safe_split validData 2 (by decide) p191 p192
  have p194 : safe 11 sphereTable cfg 0x36010136010136011d1d1d :=
    checked (by decide) validData 22 0x25bc9bcdbd34de6de6de9ce316de4de3de35e2de596f2da5bd12de8ce65bcdbcdbd38c597acf997a2cbd165e0e6f66f05379378214de9a6f36736de6de9b6f36f4e316b5b79b7a6f8bf9a5fcd2de3ce6dbcdbcdbccbd19ce6f93f9a9fcd4de3b2f4e312de2de4de6de9c62dbc9bd32de8b5ad3d67cd3d169e8b4f064fa4fb178e793e47e0a2f22f2ce14409a202e7379e59e79e9bcf4e2d3cd69e6b4f74f34f2204c339b3f33f1d979978e765e8b2f2d97997a738c5b79b79379b9bc9bc88130ce6dbcdbd36de6de9c62dbc9bc9bd3996f16f462d6ad6dbcdbc5fc5dc5fc52fe29cb7965bcb9cdb79b79b79b7a339a7f27727f153f8a74de5a6f2db79b7a7dfcdfcdfd30b6f2e738c5b79df9bfa37bc9bc159ef2db7a36fc9dc6dc5dd136e1a773666fc537e284bbabb93b93ba61697f17f2ca5fc58def26f16f16f26f35340e74de6cc2b3de5cb717704bb825fc52fe296f2cb79719cdb79b7a6dbcd3cd6de9c62cfcefcd3cd3cd89d9796cbcbc9ec9e3a4f05278393c93c93d30ce6d3cd3d369e69e9c62d696f26f36f4d37997a718cef35b79b79b78f8bc8bc8bd30ce6cbccbd365e65e9c633bcd5adb3bb3ab39b3a2d9d19b6705b38339d5dd5fc5aceace8adb79d5dd5fc5ace7ce4ce686b796b6b6757717f14b796ddc7bc5bcd5a0f15042674103a081e717ce3ee7fe2be71ef156f9c37ce1a7727f153396d684339dd9dd9c16b6736737717f15b41682079cdb3a2d9c10c5042682079cdf39739f3a6f9d38b6735b39ad9dd9cd9c82130ce739cb9cb9cb9d36ae72e7353f9779655ce1ae70e615ee5ee2aff2ff2cbb9cbdcbbcbbc35a772772ef14b35de4de1ac2bbc55f6737737f17b3965dc5fc52ce5842d6ce73e73e7342d9cd9cc3d18b6642112103be736730f45be5ce5ce5d30b0f15840ec3c79ce317ce74e7ce5be72dad9d16ce8bb73bf5b714f3cf3cf1ce579e69cb79d79cf9c10add39d396e9c17ce585bb9a7bb39a79ad3c1395b3831bce7ce0be705b3a2bece6ce0c6dbadb837dd9dc15df757746f796bb9ea9ea9e0c6f7965eeeece5f4f1629dc9dc9dcb9a7705339379040e82079ad279279078f34de595bb9b396d3c56ce0c4282134103ce6d9cd9cd9cd3cd9cdbb9bb8addcdbcb5b674c8422d3c52103b674e3172e79e2b4f34f362d3cd69e3db77b7473b93b829bcb5b9705a7a293cd49e2a4f1d279a93c549e3e4f64f052782921349e9a4f35278a920749e3ce6d3cd3d369e69e9c62d6b6f36f36f2e77a779b7917961096f16f35a82132de2a081e736de65e5b6f36f36f45979739aef2ef2d379379ad65e990845378a420765e65e9ce316de4de2de4de6ce65bcdbcdbd38c5b7937937a732de2de8c5ad6deade6de6de087b7a2dbd16de0e2f62f0517828a1345e996f2cb78a8a072de3ce6cbccbd365e65e9c633bcd5ace7 (by decide +kernel)
  have p195 : safe 11 sphereTable cfg 0x3601013601013601011d1d :=
    safe_split validData 2 (by decide) p193 p194
  have p196 : safe 11 sphereTable cfg 0x360101360101360101011d :=
    safe_split validData 1 (by decide) p184 p195
  have p197 : safe 11 sphereTable cfg 0x3601013601013601010101 :=
    safe_split validData 0 (by decide) p167 p196
  have p198 : safe 11 sphereTable cfg 0x1013601013601010101 :=
    safe_split validData 10 (by decide) p152 p197
  have p199 : safe 11 sphereTable cfg 0x36013601013601010101 :=
    checked (by decide) validData 2 0x1cabf5 (by decide +kernel)
  have p200 : safe 11 sphereTable cfg 0x13601013601010101 :=
    safe_split validData 9 (by decide) p198 p199
  have p201 : safe 11 sphereTable cfg 0x363601013601010101 :=
    checked (by decide) validData 3 0x7394feb3 (by decide +kernel)
  have p202 : safe 11 sphereTable cfg 0x3601013601010101 :=
    safe_split validData 8 (by decide) p200 p201
  have p203 : safe 11 sphereTable cfg 0x1013601010101 :=
    safe_split validData 7 (by decide) p151 p202
  have p204 : safe 11 sphereTable cfg 0x36013601010101 :=
    checked (by decide) validData 5 0x39cd3f38e729fd67957eb4fce2f (by decide +kernel)
  have p205 : safe 11 sphereTable cfg 0x13601010101 :=
    safe_split validData 6 (by decide) p203 p204
  have p206 : safe 11 sphereTable cfg 0x363601010101 :=
    checked (by decide) validData 6 0x739a7e2fce69f9c734fcf2afd4df9c5ed (by decide +kernel)
  have p207 : safe 11 sphereTable cfg 0x3601010101 :=
    safe_split validData 5 (by decide) p205 p206
  have p208 : safe 11 sphereTable cfg 0x1010101 :=
    safe_split validData 4 (by decide) p92 p207
  have p209 : safe 11 sphereTable cfg 0x101010136010101 :=
    checked (by decide) validData 1 0x49f (by decide +kernel)
  have p210 : safe 11 sphereTable cfg 0x101013601010136010101 :=
    checked (by decide) validData 1 0x3b (by decide +kernel)
  have p211 : safe 11 sphereTable cfg 0x3601013601010136010203 :=
    checked (by decide) validData 15 0x2ddc9dd32ee8b773770d3ba65dd1e6e66e0820cd3ba65dd16b5bb9bb868dd326e887737ab9ab8108336ae99d71d70cab9a55cd6ae9937462ddc1dcd6c61a774cbba21dcd6ad6ddcdcc36ee99771771130dbba718f7f37f37f0530c2f9a19857153ba65dd10ae0ae1853252ba655d16b5bb91ba64dd10ee68370372419868dd326e8877356bece6ce0220cdb3a679c5cc32ce696735b3a644d18fd33d3011066d4d14a6995344299ad6e6466993344399a0ccb5a533dc1dc1dc11c54ee997745ad6ee46e9937443b9ad5c09c544e992744339ab5cf7057341b973dc15cd06e5a52ddcddd32ee20e8c5bb83f82b8028a908e6b53ba65dd108e6b5b3913a649d10ce68272d73dc15cd06e581725252b773774cbb8bba31fee7ee0060cdbba29dd32ee8f377374d9ba610c108268030c01829dd32ee8b5b3dd3dd38cb6c66adbb9addd326e2465b774c9ba310ee0c65a774cbba21dcd6f577574daba608c104258030c018288d32468863356b6e66e69973113462dcc14c94e6997344299ad9e60665adb9909a644d10a668332d299ee0ee08e6b67b81396b96e02e4a67b8239a09cb02e494a3 (by decide +kernel)
  have p212 : safe 11 sphereTable cfg 0x3601013601010136031d03 :=
    checked (by decide) validData 21 0xb7d37d25ba9ba8a900a280505ba9baa732fa2ea00a2a5baa65f45f492ea49051480a2014520a080505baa718f7d37d4fba9baa6900a2805053a9229a9d53997514535baa65d518fbd3fd2fa2ba29b1f7a7fa5f457453623e7ee6e48f9e8bcf4167a9f353354d2114d08a284134028a114100a0a454ca2a2d6f65365005066d9489539965125449296d95324a8c5b28329a99532ca886535bd95d9536ca9825040282895324a8865356b6ea6ea9975115462dd415494ea9975442a9ad9ea06a5adba90aa645510aa68352d29 (by decide +kernel)
  have p213 : safe 11 sphereTable cfg 0x3601013601010136141d03 :=
    checked (by decide) validData 28 0xb7e37d4fd4fd25be9ab2b7625bb12dd533ea3ea297534ba9add533ea2ea2028b5baa718f7a3fd37d47be93ea61f410fa2b7a2c3e9a16f48cfff1fe9ff03e9a16fc8cdbf2236fcefe6fe987d05a3fea7ea6ec0ea28753433eea6ec9c53dd4dd4dd81d450ea686694ea997547dabdb3db27dd918ff6776457cd9cd834fb77b67b70fbb231feeeee8af9b39b869f6af6c0ea5f7644209b10ea5847ef5ef5ef53efa8c7febbea2be6ae6a2b35335067cd41e6a0a79ab9aa69f7af7af7a9f7d463ff5df515f37735059b99a833e6a0f370f9a829e6ae6a9a465e7ee7ee7e487f043cddcdd34f3f0f9f87cdc91bbd33d33d062ff4df515b3f337246cf5366a4b3525da9ba8209ad5490826c43a96166a9b3d335259e82282166a4b354cacdccdc1dc11450b374c239841342082cd4cd454ea9a754e7de9df9dd89197d2c209bdfc36fa984104bea25d496ea9975462d6f7a37d37d37d242fe8ff4d6ecef4eec1b754c1082b9fa6ea495bd1b16f46f41b7e0dadf450cdff3bf3bf06df8df8ff8df4df809456ec482515bf1a18b7e356b9c5bf1a36fc7fcefeefa0b7e4e2df8d6fc6ac6fd9dd4dd4dd8dd450ce2dd8d4b76375152dd4dd489459cf7d37b37b07dd8ddca2ca6957bf9bf5bf492f7e377b123ff4ff44ffa27fa93de8dffcffcffcffc1ff627f28abefa6affb12399ff1ff17f3424dc93fa3fa497d349a9211bfd3fd17d342fd493fa3fa497d349a921993524ba9add5326a26a29252d9aa718bfa37a45ff06ff836fc8b763751521d494ea9975443a83a9619454ea997545adfacfaceb4ebcebc18fab131faceb4ebceac48fab1319f567560d31ecc6fd67d67567570fab3933938659c7ab87f59d79d783eaceac1f2517b31b3e6c4c7b29a084b042587ab3ab0698f66347f95f75f753faa4f257254e3f75f753faa4f257254e23faae6a8a63d94d2f5f7df7577574fb28a084b0425f5f0e21ece6f57246f54d54d5418b6535aa92f54f54d54d74dd496ea48212c316ca6c5b29add4904258212c2d5cf5cd9cd6ae885ea9ea9aa9ae9ba92dd490425862d94d8b6535ba92084b0425846d5537ba6ba6ba0c5b29ad5496ca995ef9af9ab9316ce6b5725aba6398212c1082d54d5536ca2a254e7c99c983e4c2f264793092a31e4a24a8979339307c985ecc6f36279317c991e4a2cf9339327c991e4a2f267260c92a31e4ce4c1f260f9323d98de6c4f262f9323c94598c9ab9b39b07cd535a4b2bb33b307d9535b493893b93b93a649d1093724b39a11b253257267260c928ac95124a8b254d92a6d94d66a48212c128a495164e1b254c24d492ca6866084b0420b254c92a317cc7ca2b6645b2a299532ca886535ab5b763754cba8ba88a92dd538c7da9da9ba9bb02a8a90aa6866dd8dd4588752d3aa65d51f6aeaa8b354c2a821d4b08268570c208215490aa2a554caaa2d6b752354c9aa21d4d6ec06a2a354c9aa21d4d5afba9ba8088336ea42a9cf7b3fb3fb0737ea99752c08927dc3022097514ba9add5322a8c5eb1ea8ad5916aa8a554caaa2154d6b752354c9aa21d4d06a5ad29 (by decide +kernel)
  have p214 : safe 11 sphereTable cfg 0x3601013601010136021d03 :=
    safe_split validData 2 (by decide) p212 p213
  have p215 : safe 11 sphereTable cfg 0x36010136010103361d1d03 :=
    checked (by decide) validData 24 0x1ecceccecc98fb33b306d9cdbddb8ddc52b712c2db9db9dd852f712c239f6776f76f77714bdc4bece1847db9db9db836ee5bf13f135135adc514b7514adbcdbcdbcdc4b0b7514b36ce1b670db897db8dc4dc490224b7514089256e25b670db8a6dc410cc089204416de6de6de9b772db892dd452b712c0892d9c30220be726f3f725734ad6ce8b7105f89f89289afc514a26b52d9d14229b712d089280530224b670d088204419cf7737737707bd8bddcddc1eef0fb73b786445108110408829decdec194bbf9bd9bd832afb73b73b707dd852f667660d6dfdcfdcfecfecfec18cbfd852ffe7f6157d99d99dd852f6616716704b383d9859c32e2886236f66766766346d996f76f17714bdfc5dc55f670fb39bd9c5bdddc0449022494b896199670cf38b39a59c4441096734b38711bef7ee3ef0fb71afbd37ea295f89f882b6ceecc6ce1b674e2d44d6b670df89f892dc4d6e2481125b89616ce1b7117105b89204490224b712db8a619811240882d9cc4516ce9cf77377377067bc39eee6ee7ee4cf787bb87bc322a28667d445492ef62c8b865dfc3ea2aff73f7067bc37de9cf67163174d3c5899ec59170d8ba6c5452bf12e679c32de2de2de096f04ab9a554529712cb3865c4b2ce1b488a24449202881124888204416229c63db9db8dbcd4419b6f4e7dbcdbd31f6e36f37105b8833ede6de98fa89a8a695fae3af3d105e8833f5e75e98daf1af0ad58d5892b5e25af1316bc6bc2c7ef1ef9e882f4419fdf3df4c6d78d7856ec6ac495af12df8b6bc4c5af1af0b15b5ff3f89f8a696fc6fc2c5ff16ff8b6fc8afeb3eb1eb06f5d39fd73d74c6f5857ac6bd615ab1ab12d5858bf63f637645eb1afd8b7ac2a5bb1bb0b17ec5adab23d45d44d6a29811052dd9dc4dc534aca04490220b512514d289a94539b6e75614b38654412e2581125a8a604412a2695145a8a654518fde7df0de89e8833fbcfbe1bd13d1066b7fc0fe1adef1af7896bc8bd635644a144d0a2484134089214410220a514ca8a2d6b7e37601124adc48c5399711312c98a2dc532628c5b88389a9c532e2887135bdc5dc536e298310408828c532628871356b (by decide +kernel)
  have p216 : safe 11 sphereTable cfg 0x36010136010114361d1d03 :=
    checked (by decide) validData 21 0x5bf1b71bf16df8b4b7615bb0addcddd36de6de6ee295bf96dfcb6ee2ce7bb9bbddd85dc32e2097744b89211ef62f60cabf8bf85dee2ef7156fb8ff8b7ec2bfe2dfb0add8df8df856ec2b76152d9bee3fe2dfb0aff8b7ec2cfb70b78bb8b8925c4908db726dd8dd8529772daddd3ddcddc2ef6167f17bd85fdcfdc2ff615ff167fd19ec9ec195fba733ee196f17714bb8a5bc5dc58f6e17714b78bb8b16ee9ccbb965dc36901448082ddcc7cc7c562e2b17152ddd39c62eb8eb8eb8eb931add71db1d71d723ebcebd31fb13ae3ae45d70730a5656dc75cf5e6dc0de082084105a175c98dbf1bb0ab75c6dc5f5f35f4c6db8db850a26852d8bb63ae3ae3af3b101104339bf63f6156eb8eb8ebd39bb63b63b74e6b76c0e25851242d4b7637635635312b6e36e15b722db936ec6ec6ac6a4b17fc7fc2b7e45fb1bb2256fc8addb1db16ed856ec6ac6ac2a62dd8dd858b762cadf8dd855baf3b715db8afdcb6ee6ee6a24a629dcb6ee8a772512673edc2de2ee2ee2a24b4a89211f763760cadd8d58d99772dbba65dc54496ee9c63ed9ed9ed9176e9cfdb9dba6376c76c297db3db1fb16edd39fb73b74c6ed8ed852fb67b60570ddba6104198570dabf5c75cf5c8baf4e7ebcebd31bd63d625ab1ab1317ac6bd634af58f5912fde3de7de45efa73fbe7be98dfb1eb12dd8d5898bd635fb16f58d2bd63d644ab4bfe3fe05f0c3f9ad7ec7ec895ff16ff8b7ec2afaf1af1af073ebe6be98dbf1bb0ab6bc8b5615ab0bd58d5c10416aa284106615c36b5645af1ab0ad78d5856b5615ab2296ec6ec0ee0a24b5bb22d5c4209a104175e77e76e2ad3f96d7d10826a5f0c208297d34ae2a574e6d58d5892ae8b574caba316b5bb1bb9bf91b8b39afe6f715ff26bd857ec9b7637625a5dcd6ee9937131259ba718b762774cbba21dc1c494ee997745ad7ec7ece6ce6e1b364e2cd918b7e4ff03f046dd856ec2a5bb1a084b0420b77371251ba68dd39b36336249ba2cdd326e8c5bb13ba65dd10ee6b56b (by decide +kernel)
  have p217 : safe 11 sphereTable cfg 0x36010136010102361d1d03 :=
    safe_split validData 4 (by decide) p215 p216
  have p218 : safe 11 sphereTable cfg 0x3601013601021d361d1d03 :=
    checked (by decide) validData 27 0x2df8fd8fd8df9dd8dd9ddcdd9d85dd8dd839b764d6158dbb1bb3bb1ba9b08108219b760d6dd896ec6b760d732b7626312b7635bb12dd8d6ee6ee9b7f3f73772014e256ee4b773673decdee5fc5fc2b767761370c9b8608415ef61f70cbb9b15ec4977bb7b92fd9349f74423eec6fc6ec26e26e0c4a35ec4b5ff3fb3fb06fd9fdcfd8fd8fd837ec6b763490a2b0ac657ec4b763767761371370465dc95c5b37ec7fc7fcfecfec7ee18dfaa7fd9fd8fd831bf54c108212bf625fb0657ec4adbb1b36ec2ee8b5bba64fdbd9bd9cd9cd839affb39b16cd539967b125dcd26e89370c9b82405126e1901059ba718b762774cbba2fd8dd8104d8a774cbba2d6f567567564c7d59d5836aeeac6ae9f570c2d79d585eec6f76241096084b08e7f59d79f78f94f94d2f767760da5eec4b5afbaf1aa9eabab1aaa71094bd79d59d5832f76253d59d58d5c39b63f58d79d79d59d5836aa994b16ec6b7627eb1afbaf3ab3ab06d553297bb1316c26821056084b042585ab9eb1af1af3ab3ab1ab8736aa997bb12dd892c5bb1add897ae6be7ae6beeac6ae1b574db09acdc92c4addc98b61341082b04258212c237ae6be7be6fe6b6514addc96bd735f35f35514acdc98b5735bb9af5cd7cd5408412b3725909716ae6b6135719cfabbafbabbbb9a5eee48212c1097d5c30b5735735f35f35714a0dc9042585ab8616ae9cc6084b0420bd73d73d745bb9ad6ae6ae8c5eb9bb9b096d84b6b57466084b6ae1821051f9ea93f91f8299456b5544a8dc946e1a3f23f221051f9289452adaba28dd346e4a212d00a6084b46e1a2104108339ede6de6de0f6b3eb3eb073eac6f267260f9327c98b897af36b3eb3eb873eac6976f0af9a49c49c12c76f36b3eb3eb073ecc69351212e25e6c48212c109611979b39b229fbcfbcfaceac6f267260e25fbcface4c8fd70caf5d3fbce6ce6c1fd675637eb8608415f3627930938712f36241096084b08faf3ab39323d59c99c98388fb31a5eec4f5673e726162d5c30420821056d2f367360d337bcfbcfacfacfac1cfeb13c9912bd73de7d67d63d70e6f5c3e6ce6c1b214c109612b36241096084b08def9ee8af545995af3af1aa992a256ae1f76361021056d853042587af1aa992a256ae182105656b367363360d697be7be7ba2b2514acdc99ccafbab8ab8ab8312f37249f89b89b82526e4c76b87f7cf5df7df5df5c924e8943d5c55d16fd70cbcdc9fae1cdef9ef9938a566e4cc7d79d79d99d9832b7624bdd8d2fe2ce2ce0947dd8d8458410420adab86d5d36ec6ccbb93d79d59d583eac99570faf3b30ad853042584bdd89eec6b614c108255c30420ada084b0420b5733745aba7327edbc26a24a5979f3930b326a8949b924dc327e27e242093f24928a55f3e73e73e0c9f92c9452b370d9ba732be27e2be095f04b28a52ee49570cbb9ad26e8937249096405104259370c9082084166e9c62df8df9d99d98d9539b660cad9852bf63f63f74e6dd916ec8b5bb12084b0420b77277353ba69dd39b7617745bba65dd18cfe3e636644b3d890c25841367b12084b0ee18610410829dd32ee8b5ab (by decide +kernel)
  have p219 : safe 11 sphereTable cfg 0x36010136011d1d361d1d03 :=
    checked (by decide) validData 18 0x5bb1bb9bba737ec5ec7ec9bf64e2dd8d6ec6b774e7b0fb865dc5dcd6901448082ddd38c5fb1db1fb16fd8b6b7645bb22ddc9dd34ee9cdbb1bba65dd18f367367364c7ed9fd8be6cf6c6ec58fbb2319fb67b60ffb1fb06bf6cf6ceec5c5dbbbb1bb86104d0826847dd8dd838f762e2edcfdcb76e76e5b772dbba319cf9bb9bb9ba61dc10b3733707704331841342082edcedcb76e6ee8c53b96104d4ee1841053ba73eeceec1b763774e65dcb08269770c2082ddd32ee8c5ad (by decide +kernel)
  have p220 : safe 11 sphereTable cfg 0x3601013601011d361d1d03 :=
    safe_split validData 5 (by decide) p218 p219
  have p221 : safe 11 sphereTable cfg 0x36010136010101361d1d03 :=
    safe_split validData 4 (by decide) p217 p220
  have p222 : safe 11 sphereTable cfg 0x3601013601010136011d03 :=
    safe_split validData 2 (by decide) p214 p221
  have p223 : safe 11 sphereTable cfg 0x3601013601010136010103 :=
    safe_split validData 1 (by decide) p211 p222
  have p224 : safe 11 sphereTable cfg 0x3601013601010136010214 :=
    checked (by decide) validData 19 0x25dc5dc9dcddd38c5bb93ba65dd166e4ee997745ad6ee6ee9b77337137062ddd326e8c5bb93ba65dd10ee6b5ab9ab91b9118739ed77577570dbd5cd6ae6ae0cdaba6d5d326e2461b374e316ee4ee997745bb83b829dd32ee8b5ab5b773774dbb8bb8b98712ee6b774cff8bf8bf93f88f82323e4c5a9fd34ee2ee0948b8addd38c5bb9a99a98294ee99774797997a7cfcb67e5b3f4d9b99b8250ae2a574caba2d6b772374c9ba21dcd6ee46e9937443b9ab5b673673672130e73dcede61f6735b39b38336ce9b674cf78b79a9fcb2264b1f4c8fa245c52264913048986c4d38c5a9929a654d16a60a60a534ca9a2d697313344399adcc8cd32668873356b4a67b9bb93ba65dd166e4ee997745ad6ee46e9937443b9ad5c89d324e8867356b9ee0ae68372cbb88ba215cd06e5a52ddcddd32ee4ee20e0b774e316ee4ee9977459b8238291d328e8b5a59c49d10ce6b672274c93a219cd5ac3b82b9a0dcb9ee0ae68372d29295bb9bba6ddc5dc16ee99f717710245addd38c5bb9bb829dd32ee8b3f33f3b33b3353462cccb4b33253cddcdcddd18b374d9ba610846b3715a186cdc9dd34ee9cdbb8bb825dd16ee9977462d6b7737705bb9bb91f91b8b186546e4a232db19ab9cf7bb7bb7197d8cd5bf7377366fdd32ee6b774c9f89b88106526e4b374e316ee4ee997745bb83b82d8cb4ee997745ad6beebeee64b5f4dafa6d8cb6e64a5b19ad8cb6ae29630dab911a688d39b231230491a2c8d32468c5b1931a658d10c66b56b6e66e699736736732539a69cd36e69c62dcc9cd32e68f333532599a6ccd34a6995345ad2e6266887335b9919a64cd10e66ad6dccdcd36e62260b734c89a316a64a6995344299ad9e60665ad299ee0ee66e4ee997745ad2ee26e887735ab913a649d10ce6ad61dc15cd06e5cf7057341b9694cf73772774cbba211cd6ce70272d72dc05c9494a3 (by decide +kernel)
  have p225 : safe 11 sphereTable cfg 0x3601013601010136031d14 :=
    checked (by decide) validData 22 0x1ee66fa6ea6ea2a42dcd36e69b7337d37520415339efd6f56fd1752f52f514a95ea0ef30ca9ee4ee41f7237b987dcc36bfd3f53f31f505ba9a54b73366dccdd419b734f7e97d8fe8337fa997d17d17d262d3fe2fe68f7a97a8fa8337ea997517517544ad490444820adccdd416e69ce31ffafeaee4f8a6ff30de29a54ff30dfe9fa9f99fa82f14d2a67df5dd4dccdd4168a695317fa7ea6e64ea0bc534a99b7d37577234537b986d1532a7b986dcd38bfd3f53f53f3275066914d2a5b99ba8316e68a73273353a8339f7d775775373175062514d2a7b986dccdd419b734db9a65cc5ccd2ea0b734e317767766f668a0c5bda317f66f68addd9a39a38ad1cd8bfb37b456f14d15128ddebbe9a29ad14d8bfd77d456cf4cf4166a66a0a59e8acf459b3d33d266ef5df4d14d68a6c5febbea2b67e67a0b37335052cf4567e1b3d166cf4cf4998c3cfcf1cd1d12b3f33f266cfc367e1b3f4c6ed4ed4ed416ea8c5fa9baa2be6a4f35079a92cd4cd4166a4cf9bb9b99ba7cd41e6a4959b99a83366e18d9aa6f14f14168a884434acdcf1cd1d128d2110d68a2bbb27b2d9a92914568a8a45352386914548a0a454d22a7368a28a894505a2a651518b5bd95d94b6ca9b654db29f29b29022716ca6ce7be9be9be89eca6af7db739728abef6ef64b47b9457fa7ca5b65366b9db9c57ce9ee53e54ca35eadea2bf54f729f2a654be54cb29ad953df45f627a27a48664ec4ec924a09252d6bedbf415f65f64cc9d892824ec924a5ac649db9cb9c494199464d5bd4bd44d419952c94cec4f4167a4c59386cd49996517b13d04be92d95389670cba92d20889041592a718b652654cb2a2f94d94110d8b654d32a659516b5f29ed992a2f94c9510be73e50593992831e4e18fbab9296cd534b254e2d94d6ca5b670db28ad94d6ca596515b2912a689539b251250492a2c95324a8c5b2932a659510ca6b56b6ea6ea9975675675253aa69d536ea9c62dd49d532ea8f35355259aa6cd534aa995545ad2ea26a887535ba91aa64d510ea6ad6dd4dd536ea22a0b754c8aa316aa4aa9955442a9ad9ea06a5ad29 (by decide +kernel)
  have p226 : safe 11 sphereTable cfg 0x3601013601010136141d14 :=
    checked (by decide) validData 22 0x2ddcddcddcdd419cf7b17b87ddcd6ee6ea0ccbb86ddd36ee9efa17b67a27b4f3d169ed32f60c5bbd85dc5d414ee3ee2ee20e8b53ba652ea0c5a93ee2ee4ee4ee2ea0a7724a5d418b527fc5fc9fc5fc12ee4a7f4e2d4ee48f3b86fecdecd3f64f62f60b629dc9d414a770d3b8736ee9c63de9dd896f69b7f377246ddcddcdd450a5bb869dcdd49d532a774e6ddc5dc5d450b774cbba31e74e74e74e768ac7ce9cd9ce9ce937f66f68afe3b9d39d27ce8b8b4a34b3b73a3fb33b3bb07b04135616b3b456cfccdc91b3b33d05fe9bea2b67608e184505a50cf9b39d39b3dd9bd8a38239ad8979d971e6e66e48f9d39d1baa31e6ce6c6ee8c47cd811c308a2b42566e66e66a286696766761b3b4d9da2cdccdccd450a67cfdcfc967e9f373374d2cfd31f367370f9b12cdccdccd450cd9b99a83366e1a59f99b9237764f64ee4ee48a285228ad5b37335052cdccd418a770d3b93a8339f7a77627bb13ddc36ee68e68a09665dc36ee9b774cbb8ba82ddd38c5adef4eec4b7b4dbb9b38a36fe1b7725bb9b39b28256f67f66f64769c56ddcdd48dc8d415952decdec16b7f2372468fc346e4ce7be9be9de8ddf4dee1a57bfdbfc95ee48d7f87bdc97f67f61bf725bd9afdcf9c51aff0d7b9337ee7ce7ca0966ddc5dc59450b5bba7be8becbec39afb2fb4da4ed15ee26e5a4fd89d89d82b2f62762760ada4ed126e26a2a49da2127e27e5937246cecceccdc98b3f0c9b89e89a92524e5c665ec5ec5ec18b7b4cbf864ec4ec124e593d062d27e1937259ba718b7736736504a9dd32ee8bff37f37f077243e82d8877253ba65dd16b7ad3ad13d79d7c3eac48fab13d5896aeeb46ce6b67b66ce68212c2d6d15b5af9ab9236ae4b572433eae6ae98dab9ab9ab9ae9aa92d5490b5544ad5d30cdab86f6df6cf6c3e4ce4c2b270e2d6d36ae6ce28dada716ae6ae7aa66a8b652ca16ee4a5b39ad9cbfb4fb4faa4f267270f928b17b67ba0b2546716ba6aa4cfafbab92d7d36be98faa9aaa6d5536ea4a5b29ad94b0b670caf6cf6c99c99c89cb5b5ada2d6b68b5f35f046d5cd5414a270d139138289459cf9339307c991e4c2f26726463c98be4ce4c2f267270e3c94b24a59793b93a23e6ce6c26e1ad93b928249d15a7b33b30b386be4c24e1925156d64ee4c64a2b270d93a2164e64a095b39acdc964e5b270e649c364e9b274c938938a494164e9c62d9c99d32ce8b670650533a659d16b56b6ee6ee9b77177175142ddd3dec2ee2ea0a77117048b9245418e762d3b96d4ee2ee08d3b93a8b322e1b774e316ee6ea6aa4853ba65dd17aeeae6ae6ae0aa0942a82d8b3733516615c34ae995745ad6ee46e9937443b9addc8dd326e8877356b6ee6ea2b77217217150a8339ef66f517bb1bddc36ee6ea62e62a0c43322e1b774dbba645c45c522a0b174e316ae4ae995745ab82a8295d32ae8b5a5dc4dd10ee6b772374c9ba21dcd5ad29 (by decide +kernel)
  have p227 : safe 11 sphereTable cfg 0x3601013601010136021d14 :=
    safe_split validData 2 (by decide) p225 p226
  have p228 : safe 11 sphereTable cfg 0x36010136010101361d1d14 :=
    checked (by decide) validData 24 0x16ee6ee99776771f717717745a14ee9a774dbba718b772774cbba3cddcd8cdc366e1859ba6cdd366e4ee9cdbb8bba2ddd32ee8c5ad6ee6ee6ee6ee0ce7bddddcd5ee66e5cdfba65dcd6ee993f13f6f6137137056cdd32ee693744a4dc926e19370ca4dc966e9c62ddc9dd32ee8b773772d3ba65dd16b7abbab1ab86d5c30b574daba6d5cf5cf7cf7cf7c17ce2951b969dcd6b57451ba68dc946e5ce7b59b59b59b5892cf6b16bb6b36b87d59b59f59f58b5c92ce2d0cc7b5c3dae1f5615f75e7267260f9327c98b2979b93cdcb8ed7757347d5c36f567560fab1bd5c3eae1b5ebbeb3eb27d59f59f583fac9c5af5cf5cd1bd74deb8616ae6ae6ae6ae6ae6be64e242594316ae494316bd70dab9b37ae6ae6cdaba64fc4fc49c49c1293f1271564fc4fc124e24e09664fc4fc124e24e095af9b38b32ce69670cb39ad64e9927449386526e49372c9ba24dc926e5b374e316ee6ee6a774cbba2fdcddc1dcd8b774d3ba65dd16b56b6ee6ee6ee6ee0ce7bdddd85dc36f7735bf9bf86ddc59b774dbba7bfc5bc5bc13fe2fe23e8b53f8647c923e0c73f96d5eedec2ee2ee22e8c5b9dc3694fb8bb93b88b8245c98b4abfc5bc9bc47c18a7f2d3f96d4fe1a772771f717711745a90953b93b8fb8bb88ba2d4a7714259bff1f715bf8bb8ad4ee22e091711705319b774e3175e76e2b6f45bf9bf86b6ee6ae6ae2a4addcb6ee4ae4ae0b53ba732ee6ae2ae8a5bba65dd18baf75f35f4dd78afa217cd0be4b2f0c2f82d65e9c79f19fa7cfc367e1b3f4d7cfccfc367e9b3f4d6f5dd5ccdc15c90ae0b62f5ccdd1995eb9ab9ab82b8215c16c4a95d32ae8b5addcddd36ee26e26e0c5bba64dd18b772774cbba21dcd6b77377251ba64dd10ee6ad7d9dd98d9c36ce185b3a6d9d36ce7ce7ce7ce7ce4ce4ce0ce2d4ce6b5f39f39f38299cd685b3a285d34204ce7b99b99b99b98b2cf73173b73373867fcbdc55be73673588a3bc4148663dce1ee70fb33733b337737b88b8889292c773165ecceccece18e71dceece68fb386deccecc1f6637b387d9c36be72ef3ef2f714abfcbdc55be731145788297ce9be70c2d9cd9cd9cd9c5dc5622496216be70db39b37ce6ce6cdb3a7bbdbb87bc322e22e0948ba2bdcb22e22e0917252b9c32eff1ff0f7b8fb8a55aef1ef05778f78f782122e22e0957b96c5c45c14ae70cabfcbfc7fc16af72f71f705a5591f11f048b8a44098cd7798b88ba2c5c92bff3f7156f9d37ce1be74e65bc5bc5bc122e294bf8bb8ab2ce196f16f11714a59cb2ce89670cb39a59c309670c8f88f8245c52204c4b38b382d6ce6ce6ce22e294b39b1eccecc196744b38659cd2ce1967342d9d32ce191f11f048b8a44098cdb398f98b8b19b48ba244096ce6220b674e718fdf7d73a73d105f396f441497f396f7cf5cf5cf4417a20a4af9cb9f5f75736735735a88292c5ef9eb9d39e882f9cb6a28a4af9cb9b5f35735735105a88292b674e2f7cf5cf5ce9c99cb9a5105257ce5b67367062d9d14ce4ce0a573673ebeeae6ae6ae2a20c4a88292b67357366d9d36ce996716704ab9ad9d38c5ef9afa2f5cd5d1285735a89295c94414ae9ccab8a882d5d32ae8c5ad6ee6ee5b773772372db88339aff1f76f13f14d257ee997735bba64fc4dc44092b374e316ee4ee997745bb83f83b8289250e20853ba65dd16b5bf9bb8b89256ee9a37231051ba7326e2620b374c9ba316ee4ee9977443b9ad5ad29 (by decide +kernel)
  have p229 : safe 11 sphereTable cfg 0x3601013601010136011d14 :=
    safe_split validData 2 (by decide) p227 p228
  have p230 : safe 11 sphereTable cfg 0x3601013601010136010114 :=
    safe_split validData 1 (by decide) p224 p229
  have p231 : safe 11 sphereTable cfg 0x3601013601010136010102 :=
    safe_split validData 0 (by decide) p223 p230
  have p232 : safe 11 sphereTable cfg 0x360101360101013602031d :=
    checked (by decide) validData 18 0x5bb9bb26ddcddc56ec99f617610245add938c5bb9bb8a9d932ec8f377373b73f72f9ba3366c9cd9f99f9bf96b66e4b3724a108d66e08420d9b19b0a9d934ec9cdbb9a38a5d916ec9976462d6b7736715bb1bb1130b39bff4ff2ff2ff0c2ffd37fe9adbf9afdcddcd4bf725bb9add9326c26c29262d9b2718b772764cbb22ddcddc56ce5a764cbb22d6bdf75f75735f15af2738b57377252d9cd0445b57041106d58d5936cc2a264e7c9cc9c08830b274d932649918b672664cb322198d6ad6ddcdd932ec4ee22c4b764e316ee4ec9976459b9ab9295932ac8b5a5dc4d919ee6b772364c9b233dcd5adbb9bb10b2736ee3ec3ec6b7735bb9b16ec9916462d5c95932ac885635a5dc4d919ee68362d694b773763764e6bdcbdcddcd6bf74dfba6ddcd6ec9cff4f71071529dc120c1a770dbb2718bff3f7147152ddd14ec48c6a764e6ddcd1cd6ec9976462f1cf1c368e884635a39a11c566e08460d9b86919328c8b5ad9cd9889939b673272db32649918b672664cb322198d6b672264c932339cd5acbb8bb08b2316ee4ec9976442b1ad9ee06c5acbb88b2335cd96e5a525 (by decide +kernel)
  have p233 : safe 11 sphereTable cfg 0x36010136010103361d031d :=
    checked (by decide) validData 24 0xf6d76d3ed3ed35235325a986d4916da8b5adb519cdb99b9821edaedeee6edaede0f7717b9a331b6e36e0dba96dc899cdb782dbc1ee6ee66e49b724e6dcc11b7737735735addc1295b99b992b6e64b730df6af69a91a926d6b722db922dc916e46e49b724d2db8db936ec295b916dc896e60b720db916dcc96e61ded5ed5f3053912912d7e44a468dadc8b6e48b720df91f91291afc914a46b52fb8fb89b837dc8a5635add8b6ec294f9af99f98294cd6b7345b98216e48a124d0126dc8b4244a1325090604839cf76b77b79a79823de61ef714bbccbfdafdafee2bef07f987fdc52ff32e6fb5fbdfccfcc11bf30dfb8a56daedaeee6e6195bb8a56bf23f225f912fc897e60bf20e6fccfcc95cdf99f982dccd7e61bf32c3db5dcc5cc10b6d4fb6bb783db4db939b6f05b782dccdcd32e60b5334b92236ee6ee2ec8b5736252b732dac4c96e61b7231245b9273ddaddae260fed4e7bbdbb5bb5bbc1e2e2cc73d4bdde0ef714b3b5fbdc4dc4d31b1714bfccb7da62c2cd898339e65ef32f3057982c4d30eed6ed2fb6ba982deda9ef36f305b9a654cd2a6085b69a9833ddedde0f6f4cb7825b916de996e0cab1a558529722cb916d224890244891244c922418120d892718f5376d3524fe99e926dfe6fe60bf23d2266fc8b5bd73d20dab2257e65bd325a9a336a60b530ca992d4c16a61b5225235292694939b5315245a92654918bd33d30da9a2148d6a6685325a98214836a61a524ca922d6b733722324e6dcccccb6e49932462dcc9c932e4887235adcc8c932648cf3356b (by decide +kernel)
  have p234 : safe 11 sphereTable cfg 0x36010136010114361d031d :=
    checked (by decide) validData 27 0x5be9b69be96df4b4b7515ba8b7f4fc8dc8dc936e46e44a5b9175f4b6b5b922dc916ec2b7305b906fc97b49c89c896df52762720da5be64e44e44b435cd5cc94e60853916d6e48b724dbb0adc836e48a024d010739ef52f36f517304b9065c915e648c2fd4fb4ff4b7ea2a5fe96fd459bf53fd3fd05fa8afd454cfbebb68b98b98b90630b6d4dbe9616fa9b753757752f32f30c2dd538a4b3d4dd416ea095bdb4dccdd45c916e648c2db536ea6ea295ba96d6e49ef56fd6f51679827c834ef51779b7992bcc10fed7ed17fa8aff4bfea29f21f2267e967c913ec2c5fa9f91337e67e61867bd5bcdbcc3de60a7ba8b912dedaee60cdb69ba8b3de62e60f7334b982dcd3097614b9065c8b2e42e48972262d20489020df91b908122d6e49ce3175a75a2bbd3fd2dda8ab76a2bb515ba9d69d99b69d69d98210616bad4c616fa6ea2adba8add456c5fa9baa2b6ea6ea6ea6ba6aa2b5515ad5534b7545b16ea5f6d3ad7b515d91d912fc8b9b6d45be9ba8ab6da8cdba9ba9aa9ab26d4c34b5bb8a56e60b730fd69d6bea8aec8ec8b7a44cdae9aa8ad4938cdae9aa8b17fa7ea2b7d45bea2b7aa6aa8b5545ab8a56a60b530dadccb4bb23b225d926ec897660bb615d906ec8ec939bb20dd91d912ec8ec899bb20d290697e47e49addb1db1e91237644a44a724c657667664a648dd913912f4c9185b91d91d912ec936e45b5b91a91a96e45b7305bb0adc838a722db9229c89c8d4a44ce7db5db45cc5cc5c83185b6a616da9b7d375156dd4d54d2b752db9265c85c8d2a44b724e31f6af6a75a77a77a0adda8b3f6a75a77a76a2adda8b38bb53b714b37660fb57b53b53b225da9d91d90698cdfa97ed4ef4ed4577a76a2bdd25d983176c2cdd98210830841b5da9db8a59bb3057f4ceb5eb51faa2bd23d2466f75f751faa2bd23d2466b7aa7aa8966f4c14bfd7fd3f53f545e99210830841bfd2e6d7e60bf5157d54d54d5496aa2cda983d55d54d54d74d5c56ae28420db36a60b57166d4c108418420dadd4dd4dcc16ea9b7aabaa9aa9ae9ab8ad5c50841b66d4c16ae2cda98210830841b56d551eba6ba6ba6cda982d5456a68a7be9be9ba8b36e60b7515baa2b8842342106ec8ec897644bb24dd982ed857641bb22524e6f4894934bb23b22dd912ecc176c2bb20dd926f4898bb23b245d926ed857660bb20de912ec894894a49cdd91d912ec8b7649bb20dd982ed857641bb24de91315a562563d60deb2232a532533d30de9a230a722723f23f2453926d4e60a7615ab6a46a47647645b5d25a92694936ba8b5d45a982d5850841b5d252926d6ba8a53052b0adc8b6c4211a10834a49cdaa9aaa2d4c96a49952462d6b753723722322e739fa7e6dfa5e60bfd4c99824c83185fa8add4dcc96b7535b9273d53cc4cc109723481224d852041932249916cc938c5ba939265c916ea6e64a724cb922d6bfd77d3fd3f5159ea338b7537714add4d0445b73041106fc8dc8088b6b72451927367a67a8b35159a8acc932648c5ba939265c910e46b56b (by decide +kernel)
  have p235 : safe 11 sphereTable cfg 0x36010136010102361d031d :=
    safe_split validData 4 (by decide) p233 p234
  have p236 : safe 11 sphereTable cfg 0x3601013601031d361d031d :=
    checked (by decide) validData 23 0x2d74d74f75d74d7538a4af75d74f74cf4cf498bfd33d459ea299c5fa9fa9faa6cd518a52f75d75d74d74d7859bdf75f45af2659c5ea9eb8bd55d5417aa7aa7aa6ea6b62cd4cdcc8c36461ae338bf53f533546294bd775775735725ab273894adf5d74ff5f74f8935b5d466df4d6ce295ba92dd49ec6ec66c66b624e6dd496c66b632d6d6be7baebefba64688daea716be0b73252d5c56c66b5715f19f19f182c8d18b6335ab8ad8c16c618c2088b0441ddd5fd5dd3dd05fe9ab7bcbbe2be20c110608837c45adfa9f92694bd63d64caf75f74f7417fa6fdd3dd05f11af88b5ff53f505297ac7ac1963f75ff5f75ff497fa6adef3ef8af88304418220df116bfeae6a8a52f74f74ff4ff454bf52521eba6ba0b3d3223222d6cf4966a4a5910716ac6ac6c418cb1bba7ba8bde15f1075f4d88b6d7d37d0535d4dd414bde3e615bf1b5d496cc295b106d8916c44c46b622d6d6be7be6be8b7f35b9919a694b5715f19b1a288cb4465b63346d5c57c66c68a232d1196d8c16c668c2088b0441ddd5fd5f5252f597dc92ddd23e2220d1f0a8c894bd615112688935bde3de3de0e7e9afc894bd615eb0b1bbabbebce296fa937d49bc60be20ebe931175d494cc2b5b122d9ba7bc7bc1bf225992296ac2b6235b11ad5858ddf5dd22304ef8a3bfa47a5dfd351f8a8cc949d715ef8eb8a8cc90bd73d72220e6f8837c66c6f19f18298c17c68a6335af5cf5cd7c66be20db19ac8d1885112680934445a232d110608839cf6eb6fb6eb6f83b7c11f3d73d279196c8cb6465f230c7d5dc9d12979ab9aa29fbafbafbe2bdf07eebef8bc8c1e4618febbab9a52f3573505337bafbefbafbe0bdf047cf5cfc56465b232d9196c8c31fd77d74ca56baeba6beebe497ab8a56bdd33d25ef1911918637bc2b2614ac88b9b353353232d699edd3dd4d9e93c8cb5be6461876f96f825dae5ae0979eb9f82cfc126e2b33252c8cb6469b2312305918630b7d77d37d4dbf82d9c5991295ba93d8cd8d36c61b630db182b6ea4f633634db186d8c36c66b63056d64658220dae99e99a9296ac2b220d9106d88d6465b23059186c8936448b224e7b75b5d35c12f35735053b75b75b7c1dbe0f2714bcd492448922447cf5cf5cfc567e0f2714bcd4966a4cf6eb9e899929dae2ee3379196b5c55be246192714999216469859eb9eb9f82c9c564c9959a92c8c16460b35267bf5b753f49dc60af6f8af07bf49dbe096614bbd49efa6ea496615bdd5cd5cd418f232fb1833dc6dc6096335b1a658c10f7577505b183c8cb6c60b624e6d244890244911648cb24418220d912718b7d3fd3e715bea2df516c61b6714add492c65b6305b186d88988d4c49a624e6dd458916c49962462f8cf8c36ea886235ba9b3d490c65b63043106d8c34c4996245ad (by decide +kernel)
  have p237 : safe 11 sphereTable cfg 0x3601013601141d361d031d :=
    checked (by decide) validData 18 0xb7d3f537d3f537f37715bf9bf9b186b6ee2b753632db19631b77162dd4d2b7526256ea6b7525fe9fb2fa9fa82f88b196fa92df4dd9dd4dd416c458cbdd498b7d3763753622db12632d7525baa2d7ea7ee0b75377062dd4ddc16b753764db11b116b186fe9fb1fb065bea4dfd1ff04fe8f9929bee29f715fb1f116f88b1bf73e33e335610cfd4fd267ea7a9296fa6fc9b7e372252ddc10b761627f49f8d3fa49fd1fd15f91297ec2a7e276153b12d6ec8b5012680839cf7ab7ab7e97a93bdc55af72ff2f7257b8ab0afd2fd157a97a9bbd5b8c15c60ae30d6bd492af52fd2f5157a92b48c2ff5fd5fd417ee7ea7ea7c65ac612bf5266fd4ff4ff4fdcfdcf8c37c618cafd497ea095fa92b9f7537d3773753751624563285ba92dd536b7537537537d375142dd4d6ea4b754e2b6bfd3f63f63e22c657ea4bf505ba9baa2d6ea6b763222e735fa9fadfadfe0aff042bdfadfa0ef7177b97b82bdc10967ab7ab7b82bdc10a57e97e8abf49dfa9ee2ef71f704255ea5ea5ea4cd2d7fa9ee3ec19f60cb3d4967ae7e27c1936149b06566a4adfa99a9737fa7ea4bf715fb82cd4c8c166a8b23056cd530cfbabbabbbbb1961eea99771632c216ea997e17624bb0640832ec2c5baa65f85d8920419020cbb0a5d8d8b48122408366a66a5b364d9b2738c5baafaafa9fa8217ea0b753752e2dd514ec4c45ce6dd4dd536ea2c45b754e317ea6ea0846c73ab3a969d414ea0a764e6dd4dd532ec8c5ad (by decide +kernel)
  have p238 : safe 11 sphereTable cfg 0x3601013601021d361d031d :=
    safe_split validData 5 (by decide) p236 p237
  have p239 : safe 11 sphereTable cfg 0x36010136011d1d361d031d :=
    checked (by decide) validData 27 0x5babbaaba9baa2dd519b7505ba833d57d55f55f49c89c934e41d752d296a762760cadafaafe6fcafa6fe0b7e4523ae66e60b7345b9269497714bb8adf8df8dc896e44a5bb0a32fe6fe6e64a4bb8a10b7637646280934041ce6fd4bd4fd537ea9c5ba9add4d6ea6ec9ce7ab7ab7b82bdc17ea7ea6cc3dd5bd5bdc1eea6977042dd532ec2b754f7ab7bb7b8240832ee09020c25d856ea997634bb2316902448106fd4dd440916b764e718bf53b53f52dfa96d6ea8b7546daadaadaada9258db55755b55f52ddaada93b13b065985b15df52efa96ed49f4ef56ccec837648bb20d2976c2bb60e77d4fd415bf52c2ed4ed4b76a0bf52dfa961eeaf6af6a8bb57b53b507daa330f75775057dd51eea5b5ba9ba9ba9ba9be9b913b0699b75152d985ba96dd418f753750629f89f89c89c8d4a7e2722469f89f834e44e46a636f49fc1b664e60a5be9b99314e60a732d398216e48a724d391694ec2a760d01269d854041ce6dd4dd93eea6faefa2fe0f732525d832ee085baa640912ec29020dbaa718bb53b53b5456ed4ed4b6ea76a6ea8bf52daef4ed4976e2bb704210610836ae3ed4ef5ef5d4cd4c14bb33430c2976e285de9de9aa9aa9da9aaa336a52ef4ed4d5494bb714aed4ed4dd4b8867edcef4ef4ed4ed4b6aa8a52edc59bb707da9de9de9da9da96d5514a5db8b3686084234610830841b5babdb9debda9de9da9da96d55176e2a5db8aedc19bb7052edc59bb707ba9bebba9be9da9ba96dd516860b7615334b77166d0c108468c210610836afba9bebbe9bf82d4c94b77143dd4df4df4d5494b76166dd416ee0f7537d37d355252dd856841cdba82d0c11ce317ea7fa7ea4bf715fb8210830841bf52dadd4dd5dd4dd4ddc59b43042106d6ea5b5baa3158423421076f56f4ef41b6ab6a76a0c5da82ec8ec8b7648bb20e6977ab6af6a76a0c5da829b7a4fa0a722723533b7ab6af6a76a0c5d98295890839a5db0a10830841b56976c76c995debdebda9da82ec8ec839a7debda9d927fd4b4f7547de9db1db17ed4ed41fea5842346ed854ac4841cd2ed8508418420dab77a76a7649bb53b23b22e6b7660a5db8aed4ef4ec899b752c211a108d1852ed8ed832c7debdebdabda9da831f6a2bb24d2dd5ef5ed4dd8d0838b752fdabdb82d0910841b52ed8508418420dabefaeba4f55262977a77a6aa6a49a5ba96edcd0c90cd1b4345a186d77a6aa6a49a5ba96108d1a42ed8ed8ed83195bebbe9be82d5494b420dbb0b18a7d3f53fd3f226697ec2a7d2752753529d859df52ffebfabfebfa9fa829d534b5fa9faa217ea5a5fb0bfd4b8b7d775375052dd858addf9de9d99d986976e2bb30529fc9fc9cc94addb9a19219a90cd1b772dbba314ee2bbd3bd3b325daa29d4b77a7664b43452186d4bb715db82d0d14866a752d219a308423421072f56f495894834bbe3b226295934a76153b169f89f897894fc2a52252377c77c77c1a7e15a91296ec5b764629f49fc9f834fa6a532529dc54ea5a770429d934049a762d211a90cd4ec2a420c210739f757753754dbb8216ea6ea9cfba9bb9a186d0c30b754e2dd4b68668420dba9bb26dd939f75777177042dd532ec897e17e15e24bf0a548948dbaa65d916ea8b752ca11a50cd2ec29420c2106dd938c5ad (by decide +kernel)
  have p240 : safe 11 sphereTable cfg 0x3601013601011d361d031d :=
    safe_split validData 5 (by decide) p238 p239
  have p241 : safe 11 sphereTable cfg 0x36010136010101361d031d :=
    safe_split validData 4 (by decide) p235 p240
  have p242 : safe 11 sphereTable cfg 0x360101360101013601031d :=
    safe_split validData 2 (by decide) p232 p241
  have p243 : safe 11 sphereTable cfg 0x360101360101013602141d :=
    checked (by decide) validData 17 0x4bb93b9bba69dcdd938c5bb9bb93b93b0734ec9cdbb9bba65d918b3753f537279fa34dc9e6e8b373370c29dc14ec48c2ce6ddcdd936ee6ee1b774e316b5bba7b9bb9addc19fe9fe2fe0b4bb8b38a12ee4ce6ddcc9cc9c35b764e7fa7f93f8214fe4fe1b53b92cd938c5bb93b265d916ee4ec997645ad6aeabeebe8d5727afa3d5c96ae6ae185138335c59d89cb6a270513a68d8944e5a2615130739b273264d9389306c9d38c4b38b32339cd6ad65dc9dcddd34ee6ec9c62ddc9d932ec8b372564cab22d6cf7177136467b9ab5b773771772160e736ee6ec9a771160d8ba718957156466b9ad9ee96e5ad296ee6ee6ee197f17720415339b773770dbb269fc9dcc1c54b773774dbb06dd939c62ddcddc37fe7eeb8e68e8952ddd14ee0a7e2762041529d839cdbb9bb26ddcd1cd2ec1b774e3167e66e28e2a52392386919348c9cda39a3a651918b5ad9cd9d39c59cd2ce0ce6d9cd9939ce4ce0a673593a71896716645b3933a659d16b5b39b39b38689939b273274c932319ce6ad73dc5dc5d9166e4ae995745ad9ee2ee26e8877356b2ee4ee6ee991646335cd96e5a525 (by decide +kernel)
  have p244 : safe 11 sphereTable cfg 0x36010136010103361d141d :=
    checked (by decide) validData 18 0x2dbcdccd9cdcc36e61a56d9c16ce2de756f56f16b9ab3ab382dcc34adbdbddcdfcdd9cdcc36a571eceede6e66e64ac71aceace0d6717b3a3d9d12b6f3733f33671730da95b6745b38a16ce6e6186f7ab7ab7ab7975bd5bc128eb7ab7835bc50b679ab9ab982d5d6f57716b7835dcbaee297b7bb783dfddfc15f6776704bd9d16dc6dc1b722db30adc911c6b79b7835bc56de09f357317305abaceace0b6745b38256ce8d6f36f06b78adbc16de8a171509925ccb4264cc284134204ce7bbd3cddcddcc16268a57b9c57de7e67ce6261b130d2b7ce2cd77979bb99b982c4d14adf3a6f9c50b6f36f15b99b39b98695b6736714ad9de7e69ce7ce0b130d2b9ce2f6735b39b98616ce0b6636645b90739eef6ef4ef177783dbddbc16b6779f782dbcc7cc4c38b66bbcbbc5bc15de2f6f16f05ad7de6de6cc33ccbccfcd30e7367305bf9b98734e64e64853996d5cf76f7717717053d5cd6ae62e8cdb9ddc5c962e99170429dcbe2e22e0b17458ba2c5c562e9a4a44116264b133134d8906c4939c62f4cf4c36a68b5346d7ae9ae982f4c11def5d35d3046fbcf4c30aee993d7dd4c36a60c6f993982dcd1ba66a68a5775c95c16ae8dd335345256a68a5306d7ab7aafaaf82d8a6e26e17299a94831def5ef06b7ab78314dc4dc2a6e15290635a725f357357306295a565d755755706292b5275f2520daf0b3ee65f5716294c97c94c34be2b534669ccb4ae285082684099cda99a927d4cd4c44119b5305a9a718bd335335336294c94d34a41a524e6d4cd4d32a48c5ad6e66e69e62e6697306736e66e49cf327305399accd38c4b98b922dcc9cd32e68b5adccdccdcc34649cd99999a64c918cf3356b (by decide +kernel)
  have p245 : safe 11 sphereTable cfg 0x36010136010114361d141d :=
    checked (by decide) validData 22 0xb7777f57f77f45bfa236fe0f7737704addc56ee0cff56f57f2fb7a778b7825fcb6dc1ce33fcb6cff4ef56f56f04b78bf971697f2da19eeaeeeee2ee6ec1ce2d2cf714b78b78a5bc12fe597f2cbb8a5dc50ce73fcffc17fe0b7f367b93b82ddcd2b7715bb9bb9b99236ec9ce7fb37b3f97dbcdbd39de9de2dc20488db79ad4fe4fe2fc18d719cff2db3fd3bd9bc9bc9fcb9b6f35a9fcb6867bb3b9bb93b93b88b1238cda54de4de2a6f053f969fcb4ee2867b93b8257fe6feeee6ee0b13262d6ee2b7705bb1b90739c62ebcedc56de8b7f3730d6dfcb6ee2daf5af5b716d79d78211dff5ff05ff82bbfe5df717b79b783ddc56de0f7f37f056dfcb6ee2c5bbba99a98298a772572530d21b5eadeade0c6d7ab7a214dc9d772760cb6bc9b89b831a6f66f26e0c614dc9e5765704b9bd36dff27e0efb8ab6dc6dc6dc1cdbf169d897995c54a720e714de4de4fe5cdb7a29dc54dc4dc1a6e353f1730a7e2d3b0b39b773573530d2dd936deede6de2dc8cc6ddcd5cd5c55831a4adbcdbc10b7f377156dfcb6ee2b764e3175e6be6be6be2b797b9782cdcefcedc56ae884234737cd7c14b2f066cbccdc565e085af92d8f3f3bf3bf159f99fb9f9af99f99f8acdc56a64b3f05b367e08c719b3f056cfdcfcffcf7cd67e8cd9f8235bd7357757337357266d8b3704acdcd5c92daf5b75b705db8374c94c148edfaefaef82977e0db7157ebdebc1f5e0fb715d783efdefdefdefc1f7e0fd32463f6e2bbf0571cfecfe4ee2b53f8397c97c14ae2a5f05abebeebe6ae2b5af8397c97c14ae2a5f05b14ae2a57052b12b1294839cdab9ab26d5c54836ae9c62d6b773773763732473fd3fc5fc1697f1771425dc59ce7b9fb82ddcd6ec9cff4ff27f0429fc9dc56a77159b2718b772764cbb22ddc9d932ec8b5addcdcc9efe7fe6feafe5b7bfa3dfd11b7f07bb91b82546e2a37051b11b128c839cd9b99b26cdc4c8366e9c625dc5d919ee6b56b (by decide +kernel)
  have p246 : safe 11 sphereTable cfg 0x36010136010102361d141d :=
    safe_split validData 4 (by decide) p244 p245
  have p247 : safe 11 sphereTable cfg 0x3601013601011d361d141d :=
    checked (by decide) validData 24 0x2ddcddd3dc5fd3dd5ddddcdd938b525dc52ee08cbb8339b773764e7b93fa7bb3b9bb93b8bb0719b529dc51a77053b82ddcddd36ec9ce316eebee7ee0f77377062ddd14ee0a7e27e5b72762760c69d8b9ee5b76453b829d934a761529d859cdbb9bba6ddcddcd6ee9c62cfdcddcdccfcedccdcfdccdcf0cedccdcb8b37446d1ad9b99b9db9ab9a18211ad8b372c6cdc566e0b372c714b37166cdc19a59b8acdc1b6ebeea7e4fe2b375b73b7053b9690cd1e77677053b833a6e2a69b99b83cdd12e774dab67e76e4ee66e4ee9b56966e2879fbdb9db83fddcddcdccfdcdc9e6e0b370521a631b569e6e2b373373b727f3372569dc51cc31e6ee7ee7ef6ef6e76e0adaba3eddedcedc15f5745219ad4f37179b969e6e28d9b83166e4ee9865fadbadb9db1db0711fb73b60faba314cb7153b829d934ec5a76353ba69d8b4ee6ce6ddcddd16ec9b7f77737717746696ee2b7705bba718b5addd3dd3dc19ee0f7737705addc19ee9ee0cf7067fa7b933dc56cff4f7267b8a5dc5dc169772360d1b11b06b986739ee9ee0cf735fb9bb9a16ee6b77376336446dd939cf74f7067b9b3fd3dc99ee2867fa7b933dc54ee2ee0853b99b964d84d831c5acd938c5bb9bb93b93b0734ec9cdbb9bba65d918b773772d3b265d916b5afbabbab9af9bf9bb92dfcdfcd8c31b7725ab9b186d8c35adbb9296ae2cdab8334b5715ab8375d75d77d7dc9bae28ebbabf9bb935dc51b6afaaf8b55d55c1baebae0d633511963aae2a6abaabaab8355c51956debefae7ae0f777577577630c6b6a7ab8b1eaeebeebeeeeeeeec61a232d69eae2f57353d5c51c5af9eb9bb9ab9ab911a635b52d5c56ae885ab9ab9af9eb9ab9a96ae0b5715aba33186afa6faefa6f8b5fcd68eefa6f8b7dc9afeafe2d7725a99aebaebae0d7735a5abeabe0d5f16efa7b935fc5dc96a6abaabaab8312866fa7bb1b978dcb4cd715ef11f11f0a8d8946c5a5eb0a3eae6ac1c7afbbb93d5c5eee6b563560dab26d88d1b5645b17ae7aebee4ee0b5eba29dc98c36b5aba28fc8dc546e5a372d1b9336ae8a3f237151b968dcb46e4a37066146c9a202e73dbee6ee6ee6e0b230d69dae2bdf3373373230d9186b4bd7166b7ccdcd5cc8c36468ad2b5c57ae987abbab82d5cddcd9b57357042d5ccdd164664618d6d9bee6ee6e6461ad335c5eae6b57337442d5c16ac6ac1b364673dbee6e66e5a76b8bb7d37c1dbe9ce2977b933dc9e6ee6e0f230d7dddd8dd8c11b5b37ccfc19ae66e095af99fa2cfcc9c52b7735acdc99e5f13f072f8b97c4fc164e2979b924fc4dc926e2859ba6166e8b232d9b99106cd939c62ddcddcdbeebc6bc60be3047ddcddc18b77453b829f89d8880b4a7616736ee6ec9b7737f3772632d2ddc56ee09620c6ddd38c67ba71a7182d8c11b77053b931069d939b773774cbb2316b56b (by decide +kernel)
  have p248 : safe 11 sphereTable cfg 0x36010136010101361d141d :=
    safe_split validData 4 (by decide) p246 p247
  have p249 : safe 11 sphereTable cfg 0x360101360101013601141d :=
    safe_split validData 2 (by decide) p243 p248
  have p250 : safe 11 sphereTable cfg 0x360101360101013601021d :=
    safe_split validData 1 (by decide) p242 p249
  have p251 : safe 11 sphereTable cfg 0x3601013601010236031d1d :=
    checked (by decide) validData 23 0xb7737737726bbabbabb92ddd16e89b75042dd1140899770d020b39b7737725ba26bdcbdcbdcbdc9dc99b5bb9ad7ee6ee6cd3b93b929dc9dc92a770d3b8a9dcb4ee5a482229dc32082b7731725ba26dd139c62ddcd5c9b6e76e0bb705fb96ddcd5cdd0d5c99b629dcb6ee8a74274252a1b39b773744dbb9bb9ad5c96ee9c62f5cd5c110d8db77b73b70629dcb6ae8a47352b8611054ae4a57052a2736ae6ae9954462d6b773771772342e736ee6e89a773372d9ba718977174467b9ad6ee6eec6ec6e0a37051b8334689cd9b99ba64d118cf7356b6eeaee6ee6ee087bba2ddd16ee0d7737757737504add410b7445ba0afd0fd085097e88a5435b36e88a144d02265dcb428497724bb8685052ee2ce6bdcbdcddcd6bf74dfba6ddcdeee6ee0b744e7c5cbd5d5dd5412aa0b42c5d3e2ee2e22a0b174c8a8218a772d8b92c5d32288b17448b929dc32282a77158a2718b57357257352a2736ae6ae9954462d5c95132a88b5a5dc9dcddd32688c67b9a5dc4d119ee6ad69 (by decide +kernel)
  have p252 : safe 11 sphereTable cfg 0x3601013601021d36031d1d :=
    checked (by decide) validData 24 0x16f66ce6e66ce5b672ca36e66b7325fd9f39f98f396f91328ef992decd9ddccdcc16ce5947dcc98b7b3673731672db22651b7347b992d6f66f60b673733672ca36e66e60a437ed7ed7ec3bf64bfb3fb0c219f69f64b7b37c3642e618d7b17b57b0ebd92decdec3087bd9bd8316ce756776745b79cf9c16ce6ce2c4b38b38ad2ce18473dd7dcfd07dcd2bf505fa1baa3109f73f415ba229d0d69770dfa13a1a81134089b7425ba2254a044d020b39ef32fb2fb0d7397997396b9cb28c2fecf9df9cfccb9cb094737e67f67ce7ce28d735f65e61af325f9a6fcd34f7337b2e73731672ca30b734db992d6e66ce5b5fd9f3a799f982f9cb28df992fcc16e66ce5b5b99ad90d9116485ce7becbecbecbec35f65f61b56becbec35f66a4339cbfcb9cb08d7d97b92becd5ee1af7252fecfec19fe7fe08df99f99a97e69b3b33b059386ccc964e9ae6becdecd5f64b7b37b3bb38b38211af32f335b9a6dccd4b734d7d97f86bec96f66b7b4cba1241054ce1904162d20889041599999a6c9cb6489ce316e6be6bce5bf305b99b39716e6897b27b04bf8699056f88a044d3a1281054c86a642e736e66e69b733672db9a718bf33730443639cc99cb4e60a7305322736e66e69964462d6bdb3db75b75b3253252d928ac95364a9842d6d38c5b39b396d7b67f67ce7b67b61bf725f3a715b3b33b0d9b86c9c58c5bd9adecd7ce7ce64e8b27462d9cd5b77377375042ddcd4a5b39b38636ce5b6716edafdaf39f39abbce5bf725379c37b6fb67b60bfb35f396fdc94be70e3f6dfedf9cf9cd5fe72dfb9297b67b67f67ee1a5fb9290f2732705938ac9c56ce6b272e3d9cd9c11c7b39b396d9c16ce5b670daf6cd9cd9cb6b5b45ed9f282f6cced18b7b35bd9af9cd9d14ce6a250513a6b6ee6ee46e9a3506694b670c289cb6ce2ddb5db5e70feda31bf6bb6bb6bf64dfb262b9ae1dfb36fb9299b6fee9ce9ce2ad339c37c82f27727162d90d8ce70ef3a738b59cdece8b6edaed86f6cf6c30bdb46f39f282f9d14ce6a6505ad6cd6c18dfb23b05fda29ecd4769b7b451d968d4146a4a5138689c30a244d0226890b44e5a2414120b39edb6db325325442164e1b274d93a6c9cc9d164e8959d99da2cdc94b67359396c9c364e29272d9386c9c564e6489b244e7b6db6db94124e24a2879389282b24e5859386c9d3e4ee4e24a0b274c928212ee76e76e504b28216ce9b6735bcedcedcec36769935042cdc366e4a59396c9d32488b27449396c9c32482b2715922718b6736726735322736ce6ce9964462d9c99132c88b5ab (by decide +kernel)
  have p253 : safe 11 sphereTable cfg 0x36010136011d1d36031d1d :=
    checked (by decide) validData 25 0xb7377357337345b9a336e60b7306bdabdabd92dec10d7f57f37f0423af63f6bf64f64e89b5add410d7757757737444a5d410a4bb865dc3af67e87e87e84a7435a12ee1b7425ba0a54cf377377305adccdf0dd09986281134082ce6fccbccfcd37e69c5b99adccd6e6ee66e6408986739e6de6de66afb1ff0d7a97d8fb8733ea4a421de6de6de6ee69b4bd8bf865ec5ec32ee197525210b734d7d93f869fc34ee4afb2ff0d3f865d09290414820b1ee66f6ef66ee4a4bf8bb923ee65f732cbe8ba9210b5b3ccfccfccd0b7337337b27f0cba1241058c5b9a6dccd6cc822241057e66e660e8b5be1be12dd09608290416738c5f99d99f996fccb6b7345b9a36cd6cd6cc91db35735b35b305df9db923ee66e60b444ee39a56c577ccbbe65bb35b33bb3b73b720414a97661a5d99d99f996b8cef99f982b7e6585d99d996ecc17e65bf32c3dcceedeecedc94bbf3b7247dccd113a8e697b9a3dccb6b7337337337327725a20a99b42dccb6e60c7b99b9831bf6b76bf65db72741529d13b6e1a74274253a0a5be65a6ffaff837dd7dc148ebdabd935ed9ec9d096d772741535dc36e84e8296b9969afeafe4fe086bbabb93b82148d3e13e1a9d094082ce35edddc9d136e82a7bfbbb923ee68f732fb9a314f64f64f61a772529fc9dc91a732d3d93d93b9294e61a734d39969cc14e65b539969f09f0d4e84a041669cc9ccd0b733732742041529cc19bb33b30539a69ccb4e60a732d3982d6e68a732d3e13e1a9d094082ce2dccdf0dd099c4281134082ce6dccdccdccd10d9cfb9bb9bb99b98be0ba131984b9821ee6ee6ee66973042d6e6990444820adcd38c5d99d99d9a2b7667665b733bb3bb3b7252f1c36bbb3bb3b7252f1c36ae2fccfecfecfdc94bc70df996d5bbb3bb3bb0ddb86d1dd1cd1410b474cad5c94b7b37b37b3470dad5c94c5b996dccb68e1bbb34734715a38ad5c968e2a5a386dccb68e8b4735b1088684416ddadd9dd82edc3b767760dfb2ee39e38291136a4735239a5b6eb6e5a536fd6dcedc148ddd9dd9dd82edc94a472471461776f76f6ef6ef6e0ad3edc94fbf7b7246ecceccedc94bb327327335399a91c91c148e9b66b0bb33b33b305618a7b3fb277252ffc9dc91bf32df982fcc9ecfec9dc94a470df982d8a732f39939839cc9cc16a7305399735b7b7bb37b2ddd82ded16ae4a7a39a38236e67666e65b73466d1410b732da3ba38ad1c168e2b4715a386d6e65b4724705a38ad1c568e2b470da3a2d8a4734220b6ed6ecbcf65dbb7bb7b72541529d13b76cf65a5425b1b6e4a82a6db869d0b4e47247047eedeecbef65f7b465b9da3dda257682cb70fbd97ded16a84a7a3871ce65a7b27b27b353d9a9d414aa4a523869ccb48e1a732c291134089a4435239a91050882ce6decdecded16ee1b4715ab9296e6594735a386d1c56e66889b444e7d1c5edd5dd5412aa0a4a386168e9f4774714505a3a65141095b996d1cd6e6994445b9a251cd68e194415a38ad1138c5ad (by decide +kernel)
  have p254 : safe 11 sphereTable cfg 0x3601013601011d36031d1d :=
    safe_split validData 5 (by decide) p252 p253
  have p255 : safe 11 sphereTable cfg 0x3601013601010136031d1d :=
    safe_split validData 4 (by decide) p251 p254
  have p256 : safe 11 sphereTable cfg 0x3601013601010136141d1d :=
    checked (by decide) validData 22 0x5bb9bb8bf8bd8bf865fc3297724bb9339b7737737737746734fe4f64fe1a7f0ca9dc94ee4b773774fbf9bf9bfa616ee4ce718b775f75f73f7042fdc1eee6ee0b77062ddd1bfe4f64fe1dff27f27c4c25fcb4f82a7b3667fc30df75b72772772744e613ee58537dc9dc5dc9dcd4e82cc29afe4f62f64f66ccbf865fc3097f2cbb8bbabb93b93ba612b525dc5dd5dc9dc9dd3094bb92d4c7bbbbb82ddc9dc10e77177053a13a0a59c6736ee6ee9b7737735bba718b3f33b33f0d9f86566e4b3726ddafd9db8fb9239ab66e0a774d238ad5bb75372d34fccfc1a6e4d37247cedcdc9e7e1f3f0f9b92cdcceccfc366e4b3724a18f3b33b079b92cfc3e6e4c5dd93d93b9238a91c56ad9da2cdccdc14a770c32ed2fc3b6e4cbf0edb932ed2fc3f6e4cbf0f3fa72dd2dcb4f774639dcb4f64fe1a77253b9238b37764ee4a77247166ddd18a770d3b9614ee9a4736736ee6ee8b7737737f37725bb92d1052ce6decdecddc34b7f0dbf86ddc96ee9c62d6b774ff4ff05bf9adfc1eee6ee0b77052ddc99fe3f63fe1bfb37b467da7d91d91da6b476084bf8bf91f96b1ce33fc30cff4fb1fb17b17f0e2dec1097f0c2d9ee3ee6ee2ee2ee468596710a4bd8bd865ecd2fe197f0cbb92d9ee2ee6a6737fe5fe7fe9bff4d6dfcd7ee66e5a5fb92ddcd6ee66e64e2afff9ff9fb9bb9af905985bf9addc99ce7f97d97f86fec9ec9ec34fe1b3b2e339fe1867fa7d97d97f869ec9fc39853f8616cf72f73372773372e330a67b929ec9ec34f66a7f0d3f869dc94ee4b59b99b9920b39c62ddcddd9dc9dc19a7706ff93f93f93b93e0ab4f82cc25fd12ee2ee5a4bb9339b773774dbb9bba718b773672d3b93b9320b399773773774e316b5af9ad9af86d7c32b5725ab9375d59cf5c59cd44e5b5725ab8689d3ace2adbd5dd6dd7c3eae497af87d5c98f5775b35f0fab93d5c92c5ef9ed8b38b391396b6b5b45af86d6be8b573573d73672272dad5d1995335cd5c16ae6a42f6cd9cd5c89d344e2adad6d16ae6ae0a5ab861bae9b69be1dd7266f865bae4de75e716b39ad9b69be1fd7266f87f5c9c4ec4e2cdf0f13a78dc99f27727063d9dd9c56c6ebaed9138375c92a27227142f6cf7c38b5b35f0e379c79c57ce0a6735b3a2d46e4a272d138689c89d344e2cc2881344e5ce7c9dc9cc9cc9d164e64e295b39acdc964e5b270c9386164e98593a6c9dc9cc9c88130ce7c9db6c49c49c50ed71371271429dce24e24e285ab9cb9c52ce6b49386164e9b27459b92c9cb64e9b27449396c9cc9d39c62d9c99c79c79c52ce896746732ce6ce6ce9c62d9c99c99d39967167462d6ad65dc9dcddd34ee6ee6ee6ee2ce718b7737725725715b6dc9dc9dc12ee2ee4a74152b9b336e19770c25dc5dc559771572625dcb9cdbb9bba6ddcddd38c59b92b92b92a0b399573573574e316b4bb93b9bba69dccdd38c67b9addc8dc5dc8d059cc9b99b99ba718cf7356b6ee6ee6ee2d77577577377177162142e087bb9bb8312ee2ee29771771525dcb2ee49770cbb86542099772d0b9339b7737715bb9bb98ba2dd059cd7b97b97b8addd362e8b5735ac5d362e8a772c8b92c5cc5d39c62d5c95c75c75c52ae895746732ae6ae6ae9c62d5c95c95d39957157462d6cf71771371374633dcd5ad29 (by decide +kernel)
  have p257 : safe 11 sphereTable cfg 0x3601013601010136021d1d :=
    safe_split validData 2 (by decide) p255 p256
  have p258 : safe 11 sphereTable cfg 0x36010136010101361d1d1d :=
    checked (by decide) validData 22 0x9772773774d3b9bb9bba738c5bb93b8fbafb93b93ba61697744bba3399773773774e3166ee6ea6e66e8b37466cdc166e0e77677053b93b8214ee9a7736736ee6ee9b773774e316b5bb9bba7ba7b8fb9bb8bb91b973884bb92b2ee697736736ee6ee6ee66e8ce73dd3dcbdccdccdd19853b929dcd5a77359ba7189771772773774e316ee4ee997745ad6aeeaeaae6ae8b57466d5c16ae0cd75d75d706bb9bd5dd5c18b5ebaebafb9af5c14ee6b5aba28dc96ae8a3f23f23f05138a546e4b57451b828dd39851026880b9cdeb96b9eba6f5d38b5735ab9ad5dd5cd5c88130ce735db5c4fcb7c49c49d124e59270ca50b3713705215be5fe67e5be5fe4b3f4cab5ce5ce5b674d93a252a77253b93cddcdc4dc126e0859b92b6ee6ee2ee0853b92d6b37337466cdd166e5b373374e718b77377277373b93b9102619cdbb9bba6ddcddd38c5bb93b93ba732ee2ee8c5ad5adbb9bb8bf8b78bf965fcb497714bb8b39b7737737737746734fe4de4fe5a7f2d29dc54ee2b773774fbf9bf9bfa616ee2ce718b775b73b705db82dbcddc589f72dbba36bc9bc6bc5bd135e196f45379b30db727727704bbadb93b9082612ee8a52b9b30965b93b8bb8bb92b9a5dc54a5736612dff27f1ff1ff0cfb8a5fd1984bb8ab3ee5f6f36f07378b78b78619cb717704a5dcb2ee5c6736ee6ee9b7735735bba718b3f35f4df35f05af8234b37159b8b95d95c94ae0a57072b92b92ba619cdab9aba6d5cd5d38c5ad2ee4ee6ee9a773374e319ee6b77377377271b91b91ba619cd9b99ba6cdccdd38c67b9ab5b6776756736745b3a336ce0b670673af3af3835bc5fcbaaeaaeaae0c4ab8a56b6f3af39f39f3a214de2fe5a6f25714bb9655c52b5ad9d1adeade197f2cbb8b5bc87c12fe5a1715284094204cdf38f79f79fb8a52fe3ee2adf386f9c34be4ae2b5a10ce776776705ad9cd9cdbc5fcb42e2a1026736ce8b6704314209a1026737ce5ce7ce9be74e2d9cd6ce6b677673672104c339aef2ef2ef15b79ad5fe4fe4fe2b56bbd3bdbbc5bc45d1085ab9ad5ee5ee5ee62e9a52b9ad2a772d3b97c5dc5c45c122e0853b96c5c562e4a4b39cf9cf9cd0b6731f317162d9910448812c7cc5cc5c92b1f31f158b8ac40962e4ce718be73df3d73d724ad6ce8b6746efaebaef8ab9eb9eb9292bd736f39692ba73a72dd382f9cb7ce585af9abbb39ab9ad5c1495b3831ece6ce0c6efaafaaf831ebe8a5f25f25f0e61cfe4fe0aeebaabaab831eae8a572572174d212a104d081339b6736736735736736be6ae220495b3a718b5f35f15ab9ab8a56ae6b57252f92b92b9254be4be2a5715281295c99cdab9aba6d5cd5d38c5ad6ee6ee6ee597f17721024b39b773372dbb9bb9bba2cdcb9cd3f93b88812566e66e9ce316ee4ee2ee4ee6ce65dcddcddd38c5bb93b93ba732ee2ee8c5ad6eeaee6ee6ee087bba2ddd16ee097f17f14bb8a8c092ee4ce6cdccdd366e66e9c633dcd5ad29 (by decide +kernel)
  have p259 : safe 11 sphereTable cfg 0x3601013601010136011d1d :=
    safe_split validData 2 (by decide) p257 p258
  have p260 : safe 11 sphereTable cfg 0x360101360101013601011d :=
    safe_split validData 1 (by decide) p250 p259
  have p261 : safe 11 sphereTable cfg 0x3601013601010136010101 :=
    safe_split validData 0 (by decide) p231 p260
  have p262 : safe 11 sphereTable cfg 0x1013601010136010101 :=
    safe_split validData 10 (by decide) p210 p261
  have p263 : safe 11 sphereTable cfg 0x36013601010136010101 :=
    checked (by decide) validData 2 0x1cabf5 (by decide +kernel)
  have p264 : safe 11 sphereTable cfg 0x13601010136010101 :=
    safe_split validData 9 (by decide) p262 p263
  have p265 : safe 11 sphereTable cfg 0x363601010136010101 :=
    checked (by decide) validData 2 0x1cdff3 (by decide +kernel)
  have p266 : safe 11 sphereTable cfg 0x3601010136010101 :=
    safe_split validData 8 (by decide) p264 p265
  have p267 : safe 11 sphereTable cfg 0x1010136010101 :=
    safe_split validData 7 (by decide) p209 p266
  have p268 : safe 11 sphereTable cfg 0x36010136010101 :=
    checked (by decide) validData 5 0xe73947eb38e729fd67957ea7fce2f (by decide +kernel)
  have p269 : safe 11 sphereTable cfg 0x10136010101 :=
    safe_split validData 6 (by decide) p267 p268
  have p270 : safe 11 sphereTable cfg 0x360136010101 :=
    checked (by decide) validData 6 0x739c9ff38bf399fe71ce53facf26fd4df9c5ed (by decide +kernel)
  have p271 : safe 11 sphereTable cfg 0x136010101 :=
    safe_split validData 5 (by decide) p269 p270
  have p272 : safe 11 sphereTable cfg 0x3636010101 :=
    checked (by decide) validData 6 0x739c9bf17b7399fe2fce67f9c725fccbf8bdab (by decide +kernel)
  have p273 : safe 11 sphereTable cfg 0x36010101 :=
    safe_split validData 4 (by decide) p271 p272
  have p274 : safe 11 sphereTable cfg 0x10101 :=
    safe_split validData 3 (by decide) p208 p273
  have p275 : safe 11 sphereTable cfg 0x360101 :=
    checked (by decide) validData 9 0x1ce725fbdabce71f7b724fbc9f6ad39ce4df8bdb9ce4ff9c5f9c97f3897ef6af39c9ff38bf3947e71ce47facc7f8bda3fad27 (by decide +kernel)
  have p276 : safe 11 sphereTable cfg 0x101 :=
    safe_split validData 2 (by decide) p274 p275
  have p277 : safe 11 sphereTable cfg 0x3601 :=
    checked (by decide) validData 7 0x73927d69c8feb1fd27ce4bf6af3917ded17d6917ce5 (by decide +kernel)
  have p278 : safe 11 sphereTable cfg 0x1 :=
    safe_split validData 1 (by decide) p276 p277
  have p279 : safe 11 sphereTable cfg 0x36 :=
    checked (by decide) validData 4 0x721f9c3f287e3 (by decide +kernel)
  have p280 : safe 11 sphereTable cfg 0x0 :=
    safe_split validData 0 (by decide) p278 p279
  exact safe_all validData (by decide +kernel) p280

end RingsCheck.Small

theorem OMA.solution : OMA.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1.H1 :=
  CapGeometry.nonpositive_from_check RingsCheck.Small.excludes
