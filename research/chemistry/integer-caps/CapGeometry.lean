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

-- Credit: @bigdog69-lab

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

/-- The first angular exclusion implies R2.H1. -/
theorem local_count
    (exclude : ∀ p t : Fin 11 → ℝ,
      (∀ i, 0 ≤ p i ∧ p i < 1774 ∧ -Real.pi < t i ∧ t i ≤ Real.pi) →
      (∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) →
      ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1162 ≤ p (I j))
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1) :
    ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1 ≤ 8*⟪u (I j),e⟫ := by
  have h (i) : -(1/2:ℝ) ≤ ⟪u i,-e⟫ := by
    rw [inner_neg_right]
    linarith only [(hu i).2]
  obtain ⟨p,t,hp,hpair⟩ := toChart (-e) (by rw [norm_neg,norm_from_one he]) u
    (fun i => (hu i).1) (fun i => lt_of_lt_of_le (by norm_num) (h i)) hc
  have small (i) : p i < 1774 := by
    have hq := radial_bound (h i) (hp i).2.2.2
    by_contra! hn
    nlinarith only [hq,hn]
  obtain ⟨I,hI,hb⟩ := exclude p t (fun i => ⟨(hp i).1,small i,(hp i).2.1,(hp i).2.2.1⟩) hpair
  refine ⟨I,hI,?_⟩
  intro j
  by_contra! hn
  have hz : -(1/8:ℝ) ≤ ⟪u (I j),-e⟫ := by
    rw [inner_neg_right]
    linarith only [hn]
  have hq := radial_bound hz (hp (I j)).2.2.2
  nlinarith only [hq,hb j]

end CapGeometry

namespace CapGeometry
open scoped RealInnerProductSpace

theorem covering
    (exclude : ∀ p t : Fin 12 → ℝ,
      (∀ i, 0 ≤ p i ∧ p i < 2269 ∧ -Real.pi < t i ∧ t i ≤ Real.pi) →
      (∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) → False)
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1)
    (y : Space) (h1 : 1 < ⟪y,y⟫) (h2 : 4*⟪y,y⟫ ≤ 7) :
    ⟪y,y⟫ < 2*⟪y,e⟫ ∨ ∃ i, ⟪y,y⟫ < 2*⟪y,u i⟫ := by
  by_contra! outside
  let v : Fin 12 → Space := Fin.cons e u
  have vz : v 0 = e := by simp [v]
  have vs (i : Fin 11) : v i.succ = u i := by simp [v]
  have hv (i) : ⟪v i,v i⟫ = 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rwa [vz]
    rw [vs]
    exact (hu j).1
  have hp (i j) (h : i ≠ j) : 2*⟪v i,v j⟫ ≤ 1 := by
    revert h
    refine Fin.cases ?_ (fun x => ?_) i
    · refine Fin.cases ?_ (fun z => ?_) j
      · exact fun f => (f rfl).elim
      intro _
      rw [vz,vs,real_inner_comm]
      exact (hu z).2
    · refine Fin.cases ?_ (fun z => ?_) j
      · intro _
        rw [vs,vz]
        exact (hu x).2
      intro ne
      rw [vs,vs]
      exact hc x z (fun eq => ne (congrArg Fin.succ eq))
  let w := -(‖y‖⁻¹ • y)
  have hr : 0 < ‖y‖ := by
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith only [h1,norm_nonneg y]
  have hw : ‖w‖ = 1 := by
    rw [show w = -(‖y‖⁻¹ • y) from rfl,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have low (i) : -(1323/2000:ℝ) ≤ ⟪v i,w⟫ := by
    have h : 2*⟪y,v i⟫ ≤ ⟪y,y⟫ := by
      refine Fin.cases ?_ (fun z => ?_) i
      · rw [vz]
        exact outside.1
      rw [vs]
      exact outside.2 z
    change -(1323/2000:ℝ) ≤ ⟪v i,-(‖y‖⁻¹ • y)⟫
    rw [inner_neg_right,real_inner_smul_right,real_inner_comm y (v i),neg_le_neg_iff,
        inv_mul_le_iff₀ hr]
    rw [real_inner_self_eq_norm_sq] at h h2
    have ht : ‖y‖ ≤ 1323/1000 := by nlinarith only [h2]
    linarith only [h,mul_le_mul_of_nonneg_left ht hr.le]
  obtain ⟨p,t,hp',hpairs⟩ := toChart w hw v hv
    (fun i => lt_of_lt_of_le (by norm_num) (low i)) hp
  have small (i) : p i < 2269 := by
    have hq := radial_bound (low i) (hp' i).2.2.2
    by_contra! hn
    nlinarith only [hq,hn]
  exact exclude p t (fun i => ⟨(hp' i).1,small i,(hp' i).2.1,(hp' i).2.2.1⟩) hpairs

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

/-- The first finite exclusion implies the four large inner products. -/
theorem finite_count
    (noCode : ∀ x a : Fin 11 → ℕ, fits 1774 x a →
      ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1162 ≤ x (I j))
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1) :
    ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1 ≤ 8*⟪u (I j),e⟫ := by
  refine local_count ?_ e u he hu hc
  intro p t h hs
  obtain ⟨I,hI,hJ⟩ := noCode _ _ (round_fits (maximum := 1774) p t (by simpa using h) hs)
  refine ⟨I,hI,fun j => ?_⟩
  apply le_trans _ (Nat.floor_le (h (I j)).1)
  exact_mod_cast hJ j

/-- The second finite exclusion implies the open ball covering of the annulus. -/
theorem finite_cover
    (noCode : ∀ x a : Fin 12 → ℕ, fits 2269 x a → False)
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1)
    (y : Space) (h1 : 1 < ⟪y,y⟫) (h2 : 4*⟪y,y⟫ ≤ 7) :
    ⟪y,y⟫ < 2*⟪y,e⟫ ∨ ∃ i, ⟪y,y⟫ < 2*⟪y,u i⟫ := by
  refine covering ?_ e u he hu hc y h1 h2
  intro p t h hs
  exact noCode _ _ (round_fits (maximum := 2269) p t (by simpa using h) hs)

end CapGeometry
