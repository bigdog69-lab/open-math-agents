import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
/-!
# Full-support kernel lines

Signed-quotient argument for Bašić and Damnjanović, arXiv:2411.16904.
The reduction here works for any nonempty finite set of orbits. Credit: @bigdog69-lab with OpenAI Codex (GPT-6).

The condition on the real kernel is stated directly as existence of a
nowhere-zero vector w spanning the solutions of the row equations.
-/
namespace CubicOrbits
open Finset

abbrev Table (I : Type) := I → I → ℤ

def KernelLine {V : Type} (K : (V → ℝ) → Prop) : Prop :=
  ∃ w, (∀ v, w v ≠ 0) ∧ K w ∧ ∀ y, K y → ∃ c : ℝ, ∀ v, y v = c * w v

variable {I : Type} [Fintype I]

def Null (B : Table I) (y : I → ℝ) : Prop :=
  ∀ i, ∑ j, (B i j : ℝ) * y j = 0

/-- Singleton diagonals have been normalized to +1. -/
structure Admissible (B : Table I) : Prop where
  symm : ∀ i j, B i j = B j i
  rows : ∀ i, ∑ j, (B i j).natAbs = 3
  bound : ∀ i j, (B i j).natAbs ≤ 2
  diag : ∀ i, B i i ≠ -1
  line : KernelLine (Null B)

theorem KernelLine.negate {B : Table I} (h : KernelLine (Null B)) :
    KernelLine (Null (fun i j => -B i j)) := by
  suffices Null (fun i j => -B i j) = Null B by rw [this]; exact h
  funext y
  simp [Null, neg_mul, sum_neg_distrib]

/-- A proper nonempty block cannot be isolated. Restrict w to this
block and extend it by zero to get a second kernel vector. -/
theorem crosses {B : Table I} (symm : ∀ i j, B i j = B j i)
    (line : KernelLine (Null B)) (p : I → Prop)
    (hin : ∃ i, p i) (hout : ∃ i, ¬ p i) :
    ∃ i j, p i ∧ ¬ p j ∧ B i j ≠ 0 := by
  classical
  obtain ⟨w, hw, h0, hu⟩ := line
  obtain ⟨a, ha⟩ := hin
  obtain ⟨b, hb⟩ := hout
  by_contra! h
  let y := fun i => if p i then w i else 0
  have hy : Null B y := by
    intro i
    by_cases hi : p i
    · refine Eq.trans ?_ (h0 i)
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : p j
      · simp [y, hj]
      · simp [h i j hi hj]
    · refine sum_eq_zero fun j _ => ?_
      by_cases hj : p j
      · simp [symm i j, h j i hj hi]
      · simp [y, hj]
  obtain ⟨c, hc⟩ := hu y hy
  have bc : 0 = c * w b := by simpa [y, hb] using hc b
  have cz := (mul_eq_zero.mp bc.symm).resolve_right (hw b)
  exact hw a (by simpa [y, ha, cz] using hc a)

end CubicOrbits

/-!
# Cyclic symmetry of a nut graph

Write the cycles in cyclic coordinates. All translations act on the
kernel line by a common character with values in {1, -1}. The signed
quotient uses this character, without any choice of signs per row.
-/
namespace CubicOrbits
open Finset SimpleGraph
noncomputable section
variable {I : Type} [Fintype I]
variable {m : ℕ} [NeZero m]

abbrev Vert (I : Type) (m : ℕ) := I × ZMod m

def Cyclic (G : SimpleGraph (Vert I m)) : Prop :=
  ∀ (i j : I) (s t r : ZMod m), G.Adj (i,s) (j,t) ↔ G.Adj (i,s+r) (j,t+r)

def GraphNull (G : SimpleGraph (Vert I m)) [DecidableRel G.Adj] (w : Vert I m → ℝ) : Prop :=
  ∀ v, ∑ u ∈ G.neighborFinset v, w u = 0

variable (G : SimpleGraph (Vert I m)) [DecidableRel G.Adj]

def shifts (i j : I) : Finset (ZMod m) := univ.filter fun r => G.Adj (i,0) (j,r)

theorem shifts_degree (i : I) :
    ∑ j, #(shifts G i j) = G.degree (i,0) := by
  have e : G.neighborFinset (i,0) = univ.filter (G.Adj (i,0)) := by ext; simp
  rw [← card_neighborFinset_eq_degree, e, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by rw [shifts, card_eq_sum_ones, sum_filter]

theorem split_row (h : Cyclic G) (w : Vert I m → ℝ) (i : I) (t : ZMod m) :
    ∑ u ∈ G.neighborFinset (i,t), w u =
      ∑ j, ∑ r ∈ shifts G i j, w (j,r+t) := by
  have e : G.neighborFinset (i,t) = univ.filter (G.Adj (i,t)) := by ext; simp
  rw [e, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [shifts, sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun r => ?_
  have ht : G.Adj (i,0) (j,r) ↔ G.Adj (i,t) (j,r+t) := by
    simpa only [zero_add] using h i j 0 r t
  by_cases ha : G.Adj (i,t) (j,r+t) <;> simp [ht, ha]

theorem rotate_preserves (h : Cyclic G) (r : ZMod m)
    {w : Vert I m → ℝ} (hw : GraphNull G w) :
    GraphNull G (fun v => w (v.1, v.2+r)) := by
  rintro ⟨i,t⟩
  rw [split_row G h]
  have e := hw (i,t+r)
  rw [split_row G h] at e
  simpa only [add_assoc] using e

theorem action_sign [Nonempty I] (h : Cyclic G) (w : Vert I m → ℝ) (hw : ∀ v, w v ≠ 0)
    (h0 : GraphNull G w)
    (hu : ∀ y, GraphNull G y → ∃ c : ℝ, ∀ v, y v = c * w v)
    (r : ZMod m) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i t, w (i,t+r) = s * w (i,t) := by
  let o := Classical.arbitrary I
  obtain ⟨c, hc⟩ := hu _ (rotate_preserves G h r h0)
  let f : ZMod m → ℝ := fun t => w (o,t) ^ 2
  have hp : 0 < ∑ t, f t :=
    sum_pos (fun t _ => sq_pos_of_ne_zero (hw (o,t))) univ_nonempty
  have he : c^2 * ∑ t, f t = ∑ t, f t := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun t => ?_
    have ht : w (o,t+r) = c * w (o,t) := hc (o,t)
    simp [f, ht, mul_pow]
  have hc2 : c^2 = (1:ℝ)^2 := mul_right_cancel₀ hp.ne' (by simpa only [one_pow, one_mul] using he)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2 with e|e
  · refine ⟨1, Or.inl rfl, fun i t => ?_⟩
    simpa only [Int.cast_one, e] using hc (i,t)
  · refine ⟨-1, Or.inr rfl, fun i t => ?_⟩
    simpa only [Int.cast_neg, Int.cast_one, e] using hc (i,t)

structure Character (s : ZMod m → ℤ) : Prop where
  sign : ∀ r, s r = 1 ∨ s r = -1
  zero : s 0 = 1
  add : ∀ r t, s (r+t) = s r * s t
  neg : ∀ r, s (-r) = s r

omit [NeZero m] [Fintype I] in
theorem character_of_action [Nonempty I] (w : Vert I m → ℝ) (hw : ∀ v, w v ≠ 0)
    (s : ZMod m → ℤ) (hs : ∀ r, s r = 1 ∨ s r = -1)
    (act : ∀ r i t, w (i,t+r) = s r * w (i,t)) : Character s := by
  let o := Classical.arbitrary I
  have hv (r : ZMod m) : w (o,r) = s r * w (o,0) := by
    simpa only [zero_add] using act r o 0
  have hz : s 0 = 1 := by
    have hr : (s 0 : ℝ) = 1 :=
      mul_right_cancel₀ (hw (o,0)) (by rw [one_mul]; exact (hv 0).symm)
    exact_mod_cast hr
  have ha (r t : ZMod m) : s (r+t) = s r * s t := by
    have hr : (s (r+t) : ℝ) = (s r : ℝ) * s t := by
      apply mul_right_cancel₀ (hw (o,0))
      rw [← hv (r+t), add_comm r t, act, hv t, mul_assoc]
    exact_mod_cast hr
  refine ⟨hs, hz, ha, fun r => ?_⟩
  have e := ha (-r) r
  rw [neg_add_cancel, hz] at e
  rcases hs r with h|h <;> rw [h] at e ⊢ <;> omega

def quot (s : ZMod m → ℤ) : Table I := fun i j => ∑ r ∈ shifts G i j, s r

def extend (s : ZMod m → ℤ) (z : I → ℝ) (v : Vert I m) : ℝ := s v.2 * z v.1

omit [Fintype I] in
theorem shifts_rev (h : Cyclic G) (i j : I) (r : ZMod m) (hr : r ∈ shifts G i j) :
    -r ∈ shifts G j i := by
  have he : G.Adj (j,r) (i,0) := ((mem_filter.mp hr).2).symm
  apply mem_filter.mpr
  exact ⟨mem_univ _, by simpa using (h j i r 0 (-r)).mp he⟩

omit [Fintype I] in
theorem quot_symm (h : Cyclic G) {s : ZMod m → ℤ} (hs : Character s) (i j : I) :
    quot G s i j = quot G s j i := by
  refine sum_bij (fun a _ => -a) (shifts_rev G h i j)
    (fun _ _ _ _ e => neg_injective e) (fun b hb => ?_) (fun a _ => (hs.neg a).symm)
  exact ⟨-b, shifts_rev G h j i b hb, neg_neg b⟩

theorem intertwine (h : Cyclic G) {s : ZMod m → ℤ} (hs : Character s)
    (z : I → ℝ) (i : I) (t : ZMod m) :
    ∑ u ∈ G.neighborFinset (i,t), extend s z u =
      s t * ∑ j, (quot G s i j : ℝ) * z j := by
  rw [split_row G h, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [quot, Int.cast_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [extend, hs.add, Int.cast_mul]
  ring

theorem line_quot [Nonempty I] (h : Cyclic G) (line : KernelLine (GraphNull G)) :
    ∃ s, Character s ∧ KernelLine (Null (quot G s)) := by
  obtain ⟨w, hw, h0, hu⟩ := line
  choose s hs act using action_sign G h w hw h0 hu
  have hS := character_of_action w hw s hs act
  let u := fun i : I => w (i,0)
  have he : extend s u = w := by
    funext v
    exact (show w v = s v.2 * w (v.1,0) by simpa using act v.2 v.1 0).symm
  refine ⟨s, hS, u, fun i => hw (i,0), ?_, ?_⟩
  · intro i
    have e := intertwine G h hS u i 0
    rw [he, h0, hS.zero, Int.cast_one, one_mul] at e
    exact e.symm
  · intro z hz
    have hg : GraphNull G (extend s z) := by
      rintro ⟨i,t⟩
      rw [intertwine G h hS, hz, mul_zero]
    obtain ⟨c,hc⟩ := hu _ hg
    exact ⟨c, fun i => by simpa [extend, hS.zero, u] using hc (i,0)⟩

omit [Fintype I] in
/-- In a cyclic group the only possible nonzero self-inverse
residue has value m / 2. -/
theorem single_diag (h : Cyclic G) (s : ZMod m → ℤ) (i : I)
    (e : #(shifts G i i) = 1) :
    quot G s i i = s ((m / 2 : ℕ) : ZMod m) := by
  obtain ⟨r,hr⟩ := card_eq_one.mp e
  have hmem : r ∈ shifts G i i := by simp [hr]
  have hn : r ≠ 0 := by
    intro he
    subst r
    exact (G.loopless.irrefl (i,0)) (mem_filter.mp hmem).2
  have he : -r = r := by simpa [hr] using shifts_rev G h i i r hmem
  have : NeZero r := ⟨hn⟩
  have hv := ZMod.val_neg_of_ne_zero r
  rw [he] at hv
  have hlt := ZMod.val_lt r
  have hhalf : m / 2 = r.val := by omega
  rw [quot, hr, sum_singleton, hhalf, ZMod.natCast_zmod_val]

end
end CubicOrbits

/-!
# Absolute row weights

A signed sum from a cell loses an even nonnegative amount of its
absolute weight. Losing two units in a cubic row would leave only
one unit, impossible in a matrix killing a nowhere-zero vector.
-/
namespace CubicOrbits
open Finset SimpleGraph
noncomputable section

theorem loss {V : Type} (s : V → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1)
    (T : Finset V) : ∃ k : ℕ, #T = (∑ v ∈ T, s v).natAbs + 2*k := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨k,hk⟩ := ih
    rw [card_insert_of_notMem ha, sum_insert ha]
    by_cases h : (∑ v ∈ T, s v) < 0
    · rcases hs a with h'|h'
      · exact ⟨k+1, by rw [h']; omega⟩
      · exact ⟨k, by rw [h']; omega⟩
    · rcases hs a with h'|h'
      · exact ⟨k, by rw [h']; omega⟩
      · by_cases hz : (∑ v ∈ T, s v) = 0
        · exact ⟨k, by rw [h']; omega⟩
        · exact ⟨k+1, by rw [h']; omega⟩

variable {I : Type} [Fintype I]

theorem no_lone {B : Table I} (line : KernelLine (Null B)) (i j : I)
    (h : ∑ k, (B i k).natAbs = (B i j).natAbs) : B i j = 0 := by
  classical
  obtain ⟨w,hw,h0,_⟩ := line
  have e : ∑ k ∈ univ.erase j, (B i k).natAbs = 0 := by
    have he := sum_erase_add (s := (univ : Finset I)) (fun k => (B i k).natAbs) (mem_univ j)
    omega
  have he : ∑ k, (B i k : ℝ) * w k = (B i j : ℝ) * w j := by
    refine sum_eq_single j ?_ (by simp)
    intro k _ hk
    have hv := single_le_sum (f := fun t => (B i t).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hk, mem_univ _⟩)
    have hz : B i k = 0 := by omega
    simp [hz]
  rw [h0 i] at he
  exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (hw j)

variable {m : ℕ} [NeZero m] (G : SimpleGraph (Vert I m)) [DecidableRel G.Adj]

theorem exact_weight (cubic : ∀ v, G.degree v = 3) {s : ZMod m → ℤ}
    (hs : Character s) (line : KernelLine (Null (quot G s))) (i : I) :
    (∑ j, (quot G s i j).natAbs = 3) ∧
    ∀ j, (quot G s i j).natAbs = #(shifts G i j) := by
  choose k hk using fun j => loss s hs.sign (shifts G i j)
  have he : 3 = (∑ j, (quot G s i j).natAbs) + 2 * ∑ j, k j := by
    rw [← cubic (i,0), ← shifts_degree, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => hk j
  have hz : ∑ j, k j = 0 := by
    by_contra hn
    have ho : ∑ j, (quot G s i j).natAbs = 1 := by omega
    have hall : ∀ j, (quot G s i j).natAbs = 0 := by
      intro j
      have hl := single_le_sum (f := fun t => (quot G s i t).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      by_contra hne
      have ht := no_lone line i j (by omega)
      simp [ht] at hne
    simp [hall] at ho
  refine ⟨by omega, fun j => ?_⟩
  have hj := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)
  change (∑ r ∈ shifts G i j, s r).natAbs = _
  have ht := hk j
  omega

/-- Every cyclic cubic nut graph would give an admissible matrix. -/
theorem reduction [Nonempty I] (cyclic : Cyclic G) (cubic : ∀ v, G.degree v = 3)
    (nut : KernelLine (GraphNull G)) : ∃ B : Table I, Admissible B := by
  obtain ⟨s,hs,line⟩ := line_quot G cyclic nut
  have hq := quot_symm G cyclic hs
  have hw := exact_weight G cubic hs line
  have b (i j : I) : (quot G s i j).natAbs ≤ 2 := by
    have h1 := (hw i).1
    have h2 := single_le_sum (f := fun t => (quot G s i t).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    by_contra h
    have h3 := no_lone line i j (by omega)
    omega
  have hd (i : I) (he : (quot G s i i).natAbs = 1) :
      quot G s i i = s ((m / 2 : ℕ) : ZMod m) :=
    single_diag G cyclic s i ((hw i).2 i |>.symm.trans he)
  rcases hs.sign ((m / 2 : ℕ) : ZMod m) with h|h
  · refine ⟨quot G s, hq, fun i => (hw i).1, b, ?_, line⟩
    intro i he
    have hp := hd i (by omega)
    omega
  · refine ⟨fun i j => -quot G s i j, fun i j => congrArg Neg.neg (hq i j), ?_, ?_, ?_, line.negate⟩
    · intro i
      simpa only [Int.natAbs_neg] using (hw i).1
    · intro i j
      simpa only [Int.natAbs_neg] using b i j
    · intro i he
      have hp := hd i (by omega)
      omega

end
end CubicOrbits
