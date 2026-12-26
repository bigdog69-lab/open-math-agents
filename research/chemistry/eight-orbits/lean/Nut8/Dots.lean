import Nut8.Line
import Nut8.Check
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integer witnesses for the terminal matrices

For a symmetric matrix with a full-support kernel line, B y cannot
be supported at a single vertex. If B y vanishes, y itself has either
zero or eight zero entries.
-/
namespace EightOrbits
open Finset Check
noncomputable section

def dot (B : Table) (y : I → ℝ) (i : I) : ℝ :=
  ∑ j, (B i j : ℝ) * y j

theorem perpendicular {B : Table} (a : Admissible B)
    {w : I → ℝ} (h0 : Null B w) (y : I → ℝ) :
    ∑ i, w i * dot B y i = 0 := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  calc
    _ = (∑ i, (B j i : ℝ) * w i) * y j := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [a.symm j i]; ring
    _ = 0 := by rw [h0, zero_mul]

def misses (B : Table) (y : I → ℝ) : Finset I :=
  univ.filter fun i => dot B y i ≠ 0

def zeros (y : I → ℝ) : Finset I := univ.filter fun i => y i = 0

theorem no_single_miss {B : Table} (a : Admissible B) (y : I → ℝ) :
    #(misses B y) ≠ 1 := by
  intro h
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  obtain ⟨w,hw,h0,_⟩ := a.line
  have he := perpendicular a h0 y
  have hne : dot B y i ≠ 0 := (mem_filter.mp (show i ∈ misses B y by simp [hi])).2
  rw [sum_eq_single i] at he
  · exact (mul_ne_zero (hw i) hne) he
  · intro j _ hj
    have hz : dot B y j = 0 := by
      by_contra hn
      have hm : j ∈ misses B y := mem_filter.mpr ⟨mem_univ _, hn⟩
      exact hj (by simpa [hi] using hm)
    rw [hz,mul_zero]
  · simp

theorem no_partial {B : Table} (a : Admissible B) (y : I → ℝ)
    (h : #(misses B y) = 0) : #(zeros y) = 0 ∨ #(zeros y) = 8 := by
  have hk : Null B y := by
    intro i
    by_contra hi
    have hm : i ∈ misses B y := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp [card_eq_zero.mp h] at hm
  obtain ⟨w,hw,_,hu⟩ := a.line
  obtain ⟨c,hc⟩ := hu y hk
  by_cases hz : c = 0
  · right
    have hU : zeros y = univ := by ext i; simp [zeros, hc, hz]
    simp [hU,I]
  · left
    have hE : zeros y = ∅ := by ext i; simp [zeros,hc, hz, hw]
    simp [hE]

theorem plus8_eq (f : ℕ → ℕ) : plus8 f = ∑ i : I, f i.val := by
  simp [I, Fin.sum_univ_succ, plus8, Nat.add_assoc]

def decoded (d : ℕ) (j : I) : ℝ := (getV d j.val : ℝ) - 256

def Represents (b : ℕ) (B : Table) : Prop :=
  ∀ i j : I, (getB b i.val j.val : ℤ) = B i j + 2

theorem eq_iff (b d : ℕ) {B : Table} (hb : Represents b B) (i : I) :
    (plus8 (fun j => Nat.mul (getB b i.val j) (getV d j)) + 4096 =
      256 * plus8 (getB b i.val) + 2 * plus8 (getV d)) ↔
      dot B (decoded d) i = 0 := by
  simp only [plus8_eq, Nat.mul_eq]
  rw [← Nat.cast_inj (R := ℝ)]
  push_cast
  rw [← sub_eq_zero]
  suffices ((∑ j : I, (getB b i.val j.val : ℝ) * (getV d j.val : ℝ)) + 4096 -
      (256 * ∑ j : I, (getB b i.val j.val : ℝ) + 2 * ∑ j : I, (getV d j.val : ℝ))) =
      dot B (decoded d) i by rw [this]
  have h4 : (4096 : ℝ) = ∑ _ : I, (512 : ℝ) := by norm_num [I]
  rw [h4, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : (getB b i.val j.val : ℝ) = (B i j : ℝ) + 2 := by exact_mod_cast hb i j
  unfold decoded
  rw [he]
  ring

theorem count_misses (b d : ℕ) {B : Table} (hb : Represents b B) :
    plus8 (miss b d) = #(misses B (decoded d)) := by
  rw [plus8_eq, misses, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have he := eq_iff b d hb i
  simp only [miss, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at *
  by_cases h : dot B (decoded d) i = 0
  · simp [he.mpr h, h]
  · simp [mt he.mp h, h]

theorem count_zero (d : ℕ) :
    plus8 (fun j => if Nat.beq (getV d j) 256 then 1 else 0) = #(zeros (decoded d)) := by
  rw [plus8_eq, zeros, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have he : decoded d i = 0 ↔ getV d i.val = 256 := by
    rw [decoded,sub_eq_zero]
    norm_cast
  simp [Nat.beq_eq,he]

/-- A passing certificate is incompatible with an admissible matrix. -/
theorem reject (b d : ℕ) {B : Table} (a : Admissible B) (hb : Represents b B) :
    valid b d = false := by
  unfold valid
  simp only [count_misses b d hb, count_zero]
  simp only [Nat.beq_eq,
    no_single_miss a, if_false]
  split
  · next h =>
      rcases no_partial a (decoded d) h with hz|hz <;> rw [hz] <;> decide
  · rfl

end
end EightOrbits
