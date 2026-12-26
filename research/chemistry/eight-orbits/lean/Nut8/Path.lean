import Nut8.Dots
import Nut8.Cover

/-!
# Every successful cover rules out a path to an admissible matrix

Keeping the path separate from the digit calculations allows the
replay and join steps to be checked without reasoning about packing.
-/
namespace EightOrbits.Check

inductive Path : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | last {i j b u c : ℕ} {B : Table} (a : Admissible B) (hb : Represents b B) : Path 0 i j b u c
  | more {n i j b u c : ℕ} (v : ℕ) (hv : v ≤ 4)
      (ha : allowed i j b u c v = true)
      (p : Path n (nextI i j) (nextJ i j) (putB b i j v)
        (putU u i j (magnitude v)) (nextCap i j u c v)) : Path (n+1) i j b u c

theorem advance_eq (n i j b u c v d : ℕ) (h : allowed i j b u c v = true) :
    advance (scan n) i j b u c v d =
      scan n (nextI i j) (nextJ i j) (putB b i j v)
        (putU u i j (magnitude v)) (nextCap i j u c v) d := by
  unfold advance nextI nextJ nextCap
  simp only [h, if_true]
  split <;> rfl

theorem scan_zero (n i j b u c : ℕ) : scan n i j b u c 0 = 0 := by
  induction n generalizing i j b u c with
  | zero => simp [scan]
  | succ n ih =>
    have e (v : ℕ) : advance (scan n) i j b u c v 0 = 0 := by
      by_cases h : allowed i j b u c v = true
      · rw [advance_eq _ _ _ _ _ _ _ _ h, ih]
      · simp [advance, h]
    simp only [scan,e]

theorem advance_zero (n i j b u c v : ℕ) :
    advance (scan n) i j b u c v 0 = 0 := by
  by_cases h : allowed i j b u c v = true
  · rw [advance_eq _ _ _ _ _ _ _ _ h, scan_zero]
  · simp [advance, h]

theorem Path.failure {n i j b u c : ℕ} (p : Path n i j b u c) (d : ℕ) :
    scan n i j b u c d = 0 := by
  induction p generalizing d with
  | last a hb => simp only [scan, reject _ _ a hb, Bool.false_eq_true, if_false]
  | @more n i j b u c v hv ha p ih =>
    have he (x : ℕ) : advance (scan n) i j b u c v x = 0 := by
      rw [advance_eq _ _ _ _ _ _ _ _ ha, ih]
    have hs : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp only [scan, he, advance_zero]

theorem Cover.excludes {n i j b u c : ℕ} (t : Cover n i j b u c) : ¬ Path n i j b u c := by
  induction t with
  | replay d h =>
    intro p
    have hz := p.failure d
    omega
  | join h0 h1 h2 h3 h4 ih0 ih1 ih2 ih3 ih4 =>
    intro p
    cases p with
    | more v hv ha p =>
      have hs : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases hs with rfl|rfl|rfl|rfl|rfl
      · exact ih0 ha p
      · exact ih1 ha p
      · exact ih2 ha p
      · exact ih3 ha p
      · exact ih4 ha p

end EightOrbits.Check
