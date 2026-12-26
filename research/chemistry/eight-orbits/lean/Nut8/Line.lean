import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Full-support kernel lines

Signed-quotient argument for Bašić and Damnjanović, arXiv:2411.16904,
Conjecture 16. Credit: @bigdog69-lab with OpenAI Codex (GPT-6).

The condition on the real kernel is stated directly as existence of a
nowhere-zero vector w spanning the solutions of the row equations.
-/
namespace EightOrbits
open Finset

abbrev I := Fin 8
abbrev Table := I → I → ℤ

def KernelLine {V : Type} (K : (V → ℝ) → Prop) : Prop :=
  ∃ w, (∀ v, w v ≠ 0) ∧ K w ∧ ∀ y, K y → ∃ c : ℝ, ∀ v, y v = c * w v

def Null (B : Table) (y : I → ℝ) : Prop :=
  ∀ i, ∑ j, (B i j : ℝ) * y j = 0

/-- Singleton diagonals have been normalized to +1. -/
structure Admissible (B : Table) : Prop where
  symm : ∀ i j, B i j = B j i
  rows : ∀ i, ∑ j, (B i j).natAbs = 3
  bound : ∀ i j, (B i j).natAbs ≤ 2
  diag : ∀ i, B i i ≠ -1
  line : KernelLine (Null B)

theorem KernelLine.negate {B : Table} (h : KernelLine (Null B)) :
    KernelLine (Null (fun i j => -B i j)) := by
  suffices Null (fun i j => -B i j) = Null B by rw [this]; exact h
  funext y
  simp [Null, neg_mul, sum_neg_distrib]

/-- A proper nonempty block cannot be isolated. Restrict w to this
block and extend it by zero to get a second kernel vector. -/
theorem crosses {B : Table} (symm : ∀ i j, B i j = B j i)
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

end EightOrbits
