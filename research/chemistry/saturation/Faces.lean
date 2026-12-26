import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic

/-! # Local charges on matching patterns
Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
The discharging argument is based on Andova, Kardoš and Škrekovski, arXiv 1405.2197.
We retain the exact defect instead of bounding it at the end.
-/

namespace Dimer
inductive Letter | w | x | l | r deriving DecidableEq, Repr
open Letter

def val (p : Bool) : ℤ := if p then 1 else 0
def ok (a b : Letter) : Bool := ((a == r) == (b == l)) && !((a == w) && (b == w))
def paid (a b c : Letter) : Bool := b == w && (a == x || c == x)
def unit (a b c : Letter) : ℤ := val (b == x) - val (paid a b c)
def cost5 (a b c d e : Letter) : ℤ :=
  unit e a b + unit a b c + unit b c d + unit c d e + unit d e a
def cost6 (a b c d e f : Letter) : ℤ :=
  unit f a b + unit a b c + unit b c d + unit c d e + unit d e f + unit e f a

def every (p : Letter → Bool) := p w && p x && p l && p r
theorem every_use {p : Letter → Bool} (h : every p) (t : Letter) : p t := by
  simp only [every, Bool.and_eq_true] at h
  cases t
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem table5 : every fun a => every fun b => every fun c => every fun d =>
    every fun e => !(ok a b && ok b c && ok c d && ok d e && ok e a) ||
      decide (-1 ≤ cost5 a b c d e ∧ cost5 a b c d e ≤ 5) := by
  decide +kernel

private theorem table6 : every fun a => every fun b => every fun c => every fun d =>
    every fun e => every fun f =>
    !(ok a b && ok b c && ok c d && ok d e && ok e f && ok f a) ||
      decide (0 ≤ cost6 a b c d e f ∧ cost6 a b c d e f ≤ 6) := by
  decide +kernel

theorem bounds5 {a b c d e : Letter} (h1 : ok a b) (h2 : ok b c) (h3 : ok c d)
    (h4 : ok d e) (h5 : ok e a) :
    -1 ≤ cost5 a b c d e ∧ cost5 a b c d e ≤ 5 := by
  have h := every_use (every_use (every_use (every_use (every_use table5 a) b) c) d) e
  simpa only [h1,h2,h3,h4,h5,Bool.and_self,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using h

theorem bounds6 {a b c d e f : Letter} (h1 : ok a b) (h2 : ok b c) (h3 : ok c d)
    (h4 : ok d e) (h5 : ok e f) (h6 : ok f a) :
    0 ≤ cost6 a b c d e f ∧ cost6 a b c d e f ≤ 6 := by
  have h := every_use (every_use (every_use (every_use (every_use (every_use table6 a) b) c) d) e) f
  simpa only [h1,h2,h3,h4,h5,h6,Bool.and_self,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using h

/-! ## Equality cases

A letter is w for an uncovered vertex, x for a vertex matched outward,
and r or l for a vertex matched to its successor or predecessor.
We keep the two orientations separate. Rotate, without reflecting.
-/

def seed : Letter → Letter → Letter → Letter → Letter → Letter → Bool
  | r,l,r,l,r,l
  | w,r,l,r,l,x
  | w,x,r,l,r,l
  | w,r,l,w,r,l
  | w,r,l,w,x,x
  | w,x,w,r,l,x
  | w,x,w,x,r,l
  | w,x,w,x,w,x => true
  | _,_,_,_,_,_ => false

def tile (a b c d e f : Letter) : Bool :=
  seed a b c d e f || seed b c d e f a || seed c d e f a b ||
  seed d e f a b c || seed e f a b c d || seed f a b c d e

def min5 (a b c d e : Letter) : Bool :=
  let p := fun u v s t z =>
    u == w && v == x && s == w && t == r && z == l
  p a b c d e || p b c d e a || p c d e a b || p d e a b c || p e a b c d

def admissible (a b c d e f : Letter) : Bool :=
  ok a b && ok b c && ok c d && ok d e && ok e f && ok f a

def crossing (a b c d e f : Letter) : Bool :=
  a == w && b == r && c == l && d == w && e == r && f == l

private theorem pent_table : every fun a => every fun b => every fun c =>
    every fun d => every fun e =>
    min5 a b c d e == (ok a b && ok b c && ok c d && ok d e && ok e a &&
      decide (cost5 a b c d e = -1)) := by
  decide +kernel

private theorem hex_table : every fun a => every fun b => every fun c => every fun d =>
    every fun e => every fun f =>
      (tile a b c d e f == (admissible a b c d e f && decide (cost6 a b c d e f = 0))) &&
      (crossing a b c d e f == (tile a b c d e f && (a == w) && !(paid f a b))) := by
  decide +kernel

theorem pent_equality (a b c d e : Letter) :
    min5 a b c d e = true ↔
      (ok a b && ok b c && ok c d && ok d e && ok e a) = true ∧ cost5 a b c d e = -1 := by
  have h := every_use (every_use (every_use (every_use (every_use pent_table a) b) c) d) e
  rw [beq_iff_eq.mp h,Bool.and_eq_true,decide_eq_true_eq]

theorem eight_rotations (a b c d e f : Letter) :
    tile a b c d e f = true ↔ admissible a b c d e f = true ∧ cost6 a b c d e f = 0 := by
  have h := every_use (every_use (every_use (every_use (every_use (every_use hex_table a) b) c) d) e) f
  rw [Bool.and_eq_true] at h
  rw [beq_iff_eq.mp h.1,Bool.and_eq_true,decide_eq_true_eq]

/-- At an uncovered site that receives nothing on a zero-cost hexagon, the opposite site
is also uncovered. The other four vertices form two internal matched pairs. -/
theorem unpaid_crossing (a b c d e f : Letter) :
    (a = w ∧ b = r ∧ c = l ∧ d = w ∧ e = r ∧ f = l) ↔
      tile a b c d e f = true ∧ a = w ∧ paid f a b = false := by
  have h := every_use (every_use (every_use (every_use (every_use (every_use hex_table a) b) c) d) e) f
  rw [Bool.and_eq_true] at h
  have p := beq_iff_eq.mp h.2
  have z := congrArg (fun u => u = true) p
  simpa [crossing,and_assoc] using (iff_of_eq z)

end Dimer
