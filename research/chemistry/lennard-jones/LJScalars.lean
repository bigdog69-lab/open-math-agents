import Std

/-!
Rational checks for the closest-pair half-space argument for the
three-dimensional Lennard-Jones potential, arXiv 2511.15008, equation (12).

These are the constants for the analytic argument. The spatial geometry,
differentiation of the potential and the passage from these exact rational
inequalities to estimates over the reals are separate steps.
-/

namespace LJCut

/-- One sixth of the derivative of the pair potential at a rational radius. -/
def force (r : Rat) := (r ^ 6 - 2) / r ^ 13

/-- At the maximum of force, r^6 is 26/7. Compare sixth powers. -/
theorem peak : (6/13 : Rat)^6 * (7/26)^7 < (1/10)^6 := by decide +kernel

theorem thresholds :
    (131/100 : Rat)^6 > 26/7 ∧
    force (131/100) < 93/1000 ∧ force (7/5) < 7/100 ∧
    force (99/100) < -(11/10) ∧
    (11/10:Rat) * (99/100)^13 < 1 := by decide +kernel

/-- Angular comparison by separate convexity in the two lengths.
The omitted fourth corner equals the second by symmetry. -/
def angular (c r s : Rat) := (r - s)^2 + c*r*s

def corners (c h : Rat) : Prop :=
  angular c 1 1 < (99/100)^2 ∧ angular c 1 h < (99/100)^2 ∧
  angular c h h < (99/100)^2

theorem angularConstants :
    corners (57/100) (131/100) ∧ corners (1/2) (7/5) := by
  unfold corners
  decide +kernel

/-- Upper bounds on squared norms with one exceptional weight t. -/
def pairBound (t c : Rat) := (1+t)^2 - c*t
def tripleBound (t c : Rat) := (2+t)^2 - c*(1+2*t)

theorem normConstants :
    pairBound 1 (57/100) ≤ (186/100)^2 ∧
    tripleBound 1 (57/100) ≤ (27/10)^2 ∧
    pairBound (93/100) (1/2) ≤ (186/100)^2 ∧
    tripleBound (93/100) (1/2) ≤ (27/10)^2 ∧
    (1:Rat) + 7/10 ≤ 186/100 ∧
    (2:Rat) + 7/10 ≤ 27/10 ∧
    (3*(27/10 : Rat)+186/100)/10 = 249/250 ∧
    (249/250 : Rat) < 1 := by decide +kernel

theorem cutSizes (m n : Nat) (hm : 1 ≤ m) (h : m ≤ n) (hn : n + m ≤ 7) :
    m*n ≤ 10 ∨ (m = 3 ∧ n = 4) := by
  have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl|rfl|rfl <;> omega

/-- Remove the edge from 0 to 0, then group the eleven remaining edges
of a three by four cut into three stars of size three and a single pair. -/
def stars : List (List (Nat × Nat)) :=
  [[(0,1),(0,2),(0,3)],[(1,0),(2,0)],[(1,1),(1,2),(1,3)],[(2,1),(2,2),(2,3)]]

theorem regroup :
    stars.map List.length = [3,2,3,3] ∧
    stars.flatten.length = 11 ∧ stars.flatten.Nodup ∧
    (∀ a : Fin 3, ∀ b : Fin 4, (a.val,b.val) ∈ stars.flatten ↔ a.val ≠ 0 ∨ b.val ≠ 0) ∧
    (∀ g ∈ stars, (∀ p ∈ g, ∀ q ∈ g, p.1 = q.1) ∨
                   (∀ p ∈ g, ∀ q ∈ g, p.2 = q.2)) := by
  decide +kernel

end LJCut
