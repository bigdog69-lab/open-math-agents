import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# If a neural code has a wheel, does it have one whose rim is an intersection of maximal codewords?

Source: A. Ruys de Perez, L. F. Matusevich and A. Shiu, Wheels, a new criterion for non-convexity of neural codes
https://arxiv.org/abs/2108.04995v2

Conjecture 5.10(ii), Assumption 2.1 and Definitions 2.4 and 3.1.
The second wheel can be different. Its rim must be the intersection of
at least two distinct facets.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Site draft checked against the cited source.
-/

namespace OMA.S_neural_code_wheel_bubbles_up

/-- The exact membership patterns of the regions, including that of a point
outside all regions when the empty word belongs to the code. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The intersection of the regions indexed by a subset of neurons.
The empty intersection is the whole space. -/
def region {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i ∈ σ, x ∈ U i}

/-- Conditions W(i), W(ii) and W(iii) of Definition 3.1 of Ruys de Perez et al.
The segment condition is conditional on convexity of four particular intersections. -/
def IsWheelOf {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (a b c t : Finset (Fin n)) : Prop :=
  let A := region U a
  let B := region U b
  let D := region U c
  let T := region U t
  let core := A ∩ B ∩ D
  (A ∩ B = core ∧ A ∩ D = core ∧ B ∩ D = core ∧ core.Nonempty) ∧
  core ∩ T = ∅ ∧
  (Convex ℝ T → Convex ℝ (A ∩ T) → Convex ℝ (B ∩ T) → Convex ℝ (D ∩ T) →
    ∃ x ∈ A ∩ T, ∃ y ∈ D ∩ T, (segment ℝ x y ∩ (B ∩ T)).Nonempty)

/-- A wheel of the code must work for every realization by open sets.
The realization itself need not be convex. -/
def IsWheel {n : ℕ} (C : Set (Finset (Fin n))) (a b c t : Finset (Fin n)) : Prop :=
  ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsOpen (U i)) → Realizes C U → IsWheelOf U a b c t

/-- A facet of the neural complex is an inclusion-maximal word of the code. -/
def IsFacet {n : ℕ} (C : Set (Finset (Fin n))) (F : Finset (Fin n)) : Prop :=
  F ∈ C ∧ ∀ c ∈ C, F ⊆ c → c = F

/-- Membership in the rim is equivalent to membership in every selected facet. -/
def IsMaxIntersection {n : ℕ} (C : Set (Finset (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Finset (Fin n)), 2 ≤ S.card ∧ (∀ F ∈ S, IsFacet C F) ∧
    ∀ j, j ∈ t ↔ ∀ F ∈ S, j ∈ F

/-- A code admitting a wheel admits one with a max-intersection rim. -/
theorem main :
    ∀ (n : ℕ) (C : Set (Finset (Fin n))), ∅ ∈ C →
    (∃ a b c t : Finset (Fin n), IsWheel C a b c t) →
    ∃ a b c t : Finset (Fin n), IsWheel C a b c t ∧ IsMaxIntersection C t := by
  sorry

end OMA.S_neural_code_wheel_bubbles_up
