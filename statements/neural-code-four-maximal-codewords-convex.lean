import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homotopy.Contractible

/-!
# Is a neural code with at most four maximal codewords convex when it has no local obstruction and no wheel?

Source: A. Ruys de Perez, L. F. Matusevich and A. Shiu, Wheels, a new criterion for non-convexity of neural codes
https://arxiv.org/abs/2108.04995v2

S. Ahmed et al., Convexity of Neural Codes with Four Maximal Codewords
https://arxiv.org/abs/2510.20323v1
The sufficiency direction of Conjecture 1.1, attributed there to Amzi Jeffs.
The mandatory face test uses Proposition 2.5(2) of Ruys de Perez et al.
We use their original wheel definition, with all three pairs of spokes.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Site draft checked against the cited source.
-/

namespace OMA.S_neural_code_four_maximal_codewords_convex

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

/-- A family of open convex regions realizes this code in some finite dimension. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    Realizes C U ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

/-- The geometric link of a face. A point in the standard simplex belongs
when its support is disjoint from the face and their union is contained
in a single word. This gives the union of precisely the simplices of the link. -/
def linkSpace {n : ℕ} (C : Set (Finset (Fin n))) (σ : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ c ∈ C, σ ⊆ c ∧ ∀ i, x i ≠ 0 → i ∈ c ∧ i ∉ σ}

/-- Every nonempty face with noncontractible link is a codeword. -/
def NoLocalObstruction {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∀ σ : Finset (Fin n), σ.Nonempty → (∃ c ∈ C, σ ⊆ c) →
    ¬ ContractibleSpace (linkSpace C σ) → σ ∈ C

/-- Sufficiency of the two obstruction tests with at most four maximal words. -/
theorem main :
    ∀ (n : ℕ) (C : Set (Finset (Fin n))), ∅ ∈ C →
    {F | IsFacet C F}.ncard ≤ 4 →
    NoLocalObstruction C → (∀ a b c t : Finset (Fin n), ¬ IsWheel C a b c t) →
    IsConvexCode C := by
  sorry

end OMA.S_neural_code_four_maximal_codewords_convex
