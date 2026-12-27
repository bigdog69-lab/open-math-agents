import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# Is a neural code that splits into two convex parts always convex?

Source: A. Ruys de Perez, L. F. Matusevich and A. Shiu, Wheels, a new criterion for non-convexity of neural codes
https://arxiv.org/abs/2108.04995v2

Section 2, Definition 6.4 and the question in Section 6.3 preceding
Theorem 6.6. This asks for sufficiency at arbitrary n. Restricting by
intersection leaves unused indices in the base set. Their regions must be
empty in any realization, so they can equivalently be deleted.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Site draft checked against the cited source.
-/

namespace OMA.S_neural_code_decomposable_convexity

/-- The exact membership patterns of the regions, including that of a point
outside all regions when the empty word belongs to the code. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- A realization by open convex regions in some finite dimension. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    Realizes C U ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

/-- Retain the neurons in `χ` in each word, even when this leaves the empty word. -/
def restrict {n : ℕ} (C : Set (Finset (Fin n))) (χ : Finset (Fin n)) : Set (Finset (Fin n)) :=
  {σ | ∃ c ∈ C, σ = c ∩ χ}

/-- If both the embedded code and the ambient code are convex, is the whole code convex? -/
theorem main :
    ∀ (n : ℕ) (C : Set (Finset (Fin n))), ∅ ∈ C →
    ∀ φ ψ : Finset (Fin n), φ.Nonempty → φ ≠ Finset.univ → ψ ≠ Finset.univ →
    Disjoint φ ψ → ψ ∈ C →
    (∀ c ∈ C, (c ∩ φ).Nonempty → ∃ e ⊆ φ, c = e ∪ ψ) →
    IsConvexCode (restrict C φ) → IsConvexCode (restrict C φᶜ) →
    IsConvexCode C := by
  sorry

end OMA.S_neural_code_decomposable_convexity
