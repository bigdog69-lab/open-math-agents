import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# Is there a neural code that needs more dimensions than it has neurons, with closed convex regions?

Source: R. Amzi Jeffs, Open, Closed, and Non-Degenerate Embedding Dimensions of Neural Codes
https://arxiv.org/abs/2111.01010v2

Conjecture 6.4. The convention following Definition 1.1 includes the empty
word. An actual least dimension, as in Definitions 1.2 and 1.6, rules out
both infinite embedding dimension and realizations in dimension at most n.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Site draft checked against the cited source.
-/

namespace OMA.S_neural_code_closed_dimension_exceeds_neurons

/-- The exact membership patterns of the regions, including that of a point
outside all regions when the empty word belongs to the code. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- Existence of a closed convex realization in dimension `d`. -/
def RealizableIn {n : ℕ} (C : Set (Finset (Fin n))) (d : ℕ) : Prop :=
  ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)),
    Realizes C U ∧ ∀ i, IsClosed (U i) ∧ Convex ℝ (U i)

/-- Does some code have finite closed embedding dimension strictly above its neuron count? -/
theorem main :
    ∃ (n : ℕ) (C : Set (Finset (Fin n))) (d : ℕ),
      ∅ ∈ C ∧ n < d ∧ IsLeast {k | RealizableIn C k} d := by
  sorry

end OMA.S_neural_code_closed_dimension_exceeds_neurons
