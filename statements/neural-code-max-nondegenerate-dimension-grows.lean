import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# Does one more neuron always allow a code of larger non-degenerate embedding dimension?

Source: R. Amzi Jeffs, Open, Closed, and Non-Degenerate Embedding Dimensions of Neural Codes
https://arxiv.org/abs/2111.01010v2

Question 6.1 and Conjecture 6.2, non-degenerate case, Definitions 1.1–1.6.
This is the site's version for n ≥ 2. The first two positive neuron counts
have the same maximum. For fixed n there are finitely many codes and the
code containing just the empty word has a finite realization. Thus the
maximum of the finite minima exists. It increases exactly when every finite
minimum at n is exceeded by some finite minimum at n + 1.
We use the open version of Definition 1.5 and check the closures as well.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Site draft checked against the cited source.
-/

namespace OMA.S_neural_code_max_nondegenerate_dimension_grows

/-- The exact membership patterns of the regions, including that of a point
outside all regions when the empty word belongs to the code. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- Existence of a non-degenerate convex realization in dimension `d`. -/
def RealizableIn {n : ℕ} (C : Set (Finset (Fin n))) (d : ℕ) : Prop :=
  ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)),
    Realizes C U ∧ Realizes C (fun i => closure (U i)) ∧
    ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

/-- Strict growth of the maximum finite non-degenerate embedding dimension from n = 2 onward. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C →
    ∀ d : ℕ, IsLeast {k | RealizableIn C k} d →
    ∃ (D : Set (Finset (Fin (n + 1)))) (e : ℕ),
      ∅ ∈ D ∧ d < e ∧ IsLeast {k | RealizableIn D k} e := by
  sorry

end OMA.S_neural_code_max_nondegenerate_dimension_grows
