import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Computability.RE

/-!
# Is there an algorithm that decides whether a neural code is convex?

Source: A. Kunin, C. Lienkaemper and Z. Rosen, Oriented Matroids and Combinatorial Neural Codes
https://arxiv.org/abs/2002.03542v2

Section 4.3 asks about decidability. This is the site version with the empty
word required. Under that convention the stimulus space in the definition
of open convexity may be enlarged to the whole Euclidean space, since the
only extra word this can introduce is the empty one.

Inputs are a neuron count and a finite list of finite lists of indices.
Repeated entries do not change a subset. An out-of-range index is ignored.
Every finite code containing the empty word can be encoded by enumerating
its words with indices starting at zero.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Site draft checked against the cited source.
-/

namespace OMA.S_neural_code_convexity_decidable

/-- The exact membership patterns of the regions, including that of a point
outside all regions when the empty word belongs to the code. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- A family of open convex regions realizes this code in some finite dimension. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    Realizes C U ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

/-- The total interpretation of a finite input as a code. -/
def codeOf (n : ℕ) (words : List (List ℕ)) : Set (Finset (Fin n)) :=
  {σ | σ = ∅ ∨ ∃ w ∈ words, σ = Finset.univ.filter (fun i : Fin n => i.val ∈ w)}

/-- One decision predicate for all finite neuron counts and codes. -/
theorem main :
    ComputablePred (fun p : ℕ × List (List ℕ) => IsConvexCode (codeOf p.1 p.2)) := by
  sorry

end OMA.S_neural_code_convexity_decidable
