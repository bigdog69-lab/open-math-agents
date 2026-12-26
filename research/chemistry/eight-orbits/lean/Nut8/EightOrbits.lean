import Nut8.Nonexistence
import Nut8.Adjacency

/-!
# Bašić and Damnjanović, Conjecture 16

This is a theorem about arbitrary finite SimpleGraphs in Mathlib. The
conditions on g say its cycles are eight sets of size m. Rank is that
of the ordinary adjacency matrix. A full-support null vector together
with rank |V| - 1 would make the graph a nut graph.

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-/

namespace EightOrbits
open SimpleGraph Matrix Function

variable {V : Type} [Fintype V] {m : ℕ} [NeZero m] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem no_line (g : G ≃g G) (card : Fintype.card V = 8*m)
    (cycles : ∀ v, minimalPeriod g v = m) (cubic : ∀ v, G.degree v = 3) :
    ¬ KernelLine (AdjNull G) := by
  obtain ⟨e,he⟩ := cyclic_coordinates G g card cycles
  have hd : ∀ v, (G.comap e).degree v = 3 := fun v => (relabel_degree G e v).trans (cubic _)
  exact fun h => no_cubic_eight (G.comap e) hd he (relabel_line G e h)

/-- No cubic 8-circulant nut graph exists. -/
theorem conjecture16 (g : G ≃g G) (card : Fintype.card V = 8*m)
    (cycles : ∀ v, minimalPeriod g v = m)
    (cubic : ∀ v, G.degree v = 3)
    (rank : (G.adjMatrix ℝ).rank = Fintype.card V - 1) :
    ¬ ∃ w : V → ℝ, (G.adjMatrix ℝ) *ᵥ w = 0 ∧ ∀ v, w v ≠ 0 := by
  rintro ⟨w, h0, hw⟩
  have hp : 0 < Fintype.card V := by rw [card]; exact Nat.mul_pos (by decide) (NeZero.pos m)
  exact no_line G g card cycles cubic (adj_line G hp rank w hw h0)

end EightOrbits
