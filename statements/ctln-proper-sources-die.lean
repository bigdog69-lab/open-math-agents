import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Decay of a proper source in a combinatorial threshold-linear network

Source: C. Curto and K. Morrison, Graph rules for recurrent neural network
dynamics, extended version, equations (2) and (5), Open Question 13.
https://arxiv.org/abs/2301.12638v1

This is the site's version for nonnegative starting activity. Question 13
says "regardless of initial conditions". We make no assertion about negative
starting coordinates. There is no nondegeneracy assumption. A trajectory is
tested only on the nonnegative half-line, with a right derivative at zero.

A prior result for nonnegative starts is recorded in NeuroConjectures.
https://github.com/IsaacZhangg/neuro-conjectures/blob/1908cb711e111b960d28aacf5a14d66d930e097b/lean/NeuroConjectures/CTLNProperSources.lean#L407

Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Based on the Left to Solve draft, with the loopless graph condition explicit.
-/

namespace OMA.S_ctln_proper_sources_die

open Filter Topology

/-- The column neuron j sends its input to the row neuron i. -/
noncomputable def weight {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]
    (ε δ : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if G j i then -1 + ε else -1 - δ

/-- Unit leak timescale, uniform drive θ, and the positive part of the total input. -/
noncomputable def field {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]
    (ε δ θ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -x i + max 0 ((∑ j, weight G ε δ i j * x j) + θ)

/-- A proper source receives no arrows and sends an arrow to another neuron. -/
def ProperSource {n : ℕ} (G : Fin n → Fin n → Prop) (s : Fin n) : Prop :=
  (∀ j, ¬ G j s) ∧ ∃ i, i ≠ s ∧ G s i

/-- Does the activity at each proper source tend to zero along every such trajectory? -/
theorem main :
    ∀ (n : ℕ) (G : Fin n → Fin n → Prop) [DecidableRel G],
    (∀ i, ¬ G i i) →
    ∀ ε δ θ : ℝ, 0 < δ → 0 < θ → 0 < ε → ε < δ / (δ + 1) →
    ∀ s : Fin n, ProperSource G s →
    ∀ x : ℝ → Fin n → ℝ, (∀ i, 0 ≤ x 0 i) →
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (field G ε δ θ (x t)) (Set.Ici 0) t) →
    Tendsto (fun t => x t s) atTop (𝓝 0) := by
  sorry

end OMA.S_ctln_proper_sources_die
