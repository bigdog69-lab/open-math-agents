/-
DRAFT. It compiles with Lean 4.33.1 and Mathlib 0df444a360 (checked with the imports narrowed to the modules it uses);
that it says exactly what the problem says still has to be reviewed. It is a working text for whoever sends
statements/ctln-clique-rule-threshold-linear.lean, not a statement of the site.

Problem: does the threshold for exceptions to the clique rule grow at least like n?
Source: W. Liu, "Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial
Threshold-Linear Networks", arXiv:2612.00072 (v2, 2 December 2026), last section. Upper bound: J. Geneson, arXiv:2607.21396.

Choices made here:
  * q*(n) is a supremum, so "q*(n) is at least c times …" is written with a network that reaches it, for a smaller c;
  * the drive θ is 1, which changes nothing (rescale the activity);
  * a fixed point with every neuron active is stable when every eigenvalue of I - W has a positive real part, as in the source.
-/
import Mathlib

namespace OMA.S_ctln_clique_rule_threshold_linear

/-- `I - W` for the network of a directed graph on `n` neurons. `G i j` reads "there is an edge from `i` to `j`". Off the diagonal
the entry `(i, j)` is `1 - ε` when the graph has the edge `j → i` and `1 + δ` when it has not. -/
noncomputable def A {n : ℕ} (G : Fin n → Fin n → Prop) (ε δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  open Classical in fun i j => if i = j then 1 else if G j i then 1 - ε else 1 + δ

/-- Nondegenerate: for every nonempty set `ρ` of neurons, the submatrix on `ρ` is nonsingular, and stays so when one of its
columns is replaced by ones. -/
def Nondegenerate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ρ : Finset (Fin n), ρ.Nonempty →
    Matrix.det (fun i j : ρ => M i j) ≠ 0 ∧
      ∀ k : ρ, Matrix.det (fun i j : ρ => if j = k then (1 : ℝ) else M i j) ≠ 0

/-- Some nondegenerate network on `n` neurons, with legal parameters and `δ (1 - ε) / ε = q`, whose graph is not a clique, has a
stable fixed point at which every neuron is active (the drive is 1). -/
def Exception (n : ℕ) (q : ℝ) : Prop :=
  ∃ (G : Fin n → Fin n → Prop) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ ε < δ / (δ + 1) ∧ q = δ * (1 - ε) / ε ∧
    (∃ i j, i ≠ j ∧ ¬ G i j) ∧ Nondegenerate (A G ε δ) ∧
    (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (A G ε δ).mulVec x = fun _ => 1) ∧
    ∀ z ∈ spectrum ℂ ((A G ε δ).map (algebraMap ℝ ℂ)), 0 < z.re

/-- For some `c > 0` and every large `n`, an exception on `n` neurons has `q ≥ c * (n : ℝ)`. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ q : ℝ, c * (n : ℝ) ≤ q ∧ Exception n q := by
  sorry

end OMA.S_ctln_clique_rule_threshold_linear