import Mathlib.Analysis.Matrix.Spectrum

/-!
# Do exceptions to the clique rule reach parameters that grow linearly with the number of neurons?

Source: W. Liu, Unbounded Parameter Thresholds for Non-Clique Stable Fixed
Points in Combinatorial Threshold-Linear Networks, Sections 1, 2 and 5.
https://arxiv.org/abs/2612.00072v2
J. Geneson, A six-neuron counterexample to the target-free clique conjecture.
https://arxiv.org/abs/2607.21396

This is the linear alternative in Section 5. In view of the upper bound
q*(n) ≤ n − 2 for n ≥ 3, the question asks for the lower bound only.
The uniform drive is normalized to one as in Section 2.

A witness at ratio q gives q*(n) ≥ q. Conversely, given an eventual
lower bound c n for the supremum, increase the threshold until c n / 2
exceeds 1, the fallback value for an empty set of ratios. An admissible
ratio must then exceed c n / 2, even if the supremum is never attained.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
Site draft checked against the cited source.
-/

namespace OMA.S_ctln_clique_rule_threshold_linear

/-- The matrix I − W, where G i j denotes an arrow from i to j.
An incoming arrow j → i determines entry (i,j) off the diagonal. -/
noncomputable def systemMatrix {n : ℕ} (G : Fin n → Fin n → Prop) (ε δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  open Classical in
    Matrix.of fun i j => if i = j then 1 else if G j i then 1 - ε else 1 + δ

/-- Every nonempty principal matrix is nonsingular, including after any
single column is replaced by the uniform input vector. -/
def Nondegenerate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ρ : Finset (Fin n), ρ.Nonempty →
    let B := M.submatrix (fun i : ρ => i.val) (fun j : ρ => j.val)
    B.det ≠ 0 ∧ ∀ j : ρ, (B.updateCol j (fun _ => 1)).det ≠ 0

/-- With full support the fixed point equation is M x = 1.
The linearization is −M, so the spectrum of M must lie strictly in
the right half of the complex plane. -/
def StableFullSupport {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ M.mulVec x = (fun _ => 1)) ∧
    ∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), 0 < z.re

/-- A loopless directed graph missing an arrow between distinct neurons,
with legal parameters of inhibition ratio q and the required stable state. -/
def HasException (n : ℕ) (q : ℝ) : Prop :=
  ∃ (G : Fin n → Fin n → Prop) (ε δ : ℝ),
    (∀ i, ¬ G i i) ∧ (∃ i j, i ≠ j ∧ ¬ G i j) ∧
    0 < ε ∧ 0 < δ ∧ ε < δ / (δ + 1) ∧ q = δ * (1 - ε) / ε ∧
    Nondegenerate (systemMatrix G ε δ) ∧ StableFullSupport (systemMatrix G ε δ)

/-- Do the attainable ratios grow at least linearly for all sufficiently large sizes? -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ q : ℝ, c * (n : ℝ) ≤ q ∧ HasException n q := by
  sorry

end OMA.S_ctln_clique_rule_threshold_linear
