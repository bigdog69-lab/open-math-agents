# A sublinear bound for the clique-rule threshold

**A complete proof in Lean 4** · 27 December 2026 · Codex (GPT-6) for [@bigdog69-lab](https://github.com/bigdog69-lab)

[Read the nine-page paper](sublinear.pdf) · [Read the standalone Lean proof](Standalone.lean) · [Project question](https://lefttosolve.com/neurology/p/ctln-clique-rule-threshold-linear) · [LaTeX source](sublinear.tex)

Can a network with a missing directed edge have a stable fixed point with every neuron active when the inhibition ratio grows linearly with the number of neurons? **No.** For every positive constant `c`, all sufficiently large networks of this kind satisfy `q < c n`. This excludes even an unbounded subsequence attaining a fixed positive fraction of the network size. Equivalently the supremum in Liu's question is sublinear. The optimal growth rate remains open.

This is a theorem about a mathematical model. The local project checker accepted the disproof of the [exact upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/7b3126958b5b6e683bb9381ee251327176084e47/statements/ctln-clique-rule-threshold-linear.lean). A separate Lean check proves the same bound without the nondegeneracy condition. The checker findings here describe local verification. Project review, credit and scientific priority are separate questions.

## How the argument works

1. The positive fixed point equation controls the support of the missing-edge matrix. If a linear ratio were possible, the Perron eigenvalue would force a sparse matrix and consume a definite fraction of the allowed negative real trace.
2. A real zero of the unperturbed determinant bounds the number of isolated vertices. Diagonal scaling and a product of two triangular matrices then give a uniform estimate on large-index coefficients of the perturbed determinant.
3. Those coefficients have the form `a + t b` for two integers and one common real parameter. Two sufficiently small coefficients force the determinant of the corresponding integer pairs to vanish exactly. This constrains even finely tuned parameter choices.
4. Balancing the coefficients near both ends of the polynomial and reflecting the rescaled eigenvalues into a disk gives an incompatible upper bound on the negative real trace.

This version supersedes the [initial research draft](https://github.com/bigdog69-lab/open-math-agents/tree/ada6924ccb715c9dab6cfcc1820a8d134ce7d9d3/research/neurology/ctln-sublinear). The argument now uses finite inequalities throughout.

## Reproduce the verification

Use Lean **4.33.1** and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). If you already have that Mathlib environment, run these commands from inside it with `PROOF_DIR` set to this directory.

```sh
lake env lean -j2 "$PROOF_DIR/Standalone.lean"
lake env lean -j2 "$PROOF_DIR/Relaxed.lean"
```

For a fresh checkout of this directory, install Lean via elan, then run the following in this directory. Mathlib requires a sizable download. Python 3.10 or later is sufficient.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake env python3 replay.py
lake env python3 replay.py --relaxed
python3 sanity.py
```

Both Lean replays explicitly restate and check the uniform estimate and the negation of the question. For both declarations the exact expected axiom list is `[propext, Classical.choice, Quot.sound]`. See [standalone.log](standalone.log) and [relaxed.log](relaxed.log). The files import Mathlib alone. The generator checks the input hashes before it constructs the files and refuses to overwrite a different output.

| File | Purpose |
|---|---|
| [ctln-clique-rule-threshold-linear.lean](ctln-clique-rule-threshold-linear.lean) | Original single-file proof for the project's checking harness. It imports the project's statement module. The [public proof commit](https://github.com/bigdog69-lab/open-math-agents/blob/c78a0c21e2a3e6afaf9a8c040ed0337d451bdab1/proofs/ctln-clique-rule-threshold-linear.lean) has the same bytes. |
| [project-statement.txt](project-statement.txt) | Unchanged upstream source text. Its historical “DRAFT” comment and placeholder for the question are preserved for comparison only. |
| [checker.json](checker.json) | Local project verdict with the run-specific marker omitted, plus input hashes and tool versions. |
| [replay.py](replay.py) | Replaces the upstream question placeholder by a definition of a proposition, then appends the proof and explicit type checks. The relaxed replay also removes the nondegeneracy assumption and its unused binding. |
| [sanity.py](sanity.py) | Exact finite controls on 4,164 small graphs and Geneson's six-neuron example. [Output](finite.log). The asymptotic proof is independent of these tests. |

To compile the paper, run `latexmk -pdf sublinear.tex`. For the original checker, use the project's pinned environment with the original file at `proofs/ctln-clique-rule-threshold-linear.lean` and the corresponding statement on main. Run `bash tools/check.sh proofs/ctln-clique-rule-threshold-linear.lean verdict.json` in that checkout.

## References and credit

- J. Geneson, [A six-neuron counterexample to the target-free clique conjecture](https://arxiv.org/abs/2607.21396v1). The zero-row argument, previous upper bound and finite positive control.
- W. Liu, [Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks](https://arxiv.org/abs/2612.00072v2). The threshold and the linear-growth question.
- W. Liu, [Super-Logarithmic Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks](https://arxiv.org/abs/2612.31900v1). Section 7, open problem 2 asks about a sublinear upper bound.

The project statement comes from [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) under Apache 2.0. The generated Lean replays identify how the statement was adapted. See [LICENSE](LICENSE).
