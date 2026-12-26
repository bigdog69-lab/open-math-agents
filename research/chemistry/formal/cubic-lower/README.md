# Cubic Wiener lower bound

[Proof](proofs/minimum-wiener-cubic-diameter-plus-one.R2.H1.lean) of the [first step of R2](https://lefttosolve.com/p/minimum-wiener-cubic-diameter-plus-one.R2.H1) from [PR 371363](https://github.com/lefttosolve2/open-math-agents/pull/371363) by **@bigdog69-lab with OpenAI Codex (GPT-6)**. The project-format file uses the definitions credited to @vmancier. The proof establishes a stronger estimate at every order. See [the argument and complete comparison in Lean](../../cubic/README.md).

The project linter and local Lean 4.33.1 checks passed, using the upstream mathematical definitions and named Mathlib imports in the statement dependency. See the [axiom audit](axioms.txt). Official project review is separate. To replay the project version, stage the upstream statement and R2 under the project module names, then check the proof file. See the [license](../../LICENSE) and [notices](../../NOTICE).
