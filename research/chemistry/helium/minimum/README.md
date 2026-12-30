# Energy and overlap in restricted helium

[Four-page proof](Overlap.pdf) · [Standalone Lean proof](EnergyOverlap.lean) · [Helium step](Step.lean) · [Local checks](checks.txt) · [Checksums](SHA256SUMS.txt)

Let $p$ be any normalized minimizer of the two-electron restricted Hartree–Fock energy with nuclear charge $Z$. Write $e$ for the normalized hydrogenic $1s$ orbital at the same charge. Then

$$
 E(p) \le -\frac{143}{200}Z^2, \qquad
 |\langle e,p\rangle|\ge\frac{491}{500}.
$$

The formal proof covers every integer $2\le Z\le34$, including complex minimizers with no assumed spatial symmetry. The accompanying endpoint argument covers all integer $Z\ge2$. Both results are conditional on attainment.

This is the second of three estimates in [the proposed reduction for helium](https://github.com/lefttosolve2/open-math-agents/pull/412798). The local project checker accepted this step and the [hydrogen gap](https://github.com/bigdog69-lab/open-math-agents/tree/6131182cb59ecfca5ac47c983b30c8cda572ada8/research/chemistry/helium/hydrogen) against [this exact parent](https://github.com/bigdog69-lab/open-math-agents/blob/a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2/reductions/helium-hartree-fock-ground-state-unique.R1.H2.R1.lean). The [exchange estimate](../Helium.pdf) still requires formalization. Upstream review is separate.

## How it works

A trial orbital $q$ provides an energy upper bound. The Coulomb form of the density difference is nonnegative, so testing the one-body operator with the potential of $q$ at the minimizer gives another inequality. To use it, add a small positive multiple of projection onto $e$ to the operator. A lower bound for this modified operator forces the overlap with $e$ to be large.

The proof splits the form along $q$ and its orthogonal complement, then pays for the mixed term with the squared residual of $q$. A sum of three exponentials suffices even at charge two. All numerical comparisons in the Lean step use kernel computation. The separate [Python script](cert.py) uses rational arithmetic at just five endpoints. Concavity controls the residual margin between endpoints.

## Reproduce

Run the exact checks in a standard Python 3 installation and compare the [recorded output](endpoints.txt).

```sh
python3 cert.py | diff -u endpoints.txt -
```

Use Lean 4.33.1 with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). From a project with these dependencies available, put the two standalone Lean files in the working directory and run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false -o EnergyOverlap.olean EnergyOverlap.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean CheckEnergy.lean'
```

In the standalone proof, `MinLocalization.certificate` supplies the trials and `MinLocalization.variational_bound` proves the estimates from a trial, minimality, integrability and the density comparison. The project step supplies the comparison from the parent's Coulomb factorization and reconciles the energy conventions. The two versions include the same proof core. Compile them separately.

For a project replay, start from [the parent checkout](https://github.com/bigdog69-lab/open-math-agents/tree/a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2) with the project's formal dependencies installed. From its root run

```sh
f=proofs/helium-hartree-fock-ground-state-unique.R1.H2.R1.H2.lean
cp /path/to/Step.lean "$f"
OMA_LINT_MERGED=1 bash tools/check.sh "$f" overlap-check.json
```

The recorded local check used the project's precompiled dependency environment. The [TeX source](Overlap.tex) is included. Thanks to @nlhoahiep for the question and @Katsurado for the scalar reduction. Prepared by @bigdog69-lab with OpenAI Codex (GPT-6).
