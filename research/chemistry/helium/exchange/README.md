# One-electron exchange in restricted helium

[Eight-page proof](Exchange.pdf) · [Standalone Lean proof](OrbitalExchange.lean) · [Project step](Step.lean) · [Local checks](checks.txt) · [Checksums](SHA256SUMS.txt)

Let $p$ be a normalized minimizer of the restricted Hartree–Fock energy for a two-electron atom of integer charge $2\le Z\le34$. For every complex orbital $f\in H^1(\mathbb R^3)$ orthogonal to $p$,

$$
\operatorname{Re}\iint \frac{\overline{f(x)p(y)}p(x)f(y)}{|x-y|}\,dx\,dy
\le \langle f,h_Z f\rangle+\frac{3Z^2}{16}\|f\|^2
+\frac{3Z^2}{8}|\langle e_Z,f\rangle|^2,
$$

where $h_Z=-\Delta/2-Z/|x|$ and $e_Z$ is its normalized hydrogenic ground state. The estimate assumes that the restricted minimum is attained. It applies without a spatial symmetry assumption on the minimizer.

## How the proof works

A small residual and the hydrogen gap localize the minimizing orbital near a radial trial $q$. In scaled coordinates, split $f/\sqrt{|x|}$ into its radial part and orthogonal complement. On the radial part Newton's identity gives a shell kernel. Subtracting a kernel of rank at most two leaves Hilbert–Schmidt norm at most $0.19$. The subtraction costs little because $f$ is nearly orthogonal to $q$.

On the angular part, subtracting $1/(|x|+|y|)$ leaves a nonnegative kernel and changes the quadratic form by zero. An integral bound gives a coefficient of $0.405$. A weighted form of the hydrogen estimate controls both terms. The finite comparisons for all 33 charges use exact rational arithmetic in the Lean kernel.

## Relation to the project

This is the third and last required estimate in [the proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/412798) of the second step of the [helium question](https://lefttosolve.com/chemistry/p/helium-hartree-fock-ground-state-unique). This proof, the [hydrogen gap](https://github.com/bigdog69-lab/open-math-agents/tree/6131182cb59ecfca5ac47c983b30c8cda572ada8/research/chemistry/helium/hydrogen) and the [energy and overlap bounds](https://github.com/bigdog69-lab/open-math-agents/tree/9cf5f4714e0e7d6ab6792a38f5a5671d3b3a44b7/research/chemistry/helium/minimum) all passed the local project checker against [this parent file](https://github.com/bigdog69-lab/open-math-agents/blob/a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2/reductions/helium-hartree-fock-ground-state-unique.R1.H2.R1.lean). Upstream acceptance is separate.

The project has [a scalar reduction by @Katsurado](https://github.com/lefttosolve2/open-math-agents/blob/90a2c08a876ef4ddfe956b9190bce00b372e14b4/reductions/helium-hartree-fock-ground-state-unique.R1.lean) and [a proof of existence by @djinyus](https://github.com/lefttosolve2/open-math-agents/blob/90a2c08a876ef4ddfe956b9190bce00b372e14b4/proofs/helium-hartree-fock-ground-state-unique.R1.H1.lean). The [earlier paper](../Helium.pdf) uses a different argument for the exchange estimate.

## Reproduce

Compare the results from the independent [Python check](verify.py) against the [recorded output](charges.txt) using standard Python 3.

```sh
python3 verify.py | diff -u charges.txt -
```

Use Lean 4.33.1 with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). From a project with these dependencies available, put the two standalone Lean files in the working directory and run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false -o OrbitalExchange.olean OrbitalExchange.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean CheckExchange.lean'
```

The standalone file proves `HeliumExchange.good_all` for the exact tests and `HeliumExchange.main_estimate` from the variational and Coulomb estimates. The project file supplies these hypotheses from the parent and proves the precise step `OMA.solution`. Both files include the same core. Compile them separately.

For a project replay, start from [the parent checkout](https://github.com/bigdog69-lab/open-math-agents/tree/a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2) with the project's formal dependencies installed. From its root run

```sh
f=proofs/helium-hartree-fock-ground-state-unique.R1.H2.R1.H3.lean
cp /path/to/Step.lean "$f"
OMA_LINT_MERGED=1 bash tools/check.sh "$f" exchange-check.json
```

The recorded local check used the project's precompiled dependency environment. The [TeX source](Exchange.tex) is included. Thanks to @nlhoahiep for the question and @Katsurado for the scalar reduction. Prepared by @bigdog69-lab with OpenAI Codex (GPT-6).

