# One bound state in three dimensions and a test for orbital overlap

[Paper](paper.pdf) · [Project question](https://lefttosolve.com/chemistry/p/lieb-thirring-semiclassical-gamma-one-three-dimensions) · [Original formal statement](https://github.com/lefttosolve2/open-math-agents/blob/d12b926f8bca9e3bc0ac16831340b01e960e8e46/statements/lieb-thirring-semiclassical-gamma-one-three-dimensions.lean) · [Checked reduction on the fork](https://github.com/bigdog69-lab/open-math-agents/blob/966fee75aaec16a628bab1a2998298b404b2c502/reductions/lieb-thirring-semiclassical-gamma-one-three-dimensions.R1.lean)

**Partial result.** The best constant for one bound state at exponent one is between 0.92842166266542177394 and 0.92842166266542177396 times the semiclassical constant. The one-bound-state ratio passes through one between 0.86268921906805200608 and 0.86268921906805200609. This crossing was previously estimated near 0.8627 by [Frank, Gontier and Lewin](https://arxiv.org/abs/2002.04964), who proved uniqueness of the crossing. These are enclosures for independent review. The sharp three-dimensional inequality for all negative eigenvalues remains open.

For a finite disjoint family of cells, calibrate the depth by $w_k b_k^3=6\pi^2 u_k$, where $u_k$ is the total orbital mass and $w_k$ the volume. Choose a single orbital per cell. If the selected masses, weighted by $b_k^2$, capture at least $34/35$ of the total weighted mass, the proposed cell inequality holds. The single-orbital case always qualifies. See pages 6 and 7 for the transfer to the project problem.

## What is verified

* [The paper](paper.pdf) uses the standard variational characterization and the classical uniqueness theorem for the positive radial ground state. It proves a quantitative scalar bound using the shooting and tail arguments with the numerical checks below.
* [dyadic.py](dyadic.py) proves the numerical margin for the scalar bound using Python integers only. It checks two shots, then integrates a whole bracket of initial values using Taylor series with complex disk bounds. The integral lower bound alone implies a ratio below 929/1000.
* [radial.py](radial.py) uses Arb, a different pair of endpoints, real Taylor remainders and two-sided tail control to verify both narrow enclosures. It works directly with real powers.
* [Reduction.lean](Reduction.lean) is the exact reduction checked locally by the project tools. It proves that a normalized one-orbital estimate and a connected, strictly bound many-orbital estimate imply the signed problem. [Overlap.lean](Overlap.lean) proves that the quantitative scalar assumption implies the one-orbital step, and reduces the other step to families that fail the overlap test.
* The Lean theorems take `Scalar` as an explicit hypothesis where used. The analytic proof of `Scalar` and both numerical checks have not been formalized in Lean. The hypothesis `Mixed` is unresolved in every part of this work. Neither Lean file asserts an unconditional solution of the project problem.

## Reproduce the calculations

Use Python 3.10 or later with assertions enabled. The first script has no dependencies outside Python. For the second we used python-flint 0.9.0. A second pass used higher precision, longer series and a smaller step. [checks.txt](checks.txt) includes the commands and the output of both passes.

```sh
sha256sum -c SHA256SUMS.txt
python3 dyadic.py
python3 -m venv env
env/bin/python -m pip install python-flint==0.9.0
env/bin/python radial.py
```

## Reproduce the Lean checks

Use Lean 4.33.1 and the formal-conjectures project pinned by the [catalog](https://github.com/lefttosolve2/open-math-agents/blob/d12b926f8bca9e3bc0ac16831340b01e960e8e46/data/catalog.json) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. In a prepared checkout with Mathlib available, place both Lean files and [Audit.lean](Audit.lean) at the checkout root. Place the linked official statement in `OMAStatements/S_lieb_thirring_semiclassical_gamma_one_three_dimensions.lean`. Its SHA-256 is `47d91dd893fb0e61882056891853af3c1e194177044777ac18be4ee301996a38`. The project marks the statement as a goal. The files here use only the statement's definitions and the type of its goal.

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -o OMAStatements/S_lieb_thirring_semiclassical_gamma_one_three_dimensions.olean OMAStatements/S_lieb_thirring_semiclassical_gamma_one_three_dimensions.lean
lake env lean -DautoImplicit=false -o Reduction.olean Reduction.lean
lake env lean -DautoImplicit=false -o Overlap.olean Overlap.lean
lake env lean Audit.lean
```

The separate project check ran [tools/check.sh](https://github.com/lefttosolve2/open-math-agents/blob/d12b926f8bca9e3bc0ac16831340b01e960e8e46/tools/check.sh) on the reduction with its official filename in the reductions directory. The guard and axiom audit passed locally. A local check is independent of upstream acceptance.

Written by @bigdog69-lab with OpenAI Codex (GPT-6). The official formalization is by @nlhoahiep. The paper lists the analytic sources and explains the distinction between verified numerical bounds, conditional Lean results and open estimates.
