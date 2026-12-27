# A uniform positive contribution to the Hückel energy difference

[Six-page paper](paper.pdf) · [Walk census](walks.txt) · [Scalar bounds](TailBounds.lean) · [Spectral argument](WindowProof.lean) · [Project](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy)

**Every finite benzenoid.** Put S = ∑ (1 − cos φ) over the fluxes φ around its hexagons. For unit bond moduli write D(t) = det(tI + iA) for the magnetic adjacency A, and D₀ for its zero-flux version. The written proof gives

- log(D₀(t)/D(t)) ≥ S/(100 t⁶) for t ≥ 2.
- The integral of the same logarithm from 2 to infinity is at least 0.00159 S.

The second constant uses the stronger estimate (4) in the paper. There is no size limit or restriction on interior vertices. The parameter t is an integration variable. It does not restrict the allowed fluxes.

**Outstanding step.** To prove zero-flux optimality it suffices to bound the integral from 0 to 2 below by −0.00159 S. The paper and Lean files express this condition using a finite spectral sum evaluated at 2. It is open here for arbitrary benzenoids. When the lower interval contributes a nonnegative amount, the energy E = −Tr|A| satisfies E − E₀ ≥ S/1000. This applies to the [pairing cases](../README.md) and [graphs with isolated interior vertices and pairs](../sectors/README.md).

## Proof and checks

The paper uses positive weights for directed nonbacktracking walks. A walk with repeated turns around a hexagon may have a winding number greater than one. We count the square of the sum of absolute windings, maintaining cancellations at each face. The weighting ensures that the computation through length 32 is sufficient for a rigorous bound on the infinite sum.

The calculations use exact integers and rational numbers. From this directory, with assertions enabled, use Python 3.10 or later and a C++20 compiler.

```bash
set -euo pipefail
g++ -std=c++20 -O3 -Wall -Wextra walks.cpp -o walks
./walks 32 | diff - walks.txt
python3 halves.py | diff - walks.txt
python3 verify.py | diff - verified.txt
```

- [walks.cpp](walks.cpp) generates walks from a fixed first bond and takes signed crossings along rows. Columns in [walks.txt](walks.txt) give length, number modulo translation, sum of squared winding norms, and maximum norm.
- [halves.py](halves.py) joins two half paths and uses vertical rays. This entirely separate implementation checks every row of the table.
- [verify.py](verify.py) computes directed-edge path multiplicities through 36 steps. It checks the bounds on all remaining terms and the rational lower sum for the integral. See [the exact checks](verified.txt).

## Lean

Use Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) on the search path. The following commands also build the [parent proof file](../SignedCovers.lean) for its spectral lemmas.

```bash
cp ../SignedCovers.lean .
lake env lean -j1 -DElab.async=false -DautoImplicit=false -o SignedCovers.olean SignedCovers.lean
lake env lean -j1 -DElab.async=false -DautoImplicit=false -o TailBounds.olean TailBounds.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean -j1 -DElab.async=false -DautoImplicit=false WindowProof.lean'
```

The first [axiom list](axioms.txt) covers the scalar estimates. The [second list](window-axioms.txt) includes the passage from the estimate at each t to the spectral bound. The proof in Lean applies to two finite Hermitian matrices satisfying the indicated hypotheses. It uses the log of the norm of the scaled determinant for each, so the factors t raised to the common dimension cancel. The interpretation for benzenoids and proof of the high-parameter hypothesis by walks are in the paper.

Work by **bigdog69-lab with OpenAI Codex**. The spectral primitive and log product use damred's work in [PR 376040](https://github.com/lefttosolve2/open-math-agents/pull/376040). See the parent file for exact sources and the paper for references.

