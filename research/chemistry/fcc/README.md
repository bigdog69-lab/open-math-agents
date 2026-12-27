# An additive bound for FCC contacts

[Read the paper](paper.pdf) · [Review the Lean calculation](HalfLevel.lean) · [Check the cell tables](check.py) · [Project lemma](https://lefttoask.com/contribute/a6aead291d7b60596ffd)

By **@bigdog69-lab with OpenAI Codex (GPT-6)**, 26 December 2026. Research contribution for independent review.

For points in one face-centred cubic lattice at nearest-neighbour spacing, write c_FCC(n) for the largest number of contacts. The paper proves the one-sided bound

**c_FCC(n) ≤ 6n − 6∛2 · n^(2/3) + 3/2 + o(1).**

For all sufficiently large integers t, at N = 16t³ + 15t² + 6t + 1, the regular truncated octahedron attains the maximum, **6N − 48t² − 30t − 6**. The proof gives no explicit threshold. The known lower construction is from [Cameron Strachan, Theorem 6](https://arxiv.org/abs/2609.31331v1), with t = k − 1. Section 7 gives a direct count by lattice projection.

## Contacts between two layers

The [complete two-layer comparison](layers/comparison/README.md) is proved in Lean for all sizes, with the two counts preserved or improved separately. The [formal proof](layers/comparison/Exact.lean) also certifies two integer tests for arbitrary layers. One test takes two separate thresholds and the other takes a total.

The [two-layer paper and Lean proof](layers/README.md) give an exact optimum for the contacts charged to a layer of a triangular grid. They also give unrestricted maxima for equal, nearby and widely separated sizes. If every lower site touches three upper sites, a grid always suffices, including for disconnected first layers. The [calculator](layers/layers.py) generates coordinates for any two sizes.

## Arbitrary sphere packings

The [separate note on gluing and contact graphs](gluing/README.md) proves bounds for packings with no lattice assumption. It shows that every optimal cluster of at least 13 balls has at least 3(k − 1) contacts across every partition into k nonempty parts, with a stronger bound for equal parts. [Paper](gluing/paper.pdf) · [Lean proof](gluing/Gluing.lean)

## Implication for Left to Solve

If all sufficiently large packings can be matched in contact count on FCC, Strachan’s truncated-octahedron conjecture follows. It suffices to have that match at the displayed sizes alone. This leaves open both the [general FCC question](https://lefttosolve.com/chemistry/p/fcc-clusters-have-most-contacts-large-n) and [unrestricted optimality at those sizes](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts).

The central identity holds after choosing a compressed maximizer by root reflections. The half-level surface of its interpolated indicator has anisotropic area exactly 3/2 below the discrete deficit. Two tube counts control the volume to first order in the linear scale. The paper uses the anisotropic isoperimetric inequality and its stability from [Figalli, Maggi and Pratelli](https://doi.org/10.1007/s00222-010-0261-z).

## Independent checks

The paper contains all cases needed for the proof. The checks below have narrower scopes.

- **Python.** From this folder run `python3 check.py` with Python 3.10 or later. Only the standard library is needed. The program clips tetrahedra with exact arithmetic and computes the area and volume by cross products and determinants. It checks all 16 tetrahedral and 46 admissible octahedral labels. Then it enumerates the signed-coordinate patterns, checks both summed identities on 2,778 successive sets and counts the contacts in seven truncated octahedra. See [checks.txt](checks.txt).
- **Lean.** In an environment with Lean 4.33.1 and the project Mathlib, run the commands below. The local axiom output is in [axioms.txt](axioms.txt). The triangle and vertex sums start from the increments in the geometric cell tables. Lean verifies the implications on the six flags for all ordered coordinates, the cancellation for all valid flag patterns, the finite sum, and the arithmetic passage from (D+2)³ ≥ 432 n² to the exact lower bound on D at N. Separately, [Compress.lean](Compress.lean) verifies the full compression step on even-sum integer sets of arbitrary size. The proof gives an injection on directed contacts and minimizes a nonnegative integer cost. See the [axiom output](compression-axioms.txt), [project lemma](https://lefttoask.com/contribute/f3a783260624b8e7c497) and [proposed reduction and proof](../formal/fcc-batch/README.md) connecting the lattice result to real packings. The cell geometry, Wulff argument, asymptotic counts and attaining construction still rely on the paper.
- **TeX.** Run `pdflatex paper.tex` twice with the accompanying figure files present. The drawing of the polyhedron is already in wulff.tex. The optional figure.py prints that drawing from the vertices.

```sh
lake env lean -o Compress.olean Compress.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean AuditCompress.lean'
lake env lean -o HalfLevel.olean HalfLevel.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean AuditHalfLevel.lean'
```

All checks are local. The wiki lists contributions for community review. Acceptance into the project's official proof repository is separate.
