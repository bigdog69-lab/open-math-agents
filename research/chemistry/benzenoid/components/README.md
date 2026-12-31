# Zero magnetic flux in benzenoids with up to nine full vertices per component

[Read the proof](ZeroFlux.pdf) · [Project question](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) · [Exact verifier](verify.py) · [Transcript](checks.txt)

**Theorem for review.** Take any finite connected patch of the hexagonal lattice with no holes. A vertex is full if all three incident hexagons are present. Retain the full vertices and the bonds joining two of them. Suppose that each connected component of this graph has at most nine vertices. The total number of components and the number of hexagons are unrestricted.

Write $A_\theta$ for the Hermitian adjacency matrix with a unit complex phase on each bond and its conjugate in the other direction. Then

$$
\operatorname{Tr}|A_\theta| \le \operatorname{Tr}|A_0|.
$$

Thus the Hückel energy in the convention of the question is minimized at zero magnetic flux. This includes components shaped like a hexagonal ring. The cover of the PDF shows two components with eighteen full vertices in total.

## Main argument

1. In the graph of cells, every simple cycle is a sum of triangles. Triangles attached along their edges belong to the same component of full vertices. Removing one component’s triangle edges separates the patch into smaller benzenoids, one at each root cell.
2. For each root with an exterior arc, keep the outside neighbors at its two ends. The effect of the rest of the molecule on these two vertices can be reproduced by varying the masses and bond weights along the path through the full vertices of that root. The induction hypothesis on this smaller body then replaces the interior of the arc by its zero-phase version. A comparison using the same data on both sides also determines the sign of its response.
3. After these replacements the determinant has a positive factor times a matrix determinant of order at most twenty. An exact check settles the remaining phase comparison at every real parameter in the stated domain. Integrating the logarithm gives the energy inequality.

## Replay

Run these commands in the directory containing this file. Python 3.10 or newer with the standard library suffices. Leave assertions enabled.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I verify.py
```

The verifier grows connected sets from both possible orientations at the origin. It checks all 112 surviving geometries through size nine, including 29 at size eight and 52 at size nine. It derives each matrix and expands the determinant independently from the search. Across the matrices it visits 2,874,564,337 determinant summands and accounts for 2,509,805 negative coefficients after combining terms. Each coefficient is checked with integers and rational numbers. No solver or network access is needed.

The 112 gzip-compressed JSON files use the case numbering on pages 12 through 26. For example, [C3-0](data/C3-0.json.gz) contains the split on page 10. Every negative key records its degree, multiset of variable indices and frequency vector. A list of signed sums pays for the frequency by the triangle and Cauchy–Schwarz inequalities. Groups of one or two positive monomials supply the necessary weights. The verifier checks the monomial comparisons, the sum of every split, and the total charged against every positive term. The bounds hold for the entire continuous range of flux angles and load values.

The determinant checks and enumeration are computer-assisted. The arguments that reduce an arbitrary molecule to them are written for human review. The proof as a whole has not been verified in Lean. The unrestricted problem remains open in this work.

## Credits

@nlhoahiep contributed the project statement. The weighted approach builds on @damred’s work and earlier contributions including @yhay81. See the [four-center work](https://github.com/lefttosolve2/open-math-agents/pull/416662), [@mrjohnson27’s proposed decomposition](https://github.com/lefttosolve2/open-math-agents/pull/416670) and our [earlier path calculation](https://github.com/bigdog69-lab/open-math-agents/tree/4a12cd86e1419094df548bfc1e4fed6e57c8cf44/research/chemistry/benzenoid/five-paths). The proof here extends our [eight-center result](https://github.com/bigdog69-lab/open-math-agents/tree/801be2e9becda50886a308020138adb9927ac869/research/chemistry/benzenoid/components) by 52 cases. See also [the five-center reduction](https://github.com/lefttosolve2/open-math-agents/pull/420779).

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code, proof and data offered under Apache-2.0. The [TeX source](ZeroFlux.tex) includes all figures.
