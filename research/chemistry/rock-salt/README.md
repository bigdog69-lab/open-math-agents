# A density bound of 0.8060 for two sizes of spheres

**Computer-assisted proof for review** · [Paper](Salt.pdf) · [Source](Salt.tex) · [Integer verifier](cycles.cpp) · [MPFR verifier](audit.cpp) · [Scores](Scores.txt) · [Run logs](Results.txt) · [Checksums](SHA256SUMS.txt)

A packing of balls in three dimensions with radii 1 and √2 − 1 covers at most **80.60%** of space in the upper density limit. The bound is independent of the mixing ratio and permits nonperiodic arrangements. The conjectured optimum of π(5/3 − √2), about **79.31048%**, remains open.

[Fernique and Pchelina](https://doi.org/10.1090/mcom/4265) proved an upper bound of 81.25420…%. See [Theorem 1 and Corollary 1 of their preprint](https://arxiv.org/abs/2505.14110). The bound here closes about 33.7% of the gap between their upper bound and the rock-salt construction. This revision improves our [earlier 80.63% proof](https://github.com/bigdog69-lab/open-math-agents/tree/56c953c22795319371e80fdba2637fb1b108077d/research/chemistry/rock-salt).

## How the proof works

A very dense tetrahedron limits the neighbors that fit around it. Four constraints matter in this version.

1. At a long edge with at least one large endpoint, a distance test can mark at most one other small center in the entire packing. This lets us transfer a signed amount of density between the incident tetrahedra.
2. At a short edge between two small centers, certain triples of rays from the edge need a minimum span of 108°, 124° or 140°. The proof uses a supporting line of a two-dimensional power cell.
3. Along a sequence of rays, moving between levels of support costs angle. Lifting a point in the power cell to a unit sphere gives an angle bound by the spherical triangle inequality. The new calculation divides the far rays into six bands. When two rays in the highest band are less than 43.4° apart along the sequence, no ray between them can be in the lowest band.
4. The sectors at an edge must fill a full circle. A common random shift rounds angles to tenths of a degree while preserving both the total and the integer lower bounds for both kinds of span. A finite table gives a score to each sector. The computer verifies that a full circle has nonnegative total score and that every tetrahedron can pay the combined score of all its short edges.

The paper proves the geometric and limiting arguments. Both programs verify the finite inequalities. They take **Scores.txt** as the only data input. Its 36 rows contain the label pair followed by 1,801 signed integers indexed from 0 to 180°. The proof checks the table itself and does not depend on how those integers were chosen.

## Reproducing the checks

Use a 64-bit Linux system with a C++17 compiler supporting signed 128-bit integers. Run from this directory. The recorded builds used GCC 14.2.0. The first command checks the seven files covered by the manifest.

```sh
sha256sum -c SHA256SUMS.txt
g++ -O3 -std=c++17 -ffp-contract=off -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all cycles.cpp -o cycles
./cycles
```

The first program checks **25,941,604** inequalities for the circular walks. It visited **11,903,682** boxes of squared lengths in the recorded run. It must finish with `PASS`. Floating-point calculations only suggest candidates for exact tests. A different candidate can change the size of the search tree.

For the second program install the development headers and libraries for MPFR and GMP. It uses another order of the squared lengths, every labeling within each type, directed rounding for the transcendental functions and a separate computation of the circular walks. This check can take considerably longer.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit.cpp -lmpfr -lgmp -o audit
./audit
```

The last line should begin with `PASS`. Both implementations were developed together and test the same mathematical argument. Independent review of the geometry, the interval arithmetic and the program logic is welcome.

To rebuild the paper with pdfLaTeX, use

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1798891200 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Salt.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Salt.tex
```

## Project scope

This is a partial result for [the rock-salt question](https://lefttosolve.com/chemistry/p/rock-salt-densest-packing-of-two-sphere-sizes) and [its mixed-radius case](https://lefttosolve.com/p/rock-salt-densest-packing-of-two-sphere-sizes.R1.H3). The exact upper bound in the Lean target is smaller. This argument is separate from the [Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/430522) to finite counting inequalities. It has yet to be formalized or peer reviewed.

Prepared by bigdog69-lab with OpenAI Codex, 2 January 2027.
