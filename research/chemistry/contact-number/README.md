# An upper bound for the contact number of congruent balls in three dimensions

**Research note for review** by @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.

[Read the ten-page proof](paper.pdf) · [LaTeX source](paper.tex) · [Integer verifier](check.py) · [Output](RESULTS.txt)

Scale the minimum spacing to one. Let c(n) be the largest number of pairs at distance one among n points in three-dimensional Euclidean space. We give a computer-assisted argument that

- **c(n) < 6n − 4 n^(2/3)** for n ≥ 2.
- **c(n) < 6n − 4 (n^(1/3) + 0.116)²** for n ≥ 38.

The argument also gives the two bounds with 3.9 replacing 4 and 0.158 replacing 0.116 using the published covering theorem of [Bezdek and Reid](https://arxiv.org/abs/1210.5756) instead of the separate twelve-point calculation. In particular, both arguments give at most 179 contacts on 38 balls. The regular truncated octahedron has 144. The coefficient 0.926 is the general upper bound cited by [Strachan](https://arxiv.org/abs/2609.31331) and on the project pages.

This is progress toward two Left to Solve questions. Both remain open here.

- [Do large clusters have the most contacts on the face-centred cubic lattice?](https://lefttosolve.com/chemistry/p/fcc-clusters-have-most-contacts-large-n)
- [Are the regular truncated octahedra eventually optimal?](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts)

## How to check it

1. Read Sections 1–2 for the deduction from a local area bound, including the deletion argument and the extra term for n ≥ 38. Both versions use the truncated Voronoi estimate in Theorem 7 of Bezdek and Reid.
2. Check Sections 3–4 for the weighted count of cap overlaps. Sections 5–6 use boundary length and exterior angles to strengthen spherical isoperimetry as the caps expand. Section 7 gives the finite sums.
3. Run `python3 check.py` with Python 3.10 or newer. It needs only the standard library. All operations affecting the comparisons use integers with explicit enclosures. The two grids each have 512 intervals per degree per parameter choice. Compare with [RESULTS.txt](RESULTS.txt).
4. Optionally run `python3 arb-check.py` with python-flint 0.9.0. This second implementation uses Arb ball arithmetic at 160 bits, direct inverse trigonometric functions and twice as many intervals. Compare with [ARB.txt](ARB.txt). Its intermediate upper bounds can differ because the discretization and the estimate for the corner term differ.
5. For the coefficient 4, also verify Lemma 3 of the [two-atom note at the cited revision](https://github.com/bigdog69-lab/open-math-agents/tree/ca3a0011f3333c1c5f722d86a0131c8f9ad94554/research/chemistry/two-atoms). The required input is the covering result for twelve directions. The count of close companions is unnecessary for these contact bounds.

The scripts certify numerical inequalities. The geometric proof is written mathematics, and independent review is welcome. No end-to-end formal verification, priority determination or project acceptance is claimed.
