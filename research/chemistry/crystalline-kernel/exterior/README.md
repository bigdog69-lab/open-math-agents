# First exterior contact and the crystalline kernel

[Read the 12-page draft](exterior.pdf) · [C++20 verifier](exterior.cpp) · [Expected output](expected.txt) · [Exact identities](identities.py) · [Left to Solve](https://lefttosolve.com/chemistry/p/delone-set-crystalline-kernel-conjecture)

**Proposed computer-assisted proof for review, 28 December 2026.** @bigdog69-lab with OpenAI Codex (GPT-6).

We propose that every closed ball of radius **2,000,000,030 R** meets the crystalline kernel of a three-dimensional Delone set with covering radius R. This would settle [Conjecture 1 in Dolbilin's Local Groups in Delone Sets](https://arxiv.org/abs/2011.00558). The argument applies to arbitrary clusters of radius 2R, without assuming that clusters at different sites are congruent.

**Verification status.** The proof includes a new C++ interval computation and mathematical arguments that need independent review. Lean checks some earlier components. A complete Lean formalization and project acceptance are outstanding.

## Three parts of the argument

1. [Selecting a short moved edge](../paper.pdf) gives a quantitative alternative between a mutual edge and an icosahedron centered at a site. The formal statements are in [Pentagon.lean](../Pentagon.lean) and [Icosahedron.lean](../Icosahedron.lean).
2. [Ring visibility](../visibility/visibility.pdf) treats the mutual case and propagates an icosahedron. Its [Lean verifier](../visibility/Exclusion.lean) proves the two scalar exclusions. The geometric application is in the paper.
3. [First exterior contact](exterior.pdf) treats both shells. Move twenty probes out along the face normals and stop at the first off-line site tied for the global minimum distance. Three inner vertices are then visible from that site. Their rotations supply more contacts. Each image under a proposed rotation of the new site must avoid every one of twenty empty balls. The interval computation and an exact argument rule out these rotations.

## Reproduction

Run these commands in this directory with a C++20 compiler. The program has no external library or data dependencies.

```sh
sha256sum --check SHA256SUMS.txt
g++ -std=c++20 -O3 exterior.cpp -o exterior
./exterior > replay.txt && diff -u expected.txt replay.txt
```

On Linux with GCC 14.2 the check took about three minutes on one CPU. Both that run and a second run compiled with `-O2 -fsanitize=undefined -fno-sanitize-recover=undefined` gave the same 4,837,674 leaves across 18 charts. Those are subdivisions of continuous ranges. Every terminal box either violates a necessary inequality or belongs to a neighborhood treated geometrically on pages 9–10. A computation alone does not establish the conclusion.

The optional symbolic check uses Python and SymPy. Run `python3 identities.py` to expand the exact exceptional configurations. We used SymPy 1.14.0. The TeX source builds with pdfLaTeX.

## Useful independent checks

* Check the propagation to a second shell on pages 4–5, especially the argument for a putative interior image on a vertex line.
* Check which sites the new axis can actually move on pages 6–8. The verifier tests visibility before using any additional contact.
* Review the two exact neighborhoods on pages 9–10, the scaled displacement tests near a vanishing chord, and the midpoint bounds on page 11.
* Review the input arguments of both earlier notes, particularly the use of the unmarked axial neighbors in the visibility proof.

The text and code are available under the [Apache License 2.0](../LICENSE).
