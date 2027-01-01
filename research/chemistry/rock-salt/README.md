# An upper density bound of 0.809 at the rock-salt radius ratio

**Computer-assisted proof for review.** For packings in three dimensions by balls of radii 1 and √2 − 1, we obtain an upper density bound of **80.9%** at any mixing ratio. The conjectured optimum of approximately 79.31048% remains open.

[Read the proof](Salt.pdf) · [LaTeX source](Salt.tex) · [Main verifier](cycles.cpp) · [Second verifier](audit.cpp) · [Run logs](Results.txt) · [Checksums](SHA256SUMS.txt)

## What changes

[Fernique and Pchelina](https://doi.org/10.1090/mcom/4265) obtained 81.25420…% from the densest single tetrahedron. See also [their preprint, Theorem 1 and Corollary 1](https://arxiv.org/abs/2505.14110). The new bound removes roughly 18.2% of the gap from that bound to the conjecture.

A tetrahedron with a very high local density forces geometrical constraints on its neighbors. Around a long edge joining two large spheres, there can be at most one small neighbor satisfying a particular distance test. Around a short edge joining two small spheres, the list of angles must close up at 360°. The two tests let us balance positive and negative local contributions. The proof uses a regular triangulation with weights set by saturation, and makes no assumption about which balls cross a face.

## How to check it

1. Check the tiling, marking lemma and signed contributions on pages 2–5. The allocation on page 3 counts solid angles. A ball's allocations sum to its full volume.
2. Check the short-edge rules and the finite enumeration on pages 6–7, and the passage to arbitrary packings on page 8.
3. Reproduce the interval calculation on pages 9–12. The programs contain all constants and angle rules. They read no tables or remote input.

On Linux with GCC supporting signed 128-bit integers, run

```sh
sha256sum -c SHA256SUMS.txt
g++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all cycles.cpp -o cycles
./cycles
```

The first verifier uses fixed-point integers, exact products, outward rounding and an integer check on each proposed exclusion. Floating-point suggestions for separating vectors and square roots do not decide whether a box passes. The reference run visited 5,538,484 boxes of squared edge lengths. The program also checks every potentially adverse cyclic list of angle intervals. It must print `PASS`.

A second computation uses the GMP and MPFR development libraries. With their headers installed, run

```sh
g++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit.cpp -lmpfr -lgmp -o audit
./audit
```

The audit uses all vertex labelings within each type, different split and exclusion calculations, and MPFR for directed transcendental evaluations. It checks the cyclic lists through a separate enumeration of reachable states. Its last line should begin with `PASS`. Tree sizes can vary with the proposed separating vectors. Both codes test the same mathematical argument and were developed together, so independent review is welcome.

To rebuild the paper with pdfLaTeX and the packages listed in its source, use

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1798812000 FORCE_SOURCE_DATE=1
pdflatex -interaction=nonstopmode -halt-on-error Salt.tex
pdflatex -interaction=nonstopmode -halt-on-error Salt.tex
```

## Project scope

This contributes to the [rock-salt problem](https://lefttosolve.com/chemistry/p/rock-salt-densest-packing-of-two-sphere-sizes), including the [mixed-radius case](https://lefttosolve.com/p/rock-salt-densest-packing-of-two-sphere-sizes.R1.H3). It is a partial result with reproducible computation. The exact upper bound required by the project is smaller. This proof has yet to be formalized in Lean or peer reviewed.

Prepared by bigdog69-lab with OpenAI Codex, 1 January 2027.
