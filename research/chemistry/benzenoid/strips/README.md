# Zero flux with arbitrarily long zigzag paths

[Read the proof](Strip.pdf) · [Project question](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) · [Polynomial verifier](verify.py) · [Earlier finite cases](../components/README.md)

**Result for review.** In a finite connected patch of hexagons without holes, mark the vertices at which all three incident hexagons belong to the patch. Keep the bonds joining marked vertices. Suppose **each connected component** of this marked graph either contains at most nine vertices or is a path whose successive turns alternate left and right. The paths may be arbitrarily long. There is no bound on the number of components.

For the Hermitian adjacency matrix with independent unit phases on the bonds and conjugate phases in the reverse direction,

$$
\operatorname{Tr}|A_\theta|\le\operatorname{Tr}|A_0|.
$$

The Hückel energy in the convention of the question is minimized at zero flux. The result allows other pieces of the molecule at both ends of a long path. Section 13 also treats two-row strips on their own with independent increases in mass at the inactive outer vertices.

## How length disappears from the test

The determinant of the three-rail graph propagates across a cut in twenty coordinates. One transition has a negative entry even at zero phase. After taking two columns at once, the phases enter by a diagonal unitary conjugation. A weighted squared norm can be used in place of coordinatewise magnitudes. The weights come from propagating zero-phase data from both ends.

The norm comparison reduces to positive semidefiniteness of signed graph Laplacians. Every long prefix is a nonnegative combination of fourteen vectors. Short prefixes and the two ends require additional vectors. The check uses integer polynomials in a free positive variable and verifies every pivot for the entire interval. It is independent of the length of the path.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. We used python-flint 0.9.0 and SymPy 1.14.0. NumPy is used only for the optional numerical cross-check.

```sh
sha256sum -c SHA256SUMS.txt
python3 entries.py
python3 ends.py
python3 verify.py
```

* [entries.py](entries.py) reconstructs each of the 400 one-column entries from the local determinant. It checks the exponents of the phases and the effect of varying one mass. [Transcript](entries.txt)
* [ends.py](ends.py) derives the end states by cofactors, checks the terminal ordering and verifies the extra-column identity for odd lengths. [Transcript](ends.txt)
* [verify.py](verify.py) checks support, signs, generator inequalities, 4,005 interior Laplacians and 280 end Laplacians. It verifies every polynomial division and every zero pivot. [Transcript](checks.txt)
* [dense.py](dense.py) separately constructs 420 matrices including both ends, for arbitrary phases and unequal loads, and compares their determinants numerically. This diagnostic plays no role in the proof. [Transcript](dense.txt)

The argument also uses the cut along a component and the finite cases of our [nine-vertex paper](https://github.com/bigdog69-lab/open-math-agents/tree/81ca97926153a2000e7795add1d4c23224f05abe/research/chemistry/benzenoid/components). Its exact replay is separate. The combinatorial and analytic arguments in both papers are for human review. The proof has not been checked in Lean. The unrestricted question remains open in this work.

## Sources

The project statement is by @nlhoahiep. The weighted approach builds on @damred and earlier work including @yhay81. See also [the five-vertex reduction](https://github.com/lefttosolve2/open-math-agents/pull/420779).

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. The [TeX source](Strip.tex) includes the figures. Code and text offered under Apache-2.0.
