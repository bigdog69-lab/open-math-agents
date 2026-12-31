# Zero flux for paths with repeated bends

[Read the proof](Bends.pdf) · [Project question](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) · [Replay](run.sh) · [TeX with figures](Bends.tex)

**Result for review.** In a finite connected patch of hexagons without holes, mark the vertices at which all three incident cells are present. Keep the bonds between marked vertices. Each component may be any graph on at most nine vertices that arises this way. Larger components may be paths with the following property.

Record the left and right turns at the internal vertices of the path. Each maximal run consists of either one turn (a single) or two equal turns (a bend). Require at least two singles between bends. If there are bends, require four or more singles at each end. The figure on the first page shows an example with three bends and stretches of lengths 4, 2, 2 and 4.

For any number of these components, of unbounded length and with arbitrarily many bends, we obtain

$$
\operatorname{Tr}|A_\theta|\le\operatorname{Tr}|A_0|
$$

for every assignment of unit phases to the bonds, using conjugate phases in reverse. Hence zero flux minimizes the Hückel energy in the convention of the project. This extends the [alternating-turn result](../strips/README.md). General large components remain open here.

## What changes at a bend

* One outer arc shortens to a single bond while the other has two interior vertices, with a possible attachment. After elimination the latter gives a signed coupling of magnitude at most one. Inserting two auxiliary slots with zero diagonal on the short arc keeps the same twenty determinant coordinates.
* The cut inside the bend acts by a scaled permutation. A squared norm using zero-phase weights from both ends is preserved across this cut. A cone with seventeen generators bounds the possible weights after any number of bends.
* Two-column steps give signed Laplacians. Some spacings also need triples. A three-column step retains one internal phase. The charged part has rank at most four, so every principal determinant is a polynomial of degree at most four in the squared distance of this phase from one. Five exact evaluations determine the whole polynomial. A coefficient check proves its sign on the entire interval.

## Reproduce the extension

The exact checks require Python 3.10 or later and python-flint (tested with 0.9.0). Keep assertions enabled. The basic replay uses fraction-free elimination on integer polynomials and compares each transcript byte for byte.

```sh
sha256sum -c SHA256SUMS.txt
sh run.sh
```

For the faster modular calculation use `FAST=1 sh run.sh`. To compare the two algorithms at every call use `FAST=2 sh run.sh`. Both options require a C++17 compiler with unsigned 128-bit arithmetic and the GMP and GMPXX development libraries. The script builds in a fresh temporary directory. The primes, orders, degrees and bounds in [leading.py](leading.py) make reconstruction in [leading.cpp](leading.cpp) deterministic. See Section 20 for details.

| Check | Count | Source | Transcript |
| --- | ---: | --- | --- |
| Local entries and seam rules | 800 + 20 | [entries.py](entries.py) | [entries.txt](entries.txt) |
| Inputs to the cone induction | 91 | [reach.py](reach.py) and [special.py](special.py) | [special.txt](special.txt) |
| Ordinary pairs | 6,252 | [steps.py](steps.py) | [ordinary.txt](ordinary.txt) |
| Pairs meeting a bend | 32,172 | [steps.py](steps.py) | [half.txt](half.txt) |
| Additional end cases | 1,560 | [far.py](far.py) | [far.txt](far.txt) |
| Ordinary triples | 918 | [triples.py](triples.py) | [straight.txt](straight.txt) |
| Mixed triples | 4,794 | [triples.py](triples.py) | [mixed.txt](mixed.txt) |

The last five rows total **45,696 generator pairs**. Each test generally involves many minors. The pair transcripts record the case, zero-based generator indices or enumeration index, and the number of grounded pivots. For triples the last field is the total size of nontrivial components. [coverage.py](coverage.py) cross-checks the list choices through stretch length 32. The grouping argument in Sections 15–16 covers every length. [direct.py](direct.py) is an optional NumPy diagnostic comparing explicit dense determinants in 493 synthetic examples. Its floating-point results play no part in the proof.

## Dependencies and credit

The [nine-vertex proof](https://github.com/bigdog69-lab/open-math-agents/tree/81ca97926153a2000e7795add1d4c23224f05abe/research/chemistry/benzenoid/components) supplies the decomposition and finite base cases. The [alternating path proof](https://github.com/bigdog69-lab/open-math-agents/tree/131400a1040362e02463cf98ff66e78de91ecc2b/research/chemistry/benzenoid/strips) supplies the ordinary transfer and the two end comparisons, with separate replay scripts. The mathematical arguments connecting these finite calculations are for human review. This extension has not been formalized in Lean.

The project statement is by @nlhoahiep. The weighted comparison builds on work by @damred, @yhay81 and others. Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and text offered under Apache-2.0.
