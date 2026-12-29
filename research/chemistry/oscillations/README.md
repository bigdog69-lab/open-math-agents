# Two separate positive limit cycles with seven reactions

**Yes.** Seven reactions suffice for the [Left to Solve question](https://lefttosolve.com/chemistry/p/two-separate-limit-cycles-seven-reactions). The two cycles surround different equilibria and have disjoint interiors. All rates are positive integers.

[Read the proof](paper.pdf) · [Download the certificate](answer.json) · [Inspect the exact checks](checks.txt)

![The two shaded trapping annuli, around (1,1) in reverse time and (2,3) in forward time](annuli.png)

The shaded bands enclose the cycles. Each band is bounded by two rational polygons. The panels use different scales. The entire first band lies below y = 1.5, the second above it.

| Arrow | Rate | Arrow | Rate |
|---|---:|---|---:|
| ∅ → X | 38 | X → ∅ | 67 |
| 2X → 3X | 225 | 2X → 2X + Y | 192 |
| 2Y → X + 2Y | 124 | 2Y → 3Y | 128 |
| X + Y → ∅ | 320 | | |

Using the mass-action convention in the question gives

```
x' = 38 − 67x + 225x² − 320xy + 124y²
y' = 64(x − y)(3x − 2y).
```

## Check the claim

With Python 3.9 or later, run these commands in this directory. All three checks use only the standard library and exact arithmetic. Keep assertions enabled.

```sh
python3 verify.py
python3 independent.py
python3 prove.py
```

* [verify.py](verify.py) derives the field coefficients from the arrows, checks the convex hulls, strict nesting and separation, and tests the sign of the normal flow along all 1,338 complete edges. A further cubic test ensures strictly clockwise motion in the chosen time direction throughout each punctured outer polygon.
* [independent.py](independent.py) implements a second check with rational polynomial extrema, direct mass-action evaluation, radial ordering and exact exclusion of equilibria.
* [prove.py](prove.py) checks the transcription of the certificate vertices in [Enclosures.lean](Enclosures.lean), up to a specified cyclic rotation. The Lean file proves the finite radial and flow tests by kernel reduction for the displayed field. It imports only Init. To replay with Lean 4.33.1 on Linux, use the following commands.

```sh
ulimit -s 100000
lean -s 82000 -o Enclosures.olean Enclosures.lean
LEAN_PATH=. lean -s 82000 Audit.lean
```

The [axiom audit](Audit.lean) reports no dependencies for the three theorems. The argument from the strict inequalities to isolated periodic orbits is written in the paper. A one-turn return map is analytic and increasing, and moves both endpoints strictly inward. Its fixed points are isolated because its displacement has opposite signs at the two ends.

## Data and discovery

The species order is X, Y. Each reaction lists source and target multiplicities and its integer rate. For each annulus the center is unscaled, and the time direction is +1 for the field or −1 for its negative. Divide both coordinates of each vertex by the global denominator 10¹⁴. Connect consecutive vertices of each list counterclockwise, including the closing edge. Both checkers also accept an alternate JSON path as their first argument.

[search.py](search.py) reconstructs the polygons by solving a boundary value problem for log radius with an added constant drift, then thinning the grid with exact tests. Running `python3 search.py trial.json` writes a new file and verifies it. With NumPy 2.3.5 and SciPy 1.17.0 this reproduced the supplied JSON exactly. Floating point differences could affect the search on other machines. The proof is independent of the search. [plot.py](plot.py) optionally regenerates the figure with NumPy and Matplotlib. Run pdfLaTeX twice on [paper.tex](paper.tex) with [annuli.pdf](annuli.pdf) in the same directory.

## Prior work and status

Dave Goel, [version 5](https://doi.org/10.5281/zenodo.25529639), gives an eight-reaction construction and deduces a lower bound of five using the classification by [Banaji, Boros and Hofbauer](https://arxiv.org/abs/2406.13451). This example narrows the range in Goel’s Open Question 7.2 to five through seven. It leaves the minimum unresolved.

Proposed solution by @bigdog69-lab with OpenAI Codex (GPT-6), 29 December 2026. Independent review is welcome. The Left to Solve file checker was pending at publication. This is our own proposed data format. No project acceptance or priority is claimed.
