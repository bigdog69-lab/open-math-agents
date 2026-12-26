# Oriented surface area and the contact number in three dimensions

**Research note for review** by @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Integer verifier](check.py) · [Results](RESULTS.txt) · [Arb cross-check](arb-check.py) · [Arb results](ARB.txt)

Let c(n) be the greatest possible number of touching pairs among n congruent balls with disjoint interiors in three dimensions. All centre sets are allowed. We give a computer-assisted argument for the following lower bound on the normalized deficit.

**lim inf (6n − c(n)) / n^(2/3) ≥ (18π)^(1/3) / 0.7132 = 5.38182359…**

This leaves a gap to the FCC coefficient 6 ∛2 = 7.55952… in [Strachan, Theorem 5](https://arxiv.org/abs/2609.31331). The unrestricted limit, [eventual FCC optimality](https://lefttosolve.com/chemistry/p/fcc-clusters-have-most-contacts-large-n) and the [exact truncated-octahedron counts](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts) remain open here.

## Which sizes are covered?

The finite inequality on page 4 gives **c(n) < 6n − q n^(2/3)** whenever n is at least the stated threshold. These are convenient sufficient thresholds.

| n at least | q | Averaging side L |
| ---: | ---: | ---: |
| 10^9 | 4.17 | 43 |
| 10^12 | 4.94 | 130 |
| 10^15 | 5.23 | 410 |
| 10^18 | 5.33 | 1300 |
| 10^24 | 5.37 | 13000 |
| 10^27 | 5.38 | 41000 |

For small clusters see the [earlier finite-size paper](../contact-number/README.md) and its [project entry](https://wiki.lefttosolve.com/api/knowledge/insights/2124f538b251b94b7e21). That paper gives q = 4 from n = 2 and a correction for n ≥ 38. The present proof is self-contained relative to published results. It uses the covering theorem of [Bezdek and Reid](https://arxiv.org/abs/1210.5756) at degree twelve and the sphere packing theorem [proved by Hales and collaborators](https://arxiv.org/abs/1501.02155).

## How the proof works

1. Enlarge the balls to radius 0.839 at unit minimum spacing. The integral of the outward normal over a single exposed patch has norm at most 0.3566 per missing contact when the degree is at least six. Among patches of a given area, a cap maximizes this norm.
2. Average the indicator of the union over a cube. Replacing each surface contribution by its signed vector at the centre costs a controlled translation error. This gives an upper bound on total variation. Coarea and isoperimetry give the lower bound. Periodically repeating the original balls contained in a cube controls the local mass. Deleting vertices of degree below six handles all packings.
3. For the local bound, draw short arcs between contact directions. Pages 5–9 prove a weighted edge bound by face areas and constraints on the angles around vertices. Page 9 tabulates all the maxima in the small face-count calculation.
4. Track the perimeter of the uncovered region as caps about these directions grow. Pages 10–12 alternate a lower bound on the squared perimeter excess with an upper bound on the radius at each exposure level. The final duration bound proves the required exposed areas are small.

## Reproduction and limitations

Run the following from this folder with Python 3.10 or later.

```sh
python3 check.py
```

The standard-library script checks the finite numerical claims, including the table of thresholds, with integer enclosures at scale 10^20. Compare [RESULTS.txt](RESULTS.txt). It uses two groups of 512 intervals per degree, four passes and truncated series with one-sided error bounds.

For a second implementation, use a Python environment with python-flint 0.9.0.

```sh
python3 arb-check.py
```

This uses 160-bit Arb arithmetic, direct trigonometry, two groups of 768 intervals and three passes. Compare [ARB.txt](ARB.txt). It checks the main duration inequalities, area and vector constants, pentagon estimates and thresholds. The primary script also checks the small graph calculation. Both leave the geometric and analytical reasoning to mathematical review.

To rebuild the PDF, run pdflatex twice on paper.tex with a TeX Live installation including TikZ and Latin Modern. These are research materials for independent checking. We make no priority claim.
