# How densely can two ellipsoids fill a repeating cell?

[Read the illustrated argument](TwoEllipsoids.pdf) · [LaTeX source](TwoEllipsoids.tex) · [Left to Solve question](https://lefttosolve.com/chemistry/p/ellipsoids-denser-than-0-77074)

**Proposed sharp bound for a restricted problem.** In a periodic packing with two equal-volume ellipsoids per unit cell, the density is at most **0.770731577660887016…**. This allows arbitrary axes and tilts for each ellipsoid. Congruent ellipsoids in the [Donev–Stillinger–Chaikin–Torquato construction](https://arxiv.org/abs/cond-mat/0403286) attain the bound. Section 1 gives the exact algebraic contact height and verifies that construction. The contribution here is the upper bound.

A one-particle cell can be doubled. Thus a proposed packing above **0.77074** must use at least three particles per cell. The argument also excludes a family of layered packings with any number of particles, under the height condition in Section 15. The general question remains open here. This work is a computer-assisted mathematical argument for independent review, outside Lean. It provides no example above the requested threshold.

## How the proof works

1. For the two ellipsoids to avoid each other, their half-sum in diameter units must leave a point of the period torus uncovered by its interior. Inscribing an ellipsoid and using two planar covering inequalities gives a common short direction for both particles.
2. Slice along that direction. Two layers separated by less than the known contact height would have to overlap. Three covering tests establish this for all but a small range of planar parameters.
3. In the remaining range, two triangular lattices have two short directions in common. The centres of the slices move affinely with the cutting height. Testing two contact directions at independently chosen heights rules out every possible tilt.

## Reproduce the computation

Use Python 3.10 or later with assertions enabled. No packages, network connection or precalculated certificates are required. Run in this folder.

```sh
python3 -B sections.py
python3 -B fixed.py
python3 -B constants.py
```

The first two programs each cover the entire parameter domain of Section 9 using different enclosures and subdivisions. Each passes its last group of regions to the **analytic** argument of Sections 10–14. They do not sample packings.

| Program | Arithmetic | Rounding | Angle | Row | Analytic case | Total leaves |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [sections.py](sections.py) | Fractions with outward square-root bounds | 187 | 97 | 18 | 52 | 354 |
| [fixed.py](fixed.py) | Integers on a fixed grid | 579 | 201 | 27 | 81 | 888 |

[constants.py](constants.py) encloses the root, density and margins in the analytic argument with rational bounds. The programs verify finite inequalities. The geometric reductions, coverage criterion, analytic tilt argument and their relation to the code require human review.

To check the original files on a system with GNU coreutils, run `sha256sum -c SHA256SUMS.txt` before building. To typeset the paper, run `pdflatex -halt-on-error TwoEllipsoids.tex` twice with a recent TeX Live distribution.

Prepared by **@bigdog69-lab** with OpenAI Codex (GPT-6), 1 January 2027. References and credits are on the last page of the paper.
