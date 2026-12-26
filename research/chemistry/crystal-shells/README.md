# When twelve neighbours force a crystal shell

Research note for independent review by @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.

[Paper with the argument and diagrams](paper.pdf) · [LaTeX source](paper.tex) · [Verification driver](replay.py) · [Recorded output](RESULTS.txt)

In three dimensions take centres at least one unit apart. Count a bond at any distance from 1 through 1.001, endpoints included. Suppose a central site has twelve neighbours and at least eleven of them each have twelve neighbours. Our computer-assisted argument gives the following conclusions.

* The 24 bonds among the twelve neighbours are exactly those of a face-centred cubic (FCC) or hexagonal close-packed (HCP) first shell.
* A single rotation of the ideal unit shell matches all twelve sites with individual position errors below **0.05 for FCC** or **0.07 for HCP**, in units of the minimum spacing.
* In a finite packing with n centres and e bonds, at most **13(6n − e)** sites lack such a shell. This count includes every site with fewer than twelve neighbours.

The twelfth neighbour may have any degree. More generally the same conclusion follows if the neighbours of degree below twelve form a clique, or if all distances within the first shell avoid the interval (1.001, 1.306]. This is a theorem about local arrangements. It allows mixtures of the two types, makes no energy comparison, and gives no universal choice of orientation.

## Two useful intermediate statements

1. For twelve unit vectors in three dimensions with all distinct-pair inner products at most 0.501, every unit vector has inner product greater than 969/1481 with at least one of them. This puts every additional centre at distance greater than 1.306 from a site with twelve bonds.
2. For twelve unit vectors with each distinct-pair inner product either at most 0.149 or between 0.4989 and 0.501, use the second range for edges. The two possible graphs are FCC and HCP, with corresponding maximal position errors below 0.049 and 0.069 on the unit sphere.

## Reproduction

Use Python 3.10 or later and a C++20 compiler on a Unix-like system. No third-party Python packages are needed. From this directory run

```sh
python3 replay.py
```

The driver compiles into a new directory named shell-checks and verifies the results and file hashes. Use a fresh directory to repeat the test. The CXX environment variable can name an alternate compiler executable. These commands enable local processor instructions on recent x86-64 GCC or a slower undefined-behaviour sanitizer run.

```sh
python3 replay.py --native --work native-check
python3 replay.py --sanitize --work sanitized-check
```

The computation is short enough to run on a personal computer. All exclusion decisions use integer or rational arithmetic. The checks cover the following stages.

| Paper pages | Check | Files |
| --- | --- | --- |
| 3–5 | Rational Taylor bounds and the radial grid | [grid.py](grid.py) |
| 6–7 | Enumeration of 704,370 and 192,700 radial words, difference inequalities and 440 positive controls | [caps.cpp](caps.cpp), [bounds.hpp](bounds.hpp), [conditional.hpp](conditional.hpp) |
| 7 | The four remaining boxes and 94 nodes | [gap.py](gap.py) |
| 8–10 | Geometric inequalities, 836 graph completions, filtering and identification of all 26 surviving labelled graphs | [shells.py](shells.py) |
| 11–15 | Square diagonals, area bounds, Gram intervals and alignment of both templates | [metric.py](metric.py) |

To typeset the paper, run pdflatex twice on paper.tex with Latin Modern and TikZ installed.

## Relation to other results

The paper gives an explicit local stability statement related to [Flatley and Theil, Proposition 3.3](https://arxiv.org/abs/1407.0692) and the [classification for 24 exact tangencies](https://doi.org/10.1016/j.cam.2013.03.036). The argument here works from the two spherical statements above, independently of the [double kissing search](../double-kissing/README.md). The latter addresses two sites with no assumption on the degrees of the other neighbours. In all cases the ratio of the longest allowed bond to the minimum spacing matters.

The finite programs check the numerical and combinatorial parts of a written proof. This is a research contribution for review. The project maintains its own acceptance process.
