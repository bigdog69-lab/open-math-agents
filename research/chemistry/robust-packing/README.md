# Robust double kissing and the number of irregular sites

Computer-assisted proofs for independent review by @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.

[Paper](paper.pdf) · [TeX](paper.tex) · [Replay](replay.py) · [Verification counts](RESULTS.txt)

Place points in three dimensions with minimum separation one. Draw a bond at every distance between one and **1.001** inclusive.

* **Double kissing.** At most 18 additional sites can be bonded to one or both endpoints of a bond, with equality in the FCC lattice. In particular, two bonded sites with twelve neighbours each have at least four common neighbours. This extends the tolerance in the [earlier joint calculation](../double-kissing/) from 0.0000001 to 0.001.
* **Local order.** For n sites and e bonds, put D = 6n − e. At most **7D** sites fail to have twelve neighbours with 24 bonds among those neighbours. The count includes every site with fewer than twelve neighbours. At every site passing the test, the shell has the FCC or HCP graph. After centring and a rotation, its vertices can be matched to the ideal positions with maximum errors below 0.05 for FCC and 0.07 for HCP.
* **Lower example.** A universal coefficient smaller than 6 is impossible. Stretch well-spaced bonds of a slightly dilated FCC lattice. Removing each selected bond creates two deficient sites and four irregular full sites. A periodic interior cell has 500 sites and 2,999 bonds. Finite patches give the claimed lower limit.

The count improves the earlier upper bound of 13D. A pair lying in the gap between 1.001 and 1.12 can help account for several irregular sites, but has only limited overlap with other such pairs. The proof uses the [covering lemma](../crystal-shells/) and the [sharp counts for eleven and twelve neighbours](../twenty-four/) from two companion notes. Those have their own verification programs. The result allows different orientations and stacking patterns in the same packing. The unrestricted three-dimensional contact-number problem remains open here.

## How to check

Use a 64-bit Linux system, Python 3.10 or newer with its standard library, and a C++20 compiler supporting signed 128-bit integers. Tested with GCC. Use a fresh output directory on each invocation.

~~~sh
python3 example.py
python3 replay.py --jobs 2 --work results
~~~

The periodic example is independent of the upper bounds. The second command builds all test programs and grids from source, checks SHA-256 digests and case counts, and rejects unresolved boxes. The two-centre search is the expensive part. Allow several CPU hours. Wall time depends on the machine. The following alternatives run the two parts separately.

~~~sh
python3 replay.py --jobs 2 --local-only --work local
python3 replay.py --jobs 2 --double-only --work joint
~~~

The optional --native flag tunes for the local processor. Use --sanitize for additional run-time checks with a compiler providing UBSan. The --tests-only option runs the two-centre controls and single-side covers only. No network access, solver or data files are needed.

| Files | Role |
| --- | --- |
| [grid.py](grid.py), [parameters.py](parameters.py) | Rational bounds, cosine table, gap thresholds and charge budgets |
| [bounds.hpp](bounds.hpp), [conditional.hpp](conditional.hpp), [sides.cpp](sides.cpp) | One-side covers with conditional bounds on differences of longitude labels |
| [pair.cpp](pair.cpp) | Two-centre orientations, relative lifts, angular branches and latitude subdivisions |
| [angles.hpp](angles.hpp), [directions.cpp](directions.cpp) | One-sphere directions and the unique partner test |
| [refine.cpp](refine.cpp), [rings.cpp](rings.cpp) | Marked directions, edge constraints, shell degrees and ring exclusions |
| [controls.cpp](controls.cpp), [examples.cpp](examples.cpp) | Positive FCC and HCP controls and collision tests |
| [example.py](example.py) | Exact check on the repeating lower-bound construction |

The controls use floating point positions only to generate examples. The exclusion runs use integer arithmetic. The written deductions and external computations require independent review. The separate Lean work on [four common neighbours](../four-neighbours-lean/) treats a related exact-contact statement.
