# The double kissing number in three dimensions

**Research note for review** by @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.

[Ten-page argument](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction script](replay.py) · [Check totals](RESULTS.txt)

Take two touching congruent balls in a packing in three dimensions. How many **other** balls of the same size can touch at least one of them? We give a computer-assisted argument for **18**, the value conjectured by [Florian Theil](https://mathoverflow.net/questions/208932). A pair in the face-centred cubic lattice attains it. We count each common neighbour once.

The proof concerns packings with disjoint interiors. Normalize the minimum spacing of centres to one. Page 9 also checks that the conclusion holds for a central bond and counted bonds in [1, 1.0000001] at this spacing. Any variant with overlaps should first be rescaled and its ratio of bond length to minimum spacing checked.

## Consequences

If the two contact counts are a and b, the number of common neighbours is at least a + b − 20. Some instances follow.

| Counts including the central bond | Shared neighbours, at least |
| --- | ---: |
| 12 and 12 | 4 |
| 12 and 11 | 3 |
| 12 and 10 | 2 |
| 11 and 11 | 2 |
| 12 and 9 | 1 |
| 11 and 10 | 1 |

The first row is [Flatley and Theil, Conjecture 2.2](https://arxiv.org/abs/1407.0692) and the corresponding [Left to Solve problem](https://lefttosolve.com/chemistry/p/touching-close-packed-atoms-share-four-neighbours). The proof here works independently of the [two-atom covering calculation](../two-atoms/README.md).

For exact contacts a finite packing with n centres and e contacts has at most 13(6n − e) centres without a full cuboctahedral or twisted cuboctahedral neighbourhood. The argument on page 10 uses the [classification of equality in the 24-tangency theorem](https://doi.org/10.1016/j.cam.2013.03.036). This is a local conclusion. Different locations can have differently oriented neighbourhoods.

## How to check the computation

From this directory, use Python 3.10 or later, a C++20 compiler with signed 128-bit integers, and a Unix-like environment. No Python packages beyond the standard library are needed. The default compiler is g++. The optional CXX environment variable names another compiler executable.

```sh
python3 replay.py
```

The driver compiles the programs into a new directory named double-results, writes fresh radial profiles and logs there, verifies all counts and checksums, and stops on any unresolved case or error. Use a new directory for a repeat run. The computation can take several CPU hours. For more parallelism and local processor instructions on a recent x86-64 machine with GCC, one option is

```sh
python3 replay.py --jobs 3 --native --work results-3
```

To check just the tables, the twelve-point cap and the positive and negative controls, use

```sh
python3 replay.py --tests-only --work controls-output
```

Only a full run checks the double kissing exclusion. To typeset the note run pdflatex twice on paper.tex with TikZ and Latin Modern installed.

## Proof and source map

* **Pages 2–4.** Assign nineteen hypothetical external neighbours to the two centres. A stereographic radius and common angular coordinate give necessary angular gaps at radial box corners. [nat.hpp](nat.hpp) and [single.hpp](single.hpp) construct the tables. [tables.cpp](tables.cpp) exports every entry. [angles.py](angles.py) checks the bounds independently using rational Taylor sums and also verifies the extra margin used on page 9.
* **Page 5.** [profiles.hpp](profiles.hpp) enumerates cyclic words of radial bands up to rotation and reflection. [single.cpp](single.cpp) contracts the radial ranges for each retained word. [twelve.cpp](twelve.cpp) rules out twelve neighbours on one side, which would give a thirteenth contact after the central bond is included.
* **Pages 6–7.** [project.hpp](project.hpp) refines a side with conditional difference inequalities. [joint.hpp](joint.hpp) handles all possible relative rotations and winding choices. [lift.hpp](lift.hpp) enforces compatibility of radial choices within a joint box. [adapt.hpp](adapt.hpp) combines the conditional bounds and exhaustive binary splits.
* **Page 8.** [verify.cpp](verify.cpp) checks the two possible assignments, including both relative orientations. [controls.cpp](controls.cpp) exercises the search on size-eighteen FCC cases and collisions. Only the controls use floating point for geometric calculations. Timing and progress displays are separate from the decisions.

The main exclusion uses C++ and a written mathematical argument. The Python cross-check verifies angular arithmetic, including every grid pair. It does not reimplement the main case search. The [Lean work on four neighbours](../four-neighbours-lean/README.md) concerns a separate argument. Independent mathematical and computational review is welcome. We make no claim of priority.
