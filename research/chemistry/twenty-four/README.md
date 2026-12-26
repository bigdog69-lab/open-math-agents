# Sharp bond counts in a kissing shell

Research note for independent review by @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.

[Paper and diagrams](paper.pdf) · [LaTeX](paper.tex) · [Reproduction driver](replay.py) · [Recorded output](RESULTS.txt)

In three dimensions suppose the centres are at least one unit apart. Two distinct sites are bonded when their distance is at most 1.001. Choose one site with *n* neighbours. How many pairs **among those neighbours** can be bonded?

| Neighbours | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Maximum bonds | 0 | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | **18** | **20** | **24** |

Our computer-assisted argument gives the same table for every threshold between 1 and 1.001. Each bound is attained with exact unit bonds. For ten neighbours use two reflected fans of four triangles each, with the two endpoints in common. For eleven delete one neighbour from an ideal twelve-point shell.

**Equality at 24** requires the face-centred cubic (FCC) or hexagonal close-packed (HCP) shell graph. After centring and a matching, a single rotation puts all neighbours within 0.05 or 0.07 of the ideal positions, respectively. No hypothesis on the neighbours' other bonds or on gaps in the distance spectrum is needed.

**Unit-vector version.** Assume every off-diagonal inner product is at most 0.501. Count any selected pairs with inner product at least 0.4989. The same upper bounds apply. With 24 edges, the displacement bounds for the unit vectors are 0.049 for FCC and 0.069 for HCP.

The table also bounds the number of triangles in a cluster. Sum the entry for the degree at each site, and divide by three. Every triangle has been counted at its three corners. This is local information. The large-cluster comparison with FCC remains open.

## Reproduction

Use Python 3.10 or newer, a C++20 compiler such as GCC, and a Unix-like system. No third-party Python libraries or external graph lists are used. In this directory run

```sh
python3 replay.py
python3 controls.py bond-checks
```

The driver creates the work directory and checks file digests. It fails if the directory exists. To compare builds with different compiler options use new directory names. The optional native build uses recent x86-64 GCC options. The sanitizer build checks undefined behaviour in the C++ portion.

```sh
python3 replay.py --native --work native-check
python3 replay.py --sanitize --work sanitized-check
```

The CXX environment variable can specify a compiler executable. The geometry and the finite searches use integer or rational bounds, including the computations of cosines, square roots and areas. No tolerance is used to decide a floating-point comparison.

| Paper pages | What to check | Files |
| --- | --- | --- |
| 2–3 | All exact constructions, normalization and triangle count | [examples.py](examples.py) |
| 4–6 | Angle and height estimates, common neighbours and reflection | [checks.py](checks.py), [metric.py](metric.py) |
| 7–10 | Taylor bounds for angular labels, radial words and conditional intervals | [grid.py](grid.py), [caps.cpp](caps.cpp), [bounds.hpp](bounds.hpp), [conditional.hpp](conditional.hpp) |
| 10–11 | A marked degree-five vertex, edge subsets and the final 88 boxes | [count.py](count.py) |
| 12–13 | Maximum degree four, planar face constraints, angular and Gram tests | [shells.py](shells.py) |
| 14–15 | Pentagon bound and total area of the exceptional rows | [pentagon.py](pentagon.py) |
| 16–20 | Square diagonals, Gram bounds, ideal frames and the rotation estimate | [metric.py](metric.py) |

In the output a degree-five row gives the shell size, test edge count, boxes, boxes with enough possible edges, candidate graphs, counts after local, angular and Gram checks, and final tree nodes. A degree-at-most-four row gives size, test edge count, graph completions and counts after face, angular and Gram checks. Its last column identifies the remaining graphs by face counts or by explicit isomorphism. Repeated labellings are included. All other rows are described in the paper.

The optional [positive controls](controls.py) require the filters to preserve a graph isomorphic to the 18-bond example in a surviving radial box. That check reaches a single-cell box in 52 nodes. Both ideal 12-point graphs must also pass the angle and Gram tests. These controls help detect excessive pruning. The existence proofs use exact coordinates separately.

To typeset the paper, run pdflatex twice on paper.tex with Latin Modern and TikZ installed.

## Context

The paper gives explicit constants related to [Flatley and Theil, Proposition 3.3](https://arxiv.org/abs/1407.0692) and the [classification for 24 exact tangencies](https://doi.org/10.1016/j.cam.2013.03.036). It builds on the [high-coordination argument](../crystal-shells/README.md). The distinct [double kissing calculation](../double-kissing/README.md) is not required.

The programs verify the numerical and combinatorial components of a written argument. This is a research contribution for review. Project acceptance and full proof-assistant verification are separate.
