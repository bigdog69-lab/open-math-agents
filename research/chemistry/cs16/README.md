# Positive topological entropy in the chemical system CS16

[Six-page proof](paper.pdf) · [Certificate](answer.json) · [Check logs](checks.txt) · [Left to Solve question](https://lefttosolve.com/chemistry/p/chem-chaos-proof-cs16)

**Proposed theorem.** The time-one map of the following system has topological entropy **at least 0.00689** on a compact invariant subset of the open positive octant. Every trajectory in that set exists for all real times. Entropy uses natural logarithms.

```text
dx/dt = 7/25 - xy + yz
dy/dt = y(x - 1)
dz/dt = z(1 - y)
```

This is a computer-assisted proof offered for review by @bigdog69-lab with OpenAI Codex (GPT-6). The Left to Solve file checker was pending at publication. The argument does not establish hyperbolicity, the behavior of typical trajectories, or positive entropy for an invariant measure of physical interest.

![Numerical section data on the left and the two rational targets of box zero on the right](returns.png)

## How the certificate works

Watch the system whenever y crosses 1 going down. Starting in box 0, there are two routes back. One returns directly. The other visits boxes 28, 27, …, 1 in that order before returning. The first step from box 0 crosses **both** target boxes. The arrows in the graph are covering relations. They describe the existence of paths through boxes, without assuming that every point in a box follows a selected arrow.

The [paper](paper.pdf) proves that every two-sided sequence of these choices is realized. It also explains why varying return times preserve enough separation to give a bound for the **time-one map**. The two routes take less than 12.51 and 361.50 time units. At s = 0.00689 the sum exp(−12.51s) + exp(−361.50s) exceeds 1.00026. Counting words by elapsed time gives the claimed entropy.

Each of the 30 arrows must have normalized transverse height below 1 and reach above 1. The following bounds are rounded outwards and apply to the entire boxes, including the two exit faces.

| Check | Steps | Maximum height at most | Minimum reach at least | Long route time at most |
| --- | ---: | ---: | ---: | ---: |
| [Differential defect](verify.py) | 2,737 | 0.066576 | 1.240559 | 361.498697 |
| [Power series majorant](majorant.cpp) | 16,340 | 0.020975 | 1.247488 | 361.498698 |

The two programs use different precision, order, step control, error estimates and projection calculations. They share the mathematical covering argument and input data. Each checks the flight bounds, the order of section crossings, the arrows and the exponential weight inequality using integer or rational arithmetic.

## Reproduce the proof checks

Run the commands from this directory. The first check uses Python 3.10 or later and its standard library. Assertions must be enabled.

```sh
sha256sum -c SHA256SUMS.txt
python3 verify.py
```

For the second check, use a C++17 compiler and GMP with its C++ headers, for example the Debian package `libgmp-dev`. [table.py](table.py) checks the section and graph, then extracts rows of integers in the order X, Z, u, w, v, T. The C++ program reconstructs the graph from the row order.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic majorant.cpp -lgmpxx -lgmp -o majorant
python3 table.py > boxes.dat
./majorant < boxes.dat
python3 test.py ./majorant
```

The [rejection tests](test.py) include swapping two disjoint boxes while preserving the graph, supplying an incorrect flight time, and making two boxes overlap. Run `python3 test.py` for just the Python cases.

## Rational data

The system identifier is `CS16`, the section is y = 1 with direction −1, and the transition matrix uses source rows and target columns numbered from 0. The denominator is 10¹⁸. Divide every integer in a box, **including time**, by that denominator. Read the data with arbitrary precision integers. Some integers exceed the signed 64-bit range.

The center is (X,Z), the exit vector is (u,w) and the entry vector is (v,0) in (x,z) coordinates. The closed box consists of (X + uα + vβ, 1, Z + wα) with |α|, |β| ≤ 1. T is a nominal time. The programs prove a short bracket around T containing the first return for every point in the source.

## Recreate the search and figure

These steps are optional. [discover.py](discover.py) uses floating-point multiple shooting in (x, log z) and an approximate unstable direction. It starts with 11 approximate preimages, extends the chain toward a saddle, solves the matching equations, propagates slopes and rounds the boxes to the rational grid. Its only output needed for the proof is the fixed JSON file already provided. [figure.py](figure.py) generates the numerical illustration and box diagram. The arrow in panel B is schematic.

```sh
OPENBLAS_NUM_THREADS=1 python3 discover.py candidate.json
python3 verify.py candidate.json
python3 figure.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The search reproduced the supplied certificate byte for byte with NumPy 2.3.5 and SciPy 1.17.0 on the test machine. Last digits may vary across systems. The figure uses Matplotlib 3.10.8. The [LaTeX source](paper.tex) uses the supplied [vector figure](returns.pdf).

## Sources

- T. Plesa and J. C. Sprott, [Simple chemical systems with chaos](https://doi.org/10.1063/5.0323112), *Chaos* (2026), [arXiv:2601.02787](https://arxiv.org/abs/2601.02787). Source of CS16 and numerical evidence of chaos.
- [Left to Solve, chem-chaos-proof-cs16](https://lefttosolve.com/chemistry/p/chem-chaos-proof-cs16). Source of the exact target and suggested certificate format.
- A separate [proposal by FatManLean](https://github.com/lefttosolve2/open-math-agents/pull/354468) concerns CS9. No result from that proposal is used here.
