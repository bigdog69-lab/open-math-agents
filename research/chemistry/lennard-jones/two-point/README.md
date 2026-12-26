# First variations and two-site inequalities for Lennard-Jones clusters

Research note for independent review by @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.

[Paper](paper.pdf) · [Source](paper.tex) · [Run the checks](replay.py) · [Recorded output](RESULTS.txt) · [Lean contribution](https://lefttoask.com/contribute/211e70a7d48c4d81dafa)

For distinct, unconstrained sites in three dimensions take the sum of V(r) = r⁻¹² − r⁻⁶ over unordered pairs. This is a computer-assisted argument about the shortest distance d in **any stationary configuration**, including any global minimizer.

| Size including the closest pair | Bound | Coefficients | Two-site boxes visited |
| --- | --- | --- | --- |
| 2 through 11 | **d > 1.01** | [65 features](new9.txt) | 870,984 |
| 2 through 12 | **d > 1.0025** | [77 features](boost12.txt) | 1,469,204 |
| 2 through 13 | **d > 1.00164** | [148 features](cross13.txt) | 6,129,678 |

The all-size conjecture for minimizers, [Kiessling and Wales, equation (12)](https://arxiv.org/abs/2511.15008), remains open here. The separate [0.882 argument](../uniform-882/README.md) works for minimizers of every finite size.

## Why pairs suffice

Expand a closest pair infinitesimally. Give every other site a velocity that depends on its distance from the closer distinguished endpoint and its axial coordinate. Sum the first variations and add a squared norm of a sum of vectors, one vector at each other site. The resulting expression has one-site terms and two-site terms. A single uniform estimate over pairs makes the total too small for stationarity. The Gram matrix trick is useful because the interaction between two feature vectors can have either sign even though the total squared norm is nonnegative.

The third calculation includes the boundary where two sites have opposite axial coordinates of magnitude one half, the same transverse component and normalized separation one. Checking this directly caught a failure near radial coordinate 3.5 in earlier candidate tables.

The numerical search supplied three tables of rational coefficients. A separate interval verifier proves the uniform inequalities over continuous ranges. The proof uses the fixed tables. No search software, optimization packages, precomputed clusters or network access are needed for verification.

## Replaying the certificates

Use Python 3.10 or later with its standard library and a C++20 compiler with signed 128-bit integers and overflow instrumentation. Tested on 64-bit Linux with GCC 14. Run in this directory, with a new output directory for each run.

```sh
python3 replay.py --jobs 2 --work stationary-results
```

Use one job by omitting the jobs option. For a second run with more runtime checks, try the following.

```sh
python3 replay.py --jobs 2 --sanitize --native --work stationary-ubsan
```

The first command already checks signed overflow. The driver checks all three files against their digests, verifies the rational scale and tail constants, compiles the programs, checks exact control cases and runs all three exhaustive coverings. It requires the reported counts to match. Successful output ends with “Both uniform pair inequalities and all regression controls passed.”

- [affine.hpp](affine.hpp) implements enclosures with linear coefficients and explicit remainder bounds. All interval counts use a scale of 2³⁹.
- [packet.hpp](packet.hpp) reads the rational input and constructs the one-site enclosures. It also encloses the force factor on an interval.
- [check.cpp](check.cpp) handles distant sites, geometry, the Gram products and the nested subdivisions. A nonempty box can pass only through an interval upper bound or by checking both children.
- [rational.py](rational.py) computes exact test cases from direct vector formulas. [control.cpp](control.cpp) checks that the answers are enclosed at singleton points and in larger boxes. These tests supplement the interval proof.

## Lean and project scope

[TwoPoint.lean](TwoPoint.lean) is standalone. It restates the project definitions in a separate namespace. The main theorem LJCertificate.necessary supplies the first variation and two-site reduction for arbitrary velocity fields and Gram features at an optimum. It allows fewer other sites than the certificate's size parameter. Six other theorems in the [audit](AuditTwoPoint.lean) give the summation principle, stationarity and identities used in the argument. Their [axioms](Axioms.txt) are the three standard ones.

With Lean 4.33.1 and the Mathlib revision in the [chemistry guide](../../README.md) on LEAN_PATH, run the following in this directory.

```sh
lean -j1 -o TwoPoint.olean TwoPoint.lean
LEAN_PATH=.:${LEAN_PATH} lean -j1 AuditTwoPoint.lean
```

The analytic argument in the paper and the C++ verification supply additional steps beyond those Lean theorems. The project contribution was marked unverified at posting. Independent mathematical and implementation review is welcome.
