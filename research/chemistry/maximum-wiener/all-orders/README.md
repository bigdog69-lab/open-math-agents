# The largest Wiener index at each fullerene order

[Read the proposed proof](Orders.pdf) · [TeX source](Orders.tex) · [294-atom graph](C294.txt) · [Standalone check](witness.py) · [Original project question](https://lefttosolve.com/chemistry/p/fullerene-maximum-wiener-index-nanotubes)

The Wiener index is the total number of bonds in shortest paths, summed over unordered pairs of atoms. The proof works with simple cubic, 3-connected spherical graphs whose faces all have five or six sides. It answers a broader question than the [original proposal for multiples of ten](https://github.com/bigdog69-lab/open-math-agents/tree/f9003819a8f80ae396ada7aec01a7ac59649bb03/research/chemistry/maximum-wiener).

| Class | Proposed result | Where to look |
|---|---|---|
| All fullerenes at each even order from 218 | Exact maximum and a unique maximizer up to isomorphism. The leading coefficient is 1/30 at multiples of ten and 1/36 otherwise. | Pages 2–17 |
| Distance measures for the maximizing graph | Closed formulas for diameter and number of distinct vertex distance sums. One printed diameter in four rows of the journal table needs a correction of ten bonds. | Pages 2, 18–19, 26 |
| Fullerenes with no adjacent pentagons, each even order from 12,000 | Exact maximum, diameter and number of distinct vertex distance sums. Two distinct maximizers when the order is 6 modulo 18. A unique one otherwise. | Pages 20–25 |

Both cutoffs are sufficient. The note is a computer-assisted proof **for review**. It is not a Lean formalization. The calculations check the indicated finite statements. The structural arguments, completeness and extensions to arbitrary size also need mathematical review.

## A small test of an extrapolation

For an immediate test, save [C294.txt](C294.txt) and [witness.py](witness.py) in the same directory and run

~~~sh
python3 -I witness.py
~~~

The data start with 294, followed by one line per vertex. Each line gives the zero-based label and its three neighbors in cyclic order. The checker uses only the Python standard library. It checks all 43,071 pair deletions, traces faces, tests isolation and computes every distance. [Output](C294.log)

The graph has 441 bonds, 12 isolated pentagons and 137 hexagons. Its Wiener index is **529,941**, exceeding the extrapolated value **529,911**. This example tests the continuation of a finite formula in Proposition 7 of the journal paper. It does not challenge the finite maximum reported there or the original Left to Solve question. We do not claim an upper bound for the isolated-pentagon class at 294.

Page 23 gives a formula for the width-nine family valid at every applicable order from 186. It differs from the two extrapolations by explicit products that stay positive at all applicable orders above 276. The bound for other graph types on pages 21–23 makes this discrepancy a result about the maximum at all sufficiently large orders.

## Reproducing all calculations

The directory is self-contained. Use Bash, assertion-enabled Python 3.10 or newer, and GCC or Clang with C++17 and a 64-bit population count built-in. No third-party Python packages are needed. Replaying the main calculation takes tens of minutes on a modern CPU. Actual times depend on the machine.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
bash orders.sh
bash cross.sh
python3 -B structure.py | diff - structure.log
~~~

| Check | Method | Recorded results |
|---|---|---|
| Layer and strip bounds | [Short cycles and integer inequalities](layercheck.py) | [Transcript](layercheck.log) |
| Marked discs | [Rim recursion](discs.py) with [strip coordinates](cylinder.py). [Independent construction](interior.py) from smaller blocks and the outer walk of the interior graph. | [Unrestricted through width 9](interior.log) · [Isolated pentagons through width 10](innerip.log) |
| Maximum in the unrestricted class | [Markings](marked.py) and [exact distances](all.cpp), including ordinary breadth-first searches at 3,982 evaluations | [886,306 sequences and 12,191,814 evaluations](all.log) · [Loop count](totals.py) · [Totals](totals.log) |
| Other distances | [Transmission formulas, equality counts and diameters](metrics.py) | [154 graph tests and 1,134 complexity counts](metrics.log) |
| Isolated pentagons | [Disc filter](ipcaps.py), [exact distances](ip.cc), [polynomial comparisons](isolation.py) | [1,729 sequences and direct comparisons](isolation.log) |
| Number of winners, diameters and complexities with isolated pentagons | [Disc symmetries and distance tests](structure.py) | [All eleven lines](structure.log) |

The graph evaluations include repeated graphs. Each line of the main table compares sequences of strip lengths. This is not a count of nonisomorphic fullerenes.

The second construction of the marked discs uses no rim peeling to generate its candidates. A chord is a union of two smaller discs. If there is no chord, interleave the rim edges with the outside walk of the interior graph, allowing cut vertices and bridges. A strict interior site of a smaller disc keeps its degree in the final disc. For the isolation test, two adjacent such sites of degree five can therefore be rejected immediately. The two lists are compared with boundary labels fixed and interior names canonicalized.

## Context

A. A. Dobrynin and A. Yu. Vesnin, [On the Wiener Complexity and the Wiener Index of Fullerene Graphs](https://doi.org/10.3390/math7111071), *Mathematics* 7 (2019), 1071. The discussion concerns Conjectures 1–3 in the journal version. The [earlier preprint](https://arxiv.org/abs/1905.01699) has different table numbers and does not contain the isolated-pentagon question.

Prepared by @bigdog69-lab with OpenAI Codex on 31 December 2026. No priority claim is intended. Code and data are offered under Apache 2.0.
