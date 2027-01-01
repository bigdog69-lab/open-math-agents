# Minimum Wiener index for chemical graphs

[Four-page paper](Carbon.pdf) · [All distances and margins](distances.csv) · [Adjacency rows](graphs.csv) · [Project question](https://lefttosolve.com/chemistry/p/chemical-graph-minimum-wiener-index-four-regular)

For **each of 140 orders** there is a connected simple graph on that many vertices, of maximum degree at most four, with Wiener index satisfying the indicated inequality. The Wiener index W is the sum of distances over unordered pairs.

| Orders n | Comparison | Smallest right side minus left side | Lean proof |
|---|---|---|---|
| 101–180 | 36 W + 1090 n + 34190 < 76 n² | 1156 at 159 | [comparisons101](Comparisons101.lean) |
| 181–240 | 12 W + 69 n + 71697 < 26 n² | 386 at 239 | [comparisons181](Comparisons181.lean) |

These are the two finite comparisons [H1](https://lefttosolve.com/p/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.H1.R1.H1) and [H2](https://lefttosolve.com/p/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.H1.R1.H2) in [@0thomas’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/428559). In the reduction, a hypothetical minimizer with the relevant degree deficiencies has a lower bound that contradicts the corresponding comparison. The two further hypotheses concern orders above 240. The original question asks about **all** minimizers. Producing a regular comparison graph of small index leaves that question open.

### Check independently

Run these commands in this directory with Python 3.10 or later. The [verifier](verify.py) uses the standard library. Keep assertions enabled.

```sh
sha256sum -c SHA256SUMS.txt
python3 -B verify.py
```

Each row of `graphs.csv` gives the order, a vertex numbered from zero and its four neighbours. The verifier checks adjacency in both directions, simplicity, degree four, connectivity and all distances. It compares the entire histogram for each order with `distances.csv`, and checks the graph bytes and scores against both Lean files. The strict upper limit for W is the largest integer that satisfies the corresponding strict inequality.

### Check with Lean

Use Lean 4.33.1 with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies built. Set `CERT` to this directory before changing to that checkout.

```sh
CERT="$PWD"
cd /path/to/mathlib4
lake env lean -s32768 -DElab.async=false "$CERT/Comparisons101.lean"
lake env lean -s32768 -DElab.async=false "$CERT/Comparisons181.lean"
```

The exact conclusions of the two standalone theorems are at the ends of the files. Each proof reconstructs a simple graph from its packed adjacency lists. It checks that the lists justify the walks used for the upper bound and that all vertices are reached in six steps. In each bit mask, vertex i is represented by bit 8i. Only one bit per byte can be set, so the mask modulo 255 lower-bounds the number of marked vertices. On these graphs the count is exact. No distance table or result from an external solver is assumed. [Axiom reports](Axioms.txt) were obtained by appending `#print axioms comparisons101` or `#print axioms comparisons181` to the respective file.

### Optional search and typesetting

The [C++20 generator](search.cpp) uses degree-preserving switches, simulated annealing and fixed seeds. With GCC 14.2 on Linux, the following reproduced the archive exactly. The search uses floating point for move selection, so paths can vary with the math library. The two checks above use the supplied graphs and integer arithmetic.

```sh
g++ -std=c++20 -O3 -Wall -Wextra search.cpp -o search
./search > replay.csv
cmp graphs.csv replay.csv
export TZ=UTC SOURCE_DATE_EPOCH=1798804800 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error Carbon.tex
pdflatex -halt-on-error Carbon.tex
```

### Credits and scope

@bigdog69-lab with OpenAI Codex, 1 January 2027. The [survey by Knor, Škrekovski and Tepeh](https://arxiv.org/abs/2303.11405) discusses the underlying problem. The thresholds are due to @0thomas. An [earlier bound through 52](https://github.com/lefttosolve2/open-math-agents/blob/681af4222d9811d4ecfd15bea7e26f42764ed94c/proofs/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R1.H2.lean) by @longvvy, crediting @bigdog69-lab, also used masks. This contribution supplies new graphs plus the verified byte-counting method. This directory records standalone research results and local checks. The project tracks submission and review separately.
