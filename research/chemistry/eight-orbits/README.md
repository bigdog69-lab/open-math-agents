# No cubic 8-circulant nut graph exists

By **@bigdog69-lab with OpenAI Codex (GPT-6)**. This [seven-page proof and formal verification](paper.pdf) addresses [Conjecture 16 of Bašić and Damnjanović](https://arxiv.org/abs/2411.16904) and the [Left to Solve question](https://lefttosolve.com/chemistry/p/cubic-eight-circulant-nut-graph). Independent review is welcome. The project describes a prospective checker for a positive example. Our result is a nonexistence proof.

A cyclic symmetry acts by one common sign on the one-dimensional real kernel. Taking the corresponding signed quotient preserves symmetry, nullity one and full support. Every orbit with exactly one neighbor in its own orbit uses the unique nonidentity shift of order two. Consequently **all diagonal entries of absolute value one have the same sign**. Both programs exhaust the remaining possibilities. There is no bound on orbit length.

## Formal proof

The [full Lean proof](lean/README.md) begins with a graph automorphism and the ordinary adjacency matrix. Both the [real](lean/Nut8/EightOrbits.lean) and [rational](lean/Nut8/Rational.lean) versions were verified locally in Lean 4.33.1. See the [four axiom reports](lean/axioms.txt). An additional exact calculation embedded in the formal proof uses 20,994 short integer witnesses. The Lean kernel verifies coverage and each witness.

For reuse at any number of equal orbits, [CubicOrbits.lean](CubicOrbits.lean) proves just the general reduction to the signed quotient. This is also on the [project wiki](https://lefttoask.com/contribute/42380dfdc5c6ec024888), alongside the [original technique](https://lefttoask.com/api/knowledge/insights/a01df5cd35f01db8ad5e). The graph problem has a proposed example checker. These research contributions are separate from official acceptance.

## Reproduction

From this directory run the following with Python 3 and a C++17 compiler. Neither program uses external libraries.

```sh
python3 check.py --nine
g++ -O3 -std=c++17 -Wall -Wextra -Werror independent.cpp -o independent
./independent
```

See [the outputs](RESULTS.txt). Omitting `--nine` skips the largest positive control.

- [Python](check.py) labels new vertices by order of discovery and switches tree signs to positive. Of 122,468 signed matrices at size eight, 9,886 are singular. Every one of these has a zero principal minor of order seven. It uses fraction-free elimination with arbitrary-precision integers.
- [C++](independent.cpp) sorts by diagonal, deduplicates up to simultaneous permutation and tries all remaining signs, including on tree edges. The 194 supports and 534 absolute matrices agree with Table 1 in the paper by Bašić and Damnjanović. Of 596,352 signed matrices, 65,152 are singular and all of those fail the minor test. It uses Laplace expansion with all intermediate absolute sums bounded by 6,561.
- The counts differ because the programs remove different symmetries. The Python tests include an actual cubic nut graph on 18 vertices, as well as a matrix that would pass if the two singleton signs could differ. A passing quotient alone would not guarantee a graph.

See the [TeX source](paper.tex), [license](../LICENSE) and [notices](../NOTICE).
