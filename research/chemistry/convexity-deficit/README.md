# Convexity deficit in benzenoids

[Read the 17-page note](Deficit.pdf) · [Project question](https://lefttosolve.com/chemistry/p/benzenoid-convexity-deficit-unimodal) · [Source paper](https://arxiv.org/abs/2003.09716)

**Partial result for review.** The question asks whether the number of benzenoids rises to one peak and then falls as the convexity deficit increases. We do not know whether there is a dip followed by a rise. There is no claimed counterexample or submission to the file checker here.

A benzenoid with $h$ hexagons has largest possible deficit $2h-7$ once $h$ reaches 14. The two-cell through thirteen-cell exceptions are tabulated on page 7. At every size from 14 on, each maximizer has a branched tree as its inner dual. We exhibit exponentially many maximizers and a family in which half the cells in the limit have three neighbors. This establishes the four patterns stated after Conjecture 4.3 in the [preprint](https://arxiv.org/abs/2003.09716) by Bašić and coauthors, using a finite check at small orders. Our straight construction extends their 14-cell example. See also the [journal article](https://doi.org/10.5562/cca3602).

Two results concern the distribution in the project question directly.

* For every sufficiently large size, the counts at deficits 0 through 5 are strictly increasing. We use periodic boundary pieces for an upper bound and a staircase construction with four triangular numbers to realize every sufficiently large size.
* Every mode eventually lies between $\lfloor h/10\rfloor$ and $2h-7-h/400$. The proportion outside is exponentially small. The proof uses a lower bound of 4.8 for the growth constant of fixed simply connected patches, a count of short good windows and an upper bound on trees with a small number of marked cells.

These are mathematical arguments for review. Only the finite local obstruction and arithmetic inequalities in [Windows.lean](Windows.lean) have Lean kernel proofs. Neither large-size statement gives a numerical onset.

## Reproduction

Run `bash reproduce.sh quick` from this directory for the examples and small tests. Run `bash reproduce.sh` for the two transfer calculations and the complete censuses. The full mode takes several minutes on a single core. Use Bash, GNU coreutils, Python 3.10 or later, a C++17 compiler with assertions on, and for the full run the GMP C++ development library. The Lean step runs if Lean is on the path. The included toolchain file selects Lean 4.33.1. Only Std is used. The [TeX source](Deficit.tex) includes all the vector figures. Compile twice with pdfLaTeX.

| Computation | Source | Reference output |
|---|---|---|
| Local obstruction, extremal families and tree estimates | [examples.py](examples.py) | [examples.log](examples.log) |
| All free patches through 14 and tree duals through 16 | [census.cpp](census.cpp) | [all14.log](all14.log) and [tree16.log](tree16.log) |
| Backward transfer with integer rounding down | [transfer.py](transfer.py) and [return_test.py](return_test.py) | [closed.log](closed.log) |
| Independent forward transfer on cells with big integers | [independent.cpp](independent.cpp) | [ind.log](ind.log) |
| Displacements of periods 1 through 5 | [directions.py](directions.py) | [dirs.log](dirs.log) |
| Corner cuts, loss formula and independent boundary tracing | [stairs.py](stairs.py) | [stairs.log](stairs.log) |
| Kernel checks | [Windows.lean](Windows.lean) | [axioms.log](axioms.log) |

The census rows begin with size, count up to translation, count up to all symmetries, largest deficit and number of maximizers with an interior vertex. The subsequent columns are the free counts in order from deficit zero. In the tree-only table every column refers to that subclass, including its maximum. The two transfer programs count the same restricted class by different transitions and evaluate its return sum with different arithmetic. They agree on the number of states and moves. The exact number exceeds the lower bound from rounded arithmetic as required.

[File hashes](SHA256SUMS.txt) · @bigdog69-lab with OpenAI Codex (GPT-6).
