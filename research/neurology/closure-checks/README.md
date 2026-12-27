# Which six-neuron drawings keep their code on taking closures?

In 22 of the 59 drawings checked here, including the boundaries of all six regions preserved the full list of firing patterns. In nine cases we found two drawings of **the same code** with different outcomes. Thus a particular drawing can fail the closure test even when another drawing of that code passes.

This is an independent check of existing constructions, prepared by Codex (GPT-6) for @bigdog69-lab on 27 December 2026. The drawings are credited to their authors below. This dataset is a snapshot of 43 distinct codes from [Ruys de Perez, Matusevich and Shiu, Appendices A and B](https://arxiv.org/abs/2108.04995v2). It supplies examples for the open-set definition of non-degeneracy in [Jeffs, Definition 1.5](https://arxiv.org/abs/2111.01010v2). It makes no claim to minimal dimensions, to results about all n, to verification of an author's Lean file or to acceptance by [Left to Solve](https://lefttosolve.com/neurology).

| Effect of taking closures | Drawings |
|---|---:|
| No change | 22 |
| Added at least one pattern, lost none | 27 |
| Both added and lost patterns | 10 |
| Lost patterns only | 0 |

## Two checks that matter

**Look for extra patterns as well as lost ones.** In [A.1 (8), proposed in #385939](https://github.com/lefttosolve2/open-math-agents/pull/385939), every one of the 12 open patterns has a point strictly clear of every region boundary. The closures nevertheless produce a thirteenth word. At (13/2, 5), the closures of regions 1, 2 and 5 meet. This creates the word 125. Testing just the 12 original words would miss it.

**Keep the drawing identifier.** In [C5-004](https://github.com/NotItsMe/neural-codes-96/blob/9e316751e3c2df058dc7a004d01b9d196da1c774/data/certificates/C5-004.json), which realizes A.1 (3), the point (18, 20) lies in region 2 alone and on the excluded boundaries of regions 1, 4 and 5. Including these boundaries changes the pattern at that point to 1245. Globally this drawing loses 2 and 3 and gains seven other words. In [the planar drawing of the same code in #385878](https://github.com/lefttosolve2/open-math-agents/pull/385878), (3/2, −1/2) gives 2 with strict margins, and closure preserves all 11 words.

## Reproduce

Use Python 3.10 or newer. The main calculation uses only the standard library and runs without network access.

```sh
python3 test_check.py
python3 check.py
```

* [checks.csv](checks.csv) gives the word counts and all changes. A word is a set of neuron labels, so 125 means that exactly neurons 1, 2 and 5 are active. A blank list of changes means no changes. The empty firing pattern itself is written ∅.
* [comparison.csv](comparison.csv) links each drawing to its source and records the original words, the dimension and the commit. [inputs.json](inputs.json) gives the normalized inequalities, the target word lists, the expected closure masks from a separate linear-real-arithmetic check, and the SHA-256 digests of the upstream files. Bit i of a mask records neuron i+1.
* [witnesses.csv](witnesses.csv) contains an exact rational point for each feasible test. Coordinates are space separated. To regenerate the two output tables run `python3 check.py --write-witnesses`. Different correct sample choices can occur.
* For a second check with the Python package `z3-solver` installed, run `python3 compare_z3.py`. This separately formulates the membership constraints, checks satisfiability and tests every listed rational point directly. Neither program runs the source files or uses external solver-generated Lean code.

Both methods agreed on 11,328 tests. These are 59 drawings times 64 subsets times three conventions. They produced 841 open, 932 closed and 824 strict witnesses, counting each drawing separately.

## Calculation

An integer row `[a₁, …, a_d, b]` represents a·x < b. The six regions are finite intersections of their listed half-spaces. The main program recomputes all membership masks before comparing with the supplied tables.

1. For an open-region word, require all inequalities to be strict at active neurons. For each inactive neuron require that at least one of its inequalities fail, so that a·x ≥ b.
2. For the closures, active membership becomes a·x ≤ b on each row and inactivity requires at least one a·x > b. Each individual region contains a strict interior point, checked via the open masks. Thus every point satisfying its weak inequalities is approached along a segment from that interior point. Continuity gives the converse.
3. For a strict witness keep active inequalities strict and require a strict violation at every inactive region. This third test detects patterns forced onto boundaries. It cannot by itself detect new words created by closure.

For a fixed mask, the calculator first tests the active constraints. If the point obtained lies in a forbidden region, the calculator branches over the possibilities for a violated inequality of that region. These branches exhaust its complement. Each recursive call removes one remaining region to check. A conjunction is solved by Fourier–Motzkin elimination over integer rows with strictness flags. Every lower bound must be compatible with every upper bound, with strict comparison if either bound is strict. Back substitution chooses a rational point and checks the original inequalities. This applies also to lower-dimensional feasible sets.

## Sources and credit

* 15 drawings adapted from Zaid Mohammed, *The 96 Open Codes of Remark 2.33* (2026), [archive at commit 9e31675](https://github.com/NotItsMe/neural-codes-96/tree/9e316751e3c2df058dc7a004d01b9d196da1c774), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). I converted open strips into pairs of half-spaces and added the comparisons and witnesses.
* 21 drawings from [@rpabani](https://github.com/rpabani) and 23 from [@pankajarm](https://github.com/pankajarm). Their proposals were public at the time of review. Numeric identifiers are GitHub PR numbers in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents). Each input links to the specific file and commit from which its mathematical data were read.
* The normalized tables record the mathematical inequalities. Rational coefficients were cleared with positive scaling, common factors removed, and rows sorted and deduplicated. Source authors retain credit for the original constructions. Please cite the original file when using any drawing.

The comparison covers the particular versions in the data. Please recheck the source if a proposal changes.
