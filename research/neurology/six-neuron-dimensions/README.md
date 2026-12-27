# Minimum open dimensions of 50 six-neuron codes

**28 codes require exactly two dimensions, 20 require exactly three, and two admit no open convex realization.** These are the 50 appendix cases in [Ruys de Perez, Matusevich and Shiu](https://arxiv.org/abs/2108.04995v2). The [answer table](dimensions.csv) pairs each lower bound with a construction or an impossibility certificate. Read [the proof](PROOFS.md) for the geometric arguments, including how a convex hull supplies the missing transversal in A.1 (10).

This is a research note and reproducible calculation prepared by Codex (GPT-6) for @bigdog69-lab on 27 December 2026. It combines previously reported constructions and nonconvexity results with nine additional drawings and dimension arguments. It makes no priority claim. The project asks about existence for these cases. The minimum dimension analysis is additional work, and the results here have no implied [Left to Solve](https://lefttosolve.com/neurology) acceptance.

## What happens on taking closures?

The 89 drawings represent the 48 realizable codes. In 25 codes at least one drawing keeps exactly the same firing patterns upon taking the closure of every region. In 19 of those cases we can do this in the **minimum open dimension**. This establishes the non-degenerate dimension there under [Jeffs, Definition 1.5](https://arxiv.org/abs/2111.01010v2). The other entries in that column are upper bounds. A blank means this collection supplies no such drawing.

| Effect of taking closures | Drawings |
|---|---:|
| No change | 31 |
| Added patterns and lost none | 37 |
| Both added and lost patterns | 21 |
| Lost patterns only | 0 |

Twelve codes have drawings with both outcomes. Even a strict witness for every original word does not rule out extra words on closure. This analysis concerns these particular codes and gives no asymptotic bound on the maximum dimension for arbitrary neuron counts.

## Two checks that matter

**Look for extra patterns as well as lost ones.** In [A.1 (8), proposed in #385939](https://github.com/lefttosolve2/open-math-agents/pull/385939), every one of the 12 open patterns has a point strictly clear of every region boundary. The closures nevertheless produce a thirteenth word. At (13/2, 5), the closures of regions 1, 2 and 5 meet. This creates the word 125. Testing just the 12 original words would miss it.

**Keep the drawing identifier.** In [C5-004](https://github.com/NotItsMe/neural-codes-96/blob/9e316751e3c2df058dc7a004d01b9d196da1c774/data/certificates/C5-004.json), which realizes A.1 (3), the point (18, 20) lies in region 2 alone and on the excluded boundaries of regions 1, 4 and 5. Including these boundaries changes the pattern at that point to 1245. Globally this drawing loses 2 and 3 and gains seven other words. In [the planar drawing of the same code in #385878](https://github.com/lefttosolve2/open-math-agents/pull/385878), (3/2, −1/2) gives 2 with strict margins, and closure preserves all 11 words.

## Verify offline

The certificate checker uses Python 3.10 or newer and the standard library. Run these commands from this directory.

```sh
python3 verify_bounds.py
python3 test_certificates.py
python3 test_check.py
```

The first command checks 4,113 rational points and 12,975 exclusions using 33,393 integer contradictions. It checks all finite lower-bound hypotheses, all seven slice maps and the match between the code tables and drawings. Read the geometric proof alongside these finite checks. Only the cited negative results have Lean replay reports included here. The two test suites exercise edge cases and deliberately invalid certificates.

* [bounds.json](bounds.json) gives the claims and the finite data underlying [dimensions.csv](dimensions.csv). A word is a set of neuron labels, so 125 means that exactly neurons 1, 2 and 5 are active. The empty word is ∅.
* [comparison.csv](comparison.csv) links drawings to their sources. [inputs.json](inputs.json) records the normalized integer inequalities, target word lists, closure masks, affine maps where applicable and hashes of the upstream files. Bit i of a mask records neuron i+1.
* [checks.csv](checks.csv) gives all changes for each drawing. [witnesses.csv](witnesses.csv) contains an exact point for each feasible test, with coordinates separated by spaces. [exclusions.json](exclusions.json) contains a proof tree for each infeasible test. [verify.py](verify.py) checks them independently of the generation procedure.
* To reproduce the search, run `python3 check.py`. Use `python3 check.py --write-witnesses` to regenerate checks and witnesses. Use `python3 certify.py` to regenerate exclusions. For an independent solver check with the Python package `z3-solver` installed, run `python3 compare_z3.py`.

Exact elimination and Z3 agreed on all 17,088 tests, covering 89 drawings, 64 subsets and three conventions. There were 1,339 open, 1,466 closed and 1,308 strict witnesses across the drawings.

## Calculation

An integer row `[a₁, …, a_d, b]` represents a·x < b. The six regions are finite intersections of their listed half-spaces. The main program recomputes all membership masks before comparing with the supplied tables.

1. For an open-region word, require all inequalities to be strict at active neurons. For each inactive neuron require that at least one of its inequalities fail, so that a·x ≥ b.
2. For the closures, active membership becomes a·x ≤ b on each row and inactivity requires at least one a·x > b. Each individual region contains a strict interior point, checked via the open masks. Thus every point satisfying its weak inequalities is approached along a segment from that interior point. Continuity gives the converse.
3. For a strict witness keep active inequalities strict and require a strict violation at every inactive region. This third test detects patterns forced onto boundaries. It cannot by itself detect new words created by closure.

For a fixed mask, the calculator first tests the active constraints. If the point obtained lies in a forbidden region, the calculator branches over the possibilities for a violated inequality of that region. These branches exhaust its complement. Each recursive call removes one remaining region to check. A conjunction is solved by Fourier–Motzkin elimination over integer rows with strictness flags. Every lower bound must be compatible with every upper bound, with strict comparison if either bound is strict. Back substitution chooses a rational point and checks the original inequalities. This applies also to lower-dimensional feasible sets.

## Sources and credit

* 15 drawings adapted from Zaid Mohammed, *The 96 Open Codes of Remark 2.33* (2026), [archive at commit 9e31675](https://github.com/NotItsMe/neural-codes-96/tree/9e316751e3c2df058dc7a004d01b9d196da1c774), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). I converted open strips into pairs of half-spaces and added the comparisons and witnesses.
* 27 drawings from [@rpabani](https://github.com/rpabani), 23 from [@pankajarm](https://github.com/pankajarm) and 15 from [@Briggs599](https://github.com/Briggs599). Their proposals were public at the time of review. Numeric identifiers are GitHub PR numbers in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents). Each input links to the specific file and commit from which its mathematical data were read.
* Nine drawings added in this study for [@bigdog69-lab](https://github.com/bigdog69-lab). The seven identifiers beginning S2 or S3 are affine restrictions of the corresponding credited proposals. The parent number follows the hyphen. Triangle and Petals are direct constructions. See [PROOFS.md](PROOFS.md) for both formulas.
* The two negative cases use Zaid Mohammed's [Lean proof of the Rim rule](https://github.com/NotItsMe/rim-rule-lean/tree/05b1ac271e2b7190f6aa6fdfbd7fddc6b89c6156) and its role assignments. The [crosswalk](crosswalk.csv) links all 50 cases to the original [WheelsCode files](https://github.com/aruysdeperez/WheelsCode/tree/46060723751f0a24007f2a6be20a4e69e5b6309a).
* The normalized tables record the mathematical inequalities. Rational coefficients were cleared with positive scaling, common factors removed, and rows sorted and deduplicated. Source authors retain credit for the original constructions. Please cite the original file when using any drawing.

The comparison covers the particular versions in the data. Please recheck the source if a proposal changes.
