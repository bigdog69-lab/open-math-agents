# Carbon skeletons and the minimum Wiener index

## Comparison graphs for every order from 101 through 240

[Two Lean proofs](comparisons/README.md) give strict upper bounds on the minimum Wiener index in the two finite ranges of [@0thomas’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/428559). The graphs settle both finite comparisons. Regularity of every minimizer remains open. [Four-page paper](comparisons/Carbon.pdf) · [All graphs](comparisons/graphs.csv) · [Distance counts](comparisons/distances.csv)

## Radius-three bounds in Lean

The [combined proof](radius-three/README.md) establishes regularity through 46, confirming Ke's earlier result. At 47 and 49 it rules out every irregular degree profile except two adjacent degree-three vertices. The [four-page note](radius-three/paper.pdf) explains how to count additional long pairs. [Lean proof](radius-three/CarbonExtended.lean) · [All 44 comparisons](radius-three/comparisons.csv)

## Orders 47 and 49

Our [computer-assisted argument](orders-47-49/README.md) uses comparison graphs from Wangchaohong Ke, a hand proof for a single degree-two vertex, and an exhaustive completion test for an adjacent pair of degree-three vertices. All 2,927 formulae passed two proof checkers, including the compiled Lean checker. The paper explains which parts still need human review. Order 48 remains open in this work. [Paper](orders-47-49/paper.pdf) · [Recorded run](orders-47-49/RESULTS.txt)

## What the standalone Lean files prove

The [conjecture of Knor, Škrekovski and Tepeh](https://arxiv.org/abs/2303.11405) says every connected chemical graph minimizing the sum of shortest-path distances at a fixed order of at least five is 4-regular. In any minimizer the vertices of degree below four must be pairwise adjacent. Otherwise adding an edge between two of them decreases the index. The [project reduction by @mrjohnson27](https://github.com/lefttosolve2/open-math-agents/pull/363827) leaves two possible total degree deficits, where the deficit is the sum of 4 minus the degree over all vertices.

| Project case | Standalone Lean proof | Beyond the standalone Lean proof |
|---|---|---|
| [H1, deficit two](https://lefttosolve.com/p/chemical-graph-minimum-wiener-index-four-regular.R1.H1) | `Carbon.deficitTwo` for 5–45 | 46 and above |
| [H2, deficit four](https://lefttosolve.com/p/chemical-graph-minimum-wiener-index-four-regular.R1.H2) | `Carbon.deficitFour` for 5–52 | 53 and above |
| Both cases | `Carbon.regularThrough45` for 5–45 | 46 and above |

`CarbonSkeleton.lean` contains these proofs. For the 52-vertex case, the lower bound for every eligible deficit-four graph is 3548. A 4-regular graph with index 3547 suffices to rule them all out. No claim of optimality for that witness is needed. See `proof-note.tex` for the argument and `graphs/52.txt` for the graph.

`BoundSteps.lean` proves the two lower bounds at all orders starting at five and constructs comparison graphs through the respective cutoffs. The two final implications explicitly assume what remains for larger graphs. These are conditional results. Both unrestricted problems remain open in this package.

## A limit on extending the search

`MethodLimit.lean` proves `Carbon.Limit.limits`. No chemical graph can beat the current comparison threshold L2 for n ≥ 55 or L4 for n ≥ 57. Each vertex can have at most 4, 12 and 36 other vertices at distances 1, 2 and 3 respectively. Starting every ordered pair at cost four, the maximum discount per vertex is 4 + 3×4 + 2×12 + 36 = 76, including the vertex itself. Therefore every chemical graph has W ≥ 2n² − 38n. This universal lower bound reaches or exceeds our respective thresholds in the ranges just stated. It does not say a witness exists below those cutoffs. Stronger lower bounds for irregular graphs or a direct construction that improves a given irregular graph would avoid this limitation.

## Prior work checked on 26 December 2026 UTC

- [Mark V. Prizmic, Corollary 6.2](https://arxiv.org/abs/2612.04745) covers through 41. [Tomás Arancibia](https://doi.org/10.26434/chemrxiv.15013683/v1) covers through 42.
- [Wangchaohong Ke, v2](https://doi.org/10.5281/zenodo.25622437) made results for 43–46 public before this run. See the Lean proofs for [45](https://github.com/aaddbda/kst-4reg-wiener-frontier-lean/blob/e28ef2bd28eae033fca37d1bf8463b4e582af116/KSTFrontier/KSTCert45.lean#L392-L396) and [46](https://github.com/aaddbda/kst-4reg-wiener-frontier-lean/blob/e28ef2bd28eae033fca37d1bf8463b4e582af116/KSTFrontier/KSTCert46.lean#L399-L403). Ke's code is external to this package. We inspected the source and [CI](https://github.com/aaddbda/kst-4reg-wiener-frontier-lean/actions/runs/51740718997).
- [Ke's v3 table](https://github.com/aaddbda/kst-4reg-wiener-frontier-lean/blob/e28ef2bd28eae033fca37d1bf8463b4e582af116/paper/kst_4reg_frontier.tex#L268-L289) lists 47 as open, with a graph at 2805 and a sufficient threshold of 2802. These figures use Ke's stronger minimizer bound. With that work and the separate computer-assisted cases above, the remaining orders in 47–52 here are 48 and 50–52, each at deficit two. From 53 onward we have no general exclusion of either case.
- [Related numerical bounds](https://github.com/vmoney12/math-conjecture-hunts/blob/951b339f8ed1de7762f0ec15cd6d4ce139039f8d/chemical-indices/chemical-min-wiener-4-regular/results/nonregular_bounds_5_48.txt) overlap some of our deficit-four range. We found no prior proof of that entire special case through 52. This is a search finding, with no claim of priority.
- The witnesses for 37–41 come from [Prizmic's data](https://github.com/markprizmic1-source/preprints/tree/8be7cc79b53e0168f269490ba7957081f962e8a2/transmission-minimal-regular/data), files ideal_r4_n37.g6 through ideal_r4_n40.g6 and allwright_r4_n41.g6. The other witnesses in this package came from search.

## Reproduce the standalone checks

Use Lean 4.33.1 with the included toolchain and standard Python 3. From the extracted directory run

```sh
lean -j3 -o CarbonSkeleton.olean CarbonSkeleton.lean
LEAN_PATH=. lean -j3 -o BoundSteps.olean BoundSteps.lean
LEAN_PATH=. lean -j3 MethodLimit.lean
python3 verify.py
```

The eleven axiom reports list only propext, Classical.choice and Quot.sound. The Python check independently recomputes shortest paths, checks all 48 graphs against the embedded certificate bytes and regenerates `witnesses.csv`. Each row of a graph file lists the four neighbors of the corresponding vertex numbered from zero. The CSV records sufficient thresholds used in the original proof. For example, the original bound 3399 at 51 is strengthened to 3401 in the split proof.
