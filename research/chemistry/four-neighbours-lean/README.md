# Four common neighbours of two touching atoms

[Read the seven-page note](paper.pdf) · [See the final theorem](sources/FourNeighbours.lean) · [Rebuild the proof](CHECKING.md) · [View the problem](https://lefttosolve.com/chemistry/p/touching-close-packed-atoms-share-four-neighbours)

**Result.** In a set of points in three-dimensional Euclidean space, let all distances between distinct points be at least 1. If two points a unit apart each have twelve neighbours at distance exactly 1, they have at least four such neighbours in common. The face-centred cubic lattice attains four.

This is the statement of Flatley and Theil, [arXiv 1407.0692](https://arxiv.org/abs/1407.0692), Conjecture 2.2. The final Lean theorem quantifies over arbitrary sets, including infinite ones. The spacing is exact. The proof uses no assumption on the number of contacts at any other point.

The Lean kernel checked the proof locally with Lean 4.33.1. The final declaration uses only `propext`, `Classical.choice` and `Quot.sound`. The [source manifest](SHA256SUMS.txt) covers all 352 modules, including the numeric proofs produced by [generate.py](generate.py). This is a research contribution for independent inspection. Project acceptance, statement review and historical priority are separate questions.

## The geometric argument

The two ingredients concern a set of twelve unit vectors with pairwise distances at least 1.

1. **Local count.** Each vector has four companions at squared distance at most $7/4$. [Statement H1](sources/GeometricReduction.lean#L99) · [Proof](sources/ContactCount.lean)
2. **Covering.** Open unit balls about the vectors cover every point with squared norm in $(1,7/4]$. [Statement H2](sources/GeometricReduction.lean#L107) · [Proof](sources/CoverAnnulus.lean)

Apply the count at the first centre, choosing the second centre as the distinguished neighbour. Each of the four companions must be at distance at least 1 from the second centre. If that distance is greater than 1, covering at the second centre puts the companion strictly within distance 1 of a contact there. Separation forces them to be identical, which contradicts the distance being greater than 1. All four are therefore common neighbours.

## How the calculation works

Suppose one of the two assertions fails. Use a polar axis opposite the distinguished direction. Order points by longitude and express their heights by stereographic radii. Each pair of radial intervals gives a necessary lower bound on angular separation. Around a closed walk the longitude differences sum to zero. A strictly positive sum of lower bounds rules out every configuration in the box.

Each search partitions the least word of radial labels under rotations and reversal by the value of its first four base-four digits. The table counts the splits and the two kinds of terminal nodes in the proof data.

| Estimate | First digits as an integer | Binary splits | Positive cycles | Word or count exclusions |
|---|---:|---:|---:|---:|
| Count | 0–27 | 47,938 | 43,587 | 4,352 |
| | 28–38 | 49,332 | 45,204 | 4,129 |
| | 39–45 | 57,045 | 51,861 | 5,185 |
| | 46–255 | 52,009 | 35,578 | 16,432 |
| **Count total** | | **206,324** | **176,230** | **30,098** |
| Covering | 0–30 | 1,195,499 | 1,181,669 | 13,831 |
| | 31–43 | 1,000,709 | 981,918 | 18,792 |
| | 44–63 | 1,320,468 | 1,285,077 | 35,392 |
| | 64–255 | 1,178,097 | 1,150,578 | 27,520 |
| **Covering total** | | **4,694,773** | **4,599,242** | **95,535** |

The four trees for each estimate have four more leaves than splits. Of the covering cycles, 164 make more than one turn. The gap tables have 17,161 and 49,729 entries. Lean checks every bound, both children of every split and every exclusion. [Section 6 of the note](paper.pdf#page=7) gives the rounding estimates. The [earlier verifier](../two-atoms/README.md) uses a different grid and a different bound on cosine. Its tree counts differ accordingly.

## Sources and credit

- Flatley and Theil posed the conjecture. The formulation and the definition of neighbours are by @nlhoahiep.
- @drdedge gave the geometric reduction and both intermediate statements in [Left to Solve PR 355617](https://github.com/lefttosolve2/open-math-agents/pull/355617).
- @bigdog69-lab with OpenAI Codex developed the two finite reductions, the search, the proofs of the spherical estimates and the companion note. [GeometricReduction.lean](sources/GeometricReduction.lean) adapts the upstream files with named Mathlib imports and writes the conclusion out explicitly. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
