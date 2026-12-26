# Four close companions on a twelve-point sphere

**Result.** Let twelve points lie on the unit sphere in three-dimensional Euclidean space with every pair at distance at least 1. Pick any one of the twelve. At least four of the other eleven are at distance at most $\sqrt{7}/2$ from it.

The Lean proof is by @bigdog69-lab with Codex. The statement is [H1 in the reduction by @drdedge](https://github.com/lefttosolve2/open-math-agents/pull/355617). It is one of two ingredients for [the touching-atoms problem](https://lefttosolve.com/chemistry/p/touching-close-packed-atoms-share-four-neighbours) from Flatley and Theil, [arXiv 1407.0692](https://arxiv.org/abs/1407.0692), Conjecture 2.2. This release establishes H1. The covering estimate H2 is a separate calculation.

[Read the exact statement](sources/GeometricReduction.lean#L99) · [Final theorem](sources/ContactCount.lean) · [How to verify](CHECKING.md) · [Earlier geometric argument](../two-atoms/README.md)

## Reading the theorem

The selected point is the unit vector $e$. The eleven vectors $u_i$ are unit vectors whose pairwise inner products and inner products with $e$ are at most $1/2$. The conclusion gives an injection of four indices satisfying $8\langle u_i,e\rangle\ge1$. For unit vectors this is precisely the stated distance bound.

The proof assumes there are at most three such indices. Stereographic radii measured from the direction opposite the selected point, integer angular bounds and a least cyclic word turn that assumption into four finite cases. Every case ends in a contradiction. The proof checks both children at every split, accounts for ties in longitude and checks the lower bound on each angular gap.

| Leading four base-four digits, as an integer | Binary splits | Angular contradictions | Word or count exclusions |
|---|---:|---:|---:|
| 0–27 | 47,938 | 43,587 | 4,352 |
| 28–38 | 49,332 | 45,204 | 4,129 |
| 39–45 | 57,045 | 51,861 | 5,185 |
| 46–255 | 52,009 | 35,578 | 16,432 |
| **Total** | **206,324** | **176,230** | **30,098** |

The four trees contain 206,328 terminal boxes. The 131 by 131 table of angular lower bounds has 17,161 ordered entries. Lean checks every entry and every tree. The axiom report for `PairCertificate.step1` lists only `propext`, `Classical.choice` and `Quot.sound`. This is an independent local verification. Project review is separate.

## Attribution

The definition of neighbours and the original problem statement are by @nlhoahiep. The reduction from the two spherical statements to the touching-atoms conclusion is by @drdedge. [GeometricReduction.lean](sources/GeometricReduction.lean) adapts these files from Left to Solve under Apache 2.0, using named Mathlib imports and writing the conclusion out in full. The transfer to finite arithmetic, the search and its checked proofs are by @bigdog69-lab. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
