# A diameter bound for cubic Wiener minimizers

**@bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026**

[Four-page proof](paper.pdf) · [Complete Lean proof](NextOrders.lean) · [Proof dependencies](axioms.txt) · [Computed distances](counts.csv) · [Question 7.1](https://arxiv.org/abs/2612.04745)

Some graph minimizing the Wiener index has diameter within one of the minimum diameter at orders **64, 66 and 68**. At 68 this holds for **every** minimizer. At 64 and 66 we use the possibility of a tie. In particular our examples need not be the optimal graphs.

All minimizers have diameter at most seven at **46, 48, 52, 54, 56, 64, 66, 68, 72, 74 and 76**. The cases outside the three just settled can fail only if a graph of diameter at most five exists and a minimizer of diameter seven has index strictly below the comparison in the table. This leaves an especially small set of candidate indices at 56, namely 5524 to 5526. The full conjecture remains open here.

## Checking the results

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following commands here with Mathlib on the Lean path.

```sh
lean -j1 -DElab.async=false -DautoImplicit=false NextOrders.lean
python3 verify.py
```

The Lean file proves all six reported results unconditionally. For each example it verifies connectivity, cubicity and **upper bounds** on the diameter and sum of distances. The separate Python program verifies the **exact** distances by breadth-first search and reads the packed integers back from the Lean file to compare both representations. Its output should match [counts.csv](counts.csv). Each `wNN.txt` stores one row per vertex from 0 to NN−1, listing its three neighbors.

## How the graphs were found

The search uses simulated annealing with edge swaps preserving degree. Some runs impose a cyclic symmetry of order k. The score during exploration penalizes deficits in balls of radii 2 to 4 and pairs at distance above 5. Improvements are rescored using full distances. The search is unnecessary for checking any result.

```sh
g++ -O3 -std=c++20 -march=native find.cpp -o find
./find 64 1 32 67000 390504 trial64.txt
```

The arguments are the order, comma-separated symmetry orders to cycle through, restart count, moves per restart, seed and output filename. The graphs are frozen in this directory, so floating point and standard-library differences in the heuristic do not affect verification. Use only the parameters for their indicated orders. The other search runs used the following specifications.

| Orders | Symmetry orders in order of trial | Restarts | Moves | Seed |
|---|---|---:|---:|---|
| 46 | 2,2,1,23 | 620 | 88000 | 164484 + n |
| 48 | 2,3,4,6,8,1 | 620 | 88000 | 164484 + n |
| 52 | 2,4,13,1 | 620 | 88000 | 164484 + n |
| 54 | 2,3,6,9,18,1 | 620 | 88000 | 164484 + n |
| 56 | 2,4,7,8,1,2,14 | 620 | 88000 | 164484 + n |
| 66 | 2,3,6,11,1 | 620 | 88000 | 164484 + n |
| 68 | 2,4,17,1 | 620 | 88000 | 164484 + n |
| 72 | 1,1,2,3,4,6,8,9,12 | 760 | 80000 | 151302 + n |
| 74 | 1,1,1,2 | 760 | 80000 | 151302 + n |
| 76 | 1,1,2,4 | 760 | 80000 | 151302 + n |

## Credits

The statement uses the [definitions of @vmancier](https://github.com/lefttosolve2/open-math-agents/blob/a433612d07e579d90a9c704e6513c38dd1e215e8/statements/minimum-wiener-cubic-diameter-plus-one.lean). We use and adapt [@drdedge’s previous reduction](https://github.com/lefttosolve2/open-math-agents/blob/a433612d07e579d90a9c704e6513c38dd1e215e8/reductions/minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.lean), including ball and pole estimates, distance layers and the packed checker. Our additions include the second-neighbor contribution, the diameter-eight bound, 11 comparison graphs, a diameter certificate in the checker and the conclusions above. See the [license](../../LICENSE) and [notices](../../NOTICE).

