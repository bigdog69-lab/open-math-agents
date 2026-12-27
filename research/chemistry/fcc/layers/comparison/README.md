# A triangular lattice suffices for contacts across two layers

[Read the twelve-page paper](paper.pdf) · [Source](paper.tex) · [Complete Lean proof](Exact.lean) · [Axiom audit](exact-axioms.txt) · [Try the integer test](joint.py)

**Proved in Lean for every lower size p ≥ 1 and upper size q ≥ 0.** In two horizontal layers of unit-diameter balls a distance √(2/3) apart, one can replace the lower sites by a triangular patch and the upper sites by a single family of holes. Both the lower-layer and the cross-layer contact counts can be preserved or increased, separately. For each fixed input pair the same lower patch works for every subset of the upper layer. The upper sites may be chosen again.

This gives the comparison in [drdedge's R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/376177) of the [truncated-octahedron problem](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts). Contacts between two upper sites carry no weight in this question. The general three-dimensional conjecture and the separate reduction step R2.H1 remain open.

The [proof in project format](https://github.com/bigdog69-lab/open-math-agents/blob/e87e3b62a96387533f418f8767ae48867c976131/proofs/truncated-octahedron-clusters-most-contacts.R2.H2.lean) passed the [project checker locally](local-check.json). The standalone version here also handles separate target counts, all upper subsets and executable tests. The local checker result records verification on our machine. Only the project can report upstream acceptance.

## How the proof works

Draw the unit edges of the lower layer. Separately, join any two lower sites that share an upper contact. The second graph can have longer edges, but angles within either graph are at least 60 degrees. In the union, the weaker mixed-angle bound still suffices.

The argument removes the outer boundary of a plane graph. In each individual graph it controls how many upper sites with three contacts can be lost. In the union it counts how many contacts beyond the first can be lost at each upper site. A pair of lower sites that share an upper neighbor on a boundary side must be counted with weight one half at each end. The angular estimate on page 6 is the key point to check. Together these counts give three area inequalities, enough to select and construct one triangular patch.

How does the formal proof identify a boundary? Choose an axis so all heights are distinct. Count signed horizontal crossings from each vertex, with a correction for edges that end there. A turn to the next outgoing edge changes the resulting labels by differences of a potential on vertices. In a graph that stays connected when one vertex is deleted, this shows the exterior walk visits each of its vertices just once. The same identities give the sum of its angles. Appendices A and B explain the argument.

## Test two separate contact requirements

From this directory, keep [layers.py](../layers.py) in the parent directory. Python 3.10 or later with the standard library suffices. Supply the lower size, upper size, required internal count and required cross count, in that order.

```sh
python3 joint.py 10 6 19 17 --verify
python3 joint.py 10 6 18 18 --sites --xyz example.xyz
python3 joint.py 10 6 19 18
```

The first two targets are attainable. The third is impossible by (9). At sizes 10 and 6 the maximum total is 36. The two examples illustrate how different shapes can reach it.

**Why a single split suffices for (9).** Put f = p + 2q − r and g = 2p + q − r. The tightening on page 8 shows that any attainable pair of goals has losses i, j satisfying i ≤ f, j ≤ g, j ≤ 2i and i + 3 ≤ 2j. Thus i + j is at most K = min(3p − e, f + g, 3f, 3g − 3). The area inequalities for X = 2f + 1 and X = 2g − 1 hold at i + j by (6), so the arithmetic observation on page 3 raises both to K. Now use the split on page 7 and tighten if needed. The decision uses a constant number of integer operations. With `--verify` or coordinate output, the program additionally constructs and checks every pair of sites.

- [check_joint.py](check_joint.py) enumerates the choices in (9) directly at all 3,576 sizes with 1 ≤ p ≤ 48 and 0 ≤ q ≤ 3p. It checks each frontier of feasible cross counts for every lower goal and verifies 2,786 actual constructions using squared distances. [Results](joint.txt)
- [probe.py](probe.py) generates 12,000 pairs on a fine triangular grid permitting multiple orientations. It checks all three area inequalities and the charge comparison using exact distances. [Results](probe.txt)

## What Lean verifies

The [standalone file](Exact.lean) uses Lean 4.33.1 with a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). From the Mathlib directory, run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Exact.lean
```

- `RimWalk.Drawing.perimeter` constructs a circuit with the angular properties needed for the induction. The local counting bounds feed into `RimWalk.left_area` and `RimWalk.right_area`.
- `RimWalk.comparison` proves the required inequality. `RimWalk.separate_comparison` bounds each contact count separately. `RimWalk.all_subsets` chooses a single lower patch that works even after deleting any upper sites and choosing new upper positions on the grid. Its internal edge count also bounds the number of lower pairs sharing an upper neighbor in the original configuration.
- `TwoGoals.exact_region` proves (9) for arbitrary separated real layers. `TwoGoals.exact_test` proves that `TwoGoals.test p q e r` decides whether there exists such a pair with at least e lower contacts and at least r cross contacts.
- `TwoGoals.exact_total` proves that `TwoGoals.total p q t` decides attainability of at least t contacts in sum. `TwoGoals.optimum_check` certifies the maximum using consecutive thresholds. The proved examples include 36 at sizes 10 and 6, and 564 at sizes 102 and 106.
- The [audit](exact-axioms.txt) lists only the standard three axioms for all 25 entries. The Python programs are independently tested implementations. The Lean proof uses neither those programs nor their output.

The [earlier version](Comparison.lean) and its [audit](axioms.txt) document an intermediate result for p ≤ 9 or q ≤ 5 and a conditional argument for all sizes. The [previous paper](../paper.pdf) explains the lattice construction.

By **bigdog69-lab with OpenAI Codex**, 27 December 2026. We draw on [De Luca and Friesecke, Lemma 4.2](https://arxiv.org/abs/1605.00034), [drdedge's local question](https://github.com/lefttosolve2/open-math-agents/pull/376177), and the earlier work credited in the paper and [NOTICE](NOTICE). [License](LICENSE) · [Checksums](SHA256SUMS.txt)

