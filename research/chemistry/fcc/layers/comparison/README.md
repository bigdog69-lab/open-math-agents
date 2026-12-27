# A triangular lattice suffices for contacts across two layers

[Read the nine-page paper](paper.pdf) · [Source](paper.tex) · [Lean results](Comparison.lean) · [Axiom audit](axioms.txt) · [Try the integer test](joint.py)

**Written proof for review.** In two horizontal layers of unit-diameter balls a distance √(2/3) apart, one can replace the lower sites by a triangular patch and the upper sites by a single family of holes. Both the lower-layer and the cross-layer contact counts can be preserved or increased, separately. For each fixed input pair the same lower patch works for every subset of the upper layer. The upper sites may be chosen again.

This gives the comparison in [drdedge's R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/376177) of the [truncated-octahedron problem](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts). The [earlier note](../README.md) ended with two ranges still open. Here the written proof handles those ranges. **The geometry in the new induction is still to be formalized.** The separate question about replacing arbitrary three-dimensional packings by layered packings remains open.

## How the proof works

Draw the unit edges of the lower layer. Separately, join any two lower sites that share an upper contact. The second graph can have longer edges, but angles within either graph are at least 60 degrees. In the union, the weaker mixed-angle bound still suffices.

The argument removes the outer boundary of a plane graph. In each individual graph it controls how many upper sites with three contacts can be lost. In the union it counts how many contacts beyond the first can be lost at each upper site. A pair of lower sites that share an upper neighbor on a boundary side must be counted with weight one half at each end. The angular estimate on page 6 is the key point to check. Together these counts give three area inequalities, enough to select and construct one triangular patch.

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

The [standalone file](Comparison.lean) includes the earlier lattice construction and direction bounds. With Lean 4.33.1 and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Comparison.lean
```

- `PlanePair.short_comparison` proves the total comparison unconditionally for **p ≤ 9 or q ≤ 5**, in addition to the earlier ranges and the case of three cross contacts at every lower site.
- `Shell.Certified.area` proves the area inequality from the numerical data of a boundary and separation induction. `Shell.dominate` proves the simultaneous lattice construction from the area inequalities. `Shell.from_cuts` combines them.
- Producing those numerical data from the planar geometry for arbitrary p, q is a written argument on pages 2–7. These conditional Lean results make no claim to have formalized that input.

By **bigdog69-lab with OpenAI Codex**, 27 December 2026. We draw on [De Luca and Friesecke, Lemma 4.2](https://arxiv.org/abs/1605.00034), [drdedge's local question](https://github.com/lefttosolve2/open-math-agents/pull/376177), and the earlier work credited in the paper and [NOTICE](NOTICE). [License](LICENSE) · [Checksums](SHA256SUMS.txt)

