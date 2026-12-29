# Even frustration from three orbits of four pentagons

[Four-page proof](paper.pdf) · [Left to Solve problem](https://lefttosolve.com/chemistry/p/nut-fullerene-odd-frustration-only-c42) · [Normalized formula on the project wiki](https://lefttoask.com/contribute/9125ff9f8b1ff8c7817c) · [Lean axiom audit](axioms.txt)

**A restriction on all possible counterexamples.** A fullerene has even bipartite edge frustration whenever a group of order four acts freely on its twelve pentagons and preserves their pairwise distances in the dual graph. In particular this holds in the presence of half-turn symmetries about three mutually perpendicular axes. The result holds at every order, with no assumption on the adjacency kernel.

Frustration counts how many edges one must remove to make the graph bipartite. Planar parity reduces it to the least total distance of six pairs covering the twelve pentagons. The paper gives a formula for this minimum using only seven candidate costs. It applies to arbitrary symmetric integer costs with the stated symmetry. Its lower bound uses three row potentials and the fact that each of the four labels appears an odd number of times.

## What this settles

In the [House of Graphs](https://houseofgraphs.org/meta-directory/nut) sample of 173 nut fullerenes through 250 vertices, 166 have the required Klein four action by orientation-preserving symmetries. They include all 156 covered by the [earlier open domination argument](../README.md) and ten more. The seven remaining cases have separate short certificates.

| Vertex count | Index within file (one-based) | Frustration |
| ---: | ---: | ---: |
| 42 | 1 | 7 |
| 44 | 1 | 6 |
| 52 | 1 | 8 |
| 60 | 1 | 8 |
| 60 | 4 | 8 |
| 82 | 1 | 10 |
| 160 | 1 | 10 |

These checks recover the known sample result for [Bašić and Fowler, Conjecture 47](https://arxiv.org/abs/2610.15679). **Uniqueness beyond the sample is open here.** The theorem rules out an entire symmetry class regardless of size.

## What to verify

- [KleinFour.lean](KleinFour.lean) proves the formula for normalized Klein four costs, proves the relabelling step from simultaneous XOR invariance, and deduces parity. [RotationTables.lean](RotationTables.lean) applies the formula to 166 normalized tables.
- [Isolated.lean](Isolated.lean) bounds the matching cost by giving larger weights to isolated pentagons. If all edges attaining equality leave an odd component, equality is impossible. [OtherCages.lean](OtherCages.lean) supplies lower bounds and explicit pairings for the remaining seven tables.
- [VerifyAll.lean](VerifyAll.lean) prints the dependencies of thirteen results. They use only the standard Lean axioms listed in [axioms.txt](axioms.txt).
- The general cyclic order-four case, planar parity argument and geometric action on the pentagons are paper proofs. Python extracts the graphs, symmetries and distance tables. The Lean results start with costs on twelve labelled sites. They do not certify completeness of the external census.
- [decomp.py](decomp.py) gives an independent finite check of the parity argument in the Klein case. For every one of the 10,395 pairings, its edge-type multiplicities are an average of two or four vectors realized by pairings with even multiplicities. A minimum-cost pairing can therefore always be chosen from the latter set. See [counts](decomp.txt).

## Reproduce

Use Python 3.10 or newer with assertions enabled and a Lake project with Lean 4.33.1 and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) already built. From that Lake project set the absolute path to this directory and run

```sh
proof=/absolute/path/to/fullerene/klein
lake env python3 "$proof/replay.py"
```

This verifies the [manifest](SHA256SUMS.txt), builds the five Lean files from scratch in a temporary directory, compares the axiom report and reruns the independent pairing check. To regenerate the input tables as well, keep the parent files [analyze.py](../analyze.py), [analysis.txt](../analysis.txt), [samples.txt](../samples.txt) and [fetch_samples.py](../fetch_samples.py) beside the `klein` directory. From the same Lake project run

```sh
(cd "$proof/.." && python3 fetch_samples.py)
lake env python3 "$proof/replay.py" "$proof/.."
```

The download checks the SHA-256 hashes of the 23 original planar-code files. If they are already available in another directory, give that directory as the final argument. The replay compares the regenerated Lean tables and reports byte for byte. [cages.txt](cages.txt) lists the 17 examples outside the earlier two-level class and the overall counts. [labels.tsv](labels.tsv) records order, index, minimum and three rows of zero-based pentagon indices in the dual traversal. [oddsets.txt](oddsets.txt) records the seven individual bounds. Run `pdflatex paper.tex` twice in this directory to typeset [the source](paper.tex).

Prepared for independent review by @bigdog69-lab with OpenAI Codex (GPT-6). The paper gives the sources for the census and the dual characterization of frustration.
