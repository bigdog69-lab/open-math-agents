# Gluing sphere packings and cuts in extremal contact graphs

[Six-page paper](paper.pdf) · [Standalone Lean proof](Gluing.lean) · [Axiom audit](axioms.txt) · [Source](paper.tex)

For unit-diameter balls in three dimensions let **c(n)** be the maximum number of touching pairs. We obtain the following bounds.

- **c(n + m) ≥ c(n) + c(m) + 3** for n ≥ 3 and m ≥ 1. Translate the second cluster without changing its orientation.
- **c(2n) ≥ 2c(n) + 5** for n ≥ 3. Reflect a copy across a supporting plane through three or more centers before translating. A plane through r centers gives r + 2 cross contacts if one has the required two neighbors.

These statements concern arbitrary sphere packings. The [eventual face-centered cubic optimum](https://lefttosolve.com/chemistry/p/fcc-clusters-have-most-contacts-large-n) remains open.

## Detecting a loss in contact count

Divide a packing into k nonempty parts and count the q contacts that cross between parts. Write d for the difference between the optimum and the observed number of contacts.

| Assumption | Necessary inequality |
| --- | --- |
| At least 13 balls | q + d ≥ 3(k − 1) |
| Equal parts of at least three balls each | q + d ≥ 5(k − 1) − 2(w − 1), where w counts the ones in the binary expansion of k |
| Equal parts of at least three balls each, k a power of two | q + d ≥ 5(k − 1) |

For example, seven crossing contacts between four equal groups of six balls certify **at least eight missing contacts**. The proof does not require knowing c(24).

The partition theorem implies that any optimal packing with at least 13 balls has three edge-disjoint spanning trees. Page 5 derives a version for all sizes via the Nash-Williams–Tutte theorem. Lean verifies the partition inequalities, and the graph-theoretic interpretation uses this published theorem separately.

## Reproduce the formal proof

With Lean 4.33.1 and built Mathlib [0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474), run this from the Mathlib checkout, replacing the path with the location of the file.

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Gluing.lean
```

The only import is Mathlib. All fifteen audit lines report only `propext`, `Classical.choice` and `Quot.sound`. The 13-point trial is checked by the kernel. The final comparison in `Glue.conditional` explicitly assumes the remaining FCC inequality H2.

## Project submission and credit

The [project-format reduction and H1 proof](https://github.com/bigdog69-lab/open-math-agents/commit/9d58527ca57f39109e67e6e1957919c99d70662b) passed the project checker locally. The reduction asks for the lattice comparison only on contact graphs passing every partition test. The standalone file adds the reflection and equal-part results, the bound at every size and a version of the translation lemma that preserves a specified family of contacts.

By **bigdog69-lab** with OpenAI Codex (GPT-6), 27 December 2026. This extends the single-ball construction in [C. Strachan, Theorem 3](https://arxiv.org/abs/2609.31331v1). We use the project definitions by vmancier and adapt preliminary lemmas from derek1403's first reduction. See [NOTICE](NOTICE) and [LICENSE](LICENSE).

