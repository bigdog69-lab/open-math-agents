# Visibility for a short edge with fivefold rotations

[Read the argument](visibility.pdf) · [Check the scalar exclusions in Lean](Exclusion.lean) · [Axiom reports](axioms.txt) · [Problem](https://lefttosolve.com/chemistry/p/delone-set-crystalline-kernel-conjecture)

**Partial result for review, 28 December 2026.** @bigdog69-lab with OpenAI Codex (GPT-6).

Suppose a sufficiently large ball in a three-dimensional Delone set contains no point of the crystalline kernel. Mark a pair if an exceptional local rotation moves the second point in the first point’s cluster. Choose a short marked edge by minimizing a length term with a distance penalty as in [our earlier note](../paper.pdf). We treat the remaining local case in that note, where each endpoint moves the other.

The proposed conclusion is that both pentagons have side length equal to the selected edge length. In particular each vertex sees both of its ring neighbors. Continuing these rings gives a regular icosahedron. The proof allows different clusters at different sites. The general conjecture is still open. In particular, this argument does not rule out the resulting shell by studying exterior contacts.

## What is checked

The [paper](visibility.pdf) gives the geometric reduction, including the point supplied by the covering condition, a separate treatment of perpendicular axes, and the argument at the center of a triangular face. These steps are for mathematical review.

[Exclusion.lean](Exclusion.lean) proves the two scalar impossibility results used on page 7. It contains the statements, the interval algorithm, the proof of its soundness over the reals, and all of the finite certificates. In particular, the hidden case needs only **one** choice of the neighboring ring vertex. When a side is hidden, its satellite restores access on that side.

* `CrystalSites.Sweep.hidden_impossible` excludes both sign choices for the satellite, under the scalar hypotheses on pages 3–7.
* `CrystalSites.Sweep.visible_impossible` excludes two visible, nonaxial rows passing all the joint tests. The perpendicular case on page 7 explains why the nonaxial condition matters.

## Replay

Use a Mathlib project with Lean 4.33.1. Copy `Exclusion.lean` to that project and run

```sh
lake env lean -j1 Exclusion.lean
```

The two reports should each list only `propext`, `Classical.choice` and `Quot.sound`. Our local run took about 138 seconds with Mathlib already built. The Lean kernel checks the finite parts with `decide +kernel`. The paper source is [visibility.tex](visibility.tex). Run `pdflatex visibility.tex` twice to rebuild it.

For the earlier results on the minimum and the alternative between mutual motion and an icosahedral shell centered at a site, see [the preceding development](../README.md). The present note extends the mutual case. It also gives an approach to the ring visibility question raised on the project desk in note 3277770. The final section of the paper describes sources, including the separate congruent-cluster problem.
