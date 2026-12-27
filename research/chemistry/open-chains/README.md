# Moving open chains by lifting and tilting

**Theorem.** Take any number of unit-length edges with any prescribed sequence of angles in (0°, 90°]. Any two simple planar realizations can be joined by a continuous three-dimensional motion with all lengths and angles fixed and no self-intersection. This includes arbitrary mixtures of very sharp bends and right angles.

**Six-edge theorem.** Arbitrary positive edge lengths and arbitrary bond angles in (0°, 180°] are allowed with at most **six** edges. The complete proof of this result is in Lean, including the four finite contradictions needed in Theorem G. With any number of edges and acute or right angles, the lengths can rise weakly to a peak and fall weakly thereafter.

[Eighteen-page paper](paper.pdf) · [Theorems A–F](Chains.lean) · [Theorem G](SixFlat.lean) · [Longer chains](LabelCuts.lean) · [Axiom audit](axioms.txt) · [LaTeX source](paper.tex) · [Left to Solve problem](https://lefttosolve.com/chemistry/p/fixed-angle-chain-flat-state-connected)

Section 4 of [Aloupis, Demaine, Meijer, O'Rourke, Streinu and Toussaint, CCCG 2002](https://erikdemaine.org/papers/Flat2Flat_CCCG2002/paper.pdf) specifically mentions the unit-length acute case. This is a **partial result** for the broader unrestricted problem in [Aloupis et al., ISAAC 2002](https://erikdemaine.org/papers/Flat2Flat_ISAAC2002/paper.pdf). We make no priority claim. The proof concerns zero-thickness polygonal chains. It says nothing about minimum clearance for a physical chain of specified thickness.

## What is proved

* `ChainLift.unit_acute` proves the theorem above. In `acute_chain` the lengths can be positive and nondecreasing.
* `five_or_less` covers up to five edges with arbitrary angles and lengths. `peaked` covers unimodal lengths and acute or right angles.
* `short_gap` permits longer chains with arbitrary angles under the test on page 7. The key fact, `consecutive`, is that in each adjacent pair of turns at least one sign can be changed in any raised drawing. Only the common edge needs to change its vertical component.
* `forward_chain` only needs the following tests at a joint between edges $k$ and $k+1$ when edge $k+2$ also exists. The angle $a_k$ is at most 90° and $l_{k+1} > l_k\cos a_k$. This permits certain decreases in length and leaves the last angle arbitrary in (0°, 180°].
* `support_suffices` needs just one favorable drawing of each prefix, as described below. The tests for different prefixes can use different drawings. No condition of simplicity is imposed on these drawings.
* `one_exception` and `gate_witness` give a different sufficient test on heights. They allow isolated descending edges under explicit clearance conditions.
* `Fold.escape` proves that every motion between two specific flat drawings passes through a state where no direction can put the vertices in even weakly increasing order. It also proves such a motion exists.

## A six-edge example

Start at $(0,0)$ and visit $(13,0),(1,5),(-4,-7),(-4,6)$. In drawing A continue to $(-17,6),(-5,1)$. In drawing B continue to $(9,6),(-3,11)$. Divide the coordinates by 13. All edges then have length one. The three sharp angles have cosine $12/13$ and alternate with right angles. This pair does not fall within the tests of [Aloupis and Meijer, EuroCG 2006](https://www.eurocg.org/06/delaunay.tem.uoc.gr/~mkaravel/ewcg06/papers/16.pdf).

The two oriented unit normals at the right angles are equal in A and opposite in B. They must become perpendicular somewhere on any path. At that state an axis along which all edges project nonnegatively would have to project onto each normal with squared component at least $119/169$. The sum of the squares would exceed one. Figure 1 and page 5 of the paper give the geometry and proof.

## How the motion works

Number the edges from zero, with angle $a_i$ at the joint following edge $i$. Once a planar drawing has been placed in the horizontal plane with its first edge facing east, its data are the left and right choices of the turns. Move each edge to a small positive common vertical component $x$ of its unit direction. Adjust the azimuth changes to keep the original angles. The chain then rises strictly. It is simple for **every** turn sequence, even one that would cross when drawn in the plane. We can enter and leave these raised configurations at the prescribed simple endpoints.

To change turn $i$, first arrange the preceding turns so every earlier vertex projects strictly behind that joint along the direction of edge $i$. For acute unit chains, work backwards from $i$. If the next edge has unit projection $q$, the average of the two possible projections one step earlier is $-q\cos a$. Choose the larger. Each negative projection is immediately followed by a larger positive one, and the last projection is 1. Thus every nonempty sum ending at edge $i$ is positive. This strict inequality persists after a sufficiently small lift.

Now rigidly tilt all the edges through $i$ about the joint to increase the vertical component of the incoming edge from $x$ to $y$. The earlier vertices stay below the joint because their vertical gaps become positive linear combinations of the old gaps and the favorable horizontal projections. The rest of the chain keeps its positive slopes and turns about the vertical, remaining above. For $c=-\cos a_i$, the sign of the azimuth change can switch where

$$1-c^2-y^2-x^2+2cxy=0.$$

At $y=x$ the expression is nonnegative. At $y=1$ it equals $-(c-x)^2$, strictly negative if the small lift avoids $c$. At the first root below 1 the two sign choices give the same spatial chain. Reverse the motion with the other choice. Induction on $i$ allows all the preparatory turn changes and their undoing. Intermediate planar shadows may intersect, but the actual path consists entirely of embeddings.

## A checkable reduction for six edges

Theorem E on page 9 reduces a six-edge problem to one motion. Label the five turns 0 through 4. If both relative signs of turns 1 and 3 occur, it suffices to join a single pair across these two classes. The pair may even be in the raised configurations, without simple planar shadows.

* `bilateral` proves Theorem D. Two independent horizontal projections certify a turn change even when tilting one side alone falls short. The proof stops at the first zero of a continuous function and never needs a rate of convergence.
* `six_edges`, `six_tilt` and `six_motion` prove Theorem E and its applications. The argument uses the earlier two-ended test and the fact that unavailable turns cannot be adjacent.
* `spin_lift` proves Theorem F on page 12. After a flat half-turn, all contacts in the new diagram must lie strictly on one side of the pivot line. The proof turns the chain while lifted, avoiding contact. The move works at any length. By `six_spin`, finding one such move on edge 2 or 3 in any simple six-edge drawing proves connectivity for those data.
* Pages 10 and 11 give additional motions by rotations. The one-sided contact test allows several simultaneous crossings in a hypothetical flat intermediate drawing. Overlapping the rotations keeps the actual chain simple.

## Why six edges always work

**Theorem G** on pages 13–16 covers every choice of the lengths and angles. When both relative signs occur, take a simple drawing of each class. In at least one drawing, a half-turn about one of the two middle edges produces a diagram in which all nonadjacent contacts lie strictly on one side of its axis. Theorem F gives the motion, even if the new planar diagram crosses itself.

Suppose all four turns failed. Each outer tip would have to straddle the corresponding pivot axis with its neighbor. A change of terminal bend then places the two intersections of the alternatives on opposite extensions of the pivot edge. The paper reduces the possibilities to four impossible incidence patterns. The [clause generator](six_geometry.py) uses oriented areas with zeros allowed. Every actual obstruction would satisfy its clauses. A [small verifier](check_six.py) checks contradictions by reverse unit propagation. The formal proof in Lean checks all four contradictions as well as the reduction to them. It does not run any Python code or need an external solver.

From this directory, Python 3.10 or newer with the standard library suffices. No solver, network or input data are needed beyond the four supplied certificates.

```sh
python3 -B test_geometry.py
python3 -B check_six.py
```

| Terminal choices after alignment | Certificate | Premises used | Deductions |
| --- | --- | ---: | ---: |
| Far tip changes | [far](far.rup.json) | 398 | 270 |
| Near tip changes | [near](near.rup.json) | 1,038 | 603 |
| Both change, outer with outer | [both0](both0.rup.json) | 1,621 | 708 |
| Both change, outer with inner | [both1](both1.rup.json) | 1,878 | 844 |

Each JSON proof contains a list of **one-based** clause numbers in the generated formula, then a list of deductions. Each deduction gives its literals and the **zero-based** indices for its propagation hints in the selected premises followed by the earlier deductions. The last clause must be empty. The proofs were obtained by trimming CaDiCaL LRAT traces and resolving the reduced instances. Nothing from the solver needs to be trusted. The [tests](test_geometry.py) include 5,184 pairs of segments, all 729 sign choices for the factors in the three-term rule, a need for both axes and checks that malformed certificates are refused.

## What remains for longer chains

[LabelCuts.lean](LabelCuts.lean) gives a formal reduction for **any number of edges**. It also proves its first hypothesis. The definitions `H1`, `H2`, and `LargeCuts` are searchable in that file.

1. Start every simple flat drawing at the origin with its first edge pointing east, in the horizontal plane. The proof moves each drawing there through valid configurations.
2. Retain the turn at $i$ only if it is internal, both length tests fail somewhere on the respective sides, and no strictly positive feasible height profile has $D_i=0$. The height test is independent of the drawing.
3. For each pair of retained nonconsecutive turns, record whether both turn left or both turn right, as opposed to one of each. These comparisons form the label. All other entries are false. Reflecting the drawing preserves its label.
4. **Within a label**, `ChainLift.within_label` proves that any two such drawings are joined. This is H1. A turn that cannot be switched in all raised drawings must be retained. Two such turns cannot be consecutive. Thus their relative orientations match in both drawings. One global reflection if needed makes all of them match individually. Lift, switch all remaining mismatches and descend.
5. **Between labels**, it suffices to cross each nontrivial cut of the finite set of realized labels. For each division into two nonempty parts, choose just one drawing on each side and exhibit one path. Different cuts can use different drawings. The theorem `connect_by_cuts` proves this by considering the set of labels reachable from a given drawing.

At most one comparison can matter at six edges, between turns 1 and 3. The theorem `reduce_large` handles this size using `six_flat`. The final implication `from_cuts` leaves the cut problem only on chains with **seven or more edges**. No existence of these remaining paths is assumed in the unconditional theorems.

## Examples with explicit motions

The sample files are independent of the universal result above. The [six-edge checker](six_edges.py) and its [geometry and interval routines](spins.py) use integer bounds on sine and cosine. The paper explains the checks and how the examples were selected. Every input row below passes one of the sufficient tests proved in Lean. The evaluation of the inequalities for individual rows is in Python. Pages 10 and 11 also give independent rotation arguments, which are unnecessary for the table. An unresolved row is inconclusive.

| First certificate found | [First collection](sample.csv) | [Stress cases](stress.csv) |
| --- | ---: | ---: |
| One side tilted | 20,437 | 0 |
| Both sides tilted | 541 | 0 |
| Lifted half-turn | 17 | 811 |
| **Distinct inputs** | **20,995** | **811** |

The two collections are disjoint. They were deliberately selected and give no general success rate. From this directory, with Python 3.10 or newer, run

```sh
python3 -B test_chains.py
python3 -B spins.py
python3 -B six_edges.py sample.csv
python3 -B six_edges.py stress.csv
python3 -B six_edges.py 9 33 14 67 6 49 11 1 3 1 27
```

The last command takes five bond angles in integer degrees followed by six positive integer lengths. Rational lengths can be rescaled. A tilt witness gives the turn index followed by two triples. For each triple, divide the first two integers by $10^{15}$ to get the horizontal vector. The last entry is the local sign sequence with the first arm edge pointing east. Read prefix edges in reverse order while keeping their vectors, and suffix edges forwards. A zero vector means that side stays untilted.

A lifted-turn witness gives the simple starting code, pivot index, and common sign of the vertical planar coordinates at any contacts of the reflected diagram when the pivot points east.

For an overlap witness, use the sign code, the zero-based pivot edge, two flags telling whether the first and last edges also turn, and the sign of the $y$ coordinate of all contacts with the pivot facing east. The independent double-rotation check in `spins.py` uses the example on page 10. Row 574 of the stress file is an exact touch that a floating-point screen can mistake for a valid drawing.


## Verify the formal proof

[Chains.lean](Chains.lean) includes the configuration and flatness definitions from the [project statement by @nlhoahiep](https://github.com/lefttosolve2/open-math-agents/blob/bb5587a4a8c3bf4a3be63645775c225eb730ee87/statements/fixed-angle-chain-flat-state-connected.lean). It omits the open declaration. The proof checks arbitrary endpoint placements, lengths, angles, adjacent intersections, nonadjacent disjointness and continuity for all times.

Use Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). The eight source files compile in the order shown. Set `src` to the absolute path of this directory. From the built Mathlib checkout run

```sh
set -eu
src=/absolute/path/to/open-chains
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for f in Chains PlaneRules CaseFar CaseNear CaseBoth0 CaseBoth1 SixFlat LabelCuts
do
    lake env lean -j1 -DElab.async=false -DautoImplicit=false -R "$src" \
        -o "$out/$f.olean" "$src/$f.lean"
done
(cd "$src" && sha256sum --check SHA256SUMS.txt)
```

[PlaneRules.lean](PlaneRules.lean) proves the signed-area and separation lemmas. In each of [CaseFar](CaseFar.lean), [CaseNear](CaseNear.lean), [CaseBoth0](CaseBoth0.lean) and [CaseBoth1](CaseBoth1.lean), a `Witness` would give the points, orders, reflections, disjointness and contacts of a blocked diagram. The theorem `impossible` at the end of each file refutes the witness. The intermediate deductions are generated Lean terms, each checked by the kernel. The geometry is easiest to read in the opening definitions of those files and in [SixFlat.lean](SixFlat.lean).

The final theorem `ChainLift.Plane.six_flat` takes arbitrary lengths `l : Fin 6 → ℝ` and angles `a : ℕ → ℝ`. It assumes only that the lengths are positive and the five bond angles lie in (0,π]. The conclusion `connects l a` is the original predicate on all pairs of simple flat states. The verification prints the axiom dependencies for 128 declarations, including the six-edge theorem and the longer-chain reduction. The audit lists only propositional extensionality, classical choice and quotient soundness. The unrestricted conjecture remains open here.

By **@bigdog69-lab with OpenAI Codex (GPT-6)**, 27 December 2026.

[Notice](NOTICE) · [License](LICENSE) · [Checksums](SHA256SUMS.txt)
