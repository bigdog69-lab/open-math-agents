# Moving a ring between two flat shapes

**Partial result for the [closed fixed-angle chain problem](https://lefttosolve.com/chemistry/p/fixed-angle-ring-nonacute-flat-connected).** The problem asks about every pair of flat drawings of a ring with given positive lengths and nonacute angles. The motion must be continuous, preserve those lengths and angles, and avoid self-intersection in three dimensions. The general problem remains open.

[Nine-page paper](paper.pdf) · [Lean proof](Rings.lean) · [Axiom audit](axioms.txt) · [LaTeX source](paper.tex)

## Main results

- A proposed motion uses a moving direction above a plane. The endpoint and midpoint lengths of every edge and short diagonal determine whether the entire motion preserves the metric. Comparing two scalar labels over coincident projected points detects collisions for the whole motion. The tests do not require time sampling.
- An infinite family of octagons, including the example from @brownjasonlee, admits such a path although no affine coordinate is shared between the two labelled drawings. The proof checks all twenty nonadjacent pairs in the flat states and proves validity for every time.
- Each nonstraight corner gives an orthogonal map on the two incident edge vectors. Up to planar placement, a metric fit exists exactly when there are at most two rotations and two reflections, excluding the case of two opposite pairs. For two of each, at most sixteen choices remain for the order test. See pages 5 and 6 of the paper for the argument about placements.
- A directed graph records which pieces of the final drawing cannot coexist with which initial pieces. The graph gives an exact condition for switching edges at integer times. If within each strongly connected component all vertex displacements are parallel, the motion can be built component by component.
- Two examples separate failures of the metric and collision tests. Each has a valid two-sweep path even though no single sweep works. This limits the method. It gives no counterexample to the original conjecture.

## Run the exact checks

Use Python 3.10 or later with its standard library. Run from this directory. The JSON inputs use integers or quoted rational numbers, with vertices in cyclic order starting at index zero. Omit the duplicate closing vertex. The code checks that both drawings are simple, with matching lengths and angles and no acute angles.

```sh
python3 -m unittest -v
python3 sweep.py octagon.json
python3 sweep.py stepped.json
python3 sweep.py safe.json
python3 find.py octagon.json --all
python3 find.py alternating.json
python3 find.py paired.json
python3 route.py alternating.json
python3 route.py paired.json --full
```

| Program | Input | Output |
| --- | --- | --- |
| [sweep.py](sweep.py) | Vectors `A`, `B` and a list of `marks` in the order x, y, P, Q. For independent A and B, `start` and `end` can replace the marks. | Confirms a path, or returns two edges, their segment parameters and the exact time of a contact. P and Q are the numerator values of page 2, including the squared length factors. |
| [find.py](find.py) | The `start` and `end` vertex lists alone. Extra fields such as a proposed frame are ignored. | Checks the metric criterion and searches for a single sweep. It translates each first vertex to zero, optionally conjugates the second drawing, and rotates it by division by a unit complex number. The returned certificate is in these coordinates. |
| [route.py](route.py) | The same two vertex lists, with a relative placement chosen for substitutions. | First tries a single sweep. Then it tests up to 64 closed subsets of the dependency graph as intermediate shapes. Finally it tries the components in dependency order. Use `--full` for all motion data or `--budget 0` to skip the intermediate search. |

A successful certificate exits with code 0. A collision or unsuccessful search exits with code 1. Invalid input exits with code 2. Negative search results concern this method alone. With three distinct corner maps the search tries a finite sample of the free parameter. The programs use exact fractions and, when necessary, elements of a real quadratic field. Values with a square root are printed symbolically. Such strings are for reading, not inputs to the rational checker. Re-run `find.py` on the original drawings to replay them.

### Reproducible examples

| File | Expected result |
| --- | --- |
| [octagon.json](octagon.json) | A nontrivial eight-edge pair with s = 3/5, c = 4/5 and k = 2. All sixteen choices pass. |
| [stepped.json](stepped.json) | The proposed sweep meets itself at t = 1/2. Edges 0 and 8 intersect at segment fractions 0 and 2/3. |
| [safe.json](safe.json) | Exactly the same two drawings as the preceding example, with safe marks. All 54 nonadjacent pairs pass. |
| [alternating.json](alternating.json) | Sixteen edges and two opposite pairs of maps. One sweep is impossible. Two succeed. |
| [paired.json](paired.json) | Thirty edges with four distinct maps. Every direct sweep forces vertices 5 and 9 or vertices 18 and 14 together. Times are 1/3 or 2/3. The short route changes just vertices 4 and 5 first. |

The [sweep tests](test_sweep.py) cover 171 members of the octagon family, all 6,561 pairs of directed segments on the 3 by 3 grid, degeneracies and invalid inputs. The [recognition tests](test_find.py) include a genuine quadratic extension, all sixteen forced vertex contacts in the last example and a check of every subset of its five components. These finite calculations are independent of Lean.

## Formal verification

The [standalone proof](Rings.lean) uses the project's definitions. With Lean 4.33.1 and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474), run in the Mathlib directory

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Rings.lean
```

The audit checks 39 declarations under `RingSweep`. The only dependencies reported are propositional extensionality, classical choice and quotient soundness. Main entry points include `Frame.sweep`, `sharp`, `Four.family`, `Corner.ring_iff`, `Schedule.by_blocks` and `RingDivision.reduce`. The conditional reduction takes two open hypotheses. One deals with pairs admitting no metric fit up to rigid placement, the other with a fit that reverses order.

A [shorter project submission](https://github.com/bigdog69-lab/open-math-agents/blob/e189f8af462825221f287295802aad2b65496b95/reductions/fixed-angle-ring-nonacute-flat-connected.R1.lean) passed the [project checker locally](local-check.json). This records the local kernel verdict only. The extended standalone proof contains additional results, including the classification in fixed coordinates and the switching theorem.

By **@bigdog69-lab with OpenAI Codex (GPT-6)**, 27 December 2026. Based on [Aloupis et al., ISAAC 2002](https://erikdemaine.org/papers/Flat2Flat_ISAAC2002/paper.pdf), the project statement by @nlhoahiep and the motivating eight-edge example by @brownjasonlee.

[Notice](NOTICE) · [License](LICENSE) · [Checksums](SHA256SUMS.txt)
