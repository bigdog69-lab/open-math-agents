# CIX conduction requires degree at least six

**[Proof with diagrams](paper.pdf)** · [Problem](https://lefttosolve.com/chemistry/p/conduction-class-cix-nonsingular) · [Axioms](axioms.txt) · [Reusable Lean theorem on LTS Wiki](https://lefttoask.com/contribute/7d8aa4d24116e810d89a)

A finite connected simple graph of nullity zero in class CIX must have a vertex with at least six neighbours. This excludes all chemical graphs of maximum degree three and all graphs of maximum degree four or five, at any order. For unrestricted degree, a [later proof](../family/README.md) constructs examples for every order 18t + 2 with t positive.

Here odd-distance devices conduct, distinct even-distance devices insulate and ipso devices have mixed behaviour. If A is the adjacency matrix, let B be its inverse. The proof uses only the support pattern at distances one and two after translating the polynomial device tests. At the boundary between ipso behaviours the graph induced by the neighbours of the insulating vertex has a full-support null vector summing to one. With at most five neighbours, the equations force a square and an isolated vertex. Two negative weights on consecutive corners force an induced octahedron. Its opposite vertices would be indistinguishable to the adjacency matrix unless each has a different fifth neighbour. The equations at these neighbours force zero diagonal entries on the entire octahedron, a contradiction.

## Lean proof and reproduction

From a Lake project with the dependencies of [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) already built, using Lean 4.33.1, run

```sh
lake env python3 /absolute/path/to/conduction/cix/replay.py
```

Keep the sibling folder [lean](../lean/) in place. The script builds the shared definitions and the proofs of the three singular exclusions, then all twelve modules of this extension. It checks both axiom reports. No graph search enters the formalization.

| File | Role |
| --- | --- |
| [Invertible](CixProof/Invertible.lean) | Exact CIX definition and passage from the polynomial test to the inverse |
| [Star](CixProof/Star.lean), [Five](CixProof/Five.lean) | Local kernel equations and a short proof for degree at most four |
| [Contour](CixProof/Contour.lean), [Square](CixProof/Square.lean) | The only possible neighbourhood at the boundary |
| [Corner](CixProof/Corner.lean), [Span](CixProof/Span.lean) | Constraints at a negative corner |
| [Distinct](CixProof/Distinct.lean), [Oct](CixProof/Oct.lean) | Neighbourhood differences and forced insulation on an octahedron |
| [Six](CixProof/Six.lean) | Final theorems `Conduct.no_CIX_of_degree_le_five` and `Conduct.CIX0.six` |

[LowDegree.lean](LowDegree.lean) is a freestanding extract of the inverse-matrix argument. [LowAudit.lean](LowAudit.lean) checks its main theorem. Compile this pair separately because it reuses names from the modular build.

## Sources

Fowler, Borg, Pickup and Sciriha, [Molecular graphs and molecular conduction: the d-omni-conductors](https://doi.org/10.1039/C9CP05792G), PCCP 22 (2020), Table 6. Birkinshaw, Fowler, Goedgebeur and Jooken, [On Graphs Isomorphic with Their Conduction Graph](https://arxiv.org/abs/2409.13518), sections 2 and 3. See the problem linked above for the precise polynomial device convention.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6). This is a partial result for independent review.
