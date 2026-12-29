# The four open classes of molecular conduction at zero energy

**[20-vertex example](family/answer.txt)** · [CIX proof](family/paper.pdf) · [Three exclusions](paper.pdf) · [Exact Lean statements](lean/DCon/Cases.lean) · [Axiom reports](lean/axioms.txt) · [Reusable matrix lemma on LTS Wiki](https://lefttoask.com/contribute/63dfc229fa891eb87f4d)

For a finite connected simple graph, classify the zero-energy devices in three groups. In order, these are odd-distance pairs, distinct even-distance pairs and a site used twice (ipso). C and I mean a nonempty group that always conducts or always insulates. X means mixed or empty. Nullity is the multiplicity of zero in the adjacency characteristic polynomial.

| Left to Solve question | Answer | Lean theorem |
| --- | --- | --- |
| [ICC, nullity 1](https://lefttosolve.com/chemistry/p/conduction-class-icc-nullity-one) | No such graph | `Conduct.exclude_ICC1` |
| [IXC, nullity 1](https://lefttosolve.com/chemistry/p/conduction-class-ixc-nullity-one) | No such graph, including the empty even class | `Conduct.exclude_IXC1` |
| [ICX, nullity ≥ 2](https://lefttosolve.com/chemistry/p/conduction-class-icx-nullity-two-or-more) | No such graph | `Conduct.exclude_ICX2plus` |
| [CIX, nullity 0](https://lefttosolve.com/chemistry/p/conduction-class-cix-nonsingular) | Examples of order 18t + 2 for every positive t | [`CixFamily.cix`](family/CixTheorem.lean) |

The three exclusions apply at every size, with no degree bound. For the [nonsingular question](family/README.md), the 20-vertex example has a checked integer inverse. A [separate Lean proof](cix/README.md) rules out every graph of maximum degree at most five. The results are available for independent review. See the [verification instructions and credits](family/README.md) for the full set of four proofs.

## Why the exclusions hold

The first two possible coefficient matrices of the adjugate of XI − A suffice to decide every device on a singular graph. The first is a scaled projection onto the kernel. Its nonzero columns identify the core vertices, and their proportionality classes determine conduction within the core.

* At nullity one, insulating on edges forces the core to be independent. On the remaining vertices, a scaled product of the adjacency and second-coefficient blocks is idempotent with trace zero. This makes the whole second-coefficient block vanish, so every noncore ipso device insulates.
* At larger nullity, insulating on edges and conducting at distance two force a complete join whenever noncore vertices occur. Each core class then contributes the same amount to the normalized column sum. The noncore subtotal lies strictly between zero and one. A second count leaves just one noncore vertex and forces its ipso device to conduct.

## Rebuild

Use [Lean 4.33.1](lean/lean-toolchain) with the dependencies of [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) already built. In a Lake project with those dependencies, replace the absolute path and run

```sh
lake env python3 /absolute/path/to/conduction/lean/replay.py
```

This compiles all 17 modules in [dependency order](lean/modules.txt) and checks the output of [Audit.lean](lean/Audit.lean). No external computation or graph enumeration is used to prove any formal theorem. Every audited result uses only propext, Classical.choice and Quot.sound. The proofs use rational matrices, ordinary graph distances and a characteristic polynomial for every vertex deletion, including the empty graph.

| Main files | Contents |
| --- | --- |
| [Orders](lean/DCon/Orders.lean), [Minors](lean/DCon/Minors.lean) | Finite and infinite orders at zero, principal minors, Jacobi identity |
| [Layers](lean/DCon/Layers.lean), [Projector](lean/DCon/Projector.lean), [Links](lean/DCon/Links.lean) | Adjugate coefficients, scaled projection and column dependence |
| [Devices](lean/DCon/Devices.lean), [ShortPaths](lean/DCon/ShortPaths.lean) | Polynomial and distance definitions, selection rules, local consequences |
| [Vanish](lean/DCon/Vanish.lean), [NullOne](lean/DCon/NullOne.lean) | Trace argument and the stronger edge-only theorem `fail_ipso` |
| [Many](lean/DCon/Many.lean), [Join](lean/DCon/Join.lean) | Independent kernel directions and propagation along paths |
| [Classes](lean/DCon/Classes.lean), [Totals](lean/DCon/Totals.lean), [Higher](lean/DCon/Higher.lean) | Class partition, strict column-sum bound and distance-one-and-two theorem `no_ICX` |
| [Cases](lean/DCon/Cases.lean) | Literal three-letter specifications, including existence of the required device types |

[CoreVanish.lean](CoreVanish.lean) is a standalone extract of the matrix argument for reuse in other proofs. It compiles separately from the main package and uses some of the same names. Its separate axiom check is [CoreAudit.lean](CoreAudit.lean).

## Independent small-graph test

Run `python3 small.py` with the standard library. The test compares the rule based on the two coefficient matrices to the original polynomial definition for 27,476 connected labelled graphs of orders 1 through 6, including all 408,081 unordered distinct pairs and every ipso device. A signed permutation expansion computes deletion polynomials independently of the recurrence for the adjugate. The square identity, diagonal cofactors and all pass/fail decisions are checked using integers. See [expected output](RESULTS.txt).

## Sources and scope

* P. W. Fowler, M. Borg, B. T. Pickup and I. Sciriha, [Molecular graphs and molecular conduction: the d-omni-conductors](https://doi.org/10.1039/C9CP05792G), PCCP 22 (2020), 1349–1358. Table 6 identifies the four open cases. The preprint is [available from White Rose](https://eprints.whiterose.ac.uk/159006/1/domniconductors.pdf).
* A. Birkinshaw, P. W. Fowler, J. Goedgebeur and J. Jooken, [On Graphs Isomorphic with Their Conduction Graph](https://doi.org/10.46793/match.93-2.379B), MATCH 93, 379–413. [Preprint §3.1](https://arxiv.org/abs/2409.13518) reports the 35 realized, 42 impossible and four undecided classes.
* The three Left to Solve briefs linked above supply the precise polynomial tests and conventions. The proof concerns this model of conduction. It makes no experimental prediction for a particular molecule.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6). Independent mathematical review is welcome.
