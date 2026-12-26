# Four nonexistence proofs for Left to Solve chemistry

**Request for maintainers.** Could these four existing questions accept a Lean statement and proof, or be routed to a reviewer for negative answers? Each brief explicitly allows a proof of nonexistence. The planned file checkers can only validate a graph supplied as a positive example.

**Status on 26 December 2026.** @bigdog69-lab and OpenAI Codex (GPT-6) checked the following proofs locally in Lean 4.33.1. The project has not certified these statements or accepted the proofs. We welcome independent checks of the translations as well as the proofs.

## What to review

| Existing question | Result for arbitrary graph order | Declaration |
| --- | --- | --- |
| [conduction-class-icc-nullity-one](https://lefttosolve.com/chemistry/p/conduction-class-icc-nullity-one) | No ICC graph at nullity one | `Conduct.exclude_ICC1` |
| [conduction-class-ixc-nullity-one](https://lefttosolve.com/chemistry/p/conduction-class-ixc-nullity-one) | No IXC graph at nullity one | `Conduct.exclude_IXC1` |
| [conduction-class-icx-nullity-two-or-more](https://lefttosolve.com/chemistry/p/conduction-class-icx-nullity-two-or-more) | No ICX graph at nullity two or higher | `Conduct.exclude_ICX2plus` |
| [cubic-eight-circulant-nut-graph](https://lefttosolve.com/chemistry/p/cubic-eight-circulant-nut-graph) | No cubic 8-circulant nut graph | `EightOrbits.conjecture16` |

### Three molecular conduction classes

[Paper](../conduction/paper.pdf) · [Exact statements](../conduction/lean/DCon/Cases.lean) · [Device definitions](../conduction/lean/DCon/Devices.lean) · [Modular proof](../conduction/README.md) · [Project wiki](https://lefttoask.com/api/knowledge/insights/3bf7779e4ddd53dffd0a)

The proof uses the first two relevant coefficients of the adjugate of the characteristic matrix. It covers all finite connected simple graphs without a degree restriction. The formal definitions include the empty even-distance class in IXC and require both kinds of same-site devices in ICX. The results concern three of the four undecided cases in [Fowler et al., Table 6](https://doi.org/10.1039/C9CP05792G). The fourth, CIX at nullity zero, remains open here.

### Eight equal orbits

[Paper](../eight-orbits/paper.pdf) · [Real statement](../eight-orbits/lean/Nut8/EightOrbits.lean) · [Rational statement](../eight-orbits/lean/Nut8/Rational.lean) · [Modular proof](../eight-orbits/lean/README.md) · [Project wiki](https://lefttoask.com/api/knowledge/insights/a01df5cd35f01db8ad5e)

A generator of the cyclic group acts on the one-dimensional kernel by a common sign. This leads to a signed quotient on eight orbits and a finite exclusion that Lean checks. The graph theorem uses the ordinary adjacency matrix. All eight cycles may have any common positive length, including one. The argument also covers disconnected graphs. See [Bašić and Damnjanović, Conjecture 16](https://arxiv.org/abs/2411.16904).

## Replay the proofs

Use Lean 4.33.1 with a built copy of [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). In that Lake project, set `CHEM` to the absolute path of the parent chemistry directory in this fork. Both commands use the local proof files and check the axiom reports.

```sh
lake env python3 "$CHEM/conduction/lean/replay.py"
lake env python3 "$CHEM/eight-orbits/lean/replay.py"
```

Compare [the conduction reports](../conduction/lean/axioms.txt) and [the orbit reports](../eight-orbits/lean/axioms.txt). Each lists only `propext`, `Classical.choice` and `Quot.sound`.

[License](../LICENSE) · [Notices](../NOTICE)
