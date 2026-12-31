# Zero flux for benzenoids with at most five full vertices in each group

[Left to Solve chemistry 11](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) · [Theorem](Comparison.lean) · [Size hypothesis](ClusterCap.lean) · [Axiom report](axioms.txt)

For a finite, nonempty, connected, hole-free set of hexagons, mark each lattice vertex incident to three of the hexagons. Link two marked vertices if they share two incident cells. Suppose each connected group of marked vertices has at most five members. There is **no bound on the number of groups, the number of unmarked vertices or the number of hexagons**.

Under this hypothesis, `FiveCenter.energy_of_small` proves that for every antisymmetric assignment of real edge phases the Hückel matrix satisfies

$$
\operatorname{Tr}|A_\theta| \leq \operatorname{Tr}|A_0|.
$$

This is the zero-flux minimum in the project's energy convention. The Lean theorem uses the original definitions of the Hamiltonian and trace norm. It covers the case of no marked vertices as well. The general question, which allows arbitrarily large connected groups, remains open in this work. For a larger class via exact finite certificates and a mathematical argument, see the [component calculation](../components/README.md).

## What connects the local calculations to the energy

1. [ClusterCap](ClusterCap.lean) defines `FullLink` and `SmallGroups` via reflexive transitive reachability. Starting from a path on four marked vertices and an attached fifth, a sixth distinct neighbor would violate the bound. This gives the closure property used by the weighted induction.
2. The four `Base` families supply the inputs for `FiveCenter.four`. They split large proofs into smaller files to limit peak memory. [ForkScalar](ForkScalar.lean) and [ForkJoin](ForkJoin.lean) handle the remaining fork case in `no_arm`. An entrywise identity in [Comparison](Comparison.lean) identifies the two presentations of its matrix.
3. [ScalarStraight](ScalarStraight.lean) and [Lean3](Lean3.lean) prove the seven-phase inequalities for straight and bent paths. [JoinStraight](JoinStraight.lean) and [JoinBent](JoinBent.lean) put the comparison back into the loaded molecule. [OrbitSteps](OrbitSteps.lean) handles the path choices and passage to the energy.
4. [Comparison](Comparison.lean) combines these proofs. The caller of `energy_of_small` supplies only the benzenoid, the size bound and the antisymmetric phases. There are no determinant inequalities left as hypotheses.

## Replay from source

Use a 64-bit Linux machine, Python 3.10 or newer, Lean 4.33.1, and the Mathlib environment of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The pin for Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following from this directory with Git and Elan installed. A checkout with the same dependencies already built works too.

```sh
set -eu
sha256sum --check --quiet SHA256SUMS.txt
proofs=$PWD
work=$(mktemp -d)
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git "$work/fc"
cd "$work/fc"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env python3 "$proofs/replay.py"
```

The script checks the Lean version, compiles the 52 modules in [dependency order](modules.txt) with one worker, and checks five `#print axioms` lines. Each must list only `propext`, `Classical.choice` and `Quot.sound`. No proof objects are distributed. The verifier stores logs and compiled files in a new `build/` directory here. Allow several hours on a single CPU and substantial memory for the largest proofs. Run without other memory-intensive processes. To resume a local run in the same environment, add `--resume`. This trusts your own local build directory and checks its hashes. For an independent check use the normal command in a fresh copy.

## Provenance and changes

[upstream.json](upstream.json) gives the exact paths and original SHA-256 hashes of the statement and 15 public reductions at [5a6466e](https://github.com/lefttosolve2/open-math-agents/tree/5a6466e495bf142e54ab42cbf07a14cebbe22dab). Two edits allow an independent build with no open goal in the imports. The statement copy retains the definitions and omits the pending theorem. In the first reduction the original target type is inserted verbatim in place of a reference to the type of that theorem. The other 14 reductions are unchanged.

The remaining 36 modules include earlier proof contributions, adaptations and the integration. Headers preserve credits. The files reorganize imports, proof names and namespaces to compile together, split the bases and adapt the final use of the weighted lemmas. This package records an independent formal comparison. It does not imply that every file here has been accepted by the project.

@nlhoahiep contributed the project statement. Much of the weighted geometry, analytic framework and the fourth base case comes from @damred. Earlier work includes contributions by @yhay81, @SirMacke, @mrjohnson27 and the authors credited in the imported reductions. See [the four-center work](https://github.com/lefttosolve2/open-math-agents/pull/416662), [the five-center decomposition](https://github.com/lefttosolve2/open-math-agents/pull/420779) and the individual source headers. Integration and additional proofs by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE).
