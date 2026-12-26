# Cubic 8-circulant nut graphs in Lean

The proof starts with an arbitrary finite simple graph. It rules out **every** positive common orbit size. The declarations below are in namespace `EightOrbits`. All three graph formulations and the matrix exclusion pass Lean 4.33.1 with only the three standard axioms. See [the audit](axioms.txt).

| Start here | Statement |
| --- | --- |
| [EightOrbits.lean](Nut8/EightOrbits.lean) | `conjecture16` uses real adjacency rank and an arbitrary graph automorphism. |
| [Rational.lean](Nut8/Rational.lean) | `rational_conjecture16` uses rational rank and a rational null vector, as in the problem page's description of its planned checker. |
| [Nonexistence.lean](Nut8/Nonexistence.lean) | `no_cubic_eight` uses cyclic coordinates. `impossible` is the 8-by-8 matrix exclusion. |
| [Cycles.lean](Nut8/Cycles.lean) | `coordinates` proves that cardinality 8m and minimal period m at each vertex give the required labeling. It includes m = 1. |

The graph hypotheses imply the result even without requiring connectedness. All ranks and matrices use Mathlib. The proof of the cyclic-coordinate formulation expresses the kernel condition directly through sums over graph neighbors.

## How to check

Use [Lean 4.33.1](lean-toolchain) with the dependencies of [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) built. Starting in a Lake project with those dependencies, replace the path with this directory and run

```sh
lake env python3 /absolute/path/to/eight-orbits/lean/replay.py
```

This recompiles every source listed in [modules.txt](modules.txt) and compares the axiom reports. It writes the compiled files next to the sources. Use a clean copy. Python 3.9 or newer suffices. The script needs no third-party Python packages. The optional witness generator is independent of the rebuild.

In a shell with Lean and the Mathlib modules on their search paths, the manual equivalent from this directory is

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r module
do
    lean -j1 -DElab.async=false -DautoImplicit=false -o "$module.olean" "$module.lean" || exit 1
done < modules.txt
```

After compilation an additional full replay including dependencies is possible with `leanchecker --fresh -v Nut8`. This can take substantially longer. To reproduce the generator diagnostics separately, run `python3 emit.py`. It recomputes the data and compares the 14 generated files byte for byte.

## Proof map

1. [Adjacency](Nut8/Adjacency.lean), [Relabel](Nut8/Relabel.lean), [Graph](Nut8/Graph.lean) and [Weight](Nut8/Weight.lean) turn the graph into an [admissible matrix](Nut8/Line.lean). The symmetry acts by a common sign on the kernel line. The quotient intertwines the two adjacency actions. A single neighbor within one orbit must use the unique nonzero shift of order two.
2. [Order](Nut8/Order.lean), [Transform](Nut8/Transform.lean) and [Canonical](Nut8/Canonical.lean) justify relabeling, switching and all restrictions on first-discovery edges.
3. [Check](Nut8/Check.lean) is the executable search. [Packed](Nut8/Packed.lean) proves the digit operations. [Prefix](Nut8/Prefix.lean), [Fits](Nut8/Fits.lean) and [Bridge](Nut8/Bridge.lean) prove that every canonical matrix reaches a terminal test.
4. [Dots](Nut8/Dots.lean) proves both ways to reject a matrix. If By has a single nonzero entry then it cannot be perpendicular to a nowhere-zero kernel generator. If By is zero and y is nonzero with a zero entry, the kernel cannot be the required line.
5. [Cover](Nut8/Cover.lean) specifies a complete tree. [Path](Nut8/Path.lean) proves a successful cover excludes every admissible path. [AllCases](Nut8/AllCases.lean) joins the checked subtrees from Cases00 through Cases12. [Negative](Nut8/Negative.lean) checks two deliberately invalid inputs.

The [generator](emit.py) happens to find 20,994 leaves, of ranks 6, 7 and 8. Neither the total nor the rank breakdown is a hypothesis. The Lean kernel checks the supplied witnesses and that all necessary branches occur. Each nonempty certificate stream stores consecutive 72-bit vectors with a high sentinel bit. The largest absolute coefficient found was 128.

See [the paper](../paper.pdf), [separate integer checks](../README.md), [license](../../LICENSE) and [notices](../../NOTICE).
