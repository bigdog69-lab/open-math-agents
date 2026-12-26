# Replaying the Lean proofs

Use Lean 4.33.1 and Mathlib at commit [0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The source files import individual Mathlib modules. The generated proofs use `decide +kernel` for the finite computations.

1. In a writable copy of this directory, run `python3 generate.py` with Python 3.10 or later and a C++20 compiler supporting 128-bit integers. This generates the large numeric Lean files and compares every Lean source against [the manifest](SHA256SUMS.txt). If you have the archive with all Lean sources already included, you may skip generation.
2. From a Lake project with that Mathlib revision and its dependencies built, run `lake env python3 /path/to/four-neighbours-lean/replay.py`. The command verifies all source hashes, builds the local modules and displays the axiom reports. A prepared Lean environment with its search path set also works. The script does not download any dependencies. Allow substantial checking time. Use `--jobs 2` for two independent Lean processes if memory permits.
3. Inspect the terminal theorem and its axiom report. The expected set is precisely `propext`, `Classical.choice` and `Quot.sound`. The result can also be checked by compiling the modules directly with Lean, putting the directory containing the generated sources first in the Lean search path. The scripts use one Lean thread per job and disable asynchronous elaboration to control memory usage.

## What is trusted

The C++ code proposes subdivisions and contradictory cycles. Python encodes them as natural numbers in Lean declarations. Neither program is part of the mathematical trust base. A bad number must still pass the logical checks in Lean. The manifest is for reproducibility only.

- [GeometricReduction.lean](sources/GeometricReduction.lean) contains the two precise hypotheses and the earlier argument using both of them. The complete target is written explicitly.
- [Counting.lean](sources/Counting.lean) proves that the four integer exclusions imply the first hypothesis. Its local definitions are matched by definitional equality in [ContactCount.lean](sources/ContactCount.lean).
- [Spec.lean](sources/Spec.lean) defines the integer constraints. A radius is stored as the floor of 1024 times its stereographic radius. One revolution has 131072 ticks. The geometric proof uses a conservative cosine approximation with ten double-angle steps, rational arithmetic and a scale of $2^{48}$. The four corners of a radial rectangle suffice for the inequality used here.
- [Validate.lean](sources/Validate.lean) proves that every table entry gives a valid lower bound on a directed angular difference. The table also supplies the two child intervals for each radial subdivision. [BitGrid.lean](sources/BitGrid.lean) and [Split.lean](sources/Split.lean) prove membership and coverage for packed boxes.
- [Rank.lean](sources/Rank.lean) excludes a box when every member violates the count, the assigned range, or minimality under rotation and reflection.
- [Cycle.lean](sources/Cycle.lean) excludes a box if a cyclic subsequence requires more than one full turn. [Revisit.lean](sources/Revisit.lean) handles a closed walk with several wraps. Along any closed walk the longitude differences telescope.
- [Tree.lean](sources/Tree.lean) proves the soundness of checking an encoded binary tree. A candidate inside the current box forces failure. Each successful evaluation therefore excludes all candidates in that box.

Every final implication is checked against its original geometric hypotheses. Search completeness follows from the covering lemmas and the checked trees. It does not rely on a claim about which cases an external program visited.

## Checking the two estimates together

Use the default replay for the complete theorem. With `--count-only` the compiler stops after the first estimate. The covering proof is the longer calculation. The generator writes approximately 30 MB of Lean text. Plan for several hours of kernel work and enough space for the local object files in addition to Mathlib. If necessary, raise the shell stack limit to 64 MiB before checking. The scripts never modify Mathlib.

[Covering.lean](sources/Covering.lean) derives the open-ball covering from four integer exclusions, with endpoints handled explicitly. The generated modules `RootB1` through `RootB4` define those four cases. The 324 `PieceB` modules have independent proofs. The four `ExcludesB` modules reassemble them by proved splits, then [CoverAnnulus.lean](sources/CoverAnnulus.lean) checks the implications against the geometric statement. [FourNeighbours.lean](sources/FourNeighbours.lean) applies the original two-step reduction to the resulting theorems.

Inspect the three declarations below. Each should report only the expected three axioms.

- `PairCertificate.step1` gives the count.
- `PairCertificate.step2` gives the covering.
- `OMA.S_touching_close_packed_atoms_share_four_neighbours.main` gives the original conclusion.

The Lean version and Mathlib revision above are the versions used here. To check the revision in a standard Lake project, run `git -C .lake/packages/mathlib rev-parse HEAD` from its root.
