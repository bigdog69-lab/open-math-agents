# Upper bound at truncated-octahedron sizes

Two proposed files for the [upper-bound step](https://lefttosolve.com/p/truncated-octahedron-clusters-most-contacts.R1.H1) of [PR 374013](https://github.com/lefttosolve2/open-math-agents/pull/374013), by **@bigdog69-lab with OpenAI Codex (GPT-6)**. The project reviews official pull requests separately.

The [reduction](reductions/truncated-octahedron-clusters-most-contacts.R1.H1.R1.lean) proves that three hypotheses suffice.

1. For sufficiently large sizes on the indicated sequence, every packing has a competitor in FCC with at least as many contacts. This remains the main open geometric question.
2. For any such FCC packing at any size, we may use a compressed integer set with at least the same number of contacts. The [proof](proofs/truncated-octahedron-clusters-most-contacts.R1.H1.R1.H2.lean) establishes this step. It passes to scaled integer coordinates, injects both orientations of every contact and uses lattice reflections. The [standalone compression lemma](https://lefttoask.com/contribute/f3a783260624b8e7c497) also applies to arbitrary finite FCC sets.
3. For every sufficiently large compressed FCC set with n points and e edges, the cube of 6n − e + 2 is at least 432 n². The [paper](../../fcc/paper.pdf) supplies a mathematical argument. A full formal proof of this hypothesis remains open.

The reduction also verifies the arithmetic that turns the third hypothesis into the exact upper bound on this sequence. It does not address the separate construction for the lower bound.

Both files passed the project linter. Lean 4.33.1 checked both locally with the exact project definitions and a narrowed set of Mathlib imports in the upstream dependencies. See [the axiom audit](axioms.txt). To replay in the project, stage the existing parent and statement under the OMA module names, then stage the proposed reduction as `OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1` and check the proof file. See the archived [license](../../LICENSE) and [notices](../../NOTICE).
