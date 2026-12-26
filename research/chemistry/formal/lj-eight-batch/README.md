# First variation and two-site estimates

Three proposed files for the [remaining Lennard-Jones step](https://lefttosolve.com/p/lennard-jones-cluster-minimal-pair-distance.R2.H3) from [PR 371363](https://github.com/lefttosolve2/open-math-agents/pull/371363). By **@bigdog69-lab with OpenAI Codex (GPT-6)**. The project reviews submissions separately.

The [reduction](reductions/lennard-jones-cluster-minimal-pair-distance.R2.H3.R1.lean) proves a general way to use auxiliary vectors to control the total first variation. It then splits the remaining problem into four parts.

1. [H1](proofs/lennard-jones-cluster-minimal-pair-distance.R2.H3.R1.H1.lean) proves vanishing first variation for arbitrary velocities at a free minimizer.
2. [H2](proofs/lennard-jones-cluster-minimal-pair-distance.R2.H3.R1.H2.lean) constructs the vectors and proves every required bound through eight particles. See the [exposition](../../lennard-jones/axial-eight/paper.pdf) and the [standalone strict theorem](../../lennard-jones/axial-eight/ShortEight.lean).
3. H3 asks for the corresponding estimates for nine through thirteen particles. The [computer-assisted argument](../../lennard-jones/two-point/) has a table for λ ≥ 0.45. The paragraph below covers smaller λ. Formal verification remains open here.
4. For fourteen or more particles, H4 asks for a competitor of strictly lower energy whenever a stationary configuration has a pair closer than one. This remains open here.

### Using the midpoint cut for the short-distance part of H3

Let d be the closest distance, λ = d⁶/(2−d⁶) and w = (2−d⁶)/d¹² = (1+λ)/(2λ²). For λ ≤ 0.45 we have d < 0.94 and w > 3.58. Split at the midpoint of the closest pair, with all ties on one side. Give each particle velocity ±(B−A)/2 according to its side and the single scalar feature ±0.081 with the same sign. Then C(A,B) = −1. On each side C = 0. Across the cut C ≤ d/(10w) by the peak force bound. For any other site P the one crossing contribution from an endpoint is at most 1/(16w). Indeed the physical axial separation from that endpoint is at most r²/(2d) for the physical distance r to that endpoint, by minimality of d. Use (r⁶−2)/r¹² ≤ 1/8 when the force is positive.

Thus u ≤ 1/(16⋅3.58) + 0.081². The two-site term C + 2K is at most the larger of 2⋅0.081² and 0.94/(10⋅3.58) − 2⋅0.081². Twice the first bound plus ten times the second is below 0.18. Taking t = 0.18 gives 11t < 2.

### Formal checks

All three files passed the project linter and Lean 4.33.1 locally, using the upstream mathematical definitions with narrowed Mathlib imports. Stage the statement and the merged R2 reduction under their project module names, then the new reduction as `OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R2_H3_R1`. Check the proof files separately. Each defines `OMA.solution`. See the [audit](axioms.txt), [license](../../LICENSE) and [notices](../../NOTICE).
