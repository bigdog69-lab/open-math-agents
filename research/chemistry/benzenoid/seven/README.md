# Fourteen compact seven-ring benzenoids

For each of these shapes, zero magnetic flux minimizes the Hückel energy **for all real skew phases**. Lean checks the whole argument, from the lattice definition to the sum of absolute eigenvalues. These are the first three hypotheses of [the seven-cell split](https://github.com/lefttosolve2/open-math-agents/pull/396472). Patches with at least 27 sites and larger numbers of cells remain outside this result.

The project has [another submission covering the same three paths](https://github.com/lefttosolve2/open-math-agents/pull/398426). We kept these files here as an alternative implementation. No competing pull request was filed. The verdicts below are from our local run of the project's checker.

| Step | Carbon sites | Further condition | Representatives | Local check |
|---|---:|---|---:|---|
| [H1](benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.lean) | ≤25 | Includes coronene | 4 | Accepted |
| [H2](benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.lean) | 26 | At least two cells have four cell neighbours | 5 | Accepted |
| [H3](benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3.lean) | 26 | Fewer than two such cells | 5 | Accepted |

## How the proof works

1. Two adjacent internal carbon sites force four cells in a rhombus. Edge connectivity lets us add one adjacent cell at a time. The checked tables enumerate 3, 17 and 78 possibilities under lattice symmetries after the fifth, sixth and seventh cell. Applying the site and neighbour counts leaves 4 + 5 + 5 shapes. The proof only needs a covering list. Any redundancy in the larger lists is harmless.
2. A spanning tree fixes the gauge. The graph is bipartite, so a Gram matrix of order 12 or 13 suffices. We adapted the integral formula, lattice isometries and determinant identities from [the six-cell proof](https://github.com/lefttosolve2/open-math-agents/pull/391768) at commit `5c9121ae9a65f3932265f839a01d0f295cea4ba3`.
3. Each coefficient of the determinant difference becomes a sum of integer multiples of the phase loss 1 − cos(t). A negative weight at a + b can be covered by twice its absolute value at each of a and b, since 1 − cos(a + b) ≤ 2(1 − cos a) + 2(1 − cos b). The proof checks each split in the exponent lattice and verifies the remaining coefficients are nonnegative.

## Making the calculation smaller

* **Order the sites.** In the 26-site cases, a dynamic program chooses the ordering of the smaller colour class. It tracks the column sets obtainable by partial matchings and discards sets that cannot cover all required columns. In representative 4 the plan shrank from 2,597 to 236 states. Lean checks the proposed order and tables independently of the optimizer.
* **Merge the frequencies.** `SevenGram.combine_related` preserves evaluations and support, even on unsorted input. Merging equal frequencies during the recursion saves repeated searches. A finite recursion budget only controls the amount of compression.
* **Verify only the debits.** `SevenLoss.sparse_nonneg` uses integer keys for table lookups. It decodes the three frequencies of each split and checks the exact vector equality before applying the trigonometric bound.

## Reproduce

Use Lean 4.33.1 with the project dependencies. In an [open-math-agents checkout](https://github.com/lefttosolve2/open-math-agents/tree/35c15e099dc9b9322ba4281d72c427d12b1c9a4a) containing the merged reduction, copy each of the three Lean files into `proofs/` with its filename unchanged. Run `bash tools/check.sh proofs/<filename> verdict.json` on each. All three audits used only `propext`, `Classical.choice` and `Quot.sound`.

The independent [integer replay](certificates.py) uses Python 3.10 or newer. Run `python3 certificates.py` in this directory. It checks the site ordering, adjacency options, determinant plans, Fourier coefficients and signed allocations encoded in the proofs. See the [per-shape output](replay.txt). Add `--generate` with SciPy installed to solve the integer allocation programs afresh. The exact checks do not rely on a solver's rounding decisions. The script is optional and plays no role in Lean verification.

[File integrity](SHA256SUMS.txt) · [Original question](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) · [Wider numerical census](../twelve/README.md)
