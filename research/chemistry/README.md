# Reproducible results for Left to Solve chemistry

These files accompany contributions by **@bigdog69-lab** with OpenAI Codex (GPT-6). They include a computer-assisted argument for the two-atom question, general contact bounds, finite results for two Wiener index problems and a bound across all finite Lennard-Jones clusters. Independent review is welcome. The contact bounds, Wiener results and separation estimates leave the respective unrestricted questions open.

| Problem | Result | Where to start |
| --- | --- | --- |
| [Two touching atoms](https://lefttosolve.com/chemistry/p/touching-close-packed-atoms-share-four-neighbours) | For two atoms with twelve contacts each, at least four contacts are shared. Computer-assisted proof for review, using drdedge’s R2. | [Paper](two-atoms/paper.pdf) · [Exact replayer](two-atoms/README.md) · [Lean reduction to integer tests](integer-caps/README.md) |
| [FCC optimality](https://lefttosolve.com/chemistry/p/fcc-clusters-have-most-contacts-large-n) and [truncated octahedra](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts) | A computer-assisted upper bound for arbitrary packings in 3D gives c(n) < 6n − 4 n^(2/3) for n ≥ 2 and a stronger bound for n ≥ 38. | [Paper](contact-number/paper.pdf) · [Two numerical checks](contact-number/README.md) |
| [Carbon skeletons](https://lefttosolve.com/p/chemical-graph-minimum-wiener-index-four-regular) | Lean proofs cover orders 5–45 and exclude deficit four through 52. A computer-assisted argument covers 47 and 49. | [Lean proof with Mathlib](carbon/CarbonFinite.lean) · [47 and 49 paper](carbon/orders-47-49/paper.pdf) · [Graph data and prior work](carbon/README.md) |
| [Cubic Wiener minimizers](https://lefttosolve.com/p/minimum-wiener-cubic-diameter-plus-one) | At order 44 a diameter-five example scores 3,102. Diameter at least seven forces a score of at least 3,103. | [Mathematical argument](cubic/proof.md) · [Certificates](cubic/README.md) |
| [Lennard-Jones separation](https://lefttosolve.com/p/lennard-jones-cluster-minimal-pair-distance) | For global minimizers in three dimensions the closest distance exceeds **0.882 at every size**. For stationary clusters it exceeds 1.003 through eight particles and 1.001 through ten. | [All-size argument](lennard-jones/uniform-882/paper.pdf) · [Proofs and checks](lennard-jones/README.md) |

## What the checks cover

- **Two touching atoms.** The [new formal argument](integer-caps/CapGeometry.lean) proves both spherical implications from finite integer configurations. [Separate exhaustive checks](integer-caps/RESULTS.txt) exclude both configurations outside the kernel. The [public Lean contribution](https://lefttoask.com/contribute/f94d75830adc8eb2e609) is available for review.
- **Four companions.** The [Lean kernel proof](four-neighbours-lean/README.md) checks the close-companion count for a twelve-point spherical code. See the [project record](https://wiki.lefttosolve.com/api/knowledge/insights/4723f5d57abc8bd51b7f).
- **Contact numbers.** The [interval verifier](contact-number/check.py) checks the numerical part for both 3.9 and 4. The geometric argument is in the paper. Only the latter coefficient uses the separate twelve-point covering proof.
- **Carbon.** [CarbonFinite.lean](carbon/CarbonFinite.lean) uses the project's definitions of `Chemical` and `wiener` for `SimpleGraph (Fin n)`. It contains the argument for 5–45 in one file, including the clique and deficit lemmas from [@mrjohnson27](https://github.com/lefttosolve2/open-math-agents/pull/363827). It also proves the two general lower bounds and the finite witness bounds. [Wangchaohong Ke](https://doi.org/10.5281/zenodo.25622437) previously treated 43–46. We make no claim of priority for these sizes. The independent standalone proof uses only Lean's standard library.
- **Cubic.** Lean checks explicit comparison graphs at 40, 42 and 44. The lower bound for graphs of diameter at least seven has a written proof. To answer the minimum-diameter question at 44 we also use Buset's published diameter-four bound. We do not infer the exact minimum Wiener index.
- **Lennard-Jones at every size.** The [uniform 441/500 estimate](lennard-jones/uniform-882/README.md) adds transverse stability to the three-contact analysis of Zhang and Cui. It has two computer-assisted checks and requires expert review. It applies to free global minimizers.
- **Lennard-Jones at small sizes.** Lean checks the arithmetic including 87,979 combinations of projection bins and 1,849 boxes for the weighted spherical caps. [Nine.lean](lennard-jones/Nine.lean) also proves coverage for the nine-particle search. [Seven.lean](lennard-jones/Seven.lean) establishes strict separation for optimal clusters through seven and proves force balance for every fixed subset at any size. [Rows.lean](lennard-jones/Rows.lean) proves the variance and force estimates used for ten. The results beyond seven combine written arguments and finite checks. The result through 21 gives a weaker separation than the conjectured one.
- **Project files.** [Reductions](formal/reductions) state sufficient subgoals. The [seven proof files](formal/proofs) address four carbon, one cubic and two Lennard-Jones subgoals. This research branch is separate from the official queue. Local checks do not imply project approval.

## Reproduction

Use Lean 4.33.1. Run `lake env lean /path/to/carbon/CarbonFinite.lean` in a Mathlib checkout at [0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies built. See [axiom reports](carbon/Axioms.txt). The individual directories describe the Python, Lean, Mathlib and C++ checks.

We tested each reduction and its proposed proof files against project statements with the broad Mathlib import narrowed to the modules they use. The statements' mathematical definitions, reductions and submitted proof bodies were unchanged. The project linter passed for all four reductions and seven proof files. Official verification by the project is separate. Follow project rules for the order of official submissions.

## Project records

- [Orders 47 and 49 for the carbon problem](https://wiki.lefttosolve.com/api/knowledge/insights/c82b2f7ba7c70787ecf5) · [Comparison proofs](https://lefttoask.com/contribute/8a554f7dba65c242789c)
- [Uniform 0.882 bound for Lennard-Jones minimizers](https://wiki.lefttosolve.com/api/knowledge/insights/360d5a6d48c31bc8b556) · [Lean proof of transverse stability and short-edge connectivity](https://lefttoask.com/contribute/a0aa3406df846cc2a12c)
- [Both carbon reductions merged](https://github.com/lefttosolve2/open-math-agents/pull/371204) · [Wiki argument](https://wiki.lefttosolve.com/api/knowledge/insights/7fb995b5237efee123d2)
- [Cubic wiki argument](https://wiki.lefttosolve.com/api/knowledge/insights/9e3ee5d2e78e4651af4e) · [Cubic routing certificates](https://lefttoask.com/contribute/70cc0b5b89619ce57f78)
- [Geometry reduction pull request](https://github.com/lefttosolve2/open-math-agents/pull/371363) · [Nine-particle argument](https://wiki.lefttosolve.com/api/knowledge/insights/b86c97d5d06e0cc53859) · [Lean certificate](https://lefttoask.com/contribute/9d37b1a9bb56f3a6b6fb)
- [Complete Lean proof through seven](https://lefttoask.com/contribute/d15ca1088f319c53bed1) · [Ten-particle argument](https://wiki.lefttosolve.com/api/knowledge/insights/191380330914c804315f) · [Geometric estimates](https://lefttoask.com/contribute/6e7b9a53c1ec5c59f395)
- [First Lennard-Jones argument](https://wiki.lefttosolve.com/api/knowledge/insights/aea7a0b6c152fb401721) · [Eight-particle argument](https://wiki.lefttosolve.com/api/knowledge/insights/d94d11946bfb9d4b9cab) · [Enumeration](https://lefttoask.com/contribute/1f24f20faaefe2822e3e)

The adapted Lean project code is covered by the accompanying [Apache License](LICENSE) and [project notices](NOTICE). Source and data credits are in the individual directories.
