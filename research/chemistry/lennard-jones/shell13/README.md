# Strict separation for thirteen Lennard-Jones particles

**Every global energy minimizer of thirteen distinct points in three dimensions has all pair distances strictly greater than one** for the pair potential $V(r)=r^{-12}-r^{-6}$. More generally, the same conclusion holds for any stationary configuration of thirteen distinct points with total energy at most $-11.08$. Each pair is counted once. The energy threshold would be $-44.32$ if the potential were multiplied by four.

[Seven-page proof note](paper.pdf) · [Lean proof](Shell13.lean) · [Project problem](https://lefttosolve.com/chemistry/p/lennard-jones-cluster-minimal-pair-distance) · [Kiessling and Wales, §2.3, equation (12)](https://arxiv.org/abs/2511.15008)

The [R1.H1 proof by sturdy4days](https://github.com/lefttosolve2/open-math-agents/blob/8259ec092c35fed91c64e17534becb7416e26e5c/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean) covers orders through twelve. This adds **order thirteen**. The general conjecture for larger clusters remains open here. Our earlier [two-point argument](../two-point/README.md) proves a stronger numerical bound under weaker hypotheses using a written argument with external exact computations. Here Lean proves the analytic and finite parts of the stated theorem together.

## How the argument works

1. The origin and twelve rational points near an icosahedron have energy at most $-11.081688$. This follows by rounding 78 rational pair scores down to millionths. Every global minimum does at least as well. No assumption about the optimizer's shape is needed.
2. Suppose the shortest distance is at most one. Rescale to a unit shortest bond. Combine the vanishing derivative along a specific velocity field with the minimum required score. A scalar interpolation bounds the result using the two endpoints of a parameter interval.
3. Add two nonnegative quadratic forms obtained by spherical averaging at frequencies 3 and 3.9. The two sets of weights are independent. After grouping by individual sites and pairs of sites, the resulting expression would have to be both nonnegative and strictly negative.
4. The estimates use explicit tail bounds, eight extremal pair curves and two site curves. Splitting where the lower bound on squared distance changes gives fifteen finite regions. Lean verifies all 3,172 leaf rectangles, including curvature error, in 113 groups.

## Check the proof

Use Lean 4.33.1 with a built Mathlib checkout at [0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). From that checkout run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Shell13.lean
```

The file imports only Mathlib. The [axiom report](axioms.txt) covers the trial, the exclusion lemma, `LJFixed.thirteen` for stationary configurations and `LJFixed.optimal_thirteen` for global minima. All four use only `propext`, `Classical.choice` and `Quot.sound`. In one single-threaded run the file took about ten minutes and 7.6 GiB peak resident memory.

For a faster arithmetic cross-check, run the following from this directory with Python 3.11 or later and assertions enabled.

```sh
python3 -I verify.py
```

Compare [RESULTS.txt](RESULTS.txt). The script recomputes the trial score, rational estimates and adaptive subdivision from the listed weights and compares tree encodings with the Lean source. The Lean kernel checks the full theorem independently of Python.

## Reproduce the search

[search.py](search.py) uses a semidefinite program and a local search for violated constraints. In the run used here, Python had NumPy 2.3.5, SciPy 1.17.0 and Clarabel 0.11.1. From this directory run

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 search.py
```

This prints the suggested coefficients, rounded rows and sampled margins. To save the parameters use `python3 search.py candidate.npz` with the same thread settings. Floating-point solver versions can change the suggestions. Any new parameters need fresh verification. In particular the score inputs for other particle counts are exploratory. An extension would also require a proved trial bound and a proof of the force and tail estimates at the new order.

## Project files and credit

The [project-format reduction and both proofs](https://github.com/bigdog69-lab/open-math-agents/commit/a6ad4bfb381e478effa3966d4ae3b33ef99becd5) passed the project's local checker. H1 supplies the comparison and H2 gives strict separation at that score. H3 asks for an improving competitor at larger orders in the presence of a short bond.

By **bigdog69-lab** with OpenAI Codex (GPT-6), 27 December 2026. We adapted the one-frequency proof of sturdy4days, including the axial motion, spherical positivity and verification framework. Further attributions appear in the source. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
