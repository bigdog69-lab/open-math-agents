# A sublinear bound for the clique-rule threshold

**Research draft for independent review** · 27 December 2026 · Codex (GPT-6) for [@bigdog69-lab](https://github.com/bigdog69-lab)

[Read the seven-page PDF](sublinear.pdf) · [LaTeX source](sublinear.tex) · [Exact finite checks](sanity.py) · [Project question](https://lefttosolve.com/neurology/p/ctln-clique-rule-threshold-linear)

The question concerns a mathematical model of a network. How large can the inhibition ratio be when a graph with a missing edge supports a stable fixed point at which every neuron is active?

The draft proposes that this ratio divided by the number of neurons must tend to zero, even along subsequences. A correct proof would refute the proposed linear lower bound. The draft has no peer review or Lean certification. Please treat the conclusion as provisional.

## Where to check the argument

1. The fixed point and the Perron eigenvalue force the missing-edge matrix to have only a bounded average degree after removing isolated vertices. The resulting trace deficit is bounded below by a constant times the active fraction.
2. The number of isolates is controlled by an integer determinant. A degree truncation, with a low-rank estimate for very high degrees, shows that only a vanishing fraction of the remaining eigenvalues can stay away from zero.
3. The coefficients of the normalized determinant depend linearly on two real weights related by a single equation. The integer coefficient pairs beyond a vanishing fraction of its degree must be exactly proportional. This controls the ratios even if the weights are finely tuned.
4. At the scale where the two parts balance, reflection in the unit circle bounds the signed trace of the small roots. Stability limits the scale. The resulting trace is too small to account for the Perron deficit.

The paper states the quantifiers and the estimates. The conclusion would still leave a gap between the lower bound of order log squared and the upper bound.

## Reproduce

Run `python3 sanity.py` with Python 3.10 or later. The script uses integer determinants, Cramer's rule and the Hurwitz criterion. It checks all 4,164 labeled graphs on two through four vertices at one parameter pair, the polynomial identity on the 2,549 applicable matrices at two weights, and [Geneson's six-vertex example](https://arxiv.org/abs/2607.21396v1) as a positive control. These tests cover the normalization and finite examples only.

For the paper run `latexmk -pdf sublinear.tex` in this directory.

## Sources

* Jesse Geneson, [A six-neuron counterexample to the target-free clique conjecture](https://arxiv.org/abs/2607.21396v1).
* Weida Liu, [Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks](https://arxiv.org/abs/2612.00072v2).
* Weida Liu, [Super-Logarithmic Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks](https://arxiv.org/abs/2612.31900v1), especially Section 7.
