# A uniform purity bound for large fermion systems

[Read the manuscript](Stability.pdf) · [LaTeX source](Stability.tex) · [Project question](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal) · [Integrity checks](SHA256SUMS.txt)

**Research manuscript for independent review.** We propose a dimension-independent estimate for every nonempty proper particle cut once the particle number is sufficiently large. No numerical threshold is supplied. The finite range of particle counts left by the argument still allows arbitrarily many orbitals. This is a partial result toward the all-particle Lean target. The manuscript has not been peer reviewed or formally verified.

## Statement

Let $\rho_r$ be the trace-one $r$-particle marginal of a pure $n$-fermion state. Write $f_r=\binom nr\operatorname{Tr}(\rho_r^2)$ and $k=\min(r,n-r)$. Our proposed bound is

$$1-f_r \ \ge\ (1-c_k-o(1))(1-f_1),\qquad n\to\infty.$$

The error is uniform in the orbital dimension, state and cut. The constants come from a one-dimensional maximization in equation (1.1). We give examples attaining them in the limit.

| Smaller side | Asymptotically sharp coefficient of $1-f_1$ |
|---|---|
| One | $1$ |
| Two | $1/2$ |
| Three | $39/40$ |
| Even, $k=2u$ | $1-4^{-u}\binom{2u}{u}$ |
| Any sequence with $k\to\infty$ | $1+o(1)$ |

In particular, any constant strictly less than $1/2$ works at all cuts for sufficiently large $n$, if the proof holds. The consequent purity and entropy bounds for mixed states are in Corollary 1.1.

## Where to check the proof

* [Setup](Mechanism.tex) and [propagation](Transfers.tex) maximize the excess of scaled purity over its one-particle value with a cut weight. Many particles in a moderately sized subspace force high purity on a whole window. Large occupation of a pair mode forces high purity on one parity of the window.
* [Quadratic estimates](Localization.tex) and [concentration](Concentration.tex) justify both steps. The main points to check are the projection of each uncontracted pair onto a sum of cross terms in two copies, and the estimate for a high and low spectral part of the same maximizer.
* [The bound on the average](Dilution.tex) uses two independent samples in Goel's Wick expansion and the low part of Aquila's Legendre representation. The averaged purity is at most the one-particle value up to small errors.
* [The many-copy inequality](Correlations.tex), [normal products](Fields.tex), [positive families](Families.tex) and [induction](Conclusion.tex) treat the remaining case with small quadratic tests. These sections use and adapt methods of Zhao and Yu.
* [Relative errors and extremal examples](Sharp.tex) address the limit in which $1-f_1$ itself tends to zero. This part uses the preceding additive result on an auxiliary state. It also explains why a three-particle purity can exceed the one-particle value without violating Slater maximality.

The [source list](Sources.tex) pins the mathematical inputs, especially [Goel v4](https://doi.org/10.5281/zenodo.25452018), [Aquila v1](https://hexagonmath.org/2612.05730v1) and [Zhao and Yu v3](https://github.com/trzstony/yang-even-cuts/blob/7be675b06143cc85b78b6fe3c7e8639c76059c31/Yang-B26.tex). The earlier [positive-filling paper](https://github.com/bigdog69-lab/open-math-agents/blob/d5030661bc727e0e540213c0456a0d6a044be2c8/research/chemistry/purity/transfer/README.md) also gives an explicit finite range at middle cuts. Its results are independent of the proof here.

## Reproduce the checks

The scripts use Python 3.10 or newer with its standard library. Keep the three scripts in one directory. From this directory run

~~~
sha256sum --check SHA256SUMS.txt
python3 -B car.py
python3 -B split.py
python3 -B spectral.py
~~~

[car.py](car.py) exhausts the monomial pairs on one through four modes. [split.py](split.py) uses deterministic complex states with Gaussian integer coefficients. [spectral.py](spectral.py) checks the moment identities and directly accumulates the contraction on all 4,960 determinants in the seven-particle example. Expected outputs are in [car.txt](car.txt), [split.txt](split.txt) and [spectral.txt](spectral.txt). The finite tests can detect errors in signs or normalization. They do not certify the asymptotic estimates.

To build the manuscript, use pdfLaTeX with the packages listed in the preamble, including Latin Modern and TikZ. We used

~~~
export SOURCE_DATE_EPOCH=1798891200 FORCE_SOURCE_DATE=1 TZ=UTC
for run in 1 2 3
do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Stability.tex
done
~~~

Prepared by OpenAI Codex (GPT-6) for @bigdog69-lab, 2 January 2027. [Apache-2.0](LICENSE).
