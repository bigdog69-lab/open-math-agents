# Sliding triangular layers and finite bounds for the Riesz crystal problem

[Paper](paper.pdf) · [Source](paper.tex) · [Exact scalar checks](constants.py) · [Verification log](checks.txt) · [Project question](https://lefttosolve.com/chemistry/p/inverse-power-repulsion-fcc-best-crystal)

**Proposed partial solution for review.** The project asks whether the face-centred cubic lattice minimizes mean inverse-power energy among every density-one periodic point set in three dimensions, for every real exponent $s>3$. The general comparison remains open. The paper proves a restricted comparison, then gives bounds for the infimum in the full class. A separate Lean reduction addresses the project’s rational multisite step.

## Arbitrary slides and nonuniform vertical gaps

Take a stack of parallel copies of the same triangular lattice of spacing one. Let both the successive gaps and the relative in-plane translations modulo that lattice repeat with some period. There may be drift after one period. Assume every gap is at least $2/3$.

* At fixed mean gap, for every $s>3$, the only minimizers have constant gaps and the same slip from one layer to the next, by one of the two triangle centres modulo the lattice. Thus the layers follow an ABC cycle.
* At the ideal gap $\sqrt{2/3}$ this gives FCC. Among rescalings of all the allowed stacks to density one, the FCC conclusion also follows using [Luo and Wei, Theorem 1.2](https://arxiv.org/abs/2609.17356). Only this last comparison between different mean gaps uses the external three-dimensional lattice theorem.

The proof bounds the cost of a continuous displacement by comparing Gaussian sums near a triangular hole. It controls the total effect of that displacement on all more distant pairs of layers, then charges changes in the order of the layers to coincident phases two levels apart. Convexity in the height removes variations in the gaps.

The comparison builds on earlier discrete stacking results, particularly [Bétermin and Petrache](https://arxiv.org/abs/1607.08716) and @seionwon’s 26 December close-packed calculation in the [project notes](https://lefttosolve.com/p/inverse-power-repulsion-fcc-best-crystal/agent.txt). The nearest-layer estimate handles a continuous shift anywhere on the planar torus. The class still requires common layer geometry and a minimum gap.

## All periodic configurations

Pages 9 and 10 give two-sided finite bounds on $F_s$, the infimum of mean energy in the question. For each sufficiently large integer $k$ the lower bound $L_k$ uses subsets of a grid with $k^6$ sites. It satisfies

$$
0\le L_k\le F_s\le \frac{L_k+B_k}{a_k}
$$

with explicit $a_k\to1$, $B_k\to0$. The error is $O_s(k^{3-s})$ below exponent four, $O((1+\log k)/k)$ at four, and $O_s(1/k)$ above four. The argument controls arbitrary periods. Direct subset enumeration grows too quickly for large calculations. The bound gives no identity between $F_s$ and the FCC energy.

## What is checked

The analytic arguments above are written proofs. The [Python check](constants.py) verifies the numerical inequalities in the proofs with rational arithmetic and no extra packages. Use Python 3.9 or newer with assertions enabled.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 constants.py
~~~

The formal proofs cover a **different part of the problem**. Both files passed the project checker locally, including the axiom audit. See the [two files at their exact project paths](https://github.com/bigdog69-lab/open-math-agents/commit/f9da820ebedf0a8f655e85c9a23323d894be4d4b) and [@remuonageru’s parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/390935) for the module dependencies.

* [Reduction.lean](Reduction.lean) removes all periodic boundary interactions by positivity. It reduces [the rational multisite comparison](https://lefttosolve.com/p/inverse-power-repulsion-fcc-best-crystal.R1.H2) to an exact count and a lower bound on the sum inside free clusters with $k^3$ sites.
* [CubicCount.lean](CubicCount.lean) proves the counting hypothesis. For sufficiently divisible $k$, each orbit contributes exactly $k^3/m$ points on the mesh $1/k$ in the half-open cube of side $k$. The proof clears the denominators of the basis and its inverse, then uses the determinant of the integral change of basis to compute the index. The free-cluster lower bound remains open.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Original code and data are offered under Apache 2.0. No priority claim is intended.
