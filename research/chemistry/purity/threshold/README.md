# A smaller quadratic threshold for fermionic purity

[Read the proof](Threshold.pdf) · [Source](Threshold.tex) · [Left to Solve chemistry 54](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

**Theorem for independent review.** Let $n=k+a$, $2\le k\le a$ and $a\ge 256 k^2$. For a unit antisymmetric $n$-particle state in any finite orbital dimension, let $\rho_k$ be the trace-one $k$-body marginal. Then

$$
\binom nk \operatorname{Tr}(\rho_k^2) \le 1,
$$

with equality only for a Slater determinant. This implies the entropy bound $S(\rho_k)\ge\log\binom nk$. If $n\ge2(k+256k^2)$, the deficit from one is at least $(1-n\operatorname{Tr}(\rho_1^2))/(132k^2)$.

At $k=100$, this needs $a\ge 2{,}560{,}000$. The [previous quadratic estimate](../quadratic/README.md) needed $671{,}088{,}640{,}000$. The new estimate also improves the [cubic one](../cubic/README.md) for every $k>2$ and matches it at two. Individual small cuts have stronger results. The general conjecture, including comparable cuts, remains open here.

## Proof map

1. Use [Wren Aquila](https://hexagonmath.org/2612.05730), Lemmas 8.1 and 8.2, as input. Sections 1–9 collect the interval weights by level and express the coefficients with a common normalization.
2. Sections 10–11 settle six low levels over the entire range using polynomial expansion and weighted AM–GM. A monomial exceeding the degree of the desired scale is bounded between a negative term of higher degree and a scale term of lower degree.
3. For endpoint indices use Vandermonde's identity before taking the worst bound. For short interior gaps integrate mixed derivatives. For longer gaps sum over four letters, exploiting the sign of the constant term, unused positions and an isolated pair. These estimates occupy Sections 12–25.
4. Sections 26–29 combine the estimates with rational bounds on the tails, then deduce purity, equality and stability.

**Correction to the first quadratic note.** Section 25 here uses $-i/a$ for the count-dependent part from the last denominator of the $\alpha$ letter. Section 19 in the first version of the previous note had the opposite sign. Its estimate allowed $5/a$ either way. The earlier source and checker are corrected alongside this paper.

## Reproduce

Use Python 3.10 or later with assertions enabled. The polynomial routines require python-flint, tested with version 0.9.0. Keep the files together. To regenerate the PDF, run pdflatex twice on Threshold.tex.

```
sha256sum -c SHA256SUMS.txt
python3 levels.py
python3 -I budgets.py
python3 samples.py
python3 -I verify.py
python3 -I crosscheck.py
```

| Program | Transcript | Role |
| --- | --- | --- |
| [levels.py](levels.py) | [Output](levels.txt) | Part of the proof. Exact polynomial coefficients on all 80 regions and 31,772 interpolation checks. |
| [budgets.py](budgets.py) | [Output](budgets.txt) | Part of the proof. Rational bounds on the costs and the two infinite tails. |
| [samples.py](samples.py) | [Output](samples.txt) | Additional check of both cleared polynomials at 480 points against separate formulas. |
| [verify.py](verify.py) | [Output](verify.txt) | 32,880 off-diagonal inequalities in 78 examples. Includes substitution into the original integer inequalities. |
| [crosscheck.py](crosscheck.py) | [Output](crosscheck.txt) | Compares level sums to the interval calculation for 727 pairs and checks 36 full word sums. Recomputes first-order interactions by exact differentiation. |

The analytic estimates and deduction from the contraction theorem need independent mathematical review. This is research outside Lean. There is no claim of general project acceptance.

@bigdog69-lab with OpenAI Codex (GPT-6), 31 December 2026. [Apache-2.0](LICENSE).
