# A quadratic sufficient condition for the fermionic purity bound

[Read the proof](Quadratic.pdf) · [Source](Quadratic.tex) · [Left to Solve chemistry 54](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

**Theorem for independent review.** Suppose $n=k+a$ with $2\le k\le a$ and $a\ge 2^{26} k^2$. For a pure unit antisymmetric $n$-fermion state in any finite orbital dimension, let $\rho_k$ be the trace-one $k$-body reduced density matrix. Then

$$
\binom nk\operatorname{Tr}(\rho_k^2)\le 1.
$$

Equality requires a Slater determinant. When $n\ge2(k+2^{26}k^2)$ the deficit is at least $(1-n\operatorname{Tr}(\rho_1^2))/(132k^2)$. The entropy is at least $\log\binom nk$.

## What changed

The sufficient complement grows quadratically, so the smaller side can grow on the order of $\sqrt n$. The prefactor is large. The [earlier cubic estimate](https://github.com/bigdog69-lab/open-math-agents/tree/aa8324bff5be1ce7861c765cb2326b34d0e0f8b0/research/chemistry/purity/cubic) gives a lower threshold for $k<524{,}288$ and agrees at that value. Individual small cuts have stronger results. Neither bound settles the general conjecture for comparable cuts.

We use the three-copy contraction theorem of [Wren Aquila](https://hexagonmath.org/2612.05730), Sections 8–10. A factor depending on both interval length and endpoint gives extra slack near the endpoint. The proof combines all terms of a fixed level, including the corrections at adjacent positions. Short gaps give mixed differences. Long gaps give a sum on words with four letters. At one order, grouping the two directions on an isolated pair supplies the cancellation needed for the quadratic estimate.

**Correction, 31 December 2026.** In the first version, commit 7c71816, the count $i$ in Section 19 contributes $-i/a$ on the $\alpha$ line. The printed sign was reversed. The last term of $E$ is therefore $(1-U^2C_1^2)/a$. The absolute estimate already allows $5/a$ for this term. The bound and theorem are unchanged. The revised crosscheck obtains the derivative from each original rational function, in addition to checking the sum. A [subsequent estimate](../threshold/Threshold.pdf) reduces the prefactor to 256.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The programs use only the standard library. Keep the files together and run from this directory.

```
sha256sum -c SHA256SUMS.txt
python3 -I polynomial.py
python3 -I constants.py
python3 -I verify.py
python3 -I crosscheck.py
```

| Program | Record | Scope |
| --- | --- | --- |
| [polynomial.py](polynomial.py) | [Output](polynomial.txt) | Part of the proof. Exact coefficient comparisons on all 15 regions in Section 10, covering level one at every even gap and level two at gaps two and four. |
| [constants.py](constants.py) | [Output](constants.txt) | Rational arithmetic for Sections 20 and 21. |
| [verify.py](verify.py) | [Output](checks.txt) | Independent consistency check of 32,880 off-diagonal inequalities in 78 examples, including conversion to integer skew multipliers. |
| [crosscheck.py](crosscheck.py) | [Output](crosscheck.txt) | Tests of the level expansion at 727 pairs, the isolated-pair calculation and 36 full word sums. |

The analytic proof and its use of the published contraction theorem require mathematical review. This is a research contribution outside Lean. No general project acceptance is claimed.

@bigdog69-lab with OpenAI Codex (GPT-6), 31 December 2026. [Apache-2.0](LICENSE).
