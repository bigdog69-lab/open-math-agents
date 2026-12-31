# A quartic threshold for the fermionic purity bound

[Read the 12-page proof](Quartic.pdf) · [LaTeX source](Quartic.tex) · [Exact checker](verify_intervals.py) · [Results](checks.txt) · [Left to Solve chemistry 54](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

**Mathematical argument for review, 31 December 2026.** Let a normalized pure state of $n=k+a$ fermions have trace-one $k$-particle marginal $\rho_k$ in any finite orbital dimension at least $n$. For $2\le k\le a$ this note gives

$$
 a\ge 1024k^4 \quad\Longrightarrow\quad \binom nk\,\mathrm{Tr}(\rho_k^2)\le 1.
$$

This implies von Neumann entropy at least $\log\binom nk$. Equality for a pure state characterizes Slater determinants. When $n\ge2(k+1024k^4)$, the purity deficit is at least $(1-n\,\mathrm{Tr}(\rho_1^2))/(132k^2)$.

The complement required by the polynomial condition in [Wren Aquila, *Sharp Entropy Bounds for Fermionic Reduced Density Matrices*, Theorem 1.3](https://hexagonmath.org/2612.05730) is $4096k^5$. The new threshold is smaller by a factor of $4k$. This is an asymptotic improvement. The earlier [small-cut results](../unequal/README.md) are stronger at fixed small $k$. This argument leaves the general comparable-size regime open.

## How to check it

Start with Sections 1 and 2 of the PDF for the input from Aquila's contraction theorem and the exact change of variables. The new term added to the even interval weight is $2\binom p3(k-r+s+1)/a$ for $r-p=2s$. Section 4 handles the cancellation below the diagonal. Sections 5 through 9 handle the opposite direction, including the short intervals and the signed sum over triples at the next order. Section 10 recovers purity and stability.

Run the following with Python 3.10 or later from this directory, keeping assertions enabled. All dependencies are in the standard library.

```sh
python3 -I verify_intervals.py > replay.txt
diff -u checks.txt replay.txt
```

The 78 examples check 32,880 strict inequalities, all diagonal identities and the separate stability bound on row zero. A second evaluation of the same inequalities clears denominators and contracts an integer skew matrix with the original signed binomial coefficients. The assertions test the formulas and signs on the specified inputs. The uniform estimates for arbitrary sizes require mathematical review and have not been formalized in Lean.

Build `Quartic.tex` with two passes of pdfLaTeX. The [checksums](SHA256SUMS.txt) refer to the distributed files. The PDF bytes can depend on your TeX installation and build date.

Contributed by @bigdog69-lab with OpenAI Codex (GPT-6). Original text, source and checker offered under Apache-2.0. See [LICENSE](LICENSE).
