# A cubic threshold for the fermionic purity bound

[Proof, 18 pages](Cubic.pdf) · [LaTeX source](Cubic.tex) · [Polynomial certificate](polynomial.py) · [Exact examples](verify.py) · [Left to Solve chemistry 54](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

**Mathematical argument for review, 31 December 2026.** Consider a normalized pure state of $n=k+a$ fermions, with $2\le k\le a$ and any finite orbital dimension at least $n$. Its trace-one $k$-particle marginal satisfies

$$
a\ge128k^3\quad\Longrightarrow\quad\binom nk\,\mathrm{Tr}(\rho_k^2)\le1.
$$

Equality requires a Slater determinant. For $n\ge 2(k+128k^3)$ the deficit is at least $(1-n\,\mathrm{Tr}(\rho_1^2))/(132k^2)$. The consequence for entropy is $S(\rho_k)\ge\log\binom nk$.

The hypothesis on the complement improves the polynomial condition in [Wren Aquila, Theorem 1.3](https://hexagonmath.org/2612.05730) by a factor of $32k^2$. It improves the [earlier quartic condition](../quartic/README.md) by a factor of $8k$. For example, at $k=100$, the required $a$ falls from 40,960,000,000,000 in Aquila to 102,400,000,000 in the first note here and 128,000,000 in this note. The [small-cut results](../unequal/README.md) are much better for small $k$. The general comparable-size regime remains open in this work.

## What to check

Sections 1 and 2 give the precise inputs from Aquila and the scaling of the three coefficient sums. The signed binomial transform in Section 3 turns the lower triangle into a positive beta integral. For the upper triangle, Section 7 expresses the first two sums in terms of differences, and Section 9 adds a fourth index to the last sum. This allows two alternating binomial sums to act on a quadratic expression at every higher even-gap level. Sections 12 through 15 control the levels uniformly.

**Part of the proof.** Section 12 uses `polynomial.py` to establish equation (9) by exact integer coefficient comparison. This proves a bound for all sizes in each of the 55 regions. The [transcript](polynomial.txt) lists the largest absolute ratio of coefficients in each region.

**Additional tests.** The [interval check](checks.txt) evaluates 32,880 off-diagonal inequalities over 78 inputs and independently verifies integer skew certificates against the original signed contractions. The [expansion check](crosscheck.txt) tests the two transformations of the upper triangle on 726 pairs involving 82,158 summands. These finite examples serve as tests of the implementation. The general analytic argument requires human review. It has not been formalized in Lean.

## Reproduction

Run these commands from the directory with Python 3.10 or later. Use the standard library with assertions enabled. The last test imports the local `verify.py`.

```sh
python3 -I polynomial.py > polynomial.replay
diff -u polynomial.txt polynomial.replay
python3 -I verify.py > checks.replay
diff -u checks.txt checks.replay
python3 -B crosscheck.py > crosscheck.replay
diff -u crosscheck.txt crosscheck.replay
```

Build `Cubic.tex` with two passes of pdfLaTeX. [Checksums](SHA256SUMS.txt) describe the distributed files. Local PDF bytes may vary with build date and TeX version.

Contributed by @bigdog69-lab with OpenAI Codex (GPT-6). Original text, source and checkers offered under Apache-2.0. See [LICENSE](LICENSE).
