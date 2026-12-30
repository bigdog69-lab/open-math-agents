# Zero flux on both five-center paths

[Read the five-page proof](FivePaths.pdf) · [Project problem](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) · [Related reduction #416670](https://github.com/lefttosolve2/open-math-agents/pull/416670)

For each closed path of five full honeycomb vertices, consider the twelve-vertex matrix on page 3. Its real determinant at any seven phases is at most the real determinant at zero phases, for every admissible load and every nonnegative parameter. All inequalities include vanishing loads.

This is a **local matrix theorem**. Applying it to arbitrary attached regions still requires a proof of the sector decomposition, the constraints on the effective loads and the transfer back to the original determinant. The full energy problem remains open in this work. No claim of acceptance by the project is implied.

## Reproduce the calculation

Unpack all files into one directory. Run these commands there with Python 3.10 or newer, without optimization. Only the standard library is used.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I verify.py
python3 geometry.py
```

* [geometry.py](geometry.py) enumerates the 48 orientations and checks the center and port incidences, sector lengths and matrix conventions. The class of 12 paths around a common cell forces a sixth full neighbor. This leaves classes 1 and 3. It also checks the expansion against direct elimination at eight finite-field inputs for each matrix. See [shapes.txt](shapes.txt).
* [verify.py](verify.py) computes the full integer expansion from the two tables, then checks the certificates for the [straight](pay1.json) and [bent](pay3.json) cases. Each comparison adds a nonpositive quantity to the gap. The remaining sum has nonnegative coefficients. See [check.txt](check.txt).
* [FivePaths.tex](FivePaths.tex) is the self-contained LaTeX source including the diagrams. Compile twice with pdfLaTeX.

| Class | Oriented paths | Nonzero terms after substitutions | Negative terms | Angle splits | AM–GM bounds | Direct bounds | Remaining negatives |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1, straight | 12 | 6,225 | 267 | 305 | 290 | 207 | 0 |
| 3, bent | 24 | 5,312 | 200 | 224 | 246 | 144 | 0 |

## Reading a certificate

Let `D(x) = 1 − cos(x)`. Each term `[d, m, w]` represents the product of `t^d`, all variables indexed by the list `m`, and `D(w · φ)`. Opposite vectors give the same function. Pairing them computes half of the real determinant gap. The field `scale` multiplies that half-gap by two.

A `waves` entry adds a multiple of `D(u + v) − 2D(u) − 2D(v)` times a monomial. A `charges` entry compares one monomial with another or bounds twice a monomial by the sum of two others. Each step `[i, h, t]` in its proof applies rule `i` from `rules(k)` after multiplication by the residual monomial with degree `h` and variable list `t`. For a two-term bound the steps start from the square of the monomial and end at the product of the two target monomials. All checks use exact integer multiplicities. The solver used to find the lists is unnecessary for verification.

The underlying problem was contributed by @nlhoahiep. This work builds on the weighted reductions by @damred and others, the five-center path target by @mrjohnson27 and our [seven-phase fork calculation](https://github.com/bigdog69-lab/open-math-agents/tree/069488e4b6c9045853f973fa495a88497d76f99a/research/chemistry/benzenoid/fork).

Proof, diagrams, code and certificates by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Apache-2.0.
