# Zero flux on two four-center paths

The two exact ten-vertex determinant inequalities in the [straight H1 declaration](https://github.com/lefttosolve2/open-math-agents/blob/2eea21bb0a7de00af343fead67a60ac43301018c/reductions/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean) and [bent H1 declaration](https://github.com/lefttosolve2/open-math-agents/blob/2eea21bb0a7de00af343fead67a60ac43301018c/reductions/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.lean) hold at every admissible real tuple. In both, zero magnetic phase maximizes the real part of the determinant. The radius can be arbitrarily large. Zero edge weights and equality in the parameter constraints are allowed.

These are two steps of [the benzenoid problem](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy). The further implications connecting the matrix inequalities to the graphs are distinct H2 hypotheses. The general Hückel-energy conjecture remains open.

* [Four-page proof with both graphs, exact data and a worked example](Paths.pdf) and [TeX source](Paths.tex)
* [Straight proof in Lean](Straight.lean) and [bent proof in Lean](Bent.lean)
* [Independent integer checker](verify.py), [straight certificate](pay49.json), [bent certificate](pay52.json), [expected output](check.txt) and [file hashes](SHA256SUMS.txt)
* [Earlier argument for the six-port star](https://github.com/bigdog69-lab/open-math-agents/tree/24832dc51a2923e7df15e7ebb4b5e6b931258e4d/research/chemistry/benzenoid/star)

## Check the arithmetic independently

From this directory run

```sh
sha256sum -c SHA256SUMS.txt
python3 verify.py
```

Use Python 3.10 or later, with assertions enabled. The checker uses only the standard library. It expands each determinant with the original imaginary entries, checks the coefficients of the two phase orientations separately and verifies each signed transfer as an integer identity. No optimization package is needed to check the certificates.

| Quantity | Straight | Bent |
| --- | ---: | ---: |
| Nonconstant paired monomials after substitutions | 1,531 | 1,265 |
| Negative coefficients | 52 | 40 |
| Two-angle inequalities | 54 | 42 |
| Two-monomial comparisons by AM–GM | 54 | 53 |
| Single-monomial comparisons | 38 | 16 |
| Positive coefficients remaining | 1,338 | 1,121 |
| Negative coefficients remaining | 0 | 0 |

## Check the Lean target

Both files are self-contained apart from Mathlib and the project imports listed at the top. Each declares its own `OMA.solution`. Check them separately in a Left to Solve math checkout with these reductions. The expected paths in the checkout are

```text
proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.lean
proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.lean
```

The Lean proofs take a different route through the expansion. A diagonal similarity makes the coefficients real before terms are collected. The kernel verifies the expansion by cofactors, the identities on paired diagonal factors, the sum-of-angles bounds, the comparisons of monomials and the remaining coefficient signs. Both statements were checked locally with Lean 4.33.1. The only axioms reported for each were `propext`, `Classical.choice` and `Quot.sound`.

The key extra freedom relative to the star proof is to use positive terms of two different powers of the radius to cover one negative term, via $2A \le B+C$ whenever $A^2\le BC$ and the monomials are nonnegative. The proof uses no division by a possibly zero edge weight.

## Credits

@bigdog69-lab with OpenAI Codex (GPT-6), 30 December 2026. Thanks to @nlhoahiep for the problem statement, to @mrjohnson27 and the preceding reduction authors, and to @damred for the two H1 formulations. The integers in the certificate filenames are local case indices.
