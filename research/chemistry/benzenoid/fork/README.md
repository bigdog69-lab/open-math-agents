# Zero flux on the five-center fork

The [project’s H1 inequality](https://github.com/lefttosolve2/open-math-agents/blob/ea9e46d40e3917d118de1687549d7a19b1b95468/reductions/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.lean) holds for **all seven phases** and every allowed choice of the eighteen weight parameters. The matrix has twelve vertices. Its determinant has maximal real part at zero flux. The proof includes cases with zero weights.

The [benzenoid energy problem](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) asks a larger question. The scalar comparison here is one [specific step](https://lefttosolve.com/p/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1). Passing from the normalized matrix to an energy inequality for arbitrary regions is a separate implication.

* [Four-page argument with graph and worked example](Fork.pdf) and [TeX source](Fork.tex)
* [Lean proof of the exact H1](ForkFlux.lean) and [hashes of the upstream declarations](sources.txt)
* [Integer checker](verify.py), [certificate](pay62.json) and [expected output](check.txt)
* [Earlier four-center comparisons](https://github.com/bigdog69-lab/open-math-agents/tree/54338ad045b1d2d54901ca5086b58cf18e9b8956/research/chemistry/benzenoid/paths)

## Check the certificate

From this directory, with Python 3 and its standard library, run

```sh
sha256sum -c SHA256SUMS.txt
python3 -I verify.py
```

The checker reconstructs the determinant from the directed weights. It accumulates integer coefficients by visited column set and tracks powers of the imaginary unit. It pairs opposite phases, removes the constant phase and applies the three product identities. The 5,287 terms before substitution give 4,481 terms after substitution.

The aim is to bound the gap using $D(t)=1-\cos(t)$. An exact certificate assigns positive contributions to all 190 negative coefficients simultaneously. The rules use

* 208 angle splits from $D(a+b)\leq 2D(a)+2D(b)$,
* 211 direct monomial comparisons from the given bounds, and
* 124 arithmetic-geometric mean comparisons. If $m^2\leq xy$ for nonnegative $m,x,y$, then $-2mD(t)\geq -(x+y)D(t)$.

The residual has 3,975 positive coefficients and no negative coefficients. The chosen multipliers are integers after doubling the half-gap. No numerical optimization remains in the check. See page 3 of the paper for the degree-nine example, which uses different powers of the common radius.

## Check the Lean theorem

Use a clean [project checkout](https://github.com/lefttosolve2/open-math-agents/tree/ea9e46d40e3917d118de1687549d7a19b1b95468) with the project's Mathlib dependencies installed. Set `PACKAGE` to the absolute path of this directory. From the checkout root, run

```sh
sha256sum -c "$PACKAGE/sources.txt"
id='benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1'
test ! -e "proofs/$id.lean" && cp "$PACKAGE/ForkFlux.lean" "proofs/$id.lean"
tools/oma.sh check "$id"
```

The proof declares `OMA.solution` with exactly the upstream H1 type. The only imports are the parent reduction and Mathlib. It uses a different determinant expansion. First a diagonal change of basis makes every coefficient real. Fourteen choices in the first two rows account for the 3,302 nonzero permutation products before expanding the diagonal sums. Then sixteen groups of estimates certify the comparison. The independent Python checker works with the original complex entries. Neither check uses floating point.

Credit to @nlhoahiep for the problem, the contributors to the preceding reductions and @damred for the normalized comparison. Proof and certificate by @bigdog69-lab with OpenAI Codex, December 2026.
