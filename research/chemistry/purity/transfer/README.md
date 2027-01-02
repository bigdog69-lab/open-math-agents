# Purity of fermionic marginals at positive filling and beyond

[Paper](Purity.pdf) · [Source](Purity.tex) · [Exact certificate](certificate.py) · [Project question](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

**Two results for independent review.** Let $\rho_r$ denote a trace-one marginal of a unit pure $n$-fermion state in $d\ge n$ orbitals. Normalize the purity as $f_r=\binom nr\operatorname{Tr}(\rho_r^2)$, and set $Z=1-f_1$. The conjectured upper bound $f_r\le1$ is attained by a Slater determinant. We obtain the following ranges.

| Cut | Particle and orbital counts | Purity deficit |
|---|---|---|
| Equal halves, $r=n/2$ | Even $n\ge146$, $d\le2n$ | $1-f_r\ge61Z/25000$ |
| Either middle cut | All $n\ge2$, $d\le2n+(n\bmod 2)$ | $1-f_r\ge Z/500$ |
| Every proper cut, $k=\min(r,n-r)$ | All sufficiently large $n$, $d\le c n^{7/6}$ for an absolute $c>0$ | $1-f_r\ge Z/(5120+132 k^2)$ |

The second row combines the first with [our dimension-free result through 201 particles](../cross/README.md). For odd particle counts we add an occupied orbital. The third row is an independent argument using [our earlier quadratic threshold](../threshold/README.md) at small cuts. Replacing that threshold by Aquila's gives $d\le c' n^{16/15}$. Both versions cover any fixed positive lower bound on $n/d$ once $n$ is sufficiently large. They give no practical numerical threshold for $n$.

In these ranges the bound $f_r\le1$ and the entropy lower bound $\log\binom nr$ hold for mixtures as well. At proper cuts equality in either requires a pure Slater determinant. The unrestricted problem remains open in this work.

## Proof ideas

**Odd transfers.** Move an odd number of particles from one copy of the state to another. In the squared norm all terms with disjoint index sets are nonpositive. For the others, charge a common mode. Particle-hole conjugation at $2n$ orbitals and Cauchy–Schwarz give a bound with the factor $p_u(1-p_u)$ at each mode, where $p_u$ is its natural occupation. Summing gives a multiple of $Z$. A polynomial inequality combines this estimate with the two-body stability bound of [Dave Goel, v4, Theorem 1.1](https://doi.org/10.5281/zenodo.25452018) and the small cuts of [Wren Aquila, v1, Theorem 1.3](https://hexagonmath.org/2612.05730).

**Simultaneous contractions.** Pair the state with its complex conjugate and remove particles from both at the same mode. The lowering identity gives the positive expansion (9). The consecutive term ratios imply a lower bound on second differences. This controls a single cut using a distribution of nearby cuts, making Aquila's Propositions 3.1 and 3.2 applicable to pointwise purity.

**Relation to Left to Solve.** The first row implies [the high-filling hypothesis of reduction #424665](https://github.com/lefttosolve2/open-math-agents/pull/424665) by the calculation in Section 13. This is a mathematical argument outside Lean. The certificate below concerns the finite polynomial calculations. No project acceptance is claimed.

## Reproduction

Run from this directory with standard Python 3.11 or later. The scripts need no network or third-party packages.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -I certificate.py
python3 -I crosscheck.py
python3 -I states.py
~~~

- [Certificate transcript](certificate.txt) covers 1,769 coefficients and the two changes of variable for the large indices. Integers and rational numbers suffice.
- [Cross-check](crosscheck.py) evaluates the margins independently via central coefficients, tests both changes of variable and checks recurrence identities. [Transcript](crosscheck.txt)
- [Small-state checks](states.py) test the identities on 68 examples using Gaussian integer amplitudes. [Transcript](states.txt)

Only the first script is used for the finite portion of the proof. None of the scripts checks the general mathematical arguments or the referenced papers. For the PDF, run twice in an environment with pdfLaTeX, TikZ, Latin Modern and the packages listed in the source.

~~~sh
export TZ=UTC SOURCE_DATE_EPOCH=1798891200 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Purity.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Purity.tex
~~~

@bigdog69-lab with OpenAI Codex (GPT-6), 2 January 2027. [Apache-2.0](LICENSE).
