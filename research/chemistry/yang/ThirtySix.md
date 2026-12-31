# All cuts through 36 orbitals in Yang’s eigenvalue problem

[Project question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) · [Exact checker](sector36.py) · [Run log](thirtysix-checks.txt)

**Result for review.** The ten certificates below, with the cited results, give Yang’s value for every cut of every even particle count in even dimensions through 36. In particular, in $\mathbb C^{36}$ the maximum squared norm of a wedge of two unit 15-forms is $360/17$. For a unit 15-form and a unit 17-form it is $405/34$. The unrestricted problem remains open.

For a unit state of $N$ fermions in $\mathbb C^d$, give the $K$-particle reduced density matrix trace $\binom NK$. Its largest possible eigenvalue, maximized over those states, is

$$
Y_K(N,d) =
\frac{\binom{N/2-\varepsilon}j\binom{(d-N)/2+j}j}
     {\binom{d/2-\varepsilon}j},
\qquad 2j+\varepsilon=\min(K,N-K),\quad\varepsilon\in\{0,1\}.
$$

## Ten remaining cases at 36 orbitals

Each row certifies one sharp bound. The tests use exact rational coefficients, with 2,877 positive semidefinite matrix tests and 410 spectral terms in total. A dash indicates a row that needs no comparison with another cut.

| Particles | Split | Sharp bound and certificate | Matrix tests | Spectral terms | Comparisons | Vanishing terms |
|---:|---:|---:|---:|---:|:---:|---:|
| 30 | 7+23 | [182/17](sector/7-23-36.json.gz) | 123 | 27 | V, Z | 0 |
| 30 | 9+21 | [1001/68](sector/9-21-36.json.gz) | 209 | 34 | V, Z | 3 |
| 30 | 11+19 | [308/17](sector/11-19-36.json.gz) | 311 | 41 | — | 13 |
| 30 | 13+17 | [693/34](sector/13-17-36.json.gz) | 383 | 48 | — | 37 |
| 30 | 15+15 | [360/17](sector/15-15-36.json.gz.1) · [part 2](sector/15-15-36.json.gz.2) | 419 | 55 | — | 83 |
| 32 | 7+25 | [455/68](sector/7-25-36.json.gz) | 120 | 27 | V, Z | 3 |
| 32 | 9+23 | [585/68](sector/9-23-36.json.gz) | 199 | 34 | V, Z | 13 |
| 32 | 11+21 | [693/68](sector/11-21-36.json.gz) | 297 | 41 | W, Z | 37 |
| 32 | 13+19 | [385/34](sector/13-19-36.json.gz) | 384 | 48 | — | 83 |
| 32 | 15+17 | [405/34](sector/15-17-36.json.gz.1) · [part 2](sector/15-17-36.json.gz.2) | 432 | 55 | — | 162 |

## What the identities prove

For a split into $p$ and $q=N-p$ let $F$ denote the largest $\|x\wedge y\|^2$ over two unit forms of those degrees. The [cut matrix identity](README.md#1-from-a-cut-to-a-wedge) identifies $F$ with the maximum in the question. We use [the spectral argument](Spectral.md) and the [Gram and complement formulas](README.md). For each row the verifier checks a rational coefficient identity of the form

$$
0 = \sum_i G_i + (F-Y_p) S + \sum_j b_j C_j + \sum_l c_l Z_l .
$$

Here $G_i\ge0$ are the matrix tests, $S>0$ is the positive spectral combination, the $C_j$ are the comparison terms with $b_j>0$, and the $Z_l$ vanish by the ambient dimension or stationarity. The comparisons are nonnegative in the proof order below. Thus $F>Y_p$ gives a contradiction. The [paired states](Eighteen.md) attain the bound.

## Order of deduction

Use [all cuts through 34 orbitals](ThirtyFour.md) for the lower dimensions. In dimension 36 the [bound through 28 particles](TwentyEightParticles.md) is already available. For cuts 1, 3 and 5 at the higher particle counts use the one-particle bound, [Gallardo Loya’s result](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf) and [Nie’s fifth-cut result](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex). Here and in each comparison the ambient dimension stays fixed at 36.

1. The five rows with a dash can be proved immediately. In particular, the two 15-form cases need no sharp value from a different row.
2. At $11+21$ the comparison W is valid because $21=2\cdot11-1$. In the notation of [the comparison argument](Spectral.md), $FT\le D(21,11;36)V=FV$ by exchange, hence $T\le V$ since $F>0$. The Z comparison needs $11+11$, which has only 22 particles.
3. At $9+21$ and $9+23$, V needs $17+13$ and $17+15$. Both are in step 1. Z needs $9+13$ and $9+15$.
4. At $7+23$ and $7+25$, V needs $13+17$ and $13+19$, again in step 1. Z needs $7+17$ and $7+19$. All the Z dependencies have at most 28 particles.

For an even cut $2\le K\le N/2$, the [consecutive-degree inequality](README.md#6-completing-the-other-cuts) bounds the sharp value by the preceding one times $N(36-N+K)/(36K)$. This is exactly the ratio of the proposed values. The other half follows by exchange. At $N=34$ use the [two-form argument](Thirty.md#the-last-two-particle-counts-in-dimension-30). For the unique state line at $N=36$, every cut has largest eigenvalue one. Both endpoint cuts have value one, including for the vacuum.

## Reproduce the finite checks

Use Python 3.10 or later with python-flint. Keep assertions enabled. Start in this directory with the files from this revision.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
python3 join36.py
python3 sector36.py --all
~~~

The [join script](join36.py) first restores split files, checking each combined SHA-256 digest. The last command checks the exact identities and then tests coverage and comparison order. It selects only the ten files in this table. To check a single case, pass its gzip file instead of the double-dash option. The independent replay reconstructs the identities from certificate data alone. No numerical solver is needed.

This is a computer-assisted mathematical proof for independent review. The verifier checks finite algebraic identities outside Lean. The reduction to those identities and the cited results remain part of the mathematical argument.

The method builds on [Kuprel’s colour polynomials](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md) and Nie’s contraction comparisons. No claim of priority over other proofs is intended.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), 31 December 2026. Code and data are offered under Apache 2.0.
