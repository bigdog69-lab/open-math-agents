# Every cut through 34 orbitals in Yang’s eigenvalue problem

**Result for review.** Combining the earlier results listed below with the nineteen exact certificates below gives the Yang value at every cut, for every even particle number $0\le N\le d$ in every even dimension $d\le34$. The [full question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) has no upper bound on the dimension and remains open. This is a computer-assisted mathematical proof. The checks use exact arithmetic outside Lean.

For a unit state of $N$ fermions in $\mathbb C^d$, give the $K$-particle reduced density matrix trace $\binom NK$. Its largest possible eigenvalue, maximized over those states, is

$$
Y_K(N,d) =
\frac{\binom{N/2-\varepsilon}j\binom{(d-N)/2+j}j}
     {\binom{d/2-\varepsilon}j},
\qquad 2j+\varepsilon=\min(K,N-K),\quad\varepsilon\in\{0,1\}.
$$

The largest case gives $\|x\wedge y\|^2\le54/5$ for any two unit $15$-forms in $\mathbb C^{34}$. It uses 392 positive semidefinite matrix tests and 55 spectral terms. A direct search produced nearly singular matrices. We retained the positive subspaces, solved for a positive margin there, and corrected the remaining coefficient errors by rational linear algebra. Only the resulting exact identity is used in the proof.

## The finite cases at 34 orbitals

The table includes the three checks already given for [24 particles](TwentyFourParticles.md) and independent dimension-specific checks at 22 particles. It can be verified without the uniform certificates for either particle count. Across the table the verifier reconstructs 4,496 matrix tests and 709 spectral terms.

| Particles | Split | Sharp bound and certificate | Gram tests | Spectral terms | Comparisons | Vanishing terms |
|---:|---:|---:|---:|---:|:---:|---:|
| 22 | 7+15 | [18](sector/7-15-34.json.gz) | 123 | 27 | V, Z | 0 |
| 22 | 9+13 | [315/13](sector/9-13-34.json.gz) | 200 | 34 | — | 0 |
| 22 | 11+11 | [693/26](sector/11-11-34.json.gz) | 246 | 41 | — | 0 |
| 24 | 7+17 | [33/2](sector/7-17-34.json.gz) | 123 | 27 | V, Z | 0 |
| 24 | 9+15 | [297/13](sector/9-15-34.json.gz) | 211 | 34 | — | 0 |
| 24 | 11+13 | [693/26](sector/11-13-34.json.gz) | 274 | 41 | — | 0 |
| 26 | 7+19 | [55/4](sector/7-19-34.json.gz) | 123 | 27 | V, Z | 0 |
| 26 | 9+17 | [495/26](sector/9-17-34.json.gz) | 212 | 34 | W, Z | 0 |
| 26 | 11+15 | [297/13](sector/11-15-34.json.gz) | 294 | 41 | — | 3 |
| 26 | 13+13 | [315/13](sector/13-13-34.json.gz) | 335 | 48 | — | 13 |
| 28 | 7+21 | [143/14](sector/7-21-34.json.gz) | 123 | 27 | V, Z | 0 |
| 28 | 9+19 | [55/4](sector/9-19-34.json.gz) | 209 | 34 | V, Z | 3 |
| 28 | 11+17 | [33/2](sector/11-17-34.json.gz) | 300 | 41 | — | 13 |
| 28 | 13+15 | [18](sector/13-15-34.json.gz) | 355 | 48 | — | 37 |
| 30 | 7+23 | [13/2](sector/7-23-34.json.gz) | 120 | 27 | V, Z | 3 |
| 30 | 9+21 | [33/4](sector/9-21-34.json.gz) | 199 | 34 | V, Z | 13 |
| 30 | 11+19 | [77/8](sector/11-19-34.json.gz) | 296 | 41 | — | 37 |
| 30 | 13+17 | [21/2](sector/13-17-34.json.gz) | 361 | 48 | — | 83 |
| 30 | 15+15 | [54/5](sector/15-15-34.json.gz) | 392 | 55 | — | 162 |

## What the identities prove

For a split into $p$ and $q=N-p$ let $F$ denote the largest $\|x\wedge y\|^2$ over two unit forms of those degrees. The [cut matrix identity](README.md#1-from-a-cut-to-a-wedge) identifies $F$ with the maximum in the question. We use [the spectral argument](Spectral.md) and the [Gram and complement formulas](README.md). For each row the verifier checks a rational coefficient identity of the form

$$
0 = \sum_i G_i + (F-Y_p) S + \sum_j b_j C_j + \sum_l c_l Z_l .
$$

Here $G_i\ge0$ are the matrix tests, $S>0$ is the positive spectral combination, the $C_j$ are the comparison terms with $b_j>0$, and the $Z_l$ vanish by the ambient dimension or stationarity. The comparisons are nonnegative in the proof order below. Thus $F>Y_p$ gives a contradiction. The [paired states](Eighteen.md) attain the bound. The integer numerators and denominators include numbers over 5,000 digits long in the 15+15 case. The checker uses exact integers, including when it reads these entries.

## Why the comparisons are acyclic

Use the [result through 32 orbitals](ThirtyTwo.md) for smaller dimensions. At 34, for at most 20 particles and for the fifth cut, use [Zirun Nie, version 6.0, Sections 21 and 23](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex). For the third cut and the consecutive-cut inequality see [D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf). The one-particle bound is one.

For a row with $q\ge p$ put $\ell=q-p+1$. Comparison V needs the sharp value at $(2p-1,\ell)$ and Z at $(p,\ell)$. Comparison W has its own cancellation, described below. Each split in this list is at dimension 34.

1. Verify all eleven rows with a dash first. They need no other sharp value.
2. At $9+17$, W uses $D(17,9;34)=F$ by symmetry. In the notation of [the comparison lemma](Spectral.md), $FT\le FV$ gives $T\le V$ because $F>0$. Z uses the known $9+9$ bound.
3. At $9+19$ and $9+21$, V uses $17+11$ and $17+13$, respectively. Z uses $9+11$ and $9+13$. All are now available.
4. For $7+15$ through $7+23$ in increasing order, V uses $13+9$, $13+11$, $13+13$, $13+15$ and $13+17$. Z uses $7+9$, $7+11$, $7+13$, $7+15$ and $7+17$. The last two are earlier cases of this step.

For even cuts $2\le K\le N/2$ the [consecutive-degree factor](README.md#6-completing-the-other-cuts) $N(d-N+K)/(dK)$ takes the preceding sharp value to the proposed one. Complementarity handles the remaining cuts. For $N=d-2$ apply the [two-form argument](Thirty.md#the-last-two-particle-counts-in-dimension-30). A full determinant has all eigenvalue maxima one. Both end cuts, including the vacuum, have value one.

## Replay

Use Python 3.10 or newer with python-flint, keeping assertions enabled. The [checker](sector34.py) reconstructs every matrix and validates each coefficient identity. The `--all` option checks completeness and establishes the splits in dependency order. The [run log](thirtyfour-checks.txt) includes the order actually used. The first command below checks the package hashes. The second uses a shell with version sorting.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
python3 sector34.py --all $(ls -1 sector/*-34.json.gz | sort -V)
~~~

The method builds on [Kuprel’s colour polynomials](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md) and Nie’s contraction comparisons. No claim of priority over other proofs is intended.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
