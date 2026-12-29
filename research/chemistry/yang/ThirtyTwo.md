# Every cut through 32 orbitals in Yang’s eigenvalue problem

**Result for review.** Combining the earlier results listed below with eleven new exact certificates gives the Yang value at every cut, for every even particle number $0\le N\le d$ in every even dimension $d\le32$. The [full question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) has no upper bound on the dimension and remains open. This is a computer-assisted mathematical proof. The checks use exact arithmetic outside Lean.

For a unit state of $N$ fermions in $\mathbb C^d$, give the $K$-particle reduced density matrix trace $\binom NK$. Its largest possible eigenvalue, maximized over those states, is

$$
Y_K(N,d) =
\frac{\binom{N/2-\varepsilon}j\binom{(d-N)/2+j}j}
     {\binom{d/2-\varepsilon}j},
\qquad 2j+\varepsilon=\min(K,N-K),\quad\varepsilon\in\{0,1\}.
$$

The new cases are $N=24,26,28$ at $d=32$. Here are the sharp bounds at all the remaining odd cuts up to the middle. The largest calculation, in the last row, bounds the square of the exterior product of a unit 13-form and a unit 15-form by $48/5$. It uses 333 positive tests. That result also supplies the 7+21 comparison.

| Particles | Split | Sharp bound and certificate | Gram tests | Spectral terms | Comparisons | Vanishing terms |
|---:|---:|---:|---:|---:|:---:|---:|
| 24 | 7+17 | [165/13](sector/7-17-32.json.gz) | 123 | 27 | V, Z | 0 |
| 24 | 9+15 | [220/13](sector/9-15-32.json.gz) | 211 | 34 | — | 0 |
| 24 | 11+13 | [252/13](sector/11-13-32.json.gz) | 271 | 41 | — | 3 |
| 26 | 7+19 | [880/91](sector/7-19-32.json.gz) | 123 | 27 | V, Z | 0 |
| 26 | 9+17 | [165/13](sector/9-17-32.json.gz) | 209 | 34 | W, Z | 3 |
| 26 | 11+15 | [192/13](sector/11-15-32.json.gz) | 284 | 41 | — | 13 |
| 26 | 13+13 | [1008/65](sector/13-13-32.json.gz) | 320 | 48 | — | 37 |
| 28 | 7+21 | [44/7](sector/7-21-32.json.gz) | 120 | 27 | V, Z | 3 |
| 28 | 9+19 | [55/7](sector/9-19-32.json.gz) | 199 | 34 | V, Z | 13 |
| 28 | 11+17 | [9](sector/11-17-32.json.gz) | 285 | 41 | — | 37 |
| 28 | 13+15 | [48/5](sector/13-15-32.json.gz) | 333 | 48 | — | 83 |

## What the identities prove

The [cut matrix argument](README.md#1-from-a-cut-to-a-wedge) identifies the maximum in the question with the largest $\|x\wedge y\|^2$ over two unit forms of degrees $p$ and $q=N-p$. Denote that maximum by $F$. The [spectral proof](Spectral.md) and its [Gram and complement identities](README.md) apply without change in dimension 32. The checker verifies a coefficient identity for each row. At a maximizing pair, it expresses zero as a strictly positive multiple of $F-Y_p$ plus a sum of nonnegative Gram and comparison terms, together with terms that vanish by degree or stationarity. Thus $F\le Y_p$. The [equal-pair lower bounds](Eighteen.md) give equality.

The comparisons require the following order of proof. Every split in this list has ambient dimension **32**.

1. Use the [proof through 30 orbitals](Thirty.md) for smaller dimensions and for 22 particles at dimension 32. For up to 20 particles and for the fifth cut use [Z. Nie, version 6.0, Sections 21 and 23](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex). For the third cut and the inequality relating consecutive cuts see [D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf).
2. First check the six rows with a dash in the comparisons column. These require no other sharp values. They include the 13+15 case.
3. For $9+17$, W uses $D(17,9;32)=F$ by symmetry. The factor $F$ cancels in $FT\le FV$, giving $T\le V$. This does not assume the desired upper bound. Z uses $9+9$ at 18 particles.
4. For $9+19$, V uses $17+11$ from step 2. Z uses $9+11$ at 20 particles.
5. For $7+17$, $7+19$ and $7+21$, V uses $13+11$, $13+13$ and $13+15$, respectively, all from step 2. Z uses $7+11$, $7+13$ and $7+15$, with total particle counts 18, 20 and 22.
6. The one-particle upper bound is one for positive $N$. At every even cut $K$ from 2 through the middle, the [consecutive-degree factor](README.md#6-completing-the-other-cuts) $N(d-N+K)/(dK)$ takes the previous sharp value to the proposed one. Exchange gives the other half of the cuts. For $N=d-2$ use the [two-form argument](Thirty.md#the-last-two-particle-counts-in-dimension-30), which applies unchanged at $d=32$. A full determinant has all eigenvalue maxima one. Both end cuts, including the vacuum case, have value one.

## Replay

Use Python 3.10 or newer with python-flint and assertions enabled. The [checker for these tables](sector32.py) extends the comparison list of [the earlier checker](spectral.py). See the [exact results](thirtytwo-checks.txt). The direct option computes full contraction tables before using a symmetry reduction. It is substantially slower.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
python3 sector32.py sector/{7-17,7-19,7-21,9-15,9-17,9-19,11-13,11-15,11-17,13-13,13-15}-32.json.gz
python3 sector32.py --direct sector/13-15-32.json.gz
~~~

The method builds on [Kuprel’s colour-polynomial argument](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md) and Nie’s contraction comparisons. No claim of priority over other proofs is intended.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
