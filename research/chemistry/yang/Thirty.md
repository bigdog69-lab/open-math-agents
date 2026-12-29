# Every Yang cut through 30 orbitals

**Result for review.** For every even $d\le30$ and every even $N$ with $0\le N\le d$, the largest possible eigenvalue of the $K$-particle reduced density matrix of a unit $N$-fermion state on $\mathbb C^d$, normalized to trace $\binom NK$, is the Yang value. The same conclusion holds for $N=22$ in $d=32$. For $r=\min(K,N-K)=2j+\varepsilon$, $\varepsilon\in\{0,1\}$, the value is

$$
\Lambda_K(N,d)=
\frac{\binom{N/2-\varepsilon}j \binom{(d-N)/2+j}j}
     {\binom{d/2-\varepsilon}j}.
$$

This deduction combines earlier theorems with the exact finite calculations below. It leaves the [unrestricted question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) open. Our contributions here are the individual odd-cut identities, their verifiers and the resulting extension of the finite range. This is a computer-assisted proof outside Lean.

## What the new identities cover

For the rows marked with comparisons, **read the order of deduction below**. The numerical values are exact rationals. The number of tests counts positive semidefinite Gram forms, including tests of complemented polynomials. The weights column counts spectral terms, except for the row with 19 ordinary mixing terms.

| Orbitals $d$ | Particles $N$ | Split $p+q$ | Sharp bound and certificate | Tests | Weights | Comparisons | Vanishing degree terms |
|---:|---:|---:|---:|---:|---:|:---:|---:|
| 30 | 24 | 7+17 | [825/91](sector/7-17-30.json.gz) | 123 | 27 | V, Z | 0 |
| 30 | 24 | 9+15 | [150/13](linked/9-15-30.json.gz) | 208 | 19 | — | 3 |
| 30 | 24 | 11+13 | [168/13](sector/11-13-30.json.gz) | 261 | 41 | — | 13 |
| 30 | 26 | 7+19 | [550/91](sector/7-19-30.json.gz) | 120 | 27 | V, Z | 3 |
| 30 | 26 | 9+17 | [675/91](sector/9-17-30.json.gz) | 199 | 34 | W, Z | 13 |
| 30 | 26 | 11+15 | [108/13](sector/11-15-30.json.gz) | 269 | 41 | — | 37 |
| 30 | 26 | 13+13 | [112/13](sector/13-13-30.json.gz) | 298 | 48 | — | 83 |
| 32 | 22 | 7+15 | [192/13](sector/7-15-32.json.gz) | 123 | 27 | V, Z | 0 |
| 32 | 22 | 9+13 | [252/13](sector/9-13-32.json.gz) | 200 | 34 | — | 0 |
| 32 | 22 | 11+11 | [3024/143](sector/11-11-32.json.gz) | 246 | 41 | — | 0 |

At odd cuts work with the maximum $F$ of $\|x\wedge y\|^2$ for unit forms of the indicated degrees. The [signed cut matrix](README.md#1-from-a-cut-to-a-wedge) proves the equivalence with the eigenvalue problem. Each coefficient identity gives zero as a sum of nonnegative tests, a strictly positive factor times the excess $F-Y$ over the proposed value, vanishing terms and, where indicated, nonnegative comparisons. This rules out a positive excess. The paired example proves the reverse inequality.

The [spectral argument](Spectral.md) gives the full proof of the inequalities and coefficient rules for nine of the rows, including why complete contraction against the other input vanishes at a maximum. The 9+15 row uses the [simpler mixing proof](Mixing.md) with no cross-cut comparisons. The spectral method uses two nonnegative decompositions of the same moment list, one after complementing an input. We use rational weights and exact integer Gram checks throughout.

## Order of deduction

1. Use [Z. Nie, version 6.0, Sections 21 and 23](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex) for the fifth cut and the results through 20 particles or through 28 orbitals. For the third cut and the comparison of consecutive orders see [D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf). Our earlier [22-particle result at 30 orbitals](TwentyTwo.md) already supplies all cuts there.
2. All rows with a dash in the comparisons column can be verified first. In particular the 13+13 estimate at 30 orbitals is independent of the other cuts at 26 particles.
3. For $9+17$ in dimension 30, W compares the maximum with itself after exchanging the two inputs. Its proof uses $D(17,9;30)=F$, with no assumption on the value of $F$. The Z comparison uses the known $9+9$ case at 18 particles.
4. At $7+q$, V requires $13+(q-6)$ and Z requires $7+(q-6)$, keeping the dimension fixed. For $(q,d)=(17,30),(19,30),(15,32)$ these V prerequisites are $13+11$, $13+13$ and $13+9$, respectively. All are in step 2. The Z prerequisites have 18, 20 and 16 particles, respectively. This completes all three 7-cuts without circular dependencies.
5. The one-particle bound is one. For every even $K$ up to the middle use the [consecutive-degree inequality](README.md#6-completing-the-other-cuts)
$$
\Lambda_K\le\frac{N(d-N+K)}{Kd}\Lambda_{K-1}.
$$
The factor is exactly the ratio of the proposed values. The even-cut lower bound uses the equal pair superpositions described in [Eighteen.md](Eighteen.md). Exchange gives the other half of the cuts. The end cuts have value one.

## The last two particle counts in dimension 30

For $N=d$ the state is a multiple of the full determinant and every cut has value one. When $N=d-2$ the following elementary two-form argument suffices for the odd cuts. Write $p=2a+1$, $q=2b+1$. By volume duality on $(p,q,2)$ the desired bound is the squared norm of exterior multiplication by a unit two-form on degree $p$, maximized over two-forms.

Use the unitary skew normal form to write the two-form as $\sum_i c_i e_{2i-1}\wedge e_{2i}$. Split the input into orthogonal sectors by the singly occupied pairs and their occupied sites. The outputs for different sectors are orthogonal. With $s$ singletons there are $n=d/2-s$ available pairs and $h=(p-s)/2$ full pairs. Discarding blocked terms of the two-form leaves coefficient norm at most one, so it suffices to treat norm one. A sector with no space for another pair contributes zero.

Write $z_S$ for the unit vector of amplitudes on $h$-subsets and set $A=\sum_S |z_S|^2\sum_{i\in S}|c_i|^2$. The output norm squared is
$$
\sum_{|T|=h+1}\left|\sum_{i\in T}c_i z_{T\setminus\{i\}}\right|^2.
$$
Its diagonal part is $1-A$. Cauchy–Schwarz bounds the full expression by $(h+1)(1-A)$. For each off-diagonal product with $i\ne j$ use $2|c_i c_j z_{T-i} z_{T-j}|\le |c_j z_{T-i}|^2+|c_i z_{T-j}|^2$. Summing over unordered pairs bounds the off-diagonal part by $(n-h)A$, since for each $S$ there are $n-h$ choices of the added index. The minimum of the two bounds is at most their value at $A=h/n$,
$$
\frac{(h+1)(n-h)}n.
$$
The maximum occurs at $s=1$ because the function $uv/(u+v-1)$ is nondecreasing in each variable for $u,v\ge1$, and increasing $s$ by two decreases both $h+1$ and $n-h$ by one. This gives $(a+1)(b+1)/(a+b+1)$, precisely $Y$. The preceding consecutive-degree argument completes the proof.

## Check the result

Use Python 3.10 or newer with python-flint and assertions on. The [run log](thirty-checks.txt) records both the original and the shorter arithmetic checks. The direct route is slower. Both routes check the same identities. The [20-particle supplement](TwentySix.md) supplies additional independent certificates.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
python3 mixed.py linked/9-15-30.json.gz
python3 spectral.py sector/*-30.json.gz sector/7-15-32.json.gz sector/9-13-32.json.gz sector/11-11-32.json.gz
python3 spectral.py --direct sector/13-13-30.json.gz
~~~

This work builds on the [colour-polynomial proof of Kuprel](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md) and Nie's comparisons. For results that reach much larger even cuts see [Zhang and Cui](https://github.com/DelicateNorman/pc-90157/tree/f7add6c2b58acf867a8b34a35094869de9684c9b). No claim of priority over other proofs is intended.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
