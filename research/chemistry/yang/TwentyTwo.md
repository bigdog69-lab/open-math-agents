# Yang's bound at 22 particles in 30 orbitals

Consider the $K$-particle reduced density matrix of a unit 22-fermion state on $\mathbb C^{30}$, normalized to trace $\binom{22}{K}$. The following computer-assisted result is offered for independent review. The three specific odd-cut bounds below have exact finite certificates. The all-cuts deduction also uses the third- and fifth-cut theorems cited below. The [general question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) remains open.

Put $r=\min(K,22-K)=2j+\varepsilon$ with $\varepsilon\in\{0,1\}$. At every cut the maximum possible largest eigenvalue is

$$
\Lambda_K=\frac{\binom{11-\varepsilon}{j}\binom{4+j}{j}}{\binom{15-\varepsilon}{j}}.
$$

| Smaller cut | Maximum | Smaller cut | Maximum |
|---:|---:|---:|---:|
| 1 | 1 | 2 | 11/3 |
| 3 | 25/7 | 4 | 55/7 |
| 5 | 675/91 | 6 | 165/13 |
| 7 | 150/13 | 8 | 220/13 |
| 9 | 2100/143 | 10 | 252/13 |
| 11 | 2268/143 | | |

The trivial zeroth and full cuts have value one.

## Three odd cuts

For unit forms of degrees $p$ and $q$ let $F$ be the maximum of $\|x\wedge y\|^2$. This maximum exists by compactness. The [exterior-product formulation and lower bound](README.md#1-from-a-cut-to-a-wedge) give the equivalence with the density-matrix question and the sharp lower bound at the paired state.

We prove the other direction by the [two mixing equations](Mixing.md#the-two-identities-at-a-maximum). Each row of this table represents a separate proof. The two orders for the 9 and 13 split provide a cross-check. They use different margins and independent coefficient identities.

| $(p,q)$ | Value $Y$ | Direct tests | First slot complemented | Last slot complemented | Mixing terms | Dimension equations |
|---|---:|---:|---:|---:|---:|---:|
| (15,7) | [150/13](linked/15-7-30.json.gz) | 53 | 85 | 81 | 23 | 37 |
| (9,13) | [2100/143](linked/9-13-30.json.gz) | 47 | 78 | 75 | 19 | 0 |
| (13,9) | [2100/143](linked/13-9-30.json.gz) | 63 | 94 | 91 | 23 | 13 |
| (11,11) | [2268/143](linked/11-11-30.json.gz) | 61 | 93 | 89 | 23 | 3 |

For each row, take a maximizing pair and the exterior-power polynomial $P$ of $(x,x,y)$ with margins $(p,p,q)$. The files specify exact rational identities

$$
0=\sum_\ell T_\ell(P)
 +\sum_{i,k}\alpha_{i,k}\operatorname{Re}(h_{i,k}-Yg_{i,k})
 +\sum_u b_u\operatorname{Re}L_u(P).
$$

Here $T_\ell$ are the nonnegative [Fischer pairings](README.md), including the indicated complements. The terms $L_u$ come from the upper left two-by-two subtable with degree $|u|<2p+q-30$. They vanish by the [dimension argument](Mixing.md#extra-linear-equations-from-dimension). The verifier checks all these degree constraints and the identities after the signed slot exchanges and real transpose symmetry. For the middle split $p=q=11$ we use just the two copies of $x$ for these exchange relations. We do not presume that $x=y$.

At the maximum $h_{i,k}=Fg_{i,k}$ and $g_{i,k}\ge0$, with $g_{i,0}=1$. The rational weights $\alpha_{i,k}$ are positive on the listed terms and always include a zeroth term. Consequently $F>Y$ would make the right hand side strictly positive. This proves the upper bounds.

## All the other cuts

The one-particle case is the unit occupation bound. Use [D. Gallardo Loya's third-cut and consecutive-degree results](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf) and [Z. Nie, version 6.0, Theorem 21.1](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex) for the fifth cut. At the even cuts $K=2,4,6,8,10$, the inequality

$$
\Lambda_K\le \frac{22(8+K)}{30K}\Lambda_{K-1}
$$

has the exact ratio of the proposed values on the right. The paired lower bounds therefore give equality. Exchanging the two exterior factors handles all complementary cuts.

Nie's corollary in Section 23 covers every cut through 20 particles or through 28 orbitals. The parameters here exceed both cutoffs. [Zhang and Cui](https://github.com/DelicateNorman/pc-90157/tree/f7add6c2b58acf867a8b34a35094869de9684c9b) have substantially broader results for even cuts. The three odd cuts are the purpose of this calculation. The proof builds on the three-color method of [Kuprel](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md).

## Reproduction

Use Python 3.10 or later, python-flint and assertions enabled. Run these commands in the directory containing this file.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
python3 batchmixed.py linked/15-7-30.json.gz linked/9-13-30.json.gz linked/11-11-30.json.gz
python3 mixed.py linked/13-9-30.json.gz
~~~

[Recorded checks](twentytwo-checks.txt) include runs with bounded kernel caches. Both verifiers read the same format. The [blocked version](batchmixed.py) multiplies the large Gram entries by blocks of small integer kernel coefficients. Each symmetric pair of modes is processed once and its transpose restored by averaging. An off-diagonal entry carries twice the weight of one orientation. The pullback of a complemented channel is performed only after reconstructing its full array. This speeds up replay without weakening the coefficient or positivity checks. The two verifiers share the basic kernel functions and Gram tests. They are independent of the numerical search. These are arithmetic certificates with a written mathematical argument. No Lean formalization of these new identities is claimed.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
