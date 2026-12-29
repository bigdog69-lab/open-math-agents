# The middle cuts of twenty fermions

For twenty fermions in $d=2m$ orbitals, $m\ge10$, consider the $K$-body density matrix with trace $\binom{20}{K}$. Its largest possible eigenvalue at **every** $K\in\{9,10,11\}$ is

$$
\Lambda_9=\Lambda_{11}=126\frac{\binom{m-6}{4}}{\binom{m-1}{4}},
\qquad
\Lambda_{10}=252\frac{\binom{m-5}{5}}{\binom m5}.
$$

The same method now settles **all cuts** at $d=28,30,32,34,36$. At those dimensions put $r=\min(K,20-K)$, $j=\lfloor r/2\rfloor$, and $\varepsilon=r\bmod 2$. Then

$$
\Lambda_K=\frac{\binom{10-\varepsilon}{j}\binom{m-10+j}{j}}{\binom{m-\varepsilon}{j}}.
$$

These are computer-assisted results offered for independent review. The [project question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) remains open. The new identities use exact arithmetic and have not been formalized in Lean.

## The dimension-dependent identity

By the [exterior-product formulation](README.md#1-from-a-cut-to-a-wedge), $\Lambda_9$ is the maximum $F$ of $\|x\wedge y\|^2$ on pairs of unit forms of degrees 11 and 9. The paired construction gives the proposed lower bound. To see the upper bound for $d=32+2t$, $t$ any nonnegative integer, put

$$
U=126(t+7)(t+8)(t+9)(t+10),\qquad V=(t+12)(t+13)(t+14)(t+15).
$$

The [integer certificate](range/11-9-32.json.gz) gives the following identity for the signed table coefficients of the three-slot polynomial built from $(x,x,y)$ with margins $(11,11,9)$.

$$
0=\sum_{\ell=1}^{964} T_\ell(t)
 + \sum_{i,k,s} a_{i,k,s}\,t^s \operatorname{Re}\!\left(Vh_{i,k}-Ug_{i,k}\right).
$$

There are 306 direct positive tests, 136 tests complementing the first slot, and 522 complementing the last. Each $T_\ell$ is nonnegative by the [matching-kernel construction](Range.md#2-the-growing-symmetric-power) and the exact positive Gram matrix checks. The 42 mixing weights $a_{i,k,s}$ are positive. They include $(i,k,s)=(1,0,0)$. At a maximizing pair the [mixing equations](Mixing.md#the-two-identities-at-a-maximum) give $h_{i,k}=F g_{i,k}$ with $g_{i,k}\ge0$ and $g_{1,0}=1$. If $F>U/V$, the second sum is strictly positive, a contradiction.

The only dimension-dependent part of a complemented pairing comes from differentiating the power of the last diagonal variable. The [auxiliary degree argument](Eighteen.md#why-a-finite-check-suffices-for-every-dimension) applies since $32\ge2\cdot11+9$. In this data the auxiliary degree is at most two. If $C_a$ denotes the pairing of one table at $t=a$, the verifier constructs twice the pairing as

$$
(t-1)(t-2)C_0+2t(2-t)C_1+t(t-1)C_2.
$$

After multiplying by the polynomial Gram weights it checks each coefficient through degree seven, the full degree of the resulting identity. It does this in the space of formal tables before substituting the particular state at each dimension. No dependence of a maximizer on $t$ is assumed. For example, at 32 orbitals the two central values are $252/13$ and $693/26$.

## Remaining finite calculations

Each entry below is a sharp squared wedge norm. Links lead to the data checked by [mixed.py](mixed.py) with the argument of [Mixing.md](Mixing.md). The first row uses the earlier [24-orbital result](TwentyFour.md). Empty entries are left open by this calculation.

| Orbitals | 5 and 15 | 7 and 13 | 9 and 11 |
|---:|---:|---:|---:|
| 24 | [216/55](TwentyFour.md) | [56/11](linked/13-7-24.json.gz) | [63/11](linked/11-9-24.json.gz) |
| 26 | | [84/11](linked/13-7-26.json.gz) | [98/11](linked/11-9-26.json.gz) |
| 28 | [90/13](linked/15-5-28.json.gz) | [1470/143](linked/13-7-28.json.gz) | [1764/143](linked/11-9-28.json.gz) |
| 30 | [108/13](linked/15-5-30.json.gz) | [168/13](linked/13-7-30.json.gz) | [2268/143](linked/11-9-30.json.gz) |
| 32 | [48/5](linked/15-5-32.json.gz) | [1008/65](linked/13-7-32.json.gz) | polynomial |
| 34 | [54/5](linked/15-5-34.json.gz) | [18](linked/13-7-34.json.gz) | polynomial |
| 36 | [405/34](linked/15-5-36.json.gz) | [693/34](linked/13-7-36.json.gz) | polynomial |
| 38 | [220/17](linked/15-5-38.json.gz) | | polynomial |
| 40 | [264/19](linked/15-5-40.json.gz) | | polynomial |
| 42 | [1404/95](linked/15-5-42.json.gz) | | polynomial |

For $d=20,22$ use [Kuprel’s results through 22 orbitals](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/TWENTYTWO.md). For cuts through four use the elementary one-particle bound and [D. Gallardo Loya’s Theorems 1.2–1.5](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf). His consecutive-degree inequality gives

$$
\Lambda_K\le\frac{20(d-20+K)}{Kd}\,\Lambda_{K-1}.
$$

For even $K=6,8,10$ the multiplier is exactly the ratio of the two proposed values. Apply it whenever the preceding odd cut is known. Symmetry under exchanging the factors gives the complementary cuts. The [paired construction](README.md) supplies all the lower bounds. In particular the result for $K=10$ uses only the result at $K=9$ and this inequality.

## Reproduction

Run in the directory containing this note, with Python and python-flint installed and assertions enabled. The [recorded checks](twenty-checks.txt) list all 18 new certificates. The polynomial verification can take several hours on one core.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 mixed.py linked/11-9-*.json.gz linked/13-7-*.json.gz linked/15-5-*.json.gz
python3 rangecheck.py range/11-9-32.json.gz
~~~

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
