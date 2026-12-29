# Yang’s bound for all cuts of eighteen fermions

Consider $18$ fermions in $d=2m$ orbitals, $m\ge9$. Normalize the $K$-body density matrix to have trace $\binom{18}{K}$. Its largest possible eigenvalue, over all unit states, is

$$
\boxed{\displaystyle
\frac{\binom{9-\varepsilon}{j}\binom{m-9+j}{j}}{\binom{m-\varepsilon}{j}}}
\quad\text{where}\quad
r=\min(K,18-K),\quad j=\lfloor r/2\rfloor,\quad\varepsilon=r\bmod 2 .
$$

This is a computer-assisted proof for a fixed particle count. It combines three new polynomial identities with prior results and nine fixed-size cases. The identities can be verified with exact integers. The [general question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) allows any even particle count and remains open. The certificates are offered for independent review.

## What the identities cover

By [the exterior-product formulation](README.md#1-from-a-cut-to-a-wedge), we need the largest squared wedge norm $F$ for two unit forms of degrees $p,q$, where $p+q=18$. The three rows below are the odd cuts beyond the known small degrees. Each row uses its own integer parameter $t\ge0$.

| Split | Orbitals | Bound $U(t)/V(t)$ | Auxiliary degree | Positive tests | Mixing weights |
|---|---|---|---:|---:|---:|
| [9 and 9](range/9-9-28.json.gz) | $28+2t$ | $70(t+6)(t+7)(t+8)(t+9)/((t+10)(t+11)(t+12)(t+13))$ | 1 | 793 | 38 |
| [11 and 7](range/11-7-30.json.gz) | $30+2t$ | $56(t+7)(t+8)(t+9)/((t+12)(t+13)(t+14))$ | 2 | 963 | 76 |
| [13 and 5](range/13-5-32.json.gz) | $32+2t$ | $28(t+8)(t+9)/((t+14)(t+15))$ | 3 | 997 | 95 |

The starting values are $1764/143$, $168/13$ and $48/5$, respectively. Here are all the smaller cases needed beyond 22 orbitals. Entries link to the fixed-size data.

| Split | 24 orbitals | 26 orbitals | 28 orbitals | 30 orbitals |
|---|---|---|---|---|
| 9 and 9 | [245/33](linked/9-9-24.json.gz) | [980/99](linked/9-9-26.json.gz) | polynomial | polynomial |
| 11 and 7 | [224/33](linked/11-7-24.json.gz) | [98/11](linked/11-7-26.json.gz) | [1568/143](linked/11-7-28.json.gz) | polynomial |
| 13 and 5 | [56/11](linked/13-5-24.json.gz) | [70/11](linked/13-5-26.json.gz) | [98/13](linked/13-5-28.json.gz) | [112/13](linked/13-5-30.json.gz) |

The fixed cases were established in [Mixing.md](Mixing.md) and [Sixteen.md](Sixteen.md). For $18\le d\le22$ use [Kuprel’s results through 22 orbitals](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/TWENTYTWO.md). For the cuts up to four use [D. Gallardo Loya’s Theorems 1.2–1.5](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf). For $K=6,8$ apply his consecutive-degree inequality with multiplier $18(d-18+K)/(Kd)$ to the odd result for $K-1$. Substitution gives exactly the displayed bound. Complementary cuts agree by the singular-value decomposition.

Sharpness at odd cuts follows from [the paired construction](README.md#1-from-a-cut-to-a-wedge). For even $K=2j$ on the smaller side, take the normalized equal sums of all products of $j$ and $9-j$ pairs from the same $m$ orthogonal pairs. Every product of nine distinct pairs occurs $\binom{9}{j}$ times with the same sign. Squaring and summing gives the displayed value.

## Why a finite check suffices for every dimension

We use [Kuprel’s three-copy method](https://github.com/Kuprel/oqm-b26/tree/a217db4d8600002361676c1fa807b57dbf223470), with the signed symmetries, complement identity and Fischer positivity explained in [the first note](README.md). Write $\mu=(p,p,q)$ for the original margins. For the complemented slot $h$ put that slot last and replace its margin by $d-\mu_h$ to give $m(t)$. The direct tests omit the complement.

For a fixed pair of modes, the auxiliary kernel and its row count are

$$
L_{ij}(M)=(\det M)^e K(M;s_i,s_j)K(\operatorname{cof}M;r_i,r_j),\qquad
\alpha_{i,k}=s_{i,k}+|r_i|-r_{i,k}+e.
$$

Here $K$ denotes the matching kernel, not the size of a cut. Require $\alpha_i\le m(0)$, put $\beta_i=m(t)-\alpha_i$, and multiply $L_{ij}$ by $K(M;\beta_i,\beta_j)/(\beta_i!\,\beta_j!)$. As proved in [Sections 2–3 of Range.md](Range.md#2-the-growing-symmetric-power), the result is a positive test family. Its Fischer pairing with the complemented state polynomial equals $L_{ij}(\partial)$ applied to that polynomial at the all-ones matrix.

Let $w$ be the last diagonal variable. For formal coefficients of the original state polynomial the only explicit dependence on $t$ after complementing is the factor $w^{d-\mu_h}$. Each monomial of $L_{ij}$ contains at most $\alpha_{i,2}$ occurrences of $w$. Each derivative of order $k$ of that factor at $w=1$ gives a falling factorial of degree $k$ in $d-\mu_h$, hence in $t$. The checker bounds $\alpha_{i,2}$ by the auxiliary degree in the table. All starting dimensions satisfy $d\ge2p+q$.

For example, in the last row, let $C_s$ be the constant-mode pairing rebuilt from full symmetric kernels at $t=s$. Six times the pairing at general $t$ is

$$
(6-11t+6t^2-t^3)C_0+(18t-15t^2+3t^3)C_1
+(-9t+12t^2-3t^3)C_2+(2t-3t^2+t^3)C_3 .
$$

The verifier uses two or three values in the first two rows. It applies the same overall multiplier to the direct tests and mixing terms in each file. The interpolation concerns the linear functional on each original table. It places no restriction on how the maximizing states vary with dimension.

The weighted tests also contain polynomial matrices. The checker multiplies out every power, using the [Gram format and exact positive definiteness checks](Range.md#4-certificate-format-and-exact-checks). It then verifies that the sum of the nonnegative tests and the mixing terms

$$
\sum_{i,k,s} a_{i,k,s}\,t^s\operatorname{Re}(V(t)h_{i,k}-U(t)g_{i,k})
$$

vanishes coefficient by coefficient modulo signed symmetries. All the $a_{i,k,s}$ in the files are positive, and at least one has $k=s=0$. At a unit maximizing pair [the two identities](Mixing.md#the-two-identities-at-a-maximum) give $h_{i,k}=F g_{i,k}$ with $g_{i,k}\ge0$ and $g_{i,0}=1$. If $F>U/V$, the mixing sum is strictly positive because $V>0$. This contradicts the verified identity and proves the upper bound.

## Reproduction

With Python 3.10 or later, assertions enabled and python-flint installed, run these commands from this directory. The larger checks can take tens of minutes or longer. The [recorded results](eighteen-checks.txt) include all twelve files used directly above.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 mixed.py linked/9-9-*.json.gz linked/11-7-*.json.gz linked/13-5-*.json.gz
python3 rangecheck.py range/9-9-28.json.gz
python3 rangecheck.py range/11-7-30.json.gz
python3 rangecheck.py range/13-5-32.json.gz
~~~

The numerical search used a positive-semidefinite feasibility problem, followed by an exact rational correction of selected Gram entries. The independent checks read the certificates and reconstruct the test functionals from their combinatorial definitions. They need no optimizer or search cache. These identities have not been formalized in Lean.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
