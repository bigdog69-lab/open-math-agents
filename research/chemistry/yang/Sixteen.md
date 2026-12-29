# Yang’s bound for every cut of sixteen fermions

For $N=16$ particles in $d=2m$ orbitals, $m\ge 8$, the maximal eigenvalue of the $K$-body density matrix with trace $\binom{16}{K}$ is

$$
\boxed{\displaystyle
\frac{\binom{8-\varepsilon}{j}\binom{m-8+j}{j}}{\binom{m-\varepsilon}{j}}}
\qquad
r=\min(K,16-K),\quad j=\lfloor r/2\rfloor,\quad\varepsilon=r\bmod 2 .
$$

This note gives a computer-assisted proof. The new work consists of two polynomial identities, each covering infinitely many dimensions, and the fixed-dimension checks below. The identities are verifiable with integer arithmetic. The [general question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) has arbitrary particle count and stays open. This package is for independent review. It makes no claim of priority or of a Lean verification of the identities.

## Proof and coverage

[Section 1 of the first note](README.md#1-from-a-cut-to-a-wedge) reduces the problem to the largest squared norm $F$ of a wedge of unit forms of degrees $p,q$, where $p+q=16$. Exchanging $p,q$ preserves that norm. The following two rows are the principal certificates.

| Split | Dimensions | Upper bound $U/V$ | Positive tests | Mixing weights | Data |
|---|---|---|---:|---:|---|
| 9 and 7 | $d=26+2t$ | $35(t+6)(t+7)(t+8)/((t+10)(t+11)(t+12))$ | 671 | 51 | [Affine](range/9-7-26.json.gz) |
| 11 and 5 | $d=28+2t$ | $21(t+7)(t+8)/((t+12)(t+13))$ | 771 | 85 | [Quadratic](range/11-5-28.json.gz) |

In each row $t$ ranges over all nonnegative integers. At $d=24$ we use the earlier certificates for [9 and 7](certs/9-7-24.json) and [11 and 5](linked/11-5-24.json.gz). At $d=26$ the second row needs the separate [11 and 5 certificate](linked/11-5-26.json.gz), with value $147/22$. Thus both splits hold from 24 orbitals onward. For $16\le d\le22$ we invoke [Kuprel’s proof through 22 orbitals](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/TWENTYTWO.md).

For the remaining cuts use D. Gallardo Loya’s [results through four particles and the consecutive-degree theorem](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf), Theorems 1.2–1.5. For $K=6,8$ the multiplier from $K-1$ to $K$ is $16(d-16+K)/(Kd)$. Inserting the odd-cut value gives precisely the displayed formula. This handles all smaller sides. To attain the value use the paired construction in the first note at odd cuts. At even cuts take the two unit equal sums of monomials on $j$ and $8-j$ pairs out of $m$ pairs. Each output set of eight pairs has $\binom{8}{j}$ equal-sign splittings, giving the claimed squared norm.

## Why the second identity is quadratic before weighting

We follow [the fourteen-particle proof](Range.md) with the two mixing identities from [Mixing.md](Mixing.md#the-two-identities-at-a-maximum). These use the three-copy polynomial, crossing and Fischer positivity developed in [Kuprel’s work on B26](https://github.com/Kuprel/oqm-b26/tree/a217db4d8600002361676c1fa807b57dbf223470). The verifier checks that the sum of positive tests and the following mixing terms vanishes as a polynomial functional on the original tables, modulo their signed symmetries.

$$
\sum_{i,k,s}a_{i,k,s}t^s\operatorname{Re}\!\left(V(t)h_{i,k}-U(t)g_{i,k}\right).
$$

The coefficients $a_{i,k,s}$ are positive and at least one has $k=s=0$. At a unit maximizing pair $h_{i,k}=Fg_{i,k}$, $g_{i,k}\ge0$, and $g_{i,0}=1$. Since $V(t)>0$, the displayed sum would be strictly positive if $F>U(t)/V(t)$. This proves the upper bound once the identity is checked.

The first row uses the same degree bound as [Range.md, Sections 2–3](Range.md#2-the-growing-symmetric-power). For the second row we permit **two** occurrences of the last color in either margin of the auxiliary kernel. More explicitly, first move the complemented slot $h$ to the end. For auxiliary mode $(s_i,r_i)$ of determinant degree $e$ require

$$
\alpha_{i,2}=s_{i,2}+|r_i|-r_{i,2}+e\le2 .
$$

Every auxiliary margin must still fit at the starting dimension. The full kernel adds a symmetric tensor on the residual margins, divided by the product of their row and column factorials, just as in Section 2. This preserves positivity. By the matching count in Section 3 the resulting Fischer pairing is an auxiliary differential operator applied at the all-ones matrix. Write $w$ for the last diagonal variable. The only explicit dependence on $t$ in the crossed state polynomial is the factor $w^{d-\mu_h}$, with $\mu_h$ the original degree of that slot. The operator differentiates in $w$ at most twice. Its value at $w=1$ is therefore polynomial of degree at most two in $t$ as a linear functional on the original coefficient table. Both starting dimensions satisfy $d\ge2p+q$.

For each constant pair of modes the checker rebuilds the full symmetric kernels at $t=0,1,2$ and applies the crossing substitution. If these three values are $C_0,C_1,C_2$, twice the functional is

$$
(2-3t+t^2)C_0+(4t-2t^2)C_1+(t^2-t)C_2 .
$$

The checker also doubles the direct tests and the mixing terms. For the affine file it uses just $C_0+t(C_1-C_0)$. It combines these expressions with every power of the Gram polynomials and the mixing terms by exact convolution. Thus the full weighted identity can have considerably higher degree. Its coefficients vanish individually. The physical maximizing pair may vary with dimension.

The data format and positive definiteness checks are as in [Range.md, Section 4](Range.md#4-certificate-format-and-exact-checks). To search for the quadratic identity we used short integer polynomial vectors that annihilate the paired example. We also included powers of $t$ times some of the vectors in the same Gram matrix, allowing cross terms between powers. These choices only affect the search.

## Additional finite checks

We independently checked the 11 and 5 split at [28](linked/11-5-28.json.gz), [30](linked/11-5-30.json.gz) and [32](linked/11-5-32.json.gz) orbitals using fixed-size certificates. They give $98/13$, $108/13$ and $9$, agreeing with the quadratic certificate.

The three cases at 26 orbitals below extend the [24-orbital result](Mixing.md) to all cuts of **eighteen particles in 26 orbitals**, by the same consecutive-degree theorem with multiplier $18(d-18+K)/(Kd)$ at even $K$.

| Orbitals | Cut sizes for 18 particles | Sharp value | Data |
|---:|---|---:|---|
| 26 | 5 and 13 | $70/11$ | [13 and 5](linked/13-5-26.json.gz) |
| 26 | 7 and 11 | $98/11$ | [11 and 7](linked/11-7-26.json.gz) |
| 26 | 9 | $980/99$ | [9 and 9](linked/9-9-26.json.gz) |
| 28 | 5 and 13 | $98/13$ | [13 and 5](linked/13-5-28.json.gz) |
| 28 | 7 and 11 | $1568/143$ | [11 and 7](linked/11-7-28.json.gz) |
| 30 | 5 and 13 | $112/13$ | [13 and 5](linked/13-5-30.json.gz) |

## Reproduce the checks

From this directory, with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -m pip install python-flint
sha256sum --check SHA256SUMS.txt
python3 verify.py certs/9-7-24.json
python3 mixed.py linked/11-5-*.json.gz
python3 rangecheck.py range/9-7-26.json.gz range/11-5-28.json.gz
python3 mixed.py linked/13-5-*.json.gz linked/11-7-*.json.gz linked/9-9-*.json.gz
~~~

[Recorded checks](sixteen-checks.txt) list the new cases. All three checkers are self-contained within this directory and use python-flint and Python’s standard library. No semidefinite optimization software or saved search matrices are needed.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
