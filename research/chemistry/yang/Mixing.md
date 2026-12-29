# More cuts at 24 orbitals

The [first note](README.md) gives the exterior-product formulation, the sharpness construction, the signed symmetries, the complement substitution and the positivity argument. This note extends it by allowing two different kinds of coefficients at the maximizing pair. This is a computer-assisted mathematical proof with exact integer verification. It has not been formalized in Lean.

## Results

The six direct checks use the following parameters. The bound is the maximum eigenvalue for a reduced density matrix of trace $\binom{N}{K}$, with $N=p+q$ and $K=p$ or $q$.

| Particles | Cut sizes | Sharp bound | Positive tests | Mixing terms | Dimension equations | Data |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 16 | 5 and 11 | 63/11 | 121 | 17 | 3 | [11–5](linked/11-5-24.json.gz) |
| 18 | 5 and 13 | 56/11 | 122 | 19 | 37 | [13–5](linked/13-5-24.json.gz) |
| 18 | 7 and 11 | 224/33 | 158 | 19 | 13 | [11–7](linked/11-7-24.json.gz) |
| 18 | 9 | 245/33 | 158 | 19 | 3 | [9–9](linked/9-9-24.json.gz) |
| 20 | 7 and 13 | 56/11 | 159 | 21 | 83 | [13–7](linked/13-7-24.json.gz) |
| 20 | 9 and 11 | 63/11 | 183 | 21 | 37 | [11–9](linked/11-9-24.json.gz) |

Together with [the earlier certificates](README.md#cases-checked-directly), these establish every cut at 24 orbitals for 14, 16 and 18 particles. The verified 7 and 9 cuts at 20 particles also give the 8 and 10 cuts. To get the 6 cut, first use the 13 cut to obtain 14 and then exchange the two inputs. Here we use the consecutive-degree theorem of Gallardo Loya, as explained in the first note, and the established bounds through four particles on the smaller side. The outstanding split in this calculation at 20 particles is 5 and 15.

The three-color method, the two mixing identities and the idea of using both come from [Kuprel, *Yang’s conjecture for fermionic reduced density matrices*](https://github.com/Kuprel/oqm-b26/tree/a217db4d8600002361676c1fa807b57dbf223470), in particular [the two-polynomial proof at 22 orbitals](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/TWENTYTWO.md#reading-the-moments-from-two-polynomials). The present certificates each use only one polynomial and its complements. They need no comparison with the optimum of a different particle count. We supply new data and a separate checker for these parameters.

## Check the data

Use Python 3.10 or newer with python-flint installed. From the directory containing this file run

~~~sh
sha256sum --check SHA256SUMS.txt
python3 mixed.py linked/*.json.gz
~~~

The files are ordinary JSON compressed with gzip. The checker reads them directly. [Recorded output](mixing-checks.txt) lists the individual runs. The programs require assertions enabled. Each comparison is exact. The verifier imports only the polynomial routines in [verify.py](verify.py), Python standard libraries and python-flint. It does not call a semidefinite solver.

## The two identities at a maximum

Use the notation of the first note, with $P$ built from $(x,x,y)$ in the three slots and degrees $\mu=(p,p,q)$. Let $J$ merge the last two slots as in Section 5 there. For $i\in\{1,2\}$ write $j=3-i$. Define $A_{i,z}$ as the identity with extra entries $1$ at $(0,i)$ and $-z$ at $(i,0)$. Put

$$
g_{i,k}=[z^k]P(A_{i,z}),\qquad
h_{i,k}=[z^k]P(A_{i,z}J).
$$

In terms of the coefficient of the exponent table $T$ in $P$, both functionals select $T_{i0}=k$ and use sign $(-1)^k$. For $g$ additionally require $T_{jj}=\mu_j$. For $h$ instead require $T_{j0}=0$. These rules follow by direct matrix multiplication.

At a maximizing unit pair, with $F=\|x\wedge y\|^2$,

$$
g_{i,0}=1,\qquad g_{i,k}\ge0,\qquad h_{i,k}=F g_{i,k}.
$$

For each $i$, complementing slot $i$ gives the squared norm argument in the first note. For $i=1$ the eigenvector equation for $x$ gives the last equality. For $i=2$, interchange slots 1 and 2 on both sides of the inner product. The sign caused by sorting the two factors cancels between the two sides. The merged matrix $J$ is unchanged by this permutation. The two inputs to the merge are now $y,x$ and contracting the final slot against $x$ leaves the normal operator of $v\mapsto v\wedge x$ acting on $y$. This gives $F y$ by maximality with $x$ fixed. It proves the second identity with the same value $F$.

## Extra linear equations from dimension

Write $E$ for the three by three matrix of all ones and let $C$ have indeterminate entries only in its upper left two by two corner. For any four nonnegative integers $u=(u_{00},u_{01},u_{10},u_{11})$ with $|u|<2p+q-d$ we have

$$
L_u(P)=\sum_T P_T\prod_{0\le i,j<2}\binom{T_{ij}}{u_{ij}}=0 .
$$

Indeed, order the monomials in the exterior basis by orbital. Each matrix element of $\Lambda((C+tE)\otimes I)$ is zero or a signed product of minors, one for each of the $d$ orbitals. Every minor has degree at most one in $t$ since $E$ has rank one. Thus $P(C+tE)$ has degree at most $d$ in $t$. The coefficient of $C^u t^{2p+q-|u|}$ is exactly the displayed sum by the binomial formula. Its power of $t$ is too large, proving that it vanishes. No vanishing is assumed for an individual table.

## What the certificate verifies

For each parameter triple let $Y$ be the rational value from the first note. The JSON field `tests` uses exactly the same positive Fischer tests as in that note. The field `mix` lists the positive rational weights $\alpha_{i,k}$ as $[i,k,\text{numerator},\text{denominator}]$. The field `degrees` lists pairs $[u,b_u]$ with signed integer coefficients. After the two signed exchanges and transposition of Section 2 of the first note, the checker proves the following identity on real parts, coefficient by coefficient.

$$
0=\sum_{\ell}\text{positive test}_{\ell}(P)
+\sum_{i,k}\alpha_{i,k}\operatorname{Re}(h_{i,k}-Y g_{i,k})
+\sum_u b_u\operatorname{Re}L_u(P).
$$

Each test is nonnegative by the positive Gram matrix and complement arguments in Sections 3 and 4 of the first note. The last sum vanishes. The middle sum equals $(F-Y)\sum_{i,k}\alpha_{i,k}g_{i,k}$. At least one weight at $k=0$ is positive, so $F>Y$ would make the right hand side strictly positive. The paired state in Section 1 attains $Y$ in every listed case.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
