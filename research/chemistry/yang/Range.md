# Yang’s bound for every cut of fourteen fermions

**Result.** For fourteen fermions in $d=2m$ orbitals, $m\ge7$, Yang’s predicted maximal eigenvalue holds at every cut. The convention here is a trace of $\binom{14}{K}$ for the $K$-body density matrix.

With $r=\min(K,14-K)$, $j=\lfloor r/2\rfloor$ and $\varepsilon=r\bmod2$, the sharp value is

$$
\frac{\binom{7-\varepsilon}{j}\binom{m-7+j}{j}}{\binom{m-\varepsilon}{j}} .
$$

The work here gives polynomial certificates for the two remaining odd cuts, each valid throughout $d=24+2t$ with $t$ any nonnegative integer. The argument below specifies the exact arithmetic and how it proves the bounds.

| Cut sizes | Sharp value | Positive tests | Mixing weights | Compressed certificate |
|---|---|---:|---:|---|
| 5 and 9 | $15(m-6)(m-5)/((m-2)(m-1))$ | 782 | 90 | [9 and 5](range/9-5-24.json.gz) |
| 7 | $20(m-6)(m-5)(m-4)/((m-3)(m-2)(m-1))$ | 485 | 24 | [7 and 7](range/7-7-24.json.gz) |

For $14\le d\le22$ we use [Kuprel’s result through 22 orbitals](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/TWENTYTWO.md). At larger dimensions the results through cut four and the consecutive-degree argument from five to six are due to [D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf), Theorems 1.2–1.5. The six-body upper bound is the five-body one multiplied by $14(d-8)/(6d)$, giving the stated value at six. Exchanging the inputs covers the other cuts. The paired constructions attain these bounds. Our [first note](README.md#1-from-a-cut-to-a-wedge) gives the odd construction explicitly and explains the normalization. At even cuts use the normalized sum of monomials on $j$ and $7-j$ pairs among $m$ pairs, without reserved orbitals. Counting the splittings of a set of seven pairs gives the displayed formula.

The [general question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) asks about every particle count. This is a computer-assisted proof for independent review of the full fourteen-particle case. Its exact arithmetic is checked by Python and FLINT. The argument has not been formalized in Lean. We make no priority claim.

## Reproduce the two identities

Use both compressed files linked above, [rangecheck.py](rangecheck.py) and [verify.py](verify.py). With Python 3.10 or later and python-flint installed, run from this directory

~~~sh
sha256sum --check SHA256SUMS.txt
python3 rangecheck.py range/7-7-24.json.gz range/9-5-24.json.gz
~~~

[The recorded output](range-checks.txt) gives the last coefficient tested for each identity. No tolerance, optimization library or matrices from the search code enter the verification. At 24 orbitals the values are $63/11$ and $224/33$, respectively. The [fixed-size checks](README.md#cases-checked-directly) for the first four sizes use separately obtained certificates.

## Background and strategy

We use the three-copy polynomial, particle–hole complement and positive tests from [Kuprel’s work on B26](https://github.com/Kuprel/oqm-b26/tree/a217db4d8600002361676c1fa807b57dbf223470). In particular, [the proof for up to twelve particles](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/TWELVE.md) explains how putting the growing part of a margin in a symmetric power produces a polynomial certificate. Here the smaller tensor factors use ordinary and cofactor powers and a determinant. We give the normalization, the dependence on dimension and the exact checks below.

The intuition is that only one slot changes size when we add orbitals to the complement. We put almost every occurrence of that slot in a single symmetric power. After normalization its pairing with the state polynomial is a derivative at the matrix of all ones. The dependence on the number of added orbitals is then at most linear. This lets us verify a single polynomial identity.

## 1. A sufficient identity

Consider unit maximizers $x,y$ of degrees $(p,q)=(9,5)$ or $(7,7)$ for the squared exterior norm $F=\|x\wedge y\|^2$. For $(9,5)$ use

$$
U(t)=15(t+6)(t+7),\qquad V(t)=(t+10)(t+11).
$$

For $(7,7)$ use

$$
U(t)=20(t+6)(t+7)(t+8),\qquad V(t)=(t+9)(t+10)(t+11).
$$

We must prove $F\le U/V$. Write $P$ for the three-slot polynomial of $(x,x,y)$, with margins $\mu=(p,p,q)$, and $P_h$ for the polynomial after replacing the input in slot $h$ by its conjugate Hodge dual. We use the [two mixing identities](Mixing.md#the-two-identities-at-a-maximum). At this maximum $h_{i,k}=F g_{i,k}$, $g_{i,k}\ge 0$ and $g_{i,0}=1$. The seven-body certificate uses only $i=1$ and the five-body certificate uses both indices.

For every $t$ our identity is

$$
0=\sum_\ell T_\ell(t)+
\sum_{i,k,s}a_{i,k,s}t^s\operatorname{Re}\!\left(V(t)h_{i,k}-U(t)g_{i,k}\right).
$$

The $T_\ell(t)$ are nonnegative by Sections 2 and 3 below, all weights $a$ are positive, and one has $k=s=0$. Thus the second sum would be strictly positive if $F>U/V$. The verifier compares coefficients of the entire polynomial in $t$ on every signed table orbit of $P$. It does not treat the states or their coefficients as independent of dimension. Instead, for each fixed $t$, the identity holds as a linear functional on every coefficient array with the stated symmetries.

## 2. The growing symmetric power

Fix a complemented slot $h\in\{0,2\}$ and put it last by the same permutation on the rows and columns. Write $m(t)$ for the reordered margins, replacing $\mu_h$ by $d-\mu_h$. Let $M$ be the three by three matrix of variables. The matching kernel $K(M;s,r)$ from [Section 4 of the first note](README.md#4-positive-linear-functionals) sums products over all bijections of a row word of counts $s$ with a column word of counts $r$.

For one test the modes are pairs of count vectors $(s_i,r_i)$ with $|s_i|$ and $|r_i|$ fixed. Its determinant power is $e$. Define the auxiliary coefficient

$$
L_{ij}(M)=(\det M)^e K(M;s_i,s_j)K(\operatorname{cof}M;r_i,r_j).
$$

The auxiliary row count is $\alpha_{i,k}=s_{i,k}+|r_i|-r_{i,k}+e$ and the column count is $\alpha_j$. Require $\alpha_i\le m(0)$ and $\alpha_{i,2}\le1$. Put $\beta_i=m(t)-\alpha_i$ and $\beta_i!=\prod_k \beta_{i,k}!$. The full coefficient is

$$
R_{ij}(M,t)=L_{ij}(M)\frac{K(M;\beta_i,\beta_j)}{\beta_i!\,\beta_j!}.
$$

All residual counts are nonnegative and their sums agree. Dividing the vector of each mode by the positive number $\beta_i!$ gives precisely the displayed normalization on each side. Thus the full family arises from vectors in the same tensor power space and is admissible in the positive Fischer tests. The option $h=-1$ uses $P$ directly, requires $\alpha_i=\mu$ in the original order and omits the last kernel and the factorials.

## 3. Why evaluating the growing part twice suffices

Let $E$ be the matrix of all ones. Write $P'_h$ for the complemented state polynomial with the new order of slots. For an auxiliary monomial $M^B$ in $L_{ij}$ and a table $T$ of margins $m(t)$ the residual coefficient in $R_{ij}$ is zero unless $T\ge B$. Otherwise it is $1/(T-B)!$ per unit coefficient of $M^B$. Indeed the number of matchings with residual table $T-B$ is $\beta_i!\beta_j!/(T-B)!$. Here a table factorial is the product of all its entry factorials.

After multiplication by $T!$ in the Fischer pairing, we obtain exactly the falling factorials from applying the differential monomial $\partial^B$ at $E$. Consequently

$$
[P'_h,R_{ij}(\cdot,t)]=L_{ij}(\partial)P'_h(E).
$$

This also explains why the denominator depends on the two residual count vectors instead of the residual degree alone.

Write the matrix in the new order as $\left(\begin{smallmatrix} A&b\\c&w\end{smallmatrix}\right)$. By the [complement identity](README.md#3-complementing-one-slot) and row homogeneity, for $w\ne0$ we have

$$
P'_h\!\begin{pmatrix} A&b\\c&w\end{pmatrix}
=w^{d-\mu_h}\,
P'\!\begin{pmatrix} A-bc/w&b\\-c/w&1\end{pmatrix}.
$$

Here $P'$ is the original polynomial with the same reordering of slots. The formula is valid near $E$, where $w=1$. On the right, treating the coefficients of $P'$ as formal inputs, the only dependence on $t$ comes from $w^{d-\mu_h}$. Every monomial of $L_{ij}$ differentiates at most once in $w$ since $\alpha_{i,2}\le1$. The result is therefore affine in $t$ as a linear functional on the original tables. In both certificates $d\ge2p+q$, so even a single original monomial in the substitution has no negative remaining diagonal exponent.

The checker implements an independent way of computing these affine functions. For fixed modes it builds the **full** residual symmetric kernels at $t=0$ and $t=1$, computes the Fischer weights by factorials, and pulls back the complement substitution on each original table. Writing these results as $C_0$ and $C_1$, the function at general $t$ is $C_0+t(C_1-C_0)$. This interpolation applies to the constant-mode pairings only. The verifier multiplies by the remaining polynomial weights by ordinary coefficient convolution and checks every coefficient. Checking the conjectural bound at just two dimensions would not give the conclusion.

## 4. Certificate format and exact checks

The compressed JSON has scalar fields `p,q,d` for the two degrees and starting dimension, plus a positive integer `grid` denoted by $G$. Each entry of `tests` has the form

~~~text
[h, e, shift, denominator, modes, vectors, low, extras]
~~~

The modes contain $[s_i,r_i]$ as above. The vector array gives the integer matrix polynomial $W(t)$, indexed by row, increasing exponent, then mode. The positive integer matrix $Q$ is encoded by the last two arrays. The test is the sum of the paired $R_{ij}$ weighted by the corresponding entries of

$$
\frac{t^{\text{shift}}}{\text{denominator}} W(t)^{\mathsf T} Q W(t).
$$

The upper triangle of $Q$ is $G$ times the list `low`, in row order, plus the sparse residues `extras` given as zero-based position and positive value below $G$. If the symmetric low matrix is $B$ with $r$ rows, the checker verifies all leading principal minors of $B-rI$ are positive. The remainder $Q/G-(B-rI)$ has diagonal at least $r$ and off-diagonal entries of absolute value below one. It is positive definite by strict diagonal dominance. This proves positivity with integer determinants of modest size, even when the entries of $Q$ have thousands of digits.

Each `mix` entry $[i,k,s,c,b,r]$ specifies $a_{i,k,s}=(Gb+r)/c$. The checker enforces positivity and a nonzero constant term at $k=0$. It multiplies all contributions by a common positive integer to avoid fractions. The last step sums the signed symmetries described in [Section 2 of the first note](README.md#2-the-three-slot-polynomial-and-its-symmetries). Each resulting coefficient is exactly zero.

## 5. Search and verification

We searched for polynomial row vectors annihilating the known paired maximizer at a collection of parameter values. The search restricted the test Gram matrices to combinations of these vectors and used a primal-dual semidefinite method to find a strictly positive solution of the coefficient equations. We then rounded and corrected independent columns over the rationals. The sampling, choice of subspaces and numerical search play no part in verification. The certificate supplies the final integer vectors and weights, and the checker reconstructs the coefficient identity from the tensor kernels.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
