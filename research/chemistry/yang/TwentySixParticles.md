# Yang’s eigenvalue bound for twenty-six fermions

[Statement](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) · [PDF](Yang26.pdf) · [Companion proof through 34 orbitals](ThirtyFour.md) · [Uniform checks](uniform/checks26.txt)

**Result for independent review.** For $N=26$ fermions in an even number $d=2m\ge26$ of orbitals, give the $K$-particle reduced density matrix trace $\binom{26}{K}$. Write $K=2b+\epsilon$, $\epsilon\in\{0,1\}$. For each $0\le K\le26$, the maximum of its largest eigenvalue over unit states is

$$
 \boxed{\displaystyle \binom{13-\epsilon}{b}
 \frac{\binom{m-13+b}{b}}{\binom{m-\epsilon}{b}}.}
$$

The proof reduces to four products of odd-degree forms. In one of them the required comparison appears to refer back to the same unknown maximum. Cancelling that maximum before inserting the proposed bound resolves the issue. The same cancellation works at every split $p+(2p-1)$ with $p$ odd.

### Uniform certificates for even dimensions from 36

| Split | Orbits | Fixed | Complement | Scalar | Entries | Intervals | Points |
|:--|--:|--:|--:|--:|--:|--:|--:|
| [$19+7$](uniform/19-7.json.gz) | 491 | 79 | 123 | 34 | 1319 | 12 | 6 |
| [$9+17$](uniform/9-17.json.gz) | 325 | 49 | 163 | 31 | 1155 | 10 | 0 |
| [$11+15$](uniform/11-15.json.gz) | 611 | 75 | 113 | 37 | 1813 | 8 | 11 |
| [$13+13$](uniform/13-13.json.gz) | 883 | 89 | 130 | 43 | 2735 | 8 | 11 |

The first factor is repeated. Orbits count the independent real coordinates used by the verifier. Fixed, complement and scalar give the numbers of matrix tests of each type. Entries count upper triangles in the matrices that combine the tests. Points are single dimensions verified separately from the intervals.

This is a computer-assisted mathematical proof. The programs check integer identities and inequalities outside Lean. The accompanying proofs explain how they apply to arbitrary complex states. With the [previous results](TwentyFourParticles.md), this covers every cut through 26 particles. Independently, the [finite result](ThirtyFour.md) covers every even particle count through 34 orbitals. The general problem remains open.

## 1. The four outstanding cuts

For a unit form $\Psi$ of degree $N$ in $\mathbb C^d$, let $L_x$ denote exterior multiplication by a form $x$. In the stated normalization the quadratic form of the reduced density matrix at a unit $p$-form $x$ is $\|L_x^*\Psi\|^2$. Maximizing over $\Psi$ and $x$ gives

$$
 D(p,q;d)=\max_{\|x\|=\|y\|=1}\|x\wedge y\|^2,
 \qquad q=N-p.
$$

Here $y$ has degree $q$. This follows from equality of the operator norms of $L_x$ and its adjoint, as in [the cut argument](README.md#1-from-a-cut-to-a-wedge). Thus $D$ is symmetric in $p,q$. [Paired examples](Eighteen.md) attain the stated formula.

### From odd to even

Let $Y_K$ denote the proposed value. It is unchanged by $K\mapsto26-K$, as is seen by expanding the factorials. For $2\le K\le12$ even,

$$
 \frac{Y_K}{Y_{K-1}}=\frac{26(d-26+K)}{dK}.
$$

This is the [consecutive-cut upper bound of D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf). It suffices to prove the odd cuts up to thirteen. The empty cut gives one, the first cut gives one by exclusion, and Gallardo Loya gives the third. Use [Z. Nie, version 6.0, Sections 21 and 23](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex) for the fifth cut and for particle counts through twenty. Thus the cuts still needed are $7,9,11,13$.

For odd $p,q$ and even $d\ge p+q$ put $a=(p-1)/2$, $b=(q-1)/2$, $c=(d-p-q)/2$. The value proposed for this split is

$$
 Y(p,q;d)=\frac{(a+b)!(b+c)!(c+a)!}{a!\,b!\,c!\,(a+b+c)!}.
$$

At $p+q=26$ this equals $Y_p$. Through $d=32$ the upper bounds follow from the [earlier finite proof](ThirtyTwo.md). At $d=34$ the [companion proof](ThirtyFour.md) gives $55/4,495/26,297/13,315/13$ in order. We now treat all even $d\ge36$.

## 2. A comparison with the same maximum on both sides

Fix odd $p\le q$, let $\ell=q-p+1$, and choose unit forms $x,y$ attaining $F=D(p,q;d)$. Write $a_i$ for contraction with the $i$-th basis vector. Use the scalars

$$
 T=\sum_i\|L_{a_i x}^*y\|^2,\qquad
 V=\sum_i\|(a_i x)\wedge x\|^2,\qquad
 Z=\sum_i\|x\wedge L_{a_i x}^*y\|^2 .
$$

The basic [contraction comparisons](Spectral.md#4-three-additional-comparisons) read

$$
 FT\le D(2p-1,\ell;d)V,\qquad Z\le D(p,\ell;d)T.
 \tag{1}
$$

For the second inequality apply the wedge bound to each degree-$\ell$ contraction. For the first take $w=\star(x\wedge y)/\sqrt F$ using the conjugate Hodge star. Positivity of $F$ follows already from disjoint coordinate forms. Since $L_x^*L_x y=Fy$, the form $x\wedge w$ is $\sqrt F\,\star y$ up to sign. Thus

$$
 FT=\sum_i\|(a_i x)\wedge x\wedge w\|^2.
$$

The factors have degrees $2p-1$ and $d-p-q$. Their maximum is also $D(2p-1,\ell;d)$ by maximizing the same trilinear volume pairing with the third degree $\ell$. This proves (1).

### The split $9+17$

When $q=2p-1$, we have $\ell=p$ and $D(2p-1,\ell;d)=D(q,p;d)=F$. Therefore (1) gives $T\le V$. No upper bound on $F$ has been used. At $9+17$ the scalar constructed in [the verifier](uniform/verify.py) from the proposed values is

$$
 Y(17,9;d)V-Y(9,17;d)T=Y(9,17;d)(V-T)\ge0.
$$

The routine **Ypol** orders its two arguments, so **polyset** cancels identical polynomial factors and returns $V-T$. The comparison for $Z$ uses $9+9$, an eighteen-particle case.

For $11+15$ the two bounds in (1) use $21+5$ and $11+5$. For $13+13$ they use $25+1$ and $13+1$. All are known. For $19+7$ the verifier omits the comparisons altogether.

## 3. From a maximizing pair to positive matrices

Take one row of the certificate table and suppose $F>Y$ at the chosen dimension, where $Y=Y(p,q;d)$. With the exterior representation $\rho$ of a three-by-three matrix $M$ acting on the colour variable, take the real coefficient array of

$$
 P(M)=\langle v,\rho(M)v\rangle,\qquad v=(x,x,y)
$$

in the colour decomposition of the exterior algebra on $\mathbb C^3\otimes\mathbb C^d$. The three forms occupy distinct colours. This is [Kuprel’s construction](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md).

Tables of exponents have both margins $(p,p,q)$. Swapping either the first two rows or the first two columns changes sign because $p$ is odd. Transpose preserves the real coefficient. Remove the tables having a full contraction between $x$ and $y$. Indeed the smaller degree is odd, so multiplying twice by that form is zero. The larger form is an eigenvector with positive eigenvalue for the corresponding normal operator. It is therefore orthogonal to the image of multiplication by the smaller form. The [factorization of the contraction](Spectral.md#3-vanishing-coefficients-at-a-maximum) gives zero. At $19+7$ this uses $L_y^*x=0$.

### Three types of linear tests

1. Pair the array by the Fischer pairing with matrix coefficients in the [harmonic model](TwentyTwoParticles.md#3-harmonic-matrices-and-direct-tests). Unitary orthogonality gives positive semidefinite matrices. Congruences preserve positivity.
2. Replace one slot by its conjugate Hodge dual. The corresponding positive matrices depend on $d$. Section 4 explains the interpolation.
3. The [scalar tests](TwentyTwoParticles.md#2-the-separating-identity) use (1) when $p\le q$, the one-body inequality $T-U\ge0$ there, the stationary identities and the two-colour projection masses. Here $U$ weights the terms of $T$ by the occupation numbers of $x$ in a natural orbital basis. For $19+7$ use the [larger-factor argument](TwentyFourParticles.md#2-repeating-the-larger-factor) for the range of the spectral labels. The last scalar is a positive multiple of $F-Y$.

Thus each test $A_j(P)$ is positive semidefinite on the maximizing pair under the assumed violation. The last is strictly positive. The certificates imply a contradiction by giving positive definite weights $Q_j$ with

$$
 \sum_j\operatorname{tr}\bigl(Q_j A_j(P)\bigr)=0
$$

identically on the remaining real coordinates. A separating identity only has to exist at each integer dimension.

## 4. Dimension dependence and the finite exceptions

The algorithm is the [uniform verifier](uniform/verify.py) used for [24 particles](TwentyFourParticles.md). There are two different starting dimensions. All four conclusions begin at $36$. The reconstruction of a complemented matrix can start later, at $d_*\ge 2p+q$.

### Reconstruction

The earlier [inversion formula](TwentyTwoParticles.md#4-inverting-the-complemented-tests) reconstructs the scaled matrix from each weight with second part $s$. Its entries as linear functionals on arrays are polynomials of degree at most $s$. The [continuation lemma](TwentyFourParticles.md#3-continuing-the-positive-tests-to-smaller-dimensions) proves positivity on genuine arrays even below $d_*$. The point is that terms having a negative exponent after restoration of the complemented diagonal vanish in the Fischer calculation. The remaining terms are matrix coefficients of vectors in a full polynomial representation.

The routine **complemented** interpolates at $d_*,\ldots,d_*+s$ and checks the next value. It divides by two exact polynomial factors with a polynomial congruence in between. Both divisors have positive constant term and nonnegative coefficients in $d-d_*$. For the finitely many negative arguments in the range, the verifier checks the sign of the product directly. Slot 0 suffices except at $9+17$, which also uses slot 2.

### The compact interval

Set $t=d-36=2h$ and $\theta=B/(B+t)$. The letter $B$ is the parameter called **T** in the data. Here are the actual ranges.

| Split | $d_*$ | $B$ | Continuous range of $\theta$ | Additional even dimensions |
|:--|--:|--:|:--|:--|
| $19+7$ | 46 | 19 | $[0,5/8]$ | 36 through 46 |
| $9+17$ | 36 | 22 | $[0,1]$ | None |
| $11+15$ | 40 | 22 | $[0,1/2]$ | 36 through 56 |
| $13+13$ | 40 | 22 | $[0,1/2]$ | 36 through 56 |

For the first row $19/(19+12)<5/8$. For the last two rows $22/(22+22)=1/2$. Thus each unlisted even dimension lies in the specified interval. At each single dimension the verifier evaluates the homogeneous polynomial map exactly and checks constant weights. This avoids imposing extra conditions between neighboring integers.

## 5. Correcting the weights to an exact identity

Use the [degree normalizations and correction argument](TwentyTwoParticles.md#6-a-quantitative-certificate-on-a-compact-interval) of the 22-particle proof. In orbit coordinates let $M(\theta)$ map the upper triangles of the weights to the coefficient vector of the weighted sum, with doubled off-diagonal entries. Append a single fixed column $b$ and call the resulting matrix $G$.

### What the integer tests prove

For each split the program checks a polynomial left annihilator of $M$ pairing nontrivially with $b$ for every $t=2h$, $h\ge0$ integral. In particular $b$ is outside the image of $M$ at these dimensions. The least singular value of $G$ is bounded from below by $\gamma=2^{-L}$ on the entire interval $[0,1]$.

| Split | $L$ | Weight denominator | Gram intervals | Grid exponent |
|:--|--:|--:|--:|:--|
| $19+7$ | 18 | $2^{82}$ | 62 | 32 |
| $9+17$ | 13 | $2^{46}$ | 16 | 29 |
| $11+15$ | 15 | $2^{72}$ | 8 | 29 |
| $13+13$ | 16 | $2^{76}$ | 14 | 32 |

Each test first rounds the controls with error below $\gamma/8$ in operator norm and proves a lower bound of $9\gamma/8$ for the rounded map. At $9+17$ the Gram controls of that map are subdivided exactly. For the remaining rows the [compressed Gram calculation](uniform/Gram.md) includes an error bound for truncation at each subdivision. The Gram intervals can differ from those used for the weights.

### Why small residuals suffice

In each interval or single dimension the verifier proves a positive margin $\eta$ for the eigenvalues of all weight matrices and checks $\|M q\|_2<\gamma\eta/2$ for their stored entries $q$. This uses Bernstein controls for the positive matrices and a bound from the Chebyshev coefficients for the residual.

Solve $G\delta=-Mq$ by the minimum-norm solution. Its norm is below $\eta/2$. Its last coordinate vanishes, since the right side lies in the image of $M$ and $b$ does not. After reflecting each upper triangle, the Frobenius norm of the correction to any weight is below $\sqrt{2}\eta/2$. All corrected weights remain positive definite and their sum against the tests vanishes exactly. This contradicts $F>Y$ and proves the bound.

## 6. Reproducing both results

Start in the directory containing this note. Use Python 3.10 or newer with python-flint and NumPy. Keep assertions enabled. The largest computations can require several gigabytes of memory. Execute them one at a time.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 sector34.py --all $(ls -1 sector/*-34.json.gz | sort -V)
python3 uniform/verify.py uniform/9-17.json.gz
g++ -std=c++17 -O3 -fPIC -shared uniform/triangle.cpp -o uniform/libtri.so
python3 uniform/quick.py uniform/19-7.json.gz
python3 uniform/quick.py uniform/11-15.json.gz
python3 uniform/quick.py uniform/13-13.json.gz
~~~

The first Python command uses [the fixed-dimension verifier](sector34.py) to check all nineteen certificates in dependency order. The [finite run log](thirtyfour-checks.txt) records the individual results. This completes all cuts at 34 orbitals together with the results cited in the [companion proof](ThirtyFour.md). Only four of those nineteen cases are the outstanding cuts at 26 particles.

The other Python commands reconstruct the dimension-dependent tests, check the annihilator identities and Gram bounds, and validate the weights and residuals. Look for a separate PASS for each split as in [the uniform run log](uniform/checks26.txt).

We used little-endian Linux for the faster Gram checks. The [C++ helper](uniform/triangle.cpp) is optional. For a Python alternative run [compact.py](uniform/compact.py) on each of the three larger data files in place of the compiler and the last three commands. The subdivision trees may differ. The two implementations are described in [the audit note](uniform/Gram.md).

### Scope and credit

The proof depends on the cited mathematical results of Gallardo Loya and Nie, the colour construction of Kuprel and the earlier finite and uniform proofs in this directory. The verifier checks the algebraic certificates. The representation-theoretic reductions and analytic estimates require mathematical review. Independent checks of the cancellation and continuation arguments are welcome.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
