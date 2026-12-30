# Yang’s eigenvalue bound for twenty-eight fermions

[Statement](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) · [PDF](Yang28.pdf) · [Through 34 orbitals](ThirtyFour.md) · [Checks](uniform/checks28.txt)

**Result for independent review.** For $N=28$ fermions in an even number $d=2m\ge28$ of orbitals, give the $K$-particle reduced density matrix trace $\binom{28}{K}$. Write $K=2b+\epsilon$, $\epsilon\in\{0,1\}$. For each $0\le K\le28$, the maximum of its largest eigenvalue over unit states is

$$
 \boxed{\displaystyle \binom{14-\epsilon}{b}
 \frac{\binom{m-14+b}{b}}{\binom{m-\epsilon}{b}}.}
$$

The proof reduces to four products of odd-degree forms. At two small dimensions the separating identities need a different choice of repeated factor. The resulting comparisons are acyclic when the cuts are proved in order $13,7,11,9$.

### The four uniform certificates

| Split | Orbits | Fixed | Complement | Scalar | Entries | Intervals | Points |
|:--|--:|--:|--:|--:|--:|--:|--:|
| [$13+15$](uniform/13-15.json.gz) | 995 | 101 | 143 | 43 | 3131 | 8 | 11 |
| [$21+7$](uniform/21-7.json.gz) | 553 | 89 | 137 | 36 | 1491 | 15 | 8 |
| [$11+17$](uniform/11-17.json.gz) | 629 | 79 | 119 | 37 | 1862 | 10 | 11 |
| [$19+9$](uniform/19-9.json.gz.1) | 837 | 107 | 153 | 38 | 2470 | 15 | 8 |

The first factor is repeated. Orbits count real coordinates of the coefficient array. The next three columns count matrix tests by type. Entries count upper triangles of the weights. Points are dimensions checked separately from intervals. The last file has [two parts](uniform/19-9.json.gz.2).

The first and third rows apply from $d=36$. The other two apply from $d=40$. Four finite certificates cover the missing dimensions. These are exact integer checks outside Lean. With [the previous results](TwentySixParticles.md), this covers all cuts through 28 particles in every even dimension. The arbitrary particle count remains open.

## 1. The four outstanding cuts

For a unit form $\Psi$ of degree $N$ in $\mathbb C^d$, let $L_x$ denote exterior multiplication by a form $x$. In the stated normalization the quadratic form of the reduced density matrix at a unit $p$-form $x$ is $\|L_x^*\Psi\|^2$. Maximizing over $\Psi$ and $x$ gives

$$
 D(p,q;d)=\max_{\|x\|=\|y\|=1}\|x\wedge y\|^2,
 \qquad q=N-p.
$$

Here $y$ has degree $q$. This follows from equality of the operator norms of $L_x$ and its adjoint, as in [the cut argument](README.md#1-from-a-cut-to-a-wedge). Thus $D$ is symmetric in $p,q$. [Paired examples](Eighteen.md) attain the stated formula.

### From odd to even

Let $Y_K$ denote the proposed value. It is unchanged by $K\mapsto28-K$, as is seen by expanding the factorials. For $2\le K\le14$ even,

$$
 \frac{Y_K}{Y_{K-1}}=\frac{28(d-28+K)}{dK}.
$$

This is the [consecutive-cut upper bound of D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf). It suffices to prove the odd cuts up to thirteen. The empty cut gives one, the first cut gives one by exclusion, and Gallardo Loya gives the third. Use [Z. Nie, version 6.0, Sections 21 and 23](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex) for the fifth cut and for particle counts through twenty. Thus the cuts still needed are $7,9,11,13$.

For odd $p,q$ and even $d\ge p+q$ put $a=(p-1)/2$, $b=(q-1)/2$, $c=(d-p-q)/2$. The value proposed for this split is

$$
 Y(p,q;d)=\frac{(a+b)!(b+c)!(c+a)!}{a!\,b!\,c!\,(a+b+c)!}.
$$

At $p+q=28$ this equals $Y_p$. Through $d=32$ the upper bounds follow from the [earlier finite proof](ThirtyTwo.md). At $d=34$ the [companion proof](ThirtyFour.md) gives $55/4,495/28,297/13,315/13$ in order. We now treat all even $d\ge36$.

## 2. Why the comparisons have no cycle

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

### Using the right factor at each dimension

For $13+15$ the first bound uses $25+3$ and the second uses $13+3$. Both are known. Thus $(1)$ is available for this split. Now use the following order.

| Split | $\ell$ | First bound | Second bound | Dimensions |
|:--|--:|--:|--:|:--|
| $13+15$ | $3$ | $25+3$ | $13+3$ | $d\ge36$ |
| $7+21$ | $15$ | $13+15$ | $7+15$ | $36,38$ |
| $11+17$ | $7$ | $21+7$ | $11+7$ | $d\ge36$ |
| $9+19$ | $11$ | $17+11$ | $9+11$ | $36,38$ |

At every $d\ge40$ the certificates for $21+7$ and $19+9$ repeat the larger factor and omit both bounds. At $36,38$ they repeat the smaller factor and use the table. The $7+15$ input is the [22-particle result](TwentyTwoParticles.md). The other second bounds need at most 20 particles. This explains the order and completes the dependency check.

## 3. From a maximizing pair to positive matrices

Take one row of the certificate table and suppose $F>Y$ at the chosen dimension, where $Y=Y(p,q;d)$. With the exterior representation $\rho$ of a three-by-three matrix $M$ acting on the colour variable, take the real coefficient array of

$$
 P(M)=\langle v,\rho(M)v\rangle,\qquad v=(x,x,y)
$$

in the colour decomposition of the exterior algebra on $\mathbb C^3\otimes\mathbb C^d$. The three forms occupy distinct colours. This is [Kuprel’s construction](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md).

Tables of exponents have both margins $(p,p,q)$. Swapping either the first two rows or the first two columns changes sign because $p$ is odd. Transpose preserves the real coefficient. Remove the tables having a full contraction between $x$ and $y$. Indeed the smaller degree is odd, so multiplying twice by that form is zero. The larger form is an eigenvector with positive eigenvalue for the corresponding normal operator. It is therefore orthogonal to the image of multiplication by the smaller form. The [factorization of the contraction](Spectral.md#3-vanishing-coefficients-at-a-maximum) gives zero. At $21+7$ and $19+9$ this uses $L_y^*x=0$.

### Three types of linear tests

1. Pair the array by the Fischer pairing with matrix coefficients in the [harmonic model](TwentyTwoParticles.md#3-harmonic-matrices-and-direct-tests). Unitary orthogonality gives positive semidefinite matrices. Congruences preserve positivity.
2. Replace one slot by its conjugate Hodge dual. The corresponding positive matrices depend on $d$. Section 4 explains the interpolation.
3. The [scalar tests](TwentyTwoParticles.md#2-the-separating-identity) use (1) when $p\le q$, the one-body inequality $T-U\ge0$ there, the stationary identities and the two-colour projection masses. Here $U$ weights the terms of $T$ by the occupation numbers of $x$ in a natural orbital basis. For $21+7$ and $19+9$ use the [larger-factor argument](TwentyFourParticles.md#2-repeating-the-larger-factor) for the range of the spectral labels. The last scalar is a positive multiple of $F-Y$.

Thus each test $A_j(P)$ is positive semidefinite on the maximizing pair under the assumed violation. The last is strictly positive. The certificates imply a contradiction by giving positive definite weights $Q_j$ with

$$
 \sum_j\operatorname{tr}\bigl(Q_j A_j(P)\bigr)=0
$$

identically on the remaining real coordinates. The [finite tests](sector28.py) at the two exceptional dimensions instead use the spectral expansion and comparison rows in [the finite proof](Spectral.md). Both use only V and Z. The V row there represents $Y(2p-1,\ell;d)V-FT$, while the uniform V row uses the weaker $Y(2p-1,\ell;d)V-YT$. Both are nonnegative by (1).

## 4. Dimension dependence and finite exceptions

The [uniform checks](uniform/twentyeight.py) use the same matrix reconstruction as the [24-particle proof](TwentyFourParticles.md). Write $d_*$ for the starting dimension of interpolation, with $d_*\ge2p+q$. We evaluate the resulting matrices down to the smallest dimension needed in each row.

### Reconstruction

The earlier [inversion formula](TwentyTwoParticles.md#4-inverting-the-complemented-tests) reconstructs the scaled matrix from each weight with second part $s$. Its entries as linear functionals on arrays are polynomials of degree at most $s$. The [continuation lemma](TwentyFourParticles.md#3-continuing-the-positive-tests-to-smaller-dimensions) proves positivity on genuine arrays even below $d_*$. The point is that terms having a negative exponent after restoration of the complemented diagonal vanish in the Fischer calculation. The remaining terms are matrix coefficients of vectors in a full polynomial representation.

The routine **complemented** interpolates at $d_*,\ldots,d_*+s$ and checks the next value. It divides by two exact polynomial factors with a polynomial congruence in between. Both divisors have positive constant term and nonnegative coefficients in $d-d_*$. For the finitely many negative arguments in the range, the verifier checks the sign of the product directly. Only slot 0 is complemented here.

### The compact interval

Write $t=d-36=2h$ and $\theta=B/(B+t)$. The four sets of positive weight certificates use the following ranges. The letter $B$ denotes the parameter called **T** in the data.

| Split | $d_*$ | $B$ | Interval | Additional even dimensions |
|:--|--:|--:|:--|:--|
| $13+15$ | 42 | 22 | $[0,1/2]$ | 36 through 56 |
| $21+7$ | 50 | 19 | $[0,1/2]$ | 40 through 54 |
| $11+17$ | 40 | 22 | $[0,1/2]$ | 36 through 56 |
| $19+9$ | 48 | 19 | $[0,1/2]$ | 40 through 54 |

For $B=22$ the first dimension in the interval is 58, with $\theta=1/2$. For $B=19$ it is 56, with $\theta=19/39$. At each listed point the verifier evaluates the homogeneous polynomial map exactly. The two files starting at 40 record the number of skipped even dimensions as **skip**. All polynomial coordinates still start at 36.

## 5. Correcting the weights to an exact identity

Use the [degree normalizations and correction argument](TwentyTwoParticles.md#6-a-quantitative-certificate-on-a-compact-interval) of the 22-particle proof. In orbit coordinates let $M(\theta)$ map the upper triangles of the weights to the coefficient vector of the weighted sum, with doubled off-diagonal entries. Append a single fixed column $b$ and call the resulting matrix $G$.

### What the integer tests prove

For each split the program checks a polynomial left annihilator of $M$ pairing nontrivially with $b$ for every $t=2h$, $h\ge0$ integral. In particular $b$ is outside the image of $M$ at these dimensions. The least singular value of $G$ is bounded from below by $\gamma=2^{-L}$ on the entire interval $[0,1]$.

| Split | $L$ | Weight denominator | Gram intervals | Grid exponent |
|:--|--:|--:|--:|:--|
| $13+15$ | 17 | $2^{84}$ | 14 | 32 |
| $21+7$ | 21 | $2^{80}$ | 403 | 34 |
| $11+17$ | 19 | $2^{82}$ | 17 | 33 |
| $19+9$ | 22 | $2^{84}$ | 70 | 36 |

Each test rounds the controls to a grid of spacing $2^{-e}$ with $e$ from the last column. If $G$ is $n\times r$, the verifier chooses $nr(8\cdot2^L)^2<2^{2e}$, so the Frobenius error is below $\gamma/8$. It proves a lower bound of $9\gamma/8$ for the rounded map by the [compressed Gram calculation](uniform/Gram.md), including the truncation errors at each subdivision. The Gram intervals can differ from those used for the weights.

### Why small residuals suffice

In each interval or single dimension the verifier proves a positive margin $\eta$ for the eigenvalues of all weight matrices and checks $\|M q\|_2<\gamma\eta/2$ for their stored entries $q$. This uses Bernstein controls for the positive matrices and a bound from the Chebyshev coefficients for the residual.

Solve $G\delta=-Mq$ by the minimum-norm solution. Its norm is below $\eta/2$. Its last coordinate vanishes, since the right side lies in the image of $M$ and $b$ does not. After reflecting each upper triangle, the Frobenius norm of the correction to any weight is below $\sqrt{2}\eta/2$. All corrected weights remain positive definite and their sum against the tests vanishes exactly. This contradicts $F>Y$ and proves the bound.

## 6. Reproducing the checks

Start in the directory containing this note. Use Python 3.10 or newer with python-flint, NumPy and SciPy on little-endian Linux. Keep assertions enabled. Allow several gigabytes of memory and run one uniform test at a time.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 join28.py
python3 coverage28.py
cd uniform
g++ -std=c++17 -O3 -fPIC -shared triangle.cpp -o libtri.so
g++ -std=c++17 -O3 -fPIC -shared lower.cpp -o liblower.so
python3 twentyeight.py --fast 13-15.json.gz
python3 twentyeight.py 21-7.json.gz
python3 twentyeight.py --fast 11-17.json.gz
python3 twentyeight.py 19-9.json.gz
~~~

The [join script](join28.py) checks the two halves of the largest file against the original SHA-256. The [coverage check](coverage28.py) verifies the dependency order and calls [the finite checker](sector28.py) four times. The two checks at 36 give $1001/68$ and $715/34$ at cuts 7 and 9. Those at 38 give $1001/51$ and $1001/34$. The [recorded checks](uniform/checks28.txt) include the finite tests and all four uniform runs.

### Checking the faster implementation

The default driver uses [the original integer test](uniform/triangle.cpp). The faster version uses [a batched dot product](uniform/lower.cpp). To use the AVX-512 IFMA path on a supporting CPU, add **-mavx512ifma** when compiling the second library. The command above uses its scalar path. Either version uses floating-point calculations only to propose factors.

Low limbs lie in $[0,2^{52})$ and high limbs have absolute value below $2^{30}$. Add $2^{30}$ to each high limb, multiply as unsigned values, then undo the shift by subtracting the linear and constant terms. A sum of at most $2\cdot2048$ low or high product limbs is strictly below $2^{64}$. Recombination fits signed 128-bit arithmetic by the bounds in the source. The [cross-check](uniform/compare28.cpp) compares this result with the scalar calculation.

### Scope and credit

The verifier proves the algebraic certificates. The analytical argument depends on the cited results of Gallardo Loya, Nie and Kuprel and the earlier proofs in this directory. Independent review of the reduction and verifier is welcome.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
