# Yang’s eigenvalue bound for twenty-four fermions in every even dimension

**Result for independent review.** For $24$ fermions in $d=2m\ge24$ orbitals, take the $K$-particle reduced density matrix with trace $\binom{24}K$. Write $K=2b+\epsilon$ with $\epsilon\in\{0,1\}$. The maximum of its largest eigenvalue over normalized states is

$$
\boxed{\displaystyle \binom{12-\epsilon}{b}\,
\frac{\binom{m-12+b}b}{\binom{m-\epsilon}b}.}
$$

We give a computer-assisted proof. The two main changes from the [proof for 22 particles](TwentyTwoParticles.md) are to repeat the **larger** factor in a three-colour test and to allow the interpolation dimensions to begin **above** the first dimension being certified. A continuation lemma explains why the matrices remain positive at the smaller dimensions. It also applies to other particle numbers.

| Split | Orbit variables | Fixed | Complement | Scalar | Entries | Intervals | Single dimensions |
|:--|--:|--:|--:|--:|--:|--:|--:|
| [$17+7$](uniform/17-7.json.gz) | 429 | 69 | 109 | 32 | 1147 | 10 | 6 |
| [$9+15$](uniform/9-15.json.gz) | 324 | 49 | 83 | 31 | 884 | 8 | 0 |
| [$11+13$](uniform/11-13.json.gz) | 573 | 69 | 104 | 37 | 1695 | 14 | 0 |

The table describes the uniform checks for every even $d\ge36$. Fixed, complement and scalar give the numbers of positive semidefinite tests. Entries count the stored upper triangles of the combining matrices. The first factor of each split is repeated. Three [fixed-dimension checks](sector34.py) cover $d=34$. We use [earlier proofs](ThirtyTwo.md) below 34.

This is partial progress on the [general problem](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix). The programs check integer identities and inequalities. The mathematical argument connecting these to the original question is written out here and in the linked proofs. It has yet to be formalized in Lean.

## 1. Which cuts suffice

Let $D(p,q;d)$ be the maximum of $\|x\wedge y\|^2$ over unit complex forms of degrees $p$ and $q$ in $d$ variables. The [cut argument](README.md#1-from-a-cut-to-a-wedge) identifies this with the maximum in the question at $K=p$, $N=p+q$. For odd $p,q$ write $Y(p,q;d)$ for the proposed value. With $a=(p-1)/2$, $b=(q-1)/2$, $c=(d-p-q)/2$,

$$
Y(p,q;d)=\frac{(a+b)!(b+c)!(c+a)!}{a!\,b!\,c!\,(a+b+c)!}.
$$

The [paired examples](Eighteen.md) realize the claimed values. The one-particle bound is one. The third cut and the inequality for consecutive cuts are due to [D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf). For the fifth cut and particle counts through twenty we use [Z. Nie, version 6.0, Sections 21 and 23](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex). At even $K$ up to the middle the consecutive-cut factor $24(d-24+K)/(dK)$ takes the bound at $K-1$ to the required value at $K$. The displayed formula is invariant under $K\mapsto24-K$ by factorial cancellation. Thus it suffices to prove the three outstanding odd cuts.

### The dimension 34 checks

Apply the [fixed-dimension argument](ThirtyTwo.md#what-the-identities-prove) at $d=34$. The [spectral weights](Spectral.md) and contraction tests have exactly the same meanings. First check [9+15](sector/9-15-34.json.gz) and [11+13](sector/11-13-34.json.gz), which use no comparisons. Then check [7+17](sector/7-17-34.json.gz), using $13+11$ and $7+11$ for the $V$ and $Z$ comparisons respectively. The latter is an eighteen-particle case. In this order the three sharp upper bounds are $297/13$, $693/26$ and $33/2$.

## 2. Repeating the larger factor

From now on $d\ge36$ is even. For each split take maximizing $x,y$ of degrees $p,q$ with $p+q=24$, writing $F=D(p,q;d)$ and $Y=Y(p,q;d)$. Assume $F>Y$. As in [Sections 2 and 3 of the 22-particle proof](TwentyTwoParticles.md), use the real coefficient array of the colour polynomial $P$ on $(x,x,y)$. The method originates in [Kuprel’s colour construction](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md). We use three families of tests linear in this array.

* Fixed tests pair $P$ with matrix coefficients by the Fischer pairing. Their matrices are positive semidefinite by unitary orthogonality. The verifier uses the harmonic model and specified congruences.
* Complement tests replace a single copy of $x$ by its conjugate Hodge dual. Section 3 below justifies the dimension dependence of these matrices.
* Scalar tests include the [stationary identities](Mixing.md#the-two-identities-at-a-maximum) and the two-colour projection masses applied to $h_{i,k}-Yg_{i,k}=(F-Y)g_{i,k}$. The last scalar is a positive multiple of $F-Y$.

For $17+7$ there are **no contraction comparisons**. Here are the details needed when $p>q$.

1. With $L_y$ exterior multiplication by $y$, maximality implies $L_y^*L_y x=Fx$. Since $q$ is odd, $L_y L_y=0$, whence $L_y^*x=0$ by orthogonality to the image of $L_y$. In any table for which position $02$, $12$, $20$ or $21$ is $q$, the entire $y$ slot pairs with part of a copy of $x$. Splitting that copy according to its destinations and contracting the indicated factor with $y$ gives a split of $L_y^*x$, up to a fixed sign, or its conjugate. Thus the coefficient vanishes. Together with the case $p\le q$ this explains the use of $\min(p,q)$ in **kept**.
2. In the stationary identities either factor is an eigenvector of the appropriate normal operator. No degree ordering is used. For the second colour of degree $n$ the allowed exchange orders and the two-colour spectral labels range from zero to $\min(p,n)$. The coefficient polynomial of label $j$ is
$$
(1-z)^j \sum_{s\ge0}\binom{p-j}{s}\binom{n-j}{s}z^s .
$$
It is symmetric in $p,n$. Thus the inverse coefficient matrix in **polyset** is valid in either order.

For $9+15$ and $11+13$, include the three comparisons of [Section 2](TwentyTwoParticles.md#2-the-separating-identity) of the earlier proof. For $9+15$ the comparison for $V$ uses $17+7$, just proved independently. The comparison for $Z$ uses $9+7$ at sixteen particles. For $11+13$ the corresponding prerequisites are $21+3$ and $11+3$, both third cuts. Thus every comparison uses an available upper bound.

## 3. Continuing the positive tests to smaller dimensions

Move the complemented slot to the last position, denoting the original weight by $(a,b,g)$. Fix the original margins, so the input array always has the same indices. In the applications here the degrees are a permutation of $p,p,q$. Put $d_*$ equal to the starting dimension for interpolation. It is 42 for $17+7$ and 36 for the other two splits. In particular $d_*\ge a+b+g$.

**Continuation lemma.** Take any complemented matrix from [Sections 4 and 5](TwentyTwoParticles.md#4-inverting-the-complemented-tests) of the 22-particle argument, with second and third parts $s,h$ of the highest weight. Take the polynomial of degree at most $s$ in $d$ whose values in the stable range give the scaled matrix $D_\lambda B_\lambda$. At every positive integer $d$ admitting the original three forms, evaluation of this polynomial on their colour array is positive semidefinite. The statement concerns the polynomial before any optional divisions or congruences.

### The fixed polynomial

Write $v=s-h$, $z=a+b-g$, $j=v+2h$, $u=d+z-j-s$ and $L=d-g-s$. In the stable range $d\ge d_*$, $L\ge0$. The complemented polynomial $P_c$ has margins $(a,b,d-g)$. In that range the scaled matrix has entries given by Fischer pairing $P_c$ with matrix coefficients of the dual harmonic vectors divided by $L!$, times the positive constant

$$
\frac{s-h+1}{c_0(s+1)!\,h!},
$$

where $c_0$ denotes the dimension-independent kernel normalization called $c$ in the earlier proof. This identity holds on the **whole** original transpose-symmetric slice by triangular inversion. In particular it identifies a fixed matrix of linear functionals, without imposing any assumption on how the original forms are chosen as $d$ changes.

To specify the continuation explicitly, let $I_i=(m_i-s)_+$ and $J_i=(s-m_i)_+$ for $i=0,1$, with $m_0=a$, $m_1=b$. Use $I_2=L$ and $J_2=0$ even when $L$ becomes negative. Put $k=v-J_0-J_1$. For nonnegative triples $\ell$ with $|\ell|=k$ set

$$
x=I+\ell,\qquad y=J+\ell,\qquad
c_{r,\ell}=(-1)^{\ell_2}\binom{\ell_2}{r-\ell_0}
  \prod_{i=0,1}(I_i+\rho_i)!(J_i+\rho_i)!,
\quad \rho=(r,k-r,0).
$$

The $c_{r,\ell}$ are the coefficients of the dual vectors divided by $L!$ in the divided-monomial basis, after cancellation of that last factorial. They have no dependence on $d$.

For a second triple use $x',y'$ and put $H=[y,y']_{M^\#}\det(M)^h$, in the bracket notation of the earlier proof. In the stable range the contribution for this pair of triples, before the scalar factors and the two $c$ coefficients, is

$$
\sum_J H_J\sum_A (P_c)_A\prod_{i,l=0}^2
       (A_{il})_{\underline{J_{il}}}.
\tag{1}
$$

Here $J$ in the sum denotes an exponent table of $H$, and a falling factorial of order zero is one. Indeed the remaining factor in the matrix coefficient is $[x,x']_M$. The margins force its exponents to be $A-J$, so Fischer pairing contributes exactly $A!/(A-J)!$ for $A\ge J$, and zero otherwise.

### Restoring the last diagonal

On the slice $M_{22}=1$ apply the [Hodge substitution](README.md#3-complementing-one-slot) to an arbitrary original array. Restore margins $(a,b,d-g)$ by multiplying each monomial by the required power of $M_{22}$. This gives a formal Laurent polynomial. The exponent $A_{22}$ is affine in $d$ with slope one and all other exponents and coefficients are independent of $d$. Since $J_{22}\le s$, (1) is a polynomial of degree at most $s$. This proves that (1) represents the interpolated functional at the smaller dimensions too. Negative exponents in the formal calculation are allowed here, with falling factorials evaluated as polynomials.

Now specialize at the desired dimension to a genuine array. The Hodge identity holds on the slice in that dimension. The genuine complemented colour polynomial is an ordinary polynomial with the prescribed margins. Restoring the diagonal from the slice is unique even among Laurent polynomials with possible negative powers only of that entry. Hence all negative powers cancel. Formula (1) at this dimension is a sum over ordinary nonnegative tables.

### Vectors after continuation

If $x_2=L+\ell_2<0$, the degree of row 2 in every monomial of $H$ is $s-\ell_2>d-g$. No exponent table $A$ of the genuine $P_c$ can dominate such a monomial. Term (1) vanishes because at least one falling factorial vanishes. The identical argument on columns applies to $x'_2<0$.

Consequently (1) is exactly the Fischer pairing obtained by **omitting** from each dual sum the triples with $L+\ell_2<0$. If $u<0$ no triples survive and the matrix is zero. Otherwise the surviving vectors are

$$
 w_r=\sum_{\ell:\,L+\ell_2\ge0} c_{r,\ell}
 \frac{X^x Y^y}{x!\,y!},\qquad
 |x|=u,\quad |y|=v .
$$

They lie in the full polynomial representation
$\mathrm{Sym}^u\otimes\mathrm{Sym}^v(\mathrm{cofactor})\otimes\det^h$,
with the first symmetric power on the standard space. They need not be harmonic.

For completeness, Fischer pairing against the matrix coefficients of **any** such vectors gives a positive semidefinite matrix. Test a real linear combination of the vectors against itself. Both its coefficient and $P_c$ come from positive sums of diagonal matrix coefficients, taking real parts if necessary. Decompose the two unitary representations into irreducibles with invariant inner products. Inequivalent coefficient spaces are orthogonal. Within one irreducible the pairing of two diagonal coefficients is a positive constant times the squared modulus of the inner product of the two vectors after identifying the copies. This is the Fischer orthogonality calculation of [Section 3](TwentyTwoParticles.md#3-harmonic-matrices-and-direct-tests). Summing gives a nonnegative value. This proves the lemma.

**Example.** In the $17+7$ calculation take $(a,b,g)=(17,7,17)$ and $(s,h)=(20,0)$. At $d=36$ one has $u=3$, $v=20$, $k=4$ and $L=-1$. Of the fifteen triples of sum four, precisely the five with $\ell_2=0$ are omitted. The ten remaining terms use only nonnegative exponents.

## 4. From tests to an exact identity

Here are the remaining verification details. All notation in this section refers to the [uniform verifier](uniform/verify.py). It uses the earlier [table routines](rays/raybase.py), [harmonic kernels](rays/rayharm.py), [residual tests](rays/raynull.py) and [Gram calculation](rays/raygram.py).

**Building the matrices.** For each selected complemented shape, **complemented** builds the degree-$s$ polynomial at $d_*,\ldots,d_*+s$ and checks the next value. In $z=d-d_*$ it divides out a polynomial, applies a polynomial congruence and divides out a second polynomial as in the [previous calculation](TwentyTwoParticles.md#5-why-the-dimension-interpolation-is-exact). The divisions are exact and the divisors have nonnegative coefficients and positive constant terms. For negative $z$, the verifier checks that the product of the two divisors is positive at each relevant even integer. The lemma gives positivity of the starting matrix. Congruence and positive overall rescaling preserve it. The verifier then translates the polynomials to the variable $t=d-36$.

**The rank check.** Apply the diagonal degree normalizations of [Section 6](TwentyTwoParticles.md#6-a-quantitative-certificate-on-a-compact-interval) of the earlier proof. Write $\theta=T/(t+T)$. The map $M(\theta)$ returns the coefficients in orbit coordinates of the weighted sum of the tests, with off-diagonal weights counted twice. The verifier proves a polynomial left annihilator that never vanishes at $t=2h$, $h$ a nonnegative integer. With a single constant column appended, the new map has least singular value at least $\gamma=2^{-L}$ on $[0,1]$. This uses the same checked Bernstein controls and strict diagonal dominance argument.

| Split | $T$ | $L$ | Weight denominator | Interval coverage |
|:--|--:|--:|--:|:--|
| $17+7$ | 19 | 14 | $2^{68}$ | $[0,5/8]$ and six points |
| $9+15$ | 22 | 13 | $2^{46}$ | $[0,1]$ |
| $11+13$ | 22 | 14 | $2^{50}$ | $[0,1]$ |

**An interval and a finite set.** For $17+7$, $\theta=19/(19+2h)$. The interval $[0,5/8]$ contains every such value for $h\ge6$ because $19/31<5/8$. For $h=0,\ldots,5$ the program evaluates the homogeneous coefficient map exactly and checks a constant weight vector separately. These are dimensions 36 through 46 in steps of two. This step avoids requiring a continuous witness in the gaps between the largest values of $\theta$.

**Exact witnesses.** For each interval or point, positivity of the weight matrices above a specified dyadic margin $\eta$ and the bound $\|M q\|_2<\gamma\eta/2$ are checked in integers. Here $q$ denotes the vector of weights. On intervals the verifier uses the Bernstein controls for positivity and bounds the Chebyshev coefficients for the residual. At points it uses the degree-zero case. The minimum-norm correction has Euclidean norm below $\eta/2$. Its extra coordinate is zero since the appended column is outside the original image. Copying off-diagonal entries twice changes the Frobenius bound by at most $\sqrt{2}$. Thus each corrected matrix is positive definite. The result is an exact identity with a positive weight on the strictly positive last scalar and all other contributions nonnegative, contradicting $F>Y$.

## Reproduction

From this directory use Python 3.10 or newer with python-flint and NumPy, keeping assertions enabled. Allow several GB of memory and run one split at a time. For the largest matrix we used a [lower-memory implementation](uniform/Gram.md) of the final Gram check on little-endian Linux. The other steps are identical. The C++ helper bounds the error when subdividing coefficients with 80 fractional bits. To avoid a C++ build, use `python3 uniform/compact.py uniform/11-13.json.gz` instead of the last two commands.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 sector34.py sector/9-15-34.json.gz sector/11-13-34.json.gz sector/7-17-34.json.gz
python3 uniform/verify.py uniform/17-7.json.gz
python3 uniform/verify.py uniform/9-15.json.gz
g++ -std=c++17 -O3 -fPIC -shared uniform/triangle.cpp -o uniform/libtri.so
python3 uniform/quick.py uniform/11-13.json.gz
~~~

See the [replay log](uniform/checks.txt). The [22-particle note](TwentyTwoParticles.md) gives the general inversion and interval arguments, and [the earlier finite proof](ThirtyTwo.md) lists the dependencies for smaller dimensions. Independent checks of the continuation lemma and certificate data are particularly welcome.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
