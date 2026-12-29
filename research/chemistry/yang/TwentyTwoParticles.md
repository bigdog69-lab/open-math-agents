# Yang’s density-matrix bound for twenty-two fermions in every even dimension

**Result for independent review.** Take $22$ fermions in $d=2m\ge22$ orbitals. Normalize the $K$-particle reduced density matrix to trace $\binom{22}K$. Write $\min(K,22-K)=2b+\epsilon$, $\epsilon\in\{0,1\}$. Its largest eigenvalue, maximized over normalized states, is

$$
\boxed{\displaystyle \binom{11-\epsilon}{b}\frac{\binom{m-11+b}b}{\binom{m-\epsilon}b}.}
$$

The three certificates here prove the remaining odd cuts for every even $d\ge34$. The case $d\le32$ uses [earlier finite certificates and references](ThirtyTwo.md). The [general question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) asks for unrestricted even particle counts. This result is a computer-assisted proof for one particle count, with an exact verifier in Python. The reasoning has not been formalized in Lean.

We convert a family of positive matrix tests into **polynomials of bounded degree** in the dimension. An interval argument then proves that an exactly feasible combination exists at each dimension. It uses explicit bounds on the correction to approximate coefficients. The conclusion then holds for all even dimensions, including those outside the interpolation range.

| Split | Certificate | Orbit variables | Fixed tests | Complement tests | Scalar tests | Entries of the combining matrices | Intervals |
|:--|:--|--:|--:|--:|--:|--:|--:|
| $9+13$ | [integers](rays/9-13.json.gz) | 318 | 47 | 78 | 31 | 870 | 8 |
| $11+11$ | [integers](rays/11-11.json.gz) | 504 | 61 | 94 | 37 | 1466 | 12 |
| $7+15$ | [integers](rays/7-15.json.gz) | 144 | 25 | 98 | 25 | 468 | 8 |

Entries count the upper triangles including the scalars. The last split uses the first. Each interval is in a compactified dimension variable, with intervals meeting at endpoints.

## Reproduction

From the directory of this note, run the following with Python 3.10 or newer, python-flint and NumPy. Keep assertions enabled and allow several GB of RAM. Processing one file at a time limits peak memory.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 rays/verify.py rays/9-13.json.gz
python3 rays/verify.py rays/11-11.json.gz
python3 rays/verify.py rays/7-15.json.gz
~~~

The [driver](rays/verify.py) reconstructs the linear maps from the split and integer changes of basis. It verifies identities, positive pivots and norm bounds with integers. NumPy proposes Cholesky factors. An inaccurate proposal can cause a check to fail and cannot certify a false inequality. The [recorded output](rays/checks.txt) includes both the interval checks and the rank checks. No optimization software or private cache is needed.

## 1. Reducing the question to three products

Let $D(p,q;d)$ denote the maximum of $\|x\wedge y\|^2$ on unit complex exterior forms of degrees $p,q$ in dimension $d$. This is exactly the maximum eigenvalue at the cut by the [cut matrix argument](README.md#1-from-a-cut-to-a-wedge). If both degrees are odd and $p=2a+1,\ q=2b+1,\ c=(d-p-q)/2$, put

$$
Y(p,q;d)=\frac{(a+b)!(b+c)!(c+a)!}{a!\,b!\,c!\,(a+b+c)!}.
$$

The [paired states](Eighteen.md) attain this value. For even cuts the construction uses the sum of all monomials on the indicated number of orbital pairs, with equal coefficients. For odd cuts reserve two distinct orbitals and put one in each factor before applying that construction on the other orbitals.

Use the following results with the same $d$ on both sides of each comparison.

* [D. Gallardo Loya](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf) proves the small cuts and the consecutive-cut estimate. For even $K$ up to the middle, multiplying the upper bound at $K-1$ by $N(d-N+K)/(dK)$ gives an upper bound at $K$. Substitution gives exactly the proposed value. Exchange of the factors covers the remaining cuts.
* [Z. Nie, version 6.0](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex) gives the fifth cut and all cases through twenty particles. We use in particular the harmonic lemma, occupation estimate, two-colour spectrum and contraction comparisons in that work.
* For $N=22$ this leaves $p=7,9,11$, where $q=22-p$. Below we show $D\le Y$ for these three splits. Our starting method is the colour polynomial of [Kuprel](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md).

## 2. The separating identity

Fix the split and dimension. Use a maximizing pair $x,y$ and write $F=D(p,q;d)$ and $Y=Y(p,q;d)$. For the moment assume $F>Y$. We produce an impossible identity

$$
\sum_\alpha \operatorname{tr}\bigl(Q_\alpha A_\alpha(P)\bigr)=0,
\qquad Q_\alpha\succ0,\qquad A_\alpha(P)\succeq0,
$$

in which one scalar $A_\alpha(P)$ is a positive multiple of $F-Y$. The matrices $Q_\alpha$ may depend on $d$. The equality is linear in $P$ and holds for all arrays with the symmetries and forced zeroes described below. The nonnegativity is only needed on the maximizing pair.

Use the exterior representation of a three by three matrix $M$ acting on the colour coordinate of $\mathbb C^3\otimes\mathbb C^d$. Put $P(M)=\langle v,\rho(M)v\rangle$ with $v$ given by $x,x,y$ in colour order. Take real parts of its **coefficients** throughout. A table $L$ of exponents has row and column sums $(p,p,q)$. Interchanging the first two rows or the first two columns changes the sign. Transpose preserves the coefficient. The full-slot cases $L_{02}, L_{12}, L_{20}$ or $L_{21}$ equal to $p$ vanish because $L_x^*y=0$ at a maximum, where $L_f$ denotes exterior multiplication by $f$. Indeed $x\wedge x=0$ and $y$ is an eigenvector for a positive eigenvalue of $L_x^*L_x$. See [the factorization](Spectral.md#3-vanishing-coefficients-at-a-maximum).

The routine **Moment** in [raybase.py](rays/raybase.py) enumerates these tables, omitting inconsistent sign orbits. The routine **kept** removes the full-slot zeroes. The resulting array of real numbers is our free coordinate vector. All subsequent tests are linear in this array.

### Scalar tests

For $i=1,2$ put $j=3-i$. Write $g_{i,k}$ for the signed sum $(-1)^k\sum_LP_L$ over $L_{i0}=k$ with spectator unchanged, $L_{jj}=\mu_j$ where $\mu=(p,p,q)$. Write $h_{i,k}$ for the same sum with the spectator condition replaced by $L_{j0}=0$. The [stationary identities](Mixing.md#the-two-identities-at-a-maximum) give $h_{i,k}=F g_{i,k}$, $g_{i,k}\ge0$ and $g_{i,0}=1$. Thus the scalar tests $h-Yg$ are nonnegative. We include the strictly positive goal $F-Y$.

We also take each selected row of $C^{-1}$ applied to $h-Yg$ with $n=\mu_i$, where

$$
C_{kj}=\sum_{s=0}^k(-1)^s\binom{p-j}s\binom{n-j}s\binom j{k-s},
\qquad 0\le k,j\le p .
$$

As in Nie’s two-colour argument, $C^{-1}g$ consists of nonnegative projection masses. In fact inserting a matrix with rows $(1,1),(z,1)$ gives $\sum_k(-1)^kg_k z^k$. The normalized coefficient of weight $(p,n)$ in $\det^j\otimes{\rm Sym}^{p+n-2j}$ is $(1-z)^j\sum_s\binom{p-j}s\binom{n-j}s z^s$. These have distinct orders at $1$, and comparison of coefficients gives the claim.

The final ingredients are three comparisons. Set $l=q-p+1$ and write $a_i$ for annihilation in orbital $i$. Define

$$
\begin{aligned}
T&=g_{2,p-1}=\sum_i\|L_{a_i x}^*y\|^2,\\
V&=\sum_k(-1)^k(p-k)g_{1,k}=\sum_i\|(a_i x)\wedge x\|^2,\\
Z&=\sum_{L_{00}=1,\ L_{01}=L_{10}=0} P_L
=\sum_i\|x\wedge L_{a_i x}^*y\|^2 .
\end{aligned}
$$

Further, $U=-P_{L_*}$ where the rows of $L_*$ are $(0,1,p-1),(1,p-1,0),(p-1,0,q-p+1)$. In a natural orbital basis of $x$ the middle slot contracts to its one-particle density. The exchange has odd shuffle parity since $p-1$ is even. Thus $U=\sum_i\mu_i^x\|L_{a_i x}^*y\|^2$ with occupations $0\le\mu_i^x\le1$, and $T-U\ge0$.

The [comparison argument](Spectral.md#4-three-additional-comparisons) gives $FT\le D(2p-1,l;d)V$ and $Z\le D(p,l;d)T$. Consequently our other two tests are

$$
Y(2p-1,l;d)V-YT\ge0,\qquad Y(p,l;d)T-Z\ge0 .
$$

The prerequisite bounds are as follows, all at the same $d$. The first two rows use only cases through twenty particles, cuts at most five or the one-particle bound. In the third row $13+9$ follows from the first.

| Split | Needed for $V$ | Needed for $Z$ |
|:--|:--|:--|
| $9+13$ | $17+5$ | $9+5$ |
| $11+11$ | $21+1$ | $11+1$ |
| $7+15$ | $13+9$ | $7+9$ |

All denominators are cleared by positive factors. The function **polyset** takes these comparisons, the mixing and spectral tests and the goal in that order. Duplicates and zero rows are omitted. Each scalar counts as a one by one matrix.

## 3. Harmonic matrices and direct tests

For two vectors of counts use
$$
 [r,t]_M=\sum_{\operatorname{row}(L)=r,\ \operatorname{col}(L)=t} M^L/L!,
$$
with products of factorials for vector and matrix arguments. For the Fischer pairing of polynomials use $\langle f,g\rangle_{\rm F}=\sum_L L!\overline{f_L}g_L$.

Here are details of the three-colour representation conventions. Use the irreducible of highest weight $\lambda=(u+v+h,v+h,h)$ in

$$
 {\rm Sym}^u(X)\otimes {\rm Sym}^v(Y)\otimes\det^h,\qquad
 \Delta=\sum_{i=0}^2\partial_{X_i}\partial_{Y_i},\qquad
 R=\sum_{i=0}^2 X_iY_i.
$$

The two symmetric powers carry $M$ and its cofactor matrix $M^\#$, respectively. Use the kernel of $\Delta$ with Fischer inner product in $X,Y$. The orthogonal projection to this kernel is denoted by $\Pi$. We use the harmonic lemma in [Nie’s paper](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex), including the divided-monomial formula. For clarity, the representation facts behind this step are the following.

1. Restricting to the unitary group gives an orthogonal splitting into irreducibles. Polynomial continuation extends the splitting to all matrices. In the colour exterior representation $\lambda_1\le d$ since no colour can occupy more than $d$ orbitals. The harmonic kernel above realizes the irreducible of highest weight $\lambda$. Indeed its only highest line is generated by $X_0^uY_2^v$. Before restriction to the kernel, the upper unitriangular invariants are spanned by $X_0^{u-i}Y_2^{v-i}R^i$. This follows by reducing to $X_1=X_2=Y_1=0$ on the open set $X_0Y_2\ne0$. The identity $[\Delta,R]=3+E_X+E_Y$ for the Euler operators leaves only $i=0$ in the kernel.
2. At weight $m=(m_0,m_1,m_2)$ let $s=h+v$, $I=(m-s)_+$ and $J=(s-m)_+$ coordinatewise. For $k=u-|I|=v-|J|\ge0$ the divided monomials are
$$
 e_\ell=\frac{X^{I+\ell}Y^{J+\ell}}{(I+\ell)!(J+\ell)!},\qquad |\ell|=k.
$$
The $k+1$ vectors $b_r=\Pi e_{(r,k-r,0)}$ form a basis of the harmonic weight space. Indeed $\Delta^*=R$ and reduction modulo multiples of $R$ eliminates the last pair $X_2Y_2$. A dual basis is
$$
 b_r^\vee=w_r\sum_{|\ell|=k}(-1)^{\ell_2}\binom{\ell_2}{r-\ell_0}e_\ell,
 \qquad
 w_r=(I+(r,k-r,0))!(J+(r,k-r,0))!.
$$
Out-of-range binomials vanish. Pascal’s identity gives harmonicity and testing against the $k+1$ unprojected monomials gives duality.
3. In such a basis each colour polynomial on a vector of weight $m$ is a sum of matrix coefficients $\langle b_r,\rho_\lambda(M)b_t\rangle$ with a positive semidefinite matrix $G_\lambda$ of coefficients. This follows by resolving the vector into its irreducible components and summing outer products. Taking real parts gives real symmetric positive semidefinite matrices.

### Fischer normalization

For matrix coefficients in an irreducible, Fischer inner product agrees with the two vector inner products (conjugating the first factor in the natural convention) times the scalar

$$
 c_\lambda=\frac{(\lambda_1+2)!(s+1)!\,h!}
 {(\lambda_1-s+1)(\lambda_1-h+2)(s-h+1)} .
$$

Here $\lambda_1=u+s$ is the first and largest part. Distinct irreducibles give orthogonal coefficient spaces. Indeed the Fischer inner product is invariant under both left and right unitary multiplication, so Schur orthogonality gives these assertions up to the scalar. To evaluate it take the highest unit coefficient

$$
 M_{00}^u\det(M_{\{0,1\},\{0,1\}})^v\det(M)^h .
$$

Its squared norm equals the expectation of its absolute square at a matrix of independent standard complex Gaussian entries, since the monomial norms are the same. In QR decomposition the unitary factor is Haar and independent of the upper triangular factor. The squared positive diagonal entries in the latter are independent gamma variables with shapes $3,2,1$ and unit scale, by orthogonalizing successive independent Gaussian columns. The upper triangular factor acts on the highest line by the diagonal character. The expectation from that character is $(\lambda_1+2)!(s+1)!h!/2$. The unitary contribution is the reciprocal dimension $2/[(u+1)(v+1)(u+v+2)]$. This dimension follows also by subtracting the dimension of the multiples of $R$ in the two symmetric powers.

It follows that pairing the colour polynomial with matrix coefficients of the **dual** vectors $b_r^\vee,b_t^\vee$ recovers $c_\lambda G_{\lambda,rt}$. These matrices are positive semidefinite. In the uncomplemented weight the verifier uses just these tests, allowing positive scalar changes and congruences. To see the direct implementation, a coefficient between divided powers is
$$
 [x,x']_M[y,y']_{M^\#}\det(M)^h.
$$
The routine **sym** computes a symmetric-power coefficient, giving the bracket times the factorial of its second count vector. **test_polys** divides out that factorial, clearing denominators by a common positive factor. The factors $w_r$ may be omitted by diagonal congruence. Setting the five entries outside the leading two by two block to one preserves the table indices because the margins recover the other five exponents. **fixed** applies the Fischer factorials, the signed orbit map and the specified integer congruence.

## 4. Inverting the complemented tests

Here is how the verifier obtains tests whose sizes and polynomial degrees stay bounded for unbounded $d$. We give the construction in detail so it can be used at other degrees.

Complement one input of degree $g$ after moving it to the last slot. Write the reordered original degrees as $(a,b,g)$ just in this section and the next. The choices are $(p,q,p)$ and, for the $7+15$ certificate, also $(p,p,q)$. Throughout $d\ge a+b+g$. If $P_c$ is the polynomial after replacing that slot by its conjugate Hodge dual, the [complement identity](README.md#3-complementing-one-slot) gives, with the last diagonal entry set to one,

$$
 P_c=P\circ\phi,\qquad P=P_c\circ\phi,\qquad
 \phi\begin{pmatrix}A&B\\C&1\end{pmatrix}
 =\begin{pmatrix}A-BC&B\\-C&1\end{pmatrix}.
$$

The complemented weight is $m=(a,b,d-g)$. Put $z=a+b-g$. Enumerate
$$
 \max(0,z)\le j\le a+b,\quad j=v+2h,\quad
 s=v+h,\quad u=d+z-j-s,\quad \lambda_1=d+z-j
$$
with $v,h\ge0$, $h\le\min(a,b)$ and $k\ge0$ as in Section 3. These are all possible shapes since $d-g\le\lambda_1\le d$. We have $I_2=d-g-s=:L\ge0$ and $J_2=0$, with the other entries and $k$ independent of $d$.

### The triangular calculation

Expand $P_c$ in coefficients of the projected vectors $b_r$ from Section 3. Pull each of these coefficients back by $\phi$ and set the entries of $B,C$ to one. Now the matrix argument is

$$
 M=\begin{pmatrix}A-\mathbf 1\mathbf 1^t&\mathbf 1\\-\mathbf 1^t&1\end{pmatrix}.
$$

Its determinant is $\det A$ and the top left block of $M^\#$ is the two by two cofactor of $A$. Let $x=I+(r,k-r,0),\ y=J+(r,k-r,0)$ and define $x',y'$ using $t$ in place of $r$. In this calculation $x,y$ denote count vectors. The projected coefficient has the formula

$$
 \sum_{i=0}^k\frac{(-1)^i i!(\det A)^{h+i}}{(u+v+1)_{\underline i}}
 \sum_{\substack{|H|=|H'|=i\\H\le x,y,\ H'\le x',y'}}
 \frac{[x-H,x'-H']_M [y-H,y'-H']_{M^\#}}{H!H'!}.
$$

A falling factorial is denoted by $(a)_{\underline b}$. The formula follows from
$\Pi=\sum_i(-1)^i R^i\Delta^i/(i!(u+v+1)_{\underline i})$ on this weight, using $R^*=\Delta$ and moving each contraction through the representation with a determinant factor. Both $H_2$ and $H'_2$ are zero.

Write $x-H=(\alpha,L)$, $x'-H'=(\beta,L)$, $|\alpha|=|\beta|=n=a+b-j-i$. In the first bracket the coefficient of $A^E$ for a two by two table $E$ of total degree $e$ is

$$
 \frac{(-1)^{n-e}(L+n-e)!}
 {(L!)^2 E!(\alpha-\operatorname{row}E)!(\beta-\operatorname{col}E)!}.
$$

A negative count gives zero. Indeed after the $A^E/E!$ part is taken, the residual matrix has three equal rows $(-1,-1,1)$. The multinomial theorem gives exactly this expression.

Scale the **whole** projected coefficient by $(L!)^2/u!$. Every resulting monomial has total degree $\nu=j+i+e$ in $A$. After collecting the terms for each $i$, the only dimension-dependent factors in its coefficient are therefore

$$
 \frac{1}{(u)_{\underline{\nu-j}}(u+v+1)_{\underline i}} .
$$

The verifier [rayharm.py](rays/rayharm.py) also uses a positive rational factor $c$ common to all entries and all $i$ in each shape, independent of $d$. The functions **X2**, **A2** and **entries** compute the remaining integer kernels from the two brackets. Only the $i=0$ terms contribute at degree $j$.

The margins of an original table are fixed, so it is uniquely specified by the leading two by two table $E$ after reordering. Take the sum of coefficients over $E,E^t$, counting symmetric tables once. These are the coordinates of a transpose-symmetric polynomial on the slice. Order them by degree. The equations expressing the original coefficients through the projected coefficients are block triangular since $\nu\ge j$. The diagonal blocks at $\nu=j$ are independent of $d$. The program checks their square sizes and inverses over the rationals and solves the system successively. For an off-diagonal pair $r<t$ the two transpose-related kernels contribute equally to the summed coordinates. Thus the flattened unknowns store **twice** the off-diagonal entries and the ordinary diagonal entries.

For a genuine colour polynomial, uniqueness of this solve shows that the recovered symmetric matrix is

$$
 B_\lambda=\frac{u!}{c(L!)^2}\, G_\lambda .
$$

The matrix $B_\lambda$ is positive semidefinite. Multiply by the positive polynomial
$$
 D_\lambda=\prod_{\substack{2-s\le r\le2\\r\ne2-h}}(\lambda_1+r)
 =\frac{(\lambda_1+2)!}{u!(\lambda_1-s+1)(\lambda_1-h+2)} .
$$
The output of **Channel.decomp** is the flattened $D_\lambda B_\lambda$.

## 5. Why the dimension interpolation is exact

For each entry, as a **linear functional of the original array**, $D_\lambda B_\lambda$ is a polynomial in $d$ of degree at most $s$. The constant-size interpolation in the program relies on this claim. A check at a few extra dimensions alone would be insufficient.

First allow an arbitrary real transpose-symmetric array with the original margins. Complement it formally using the same substitution, restoring the distinguished diagonal to give margins $(a,b,d-g)$. This always works in our range since any needed number of off-diagonal entries in that row is at most $a+b\le d-g$. At fixed values of all exponents except the last diagonal one, the coefficient is independent of $d$. The diagonal exponent increases by one when $d$ does.

The triangular system is invertible on the whole transpose-symmetric slice. Each pulled-back projected coefficient has the original margins after restoration. In fact its upper-block degree is at least $j\ge a+b-g$ and its row and column counts there do not exceed $a,b$. The transpose-symmetric combinations used in the solve therefore really span this slice. Applying the inverse substitution shows that the formal complemented polynomial too has exactly this expansion in matrix coefficients, without any positivity assertion for an arbitrary array. This argument uses the fact that transpose and the substitution commute on weight polynomials. Interchanging the minus sign between the last row and last column has no effect because the off-diagonal counts there are equal.

By Section 3 and the formula for $D_\lambda$, the entries of $D_\lambda B_\lambda$ equal the Fischer pairings of $P_c$ with the matrix coefficients of the two vectors $b_r^\vee/L!$ and $b_t^\vee/L!$, times
$$
 \frac{s-h+1}{c(s+1)!h!}.
$$
The prefactor is constant in $d$. In the divided-monomial expansions of the two vectors, the coefficients too are constant since $w_r/L!$ is. Only the last $X$ exponent of each term varies with $d$.

For each pair of terms the polynomial to pair against is $[x,x']_M H(M)$, where $H=[y,y']_{M^\#}\det(M)^h$ is independent of $d$. Here $x,x'$ are exactly the complementary margins after subtracting those of $H$ from $m$. For a monomial $M^J$ in $H$ the pairing is
$$
 \big\langle [x,x']_M M^J,P_c\big\rangle_{\rm F}
 = \sum_{A\ge J}(P_c)_A\frac{A!}{(A-J)!}
 =(\partial^J P_c)(\mathbf 1\mathbf 1^t).
$$
Each cofactor and determinant is at most linear in $M_{22}$, so $J_{22}\le v+h=s$. The only variable count on the right is $A_{22}$, contributing a falling factorial of degree $J_{22}$. This proves the claim. No assumption has been made that maximizing states are the same in different dimensions.

The routine **complemented** interpolates at $d=34,35,\ldots,34+s$ by exact forward differences in $t=d-34$, and checks the next value. Odd dimensions are valid in this polynomial calculation. The subsequent operations preserve positivity on $t\ge0$.

* Remove a common positive scalar and any specified common polynomial factor, checking exact division and nonnegative coefficients of the factor with positive constant term.
* Form $V(t)A(t)V(t)^t$ with the specified integer polynomial matrix $V$. The routine **coefUV** doubles the flattened diagonal entries and leaves the off-diagonal entries unchanged, giving two times the original symmetric matrix before the congruence.
* Divide out a further verified positive polynomial factor and a positive integer content. All resulting entries are stored as ordinary upper triangles.

The particular congruences reduce the size by removing directions where the paired example has positive mass. Any congruences passing the remaining checks work, so no numerical decision about a null space enters the proof.

## 6. A quantitative certificate on a compact interval

The remaining steps certify the existence of the positive definite matrices in Section 2. Up to this point the verifier has constructed all block entries as integer polynomials in $t$ with values in the space of linear functionals on orbit coordinates. Write $e_i$ for the degree of diagonal entry $i$ within a block. The program checks that entry $(i,j)$ has degree at most $(e_i+e_j)/2$, an integer. Apply a diagonal congruence with entries
$$
 2^{s_i}(t+T)^{-e_i/2},\qquad T=22,
$$
where the integers $s_i$ are in the data. Write $\theta=T/(t+T)$. Each entry is now polynomial in $\theta$ since a term $t^b/(t+T)^e$ becomes $T^{b-e}(1-\theta)^b\theta^{e-b}$.

Use the ordinary upper triangles of the combining matrices $Q_\alpha$ as a vector $q$. Let $M(\theta)q$ be the coefficient vector of the sum in Section 2 after those congruences. Off-diagonal entries of the tests are counted twice for the trace. We need $M q=0$. The new $M$ is rectangular, with one row per orbit coordinate.

### Removing the unavoidable rank defect

Let $h=(d-34)/2$, a nonnegative integer here. In each data file the field **null** gives the integer vectors $X_i$ of a polynomial $X(h)=\sum_i\binom hi X_i$. One component is nonzero at $h=0$ and all its forward differences at zero have that same weak sign. Hence $X(h)\ne0$ for every such integer. The verifier checks the polynomial identity that each unscaled entry evaluated on $X(h)$ vanishes identically. It uses the full degree bound $\deg X+\deg A$ for each block, substituting $t=2h$. Congruences preserve the identity, so $X(h)^t M(\theta)=0$. These vectors came from the paired construction, but the proof only needs the verified identities and nonvanishing.

Append one prescribed constant column $b$ with denominator $64$ and put $B=[M\mid b]$. We show on the whole interval $0\le\theta\le1$ that
$$
 \sigma_{\min}(B)\ge\gamma=2^{-L},
$$
meaning $BB^t\succeq\gamma^2 I$. Here $L=9,11,13$ for $p=7,9,11$ respectively. Thus at every relevant dimension $B$ has full row rank whereas $M$ does not. In particular $b$ lies outside the image of $M$.

### Proof of the singular value bound

The [Gram checker](rays/raygram.py) works with Bernstein coefficients. A degree $m$ polynomial with controls $H_i$ is $\sum_i\binom mi (1-\theta)^{m-i}\theta^iH_i$. The basis functions are nonnegative and sum to one. The routine **polynomial** holds an equivalent integer form with the binomials absorbed into the coefficients and one common denominator.

Round every entry of every control of $B$ down to the grid $2^{-29}$, giving $\widetilde B$. For an $n$ by $r$ matrix the operator norm error is at most $\sqrt{nr}\,2^{-29}<\gamma/8$ by the Frobenius bound, as checked with integers. Compute the Bernstein controls of $\widetilde B\widetilde B^t$ by exact convolution and subdivide at midpoints using the de Casteljau rule. Each control $G$ on each final interval satisfies
$$
 G-(9\gamma/8)^2 I \succ 0 .
$$
Specifically the program constructs a dyadic matrix $X$ from a trial factorization with a larger subtraction, then verifies **strict diagonal dominance with positive diagonal** of $G-XX^t-(9\gamma/8)^2I$ using integers. A failed attempt just requests subdivision. Convexity and the norm error above give the required bound on $B$.

### Positive weights and residual

On every listed interval $[i/n,(i+1)/n]$ put $v=2n\theta-(2i+1)$. The certificate gives an approximate $q(v)$ in the Chebyshev basis $T_j(v)$, with integer coefficients divided by $2^{46}$. There are two [exact checks](rays/raynull.py) with a specified dyadic $\eta=2^{-r}$ on each interval.

1. Every block of $q(v)$ is greater than $\eta I$. Subtract this amount, convert the Chebyshev coefficients into Bernstein controls on $[-1,1]$, and check that every control matrix is positive definite by fraction-free elimination, subdividing if necessary. For the conversion, $T_k(2x-1)$ has coefficient $(-1)^{k-j}\binom{2k}{2j}$ at $(1-x)^{k-j}x^j$ in the homogeneous basis without binomial multipliers. This follows by taking the real part of $(\sqrt{x}+i\sqrt{1-x})^{2k}$. Degree elevation multiplies by powers of $x+(1-x)$.
2. The residual has $\|M(\theta)q(v)\|_2<\gamma\eta/2$. Compute its Chebyshev coefficients exactly using $2T_i T_j=T_{i+j}+T_{|i-j|}$. The sum of absolute values in each component bounds that component on the interval. The sum of the squares of these bounds is compared with $\gamma^2\eta^2/4$.

The program checks exact coverage of $[0,1]$. The polynomial approximations on adjacent intervals need not agree at their shared endpoint.

### Exact correction and conclusion

At any admissible dimension choose the minimum-norm solution of
$$
 B\delta=-M q .
$$
It has $\|\delta\|_2<\eta/2$, by the singular value bound. Its last coordinate must vanish since the right hand side is in the image of $M$ and $b$ is outside that image. Dropping this zero component gives an exact correction to $q$. Its effect on any one block has Frobenius norm less than $\sqrt{2}\eta/2$ because off-diagonal entries are repeated only twice. Every corrected matrix therefore remains positive definite. In particular the coefficient on the strictly positive goal is positive. This gives the contradiction in Section 2, completing the proof of the stated bound.

## Scope and attribution

These calculations use the published ideas identified above, especially Kuprel’s colour method, the degree comparisons of Gallardo Loya, and Nie’s harmonic and contraction arguments. The new certificates use triangular inversion with the dimension-dependent Fischer normalization and a uniform quantitative correction. We welcome independent checks of the interpolation argument as well as the integer data. No claim of priority over independent work is intended.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
