# Finite certificates for Yang’s fermionic eigenvalue bound

[Project question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) · [Odd exterior-product step](https://lefttosolve.com/p/yang-maximal-eigenvalue-k-electron-density-matrix.R1.H2) · [Verifier](verify.py) · [Certificates](certs) · [Recorded run](verification.txt)

**All even dimensions through 36.** [Proof and ten remaining cases](ThirtySix.md) · [Exact checks](thirtysix-checks.txt). At 36 orbitals, five cuts for each of 30 and 32 particles complete the argument. In particular, the sharp squared wedge norm for two unit 15-forms is 360/17. The unrestricted question remains open.

**Twenty-eight particles in every even dimension.** [Proof and comparison order](TwentyEightParticles.md) · [Seven-page PDF](Yang28.pdf) · [Uniform checks](uniform/checks28.txt). Four uniform bounds and four fixed-dimension checks cover all even dimensions from 36. At dimensions 36 and 38 the proof changes the repeated factor at two cuts. The general question remains open.

**Twenty-six particles in every even dimension.** [Proof and comparison at 9+17](TwentySixParticles.md) · [Seven-page PDF](Yang26.pdf) · [Uniform checks](uniform/checks26.txt). Four new certificates cover all even dimensions from 36. At 9+17 a comparison simplifies by cancelling the positive maximum. The general question remains open.

**All even dimensions through 34.** [Proof and table](ThirtyFour.md) · [Dependency checks](thirtyfour-checks.txt). Nineteen exact certificates, including the three already published for 24 particles, cover the remaining cuts at 34 orbitals. At 15+15 the sharp squared wedge norm is 54/5.

**Twenty-four particles in every even dimension.** [Proof and continuation lemma](TwentyFourParticles.md) · [Seven-page PDF](Yang24.pdf) · [Uniform verifier and integer data](uniform). At 17+7 we repeat the larger factor and extend positive semidefinite tests below their interpolation range. Three fixed checks at 34 and three uniform certificates from 36 upward, with the earlier results, give every cut at this particle count. The general question remains open.

**Twenty-two particles in every even dimension.** [Three uniform certificates](TwentyTwoParticles.md) · [Ten-page PDF](Yang22.pdf) · [Verifier and integer data](rays). The splits 9+13, 11+11 and 7+15 are covered from 34 orbitals upward. Combining the finite cases, work of Gallardo Loya and Nie, and the methods of Kuprel gives every cut at this particle count. The case of unrestricted particle number remains open.

**All cuts through 32 orbitals.** [Eleven more certificates](ThirtyTwo.md) settle the remaining cuts for 24, 26 and 28 particles in 32 orbitals. In particular the exact bound for the 13 and 15 split is 48/5. The note gives the order needed to use the comparisons between cuts. The general question remains open.

**All cuts through 30 orbitals.** For even particle numbers in even dimensions through 30, and for 22 particles in 32 orbitals, [the Yang value follows at every cut](Thirty.md). This combines established theorems with our exact odd-cut certificates. The [spectral argument](Spectral.md) uses two positive decompositions of the same list of contractions. A cofactor identity reduces the cost of replay. The [20-particle supplement](TwentySix.md) adds a four-slot proof at 26 orbitals and a polynomial certificate at the 7 and 13 split. The general problem remains open.

**Twenty-two particles in 30 orbitals.** [All cuts](TwentyTwo.md) follow by combining exact certificates for the 7, 9 and 11 cuts with the third- and fifth-cut results of Gallardo Loya and Nie and the consecutive-degree bound. The two orders at the 9 and 13 split have different certificates. The earlier cases through 20 particles overlap [Nie’s December 27 preprint](https://github.com/GhoulRabbit/yang-pairing-fixed-order/tree/4ece08a46c35581eef1a54de09f5b86ccdadc497).

**Twenty particles.** [The two central bounds](Twenty.md) hold in every even dimension. Seventeen new fixed-size certificates and one polynomial identity give every cut in each of 28, 30, 32, 34 and 36 orbitals, along with several further cases.

**Twenty-four orbitals.** [Every cut for every even particle count in 24 orbitals](TwentyFour.md) now follows. For the remaining 5 and 15 split the new four-slot certificate gives the sharp value $216/55$. It uses the established 9 and 11 split.

**Eighteen particles.** [Every cut in every even dimension](Eighteen.md) follows from three polynomial identities covering the 9 and 9, 11 and 7, and 13 and 5 splits, together with fixed-dimension checks and earlier results. The proof uses auxiliary degrees one, two and three.

**Sixteen particles.** [Every cut in every even dimension](Sixteen.md) follows from two parameterized identities, fixed-size checks, and earlier results. The second identity uses a larger family of positive tests. The new fixed-size data also cover every cut of 18 particles at 26 orbitals.

**Fourteen particles.** [The fourteen-particle theorem](Range.md) proves the bound for all cuts of 14 particles. Two polynomial certificates cover every even dimension from 24 upward at cuts 5 and 7. The proof combines them with earlier results and supplies an [independent exact checker](rangecheck.py).

**Further results.** [Six additional exact certificates and their proof](Mixing.md) extend the 24-orbital result to every cut of 16 and 18 particles and several cuts at 20 particles. Use [mixed.py](mixed.py) for the additional data.

**Main application.** At 14 electrons in 24 orbitals we obtain the sharp bounds $63/11$ for cuts of size 5 and 9, and $224/33$ for size 7. The derivation below and the accompanying exact integer checks give a computer-assisted proof of these cases. The five- and seven-particle cuts are among the first cases listed as open by [Open Quantum Problems B26](https://openquantumproblems.com/p/B26) on 29 December 2026. This is a submission for independent review. We make no priority claim.

With the consecutive-degree argument and the earlier theorems cited below, the bounds at this particle and orbital count hold for **every cut**. The general conjecture remains open. The certificates here are checked by a stand-alone Python program using exact arithmetic. The analytic part below is a mathematical proof. This package does not claim a Lean proof of the open project step.

## Cases checked directly

Each certificate is for the maximum squared norm of an exterior product of two unit forms of degrees $p,q$ in dimension $d$. In the density matrix convention this gives both complementary cuts, with $N=p+q$, $M=d$, and trace $\binom{N}{K}$.

| Electrons | Orbitals | Cut sizes | Sharp bound | Positive tests | Certificate |
| ---: | ---: | ---: | ---: | ---: | --- |
| 14 | 24 | 5 and 9 | 63/11 | 98 | [9-5-24](certs/9-5-24.json) |
| 14 | 24 | 7 | 224/33 | 95 | [7-7-24](certs/7-7-24.json) |
| 14 | 26 | 5 and 9 | 70/11 | 98 | [9-5-26](certs/9-5-26.json) |
| 14 | 26 | 7 | 84/11 | 95 | [7-7-26](certs/7-7-26.json) |
| 14 | 28 | 5 and 9 | 90/13 | 98 | [9-5-28](certs/9-5-28.json) |
| 14 | 28 | 7 | 1200/143 | 95 | [7-7-28](certs/7-7-28.json) |
| 14 | 30 | 5 and 9 | 675/91 | 98 | [9-5-30](certs/9-5-30.json) |
| 14 | 30 | 7 | 825/91 | 95 | [7-7-30](certs/7-7-30.json) |
| 16 | 24 | 7 and 9 | 245/33 | 133 | [9-7-24](certs/9-7-24.json) |

## Reproduce the check

Use Python 3.10 or newer and python-flint (tested with 0.9.0). In this directory run

~~~sh
python3 -m pip install python-flint
sha256sum --check SHA256SUMS.txt
python3 verify.py certs/*.json
~~~

The checker reads the integer data, tests positive definiteness using all leading principal minors, builds polynomial kernels, performs the complement substitutions, and checks the entire coefficient identity. It does not import any part of the search program. It checks the specified input parameters directly. No optimizer, approximation tolerance or precomputed matrix of constraints is used. The number of nonzero entries reported on success counts coefficients after the signed symmetries described below.

## Attribution and approach

The three-copy polynomial, particle–hole crossing, positive Fischer tests, mixing argument and averaged inequality are from [Kuprel, *Yang’s conjecture for fermionic reduced density matrices*](https://github.com/Kuprel/oqm-b26/tree/a217db4d8600002361676c1fa807b57dbf223470), especially [COLOR.md](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md). That project treats all cuts through 22 orbitals or through 12 particles. The contribution here is the set of additional parameter values and their verifiable identities, obtained using our own search and verifier. We give the argument to specify exactly how the identities apply.

For the relation between successive cuts and the known cases through four particles see [D. Gallardo Loya, *Yang’s conjecture for three- and four-particle reduced density matrices*](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf), Theorems 1.2–1.5. See also the independent proof of the three-particle result in Kuprel’s repository. The number of orbitals in this note is always even.

## 1. From a cut to a wedge

Let $V=\mathbb C^d$ and give $\bigwedge^s V$ its usual orthonormal basis of increasing index sets. Inner products are conjugate linear on the left. For a normalized $N$-fermion state $\psi$, let $T$ have rows indexed by $p$-sets and columns by $q$-sets. Its $(I,J)$ entry is zero for intersecting sets and otherwise the coefficient $\psi_{I\cup J}$ times the sign of sorting $I,J$. Then $TT^*$ is the reduced density matrix at trace $\binom{N}{p}$. Indeed, embedding an increasing set into the tensor power introduces the factor $1/\sqrt{s!}$ in its signed expansion. Splitting across the cut therefore gives the matrix $T/\sqrt{\binom{N}{p}}$ in orthonormal exterior bases for the trace-one convention. Maximizing the Rayleigh quotient of $TT^*$ is equivalent to maximizing $|\langle \psi,x\wedge y\rangle|^2$ over unit $x,y$. Optimizing also over $\psi$ gives

$$
F=\max_{\|x\|=\|y\|=1}\|x\wedge y\|^2.
$$

This also explains the permutation sum divided by $(p+q)!$ in [the parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/390963) by @remuonageru. That operator is orthogonal projection to the fully antisymmetric tensor space. On the tensor of two alternating factors the projection gives the embedded wedge divided by $\sqrt{\binom{p+q}{p}}$.

Write $p=2b+1$, $q=2a+1$, $d=p+q+2c$. The claimed bound is

$$
Y=\binom{a+b}{a}\binom{c+a}{a}\big/\binom{a+b+c}{a}.
$$

For equality reserve two distinct orbitals, one for each form. Group the remaining $2(a+b+c)$ orbitals into ordered pairs. Wedge the first reserved orbital with the normalized equal sum of all $b$-pair monomials, and the second with the equal sum on $a$ pairs. With $s=a+b+c$, every output set of $a+b$ pairs has $\binom{a+b}a$ contributions of equal sign. Thus the squared norm is $\binom{s}{a+b}\binom{a+b}a^2/(\binom{s}a\binom{s}b)=Y$.

## 2. The three-slot polynomial and its symmetries

Take unit maximizers $x,y$, which exist by compactness. Use three orthogonal copies of $V$, numbered $0,1,2$. Set

$$
u=x_0\wedge x_1\wedge y_2,\qquad
P(M)=\langle u,\Lambda(M\otimes I_V)u\rangle.
$$

Here $\Lambda$ acts by the indicated map on every factor of a wedge. Write $P(M)=\sum_T P_T M^T$. Every exponent table $T$ has row and column sums $\mu=(p,p,q)$, by diagonal scaling on the left and right. Interchanging rows 0 and 1 changes the sign of each coefficient, since exchanging the two copies of $x$ introduces $(-1)^{p^2}=-1$. The same holds for columns. Transposition conjugates coefficients. Thus for real linear functionals on the real parts of $P_T$, summing over the two exchanges and transposition with the stated signs multiplies the functional by eight. The routine `squash` performs exactly this operation, even for orbits with stabilizers.

## 3. Complementing one slot

Let $P_h$ replace the form in color $h$ by its conjugate Hodge dual. In increasing-set coordinates $\star f$ has coefficient $\epsilon(A,A^c)\overline{f_A}$ on $A^c$, where $\epsilon$ is the sign of sorting. Move slot $h$ to the end by a simultaneous row and column permutation. At the distinguished diagonal entry 1 we have

$$
P_h\!\begin{pmatrix} A&b\\ c&1\end{pmatrix}
=P\!\begin{pmatrix}A-bc&b\\-c&1\end{pmatrix}.
$$

To check signs, order an exterior monomial by orbital and then by color. At each orbital its matrix element is a minor on the occupied colors, zero if the row and column occupations have different sizes. If the old last-color bits are $a_i,b_i$, switch them to $1-b_i,1-a_i$ in the complemented row and column. This preserves the condition on sizes. For bits $00$ and $11$ the two local minors agree by the Schur complement. For $01$ and $10$ elementary row or column additions remove the $bc$ term and only $10$ contributes a minus sign.

Let $U,W$ be the old sets of last-color orbitals in the row and column. The number of local minus signs is $\ell=|U\setminus W|$. The last-color scalar factors match after conjugation and exchange, up to their two sorting signs. In the change from ordering by color to ordering by orbital, the difference between the old and new inversion totals is, modulo two,

$$
\sum_{i<j}(1+a_i+b_i)(a_j+b_j).
$$

Indeed the other colors at orbital $j$ have combined row and column count congruent to $a_j+b_j$. The two sorting signs from Hodge duality cancel the part $\sum_{i<j}(a_j+b_j)$, since $|U|=|W|$. What remains is $\binom{2\ell}{2}\equiv\ell\bmod 2$. This cancels the local signs and proves the formula.

The new margins replace $\mu_h$ by $d-\mu_h$. They uniquely recover the exponent of the diagonal entry fixed at 1. Terms that would require a negative exponent sum to zero by the polynomial identity. The function `transpose_cross` assigns zero to such terms, which is equivalent to extending a test functional by zero outside the new margins.


## 4. Positive linear functionals

For polynomials in nine variables use the bilinear pairing

$$
[P,R]=\sum_T\left(\prod_{ij}T_{ij}!\right)P_T R_T .
$$

It is nonnegative when both arguments are matrix coefficients $\langle u,M^{\otimes s}u\rangle$ and $\langle v,M^{\otimes s}v\rangle$, or sums of such coefficients. In fact matching two exponent tables with the factorial weight counts bijections of the slots matching both the row word and the column word. For each bijection $\pi$ the contribution is $|\sum_I u_I v_{\pi I}|^2$. Unequal degrees contribute zero. Antisymmetric powers are obtained by restricting to alternating tensors. The orbital factors on which $I_V$ acts can be expanded in an orthonormal basis and summed out. Thus $P$ and its complements have this positivity property.

Each test in the certificate consists of a choice of polynomial ($-1$ for $P$, the index $h$ for $P_h$), determinant power $l$, positive integer numerator and denominator, a list of occupation pairs $(s_i,t_i)$, an integer matrix $V$, and the upper triangle of a symmetric matrix $Q$ stored row by row. All leading principal minors of $Q$ must be strictly positive. Define

$$
R(M)=(\det M)^l \sum_{ij} (V^T Q V)_{ij}\,
  K(M;s_i,s_j) K(\operatorname{cof} M;t_i,t_j).
$$

Here $K(M;u,v)$ is the sum of the products along all bijections between a row word of counts $u$ and a column word of counts $v$. This is a symmetric tensor matrix element. For words of length $n$ take the sum over all permutations of the word, including repetitions, divided by $\sqrt{n!}$. In the inner product of two such sums each bijection occurs $n!$ times. This proves the formula and gives the recursion in `kernel` by matching the first letter. The cofactor matrix, with no transpose, is the alternating second power in the signed complementary basis. The determinant is the third power. The positive Gram matrix $V^TQV$ therefore makes $R$ a sum of admissible coefficients. In particular the product of tests here requires no additional theorem on representation theory.

All occupation pairs have the same two degrees. The checker verifies that the margins are exactly $\mu'_k=s_{ik}+|t_i|-t_{ik}+l$, with $\mu'$ the required original or complemented margins. Hence retaining only the four entries in rows 1 and 2 and columns 0 and 2 while setting the other five entries to 1 loses no information. The four retained exponents and the margins determine the whole table. This is why a four-variable polynomial computation suffices. The routine `read_poly` restores the tables and their factorial weights.

## 5. The identity being certified

Let $J$ be identity with extra ones at $(1,2)$ and $(2,1)$ and put

$$
A_z=\begin{pmatrix}
1&1&0\\
-z&1&0\\
0&0&1
\end{pmatrix},\qquad
g_k=[z^k]P(A_z),\quad h_k=[z^k]P(A_z J).
$$

We need three facts.

1. $g_0=1$. With $z=0$ the only table contributing is the diagonal.
2. $g_k\ge0$. Complement slot 1. On the two slots $0,1$ the crossing formula gives $P(A_z)=P_1(L_1^* L_z)$ with $L_z=\left(\begin{smallmatrix}1&0\\z&1\end{smallmatrix}\right)$, fixing slot 2. In $\Lambda(L_z)u'$ for the complemented state $u'$, the component moving $k$ particles from the first slot to the second is $z^k$ times the corresponding component at $z=1$. Different final occupations are orthogonal. Each $g_k$ is a squared norm.
3. $h_k=F g_k$. Fix $y$ and let $T_y f=f\wedge y$. Since $x$ maximizes the norm, $T_y^*T_y x=F x$. Applying $\Lambda(J)$ merges slots 1 and 2 and then expands $x\wedge y$ by the map $v\mapsto(v,v)$. The component of this expansion with degrees $p,q$ is the adjoint of wedge multiplication, since expanding an increasing wedge picks each splitting once with its shuffle sign. Contracting the last slot against $y$ therefore gives $T_y^*T_y x$. This contraction commutes with the subsequent action on slots 0 and 1. It kills the other last-slot degrees. It follows that $P(A_z J)=F P(A_z)$.

The exact verifier proves that the following real linear functional is a **positive multiple** of a sum of positive tests:

$$
\sum_{k=0}^p \frac{\operatorname{Re}(Y g_k-h_k)}{\binom pk}.
$$

Indeed each original table $T$ contributes the weight

$$
\frac{(-1)^k}{\binom pk}
 \big(Y\,\mathbf 1_{T_{22}=q}-\mathbf 1_{T_{20}=0}\big),
\qquad k=T_{10}.
$$

This is obtained directly by multiplying the two displayed matrices. The verifier compares these weights with the sum from Section 4 after pulling the complemented tests back as in Section 3. It requires a single strictly positive ratio, the same support on both sides and exact equality on every orbit. It does not use the maximizing equations to obtain coefficient agreement. At a maximizer this gives $(Y-F)\sum_k g_k/\binom pk\ge0$. The second factor is at least one, proving $F\le Y$.

## 6. Completing the other cuts

For clarity, here is the consecutive-degree argument of Gallardo Loya, Theorem 1.4. Write $\Lambda_K$ for the maximum squared wedge norm at degrees $K,N-K$ and fixed ambient dimension $M$. For unit forms $x,y$ of these degrees let $B=x\wedge y$. Choose an orthonormal basis in which $\|a_i y\|^2=(N-K)/M$ for every contraction $a_i$ by a basis vector $e_i$. Applying a discrete Fourier matrix to an eigenbasis of the one-body density matrix gives this constant diagonal.

Write $P_i=e_i\wedge a_i$ for the orthogonal projection onto occupied basis monomials and $U_i=(P_ix)\wedge y$. We have $\sum_i U_i=K B$, $P_iU_i=U_i$, and

$$
\sum_i\|U_i\|^2
 \le \Lambda_{K-1}\sum_i \|a_i x\|^2\|e_i\wedge y\|^2
 = K \Lambda_{K-1}(1-(N-K)/M).
$$

Pair $K B$ against $B$ and apply Cauchy–Schwarz to $U_i,P_iB$. Since $\sum_i\|P_iB\|^2=N\|B\|^2$, we obtain $\Lambda_K\le N(M-N+K)\Lambda_{K-1}/(KM)$. For even $K$ this factor is exactly the ratio of the two consecutive Yang values. The degree-five result therefore gives the bound for degree six. The known results through four, the central cut seven, and symmetry under interchanging the two factors give every cut of fourteen particles wherever both certificates are supplied.

## 7. How we found the tests

We tabulated three-by-three exponent matrices modulo the signed symmetries. For each possible pair of symmetric powers and determinant exponent we used the trace-free combinations in the tensor product of ordinary and cofactor variables. We restricted the search to the null spaces forced by the explicit paired maximizer. A numerical semidefinite program then sought a positive definite combination on those spaces. We rounded to a common integer grid, corrected a set of linearly independent columns by rational elimination and checked all matrix signs again over the integers. The data encode the final occupation vectors explicitly. Verification needs neither a completeness claim for this search basis nor a correctness assumption about the optimizer.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and certificate data in this package are offered under Apache 2.0. Please cite the prior work above when using these calculations.
