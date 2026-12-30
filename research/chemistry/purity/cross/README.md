# Purity at the middle cut for 2 to 201 fermions

[Read the PDF](Stability.pdf) · [Integer certificates](data) · [Run logs](checks.txt) · [Search method](Search.md)

**Theorem for independent review.** Let $2\le N\le 201$ and $k=\lfloor N/2\rfloor$. For any unit antisymmetric $N$-particle state, let $\rho_s$ be the trace-one marginal on $s$ particle slots and write $f_s=\binom Ns\operatorname{Tr}(\rho_s^2)$. Then

$$
\boxed{\displaystyle 1-f_k\ \ge\ \frac{1-f_1}{16}\ \ge\ 0.}
$$

In particular $\operatorname{Tr}(\rho_k^2)\le1/\binom Nk$, with equality precisely at a Slater determinant up to phase. There is no upper bound on the number of orbitals.

## What changes

Aquila's three-copy construction [1] yields inequalities from nonnegative squared norms. Our earlier [joint argument](../README.md) coupled their values at different cuts. Here we keep the **inner products between different contractions**. At fixed total contraction length the two free word lengths can change. Placing their slots on a common set lets us compare the resulting vectors. Matrices of orders at most three suffice. Each test is linear in a single array of scalar quantities.

The table lists the even cases added to our [earlier results](../Ranges.md). A [fourth-moment identity](../Odd.md) transfers each even result to the next odd particle count. The same constant works throughout.

| Half size $k$ | Total particle count $N$, in steps of two | Cases |
|:--|:--|--:|
| 34–39 | 68–78 | 6 |
| 47–55 | 94–110 | 9 |
| 73–100 | 146–200 | 28 |

**Scope.** This is a computer-assisted proof with exact integer certificates. The [general problem](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal) asks for all particle counts and all cuts. Lean verifies the even-to-odd transfer of the purity inequality and 53 cases. The new matrix tests and the quantitative stability bound are mathematical arguments outside Lean.

**How to read this note.** Sections 1–5 prove the matrix tests and identify their shared zero at determinants. Sections 6–7 explain why rounding cannot change a successful check. Section 8 gives the odd-particle argument. Section 9 gives the commands and references.

## 1. Three copies of a state

In Sections 1–7 set $N=2k$. First use a finite number of orbitals. Write $\psi$ for the antisymmetric array in an orthonormal basis, with squared moduli summing to one over all ordered words of length $N$. A table $D$ is a $3\times 3$ matrix of nonnegative integers with all row and column sums $N$. Put

$$
 M(D)=\frac{(N!)^3}{\prod_{i,j}D_{ij}!},
 \qquad c(D)=\sum_{i<j,\ a<b}D_{ib}D_{ja}.
$$

In each cell put an independent ordered word of length $D_{ij}$. Concatenate the words of row $i$ in column order to make $R_i$. Use row order within each column to make $C_j$. Define the real coordinate

$$
 A_D=(-1)^{c(D)}\sqrt{M(D)}\,
 \operatorname{Re}\sum_{\rm words}
 \prod_{i=1}^3\psi(R_i)\prod_{j=1}^3\overline{\psi(C_j)}.
$$

An empty word contributes no letters. The sign counts the crossings in reordering the slots from row order to column order.

### Why one coordinate can have several names

Transposing $D$ conjugates the sum and preserves $c(D)$. Exchanging adjacent rows $i,j$ changes the product on the columns by the sign with exponent $\sum_a D_{ia}D_{ja}$. The crossing count changes modulo two by $N^2-\sum_a D_{ia}D_{ja}$. Since $N$ is even the signs cancel. Thus all independent row and column permutations and transposition preserve $A_D$.

For the table $D_s$ with top-left block $\left(\begin{smallmatrix}N-s&s\\s&N-s\end{smallmatrix}\right)$, remaining diagonal entry $N$ and zeros elsewhere, we have

$$
 A_{D_s}=(-1)^s f_s,\qquad A_{D_0}=1 .
$$

Indeed the third row and column give the squared norm. Exchanging the two length-$s$ words in the first two copies gives the trace of the squared marginal. Here $\sqrt{M}=\binom Ns$ and $c=s^2$.

For a determinant $f_s=1$ for all $s$. Its marginal is the uniform mixture over the $\binom Ns$ occupied subsets of size $s$. Denote its array by $A^*$, using the determinant of the first $N$ orbitals.

## 2. Different ways to contract the same number of slots

Fix $0\le t\le N$, and set $m=N-t$, $B=N+m$. The labels used at this $t$ are

$$
 X_t=\{x:\ 0\le 2x\le t,\ \{x,t-x\}\cap\{0,1,k\}\ne\varnothing\}.
$$

Thus $0$ is always present and there are at most three labels. For label $x$, put $q=m+x$, $p=B-q=N-x$. For words $I,J,L$ of lengths $p,q,m$ respectively use

$$
 F_x(I,J,L)=
 \sum_{\substack{|U|=x\\ |V|=t-x}}
 \psi(UI)\psi(VJ)\overline{\psi(UVL)} .
$$

For each $q$-subset $S$ of the same $B$ positions, form a vector $G_x(S)$ indexed by a length-$B$ word and a length-$m$ word $L$. Take $I$ from positions outside $S$ and $J$ from $S$, both in increasing order. Multiply $F_x$ by $(-1)^{xt}$ and by the sign of the shuffle listing the complement of $S$ before $S$.

### The cross terms

Choose $x\le z$ in $X_t$. Let $w=m+z$ and $T$ be a $w$-subset. Write $u=|S\cap T|$, $a=q-u$, $b=w-u$. The real inner product of $G_x(S)$ and $G_z(T)$ depends only on $u$ and is

$$
 L_{xz}(u)=\sigma_D\,A_D/\sqrt{M(D)},\qquad
 \sigma_D=(-1)^{c(D)+ab+(x+z)t},
$$
$$
 D=\begin{pmatrix}
 t-x-z+u & b & x\\
 a & u & t-x\\
 z & t-z & m
 \end{pmatrix}.
$$

To see this, put the four groups of slots in the order outside both, in $T$ only, in $S$ only, in both. A common permutation changes both signed vectors by the same sign and reindexes coordinates. The two shuffles now differ by interchanging blocks of sizes $a,b$. Moving the contracted words to the ends in the first two rows adds sign exponent $x(N-x)+(t-x)(N-t+x)$, congruent to $t$ modulo two. The corresponding column moves give the same parity. They cancel, leaving the displayed table and sign.

## 3. An orthogonal transform across subset sizes

Choose $j$ disjoint ordered pairs of positions in $[B]$. For any $j\le r\le B/2$ define $h_r$ on $r$-subsets by multiplying the differences of the two membership indicators over those pairs. The empty product is one. Exactly one member of each pair must be chosen for a nonzero value. Hence

$$
 b_r^2:=\|h_r\|^2=2^j\binom{B-2j}{r-j}.
$$

Write $E_{r,j}$ for the span over all choices of pairs. The subspaces for distinct $j$ are orthogonal. A membership monomial of degree below $j$ misses at least one pair and is invariant under its transposition, while $h_r$ changes sign.

For $q\le w\le B/2$, take a real matrix with entry $L(u)$ at $(S,T)$ for $u=|S\cap T|$. Its action on $h_w$ gives the corresponding $h_q$ times the scalar $\sum_u Z_j(u)L(u)$, where

$$
 Z_j(u)=[X^u](X-1)^j
 \sum_{i=0}^{q-j}\binom{q-j}i\binom{B-q-j}{w-j-i}X^i.
$$

Indeed, if $S$ fails to split some pair, swapping that pair cancels the sum. Otherwise each pair contributes $X-1$ times its sign for $S$. The remaining $w-j$ positions give the binomial factors. This also proves the action formula in the reverse direction, with $q,w$ exchanged and the sum cut off at the smaller feasible index.

### Isometries between the levels

The inclusion map $I_{rj}$ sums a function of $j$-subsets over the $j$-subsets of each $r$-set. It sends $h_j$ to $h_r$. The matrix $I_{rj}^t I_{rj}$ depends only on intersection size. The action formula makes it scalar on $E_{j,j}$, with scalar $b_r^2/b_j^2$ by the norm calculation. Thus normalized inclusion is an isometry onto $E_{r,j}$.

The dimensions $d_j$ are positive and independent of $r$. In fact $d_j=\binom Bj-\binom B{j-1}$. To check this, note that the projectors onto the $r+1$ mutually orthogonal spaces are invariant under all permutations. The space of invariant endomorphisms has dimension $r+1$, one per intersection size. The projectors span it and their sum must be the identity. Take dimensions and subtract consecutive levels.

## 4. Positive matrices from the transform

Let $W(u)=\binom qu\binom{B-q}{w-u}$. The squared sum of all entries of the intersection matrix in Section 3 is $\binom Bq\sum_u W(u)L(u)^2$. On the other hand its restrictions to the common levels are the identified isometries times $(b_q/b_w)\sum Z_j(u)L(u)$. There are no other terms. For $j>q$, a $q$-set cannot split every pair, so the map vanishes there. The squared sum of entries is therefore

$$
 \sum_{j=0}^q d_j\left(\frac{b_q}{b_w}\sum_{u=0}^q Z_j(u)L(u)\right)^2.
$$

In particular the square matrix with entries

$$
 R_{ju}=\sqrt{\frac{d_j}{\binom Bq}}\frac{b_q}{b_w}\frac{Z_j(u)}{\sqrt{W(u)}}
$$

is orthogonal. Equivalently, normalize each row $Z_j(u)/\sqrt{W(u)}$ to Euclidean length one.

### Applying it to the three copies

For each $j$ retain labels $x$ with $m+x\ge j$. Define a real symmetric matrix by its upper triangle

$$
 T_j(x,z)=\sum_{u=0}^q R_{ju}\,\sigma_D A_D .
$$

Here $D,q,w$ depend on the two labels as in Section 2. Every $T_j$ is positive semidefinite. In fact, use the same $j$ ordered pairs to form $g_x=\sum_S h_q(S)G_x(S)/b_q$ at each label. Its real Gram matrix has entry $(b_q/b_w)\sum_u Z_j(u)L_{xz}(u)$. Since

$$
 M(D)=\frac{(N!)^3\binom Bq W(u)}{B!\,m!\,x!(t-x)!\,z!(t-z)!},
$$

$T_j$ is this Gram matrix scaled on each label by $1/\sqrt{x!(t-x)!}$, and as a whole by $\sqrt{d_j(N!)^3/(B!m!)}$.

If $2x=t$, complementation gives $G_x(S^c)=G_x(S)$. Exchanging the contracted blocks costs $(-1)^x$, while the shuffle costs $(-1)^{q^2}$, the same sign. Since $h_q(S^c)=(-1)^j h_q(S)$, we omit this zero row and column when $j$ is odd.

## 5. Centering at determinants

For $j\ne m$, use the whole matrix $T_j$ on the retained labels. At $j=m$ use instead the matrix on positive labels with entries

$$
 T_m(x,z)-T_m(x,0)-T_m(0,z)+T_m(0,0).
$$

These matrices, denoted by $B_{tj}$, are positive semidefinite by restriction or congruence. A matrix of order zero imposes no test. We show that all $B_{tj}$ vanish on $A^*$.

### What the slots look like

Take the determinant of the first $N$ orbitals, with entries $\pm 1/\sqrt{N!}$ on permutations. Fix the length-$B$ word and $L$. In a nonzero term of $F_x$, $I$ is the complement of $U$ within the occupied orbitals and $J$ that of $V$. Thus $I$ and $J$ overlap precisely in the $m$ letters of $L$. There are $m$ repeated pairs and $t$ singleton letters in the length-$B$ word.

At this coordinate the function $S\mapsto G_x(S)$ is a common signed constant times

$$
 x!(t-x)!\ h_{m+x}(S),
$$

using the $m$ repeated pairs. Indeed the two occurrences of each repeated letter must be split, and exchanging them reverses the sign. The other $x$ selected letters are exactly $U$, with the rest giving $V$. Internal orders contribute $x!(t-x)!$ equal terms.

For the sign, list each repeated pair consecutively in the order of $L$, followed by the singletons. Select the second occurrence in each pair. Put $y=t-x$. The three determinant signs for the words $ULV,VLU,UVL$ multiply to the sign sorting the singletons as $V,U$, up to a factor independent of $x$. The shuffle gives this same sign times $(-1)^{\binom m2+my}$. Including $(-1)^{xt}$ leaves a sign independent of $x$, because $m+t=N$ is even. Reordering the original positions also costs a common sign.

Consequently $g_x$ vanishes at other levels. At $j=m$ the inner product with a fixed normalized pair function contributes a factor $\sqrt{\binom tx}$ times an $x$-independent scalar by the isometry of Section 3. After the label scaling in Section 4 the remaining factor is $\sqrt{x!(t-x)!\binom tx}=\sqrt{t!}$. The vectors are identical at every label. Their differences vanish, as claimed.

## 6. How much error can the tests absorb?

Put $V=A-A^*$, so $V_{D_0}=0$, $V_{D_1}=1-f_1$ and $V_{D_k}=(-1)^k(f_k-1)$. Use $V$ in place of $A$ in all linear maps. This leaves the matrices $B_{tj}$ unchanged. Set

$$
 E=\sum_{t,j}\operatorname{Tr} B_{tj}.
$$

Let $L\ge1$ be an integer such that $R_{m,m}\ge 1/L$ whenever $x=0$. These are last-column entries since then $q=m$. They are positive and the programs check this bound using the rounded entries. We claim that every coordinate used in the proof satisfies

$$
 |V_D|\le 4(L+1)^3 E.
$$

Here and below an omitted row of the original $T_j$ arising from complementation is understood as zero.

### Solving for the missing row

Fix $t,x,z$. For $j\ne m$, the sum over $j$ of $|T_j(x,z)|$ is at most $E$. This follows from $|B_{ab}|\le(B_{aa}+B_{bb})/2$ for a positive matrix. Inverting the orthogonal transform therefore gives

$$
 |\sigma_D V_D-R_{m,u}T_m(x,z)|\le E
$$

for each $u$. When $x=z=0,\ t=0$, use $u=m$ to obtain $|T_m(0,0)|\le LE$ from $V_{D_0}=0$. This bounds all $|V_{D_s}|$ by $(1+L)E$.

For $x=z=0$ and any $t$, the last coordinate is $D_t$ up to permutations. Thus $|T_m(0,0)|\le L(2+L)E$, and all coordinates on these rows are bounded by $(1+L)^2 E$.

For $x=0<z$, take $u=m$. Swapping the last two columns gives the symmetric table with off-diagonal entries $0,z,m$. This is already covered by $x=z=0$ at a different total, for instance $t'=z$ and $u'=N-z-m$ after permuting the three positions. Hence $|T_m(0,z)|\le L(1+(1+L)^2)E$.

For $0<x\le z$, undo the differencing in Section 5. This costs at most $E$ plus the two cross bounds and the $00$ bound. Adding another $E$ for the inverse transform gives the claimed estimate.

## 7. What the integer verifier proves

Each record supplies positive integers $S,\mu,\eta$ and the upper triangles of symmetric integer matrices $H_{tj}$ in the order of the tests. The two programs check

$$
 H_{tj}\succ\mu I,\qquad
 \eta/S\ge 1/16.
$$

The first check uses leading principal determinants of order at most three. For the second check the program compares integers. Consider $\sum_{t,j}\operatorname{Tr}(H_{tj} B_{tj})/S$. It is at least $\mu E/S$.

### Converting to table coefficients

Expand the trace, counting off-diagonal entries twice and undoing the differencing. For each resulting integer multiplier $y$ on $T_j(x,z)$, replace every $S R_{ju}$ by its truncation toward zero. Each of the $q+1$ terms incurs at most $|y|$ units of coefficient error at scale $S^2$. The programs use integer square roots of quotients to make the truncation exact.

From the rounded sum subtract the desired linear functional at the same scale,

$$
 S^2(1-f_k)-\eta S(1-f_1)
 =-(-1)^k S^2 V_{D_k}-\eta S V_{D_1}.
$$

Collect terms by table up to the symmetries of Section 1. Discard the coefficient at $D_0$. Let $e$ be the sum of the absolute remaining coefficients plus the total error allowance. The decisive integer comparison is

$$
 4(L+1)^3 e < \mu S.
$$

By Section 6 the absolute error in the functional after dividing by $S^2$ is at most $4(L+1)^3 eE/S^2$. This is covered by the lower bound $\mu E/S$, including when $E=0$. Thus $1-f_k\ge (\eta/S)(1-f_1)$.

### Endpoints and equality

For a unit orbital the expected occupation is $N$ times its expectation against $\rho_1$ and is at most one by antisymmetry. Thus $f_1\le 1$, with equality only when $N\rho_1$ is a projection of rank $N$. There is then no occupation outside its range, whose $N$th exterior power has dimension one. The state is a determinant. This also proves the theorem for $k=1$ directly. For a separable space, truncate to finite orbital subspaces tending to the identity and renormalize. Norm convergence gives trace-norm convergence of the marginals and hence convergence of their purities.

## 8. From even to odd particle counts

Now let $n=2k+1$. Write $P_s(v)$ for marginal purity without normalizing $v$, so $P_0(v)=\|v\|^4$. For a unit state $\psi$ on $n$ slots let $P_s=P_s(\psi)$ and $f_s=\binom ns P_s$. Complementary purities are equal by the equality of the nonzero spectra of the two Gram matrices of a flattening.

### A fourth moment on one orbital

Write $v_i$ for the array obtained by fixing the last letter of $\psi$ to $i$. Take $v=\sum z_i v_i$. Let $\mathcal E$ sum over two sets of samples. Average over independent uniform fourth roots of unity for the $z_i$, then **add** the sum over all coordinate vectors $z=e_i$. These weights are positive and need not sum to one. We have

$$
 \mathcal E\, z_i\bar z_j\bar z_a z_b
 =\delta_{ij}\delta_{ab}+\delta_{ia}\delta_{jb}.
$$

Indeed phase averaging retains the two possible pairings and counts a full diagonal only once. The coordinate vectors supply its second copy.

For any $0\le s<n$, this gives

$$
 \mathcal E P_s(v)=P_s+P_{s+1}.
$$

To see this, write $A_i$ for the matrix of $v_i$ with rows indexed by the first $s$ letters. Expanding the squared Hilbert–Schmidt norm of $\sum_{ij}z_i\bar z_j A_i A_j^*$ gives the squared norm of $\sum_i A_i A_i^*$ plus $\sum_{ij}\|A_i A_j^*\|_{\rm HS}^2$. The latter is the squared norm of $\sum_i A_i^* A_i$. It equals $P_{n-1-s}=P_{s+1}$ by antisymmetry and complementation.

### Transferring the bound

Suppose the even result holds with constant $\alpha$ at $2k$ in the same orbital dimension. For every $v$, by homogeneity,

$$
 \binom{2k}k P_k(v)\le (1-\alpha)P_0(v)+2k\alpha P_1(v).
$$

Apply $\mathcal E$. The left side becomes $2\binom{2k}k P_k$. The right side becomes $(1-\alpha)(1+P_1)+(n-1)\alpha(P_1+P_2)$. Rearranging gives

$$
 (n+1)(1-f_k)\ge [1+(n-2)\alpha](1-f_1)+2\alpha(1-f_2).
$$

At $\alpha=0$ this already transfers the purity bound with strictness off determinants. The [Lean proof](../lean/Middle.lean) verifies the implication for arbitrary $k$. At $\alpha=1/16$ use $f_2\le1$ by [1, Theorem 1.3] for $n\ge5$, and by complementation for $n=3$. Since $1+(n-2)\alpha\ge(n+1)\alpha$, the same stability constant transfers. The equality argument and limiting argument in Section 7 still apply.

## 9. Two ways to check the certificates

The [main program](verify.py) needs only the standard library of Python 3.10 or later. The [second program](independent.py) uses python-flint. Run both with assertions enabled from this directory.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
python3 -I verify.py data/*.json.gz
python3 independent.py data/*.json.gz
~~~

Check the [recorded results](checks.txt). The programs read ordinary gzip-compressed JSON. In each record $t$ increases, then $j$, then the column of the upper triangle, then its row. The order within a matrix is by increasing label. No numerical solver is needed for verification. See the [optional search method](Search.md) to generate new weights.

### Two different transforms

The second program multiplies polynomials as in Section 3 and uses the dimension formula of Section 4. The main program normalizes each row and obtains $Z$ by starting at $Z_j(q)=\binom{B-q-j}{w-q}$ and descending in $u$. Write $a_u=(q-u)(w-u)$ and $b_u=u(B-q-w+u)$. Then

$$
 a_{u-1}Z_j(u-1)=(a_u+b_u-j(B+1-j))Z_j(u)-b_{u+1}Z_j(u+1)
$$

with $Z_j(q+1)=0$. To see this, on $w$-subsets exchange one member with a nonmember. The sum over these neighbours acts on $h_w$ by $(w-j)(B-w-j)-j$. Swapping unpaired positions preserves the sign, flipping a split pair reverses it, and at a nonsplit pair the sum cancels. For fixed $S$, an exchange increases or decreases the intersection size in $a_u$ or $b_u$ ways, respectively. Sum the eigenvector equation over the sets of each size to get the recurrence.

### Context and attribution

[1] Wren Aquila, [Sharp Entropy Bounds for Fermionic Reduced Density Matrices](https://hexagonmath.org/2612.05730), Section 8. See also the [formal reduction](https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean) by @mrjohnson27 and the [earlier range proof](../Ranges.md) for the contributions of @retiredrats. The new ingredient here is the simultaneous positive matrix for different splits of a fixed contraction length.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Proof, code and data are offered under Apache 2.0.
