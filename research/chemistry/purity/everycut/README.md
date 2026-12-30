# Purity at every cut through 100 fermions

[Read the proof](Every-cut.pdf) · [Integer checks](checks.txt) · [Check a full range](allcuts.py) · [Earlier results](../README.md)

**Theorem for review.** Let $2\le n\le 100$. Let $\psi$ be a unit antisymmetric state of $n$ fermions. For $1\le s<n$, set $f_s=\binom ns\operatorname{Tr}(\rho_s^2)$, where $\rho_s$ is the trace-one marginal on $s$ particle slots. Put $k=\min(s,n-s)$ and $t=\sqrt{k/n}$. Then

$$
\boxed{\displaystyle 1-f_s\ \ge\ \frac{k t}{1000+k t}\,(1-f_1)\ \ge\ 0.}
$$

Consequently a Slater determinant maximizes the purity at every cut and only a determinant attains the maximum. There is no upper limit on the number of orbitals.

A Slater determinant fills $n$ orthogonal orbitals once each. The estimate measures how much the purity must drop when some orbitals have fractional occupation. In particular, a near maximum at any one cut forces the one-particle marginal to be near its own maximum.

## How the cases fit together

A single estimate now covers **2500 choices** of particle count and smaller side. Complementary cuts have identical nonzero spectra by the singular values of a flattening. We use five disjoint groups.

| Argument | Choices |
|:--|--:|
| Single orbital, $k=1$ | 99 |
| Balanced or adjacent, $k\ge 2$ and $n-2k\le1$ | 97 |
| Earlier uniform theorem, $14\le k\le25$ and $n-2k\ge2$ | 720 |
| Individual matrix certificates in this release | 1416 |
| Individual three-copy Gram certificates in this release | 168 |

For the last two groups we use Wren Aquila's construction [1] in two ways. Sections 1–7 extend our [three-copy Gram test](../cross/README.md) to unequal cuts of either parity. Section 8 combines the [matrix method](../unequal/README.md) with the other groups to obtain stability. Section 9 describes the checks. This is a computer-assisted proof for the stated range. The [full question](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal) asks about all particle counts.

## 1. Three copies of a state

For the Gram argument write $N=n$ and fix $2\le k\le \lfloor N/2\rfloor$. Start with finitely many orbitals. Write $\psi$ for the antisymmetric array in an orthonormal basis, with squared moduli summing to one over all ordered words of length $N$. A table $D$ is a $3\times 3$ matrix of nonnegative integers with all row and column sums $N$. Put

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

Transposing $D$ conjugates the sum and preserves $c(D)$. Exchanging adjacent rows $i,j$ changes the product on the columns by the sign with exponent $\sum_a D_{ia}D_{ja}$. The crossing count changes modulo two by $N^2-\sum_a D_{ia}D_{ja}$. The combined sign is $(-1)^N$. Thus row and column permutations $\pi,\tau$ multiply $A_D$ by $(\operatorname{sgn}\pi\,\operatorname{sgn}\tau)^N$. An odd product of signs fixing a table at odd $N$ forces its coordinate to vanish. The checks keep track of this orientation.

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

For each $q$-subset $S$ of the same $B$ positions, form a vector $G_x(S)$ indexed by a length-$B$ word and a length-$m$ word $L$. Take $I$ from positions outside $S$ and $J$ from $S$, both in increasing order. Multiply $F_x$ by $(-1)^{xm}$ and by the sign of the shuffle listing the complement of $S$ before $S$.

### The cross terms

Choose $x\le z$ in $X_t$. Let $w=m+z$ and $T$ be a $w$-subset. Write $u=|S\cap T|$, $a=q-u$, $b=w-u$. The real inner product of $G_x(S)$ and $G_z(T)$ depends only on $u$ and is

$$
 L_{xz}(u)=\sigma_D\,A_D/\sqrt{M(D)},\qquad
 \sigma_D=(-1)^{c(D)+ab+(x+z)m},
$$
$$
 D=\begin{pmatrix}
 t-x-z+u & b & x\\
 a & u & t-x\\
 z & t-z & m
 \end{pmatrix}.
$$

To see this, put the four groups of slots in the order outside both, in $T$ only, in $S$ only, in both. A common permutation changes both signed vectors by the same sign and reindexes coordinates. The two shuffles now differ by interchanging blocks of sizes $a,b$. Moving the contracted words to the ends in the first two rows adds sign exponent $x(N-x)+(t-x)(N-t+x)$, congruent to $t(N-1)$ modulo two. The corresponding column moves give the same parity. They cancel, leaving the displayed table and sign.

## 3. An orthogonal transform across subset sizes

Choose $j$ disjoint ordered pairs of positions in $[B]$. For any $j\le r\le B/2$ define $h_r$ on $r$-subsets by multiplying the differences of the two membership indicators over those pairs. The empty product is one. Exactly one member of each pair must be chosen for a nonzero value. Hence

$$
 b_r^2:=\|h_r\|^2=2^j\binom{B-2j}{r-j}.
$$

Write $E_{r,j}$ for the span over all choices of pairs. The subspaces for distinct $j$ are orthogonal. A membership monomial of degree below $j$ misses at least one pair and is invariant under its transposition, while $h_r$ changes sign.

For $q\le w\le B/2$, take a real matrix with entry $L(u)$ at $(S,T)$ for $u=|S\cap T|$. Its action on $h_w$ gives the corresponding $h_q$ times the scalar $\sum_u Z_j(u)L(u)$, where

$$
 Z_j(u)=[X^u]\,(X-1)^j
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

$T_j$ is the Gram matrix scaled per label by $1/\sqrt{x!(t-x)!}$, then by $\sqrt{d_j(N!)^3/(B!m!)}$.

If $2x=t$, complementation gives $G_x(S^c)=(-1)^N G_x(S)$. Exchanging the contracted blocks costs $(-1)^x$, while the shuffle costs $(-1)^{q^2}$. Here $x+q=N$. Since $h_q(S^c)=(-1)^j h_q(S)$, we omit this zero row and column when $j\not\equiv N\pmod 2$.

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

For the sign, list each repeated pair consecutively in the order of $L$, followed by the singletons. Select the second occurrence in each pair. Put $y=t-x$. The three determinant signs for the words $ULV,VLU,UVL$ multiply to the sign sorting the singletons as $V,U$, up to a factor independent of $x$. The shuffle gives this same sign times $(-1)^{\binom m2+my}$. Including $(-1)^{xm}$ leaves a sign independent of $x$, because $my+xm=mt$. Reordering the original positions also costs a common sign.

Consequently $g_x$ vanishes at other levels. At $j=m$ the inner product with a fixed normalized pair function contributes a factor $\sqrt{\binom tx}$ times an $x$-independent scalar by the isometry of Section 3. After the label scaling in Section 4 the remaining factor is $\sqrt{x!(t-x)!\binom tx}=\sqrt{t!}$. The vectors are identical at every label. Their differences vanish, as claimed.

## 6. How much error can the tests absorb?

Put $V=A-A^*$, so $V_{D_0}=0$, $V_{D_1}=1-f_1$ and $V_{D_k}=(-1)^k(f_k-1)$. Use $V$ in place of $A$ in all linear maps. This leaves the matrices $B_{tj}$ unchanged. Set

$$
 E=\sum_{t,j}\operatorname{Tr} B_{tj}.
$$

Let $L\ge1$ be an integer such that $R_{m,m}\ge 1/L$ whenever $x=0$. These are last-column entries since then $q=m$. For $j=m$ no row disappears by complementation, since $2x=t$ implies $m=N-t$ has the parity of $N$. They are positive and the programs check this bound using the rounded entries. We claim that every coordinate used in the proof satisfies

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

Collect terms by table using the signed symmetries of Section 1. Discard the coefficient at $D_0$. Let $e$ be the sum of the absolute remaining coefficients plus the total error allowance. The decisive integer comparison is

$$
 4(L+1)^3 e < \mu S.
$$

By Section 6 the absolute error in the functional after dividing by $S^2$ is at most $4(L+1)^3 eE/S^2$. This is covered by the lower bound $\mu E/S$, including when $E=0$. Thus $1-f_k\ge (\eta/S)(1-f_1)$.

### Endpoints and equality

For a unit orbital the expected occupation is $N$ times its expectation against $\rho_1$ and is at most one by antisymmetry. Thus $f_1\le 1$, with equality only when $N\rho_1$ is a projection of rank $N$. There is then no occupation outside its range, whose $N$th exterior power has dimension one. The state is a determinant. This also proves the theorem for $k=1$ directly. For a separable space, truncate to finite orbital subspaces tending to the identity and renormalize. Norm convergence gives trace-norm convergence of the marginals and hence convergence of their purities.

## 8. Completing the proof

First prove $f_k\le1$ for all states in the table. The one-orbital case follows from Pauli exclusion as in Section 7. If $n-2k\in\{0,1\}$, use the middle-cut theorem for $2\le n\le201$ [2]. For $14\le k\le25$, the unequal-cut theorem [3] already covers every complementary size. Section 7 applies to all the individual Gram certificates.

### Individual matrix cases

Write $a=n-k$ and $C=\binom nk$. We use the notation of [3, Sections 1–2]. By [1, Section 8], with $P=C f_k$, there are nonnegative numbers $u_{ci}$, $0\le c,i\le k$, such that $M$ is symmetric and

$$
\begin{aligned}
 M_{cb}&=\sum_i u_{ci} V_{ci}(b),\qquad M_{00}=P,\quad u_{kk}\ge P^2/C,\\
 V_{ci}(b)&=\sum_{j=0}^b(-1)^j\binom ij\binom{a-c+i}j\binom{k-i}{b-j}.
\end{aligned}
$$

Each individual matrix certificate is a positive number $D$ and a skew-symmetric $L$ satisfying

$$
 D({\bf1}_{c=0}-{\bf1}_{c=i=k})+\sum_b L_{cb}V_{ci}(b)
 \ \ge\ {\bf1}_{c=0}\, D\,i(a+i+1)/1000 .
$$

Multiplying by $u_{ci}$ and summing cancels the term involving $L$. We obtain

$$
 C f_k(1-f_k)\ge\frac1{1000}\sum_i i(a+i+1)u_{0i}
 =\frac1{1000}(kP-M_{01})\ge0 .
$$

This proves the unstrengthened inequality everywhere, prior to any use of a smaller particle count.

### Stability

In a matrix case the purity bound at $(k-1,a)$ is now available for every state of $n-1$ particles, since $k\ge2$ and $a\ge k+2$. Sections 3–4 of [3] use only this bound and the one at $(k,a)$ to derive $kP-M_{01}\ge tk C(f_k-f_1)$. Their orbital calculation uses $t=\sqrt{k/n}$. Hence $1-f_k\ge tk(f_k-f_1)/1000$, as required.

The Gram and middle tests give the stronger coefficient $1/16$ because $15 kt\le 15 n/(2\sqrt2)\le1000$ in our range. At $k=1$ the desired coefficient is at most one. The uniform unequal-cut theorem already has the stated coefficient. Equality follows from the one-orbital case.

## 9. Verification and scope

Keep the sibling folders [cross](../cross/README.md) and [unequal](../unequal/README.md) with this folder. The new cases can be checked from this directory using Python 3.10 or newer. Install python-flint for the second run. Keep assertions enabled.

~~~
python3 -I allcuts.py standard
python3 allcuts.py flint
~~~

The programs enumerate every $n,k$ in the range. They use the earlier theorems [2–3] in their stated ranges. Those earlier certificates have their own checks in the linked folders. For all remaining entries both programs consume the data exactly once and reject missing or extra records.

### What to look for

The final line of each log lists the total and the five group counts. In points.json.gz, each record uses the format in Section 5 of [3], with constant polynomials. The two runs check the residual inequalities with Python integers and with FLINT using the two checkers from [3]. For the Gram certificates in the gram directory, the independent checker constructs the subset transform from its binomial formula. The standard checker uses a recurrence as in [2, Section 9].

The main program normalizes each row and obtains $Z$ by starting at $Z_j(q)=\binom{B-q-j}{w-q}$ and descending in $u$. Write $a_u=(q-u)(w-u)$ and $b_u=u(B-q-w+u)$. Then

$$
 a_{u-1}Z_j(u-1)=(a_u+b_u-j(B+1-j))Z_j(u)-b_{u+1}Z_j(u+1)
$$

with $Z_j(q+1)=0$. To see this, on $w$-subsets exchange one member with a nonmember. The sum over these neighbours acts on $h_w$ by $(w-j)(B-w-j)-j$. Swapping unpaired positions preserves the sign, flipping a split pair reverses it, and at a nonsplit pair the sum cancels. For fixed $S$, an exchange increases or decreases the intersection size in $a_u$ or $b_u$ ways, respectively. Sum the eigenvector equation over the sets of each size to get the recurrence.

Proof search and the small determinant sign check are optional. The search uses numerical linear algebra, and the checkers use only exact integer comparisons. The full table is a computer-assisted mathematical proof. Lean verification covers the earlier ranges described in [2] and [3].

### References

[1] Wren Aquila, [Sharp Entropy Bounds for Fermionic Reduced Density Matrices](https://hexagonmath.org/2612.05730), Section 8. See the [project's Lean reduction](https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean).

[2] [Purity at the middle cut for 2 to 201 fermions](../cross/README.md).

[3] [Fermionic purity when the smaller side has 14 to 25 particles](../unequal/README.md).

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Proof, code and data are offered under Apache 2.0.
