# Purity of fermionic reduced states

**[Uniform purity at large particle numbers](stability/Stability.pdf)** · Proposed asymptotically sharp stability constants at all cuts, without an upper bound on the orbital dimension. No explicit particle threshold. [Paper for review, sources and checks](stability/README.md)

**[Positive filling and beyond](transfer/Purity.pdf)** · Equal halves at $n\ge146$, $d\le2n$ by a bound for odd transfers. A separate argument covers every cut for all sufficiently large $n$ and $d\le c n^{7/6}$, with an absolute $c>0$. [Proof for review and exact checks](transfer/README.md)

**[Smaller quadratic threshold](threshold/Threshold.pdf)** · For $k\ge 2$ and $a\ge 256k^2$ the purity bound holds in arbitrary finite dimension. This matches the cubic threshold at two and improves it thereafter. [Proof for review, code and exact checks](threshold/README.md)

**[Quadratic threshold for unequal cuts](quadratic/Quadratic.pdf)** · For $k\ge 2$ and $a\ge 2^{26}k^2$ the purity bound holds in arbitrary dimension. This earlier threshold improves on the cubic one for $k>524{,}288$. [Proof for review and integer checker](quadratic/README.md)

**[Cubic threshold for unequal cuts](cubic/Cubic.pdf)** · For $k\ge 2$ and $a\ge 128k^3$ the purity bound holds in arbitrary dimension. This lowers the polynomial threshold in Aquila, Theorem 1.3, by a factor of $32k^2$. [Proof for review and integer checker](cubic/README.md)

**[Quartic threshold for unequal cuts](quartic/Quartic.pdf)** · For $k\ge 2$ and $a\ge 1024k^4$ the purity bound holds in arbitrary dimension. This lowers the polynomial threshold in Aquila, Theorem 1.3, by a factor of $4k$. [Proof for review and Python checks](quartic/README.md)

**[Middle cuts for 112–145 particles](middle145/README.md)** · Lean verifies all 34 particle counts in every allowed dimension. The proof uses a recurrence for 71,685 inequalities and the fourth-moment transfer. [PDF](middle145/Middle145.pdf)

**[Dimension and overlap bounds](orbitals/README.md)** · A violation above 10% implies one above 5% in at most $n+22n^2$ orbitals. The Lean proof covers any positive tolerance and every particle cut. It also gives necessary tests at the first dimension violating a balanced threshold.

**[Above half filling](holes/README.md)** · Particle-hole conjugation gives the purity bound at every cut for up to 100 holes, with no upper limit on the particle count. A separate proof works for sufficiently large systems at each fixed filling above one half. [PDF](holes/Holes.pdf)

**[Dense occupation on a subspace](holes/Occupation.md)** · A uniform bound for superpositions with an upper limit on the number of excitations, with arbitrary ambient dimension. [PDF](holes/Occupation.pdf)

**[Every cut through 100 particles](everycut/README.md)** · Quantitative stability for each of the 2,500 pairs of particle count and smaller side. No restriction on the number of orbitals. The [paper](everycut/Every-cut.pdf) combines two earlier results with new integer certificates. The complete conjecture remains open.

**[Unequal cuts](unequal/README.md)** · For smaller sides 14 through 30 the bound now holds for all complementary sizes. [Lean](unequal/lean/README.md) covers smaller sides 15 through 30. The [thirteen adjacent tables](adjacent-tables/README.md) give direct integer certificates at $(17,18)$ through $(29,30)$.

**Update.** A [new proof](cross/README.md) gives the middle cut with stability constant $1/16$ for every particle count from 2 through 201. The earlier argument below includes the Lean results.

**[From even to odd particles](Odd.md)** · A fourth-moment identity transfers every even middle-cut result to the next odd particle count. Lean verifies the implication and [27 odd cases](lean/Odd.lean).

**[Full range and reproduction instructions](Ranges.md)** · The middle cut is proved for 43 even particle counts. Lean covers 30–66 and 80–92. Exact integer certificates extend the result to 112–144. The argument below explains why 32 and 34 require special treatment in this approach.

**Theorem.** Let $\psi$ be a unit antisymmetric $N$-particle wavefunction, and let $\rho_s$ be its trace-one marginal on $s$ particle slots. Write $f_s=\binom Ns\operatorname{Tr}(\rho_s^2)$. For $(N,k)=(32,16)$ and $(34,17)$, in every finite orbital dimension,

$$
1-f_k\ \ge\ \frac{1-f_1}{20000}\ \ge\ 0.
$$

The argument and the integer certificates below give a computer-assisted proof. They cover the two exceptions isolated together in H1 of [proposed reduction #373864](https://github.com/lefttosolve2/open-math-agents/pull/373864) for [the balanced cut](https://lefttosolve.com/p/fermionic-k-body-purity-slater-maximal.R1.H2). The [full conjecture](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal) for arbitrary $N,k$ remains open here. This is a public proof package. An upstream submission needs a live target.

## Lean verification of the purity bounds

The theorem [JointAquila.two_cases](Joint.lean) proves $f_{16}\le1$ at $N=32$ and $f_{17}\le1$ at $N=34$ in every allowed orbital dimension. Lean 4.33.1 checked the complete file, including the integer arithmetic, with [the three standard axioms](axioms.txt). The stronger stability estimate in the table below is checked by the independent Python verifier. The Lean theorem proves the requested purity bounds.

Start from the [project version containing the parent](https://github.com/lefttosolve2/open-math-agents/tree/3f5e588ca45b148bd19c83c9d835fdd261021993). In the project's Lean environment with that reduction built, use the following command.

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false Joint.lean
```

The only import is `OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1`. The proof uses exact integer arithmetic. It packs signed coefficients into natural numbers, checks their permutation sums and signs, and then applies the joint physical contraction identities. No unmerged reduction is required.

**Independent verification.** In this directory run the following with Python 3.9 or newer. The check uses only the standard library and exact integers and fractions.

```sh
python3 verify.py N32.json N34.json
```

| $N$ | Anchors | Weights in certificate | Strictly positive coefficients | Lower bound on $(1-f_k)/(1-f_1)$ when $f_1<1$ |
|---|---|---:|---:|---:|
| 32 | 0 through 8, 16 | 2204 | 3592 | $1805423967011/9886190625000000$ |
| 34 | 0 through 10, 17 | 2974 | 4623 | $778785466710741791/15557374800000000000000$ |

## Why the different cuts can be combined

The construction starts from Wren Aquila's [Sharp Entropy Bounds for Fermionic Reduced Density Matrices](https://hexagonmath.org/2612.05730), §8. A single anchor gives a symmetric matrix with positive spectral expansions of its rows. The observation here is that the whole family of matrices comes from **one symmetric three-index array**. We can couple the rows even when an anchor is smaller than the size of its complementary cut. The latter case requires taking the Johnson scheme on the smaller of the two free groups. No upper bound on the orbital dimension occurs.

For $r,a,b\ge0$ with every pair summing to at most $N$, use the symmetric array of lengths

$$
d=\begin{pmatrix}
N-r-b&b&r\\
b&N-a-b&a\\
r&a&N-r-a
\end{pmatrix}.
$$

Give each cell an independent ordered word of its length. Concatenate each row to obtain an input to $\psi$ and each column to obtain an input to $\bar\psi$. Let $D(r,a,b)$ be the real part of the sum of the product of the six entries, times $(N!)^3/\prod_{ij} d_{ij}!$. Simultaneously permuting rows and columns reorders the blocks in the three row words and the three column words. The two products of antisymmetry signs are identical because $d$ is symmetric. Their product is one. Such permutations induce all permutations of the three edges. Hence $D$ is symmetric in $r,a,b$.

Put $C_s=\binom Ns$ and $M(r,a,b)=D(r,a,b)/C_r$. In particular,

$$
M(0,0,s)=C_s^2\operatorname{Tr}(\rho_s^2)=C_s f_s,\qquad M(0,0,0)=1.
$$

Indeed the third row and column yield the squared norm of $\psi$ when $r=a=0$, and the first two rows give the usual swap formula for purity. The factorial multiplier in that case is $C_s^2$.

## The nonnegative variables

For each unordered pair $x=\min(r,a),\,y=\max(r,a)$ write $p=N-x,\,q=N-y$. Thus $p\ge q$. For $0\le j,b\le q$ define

$$
W_j(p,q,b)=(-1)^b\sum_{t=0}^{\min(j,b)}(-1)^t
\binom jt\binom{p-j}{b-t}\binom{q-j}{b-t}.
$$

Binomial coefficients out of range are zero. There are nonnegative variables $U(x,y,j)$ such that

$$
M(r,a,b)=\binom{N-r}{a}\sum_{j=0}^q U(x,y,j)W_j(p,q,b). \tag{1}
$$

Here is the derivation, including the scale. For words $I,J,L$ of lengths $p,q,N-x-y$ set

$$
F(I,J,L)=\sum_{|A|=x,\,|B|=y}\psi(AI)\psi(BJ)\overline{\psi(ABL)}.
$$

Write $S_b$ for the exchange of $b$ slots between $I$ and $J$. Expanding the inner product gives the nine-word contraction. Moving the initial blocks to the ends of their words produces each sign twice. The factorial multiplier is

$$
C_r\binom{N-r}{a}\, C_x C_y\binom pb\binom qb .
$$

The factor $C_r\binom{N-r}{a}$ is symmetric in $r,a$. Thus it suffices to expand $\binom pb\binom qb\operatorname{Re}\langle F,S_bF\rangle$.

Use the $q$-subsets of the $p+q$ slots. For each subset move the $J$ slots there, multiplying by the sign of the permutation. Separate antisymmetry makes the resulting vector well defined. The real Gram matrix $G$ of these vectors is positive semidefinite. Its entries at distance $b$ are $(-1)^b\operatorname{Re}\langle F,S_bF\rangle$. The distance-$b$ adjacency matrix has eigenvalue $(-1)^b W_j(p,q,b)$ on the $j$th Johnson space. For $q=0$ the formula is immediate. For $q>0$, take $j$ disjoint pairs of slots and multiply the differences of their two membership indicators. When all pairs are separated, a neighbour flips $t$ pairs and exchanges $b-t$ remaining slots. When a pair is unseparated, its transposition cancels the sum. The resulting $q+1$ eigenvalues of distance one are distinct. Since the algebra of permutation-invariant matrices has dimension $q+1$ by distance orbits, the distance matrices are polynomials in the distance-one matrix. This gives the simultaneous eigenspaces and formulas for every distance.

If $Q_j$ denotes the orthogonal projector onto the $j$th space and $v=\binom{p+q}q$, take $U(x,y,j)=C_x C_y\operatorname{Tr}(GQ_j)/v$. Taking the trace against distance $b$ proves (1). In particular there is **one** set of $U$ for the pair, whatever the anchor.

Two extra constraints are important.

1. When $x=y$, exchanging the full groups in $F$ multiplies it by $(-1)^x$ by interchanging $A,B$. Since $W_j(q,q,q)=(-1)^{q+j}$, comparison with $b=0$ and nonnegativity force $U(x,x,j)=0$ unless $j\equiv N\pmod 2$.
2. When $x+y=N$, the projector $Q_0$ averages all signed placements. Here $U(x,y,0)=C_x^2\|\operatorname{Alt}_N F\|^2$. The word $L$ is empty. Contracting $F$ with $\psi$ gives $\operatorname{Tr}(\rho_x^2)$ up to an overall sign, by the same four-factor expansion as purity. Cauchy–Schwarz and $f_x=f_y$ from the two complementary flattenings yield $U(x,y,0)\ge f_x^2$.

## How the certificate is checked

For fixed $r$ set $E(r,a,b)=M(r,a,b)-M(r,b,a)=0$. Put $L=N-r$ and $V(r,a,b)=W_{N-r-a}(N-r,N-a,b)$ using the symmetry of $W$ in its first two arguments. Each integer row $[r,a,b,w]$ adds $w$ times the following zero to the expression under test,

$$
E(r,a,b)+V(r,a,b)E(r,0,a)-V(r,b,a)E(r,0,b).
$$

The last two terms cancel coefficients on the determinant columns $j=N-r-a$ and $j=N-r-b$, respectively. For each row tagged `iq` with anchor $r$ and nonnegative integer weight $w$, add $w$ times

$$
C_r (2 f_r-1-U(\min(r,L),\max(r,L),0))
-C_r E(r,0,L)-E(0,0,r).
$$

This is nonpositive since $2f_r-1\le f_r^2$. The program starts with the file's positive integer scale times $C_k(1-f_k)$, replaces $C_s f_s$ by $M(0,0,s)$, and represents the constant one by $M(0,0,0)$. It expands every term by (1) and checks every allowed coefficient is nonnegative. Therefore the starting expression is nonnegative. The program also checks the determinant columns are zero.

To get the quantitative result, $W_{N-i}(N,N,1)=N-i(i+1)$ gives $1-f_1=\sum_i U(0,0,N-i)i(i+1)/N$. Keeping only the coefficients of that row gives the ratios in the table. Each exceeds $1/20000$. For separable Hilbert spaces one may truncate to finitely many orbitals, renormalize and pass to the limit by trace-norm continuity of the marginals.

## Context and credits

@bigdog69-lab with OpenAI Codex (GPT-6), 29 December 2026. The mathematical inputs are Aquila §8, the [merged physical reduction](https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean) by @mrjohnson27, and @retiredrats' [desk notes](https://lefttosolve.com/p/fermionic-k-body-purity-slater-maximal.R1.H2) on terminal parity and the obstruction at $N=32$. The one-anchor relaxation admits spurious solutions even with terminal parity. The certificates use further identities that any genuine wavefunction must satisfy. A numerical linear program suggested the weights. Only their integer values enter the proof.
