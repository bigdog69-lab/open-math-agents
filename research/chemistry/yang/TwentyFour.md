# Yang’s bound for all cuts in 24 orbitals

For $N=2n$ fermions in $24$ orbitals let $\Lambda_K$ be the largest possible eigenvalue of the $K$-particle density matrix with trace $\binom{2n}K$. Write $r=\min(K,2n-K)=2j+e$, $e\in\{0,1\}$. Then

$$
\boxed{\displaystyle\Lambda_K=\frac{\binom{n-e}j\binom{12-n+j}j}{\binom{12-e}j}.}
$$

The case completed here is $N=20$ and $r=5$. We obtain $\Lambda_5=216/55$. A four-slot polynomial lets us use a comparison with the already established $r=9$ case at the same particle count. The argument is for arbitrary complex states. A bound for pure states extends to mixtures by linearity of the density matrix and convexity of its largest eigenvalue.

This is a computer-assisted proof offered for independent review. The arithmetic is checked over the integers. It has not been formalized in Lean. [The general question](https://lefttosolve.com/chemistry/p/yang-maximal-eigenvalue-k-electron-density-matrix) remains open.

## Coverage and prerequisites

* For $N\le12$ use [Kuprel’s theorems](https://github.com/Kuprel/oqm-b26/tree/a217db4d8600002361676c1fa807b57dbf223470). The same reference covers the two-hole case $N=22$. At $N=24$ the state space is one-dimensional and every cut has value one.
* For $N=14,16,18$ use [the earlier three-slot proofs](README.md#cases-checked-directly) and [the six additional cases](Mixing.md). In particular those proofs are independent of this calculation.
* For $N=20$ the [7 and 13](linked/13-7-24.json.gz) and [9 and 11](linked/11-9-24.json.gz) splits give $56/11$ and $63/11$ by [Mixing.md](Mixing.md). The second of these is used below. For $r\le4$ use [D. Gallardo Loya, Theorems 1.2–1.5](https://github.com/DGallardoL/yang-conjecture/blob/d466d89e772fe32de65916fec4bd70261febaaca/paper/yang.pdf) and the elementary one-particle bound. The result for $r=5$ below completes the odd cuts. For $r=6,8,10$ use the consecutive-degree inequality $\Lambda_r\le 20(4+r)\Lambda_{r-1}/(24r)$, which gives the stated values as upper bounds. The paired construction gives equality, as in [Sections 1 and 6 of the first note](README.md#1-from-a-cut-to-a-wedge).

We use the color polynomials, complement substitution and positive tests of [Kuprel](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md). The scalar comparison below is a form of [his self-transfer argument](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/lean/SelfTransfer.lean). We give a direct proof using only a first derivative. The new data are a four-slot certificate for the remaining cut and an independent verifier.

## 1. The maximizing pair

Let $V=\mathbb C^{24}$. Maximizing the reduced eigenvalue at the 5 and 15 split amounts to maximizing the squared wedge norm of two unit forms of these degrees, by [the cut formula](README.md#1-from-a-cut-to-a-wedge). Equivalently, maximize the squared absolute volume of a product of three unit forms of degrees $5,15,4$. For any two fixed forms the optimal third form is the normalized conjugate Hodge dual of their wedge when it is nonzero. Thus the same maximum is

$$
F=\max_{\|y\|=\|z\|=1}\|y\wedge z\|^2,
\qquad y\in\bigwedge^5 V,\quad z\in\bigwedge^4 V .
$$

Fix a maximizing pair. The paired state gives $F\ge Y=216/55$. Each of the two normal operators given by wedging with one factor and then taking the adjoint has the other factor as an eigenvector with eigenvalue $F$. This follows from maximizing a Rayleigh quotient with one input fixed.

## 2. Four slots and two ways to merge

For forms $u_0,\ldots,u_{s-1}$ in labeled copies of $V$ let $P_{u_0,\ldots,u_{s-1}}(M)$ be the matrix coefficient of $\Lambda(M\otimes I_V)$ on their exterior product, as in [Section 2](README.md#2-the-three-slot-polynomial-and-its-symmetries). The $s$ slots are numbered from zero. Work throughout with the real parts of the coefficients.

The certificate uses $B=P_{y,y,y,z}$. Its exponent tables have row and column sums $(5,5,5,4)$. Permutations of the first three rows or the first three columns act by their signs since $y$ has odd degree. Transposition preserves real parts. There are 483 free table entries after these symmetries. No independence of the actual state coefficients is needed.

Write $M$ for a three by three matrix. Use either ordering $(y,y,w,v)$ of the last two forms, so $(w,v)=(y,z)$ or $(z,y)$. Let $B'$ denote $B$ in that order, permuting both rows and columns. Define

$$
G_w(M)=B'(\operatorname{diag}(M,1)),\qquad
H_w(M)=B'(\operatorname{diag}(M,1)J),\qquad
J=\operatorname{diag}\left(I_2,\begin{pmatrix}1&1\\1&1\end{pmatrix}\right).
$$

Then

$$
G_w=P_{y,y,w},\qquad H_w=F G_w.
$$

The first follows by leaving $v$ fixed. For the second, the last two slots of $J$ first merge by exterior multiplication and then split by its adjoint. Contract the last output against $v$ since the next map leaves it unchanged. This acts on $w$ by the normal operator of $u\mapsto u\wedge v$, giving $Fw$. Swapping the order of the two forms makes no change to the eigenvalue.

On exponent tables, $G_w$ keeps only an untouched final slot and deletes it. For $H_w$ require that the final row has zero in columns 0 and 1. Delete that row and add the last column into column 2. This follows directly by multiplying the two matrices in the definition of $H_w$. The identities imply that the real coefficients of $H_w$ are invariant under transpose and that $H_y$ changes sign under swapping rows 1 and 2. These linear equations have rank 19 after the signed symmetries of $B$.

A separate operation merges the last two slots on **both** sides of $B$. Replace each entry of $M$ by copies indexed by its preimages under $(0,1,2,3)\mapsto(0,1,2,2)$. The resulting polynomial is $P_{y,y,y\wedge z}$. Its tables add the last two rows as well as the last two columns. Complement the last slot to get $W=P_{y,y,\star(y\wedge z)}$ with degrees $(5,5,15)$. The slot has squared norm $F$. No division by $F$ occurs here.

## 3. Two scalar inequalities

The certificate uses a strictly positive weight on $F-Y$. The quantity $F$ is obtained by leaving slots 0 and 2 of $B$ untouched and merging 1 and 3 on both sides. The constant one is the coefficient of the diagonal table.

For the second inequality let $a_i$ be contraction by the $i$-th basis vector. Define

$$
L=\sum_i\|(a_i y)\wedge y\|^2,\qquad
R=\sum_i\|(a_i y)\wedge y\wedge z\|^2 .
$$

The degrees of $(a_i y)\wedge y$ and $z$ are 9 and 4. Their sharp squared wedge constant is $63/11$ by volume duality with the 9 and 11 split proved in [Mixing.md](Mixing.md). Consequently $(63/11)L-R\ge0$. This use of another cut has no circular dependence on the 5 and 15 split.

To read $L$ from $B$, leave the last two slots untouched. To read $R$, leave only slot 2 untouched. In the remaining slots, take the coefficient of $t$ at the all-ones matrix with $t$ added at entry $(0,0)$. Indeed this matrix is the Gram matrix of the map that sends all active slots to one common slot and sends the first also to an orthogonal extra slot with amplitude $\sqrt t$. The term of first order in the squared norm sends exactly one particle of that input to the extra slot. Resolving this particle in the orbital basis gives the sums above. Thus the weight on each selected table is simply $T_{00}$.

## 4. Positive tests

Use the Fischer pairing and the complement rule of [Sections 3 and 4](README.md#3-complementing-one-slot), whose proofs apply unchanged to any number of slots. For the four-slot tests form the polynomial

$$
\Delta_\lambda(M)=\prod_{a=1}^4 \det(M_{1:a,1:a})^{\lambda_a-\lambda_{a+1}},
\qquad \lambda_1\ge\cdots\ge\lambda_4\ge\lambda_5=0 ,
$$

where the indicated minor uses the first $a$ rows and columns. This is a diagonal matrix coefficient in a tensor product of exterior powers. A word $u$ in ordered pairs $(i,j)$ specifies successive operators

$$
D^{\rm row}_{ij}=\sum_k M_{jk}\frac{\partial}{\partial M_{ik}} .
$$

A column word uses the transposed rule. For vectors specified by the words and a positive semidefinite Gram matrix $A$, the polynomial

$$
\sum_{u,v} A_{uv} D^{\rm row}_u D^{\rm col}_v \Delta_\lambda
$$

is a sum of diagonal matrix coefficients. To see this, expand the exterior tensors in a tensor basis. Each row derivative replaces one occurrence of $i$ by $j$ in the left word, summed over all possible positions. The column derivative makes exactly the same operation on the right word. Factorizing $A$ into a sum of outer products gives the claim. The Fischer pairing with any state polynomial is therefore nonnegative. The checker uses the sixteen variables themselves and checks the final degrees on both sides.

For three slots we use the determinant and symmetric-tensor kernels already described in [Section 4](README.md#4-positive-linear-functionals). Here are all the tests.

| JSON field | Polynomial tested | Tests |
|---|---|---:|
| `plain` | $B$ | 63 |
| `dual` | $B$ with $z$ complemented and moved to the first slot | 66 |
| `lowerpair` | $G_z$ | 31 |
| `liftpair` | $55H_z-216G_z$ | 64 |
| `lowersame` | $G_y$ | 12 |
| `liftsame` | $55H_y-216G_y$ | 35 |
| `w` | $W$ | 55 |

The lifted expressions are $55(F-Y)$ times the corresponding state polynomials, hence also have nonnegative pairings. For the complemented four-slot block, keep the three by three subtable $u$ on the $y$ slots. Setting the other entries to one loses no coefficient information because of the margins. The contribution of a table in $B$ to the complemented polynomial is

$$
(-1)^{15-|u|}\prod_{i,j<3}(M_{ij}-1)^{u_{ij}} .
$$

This follows by the complement substitution since the off-diagonal entries in the distinguished row sum to $15-|u|$. The weight of a subtable $k\le u$ is therefore multiplied by $(-1)^{15-|k|}\prod_{ij}\binom{u_{ij}}{k_{ij}}$. The checker implements these nine binomial transforms one index at a time.

## 5. Exact identity and reproduction

Each four-slot record contains $\lambda$, the words, a positive numerator and denominator, a matrix $V$ and the upper triangle of a symmetric matrix $Q$. Every leading principal minor of $Q$ is checked to be strictly positive. The Gram matrix is $V^\mathsf{T} Q V$ times the rational weight. Three-slot records have [the earlier format](README.md#4-positive-linear-functionals).

The checker rebuilds every test and adds the two scalar terms, obtaining one integer row on the 483 signed table variables after clearing denominators. The rank of the merge equations stays 19 when this row is appended. Thus we have the identity

$$
0=\sum_{\ell=1}^{326}\text{weighted positive test}_\ell
+\alpha(F-216/55)+\beta\big((63/11)L-R\big),\qquad
\alpha,\beta>0 .
$$

If $F>216/55$ the right hand side would be strictly positive. This proves the upper bound and hence equality.

The numerical search for the coefficients used semidefinite programming and rational correction. Reproduction needs only Python 3.10 or later, python-flint and assertions enabled. Run from this directory.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 mixed.py linked/11-9-24.json.gz
python3 fourcheck.py case24.json.gz
~~~

[Arithmetic data](case24.json.gz) · [Independent checker](fourcheck.py) · [Recorded results](four-checks.txt) · [Other 24-orbital checks](mixing-checks.txt)

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and certificate data are offered under Apache 2.0.
