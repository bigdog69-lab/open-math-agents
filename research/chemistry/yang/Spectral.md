# Two contraction spectra for the odd Yang cuts

This note explains the exact identities in [sector](sector) and the checker [spectral.py](spectral.py). The [first note](README.md) defines the Fischer tests and the complement substitution. [Mixing.md](Mixing.md) explains the stationary equations and vanishing degree terms. We use the three-colour method of [Kuprel](https://github.com/Kuprel/oqm-b26/blob/a217db4d8600002361676c1fa807b57dbf223470/proofs/COLOR.md) and the contraction and comparison arguments of [Zirun Nie, version 6.0](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex). This is a mathematical proof with exact arithmetic certificates. No numerical semidefinite program is used for verification.

## 1. The quantity to bound

Fix even dimension $d$ and odd $p\le q$ with $p+q\le d$. Write $D(p,q;d)$ for the maximum squared norm of the exterior product of unit forms $x,y$ of these degrees. Write $Y(p,q;d)$ for the proposed value, attained by the paired construction of the first note. If $p=2a+1$, $q=2b+1$, $d=p+q+2c$, it is

$$
Y(p,q;d)=\binom{a+b}a\binom{a+c}a\big/\binom{a+b+c}a.
$$

Choose a maximizing pair and put $F=D(p,q;d)$ and $Y=Y(p,q;d)$. The degree vector of the colour polynomial $P$ of $(x,x,y)$ is $(p,p,q)$. Use the moments $g_{i,k},h_{i,k}$ from [Mixing.md](Mixing.md#the-two-identities-at-a-maximum). In particular $g_{i,0}=1$ and $h_{i,k}=F g_{i,k}$. We will find new nonnegative linear combinations of the $g$'s, allowing signed coefficients in the original coordinates.

Let $L_f$ denote left exterior multiplication by $f$, and $a_I=L_{e_I}^*$ for an increasing list of basis indices. Put $z=x$ for $i=1$ and $z=y$ for $i=2$. On two tensor factors, with the second conjugated, set

$$
C=\sum_j a_j\otimes\overline{a_j},\qquad
g_{i,k}=\left\|\frac{C^k}{k!}(x\otimes\bar z)\right\|^2
       =\sum_{|J|=p-k}\|L_{a_J x}^* z\|^2 .
$$

Indeed $C^k/k!$ sums simultaneous contractions over $k$-subsets. Its norm square is the sum of $\langle a_I x,a_H x\rangle\,\overline{\langle a_I z,a_H z\rangle}$ over $I,H$ of size $k$. This is the trace pairing of the two $k$-particle densities, precisely the exchange of $k$ particles in $g_{i,k}$ with the permutation sign cancelled. For the last expression, the vectors $a_Jx$ form a decomposition of the first density into rank-one summands, by the signed cut matrix of $x$.

## 2. Positive spectral weights

Write $n=\deg z$ and $e=d-p-n\ge0$. In bidegree $(p,n)$ the annihilation and creation relations give

$$
[C,C^*]=(d-p-n)I.
$$

The different orbital terms commute since two fermionic signs cancel. The commutator at one orbital is the identity minus the two occupancy projections. Decompose the space orthogonally into $\ker C$ and the range of $C^*$ from the preceding bidegree. Iteration yields orthogonal summands $(C^*)^j\ker C$ from bidegrees $(p-j,n-j)$. To see orthogonality and the norms, take $u$ in the kernel at that bidegree. Then

$$
 C(C^*)^j u=j(e+j+1)(C^*)^{j-1}u .
$$

This follows by commuting $C$ through the $j$ raising operators. The summands have distinct eigenvalues $j(e+j+1)$ for $C^*C$. Applying $C^k$ preserves their orthogonality after dropping the summands with $j<k$. If $m_j$ is the squared norm of the projection of $x\otimes\bar z$ onto summand $j$, repeated use of this equality gives

$$
 g_{i,k}=\sum_{j=k}^{\min(p,n)}
       \binom jk\binom{e+j+k}k m_j,\qquad m_j\ge0,\qquad\sum_j m_j=1.
$$

The upper triangular change of coordinates has nonzero diagonal $\binom{e+2j}j$. The checker uses exact back substitution to express the masses in the $g$ coordinates.

A second spectrum comes from replacing $z$ by its conjugate Hodge dual $\star z$ and $n$ by $d-n$. In our applications $n\ge p$, so the new excess is again nonnegative. The moments transform as

$$
 \widetilde g_{i,k}=\sum_{j=0}^k(-1)^j\binom{p-j}{k-j}g_{i,j}.
$$

In the two-colour complement substitution, the matrix with rows $(1,1),(-t,1)$ becomes the matrix with rows $(1+t,1),(t,1)$. The ordinary exchange coefficients give $\sum_j(-1)^j g_{i,j}t^j(1+t)^{p-j}$, as required. This argument uses the complement only for the $g$'s. We apply the same *linear transformation* to $h-Yg$ because that vector equals $(F-Y)g$ at a maximum.

For each entry $[i,j,c,a,b]$ in the field `ladder`, give mass $j$ of this spectrum weight $a/b>0$, using the complemented spectrum for $c=1$. The field `mix` gives positive weights for ordinary moments. Their weighted sum $S$ is strictly positive because the checker requires a positive weight at an ordinary zeroth moment or positive weights at every index of at least one complete spectrum.

## 3. Vanishing coefficients at a maximum

For these odd degrees $x\wedge x=0$. Thus $L_x$ from degree $q$ kills $x\wedge u$ for every form $u$ of degree $q-p$. Its normal operator has $y$ as eigenvector for $F>0$. Consequently $y\perp x\wedge u$ for every such $u$, or $L_x^* y=0$. In a table with $T_{02}=p$ or $T_{12}=p$ an entire copy of $x$ pairs against the $y$ slot. This gives zero. To see the factorization, split the source $y$ according to its three destinations and contract its indicated degree-$p$ component with $x$. The remaining factors are the corresponding split of $L_x^*y$ up to a shuffle sign fixed by the degrees. Transposing gives the other two vanishing conditions $T_{20}=p$ or $T_{21}=p$. These are the only full-slot coefficients omitted by the checker. The separate degree relations in [Mixing.md](Mixing.md#extra-linear-equations-from-dimension) hold without maximality.

## 4. Three additional comparisons

Some certificates also use comparisons between cuts, following Nie. Their prerequisites are stated in the results note. Keep **the same ambient dimension** throughout and put $l=q-p+1$. Define

$$
T=g_{2,p-1}=\sum_i\|L_{a_i x}^* y\|^2,\quad
V=\sum_i\|(a_i x)\wedge x\|^2,\quad
Z=\sum_i\|x\wedge L_{a_i x}^* y\|^2 .
$$

The formulas used by the checker are

$$
V=\sum_{k=0}^p(-1)^k(p-k)g_{1,k},
\qquad Z=\sum_{T_{00}=1,\ T_{01}=T_{10}=0} P_T .
$$

Here a subscripted $T$ denotes an exponent table. For completeness we give the details of both formulas.

For a degree-$b$ form $f$, normal ordering gives

$$
L_f^* L_f=\sum_J(-1)^{b-|J|} L_{a_Jf}L_{a_Jf}^*.
$$

For two basis monomials in the polarized identity, move their common indices to the front and use $a_i L_{e_i}=1-L_{e_i}a_i$ on them. Choosing the scalar on $J$ and reordering all remaining operators gives sign $(-1)^{(b-|J|)^2}$. This proves the formula by sesquilinearity. Apply it to $f=a_i x$ and test against $x$. Each contraction of $p-k$ indices of $x$ is counted $p-k$ times, according to which was removed first. This gives $V$ by Section 1.

To check $Z$, complement the last slot, replacing $y$ by $\star y$. In $P_2$ take the matrix of ones with entries $11$ and $00$ changed to $0$ and $1+s$. It factors as $B^*\operatorname{diag}(s,-1,1)B$, with columns $e_0+e_2,e_1+e_2,e_2$ for $B$. Put $u_i=(a_i x)\wedge\star y$. Splitting the first copy to keep one particle, and the second to keep the list $J$, shows that the linear coefficient in $s$ is

$$
\sum_{i,J}(-1)^{|J|}\|(a_Jx)\wedge u_i\|^2
=(-1)^p\sum_i\|L_x^* u_i\|^2=-Z.
$$

For the first equality expand each squared norm by normal ordering. A final contracted set $H$ has multiplier $(-1)^{p-|H|}\sum_{J\subset H}(-1)^{|J|}$, so only $H=\varnothing$ survives. The last equality is the Hodge identity interchanging contraction and multiplication, up to unit signs. On the other hand, the [complement substitution](README.md#3-complementing-one-slot) gives upper block $\operatorname{diag}(s,-1)$ and a minus sign on both off-diagonal entries of row 2. Exactly the indicated tables contribute. Their sign is $(-1)^{T_{11}+T_{20}+T_{21}}=(-1)^{2p-1}=-1$. This proves the coefficient rule for $Z$.

We always have

$$
 F T\le D(2p-1,l;d)V,\qquad Z\le D(p,l;d)T .
$$

The second estimate follows by applying the wedge bound to each degree-$l$ contraction. For the first, let $w=\star(x\wedge y)/\sqrt F$. Then $x\wedge w$ agrees with $\sqrt F\,\star y$ up to sign by $L_x^*L_x y=Fy$. Thus $\sum_i\|(a_i x)\wedge x\wedge w\|^2=F T$. Wedge duality gives $D(2p-1,d-p-q;d)=D(2p-1,l;d)$ since both are squared maxima of the same trilinear volume pairing on three unit forms. Applying it to the summands proves the estimate.

Here is how the labels in the data enter the certificate.

| Label | Linear expression evaluated at a maximum | Prerequisite |
|---|---|---|
| V | $Y(2p-1,l;d)V-h_{2,p-1}$ | The sharp bound at $(2p-1,l;d)$ |
| Z | $Y(p,l;d)T-Z$ | The sharp bound at $(p,l;d)$ |
| W | $Y(2p-1,l;d)\sum_k(-1)^k(p-k)h_{1,k}-Yh_{2,p-1}$ | $q=2p-1$ |

In the W row, $l=p$ and $D(2p-1,l;d)=F$ by exchange. Hence $V\ge T$ by the first estimate. The displayed expression becomes $YF(V-T)\ge0$, with **no prior sharp bound at the cut being proved**.

## 5. The exact contradiction

For each record, [spectral.py](spectral.py) checks a rational coefficient identity on real parts after the two signed slot exchanges and transposition. All listed Fischer tests are nonnegative by the [Gram argument](README.md). The checker verifies positive definiteness of each small rational Gram factor by all leading principal minors before applying the listed vectors. Complemented tests are pulled back to the original coefficients. The allowed degree relations, full-slot vanishing and comparisons are as above. On a maximizing pair the verified identity therefore reads

$$
 0=\sum_{\ell}\mathrm{FischerTest}_\ell(P)+(F-Y)S
   +\sum_{\nu}\beta_\nu\,\mathrm{Comparison}_\nu
   +\sum_u b_u\operatorname{Re}L_u(P),
 \qquad \beta_\nu>0 .
$$

The last sum vanishes. Since $S>0$, assuming $F>Y$ is impossible. The paired example proves equality.

## 6. A shorter exact expansion

Each Gram entry uses a power of $D=\det A$, an ordinary kernel $K_A(s,v)$ and a cofactor kernel $K_C(r,u)$ with $C$ the cofactor matrix of $A$. Here $K_A$ is the sum of products over bijections between lists with the specified multiplicities. Until the end of this section $C,D$ refer only to these matrix operations. The following identity is useful even for tests that are not harmonic.

$$
\sum_{i=0}^2 K_A(s+e_i,v)K_C(r+e_i,u)
 = D\sum_{j:v_j u_j>0}v_j u_j K_A(s,v-e_j)K_C(r,u-e_j).
$$

Expand both kernels along their distinguished row, then use $\sum_i A_{ij} C_{ik}=D\delta_{jk}$. The multiplicities $v_j u_j$ count the choices of a partner on the other side. The column version follows by transposition.

[tracekernels.py](tracekernels.py) solves this identity for the term with $i=2$ whenever the two row counts share an occurrence of 2. It does the same on the column side. The integer $\min(s_2,r_2)+\min(v_2,u_2)$ of the term being replaced strictly decreases at each replacement. The end result has neither repetition. All multiplicities and integer signs are retained. Interchanging left and right is harmless since [the underlying routine](blockrange.py) uses the average with the transpose. For example the first complemented channel at $(11,11;32)$ shrinks from 31,327 terms to 1,782. Both expansions multiply the kernel coefficients by the same factorials and use the same final pullback to $P$.

Run the checker with `--direct` to bypass this transformation entirely. The final arithmetic check is independent of how the matrices were found. Both routes share the same Gram and symmetry checks.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
