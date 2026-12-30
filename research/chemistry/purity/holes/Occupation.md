# Marginal purity with a densely occupied subspace

[Read the proof](Occupation.pdf) · [Companion note on holes](README.md) · [Left to Solve](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

**Theorem for review.** Fix $0<\delta\le1$. For all sufficiently large $n$ depending only on $\delta$, let $\psi$ be a unit $n$-fermion state in any finite orbital dimension $d$. Suppose there is an $m$-dimensional subspace $E$ in which every occupation measurement gives at least $(m+\delta n)/2$ particles. Then for every proper particle cut,

$$
\boxed{\displaystyle \binom nk\operatorname{Tr}(\rho_k^2)\le1 .}
$$

Here $\rho_k$ has trace one. Equality at any proper cut holds exactly for a Slater determinant.

## Why this matters

A subspace can be densely occupied even when the entire system is very dilute. The theorem has **no upper bound on the ambient dimension**. The assumption concerns the support of the occupation distribution. A condition on its mean alone would be weaker.

* Take $m=n$. One can superpose arbitrary configurations with up to $\alpha n$ excitations from a reference determinant for any fixed $\alpha<1/2$. Use $\delta=1-2\alpha$.
* Take $E$ to be all the orbitals. This recovers the fixed-filling assertion of the [companion note](README.md) by a different proof.
* At **fixed** occupation $p$ of $E$, a nonasymptotic result also holds whenever $0\le n+m-2p\le100$ and $2p\ge m$. For $m=n$ this allows any one fixed excitation count through 50.

The proof groups particle and hole transfers *before* taking absolute values. The resulting binomial has a smaller top index than one gets by first replacing all contraction multiplicities by upper bounds. This gives exponential decay whenever the least allowed occupation exceeds half the dimension of $E$ by a fixed fraction of $n$.

**Scope.** The proof below is mathematical, outside Lean. It uses Wren Aquila's estimates [1] and, only for the explicit range through 100, the earlier integer certificates [2]. The unrestricted conjecture remains open.

## 1. A change of vacuum

For a normalized $N$-particle state $x$ let $\Gamma_s(x)=\binom Ns\rho_s(x)$, $f_s(x)=\binom Ns\operatorname{Tr}\rho_s(x)^2$, and

$$
F_x(t)=\sum_s\binom Ns t^s(1-t)^{N-s}f_s(x).
$$

Use $\Gamma_0=1$, with $\Gamma_s=0$ beyond $N$. In a determinant basis $\Gamma_s$ is the Gram matrix of all length-$s$ contractions. For the transfer $T=\sum_i a_i^*\otimes a_i$ write $T^{[r]}=T^r/r!$. Normal ordering [1, §4] gives

$$
\|T^{[r]}(x\otimes x)\|^2
 =\sum_s(-1)^s\binom{N-s}{r-s}\operatorname{Tr}\Gamma_s(x)^2
 =(-1)^r[t^r]F_x(t).                                      \tag{1}
$$

Use zero binomials for infeasible choices. Terms with a zero marginal are omitted. The identity also holds for $r>N$, with both sides zero.

### Two classes of modes

Use a basis adapted to $E$. Toggle the modes of $E$ in both copies, i.e. apply the product of $a_i+a_i^*$ over them. Unitarity and the canonical anticommutation relations turn $T$ into

$$
P+H,\qquad
P=\sum_{i\notin E} a_i^*\otimes a_i,\qquad
H=\sum_{i\in E} a_i\otimes a_i^* .
$$

The factors from conjugating a given mode have the same sign on both copies, so cancel. In the new basis there are ordinary particles outside $E$ and holes inside it. The two transfers commute with each other and each other's adjoints.

An original sector with $u$ particles outside $E$ now has $u$ ordinary particles and $u+b$ holes, where $b=m-n$ may be negative. Write $N_u=2u+b$ for its new particle number. For two sectors $u,v$, set

$$
w=u+v+b=(N_u+N_v)/2.
$$

If the original state obeys the support assumption, $N_u=n+m-2(n-u)\le(1-\delta)n$, and the same upper bound holds for $w$.

## 2. Summing exactly over the two transfers

Let $x,y$ be unit vectors in the transformed sectors $u,v$. There are $v$ ordinary donor particles in the second copy and $u+b$ donor holes in the first. For a split $a+c=r$, let $G^x_{j,l}$ be the block of $\Gamma_{j+l}(x)$ on the subsets with $j$ ordinary particles and $l$ holes. Define $G^y$ in the same way.

Applying [1, Lemma 4.1] separately to the two mode sets, reversing the roles of the copies for holes, gives

$$
\begin{aligned}
\|P^{[a]}H^{[c]}(x\otimes y)\|^2
  =\sum_{j,l}(-1)^{j+l}
   \binom{v-j}{a-j}\binom{u+b-l}{c-l}
        \operatorname{Tr}(G^x_{j,l}G^y_{j,l}).
\end{aligned}                                                   \tag{2}
$$

Indeed, each contraction with $j$ ordinary and $l$ hole indices leaves the displayed donor counts. If the residual ordinary indices are $A,B$ and hole indices $C,D$, the first expectation is that of $a_B^* a_A a_C^* a_D$ in the two distinct mode sets. Moving the $j$ annihilators past $2l$ operators costs no sign. This gives the Gram entry with labels $(A,D),(B,C)$, and the other copy gives the reversed entry. This is [1, (7.4)] with general donor counts.

For fixed $u,v$ the terms with different $a$ are orthogonal by their outside counts. Sum (2) over $a+c=r$. Vandermonde's identity gives $\binom{w-j-l}{r-j-l}$. For each $s=j+l$ the marginal is block diagonal in $j$, since different counts leave orthogonal residual sectors. Thus

$$
\boxed{\displaystyle
\|(P+H)^{[r]}(x\otimes y)\|^2
=\sum_{s=0}^r(-1)^s\binom{w-s}{r-s}
       \operatorname{Tr}\big(\Gamma_s(x)\Gamma_s(y)\big).}       \tag{3}
$$

Both sides vanish for $r>w$. Keeping $w-s$ in (3) is the step that controls the range of occupations.

### The fixed-occupation case

If $\psi$ has a fixed occupation $p$ on $E$, take $x=y$ equal to its transform. Equations (1) and (3) give $F_\psi=F_x$ with $N_u=w=n+m-2p$. For $w\le n$, degree elevation gives (1) of the companion note with $w$ in place of $h$. Its finite-hole proof now applies verbatim, including stability (2) there for $2\le w\le100$. The choice $w=0$ or $1$ forces a determinant by the first derivative at zero.

## 3. A transfer estimate for a superposition

For $1\le r\le w$ set $t=r/(2w)$. Uniformly in $0\le s\le r$ we have

$$
\binom{w-s}{r-s}\ \lesssim\
         2^r\binom wr\, t^s(1-t)^{w-s}.                         \tag{4}
$$

All implied constants in this proof are absolute. Divide (4) through by its right side without the constant. The ratio is the mass of $\operatorname{Bin}(r,1/2)$ at $s$ divided by that of $\operatorname{Bin}(w,t)$. For $w=r$ it is one. Otherwise the sign of the successive change is the sign of $r-2s$. At $\lceil r/2\rceil$ the numerator is $O(r^{-1/2})$ and the denominator is at least a constant times $r^{-1/2}$ by Stirling's bounds. The two means are $r/2$ and the latter variance is between $r/4$ and $r/2$. This is the comparison used in [1, §5].

In (3) use (4) and Hilbert–Schmidt Cauchy–Schwarz. The weights $t^s(1-t)^{w-s}$ are geometric means of those for $N_u$ and $N_v$. Consequently

$$
\|(P+H)^{[r]}(x\otimes y)\|^2
 \lesssim 2^r\binom wr\sqrt{F_x(t)F_y(t)}\le 2^r\binom wr,
$$

using [1, Lemma 4.2] and $F_{\rm vacuum}=1$.

Write $\Phi=\psi\otimes\psi$ in the original coordinates and put

$$
W_r(X)=\frac{\|T^{[r]}X\|^2}{2^r\binom nr}\qquad(1\le r\le n).
$$

For a superposition, first apply Cauchy–Schwarz to the $r+1$ splits $a+c=r$. At a fixed split, distinct sector pairs remain orthogonal because their output outside counts are $(u+a,v-a)$. The sum of squared norms therefore averages (3) over $u,v$ with the products of the sector probabilities. Since $\binom wr/\binom nr\le(w/n)^r$ for $w\le n$, we obtain

$$
\boxed{\displaystyle W_r(\Phi)\lesssim(r+1)e^{-\delta r}.}       \tag{5}
$$

Taking $E$ empty, with one sector and only one split, gives $W_r(\Phi)\lesssim1$ for any state. This last assertion also follows from [1, §5].

## 4. A uniform margin near a determinant

Put $Z=1-f_1(\psi)$. We will need the decay in (5) with a factor of $Z$. This is important because a sequence of states with $Z\to0$ could otherwise escape the estimate.

Use the decomposition of [1, (7.2) and (7.9)] in the **original** coordinates. It uses the leading natural orbitals, which can differ from $E$. It writes $\Phi=\Lambda+q(\chi\otimes\chi)$ with $\chi$ unit, $q\lesssim Z$ and $W_r(\Lambda)\lesssim Z(r+1)^3(3/4)^r$. No support hypothesis is needed for this input. Thus

$$
W_r(\Phi)\lesssim Z(r+1)^3(3/4)^r+Z^2.
$$

Combine with (5). Use $\min(a+b,c)\le a+\min(b,c)$, with $\min(Z^2,c)\le Z\min(1,\sqrt c)$ since $0\le Z\le1$. This gives

$$
W_r(\Phi)\lesssim Z\big((r+1)^3(3/4)^r
         +\min(1,\sqrt{r+1}\,e^{-\delta r/2})\big).
$$

Set $R=(1+\log(1/\delta))/\delta\ge1$. It follows that

$$
\boxed{\displaystyle
\sum_{r=1}^n r^\beta W_r(\Phi)\lesssim Z R^{1+\beta}
\qquad(\beta=-1/4,\ 2).}                                     \tag{6}
$$

Indeed up to $8R$ use the bound one on the minimum. Beyond $8R$ the minimum is $O(e^{-\delta r/4})$, since $\sqrt{r+1}e^{-\delta r/4}\lesssim\delta^{-1/2} e^{-\delta r/8}$ and $\delta^{-1/2}e^{-\delta R}\le1$. The remaining sums are bounded by geometric decay or integral comparison.

The rest of the proof uses (6) as its only input about the occupation distribution. This separates the subspace condition from the estimates on the coefficients of $F_\psi$.

## 5. Translating the two transfer moments

We recall the spectral notation of [1, §§4–5]. With $\lambda_i=i(i+1)$, let $w_i$ be the squared norm of the projection of $\Phi$ onto the $\lambda_i$ eigenspace of $T^*T$. For $0\le i\le n$ put

$$
U_{ir}=\frac{\binom ir\binom{i+r}r}{2^r\binom nr},\quad
Q_i=\sum_{r=0}^n U_{ir},\quad
A_i=n\,\varphi(i/n),
$$

where $\varphi(x)=((1+x)\log(1+x)+(1-x)\log(1-x))/2$, using the continuous endpoint. By [1, (4.3), (5.1), (5.7)],

$$
W_r(\Phi)=\sum_i w_i U_{ir},\qquad
i^2/(2n)\le A_i\le i^2/n,\qquad Q_i\asymp e^{A_i}.
$$

Restrict attention to $I=\{i:i^2>n\}$. We claim

$$
\sum_{i\in I} w_i(1+A_i)^\beta e^{A_i}
\lesssim ZR^{1+\beta}\qquad(\beta=-1/4,\ 2).                  \tag{7}
$$

### Negative exponent

By [1, (5.10)], $\sum_{1\le r\le24A_i}U_{ir}\ge Q_i/6$ on $I$, omitting indices beyond $n$. Throughout this sum $r^{-1/4}$ is at least a constant times $(1+A_i)^{-1/4}$. Multiply by $w_i$, sum, and apply (6).

### Positive exponent

Here $1+A_i\le2\lambda_i/n$ on $I$. Directly from the binomials,

$$
(\lambda_i/n) U_{ir}
 = \frac{r(r+1)}n U_{ir}
    +\frac{2(r+1)(n-r)}n U_{i,r+1},
$$

where the last term vanishes at $r=n$. Sum from $r=0$ to $n$ and shift the second index. A resulting index $s$ has total coefficient at most $4s$. Applying the recurrence a second time costs at most another $4s$, since the preceding index is at most $s$. Thus $(\lambda_i/n)^2Q_i\le16\sum_{s=1}^n s^2 U_{is}$. Average and use (6), as in [1, the proof of Lemma 7.1].

## 6. Bounding a single purity

Take $1\le k\le n/2$, $t=k/n$, $\sigma=\sqrt{t(1-t)}$. Let $L_i$ be the Legendre polynomial normalized at one. By [1, (4.5)], $F_\psi(t)=\sum_i w_i L_i(1-2t)$ and $f_k(\psi)=\sum_i w_i R_i(n,k)$, where $R_i(n,k)$ is the coefficient of $\binom nk t^k(1-t)^{n-k}$ in that polynomial's degree-$n$ Bernstein expansion.

For $k$ above an absolute threshold and $i^2\le n$, the bound in [1, (5.5)] gives

$$
R_i(n,k)\le 1-\tfrac14(1-L_i(1-2t)).
$$

This majorant is nonnegative for every $i$, so extend its sum to all $i$ and add the absolute contribution from $I$. Lemma 4.2 of [1] gives $1-F_\psi(t)\ge Z/320$. It follows that

$$
f_k(\psi)\le 1-Z/1280+\sum_{i\in I} w_i |R_i(n,k)| .
$$

### Two parts of the tail

When $i/n\le\sigma/2$, equation (5.4) of [1] implies

$$
|R_i(n,k)|\lesssim (1+i\sigma)^{-1/2}e^{A_i}
   \lesssim k^{-1/4}(1+A_i)^{-1/4}e^{A_i}.
$$

Indeed $i\sigma\ge\sqrt{kA_i/2}$ and $A_i>1/2$ on $I$. Otherwise $A_i\ge i^2/(2n)>n\sigma^2/8\ge k/16$. Use [1, (5.3)] in this second region to get

$$
|R_i(n,k)|\lesssim\sqrt{k}\,e^{A_i}
 \lesssim k^{-3/2}(1+A_i)^2 e^{A_i}.
$$

The two bounds in (7) now yield, for an absolute $C$,

$$
f_k(\psi)\le 1-Z/1280
 +CZ\left((R^3/k)^{1/4}+R^3/k^{3/2}\right).                 \tag{8}
$$

This is a pointwise estimate at the original particle count. No averaging over adjacent cuts remains.

## 7. Consequences and checks

Since $R\ge1$, take an absolute $K$ large enough that $k\ge K R^3$ ensures the threshold in Section 6 and $C(K^{-1/4}+K^{-3/2})\le1/2560$. By (8),

$$
\boxed{\displaystyle 1-f_k(\psi)\ge Z/2560
\qquad\text{if}\qquad k\ge K
  \left(\frac{1+\log(1/\delta)}{\delta}\right)^3 .}
$$

For a smaller cut use [1, Theorem 1.3]. In fact $n\ge8192 K^5 R^{15}$ and $k<KR^3$ imply $4096 k^5\le n/2\le n-k$. This proves the theorem for all cuts by complementation. We make no practical numerical claim for this asymptotic threshold.

The one-body occupation eigenvalues lie in $[0,1]$ and sum to $n$, so $Z=0$ forces a single determinant. A determinant has the asserted purity by its equal Schmidt coefficients. The equality case at small cuts is part of [1, Theorem 1.3].

### Testing the identities

The following tests use standard Python 3.10 or later and integer arithmetic. Run them from this directory. They are checks of the conventions in the finite identities, independent of the proof of the limiting estimate.

* [test_sectors.py](test_sectors.py) moves the two classes of modes directly with their fermionic signs and compares to normal ordering. It checks 6,443 transfer norms and 4,095 grouped identities for 913 sector pairs. This includes positive, zero and negative values of $m-n$.
* [test_fixed.py](test_fixed.py) uses [test_holes.py](test_holes.py) to compute both marginal families directly for 507 complex integer states with fixed occupations. All 3,292 instances of the degree-elevation identity agree.

### Sources and scope

[1] Wren Aquila, [Sharp entropy bounds for fermionic reduced density matrices](https://hexagonmath.org/2612.05730v1), Hexagon 2612.05730v1, December 2026. We use Theorem 1.3, the transfer and coefficient estimates of §§4–5 and the few-excitation estimates of §7.

[2] @bigdog69-lab with OpenAI Codex, [Purity at every cut through 100 fermions](../everycut/README.md), December 2026. Only the fixed-occupation assertion through 100 transformed particles uses this computation.

[3] [Fermionic marginal purity above half filling](README.md) gives the full-complement identity, with a shorter proof for global high filling and a stronger dependence on the filling in that case.
