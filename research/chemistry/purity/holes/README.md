# Fermionic marginal purity above half filling

[Read the proof as a PDF](Holes.pdf) · [Exact checks of the identity](test_holes.py) · [The general question](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

**Theorem for review.** Let $\psi$ be a unit vector in $\bigwedge^n\mathbb C^d$, $2\le n\le d$. For a proper cut let $k$ be the smaller number of particles on the two sides. Write $\rho_k$ for the trace-one marginal on $k$ slots. Then

$$
\binom nk\operatorname{Tr}(\rho_k^2)\le 1
$$

holds at **every** cut in either of these regimes.

* There are at most 100 holes, meaning $d-n\le 100$.
* For any fixed $\epsilon>0$, we have $d\le(2-\epsilon)n$ and $n$ is sufficiently large depending on $\epsilon$.

In both cases equality at any proper cut characterizes a Slater determinant. In the second regime one can allow $d$ as large as $2n-Cn^{14/15}$ for an absolute constant $C$ and all sufficiently large $n$.

**Related theorem.** [Dense occupancy on a subspace](Occupation.md) is enough. This works even when the ambient orbital dimension is unbounded. [Read the second PDF](Occupation.pdf).

## Why holes help

A hole is one orbital left over after $n$ fermions occupy distinct orbitals in a basis configuration. A superposition can have fractional occupation in every orbital. The number $h=d-n$ makes sense even then.

Particle-hole conjugation turns the purity at one cut into a weighted average over cuts of a smaller state. This gives two different proofs. The first uses the [earlier exact certificates](../everycut/README.md) through 100 particles. The second uses estimates from [Wren Aquila's paper](https://hexagonmath.org/2612.05730v1) to prove a result for unbounded particle and hole numbers. The second proof is independent of the certificates.

The second argument gives a quantitative estimate even when $d/n$ tends to two. In particular **the middle cut** is covered for $2n-d\ge C' n^{2/3}$ for a sufficiently large absolute $C'$.

**Scope.** This is a mathematical proof for independent review. The general conjecture has no restriction on $d$. This note does not settle it and has not been checked in Lean.

## 1. An exact identity

For an $m$-particle unit state $x$, put

$$
f_j(x)=\binom mj\operatorname{Tr}\rho_j(x)^2,\qquad
Z_x=1-f_1(x),\qquad
F_x(t)=\sum_{j=0}^m\binom mj t^j(1-t)^{m-j} f_j(x).
$$

Use $f_0=f_m=1$, with $Z_x$ needed only for $m>0$. Complementary cuts have the same purity by the singular values of a matrix flattening.

Let $a_i$ be the annihilation operators for an orthonormal basis of the $d$ orbitals on the full fermion Fock space. Write

$$
U=(a_1+a_1^*)\cdots(a_d+a_d^*),\quad y=U\psi,\quad
T=\sum_{i=1}^d a_i^*\otimes a_i .
$$

Each factor is a self-adjoint unitary and toggles occupation of its orbital. Consequently $y$ is a unit $h$-particle state. Conjugating $a_i$ by the factor for $i$ exchanges $a_i$ with $a_i^*$. Every other factor changes the sign. Thus $U a_i U^*=(-1)^{d-1}a_i^*$, and $U\otimes U$ conjugates $T$ to $T^*$. Swapping the two copies also conjugates $T$ to $T^*$ and fixes a tensor square. It follows that

$$
\|T^r(y\otimes y)\|=\|T^r(\psi\otimes\psi)\| \quad(r\ge 0).
$$

By the normal ordering identity in [1, §4, equations (4.1)–(4.3)],

$$
\begin{aligned}
\|T^r(x\otimes x)/r!\|^2
&=\sum_{j=0}^r(-1)^j\binom{m-j}{r-j}\binom mj f_j(x)\\
&=(-1)^r[t^r]F_x(t) \qquad(0\le r\le m).
\end{aligned}
$$

The first equality uses $\Gamma_j=\binom mj\rho_j$ and $\operatorname{Tr}\Gamma_j^2=\binom mj f_j$. For $r>m$ both the transfer and the coefficient are zero. This proves

$$
\boxed{F_\psi=F_y}.
$$

In particular the derivatives at zero give $nZ_\psi=hZ_y$ for $h>0$. This relation also follows by complementing the natural occupation numbers.

## 2. From one cut to a random cut

Assume $h\le n$. Raise the degree of the expansion of $F_y$ by multiplying by $(t+(1-t))^{n-h}$. Coefficient comparison in the degree-$n$ Bernstein basis gives

$$
\boxed{\displaystyle f_k(\psi)=\mathbb E f_J(y),\qquad
\Pr(J=j)=\frac{\binom hj\binom{n-h}{k-j}}{\binom nk}.} \tag{1}
$$

The basis is independent, as seen by dividing by $(1-t)^n$ and using $t/(1-t)$ as variable. The law counts marked positions in a uniform $k$-subset of $n$ positions with $h$ marked. If necessary we can first adjoin orbitals of zero occupation. This changes $h$ and $y$ but leaves $\psi$'s marginal spectra unchanged except for added zeros.

### At most 100 holes

If $h>n$ and $h\le100$, apply [2] directly since $n<100$. For the rest of this section take $h\le n$. When $h=0$ or $1$ every pure state is a determinant. For $h=1$ this also follows from $Z_y=0$ and the derivative identity. Suppose $2\le h\le100$. By [2], with $s=\min(j,h-j)$,

$$
1-f_j(y)\ \ge\ \frac{s^{3/2}}{1000\sqrt h+s^{3/2}}\,Z_y
\ \ge\ \frac{j(h-j)}{(h-1)\,1050\sqrt h}\,Z_y .
$$

The endpoints give zero on both sides. Otherwise $s^{3/2}\ge s$, $j(h-j)\le s(h-1)$ and $s^{3/2}\le 50\sqrt h$. Counting ordered pairs of distinct marked positions, one chosen and one left out, gives

$$
\mathbb E[J(h-J)]=\frac{h(h-1)k(n-k)}{n(n-1)}.
$$

Substituting into (1) gives the explicit estimate

$$
\boxed{\displaystyle 1-f_k(\psi)\ \ge\
     \frac{k(n-k)}{1050(n-1)\sqrt h}\, Z_\psi .} \tag{2}
$$

For a pure fermionic state $Z_\psi\ge0$, and $Z_\psi=0$ exactly for determinants. Indeed the eigenvalues of $n\rho_1$ lie in $[0,1]$ by the occupation projections. Their sum is $n$. A zero deficit forces all of them to be zero or one, leaving only one possible occupied set.

## 3. A bound for unbounded hole numbers

Suppose $\lceil n/2\rceil\le h<n$, with $h$ increased to $\lceil n/2\rceil$ by empty orbitals if needed. Set

$$
\eta=1-h/n,\qquad S=k\eta^3 .
$$

We claim there is an absolute $K$ such that for every $1\le k\le n/2$ with $S\ge K$,

$$
\boxed{\displaystyle 1-f_k(\psi)\ \ge\ Z_\psi/10240 .} \tag{3}
$$

### The three estimates used

We specify the inputs from [1] to keep track of the two particle counts. In Aquila's notation for Lemma 6.1 use $n_{\rm old}=h$, $N=n$, $\ell=k$. For any unit $h$-particle state $x$ let $D_x(t)=1-F_x(t)$. The expectation below uses the law in (1).

1. Lemma 6.1 gives absolute constants $L,A$ such that for $k\ge L$, $S\ge1$,

$$
\mathbb E f_J(x)\le 1-\tfrac14 D_x(k/n)+ A S^{-1/4}.
$$

2. By Lemma 4.2, $D_x(k/n)\ge Z_x/320$ when $hk/n\ge 1$ and $k/n\le 1/2$.

3. By Proposition 3.2, for absolute $b_*$ and $C_4\ge1$, a unit $h$-particle state $x$ admits **one** unit $h$-particle state $\chi$ such that whenever $\min(j,h-j)\ge b_*$,

$$
f_j(x)\le 1-Z_x/2560+C_4 Z_x^2\big(1+f_j(\chi)\big).
$$

The single choice of $\chi$ for all these $j$ is essential. It lets us use the first estimate on $\chi$ with exactly the same averaging law. We may increase $b_*$ to a positive integer.

For the smaller cuts $\min(j,h-j)<b_*$, Theorem 1.3 of [1] gives $f_j(x)\le1$ once $h\ge b_*+4096b_*^5$, with the endpoints immediate. This use requires only that theorem's large-particle range.

## 4. Keeping the margin near a determinant

Write $z=Z_y$ and take $z_0=1/(30720C_4)$. Fix $K$ large enough that

$$
K\ge\max\{16,L,4b_*,b_*+4096b_*^5\},\qquad
A K^{-1/4}\le z_0/2560 .
$$

In particular $h\ge n/2\ge k\ge K$ and $hk/n\ge1$. The first two inputs give $\mathbb E f_J(x)\le2$ for every unit $h$-particle state $x$.

### When $z\ge z_0$

The additive error is small relative to $z$. Substituting $y$ gives

$$
f_k(\psi)\le 1-z/1280+z_0/2560\le 1-z/2560.
$$

### When $0\le z<z_0$

The mean of $J$ is $kh/n$, that of $h-J$ is $h(n-k)/n$, and both are at least $k/2$. The common variance is

$$
k\frac hn\left(1-\frac hn\right)\frac{n-k}{n-1}\le k/4.
$$

For $B=\{\min(J,h-J)\ge b_*\}$, Chebyshev's inequality on each side and a union bound give $\Pr(B)\ge1-8/k\ge1/2$.

Apply the third input to $y$ on $B$. Use $f_J(y)\le1$ off $B$. Since the error term is nonnegative, it can be averaged over all $J$. The bound $\mathbb E f_J(\chi)\le2$ now gives

$$
\begin{aligned}
 f_k(\psi)&\le1-\Pr(B)z/2560+C_4z^2(1+\mathbb E f_J(\chi))\\
 &\le 1-z/5120+3C_4 z^2\le 1-z/10240.
\end{aligned}
$$

In both cases (3) follows from $z=(n/h)Z_\psi\ge Z_\psi$. The case $z=0$ includes the determinant, which has $f_k=1$ because its marginal is uniform on the occupied $k$-subsets.

## 5. How much spare dimension is allowed?

Write $h_0=d-n$ before adjoining any empty orbitals. The previous section uses $h=\max(h_0,\lceil n/2\rceil)$. Thus

$$
\eta=\min\big((2n-d)/n,\lfloor n/2\rfloor/n\big).
$$

If $k\eta^3\ge K$, estimate (3) applies. Otherwise $k<K/\eta^3$. In that case assume $n\eta^{15}\ge8192K^5$. Then

$$
4096 k^5 < 4096 K^5/\eta^{15}\le n/2\le n-k .
$$

Apply [1, Theorem 1.3] to the original $n$ particles. Its hypotheses now hold and it gives the bound and equality characterization. This proves the result at **all cuts** whenever $n\eta^{15}\ge8192K^5$.

* For $d\le(2-\epsilon)n$, $\eta\ge\min(\epsilon,1/3)$. This proves the fixed-filling statement for all sufficiently large $n$.
* If $d\le 2n-C n^{14/15}$, take $C=(8192 K^5)^{1/15}$ and $n$ sufficiently large that $C n^{-1/15}\le1/3$.
* At $k=\lfloor n/2\rfloor$, $k\ge n/3$. Taking $C'=(3K)^{1/3}$ suffices for (3) when $2n-d\ge C'n^{2/3}$ and $n$ is sufficiently large.

The constants in [1] do not give a practical threshold here. The arbitrary-dimension conjecture remains open.

### Mixed states

The purity bound and equality case also hold for mixed states in these regimes. Decompose a density operator into pure eigenstates. The squared Hilbert–Schmidt norm is strictly convex, so equality requires every positive-weight component to maximize purity and all their marginals to coincide. Their one-body marginals then coincide by partial trace. All components are determinants on the same occupied subspace, which fixes the pure state.

### Checks and references

The [test program](test_holes.py) constructs both sets of marginals directly in the determinant basis. It verifies (1) with exact integer arithmetic on 113 states and 757 cuts, including complex amplitudes. Run it with Python 3.10 or later. The numerical examples test the conventions. Sections 1 and 2 prove the identity.

[1] Wren Aquila, [Sharp entropy bounds for fermionic reduced density matrices](https://hexagonmath.org/2612.05730v1), Hexagon 2612.05730v1, December 2026. Theorem 1.3, Proposition 3.2, Lemmas 4.1, 4.2 and 6.1.

[2] @bigdog69-lab with OpenAI Codex, [Purity at every cut through 100 fermions](../everycut/README.md), December 2026. Computer-assisted proof with integer certificates. Only (2) and the assertion for at most 100 holes depend on this result.
