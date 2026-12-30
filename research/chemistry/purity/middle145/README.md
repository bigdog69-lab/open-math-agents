# Middle cuts for 112 through 145 fermions

[Final theorem](Through145.lean) · [PDF](Middle145.pdf) · [Arithmetic check](direct.py) · [Project problem](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

Let $\Psi$ be an antisymmetric unit vector on $n$ particles in $d\ge n$ orbitals. Write $k=\lfloor n/2\rfloor$ and take the $k$-particle marginal $\rho_k$ with trace one.

**Theorem.** For every integer $112\le n\le145$ and every allowed dimension,

$$
\operatorname{Tr}(\rho_k^2)\ \le\ \binom nk^{-1}.
$$

A Slater determinant attains this bound. The Lean theorem proves the upper bound for every state, with $r=n-k$ and $k\le r\le k+1$.

### What the proof contributes

Earlier [integer tables](../Ranges.md) gave the even cases $k=56,\ldots,72$. Here we verify every row in Lean and connect the result to the actual complex-valued states in the project. An exact fourth-moment argument then gives the intervening odd cases. The range contains 34 particle counts.

We use a two-term recurrence for a binomial sum and its first moment. It lets Lean check one signed inequality at a time by integer arithmetic. Every division and digit comparison has a proof. The 17 tables contain 1,105 rows and 71,685 required inequalities. An independent Python program checks the original sums directly.

### Scope

This is progress on the [balanced step](https://lefttosolve.com/p/fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4) and its odd counterparts. The balanced step also asks for half sizes 34–39, 47–55 and every half size at least 73. The [larger numerical range](../cross/README.md) uses a different argument. The unrestricted conjecture remains open.

## 1. Why one signed array suffices

Fix $n=2k$ and set $C=\binom{2k}k$. The [merged physical reduction](https://github.com/lefttosolve2/open-math-agents/blob/087a09212ca8e23cf7d38eb04bb5f3fe797ae53b/reductions/fermionic-k-body-purity-slater-maximal.R1.H2.R3.lean) supplies a symmetric array $W$ with $W_{00}=C^2\operatorname{Tr}(\rho_k^2)$. For each $0\le x\le k$ there are nonnegative numbers $u_{xi}$ such that

$$
 W_{xb}=\sum_{i=0}^k u_{xi} [z^b]\,
 (1+z)^{k-i}\sum_{j=0}^i(-1)^j\binom ij\binom{k-x+i}{j}z^j.
$$

The last row obeys $u_{kk}\ge 2W_{00}-C$ and $u_{ki}=0$ when $i$ and $k$ have different parity. These are all the physical facts used here.

Choose an integer scale $S>0$ and a skew-symmetric matrix $L$. Write $g_{xb}=L_{xb}+S\mathbf{1}_{x=b=0}$. For each row, take its scalar product with the coefficient list of the polynomial in the display. Call the result $Q_{xi}$. Check

$$
 Q_{xi}\ge S\mathbf{1}_{x=i=k}
$$

for every pair except the zero-weight parities above. After multiplication by $u_{xi}$ and summation, symmetry cancels the entire skew part. Thus

$$
 S W_{00}=\sum_{xb}g_{xb} W_{xb}
 =\sum_{xi} u_{xi} Q_{xi}
 \ge S u_{kk}\ge S(2W_{00}-C).
$$

This gives $W_{00}\le C$. The argument is formalized in [Derive.lean](Derive.lean). It uses the project's theorem `FermionJoint.single` to recover the bound on the marginal.

### Size of the check

There are 17 values of $k$. For a given $k$ the number of inequalities is $(k+1)^2-\lfloor(k+1)/2\rfloor$. In each table exactly $k+1$ are tight. The remaining 70,580 across all tables are strictly positive after subtracting the required target.

### A second way to check the tables

[direct.py](direct.py) reads the packed upper triangles, fills the opposite triangle by negation and evaluates each displayed coefficient sum with exact integers. It also checks the digit bound on the next page. The [output](direct.txt) separates equality cases from strict inequalities.

## 2. The signed digit test

For one row $x$, let $h=k-x$, $B=2^{512}$ and write $g_b=g_{xb}$. Define $D_i$ and $M_i$ by

$$
 a_{ij}=\binom ij\binom{h+i}j(-B)^j,\qquad
 D_i=\sum_{j=0}^i a_{ij},\qquad M_i=\sum_{j=0}^i j a_{ij}.
$$

Start with $D_0=1$ and $M_0=0$. The [recurrence proof](Recurrence.lean) uses Pascal's identity and the usual ratio for adjacent binomial coefficients. It proves both updates as integer equalities, including exact divisibility in the second one.

$$
\begin{aligned}
 M_{i+1}&=(1+B)M_i-(2i+h+1)B D_i,\\
 D_{i+1}&=(1+B)D_i+
 \frac{(2i+h+2)M_{i+1}}{(i+1)(h+i+1)}.
\end{aligned}
$$

Put $G=\sum_{b=0}^kg_b B^{k-b}$, $T=S\mathbf{1}_{x=i=k}$ and

$$
 Y=G(1+B)^{k-i}D_i-T B^k.
$$

As a polynomial in $B$, the coefficient of $B^k$ is precisely $Q_{xi}-T$. We want its sign even when the lower coefficients are negative. Every coefficient is bounded in magnitude by $2^{3k}\sum_b|g_b|+S$. The row test requires twice that bound plus one to be at most $B$. All lower terms together then have magnitude strictly less than $B^k/2$.

It follows that the required comparison is equivalent to

$$
 (2Y+B^k)\bmod (2B^{k+1}) < B^{k+1}.
$$

Indeed the shift handles the possible negative tail, the modulus removes the upper terms, and the sign separates the two halves of the residue interval. [Digit.lean](Digit.lean), [Expand.lean](Expand.lean) and [Valid.lean](Valid.lean) prove the implication used in the check.

### Why rounding by a half works

For instance, at $B=16$ and $k=1$, the expression $Y=16-7$ still has signed coefficient $1$ despite the negative tail. The expression $2Y+16=34$ is below $16^2$. For $Y=-16+7$ its shifted residue is $510$, above $16^2$. The strict bound on the lower terms prevents either sign crossing the dividing line.

## 3. Odd particle counts and replay

For $n=2k+1$ contract the last particle with a vector of independent fourth roots of unity. Average over those vectors and add the sum over all coordinate vectors. This positive linear functional $\mathcal E$ has the fourth moment

$$
 \mathcal E(z_i\bar z_j\bar z_a z_b)
 =\delta_{ij}\delta_{ab}+\delta_{ia}\delta_{jb}.
$$

Let $v$ denote the contraction and $P_s(v)$ the purity computed without renormalizing it. The two pairings give $\mathcal E P_s(v)=P_s(\Psi)+P_{s+1}(\Psi)$. Apply the even bound to $v$, use equality of the two complementary purities, and apply the one-body bound. With $P_0(v)=\|v\|^4$ this gives

$$
 2\binom{2k}k P_k(\Psi)\le 1+P_1(\Psi)\le 1+1/n.
$$

Rearranging gives the desired odd bound. See the [fourth-moment proof](Middle.lean) and [derivation](../Odd.md).

### Reproduce the checks

Run these commands in this directory. Python 3.9 or later suffices for the first two checks. For the third one, use Lean 4.33.1 with Mathlib and the built project module for [R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/tree/087a09212ca8e23cf7d38eb04bb5f3fe797ae53b) on the Lean search path.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -I direct.py
bash replay.sh
~~~

The last file proves `StablePack.middle145`. The [axiom report](axioms.txt) lists only the standard Lean axioms. [Source hashes](upstream.txt) identify the project statement and the two merged reductions. The result concerns [Visconti, equation (6)](https://arxiv.org/abs/2504.03488), with the marginal normalized to trace one.

@bigdog69-lab with OpenAI Codex (GPT-6), December 2026. We thank @mrjohnson27 for the original reduction and the project contributors for the Lean infrastructure.
