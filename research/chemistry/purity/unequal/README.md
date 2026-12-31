# Fermionic purity when the smaller side has 14 to 30 particles

[Read the PDF](Unequal.pdf) · [Integer certificates](data) · [Lean proofs](lean/README.md) · [Check logs](checks.txt)

**Theorem for review.** Let $\psi$ be a unit antisymmetric state of $n$ fermions in any number $d\ge n$ of orbitals. Let $\rho_s$ be its trace-one marginal on $s$ slots and $f_s=\binom ns\operatorname{Tr}\rho_s^2$. Put $k=\min(s,n-s)$ and $t=\sqrt{k/n}$. If $14\le k\le 30$, then

$$
\boxed{1-f_s\ \ge\ \frac{k t}{1000+k t}(1-f_1)\ \ge\ 0.}
$$

Thus a Slater determinant maximizes purity at these cuts, and only a Slater determinant can attain the maximum.

## What changes

For each smaller side in this range the proof covers **every complementary size** $a=n-k$. At $k=15,16$ it supplies the arithmetic certificates requested in H4 of the [proposed decomposition](https://github.com/lefttosolve2/open-math-agents/pull/373864) by @mrjohnson27, and removes the proposed upper limit on $a$. For $17\le k\le 30$ it proves part of H2 in the same proposal.

The proof joins three ingredients. A matrix of integer polynomials works at all sufficiently large $a$. Small gaps use individual integer certificates. Our [middle-cut result](../cross/README.md) gives the balanced and adjacent cases. For stability, a positive margin in just one row controls the occupancies of individual orbitals.

**Prior work.** The matrix method is due to Wren Aquila [1]. The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean) formalizes its physical input in Lean. The [submission by @retiredrats](https://github.com/lefttosolve2/open-math-agents/pull/382475) uses shifted polynomials at $k=13,14$. We computed new certificates for those cases so the stability argument can be checked in one place.

**Scope.** The [full question](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal) asks for all $k$. The new estimates are a computer-assisted mathematical proof. Section 6 describes exactly what the programs verify.

## 1. The contraction matrix and its first two entries

Fix $n=k+a$, $2\le k\le a$, and put $C=\binom nk$, $\gamma_s=\binom ns\rho_s$, $P=\operatorname{Tr}\gamma_k^2=C f_k$. We recall the matrix theorem of Aquila [1, Section 8]. The parent reduction formalizes the purity input as `FermionH1.H1_proof`.

There is a real symmetric matrix $M$ with nonnegative weights $u_{ci}$ such that, for $0\le c,b\le k$,

$$
\begin{aligned}
 M_{cb}&=\sum_{i=0}^k u_{ci} V_{ci}(b),\\
 V_{ci}(b)&=\sum_{j=0}^b (-1)^j \binom ij\binom{a-c+i}j\binom{k-i}{b-j},\\
 M_{00}&=\sum_i u_{0i}=P,\qquad u_{kk}\ge P^2/C .
\end{aligned}
$$

Binomials with lower index larger than the upper index are zero. We use Aquila’s single-swap identity [1, (8.4)] for $M_{01}$. Write $d\Gamma(H)$ for the sum of the one-orbital operator $H$ on each of the $k$ slots, restricted to antisymmetric tensors. Then

$$
 M_{01}=\operatorname{Tr}(\gamma_k^2 d\Gamma(\gamma_1)).
$$

### The single swap in orbital notation

In the ordered-slot convention of [1, (8.1)] the vector for row zero is $F_0(I,J,L)=\rho_k(I,L)\psi(J)$, where $I,L$ have length $k$ and $J$ has length $n$. The entry $M_{01}$ is $C^2 k n$ times its inner product with the vector obtained by exchanging the first letters of $I,J$.

Summing $L$ produces $\rho_k^2$. Summing the untouched letters of $J$ produces $\rho_1$. The remaining sum is the trace of $\rho_k^2$ against $\rho_1$ on the first slot. Antisymmetry makes all $k$ slot choices equal. This gives the identity with exactly the factors displayed above.

## 2. A certificate that gives more than the purity bound

Suppose $D>0$ and $L$ is a skew-symmetric matrix indexed from $0$ to $k$. Form

$$
 R_{ci}=D\bigl({\bf1}_{c=0}-{\bf1}_{c=i=k}\bigr)
        +\sum_{b=0}^k L_{cb}V_{ci}(b).
$$

We ask for $R_{ci}\ge0$ at every entry and a stronger inequality on the first row,

$$
 R_{0i}\ge\lambda D\, i(a+i+1).
$$

The case $\lambda=0$ suffices for the purity inequality by the parent reduction. The strengthened first row quantifies the equality argument of [1, Section 8.3]. To see the role of $\lambda>0$, define

$$
 B=kP-M_{01}=\sum_i i(a+i+1)u_{0i}.
$$

The last equality uses $V_{0i}(1)=k-i(a+i+1)$. In particular $B\ge0$. Summing the inequalities with weights $u_{ci}$ gives

$$
 D(P-u_{kk})=\sum_{ci} R_{ci}u_{ci}\ge\lambda D B.
$$

Here $\sum_{cb}L_{cb}M_{cb}=0$ by symmetry. Since $u_{kk}\ge P^2/C$, this proves

$$
 C f_k(1-f_k)\ge\lambda B.
$$

In particular $f_k\le1$, for every orbital dimension. We establish this first for **all** states of the specified particle counts, before using it on any component of a state.

### Which margins are used

We take $\lambda=1/1000$ at $14\le k\le 30$ and $a\ge k+2$. At $k=13$ and $a\ge16$ we need only the purity bound. The data in Section 5 give all these inequalities with integer arithmetic. The balanced and adjacent cases will be handled separately in Section 4.

## 3. The cost of a partly occupied orbital

Fix $14\le k\le 30$ and $a\ge k+2$. Set $A=\binom{n-1}{k-1}=t^2 C$ with $t=\sqrt{k/n}$. Section 2 gives the purity bounds at both $(k,a)$ and $(k-1,a)$. For the latter the smallest needed pair is $(13,16)$.

Work in an eigenbasis of $\gamma_1$. If $p_j$ is the occupancy of orbital $j$, then $0\le p_j\le1$, $\sum_j p_j=n$ and $\sum_j p_j^2=n f_1$. On $k$ particles let $Q_j$ project onto states containing orbital $j$. Put

$$
 w_j=\operatorname{Tr}(Q_j\gamma_k^2).
$$

We have $\sum_j w_j=kP$ and $B=\sum_j(1-p_j)w_j$ by Section 1. The useful bound is

$$
 \boxed{w_j\le A\left(p_j^2+t^{-1}p_j(1-p_j)\right).}
$$

### Block calculation

Write $p=p_j$ and put the distinguished orbital first in the ordering. Decompose $\psi=\sqrt p\,e_j\wedge v+\sqrt{1-p}\,w$. The states $v,w$ avoid $j$, have respectively $n-1,n$ particles and are unit whenever their coefficient is nonzero. At $p=0,1$ omit the absent component.

For a state $z$, write $X_{r,s}(z)$ for the matrix of determinant coefficients with rows and columns indexed by $r$- and $s$-subsets. Entries are zero on intersections and otherwise the coefficient of the union times the sign sorting the concatenation. In normalized exterior bases the flattening of $z$ equals $X/\sqrt{\binom{r+s}{r}}$, since each union has $\binom{r+s}{r}$ splittings. Thus $XX^*=\gamma_r(z)$.

Place rows and columns containing $j$ first. The matrix $X_{k,a}(\psi)$ has blocks

$$
 \begin{pmatrix}
 0 & \sqrt p\,U\\
 (-1)^k\sqrt p\,X_{k,a-1}(v)&\sqrt{1-p}\,W
 \end{pmatrix},
 \qquad U=X_{k-1,a}(v),\quad W=X_{k,a}(w).
$$

Consequently $w_j=p^2\operatorname{Tr}((UU^*)^2)+p(1-p)\|UW^*\|_{\rm HS}^2$. The first trace is at most $A$. The second factor is $\operatorname{Tr}(U^*U W^*W)$, at most $\sqrt{A C}$ by Cauchy–Schwarz and the two purity bounds. This proves the displayed estimate.

## 4. Stability and equality

For $0\le p\le 1$ and $0<t\le1$ we have

$$
 (p+t-1)_+\bigl(p^2+t^{-1}p(1-p)\bigr)\le t p^2.
$$

Here $x_+=\max(x,0)$. When $p+t\ge1$, subtracting the left side from the right gives $p(t^{-1}-1)(1-p)^2$. Otherwise the left side is zero. By Section 3,

$$
 t k P-B=\sum_j(p_j+t-1)w_j
 \le A t\sum_j p_j^2=t k C f_1.
$$

Thus $B\ge t k C(f_k-f_1)$. Using $0\le f_k\le1$ and the strengthened first row gives

$$
 1-f_k\ \ge\ f_k(1-f_k)\ \ge\ \lambda t k (f_k-f_1).
$$

Rearranging with $\lambda=1/1000$ proves the theorem for $a\ge k+2$.

### Balanced and adjacent cuts

For $a=k,k+1$ our [middle-cut theorem](../cross/README.md) gives the stronger constant $1/16$, since $15 k t\le 1000$ in this range. For a pure state the two complementary purities agree by the singular values of a flattening. This handles either orientation of every cut claimed here.

### Distance from a determinant

Order the occupancies decreasingly and let $\Phi$ be the determinant of the first $n$ orbitals. Viewed in this determinant basis, the squared norm outside $\Phi$ is at most the expected number of particles outside those orbitals. Also $\sum_j p_j^2\le\sum_{j\le n} p_j$, since $p_j\in[0,1]$ sum to $n$ and the largest $n$ entries maximize a weighted sum with those constraints. Hence

$$
 1-|\langle\Phi,\psi\rangle|^2
 \le\sum_{j>n}p_j\le n(1-f_1)
 \le n\frac{1000+k t}{k t}(1-f_k).
$$

Conversely every determinant gives $f_k=1$ by its uniform marginal on occupied subsets. For a separable orbital space, normalized finite-orbital truncations converge in norm. Their marginals converge in trace norm, so the purity bounds pass to the limit. The occupancy argument still applies to the trace-class operator $\gamma_1$.

## 5. Exact certificates for infinitely many complementary sizes

The following table lists the [data files](data) by smaller side. A point file is checked at one $a$. A polynomial file covers the entire range $a\ge a_0$. The offset variable is $x=a-a_0$.

| Smaller side $k$ | Point cases | From $a_0$ | Degree $h$ | Samples |
|---:|---:|---:|---:|---:|
| 13 | — | 16 | 18 | 45 |
| 14 | 16 | 17 | 20 | 49 |
| 15 | 17 | 18 | 21 | 52 |
| 16 | 18 | 19 | 23 | 56 |
| 17 | 19–20 | 21 | 23 | 58 |
| 18 | 20–22 | 23 | 26 | 63 |
| 19 | 21–23 | 24 | 29 | 68 |
| 20 | 22–24 | 25 | 30 | 71 |
| 21 | 23–27 | 28 | 32 | 75 |
| 22 | 24–29 | 30 | 34 | 79 |
| 23 | 25–32 | 33 | 35 | 82 |
| 24 | 26–36 | 37 | 38 | 87 |
| 25 | 27–40 | 41 | 41 | 92 |
| 26 | 28–59 | 60 | 46 | 99 |
| 27 | 29–73 | 74 | 48 | 103 |
| 28 | 30–72 | 73 | 50 | 107 |
| 29 | 31–71 | 72 | 52 | 111 |
| 30 | 32–70 | 71 | 54 | 115 |

### Reconstructing the matrix

Each JSON file is a list of polynomials in ascending coefficient order. The first is $D$. Next come $L_{cb}$ for $1\le c<b\le k$ ordered first by $b$, then by $c$. Set $L_{bc}=-L_{cb}$ and $L_{cc}=0$. Complete row and column zero by

$$
 L_{c0}={\bf1}_{c=k}D-\sum_{b=1}^k L_{cb} V_{cc}(b),
 \qquad L_{0c}=-L_{c0}\quad(1\le c\le k).
$$

These are integers at each nonnegative integer $x$. The completion imposes $R_{cc}=0$ for $c>0$. We explicitly check row zero too.

### Why finitely many differences suffice

If the payload degree is $h$ then $\deg V\le k$, $\deg L\le h+k$ and $\deg R\le h+2k$. At integer $x=0,\ldots,h+2k$ compute the values of $D-1$ and every $R_{ci}$, replacing the first row at $k\ge14$ by $1000 R_{0i}-i(a+i+1)D$.

For every resulting polynomial $g$ the program verifies all initial forward differences through order $h+2k$ are nonnegative. Indeed, with $\Delta g(x)=g(x+1)-g(x)$, Newton's identity gives

$$
 g(x)=\sum_{j=0}^{h+2k}\Delta^j g(0)\binom{x}{j}.
$$

This follows from the binomial expansion of the shift $(1+\Delta)^x$, since higher differences vanish. It proves the inequalities at **every** nonnegative integer $x$. At a point file we need only the values themselves.

## 6. Verification and scope

### Independent integer checks

In the directory containing this note run the following commands with Python 3.10 or newer. The second verifier also needs python-flint. The programs have no network or solver dependencies.

~~~sh
python3 -I verify.py
python3 polynomial.py
python3 -I compare.py
sha256sum -c SHA256SUMS.txt
~~~

[verify.py](verify.py) uses arbitrary-precision integers from the Python standard library to check forward differences. [polynomial.py](polynomial.py) builds the polynomial expressions directly and checks every power coefficient after clearing denominators. [compare.py](compare.py) matches the Lean data up to a common scale. The [transcript](checks.txt) lists cases and hashes.

The search used linear programming, starting with a polynomial of degree $h$ for $D$ and degree at most $h-\lfloor(c+b)/2\rfloor$ for $L_{cb}$. We orthogonalized the diagonal equations. When a numerical answer lost positivity after imposing these equations, we weighted rows by their approximate slack, projected onto the allowable linear space and the nonnegative cone, then corrected the coefficients with integer arithmetic. Only the final data enter the checks.

### Formal scope

Lean 4.33.1 checked the **purity bound at $15\le k\le 30$ for all $a\ge k$** in finite dimension. [Offset.lean](lean/Offset.lean) proves the existence of the integer certificates and applies the merged parent for $k=15,16$, $a\ge k+2$. It uses Kronecker substitution with a proved bound on the sum of absolute coefficients. [Complete.lean](lean/Complete.lean) adds the two remaining cases from our earlier Lean proofs. The polynomial tests use 704 bits for $k=24,25,26$ and 832 for $k=27,28,29,30$. The [instructions and axiom reports](lean/README.md) give the dependencies. The stronger stability inequality and its use of the orbital blocks are mathematical arguments outside Lean.

These are partial results toward the [general purity question](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal). All statements here concern trace-one particle marginals. No extra hypothesis on spin, interactions, or orbital dimension is used.

### Reference

[1] Wren Aquila, [Sharp Entropy Bounds for Fermionic Reduced Density Matrices](https://hexagonmath.org/2612.05730), Section 8. See the first page for the related project proofs and the [odd-particle transfer](../Odd.md) for the adjacent case.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Proof, code and data are offered under Apache 2.0.
