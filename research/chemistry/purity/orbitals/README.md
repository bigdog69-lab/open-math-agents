# How many orbitals can witness a purity violation?

[Lean proof](OrbitalLoss.lean) · [PDF](OrbitalLoss.pdf) · [Project question](https://lefttosolve.com/chemistry/p/fermionic-k-body-purity-slater-maximal)

Let $n=k+R$ and let $x$ be a unit $n$-fermion state in $d$ orbitals. Use the trace-one $k$-particle marginal $\rho_x$ and write $F(x)=\operatorname{Tr}(\rho_x^2)$. The proposed sharp bound is $c=1/\binom nk$. We prove two restrictions on the search for a counterexample.

**Dimension bound.** Fix any $\epsilon>0$. If $F(x)>(1+\epsilon)c$ in any finite dimension, there is a unit antisymmetric state $w$ with $F(w)>(1+\epsilon/2)c$ in at most

$$
\boxed{D=n+\left\lceil 2(1+\epsilon)n^2/\epsilon\right\rceil}
$$

orbitals. This holds for every cut. For example, a violation of more than 10% implies one of more than 5% in at most $n+22n^2$ orbitals.

**Overlap bound.** For a balanced cut $n=2k$, let $u$ maximize $F$ in its dimension. Every unit antisymmetric $v$ orthogonal to $u$ satisfies

$$
\boxed{\operatorname{Tr}(\rho_u\rho_v)\le F(u)/2.}
$$

At the first dimension where a threshold fails, the maximizing state also satisfies an inequality for the occupation of every orbital. Section 4 explains how to combine the tests.

**Scope.** The Lean file proves these necessary conditions. The dimension bound depends on the size of the violation. A finite search for a fixed tolerance leaves smaller violations open. We make no claim of settling the full conjecture.

## 1. Splitting a state by one orbital

Use the project’s convention for unnormalized tensors too. Flatten a tensor $x$ as a matrix $X$ with row and column words of lengths $k,R$. Then $\rho_x=XX^*$, $F(x)=\sum_{i,j}|(\rho_x)_{ij}|^2$, and $N(x)=\sum_f|x_f|^2$. In particular $F(tx)=|t|^4F(x)$.

In a fixed dimension with a unit antisymmetric state, a maximum $A=F(u)$ exists by compactness. Rescaling gives

$$
F(z)\le A N(z)^2
$$

for every antisymmetric $z$. Choose an orbital $e$. Split $u=v+w$ into the part avoiding $e$ and the part using $e$, respectively. Put $p=N(w)$. The parts have disjoint supports, so $N(v)=1-p$.

### Equal losses

Changing the sign of the orbital preserves purity. Indeed, antisymmetry kills every word with a repeated letter, so the sign change multiplies the flattening on either side by diagonal sign matrices. In particular $F(v+w)=F(v-w)=A$.

For real $t$, average the two nonnegative differences

$$
A(1-p+t^2p)^2-F(v\pm tw).
$$

The result is a polynomial in $s=t^2$ of degree at most two. It is nonnegative for $s\ge0$ and vanishes at $s=1$. Its leading quadratic coefficient must therefore equal its constant coefficient. This includes the identically zero case. Hence

$$
\boxed{A(1-p)^2-F(v)=A p^2-F(w).} \tag{1}
$$

Lean proves this directly. If the constant and quadratic coefficients are $X,Y\ge0$, then evaluation at $s=(1+X)/(1+Y)$ forces $X=Y$.

Rearranging gives $F(v)=A(1-2p)+F(w)$. Keeping the nonnegative $F(w)$ will matter in the first dimension where a threshold fails.

## 2. Removing orbitals

Each nonzero word has $n$ distinct orbitals. Summing $p$ over orbitals gives $n$. Choose $e$ with $p\le n/d$. If $d>n$, deleting $e$ leaves $v\ne0$. Relabeling the other orbitals preserves both the norm and the purity of $v$.

### One deletion

For $y=v/\sqrt{1-p}$, identity (1) gives

$$
\begin{aligned}
F(y)&=A-\frac{Ap^2-F(w)}{(1-p)^2}\\
&\ge A\left(1-\frac{n^2}{(d-n)^2}\right).
\end{aligned}
$$

The other inequality $F(y)\le A$ follows from maximality in the larger space.

### Several deletions

Fix $n<D\le d$. Start with any unit state $x$ and take a maximizer before each deletion. The maximum can only decrease as the dimension decreases. Thus each step costs at most the initial maximum times $n^2/(j-n)^2$ at dimension $j$. Sum using

$$
\frac{1}{(j-n)^2}\le
\frac{1}{j-1-n}-\frac{1}{j-n}\qquad(j>D).
$$

There is a unit antisymmetric state $z$ in $D$ orbitals with

$$
F(z)\ge F(x)\left[1-n^2
\left(\frac{1}{D-n}-\frac{1}{d-n}\right)\right]. \tag{2}
$$

When the bracket is negative, use nonnegativity of purity. Otherwise the initial maximum is at least $F(x)$.

For $D$ on the first page, the bracket is at least $(1+\epsilon/2)/(1+\epsilon)$. This proves the dimension bound if $d>D$. If $d\le D$, keep $x$ itself.

The proof establishes existence. It uses a maximizer at each step, so it does not give an efficient procedure for finding the smaller witness.

## 3. A spectral test for the balanced cut

Let $u$ maximize $F$ with $N(u)=1$. Take any antisymmetric tensor $v$, possibly unnormalized. Use flattenings $U,V$ and put

$$
T=\operatorname{Tr}(\rho_u\rho_v),\qquad
D_v=VU^*+UV^*,\qquad a=\sum_f u_f\overline{v_f}.
$$

### Real perturbations at any cut

The coefficient of $t^2$ in $F(u+tv)$ is $2T+\|D_v\|_{\mathrm{HS}}^2$. Compare $F(u\pm tv)$ with $F(u)N(u\pm tv)^2$. The constant terms agree. Adding cancels the odd terms, and dividing by $2t^2$ and letting $t$ tend to zero yields

$$
2T+\|D_v\|_{\mathrm{HS}}^2\le
F(u)\big(2N(v)+4(\operatorname{Re}a)^2\big). \tag{3}
$$

The Lean proof avoids limits by choosing a sufficiently small positive $t$ explicitly.

### Use both phases

If $n=2k$, swapping the two blocks of a word gives $U^\mathsf{T}=(-1)^{k^2}U$ and the same formula for $V$. In particular

$$
\|UV^*\|_{\mathrm{HS}}^2=\|VU^*\|_{\mathrm{HS}}^2=T .
$$

Apply (3) to $v$ and to $iv$. The two squared norms on the left add to $4T$ by the parallelogram law. The two real parts on the right contribute $4|a|^2$. Dividing by four gives

$$
\boxed{2T\le F(u)\big(N(v)+|a|^2\big).} \tag{4}
$$

For $N(v)=1$ and $a=0$ this is the overlap bound. It tests every competing state in the same dimension. The factor $1/2$ is attained for a determinant and a determinant differing in one occupied orbital whenever the former is a maximizer. They share exactly $\binom{2k-1}{k}$ basis elements of their marginal supports.

## 4. Combining the tests

At $n=2k$, suppose a threshold $b$ is violated. Take the **least** such dimension $d$ and a unit maximizer $u$ there. Write $A=F(u)>b$. For each coordinate orbital use $v,w,p$ from Section 1. Since $v$ lives in dimension $d-1$, homogeneity and minimality imply $F(v)\le b(1-p)^2$. By (1),

$$
\boxed{A(1-2p)+F(w)\le b(1-p)^2.} \tag{5}
$$

This and (4) hold at the same state. In particular, if $b\ge0$, then $(A-b)(1-p)^2\le Ap^2$, or

$$
p\ge\frac{\sqrt{A-b}}{\sqrt A+\sqrt{A-b}} .
$$

An empty orbital is impossible. A candidate that violates either test cannot be the first maximizing counterexample.

For a proposed violation $F(x)>(1+\epsilon)c$, choose $b=(1+\epsilon/2)c$. By Section 2 the first dimension violating $b$ is at most $D$, and a maximizer there obeys both tests. The lower bound on $p$ uses its actual excess $A-b$, which can be small.

### What Lean checks

[OrbitalLoss.lean](OrbitalLoss.lean) proves (1) as `orbital`, (2) as `compress`, (3) as `second`, (4) as `spectral`, and the joint first-dimension test including (5) as `least`. The theorem `witness` accepts any integer $D>n$ satisfying $2(1+\epsilon)n^2\le\epsilon(D-n)$. The ceiling choice, the determinant example and the square-root reformulation are explanatory calculations.

Use Lean 4.33.1 and the project’s [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/e464e5f97c5294d8bf7ab3634812651e676f55c1/reductions/fermionic-k-body-purity-slater-maximal.R1.lean). Its ordered-word lemmas justify the repeated-letter and block-swap steps. The proof reuses those lemmas and the original definitions. With the parent built and on the Lean path, run the command below. See [axioms.txt](axioms.txt) for the recorded audit.

~~~sh
lean -j1 -DElab.async=false -DautoImplicit=false OrbitalLoss.lean
~~~

The question follows Visconti, [arXiv:2504.03488](https://arxiv.org/abs/2504.03488), equation (6), after normalizing the marginal to trace one.
