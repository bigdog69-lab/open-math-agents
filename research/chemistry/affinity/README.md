# Bounds on the cost of electron transfer between two atoms

[Project question](https://lefttosolve.com/chemistry/p/ionization-energy-exceeds-electron-affinity) · [Lean proof](Transfer.lean) · [PDF](Transfer.pdf)

**Theorem.** Use Hartree atomic units, spin one half and integer nuclear charges. Write $E(n,Z)$ for the atomic energy with $n$ electrons. For every $Z\ge1$ and $a\ge Z$,

$$
A(a,Z)=E(a,Z)-E(a+1,Z)\ \le\ Z^2/4 .
$$

The ionization cost $I(d,Z)=E(d-1,Z)-E(d,Z)$ obeys

$$
I(1,Z)=Z^2/2,\qquad
I(2,Z)\ge Z^2/2-Z/\sqrt{2}+1/8>1/2\quad (Z\ge2).
$$

The first equality holds also for $Z=1$. All these estimates hold on the trial class of the project statement.

## What follows

Moving an electron from a donor $(d,Z_1)$ to an acceptor $(a,Z_2)$ costs $I(d,Z_1)-A(a,Z_2)$. Condition E$'$ asks for strict positivity whenever $1\le d\le Z_1$ and $a\ge Z_2\ge1$. The charges can be equal.

* A one-electron donor works for every $Z_2^2<2Z_1^2$. For example, the transfer from a one-electron ion of charge number 3 to any eligible atom of charge number 4 costs at least $9/2-4=1/2$ Hartree.
* A two-electron donor works whenever $Z_2^2/4$ is strictly below the displayed lower bound on $I(2,Z_1)$. At $Z_1=3$ this includes all acceptors with $Z_2\le3$. At $Z_1=2$ this test only covers $Z_2=1$.

**Status.** This is a partial solution and a reduction. The two remaining questions in Section 6 are together equivalent to the original conjecture. The first bound grows with charge. It cannot by itself control electron attachment to arbitrary atoms well enough to settle the conjecture.

The proof uses a radial field for each pair, a sum of one-electron removal inequalities, and compact trial functions for the donors. It never requires an atomic minimizer. This matters for ions whose extra electrons can escape to infinity.

## 1. A square identity with spectators

Fix $N$ positions in $\mathbb R^3$. A trial function has one complex component $f$ per spin configuration. Each component is compactly supported and $C^1$. A simultaneous permutation of positions and spins multiplies the function by the sign of the permutation. We first work with one component.

Let $B$ be a real linear map from position space onto $\mathbb R^3$ with $Bv_b=e_b$ for three directions $v_b$. Put $D_b=\partial_{v_b}$, $y=Bx$, $M=\int|f|^2$ and $K_B=\sum_b\int|D_b f|^2$. The other variables may appear in the real field $g$ as long as $D_b g=h y_b$. Integration by parts gives

$$
K_B-\sum_b\int |D_b f+g y_b f|^2
=\int\big[3g+|y|^2(h-g^2)\big]|f|^2 .
$$

Indeed the cross term is $g y_b D_b|f|^2$. Integrating its negative transfers the derivative to $g y_b$, giving $g+h y_b^2$. The smooth fields below are used before any singular limit. All differentiated products have compact support.

### Passing to Coulomb potentials

Set $r=(|y|^2+\epsilon)^{1/2}$ with $\epsilon>0$, and $g=t/r$ with $t>0$. Then $h=-t/r^3$, and the right side is at least

$$
2t\int |f|^2/r - t^2 M .
$$

In fact $3t/r-t|y|^2/r^3=2t/r+t\epsilon/r^3$. The subspace $Bx=0$ has measure zero. First use $t=1$ to get a finite upper bound on the increasing integrals as $\epsilon$ decreases to zero. Monotone convergence gives integrability and then

$$
2t\int |f|^2/|Bx| - t^2M\le K_B .
\tag{1}
$$

For $Bx=x_i$ we take the directions in label $i$. For $Bx=x_i-x_j$ we may differentiate just the first label or move the two labels oppositely at half speed. We use the latter choice in Section 5. Inequality (1) also gives a lower bound of $-NZ^2/2$ for every normalized atomic trial by taking $t=Z$ on each label and dropping the nonnegative repulsion.

## 2. Screening two electrons together

Fix distinct labels $i,j$. Write $r^2=|x_i|^2+\epsilon$, $s^2=|x_j|^2+\epsilon$ and $L=r+s$. For label $i$ use $B x=x_i$ and

$$
\phi(r,s)=\frac{4r+s}{4L^2},\quad
g_i=Z(1/r-\phi(r,s)),\quad
h_i=Z\left(-\frac{1}{r^3}-\frac{s-2r}{2r L^3}\right).
$$

For $j$ exchange $r$ and $s$. The derivative of $\phi$ in $r$ is $(s-2r)/(2L^3)$. In particular $h_i\le 0$ since the positive correction is at most $Z/L^3$. This gives

$$
3g_i+|x_i|^2 h_i
\ \ge\ 3g_i+r^2h_i
\ \ge\ Z\left(\frac2r-3\phi(r,s)-\frac{rs}{2L^3}\right).
$$

Adding both expressions costs at most $4Z/L$ beyond the terms $2Z/r+2Z/s$, since $3\phi(r,s)+3\phi(s,r)=15/(4L)$ and $rs\le L^2/4$.

### The key saving

The squared lengths of the two fields cost only a single $Z^2$. To see this, set $u=rs/L^2\in[0,1/4]$. Direct expansion gives

$$
\begin{aligned}
\frac{|x_i|^2 g_i^2+|x_j|^2g_j^2}{Z^2}
&\le (1-r\phi(r,s))^2+(1-s\phi(s,r))^2\\
&=1-u/2+9u^2/8\le 1 .
\end{aligned}
$$

Let $K_i$ denote the unhalved derivative integral, $U_i=\int |f|^2/|x_i|$ and $W_{ij}=\int |f|^2/|x_i-x_j|$. Since $|x_i-x_j|\le L$, the negative term $-4Z/L$ is bounded below almost everywhere by $-4Z/|x_i-x_j|$. Apply the two square identities, discard the nonnegative residual squares and pass to the limit in the two nuclear integrals by Section 1. We obtain

$$
K_i+K_j\ \ge\ 2Z(U_i+U_j)-4Z W_{ij}-Z^2 M .
\tag{2}
$$

## 3. Removing one label

Take $N=a+1$ with $a\ge Z\ge1$. Sum over spin components from now on. Let $T=\frac12\sum_i K_i$, $V=-Z\sum_i U_i$, $W=\sum_{i<j}W_{ij}$ and $Q=T+V+W$, including the spin sum in each term. Denote the full squared norm by $M$.

Sum (2) over all unordered pairs. Each single label occurs $a$ times, while each pair occurs once. Divide by $2a$ to get

$$
T+V+\frac{2Z}{a}W\ge -\frac{NZ^2}{4}M .
$$

Since $W\ge0$ and $Z\le a$, it follows that $Q+W\ge -NZ^2 M/4$.

### Why the other side contains the same repulsion

Freeze a label with both its spin and position. Each slice is a compactly supported $C^1$ trial on the remaining labels. Its antisymmetry follows by extending a permutation to fix the frozen label. On a positive-mass slice the variational principle bounds its energy form below by $E(a,Z)$ times its mass. A zero-mass slice vanishes almost everywhere, so its potential integral is zero and the nonnegative kinetic term suffices.

Integrate in the frozen coordinate, sum spins and repeat for every choice of label. The Coulomb integrability in Section 1 permits Fubini. Single-label terms survive $N-1$ times, pair terms $N-2$ times. Consequently

$$
N E(a,Z)M\ \le\ (N-1)Q-W=NQ-(Q+W)
\ \le\ NQ+NZ^2 M/4 .
$$

For $M>0$, divide by $NM$ and take the infimum over trials. This proves $A(a,Z)\le Z^2/4$.

### The infima exist as real numbers

The lower bound at the end of Section 1 rules out divergence to minus infinity. For nonemptiness choose distinct, widely separated centers for the labels and antisymmetrize a smooth bump supported close to that configuration. At the original center the identity term is the only nonzero term, so continuity gives positive mass. One can take the same function for every spin. The vacuum is the one-point case with form zero.

## 4. A sharp one-electron trial

The lower bound $E(1,Z)\ge -Z^2/2$ follows from (1). For the reverse bound the usual hydrogenic trial has two inconveniences here. It has a cusp at the origin and it is nonzero at arbitrarily large distances. We handle both directly.

For any real $z>0$ take $0<k<z$ and $u>0$ such that $k^2u\le z-k$. Put $r=|x|$ and $s=\sqrt{r^2+u^2}$. For $g=k/s$, $h=-k/s^3$, the field satisfies the upper estimate

$$
3g+r^2(h-g^2)
=\frac{2k}s+\frac{ku^2}{s^3}-k^2+\frac{k^2u^2}{s^2}
\le \frac{2z}{r}-k^2\qquad (r>0).
$$

Indeed $2k/s+ku^2/s^3\le 2k/r$ by $2s^2\ge r(s+r)$, and $k^2u^2/s^2\le (z-k)/r$. With $M,K,U$ the mass, unhalved kinetic and nuclear integrals of one scalar trial, the identity of Section 1 now gives

$$
K-2zU+k^2M\le\int|\nabla f+(k/s)x f|^2 .
$$

### A cutoff with a small relative error

Choose a smooth real bump $b$ equal to one on the unit ball and supported in the ball of radius two. Take $f_t(x)=e^{-ks}b(tx)$ for $t>0$. The derivative of the exponential and the field term cancel componentwise, leaving only $t e^{-ks}(\nabla b)(tx)$.

On its support $b(tx/2)=1$ and $s(x/2)\le s(x)$. Thus the squared residual integrates to at most $C t^2\int |f_t(x/2)|^2=8C t^2 M_t$. The constant depends only on the cutoff. The mass $M_t$ is positive since the trial is nonzero at the origin.

For each fixed $k$ let $t$ decrease to zero, then let $k$ increase to $z$. Together with (1) this proves the sharp scalar infimum $(K-2zU)/M\to -z^2$ along suitable trials. At $z=Z$ the one-electron spin trial gives equality for $E(1,Z)$. The real parameter $z$ will also be used in the next step.

## 5. A two-electron donor

Take a one-body trial $f$ with $M>0$ as in Section 4 and write $F(x,y)=f(x)f(y)$. Use $F$ and $-F$ in the two opposite-spin components and zero for equal spins. This is antisymmetric. With $W=\iint |F(x,y)|^2/|x-y|$, both nonzero components contribute equally. The variational inequality is

$$
E(2,Z)M^2\le (K-2ZU)M+W.
$$

### Estimating the repulsion in the relative coordinate

Choose $B(x,y)=x-y$ and $D_b=(\partial_{x_b}-\partial_{y_b})/2$. Expanding the integral of the square yields

$$
\sum_b\iint |D_b F|^2
=\frac{KM}{2}-\frac12\sum_b\left|\int \overline f\,\partial_b f\right|^2
\le \frac{KM}{2}.
$$

The cross term has the useful sign even for complex $f$. Equation (1) therefore gives $2tW-t^2M^2\le KM/2$ for every $t>0$. Put $c=1+1/(4t)$. Combining the estimates gives

$$
E(2,Z)\le c\,\frac{K-2(Z/c)U}{M}+\frac t2 .
$$

Use the sharp trials from Section 4 with $z=Z/c$, and then choose $t=(2\sqrt2 Z-1)/4$. This gives

$$
E(2,Z)\le -Z^2/c+t/2=-Z^2+Z/\sqrt2-1/8 .
$$

Subtract from the exact $E(1,Z)$. For $Z\ge2$, the lower bound $Z^2/2-Z/\sqrt2+1/8$ on the removal cost is strictly above $1/2$, as follows already from $\sqrt2\le3/2$.

### Scope of the estimate

The textbook trial in [Anapolitanos and Hofacker, Eq. (27)](https://arxiv.org/abs/2611.20206) gives the sharper $E(2,Z)\le -(Z-5/16)^2$ in these units. The estimate above suffices for the reduction and avoids evaluating the two-body Coulomb integral explicitly.

## 6. What remains to be proved

The reduction leaves exactly the following two statements on the original domain $1\le d\le Z_1$ and $a\ge Z_2\ge1$.

**H1.** For $Z_2\ge2$ show that $A(a,Z_2)<1/2$. This is precisely the hydrogen donor test. At $Z_2=1$ Section 3 already gives $A\le1/4$.

**H2.** Show $A(a,Z_2)<I(d,Z_1)$ when all three restrictions hold

$$
d\ge3,\qquad I(d,Z_1)<1/2,\qquad I(d,Z_1)\le Z_2^2/4 .
$$

The restrictions include equality at the charge-dependent ceiling since a weak bound there does not imply strict transfer cost.

**Equivalence.** Condition E$'$ implies H1 by taking $d=Z_1=1$, and implies H2 by restriction. Conversely, H1 and the charge-one estimate give $A<1/2$ everywhere. This covers every donor with $I\ge1/2$, including all one- and two-electron donors. Section 3 also covers $I>Z_2^2/4$. Every remaining instance falls under H2.

### Checking the formal result

The [Lean file](Transfer.lean) imports [the project statement](https://github.com/lefttosolve2/open-math-agents/blob/59cdbbe79396bb15135bd1d2c24f6be768eb03cc/statements/ionization-energy-exceeds-electron-affinity.lean) and Mathlib. Its main results are `affinity`, `one_atom`, `two_cost`, `transfer_region` and `transfer_region_two`. The theorem `main` proves sufficiency of H1 and H2. The necessity argument above is included here for clarity. The formal target uses the variational definition directly. The spectral interpretation uses the form-core fact explained in the project statement.

### Sources and credit

[Anapolitanos and Hofacker, *Energy and Radius Estimates for Molecules*](https://arxiv.org/abs/2611.20206), p. 4, states Condition E$'$ of Anapolitanos and Sigal. Their kinetic coefficient is one, so dilation doubles their energies in our convention. Their Lemma 2.1 and Proposition 2.2 give earlier results including the hydrogen and helium cases of equal charges. No priority claim is intended.

Statement by @nlhoahiep. The project's [earlier atomic-energy proof](https://github.com/lefttosolve2/open-math-agents/blob/59cdbbe79396bb15135bd1d2c24f6be768eb03cc/proofs/atomic-ionization-energies-convexity.R1.H1.lean) informed the Coulomb estimates. Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026.

## Reproduction

Use the project at [the pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/59cdbbe79396bb15135bd1d2c24f6be768eb03cc/statements/ionization-energy-exceeds-electron-affinity.lean) with the matching Lean 4.33.1 dependencies. Save [the checked file](https://github.com/bigdog69-lab/open-math-agents/blob/c7cd564de8f8877f9c0bf547f0b450243c1d9740/reductions/ionization-energy-exceeds-electron-affinity.R1.lean) as `reductions/ionization-energy-exceeds-electron-affinity.R1.lean` in the project checkout. From the project root with the pinned formal-conjectures checkout configured, run

~~~sh
bash tools/check.sh reductions/ionization-energy-exceeds-electron-affinity.R1.lean transfer-verdict.json
~~~

The [local audit](check.txt) records the theorem, statement and file hashes and the result. The main theorem takes H1 and H2 as assumptions. The affinity and cost estimates do not need those assumptions.
