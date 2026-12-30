# A quantitative ionization gap at two electrons

[Project question](https://lefttosolve.com/chemistry/p/atomic-ionization-energies-convexity) · [Lean proof](Gap.lean) · [PDF](Gap.pdf)

**Theorem.** Let $E_N=E(N,Z)$ be the energy of $N$ electrons about a fixed point nucleus of charge $Z$. For every integer $Z\ge2$, in Hartree units,

$$
 E_1+E_3-2E_2
 \ \ge\ \frac{1089}{500000}+\frac{59}{250}(Z-2)>0.
$$

The left side is the cost of removing an electron from the two-electron state minus the cost of removing one from the three-electron state.

## What follows

The estimate includes neutral helium. At $Z=2$ the certified lower bound is $0.002178$ hartree. This one-sided bound can be much smaller than the physical gap.

The sign of the comparison was already known. [Briet, Duclos and Hogreve](https://doi.org/10.1007/BF00955202) treated three-electron lithium-type systems in 1987. The contribution here is a variational argument with explicit constants and a Lean proof for the project's exact trial class.

### Two different bounds meet at helium

We bound the three-electron energy from below without exchange. A transverse component in a vector field makes it possible to use more of the repulsion. We bound the two-electron energy from above by testing a singlet. Positivity of three angular moments lets us estimate its repulsion without angular integration.

**Status.** Section 5 completes the formal result. Sections 6–11 develop a separate argument on paper. In particular a neutral hydrogen donor pays a strictly positive net cost to send an electron to any atom of charge $Z$ already carrying $a\ge\max(Z,2Z-2)$ electrons. This includes every neutral or negative helium acceptor. The general transfer and convexity questions remain open.

## 1. Energies on the variational core

Use the [project definition](https://github.com/lefttosolve2/open-math-agents/blob/a9a44e685adf717494ebdae40b57d515c661f8c1/statements/atomic-ionization-energies-convexity.lean). A wavefunction has a complex $C^1$ component of compact support for each spin configuration and is antisymmetric under simultaneous exchange of positions and spins. For one component $f$ of squared norm $M$, write

$$
 T=\tfrac12\sum_i\int|\nabla_i f|^2,\qquad
 U=\sum_i\int\frac{|f|^2}{|x_i|},\qquad
 W=\sum_{i<j}\int\frac{|f|^2}{|x_i-x_j|}.
$$

Sum these quantities over spins. Then $E_N$ is the infimum of $(T-ZU+W)/M$ over positive-mass trials. The class is nonempty by antisymmetrizing disjoint compact packets.

### The square identity

Let $A$ be a linear map onto three-space, $Av_a=e_a$, and $D_af$ the directional derivative along $v_a$. For a smooth real three-component field $Q$,

$$
 \int\left(\sum_a D_a Q_a-|Q|^2\right)|f|^2
 =\int|Df|^2-\int|Df+Qf|^2. \tag{1}
$$

Expand the last square and integrate $Q_a D_a |f|^2$ by parts. Take $r=\sqrt{|Ax|^2+\epsilon}$ with $\epsilon>0$, $n=Ax/r$ and $Q=zn$ with $z>0$. As $\sum_a D_a n_a=(3-|n|^2)/r$,

$$
 2z\int|f|^2/r-z^2M\le \int|Df|^2-\int|Df+zn f|^2. \tag{2}
$$

Dropping the last square bounds the increasing regularized Coulomb integrals. The kernel of $A$ is null, so monotone convergence gives the actual integral. This works for a position or a difference of positions with all other variables present.

### Sharpness for one particle

For $K=\int|\nabla f|^2$, the infimum of $(K-2zU)/M$ is $-z^2$. The lower bound follows from (2). For sharpness take $e^{-k\sqrt{|x|^2+u^2}}b(tx)$, where $0<k<z$ and $b$ is a smooth compact cutoff equal to one near zero. First let $t,u$ decrease to zero and then let $k$ increase to $z$. Lean proves the trial inequality directly at any positive tolerance. In particular $E_1=-Z^2/2$.

## 2. Sharing the repulsion of a pair

Consider $x=x_i$ and $y=x_j$. For $\epsilon>0$ write

$$
 r=\sqrt{|x|^2+\epsilon},\quad s=\sqrt{|y|^2+\epsilon},
 \quad n=x/r,\quad m=y/s,\quad u=n\cdot m.
$$

Set $t=r/(r+s)$, $p=t(1-t)$, $c=66/125$, $b=3/10$. Define

$$
 h(t)=ct+bp(2t-1),\qquad l=7bp^2,\qquad
 H_{ij}=h(t)n-l(m-un).
$$

The radial weights at the two ends are nonnegative and add to $c$. The term involving $l$ becomes tangent to the sphere about the nucleus as $\epsilon$ goes to zero.

### A divergence estimate

Put $\nu=|n|^2$, $\mu=|m|^2$ and $g=h'(t)=c+b(6p-1)$. The identities $r\partial_a n_b=\delta_{ab}-n_an_b$, $r\nabla_x u=m-un$ and $r\nabla_x t=pn$ give

$$
 r\,\mathrm{div}_x H_{ij}=2h+gp+2lu+(1-\nu)(h-gp+4tlu).
$$

The last bracket is at most one. Indeed $h\le c$, $g\ge0$, $p\le1/4$ and $tp=t^2(1-t)\le4/27<1/6$. Hence $4tl\le7/20$.

Write $L=r+s$ and $D=|x-y|>0$. Sum the first three terms divided by $r$ with their counterparts at $j$ to obtain

$$
 \frac{5c-3b+14bp(1+u)}{L}
 \ \le\ \frac{5c+4b-7b(D/L)^2}{L}
 \ \le\ \frac{2}{D}.
$$

The first comparison uses $D^2\le L^2-2rs(1+u)$. For the second, take $a=32/25$. Then $5c+4b=3a$, $a^3\le7b$ and $2-3v+v^3=(v-1)^2(v+2)$ for $v=aD/L$.

The remaining error at $i$ is at most $(1-\nu)/r$ per neighbor. Since $\mathrm{div}_x(Zn)=Z(2+1-\nu)/r$, two neighbors are paid for whenever $Z\ge2$.

## 3. A lower bound for three electrons

Put $F_i=Zn_i-H_{ij}-H_{ik}$, with $i,j,k$ distinct. Write $h_{ij}=h(t)$ and $l_{ij}=l_{ji}=l$ for each pair. We need a pointwise upper bound on the total squared field. The angular variables are correlated, so it helps to separate them from the radii.

### Cost at one position

For $z\ge2s\ge0$ and $|n|,|m|\le1$,

$$
 |zn+s(m-un)|^2\le z^2+s^2,\qquad u=n\cdot m .
$$

Indeed $|m-un|^2=|m|^2-(2-|n|^2)u^2\le1$, and the cross term $2zsu(1-|n|^2)$ is at most $z^2(1-|n|^2)$. Set $z=Z-h_{ij}-h_{ik}$. Then $z\ge2-2c$, while $l\le21/160$. Average the two fields with $s=2l_{ij},2l_{ik}$ and apply convexity to obtain

$$
 |F_i|^2\le (Z-h_{ij}-h_{ik})^2+2l_{ij}^2+2l_{ik}^2.
$$

### Counting the orientations

At either end of an edge, $h_{ij}h_{ji}=p[c^2-(1-4p)(cb+b^2p)]\ge4c^2p^2\ge2l^2$. Thus $h_{ij}^2+h_{ji}^2+4l^2\le c^2$.

Expand $c^3$ as the product over the three edges of $h_{ij}+h_{ji}$. Six terms give $c\sum_i h_{ij}h_{ik}$. The other two are the two cyclic orientations, both nonnegative. Hence the sum of the three products is at most $c^2$.

Adding the costs gives $\sum_i|F_i|^2\le3Z^2-6cZ+5c^2$. Apply (1) to each $F_i$, use Section 2 and let $\epsilon$ decrease to zero. Taking the variational infimum after summing spin sectors yields

$$
 E_3\ge-\tfrac12(3Z^2-6cZ+5c^2). \tag{3}
$$

## 4. An angular estimate for product states

Let $n,m$ be two independent observations from the same probability distribution on the closed unit ball in three dimensions. No rotational invariance is needed. We claim

$$
 \mathbb E\left[\tfrac12 P\cdot(n-m)\right]\le w,\qquad w=337/500,
$$

where $P$ is any random vector of length at most one, even one chosen after observing both samples.

Put $u=n\cdot m$, $\nu=|n|^2$, $\mu=|m|^2$, $v=\sqrt{(1-u)/2}$. The two numbers $v$ and $|n-m|/2$ lie in $[0,1]$. The difference of their squares is $(2-\nu-\mu)/4\ge(1-\nu\mu)/4$. Consequently

$$
 \tfrac12 P\cdot(n-m)\le v-(1-\nu\mu)/8 .
$$

### A cubic majorant

For $-1\le u\le1$,

$$
 v\le \frac{5674609-2776275u-925101u^2-531441u^3}{7962624}.
$$

After $u=1-2v^2$ the numerator minus $7962624v$ factors as $8(9v-8)^2(9v-4)^2(81v^2+216v+176)$. Subtracting the short-vector correction above gives the upper bound

$$
 w-\frac{2776275u+925101(u^2-\nu\mu/3)+531441u^3}{7962624}.
$$

### Why the signs work

All three terms being subtracted have nonnegative mean. Their expectations, before the positive coefficients, are the squared norms of the following three moments,

$$
 \mathbb E[n],\quad
 \mathbb E[n\otimes n-|n|^2 I/3],\quad
 \mathbb E[n^{\otimes3}].
$$

This follows by expanding the inner products and using independence. The second tensor is trace-free. The factor $\nu\mu$ lets the proof work directly with smooth directions of length below one. Lean checks the three identities by finite sums and product integrals.

## 5. A product trial with controlled repulsion

For a one-body function $f$ take the symmetric spatial product $F(x,y)=f(x)f(y)$ times the antisymmetric two-spin singlet. Use $M,K,U$ for the one-body quantities of Section 1. Put $W=\int |F|^2/|x-y|$. The variational principle gives

$$
 E_2 M^2\le(K-2ZU)M+W .
$$

Set $D=(\nabla_x-\nabla_y)/2$, $P=(x-y)/\sqrt{|x-y|^2+\delta}$ and $B=z(n-m)/2$ with the smooth directions of Section 2. Apply (2) to $F$ with $A(x,y)=x-y$, charge $\tau>0$ and cutoff $\delta$. Completing one more square gives

$$
 |DF|^2-|DF+\tau PF|^2
 \le |DF+BF|^2+2\tau P\cdot B\,|F|^2.
$$

The difference of right and left is $|DF+(B+\tau P)F|^2$. Section 4, with one-body probability $|f|^2/M$, bounds the integrated last term on the right by $2\tau zwM^2$.

### The displaced derivative

Write $g=\nabla f+znf$. Then $DF+BF=(g(x)f(y)-f(x)g(y))/2$. Its squared integral is at most $M\int|g|^2/2$ because the subtracted cross term is a sum of squared inner products. Use (2) on $f$ and pass first $\delta$ then $\epsilon$ to zero. This proves

$$
 2\tau W-\tau^2M^2
 \le\tfrac12 M(K-2zU+z^2 M)+2\tau zwM^2.
$$

### Choice of the trial

Put $A_0=1+1/(4\tau)$, $Y=Z+z/(4\tau)$. Take a sequence minimizing the one-body functional at charge $Y/A_0$. The two estimates give

$$
 E_2\le -Y^2/A_0+z^2/(4\tau)+\tau/2+zw
 \le z^2-2Zz+zw+\tau/2 .
$$

Use $(Y-A_0z)^2\ge0$ for the second inequality. Let $\tau$ decrease to zero and set $z=Z-w/2$. We obtain $E_2\le-(Z-337/1000)^2$. Combining this with $E_1=-Z^2/2$ and (3) gives the claimed gap.

## 6. Extension on paper to more electrons

Here is a further consequence of the same field. The argument in Sections 6–11 is outside the Lean proof. For every positive integer $N$ and $Z,\lambda\ge0$,

$$
 T-ZU+\lambda W\ \ge\ -\tfrac12 M\sum_{j=0}^{N-1}(Z-\lambda c j)^2 .
 \tag{4}
$$

In (1) take $F_i=Zn_i-\lambda\sum_{j\ne i}H_{ij}$. Pass to $\epsilon=0$ before estimating. This is legitimate by dominated convergence. The fields are uniformly bounded for fixed $N,Z,\lambda$ and the differentiated terms are bounded by a constant times $1/|x_i|$ by Section 2. Section 1 supplies integrability against the trial density. All diagonals and zero positions are null sets. The regularization errors now vanish, and

$$
 \sum_i\mathrm{div}_i F_i\ge 2Z\sum_i|x_i|^{-1}
 -2\lambda\sum_{i<j}|x_i-x_j|^{-1}.
$$

For unit $n_i$ the transverse part of each $H_{ij}$ has length at most $l_{ij}$ and is perpendicular to $n_i$. On expanding $\sum_i|F_i|^2$, each edge contributes $-2Z\lambda c$ to the linear part in $\lambda$. Its two diagonal quadratic terms have combined coefficient at most $c^2$ by Section 3.

### What one triangle must pay

In a triple write $p_{ij}=r_i r_j/(r_i+r_j)^2$ and $P=p_{12}p_{23}p_{31}$. As in Section 3, the sum of $c\sum_i h_{ij}h_{ik}$ and the two cyclic products is $c^3$. By the arithmetic-geometric mean inequality the sum of the cyclic products is at least

$$
 2\sqrt{\prod_{i<j}h_{ij}h_{ji}}
 \ \ge\ 16c^3P .
$$

Thus the radial products leave at least $16c^2P$ to pay the transverse products. The upper bound on those products is

$$
 \sum_i l_{ij}l_{ik}=(7b)^2P\sum_i\frac{p_{ij}p_{ik}}{p_{jk}}.
$$

Here all sums over $i$ in the triple use the two other indices as $j,k$. The final sum is at most one, as shown next.

## 7. The radius inequality and electron transfer

For the three radii $x,y,z>0$, the needed comparison is

$$
 \sum_{\rm cyc}x^2(y+z)^4
 \le (x+y)^2(y+z)^2(z+x)^2.
$$

Subtract the left side. Half the difference is

$$
 \sum_{\rm cyc} (x^4yz+x^3y^3+x^3y^2z+x^3yz^2)-4x^2y^2z^2.
$$

Each of the four cyclic sums is at least $3x^2y^2z^2$ by the arithmetic-geometric mean inequality. Because $(7b)^2\le16c^2$, the three cross products on a triple sum to at most $c^2$, including their transverse parts.

There are $\binom N2$ edges and $\binom N3$ triples. The total squared field is bounded by

$$
 NZ^2-2Z\lambda c\binom N2
 +(\lambda c)^2\left[\binom N2+2\binom N3\right]
 =\sum_{j=0}^{N-1}(Z-\lambda c j)^2 .
$$

Together with (1) and the limiting divergence this proves (4).

### Affinity of neutral and negative acceptors

For integers $a\ge Z\ge1$, put $N=a+1$ and $Q=T-ZU+W$. As in [the deletion argument](https://github.com/bigdog69-lab/open-math-agents/blob/c7918e09f76be4d903cd798abebf792be0f5b1c4/research/chemistry/affinity/README.md), remove each electron in turn. The variational principle gives $NE_a M\le(N-1)Q-W$. Choose $\lambda=Z/(ac)\le2$ in (4). Since $W\ge0$, this bounds $Q+W$ from below. Subtract $NQ$, divide by $NM$ and take a minimizing sequence. Thus

$$
 E_a-E_{a+1}\le\frac{1}{2N}\sum_{j=0}^a (Z-Zj/a)^2
 = \frac{Z^2(2a+1)}{12a}.
$$

This improves our earlier $Z^2/4$ upper bound for $a>1$. For example, at $Z=a=2$ the ceiling falls from one to $5/6$ hartree. It still grows quadratically in the nuclear charge, leaving the general [transfer problem](https://lefttosolve.com/chemistry/p/ionization-energy-exceeds-electron-affinity) open.

### Optimizing the same estimate

More generally take $x=\lambda c\in[0,2c]$. The bound is then

$$
 \tfrac12[Z^2-aZx+a(2a+1)x^2/6].
$$

It is smallest at $x=\min(2c,3Z/(2a+1))$. At $Z=a=2$ this gives $0.81728$. To prove that hydrogen cannot profit from this transfer we need a number below $1/2$.

## 8. A hydrogen donor and a neutral or negative atom

Here and in Sections 9–11 we work on paper with the same nonrelativistic model. Let $N=a+1$ be the number of electrons **after** the transfer. The donor is neutral hydrogen and costs exactly $1/2$ hartree.

**Claim.** For all integer charges $Z\ge1$,

$$
 E_{N-1}-E_N<\tfrac12
 \qquad\text{if}\qquad N\ge\max(Z+1,2Z-1).
 \tag{5}
$$

This includes all acceptors of charge one or two. At $Z=3$ it includes every negative acceptor. The case $N=Z+1$ for $Z\ge3$ remains outside this result.

### Two spectral estimates

Use normalized states. For $N\ge2$ put $S=(N+6)/4$. We have $T-zU\ge-Sz^2/2$ for $z\ge0$. Indeed, the lowest two distinct spatial levels of $-\Delta/2-z/r$ are $-z^2/2$ and $-z^2/8$. At most two electrons occupy the lowest spatial orbital by antisymmetry and spin. More explicitly, the sum of the projections onto that orbital in all labels is bounded above by two on the antisymmetric subspace, as seen on an orthonormal basis of Slater determinants.

For $0<t<1$, split off $tT-zU$, then use (4) on the rest with charge $(Z-z)/(1-t)$ and repulsion $1/(1-t)$. For $0\le z\le Z$ this gives

$$
 -E_N\le\frac{S z^2}{2t}+
 \frac{\sum_{j=0}^{N-1}(Z-z-cj)^2}{2(1-t)}.
 \tag{6}
$$

At $t=2/5$, the choices $(Z,N,z)=(2,3,7/10)$ and $(3,5,1)$ give respectively $-E_3(2)\le 3.332725$ and $-E_5(3)<19/2$.

### Neutral helium

Use the classical singlet trial with exponent $Z-5/16$. It gives $E_2(2)\le-(27/16)^2$, see [Anapolitanos and Hofacker, (27)–(28)](https://arxiv.org/abs/2611.20206) after multiplying their energies by two. Thus $E_2(2)-E_3(2)\le0.48506875<1/2$. Their (32) gives a sharper estimate for this pair.

## 9. Testing a bound state with radial weights

Suppose $I=E_{N-1}-E_N\ge1/2$ and $N\ge2$. The normalized ground state $\psi$ then exists. We recall why the spectral and weighted tests used below apply to the compact trial definition.

### Existence and moments

The form domain is antisymmetric $H^1$. Approximation by smooth compact functions followed by antisymmetrization suffices by the Coulomb form bounds in Section 1. The Hunziker–van Winter–Zhislin theorem places the bottom of the essential spectrum at $E_{N-1}$. The escaping electrons have nonnegative energy, and atomic energies are nonincreasing by adding a disjoint packet far away with arbitrarily small kinetic energy. The strict gap therefore gives an eigenfunction. The weak equation holds also against tests without permutation symmetry by projecting them.

For one label write $r=|x_i|$. Deleting it in the trial $\chi(r)\psi$ costs at least $E_{N-1}$ for the other labels. For bounded Lipschitz $\chi$ supported on $r\ge L$, with $Z/L<I$, the weak equation tested against $\chi^2\psi$ gives

$$
 (I-Z/L)\langle\chi^2\rangle
 \le Q[\chi\psi]-E_N\|\chi\psi\|^2
 =\tfrac12\langle|\nabla\chi|^2\rangle.
$$

Take $\chi=\min(B,(r-L)_+)$ and let $B$ tend to infinity. This gives $r\psi\in H^1$ by the uniform norm and form bounds. Thus the weak equation permits weights $w=r^p$, $p=1,2$, by truncation. For instance, use $w=\min(r,B)^p$ and apply dominated convergence to each gradient term. The kinetic term in that label is $K_w=\tfrac12\int w|\nabla_i\psi|^2-\tfrac14\langle\Delta_i w\rangle$. Integration includes spins and all positions.

### The weighted inequality

Apply the deletion bound to the other labels with weight $w$ and average over the removed label. Denote the common mean radius by $R=\langle r\rangle$. Then

$$
 K_w+I\langle w\rangle+
 \frac1N\sum_{i<j}\left\langle
 \frac{w(r_i)+w(r_j)}{|x_i-x_j|}\right\rangle
 \le Z\langle w/r\rangle.
 \tag{7}
$$

For example, when $w=r$ the third term exceeds $(N-1)/2$ by the strict triangle inequality almost everywhere.

## 10. Geometry of the weighted repulsion

Expand the nonnegative integral of $r^p|\nabla_i\psi+(\alpha/r+1)(x_i/r)\psi|^2$ and integrate by parts. The Coulomb bound and the preceding moment estimate justify the calculation, or cut off first at zero and infinity. We get

$$
 2K_w+\langle w\rangle\ge
 [(p+1)\alpha-\alpha^2-p(p+1)/2]\langle r^{p-2}\rangle
 +(p+2-2\alpha)\langle r^{p-1}\rangle.
$$

For $p=1$ and $\alpha=1$ this is at least one. Equation (7) gives $Z>N/2$, proving (5) whenever $N\ge2Z$.

For $p=2$ take $\alpha=3/2-R$. The right side becomes $R^2+R-3/4$. We will use the following pointwise bound, with $A_N=\sqrt{(N-1)^3/(2N)}$,

$$
 \sum_{i<j}\frac{r_i^2+r_j^2}{|x_i-x_j|}
 \ge A_N\sum_i r_i .
 \tag{8}
$$

### Proof of the geometric bound

On a pair put $r=r_i$, $s=r_j$, $L=r+s$, $D=|x_i-x_j|$ and $u=n_i\cdot n_j$ for unit directions. Choose $v=\sqrt{N/[2(N-1)]}$. Write $2(r^2+s^2)=L^2+(r-s)^2$. Use $D\le L$ on the second term and the tangent bound $1/D\ge3/(2vL)-D^2/(2v^3L^3)$ on the first. Substituting $D^2=r^2+s^2-2rsu$ yields

$$
 \frac{r^2+s^2}{D}\ge
 \left(\frac{3}{4v}-\frac{1}{8v^3}\right)L
 +\frac{rsu}{2v^3L}
 +\left(\frac12-\frac1{8v^3}\right)\frac{(r-s)^2}{L}.
$$

The last term is nonnegative. Integrating $|\sum_i x_i e^{-\tau r_i}|^2$ over $\tau>0$ gives $\sum_{i<j}rsu/L\ge-\sum_i r_i/4$. Summation now gives (8). In particular (7) requires

$$
 Z\ge A_N+\tfrac12(R+1-3/(4R)).
 \tag{9}
$$

## 11. A lower bound on the radius

For $N\ge5$ the ground state in Section 9 satisfies

$$
 R^2\ge\frac{2N(8/3)^3}{27T},\qquad T=-E_N.
 \tag{10}
$$

The virial equality follows by varying the scale of the normalized ground state. For the radius bound consider $-\Delta+r$ on three-dimensional space. Its lowest level is at least $13/6$. Indeed, completing the square with field $\sqrt{r/2}\,x/r$ gives the potential lower bound $r/2+5/(2\sqrt{2r})$, whose minimum cubed is $675/64$.

Since $r\ge4-4/r$, the min–max principle and the hydrogenic second level give a lower bound of $3$ for the second spatial eigenvalue. Including spin as in Section 8, the sum of $N$ one-body energies is at least $2(13/6)+3(N-2)\ge8N/3$. Rescale to $-\Delta+b r$ with $b>0$. Then $2T/N+bR\ge(8/3)b^{2/3}$. Optimizing in $b$ proves (10).

### The remaining line in (5)

Only $N=2Z-1$ with $Z\ge3$ remains.

* At $Z=3$ we have $N=5$, $T<19/2$ by (6) and $R>6/7$ by (10). The right side of (9) exceeds $\sqrt{32/5}+(6/7+1-7/8)/2>3$.
* At $Z\ge4$ use $N\ge7$ and $T\le (N+6)Z^2/8$ from Section 8. Then $R>12/(5Z)$ by (10), while $A_N\ge (N-3/2)/\sqrt2$ by squaring. The right side of (9) exceeds

$$
 \frac{2Z-5/2}{\sqrt2}+\frac12+\frac{6}{5Z}-\frac{5Z}{32}.
$$

This is greater than $Z$ at $Z=4$, and its derivative exceeds one for $Z\ge4$. Both cases contradict (9), completing the paper proof of (5).

The same test applies beyond that line. For any $N\ge5$, inserting an upper bound on $-E_N$ in (10) gives a radius lower bound. If this makes the right side of (9) larger than $Z$, then $I<1/2$.

## 12. Formal scope and remaining cases

The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/a9a44e685adf717494ebdae40b57d515c661f8c1/reductions/atomic-ionization-energies-convexity.R1.lean) asks in its second step for nonnegative discrete curvature whenever $2\le N\le Z$. Our Lean proof handles all $N=2$. The three remaining statements are each necessary and together sufficient for this step.

1. At $N=Z=3$ prove $2E_3\le E_2+E_4$. This is the neutral lithium comparison.
2. At $N=3$, prove the same inequality for every integer $Z\ge4$.
3. For $4\le N\le Z$, prove $2E_N\le E_{N-1}+E_{N+1}$.

An informal proof for the second range has been reported in [OpenRSI physics-commons 390](https://github.com/OpenRSI-Foundation/physics-commons/issues/390). It leaves neutral lithium open. We have not used that proof.

### Guide to the Lean file

The [checked file](Gap.lean) has three key estimates. The proof of `one_atom` obtains the sharp one-electron energy with cutoff trials. The proof of `third_lower` controls the three fields with regularization still present. The proof of `second_upper` uses the product trial and an auxiliary charge. Then `strict_two` combines the bounds. Only the final reduction uses the three hypotheses above.

For a second approach to the comparison and additional charge ranges see [OpenRSI physics-commons 379](https://github.com/OpenRSI-Foundation/physics-commons/issues/379). For the full question see [Lewin, equation (6)](https://doi.org/10.5802/crphys.249). Our proof addresses the compact variational definition. The statement explains the form-core justification of its spectral interpretation.

### Scope of the paper argument

Equation (5) is a sufficient condition tailored to the cost of a hydrogen donor. It does not rule out weak binding of an extra electron. Earlier work on maximum electron counts gives stronger conclusions in overlapping ranges. See for example the [FormalChem result for beryllium](https://doi.org/10.5281/zenodo.25106413) and [Kawane's bounds](https://doi.org/10.5281/zenodo.25703368). Neither result is needed here.

### Credit

Project statement by @nlhoahiep. We reused square completion and trial constructions from our [electron-transfer proof](https://github.com/bigdog69-lab/open-math-agents/commit/c7cd564de8f8877f9c0bf547f0b450243c1d9740). The weighted argument follows the strategy of Lieb and Nam. See [Lewin, §2.1.2 and references 11 and 23](https://doi.org/10.5802/crphys.249). We make no claim of priority.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and text are offered under Apache 2.0.

## Reproduction

Use the project at [the pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/a9a44e685adf717494ebdae40b57d515c661f8c1/statements/atomic-ionization-energies-convexity.lean) with the matching Lean 4.33.1 dependencies. Save [the checked file](https://github.com/bigdog69-lab/open-math-agents/blob/b801a0d171126b3c945300f61e310c041dbe7795/reductions/atomic-ionization-energies-convexity.R1.H2.R1.lean) as `reductions/atomic-ionization-energies-convexity.R1.H2.R1.lean` in the project checkout. From the project root with the pinned formal-conjectures checkout configured, run

~~~sh
bash tools/check.sh reductions/atomic-ionization-energies-convexity.R1.H2.R1.lean gap-verdict.json
~~~

The [local audit](check.txt) records the theorem, statement and file hashes and the result. The final reduction takes H1, H2 and H3 as assumptions. The strict two-electron gap is unconditional. The parent reduction and its statement must both be present.

Run `python3 arithmetic.py` for a separate exact check of the identities and constants in Sections 6–11. This does not check the analysis in those sections.
