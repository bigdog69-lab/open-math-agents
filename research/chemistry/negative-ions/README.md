# When adding an electron leaves the energy unchanged

[Read the PDF](Bounds.pdf) · [Local audit](check.txt) · [Check the polynomial bounds](verify.py)

**Theorem.** Write $E(n,Z)$ for the variational ground energy of $n$ electrons at one fixed nucleus of integer charge $Z\ge1$. For every $n$ with $5n\ge7Z+5$,
$$
 E(n+1,Z)=E(n,Z).
$$
The equality also holds for $(Z,n)=(1,2),(3,5),(4,6)$.

## What follows

The general bound stops binding at or before $\lceil 7Z/5\rceil+1$ electrons. For hydrogen, lithium and beryllium the sharper counts are $2,5,6$. None of these statements asserts binding up to the cutoff.

Beryllium is the most delicate case treated here. We compare seven electrons with six by using the same trial function in seven different deletion inequalities. Combining them requires both a lower bound on electron repulsion and an upper bound on the occupation of a single spatial orbital. The final inequality has a rational margin of $1/200$ in a weighted quadratic form.

The arguments concern the compact, antisymmetric spin trial space in the Left to Solve statements. All numerical inequalities used in the proofs have exact certificates. The proofs formalize partial results for the ionization and atomic convexity problems. Earlier work and the remaining cases are discussed in sections 12 and 13.

## 1. The trial space and the direction that is hard

Use atomic units. For $N$ electrons let $x_i\in\mathbb R^3$, $r_i=|x_i|$, $d_{ij}=|x_i-x_j|$, and $s_i$ take one of two spin values. The potential and quadratic form are
$$
\begin{aligned}
 V_N(x)&=-Z\sum_i r_i^{-1}+\sum_{i<j}d_{ij}^{-1},\\
 Q_N(\psi)&=\sum_s\int\left(\tfrac12\sum_i|\nabla_i\psi_s|^2+
             V_N|\psi_s|^2\right)\,dx .
\end{aligned}
$$
Every component is complex-valued, continuously differentiable and compactly supported. Exchanging two pairs $(x_i,s_i)$ changes the sign. The energy is the infimum of $Q_N(\psi)/\|\psi\|^2$ over trials of nonzero norm. Coincidences and the nucleus are null sets. The proofs check integrability of the singular terms before integrating pointwise estimates.

### An electron arbitrarily far away

One direction holds for all electron counts,
$$
E(n+1,Z)\le E(n,Z).
$$
Enclose an $n$-electron trial in a ball of radius $\rho$ about the origin in each coordinate. Add a bump supported in a ball of radius $a$ whose center is at distance $\rho+2a$ from the origin. Antisymmetrize over the choice of the distant electron. Different choices have disjoint supports up to null boundaries. The original norm and energy acquire the same multiplicative factor.

The added kinetic contribution per unit norm is bounded by $100/a^2$, and the interaction with the other electrons by $n/a$. The nuclear term can only help. Letting $a$ tend to infinity and taking the infimum gives the comparison. The construction in `Convexity.lean` adapts the electron padding argument by derek1403.

### The remaining direction

Set $N=n+1$ and $E=E(n,Z)$. We prove $Q_N(\psi)\ge E\|\psi\|^2$ uniformly over all trials. An eigenvector at the infimum is never needed.

## 2. Divide before deleting an electron

Let $R=\sum_i r_i^2$. Choose nonnegative constants $a,b$ with $Na+b>0$. Set
$$
 w_i=r_i^2+a,\qquad S=\sum_i w_i+b,\qquad f=\psi/\sqrt{S}.
$$
The multiplier is symmetric and smooth. At fixed $(x_i,s_i)$ the other $n$ variables of $f$ form an admissible trial. Write $m=|f|^2$ and $K_i=|\nabla_i f|^2$, and let integrals include the spin sum. Thus
$$
 L_i=\int w_i\left[\tfrac12\sum_{j\ne i}K_j+(V_{\widehat i}-E)m\right]\ge0,
$$
where $V_{\widehat i}$ omits electron $i$ and all its interactions. The inequality still holds when a slice is identically zero.

### Exact balance

Expanding the gradient gives
$$
 |\nabla_i\psi|^2=S K_i+x_i\cdot\nabla_i m+\frac{r_i^2}{S}m .
$$
Integration by parts replaces $x_i\cdot\nabla_i m$ by $-3m$ under the integral. Subtract the $L_i$ and collect each pair once. With $B=a+b$ the result is
$$
\begin{aligned}
 Q_N(\psi)-E\|\psi\|^2
  &=\sum_i L_i+\sum_i\int\left[\tfrac12(r_i^2+B)K_i-
      \left(\frac{BZ}{r_i}+\tfrac32\right)m\right]\\
  &\quad+\int\left[\sum_{i<j}\frac{r_i^2+r_j^2+2a+b}{d_{ij}}
       -Z\sum_i r_i+\frac{R}{2S}-bE\right]m .
\end{aligned}
$$
For example, the pair $ij$ is absent from two deletions. This leaves the two associated weights and the unallocated constant $b$. The factor $R/(2S)$ comes from differentiating the square root.

In the general proof we take $b=0$. At seven electrons of beryllium we take $a=0$ and exploit both $-bE$ and the exclusion principle.

## 3. How an angular correction helps every pair

Set $L=r+s$, $X=x\cdot y$ and $d=|x-y|$ for a pair, with $r=|x|$ and $s=|y|$. Suppose a symmetric kernel $G$ satisfies
$$
 \sum_{i,j}G(x_i,x_j)\ge0,\qquad G(x,x)=2h|x|.
$$
If every distinct pair satisfies
$$
 \frac{r^2+s^2+2a+b}{d}\ \ge\
 \frac{Z+h}{n}L+c+G(x,y),
$$
then summation over $i<j$ gives a lower bound of $Z\sum_i r_i+Nnc/2$. Indeed, $\sum_{i<j}G(x_i,x_j)\ge-h\sum_i r_i$, and each radius occurs $n=N-1$ times. The constant $c$ may depend on the whole configuration if it is common to all pairs.

### Four positive kernels

We use nonnegative linear combinations, with coefficients $\lambda_j$ in the displayed order, of
$$
 \frac{X}{L},\qquad \frac{4rs X}{L^3},\qquad
 \frac{X^2-r^2s^2/3}{L^3},\qquad
 \frac{X^3-3r^2s^2 X/5}{L^5}.
$$
Each numerator is a Gram kernel. The first two come from $x$ and $2|x|x$. The third comes from $x\otimes x-r^2I/3$. For the last, subtract from $x_i x_j x_k$ the tensor $r^2(x_i\delta_{jk}+x_j\delta_{ki}+x_k\delta_{ij})/5$.

For $r,s>0$, $1/(r+s)$ is positive semidefinite. One elementary proof removes a radius $u$ using
$$
 \frac1{r+s}=\frac{r-u}{r+u}\frac{s-u}{s+u}\frac1{r+s}
       +\frac{2u}{(r+u)(s+u)}.
$$
The first summand loses the row at $u$ and the second has rank at most one. Products preserve positivity. Direct evaluation gives $h=\lambda_1/4+\lambda_2/4+\lambda_3/24+\lambda_4/160$.

## 4. A uniform cost of 59/100

Choose $a=3/(4Z^2)$ and $b=0$. Fix one coordinate and write its wave function as $v(x)$. We claim
$$
 \int (r^2+a)|\nabla v|^2\ \ge\
 \int\left(\frac{2aZ}{r}+\frac{91}{50}\right)|v|^2 .
$$
After the factor $1/2$ in section 2, the residual cost is $3/2-91/100=59/100$ per electron.

### A square with a variable coefficient

Let $t=Zr$, $d_\epsilon=\sqrt{r^2+\epsilon}$ and
$$
 A(t)=\frac{37}{20}-\frac{27}{16(9/4+t^2)},\qquad
 g(r)=A(t)+\frac{aZ}{d_\epsilon}.
$$
Integrating the nonnegative square $(r^2+a)|\nabla v+g x v/(r^2+a)|^2$ by parts bounds the left side below by the integral of
$$
 \left(3g+rg'-\frac{r^2g^2}{r^2+a}\right)|v|^2 .
$$
Since $d_\epsilon\ge r$ and $A\ge0$, the coefficient is at least
$$
 \frac{2aZ}{d_\epsilon}+3A+\frac{27t^2}{8(9/4+t^2)^2}
     -\frac{(tA+3/4)^2}{t^2+3/4}.
$$
The last three terms sum to at least $91/50$. Clearing positive denominators reduces the inequality to nonnegativity of
$$
\begin{aligned}
 &1968t^6-17760t^5+52320t^4-63720t^3\\
 &\qquad+65016t^2-53460t+17739 .
\end{aligned}
$$
The Lean lemma `sextic_positive` gives a rational sum of four polynomial squares with positive multipliers. Finally let $\epsilon\downarrow0$. Compact support and local integrability of $1/r$ justify the limit. The formal argument proves the needed Coulomb integrability for the full trial space.

## 5. The general no-binding range

Continue with $a=3/(4Z^2)$ and $b=0$. Normalize the variables by
$$
 t=d/L,\quad u=(r-s)^2/d^2,\quad p=rs/L^2=(1-ut^2)/4,\quad
 z=X/L^2=(1-2p-t^2)/2.
$$
The triangle inequalities put $(t,u)$ in the unit square. The kernel divided by $L$ becomes
$$
 W=\lambda_1 z+4\lambda_2 pz+\lambda_3(z^2-p^2/3)
       +\lambda_4(z^3-3zp^2/5).
$$
Use $\lambda=(13/24,37/24,77/16,32/3)$, so $h=1513/1920$. Put $A=5/7$ and $B=(7/30)A^2$. The exact polynomial estimate is
$$
 1-2p\ \ge\ t\left[A+Bt+\frac{(1-t)^6}{20}+W\right].
$$
We split $u$ at $3/10$ and express the residual in the degree-three Bernstein basis on each interval. The seven distinct coefficient polynomials in $t$ have nonnegative degree-seven Bernstein coefficients after subdivision.

### Paying the diagonal

For $n\ge4$ and $5n\ge7Z+5$,
$$
 Z\le A(n-1),\qquad Z^2\le A^2(n^2-7n/4).
$$
The auxiliary inequality $h-A-7Bt/4\le (1-t)^6/5$ gives
$$
 (Z+h)/n+\tfrac7{30}(Z/n)^2t\le A+Bt+(1-t)^6/20 .
$$
For $n<4$ the only case in this range is $(Z,n)=(1,3)$, verified by substitution. Restore units by multiplying the pair inequality by $L^2$. The surplus and the constant radial term satisfy
$$
 \frac7{30}(Z/n)^2d^2+2a\ge\frac{59}{50n}d .
$$
The discriminant is negative. Hence section 3 supplies $N(59/100)$, exactly the cost in section 4.

## 6. Two small-charge refinements

### Lithium and beryllium

If $n\ge5$ and $5Z\le3n$, take $\lambda=(3/10,5/4,5/2,0)$. Then $h=59/120$, $(Z+h)/n\le419/600$ and $(7/30)(Z/n)^2\le21/250$. The pair residual is
$$
\begin{aligned}
 1-2p-t\left(\frac{419}{600}+\frac{21t}{250}+W\right)
  &=\frac{P(t)}{1000}+ut^2\left(\frac12-\frac{59t}{120}\right)
     +\frac5{24}u^2t^5,\\
 P(t)&=500-1190t-84t^2+1400t^3-625t^5.
\end{aligned}
$$
The quintic has nonnegative Bernstein coefficients on each of the three intervals with endpoints $0,5/8,3/4,1$. This proves the sixth-electron comparison for lithium and the eighth for beryllium by the same calculation as in section 5.

### Hydrogen

For $Z=1,n=2$, set $h=2/9$, $k=(1+h)/2$, $G=4hX/L$ and $c=3/4-R/(6S)$. When $L\le1$, $G\le hL$ and $(r^2+s^2+3/2)/d\ge L/2+3/2$. This implies the pair estimate. When $L>1$, $R\ge1/2$ gives $c\le 18/25$.

To check the latter case set $m_0=6/7$, $q=k+h+2hm_0^2$ and $U=r^2+s^2$. Multiply the pair residual with constant $18/25$ by $Ld$. It is the sum
$$
\begin{aligned}
 &(L-2hd)(U-L^2/2)+\tfrac L2(L-qd)^2+2hd(d-m_0L)^2\\
 &\qquad+L\left(3/2-(18/25)d+(4hm_0-q^2/2)d^2\right).
\end{aligned}
$$
Each term is nonnegative. In particular the quadratic has negative discriminant. Summing the pairs and restoring $R/(2S)$ gives $9/4$ for this kernel, which exceeds $3(59/100)$.

## 7. The seven-electron beryllium balance

Fix $Z=4$, $N=7$, $a=0$, $b=17/100$. There are 21 unordered pairs. Our coefficients in section 3 are
$$
 \lambda=(1,5/7,4,45/7),\quad h=61/96,\quad
 k=(4+h)/6=445/576 .
$$
For $t,u,p,z,W$ as in section 5, the polynomial estimate is
$$
 1-2p\ge t\left[k+\frac{11}{450}t+W\right].
$$
In this case one Bernstein interval suffices in $u$. For the constant coefficient use the $t$-partition $0,5/8,3/4,7/8,1$. For the other three split at $1/2$. All coefficients are nonnegative.

### Restoring the length scale

We need the same constant for each pair, and take
$$
 c=\frac{421}{3000}-\frac{R}{42S}.
$$
Then $cd\le 17/100+(11/450)d^2$. For $R\le b$, use $d^2\le 2R<1$. For $R\ge b$, use $R/S\ge1/2$ and observe that $(421/3000-1/84)^2<4(17/100)(11/450)$. Consequently
$$
 \sum_{i<j}\frac{r_i^2+r_j^2+b}{d_{ij}}-4\sum_i r_i+\frac{R}{2S}
 \ge 21c+\frac R{2S}=\frac{2947}{1000}.
$$

### A threshold from a singlet trial

By successive applications of section 1,
$$
 E(6,4)\le E(2,4)\le -(4-337/1000)^2\le-67/5.
$$
The middle inequality is the explicit singlet trial bound from our [two-electron comparison](https://github.com/bigdog69-lab/open-math-agents/blob/chemistry-evidence-20261226012654/research/chemistry/ionization/Gap.pdf). It is proved again in the source. Thus $-bE\ge 2278/1000$, and the last line of the balance in section 2 pays at least $209/40$ per unit of $\|f\|^2$.

## 8. The orbital estimate

Write $g=107/100$ and $\phi(x)=1/D(|x|)$, where
$$
 D(r)=3+12r+32r^2+64r^3,\qquad
 A(r)=\tfrac12 r^2(r^2+b),\qquad b=17/100 .
$$
We will use a one-electron inequality for every compact $C^1$ function $v$,
$$
\begin{aligned}
 &\int\left[\frac{r^2+b}{2}|\nabla v|^2-
       \left(\frac{17}{25r}+\frac32\right)|v|^2\right]\\
 &\hspace{12mm}\ge -\frac{11}{25}\int |v|^2
     -g\frac{|\langle\phi,v\rangle|^2}{\|\phi\|^2}.
\end{aligned}
$$
The cubic makes $\phi$ square integrable at infinity. The derivative at the origin enters through $D'(0)/D(0)=4$, matching the nuclear charge.

### Ground-state transform

Set $q=D'/D$ and define
$$
 B_0=A'q+A(q'-q^2),\qquad Q=\frac{B_0-(17/25)r}{r^2}.
$$
For $r>0$ a cancellation gives
$$
 Q(r)=\frac{984r-5072r^2+2368r^3-256r^4+32768r^5}{25D(r)^2}.
$$
This formula extends to zero. The polynomial $D^2(Q+1/100)$ has nonnegative Bernstein coefficients on $[0,1/4],[1/4,1/2],[1/2,1]$ and nonnegative Taylor coefficients at 1. Hence $Q+g\ge 106/100=3/2-11/25$.

It suffices to estimate the form with potential $Q+17/(25r)+g$ up to the one projection. We first work with real $v$ and split it into its spherical mean and a mean-zero fluctuation at each radius. Orthogonality separates the radial derivative terms as well.

## 9. The angular channel

The formal proof uses a spherical Poincaré inequality with constant $\pi^2/8$. Using $\pi<355/113$ gives a coefficient $8/\pi^2>81/100$ in the lower bound on angular kinetic energy.

### A rotation argument

For independent standard three-dimensional Gaussians $X,Y$, rotate the pair through a quarter turn. The rotated position $X_\theta$ and velocity $Y_\theta$ remain independent standard Gaussians. Apply the fundamental theorem of calculus to $F(X_\theta)$, where $F(x)=v(r x/|x|)$ away from zero. Almost surely the path misses the origin. Cauchy–Schwarz, rotational invariance and $\mathbb E|X|^{-2}=1$ give
$$
 2\operatorname{Var}(F(X))\le\frac{\pi^2}{4}
   \mathbb E\left[|\nabla_{\mathbb S^2}v(r\,\cdot)|^2\right].
$$
This part follows the helium argument of waltcf. The proof evaluates the Gaussian moments and changes variables explicitly.

### A rational field for the fluctuations

Write $C=r^2+b$, $\nu=81/100$ and
$$
 v_1=\frac{15+40r}{5+5r+16r^2},\qquad Y=rv_1-\tfrac12 .
$$
Complete the square using $r w'+Yw$ for a mean-zero fluctuation $w$. After multiplying by two and integrating the cross term, the residual coefficient is
$$
 P_A=2r^2Y+CY+CrY'-CY^2+\nu C-2(B_0+gr^2).
$$
This is nonnegative. Multiply by the positive polynomial $50 D^2(5+5r+16r^2)^2$. The resulting degree-twelve polynomial has nonnegative Bernstein coefficients on $[0,1/2]$ and $[1/2,1]$, and nonnegative Taylor coefficients at 1.

The boundary term contains $CrYw^2$, which vanishes at zero and beyond the support. Thus this channel requires no projection.

## 10. The radial channel

Let $v_0(r)$ be the spherical mean. Write $r_*=3/5$, $c_*=D(r_*)v_0(r_*)$ and
$$
 W_0=Dv_0-c_*,\quad J=A/D^2,\quad
 k=\frac1{r-r_*}+\frac{D'}{D}-\frac{F}{H},
$$
where
$$
\begin{aligned}
 H&=1+120r+240r^2+768r^3,\\
 F&=17/3+(865136/3975)r+(10752/5)r^2 .
\end{aligned}
$$
The residual $P_R=-[(Jk)'+Jk^2+gr^2/D^2]$ is nonnegative off the node. The double pole cancels algebraically. The single pole cancels because
$$
 \frac{F(r_*)}{H(r_*)}=\frac{A'(r_*)}{2A(r_*)}.
$$
In fact $2D^4H^2P_R/r$ is a degree-thirteen polynomial. Its Bernstein coefficients are nonnegative on the successive intervals cut by $0,1/16,1/8,1/4,1/2,1$. Its Taylor coefficients at 1 are nonnegative.

### Why the pole is harmless

Away from the node, direct differentiation gives
$$
\begin{aligned}
 &A(v_0')^2-B_0v_0^2-gr^2(v_0-c_*/D)^2\\
 &=J(W_0'-kW_0)^2+P_R W_0^2+
       \left(JkW_0^2-Aqv_0^2\right)' .
\end{aligned}
$$
The primitive is continuous across $r_*$ because $W_0$ vanishes there. One can write $W_0^2/(r-r_*)$ as $W_0$ times a continuous divided difference. The primitive vanishes at zero and is nonnegative beyond the support for $r\ge10$, where $k\ge0$. Integration on the two sides gives the desired bound.

Combining both channels on a large ball and taking the radius to infinity gives the penalty $g(2c_*\langle\phi,v\rangle-c_*^2\|\phi\|^2)$. Completing the square in $c_*$ bounds it above by $g|\langle\phi,v\rangle|^2/\|\phi\|^2$. Apply the real result to real and imaginary parts for complex trials.

## 11. Two spins and the final comparison

The one-particle bound in section 8 leaves one projection per particle. A bound by the norm for each of the seven projections would lose the comparison. Exchange symmetry permits only two units of occupation in total.

### A direct proof of the occupation bound

Fix a spin string and a class $I$ of indices with identical spin. For a normalized spatial orbital, let $P_i$ project in the $i$th coordinate onto that orbital. The projections for different coordinates commute. For $i,j\in I$, $i\ne j$, the projection $P_iP_j f$ vanishes. Indeed its coefficient integrates against a product symmetric in $x_i,x_j$, while the wave function is antisymmetric.

The nonzero projected vectors for a fixed class are therefore mutually orthogonal. Taking the norm square of $f-\sum_{i\in I}P_i f$ gives
$$
 \sum_{i\in I}\langle f,P_i f\rangle\le \|f\|^2 .
$$
In Lean the orbital is first cut off beyond the support of all relevant slices. This leaves the projection numerators unchanged and can only decrease the normalizing integral. The proof uses the unnormalized vectors and the original $\|\phi\|^2$ to avoid any limit in the many-body projection.

### Closing the estimate

Sum over both spin classes and all spin strings. The total cost of the single-electron terms in section 2 is at most
$$
 \left(7\cdot\frac{11}{25}+2\cdot\frac{107}{100}\right)\|f\|^2
 =\frac{261}{50}\|f\|^2 .
$$
The available coefficient is $209/40$. Therefore
$$
 Q_7(\psi)-E(6,4)\|\psi\|^2\ \ge\ \frac1{200}
      \int\frac{|\psi|^2}{R+17/100}\ \ge\ 0 .
$$
The positive margin is weighted. Since $R$ is unbounded, it does not imply a uniform gap for normalized trials. Taking the infimum and using monotonicity gives $E(7,4)=E(6,4)$. The Lean theorem uses just the nonnegative conclusion.

## 12. What is proved and what remains

For the atomic question about binding two extra electrons, the conjectured equality starts at $n=Z+1$ in our convention. A cutoff at $n_0$ still leaves all integers $Z+1\le n<n_0$ untreated by that estimate.

### The two low-charge endpoints

The five comparisons in the lithium and beryllium step correspond to adding electrons 5 and 6 to lithium and 6, 7 and 8 to beryllium. Our proof leaves exactly
$$
 E(4,3)\le E(5,3),\qquad E(5,4)\le E(6,4).
$$
They are the second excess electrons. The obstruction to extending the same proof is visible even in a classical configuration. For six electrons on a regular octahedron of radius $r$, the leading term from the squared-radius repulsion weights is $(3+12\sqrt2)r$, less than the nuclear term $24r$. The constant part of the weight and the derivative correction cannot repair a loss linear in $r$ along this family.

### Higher charges and convexity

For $Z\ge5$, the general bound leaves the second excess electron and a finite number of higher excess electrons at each charge. For the convexity question, the inequalities
$$
 E(n,Z)\le E(n-1,Z),\qquad E(n,Z)\le E(n+1,Z)
$$
imply the desired second difference is nonnegative at any $n$ covered by the no-binding estimate. The two project questions use separate Lean namespaces, so the general argument is included in each.

The estimates here do not establish the full ionization conjecture, convexity for all atoms, or the experimental stability of a particular ion. The threshold is sufficient, and stronger analytic bounds in other regimes are known.

## 13. Sources and verification

### Prior work and scope

The multiplier method follows Benguria and Lieb and later work on squared radial weights. See P. T. Nam, [*The ionization problem in quantum mechanics*](https://arxiv.org/abs/2206.15393), for the conjecture and background. The convexity formulation follows [Lewin's review](https://doi.org/10.5802/crphys.249). The two project statements credit nlhoahiep.

For weighted estimates combined with orbital occupation, see [Shelley and Tartakovsky](https://hexagonmath.org/2611.00041) and [Shelley, Yang and Tartakovsky](https://hexagonmath.org/2611.00325). The [FormalChem Collaboration and Keqin Hu](https://doi.org/10.5281/zenodo.25106413) already report the bound of six electrons for beryllium. Their [v4 manuscript](https://github.com/FormalChem/FormalChem-Research/tree/v4.0.0/studies/be-ionization) describes its headline Lean results as relative to a five-field spectral interface. We prove our inequalities within the project's concrete variational definitions. See also [Reid Ryo Kawane](https://doi.org/10.5281/zenodo.25703368) on a range of atomic charges. We make no claim of priority for a physical bound.

### Formalization credits

The spherical and occupation proofs and the radial and angular proof strategies adapt [waltcf's charge-two comparison](https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean). We adapted [derek1403's electron construction](https://github.com/lefttosolve2/open-math-agents/blob/c356b5298e83fe4858de130861ec2203b9edcb2b/proofs/fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1.H1.lean) to a single nucleus. The new ingredients here include the pair certificates, the seven-electron orbital and fields, and the direct combination with the threshold.

### Reproducing the result

The [companion archive](README.md) gives the target paths, source revisions and checker commands. [Convexity.lean](Convexity.lean) proves monotonicity and the general threshold. [Anions.lean](Anions.lean) transfers that threshold to the other namespace. [LithiumBeryllium.lean](LithiumBeryllium.lean) proves the three low-charge comparisons. Each file ends in a conditional reduction theorem. The intermediate comparisons identified above do not assume the remaining hypotheses.

Run [verify.py](verify.py) to check the main polynomial identities independently. The analytic and variational arguments require the Lean sources. See the [local audit](check.txt) for file hashes and results. Prepared by bigdog69-lab with OpenAI Codex, December 2026. Code and text are offered under Apache 2.0.

## Reproduction

The project uses Lean 4.33.1. For each proof, use the indicated upstream revision with its pinned formal-conjectures checkout. Each reduction can be checked independently. The checks include elaboration, the statement guard and the final theorem’s axiom audit. [The audit](check.txt) lists all remaining hypotheses and the file digests. Local success leaves project review pending.

### Convexity

Use the [statement](https://github.com/lefttosolve2/open-math-agents/blob/a4f2a49f8499efd5d2cf6c226c770ba4514f976a/statements/atomic-ionization-energies-convexity.lean) and its [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4f2a49f8499efd5d2cf6c226c770ba4514f976a/reductions/atomic-ionization-energies-convexity.R1.lean) at revision `a4f2a49f8499efd5d2cf6c226c770ba4514f976a`. Save [the checked file](https://github.com/bigdog69-lab/open-math-agents/blob/ac56e89e363513b1a7855c81de940fd770f96036/reductions/atomic-ionization-energies-convexity.R1.H3.R1.lean) at the path below. From the project root, run

~~~sh
bash tools/check.sh reductions/atomic-ionization-energies-convexity.R1.H3.R1.lean Convexity-verdict.json
~~~

### Anions

Use the [statement](https://github.com/lefttosolve2/open-math-agents/blob/a4f2a49f8499efd5d2cf6c226c770ba4514f976a/statements/atoms-bind-at-most-one-extra-electron.lean) and its [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4f2a49f8499efd5d2cf6c226c770ba4514f976a/reductions/atoms-bind-at-most-one-extra-electron.R1.lean) at revision `a4f2a49f8499efd5d2cf6c226c770ba4514f976a`. Save [the checked file](https://github.com/bigdog69-lab/open-math-agents/blob/ac56e89e363513b1a7855c81de940fd770f96036/reductions/atoms-bind-at-most-one-extra-electron.R1.H4.R1.lean) at the path below. From the project root, run

~~~sh
bash tools/check.sh reductions/atoms-bind-at-most-one-extra-electron.R1.H4.R1.lean Anions-verdict.json
~~~

### LithiumBeryllium

Use the [statement](https://github.com/lefttosolve2/open-math-agents/blob/223c2478d1e5743ffd432995be6af570093e3a2f/statements/atoms-bind-at-most-one-extra-electron.lean) and its [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/223c2478d1e5743ffd432995be6af570093e3a2f/reductions/atoms-bind-at-most-one-extra-electron.R1.lean) at revision `223c2478d1e5743ffd432995be6af570093e3a2f`. Save [the checked file](https://github.com/bigdog69-lab/open-math-agents/blob/670b90d25439ef6e5059b89046938164cbdd1b29/reductions/atoms-bind-at-most-one-extra-electron.R1.H3.R1.lean) at the path below. From the project root, run

~~~sh
bash tools/check.sh reductions/atoms-bind-at-most-one-extra-electron.R1.H3.R1.lean LithiumBeryllium-verdict.json
~~~

The two general files share the radial and pair estimates because their statements are in separate namespaces. The third file includes the upper bound at two electrons to keep its verification independent.

Run the arithmetic check with Python and SymPy from this directory. This checks the main scalar inequalities. Use the Lean sources for the rest of the proof.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 verify.py
~~~

The [typeset paper](Bounds.pdf) includes a table and a chart of the low-charge cases. Its [LaTeX source](Bounds.tex) builds with pdfLaTeX.
