# Upper bounds on electron affinity

[Paper](Affinity.pdf) · [Lean proof](Affinity.lean) · [Local audit](check.txt) · [Exact arithmetic](verify.py)

**Theorem.** Let $E(n,Z)$ be the variational energy of $n$ electrons at a fixed nucleus of integer charge $Z\ge1$. In hartrees, put $A(n,Z)=E(n,Z)-E(n+1,Z)$. The particle count $n$ is taken **before** addition. Then
$$
\begin{aligned}
 4n\ge5Z+5 &\quad\Longrightarrow\quad A(n,Z)\le0,\\
 4n\ge5Z+4 &\quad\Longrightarrow\quad A(n,Z)\le 12/25 .
\end{aligned}
$$
Below the second cutoff the bound $12/25$ also holds at $(Z,n)=(2,3),(3,4),(5,7)$. At $(6,8)$ we obtain $499/1000$.

## Why half a hartree matters

Removing the only electron from hydrogen costs half a hartree. Each case above therefore rules out an energetically favorable transfer from hydrogen at infinite separation. This is one part of Condition (E′) of Anapolitanos and Sigal.

The first inequality also rules out strict binding of that extra electron. In the same variational model a distant trial electron gives the reverse inequality $A(n,Z)\ge0$. The present file proves the upper bounds directly.

A second estimate holds throughout the region $n\ge Z\ge2$,
$$
 A(n,Z)\le Z(Z+10)/13 .
$$
This improves the $Z^2/4$ bound in the [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/408378) for $Z\ge5$. The full transfer question remains open.

## 1. Weighted deletion of one electron

Set $N=n+1$, $r_i=|x_i|$, $d_{ij}=|x_i-x_j|$. For $N$ electrons the potential and quadratic form are
$$
 V_N=\sum_{i<j}d_{ij}^{-1}-Z\sum_i r_i^{-1},\qquad
 Q_N(\psi)=\int\left[\tfrac12\sum_i|\nabla_i\psi|^2+V_N|\psi|^2\right].
$$
Use compactly supported complex $C^1$ spin components, antisymmetric under exchange of electron coordinates and their spin labels. Integrals include the sum over spins. The energy is the infimum of the quotient by $\|\psi\|^2$ over nonzero trials.

### A symmetric change of trial

Take $b=68/(25Z^2)$, $R=\sum_i r_i^2$, $S=R+Nb$ and $f=\psi/\sqrt S$. Fixing one electron and its spin leaves an admissible trial in all the remaining coordinates. Hence for $E=E(n,Z)$,
$$
 L_i=\int(r_i^2+b)\left[\tfrac12\sum_{j\ne i}|\nabla_j f|^2+
                (V_{\widehat i}-E)|f|^2\right]\ge0 .
$$
Here $V_{\widehat i}$ omits electron $i$. The estimate also holds for a zero slice. The Lean proof checks integrability before adding or subtracting singular terms. Collision sets have measure zero.

### What is left after deletion

Put $m=|f|^2$. In each coordinate the squared derivative of $\sqrt S f$ contributes $S|\nabla_i f|^2+x_i\cdot\nabla_i m+r_i^2m/S$. Integration by parts replaces the middle term by $-3m$ under the integral. Consequently
$$
\begin{aligned}
 Q_N(\psi)-E\|\psi\|^2
 &=\sum_i L_i+\sum_i\int\left[\frac{r_i^2+b}{2}|\nabla_i f|^2
          -\left(\frac{bZ}{r_i}+\frac32\right)m\right]\\
 &\quad+\int\left[\mathcal P-Z\sum_i r_i+\frac{R}{2S}\right]m,\qquad
 \mathcal P=\sum_{i<j}\frac{r_i^2+r_j^2+2b}{d_{ij}} .
\end{aligned}
$$
Each pair loses exactly two of the deletion weights. This accounts for its numerator in $\mathcal P$.

## 2. A single occupied orbital

The one-electron calculation in sections 8–10 below is our earlier beryllium estimate. We reproduce it to specify the constants and the variational domain. At charge four, put $b_4=17/100$ and $\phi(x)=(3+12r+32r^2+64r^3)^{-1}$. The estimate is
$$
\begin{aligned}
 &\int\left[\frac{r^2+b_4}{2}|\nabla v|^2-\left(\frac{4b_4}{r}
                      +\frac32\right)|v|^2\right]\\
 &\qquad\ge-\frac{11}{25}\int |v|^2-
       \frac{107}{100}\frac{|\langle\phi,v\rangle|^2}{\|\phi\|^2}.
\end{aligned}
$$

### The two-spin bound

Fix a spin string. For one class $I$ of indices of identical spin, let $P_i$ be the orthogonal projection in coordinate $i$ onto $\phi$. If $i,j\in I$ are distinct, $P_i P_j f=0$. Its coefficient integrates an antisymmetric function against a symmetric product. Since the projections commute, the vectors $P_i f$ are pairwise orthogonal. Expanding the square of $f-\sum_{i\in I}P_i f$ gives
$$
 \sum_{i\in I}\langle f,P_i f\rangle\le \|f\|^2 .
$$
In Lean the orbital can first be cut off outside the support of all the slices. The numerators are unchanged and the squared normalizing norm can only decrease. Summing over the two spin classes costs at most two units, independent of $N$.

### The charge dependence

Apply the charge-four sum to $f((4/Z)x)$ in all coordinates. This preserves exchange symmetry. The factor $(4/Z)^2$ in the kinetic term changes $b_4$ to $b$ and the Coulomb coefficient becomes $4b_4(4/Z)=bZ$. All terms have the same Jacobian. The one-electron sum in section 1 is thus bounded below by $-NC\|f\|^2$ with
$$
 C=\frac{11}{25}+\frac{107}{50N}.
$$
For an affinity bound $\delta$ it suffices to show $\mathcal P+R/(2S)+\delta S\ge Z\sum_i r_i+NC$.

## 3. Four angular kernels

For $x,y\in\mathbb R^3$ with $r=|x|$, $s=|y|$ and $d=|x-y|$, define
$$
 L=r+s,\qquad p=\frac{rs}{L^2},\qquad z=\frac{x\cdot y}{L^2}.
$$
Use a nonnegative linear combination $W=\sum_{\ell=1}^4 \lambda_\ell K_\ell$, where
$$
\begin{aligned}
 K_1&=pz,& K_2&=p(z^2-p^2/3),\\
 K_3&=z^3-\tfrac35zp^2,&
 K_4&=z^4-\tfrac67 z^2p^2+\tfrac3{35}p^4 .
\end{aligned}
$$
We use three sets of coefficients,
$$
\begin{array}{c|rrrr|r}
 &\lambda_1&\lambda_2&\lambda_3&\lambda_4&h\\ \hline
 \text{General}&8&47/2&59/4&22&11513/13440\\
 \text{Lithium}&6&8&0&0&11/24\\
 \text{Carbon}&198/25&502/25&39/4&0&1469/1920
\end{array}
$$
The last column is the value of $W$ at $p=z=1/4$.

### Positivity and the diagonal

Each $L K_\ell$ is a positive semidefinite kernel for nonzero inputs. Its numerator is a positive multiple of the degree-$\ell$ zonal harmonic polynomial in $x,y$, with an extra separable factor $rs$ for the first two kernels. The spherical harmonic addition formula gives positivity. The Lean proof instead expands each polynomial into a positive sum of products $g(x)g(y)$, with $3,5,7,9$ terms respectively.

The respective denominators are $L^3,L^5,L^5,L^7$. For any positive integer $m$, the representation
$$
 \frac1{(r+s)^m}=\frac1{(m-1)!}\int_0^\infty v^{m-1}e^{-vr}e^{-vs}\,dv
$$
preserves positivity. Lean uses a finite algebraic proof of the same property. For $G(x,y)=L W$ we obtain $\sum_{i,j}G(x_i,x_j)\ge0$. Since $G(x,x)=2h|x|$, the off-diagonal sum over unordered pairs is at least $-h\sum_i r_i$.

## 4. Paying the repulsion cost

Put $t=d/L$ and $u=(r-s)^2/d^2$ for distinct inputs. Both lie in $[0,1]$ and
$$
 p=(1-ut^2)/4,\qquad z=(1-2p-t^2)/2.
$$
For each row of section 3 we check $1-2p\ge t(a+Bt+W)$ with
$$
\begin{array}{c|rr|c}
 &a&B&\text{breakpoints in }u\\\hline
 \text{General}&4/5&13/500&0,1/8,1\\
 \text{Lithium}&59/100&191/1000&0,1\\
 \text{Carbon}&7407/10000&37/400&0,1/4,1
\end{array}
$$
On each $u$ interval expand the difference in the Bernstein basis. Its coefficient polynomials in $t$ have nonnegative Bernstein coefficients on a dyadic subdivision. This is an exact check on a continuous square. The accompanying script recomputes the subdivisions.

### From a pair to the full configuration

Fix numbers $D,J$ and put $k=(Z+h-D)/n$. The two tests are
$$
 k\le a,\qquad \left(\frac{C+J}{n}\right)^2\le 2b(a+B-k).
$$
Since $0\le t\le1$, the same polynomial inequality holds with $a+Bt$ replaced by $k+(a+B-k)t$. Multiply by $L^2$, use $L^2(1-2p)=r^2+s^2$ and complete the square in $d$ to obtain
$$
 \frac{r^2+s^2+2b}{d}\ge kL+G(x,y)+\frac{2(C+J)}n .
$$
Every radius occurs $n$ times and there are $Nn/2$ pairs. Thus
$$
 \mathcal P\ge(Z-D)\sum_i r_i+(C+J)N.
$$
The final test for $A(n,Z)\le\delta$ is now
$$
 D\sum_i r_i\le NJ+\delta S+\frac R{2S}.
$$
A sufficient scalar inequality is $Dr\le J+\delta(r^2+b)$ for every $r$. For carbon we retain the derivative gain explicitly.

## 5. Two bounds valid for arbitrary charge

Use the general angular kernel and write $\beta$ for the offset in the hypothesis $Z\le(4/5)n-\beta$. The choices are
$$
\begin{array}{c|rrrr}
 \text{Condition}&\beta&D&J&\delta\\\hline
 4n\ge5Z+5 &1&0&0&0\\
 4n\ge5Z+4 &4/5&6/25&3/100&12/25
\end{array}
$$
Both rows give $D^2\le4J\delta$, so the scalar inequality holds. Also $h\le\beta+D$, which ensures $k\le4/5$. It remains to check the second test in section 4.

### A polynomial in the particle count

The hypothesis implies $n\ge2$ and $0<Z\le(4/5)n-\beta$. On clearing denominators it suffices to show the following polynomial is nonnegative,
$$
\begin{aligned}
 P(n)&=2\cdot\frac{68}{25}n\left(\frac{13}{500}n+D+\beta-h\right)(n+1)^2\\
 &\quad-\left(\frac45 n-\beta\right)^2
  \left[\left(\frac{11}{25}+J\right)(n+1)+\frac{107}{50}\right]^2 .
\end{aligned}
$$
For the first row all Taylor coefficients of $P$ at 2 are positive. For the second row set $y=n-2$. Direct expansion gives
$$
\begin{aligned}
 P(n)&=\frac{2621957}{175000}+\frac{558431}{50000}y+
        \frac{74693}{131250}y^2\\
 &\qquad+\frac{379}{5250000}y^3+\frac1{15625}y^2(n-53)^2 .
\end{aligned}
$$
This proves both rows. The bound on the first line yields a sufficient cutoff $\lceil(5Z+5)/4\rceil$ for the absence of a further energy decrease. It sharpens the sufficient cutoff $\lceil(7Z+5)/5\rceil$ from our [earlier calculation](../negative-ions/README.md) at many charges. For example, at $Z=10$ the earlier bound first applies at $n=15$ and the new one applies at $n=14$. For $Z=30$ this changes $43$ to $39$. Neither cutoff implies that all smaller electron counts bind.

## 6. Four comparisons below the cutoff

In the following table $n$ counts the electrons before addition. The helium and boron rows use the general angular kernel. Lithium and carbon use the corresponding rows from sections 3 and 4.
$$
\begin{array}{c|rr|rrr}
 & Z & n & D & J & \delta\\\hline
 \text{Helium}&2&3&24/25&12/25&12/25\\
 \text{Lithium}&3&4&11/10&49/100&12/25\\
 \text{Boron}&5&7&18/25&27/100&12/25\\
 \text{Carbon}&6&8&21/25&267/1000&499/1000
\end{array}
$$
Both pair tests in section 4 are rational inequalities by substitution. The first three rows also satisfy $D^2\le4\delta(J+\delta b)$. This implies $Dr\le J+\delta(r^2+b)$ by completing the square.

### How the derivative term helps carbon

Here $N=9$, $b=17/225$ and $S=R+17/25$. We split at $R=5$. Define $q=25/284$, so $q=1/(2(5+17/25))$. The derivative term obeys
$$
 \frac{R}{2S}\ge
 \begin{cases}
 qR&\text{if }R\le5,\\
 5q&\text{if }R\ge5.
 \end{cases}
$$
The small-radius and large-radius comparisons reduce respectively to
$$
 D^2\le4(\delta+q)(J+\delta b),\qquad
 D^2\le4\delta(J+\delta b+5q/9).
$$
Both hold exactly. In the first case take a square in $r$ with coefficient $\delta+q$. In the second use coefficient $\delta$ and increase the constant per electron by $5q/9$. Summing gives the last test in section 4.

We chose the upper bound $499/1000$ to settle this comparison with the hydrogen threshold. The physical affinity may be much smaller.

## 7. What can be proved at neutrality

Let $n\ge Z\ge2$. For this range take the general angular kernel and
$$
 D=Z/5+h,\qquad J=3/8-C,\qquad \delta=Z(Z+10)/13 .
$$
Then $k=4Z/(5n)\le4/5$ and $C+J=3/8$. The second pair test follows from $n\ge Z$ and
$$
 (3/8)^2\le 2\cdot(68/25)\cdot(13/500).
$$
The variable $J$ is negative in this calculation, which is allowed. To pay the full scalar cost, check
$$
 D^2\le4\delta\left(\frac38-\frac{11}{25}
                   -\frac{107}{50(Z+1)}+\delta b\right).
$$
After subtracting the left side and multiplying by $Z+1$, the result is a cubic with positive Taylor coefficients at 2. Substituting $n$ for $Z$ in the denominator $Z+1$ only increases the right side. Completing the square proves the claimed bound.

### The remaining questions

The proof is a reduction of the hydrogen donor test. It leaves two subproblems whose conjunction is equivalent to that test under the proved estimates.

1. For every neutral acceptor with $Z\ge2$, show $A(Z,Z)<1/2$.
2. For $Z\ge4$ and $Z<n$ with $4n<5Z+4$, show $A(n,Z)<1/2$, excluding the two finished comparisons $(5,7)$ and $(6,8)$.

In particular every already-negative acceptor at $Z=2$ and $Z=3$ has now passed the hydrogen comparison. This is weaker than proving that the energy stays constant upon adding another electron. The parent problem also asks about donors whose ionization energies are below half a hartree. These estimates alone leave that part open.

## 8. Proof of the one-orbital estimate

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
The cubic makes $\phi$ square integrable at infinity. The radial derivative at the origin enters through $D'(0)/D(0)=4$, matching the nuclear charge.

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

## 11. Sources and verification

The problem is [Does moving an electron between two distant atoms always cost energy?](https://lefttosolve.com/chemistry/p/ionization-energy-exceeds-electron-affinity) on Left to Solve. The project statement specifies the trial class. The present file concerns the first hypothesis of [the parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/408378).

### Related work

The use of a radial weight to remove an electron follows Benguria and Lieb and the subsequent work on squared weights. See P. T. Nam, [The ionization problem in quantum mechanics](https://arxiv.org/abs/2206.15393). For weighted estimates with occupation bounds see [Shelley and Tartakovsky](https://hexagonmath.org/2611.00041) and [Shelley, Yang and Tartakovsky](https://hexagonmath.org/2611.00325).

For other charge ranges or assumptions, see also [FormalChem and Keqin Hu](https://doi.org/10.5281/zenodo.25106413) and [Reid Ryo Kawane](https://doi.org/10.5281/zenodo.25703368). Stronger bounds on the maximal negative ionization are known in other regimes. We make no claim of priority for a physical bound.

### Formalization

The orbital estimate and its occupation and scaling arguments use the spherical analysis and radial comparison methods of [waltcf's helium proof](https://github.com/waltcf/open-math-agents/blob/6516c031463a8f6d4067bc4039eea28609d12664/proofs/atoms-bind-at-most-one-extra-electron.R1.H2.lean). Sections 8–10 reproduce the charge-four calculation in our [negative-ion note](../negative-ions/README.md). The present argument uses it at arbitrary charge, combined with the degree-four kernel and the estimates in sections 4–7.

### How to check the result

The [Lean file](Affinity.lean) gives all comparisons used in the reduction. The [audit](check.txt) identifies the tested revision and file hashes. The [independent script](verify.py) uses exact SymPy arithmetic for the angular, orbital and scalar inequalities. It does not need a floating-point solver. The analytic implications, including integration and spin symmetry, are checked in Lean.

The results here are sufficient upper bounds. No calculation invokes an eigenfunction at the energy infimum or assumes existence of a bound state.

## Reproduction

Use the pinned formal-conjectures checkout with Lean 4.33.1 and precompiled Mathlib. The independent arithmetic check runs with python3 verify.py. Rebuild the [paper](Affinity.tex) with pdfLaTeX.

### Affinity

Use the [statement](https://github.com/lefttosolve2/open-math-agents/blob/6b0ddff10e9fbe1840b37c072863dd41490cc218/statements/ionization-energy-exceeds-electron-affinity.lean) and its [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/6b0ddff10e9fbe1840b37c072863dd41490cc218/reductions/ionization-energy-exceeds-electron-affinity.R1.lean) at revision `6b0ddff10e9fbe1840b37c072863dd41490cc218`. Save [the checked file](https://github.com/bigdog69-lab/open-math-agents/blob/65f1c5985408a97fa807d4b24229d62f23e8d435/reductions/ionization-energy-exceeds-electron-affinity.R1.H1.R1.lean) at the path below. From the project root, run

~~~sh
bash tools/check.sh reductions/ionization-energy-exceeds-electron-affinity.R1.H1.R1.lean Affinity-verdict.json
~~~
