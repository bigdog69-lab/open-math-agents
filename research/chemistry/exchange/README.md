# Sharp exchange-energy inequality for two electrons

**Related result** · [A three-electron frame criterion and the general projection reduction](Projections.md)

[Left to Solve question](https://lefttosolve.com/chemistry/p/exchange-only-lieb-oxford-constant) · [Finite comparison H2](https://lefttosolve.com/p/exchange-only-lieb-oxford-constant.R1.H2) · [Lean lemmas](ExchangeTwo.lean) · [Continuum theorem](Continuum.lean) · [Axiom checks](checks.txt)

The theorem `two_electrons` proves the catalog inequality for **every admissible pair of complex spin-orbitals** in the project's weak $H^1$ model. Its constant is the exact one-electron supremum $C_1$. The two-electron result was established by [Ye Li, §IV and Supplement](https://arxiv.org/abs/2612.19596v2). Here we formalize it in Lean with an algebraic proof of the auxiliary scalar inequality and a finite argument for the lattice reduction. The question for arbitrary particle number remains open in this work.

There are two useful statements independent of the details of the continuum model.

* `qubit_comparison` transfers the scalar inequality to positive semidefinite $2\times 2$ matrix weights summing to the identity for **any positive semidefinite interaction**. It handles mixed states at each site.
* `cp_comparison` transfers the scalar inequality in **any dimension** when the matrix of trace products admits a nonnegative Gram factorization. This part requires no sign condition on the interaction.

## The lattice step

Write $A_i$ for the positive semidefinite matrix at a site, $\rho_i=\operatorname{Tr} A_i$ and $P_{ij}=\operatorname{Tr}(A_iA_j)$. Suppose the scalar inequality holds with constant $B\ge0$ for every unit mass $q$ on every finite lattice set. We seek the same estimate with $P_{ij}$ in place of $q_iq_j$ and $\rho_i$ in place of $q_i$.

The interaction $W_{ij}$ is $(4+|i-j|)^{-1}$ off the diagonal and zero on it. First fill in the diagonal, obtaining $K_{ij}=(4+|i-j|)^{-1}$. Give each site eight children $2i+s$ with $s\in\{0,1\}^3$ and mass $q_i/8$. For each child the sum of interactions with the children of $j$ is at least $4K_{ij}$. For distinct sites this follows from the triangle inequality. For the same site the other seven children each contribute at least $1/6$. Both sides therefore scale by a factor of one half in the direction needed for the scalar bound on $K$.

The kernel $K$ is positive semidefinite. For any symmetric nonnegative zero-diagonal kernel $D$ of negative type, set $R_{ij}=1/(c+D_{ij})$, $c>0$. If $r$ is the least eigenvalue of $R$ with eigenvector $z$, then $T=R-rI$ has a Gram decomposition and $Tz=0$. Each Gram coordinate multiplied entrywise by $z$ has zero sum. Testing $D$ against these vectors gives

$$
0\ge\sum_{ij}D_{ij}T_{ij}z_i z_j
=\left(\sum_i z_i\right)^2-c r\sum_i z_i^2.
$$

Thus $r\ge0$. Squared Hilbert distance has negative type by expanding the square. The integral formula for the square root in Mathlib, applied to these positive resolvents, gives negative type for distance itself. Applying the argument again proves positivity of $K$ for signed tests.

## Six scalar tests

Use Bloch coordinates $d_i$ for a two-dimensional matrix, with $|d_i|=m_i\le\rho_i$ and $2P_{ij}=\rho_i\rho_j+d_i\cdot d_j$. Choose $s_i$ of length $\sqrt 3$ so that $m_i s_i=\sqrt3\, d_i$, choosing any such direction at zero. Two successive plane rotations give $\sum_i\rho_i s_{ia}^2=2$ for each coordinate $a$. The six nonnegative unit densities are

$$
f_{a,\pm}(i)=\frac{\rho_i(1+s_{ia}^2)\pm 2m_i s_{ia}}4 .
$$

Summing the six energies gives three times the desired matrix energy plus one eighth the sum of the signed energies of $\rho_i(s_{ia}^2-1)$. Positivity of $K$ allows us to discard this last term. Convexity reduces the scalar costs to $m_i=\rho_i$.

For $t\in[0,3]$ put $H(t)=((1+\sqrt t)/2)^{8/3}+(|1-\sqrt t|/2)^{8/3}$. Our proof of Li's inequality (64) uses

$$
H(t)-1-\tfrac23(t-1)
\ \le\
\begin{cases}
-(t-1)^2/60 & 0\le t\le1,\\
(t-1)^2/120 & 1\le t\le3 .
\end{cases}
$$

For three $t$ values with sum $3$, the squared positive deviations from $1$ sum to at most twice the sum of squared negative deviations. Hence the total cost is at most $3$. To verify the envelopes, set $x=|\sqrt t-1|/2$. Substitute $y^3=1\pm x$ in the larger term. The polynomial remainders in `cubic_upper` and `quartic_upper` factor into nonnegative terms. For the other term use $x^{2/3}\le(2x/u+u^2)/3$. Below $t=1$ use $u=3/5$ for $x\le3/10$ and $u=4/5$ above that cutoff. Above $t=1$ take $u=18/25$. The resulting comparisons are rational quadratic inequalities.

## A separate argument in any dimension

If $P_{ij}=\sum_r b_{ri}b_{rj}$ with $b_{ri}\ge0$, put $m_r=\sum_i b_{ri}$. Then $\sum_r m_r b_{ri}=\rho_i$ and $\sum_r b_{ri}^2=P_{ii}\le\rho_i^2$. Apply the scalar bound to each normalized nonzero row. At each site Hölder gives

$$
\sum_r m_r^{2/3} b_{ri}^{4/3}
\le\left(\sum_r m_r b_{ri}\right)^{2/3}
    \left(\sum_r b_{ri}^2\right)^{1/3}
\le\rho_i^{4/3}.
$$

Positive semidefiniteness and entrywise nonnegativity alone do not guarantee this factorization.

## Reproduction and credit

Use Lean 4.33.1 and the project's pinned Mathlib. The three inputs below are from [upstream commit 4255c732](https://github.com/lefttosolve2/open-math-agents/tree/4255c732ae1c99927b73205c1f96fed85325c81d). With `OMA` set to that checkout and the project Lean environment active, run in a clean copy of this directory.

~~~sh
set -eu
s=exchange-only-lieb-oxford-constant
mkdir -p OMAStatements OMAReductions
cp "$OMA/statements/$s.lean" OMAStatements/S_exchange_only_lieb_oxford_constant.lean
cp "$OMA/reductions/$s.R1.lean" OMAReductions/R_exchange_only_lieb_oxford_constant_R1.lean
cp "$OMA/proofs/$s.R1.H1.lean" Sobolev.lean
sha256sum --check SHA256SUMS.txt
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in OMAStatements/S_exchange_only_lieb_oxford_constant \
         OMAReductions/R_exchange_only_lieb_oxford_constant_R1 \
         Sobolev ExchangeTwo Continuum
do
  lean -j1 -DElab.async=false -DautoImplicit=false -o "$m.olean" "$m.lean"
done
~~~

The upstream statement contains the open goal. The axiom reports at the end of `Continuum.lean` confirm that the results use only propositional extensionality, classical choice and quotient soundness. They do not depend on the open goal.

* @nlhoahiep supplied the statement. [@Katsurado's reduction #397110](https://github.com/lefttosolve2/open-math-agents/pull/397110) provides the scalar lattice comparison and the integral transfer. The last proof adapts that transfer to two electrons.
* [@djinyus's proof #397928](https://github.com/lefttosolve2/open-math-agents/pull/397928) supplies the Sobolev step.
* @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. The accompanying source is distributed under Apache 2.0.
