# Exchange energy for three-dimensional frames

[Project question](https://lefttosolve.com/chemistry/p/exchange-only-lieb-oxford-constant) · [Finite comparison](https://lefttosolve.com/p/exchange-only-lieb-oxford-constant.R1.H2) · [Lean reduction](Projections.lean) · [Example](example.py) · [Obstruction](Obstruction.lean) · [Axiom audit](projection-checks.txt)

**Result.** The one-particle bound transfers to a class of three-dimensional frames for every positive semidefinite interaction. The test uses the directions of the frame vectors and their squared lengths. It places no restrictions on the positions of the sites. The example below gives a rank-three projection with all diagonal entries below $1/64$ whose squared overlaps cannot be factored with nonnegative entries.

**Scope.** This is a sufficient condition in the finite problem. The general Lieb–Oxford exchange conjecture is open here. For two electrons, see the separate [continuum theorem after Li](README.md). We make no priority claim for these arguments.

## The inequality

Let $W$ be a real positive semidefinite kernel on a finite set. Assume that all scalar tests $q_i\ge 0$ with $\sum_i q_i=1$ satisfy

$$
\sum_{ij}W_{ij}q_iq_j \le B\sum_i q_i^{4/3},\qquad B\ge0.
$$

For $v_i=\sqrt{p_i}a_i\in\mathbb C^3$, $p_i\ge0$ and $\|a_i\|=1$, put $d_{ij}=|\langle a_i,a_j\rangle|^2$ and

$$
g(d)=1+12d+18d^2+4d^3,\qquad
S_i=\sum_j p_j g(d_{ij}).
$$

The Lean lemma `cubic_comparison` proves

$$
\boxed{\quad \sum_i p_i^{4/3}S_i\le\frac{507}{20}\sum_i p_i^{4/3}
\quad\Longrightarrow\quad
\sum_{ij}W_{ij}|\langle v_i,v_j\rangle|^2\le B\sum_i p_i^{4/3}.\quad}
$$

No tightness assumption is needed for this implication. Zero vectors can use any unit direction. For a Parseval frame, $\sum_i v_i v_i^*=I_3$, the constant and linear terms in $S_i$ add to 15. In a weighted complex projective 3-design of total mass three, the first three moments are $1,1/2,3/10$, giving $S_i=126/5=25.2$. The cutoff is $507/20=25.35$. The strict margin allows small perturbations, including perturbations within the space of Parseval frames.

## Why it works

Write $\mathcal A$ for a weighted finite average with mass three. With $t_i=|\langle u,a_i\rangle|^2$ and $d=d_{ij}$, the identities used in the proof are

$$
\begin{aligned}
\mathcal A(t_i)&=1, & \mathcal A(t_i^3)&=3/10, &\mathcal A(t_i^4)&=1/5,\\
\mathcal A(t_i t_j)&=(1+d)/4, &
\mathcal A(t_i^3 t_j)&=(1+3d)/20, &
\mathcal A(t_i^4 t_j^3)&=g(d)/420.
\end{aligned}
$$

The construction in `quadrature_three` uses a ten-node closed Newton–Cotes rule on each of two radial variables, with one weight tilted by $2(1-u)$. Each of two phases runs through the eighth roots of unity. The resulting 6,400 weighted terms integrate the needed powers exactly. The proof first establishes $\mathcal A(|\langle u,x\rangle|^{2k})=6\|x\|^{2k}/((k+1)(k+2))$ through $k=7$. Polarizing in a second vector and using rational interpolation yields the mixed moments.

Put $F_i=10t_i^3/3$, $H_i=2t_i-1/3$, $R_i=F_i-H_i$. The first five identities give $\mathcal A(H_i H_j)=\mathcal A(F_i H_j)=\mathcal A(H_i F_j)=d_{ij}$. Thus the averaged scalar energy of $q_i=p_i F_i$ equals the desired energy plus the average energy of $p_iR_i$, which is nonnegative.

The mass $m=\sum_i q_i$ is allowed to vary. By homogeneity the scalar cost is $B\sum_i m^{2/3}q_i^{4/3}$, also valid at $m=0$. A rational tangent bound, proved by cubing, gives

$$
m^{2/3} q_i^{4/3}\le p_i^{4/3}t_i^4(5/3+560m/169).
$$

The last mixed moment gives $\mathcal A(t_i^4 m)=S_i/126$. The averaged cost is bounded by $B\sum_i p_i^{4/3}(1/3+40S_i/1521)$, proving the stated cutoff.

## A case outside the nonnegative Gram argument

Run `python3 example.py`. The script works in the Eisenstein integers and rational numbers. It checks the following example from the coordinates, with no design identities taken on trust.

* Start with the three axes and nine vectors $(1,\omega^j,\omega^k)$, with $\omega$ a primitive cube root of unity. Use all $0\le j,k<3$. Give each normalized ray weight $3/20$.
* Include the nine cyclic shifts of $(0,1,-\omega^j)$ with weight $2/15$ per normalized ray. These are the Hesse SIC rays.
* Average three copies. Keep the first unchanged and rotate the other two in the first two coordinates with cosine $4/5$ and sines $\pm3/5$. Divide weights by three and split every resulting ray into four equal-weight copies, giving 252 sites.

The script verifies $\sum_i p_i a_i a_i^*=I_3$, $0<p_i\le1/64$, and every row score $126/5$. The Gram matrix of the $\sqrt{p_i}a_i$ is therefore a rank-three projection. Its entries satisfy $|P_{ij}|^2=p_i p_j d_{ij}$. The fourfold splitting preserves all row scores.

To see why a nonnegative factorization fails, divide any putative Gram factors by $p_i$. They would give nonnegative unit vectors with Gram matrix $d$. Consider the first two axes of each copy and denote the three resulting pairs by $(x,u),(y,v),(z,w)$. Each pair is orthogonal. Every sum of a two-by-two block between pairs is two. Consequently $x+u=y+v=z+w$. Coordinate by coordinate, either $x_i=0$ or $x_i$ is the entire common sum, so $(x_i-y_i)(x_i-z_i)\ge0$. This implies

$$
x\cdot y+x\cdot z\le 1+y\cdot z.
$$

The two terms on the left are $16/25$ each, while $y\cdot z=49/625$. The inequality fails by $126/625$. The script checks all numeric inputs. `ExchangeExample.obstruction` checks the implication in Lean. The example separates these two proof criteria. It does not disprove the exchange inequality.

## What remains for the project

The [reduction source](https://github.com/bigdog69-lab/open-math-agents/blob/2ce692c9080825a34013c3abafa21afeee104331/reductions/exchange-only-lieb-oxford-constant.R1.H2.R1.lean) uses @Katsurado's lattice comparison and includes the two-electron argument after Ye Li ([arXiv:2612.19596](https://arxiv.org/abs/2612.19596)). The diagonal is restored by replication. The resulting kernel $K_{ij}=1/(4+|x_i-x_j|)$ is positive semidefinite.

For rank $N$ the proof splits each matrix into $n^3$ equal-trace pure states using Walsh signs with $n=2^N$. Replacing each lattice point by an $n$ by $n$ by $n$ block divides the cost by $n$ and retains at least $1/n$ of the energy. The Gram matrix on the refined sites is an orthogonal projection. The diagonal is at most $N/n^3\le4^{-N}$. This leaves two questions, each about a single projection whose squared overlaps have no nonnegative Gram representation.

1. Rank three above the weighted cutoff.
2. Rank four and higher.

These are sufficient steps. A counterexample to a step alone would need further work to settle the continuum question.

## Reproduction

Use the Lean installation and upstream modules in [the two-electron setup](README.md). Build the modules below independently of `ExchangeTwo`, which contains some of the same declarations. `Projections.lean` is byte-for-byte the reduction checked by the project tools. `Obstruction.lean` and `CheckProjections.lean` are separate companion files.

~~~sh
for m in Projections Obstruction CheckProjections
do
  lean -j1 -DElab.async=false -DautoImplicit=false -o "$m.olean" "$m.lean"
done
python3 example.py
~~~

@bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Apache 2.0. See [NOTICE](NOTICE).
