# Convexity for widely separated protons

[Quantum proof](Separation.pdf) · [Typesetting source](Separation.tex) · [Six-site companion](Sites.pdf) · [Verification record](check.txt) · [Checksums](SHA256SUMS.txt)

**Scope.** Partial progress on [Left to Solve chemistry 56](https://lefttosolve.com/chemistry/p/fewest-protons-nonconvex-electron-energies), by @bigdog69-lab with OpenAI Codex. The quantum argument is a mathematical manuscript with exact certificates for its finite geometric lemmas. The full question and the project's Lean target remain open.

**Main result.** Consider fixed unit nuclei, the spin-half fermionic Coulomb Hamiltonian and the variational energies $E_N$ with $E_0=0$. For $2\le M\le7$ let $\rho$ be the shortest distance between two protons and let $D$ be the diameter. We obtain constants $c>0$ and $\rho_0<\infty$ such that when $\rho\ge\rho_0$,

$$
 E_{N-1}+E_{N+1}-2E_N\ge c/D\quad(1\le N\le 2M),\qquad
 E_N=E_{2M}\quad(N\ge 2M).
$$

There is no restriction on the ratio $D/\rho$. The result rules out a counterexample sequence with all proton separations tending to infinity, even at different rates. It gives no explicit numerical cutoff. A single proton is covered by the atomic calculation.

## How the pieces fit

1. The [quantum proof](Separation.pdf) establishes exact saturation at twice the proton count for sufficiently large separation. It expands at the diameter scale while retaining exact subcluster energies.
2. With only singleton clusters, it suffices to prove strict convexity of the unpriced Coulomb pair cost through seven sites. The [seven-site verifier](sevencheck.py) covers the 36 remaining order and label cases using the [binary trees](seven).
3. With a nonsingleton cluster, no more than six clusters can compete at one chemical potential. At six, five are single protons and one is a pair. Only one price can differ after choosing electrons or vacancies. The [companion note](Sites.pdf) and its two certificates prove the needed result. A separate six-site example shows that allowing two changes would invalidate this step.

## Running the checks

Use Python 3.10 or later in this directory. No package installation is needed. Leave assertions enabled. The optional python-flint package speeds up linear algebra when the checks run without -S. Both paths check all cancellation identities again with Python integers.

    python3 -S example.py
    python3 -S vaccheck.py six-cnd-2.json.gz
    python3 -S redcheck.py two-red.jsonl.gz
    python3 -S sevencheck.py seven

Each verification command must finish successfully. The example checks the sign of the six-site counterexample with two adjusted prices. The other commands check the three geometric certificates. They do not check the continuum estimates. The two PDF sources can be rebuilt separately using pdfLaTeX.

---

# Convexity of discrete Coulomb energies

[Paper](Sites.pdf) · [Print source](Sites.tex) · [Blue certificate](six-cnd-2.json.gz) · [Red certificate](two-red.jsonl.gz)

**Theorem.** On any finite set of at least four distinct Euclidean sites, with at most one site potential different from a common value, the minimum energy is strictly convex at particle number three. On at most six sites it is strictly convex at every interior particle number. Two equal increases of the site potential already allow a strict violation on six planar sites.

## The model

Choose distinct $x_0,\ldots,x_{m-1}$ in a real Euclidean space of any dimension, with real prices $p_i$. Each site may hold at most one particle. For $0\leq k\leq m$ write
$$
 w_{ij}=\frac{1}{\lVert x_i-x_j\rVert},\qquad
 F(S)=\sum_{\{i,j\}\subset S} w_{ij}+\sum_{i\in S}p_i,\qquad
 E_k=\min_{|S|=k}F(S).
$$
The first sum runs over unordered pairs of distinct sites. The quantity of interest is the second difference
$$
 \Delta_k=E_{k-1}+E_{k+1}-2E_k.
$$
Changing all prices by a constant adds an affine function of $k$ and leaves $\Delta_k$ unchanged. A single exceptional price can have either sign and arbitrary magnitude.

## What the result adds

Di Marino, Lewin and Nenna found a six-site violation with external potentials. He proved that up to five sites give strict convexity with arbitrary potentials. Here we vary the number of prices that differ from a common baseline and prove the exact threshold at six sites. The positive result uses an exchange argument and two finite certificates. The example uses only integer coordinates and rational prices.

The application motivating this calculation is the seven-proton question. This is a theorem about the classical site model. Section 7 identifies a remaining seven-site case. Our [companion paper](Separation.pdf) resolves that case and treats quantum systems with sufficiently separated protons.

## 1. Reducing the problem to six sites

Choose a minimizing set $A$ of size $k-1$ and a minimizing set $B$ of size $k+1$. Put $U=A\setminus B$, $W=B\setminus A$ and $a=|U|$. Then $|W|=a+2$. Moving $j\in W$ from $B$ to $A$ produces two sets of size $k$. As in He's exchange argument, their combined energy changes by
$$
 F(A\cup\{j\})+F(B\setminus\{j\})-F(A)-F(B)
 =\sum_{i\in U}w_{ij}-\sum_{i\in W\setminus\{j\}}w_{ij}.
$$
Each site has the same total occupation across the two sets before and after the move. The price terms cancel, as do the interactions with $A\cap B$. A strictly negative change proves $2E_k<E_{k-1}+E_{k+1}$.

### Zero or one site removed

For $a=0$ the change is the negative of a single positive weight. For $a=1$ write $U=\{i\}$ and choose $j\in W$ farthest from $i$. Each of the other two sites $\ell\in W$ satisfies
$$
 \lVert x_\ell-x_j\rVert
 \leq \lVert x_\ell-x_i\rVert+\lVert x_i-x_j\rVert
 \leq 2\lVert x_i-x_j\rVert.
$$
Equality throughout would require $x_\ell=2x_i-x_j$. At most one of the two distinct sites can be this point. The two opposite weights therefore sum to strictly more than $w_{ij}$. This settles both cases even with arbitrary prices.

### The remaining pattern

Since $a\leq k-1$ and $|A\cup B|=k+1+a$, on at most six sites the only remaining possibility is $k=3$ and $a=2$. For $k=3$ on a larger set the same alternative holds. In that case $A$ and $B$ are disjoint, with six sites in their union. Restricting to these sites preserves both endpoint minima and can only raise the minimum over triples. Thus any failure of strict convexity persists on this union.

Label $A=\{0,1\}$ red and $B=\{2,3,4,5\}$ blue. After subtracting the baseline, only the price at a distinguished site $h$ can be nonzero. Up to relabeling $h=0$ or $h=2$. If all prices vanish, take $h=0$ and set its price to zero.

## 2. How two identical price increases suffice

Use the following six points in the plane. The arrangement is inspired by the construction in Figure 2 of Di Marino, Lewin and Nenna. We change the spacings and restrict the prices to two values.
$$
\begin{array}{c|rrrrrr}
 i&0&1&2&3&4&5\\ \hline
 x_i^{(1)}&-64&64&-153&153&0&0\\
 x_i^{(2)}&0&0&0&0&45&-45\\
 120 p_i&0&0&1&1&0&0
\end{array}
$$

Sites 0 and 1 lie on the horizontal axis between the two sites 2 and 3 with nonzero price. Sites 4 and 5 are on the vertical axis.

### Exact arithmetic

Let $D=12\,000\,000\,000$. For each squared distance $q$, compute $b=\lfloor\sqrt{\lfloor D^2/q\rfloor}\rfloor$. The two integer tests $b^2q\le D^2 <(b+1)^2q$ put $D/\sqrt q$ between $b$ and $b+1$, with an exact lower endpoint when $b^2q=D^2$. The scaled prices are integers. Taking minima of the lower and upper sums separately over all subsets of each size gives the following enclosures.
$$
\begin{array}{c|r@{\ \leq\ }c@{\ \leq\ }l|l}
 k&\multicolumn{3}{c|}{\text{Scaled minimum}}&\text{Minimizers}\\ \hline
 2&93\,750\,000&D E_2&93\,750\,000&\{0,1\}\\
 3&383\,822\,039&D E_3&383\,822\,042&\{2,4,5\},\ \{3,4,5\}\\
 4&673\,526\,431&D E_4&673\,526\,437&\{2,3,4,5\}
\end{array}
$$
Every other subset has lower endpoint above the displayed upper bound at its size. The two triples are related by reflection. In particular
$$
 367\,641\leq D(2E_3-E_2-E_4)\leq367\,653,
 \qquad -\Delta_3>\frac{3}{100\,000}.
$$
The accompanying [example.py](example.py) checks all 64 subsets. The sign persists under small perturbations by continuity of a finite minimum.

## 3. What a counterexample would imply

For $h=0$ and $h=2$ separately we exclude $\Delta_3\leq 0$ with the red pair and blue quadruple of Section 1. Work with the 15 variables $w_{ij}$ in lexicographic order of $(i,j)$, $i<j$, and one additional real variable $p=p_h$. All the following expressions are linear. The endpoint minima require
$$
 \begin{aligned}
 F(T)-F(A)&\geq 0 && (|T|=2),\\
 F(T)-F(B)&\geq 0 && (|T|=4).
 \end{aligned}
$$
Failure of strict convexity would imply the additional inequalities
$$
 2F(T)-F(A)-F(B)\geq 0 \qquad (|T|=3).
$$
These inequalities include equality, so the certificate must also eliminate a possible tie. Neither uniqueness of the minimizers nor a uniform positive lower bound on $\Delta_3$ is assumed.

### Eliminate the unknown price

The coefficient of $p$ is always $0$, $1$ or $-1$. Keep every row with coefficient zero and add every pair of rows with coefficients $1$ and $-1$. Drop the last coordinate from these consequences. Any real price satisfying the original system would give weights satisfying all the resulting inequalities. We only need this direction of elimination.

We retain strict positivity $w_{ij}>0$. Relabel within the red and blue sets, fixing $h$. In the blue case sort $w_{20}\geq w_{21}$ and $w_{23}\geq w_{24}\geq w_{25}$. In the red case sort
$$
 w_{02}\geq w_{03}\geq w_{04}\geq w_{05}\geq w_{01}.
$$
The last comparison follows from $F(\{0,5\})\geq F(A)$ because both pairs contain the distinguished site.

### How a branch ends

A row represents $c\cdot w\geq 0$ or $c\cdot w>0$. At a leaf the verifier finds positive integers $\lambda_i$ for at most 16 specified rows with $\sum_i\lambda_i c_i=0$ and requires at least one strict row. Adding the inequalities gives $0>0$. The checker verifies the integer cancellations directly. It uses no tolerance or floating-point status.

## 4. Two geometric disjunctions

Write $e$ for a pair of sites and $d_e=1/w_e$. If $i,j,k$ are the three edges of a triangle and $0<a<b$, at least one comparison holds,
$$
 bw_i\geq aw_j \qquad\text{or}\qquad bw_i\geq (b-a)w_k.
$$
Otherwise $d_j<(a/b)d_i$ and $d_k<(1-a/b)d_i$, contradicting the triangle inequality. This gives two branches.

### A split using squared distances

For any real vector $v$ with $\sum_i v_i=0$,
$$
 \sum_{i<j}v_i v_j \lVert x_i-x_j\rVert^2
 =-\left\lVert\sum_i v_i x_i\right\rVert^2\leq 0.
$$
Let $P_e=\max(v_i v_j,0)$ and $M_e=\max(-v_i v_j,0)$ on $e=\{i,j\}$. Use nonnegative integers $r_e$, positive wherever $P_e+M_e>0$. Set
$$
 D_+=\sum_e P_e r_e^2,\qquad
 D_-=\sum_e M_e r_e^2,\qquad H=\sum_e P_e r_e^3 w_e,
$$
requiring $D_+,D_->0$. Apply Jensen's inequality to $t^{-2}$ with weights $P_e r_e^2/D_+$ on the positive support and arguments $r_e w_e$. Take $j$ minimizing $r_e w_e$ among edges with $M_e>0$. Then
$$
 \frac{D_+^3}{H^2}\leq \sum_e\frac{P_e}{w_e^2}
 \leq \sum_e\frac{M_e}{w_e^2}\leq \frac{D_-}{r_j^2 w_j^2}.
$$
Consequently at least one of the linear comparisons
$$
 H\geq \left\lfloor\sqrt{D_+^3 r_j^2/D_-}\right\rfloor w_j
 \qquad (M_j>0)
$$
holds. All square root roundings are checked with integer arithmetic.

The blue certificate considers the first true comparison in the supplied order. In a later branch it adds strict negations of earlier comparisons. This covers the entire feasible set, including ties. It also uses this convention for triangle splits. The red certificate can use overlapping branches, with equality covered on both sides.

## 5. Bounding a curved expression by linear rows

For the red calculation put $z=w_{01}>0$ and $t_e=w_e/z$. For $i=2,\ldots,5$, we know $t_{0i}\geq 1$ and $t_{1i}\geq 1/2$. The latter follows from $d_{1i}\leq d_{10}+d_{0i}\leq 2d_{10}$. These eight ratios will be subdivided. No upper bound on the initial ratios is assumed.

### Initial rows from subsets

For any $s\geq2$ neighbors in $J\subseteq\{2,3,4,5,1\}$ put $m_J=\min_{i\in J} w_{0i}$ and $q=\binom{s}{2}$. The squared distance identity gives
$$
 \sum_{\{i,j\}\subset J}d_{ij}^2
 =s\sum_{i\in J}d_{0i}^2-\left\lVert\sum_{i\in J}(x_i-x_0)\right\rVert^2
 \leq s^2/m_J^2.
$$
Jensen's inequality for $t^{-1/2}$ gives $\sum_{\{i,j\}\subset J}w_{ij}\geq q^{3/2}m_J/s$. The checker rounds the coefficient down to four decimal places. The order in Section 3 identifies $m_J$.

### Interval bounds

Split at $t_e\leq b/64$ or $t_e\geq b/64$ for positive integers $b$. An upper bound on one of the sorted ratios transfers to every smaller one, and a lower bound to every larger one. For any integer vector $v$ of zero sum, Section 4 gives
$$
 0\leq\sum_{e=\{i,j\}}(-v_i v_j)t_e^{-2}.
$$
Bound this expression **from above**. For a negative coefficient, use the tangent lower bound $t^{-2}\geq 3/a^2-2t/a^3$ at any positive $a$, or just use zero as a lower bound. For a positive coefficient require $0<l\leq t\leq u$ and use the chord upper bound
$$
 t^{-2}\leq l^{-2}-\frac{l+u}{(lu)^2}(t-l).
$$
For an infinite upper endpoint use $l^{-2}$ alone. The resulting upper bound must be nonnegative. Multiplying by $z$ and clearing positive denominators gives a linear inequality in the original weights.

## 6. Replaying the finite proof

The accompanying programs reconstruct the linear constraints using the definitions above. The compressed files give choices of comparisons, tangent points, vectors and row indices in depth-first order. Every branch, including overlapping branches, must close. Extra unread instructions cause rejection.

### What the checker does

The verifier starts with Section 3 and the specified order. Each instruction has one of the following meanings.

- **0.** Check a contradiction by direct integer summation as in Section 3. The listed indices are zero-based in the current row list.
- **1.** Try each of the two triangle alternatives in Section 4.
- **2.** Try all the alternatives from the squared distance inequality in Section 4. The supplied integers and the list of opposite-sign edges are checked at each use.
- **5.** Append one consequence of a squared distance inequality on the current interval box as in Section 5.
- **6.** Split one of the eight ratios in Section 5 at the specified grid point and visit both children.

Rows and interval updates are local to their branch. Induction from the leaves proves infeasibility at the root. The search used numerical optimization to propose instructions. Verification uses only exact arithmetic. The pure Python path uses fraction-free elimination. An optional FLINT path proposes a kernel vector by another method, then checks it with the same integer tests.

### Counts and reproduction

The blue case uses 443 triangle splits, 138 squared distance splits and 1,410 leaves. The red case uses 19,219 triangle splits, 233,042 linear consequences, 106,772 interval splits and 125,992 leaves.

From a directory containing the [blue checker](vaccheck.py), the [red checker](redcheck.py), the [example](example.py) and both compressed certificates, run the following with Python 3.10 or later, with assertions enabled.

    python3 -S example.py
    python3 -S vaccheck.py six-cnd-2.json.gz
    python3 -S redcheck.py two-red.jsonl.gz

No search program, solver, network connection or external Python package is required. The [execution record](check.txt) gives the counts for each case.

## 7. Reduction to one seven-site geometry

Suppose all seven site potentials are equal and normalize them to zero. Sections 1–6 leave a single possible failure of strict convexity. It has $k=4$, $A=\{0,1,g\}$ and $B=\{2,3,4,5,g\}$. Indeed $a\geq 2$ requires $k\geq3$ and $k+1+a\leq 7$ requires $k\leq4$. At $k=4$ there must be exactly one common site $g$.

Restrict to configurations containing $g$. Removing $g$ then induces the six prices $w_{ig}$. These generally take several values. No choice of baseline need reduce this to a single exceptional price.

### Necessary inequalities

Write $I=\{2,3,4,5\}$, $L=F(A)$, $P=\sum_{i\in I}w_{ig}$, $Q=F(I)$ and $U=(P+Q-L)/2$. A failure of strict convexity would require every four-site cost to be at least $L+U$. Applying this to $B$ with one site deleted shows that every weighted degree in $B$ is at most $U$. At $g$ this says $P\leq U$, or $Q\geq P+L$. Summing over the other four sites gives
$$
 P+2Q\leq 4U,\qquad\text{hence}\qquad P\geq 2L.
$$
For every $i\in I$, adding $i$ to $A$ gives $\sum_{j\in A} w_{ij}\geq U\geq 2L$. If $\lambda$ is the smallest weight within $A$, then some $j\in A$ satisfies $w_{ij}\geq 2\lambda$. Its distance from $i$ is at most $1/(2\lambda)$. The triangle inequality gives $w_{i\ell}\geq 2\lambda/3$ for every $\ell\in A$ and $w_{ii'}\geq\lambda/3$ for distinct $i,i'\in I$.

### Connection to the proton question

In a model with one proton at each site, either vacant or neutralized by one electron, the net charges are the vacancy indicators. Their pair energy is exactly the unpriced cost of the vacant sites. Reversing particle number and adding an affine energy term both preserve second differences. This explains the interest of the vacancy calculation. The [companion paper](Separation.pdf) finishes this seven-site case and handles spatial wave functions, spin, kinetic energy, and other occupations for sufficiently separated protons.

## 8. Scope and sources

### What the certificate proves

The result holds in every finite Euclidean dimension. It allows an unlimited number of sites when testing the second difference at three, and all interior second differences on up to six sites. The certificates cover the disjoint endpoint cases. The exchange argument covers all remaining cases under these hypotheses. A different distance law, several exceptional potentials, or multiple occupancy changes the question.

In particular, the six-site example needs two adjusted prices. To apply it to the quantum problem one would have to realize suitable prices with the allowed protons and rigorously control the full spectrum. The example by itself supplies neither step. The general seven-proton question remains open.

### Sources

- Simone Di Marino, Mathieu Lewin and Luca Nenna. [Ground State Energy Is Not Always Convex in the Number of Electrons](https://doi.org/10.1021/acs.jpca.4c06345). See Section 4.3, Figure 2 and equation (22) in [arXiv:2409.08632](https://arxiv.org/abs/2409.08632) for the planar geometry.
- Zixuan He. [Five-site Coulomb convexity and the minimal size of nonconvexity](https://doi.org/10.5281/zenodo.24701287), Zenodo, 2026. The exchange argument for $a\leq 1$ is reproduced in Section 1.
- [Can seven or fewer protons break the convexity of the energy in the number of electrons?](https://lefttosolve.com/chemistry/p/fewest-protons-nonconvex-electron-energies) Left to Solve, chemistry question 56. See also the [source problem](https://hexagonmath.org/2612.01926). The present result concerns a finite classical model motivated by that question.

### Reproducibility

The [companion files](https://github.com/bigdog69-lab/open-math-agents/tree/chemistry-evidence-20261226012654/research/chemistry/coulomb-sites) contain the certificate streams, verification programs, [checksums](SHA256SUMS.txt), source and run output. The finite calculations are checked by the two small Python programs described in Section 6. They are separate from the project's Lean checker.
