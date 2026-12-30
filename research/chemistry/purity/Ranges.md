# Middle cuts in 43 particle counts

**[Every cut through 100 particles](everycut/README.md)** · Quantitative stability for each of the 2,500 pairs of particle count and smaller side. No restriction on the number of orbitals. The [paper](everycut/Every-cut.pdf) combines two earlier results with new integer certificates. The complete conjecture remains open.

**[Unequal cuts](unequal/README.md)** · For smaller sides 14 through 28 the bound now holds for all complementary sizes. [Lean](unequal/lean/README.md) covers smaller sides 15 through 28.

**Update.** A [new proof](cross/README.md) gives the middle cut with stability constant $1/16$ for every particle count from 2 through 201. The earlier argument below includes the Lean results.

Fix a unit antisymmetric $N$-particle state with a finite set of $d\ge N$ orbitals. Write $N=2k$, $C=\binom{2k}{k}$ and let $\rho_k$ be its trace-one $k$-particle marginal. In the ranges below,

$$
 \operatorname{Tr}(\rho_k^2)\le 1/C.
$$

Each row refers to every integer $k$ in the indicated ranges, with no upper bound on $d$. A Slater determinant attains equality.

| Half size $k$ | Even particle counts | Count | Checks |
| --- | --- | ---: | --- |
| 15, 18–33 | 30 and 36–66 | 17 | Lean and exact integers |
| 16, 17 | 32, 34 | 2 | Lean and exact integers using multiple anchors |
| 40–46 | 80–92 | 7 | Lean and exact integers |
| 56–72 | 112–144 | 17 | [Lean and exact integers](middle145/README.md) |

This is partial progress on [the middle cut](https://lefttosolve.com/p/fermionic-k-body-purity-slater-maximal.R1.H2). The gaps at $k=34,\ldots,39$ and $47,\ldots,55$, and all $k\ge 73$, are outside this proof. Failure to find a separating matrix would give no physical counterexample.

## Checking the result

From this directory, the following three commands check the integrity of this package and the integer calculations. Python 3.9 or newer suffices. No numerical solver is needed.

~~~sh
sha256sum --check SHA256SUMS.txt
python3 -I verify.py N32.json N34.json
python3 -I single.py *-anchor.json
~~~

[Bind.lean](lean/Bind.lean) proves the 26 cases in the first three rows together as `FermionJoint.verified`. Its output is in [lean-checks.txt](lean-checks.txt). To reproduce in the [project checkout used here](https://github.com/lefttosolve2/open-math-agents/tree/3f5e588ca45b148bd19c83c9d835fdd261021993), first build the merged parent module `OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1`. In a shell with the project's Lean 4.33.1 environment loaded, change into the downloaded `lean/` directory. The following commands build the modules in dependency order.

~~~sh
export LEAN_PATH="$PWD:$LEAN_PATH"
ulimit -s 65536
for m in FBlocks FParameters FDual FCert32 FCert34 FMain \
         JCode JArith JOne FSingle JShort1 JShort2 JShort3 \
         JUpperA JUpperB FAll Bind
do
  lean -j1 -DElab.async=false -DautoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
~~~

This is a modular research proof. The physical result in `Bind.lean` is unconditional on any other reduction step. No other contributor's pending submission is imported. The independent [Joint.lean](Joint.lean) is the shorter entry point if only the two exceptional cases are needed. It should be checked on its own, outside this module graph.

## Why one matrix suffices in 41 of the cases

Use the [three-copy tensor and notation](README.md) and set $A_{ab}=D(k,a,b)$ for $0\le a,b\le k$. Symmetry makes $A$ a symmetric matrix and $A_{00}=C^2\operatorname{Tr}(\rho_k^2)$. By equation (1) in that derivation, absorbing the positive factors $C\binom{k}{a}$ into the weights gives

$$
 A_{ab}=\sum_{j=0}^k u_{aj} W_j(k,2k-a,b),\qquad u_{aj}\ge0 .
$$

The last row has $u_{kj}=0$ for odd $j$, and $u_{k0}\ge 2A_{00}-C$. These are consequences of antisymmetry and the projection onto the completely antisymmetric component.

Each record contains a positive integer $S$ and the upper triangle of an integer skew-symmetric matrix $L$ with zero diagonal. For every permitted pair $a,j$, the checker verifies

$$
 R_{aj}=S\bigl(\mathbf{1}_{a=0}-\mathbf{1}_{a=k,j=0}\bigr)+
 \sum_{b=0}^k L_{ab} W_j(k,2k-a,b)\ge0 .
$$

Multiplication by $u_{aj}$ and summation give

$$
0\le\sum_{a,j}R_{aj}u_{aj}
=S(A_{00}-u_{k0})+\sum_{a,b}L_{ab}A_{ab}
=S(A_{00}-u_{k0})\le S(C-A_{00}).
$$

Division now proves the claimed bound. The checker also verifies equality on each determinant column $j=k-a$. No strict separation is required. The cases $k=16,17$ instead use the [joint argument](README.md), which couples several choices of the fixed index.

## Independent arithmetic and search

[The Python verifier](single.py) uses the three-term recurrence for the signed Johnson eigenvalues. At fixed $p=k,q=2k-a$, write $w_b=W_j(p,q,b)$, $w_0=1$, $\theta=w_1=j-(p-j)(q-j)$. Then

$$
 (b+1)^2 w_{b+1} =
 (\theta+b(p+q-2b))w_b-(p-b+1)(q-b+1)w_{b-1}.
$$

This follows by multiplying the distance-$b$ adjacency matrix by the distance-one matrix. A neighbour of a vertex at distance $b$ moves one step closer in $b^2$ ways and one step farther in $(p-b)(q-b)$ ways. The other $b(p+q-2b)$ choices leave the distance unchanged. The recurrence includes the sign $(-1)^b$. Lean uses the binomial sum instead. All the divisions in the Python recurrence are checked for zero remainder.

To search, scale each unknown $L_{ab}$ by the square root of
$\binom{k}{a}\binom{2k}{a}\binom{k}{b}\binom{2k-a}{b}$, which is symmetric in $a,b$. Scale each inequality by the corresponding Johnson multiplicity factor. After a floating-point solve, project onto the determinant equalities at higher precision in these scaled coordinates. Round only the entries with $0<a<b$, then determine $L_{a0}$ exactly from $R_{a,k-a}=0$ for $a>0$. Direct rounding without the projection can lose many digits in the first row. All that matters for verification is the resulting integer matrix.

The method builds on [Aquila, §8](https://hexagonmath.org/2612.05730), the [parent proof](https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean) by @mrjohnson27 and @retiredrats' parity and stability observations on the [task desk](https://lefttosolve.com/p/fermionic-k-body-purity-slater-maximal.R1.H2). Those notes already report the 24 single-matrix cases below $k=47$. We independently generated the witnesses, checked the finite inequalities in Lean and extended the computation to $k=56,\ldots,72$.

@bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and proofs are distributed under the accompanying Apache 2.0 license.
