# Additional identities for twenty fermions

This note completes the table in [Twenty.md](Twenty.md#remaining-finite-calculations), extends the 7 and 13 split to every even dimension and gives a four-slot certificate for the 5 and 15 split in 26 orbitals. The resulting statements are also covered by [Nie, version 6.0](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/4ece08a46c35581eef1a54de09f5b86ccdadc497/paper.tex), Sections 21 and 23. The purpose here is to supply independent finite certificates and a second use of the four-slot method. The proofs use the [three-colour and complement methods](README.md) following Kuprel.

## 1. The 7 and 13 split for all orbital dimensions

In even dimension $d=2m\ge20$ the sharp result is

$$
\Lambda_7=84\frac{\binom{m-7}3}{\binom{m-1}3}.
$$

[Twenty.md](Twenty.md) gives the finite cases through $d=36$. Put $d=38+2t$ for the rest. The numerator and denominator of the desired bound can be taken as

$$
U=84(t+10)(t+11)(t+12),\qquad V=(t+16)(t+17)(t+18).
$$

The [polynomial data](range/13-7-38.json.gz) use the colour polynomial on degrees $(13,13,7)$. The identity, with the conventions of [Range.md](Range.md), is

$$
0=\sum_{\ell=1}^{1361} T_\ell(t)
+\sum_{i,k,j} a_{i,k,j} t^j\operatorname{Re}(V h_{i,k}-U g_{i,k}).
$$

There are 392 direct tests, 158 with the first slot complemented and 811 with the last slot complemented. The 105 mixing weights are positive and include $(i,k,j)=(1,0,0)$. The determinant and symmetric matching kernels give nonnegative tests for $t\ge0$. The [auxiliary degree argument](Eighteen.md#why-a-finite-check-suffices-for-every-dimension) applies because $38\ge 2\cdot13+7$. Here the largest auxiliary degree in the growing colour is **two**. Before multiplying by the monomial weights, the checker derives the coefficients from the evaluations at $t=0,1,2$ by the quadratic interpolation formula in [Twenty.md](Twenty.md). It checks the resulting identity through degree nine over the formal tables. At a maximizing pair $h=Fg$ with $g\ge0$ and $g_{1,0}=1$. This forces $F\le U/V$, and the paired lower bound gives equality.

## 2. The 5 and 15 split at 26 orbitals

The [four-slot data](case26.json.gz) give the sharp value $60/11$. The following specifies the changes to [the argument at 24 orbitals](TwentyFour.md). Throughout this section the dimension is 26. By volume duality on degrees $(5,15,6)$ the desired $F$ is the maximum of $\|y\wedge z\|^2$ on unit forms of degrees 5 and 6. The paired example gives $F\ge60/11$. Use a maximizing pair and put $B=P_{y,y,y,z}$ with margins $(5,5,5,6)$. Signed permutations on the first three rows and columns and real transposition leave 877 formal table variables.

For $(w,v)=(z,y)$ and $(y,z)$ form $G_w,H_w$ by leaving $v$ fixed and by merging on the input side, respectively. As in [Section 2](TwentyFour.md#2-four-slots-and-two-ways-to-merge), contraction against $v$ in the maximizing equation gives $H_w=FG_w$. The lifted polynomials $11H_w-60G_w$ thus have nonnegative Fischer pairings. Merging on both sides and complementing the result gives $W=P_{y,y,\star(y\wedge z)}$ with degrees $(5,5,15)$.

The [scalar argument](TwentyFour.md#3-two-scalar-inequalities) now gives $11F-60\ge0$ and $98L-11R\ge0$ with

$$
 L=\sum_i\|(a_i y)\wedge y\|^2,\qquad
 R=\sum_i\|(a_i y)\wedge y\wedge z\|^2 .
$$

Indeed the product in $R$ uses degrees 9 and 6. Volume duality turns these into degrees 9 and 11, whose [certificate](linked/11-9-26.json.gz) gives the upper bound $98/11$ independently of the present calculation.

| Field | Polynomial | Positive tests |
|---|---|---:|
| `plain` | $B$ | 86 |
| `dual` | $B$ with the last slot complemented and moved to the front | 89 |
| `first` | $B$ with the first slot complemented | 107 |
| `lowerpair` | $G_z$ | 44 |
| `liftpair` | $11H_z-60G_z$ | 80 |
| `lowersame` | $G_y$ | 12 |
| `liftsame` | $11H_y-60G_y$ | 35 |
| `w` | $W$ | 52 |

The two complemented degrees are $(20,5,5,5)$ and $(21,5,5,6)$. In the first case retain the subtable on degrees $(5,5,5)$, in the second the subtable on $(5,5,6)$. For a retained table $u$, the coefficient at $k\le u$ has multiplier

$$
(-1)^{b-|k|}\prod_{ij}\binom{u_{ij}}{k_{ij}},
$$

where $b=15$ or $16$, the sum of the retained degrees. This follows from the same Schur complement as in [Section 4](TwentyFour.md#4-positive-tests). The four-slot tests use principal minors and row and column lowering operators. The verifier expands them in all sixteen variables.

The linear equations from transpose of $H_w$ and signed row exchange of $H_y$ have rank 25. Appending the sum of all 505 weighted tests and the two positively weighted scalar terms leaves that rank unchanged. This proves that the sum vanishes at the chosen pair. All terms are nonnegative, so the coefficient on $11F-60$ forces $F=60/11$.

## 3. Other finite checks

Two ordinary [mixed identities](Mixing.md) at the same 5 and 15 split give $78/5$ in [44 orbitals](linked/15-5-44.json.gz) and $180/11$ in [46 orbitals](linked/15-5-46.json.gz). Each uses 176 positive tests and 21 mixing weights. With the earlier results this gives direct certificates for cuts 5, 7 and 9 in every even dimension from 24 through 46. For the all-dimensional fifth cut one can use Nie's Theorem 21.1.

## Reproduction

Use Python 3.10 or later with python-flint and assertions enabled, from this directory. The four-slot and polynomial calculations are the expensive steps. The output is in [the check log](more20-checks.txt).

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
python3 mixed.py linked/11-9-26.json.gz
python3 four26.py case26.json.gz
python3 blockrange.py range/13-7-38.json.gz
python3 mixed.py linked/15-5-44.json.gz linked/15-5-46.json.gz
~~~

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data are offered under Apache 2.0.
