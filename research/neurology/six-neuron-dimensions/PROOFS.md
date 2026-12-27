# Minimum open embedding dimensions for the 50 appendix cases

For the cases numbered in [Ruys de Perez, Matusevich and Shiu, Appendices A and B](https://arxiv.org/abs/2108.04995v2), the least open dimension is 2 in 28 cases, 3 in 20 cases and infinite in two. The individual answers and certificates are in [dimensions.csv](dimensions.csv). This note explains the mathematical implications of the finite tests in [verify_bounds.py](verify_bounds.py). The tests alone do not constitute a formal proof of the geometric lemmas.

## Convention

A code is the set of all words $w(x)=\{i:x\in U_i\}$ as $x$ ranges over $\mathbb R^d$. Each region is open and convex. Write $U_s$ for the intersection on labels in $s$, so $U_{56}=U_5\cap U_6$. The trunk of $s$ consists of all words containing $s$. It records exactly the word types in $U_s$. Thus if two trunks coincide, their corresponding intersections coincide as sets of points, and a nonempty trunk means a nonempty intersection. The digit strings in the certificate column use this convention. Every target includes the empty word.

## Upper bounds for 48 cases

Use the drawing in the witness column with its case number to look up the six lists of integer rows in [inputs.json](inputs.json). A row $(a,b)$ means $a\cdot x<b$. Finite intersections of these half-spaces are open and convex. For each possible word, the checker either evaluates a rational point in the proposed atom, or checks a proof that this atom is empty. The set of feasible words agrees exactly with the printed target. This proves the upper bound in the indicated dimension. It also exhibits every empty firing pattern required by the sources.

A proof of emptiness starts with the rows of the active regions. For an inactive neuron, one of its inequalities must fail. An internal node chooses an as yet unused inactive neuron and has a child for every possible failed row, in file order. A leaf uses only the active inequalities and the chosen failures on this path. It is valid even if more inactive neurons remain. Its positive integer linear combination cancels the variables and implies either $0\le b$ with $b<0$ or $0<b$ with $b\le0$. A positive coefficient on at least one strict row makes the sum strict. Induction on the tree proves emptiness, including cases where a non-strict comparison is essential.

A split is stored as a list beginning with the 1-based neuron number. A leaf begins with zero followed by pairs of row index and multiplier. The indices are zero-based in the concatenation of the region lists. A null entry in [exclusions.json](exclusions.json) requires a witness instead. For a slice, each map row contains the linear coefficients, the additive constant and a common positive denominator for that output coordinate. Substituting this affine map into the credited parent inequalities gives the stored drawing. The verifier checks equality after positive rescaling, checks the linear part has full column rank and tests all words again in the smaller space.

Two formulas can be read directly without a parent drawing.

* **A.3 (9), Triangle.** In the plane put $z=1-x-y$. The first three regions are $x>3/4$, $y>3/4$, $z>3/4$, respectively. Intersect the open triangle $x,y,z>0$ with $z<2/3$, $y<2/3$, $x<2/3$, respectively, to get the last three.
* **A.3 (5), Petals.** In three dimensions put $T=a+b+c$. Use the following six regions. Every row of the table is a conjunction.

| Neuron | Conditions |
|---|---|
| 1 | $T>1$, $T<3+a$, $T<3+b$, $T<3+a-c$ |
| 2 | $T>4$, $c<0$, $T<3+a-c$ |
| 3 | $b<0$, $c<0$ |
| 4 | $a<0$, $c<0$ |
| 5 | $a<0$, $T>1$, $T<3+a-c$, $T<3+b$ |
| 6 | $a<0$, $b<0$ |

Both formulas keep the same set of words on replacing every strict comparison by the corresponding weak comparison. Each region is nonempty, so the weak inequalities give its closure by interpolation from an interior point.

## Lower bounds from the nerve

**Helly (36 cases).** Each certificate is a minimal missing face of size $k$. The whole intersection is empty, but every subfamily of size $k-1$ intersects. Helly's theorem for a finite family of convex sets forces $d\ge k-1$. There are 27 triples and nine quadruples.

**Cycle (A.1 (3)).** The regions in order 1, 2, 4, 3 have all four neighboring intersections and neither diagonal intersection. In one dimension the disjoint nonempty open intervals 1 and 4 can be separated by a point between them. Both 2 and 3 meet both intervals, so both contain the separating point. This contradicts the absent diagonal 23. A realization in dimension zero would also give one in dimension one by taking a product with a line.


## Three petals and a transversal

The following planar case of the sunflower obstruction suffices. See [Jeffs, Section 2 and reference 11](https://arxiv.org/abs/2111.01010v2) for the broader method.

Suppose three convex open petals have the same nonempty intersection $G$ in each pair. A convex open set $Y$ meets each petal but misses $G$. Then the ambient dimension is at least three.

Indeed, it suffices to exclude the plane, since products with Euclidean space preserve these properties. Choose one witness in each intersection with $Y$ and one point in $G$. Intersect the petals with a large open ball containing all four points. The bounded core and $Y$ are still disjoint nonempty convex open sets, so a nonzero linear functional separates them. Openness gives strict inequalities at every point on either side. Maximize the functional on the compact closure of the bounded core, at a point $p$. Its value there is below the values at all three witnesses and above every value on the open core.

The level line through $p$ therefore cuts the three bounded petals in three disjoint nonempty open intervals, using the segments from the chosen core point to the witnesses. Each interval has $p$ in its closure. Indeed $p$ belongs to the closure of each petal, and the segment from $p$ toward any interior point of a convex set is interior except possibly at $p$. This last fact follows by taking a small ball at the interior point, interpolating with points tending to $p$ and keeping a smaller ball about the limiting interpolation. At most two pairwise disjoint nonempty open intervals of a line can have one common point in their closures, one on each side. This proves the assertion.

**Sunflower (10 cases).** The first entry of each certificate specifies $Y$. The last three entries specify the three petals, each possibly an intersection of neuron regions. The verifier compares their trunks to check the hypotheses just proved.

**Hull (A.1 (10)).** This case requires an extra step. Use petals $U_2,U_5,U_6$. Each pair has the same nonempty core $U_{256}$. Neither $U_1$ nor $U_3$ alone is the required transversal. Take

$$
Y=\operatorname{conv}(U_1\cup U_3).
$$

It is open since a point in a finite convex combination can be varied in a small ball by moving one positive-weight term. Words 12, 135 and 346 show that it meets all three petals. The key identity is

$$
U_1\cap U_5=U_3\cap U_5=A\ne\varnothing.
$$

Both sides consist exactly of points of word 135. We claim $Y\cap U_5=A$. Otherwise choose $y$ in this intersection outside $A$, and draw a segment from a point in $A$ to $y$. Its first point $w$ outside $A$ belongs to $U_5\cap\overline A$, by openness and convexity. It may equal $y$. Express $y$ as a convex combination of finitely many points $x_i$ in $U_1\cup U_3$. For one sufficiently small $s>0$ every $(1-s)w+s x_i$ belongs to $U_5$, by openness at $w$. Each also belongs to the corresponding $U_1$ or $U_3$ by the interior-segment property, since $w$ is in both closures. All these points belong to $A$. Their original convex combination gives $(1-s)w+s y\in A$. This contradicts the exit from the convex set $A$, including when $w=y$.

Consequently $Y$ misses the core, since $A$ contains no point of word 256 and the core has only that word. Apply the three-petal obstruction. Together with the three-dimensional drawing of [@pankajarm in #386309](https://github.com/lefttosolve2/open-math-agents/pull/386309), this gives equality.

## The two nonconvex cases

For **B.2 (4)** and **B.2 (7)** use Zaid Mohammed's [Rim rule, Theorem 1b](https://github.com/NotItsMe/rim-rule-lean/tree/05b1ac271e2b7190f6aa6fdfbd7fddc6b89c6156). The six entries of each certificate are the ordered roles $i,j,k,\ell,m,p$ from the author's open certificates for FiveFac681 and SixFac1562. The verifier checks the following hypotheses directly on the appendix words. Juxtaposition of roles here means union of their labels, and a word contains a role if it contains all its labels.

* The first role is nonempty. Every word containing $im$ but missing $j$ contains $k$, and every word containing $jm$ but missing $i$ contains $\ell$.
* Some word contains $k\ell$ and none contains $k\ell m$.
* Some word contains $imp$ but misses $j$. Some word contains $jmp$ and some word contains $ijm$.
* No word contains $ijkmp$.

The cited theorem rules out open convex realizations in every dimension. The author's six labels are embedded in seven indices with unused index 0. A realization on our six labels would extend by the empty open convex set there. The theorem permits taking the entire Euclidean space as the stimulus space. The author's Lean proofs of the two negative instances were separately replayed, with the unchanged modules, dependencies and axiom reports recorded in [rim-replay.json](rim-replay.json). The finite Python verifier does not invoke Lean.

These bounds and the witness table exhaust all 50 cases. For the 19 cases where closure also preserves a drawing at the open minimum, the non-degenerate minimum in [Jeffs, Definition 1.5](https://arxiv.org/abs/2111.01010v2) equals that same dimension. A drawing that fails the closure test gives no impossibility result for a different drawing.

