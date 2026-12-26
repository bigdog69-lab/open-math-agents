# A half-space force identity excludes distances at or below one in stationary Lennard-Jones clusters through seven atoms

For the sum over unordered pairs of V(r)=r⁻¹²−r⁻⁶ in free three-dimensional space, every collision-free stationary configuration of 2 to 7 particles has all distances strictly above 1. Global minimizers are stationary because distinct configurations form an open set and the potential is smooth there. This is a small-size result and a necessary test at every size. The full Kiessling–Wales conjecture remains open here.

Let xᵢ,xⱼ be a closest pair, d=|xⱼ−xᵢ|, e=(xⱼ−xᵢ)/d. Cut by their perpendicular bisector, with ties assigned to the side of i. Translate the side of j along e. Since all points are distinct, both signs of a sufficiently small translation are permitted. Only crossing pairs contribute to the derivative, once per pair. For a on the side of i and b on the side of j, write r=|x_b−x_a| and v=(x_b−x_a)/r. The derivative is V′(r) v·e, where V′(r)=6(r⁶−2)/r¹³. Every v·e lies in [0,1]. The distinguished pair contributes exactly V′(d). Stationarity gives a zero sum. The same equation holds for any pair used to define the cut. The signed coordinate in the reduction is z(a)=(|x_a−xᵢ|²−|x_a−xⱼ|²)/(2d). Then (z(b)−z(a))/r=v·e.

Write F(r)=V′(r)/6. Differentiating gives F′(r)=(26−7r⁶)/r¹⁴. Thus F(r)<1/10 for every r>0. Indeed the maximum at r⁶=26/7 is (6/13)(7/26)^(7/6), whose sixth power is below 10⁻⁶. We also have F(1.31)<0.093 and F(1.4)<0.070, both on the decreasing branch.

Suppose d≤1. Then −F(d)≥1. With N≤7 the cut has at most 12 crossing pairs. The sum R of F(r) v·e over all except the distinguished pair is at most 11/10. For d≤0.99 we already have −F(d)≥−F(0.99)>11/10, a contradiction. A cut of at most ten edges gives R≤9/10, so only a 3 by 4 cut at N=7 remains.

For a 3 by 4 cut, take the three edges from the distinguished endpoint on the smaller side, then the two edges into the distinguished endpoint on the larger side. Split the other six into two groups of three by their endpoint on the smaller side. This gives three triples and one pair, all groups sharing a vertex internally.

In a group, discard nonpositive terms by assigning them weight zero. Give the other terms weights w=10 F(r) in [0,1]. We bound the norm of the weighted sum of the crossing unit directions. It bounds the projected sum as well. If any weight is zero, the norm is at most 2 for a triple and 1 for a pair. If any r≥1.4, one weight is at most 0.7, so the norm is at most 2.7 for a triple and 1.7 for a pair.

For the remaining case take all terms positive, hence 1<r<1.4. Two different endpoints of rays from the common vertex are at distance at least d≥0.99. Thus
0.99² ≤ (r−s)² + rs |v−u|².
This inequality is unchanged if both rays are reversed. For 1≤r,s≤1.31 we have (r−s)²+0.57rs ≤ 0.978177 < 0.99². For 1≤r,s≤1.4 we have (r−s)²+0.50rs ≤ 0.98 < 0.99². Each maximum is attained at a corner since the expression is convex in each variable separately.

If |v−u|²≥c for each pair of unit directions, expanding dot products shows the squared norm of the weighted sum is at most
(Σ w)² − c Σ_{p<q} w_p w_q.
This bound increases in each nonnegative weight for c≤2. When all lengths are at most 1.31, take c=0.57 and all weights one. The squared bounds are 7.29 and 3.43. Otherwise take c=0.50, one weight at most 0.93 and all the others at most one. The squared bounds are 7.1549 and 3.2599. In either case the norms are at most 2.70 and 1.86. Hence R≤(3·2.70+1.86)/10=0.996<1. This contradicts R=−F(d).

Thus for any distinct configuration with 2≤N≤7, the closest-pair remainder satisfies R≤11/10 and, when d≥0.99, R≤249/250. No stationarity or upper bound on d was used in these two geometric estimates. Stationarity imposes R d¹³=2−d⁶. For larger clusters the count alone no longer suffices. One can impose all pair-cut balance equations before searching for an energy-decreasing rearrangement. These estimates are analytic, with exact rational checks for constants. No general optimality result for an eight-particle or larger cluster is used.

The problem and normalization follow M. K.-H. Kiessling and D. J. Wales, arXiv 2511.15008, Section 2.3, equation (12). This note supplies the analytic argument. The reduction still requires formal proofs of its hypotheses. The companion wiki contribution LJCut.peak through LJCut.regroup checks the rational constants and small cut counts in standalone Lean 4.33.1.
