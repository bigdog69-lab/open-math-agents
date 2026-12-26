# Nine-particle separation by translating a group that skips a prefix

**Claim.** For the free Lennard-Jones potential V(r)=r⁻¹²−r⁻⁶, every collision-free stationary configuration with 2 ≤ N ≤ 9 in Euclidean space has closest distance d > 1.001. This includes global minimizers because distinctness is open. The argument works in any positive dimension. The unrestricted problem in three dimensions remains open.

## Axial balance

Take closest points A,B with coordinates 0,d along the unit vector e from A to B. Write

    F(q) = V′(q)/6 = (q⁶−2)/q¹³,     P(d) = −d F(d) = 2d⁻¹²−d⁻⁶.

Fix any partition with A left and B right. Translate the right group by t d e. The energy derivative vanishes at zero. Internal distances stay fixed. Removing the A,B term gives

    P(d) = Σ d F(q) τ,

where the sum runs once over every other crossing pair at distance q, and τ is its signed right-minus-left axial gap divided by q. This permits partitions where a crossing has negative axial gap.

F′(q)=(26−7q⁶)/q¹⁴, so F(q)<1/10 by (6/13)⁶(7/26)⁷<10⁻⁶ at the maximum. Also, F(q)>0 implies q>10/9, so F(q)/q<9/100. For τ≥0 each summand is at most d/10. A crossing incident to A or B with τ≥0 contributes at most 1/16. Indeed, the cosine law and minimality of d give 2dqτ≤q², so when F(q)>0 its contribution is at most qF(q)/2=u/2−u²≤1/16, u=q⁻⁶.

First cut at the midpoint. There are at most seven incident pairs besides A,B and at most 12 others by balancing two groups of total size at most seven. Thus P(d)≤7/16+12d/10. This fails at d≤0.97 since P decreases up to 1.001 and P(0.97)>7/16+12·0.97/10.

## Cuts that skip shallow points

Suppose d≤1.001. Work on [D,U]=[0.97,0.99] or [0.99,1.001]. Divide the other points into L at coordinate −hd with h≥0, R at (1+k)d with k≥0, and S strictly between A and B. Sort depths on each side in increasing order, allowing ties. Reflect so the sizes satisfy l≤r. Use s=7−l−r as an upper bound for the number of points in S.

For each j from 0 to l, put A and the last l−j points of L on the left. All other points are on the right. Call the first j points shallow, the others in L deep. Also take every reflected cut interchanging L and R. The following list bounds all contributions besides A,B.

* A to a shallow point at depth h is the only possible backward type. It contributes at most P(d) min(h,1), since |τ|≤min(h,1) and F(q)≥F(d) for q≥d. Here F(d)<0 and F increases up to its positive maximum, then decreases to zero.
* A to S costs at most s/16 in total. Each deep point to S costs at most sU/10 in total.
* A to a point of R at depth k costs at most B(k) with B(z)=u(z)/2−u(z)² and u(z)=[2D²(1+z)]⁻³. Its squared distance from A exceeds its squared distance from B by d²(1+2k), hence is at least 2d²(1+k). Use the incident estimate and u(z)<1/4. B is decreasing. Each deep point at depth h to B similarly costs at most B(h).
* A deep point to R costs at most T(h+k), where T(z)=U/10 for D(1+z)<5/4 and T(z)=U F(D(1+z)) otherwise. The axial gap is at least D(1+h+k). The function T is nonincreasing since (5/4)⁶>26/7.
* Deep to shallow on the same side, at depths h≥h′, costs at most min(U/10, 0.09 U²(h−h′)) by the bound on F(q)/q.

## Exact finite certificate

Bin a depth h by i=min(31, floor(32h)). The last bin is unbounded. For a box of possible bins with inclusive endpoints lo,hi for each point, evaluate B and T using lower depths lo/32. Use (hi+1)/32 as an upper bound on min(h,1). For the same-side deep to shallow bound use U/10 if the deep hi is 31. Otherwise use 0.09 U²(hi_deep+1−lo_shallow)/32, which is at most U/10 here.

Round P(U) down and all upper costs up in units of 1/10000. A cut excludes the entire box when

    (32 − Σ_shallow (hi+1)) floor(10000 P(U))
       > 32 Σ_other ceil(10000 upper_cost),

where the right sum omits the shallow-to-A terms and the A,B pair. This test can succeed only with a positive coefficient of P, making the use of P(U) valid.

Start with all bins from 0 to 31 for each of the 20 choices 0≤l≤r, l+r≤7 in each interval. Test both directions. On failure, bisect a widest range at its integer midpoint. For the lower child, restrict all earlier bins on the same side to have at most that midpoint as well. For the upper child, restrict all later bins to have at least the midpoint plus one. Sortedness guarantees coverage. All 1,535 terminal boxes are excluded, across 3,030 nodes. This contradicts stationarity.

## Reproduction and scope

* Nine.lean uses Lean 4.33.1 with Std. It checks the rational bounds and proves every sorted pair of bin profiles belongs to an excluded box. The translation identity and the geometric estimates above are analytic arguments.
* CheckNine.py reproduces the subdivision and counts using exact fractions and integer arithmetic.
* ExhaustiveNine.cpp independently builds the tables with GMP rationals and tests the 682,989,385 sorted profile pairs in each interval directly, without pruning. It checks the count against products of binomial coefficients.

Run lean Nine.lean, python3 CheckNine.py, and c++ -O3 -std=c++17 ExhaustiveNine.cpp -lgmpxx -lgmp -o check9 followed by ./check9.

The distance question and normalization are from Kiessling and Wales, arXiv 2511.15008, equation (12). This extends the eight-particle argument recorded in Left to Solve insight d94d11946bfb9d4b9cab.
