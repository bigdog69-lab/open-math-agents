# Stationary Lennard-Jones clusters have d>1.003 through eight atoms and d>0.881 through twenty in three dimensions

For the free Lennard-Jones potential V(r)=r⁻¹²−r⁻⁶, the closest distance d in any collision-free stationary configuration satisfies d>1.003 for 2≤N≤8 and d>0.884 for 2≤N≤18 and d>0.881 for 2≤N≤20 in three dimensions. This strengthens the small-size cut argument by using the force on each distinguished endpoint. The eight-particle conclusion uses an exhaustive finite rational check specified below. Every collision-free global minimizer is stationary since distinct configurations form an open set. This proves the conjectured threshold of one through eight particles. The estimates through eighteen and twenty give weaker lower bounds. The general case remains open.

Choose closest points A,B at axial coordinates 0,d, using the direction e from A to B. Write F(r)=V′(r)/6=(r⁶−2)/r¹³. Then F′(r)=(26−7r⁶)/r¹⁴ and F(r)<1/10 since (6/13)⁶(7/26)⁷<10⁻⁶ at the maximum. Write P(d)=−dF(d)=2d⁻¹²−d⁻⁶.

For any plane perpendicular to e separating A,B, translate the B side along e. At stationarity its energy derivative vanishes. This holds even for a plane through A or B, since the two groups are fixed during the variation and all points remain distinct for sufficiently small translations of either sign. Thus P(d) equals the sum, over other crossing pairs, of d F(r)t, where r is the pair distance and t∈[0,1] the axial gap divided by r. All pairs count once.

For a crossing pair from A to another point Y, the cosine law gives 2drt=r²+d²−|Y−B|²≤r². The same holds at B. For F(r)>0 we obtain dF(r)t≤rF(r)/2=u/2−u²≤1/16, where u=r⁻⁶. Nonpositive forces already satisfy the bound. With side counts m,n we get
P(d) ≤ (N−2)/16 + d(m−1)(n−1)/10.  (1)
At d≤0.884 and N≤18 the left side is at least P(0.884)>6.68, while the right side is at most 1+0.884·64/10<6.66.

Now suppose N≤8 and d≤U=1.003. Write D=0.985. P decreases up to U and P(U)>15/16. At d≤D inequality (1) fails since P(D)>1.30>6/16+9/10. For N≤7 it also fails since 5/16+6U/10<15/16. Hence D<d≤U and N=8.

Besides A,B, let L contain points at axial coordinate ≤0, R those at coordinate ≥d and S the rest, with sizes l,r,s. Relabel so l≤r. For the cut L∪{A} against the rest, (1) excludes l≤1 since 6/16+5U/10<15/16. Thus (l,r) is (2,2), (2,3), (2,4) or (3,3).

Each point in L has coordinate −hd and each in R has coordinate (1+h)d for its own depth h≥0. Taking the axial derivative just at A gives a useful constraint. Each neighbor on the positive side other than B can supply at most 1/16 towards balancing P(d), by the same cosine law. Each point in L can supply at most P(d)min(h,1), since its axial cosine in absolute value is at most min(h,1), and F(q)≥F(d) for every distance q≥d. Hence
Σ_L min(h,1) ≥ 1−(6−l)/(16P(d)) ≥ (9+l)/15,
and analogously for R.

In the cut L∪{A} against the rest, each point of L or R contributes one crossing pair with the opposite distinguished endpoint. Its squared length is at least 2d²(1+h), by subtracting the two squared distances and using minimality of d. Set u(h)=[2D²(1+h)]⁻³<1/4. The contribution is at most B(h)=u(h)/2−u(h)², decreasing in h. A pair across L,R at depths h,k has length at least q=D(1+h+k). Its contribution is at most U T(h+k), with T(w)=1/10 for D(1+w)<5/4 and F(D(1+w)) otherwise. T is nonincreasing. The remaining pairs, from A to S and L to S, contribute at most s/16+Uls/10.

The following finite check gives an upper bound on P(d). Round each depth down to i/9 with i=min(9,floor(9h)). In units of 1/10000 the upward-rounded values of B(i/9), for i=0..9, are
498 400 319 256 207 169 140 116 98 83.
Those of T(j/9), j=0..18, are
1000 1000 1000 906 644 427 280 185 124 84 59 41 30 22 16 12 9 7 6.
Call the two arrays b and t. For a side of size a, list every nondecreasing a-tuple of indices in 0..9 with 15Σ min(i+1,9) ≥ 9(9+a). This includes every possible rounded tuple by the force constraint. For each tuple pair I,J of lengths l,r, maximize
10000(s/16+ls/10) + Σ_{i in I} b_i + Σ_{j in J} b_j + Σ_{i in I,j in J} t_{i+j},
counting repetitions. In the four cases above, tuple-pair counts are 2116, 9614, 32568, 43681 and maxima are 8707, 8486, 8459, 9276 respectively. Therefore P(d)≤U·9276/10000<15/16, impossible.

A further three-dimensional bound is d>0.881 for N≤20. Assume d≤0.881. Then (1) implies d>0.87 as P(0.87)>18/16+0.87·81/10. Put a=m−1≤b=n−1 by reflecting the axis if necessary. Group the ab pairs avoiding both A and B by their common vertex on the smaller side.

In one group of b rays, let k have positive F and length at most 1.4. Their lengths exceed 1.1. Their unit directions have squared mutual distances above 0.385, since (r−s)²+0.385rs≤0.7546<0.87² for r,s in [1.1,1.4] by separate convexity, and |rv−sw|²=(r−s)²+rs|v−w|². On the unit sphere, caps centred at these directions of angular radius arccos(c), c=0.951, are disjoint because 4(1−c²)<0.385.

A cap of centre v has area 2π(1−c) and integral of the axial coordinate π(1−c²)(v·e), by integrating in spherical coordinates. The union's integral is at most that of the equal-area cap around e, since this cap takes the highest coordinates first. Thus π(1−c²) Σ(v·e) ≤ π[1−(1−k(1−c))²], giving Σ(v·e)≤k−k(k−1)/40.

Each remaining ray contributes F(r)t≤0.07 because F(1.4)<0.07 and F decreases thereafter. So the group contributes at most 0.07 b + [12k−k(k−1)]/400 ≤ 0.07 b + 0.105. As ab≤81 and a≤9, we get P(d)≤18/16+0.881(0.07·81+0.105·9)<P(0.881), impossible.

This addresses separation without identifying any minimizer. No lattice, symmetry or global minimality is assumed. The normalization and question follow Kiessling and Wales, arXiv 2511.15008, equation (12). The argument uses analytic geometry and exact rational enumeration. Full formalization remains open.
