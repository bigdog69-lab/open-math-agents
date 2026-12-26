# Ten-particle separation using the variance of crossing distances

**Claim.** For V(r)=r⁻¹²−r⁻⁶, every collision-free stationary configuration of 2 to 10 free particles in Euclidean space has closest distance d>1.001. This includes global minimizers. The all-size problem remains open.

Use the notation and the cuts of [the nine-particle argument](Nine.md), Left to Solve insight b86c97d5d06e0cc53859. Take closest endpoints A,B at axial coordinates 0,d. Write F(q)=(q⁶−2)/q¹³ and P(d)=−d F(d). For any partition separating A and B, stationarity gives P(d)=Σ d F(q) τ over the other crossing pairs, using the signed direction cosine τ from the A side to the B side. For the midpoint cut, at most eight pairs are incident to A or B and at most 16 others cross. Thus P(d)≤8/16+16d/10, which fails for d≤0.95.

Assume d≤1.001 and take consecutive endpoints D,U from 0.95, 0.97, 0.99, 1.001 with D≤d≤U. Measure axial coordinates in units d. Let the other points beyond the endpoints, including ties, be L at −h and R at 1+k, h,k≥0, sorted by depth on each side. Reflect so l=|L|≤r=|R|. Let S be the remaining points, with |S|≤s=8−l−r. For each j=0,...,l put A and the deep suffix of L on the left, leaving the first j shallow points on the right with B,R,S. Also take every reflected cut.

The nine-particle bounds still apply. Backward A-to-shallow pairs contribute at most P(d) min(h,1) each. A-to-R and deep-to-B cost at most B(z)=u/2−u² at exterior depth z, u=[2D²(1+z)]⁻³. Each forward pair costs at most U/10 and at most G times its normalized axial gap, G=0.081 U². Indeed F(q)/q peaks at q⁶=7/2 and (3/2)³/(7/2)⁷<0.081³. Use these two bounds for deep-to-shallow pairs.

## Interior points

Put X=Σ_{Y in S} coordinate(Y)/s, zero if s=0. The reflected quantity Y satisfies X+Y≤1. The A-to-S total is at most s min(1/16,G X). Each deep point at depth h contributes at most s min(U/10,G(h+X)) towards S. These follow by summing the constant and linear bounds separately.

A second bound per deep point is U√(0.01s+0.008s(s−1)). Drop nonpositive terms. Take the vector sum of the remaining unit rays times F(q) and bound its projection by its norm. Squared norms are at most 0.01 and distinct inner products at most 0.008. Indeed a ray beyond 1.45 has F<0.08. Otherwise both lengths a,b lie in [1.1,1.45]. An inner product of unit directions above 0.8 gives squared separation below (a−b)²+0.4ab<0.95², by checking the four corners using separate convexity. Use the minimum of the two bounds for the total over deep points, after summing each over that suffix.

## Exterior points

Take one deep point and any subset of R. Write qᵢ for the crossing distances and gᵢ for lower bounds on their positive axial gaps. Suppose the gᵢ occupy an interval of length at most Dσ with σ<1. Set Eᵢ=qᵢ²−gᵢ² and Δ=D²(1−σ²)/2. For every nonempty subfamily of m rays,

    Σ Eᵢ ≥ (m−1) Δ.

Indeed Σ qᵢ² is m times squared length of the mean vector plus 1/m times the sum of squared pair distances. The mean projects at least to the mean of the gᵢ. Apply the same identity to the gᵢ, whose pair differences are at most Dσ. This argument uses only the spread of the lower bounds, even for unbounded depth intervals.

Let H(y)=U/10 for y<25/16 and U F(√y) otherwise. It is nonincreasing. Charge aᵢ=H(gᵢ²) initially and let bᵢ=H(gᵢ²+Δ/2). At most one Eᵢ can fall below Δ/2, by the two-ray case. Thus a valid total is

    Σ bᵢ + maxᵢ(aᵢ−bᵢ).

If all gᵢ≥1.36 use bᵢ=H(gᵢ²+Δ) instead. The same total works. Here H is convex since the second derivative has sign 63y³−390. Interpolate along the chord from gᵢ² to gᵢ²+Δ and use monotonicity beyond. The excess over bᵢ is at most (aᵢ−bᵢ) max(0,1−Eᵢ/Δ). These weights sum to at most one by applying the variance inequality just to the indices with Eᵢ<Δ. Both arguments permit upward rounding of the two endpoint charges by the same ceiling operation.

## Finite check

Use 128 bins per depth, i=min(127,floor(128h)). Start with the 25 choices l≤r, l+r≤8. Use sorted boxes and the same subdivisions as in Nine.md. Lower depths give B and gᵢ=D(1+h+kᵢ). Use upper depths for backward or increasing terms, capping min(h,1) at one and using U/10 for a deep point with unbounded depth in a linear estimate.

In each exterior row try every contiguous block of size at least two. Use the smallest σ in {1/8,1/4,1/2,3/4} covering its lower depth spread, if any. Apply the convex estimate when available. Take just the largest saving from one block per row.

Round P(U) down and B, H, G, U/10 and the square-root group bound up in millionths. For each direction find the least k in 0,...,128 for which using k/128 as the upper bound on X permits every cut. A cut requires P(U)(1−Σ_shallow min(h,1)) at most the sum of all other upper charges. Ignore a nonpositive coefficient. Exclude if either direction fails even at k=128, or if the two least indices sum above 129, since ceil(128X)+ceil(128Y)≤129.

Every box is excluded. The three intervals require respectively 553, 12,443 and 62,877 nodes using first-widest bisection. This contradicts stationarity.
