# Force-weighted cap extension to 21 particles

This is a further analytic argument with exact rational checks. It extends the spherical cap estimate in Eight.md from N ≤ 20 to N ≤ 21, retaining the lower bound d > 0.881 for the closest pair in any collision-free stationary configuration in three dimensions. The finite tables below are checked by WeightedCaps.py. WeightedCaps.lean verifies the numerical bounds in Lean. The geometric argument remains analytic.

Use the notation of Eight.md. Suppose N ≤ 21 and d ≤ U = 0.881. For the perpendicular bisector cut, let a = m−1 and b = n−1, reflecting the axis if necessary to make a ≤ b. Then a ≤ 9 and ab ≤ 90. Equation (1) gives d > D = 0.865, since P(D) > 19/16 + 9D and P decreases on (0,U].

Group the ab crossing pairs incident to neither distinguished endpoint by their common vertex on the smaller side. Within any group use ray directions v pointing to the larger side. The dot product t = v·e lies in [0,1]. It suffices to bound the sum of F(r)t over these b rays. Set K = 1.14. Call a ray active when F(r) > 0 and r ≤ 1.55, so 1.12 < r ≤ 1.55. Around each active ray v draw a spherical cap of angular radius α defined by sin²α = K F(r) and 0 < α < π/4. This is well defined by the bound F(r) < 0.1. These caps assign more area to rays with stronger attractive force.

The needed angular inequality is
    (r−s)² + 2Krs (F(r)+F(s)) < D²
for 1.12 ≤ r,s ≤ 1.55 with positive F. Check it by splitting this interval into 43 intervals [i/100,(i+1)/100] for i = 112,...,154. For a box [A,B] × [C,E], bound the first term by max((A−E)²,(B−C)²), replace rs by BE and bound each occurrence of F separately. On an interval [A,B] use F(B) if B⁶ ≤ 26/7, F(A) if A⁶ ≥ 26/7 and 0.1 otherwise. The largest of the 1849 rational upper bounds occurs in box (128,128) and equals
    67798654094722157510183 / 92233720368547758080000 < 0.736 < D².

For any two distinct active rays v,w the separation of their endpoints yields
    (r−s)² + rs |v−w|² > D².
Combining gives |v−w|² > 2(sin²α + sin²β) ≥ 4 sin²((α+β)/2), by convexity of sin² on [0,π/4]. Their angular separation therefore exceeds α+β, making the caps disjoint.

If k rays are active, let A be their total cap area divided by 2π. Since 1−K/10 > 0.941², each cap has normalized area 1−cos α < 0.059. Hence A ≤ 0.059k. Integrating the axial coordinate on the disjoint caps gives πK times the sum of F(r)t over the active rays. Among sets of area 2πA on the unit sphere the axial coordinate integrates highest on the cap around e, whose integral is π(2A−A²). Thus
    K Σ_active F(r)t ≤ 2A−A² ≤ 0.59² + 0.82 A ≤ 0.59² + 0.82·0.059 k.
The second inequality is (A−0.59)² ≥ 0. Inactive rays have F(r)t ≤ 0.04, since F decreases beyond 1.55 and F(1.55) < 0.04. As 0.04K < 0.82·0.059, their addition preserves this bound with b replacing k.

The N−2 pairs incident to exactly one distinguished endpoint each contribute at most 1/16 to P(d). Summing the bound over the a groups gives
    P(d) ≤ 19/16 + U(9·0.59² + 90·0.82·0.059)/K
         < 6.974 < P(U).
This contradicts d ≤ U.
