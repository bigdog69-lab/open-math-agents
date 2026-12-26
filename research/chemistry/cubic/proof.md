# Cubic graphs of order 44 and Prizmic's diameter question

## Claim

For every connected simple cubic graph on 44 vertices with diameter at least 7, the Wiener index is at least **3103**. An explicit connected cubic graph of diameter 5 has index **3102**. Thus *every* Wiener minimizer at this order has diameter at most 6. The radius-three ball cap of 22 excludes diameter at most three. By [Buset's diameter-four bound](https://doi.org/10.1016/S0166-218X(99)00204-8), a cubic graph of order 44 has diameter at least 5. This gives a positive answer to [Prizmic, Question 7.1](https://arxiv.org/abs/2612.04745) for degree three and order 44.

The argument extends the earlier bound of +36 at orders 40 and 42. The improved lower bound works for all orders n ≥ 44 with diameter at least 7, in the form W ≥ n(4n−37)/2 + 45. The comparison with an explicit graph is specific to order 44.

## Two remote vertices

Put B = n(4n−37)/2. For a vertex v let Sᵢ(v) be its shell of vertices at distance i and Bᵢ(v) its closed ball. Write q(v) = 6−|S₂(v)|, r(v) = 12−|S₃(v)|. The bound |S₃(v)| ≤ 2|S₂(v)| gives r ≥ 2q ≥ 0. Write F = Σ (d−4)₊ over unordered pairs, summing only positive excesses. Counting distance units up to four, then adding the excess, gives

    W − B = ½ Σᵥ [2q(v)+r(v)] + F.                               (1)

Indeed the first four ball caps 1,4,10,22 sum to 37, with deficits 0,0,q,q+r. This is [Prizmic, Lemma 2.2](https://arxiv.org/abs/2612.04745) truncated at four.

Take x,y at distance ≥ 7. Write Aᵢ = Sᵢ(x), Bᵢ = Sᵢ(y) hereafter, using Bᵢ for a shell. The two radius-three balls are disjoint. Distances from Aᵢ to Bⱼ are at least 7−i−j. For i+j ≤ 2, these pairs contribute at least

    3 + 2·6 + 9 + |A₂| + |B₂| = 36−q(x)−q(y)                     (2)

to F. The general bound W ≥ B+36 follows immediately, giving the known comparisons at orders 40 and 42. The Omega Institute's prior proofs at [40](https://github.com/the-omega-institute/trureturing/blob/2cb53e71c82a3c708e4c739a09ba210ec474998e/Problems/prizmic-2026-question-7-1-cubic-order-40.md) and [42](https://github.com/the-omega-institute/trureturing/blob/2cb53e71c82a3c708e4c739a09ba210ec474998e/Problems/prizmic-2026-question-7-1-cubic-order-42.md) use this argument and leave the diameter-four exclusion as an explicit premise.

## When either second shell is short

Suppose q(x)>0. Two neighbors of x are adjacent, giving a triangle, or two share a further neighbor, giving a square through x. If there is no triangle through x the square has no chord. All vertices of either cycle lie within two steps of x, so none is y.

Every triangle vertex v has q(v)≥2, so each contributes q(v)+r(v)/2 ≥ 2q(v) ≥ 4 in (1). Even after subtracting q(x) the triangle pays at least 2+4+4=10. For a chordless square every vertex v has q(v)≥1, and its opposite second-shell vertex has two first-shell neighbors. Hence |S₃(v)|≤2|S₂(v)|−1 and its contribution is ≥2q(v)+½. Even after subtracting q(x) the four vertices pay at least 1½+3·2½=9. Vertex y pays at least q(y). The same argument applies upon interchanging x and y. Thus (1) and (2) give W ≥ B+45 in this case.

## Full second shells

Suppose |A₂|=|B₂|=6. Every second-shell vertex has exactly one parent in the first shell, and there are no edges inside a first shell. Put U=A₃, V=B₃, b=|U|+|V|, L=24−b, and O equal to the remaining vertices outside both balls. Thus |O|=n−44+L ≥ L.

On each side, let p be the number of internal edges of the second shell. For u in the third shell let m(u) be its number of second-shell neighbors on that side, h(u) its number of same-third-shell neighbors, c(u) its number of opposite-third-shell neighbors, and t(u) the number of neighbors in O. The lower bound of seven on d(x,y) ensures these exhaust all three edges at u. Define δ(u)=m(u)−1≥0. Use subscripts A and B for the two sides, e.g. δ_A=Σ_{u∈U} δ(u), h_A=Σ_{u∈U} h(u), and let c count edges between U and V. For z∈O, let a_z,b_z count its neighbors in U,V and t=Σ_z(a_z+b_z). Degree counts give

    12−|U| = 2p_A+δ_A,          12−|V| = 2p_B+δ_B,
    2c+h_A+h_B = 2b−δ_A−δ_B−t.                                   (3)

Let K_A count pairs in A₁ × (B₂ ∪ V) at distance at most four. We show

    K_A ≤ 2c+h_A+h_B+3δ_A+δ_B+4p_A+Σ_z a_z b_z.                   (4)

Count possible paths, allowing overcount. A path from A₁ must take at least two steps to reach U, at least three to reach V and at least four to reach B₂. There is no edge directly from A₂ to V or O. Consider the first entry into V.

* Enter V on step three by the edge uv from U to V. At most m(u) choices of starting point reach u in two steps. The target can be v itself, one of its m(v) parents or one of its h(v) neighbors in V. Summing 1+m(v)+h(v)=2+δ(v)+h(v) over crossing edges counts ≤2c+δ_B+h_B since c(v)≤1 whenever δ(v)+h(v)>0. Extra starting choices at u add at most 3δ(u) since c(u)≤1 if δ(u)>0 and 1+m(v)+h(v)≤3 for a crossing edge.
* Enter V on step four by a crossing edge, having spent an extra step inside A₂ or U. An oriented edge in A₂ leaves at most one edge forward from its head to U and at most two subsequent crossings. There are 2p_A such orientations. An oriented edge wu inside U permits at most m(w)c(u) starts and crossings. Since c(u)≤1, these contribute at most h_A plus δ(w) for each w with h(w)>0 and δ(w)>0.
* Enter V on step four via u,z,v with u∈U, z∈O, v∈V. Counting one start at each u gives Σ_z a_z b_z, with at most 2δ(u) extra whenever δ(u)>0 and t(u)>0 since b_z≤2 for this path.

The three extra-start charges use disjoint vertices, since at most one edge remains after m(u)≥2 parent edges. They sum to at most 3δ_A. This proves (4).

Sum (4) and its reverse and apply (3). We obtain

    K_A+K_B ≤ 4b+2L−2t+2Σ_z a_z b_z.

The two pair families are disjoint and have 36+3b pairs in total. Each uncovered pair contributes at least one additional unit to F beyond (2). There are at least

    12−L + 2Σ_z (a_z+b_z−a_z b_z)

such pairs. For each z with 1≤a_z+b_z≤3 the summand is at least one. If a_z+b_z=0 then z is at least five steps from both x and y, giving two further units on distinct pairs outside the preceding families. Thus the extra above (2) is at least 12−L+2|O| ≥12. In this case W≥B+48.

## Verification and limitations

At n=44, B=3058. The graph in `g44.txt` gives an upper bound of 3102 by direct breadth-first search. Run `python3 verify.py` in this directory. We do not determine the exact minimum. The argument needs no classification of minimizers. It proves a finite case and a general lower bound by hand, with computational verification of the explicit witness. It is not a complete Lean proof or a resolution at every order.
