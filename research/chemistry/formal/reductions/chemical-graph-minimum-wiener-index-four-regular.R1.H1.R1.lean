import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1

-- Reduction chemical-graph-minimum-wiener-index-four-regular.R1.H1.R1 of step chemical-graph-minimum-wiener-index-four-regular.R1.H1
-- Credit: @bigdog69-lab

/- Parent reduction by @mrjohnson27. The three subgoals separate a lower
bound, finite comparisons and the remaining orders. This file proves
the implication only. The counts below motivate the split.
Related prior work by Wangchaohong Ke, DOI 10.5281/zenodo.25622437.

A degree deficit of two gives either a degree-two vertex and a neighbor
or two adjacent degree-three vertices. In each case their degree sum is
at most six. The two radius-three balls have total size at most 72.
Indeed a ball centered at x has size at most 1 + 13d(x) minus four
times the sum of deficits of its neighbors. Thus there are at least
2n−72 unordered pairs at distance at least four. Counting pairs at
distance at least three by the radius-two balls then gives
W ≥ n(3n−23)/2 + 2n−65 in the large range, hence W ≥ 2545 at n = 45.

For the comparison at n = 45 take all images of these undirected edges
under the permutation cycling each block of three in 0..44 in increasing order.
(0,17) (0,27) (0,31) (0,43) (3,9) (3,14) (3,19) (3,28) (6,23) (6,32)
(6,35) (6,43) (9,23) (9,36) (9,42) (12,22) (12,36) (12,40) (15,26)
(15,37) (15,39) (18,25) (18,31) (18,33) (21,34) (24,28) (24,41)
(27,30) (33,40) (36,44)
The counts at distances 1 through 4 are 90, 270, 606, 24. Hence W = 2544.
Ke already covers 43–46. Here 45 is the cutoff for this uniform comparison.
For n ≥ 55 the bound 2n²−38n for all chemical graphs precludes beating
this particular threshold. H3 compares with the actual candidate instead. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ v, (4 - G.degree v)) = 2 →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else (n * (3*n - 23) / 2) + (2*n - 65)) ≤ wiener G

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 45 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else (n * (3*n - 23) / 2) + (2*n - 65))

def H3 : Prop := ∀ n : ℕ, 45 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ v, (4 - G.degree v)) = 2 →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else (n * (3*n - 23) / 2) + (2*n - 65)) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → H3 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1.H1 := by
  intro lo finiteCase largeCase n hn G hc clique deficit
  have bound := lo n hn G hc clique deficit
  rcases le_or_gt n 45 with small | large
  · obtain ⟨H, hH, hW⟩ := finiteCase n hn small
    exact ⟨H, hH, lt_of_lt_of_le hW bound⟩
  · exact largeCase n large G hc clique deficit bound

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1
