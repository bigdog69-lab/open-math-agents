import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1

-- Reduction chemical-graph-minimum-wiener-index-four-regular.R1.H2.R1 of step chemical-graph-minimum-wiener-index-four-regular.R1.H2
-- Credit: @bigdog69-lab

/- Parent reduction by @mrjohnson27. The three subgoals separate a lower
bound, finite comparisons and the remaining orders. This file proves
the implication only. The counts below motivate the split.
Related prior work by Wangchaohong Ke, DOI 10.5281/zenodo.25622437.

For degree deficit four write S for the deficient clique, M for S and
its neighbors, and F4 for the number of unordered pairs at distance at
least four. Counting paths of length at most two gives
W ≥ n(3n−23)/2 + 12 + F4. For x in M every deficit lies within distance
two. Subtract missing branches in the next layer to get
|B3(x)| ≤ 49 − 12δ(x) − 3∑_{y adjacent to x} δ(y), where δ(v) = 4 − d(v).
Pairs counted from M cannot be charged twice since M has diameter at most
three. Thus F4 ≥ |M|(n−49) + 48 + 3∑_{y in S} d(y)δ(y). At least two
vertices contribute at least three each. If |M| = 3 their contribution
totals at least eight since their degrees are at most two. This yields
F4 ≥ 4n−130 for 49 ≤ n ≤ 55, hence W ≥ 3548 at n = 52.

For the comparison at n = 52 take all images of these undirected edges
under the permutation cycling each block of six in 0..47 in increasing
order and interchanging 48 with 49 and 50 with 51.
(0,9) (0,29) (0,33) (0,48) (6,17) (6,44) (6,50) (12,21) (12,40)
(12,44) (18,21) (18,28) (18,43) (24,25) (30,33) (30,37) (30,38)
(36,44) (48,50)
The counts at distances 1 through 4 are 104, 312, 821, 89. Hence W = 3547.
For n ≥ 57 the bound 2n²−38n for all chemical graphs precludes beating
this particular threshold. H3 compares with the actual candidate instead. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ v, (4 - G.degree v)) = 4 →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69)) ≤ wiener G

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 52 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69))

def H3 : Prop := ∀ n : ℕ, 52 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ v, (4 - G.degree v)) = 4 →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69)) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → H3 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1.H2 := by
  intro lo finiteCase largeCase n hn G hc clique deficit
  have bound := lo n hn G hc clique deficit
  rcases le_or_gt n 52 with small | large
  · obtain ⟨H, hH, hW⟩ := finiteCase n hn small
    exact ⟨H, hH, lt_of_lt_of_le hW bound⟩
  · exact largeCase n large G hc clique deficit bound

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1
