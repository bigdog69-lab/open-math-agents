import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1
-- Credit: @bigdog69-lab

/- A stronger reduction for deficit two, after R1 through order 45.

The comparison threshold now depends on the two possible degree
profiles. With a single vertex o of degree two, an additional term
n−45 pays for pairs beyond the three radius-three balls at o and its
neighbours. The key is to compare accessible neighbours across a
distance-three pair, charging collisions to repeated visits in a ball.
With two adjacent degree-three vertices, count at the four stems too,
treating a triangle separately.

The comparison graphs of Wangchaohong Ke (Zenodo 10.5281/zenodo.25626203)
at 46, 47, 49 have Wiener indices 2672, 2805, 3078. At order 46 both
profiles are excluded. At 47 and 49 this rules out the lone degree-two
profile. The two residual cases allow comparison with the actual index
of the input graph. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open Classical

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ i, (4 - G.degree i)) = 2 →
    ((∃ u : Fin n, G.degree u = 2 ∧ ∀ w, w ≠ u → G.degree w = 4) ∧
      (if n ≤ 17 then n*(n-3) + 1 + (2*n-24) else
      n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45)) ≤ wiener G) ∨
    ((∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      ∀ w, w ≠ u → w ≠ v → G.degree w = 4) ∧
      (if n ≤ 17 then n*(n-3) + 1 + (2*n-24) else
      n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48)) ≤ wiener G)

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 49 → n ≠ 48 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H <
      (if n ≤ 17 then n*(n-3) + 1 + (2*n-24)
       else if n ≤ 46 then
         min (n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45))
           (n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48))
       else n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45))

def H3 : Prop := ∀ n : ℕ, (n = 48 ∨ 50 ≤ n) →
    ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u : Fin n, G.degree u = 2 ∧ ∀ w, w ≠ u → G.degree w = 4) →
    n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

def H4 : Prop := ∀ n : ℕ, 47 ≤ n →
    ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      ∀ w, w ≠ u → w ≠ v → G.degree w = 4) →
    n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → H3 → H4 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1.H1 := by
  intro lower finite single pair n hn G hc clique deficit
  rcases lower n hn G hc clique deficit with ⟨degree,hg⟩|⟨degree,hg⟩
  · by_cases hr : n = 48 ∨ 50 ≤ n
    · rw [if_neg (by omega : ¬ n ≤ 17)] at hg
      exact single n hr G hc degree hg
    obtain ⟨H,ch,hw⟩ := finite n hn (by omega) (by omega)
    exact ⟨H,ch,hw.trans_le (by split_ifs at hg ⊢ <;> omega)⟩
  · by_cases hr : 47 ≤ n
    · rw [if_neg (by omega : ¬ n ≤ 17)] at hg
      exact pair n hr G hc degree hg
    obtain ⟨H,ch,hw⟩ := finite n hn (by omega) (by omega)
    exact ⟨H,ch,hw.trans_le (by split_ifs at hg ⊢ <;> omega)⟩

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2
