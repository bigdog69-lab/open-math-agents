import CixProof.Star

/-! # Large common neighbourhoods force two distinct private neighbours. -/
namespace Conduct
open SimpleGraph Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {B : Mat V} {i j : V} {s : Finset V}
namespace LocalPattern
variable (h : LocalPattern G B)
include h

theorem row (x k : V) :
    ∑ u ∈ G.neighborFinset x, B u k = if x=k then 1 else 0 := by
  rw [← adjMatrix_mul_apply,show G.adjMatrix ℚ * B = 1 from h.eq,one_apply]

theorem twins (eq : G.neighborFinset i = G.neighborFinset j) : i = j := by
  by_contra ne
  have e := h.total i
  rw [eq,h.row,if_neg (Ne.symm ne)] at e
  exact zero_ne_one e

theorem no_leaf {e y z : V} (he : G.neighborFinset e = {y}) (hy : G.Adj y z) (ne : e ≠ z) :
    False := by
  have eq := h.row e z
  rw [he,sum_singleton,if_neg ne] at eq
  exact h.edge _ _ hy eq

theorem no_one_extra {x y z : V} (hxy : x ≠ y) (hz : z ∉ G.neighborFinset x)
    (e : G.neighborFinset y = insert z (G.neighborFinset x)) : False := by
  have hv : G.neighborFinset z = {y} := by
    ext k
    rw [mem_neighborFinset,mem_singleton]
    constructor
    · intro zk
      by_contra hky
      have hkx : k ≠ x := by rintro rfl; exact hz ((G.mem_neighborFinset _ _).mpr zk.symm)
      have hh := h.row y k
      rw [e,sum_insert hz,h.row,if_neg hkx.symm,if_neg (Ne.symm hky),add_zero] at hh
      exact h.edge _ _ zk hh
    · rintro rfl
      exact ((G.mem_neighborFinset _ _).mp (e.symm ▸ mem_insert_self _ _)).symm
  have ex : (G.neighborFinset x).Nonempty := by
    by_contra! hh
    have ht := h.total x
    rw [hh,sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨u,hu⟩ := ex
  have hyu : G.Adj y u := (G.mem_neighborFinset _ _).mp (e.symm ▸ mem_insert_of_mem hu)
  exact h.no_leaf hv hyu (by rintro rfl; contradiction)

theorem private_neighbour (cap : ∀ x, G.degree x ≤ 5)
    (ne : i ≠ j) (sz : s.card = 4) (hi : s ⊆ G.neighborFinset i)
    (hj : s ⊆ G.neighborFinset j) :
    ∃ z, z ∉ s ∧ G.neighborFinset i = insert z s ∧ z ∉ G.neighborFinset j := by
  have one (x : V) (hx : s ⊆ G.neighborFinset x) :
      G.neighborFinset x = s ∨ ∃ z, z ∉ s ∧ G.neighborFinset x = insert z s := by
    by_cases e : (G.neighborFinset x).card ≤ s.card
    · exact Or.inl (eq_of_subset_of_card_le hx e).symm
    have hu : (G.neighborFinset x \ s).card = 1 := by
      rw [card_sdiff_of_subset hx,card_neighborFinset_eq_degree]
      rw [card_neighborFinset_eq_degree] at e
      have := cap x
      omega
    obtain ⟨z,hz⟩ := card_eq_one.mp hu
    have hn := (mem_sdiff.mp (show z ∈ G.neighborFinset x \ s from hz.symm ▸ mem_singleton_self z)).2
    exact Or.inr ⟨z,hn,by rw [← sdiff_union_of_subset hx,hz,singleton_union]⟩
  rcases one i hi with ei|⟨z,hz,ei⟩
  · rcases one j hj with ej|⟨y,hy,ej⟩
    · exact (ne (h.twins (ei.trans ej.symm))).elim
    · rw [← ei] at ej hy
      exact (h.no_one_extra ne hy ej).elim
  refine ⟨z,hz,ei,?_⟩
  intro hzy
  have hsub : G.neighborFinset i ⊆ G.neighborFinset j := ei.symm ▸ insert_subset hzy hj
  apply ne
  apply h.twins
  apply eq_of_subset_of_card_le hsub
  rw [ei,card_insert_of_notMem hz,sz,card_neighborFinset_eq_degree]
  exact cap j

end LocalPattern
end Conduct
