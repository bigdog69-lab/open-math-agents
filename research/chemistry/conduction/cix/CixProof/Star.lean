import CixProof.Invertible

/-! # The neighbourhood equations at a putative boundary -/
namespace Conduct
open Matrix SimpleGraph Polynomial Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {B : Mat V} {i j : V}
namespace LocalPattern
variable (h : LocalPattern G B)
include h

theorem total (i : V) : ∑ x ∈ G.neighborFinset i, B x i = 1 := by
  rw [← adjMatrix_mul_apply,show G.adjMatrix ℚ * B = 1 from h.eq,one_apply_eq]

theorem balance (e : G.Adj i j) :
    B i i + ∑ x ∈ G.neighborFinset i, (if G.Adj j x then B x i else 0) = 0 := by
  have hh : ∑ x ∈ G.neighborFinset j, ((if x=i then B i i else 0) +
      (if G.Adj i x then B x i else 0)) = ∑ x ∈ G.neighborFinset j, B x i := by
    apply sum_congr rfl
    intro x hx
    by_cases hxi : x = i
    · subst x; simp
    rw [if_neg hxi,zero_add]
    by_cases ix : G.Adj i x
    · rw [if_pos ix]
    have xj := (G.mem_neighborFinset j x).mp hx
    rw [if_neg ix,h.two x i j hxi xj.symm e (fun a => ix a.symm)]
  have he : (G.neighborFinset j).filter (G.Adj i) = (G.neighborFinset i).filter (G.Adj j) := by
    ext x
    simp [and_comm]
  rw [sum_add_distrib,sum_ite_eq',if_pos ((G.mem_neighborFinset _ _).mpr e.symm),
    ← sum_filter,he,sum_filter,← adjMatrix_mul_apply,show G.adjMatrix ℚ * B = 1 from h.eq,
    one_apply_ne e.ne.symm] at hh
  exact hh

theorem triangle (e : G.Adj i j) (hj : B j j ≠ 0) :
    ∃ x, G.Adj i x ∧ G.Adj j x := by
  by_contra! no
  have h0 := h.balance e.symm
  have h1 : ∑ x ∈ G.neighborFinset j, (if G.Adj i x then B x j else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    refine if_neg ?_
    exact fun he => no x he ((G.mem_neighborFinset _ _).mp hx)
  rw [h1,add_zero] at h0
  exact hj h0

end LocalPattern

/-- The graph induced by the neighbours of an ipso insulator
adjacent to an ipso conductor has an edge and a full-support
kernel vector whose entries add to one. -/
theorem CIX0.boundary (e : CIX0 G) :
    ∃ (i : V) (w : V → ℚ),
      (∑ x ∈ G.neighborFinset i, w x = 1) ∧
      (∀ x ∈ G.neighborFinset i, w x ≠ 0) ∧
      (∀ y ∈ G.neighborFinset i, ∑ x ∈ G.neighborFinset i,
          (if G.Adj y x then w x else 0) = 0) ∧
      ∃ a ∈ G.neighborFinset i, ∃ b ∈ G.neighborFinset i, G.Adj a b := by
  obtain ⟨B,h,i,j,e,h0,h1⟩ := e.data
  obtain ⟨b,ib,jb⟩ := h.triangle e h1
  refine ⟨i,fun x => B x i,h.total i,fun x hx => h.edge x i
    ((G.mem_neighborFinset i x).mp hx).symm,?_,j,(G.mem_neighborFinset _ _).mpr e,
    b,(G.mem_neighborFinset _ _).mpr ib,jb⟩
  intro y hy
  have hh := h.balance ((G.mem_neighborFinset _ _).mp hy)
  rwa [h0,zero_add] at hh

end Conduct
