import CixProof.Star

/-!
# A degree obstruction for CIX

In the neighbourhood of a crossing, row cancellation forces both
signs around every non-isolated vertex. Two negative and two
positive vertices are necessary. Four in total would contradict
the strictly positive total of the weights.
-/
namespace Conduct
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {s : Finset V} {w : V → ℚ}

omit [DecidableEq V] in
theorem both_signs {x y : V} (h : ∑ u ∈ s, (if G.Adj x u then w u else 0) = 0)
    (hy : y ∈ s) (xy : G.Adj x y) (ny : w y ≠ 0) :
    (∃ a ∈ s, G.Adj x a ∧ 0 < w a) ∧ (∃ b ∈ s, G.Adj x b ∧ w b < 0) := by
  let f (i : V) := if G.Adj x i then w i else 0
  have ne : f y ≠ 0 := by simp [f,xy,ny]
  obtain ⟨a,ha,pa⟩ := exists_pos_of_sum_zero_of_exists_nonzero f h ⟨y,hy,ne⟩
  obtain ⟨b,hb,pb⟩ := exists_pos_of_sum_zero_of_exists_nonzero (fun i => -f i)
    (s:=s) (by rw [sum_neg_distrib,show ∑ i ∈ s, f i = 0 from h,neg_zero])
    ⟨y,hy,neg_ne_zero.mpr ne⟩
  constructor
  · refine ⟨a,ha,?_⟩
    by_cases e : G.Adj x a
    · exact ⟨e,by simpa [f,e] using pa⟩
    simp [f,e] at pa
  · refine ⟨b,hb,?_⟩
    by_cases e : G.Adj x b
    · exact ⟨e,by simpa [f,e] using pb⟩
    simp [f,e] at pb

theorem five (tot : ∑ x ∈ s, w x = 1)
    (ne : ∀ x ∈ s, w x ≠ 0)
    (ker : ∀ x ∈ s, ∑ y ∈ s, (if G.Adj x y then w y else 0) = 0)
    (edge : ∃ i ∈ s, ∃ j ∈ s, G.Adj i j) : 5 ≤ s.card := by
  by_contra! h
  obtain ⟨i,hi,j,hj,ij⟩ := edge
  obtain ⟨c,hc,ic,nc⟩ := (both_signs (ker i hi) hj ij (ne j hj)).2
  obtain ⟨⟨a,ha,ca,pa⟩,⟨d,hd,cd,nd⟩⟩ := both_signs (ker c hc) hi ic.symm (ne i hi)
  obtain ⟨b,hb,ab,pb⟩ := (both_signs (ker a ha) hc ca.symm (ne c hc)).1
  have ac : a ≠ c := fun e => (lt_asymm pa) (e.symm ▸ nc)
  have ad : a ≠ d := fun e => (lt_asymm pa) (e.symm ▸ nd)
  have bc : b ≠ c := fun e => (lt_asymm pb) (e.symm ▸ nc)
  have bd : b ≠ d := fun e => (lt_asymm pb) (e.symm ▸ nd)
  have sub : ({a,b,c,d} : Finset V) ⊆ s := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have e : ({a,b,c,d} : Finset V) = s := by
    apply eq_of_subset_of_card_le sub
    have sz : ({a,b,c,d} : Finset V).card = 4 := by simp [ac,ad,bc,bd,ab.ne,cd.ne]
    omega
  have cover : G.Adj c b ∨ G.Adj d b := by
    obtain ⟨x,hx,bx,nx⟩ := (both_signs (ker b hb) ha ab.symm (ne a ha)).2
    rw [← e] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (lt_asymm pa nx).elim
    · exact (lt_asymm pb nx).elim
    · exact Or.inl bx.symm
    · exact Or.inr bx.symm
  have bound : ∑ x ∈ s, w x ≤
      ∑ x ∈ s, ((if G.Adj c x then w x else 0) + (if G.Adj d x then w x else 0)) := by
    apply sum_le_sum
    intro x hx
    rw [← e] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [if_pos ca]; split <;> linarith
    · rcases cover with cb|db
      · rw [if_pos cb]; split <;> linarith
      · rw [if_pos db]; split <;> linarith
    · simp [cd.symm]
    · simp [cd]
  rw [tot,sum_add_distrib,ker c hc,ker d hd] at bound
  linarith

variable [Fintype V]

theorem CIX0.large_degree (e : CIX0 G) : ∃ v, 5 ≤ G.degree v := by
  obtain ⟨i,w,ht,hw,hk,he⟩ := e.boundary
  exact ⟨i,by rw [← card_neighborFinset_eq_degree]; exact five ht hw hk he⟩

/-- In particular, chemical graphs of maximum degree three are excluded. -/
theorem no_CIX_of_degree_le_four (h : ∀ x, G.degree x ≤ 4) : ¬ CIX0 G := by
  intro e
  obtain ⟨v,hv⟩ := e.large_degree
  have := h v
  omega

end Conduct
