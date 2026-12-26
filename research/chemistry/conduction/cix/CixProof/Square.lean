import CixProof.Contour
namespace Conduct
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {s : Finset V} {w : V → ℚ}

/-- A four-cycle a,b,d,c with an isolated vertex e. -/
structure Square (G : SimpleGraph V) (s : Finset V) (a b c d e : V) : Prop where
  shape : s = {a,b,c,d,e}
  ad : a ≠ d
  bc : b ≠ c
  ab : G.Adj a b
  ac : G.Adj a c
  bd : G.Adj b d
  cd : G.Adj c d
  nad : ¬G.Adj a d
  nbc : ¬G.Adj b c
  nae : ¬G.Adj a e
  nbe : ¬G.Adj b e
  nce : ¬G.Adj c e
  nde : ¬G.Adj d e

theorem small_kernel (tot : ∑ x ∈ s, w x = 1)
    (ne : ∀ x ∈ s, w x ≠ 0)
    (ker : ∀ x ∈ s, ∑ y ∈ s, (if G.Adj x y then w y else 0) = 0)
    (edge : ∃ i ∈ s, ∃ j ∈ s, G.Adj i j) (sz : s.card ≤ 5) :
    ∃ a b c d e, Square G s a b c d e ∧ w c < 0 ∧ w d < 0 := by
  have eq5 := le_antisymm sz (five tot ne ker edge)
  obtain ⟨i,hi,j,hj,ij⟩ := edge
  obtain ⟨c,hc,ic,nc⟩ := (both_signs (ker i hi) hj ij (ne j hj)).2
  obtain ⟨⟨a,ha,ca,pa⟩,⟨d,hd,cd,nd⟩⟩ := both_signs (ker c hc) hi ic.symm (ne i hi)
  obtain ⟨b,hb,ab,pb⟩ := (both_signs (ker a ha) hc ca.symm (ne c hc)).1
  have ad : a ≠ d := fun e => (lt_asymm pa) (e.symm ▸ nd)
  have bc : b ≠ c := fun e => (lt_asymm pb) (e.symm ▸ nc)
  have bd : b ≠ d := fun e => (lt_asymm pb) (e.symm ▸ nd)
  have sub : ({a,b,c,d} : Finset V) ⊆ s := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have eq4 : ({a,b,c,d} : Finset V).card = 4 := by simp [ca.ne.symm,ad,bc,bd,ab.ne,cd.ne]
  obtain ⟨e,ee⟩ := card_eq_one.mp (show (s \ {a,b,c,d}).card = 1 by
    rw [card_sdiff_of_subset sub,eq4,eq5])
  obtain ⟨ae,be,ce,de,hem⟩ : a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧ e ∈ s := by
    have h := (mem_sdiff.mp (show e ∈ s \ {a,b,c,d} from ee.symm ▸ mem_singleton_self e))
    simp only [mem_insert,mem_singleton,not_or] at h
    exact ⟨Ne.symm h.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2.1,Ne.symm h.2.2.2.2,h.1⟩
  have ss : s = {a,b,c,d,e} := by
    symm
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption
    rw [eq5]
    simp [ca.ne.symm,ad,bc,bd,ab.ne,cd.ne,ae,be,ce,de]
  have expand (f : V → ℚ) :
      ∑ x ∈ s, f x = f a + f b + f c + f d + f e := by
    rw [ss]
    simp [ca.ne.symm,ad,bc,bd,ab.ne,cd.ne,ae,be,ce,de,add_assoc]
  have f (y : V) (hy : y ∈ s) := (expand fun z => if G.Adj y z then w z else 0).symm.trans (ker y hy)
  have hh := five_pattern (G.Adj a d) (G.Adj b c) (G.Adj b d)
    (G.Adj a e) (G.Adj b e) (G.Adj c e) (G.Adj d e) (w a) (w b) (w c) (w d) (w e)
    pa pb nc nd (ne e hem) ((expand w).symm.trans tot)
    (by simpa [ab,ca.symm] using f a ha)
    (by simpa [ab.symm] using f b hb)
    (by simpa [ca,cd,show G.Adj c b ↔ G.Adj b c from G.adj_comm _ _] using f c hc)
    (by simpa [cd.symm,show G.Adj d a ↔ G.Adj a d from G.adj_comm _ _,
      show G.Adj d b ↔ G.Adj b d from G.adj_comm _ _] using f d hd)
    (by simpa [show G.Adj e a ↔ G.Adj a e from G.adj_comm _ _,
      show G.Adj e b ↔ G.Adj b e from G.adj_comm _ _,show G.Adj e c ↔ G.Adj c e from G.adj_comm _ _,
      show G.Adj e d ↔ G.Adj d e from G.adj_comm _ _] using f e hem)
  obtain ⟨nad,nbc,bd',nae,nbe,nce,nde⟩ := hh
  exact ⟨a,b,c,d,e,⟨ss,ad,bc,ab,ca.symm,bd',cd,nad,nbc,nae,nbe,nce,nde⟩,nc,nd⟩
end Conduct
