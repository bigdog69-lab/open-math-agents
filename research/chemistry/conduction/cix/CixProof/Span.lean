import CixProof.Corner
namespace Conduct
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s : Finset V} {w : V → ℚ} {t : ℚ} {p a b : V}

set_option maxHeartbeats 650000 in
theorem negative_corner (tot : ∑ x ∈ s, w x = 1) (sz : s.card ≤ 5)
    (ne : ∀ x ∈ s, w x ≠ 0)
    (ker : ∀ x ∈ s, ∑ y ∈ s, (if G.Adj x y then w y else 0) = t)
    (hp : p ∈ s) (ha : a ∈ s) (hb : b ∈ s) (ab : a ≠ b)
    (na : ¬ G.Adj a b) (np : w p < 0)
    (star : ∀ x ∈ s, G.Adj p x ↔ x=a ∨ x=b) :
    (∃ y ∈ s, y ≠ p ∧ G.Adj a y ∧ G.Adj b y) ∧
    ∀ x ∈ s, G.Adj a x ↔ G.Adj b x := by
  let E := s \ {p,a,b}
  have sub : ({p,a,b} : Finset V) ⊆ s := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have pa := (star a ha).mpr (Or.inl rfl)
  have pb := (star b hb).mpr (Or.inr rfl)
  have hsz : E.card ≤ 2 := by
    have e : ({p,a,b} : Finset V).card = 3 := by simp [pa.ne,pb.ne,ab]
    rw [show E = s \ {p,a,b} from rfl,card_sdiff_of_subset sub,e]
    omega
  have extra (x : V) (hx : x ∈ E) : x ∈ s ∧ x ≠ p ∧ ¬G.Adj p x := by
    obtain ⟨inS,out⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton,not_or] at out
    exact ⟨inS,out.1,fun h => (star x inS).mp h |>.elim out.2.1 out.2.2⟩
  have exp (f : V → ℚ) : ∑ x ∈ s, f x = f p + f a + f b + ∑ x ∈ E, f x := by
    rw [← sdiff_union_of_subset sub,sum_union sdiff_disjoint,add_comm]
    simp [pa.ne,pb.ne,ab,E,add_assoc]
  have one (x : V) (hx : x ∈ s) :=
    (exp fun y => if G.Adj x y then w y else 0).symm.trans (ker x hx)
  have he : w a + w b = t := by
    have ze : ∑ x ∈ E, (if G.Adj p x then w x else 0) = 0 :=
      sum_eq_zero fun x hx => if_neg (extra x hx).2.2
    simpa [pa,pb,ze] using one p hp
  have na' : ¬ G.Adj b a := fun h => na h.symm
  have h₁ := one a ha
  have h₂ := one b hb
  simp [pa.symm,na] at h₁
  simp [pb.symm,na'] at h₂
  have reduce (all : ∀ y ∈ E, G.Adj a y ↔ G.Adj b y) :
      ∀ y ∈ s, G.Adj a y ↔ G.Adj b y := by
    intro y hy
    by_cases h : y ∈ ({p,a,b} : Finset V)
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact iff_of_true pa.symm pb.symm
      · simp [na']
      · simp [na]
    exact all y (mem_sdiff.mpr ⟨hy,h⟩)
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with h0|h1|h2
  · rw [card_eq_zero.mp h0,sum_empty,add_zero] at h₁
    rw [exp,card_eq_zero.mp h0,sum_empty] at tot
    exfalso
    linarith
  · obtain ⟨x,hx⟩ := card_eq_one.mp h1
    obtain ⟨xs,xp,px⟩ := extra x (hx.symm ▸ mem_singleton_self _)
    rw [hx,sum_singleton] at h₁ h₂
    have ex := one x xs
    simp [hx,show ¬ G.Adj x p from fun h => px h.symm,G.adj_comm x a,G.adj_comm x b] at ex
    have nx := ne x xs
    have both : G.Adj a x ∧ G.Adj b x := by
      split_ifs at h₁ h₂ ex <;> first | exact ⟨by assumption,by assumption⟩ | linarith | exact (nx (by linarith)).elim
    exact ⟨⟨x,xs,xp,both⟩,reduce (by rw [hx];simp [both])⟩
  · obtain ⟨x,y,xy,hxy⟩ := card_eq_two.mp h2
    obtain ⟨xs,xp,px⟩ := extra x (hxy.symm ▸ mem_insert_self _ _)
    obtain ⟨ys,yp,py⟩ := extra y (by rw [hxy]; simp)
    have r := corner_algebra (G.Adj a x) (G.Adj a y) (G.Adj b x) (G.Adj b y) (G.Adj x y)
      (w p) (w a) (w b) (w x) (w y) t np (ne a ha) (ne x xs) (ne y ys)
      (by rw [exp,hxy] at tot; simpa [xy,add_assoc] using tot) he
      (by simpa [hxy,xy,add_assoc] using h₁)
      (by simpa [hxy,xy,add_assoc] using h₂)
      (by simpa [hxy,xy,show ¬G.Adj x p from fun h => px h.symm,G.adj_comm x a,G.adj_comm x b] using one x xs)
      (by simpa [hxy,xy,show ¬G.Adj y p from fun h => py h.symm,G.adj_comm y a,G.adj_comm y b,G.adj_comm y x] using one y ys)
    refine ⟨?_,reduce ?_⟩
    · rcases r.1 with h|h
      · exact ⟨x,xs,xp,h,r.2.1.mp h⟩
      exact ⟨y,ys,yp,h,r.2.2.mp h⟩
    · rw [hxy]
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact r.2.1
      exact r.2.2
end Conduct
