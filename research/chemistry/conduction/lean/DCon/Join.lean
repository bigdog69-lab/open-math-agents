import DCon.Many
import DCon.ShortPaths

/-!
# Propagating the distance-two conditions

Adjacent core vertices cannot be linked. Two nonadjacent core
vertices with a common neighbour must be linked. A core and a
noncore vertex with a common neighbour must be adjacent.
-/
namespace Conduct
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P Q : Mat V} {a : ℚ} {c d n : V}

namespace Rules
variable (s : Rules (Ad G) P Q) (g : G.Connected) (f : TwoC G)
include s g f

/-- If the core is independent, all core vertices lie in the
same projective class. -/
theorem single_class (ind : ∀ i j, P i i ≠ 0 → P j j ≠ 0 → ¬G.Adj i j)
    (hc : P c c ≠ 0) (hd : P d d ≠ 0) : Linked P c d := by
  let R (x : V) := ∃ i, P i i ≠ 0 ∧ Linked P c i ∧ (x=i ∨ (P x x = 0 ∧ G.Adj i x))
  have init : R c := ⟨c,hc,linked_self P c,Or.inl rfl⟩
  have step : ∀ x y, R x → G.Adj x y → R y := by
    rintro x y ⟨i,hi,li,hx⟩ h
    rcases hx with rfl|⟨_,e⟩
    · exact ⟨x,hi,li,Or.inr ⟨Classical.byContradiction (fun hy => ind _ _ hi hy h),h⟩⟩
    by_cases hy : P y y = 0
    · exact ⟨i,hi,li,Or.inr ⟨hy,s.close f g hi hy e h.symm⟩⟩
    exact ⟨y,hy,li.trans (s.same f g hi hy e h.symm (ind i y hi hy)),Or.inl rfl⟩
  obtain ⟨i,_,li,h⟩ := propagate g init step d
  rcases h with rfl|h
  · exact li
  exact (hd h.1).elim

theorem core_edge (r : Resolves (Ad G) P Q a) (he : 2 ≤ nullity (Ad G)) :
    ∃ c d, P c c ≠ 0 ∧ P d d ≠ 0 ∧ G.Adj c d := by
  by_contra! ind
  obtain ⟨i,hi⟩ := r.some_core
  obtain ⟨j,hj,hn⟩ := r.different hi (small_cut r.sym he i)
  exact hn (s.single_class g f ind hi hj)

/-- Starting at any core vertex, we can find a noncore neighbour,
provided the noncore set is nonempty. -/
theorem boundary (hc : P c c ≠ 0) (hn : P n n = 0) :
    ∃ y, P y y = 0 ∧ G.Adj c y := by
  by_contra! h
  let R (x : V) := P x x ≠ 0 ∧ ∀ y, P y y = 0 → ¬G.Adj x y
  have init : R c := ⟨hc,h⟩
  have step : ∀ x y, R x → G.Adj x y → R y := by
    rintro x y ⟨hx,no⟩ e
    exact ⟨fun hy => no y hy e,fun z hz ez => no z hz (s.close f g hx hz e ez.symm)⟩
  exact (propagate g init step n).1 hn

/-- Once the core has an edge c--d and there is a noncore
vertex, every noncore vertex is adjacent to every core vertex. -/
theorem full_join (o : EdgeI G) (hc : P c c ≠ 0) (hd : P d d ≠ 0)
    (ecd : G.Adj c d) (hn : P n n = 0) :
    ∀ x y, P x x ≠ 0 → P y y = 0 → G.Adj x y := by
  obtain ⟨b,hb,cb⟩ := s.boundary g f hc hn
  have db := s.close f g hd hb ecd.symm cb.symm
  have separate := s.no_link o hc hd ecd
  have either (i j : V) (hi : P i i ≠ 0)
      (ij : G.Adj i j) (cj : G.Adj c j) (dj : G.Adj d j) :
      G.Adj i c ∨ G.Adj i d := by
    by_contra! hh
    exact separate ((s.same f g hi hc ij cj hh.1).symm.trans (s.same f g hi hd ij dj hh.2))
  let R (x : V) := (P x x ≠ 0 → G.Adj x c ∨ G.Adj x d) ∧
    (P x x = 0 → G.Adj c x ∧ G.Adj d x)
  have init : R c := ⟨fun _ => Or.inr ecd,fun h => (hc h).elim⟩
  have step : ∀ x y, R x → G.Adj x y → R y := by
    rintro x y ⟨h₁,h₂⟩ exy
    by_cases hx : P x x = 0
    · obtain ⟨cx,dx⟩ := h₂ hx
      exact ⟨fun hy => either y x hy exy.symm cx dx,
        fun hy => ⟨s.close f g hc hy cx exy.symm,s.close f g hd hy dx exy.symm⟩⟩
    have xb : G.Adj x b := (h₁ hx).elim
      (fun xc => s.close f g hx hb xc cb.symm)
      (fun xd => s.close f g hx hb xd db.symm)
    refine ⟨fun hy => either y b hy (s.close f g hy hb exy.symm xb.symm) cb db,?_⟩
    intro hy
    rcases h₁ hx with xc|xd
    · have cy := s.close f g hc hy xc.symm exy.symm
      exact ⟨cy,s.close f g hd hy ecd.symm cy.symm⟩
    · have dy := s.close f g hd hy xd.symm exy.symm
      exact ⟨s.close f g hc hy ecd dy.symm,dy⟩
  have all := propagate g init step
  intro x y hx hy
  obtain ⟨cy,dy⟩ := (all y).2 hy
  exact ((all x).1 hx).elim (fun xc => s.close f g hx hy xc cy.symm)
    (fun xd => s.close f g hx hy xd dy.symm)

end Rules
end Conduct
