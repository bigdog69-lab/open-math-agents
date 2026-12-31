import Shape

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- Extends @JB-EE's projection_bound to equality on line-convex sets.

namespace FCC.Line
open Finset

/-- No gaps along this family of lattice lines. -/
def Filled (s : Finset Site) (i j k : Fin 4) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x i = y i → x j = y j → x k < y k →
    ∃ z ∈ s, x i = z i ∧ x j = z j ∧ z k = x k+1

/-- Count one forward edge for each point other than the last in its row. -/
theorem exact_row {s : Finset Site} {r : ℤ} {i j k l : Fin 4}
    (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r) (hf : Filled s i j k) :
    (fixed s i j).card + 2 * (proj s i j).card = 2 * s.card := by
  classical
  let P := fun x : Site => ∃ y ∈ s, x i = y i ∧ x j = y j ∧ x k < y k
  let A := s.filter P
  let B := s.filter (fun x => ¬ P x)
  have hA : A.card ≤ ((fixed s i j).filter fun p => p.1 k < p.2 k).card := by
    apply le_trans _ (card_image_le (f := Prod.fst))
    apply card_le_card
    intro x hx
    obtain ⟨hx,y,hy,hi,hj,hk⟩ := mem_filter.mp hx
    obtain ⟨z,hz,hiz,hjz,hkz⟩ := hf x hx y hy hi hj hk
    have hlev := (hs _ hx).trans (hs _ hz).symm
    have hl := hlev
    rw [ho x,ho z] at hl
    have hlz : x l-z l = 1 := by omega
    refine mem_image.mpr ⟨(x,z), mem_filter.mpr ⟨mem_fixed.mpr
      ⟨⟨hx,hz,(embed_contact hlev).mpr ?_⟩,hiz,hjz⟩,?_⟩,rfl⟩
    · rw [norm_order ho,hiz,hjz,hkz,hlz]
      ring
    · change x k < z k
      omega
  have hB : B.card ≤ (proj s i j).card := by
    apply card_le_card_of_injOn (fun x => (x i,x j))
    · intro x hx
      exact mem_image_of_mem _ (mem_filter.mp hx).1
    intro x hx y hy hxy
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    have hi : x i = y i := congrArg Prod.fst hxy
    have hj : x j = y j := congrArg Prod.snd hxy
    have hk : x k = y k := le_antisymm
      (not_lt.mp (fun h => hb ⟨x,hx,hi.symm,hj.symm,h⟩))
      (not_lt.mp (fun h => ha ⟨y,hy,hi,hj,h⟩))
    have he := (hs _ hx).trans (hs _ hy).symm
    have he' := he
    rw [ho x,ho y] at he'
    have hl : x l = y l := by omega
    by_contra h
    have ht := normSq_ge_two he h
    rw [norm_order ho,hi,hj,hk,hl] at ht
    norm_num at ht
  have hab : A.card + B.card = s.card := card_filter_add_card_filter_not (s := s) P
  have hu := line_bound ho hs
  have he := two_sides ho hs
  omega

/- Each row of the polytope is an interval, for every integral choice
of the fourteen facet offsets. -/
set_option maxHeartbeats 1600000 in
theorem poly_exact (m : ℕ) (p q : Site) (r : Fin 6 → ℤ) :
    oriented (poly m p q r) embed + 2 * J (poly m p q r) = 12 * (poly m p q r).card := by
  have hs : ∀ x ∈ poly m p q r, level x = 6*(m:ℤ) := fun _ h => (mem_poly.mp h).1
  have h01 := exact_row (show Order4 0 1 2 3 by intro x; unfold level; ring) hs (by
    intro x hx y hy hi hj hk
    refine ⟨![x 0,x 1,x 2+1,x 3-1], ?_,rfl,rfl,rfl⟩
    simp [mem_poly] at hx hy ⊢
    omega)
  have h02 := exact_row (show Order4 0 2 1 3 by intro x; unfold level; ring) hs (by
    intro x hx y hy hi hj hk
    refine ⟨![x 0,x 1+1,x 2,x 3-1], ?_,rfl,rfl,rfl⟩
    simp [mem_poly] at hx hy ⊢
    omega)
  have h03 := exact_row (show Order4 0 3 1 2 by intro x; unfold level; ring) hs (by
    intro x hx y hy hi hj hk
    refine ⟨![x 0,x 1+1,x 2-1,x 3], ?_,rfl,rfl,rfl⟩
    simp [mem_poly] at hx hy ⊢
    omega)
  have h12 := exact_row (show Order4 1 2 0 3 by intro x; unfold level; ring) hs (by
    intro x hx y hy hi hj hk
    refine ⟨![x 0+1,x 1,x 2,x 3-1], ?_,rfl,rfl,rfl⟩
    simp [mem_poly] at hx hy ⊢
    omega)
  have h13 := exact_row (show Order4 1 3 0 2 by intro x; unfold level; ring) hs (by
    intro x hx y hy hi hj hk
    refine ⟨![x 0+1,x 1,x 2-1,x 3], ?_,rfl,rfl,rfl⟩
    simp [mem_poly] at hx hy ⊢
    omega)
  have h23 := exact_row (show Order4 2 3 0 1 by intro x; unfold level; ring) hs (by
    intro x hx y hy hi hj hk
    refine ⟨![x 0+1,x 1-1,x 2,x 3], ?_,rfl,rfl,rfl⟩
    simp [mem_poly] at hx hy ⊢
    omega)
  rw [partition hs,J]
  omega

end FCC.Line
