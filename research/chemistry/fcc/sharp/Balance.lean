import PolyCounts

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section CompetitorsPart

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

/-- Pull an arbitrary indexed FCC packing back to the desired integral
sum level. The set of sites has no multiplicities. -/
theorem lift_packing {n : ℕ} (x : Fin n → Fin 3 → ℝ)
    (hx : ∀ i, x i ∈ A) (hp : Packing x) (r : ℤ) :
    ∃ s : Finset Site, (∀ y ∈ s, level y = r) ∧ s.card = n ∧
      oriented s embed = 2 * contacts x := by
  classical
  choose f hl he using fun i => embed_surj r (hx i)
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hh := hp i j hn
    rw [← he i, ← he j, hij, dist_self_sq] at hh
    norm_num at hh
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hl i
  · rw [card_image_of_injective _ hi]
    simp
  · rw [← oriented_univ x]
    symm
    apply oriented_congr _ _ _ _ f (fun i h => mem_image_of_mem _ h) hi
    · exact fun y hy => mem_image.mp hy
    · intro i _ j _
      rw [he, he]

/-- A positive lattice optimum is attained, including when the domain
of the supremum is represented as a set of natural numbers. -/
theorem lattice_max {n : ℕ} (hc : 0 < cA n) (r : ℤ) :
    ∃ s : Finset Site, (∀ y ∈ s, level y = r) ∧ s.card = n ∧
      oriented s embed = 2 * cA n := by
  let S := {m : ℕ | ∃ x : Fin n → Fin 3 → ℝ,
    (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}
  change 0 < sSup S at hc
  have hn : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hc
    simp at hc
  have hb : BddAbove S := by
    by_contra h
    rw [Nat.sSup_of_not_bddAbove h] at hc
    exact (lt_irrefl _ hc)
  have hm : cA n ∈ S := Nat.sSup_mem hn hb
  obtain ⟨x,hx,hp,he⟩ := hm
  rw [← he]
  exact lift_packing x hx hp r

end FCC

end CompetitorsPart


section PolarPart

/-!
# Polarization on the integer lattice

Move only the outer points with unoccupied reflected positions. Each contact
incident to a moving point is reflected at both endpoints. A contact image
can be recognized as reflected by the presence of an endpoint outside the old set.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

def energy (x : Site) : ℕ := (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2).toNat

private def moveArrow (M : Finset Site) (R : Site → Site) (p : Site × Site) : Site × Site :=
  if p.1 ∈ M ∨ p.2 ∈ M then (R p.1, R p.2) else p

private def recoverArrow (s : Finset Site) (R : Site → Site) (p : Site × Site) : Site × Site :=
  if p.1 ∈ s ∧ p.2 ∈ s then p else (R p.1, R p.2)

private theorem recover_move {s M : Finset Site} {R : Site → Site}
    (hR : Function.Involutive R) (hm : ∀ x ∈ M, R x ∉ s)
    (p : Site × Site) (hp : p ∈ arrows s embed) :
    recoverArrow s R (moveArrow M R p) = p := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy,_⟩ := mem_arrows.mp hp
  by_cases h : x ∈ M ∨ y ∈ M
  · have hnot : ¬ (R x ∈ s ∧ R y ∈ s) := by
      rintro ⟨ha,hb⟩
      exact h.elim (fun h' => hm x h' ha) (fun h' => hm y h' hb)
    simp only [moveArrow, if_pos h, recoverArrow, if_neg hnot, hR x, hR y]
  · simp [moveArrow, h, recoverArrow, hx, hy]

theorem polar_step {s : Finset Site} {r : ℤ} (hs : ∀ x ∈ s, level x = r)
    (R : Site → Site) (outer : Site → Prop)
    (hR : Function.Involutive R) (hl : ∀ x, level (R x) = level x)
    (hd : ∀ x y, normSq (R x) (R y) = normSq x y)
    (ho : ∀ x, outer x → ¬ outer (R x))
    (he : ∀ x, outer x → energy (R x) < energy x)
    (hc : ∀ x y, outer x → ¬ outer y → normSq x y = 2 → R y = y ∨ R x = y)
    (hm : ∃ x ∈ s, outer x ∧ R x ∉ s) :
    ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ (∑ x ∈ t, energy x) < ∑ x ∈ s, energy x := by
  classical
  let M := s.filter (fun x => outer x ∧ R x ∉ s)
  let t := (s \ M) ∪ M.image R
  have hM {x : Site} : x ∈ M ↔ x ∈ s ∧ outer x ∧ R x ∉ s := mem_filter
  have hsub : M ⊆ s := filter_subset _ _
  have habs : ∀ x ∈ M, R x ∉ s := fun _ hx => (hM.mp hx).2.2
  have hdis : Disjoint (s \ M) (M.image R) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact habs x hx (mem_sdiff.mp hy).1
  have keep {x : Site} (hx : x ∈ s) (hn : x ∉ M) : x ∈ t :=
    mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,hn⟩))
  have moved {x : Site} (hx : x ∈ M) : R x ∈ t :=
    mem_union.mpr (Or.inr (mem_image_of_mem R hx))
  have neighbor {x y : Site} (hx : x ∈ M) (hy : y ∈ s)
      (h : sqDist (embed x) (embed y) = 1) : R y ∈ t := by
    by_cases hm' : y ∈ M
    · exact moved hm'
    by_cases hyo : outer y
    · have hys : R y ∈ s := by
        by_contra hh
        exact hm' (hM.mpr ⟨hy,hyo,hh⟩)
      exact keep hys (fun hmem => ho y hyo (hM.mp hmem).2.1)
    have hn := (embed_contact ((hs x (hsub hx)).trans (hs y hy).symm)).mp h
    rcases hc x y (hM.mp hx).2.1 hyo hn with hfix | hhit
    · rw [hfix]
      exact keep hy hm'
    · exact False.elim (habs x hx (hhit.symm ▸ hy))
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hy | hy
    · exact hs x (mem_sdiff.mp hy).1
    · obtain ⟨y,hyM,rfl⟩ := mem_image.mp hy
      exact (hl y).trans (hs y (hsub hyM))
  · unfold t
    rw [card_union_of_disjoint hdis, card_image_of_injective _ hR.injective,
      card_sdiff_add_card_eq_card hsub]
  · unfold oriented
    apply card_le_card_of_injOn (moveArrow M R)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy,h⟩ := mem_arrows.mp hp
      by_cases hm' : x ∈ M ∨ y ∈ M
      · simp only [moveArrow, if_pos hm']
        have hxy : level x = level y := (hs _ hx).trans (hs _ hy).symm
        have hxy' : level (R x) = level (R y) := by rw [hl, hl, hxy]
        have hc' : sqDist (embed (R x)) (embed (R y)) = 1 :=
          (embed_contact hxy').mpr ((hd x y).trans ((embed_contact hxy).mp h))
        apply mem_arrows.mpr
        rcases hm' with hx' | hy'
        · exact ⟨moved hx', neighbor hx' hy h, hc'⟩
        · exact ⟨neighbor hy' hx ((dist_comm_sq _ _).trans h), moved hy', hc'⟩
      · simp only [moveArrow, if_neg hm']
        exact mem_arrows.mpr ⟨keep hx (fun h' => hm' (.inl h')),
          keep hy (fun h' => hm' (.inr h')), h⟩
    · intro p hp q hq heq
      calc
        p = recoverArrow s R (moveArrow M R p) := (recover_move hR habs p hp).symm
        _ = recoverArrow s R (moveArrow M R q) := congrArg (recoverArrow s R) heq
        _ = q := recover_move hR habs q hq
  · have hnon : M.Nonempty := by
      obtain ⟨x,hx,h⟩ := hm
      exact ⟨x,hM.mpr ⟨hx,h⟩⟩
    have hdec : (∑ x ∈ M, energy (R x)) < ∑ x ∈ M, energy x :=
      sum_lt_sum_of_nonempty hnon (fun x hx => he x (hM.mp hx).2.1)
    unfold t
    rw [sum_union hdis, sum_image hR.injective.injOn]
    calc
      _ < (∑ x ∈ s \ M, energy x) + ∑ x ∈ M, energy x :=
        Nat.add_lt_add_left hdec _
      _ = _ := sum_sdiff hsub

end FCC

end PolarPart


section CompressionPart

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

/-- A single plane reflection improves the energy of any nonbalanced set. -/
theorem improve {s : Finset Site} {r : ℤ} (hs : ∀ x ∈ s, level x = r)
    (hb : ¬ Balanced s) :
    ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ (∑ x ∈ t, energy x) < ∑ x ∈ s, energy x := by
  unfold Balanced at hb
  push Not at hb
  obtain ⟨x,hx,i,j,hij,d,hd,ho,hm⟩ := hb
  refine polar_step hs (flipAt i j d) (fun y => d < y i - y j)
    (Balance.invol hij d) (Balance.same_level hij d) (Balance.isom hij d)
    (Balance.outer_flip hij d) ?_ (Balance.crossing hij d) ⟨x,hx,ho,hm⟩
  intro y hy
  simpa only [normSq, Pi.zero_apply, sub_zero, energy] using Balance.energy_drop hij d hd y hy

/-- Finite compression by minimizing total squared norm. No assumption
of symmetry or of convexity of the initial FCC set is made. -/
theorem compress {s : Finset Site} {r : ℤ} (hs : ∀ x ∈ s, level x = r) :
    ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ Balanced t := by
  classical
  let P := fun w : ℕ => ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ (∑ x ∈ t, energy x) = w
  have hP : ∃ w, P w := ⟨_,s,hs,rfl,le_rfl,rfl⟩
  obtain ⟨t,ht,hcard,hedge,hw⟩ := Nat.find_spec hP
  refine ⟨t,ht,hcard,hedge,?_⟩
  by_contra hb
  obtain ⟨u,hu,hcard',hedge',hless⟩ := improve ht hb
  rw [hw] at hless
  exact Nat.find_min hP hless ⟨u,hu,hcard'.trans hcard,hedge.trans hedge',rfl⟩

end FCC

end CompressionPart
