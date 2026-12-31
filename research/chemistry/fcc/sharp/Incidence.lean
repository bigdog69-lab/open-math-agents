import Peeling

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section IncidencePart

/-!
# Counting missing lines through their trimmed portions

Sum the lower bounds for strip lengths and upper bounds for ordered
collisions. A site covered k times contributes 2k incidences after
doubling, bounded by two units plus its k(k−1) ordered collisions.
-/

namespace FCC.Holes
open Finset

noncomputable def swarm (m : ℕ) (P s : Finset Site) (i : Fin 6) := by
  classical
  exact P.filter fun x => key i x ∈ lost P s i ∧ trim m i x

variable {m : ℕ} {P s : Finset Site} {i : Fin 6} {x : Site}

theorem swarm_mem : x ∈ swarm m P s i ↔ x ∈ P ∧ key i x ∈ lost P s i ∧ trim m i x := by
  classical
  exact mem_filter

/-- Second-order inclusion-exclusion with both orders of each pair. -/
private theorem count_ordered (F : Fin 6 → Finset Site) (u : Finset (Fin 6)) :
    2*(∑ i ∈ u, (F i).card) ≤ 2*(u.biUnion F).card +
      ∑ i ∈ u, ∑ j ∈ u.erase i, (F i ∩ F j).card := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have hi' : (F i ∩ u.biUnion F).card ≤ ∑ j ∈ u, (F i ∩ F j).card := by
      rw [inter_biUnion]
      exact card_biUnion_le
    have hcross :
        (∑ j ∈ u, ∑ k ∈ (insert i u).erase j, (F j ∩ F k).card) =
        (∑ j ∈ u, (F i ∩ F j).card) +
        (∑ j ∈ u, ∑ k ∈ u.erase j, (F j ∩ F k).card) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hij : i ≠ j := by rintro rfl; contradiction
      rw [erase_insert_of_ne hij, sum_insert (by simp [hi]), inter_comm (F j) (F i)]
    rw [sum_insert hi, biUnion_insert, sum_insert hi, erase_insert hi, hcross]
    have hcard := card_union_add_card_inter (F i) (u.biUnion F)
    omega

private theorem split_swarm (m : ℕ) (P s T : Finset Site) (i : Fin 6) :
    (swarm m P s i ∩ T).card = ∑ z ∈ lost P s i, (strip m P i z ∩ T).card := by
  have hmap : Set.MapsTo (key i) (↑(swarm m P s i ∩ T) : Set Site) (↑(lost P s i)) :=
    fun _ hx => (swarm_mem.mp (mem_inter.mp hx).1).2.1
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro z hz
  congr 1
  ext x
  simp only [mem_filter, mem_inter, swarm_mem, strip_mem]
  constructor
  · rintro ⟨⟨⟨hp, _, ht⟩, hx⟩, he⟩
    exact ⟨⟨hp, he, ht⟩, hx⟩
  · rintro ⟨⟨hp, he, ht⟩, hx⟩
    exact ⟨⟨⟨hp, he.symm ▸ hz, ht⟩, hx⟩, he⟩

private theorem swarm_size (m : ℕ) (P s : Finset Site) (i : Fin 6) :
    (swarm m P s i).card = ∑ z ∈ lost P s i, (strip m P i z).card := by
  have h := split_swarm m P s P i
  have hs : swarm m P s i ⊆ P := fun _ hx => (swarm_mem.mp hx).1
  have ht (z : ℤ × ℤ) : strip m P i z ⊆ P := fun _ hx => (strip_mem.mp hx).1
  simpa only [inter_eq_left.mpr hs, fun z => inter_eq_left.mpr (ht z)] using h

private theorem count_one (i : Fin 6)
    (hl : ∀ z ∈ lost P s i, 997*m ≤ 1000*(strip m P i z).card)
    (hc : ∀ z ∈ lost P s i,
      1000*(∑ j ∈ univ.erase i, (strip m P i z ∩ swarm m P s j).card) ≤ 814*m) :
    590*m*(lost P s i).card +
      500*(∑ j ∈ univ.erase i, (swarm m P s i ∩ swarm m P s j).card) ≤
      1000*(swarm m P s i).card := by
  have h (z : ℤ × ℤ) (hz : z ∈ lost P s i) :
      590*m + 500*(∑ j ∈ univ.erase i, (strip m P i z ∩ swarm m P s j).card) ≤
        1000*(strip m P i z).card := by
    specialize hl z hz
    specialize hc z hz
    omega
  simp only [swarm_size, split_swarm]
  rw [sum_comm, mul_sum, mul_sum]
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_comm (590*m)] using sum_le_sum h

/-- A lost projection requires at least 0.59 m missing sites on average,
allowing for intersections with strips in each of the other directions. -/
theorem incidence
    (hl : ∀ i, ∀ z ∈ lost P s i, 997*m ≤ 1000*(strip m P i z).card)
    (hc : ∀ i, ∀ z ∈ lost P s i,
      1000*(∑ j ∈ univ.erase i, (strip m P i z ∩ swarm m P s j).card) ≤ 814*m) :
    10*(m:ℝ)*((J P:ℝ)-J (s ∩ P)) ≤ 17*((P \ s).card:ℝ) := by
  let F := swarm m P s
  let L := ∑ i, (lost P s i).card
  have htotal : 590*m*L +
      500*(∑ i, ∑ j ∈ univ.erase i, (F i ∩ F j).card) ≤ 1000*∑ i, (F i).card := by
    unfold L
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => count_one i (hl i) (hc i))
  have hsub : (univ.biUnion F).card ≤ (P \ s).card := by
    apply card_le_card
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨hp, hz, _⟩ := swarm_mem.mp hi
    exact hit_sub P s i (mem_filter.mpr ⟨hp, hz⟩)
  have hcount := count_ordered F univ
  have hw : 10*m*L ≤ 17*(P \ s).card := by
    rw [mul_assoc] at htotal ⊢
    omega
  have he : (L:ℝ) + J (s ∩ P) = J P := by exact_mod_cast lost_sum P s
  rw [← he, add_sub_cancel_right]
  exact_mod_cast hw

end FCC.Holes

end IncidencePart


section CrossPart

/-! At a coordinate facet, only the two other lines tangent to the
facet can intersect a trimmed line. Their projections are bounded
by the two shortfalls on that same coordinate slice. -/

namespace FCC.Holes
open Finset Peel

variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s : Finset Site}
  {i j : Fin 6} {x : Site} {a b c d : Fin 4}

private def retains (j : Fin 6) (a c : Fin 4) : Prop :=
  (A j = a ∧ B j = c) ∨ (A j = c ∧ B j = a)

private theorem faces (i : Fin 6) (a b : Fin 4)
    (h : (a = A i ∧ b = B i) ∨ (a = B i ∧ b = A i)) :
    a ≠ b ∧ a ≠ C i ∧ a ≠ D i ∧
    ∃ u v : Fin 6, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧
      retains u a (C i) ∧ retains v a (D i) ∧
      ∀ j, j ≠ i → j ≠ u → j ≠ v → C j = a ∨ D j = a := by
  unfold retains
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide

private theorem cross_values (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q)
    (hr : Narrow m r) (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s)
    (hf : Line.Order4 a b c d) (hac : a ≠ c) (ht : ¬Inner m (x a))
    (hij : retains j a c)
    (hkey : ∀ y : Site, key i y = key i x → y a = x a ∧ y b = x b) :
    (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card ≤
      (band m (x a) \ vals (s.filter (fun y => y a = x a)) c).card := by
  apply card_le_card_of_injOn (fun y : Site => y c)
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hy
    obtain ⟨hP,hk,_⟩ := strip_mem.mp h1
    have ha := (hkey y hk).1
    refine mem_sdiff.mpr ⟨in_band (box_poly hp hq hr hP) ha ht hac,?_⟩
    intro hh
    obtain ⟨w,hw,he⟩ := mem_image.mp hh
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have ha' := hw'.trans ha.symm
    apply absent hm hp hq hr hs hb (swarm_mem.mp h2).2.1
    refine mem_image.mpr ⟨w,hw,?_⟩
    change w c = y c at he
    rw [key_eq,key_eq]
    rcases hij with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,ha',he]
  · intro y hy w hw he
    obtain ⟨hy,hky,_⟩ := strip_mem.mp (mem_inter.mp hy).1
    obtain ⟨hw,hkw,_⟩ := strip_mem.mp (mem_inter.mp hw).1
    exact ext_three hf ((mem_all.mp hy).1.trans (mem_all.mp hw).1.symm)
      ((hkey y hky).1.trans (hkey w hkw).1.symm)
      ((hkey y hky).2.trans (hkey w hkw).2.symm) he
theorem single_cross (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q)
    (hr : Narrow m r) (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s)
    (ho : Outer m s) (hd : DenseInside m p q r s) (hx : x ∈ poly m p q r)
    (h : (a = A i ∧ b = B i) ∨ (a = B i ∧ b = A i)) (ht : ¬Inner m (x a)) :
    1000*(∑ j ∈ (univ.erase i),
      (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card) ≤ 814*m := by
  have hf : Line.Order4 a b (C i) (D i) := by
    intro y
    rw [frame i y]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hg : Line.Order4 a b (D i) (C i) := by intro y; rw [hf y]; omega
  have hkey (y : Site) (hk : key i y = key i x) : y a = x a ∧ y b = x b := by
    rw [key_eq,key_eq,Prod.mk.injEq] at hk
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨hab,hac,had,u,v,hu,hv,huv,hru,hrv,hrest⟩ := faces i a b h
  have hx' := (mem_all.mp hx).2.1 a
  have hn := hd.1 a _ hx'.1 hx'.2 (by unfold Inner at ht; omega)
  have hL := single_shortfall hm hs ho hf hab hac had ht hn
  let F := fun j => (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card
  have he : (∑ j ∈ univ.erase i, F j) = F u + F v := by
    rw [← sum_pair huv]
    symm
    apply sum_subset
    · intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl <;> simp [hu,hv]
    · intro j hj hneg
      simp only [mem_insert, mem_singleton,not_or] at hneg
      have he := hrest j (mem_erase.mp hj).1 hneg.1 hneg.2
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
      have ha := (hkey y (strip_mem.mp hy1).2.1).1
      obtain ⟨h1,h2,_⟩ := (swarm_mem.mp hy2).2.2
      apply ht
      rw [← ha]
      rcases he with he|he
      · rwa [he] at h1
      · rwa [he] at h2
  change 1000*(∑ j ∈ univ.erase i, F j) ≤ 814*m
  rw [he]
  exact le_trans (Nat.mul_le_mul_left 1000 (Nat.add_le_add
    (cross_values hm hp hq hr hs hb hf hac ht hru hkey)
    (cross_values hm hp hq hr hs hb hg had ht hrv hkey))) hL

end FCC.Holes

end CrossPart


section PairCrossPart

/-!
# Collisions at a pair-sum boundary

A strip near a pair-sum facet can meet a trimmed swarm only in the
complementary direction. Count the collisions by a free coordinate.
All such values are absent from the dense slice with the same pair sum.
-/

namespace FCC.Holes
open Finset Peel

variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s : Finset Site}
  {i : Fin 6} {x y : Site} {t : ℤ}

private theorem pair_same (he : key i y = key i x) : peelPair y i = peelPair x i := by
  rw [key_eq,key_eq,Prod.mk.injEq] at he
  rw [pair_eq,pair_eq,he.1,he.2]

private theorem opposite_sum (i : Fin 6) (x : Site) :
    peelPair x i + peelPair x (opp i) = level x := by
  rw [pair_eq,pair_eq,frame i x]
  unfold C D
  ring

private theorem dense_pair (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (hd : DenseInside m p q r s) (hx : x ∈ poly m p q r)
    (ht : ¬ Middle m (peelPair x i)) :
    3*m^2 ≤ 4*(s.filter (fun y => peelPair y i = peelPair x i)).card := by
  obtain ⟨hx₁,_,hx₂⟩ := mem_all.mp hx
  by_cases h : 49999*(m:ℤ) < 10000*peelPair x i
  · exact hd.2 i _ (hx₂ i) h
  have h₁ := opposite_sum i x
  have h₂ : 49999*(m:ℤ) < 10000*peelPair x (opp i) := by
    unfold Middle at ht
    omega
  have he : s.filter (fun y => peelPair y i = peelPair x i) =
      s.filter (fun y => peelPair y (opp i) = peelPair x (opp i)) := by
    apply filter_congr
    intro y hy
    have hy₁ := hs y hy
    have hy₂ := opposite_sum i y
    omega
  rw [he]
  exact hd.2 (opp i) _ (hx₂ _) h₂

private noncomputable def free_range (m : ℕ) (t : ℤ) : Finset ℤ :=
  if 49999*(m:ℤ) < 10000*t then Icc ((-(m:ℤ))/1000) (1001*(m:ℤ)/1000)
  else Icc (1999*(m:ℤ)/1000) (3001*(m:ℤ)/1000)

private theorem range_size (hm : 10000 ≤ m) (t : ℤ) :
    1000*(free_range m t).card ≤ 1003*m := by
  unfold free_range
  split <;> rw [Int.card_Icc] <;> omega

private theorem in_range (hx : Box m x) (hl : level x = 6*(m:ℤ))
    (he : peelPair x i = t) (ht : ¬Middle m t) : x (C i) ∈ free_range m t := by
  have hc := hx.1 (C i)
  have hd := hx.1 (D i)
  rw [pair_eq] at he
  rw [frame i x] at hl
  unfold Middle at ht
  unfold free_range
  split <;> rw [mem_Icc] <;> omega

private theorem large_C {T : Finset Site} (hm : 10000 ≤ m)
    (hs : ∀ x ∈ T, level x = 6*(m:ℤ)) (ho : ∀ x ∈ T, Box m x)
    (ht : ∀ x ∈ T, peelPair x i = t) (hn : 3*m^2 ≤ 4*T.card) :
    240*m ≤ 1000*(vals T (C i)).card := by
  have h₁ : 1000*(vals T (A i)).card ≤ 3010*m := by
    let u := Icc ((-(m:ℤ))/5000) (15001*(m:ℤ)/5000)
    have hu : vals T (A i) ⊆ u := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have hv := (ho x hx).1 (A i)
      exact mem_Icc.mpr (by omega)
    have hc : 1000*u.card ≤ 3010*m := by
      unfold u
      rw [Int.card_Icc]
      omega
    exact (Nat.mul_le_mul_left _ (card_le_card hu)).trans hc
  have h₂ : T.card ≤ (vals T (A i)).card * (vals T (C i)).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun x => (x (A i),x (C i)))
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    · intro x hx y hy he
      obtain ⟨ha,hc⟩ := Prod.mk.inj he
      have hb := (ht x hx).trans (ht y hy).symm
      rw [pair_eq,pair_eq] at hb
      exact ext_three (frame i) ((hs x hx).trans (hs y hy).symm) ha (by omega) hc
  apply le_of_mul_le_mul_left _ (show 0 < m by omega)
  nlinarith only [hn,h₂,Nat.mul_le_mul_right (vals T (C i)).card h₁,Nat.zero_le (m^2)]

private theorem only_opposite (P s : Finset Site) (ht : ¬ Middle m (peelPair x i)) :
    (∑ j ∈ univ.erase i, (strip m P i (key i x) ∩ swarm m P s j).card) =
      (strip m P i (key i x) ∩ swarm m P s (opp i)).card := by
  have ho : opp i ≠ i := by fin_cases i <;> decide
  apply sum_eq_single_of_mem (opp i) (mem_erase.mpr ⟨ho,mem_univ _⟩)
  intro j hj h
  have h₁ := (mem_erase.mp hj).1.symm
  have h₂ : i ≠ opp j := by
    intro he
    have h₃ : ∀ k, opp (opp k) = k := by decide
    exact h ((h₃ j).symm.trans (congrArg opp he.symm))
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hstrip,hswarm⟩ := mem_inter.mp hy
  have he := pair_same (strip_mem.mp hstrip).2.1
  have hmid := (swarm_mem.mp hswarm).2.2.2.2 i h₁ h₂
  exact ht (he ▸ hmid)

theorem pair_cross (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s)
    (hd : DenseInside m p q r s) (hx : x ∈ poly m p q r) (ht : ¬ Middle m (peelPair x i)) :
    1000*(∑ j ∈ univ.erase i,
      (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card) ≤ 814*m := by
  rw [only_opposite _ _ ht]
  let P := poly m p q r
  let T := s.filter (fun y => peelPair y i = peelPair x i)
  let W := strip m P i (key i x) ∩ swarm m P s (opp i)
  have hl (y : Site) (hy : y ∈ T) : level y = 6*(m:ℤ) := hs _ (mem_filter.mp hy).1
  have hbox (y : Site) (hy : y ∈ T) : Box m y :=
    box_outer hs ho (mem_filter.mp hy).1
  have hval (y : Site) (hy : y ∈ T) : peelPair y i = peelPair x i := (mem_filter.mp hy).2
  have hc := large_C hm hl hbox hval (dense_pair hs hd hx ht)
  have hsub : vals T (C i) ⊆ free_range m (peelPair x i) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact in_range (hbox y hy) (hl y hy) (hval y hy) ht
  have hw : W.card ≤ (free_range m (peelPair x i) \ vals T (C i)).card := by
    apply card_le_card_of_injOn (fun y => y (C i))
    · intro y hy
      obtain ⟨hstrip,hswarm⟩ := mem_inter.mp hy
      obtain ⟨hyp,hkey,_⟩ := strip_mem.mp hstrip
      have he := pair_same hkey
      have hyl := (mem_all.mp hyp).1
      refine mem_sdiff.mpr ⟨in_range (box_poly hp hq hr hyp) hyl he ht,?_⟩
      intro hv
      obtain ⟨z,hz,hc'⟩ := mem_image.mp hv
      apply absent hm hp hq hr hs hb (swarm_mem.mp hswarm).2.1
      refine mem_image.mpr ⟨z,(mem_filter.mp hz).1,?_⟩
      rw [key_eq,key_eq,Prod.mk.injEq]
      change z (C i) = y (C i) at hc'
      refine ⟨hc',?_⟩
      change z (D i) = y (D i)
      have hz₁ := hl z hz
      have hz₂ := hval z hz
      rw [frame i y] at hyl
      rw [frame i z] at hz₁
      rw [pair_eq] at he hz₂
      omega
    · intro y hy z hz he
      obtain ⟨hyp,hyk,_⟩ := strip_mem.mp (mem_inter.mp hy).1
      obtain ⟨hzp,hzk,_⟩ := strip_mem.mp (mem_inter.mp hz).1
      have hkeys := hyk.trans hzk.symm
      rw [key_eq,key_eq,Prod.mk.injEq] at hkeys
      exact ext_three (frame i) ((mem_all.mp hyp).1.trans (mem_all.mp hzp).1.symm)
        hkeys.1 hkeys.2 he
  have hcard := card_sdiff_add_card_eq_card hsub
  have hsize := range_size hm (peelPair x i)
  change 1000*W.card ≤ 814*m
  omega

end FCC.Holes

end PairCrossPart


section SimplexPart

/-!
# Lower coordinate bounds in a fixed affine level

Translation makes all four coordinates nonnegative. For fixed first
coordinate, two more coordinates fill an integer right triangle and the
last coordinate is determined. The resulting sum telescopes.
-/

namespace FCC.Simplex
open Finset

noncomputable def tetra (t : ℝ) := (t+1)*(t+2)*(t+3)/6

noncomputable def simplex (m : ℕ) (q : Site) : Finset Site :=
  (Icc (-q) (fun i => 6*(m:ℤ) + (∑ j, q j) - q i)).filter
    (fun x => level x = 6*(m:ℤ))

private theorem sum4 (q : Site) : (∑ i, q i) = q 0 + q 1 + q 2 + q 3 := by
  simp only [Fin.sum_univ_succ]
  change q 0 + (q 1 + (q 2 + (q 3 + 0))) = _
  ring

theorem mem_simplex {m : ℕ} {q x : Site} :
    x ∈ simplex m q ↔ level x = 6*(m:ℤ) ∧ ∀ i, -q i ≤ x i := by
  rw [simplex, mem_filter, mem_Icc]
  refine ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨⟨h.2, ?_⟩, h.1⟩⟩
  intro i
  change x i ≤ 6*(m:ℤ) + (∑ j, q j) - q i
  rw [sum4]
  obtain ⟨he,hx⟩ := h
  unfold level at he
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

private theorem mem4 {m : ℕ} {q x : Site} :
    x ∈ simplex m q ↔ x 0 + x 1 + x 2 + x 3 = 6*(m:ℤ) ∧
      -q 0 ≤ x 0 ∧ -q 1 ≤ x 1 ∧ -q 2 ≤ x 2 ∧ -q 3 ≤ x 3 := by
  rw [mem_simplex]
  refine ⟨fun h => ⟨h.1,h.2 0,h.2 1,h.2 2,h.2 3⟩, fun h => ⟨h.1, ?_⟩⟩
  intro i
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

private def residual (q x : Site) : ℕ :=
  (x 1 + q 1 + x 2 + q 2 + x 3 + q 3).toNat

private theorem fiber (m : ℕ) (q : Site) (i : ℕ)
    (hi : (i:ℤ) ≤ 6*(m:ℤ) + ∑ j, q j) :
    ((simplex m q).filter (fun x => residual q x = i)).card = (cutRect 0 i 0 i 0 i).card := by
  rw [sum4] at hi
  apply card_bij (fun x _ => (x 1 + q 1, x 2 + q 2))
  · intro x hx
    rw [mem_filter, mem4] at hx
    unfold residual at hx
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro x hx y hy he
    rw [mem_filter, mem4] at hx hy
    unfold residual at hx hy
    simp only [Prod.mk.injEq] at he
    funext j
    fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega
  · rintro ⟨u,v⟩ h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine ⟨![6*(m:ℤ)+q 1+q 2+q 3-i, u-q 1, v-q 2, (i:ℤ)-u-v-q 3], ?_, ?_⟩
    · rw [mem_filter, mem4]
      simp [residual]
      omega
    · simp

private theorem fiber_count (m : ℕ) (q : Site) (i : ℕ)
    (hi : (i:ℤ) ≤ 6*(m:ℤ) + ∑ j, q j) :
    (((simplex m q).filter (fun x => residual q x = i)).card : ℝ) =
      ((i:ℝ)+1)*((i:ℝ)+2)/2 := by
  rw [fiber m q i hi, cut_count _ _ _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]
  push_cast
  ring

theorem simplex_count (m : ℕ) (q : Site) (h : 0 ≤ 6*(m:ℤ) + ∑ i, q i) :
    ((simplex m q).card : ℝ) = tetra (6*(m:ℝ) + ∑ i, (q i:ℝ)) := by
  let N := (6*(m:ℤ) + ∑ j, q j).toNat
  have hn : (N:ℤ) = 6*(m:ℤ) + ∑ j, q j := Int.toNat_of_nonneg h
  have hf : (↑(simplex m q) : Set Site).MapsTo (residual q) (↑(range (N+1))) := by
    intro x hx
    rw [mem_coe, mem4] at hx
    rw [mem_coe, mem_range]
    rw [sum4] at hn
    unfold residual
    omega
  let f := fun i : ℕ => (i:ℝ)*(i+1)*(i+2)/6
  have step (i : ℕ) (hi : i ∈ range (N+1)) :
      (((simplex m q).filter (fun x => residual q x = i)).card : ℝ) = f (i+1) - f i := by
    rw [mem_range] at hi
    rw [fiber_count _ _ _ (by omega)]
    dsimp [f]
    push_cast
    ring
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, sum_congr rfl step, sum_range_sub]
  have hn' : (N:ℝ) = 6*(m:ℝ) + ∑ i, (q i:ℝ) := by
    have hc := congrArg (Int.cast : ℤ → ℝ) hn
    push_cast at hc
    exact hc
  simp [f, tetra, hn']
  ring

/-- A single upper-bound violation changes just one coordinate lower bound. -/
theorem single_count {m : ℕ} {p q : Site} (hm : 100 ≤ m)
    (hp : Small m p) (hq : Small m q) (i : Fin 4) :
    (((simplex m q).filter (fun x => 3*(m:ℤ) + p i < x i)).card : ℝ) =
      tetra (3*(m:ℝ)+(∑ j, (q j:ℝ))-p i-q i-1) := by
  let q' : Site := fun j => if j = i then -(3*(m:ℤ) + p i + 1) else q j
  have hpi := hp.bounds i
  have hqi := hq.bounds i
  have eq : ((simplex m q).filter (fun x => 3*(m:ℤ) + p i < x i)) = simplex m q' := by
    ext x
    rw [mem_filter, mem_simplex, mem_simplex]
    constructor
    · rintro ⟨⟨he,hx⟩,h⟩
      refine ⟨he, fun j => ?_⟩
      by_cases hj : j = i
      · subst j; simp only [q', if_true]; omega
      · simpa [q', hj] using hx j
    · rintro ⟨he,hx⟩
      have hi := hx i
      simp only [q', if_true] at hi
      refine ⟨⟨he, fun j => ?_⟩, by omega⟩
      by_cases hj : j = i
      · subst j; omega
      · simpa [q', hj] using hx j
  have hs : 6*(m:ℤ) + (∑ j, q' j) = 3*(m:ℤ) + (∑ j, q j) - p i - q i - 1 := by
    rw [sum4, sum4]
    fin_cases i <;> simp [q'] <;> ring
  have hpos : 0 ≤ 6*(m:ℤ) + ∑ j, q' j := by
    rw [hs, sum4]
    have h0 := hq.bounds 0
    have h1 := hq.bounds 1
    have h2 := hq.bounds 2
    have h3 := hq.bounds 3
    omega
  rw [eq, simplex_count m q' hpos]
  have hr := congrArg (Int.cast : ℤ → ℝ) hs
  push_cast at hr
  rw [hr]

end FCC.Simplex

end SimplexPart
