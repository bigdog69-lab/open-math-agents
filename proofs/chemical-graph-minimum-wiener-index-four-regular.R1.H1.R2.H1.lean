import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2
-- Credit: @bigdog69-lab
/- For the degree-two profile, the important step is cross.
Count neighbours on opposite sides of a pair at distance at least
three. A collision costs excess in the radius-three ball, and each
such unit can affect at most three relevant targets. The bound at
the better of the two neighbours pays for at least n−45 additional
long pairs or units of excess distance, after allowing for collisions.

For the adjacent degree-three profile, count the four other neighbours.
If there are fewer than four distinct neighbours, the triangle forces
extra losses at both ends. See also Wangchaohong Ke, Zenodo
10.5281/zenodo.25626203, for earlier bounds and the order 46 result.
The radius-three and neighbour counts here work for the given degree
profiles without a global minimality assumption.
-/
namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

noncomputable def ball (G : SimpleGraph (Fin n)) (a : Fin n) (k : ℕ) :=
  univ.filter (fun x => G.dist a x ≤ k)
noncomputable def away (G : SimpleGraph (Fin n)) (a : Fin n) (k : ℕ) :=
  univ.filter (fun x => k < G.dist a x)
noncomputable def via (G : SimpleGraph (Fin n)) (a y : Fin n) :=
  (G.neighborFinset a).filter (fun s => 1 < G.dist a y ∧ G.dist s y ≤ 2)
noncomputable def excess (G : SimpleGraph (Fin n)) (a y : Fin n) :=
  (via G a y).card - 1

theorem first (hc : G.Connected) (h : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist z y + 1 = G.dist x y := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact False.elim (h rfl)
  | @cons _ b _ e p =>
    have he := dist_eq_one_iff_adj.mpr e
    have le := dist_le p
    have tr := hc.dist_triangle (u := x) (v := b) (w := y)
    rw [Walk.length_cons] at hp
    exact ⟨b,e,by omega⟩

theorem total (G : SimpleGraph (Fin n)) (a : Fin n) (k : ℕ) :
    (ball G a k).card + (away G a k).card = n := by
  simpa only [ball, away, not_le, card_univ, Fintype.card_fin] using
    card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun y => G.dist a y ≤ k)

theorem one (hc : G.Connected) (a : Fin n) :
    (ball G a 1).card = G.degree a + 1 := by
  have he : ball G a 1 = insert a (G.neighborFinset a) := by
    ext x
    simp only [ball,mem_filter,mem_univ,true_and,mem_insert,mem_neighborFinset,
      ← dist_eq_one_iff_adj]
    rw [eq_comm (a := x), ← hc.dist_eq_zero_iff]
    omega
  rw [he, card_insert_of_notMem, card_neighborFinset_eq_degree]
  simp

theorem flip (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f x y) =
      ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  have eq (x : Fin n) : G.neighborFinset x = univ.filter (G.Adj x) := by
    ext y
    simp
  simp_rw [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [G.adj_comm]

theorem edge_dist (hc : G.Connected) (h : G.Adj x y) (z : Fin n) :
    G.dist x z ≤ 1 + G.dist y z := by
  exact (hc.dist_triangle (u := x) (v := y) (w := z)).trans
    (by rw [dist_eq_one_iff_adj.mpr h])

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

/-- Beyond the first sphere, a branch via s has at most four sites
per available forward edge, counting both subsequent layers. -/
theorem branch (hc : Chemical G) (has : G.Adj a s) :
    (univ.filter (fun y => 1 < G.dist a y ∧ G.dist s y ≤ 2)).card ≤
      4 * (G.degree s - 1) := by
  let U := (G.neighborFinset s).erase a
  let C := fun z => (ball G z 1).erase s
  have incl : (univ.filter (fun y => 1 < G.dist a y ∧ G.dist s y ≤ 2)) ⊆
      U.biUnion C := by
    intro y hy
    obtain ⟨h1,h2⟩ := (mem_filter.mp hy).2
    have hs : s ≠ y := by
      intro eq
      rw [←eq,dist_eq_one_iff_adj.mpr has] at h1
      omega
    obtain ⟨z,hsz,hzy⟩ := first hc.1 hs
    have hza : z ≠ a := by
      intro eq
      rw [eq] at hzy
      omega
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨hza,(G.mem_neighborFinset _ _).mpr hsz⟩,
      mem_erase.mpr ⟨hs.symm,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩
  have per (z : Fin n) (hz : z ∈ U) : (C z).card ≤ 4 := by
    have hz' := (G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2
    have hm : s ∈ ball G z 1 := mem_filter.mpr
      ⟨mem_univ _, (dist_eq_one_iff_adj.mpr hz'.symm).le⟩
    unfold C
    rw [card_erase_of_mem hm,one hc.1]
    have := hc.2 z
    omega
  calc
    _ ≤ ∑ z ∈ U, (C z).card := (card_le_card incl).trans card_biUnion_le
    _ ≤ ∑ _ ∈ U, 4 := sum_le_sum per
    _ = _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      unfold U
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr has.symm),card_neighborFinset_eq_degree]

theorem how_many (hc : G.Connected) (a y : Fin n) :
    (if G.dist a y ≤ 3 then 1 else 0) + excess G a y =
      (if G.dist a y ≤ 1 then 1 else 0) + (via G a y).card := by
  by_cases h : G.dist a y ≤ 1
  · have he : via G a y = ∅ := by
      simp [via,not_lt.mpr h]
    unfold excess
    rw [he,card_empty]
    split_ifs <;> omega
  by_cases h3 : G.dist a y ≤ 3
  · have hne : a ≠ y := by rintro rfl; simp at h
    obtain ⟨s,ha,hs⟩ := first hc hne
    have hpos : 0 < (via G a y).card := card_pos.mpr ⟨s,mem_filter.mpr ⟨
      (G.mem_neighborFinset _ _).mpr ha,by omega,by omega⟩⟩
    unfold excess
    split_ifs; omega
  have he : via G a y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨ha,_,hsy⟩ := mem_filter.mp hs
    have := edge_dist hc ((G.mem_neighborFinset _ _).mp ha) y
    omega
  unfold excess
  rw [he,card_empty]
  split_ifs; omega

theorem three (hc : Chemical G) (a : Fin n) :
    (ball G a 3).card + (∑ y, excess G a y) ≤
    G.degree a + 1 + 4 * (∑ s ∈ G.neighborFinset a, (G.degree s - 1)) := by
  have h := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun y _ => how_many hc.1 a y)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter] at h
  change (ball G a 3).card + _ = (ball G a 1).card + _ at h
  rw [h,one hc.1]
  apply Nat.add_le_add_left
  simp only [via,card_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro s hs
  rw [← card_filter]
  exact branch hc ((G.mem_neighborFinset _ _).mp hs)

theorem cap (hc : Chemical G) (a : Fin n) :
    (ball G a 3).card ≤ 1 + 13 * G.degree a := by
  have h : (∑ s ∈ G.neighborFinset a, (G.degree s - 1)) ≤
      ∑ _ ∈ G.neighborFinset a, 3 := by
    apply sum_le_sum
    intro s _
    have := hc.2 s
    omega
  rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at h
  have := three hc a
  omega

theorem at_neighbor (hc : Chemical G) (hoa : G.Adj o a) :
    (ball G a 3).card + (∑ y, excess G a y) ≤
      G.degree a + 1 + 4 * ((G.degree o - 1) + (G.degree a - 1)*3) := by
  apply (three hc a).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hm := (G.mem_neighborFinset _ _).mpr hoa.symm
  rw [←add_sum_erase _ _ hm]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ ∈ (G.neighborFinset a).erase o, 3 := by
      apply sum_le_sum
      intro s _
      have := hc.2 s
      omega
    _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem hm,card_neighborFinset_eq_degree]

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

noncomputable def misses (G : SimpleGraph (Fin n)) (a t : Fin n) :=
  (G.neighborFinset a).filter (fun s => 3 < G.dist t s)
noncomputable def side (G : SimpleGraph (Fin n)) (o a : Fin n) :=
  univ.filter (fun t => G.dist o t ≤ 3 ∧ 3 ≤ G.dist a t)

/-- Nearby directions from a towards t have to pass through a neighbour y of t.
Multiple directions using the same y cost excess at y. -/
theorem cross (hc : Chemical G) (da : G.degree a = 4) (hat : 3 ≤ G.dist a t) :
    (misses G t a).card ≤
      (misses G a t).card + ∑ y ∈ G.neighborFinset t, excess G a y := by
  let reach := fun (u v : Fin n) =>
    (G.neighborFinset u).filter fun w => G.dist v w ≤ 3
  have account (u v : Fin n) : (reach u v).card + (misses G u v).card = G.degree u := by
    simpa only [reach,misses,not_le,card_neighborFinset_eq_degree] using
      card_filter_add_card_filter_not (s := G.neighborFinset u) (fun w => G.dist v w ≤ 3)
  have incl : reach a t ⊆ (G.neighborFinset t).biUnion (via G a) := by
    intro s hs
    obtain ⟨has,hts⟩ := mem_filter.mp hs
    have e := (G.mem_neighborFinset _ _).mp has
    have hne : t ≠ s := by
      rintro rfl
      rw [dist_eq_one_iff_adj.mpr e] at hat
      omega
    obtain ⟨y,hy,h⟩ := first hc.1 hne
    have h1 := edge_dist hc.1 hy a
    rw [dist_comm (u := t),dist_comm (u := y)] at h1
    exact mem_biUnion.mpr ⟨y,(G.mem_neighborFinset _ _).mpr hy,
      mem_filter.mpr ⟨has,by omega,by rw [dist_comm];omega⟩⟩
  have count : (reach a t).card ≤ (reach t a).card +
      ∑ y ∈ G.neighborFinset t, excess G a y := by
    apply ((card_le_card incl).trans card_biUnion_le).trans
    unfold reach
    rw [card_filter,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have h := how_many hc.1 a y
    omega
  have q := account t a
  have u := account a t
  have := hc.2 t
  omega

theorem pay (hc : Chemical G) (o a y : Fin n) :
    ((G.neighborFinset y).filter (fun t => t ∈ side G o a)).card * excess G a y ≤
      3 * excess G a y := by
  by_cases e : excess G a y = 0
  · simp [e]
  have he : 0 < (via G a y).card := by unfold excess at e; omega
  obtain ⟨s,hs⟩ := card_pos.mp he
  obtain ⟨has,h1,h2⟩ := mem_filter.mp hs
  have h3 := edge_dist hc.1 ((G.mem_neighborFinset _ _).mp has) y
  have hya : y ≠ a := by rintro rfl; simp at h1
  obtain ⟨z,hyz,hz⟩ := first hc.1 hya
  rw [dist_comm (u := z), dist_comm (u := y)] at hz
  apply Nat.mul_le_mul_right
  have sub : (G.neighborFinset y).filter (fun t => t ∈ side G o a) ⊆
      (G.neighborFinset y).erase z := by
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    have hat := (mem_filter.mp hs).2.2
    apply mem_erase.mpr
    exact ⟨by rintro rfl; omega,ht⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hyz),card_neighborFinset_eq_degree]
  have := hc.2 y
  omega

theorem sum_side (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ t ∈ U, ∑ y ∈ G.neighborFinset t, f t y) =
      ∑ y, ∑ t ∈ (G.neighborFinset y).filter (· ∈ U), f t y := by
  have h := flip G (fun t y => if t ∈ U then f t y else 0)
  simpa only [sum_filter, ← ite_sum_zero, ← sum_filter, filter_mem_eq_inter,
    univ_inter] using h

theorem crossing (hc : Chemical G) (da : G.degree a = 4) (ho : G.Adj o a) :
    (away G a 3).card ≤ (away G o 4).card +
      (∑ t ∈ side G o a, (misses G a t).card) + 3 * ∑ y, excess G a y := by
  let U := side G o a
  have low : (away G a 3).card ≤ (away G o 4).card +
      ∑ t ∈ U, (misses G t a).card := by
    have incl : away G a 3 ⊆ away G o 4 ∪ U.biUnion (fun t => misses G t a) := by
      intro y hy
      have hay := (mem_filter.mp hy).2
      by_cases h : 4 < G.dist o y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hyo : y ≠ o := by
        rintro rfl
        rw [dist_eq_one_iff_adj.mpr ho.symm] at hay
        omega
      obtain ⟨t,he,ht⟩ := first hc.1 hyo
      have ha := edge_dist hc.1 he a
      rw [dist_comm (u := y),dist_comm (u := t)] at ha
      rw [dist_comm (u := t),dist_comm (u := y)] at ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hay⟩⟩)
    exact (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have mid := sum_le_sum (s := U) (fun t ht => cross hc da (mem_filter.mp ht).2.2)
  rw [sum_add_distrib] at mid
  have high : (∑ t ∈ U, ∑ y ∈ G.neighborFinset t, excess G a y) ≤ 3 * ∑ y, excess G a y := by
    rw [sum_side G U (fun _ y => excess G a y),mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [sum_const,smul_eq_mul]
    exact pay hc o a y
  change (away G a 3).card ≤ (away G o 4).card + (∑ t ∈ U, (misses G a t).card) + _
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

/-- Charge a pair in one direction only. -/
theorem twice (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin n → Finset (Fin n))
    (ok : ∀ i j, j ∈ f i → k < G.dist i j ∧ i ∉ f j) :
    2 * (∑ i, (f i).card) ≤ ∑ i, (away G i k).card := by
  let c := fun i j => if j ∈ f i then 1 else 0
  have ev (i : Fin n) : (f i).card = ∑ j, c i j := by
    unfold c
    rw [← card_filter]
    simp
  have eq : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := sum_comm
  simp_rw [ev]
  rw [two_mul]
  nth_rw 2 [←eq]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold away
  rw [← sum_add_distrib,card_filter]
  refine sum_le_sum fun j _ => ?_
  unfold c
  by_cases h : j ∈ f i
  · obtain ⟨ha,hb⟩ := ok i j h
    simp [ha,hb,h]
  by_cases h' : i ∈ f j
  · obtain ⟨ha,_⟩ := ok j i h'
    rw [dist_comm] at ha
    simp [ha,h',h]
  simp [h,h']

theorem pile (G : SimpleGraph (Fin n)) (k : ℕ) (A : Finset (Fin n))
    (hA : ∀ i ∈ A, ∀ j ∈ A, G.dist i j ≤ k) :
    2 * (∑ i ∈ A, (away G i k).card) ≤ ∑ i, (away G i k).card := by
  let f := fun i => if i ∈ A then away G i k else ∅
  have ok : ∀ i j, j ∈ f i → k < G.dist i j ∧ i ∉ f j := by
    intro i j hij
    unfold f at *
    split at hij
    · rename_i hi
      have hd := (mem_filter.mp hij).2
      have hj : j ∉ A := fun hj => (not_lt_of_ge (hA i hi j hj)) hd
      exact ⟨hd,by simp [hj]⟩
    · simp at hij
  simpa only [f, apply_ite Finset.card,card_empty, ← sum_filter,filter_mem_eq_inter,
    univ_inter] using twice G k f ok

theorem more (G : SimpleGraph (Fin n)) (A U : Finset (Fin n)) (a : Fin n)
    (hA : ∀ i ∈ A, ∀ j ∈ A, G.dist i j ≤ 3)
    (sep : ∀ i ∈ U, i ∉ A)
    (hn : ∀ i ∈ U, ¬ G.Adj a i)
    (hx : ∀ i ∈ U, ∀ j ∈ A, G.Adj a j → G.dist i j ≤ 3) :
    2 * ((∑ i ∈ A, (away G i 3).card) + ∑ i ∈ U, (misses G a i).card) ≤
      ∑ i, (away G i 3).card := by
  let f := fun i => if i ∈ A then away G i 3 else if i ∈ U then misses G a i else ∅
  have close (i : Fin n) (hi : i ∈ U) (j : Fin n) (hj : j ∈ misses G a i) :
      3 < G.dist i j ∧ G.Adj a j ∧ j ∉ A ∧ j ∉ U := by
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    have he := (G.mem_neighborFinset _ _).mp hj
    exact ⟨hd,he, fun hm => (not_lt_of_ge (hx i hi j hm he)) hd,fun hu => hn j hu he⟩
  have ok : ∀ i j, j ∈ f i → 3 < G.dist i j ∧ i ∉ f j := by
    intro i j hij
    unfold f at *
    split at hij
    · rename_i hi
      have hd := (mem_filter.mp hij).2
      have hj : j ∉ A := fun hj => (not_lt_of_ge (hA i hi j hj)) hd
      refine ⟨hd,?_⟩
      rw [if_neg hj]
      split
      · rename_i hu
        exact fun hm => (close j hu i hm).2.2.1 hi
      · simp
    · split at hij
      · rename_i hi
        obtain ⟨hd,_,hj,hj'⟩ := close i hi j hij
        exact ⟨hd,by simp [hj,hj']⟩
      · simp at hij
  have eq : (∑ i, (f i).card) =
      (∑ i ∈ A, (away G i 3).card) + ∑ i ∈ U, (misses G a i).card := by
    have per (i : Fin n) : (f i).card =
        (if i ∈ A then (away G i 3).card else 0) +
        (if i ∈ U then (misses G a i).card else 0) := by
      by_cases hu : i ∈ U
      · simp [f,hu,sep i hu]
      by_cases ha : i ∈ A <;> simp [f,hu,ha]
    simp_rw [per]
    rw [sum_add_distrib,←sum_filter,←sum_filter]
    simp
  rw [←eq]
  exact twice G 3 f ok

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem choose_sides (ho : G.degree o = 2) :
    ∃ a b : Fin n, a ≠ b ∧ G.Adj o a ∧ G.Adj o b ∧
      (∀ s, G.Adj o s → s = a ∨ s = b) ∧
      (ball G b 3).card ≤ (ball G a 3).card := by
  have he : (G.neighborFinset o).card = 2 := by rw [card_neighborFinset_eq_degree,ho]
  obtain ⟨a,b,hab,eq⟩ := card_eq_two.mp he
  have hf (s) : G.Adj o s ↔ s = a ∨ s = b := by
    rw [← G.mem_neighborFinset,eq,mem_insert,mem_singleton]
  have ha := (hf a).mpr (.inl rfl)
  have hb := (hf b).mpr (.inr rfl)
  rcases le_total (ball G b 3).card (ball G a 3).card with h|h
  · exact ⟨a,b,hab,ha,hb,fun s => (hf s).mp,h⟩
  · exact ⟨b,a,hab.symm,hb,ha,fun s hs => ((hf s).mp hs).symm,h⟩

theorem additional (hc : G.Connected) (hab : a ≠ b) (ha : G.Adj o a)
    (hb : G.Adj o b) (ho : ∀ z, G.Adj o z → z = a ∨ z = b) :
    2 * ((away G o 3).card + ((away G a 3).card + (away G b 3).card) +
          ∑ i ∈ side G o a, (misses G a i).card) ≤ ∑ i, (away G i 3).card := by
  let A : Finset (Fin n) := {o,a,b}
  have near (i : Fin n) (hi : i ∈ A) : G.dist o i ≤ 1 := by
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simp
    · exact (dist_eq_one_iff_adj.mpr ha).le
    · exact (dist_eq_one_iff_adj.mpr hb).le
  have close (i) (hi : i ∈ A) (j) (hj : j ∈ A) : G.dist i j ≤ 2 := by
    have ht := hc.dist_triangle (u := i) (v := o) (w := j)
    rw [dist_comm (u := i) (v := o)] at ht
    have h1 := near i hi
    have h2 := near j hj
    omega
  have sep (i) (hi : i ∈ side G o a) : i ∉ A := by
    intro ht
    have := close a (by simp [A]) i ht
    have := (mem_filter.mp hi).2.2
    omega
  have hn (i) (hi : i ∈ side G o a) : ¬ G.Adj a i := by
    intro h
    have hx := (mem_filter.mp hi).2.2
    rw [dist_eq_one_iff_adj.mpr h] at hx
    omega
  have hx (i) (hi : i ∈ side G o a) (j) (hj : j ∈ A) (hadj : G.Adj a j) :
      G.dist i j ≤ 3 := by
    obtain ⟨hoi,hai⟩ := (mem_filter.mp hi).2
    rw [dist_comm]
    simp only [A,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact hoi
    · exact (hadj.ne rfl).elim
    · have hne : o ≠ i := by
        intro h
        exact sep i hi (by rw [←h];simp [A])
      obtain ⟨z,hz,hd⟩ := first hc hne
      rcases ho z hz with rfl|rfl <;> omega
  have res := more G A (side G o a) a
    (fun i hi j hj => (close i hi j hj).trans (by decide)) sep hn hx
  have no : o ∉ ({a,b} : Finset (Fin n)) := by simp [ha.ne,hb.ne]
  unfold A at res
  rw [sum_insert no,sum_insert (by simpa using hab : a ∉ ({b} : Finset (Fin n))),sum_singleton] at res
  exact res

theorem one_far (hc : Chemical G) (ho : G.degree o = 2)
    (hr : ∀ w, w ≠ o → G.degree w = 4) :
    2 * (n - 27 + 3 * (n - 45)) ≤
      (∑ i, (away G i 3).card) + ∑ i, (away G i 4).card := by
  obtain ⟨a,b,hab,ha,hb,hh,ord⟩ := choose_sides ho
  have da := hr a ha.ne.symm
  have db := hr b hb.ne.symm
  have h1 := at_neighbor hc ha
  have h0 := cap hc o
  have ht := total G o 3
  have hta := total G a 3
  have htb := total G b 3
  have h2 := crossing hc da ha
  have h3 := additional hc.1 hab ha hb hh
  have h4 := pile G 4 {o} (by
    intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    simp)
  rw [sum_singleton] at h4
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

noncomputable def far (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  ∑ i, (away G i k).card
noncomputable def cost (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ i, ∑ j, G.dist i j

theorem layers (hc : G.Connected) (x : Fin n) :
    2*n + (away G x 2).card + (away G x 3).card + (away G x 4).card ≤
      (∑ y, G.dist x y) + (G.degree x + 1) + 1 := by
  have aux (y : Fin n) :
      2 + (if 2 < G.dist x y then 1 else 0) + (if 3 < G.dist x y then 1 else 0) +
      (if 4 < G.dist x y then 1 else 0) ≤
      G.dist x y + (if G.dist x y ≤ 1 then 1 else 0) + (if x = y then 1 else 0) := by
    have hxy := hc.dist_eq_zero_iff (u := x) (v := y)
    split_ifs <;> omega
  have h := sum_le_sum (s := univ) fun y _ => aux y
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ←card_filter] at h
  have eq : (univ.filter (fun y => x = y)).card = 1 := by
    have he : univ.filter (fun y => x = y) = ({x} : Finset (Fin n)) := by ext y; simp [eq_comm]
    rw [he,card_singleton]
  rw [eq,mul_comm n] at h
  rw [←one hc x]
  exact h

theorem lower (hc : G.Connected) (deg : (∑ i, G.degree i) + 2 = 4*n) :
    2*n*n + 2 + far G 2 + far G 3 + far G 4 ≤ cost G + 6*n := by
  have h := sum_le_sum (s := univ) fun i _ => layers hc i
  simp only [sum_add_distrib, sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at h
  rw [mul_comm n (2*n)] at h
  unfold cost far
  omega

theorem second (hc : G.Connected) (x : Fin n) :
    (ball G x 2).card ≤ 1 + ∑ s ∈ G.neighborFinset x, G.degree s := by
  let C := fun s => (ball G s 1).erase x
  have incl : ball G x 2 ⊆ insert x ((G.neighborFinset x).biUnion C) := by
    intro y hy
    by_cases hxy : x = y
    · exact mem_insert.mpr (.inl hxy.symm)
    obtain ⟨s,hs,h⟩ := first hc hxy
    have hd := (mem_filter.mp hy).2
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨s,(G.mem_neighborFinset _ _).mpr hs,
      mem_erase.mpr ⟨Ne.symm hxy,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩))
  have he (s : Fin n) (hs : s ∈ G.neighborFinset x) : (C s).card = G.degree s := by
    have hm : x ∈ ball G s 1 := mem_filter.mpr ⟨mem_univ _,
      (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hs).symm).le⟩
    unfold C
    rw [card_erase_of_mem hm,one hc]
    omega
  rw [add_comm 1,← sum_congr rfl he]
  exact (card_le_card incl).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_biUnion_le _))

theorem second_adj (hc : Chemical G) (ha : G.Adj x y) :
    (ball G x 2).card ≤ 1 + (G.degree y + (G.degree x - 1) * 4) := by
  apply (second hc.1 x).trans
  apply Nat.add_le_add_left
  have hm := (G.mem_neighborFinset _ _).mpr ha
  rw [←add_sum_erase _ _ hm]
  apply Nat.add_le_add_left
  have h := sum_le_sum (s := (G.neighborFinset x).erase y) (fun i _ => hc.2 i)
  rwa [sum_const, smul_eq_mul, card_erase_of_mem hm,card_neighborFinset_eq_degree] at h

theorem first_cost (hc : G.Connected) (deg : (∑ i, G.degree i) + 2 = 4*n)
    (k : ℕ) (sq : (∑ i, G.degree i * G.degree i) + k = 16*n) :
    3*n*n + (2 + k) + far G 3 + far G 4 ≤ cost G + 23*n := by
  have h := sum_le_sum (s := univ) fun i _ => second hc i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    flip G (fun _ y => G.degree y)] at h
  simp only [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at h
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => total G i 2)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at ht
  have lo := lower hc deg
  rw [Nat.mul_assoc] at lo ⊢
  unfold far at lo ⊢
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

/-- A breadth-first upper count. A step returning to the first layer
has no capacity. A step to the second layer pays the actual degree. -/
noncomputable def weight (G : SimpleGraph (Fin n)) (x z : Fin n) :=
  if G.dist x z = 2 then G.degree z else 0
noncomputable def budget (G : SimpleGraph (Fin n)) (x s : Fin n) :=
  ∑ z ∈ (G.neighborFinset s).erase x, weight G x z

theorem depth (hc : G.Connected) (x : Fin n) :
    (ball G x 3).card ≤ G.degree x + 1 + ∑ s ∈ G.neighborFinset x, budget G x s := by
  let P := fun s z => if G.dist x z = 2 then (ball G z 1).erase s else ∅
  let C := fun s => ((G.neighborFinset s).erase x).biUnion (P s)
  have sub : ball G x 3 ⊆ ball G x 1 ∪ (G.neighborFinset x).biUnion C := by
    intro y hy
    have d := (mem_filter.mp hy).2
    by_cases hxy : G.dist x y ≤ 1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hxy⟩)
    have hne : x ≠ y := by rintro rfl; simp at hxy
    obtain ⟨s,hs,hsy⟩ := first hc hne
    have hy : s ≠ y := by rintro rfl; rw [dist_self] at hsy;omega
    obtain ⟨z,hz,hzy⟩ := first hc hy
    have d2 : G.dist x z = 2 := by
      have h1 := edge_dist hc hs z
      have h2 := hc.dist_triangle (u := x) (v := z) (w := y)
      rw [dist_eq_one_iff_adj.mpr hz] at h1
      omega
    have hzx : z ≠ x := by rintro rfl; simp at d2
    refine mem_union_right _ (mem_biUnion.mpr ⟨s,(G.mem_neighborFinset _ _).mpr hs,
      mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨hzx,(G.mem_neighborFinset _ _).mpr hz⟩,?_⟩⟩)
    unfold P
    rw [if_pos d2]
    exact mem_erase.mpr ⟨hy.symm,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  rw [one hc]
  refine Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum ?_)) _
  intro s _
  unfold C budget
  apply card_biUnion_le.trans
  refine sum_le_sum fun z hz => ?_
  have he := (G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2
  unfold P weight
  split
  · have hm : s ∈ ball G z 1 :=
      mem_filter.mpr ⟨mem_univ _,(dist_eq_one_iff_adj.mpr he.symm).le⟩
    rw [card_erase_of_mem hm,one hc]
    omega
  · simp

theorem limit (hc : Chemical G) (h : G.Adj x s) :
    budget G x s ≤ (G.degree s - 1)*4 := by
  have bound (z : Fin n) : weight G x z ≤ 4 := by
    unfold weight
    split
    · exact hc.2 z
    · decide
  have c := sum_le_sum (s := (G.neighborFinset s).erase x) fun z _ => bound z
  rw [sum_const,smul_eq_mul,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm),
    card_neighborFinset_eq_degree] at c
  exact c

theorem limit_at (hc : Chemical G) (h : G.Adj x s) (g : G.Adj s z) (ne : z ≠ x) :
    budget G x s ≤ weight G x z + (G.degree s - 2)*4 := by
  have hz := mem_erase.mpr ⟨ne,(G.mem_neighborFinset _ _).mpr g⟩
  unfold budget
  rw [←add_sum_erase _ _ hz]
  apply Nat.add_le_add_left
  have c : (∑ i ∈ ((G.neighborFinset s).erase x).erase z, weight G x i) ≤
      ∑ _ ∈ ((G.neighborFinset s).erase x).erase z, 4 := by
    apply sum_le_sum
    intro i _
    unfold weight
    split
    · exact hc.2 i
    · decide
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,
    card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm),card_neighborFinset_eq_degree] at c
  exact c

theorem budget_rows (hc : Chemical G) (h : G.Adj x s) :
    (ball G x 3).card ≤ G.degree x + 1 + (budget G x s + (G.degree x-1)*12) := by
  apply (depth hc.1 x).trans
  apply Nat.add_le_add_left
  have hm := (G.mem_neighborFinset _ _).mpr h
  rw [←add_sum_erase _ _ hm]
  apply Nat.add_le_add_left
  have c : (∑ z ∈ (G.neighborFinset x).erase s, budget G x z) ≤
      ∑ _ ∈ (G.neighborFinset x).erase s, 12 := by
    refine sum_le_sum fun z hz => ?_
    have h' := limit hc ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2)
    have := hc.2 z
    omega
  rwa [sum_const,smul_eq_mul,card_erase_of_mem hm,card_neighborFinset_eq_degree] at c

theorem stem (hc : Chemical G) (h : G.Adj x a) (g : G.Adj a b)
    (da : G.degree a = 3) (db : G.degree b = 3) (ne : b ≠ x) :
    (ball G x 3).card ≤ 48 := by
  have c := budget_rows hc h
  have w := limit_at hc h g ne
  have hb : weight G x b ≤ 3 := by unfold weight;split <;>omega
  have := hc.2 x
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem triangle (hc : Chemical G) (h : G.Adj a b) (ha : G.degree a = 3)
    (hb : G.degree b = 3) (hx : G.Adj a x) (hy : G.Adj b x) :
    (ball G a 3).card ≤ 28 := by
  have hm := (G.mem_neighborFinset _ _).mpr h
  have he := mem_erase.mpr ⟨hy.ne.symm,(G.mem_neighborFinset _ _).mpr hx⟩
  have c := depth hc.1 a
  rw [←add_sum_erase _ _ hm,←add_sum_erase _ _ he] at c
  have x1 := limit_at hc h hy hx.ne.symm
  have x2 := limit_at hc hx hy.symm h.ne.symm
  have dx := hc.2 x
  have e (v) (hv : G.Adj a v) : weight G a v = 0 := by
    unfold weight
    rw [dist_eq_one_iff_adj.mpr hv]
    simp
  rw [e x hx] at x1
  rw [e b h] at x2
  have bound : (∑ z ∈ ((G.neighborFinset a).erase b).erase x, budget G a z) ≤
      ∑ _ ∈ ((G.neighborFinset a).erase b).erase x, 12 := by
    refine sum_le_sum fun z hz => ?_
    have h' := limit hc ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hz).2).2)
    have := hc.2 z
    omega
  rw [sum_const,smul_eq_mul,card_erase_of_mem he,card_erase_of_mem hm,
    card_neighborFinset_eq_degree] at bound
  omega

theorem global_far (hc : Chemical G) :
    n * (n - 53) ≤ far G 3 := by
  have f (x : Fin n) : n - 53 ≤ (away G x 3).card := by
    have := cap hc x
    have := hc.2 x
    have := total G x 3
    omega
  have lo := sum_le_sum (s := univ) fun x _ => f x
  rwa [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at lo

theorem group_count (hc : Chemical G) (h : G.Adj a b) (ha : G.degree a = 3)
    (hb : G.degree b = 3) :
    let D := G.neighborFinset a ∪ G.neighborFinset b
    2 * ((away G a 3).card + (away G b 3).card + (D.card - 2)*(n-48)) ≤ far G 3 := by
  intro D
  have ha' : a ∈ D := mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm)
  have hb' : b ∈ D.erase a := mem_erase.mpr
    ⟨h.ne.symm,mem_union_left _ ((G.mem_neighborFinset _ _).mpr h)⟩
  have near (x) (hx : x ∈ D) : G.Adj x a ∨ G.Adj x b :=
    (mem_union.mp hx).imp (fun u => ((G.mem_neighborFinset _ _).mp u).symm)
      (fun u => ((G.mem_neighborFinset _ _).mp u).symm)
  have close (x) (hx : x ∈ D) (y) (hy : y ∈ D) : G.dist x y ≤ 3 := by
    have aux (i j : Fin n) (hij : G.Adj i j) (hxi : G.Adj x i)
        (hy' : G.Adj y i ∨ G.Adj y j) : G.dist x y ≤ 3 := by
      have tx := edge_dist hc.1 hxi y
      have tij := edge_dist hc.1 hij y
      rcases hy' with hi|hj
      · rw [dist_eq_one_iff_adj.mpr hi.symm] at tx; omega
      · rw [dist_eq_one_iff_adj.mpr hj.symm] at tij;omega
    exact (near x hx).elim
      (fun dx => aux a b h dx (near y hy)) (fun dx => aux b a h.symm dx (near y hy).symm)
  have bound := pile G 3 D close
  rw [←add_sum_erase _ _ ha',←add_sum_erase _ _ hb'] at bound
  have pt (x : Fin n) (hx : x ∈ (D.erase a).erase b) :
      n - 48 ≤ (away G x 3).card := by
    obtain ⟨xb,hx⟩ := mem_erase.mp hx
    obtain ⟨xa,hx⟩ := mem_erase.mp hx
    have hw := total G x 3
    rcases near x hx with ya | yb
    · have := stem hc ya h ha hb xb.symm
      omega
    · have := stem hc yb h.symm hb ha xa.symm
      omega
  have rest := sum_le_sum pt
  rw [sum_const,smul_eq_mul,card_erase_of_mem hb',card_erase_of_mem ha'] at rest
  change (D.card-2)*(n-48) ≤ _ at rest
  unfold far
  omega


theorem four_stems (hc : Chemical G) (h : G.Adj a b) (ha : G.degree a = 3)
    (hb : G.degree b = 3) :
    2 * (2*(n-36)+4*(n-48)) ≤ far G 3 := by
  by_cases hn : 56 ≤ n
  · apply le_trans _ (global_far hc)
    have hv := Nat.mul_le_mul_right (n - 53) hn
    omega
  let D := G.neighborFinset a ∪ G.neighborFinset b
  have base : 2 * ((away G a 3).card + (away G b 3).card +
      (D.card - 2)*(n-48)) ≤ far G 3 := group_count hc h ha hb
  have hta := total G a 3
  have htb := total G b 3
  have da := at_neighbor hc h
  have db := at_neighbor hc h.symm
  by_cases common : ∃ x, G.Adj a x ∧ G.Adj b x
  · obtain ⟨x,hx,hy⟩ := common
    have low := triangle hc h ha hb hx hy
    have low' := triangle hc h.symm hb ha hy hx
    have sub : insert a (G.neighborFinset a) ⊆ D := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm)
      · exact mem_union_left _ hi
    have c := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,ha] at c
    have := Nat.mul_le_mul_right (n-48) (show 2 ≤ D.card-2 by omega)
    omega
  · have disj : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      apply Finset.disjoint_left.mpr
      exact fun x hx hy => common ⟨x,(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hy⟩
    have hd : D.card = 6 := by
      unfold D
      rw [card_union_of_disjoint disj,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,ha,hb]
    rw [hd] at base
    omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem sum_deg (hc : Chemical G) (hd : (∑ v, (4 - G.degree v)) = 2) :
    (∑ v, G.degree v) + 2 = 4*n := by
  have line (i) : G.degree i + (4 - G.degree i) = 4 := Nat.add_sub_of_le (hc.2 i)
  have h := sum_congr (s₁ := univ) rfl fun i _ => line i
  rw [sum_add_distrib,hd,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm n] at h
  exact h

theorem single_sq (ho : G.degree o = 2) (hr : ∀ w, w ≠ o → G.degree w = 4) :
    (∑ i, G.degree i * G.degree i) + 12 = 16*n := by
  have line (i) : G.degree i * G.degree i + (if o = i then 12 else 0) = 16 := by
    by_cases e : o = i
    · subst i; rw [ho];norm_num
    rw [hr i (Ne.symm e),if_neg e]
  have h := sum_congr (s₁ := univ) rfl fun i _ => line i
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,mul_comm n] using h

theorem pair_sq (hab : G.Adj a b) (ha : G.degree a = 3) (hb : G.degree b = 3)
    (hr : ∀ w, w ≠ a → w ≠ b → G.degree w = 4) :
    (∑ i, G.degree i * G.degree i) + 14 = 16*n := by
  have line (i) : G.degree i * G.degree i + (if a = i then 7 else 0)
      + (if b = i then 7 else 0) = 16 := by
    by_cases e : a = i
    · subst i; simp [ha,hab.ne.symm]
    by_cases f : b = i
    · subst i; simp [hb,hab.ne]
    rw [hr i (Ne.symm e) (Ne.symm f),if_neg e,if_neg f]
  have h := sum_congr (s₁ := univ) rfl fun i _ => line i
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,mul_comm n,Nat.add_assoc] using h

theorem small_far (hc : Chemical G) (ha : G.degree a + G.degree b = 6)
    (hab : G.Adj a b) : 2 * (2*n - 24) ≤ far G 2 := by
  have sum := pile G 2 {a,b} (by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    have d := dist_eq_one_iff_adj.mpr hab
    have d' := dist_eq_one_iff_adj.mpr hab.symm
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all only [dist_self] <;> omega)
  rw [sum_pair hab.ne] at sum
  have sa := second_adj hc hab
  have sb := second_adj hc hab.symm
  have la := hc.2 a
  have lb := hc.2 b
  have ta := total G a 2
  have tb := total G b 2
  unfold far
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

def singleBound (n : ℕ) : ℕ := n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45)
def pairBound (n : ℕ) : ℕ := n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48)
def smallBound (n : ℕ) : ℕ := n*(n-3)+1+(2*n-24)

theorem algebra (hn : 18 ≤ n) :
    n*(3*n-23) + 23*n = 3*n*n := by
  have h := Nat.sub_add_cancel (show 23 ≤ 3*n by omega)
  calc
    _ = n*((3*n-23)+23) := by ring
    _ = _ := by rw [h]; ring

theorem small (hn : 5 ≤ n) (hc : Chemical G) (hd : (∑ i, G.degree i) + 2 = 4*n)
    (hs : G.degree a + G.degree b = 6) (hab : G.Adj a b) :
    smallBound n ≤ wiener G := by
  have lo := lower hc.1 hd
  have hs := small_far hc hs hab
  have eq : 2*(n*(n-3)) + 6*n = 2*n*n := by
    have t := Nat.sub_add_cancel (show 3 ≤ n by omega)
    calc
      _ = 2*n*((n-3)+3) := by ring
      _ = _ := by rw [t]
  change smallBound n ≤ cost G / 2
  unfold smallBound
  omega

theorem single (hn : 18 ≤ n) (hc : Chemical G) (hd : (∑ i, G.degree i) + 2 = 4*n)
    (ho : G.degree o = 2) (hr : ∀ w, w ≠ o → G.degree w = 4) :
    singleBound n ≤ wiener G := by
  have lo := first_cost hc.1 hd 12 (single_sq ho hr)
  have long : 2*(n-27+3*(n-45)) ≤ far G 3 + far G 4 := one_far hc ho hr
  have eq := algebra hn
  change singleBound n ≤ cost G / 2
  unfold singleBound
  omega

theorem pair (hn : 18 ≤ n) (hc : Chemical G) (hd : (∑ i, G.degree i) + 2 = 4*n)
    (ha : G.degree a = 3) (hb : G.degree b = 3) (hab : G.Adj a b)
    (hr : ∀ w, w ≠ a → w ≠ b → G.degree w = 4) :
    pairBound n ≤ wiener G := by
  have lo := first_cost hc.1 hd 14 (pair_sq hab ha hb hr)
  have long := four_stems hc hab ha hb
  have eq := algebra hn
  change pairBound n ≤ cost G / 2
  unfold pairBound
  omega

end Shells


namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem classify (hc : Chemical G)
    (cl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hd : (∑ i, (4 - G.degree i)) = 2) :
    (∃ o, G.degree o = 2 ∧ ∀ w, w ≠ o → G.degree w = 4) ∨
    (∃ a b, G.Adj a b ∧ G.degree a = 3 ∧ G.degree b = 3 ∧
      ∀ w, w ≠ a → w ≠ b → G.degree w = 4) := by
  let d := fun i => 4 - G.degree i
  have pos (S : Finset (Fin n)) (h : 0 < ∑ i ∈ S, d i) : ∃ i ∈ S, 0 < d i := by
    by_contra! he
    have := sum_eq_zero (s := S) (f := d) fun i hi => Nat.eq_zero_of_le_zero (he i hi)
    omega
  have zero (S : Finset (Fin n)) (h : (∑ i ∈ S, d i) = 0) (i) (hi : i ∈ S) :
      G.degree i = 4 := by
    have b := (single_le_sum (f := d) (fun j _ => Nat.zero_le (d j)) hi).trans h.le
    unfold d at b
    have := hc.2 i
    omega
  change (∑ i, d i) = 2 at hd
  obtain ⟨a,ha,pa⟩ := pos univ (by omega)
  rw [←add_sum_erase _ _ ha] at hd
  by_cases h : (∑ i ∈ univ.erase a, d i) = 0
  · refine .inl ⟨a,?_,fun w hw => zero _ h w (mem_erase.mpr ⟨hw,mem_univ _⟩)⟩
    have e : d a = 2 := by omega
    unfold d at e
    omega
  obtain ⟨b,hb,pb⟩ := pos (univ.erase a) (by omega)
  rw [←add_sum_erase _ _ hb] at hd
  have rest : (∑ i ∈ (univ.erase a).erase b, d i) = 0 := by omega
  have da : d a = 1 := by omega
  have db : d b = 1 := by omega
  unfold d at da db
  refine .inr ⟨a,b,cl a b (by omega) (by omega) (mem_erase.mp hb).1.symm,by omega,
    by omega,?_⟩
  exact fun w wa wb => zero _ rest w (mem_erase.mpr ⟨wb,mem_erase.mpr ⟨wa,mem_univ _⟩⟩)

end Shells

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
theorem OMA.solution : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2.H1 := by
  classical
  intro n hn G hc cl hd
  have deg := Shells.sum_deg hc hd
  rcases Shells.classify hc cl hd with ⟨o,ho,hr⟩|⟨a,b,e,da,db,hr⟩
  · refine .inl ⟨⟨o,ho,hr⟩,?_⟩
    split
    · obtain ⟨a,b,_,ha,_⟩ := Shells.choose_sides ho
      exact Shells.small hn hc deg (by rw [ho,hr a ha.ne.symm]) ha
    · exact Shells.single (by omega) hc deg ho hr
  · refine .inr ⟨⟨a,b,e,da,db,hr⟩,?_⟩
    split
    · exact Shells.small hn hc deg (by rw [da,db]) e
    · exact Shells.pair (by omega) hc deg da db e hr
