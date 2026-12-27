import OMAStatements.S_fcc_clusters_have_most_contacts_large_n
import Mathlib

-- Credit: @bigdog69-lab
-- The geometric argument extends C. Strachan, arXiv:2609.31331, Theorem 3.

/-!
# Discarding sparse cuts in the contact graph

H1 glues two whole optimal packings, keeping their old contacts and gaining
at least three. Iterate from a block of size at least three. If all blocks
are smaller, a thirteen-site trial packing and one-point increments suffice.
The loss in any partition bound is at most the deficit in total contacts.
H2 compares with FCC only on the surviving class. In graph-theoretic terms,
these contact graphs admit three edge-disjoint spanning trees by the
Nash-Williams–Tutte theorem. Only the partition inequalities are used here.
-/

namespace OMA.R_fcc_clusters_have_most_contacts_large_n_R2
open OMA.S_fcc_clusters_have_most_contacts_large_n

/-- Whole-cluster version of the increment bound. -/
def H1 : Prop :=
  ∀ n m : ℕ, 3 ≤ n → 1 ≤ m → c n + c m + 3 ≤ c (n + m)

/-- Only packings with at least 3(k−1) contacts crossing each partition
into k nonempty blocks need to be tested in the FCC comparison. -/
def H2 : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : Fin n → Fin 3 → ℝ, Packing x →
    (∀ (k : ℕ) (g : Fin n → Fin k), Function.Surjective g →
      3 * (k-1) ≤ Set.ncard {p : Fin n × Fin n |
        p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2}) → contacts x ≤ cA n

-- Credit: @derek1403 for the attainment preliminaries in the original R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae00ac591069748c9f593e82a65214872f1a4dd3/reductions/fcc-clusters-have-most-contacts-large-n.R1.lean (via LTS Wiki)

lemma lattice_line_mem (k : ℕ) :
    (fun a : Fin 3 => if a = 0 then (2 * k : ℝ) / Real.sqrt 2 else 0) ∈ A := by
  refine ⟨fun a => if a = 0 then 2 * (k : ℤ) else 0, ?_, ?_⟩
  · refine ⟨(k : ℤ), by simp; ring⟩
  · intro a; fin_cases a <;> simp

lemma contacts_set_bddAbove (n : ℕ) :
    BddAbove {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨x, _, rfl⟩
  unfold contacts
  calc Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}
      ≤ (Set.univ : Set (Fin n × Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Nat.card (Fin n × Fin n) := Set.ncard_univ _
    _ = n * n := by simp [Nat.card_eq_fintype_card]

lemma cA_set_nonempty (n : ℕ) :
    {m | ∃ x : Fin n → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}.Nonempty := by
  let x : Fin n → Fin 3 → ℝ := fun i a => if a = 0 then (2 * i.val : ℝ) / Real.sqrt 2 else 0
  have hmem : ∀ i, x i ∈ A := fun i => lattice_line_mem i.val
  have hpack : Packing x := by
    intro i j hij
    unfold sqDist
    rw [Fin.sum_univ_three]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (1 : ℤ) ≤ ((i.val : ℤ) - (j.val : ℤ)) ^ 2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by omega
        nlinarith
      · have : (1 : ℤ) ≤ (i.val : ℤ) - j.val := by omega
        nlinarith
    have h1r : (1 : ℝ) ≤ ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by exact_mod_cast h1
    simp only [x, ↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have heq : ((2 * (i.val : ℝ)) / Real.sqrt 2 - (2 * (j.val : ℝ)) / Real.sqrt 2) ^ 2 =
        2 * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
      rw [← sub_div, div_pow, hsq2]; ring
    rw [heq]
    linarith
  exact ⟨contacts x, x, hmem, hpack, rfl⟩

lemma cA_le_c (n : ℕ) : cA n ≤ c n := by
  unfold cA c
  refine csSup_le (cA_set_nonempty n) ?_
  rintro m ⟨x, _, hpx, rfl⟩
  exact le_csSup (contacts_set_bddAbove n) ⟨x, hpx, rfl⟩


lemma contact_bound {n : ℕ} {x : Fin n → Fin 3 → ℝ} (h : Packing x) :
    contacts x ≤ c n := le_csSup (contacts_set_bddAbove n) ⟨x, h, rfl⟩

lemma attained (n : ℕ) : ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = c n := by
  obtain ⟨m,x,_,hx,he⟩ := cA_set_nonempty n
  exact Nat.sSup_mem (s := {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m})
    ⟨m,x,hx,he⟩ (contacts_set_bddAbove n)

open Finset

lemma sq_symm (x y : Fin 3 → ℝ) : sqDist x y = sqDist y x := by
  unfold sqDist
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma double_count {n : ℕ} (P : Fin n → Fin n → Prop) [DecidableRel P]
    (hs : ∀ i j, P i j → P j i) (hd : ∀ i, ¬P i i) :
    (∑ i, ∑ j, if P i j then (1:ℕ) else 0) =
      2 * Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ P p.1 p.2} := by
  have eq : (∑ i, ∑ j, if i < j ∧ P i j then (1:ℕ) else 0) =
      Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ P p.1 p.2} := by
    rw [← Fintype.sum_prod_type',Finset.sum_boole]
    have h : {p : Fin n × Fin n | p.1 < p.2 ∧ P p.1 p.2} =
        (↑(univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ P p.1 p.2)) : Set _) := by
      ext; simp
    rw [h,Set.ncard_coe_finset,Nat.cast_id]
  have point (i j : Fin n) : (if P i j then (1:ℕ) else 0) =
      (if i < j ∧ P i j then 1 else 0) + (if j < i ∧ P j i then 1 else 0) := by
    have e : P j i ↔ P i j := ⟨hs j i,hs i j⟩
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.not_gt]
    · subst j; simp [hd]
    · simp [h,h.not_gt,e]
  simp only [point,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => if j < i ∧ P j i then (1:ℕ) else 0),
    eq,two_mul]

lemma contact_mass {n : ℕ} (x : Fin n → Fin 3 → ℝ) :
    (∑ i, ∑ j, if sqDist (x i) (x j) = 1 then (1:ℕ) else 0) = 2 * contacts x :=
  double_count _ (fun _ _ h => (sq_symm _ _).trans h) (fun i => by simp [sqDist])


/- Center and the twelve nearest FCC sites. This supplies the slack
needed for partitions consisting entirely of singletons and pairs. -/
set_option maxHeartbeats 230000 in
lemma lower_by_trial {n : ℕ} (v : Fin n → Fin 3 → ℤ)
    (hp : ∀ i j, i ≠ j → 2 ≤ ∑ k, (v i k - v j k)^2)
    (hm : (∑ i, ∑ j, if (∑ k, (v i k - v j k)^2) = 2 then (1:ℕ) else 0) = 72) :
    36 ≤ c n := by
  let d := fun i j => ∑ k, (v i k - v j k)^2
  change ∀ i j, i ≠ j → 2 ≤ d i j at hp
  change (∑ i, ∑ j, if d i j = 2 then (1:ℕ) else 0) = 72 at hm
  let x := fun i k => (v i k : ℝ)/Real.sqrt 2
  have calcD (i j : Fin n) : sqDist (x i) (x j) = (d i j : ℝ)/2 := by
    unfold sqDist x d
    rw [Int.cast_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_div,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Int.cast_pow,Int.cast_sub]
  have hx : Packing x := by
    intro i j hij
    rw [calcD]
    have : (2:ℝ) ≤ d i j := by exact_mod_cast hp i j hij
    linarith
  have hc : 2 * contacts x = 72 := by
    rw [← contact_mass]
    refine Eq.trans ?_ hm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have he : sqDist (x i) (x j) = 1 ↔ d i j = 2 := by
      rw [calcD,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),one_mul]
      norm_cast
    simp only [he]
  have := contact_bound hx
  omega

set_option maxHeartbeats 1500000 in
lemma thirteen : 36 ≤ c 13 := by
  refine lower_by_trial
    ![![0,0,0], ![1,1,0], ![1,-1,0], ![-1,1,0], ![-1,-1,0],
      ![1,0,1], ![1,0,-1], ![-1,0,1], ![-1,0,-1],
      ![0,1,1], ![0,1,-1], ![0,-1,1], ![0,-1,-1]] ?_ ?_
  · decide +kernel
  · decide +kernel

lemma few (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 2) : c n + 3 ≤ 3*n := by
  obtain ⟨x,hp,he⟩ := attained n
  have hm := contact_mass x
  rw [he] at hm
  interval_cases n
  · simp only [Fin.sum_univ_one,sqDist,sub_self,zero_pow (by decide : 2 ≠ 0),
      sum_const_zero,zero_ne_one,if_false] at hm
    omega
  · have self (i : Fin 2) : sqDist (x i) (x i) ≠ 1 := by simp [sqDist]
    simp only [Fin.sum_univ_two,self,if_false] at hm
    split_ifs at hm <;> omega

lemma linear (h : H1) (n : ℕ) (hn : 13 ≤ n) : 3*n ≤ c n + 3 := by
  induction n,hn using Nat.le_induction with
  | base => have := thirteen; omega
  | succ n hn ih =>
    have := h n 1 (by omega) le_rfl
    omega


lemma add_blocks (h : H1) {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 1 ≤ w i)
    (l : ℕ) (hl : 3 ≤ l) (s : Finset (Fin k)) :
    c l + (∑ i ∈ s, c (w i)) + 3*s.card ≤ c (l + ∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,card_insert_of_notMem hi]
    have hh := h (l + ∑ j ∈ s, w j) (w i) (by omega) (hw i)
    rw [show l+(w i + ∑ j ∈ s, w j) = l+(∑ j ∈ s, w j)+w i by omega]
    omega

lemma partition_capacity (h : H1) {k : ℕ} (w : Fin k → ℕ)
    (hw : ∀ i, 1 ≤ w i) (hn : 13 ≤ ∑ i, w i) :
    (∑ i, c (w i)) + 3*(k-1) ≤ c (∑ i, w i) := by
  by_cases hex : ∃ i, 3 ≤ w i
  · obtain ⟨i,hi⟩ := hex
    have y := add_blocks h w hw _ hi (univ.erase i)
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      add_sum_erase _ (fun j => c (w j)) (mem_univ i),add_sum_erase _ w (mem_univ i)] at y
    exact y
  · have y : (∑ i, (c (w i) + 3)) ≤ ∑ i, 3*w i := by
      exact Finset.sum_le_sum fun i _ => few _ (hw i)
        (by have hi : ¬3 ≤ w i := fun e => hex ⟨i,e⟩; omega)
    rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,← Finset.mul_sum] at y
    have z := linear h _ hn
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    omega


lemma internal {n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x) {ι : Type}
    [Fintype ι] {e : ι → Fin n} (he : Function.Injective e) :
    (∑ i, ∑ j, if sqDist (x (e i)) (x (e j)) = 1 then (1:ℕ) else 0)
      ≤ 2 * c (Fintype.card ι) := by
  let t := Fintype.equivFin ι
  let y := fun i => x (e (t.symm i))
  have hy : Packing y := fun i j hij => hp _ _ (he.ne (t.symm.injective.ne hij))
  have h := Nat.mul_le_mul_left 2 (contact_bound hy)
  rw [← contact_mass] at h
  refine le_trans (le_of_eq ?_) h
  symm
  exact Fintype.sum_equiv t.symm _ _ fun _ => Fintype.sum_equiv t.symm _ _ fun _ => rfl

lemma inner_mass {n k : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x) (g : Fin n → Fin k) :
    (∑ i, ∑ j, if sqDist (x i) (x j) = 1 ∧ g i = g j then (1:ℕ) else 0) ≤
      2 * (∑ l, c (Fintype.card {i // g i = l})) := by
  rw [← Fintype.sum_fiberwise g, Finset.mul_sum]
  refine sum_le_sum fun l _ => ?_
  refine le_trans (le_of_eq ?_) (internal x hp (e := fun i : {i // g i = l} => i.val)
    Subtype.val_injective)
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := fun j => if sqDist (x i.val) (x j) = 1 ∧ g i.val = g j then (1:ℕ) else 0
  have h0 : (∑ j : {j // ¬g j = l}, f j.val) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have : g i.val ≠ g j.val := fun hd => j.property (hd.symm.trans i.property)
    simp [f,this]
  have h := Fintype.sum_subtype_add_sum_subtype (fun j => g j = l) f
  rw [h0,add_zero] at h
  refine h.symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f,i.property,j.property,and_true]

lemma separate {n k : ℕ} (x : Fin n → Fin 3 → ℝ) (g : Fin n → Fin k) :
    2 * contacts x =
      (∑ i, ∑ j, if sqDist (x i) (x j) = 1 ∧ g i = g j then (1:ℕ) else 0) +
      2 * Set.ncard {p : Fin n × Fin n |
        p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} := by
  have hc := double_count (fun i j => sqDist (x i) (x j) = 1 ∧ g i ≠ g j)
    (fun i j h => ⟨(sq_symm _ _).trans h.1,Ne.symm h.2⟩) (fun _ h => h.2 rfl)
  rw [← hc,← contact_mass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : g i = g j <;> simp [h]


/-- A deficit of at most d in the contact count permits a deficit of
at most d in the number of crossing contacts, for every partition. -/
theorem cut_with_deficit (h : H1) {n : ℕ} (hn : 13 ≤ n) {x : Fin n → Fin 3 → ℝ}
    (hp : Packing x) {d : ℕ} (hx : c n ≤ contacts x + d)
    (k : ℕ) (g : Fin n → Fin k) (hg : Function.Surjective g) :
    3 * (k-1) ≤ Set.ncard {p : Fin n × Fin n |
      p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} + d := by
  let w := fun l => Fintype.card {i // g i = l}
  have pos (l : Fin k) : 1 ≤ w l := by
    obtain ⟨i,hi⟩ := hg l
    have : Nonempty {i // g i = l} := ⟨⟨i,hi⟩⟩
    exact Fintype.card_pos
  have hw : (∑ l, w l) = n := by
    simpa [w] using Fintype.sum_fiberwise g (fun _ => (1:ℕ))
  have cap := partition_capacity h w pos (by rwa [hw])
  rw [hw] at cap
  have bound := inner_mass x hp g
  have eq := separate x g
  change (∑ l, c (Fintype.card {i // g i = l})) + 3*(k-1) ≤ c n at cap
  omega

/-- Every maximizer of order at least thirteen passes the partition test. -/
theorem every_cut (h : H1) {n : ℕ} (hn : 13 ≤ n) {x : Fin n → Fin 3 → ℝ}
    (hp : Packing x) (hx : contacts x = c n)
    (k : ℕ) (g : Fin n → Fin k) (hg : Function.Surjective g) :
    3 * (k-1) ≤ Set.ncard {p : Fin n × Fin n |
      p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} := by
  have v := cut_with_deficit h hn hp (d := 0) (by omega) k g hg
  simpa only [Nat.add_zero] using v

theorem main : H1 → H2 → type_of% @OMA.S_fcc_clusters_have_most_contacts_large_n.main := by
  rintro h ⟨r,hr⟩
  refine ⟨max 13 r, fun n hn => ?_⟩
  obtain ⟨x,hp,hx⟩ := attained n
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hle := hr n hn₂ x hp (every_cut h hn₁ hp hx)
  exact le_antisymm (hx ▸ hle) (cA_le_c n)

end OMA.R_fcc_clusters_have_most_contacts_large_n_R2
