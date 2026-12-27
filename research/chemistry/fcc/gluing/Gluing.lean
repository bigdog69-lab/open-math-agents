import Mathlib

/-!
# Three contacts by translation and partition bounds for sphere packings
The definitions of the FCC problem below are due to @vmancier in
lefttosolve2/open-math-agents, statements/fcc-clusters-have-most-contacts-large-n.lean.
The final FCC comparison is explicitly conditional on H2.
-/

namespace OMA.S_fcc_clusters_have_most_contacts_large_n

/-- Squared Euclidean distance in `ℝ³` (points as `Fin 3 → ℝ`). -/
def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Number of contacts (pairs `i < j` at distance exactly 1) of the points `x`. -/
noncomputable def contacts {n : ℕ} (x : Fin n → Fin 3 → ℝ) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}

/-- The points are centres of balls of diameter 1 with disjoint interiors: all distances at least 1. -/
def Packing {n : ℕ} (x : Fin n → Fin 3 → ℝ) : Prop := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

/-- `c(n)`: the largest number of contacts among `n` balls of diameter 1 with disjoint interiors. -/
noncomputable def c (n : ℕ) : ℕ := sSup {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m}

/-- The face-centred cubic lattice `{(a, b, c)/√2 : a + b + c even}`, shortest vectors of length 1. -/
def A : Set (Fin 3 → ℝ) := {x | ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧ ∀ i, x i = v i / Real.sqrt 2}

/-- `c_A(n)`: the same maximum with all centres in `A`. -/
noncomputable def cA (n : ℕ) : ℕ :=
  sSup {m | ∃ x : Fin n → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}

end OMA.S_fcc_clusters_have_most_contacts_large_n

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

theorem main : H1 → H2 → ∃ n₀ : ℕ, ∀ n ≥ n₀, c n = cA n := by
  rintro h ⟨r,hr⟩
  refine ⟨max 13 r, fun n hn => ?_⟩
  obtain ⟨x,hp,hx⟩ := attained n
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hle := hr n hn₂ x hp (every_cut h hn₁ hp hx)
  exact le_antisymm (hx ▸ hle) (cA_le_c n)

end OMA.R_fcc_clusters_have_most_contacts_large_n_R2


/-!
Three contacts by translation of a whole cluster.

The argument extends the one-ball construction of C. Strachan, Theorem 3
in arXiv:2609.31331. In translation space the other centers are all
pairwise differences. They need not form a packing. In particular an
obstructing cap can have angular radius greater than 60 degrees.
-/
namespace Glue
open Set Metric Module Submodule Real
open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def cap (u : E) := {x : E | ‖x‖ = 1 ∧ ‖u‖^2 ≤ 2*⟪u,x⟫}
def rim (u : E) := {x : E | ‖x‖ = 1 ∧ ‖u‖^2 = 2*⟪u,x⟫}

lemma cap_closed (u : E) : IsClosed (cap u) := by
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (by fun_prop : Continuous (fun x : E => 2*⟪u,x⟫)))

lemma unit_pc : IsPreconnected {x : E | ‖x‖ = 1} := by
  have h : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank
    (by simp [E, finrank_euclideanSpace])
  simpa only [show sphere (0:E) 1 = {x : E | ‖x‖ = 1} from
    Set.ext (fun _ => mem_sphere_zero_iff_norm)] using isPreconnected_sphere h (0:E) 1

lemma cap_pc {u : E} (hu : u ≠ 0) : IsPreconnected (cap u) := by
  let S := closedBall (0:E) 1 ∩ {x : E | ‖u‖^2/2 ≤ ⟪u,x⟫}
  have hs : Convex ℝ S := (convex_closedBall (0:E) 1).inter
    (convex_halfSpace_ge (innerSL ℝ u).toLinearMap.isLinear (‖u‖^2/2))
  let f := fun x : E => ‖x‖⁻¹ • x
  have pos (x : E) (hx : x ∈ S) : 0 < ‖x‖ := by
    have hh : ‖u‖^2/2 ≤ ⟪u,x⟫ := hx.2
    apply norm_pos_iff.mpr
    rintro rfl
    rw [inner_zero_right] at hh
    have := norm_pos_iff.mpr hu
    nlinarith
  have cont : ContinuousOn f S :=
    (continuous_norm.continuousOn.inv₀ (fun x hx => (pos x hx).ne')).smul
      continuous_id.continuousOn
  suffices he : f '' S = cap u by rw [← he]; exact hs.isPreconnected.image _ cont
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hp := pos y hy
    have hn : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy.1
    have h₂ : ‖u‖^2/2 ≤ ⟪u,y⟫ := hy.2
    have hi : 1 ≤ ‖y‖⁻¹ := by simpa using (one_le_inv₀ hp).mpr hn
    constructor
    · change ‖‖y‖⁻¹ • y‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    · change ‖u‖^2 ≤ 2 * ⟪u,‖y‖⁻¹ • y⟫
      rw [real_inner_smul_right]
      nlinarith only [h₂,mul_le_mul_of_nonneg_right hi
        ((div_nonneg (sq_nonneg ‖u‖) (by norm_num : (0:ℝ) ≤ 2)).trans h₂)]
  · rintro ⟨hx,h⟩
    exact ⟨x,⟨by simp [mem_closedBall, hx],show ‖u‖^2/2 ≤ ⟪u,x⟫ from by linarith⟩,
      by simp [f,hx]⟩

lemma rim_pc {u : E} (hu : u ≠ 0) (hne : (rim u).Nonempty) :
    IsPreconnected (rim u) := by
  let V := (ℝ ∙ u)ᗮ
  let a := (1/2:ℝ) • u
  have hrank : 1 < Module.rank ℝ V := by
    apply Module.one_lt_rank_of_one_lt_finrank
    have hd := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu,finrank_euclideanSpace,Fintype.card_fin] at hd
    change 1 < finrank ℝ ↥(ℝ ∙ u)ᗮ
    omega
  have member (x : E) : x - a ∈ V ↔ ‖u‖^2 = 2*⟪u,x⟫ := by
    dsimp only [V,a]
    rw [mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith
  have radial (x : E) (hx : ‖u‖^2 = 2*⟪u,x⟫) : ‖x-a‖^2 = ‖x‖^2 - ‖u‖^2/4 := by
    dsimp [a]
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm u x]
    norm_num
    linarith
  obtain ⟨p,hp,hpu⟩ := hne
  let f := fun y : V => y.val + a
  have he : f '' (sphere (0:V) ‖p-a‖) = rim u := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      have h : ‖f v-a‖ = ‖p-a‖ := by
        simpa only [f,add_sub_cancel_right,Submodule.coe_norm] using
          mem_sphere_zero_iff_norm.mp hv
      have hi : ‖u‖^2 = 2*⟪u,f v⟫ := (member _).mp
        (by simp only [f,add_sub_cancel_right]; exact v.property)
      refine ⟨?_,hi⟩
      have hsq := radial (f v) hi
      rw [h,radial p hpu,hp] at hsq
      nlinarith [norm_nonneg (f v)]
    · rintro ⟨hx,h⟩
      refine ⟨⟨x-a,(member _).mpr h⟩,mem_sphere_zero_iff_norm.mpr ?_, sub_add_cancel x a⟩
      change ‖x-a‖ = ‖p-a‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [radial x h,radial p hpu,hx,hp]
  rw [← he]
  exact (isPreconnected_sphere hrank _ _).image f (by unfold f; fun_prop)

end
end Glue

namespace Glue
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

def safe (I : Finset E) := {x : E | ∀ u ∈ I, 2*⟪u,x⟫ ≤ ‖u‖^2}

def visible (I : Finset E) (u : E) : Prop :=
  u ∈ I ∧ (rim u ∩ safe I).Nonempty

def simple (I : Finset E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ safe I → ∀ ⦃u v : E⦄, u ∈ I → v ∈ I → x ∈ rim u → x ∈ rim v → u = v

lemma safe_closed (I : Finset E) : IsClosed (safe I) := by
  have h : safe I = ⋂ u ∈ I, {x | 2*⟪u,x⟫ ≤ ‖u‖^2} := by ext; simp [safe]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

lemma rim_cap {u x : E} (h : x ∈ rim u) : x ∈ cap u := ⟨h.1,h.2.le⟩
lemma cap_safe {I : Finset E} {u x : E} (hu : u ∈ I) (hx : x ∈ cap u)
    (hs : x ∈ safe I) : x ∈ rim u := ⟨hx.1,hx.2.antisymm (hs _ hu)⟩

variable {I : Finset E}

/-- A visible rim cannot have a blocked subarc unless two obstacles
are active at a feasible point. -/
lemma rim_clear (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    {u v x : E} (hu : visible I u) (hv : v ∈ I)
    (hx : x ∈ rim u) (h : x ∈ cap v) : u = v := by
  classical
  by_contra hne
  let B := ⋃ y ∈ I.erase u, cap y
  have hbc : IsClosed B := isClosed_biUnion_finset (fun y _ => cap_closed y)
  have hpc := rim_pc (nz _ hu.1) ⟨x,hx⟩
  have cover : rim u ⊆ safe I ∪ B := by
    intro p hp
    by_cases hs : p ∈ safe I
    · exact Or.inl hs
    · right
      change ¬∀ y ∈ I, 2*⟪y,p⟫ ≤ ‖y‖^2 at hs
      push Not at hs
      obtain ⟨y,hy,hh⟩ := hs
      have hne' : y ≠ u := by rintro rfl; exact hh.ne hp.2
      exact mem_iUnion₂.mpr ⟨y,Finset.mem_erase.mpr ⟨hne',hy⟩,hp.1,hh.le⟩
  have hb : (rim u ∩ B).Nonempty :=
    ⟨x,hx,mem_iUnion₂.mpr ⟨v,Finset.mem_erase.mpr ⟨Ne.symm hne,hv⟩,h⟩⟩
  obtain ⟨p,hr,hs,hb'⟩ :=
    isPreconnected_closed_iff.mp hpc _ _ (safe_closed I) hbc cover hu.2 hb
  obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp hb'
  obtain ⟨hny,hyi⟩ := Finset.mem_erase.mp hy
  exact hny (simpI hs hyi hu.1 (cap_safe hyi hh hs) hr)

/-- Any obstacle cap meeting a visible cap is contained in it. -/
lemma subordinate (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    {u v x : E} (hu : visible I u) (hv : v ∈ I)
    (hux : x ∈ cap u) (hvx : x ∈ cap v) : cap v ⊆ cap u := by
  intro p hp
  by_cases h : ‖u‖^2 ≤ 2*⟪u,p⟫
  · exact ⟨hp.1,h⟩
  have hc : ContinuousOn (fun z : E => 2*⟪u,z⟫) (cap v) := by fun_prop
  obtain ⟨q,hq,he⟩ := (cap_pc (nz _ hv)).intermediate_value hp hvx hc
    (show ‖u‖^2 ∈ Icc (2*⟪u,p⟫) (2*⟪u,x⟫) from ⟨(not_le.mp h).le,hux.2⟩)
  have huv := rim_clear nz simpI hu hv ⟨hq.1,he.symm⟩ hq
  exact huv.symm ▸ hp

lemma visible_unique (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    {u v x : E} (hu : visible I u) (hv : visible I v)
    (hx : x ∈ cap u) (hy : x ∈ cap v) : u = v := by
  obtain ⟨p,hp,_⟩ := hu.2
  exact rim_clear nz simpI hu hv.1 hp (subordinate nz simpI hv hu.1 hy hx (rim_cap hp))

/-- Any cap lies inside some visible one. Otherwise the union of the
exceptions is both relatively open and closed on the unit sphere. -/
lemma inside (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    (free : ∃ x : E, ‖x‖ = 1 ∧ ∀ u ∈ I, 2*⟪u,x⟫ < ‖u‖^2)
    {v : E} (hv : v ∈ I) (hne : (cap v).Nonempty) :
    ∃ u, visible I u ∧ cap v ⊆ cap u := by
  classical
  let bad := fun y => ¬∃ u, visible I u ∧ cap y ⊆ cap u
  let J := I.filter bad
  let B := ⋃ y ∈ J, cap y
  have hbc : IsClosed B := isClosed_biUnion_finset (fun y _ => cap_closed y)
  have cover : {x : E | ‖x‖ = 1} ⊆ B ∪ safe J := by
    intro p hp
    by_cases hs : p ∈ safe J
    · exact Or.inr hs
    · left
      change ¬∀ y ∈ J, 2*⟪y,p⟫ ≤ ‖y‖^2 at hs
      push Not at hs
      obtain ⟨y,hy,h⟩ := hs
      exact mem_iUnion₂.mpr ⟨y,hy,hp,h.le⟩
  by_contra hbad
  obtain ⟨a,ha⟩ := hne
  have ha' : a ∈ B := mem_iUnion₂.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hbad⟩,ha⟩
  obtain ⟨z,hz,hf⟩ := free
  obtain ⟨p,hn,hb,hs⟩ := isPreconnected_closed_iff.mp unit_pc _ _ hbc
    (safe_closed J) cover ⟨a,ha.1,ha'⟩
      ⟨z,hz,fun y hy => (hf y (Finset.mem_filter.mp hy).1).le⟩
  obtain ⟨y,hy,hpy⟩ := mem_iUnion₂.mp hb
  obtain ⟨hyi,hby⟩ := Finset.mem_filter.mp hy
  have hsI : p ∈ safe I := by
    intro w hw
    by_contra! h
    have hbw : bad w := by
      rintro ⟨u,hu,hwsub⟩
      exact hby ⟨u,hu,subordinate nz simpI hu hyi (hwsub ⟨hn,h.le⟩) hpy⟩
    exact h.not_ge (hs w (Finset.mem_filter.mpr ⟨hw,hbw⟩))
  exact hby ⟨y,⟨hyi,⟨p,cap_safe hyi hpy hsI,hsI⟩⟩,Set.Subset.rfl⟩

end
end Glue

namespace Glue
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

/-- Two caps of radius 60 degrees intersect for center separation at
most 120 degrees, including equality. -/
lemma meet {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hv' : -1 ≤ 2*⟪u,v⟫) : ∃ x, x ∈ cap u ∧ x ∈ cap v := by
  have hn : ‖u+v‖^2 = 2 + 2*⟪u,v⟫ := by rw [norm_add_sq_real,hu,hv]; ring
  have h1 : 1 ≤ ‖u+v‖ := by nlinarith [norm_nonneg (u+v)]
  have h0 : 0 < ‖u+v‖ := zero_lt_one.trans_le h1
  let x := ‖u+v‖⁻¹ • (u+v)
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖u+v‖⁻¹ • (u+v) from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr h0.le),inv_mul_cancel₀ h0.ne']
  have hm (t : ℝ) (ht : t = 1 + ⟪u,v⟫) : 1^2 ≤ 2*(‖u+v‖⁻¹ * t) := by
    rw [← mul_assoc,mul_comm 2, mul_assoc, le_inv_mul_iff₀ h0]
    nlinarith
  refine ⟨x,⟨hx,?_⟩,⟨hx,?_⟩⟩
  · dsimp only [x]
    rw [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hu]
    apply hm
    ring
  · dsimp only [x]
    rw [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hv,
      real_inner_comm u v]
    apply hm
    ring

/-- Two unit obstacles with relative angle in [60,120] degrees prevent
the whole obstructed region being made up of disjoint visible caps. -/
theorem collision (I : Finset E) (nz : ∀ w ∈ I, w ≠ 0)
    (free : ∃ x : E, ‖x‖ = 1 ∧ ∀ u ∈ I, 2*⟪u,x⟫ < ‖u‖^2)
    {u v : E} (ui : u ∈ I) (vi : v ∈ I)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hl : -1 ≤ 2*⟪u,v⟫) (hr : 2*⟪u,v⟫ ≤ 1) :
    ∃ x : E, ‖x‖ = 1 ∧ x ∈ safe I ∧
      ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ x ∈ rim a ∧ x ∈ rim b := by
  by_contra hh
  have h : simple I := by
    intro x hs a b ha hb hx hy
    by_contra hne
    exact hh ⟨x,hx.1,hs,a,ha,b,hb,hne,hx,hy⟩
  obtain ⟨p,hp,hp'⟩ := meet hu hv hl
  obtain ⟨a,ha,ha'⟩ := inside nz h free ui ⟨p,hp⟩
  obtain ⟨b,hb,hb'⟩ := inside nz h free vi ⟨p,hp'⟩
  have hab := visible_unique nz h ha hb (ha' hp) (hb' hp')
  subst b
  have hvn : ‖-v‖ = 1 := by simpa using hv
  have hln : -1 ≤ 2*⟪u,-v⟫ := by rw [inner_neg_right]; linarith
  obtain ⟨x,hx,hx'⟩ := meet hu hvn hln
  have hxa := (ha' hx).2
  have hxv : -x ∈ cap v := by
    refine ⟨by simpa using hx.1,?_⟩
    simpa only [norm_neg,inner_neg_right,inner_neg_left] using hx'.2
  have hna := (hb' hxv).2
  rw [inner_neg_right] at hna
  have hp := norm_pos_iff.mpr (nz _ ha.1)
  nlinarith

end
end Glue

namespace Glue
open Metric Finset
open scoped RealInnerProductSpace
noncomputable section

def hit (x : E) : ℕ := if ‖x‖^2 = 1 then 1 else 0
@[simp] lemma hit_neg (x : E) : hit (-x) = hit x := by simp [hit]
@[simp] lemma hit_zero : hit 0 = 0 := by simp [hit]
lemma hit_comm (x y : E) : hit (x-y) = hit (y-x) := by rw [← neg_sub,hit_neg]

def wedge {ι : Type} (A : ι → E) (i : ι) : Prop :=
  ∃ j k, ‖A j-A i‖ = 1 ∧ ‖A k-A i‖ = 1 ∧ 1 ≤ ‖A j-A k‖^2 ∧ ‖A j-A k‖^2 ≤ 3

lemma two_more {ι : Type} [Fintype ι] (f : ι → ℕ) {a b : ι}
    (J : Finset ι) (ha : a ∉ J) (hb : b ∉ J) (hab : a ≠ b)
    (h : ∀ i ∈ J, f i = 1) (ha' : f a = 1) (hb' : f b = 1) :
    J.card + 2 ≤ ∑ i, f i := by
  classical
  have he : ∑ i ∈ J, f i = J.card := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℕ)) h]
    simp
  have hh : a ∉ insert b J := by simp [ha,hab]
  have eq : ∑ i ∈ insert a (insert b J), f i = J.card + 2 := by
    rw [sum_insert hh,sum_insert hb,ha',hb',he]
    omega
  exact eq.ge.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- Anchor a translation at any supporting difference with a wedge on
the first side. Every label in the chosen fiber makes a contact, and
two further labels make contacts outside that fiber. -/
theorem anchored {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → E) (B : κ → E) (p : ι × κ) (ha : wedge A p.1)
    (e : E) (he : ‖e‖ = 1)
    (hsup : ∀ i j, ⟪A i - B j,e⟫ ≤ ⟪A p.1 - B p.2,e⟫)
    (J : Finset (ι × κ)) (hj : ∀ q ∈ J, A q.1 - B q.2 = A p.1 - B p.2) :
    ∃ t : E, (∀ i j, 1 ≤ ‖A i - (B j+t)‖^2) ∧
      (∀ q ∈ J, ‖A q.1 - (B q.2+t)‖^2 = 1) ∧
      J.card + 2 ≤ ∑ i, ∑ j, hit (A i - (B j+t)) := by
  classical
  let d := fun p : ι × κ => A p.1 - B p.2
  let s := d p
  let D := fun q => d q - s
  let I := (univ.image D).erase (0:E)
  have nz (y : E) (hy : y ∈ I) : y ≠ 0 := (mem_erase.mp hy).1
  have add (i : ι) (hi : ‖A i-A p.1‖ = 1) : A i-A p.1 ∈ I := by
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(i,p.2),mem_univ _,?_⟩⟩
    · intro he
      rw [he,norm_zero] at hi
      exact zero_ne_one hi
    · dsimp [D,d,s]
      abel
  obtain ⟨i,j,hi,hj₀,hl,hu⟩ := ha
  have hi' := add i hi
  have hj' := add j hj₀
  have free : ∃ x : E, ‖x‖ = 1 ∧ ∀ u ∈ I, 2*⟪u,x⟫ < ‖u‖^2 := by
    refine ⟨e,he,?_⟩
    intro y hy
    have h : ⟪y,e⟫ ≤ 0 := by
      obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_erase.mp hy).2
      unfold D
      rw [inner_sub_left]
      exact sub_nonpos.mpr (hsup k.1 k.2)
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)
      (pow_pos (norm_pos_iff.mpr (nz _ hy)) _)
  have diff := norm_sub_sq_real (A i-A p.1) (A j-A p.1)
  rw [sub_sub_sub_cancel_right,hi,hj₀] at diff
  obtain ⟨x,hx,hs,a,hai,b,hbi,hab,hxa,hxb⟩ :=
    collision I nz free hi' hj' hi hj₀ (by linarith) (by linarith)
  let t := x+s
  have sep (q : ι × κ) :
      ‖A q.1 - (B q.2+t)‖^2 = 1 - 2*⟪D q,x⟫ + ‖D q‖^2 := by
    have h : A q.1 - (B q.2+t) = D q - x := by dsimp [D,d,t]; abel
    rw [h,norm_sub_sq_real,hx]
    ring
  have zero (q : ι × κ) (hq : q ∈ J) : D q = 0 := sub_eq_zero.mpr (hj q hq)
  have old (q : ι × κ) (hq : q ∈ J) : ‖A q.1 - (B q.2+t)‖^2 = 1 := by
    simp [sep q,zero q hq]
  refine ⟨t,?_,old,?_⟩
  · intro l r
    rw [sep (l,r)]
    by_cases hd : D (l,r) = 0
    · simp [hd]
    · have hm : D (l,r) ∈ I :=
        mem_erase.mpr ⟨hd,mem_image.mpr ⟨(l,r),mem_univ _,rfl⟩⟩
      linarith [hs _ hm]
  · obtain ⟨q,_,hq⟩ := mem_image.mp (mem_erase.mp hai).2
    obtain ⟨r,_,hr⟩ := mem_image.mp (mem_erase.mp hbi).2
    rw [← Fintype.sum_prod_type']
    refine two_more (fun z : ι × κ => hit (A z.1 - (B z.2+t)))
      (a:=q) (b:=r) J ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun h => nz _ hai (hq.symm.trans (zero q h))
    · exact fun h => nz _ hbi (hr.symm.trans (zero r h))
    · rintro rfl
      exact hab (hq.symm.trans hr)
    · exact fun z hz => if_pos (old z hz)
    · apply if_pos
      rw [sep q,hq]
      linarith [hxa.2]
    · apply if_pos
      rw [sep r,hr]
      linarith [hxb.2]


/-- Move a whole finite set by translation. The initial two sets may
overlap. No assumptions on distances in the second set are required. -/
theorem place {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : ι → E) (B : κ → E) (ha : ∀ i, wedge A i) :
    ∃ t : E, (∀ i j, 1 ≤ ‖A i - (B j+t)‖^2) ∧
      3 ≤ ∑ i, ∑ j, hit (A i - (B j+t)) := by
  classical
  let e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨p,_,h⟩ := Finset.exists_max_image univ
    (fun p : ι × κ => ⟪A p.1 - B p.2,e⟫) univ_nonempty
  obtain ⟨t,ht,_,hc⟩ := anchored A B p (ha p.1) e he
    (fun i j => h (i,j) (mem_univ _)) {p} (by simp)
  exact ⟨t,ht,by simpa using hc⟩

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
open scoped RealInnerProductSpace
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def legal {α : Type} (a : α → E) := ∀ i j, i ≠ j → 1 ≤ ‖a i-a j‖^2

def count (a : ι → E) : ℕ := ∑ i, ∑ j, hit (a i-a j)

lemma norm_sq (x y : E) : ‖x-y‖^2 = sqDist x.ofLp y.ofLp := by
  simp only [EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,sqDist]

lemma exact_count {n : ℕ} (a : Fin n → E) :
    count a = 2 * contacts (fun i => (a i).ofLp) := by
  simp only [count,hit,norm_sq]
  exact contact_mass _

lemma count_le {n : ℕ} (hn : Fintype.card ι = n) {a : ι → E} (hp : legal a) :
    count a ≤ 2 * c n := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let b := fun i => a (e i)
  have hb : Packing (fun i => (b i).ofLp) := by
    intro i j hij
    rw [← norm_sq]
    exact hp _ _ (e.injective.ne hij)
  have h : count a = count b := by
    symm
    exact Fintype.sum_equiv e _ _ fun i =>
      Fintype.sum_equiv e _ _ fun _ => rfl
  rw [h,exact_count]
  exact Nat.mul_le_mul_left 2 (contact_bound hb)

lemma best (n : ℕ) : ∃ a : Fin n → E, legal a ∧ count a = 2 * c n := by
  obtain ⟨x,hx,he⟩ := attained n
  let a : Fin n → E := fun i => WithLp.toLp 2 (x i)
  refine ⟨a,?_,?_⟩
  · intro i j hij
    rw [norm_sq]
    exact hx _ _ hij
  · rw [exact_count]
    exact congrArg (2 * ·) he

lemma sum_legal {α β : Type} {a : α → E} {b : β → E} (ha : legal a) (hb : legal b)
    (t : E) (ht : ∀ i j, 1 ≤ ‖a i-(b j+t)‖^2) :
    legal (Sum.elim a (fun j => b j+t)) := by
  rintro (i|i) (j|j) hij
  · exact ha i j fun e => hij (congrArg Sum.inl e)
  · exact ht _ _
  · change 1 ≤ ‖b i+t-a j‖^2
    rw [norm_sub_rev]
    exact ht _ _
  · change 1 ≤ ‖b i+t-(b j+t)‖^2
    rw [add_sub_add_right_eq_sub]
    exact hb i j fun e => hij (congrArg Sum.inr e)

lemma count_sum (a : ι → E) (b : κ → E) (t : E) :
    count (Sum.elim a (fun j => b j+t)) =
      count a + count b + 2 * (∑ i, ∑ j, hit (a i-(b j+t))) := by
  simp only [count,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_add_distrib,add_sub_add_right_eq_sub]
  have eq : (∑ j, ∑ i, hit (b j+t-a i)) = ∑ i, ∑ j, hit (a i-(b j+t)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hit_comm _ _
  rw [eq]
  omega

lemma glue_bound {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m)
    {a : Fin n → E} (ha : legal a) (he : count a = 2 * c n) (hw : ∀ i, wedge a i) :
    c n + c m + 3 ≤ c (n+m) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b,hb,hbe⟩ := best m
  obtain ⟨t,ht,hk⟩ := place a b hw
  have h := count_le (n:=n+m) (by simp) (sum_legal ha hb t ht)
  rw [count_sum,he,hbe] at h
  omega

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
open scoped RealInnerProductSpace
noncomputable section

lemma triple_close (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖u-v‖^2 ≤ 3 ∨ ‖u-w‖^2 ≤ 3 ∨ ‖v-w‖^2 ≤ 3 := by
  have h := sq_nonneg ‖u+v+w‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,hu,hv,hw] at h
  simp only [norm_sub_sq_real,hu,hv,hw]
  by_contra! h'
  linarith

lemma high_degree {ι : Type} [Fintype ι] {a : ι → E} (ha : legal a)
    (i : ι) (hi : 3 ≤ ∑ j, hit (a i-a j)) : wedge a i := by
  classical
  unfold hit at hi
  rw [Finset.sum_boole,Nat.cast_id] at hi
  obtain ⟨j,k,l,hj,hk,hl,hjk,hjl,hkl⟩ := Finset.two_lt_card_iff.mp hi
  have hu (p : ι) (hp : ‖a i-a p‖^2 = 1) : ‖a p-a i‖ = 1 := by
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (a i-a p)]
  have h₁ := hu j (mem_filter.mp hj).2
  have h₂ := hu k (mem_filter.mp hk).2
  have h₃ := hu l (mem_filter.mp hl).2
  have h := triple_close _ _ _ h₁ h₂ h₃
  simp only [sub_sub_sub_cancel_right] at h
  rcases h with h|h|h
  · exact ⟨j,k,h₁,h₂,ha _ _ hjk,h⟩
  · exact ⟨j,l,h₁,h₃,ha _ _ hjl,h⟩
  · exact ⟨k,l,h₂,h₃,ha _ _ hkl,h⟩

lemma remove {n : ℕ} (a : Fin (n+1) → E) (i : Fin (n+1)) :
    count a = 2 * (∑ j, hit (a i-a j)) + count (fun j => a (i.succAbove j)) := by
  have h : (∑ j, hit (a i-a j)) = ∑ k, hit (a (i.succAbove k)-a i) := by
    rw [Fin.sum_univ_succAbove _ i,sub_self,hit_zero,zero_add]
    exact sum_congr rfl fun _ _ => hit_comm _ _
  unfold count
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.sum_univ_succAbove (fun j => hit (a (i.succAbove _)-a j)) i,
    Finset.sum_add_distrib]
  rw [h,two_mul,add_assoc]

lemma forced {n : ℕ} (h : c n + 3 ≤ c (n+1))
    {a : Fin (n+1) → E} (ha : legal a) (he : count a = 2*c (n+1)) (i : Fin (n+1)) :
    3 ≤ ∑ j, hit (a i-a j) := by
  have hres : legal (fun j => a (i.succAbove j)) := fun j k hn =>
    ha _ _ (Fin.succAbove_right_injective.ne hn)
  have hbound := count_le (Fintype.card_fin n) hres
  rw [remove a i] at he
  omega

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
noncomputable section

lemma triangle : ∃ a : Fin 3 → E, legal a ∧ count a = 2*c 3 ∧ ∀ i, wedge a i := by
  let a : Fin 3 → E := fun i => WithLp.toLp 2 (fun j => if i = j then (Real.sqrt 2)⁻¹ else 0)
  have h (i j : Fin 3) : ‖a i-a j‖^2 = if i = j then 0 else 1 := by
    rw [norm_sq]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.ext_iff,a,sqDist,Fin.sum_univ_three,PiLp.toLp_apply,inv_pow,Real.sq_sqrt]
  have hp : legal a := fun i j hij => by simp [h,hij]
  have hc : count a = 6 := by
    have h02 : (0:Fin 3) ≠ 2 := by decide
    have h12 : (1:Fin 3) ≠ 2 := by decide
    norm_num [count,hit,h,Fin.sum_univ_three,h02,h12,Ne.symm h02,Ne.symm h12]
  have hw (i : Fin 3) : wedge a i := by
    have build (j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (hn : j ≠ k) : wedge a i := by
      have eq (l : Fin 3) (hl : l ≠ i) : ‖a l-a i‖ = 1 := by
        have hh := (h l i).trans (if_neg hl)
        nlinarith [norm_nonneg (a l-a i)]
      exact ⟨j,k,eq _ hj,eq _ hk,hp _ _ hn,by simp [h,hn]⟩
    fin_cases i
    · exact build 1 2 (by decide) (by decide) (by decide)
    · exact build 0 2 (by decide) (by decide) (by decide)
    · exact build 0 1 (by decide) (by decide) (by decide)
  refine ⟨a,hp,le_antisymm (count_le (Fintype.card_fin 3) hp) ?_,hw⟩
  obtain ⟨b,_,hb⟩ := best 3
  have hh (x : E) : hit x ≤ 1 := by unfold hit; split <;> decide
  rw [hc,← hb]
  simp only [count,Fin.sum_univ_three,sub_self,hit_zero]
  exact (show _ ≤ (0+1+1)+(1+0+1)+(1+1+0) from
    Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add le_rfl (hh _)) (hh _))
        (Nat.add_le_add (Nat.add_le_add (hh _) le_rfl) (hh _)))
      (Nat.add_le_add (Nat.add_le_add (hh _) (hh _)) le_rfl))

/-- In the induction step only the single-ball consequence for the
preceding size is used to obtain the required two neighbors. -/
theorem superadd (n : ℕ) (hn : 3 ≤ n) (m : ℕ) (hm : 1 ≤ m) :
    c n + c m + 3 ≤ c (n+m) := by
  induction n, hn using Nat.le_induction generalizing m with
  | base =>
    obtain ⟨a,ha,he,hw⟩ := triangle
    exact glue_bound le_rfl hm ha he hw
  | succ n hn ih =>
    obtain ⟨a,ha,he⟩ := best (n+1)
    have prev : c n + 3 ≤ c (n+1) := by have := ih 1 le_rfl; omega
    exact glue_bound (by omega) hm ha he fun i => high_degree ha i (forced prev ha he i)

theorem min_three {n : ℕ} (hn : 3 ≤ n) {a : Fin (n+1) → E} (h : legal a)
    (hc : count a = 2*c (n+1)) (i : Fin (n+1)) :
    3 ≤ ∑ j, hit (a i-a j) :=
  forced (by have := superadd n hn 1 le_rfl; omega) h hc i

theorem joining : H1 := fun n m hn hm => superadd n hn m hm

end
end Glue

namespace Glue
open OMA.S_fcc_clusters_have_most_contacts_large_n OMA.R_fcc_clusters_have_most_contacts_large_n_R2

theorem deficit {n : ℕ} (hn : 13 ≤ n) {x : Fin n → Fin 3 → ℝ}
    (hp : Packing x) {d : ℕ} (hx : c n ≤ contacts x + d)
    (k : ℕ) (g : Fin n → Fin k) (hg : Function.Surjective g) :
    3 * (k-1) ≤ Set.ncard {p : Fin n × Fin n |
      p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} + d :=
  cut_with_deficit joining hn hp hx k g hg

theorem partition {n : ℕ} (hn : 13 ≤ n) {x : Fin n → Fin 3 → ℝ}
    (hp : Packing x) (hx : contacts x = c n)
    (k : ℕ) (g : Fin n → Fin k) (hg : Function.Surjective g) :
    3 * (k-1) ≤ Set.ncard {p : Fin n × Fin n |
      p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} :=
  every_cut joining hn hp hx k g hg

theorem conditional (h : H2) : ∃ n₀ : ℕ, ∀ n ≥ n₀, c n = cA n :=
  OMA.R_fcc_clusters_have_most_contacts_large_n_R2.main joining h

end Glue

namespace Glue
open Set Metric Module Submodule
open scoped RealInnerProductSpace
noncomputable section

/-- On a connected set of directions containing an antipodal pair,
an exposed index acquires a tie if it starts out on top. -/
lemma tie {ι : Type} (a : ι → E) (i : ι) (J : Finset ι) (hJ : J.Nonempty)
    {S : Set E} (hS : IsPreconnected S) {e : E} (he : e ∈ S) (hne : -e ∈ S)
    (hi : ∀ k, ⟪a k,e⟫ ≤ ⟪a i,e⟫) :
    ∃ f ∈ S, (∀ k ∈ J, ⟪a k,f⟫ ≤ ⟪a i,f⟫) ∧ ∃ j ∈ J, ⟪a j,f⟫ = ⟪a i,f⟫ := by
  let X := ⋂ k ∈ J, {f : E | ⟪a k,f⟫ ≤ ⟪a i,f⟫}
  let Y := ⋃ k ∈ J, {f : E | ⟪a i,f⟫ ≤ ⟪a k,f⟫}
  have cx : IsClosed X := isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)
  have cy : IsClosed Y := isClosed_biUnion_finset fun k _ =>
    isClosed_le (by fun_prop) (by fun_prop)
  have cover : S ⊆ X ∪ Y := by
    intro f _
    by_cases h : ∀ k ∈ J, ⟪a k,f⟫ ≤ ⟪a i,f⟫
    · exact Or.inl (mem_iInter₂.mpr h)
    · push Not at h
      obtain ⟨k,hk,hh⟩ := h
      exact Or.inr (mem_iUnion₂.mpr ⟨k,hk,hh.le⟩)
  obtain ⟨j,hj⟩ := hJ
  have hx : e ∈ X := mem_iInter₂.mpr fun k _ => hi k
  have hy : -e ∈ Y := mem_iUnion₂.mpr ⟨j,hj,show ⟪a i,-e⟫ ≤ ⟪a j,-e⟫ by
    simpa only [inner_neg_right,neg_le_neg_iff] using hi j⟩
  obtain ⟨f,hf,hxf,hyf⟩ :=
    isPreconnected_closed_iff.mp hS X Y cx cy cover ⟨e,he,hx⟩ ⟨-e,hne,hy⟩
  obtain ⟨k,hk,hkf⟩ := mem_iUnion₂.mp hyf
  simp only [X,mem_iInter,mem_ofPred_eq] at hxf
  exact ⟨f,hf,hxf,k,hk,(hxf k hk).antisymm hkf⟩

lemma equator_pc {u : E} (hu : u ≠ 0) :
    IsPreconnected {f : E | ‖f‖ = 1 ∧ ⟪u,f⟫ = 0} := by
  let V := (ℝ ∙ u)ᗮ
  have hrank : 1 < Module.rank ℝ V := by
    apply Module.one_lt_rank_of_one_lt_finrank
    have hd := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu,finrank_euclideanSpace,Fintype.card_fin] at hd
    change 1 < finrank ℝ ↥(ℝ ∙ u)ᗮ
    omega
  have he : Subtype.val '' sphere (0:V) 1 = {f : E | ‖f‖ = 1 ∧ ⟪u,f⟫ = 0} := by
    ext f
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨mem_sphere_zero_iff_norm.mp hv,mem_orthogonal_singleton_iff_inner_right.mp v.property⟩
    · rintro ⟨hf,he⟩
      exact ⟨⟨f,mem_orthogonal_singleton_iff_inner_right.mpr he⟩,
        mem_sphere_zero_iff_norm.mpr hf,rfl⟩
  rw [← he]
  exact (isPreconnected_sphere hrank _ _).image _ continuous_subtype_val.continuousOn

end
end Glue

namespace Glue
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem support_three {n : ℕ} (hn : 3 ≤ n) {a : Fin n → E} (ha : legal a) :
    ∃ (f : E) (i : Fin n) (J : Finset (Fin n)), ‖f‖ = 1 ∧
      (∀ k, ⟪a k,f⟫ ≤ ⟪a i,f⟫) ∧ J.card = 3 ∧
      ∀ k ∈ J, ⟪a k,f⟫ = ⟪a i,f⟫ := by
  have : NeZero n := ⟨by omega⟩
  let e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun i => ⟪a i,e⟫) univ_nonempty
  let J := univ.erase i
  have card : J.card = n-1 := by simp [J]
  obtain ⟨f,hf,hf',j,hj,hj'⟩ :=
    tie a i J (card_pos.mp (by omega)) unit_pc (e:=e) he
      (by show ‖-e‖ = 1; simpa using he) (fun k => hi k (mem_univ _))
  have hji : j ≠ i := (mem_erase.mp hj).1
  have nz : a j-a i ≠ 0 := by
    intro h
    have y := ha _ _ hji
    norm_num [h] at y
  have ortho : ⟪a j-a i,f⟫ = 0 := by rw [inner_sub_left,hj',sub_self]
  have cf : ∀ k, ⟪a k,f⟫ ≤ ⟪a i,f⟫ := by
    intro k
    by_cases h : k = i
    · exact h ▸ le_rfl
    · exact hf' k (mem_erase.mpr ⟨h,mem_univ _⟩)
  have hk : (J.erase j).Nonempty := card_pos.mp (by rw [card_erase_of_mem hj];omega)
  obtain ⟨g,⟨hg,hg'⟩,h,k,hk,hk'⟩ :=
    tie a i _ hk (equator_pc nz) ⟨hf,ortho⟩ (by
      exact ⟨by rw [norm_neg]; exact hf,by rw [inner_neg_right,ortho,neg_zero]⟩) cf
  have hje : ⟪a j,g⟫ = ⟪a i,g⟫ := sub_eq_zero.mp (by rwa [← inner_sub_left])
  obtain ⟨hkj,hkJ⟩ := mem_erase.mp hk
  have hki := (mem_erase.mp hkJ).1
  refine ⟨g,i,{k,j,i},hg,?_,by simp [hki,hkj,hji],?_⟩
  · intro l
    by_cases h₁ : l = i
    · rw [h₁]
    by_cases h₂ : l = j
    · rw [h₂,hje]
    exact h l (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,mem_univ _⟩⟩)
  · intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact hk'
    · exact hje
    · rfl

end
end Glue

namespace Glue
open Finset
open scoped RealInnerProductSpace
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
noncomputable section

def flipPlane (f p : E) := p - (2*⟪p,f⟫) • f

lemma flip_dist {f : E} (hf : ‖f‖ = 1) (p q : E) :
    ‖flipPlane f p - flipPlane f q‖^2 = ‖p-q‖^2 := by
  have eq : flipPlane f p - flipPlane f q =
      p-q - (2*⟪p,f⟫ - 2*⟪q,f⟫) • f := by
    unfold flipPlane
    rw [sub_smul]
    abel
  rw [eq,norm_sub_sq_real (p-q),inner_smul_right,inner_sub_left,
    norm_smul,hf,mul_one,Real.norm_eq_abs,sq_abs]
  ring

lemma flip_inner {f : E} (hf : ‖f‖ = 1) (p : E) : ⟪flipPlane f p,f⟫ = -⟪p,f⟫ := by
  rw [flipPlane,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hf]
  ring

/-- A supporting plane containing r centers gives r+2 cross contacts
with a reflected copy after translation. The wedge is only needed at
one of the support centers. -/
theorem mirror_bound {n : ℕ} {a : Fin n → E} (ha : legal a)
    {f : E} (hf : ‖f‖ = 1) (i : Fin n) (hw : wedge a i)
    (hs : ∀ k, ⟪a k,f⟫ ≤ ⟪a i,f⟫) (J : Finset (Fin n))
    (ht : ∀ k ∈ J, ⟪a k,f⟫ = ⟪a i,f⟫) :
    count a + J.card + 2 ≤ c (n+n) := by
  let b := fun j => flipPlane f (a j)
  have hb : legal b := by
    intro j k hjk
    dsimp [b]
    rw [flip_dist hf]
    exact ha _ _ hjk
  have he : count b = count a := by simp only [count,b,hit,flip_dist hf]
  let diag : Fin n ↪ Fin n × Fin n :=
    ⟨fun k => (k,k), fun _ _ h => congrArg Prod.fst h⟩
  have hp (l r) : ⟪a l-b r,f⟫ ≤ ⟪a i-b i,f⟫ := by
    dsimp [b]
    rw [inner_sub_left,inner_sub_left,flip_inner hf,flip_inner hf]
    linarith [hs l,hs r]
  have eq (q) (hq : q ∈ J.map diag) : a q.1 - b q.2 = a i - b i := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hq
    change a j - flipPlane f (a j) = a i - flipPlane f (a i)
    rw [flipPlane,flipPlane,ht j hj,sub_sub_cancel,sub_sub_cancel]
  obtain ⟨t,ht',_,hv⟩ := anchored a b (i,i) hw f hf hp _ eq
  rw [card_map] at hv
  have hh := count_le (n:=n+n) (by simp) (sum_legal ha hb t ht')
  rw [count_sum,he] at hh
  omega

end
end Glue

namespace Glue
open Finset
open scoped RealInnerProductSpace
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
noncomputable section

lemma choose_wedges (n : ℕ) (hn : 3 ≤ n) :
    ∃ a : Fin n → E, legal a ∧ count a = 2*c n ∧ ∀ i, wedge a i := by
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    exact triangle
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨a,ha,he⟩ := best (m+1)
  exact ⟨a,ha,he, fun i => high_degree ha i (min_three (by omega) ha he i)⟩

/-- Five guaranteed new contacts when doubling the order. -/
theorem double (n : ℕ) (hn : 3 ≤ n) : 2 * c n + 5 ≤ c (n+n) := by
  obtain ⟨a,ha,he,hw⟩ := choose_wedges n hn
  obtain ⟨f,i,J,hf,hs,hJ,ht⟩ := support_three hn ha
  have h := mirror_bound ha hf i (hw i) hs J ht
  rw [he,hJ] at h
  omega

/-- Each doubling can use a newly chosen extremizer and plane. -/
theorem powers (n r : ℕ) (hn : 3 ≤ n) :
    2^r * (c n + 5) ≤ c (2^r*n) + 5 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : 3 ≤ 2^r*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hd := double _ h
    rw [pow_succ',mul_assoc,mul_assoc,show 2*(2^r*n) = 2^r*n + 2^r*n from two_mul _]
    omega

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
noncomputable section

/-- Form pairs of n-blocks, recurse with blocks of size 2n, and add
one remaining n-block if the number of blocks was odd. -/
theorem multiple (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    k * (c n + 5) ≤ c (k*n) + 3 + 2*(Nat.digits 2 k).sum := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rw [Nat.digits_def' (by decide : 1 < 2) hk,List.sum_cons]
    by_cases one : k = 1
    · subst k
      simp
    let m := k / 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have h : m < k := by dsimp [m]; omega
    have y := ih m h (n+n) (by omega) hm
    have z : m*((c n + 5)+(c n + 5)) ≤ m*(c (n+n) + 5) :=
      Nat.mul_le_mul_left m (by have := double n hn; omega)
    rw [mul_add m (c n + 5)] at z
    change k * (c n + 5) ≤ c (k*n) + 3 + 2*(k%2+(Nat.digits 2 m).sum)
    have he : m*(n+n) = (m+m)*n := by ring
    rw [he] at y
    rcases (show (k = m+m ∧ k%2 = 0) ∨ (k = m+m+1 ∧ k%2 = 1) by dsimp [m]; omega) with
      ⟨e,f⟩|⟨e,f⟩
    · rw [f,e,add_mul m m]
      omega
    · have hh := joining ((m+m)*n) n
        (hn.trans (Nat.le_mul_of_pos_left _ (by omega))) (by omega)
      rw [f,e,add_mul (m+m),one_mul,add_mul m m,add_mul (m+m) 1 n,one_mul]
      omega

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
noncomputable section

theorem split_cost {n k : ℕ} {x : Fin (k*n) → Fin 3 → ℝ}
    (hp : Packing x) {d : ℕ} (hd : c (k*n) ≤ contacts x + d)
    (g : Fin (k*n) → Fin k) (hg : ∀ l, Fintype.card {i // g i = l} = n) :
    c (k*n) ≤ k * c n + Set.ncard {p : Fin (k*n) × Fin (k*n) |
      p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} + d := by
  have h := inner_mass x hp g
  simp only [hg,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have e := separate x g
  omega

/-- A lower bound for contacts between equal parts, valid from
size three per part and with the full deficit allowance. -/
theorem balanced {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {x : Fin (k*n) → Fin 3 → ℝ} (hp : Packing x)
    {d : ℕ} (hd : c (k*n) ≤ contacts x + d) (g : Fin (k*n) → Fin k)
    (hg : ∀ l, Fintype.card {i // g i = l} = n) :
    5*k ≤ Set.ncard {p : Fin (k*n) × Fin (k*n) |
      p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} +
      d + 3 + 2*(Nat.digits 2 k).sum := by
  have h := split_cost hp hd g hg
  have e := multiple n k hn hk
  rw [mul_add] at e
  omega

theorem balanced_power {n : ℕ} (r : ℕ) (hn : 3 ≤ n)
    {x : Fin (2^r*n) → Fin 3 → ℝ} (hp : Packing x)
    {d : ℕ} (hd : c (2^r*n) ≤ contacts x + d) (g : Fin (2^r*n) → Fin (2^r))
    (hg : ∀ l, Fintype.card {i // g i = l} = n) :
    5*(2^r-1) ≤ Set.ncard {p : Fin (2^r*n) × Fin (2^r*n) |
      p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} + d := by
  have h := split_cost hp hd g hg
  have e := powers n r hn
  rw [mul_add] at e
  omega

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
noncomputable section

lemma rank_capacity {k : ℕ} (w : Fin k → ℕ)
    (hw : ∀ i, 1 ≤ w i) (hk : k ≤ ∑ i, w i) :
    (∑ i, c (w i)) + min (3*((∑ i, w i)-1)) (c (∑ i, w i)) ≤
      c (∑ i, w i) + 3*((∑ i, w i)-k) := by
  by_cases hex : ∃ i, 3 ≤ w i
  · obtain ⟨i,hi⟩ := hex
    have y := add_blocks joining w hw _ hi (univ.erase i)
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      add_sum_erase _ (fun j => c (w j)) (mem_univ i),add_sum_erase _ w (mem_univ i)] at y
    have := i.isLt
    omega
  · have y : (∑ i, (c (w i) + 3)) ≤ ∑ i, 3*w i := by
      exact Finset.sum_le_sum fun i _ => few _ (hw i)
        (by have hi : ¬3 ≤ w i := fun e => hex ⟨i,e⟩; omega)
    rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,← Finset.mul_sum] at y
    omega

/-- The partition bound for the union of three graphic matroids,
valid at every order. The abstract rank theorem is not needed here. -/
theorem rank_bound {n : ℕ} {x : Fin n → Fin 3 → ℝ} (hp : Packing x)
    {d : ℕ} (hd : c n ≤ contacts x + d) (k : ℕ)
    (g : Fin n → Fin k) (hg : Function.Surjective g) :
    min (3*(n-1)) (c n) ≤ 3*(n-k) +
      Set.ncard {p : Fin n × Fin n |
        p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ g p.1 ≠ g p.2} + d := by
  let w := fun l => Fintype.card {i // g i = l}
  have pos (l : Fin k) : 1 ≤ w l := by
    obtain ⟨i,hi⟩ := hg l
    have : Nonempty {i // g i = l} := ⟨⟨i,hi⟩⟩
    exact Fintype.card_pos
  have hw : (∑ l, w l) = n := by
    simpa [w] using Fintype.sum_fiberwise g (fun _ => (1:ℕ))
  have hk : k ≤ n := by simpa using Fintype.card_le_of_surjective g hg
  have cap := rank_capacity w pos (by rwa [hw])
  rw [hw] at cap
  have bound := inner_mass x hp g
  have eq := separate x g
  dsimp only [w] at cap
  omega

end
end Glue

#print axioms Glue.anchored
#print axioms Glue.place
#print axioms Glue.min_three
#print axioms Glue.joining
#print axioms Glue.deficit
#print axioms Glue.partition
#print axioms Glue.conditional
#print axioms Glue.mirror_bound
#print axioms Glue.support_three
#print axioms Glue.double
#print axioms Glue.powers
#print axioms Glue.multiple
#print axioms Glue.balanced
#print axioms Glue.balanced_power
#print axioms Glue.rank_bound
