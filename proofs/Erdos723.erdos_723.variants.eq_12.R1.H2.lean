import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! One-line extension for order 12, with completion starting from 142 lines.
The 143-line threshold also follows from Dow's embedding theorem
(Discrete Mathematics, 1983, DOI 10.1016/0012-365X(83)90036-5).
The elementary proof here counts pairs of intersecting lines. At 143 lines
with no point of degree 12, the graph of unjoined pairs of degree-11 points
contains a 13-clique, which supplies a new line. The 142-line case uses parity.
The existence of an initial intersecting family of this size remains open. -/

namespace E723

abbrev Point := Fin 157
abbrev Block := Finset Point
abbrev Family := Finset Block
abbrev Size (S : Family) := ∀ b ∈ S, b.card = 13
abbrev Meet (S : Family) := ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

def pencil (S : Family) (x : Point) := S.filter (x ∈ ·)
def deg (S : Family) (x : Point) := (pencil S x).card
def defect (S : Family) (x : Point) := 13 - deg S x
noncomputable def U (S : Family) (x : Point) :=
  open scoped Classical in Finset.univ.filter (fun y : Point => y ≠ x ∧ ¬ ∃ b ∈ S, x ∈ b ∧ y ∈ b)

lemma mem_U {S : Family} {x y : Point} : y ∈ U S x ↔ y ≠ x ∧ ¬ ∃ b ∈ S, x ∈ b ∧ y ∈ b := by classical simp [U]

lemma meet_card {S : Family} (hm : Meet S) {b c : Block} (hb : b ∈ S) (hc : c ∈ S) (hne : b ≠ c) :
    (b ∩ c).card = 1 := by
  simpa only [Finset.card_eq_one_iff_existsUnique, Finset.mem_inter] using hm b hb c hc hne

lemma incidence (S : Family) (D : Block) : (∑ x ∈ D, deg S x) = ∑ b ∈ S, (D ∩ b).card := by
  classical
  simp only [deg, pencil, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

lemma sum_deg {S : Family} (hs : Size S) : (∑ x, deg S x) = 13*S.card := by
  rw [incidence]
  simp [Finset.sum_congr rfl (fun b hb => hs b hb), Nat.mul_comm]

lemma line_sum_sub {S : Family} (hm : Meet S) {b : Block} (hb : b ∈ S) :
    (∑ x ∈ b, (deg S x - 1)) = S.card - 1 := by
  classical
  have hdeg (x : Point) (hx : x ∈ b) : deg S x - 1 = deg (S.erase b) x := by
    have he : pencil (S.erase b) x = (pencil S x).erase b := by ext c; simp [pencil, and_assoc]
    simp [deg, he, Finset.card_erase_of_mem (show b ∈ pencil S x from Finset.mem_filter.mpr ⟨hb,hx⟩)]
  rw [Finset.sum_congr rfl hdeg, incidence]
  have hone (c : Block) (hc : c ∈ S.erase b) : (b ∩ c).card = 1 :=
    meet_card hm hb (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1.symm
  simp [Finset.sum_congr rfl hone, Finset.card_erase_of_mem hb]

lemma sum_pairs {S : Family} (hm : Meet S) :
    (∑ x, deg S x * (deg S x - 1)) = S.card * (S.card-1) := by
  classical
  have pivot (x : Point) : deg S x * (deg S x - 1) =
      ∑ b ∈ S, if x ∈ b then deg S x - 1 else 0 := by
    rw [← Finset.sum_filter]; simp [deg, pencil]
  simp_rw [pivot]
  rw [Finset.sum_comm]
  have hsum (b : Block) (hb : b ∈ S) :
      (∑ x : Point, if x ∈ b then deg S x - 1 else 0) = S.card - 1 := by
    simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using line_sum_sub hm hb
  rw [Finset.sum_congr rfl hsum]
  simp

/-- A set avoiding `x` is covered disjointly by the members of the pencil through `x`. -/
lemma cover {S : Family} (hm : Meet S) (x : Point) (D : Block) (h : x ∉ D) :
    (D \ U S x).card = ∑ b ∈ pencil S x, (D ∩ b).card := by
  classical
  have eq : D \ U S x = (pencil S x).biUnion (D ∩ ·) := by
    ext y
    simp only [Finset.mem_sdiff, mem_U, Finset.mem_biUnion, pencil, Finset.mem_filter, Finset.mem_inter]
    by_cases hy : y ∈ D
    · have hne : y ≠ x := fun eq => h (eq ▸ hy)
      simp only [true_and, hy]
      grind
    · simp [hy]
  rw [eq, Finset.card_biUnion]
  intro a ha b hb hne
  have ha' := Finset.mem_filter.mp (show a ∈ pencil S x from ha)
  have hb' := Finset.mem_filter.mp (show b ∈ pencil S x from hb)
  refine Finset.disjoint_left.mpr ?_
  intro y hya hyb
  have he := (hm a ha'.1 b hb'.1 hne).unique ⟨(Finset.mem_inter.mp hya).2, (Finset.mem_inter.mp hyb).2⟩ ⟨ha'.2, hb'.2⟩
  exact h (he ▸ (Finset.mem_inter.mp hya).1)

lemma card_inter_U {S : Family} (hs : Size S) (hm : Meet S) {b : Block} {x : Point} (hb : b∈S) (hx : x∉b) :
    (b ∩ U S x).card = 13 - deg S x := by
  have hsum := cover hm x b hx
  have one (c : Block) (hc : c ∈ pencil S x) : (b ∩ c).card = 1 := by
    have hc' := Finset.mem_filter.mp hc
    exact meet_card hm hb hc'.1 (fun h => hx (h ▸ hc'.2))
  rw [Finset.sum_congr rfl one] at hsum
  simp at hsum
  have hboth := Finset.card_sdiff_add_card_inter b (U S x)
  rw [hs b hb] at hboth
  dsimp [deg]
  omega

lemma degree_balance {S : Family} (hs : Size S) (hm : Meet S) (x : Point) :
    12 * deg S x + (U S x).card = 156 := by
  classical
  let D := (Finset.univ : Block).erase x
  have hsum := cover hm x D (Finset.notMem_erase _ _)
  have size (b : Block) (hb : b ∈ pencil S x) : (D ∩ b).card = 12 := by
    have hb' := Finset.mem_filter.mp hb
    have eq : D ∩ b = b.erase x := by ext y; simp [D]
    rw [eq, Finset.card_erase_of_mem hb'.2, hs b hb'.1]
  rw [Finset.sum_congr rfl size] at hsum
  simp at hsum
  have hboth := Finset.card_sdiff_add_card_inter D (U S x)
  have hDU : D ∩ U S x = U S x := Finset.inter_eq_right.mpr (by
    intro y hy; simp [D, (mem_U.mp hy).1])
  have hD : D.card = 156 := by simp [D]
  rw [hDU, hD, hsum] at hboth
  simpa [deg, Nat.mul_comm] using hboth

lemma deg_le {S : Family} (hs : Size S) (hm : Meet S) (x : Point) : deg S x ≤ 13 := by
  have h := degree_balance hs hm x
  omega

lemma card_U {S : Family} (hs : Size S) (hm : Meet S) (x : Point) : (U S x).card = 156-12*deg S x := by
  have h := degree_balance hs hm x
  omega

end E723

open scoped BigOperators
namespace E723

/-- The first two incidence moments force a point of degree 12 unless there are exactly 143 lines and every point has degree 11 or 13. -/
theorem classify_degrees (r : Fin 157 → ℕ) (m : ℕ) (lo : 143 ≤ m) (hi : m < 157)
    (bound : ∀ x, r x ≤ 13) (inc : (∑ x, r x) = 13*m)
    (pairs : (∑ x, r x*(r x-1)) = m*(m-1)) :
    (∃ x, r x = 12) ∨ (m = 143 ∧ ∀ x, r x = 11 ∨ r x = 13) := by
  classical
  by_cases ex : ∃ x, r x = 12
  · exact Or.inl ex
  right
  have localBound (x : Fin 157) : 23 * r x ≤ r x * (r x - 1) + 143 := by
    have h := bound x
    have hn : r x ≠ 12 := fun hx => ex ⟨x,hx⟩
    generalize r x = v at h hn ⊢
    interval_cases v <;> omega
  have liftb := Finset.sum_le_sum (s := Finset.univ) (fun x _ => localBound x)
  have eqL : (∑ x, 23 * r x) = 23 * (13*m) := by rw [← Finset.mul_sum, inc]
  have eqR : (∑ x, (r x * (r x - 1) + 143)) = m*(m-1) + 157*143 := by
    rw [Finset.sum_add_distrib, pairs]; simp
  rw [eqL, eqR] at liftb
  have hm : m = 143 := by interval_cases m <;> omega
  refine ⟨hm, fun x => ?_⟩
  have heq : (∑ x, 23 * r x) = ∑ x, (r x * (r x - 1) + 143) := by rw [eqL, eqR, hm]
  have hp := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => localBound i)).mp heq x (Finset.mem_univ _)
  have h := bound x
  generalize r x = v at h hp ⊢
  interval_cases v <;> omega

end E723

namespace E723
open Finset

lemma mem_U_symm (S : Family) {x y : Point} : y ∈ U S x ↔ x ∈ U S y := by
  simp only [mem_U]
  constructor <;> rintro ⟨hne, hn⟩ <;> refine ⟨hne.symm, ?_⟩ <;> rintro ⟨b, hb, h₁, h₂⟩ <;> exact hn ⟨b, hb, h₂, h₁⟩

lemma not_mem_U_self (S : Family) (x : Point) : x ∉ U S x := fun h => ((mem_U).mp h).1 rfl

lemma U_deg11 {S : Family} (hs : Size S) (hm : Meet S) (hdegrees : ∀ x, deg S x = 11 ∨ deg S x = 13)
    {x y : Point} (_hx : deg S x = 11) (hy : y ∈ U S x) : deg S y = 11 := by
  rcases hdegrees y with h | h
  · exact h
  have hc := card_U hs hm y
  rw [h] at hc
  have hp := Finset.card_pos.mpr ⟨x, (mem_U_symm S).mp hy⟩
  omega

private lemma g_pencil_inter (S : Family) (hm : Meet S) (q y : Point) (hne : y ≠ q) :
    ((pencil S q).filter (y ∈ ·)).card = (if y ∈ U S q then 0 else 1) := by
  classical
  split_ifs with hu
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    simp only [pencil, Finset.mem_filter] at hb
    exact ((mem_U).mp hu).2 ⟨b, hb.1.1, hb.1.2, hb.2⟩
  · have hex : ∃ b ∈ S, q ∈ b ∧ y ∈ b := by
      by_contra h
      exact hu ((mem_U).mpr ⟨hne, h⟩)
    obtain ⟨b, hb, hq, hy⟩ := hex
    apply Finset.card_eq_one.mpr
    refine ⟨b, ?_⟩
    ext c
    simp only [pencil, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hc, hqc⟩, hyc⟩
      by_contra h
      exact hne ((hm c hc b hb h).unique ⟨hyc, hy⟩ ⟨hqc, hq⟩)
    · rintro rfl
      exact ⟨⟨hb,hq⟩,hy⟩

private lemma gcount {α : Type*} [DecidableEq α] (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ A, if p a then 1 else 0 : Nat) = (A.filter p).card := by
  rw [← Finset.sum_filter]
  simp

/-- Count the incidences of the unjoined neighbors of p with lines through q in two ways. The resulting common-neighbor counts are 12 and 4. -/
private lemma g_common_formula {S : Family} (hs : Size S) (hm : Meet S) {p q : Point}
    (hp : deg S p = 11) (hq : deg S q = 11) (hne : p ≠ q) :
    (U S p ∩ U S q).card = (if q ∈ U S p then 12 else 4) := by
  classical
  let A := U S p
  let Q := pencil S q
  have hQ : Q.card = 11 := hq
  have hA : A.card = 24 := by simpa [A,hp] using card_U hs hm p
  let T := ∑ b ∈ Q, (b ∩ A).card
  have hT₁ : T = 2 * (Q.filter (p ∉ ·)).card := by
    calc T = ∑ b ∈ Q, (if p ∉ b then 2 else 0) := by
          apply Finset.sum_congr rfl
          intro b hb
          obtain ⟨hbS, _⟩ := Finset.mem_filter.mp (show b ∈ S.filter (q ∈ ·) from hb)
          by_cases h : p ∈ b
          · have he : b ∩ A = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro y hy
              obtain ⟨hyb, hya⟩ := Finset.mem_inter.mp hy
              exact ((mem_U).mp hya).2 ⟨b, hbS, h, hyb⟩
            simp [he, h]
          · simpa [h, hp, A] using card_inter_U hs hm hbS h
       _ = _ := by rw [← Finset.sum_filter]; simp [Nat.mul_comm]
  have hT₂ : T = (A.filter (· ∉ U S q)).card + (if q ∈ A then 10 else 0) := by
    calc T = ∑ b ∈ Q, ∑ y ∈ A, (if y ∈ b then 1 else 0 : Nat) := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [gcount]
          congr 1
          ext y
          simp [and_comm]
       _ = ∑ y ∈ A, ((Q.filter (y ∈ ·)).card) := by
           rw [Finset.sum_comm]; simp only [gcount]
       _ = ∑ y ∈ A, ((if y ∉ U S q then 1 else 0) + (if q = y then 10 else 0)) := by
           apply Finset.sum_congr rfl
           intro y hy
           by_cases h : q = y
           · subst y
             have he : Q.filter (q ∈ ·) = Q := by
               ext b
               simp [Q, pencil]
             simp [he, hQ, not_mem_U_self]
           · rw [g_pencil_inter S hm q y (Ne.symm h)]
             split_ifs <;> simp_all
       _ = _ := by rw [Finset.sum_add_distrib, gcount]; simp
  have hpencil := g_pencil_inter S hm q p hne
  have hf := Finset.card_filter_add_card_filter_not (s := Q) (p ∈ ·)
  have hg := Finset.card_filter_add_card_filter_not (s := A) (· ∈ U S q)
  have hinter : A.filter (· ∈ U S q) = U S p ∩ U S q := by ext; simp [A]
  rw [hinter] at hg
  change (Q.filter (p ∈ ·)).card = _ at hpencil
  by_cases h : q ∈ U S p
  · have h' := (mem_U_symm S).mp h
    have hAq : q ∈ A := h
    simp only [hAq, h, h', if_true] at hpencil hT₂ ⊢
    omega
  · have h' : p ∉ U S q := fun hyp => h ((mem_U_symm S).mpr hyp)
    have hAq : q ∉ A := h
    simp only [hAq, h, h', if_false] at hpencil hT₂ ⊢
    omega

theorem card_common_adj {S : Family} (hs : Size S) (hm : Meet S) {p q : Point}
    (hp : deg S p = 11) (hq : deg S q = 11) (h : q ∈ U S p) : (U S p ∩ U S q).card = 12 := by
  classical
  simpa [h] using g_common_formula hs hm hp hq ((mem_U).mp h).1.symm

theorem card_common_nonadj {S : Family} (hs : Size S) (hm : Meet S) {p q : Point}
    (hp : deg S p = 11) (hq : deg S q = 11) (hne : p ≠ q) (h : q ∉ U S p) : (U S p ∩ U S q).card = 4 := by
  classical
  simpa [h] using g_common_formula hs hm hp hq hne

end E723

namespace E723

/-- In the triangle-free local complement, the neighborhoods of adjacent vertices are disjoint independent 11-sets. One of the two remaining vertices enlarges one of these sets. -/
theorem local_independent12 (V : Finset (Fin 157)) (N : Fin 157 → Finset (Fin 157))
    (size : V.card = 24) (sub : ∀ x ∈ V, N x ⊆ V) (deg : ∀ x ∈ V, (N x).card = 11)
    (sym : ∀ x ∈ V, ∀ y ∈ N x, x ∈ N y)
    (tri : ∀ x ∈ V, ∀ y ∈ N x, ∀ z ∈ N x, z ∉ N y) :
    ∃ C : Finset (Fin 157), C ⊆ V ∧ C.card = 12 ∧ ∀ x ∈ C, ∀ y ∈ C, y ∉ N x := by
  classical
  have disj (x) (hx : x ∈ V) (y) (hy : y ∈ N x) : Disjoint (N x) (N y) :=
    Finset.disjoint_left.mpr fun z hz => tri x hx y hy z hz
  have comp (x) (hx : x ∈ V) (y) (hy : y ∈ N x) : (V \ (N x ∪ N y)).card = 2 := by
    have hyV := sub x hx hy
    have hu : N x ∪ N y ⊆ V := Finset.union_subset (sub x hx) (sub y hyV)
    have h := Finset.card_sdiff_add_card_eq_card hu
    rw [Finset.card_union_of_disjoint (disj x hx y hy), deg x hx, deg y hyV, size] at h
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
  obtain ⟨y, hxy⟩ := Finset.card_pos.mp (show 0 < (N x).card by rw [deg x hx]; decide)
  have hy := sub x hx hxy
  have hyx := sym x hx y hxy
  have hrC := comp x hx y hxy
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (V \ (N x ∪ N y)).card by omega)
  obtain ⟨hrV,hrxy⟩ := Finset.mem_sdiff.mp hr
  have hnotx : r ∉ N x := fun hrx => hrxy (Finset.mem_union_left _ hrx)
  have hnoty : r ∉ N y := fun hry => hrxy (Finset.mem_union_right _ hry)
  have small (a b : Fin 157) (ha : a ∈ V) (hab : b ∈ N a)
      (s : Fin 157) (hs : s ∈ N a) (hrs : s ∈ N r) :
      (N b ∩ N r).card ≤ 2 := by
    have hsC := comp a ha s hs
    have inc : N b ∩ N r ⊆ V \ (N a ∪ N s) := by
      intro t ht
      obtain ⟨htb,htr⟩ := Finset.mem_inter.mp ht
      refine Finset.mem_sdiff.mpr ⟨sub r hrV htr, ?_⟩
      intro ht'
      rcases Finset.mem_union.mp ht' with hta | hts
      · exact tri a ha b hab t hta htb
      · exact tri r hrV s hrs t htr hts
    exact (Finset.card_le_card inc).trans hsC.le
  have finish (a : Fin 157) (ha : a ∈ V) (hrn : r ∉ N a)
      (hmiss : ∀ z ∈ N a, z ∉ N r) :
      ∃ C : Finset (Fin 157), C ⊆ V ∧ C.card = 12 ∧ ∀ x ∈ C, ∀ y ∈ C, y ∉ N x := by
    have nonloop : r ∉ N r := fun h => tri r hrV r h r h h
    refine ⟨insert r (N a), Finset.insert_subset hrV (sub a ha), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hrn, deg a ha]
    · intro u hu v hv
      rcases Finset.mem_insert.mp hu with hur | hua
      · rw [hur]
        rcases Finset.mem_insert.mp hv with hvr | hva
        · simpa [hvr] using nonloop
        · exact hmiss v hva
      · rcases Finset.mem_insert.mp hv with hvr | hva
        · rw [hvr]
          exact fun hru => hmiss u hua (sym u (sub a ha hua) r hru)
        · exact tri a ha u hua v hva
  by_cases h₁ : ∀ z ∈ N x, z ∉ N r
  · exact finish x hx hnotx h₁
  by_cases h₂ : ∀ z ∈ N y, z ∉ N r
  · exact finish y hy hnoty h₂
  push Not at h₁ h₂
  obtain ⟨s, hs, hrs⟩ := h₁
  obtain ⟨t, ht, hrt⟩ := h₂
  have hA := small y x hy hyx t ht hrt
  have hB := small x y hx hxy s hs hrs
  have inc : N r ⊆ ((N x ∩ N r) ∪ (N y ∩ N r)) ∪ (V \ (N x ∪ N y)) := by
    intro z hz
    by_cases hzX : z ∈ N x
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzX,hz⟩))
    by_cases hzY : z ∈ N y
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzY,hz⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨sub r hrV hz, by simp [hzX,hzY]⟩)
  have hd := deg r hrV
  have hc := Finset.card_le_card inc
  have hu := Finset.card_union_le ((N x ∩ N r) ∪ (N y ∩ N r)) (V \ (N x ∪ N y))
  have hu' := Finset.card_union_le (N x ∩ N r) (N y ∩ N r)
  omega

end E723

namespace E723

private theorem no_three_large {W A B C : Finset (Fin 157)}
    (hW : W.card = 24) (hA : A ⊆ W) (hB : B ⊆ W) (hC : C ⊆ W)
    (a : A.card = 13) (b : B.card = 13) (c : C.card = 13)
    (ab : (A ∩ B).card ≤ 3) (ac : (A ∩ C).card ≤ 3) (bc : (B ∩ C).card ≤ 3) : False := by
  have hu := Finset.card_le_card (Finset.union_subset (Finset.union_subset hA hB) hC)
  have hab := Finset.card_union_add_card_inter A B
  have habc := Finset.card_union_add_card_inter (A ∪ B) C
  have hs : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hab', hc⟩
    rcases Finset.mem_union.mp hab' with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hc⟩)
  have hsub := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  omega

/-- Three mutually nonadjacent neighbors would have closed local neighborhoods of size 13 inside a 24-set, with pairwise intersections of size at most 3. The local complement is therefore triangle-free. -/
theorem clique13
    (V : Finset (Fin 157)) (U : Fin 157 → Finset (Fin 157))
    (hne : V.Nonempty) (sub : ∀ x ∈ V, U x ⊆ V)
    (irr : ∀ x ∈ V, x ∉ U x) (sym : ∀ x ∈ V, ∀ y ∈ U x, x ∈ U y)
    (deg : ∀ x ∈ V, (U x).card = 24)
    (adj : ∀ x ∈ V, ∀ y ∈ U x, (U x ∩ U y).card = 12)
    (nonadj : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → y ∉ U x → (U x ∩ U y).card = 4) :
    ∃ C : Finset (Fin 157), C ⊆ V ∧ C.card = 13 ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y ∈ U x := by
  obtain ⟨x, hx⟩ := hne
  let W := U x
  let F (a : Fin 157) := insert a (W ∩ U a)
  let N (a : Fin 157) := W \ F a
  have hWV : W ⊆ V := sub x hx
  have nx : x ∉ W := irr x hx
  have fsub {a} (ha : a ∈ W) : F a ⊆ W := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ha
    · exact (Finset.mem_inter.mp hp').1
  have fsize {a} (ha : a ∈ W) : (F a).card = 13 := by
    have ha' : a ∉ W ∩ U a := fun h => irr a (hWV ha) (Finset.mem_inter.mp h).2
    change (insert a (W ∩ U a)).card = 13
    rw [Finset.card_insert_of_notMem ha', adj x hx a ha]
  have nmem {a p} : p ∈ N a ↔ p ∈ W ∧ p ≠ a ∧ p ∉ U a := by
    simp only [N, F, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter]
    tauto
  have nsize (a) (ha : a ∈ W) : (N a).card = 11 := by
    change (W \ F a).card = 11
    rw [Finset.card_sdiff_of_subset (fsub ha), fsize ha, show W.card = 24 from deg x hx]
  have nsym (a) (ha : a ∈ W) (b) (hb : b ∈ N a) : a ∈ N b := by
    obtain ⟨_, hne', hnot⟩ := nmem.mp hb
    exact nmem.mpr ⟨ha, Ne.symm hne', fun h => hnot (sym b (hWV (nmem.mp hb).1) a h)⟩
  have fcap {a b} (ha : a ∈ W) (hb : b ∈ N a) : (F a ∩ F b).card ≤ 3 := by
    obtain ⟨hbW, hba, hbU⟩ := nmem.mp hb
    have haU : a ∉ U b := fun h => hbU (sym b (hWV hbW) a h)
    have hbound : F a ∩ F b ⊆ (U a ∩ U b).erase x := by
      intro p hp
      obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp hp
      have hpW := fsub ha ha'
      refine Finset.mem_erase.mpr ⟨fun e => nx (e ▸ hpW), Finset.mem_inter.mpr ?_⟩
      constructor
      · rcases Finset.mem_insert.mp ha' with e | h
        · subst p
          rcases Finset.mem_insert.mp hb' with e | h
          · exact False.elim (hba e.symm)
          · exact False.elim (haU (Finset.mem_inter.mp h).2)
        · exact (Finset.mem_inter.mp h).2
      · rcases Finset.mem_insert.mp hb' with e | h
        · subst p
          rcases Finset.mem_insert.mp ha' with e | h
          · exact False.elim (hba e)
          · exact False.elim (hbU (Finset.mem_inter.mp h).2)
        · exact (Finset.mem_inter.mp h).2
    have hh := Finset.card_le_card hbound
    have hxI : x ∈ U a ∩ U b := Finset.mem_inter.mpr ⟨sym x hx a ha, sym x hx b hbW⟩
    rw [Finset.card_erase_of_mem hxI, nonadj a (hWV ha) b (hWV hbW) (Ne.symm hba) hbU] at hh
    exact hh
  have tri (a) (ha : a ∈ W) (b) (hb : b ∈ N a) (c) (hc : c ∈ N a) : c ∉ N b := by
    intro hbc
    have hbW := (nmem.mp hb).1
    have hcW := (nmem.mp hc).1
    exact no_three_large (deg x hx) (fsub ha) (fsub hbW) (fsub hcW)
      (fsize ha) (fsize hbW) (fsize hcW) (fcap ha hb) (fcap ha hc) (fcap hbW hbc)
  obtain ⟨C, hC, sc, hind⟩ := local_independent12 W N (deg x hx) (fun _ _ _ hp => (nmem.mp hp).1) nsize nsym tri
  have nxC : x ∉ C := fun h => nx (hC h)
  refine ⟨insert x C, Finset.insert_subset hx (hC.trans hWV), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem nxC, sc]
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with ea | hca
    · rcases Finset.mem_insert.mp hb with eb | hcb
      · exact False.elim (hab (ea.trans eb.symm))
      · simpa only [ea] using (hC hcb)
    · rcases Finset.mem_insert.mp hb with eb | hcb
      · rw [eb]
        exact sym _ hx _ (hC hca)
      · by_contra hn
        exact hind a hca b hcb (nmem.mpr ⟨hC hcb, Ne.symm hab, hn⟩)

end E723

namespace E723

theorem exceptional_clique {S : Family} (hs : Size S) (hm : Meet S) (hc : S.card = 143)
    (hdegrees : ∀ x, deg S x = 11 ∨ deg S x = 13) :
    ∃ C : Block, C.card = 13 ∧ (∀ x ∈ C, deg S x = 11) ∧
       ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y ∈ U S x := by
  classical
  let V : Block := Finset.univ.filter (fun x => deg S x = 11)
  have hv {x : Point} : x ∈ V ↔ deg S x = 11 := by simp [V]
  have hne : V.Nonempty := by
    by_contra hn
    have h13 (p : Point) : deg S p = 13 := (hdegrees p).resolve_left (fun h => hn ⟨p, hv.mpr h⟩)
    have hd := sum_deg hs
    simp only [h13, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hc] at hd
    contradiction
  have sub (p : Point) (hp : p ∈ V) : U S p ⊆ V := by
    intro q hq
    exact hv.mpr (U_deg11 hs hm hdegrees (hv.mp hp) hq)
  obtain ⟨C, hCV, hsize, hcl⟩ := clique13 V (U S) hne sub (fun x _ => not_mem_U_self S x)
    (fun _ _ _ h => (mem_U_symm S).mp h)
    (fun x hx => by rw [card_U hs hm x, hv.mp hx])
    (fun x hx y hy => card_common_adj hs hm (hv.mp hx) (hv.mp (sub x hx hy)) hy)
    (fun _ hx _ hy => card_common_nonadj hs hm (hv.mp hx) (hv.mp hy))
  exact ⟨C, hsize, fun _ hx => hv.mp (hCV hx), hcl⟩

end E723

namespace E723

/-- Adjoin a transversal of all old blocks. -/
theorem extend_with_block {S : Family} (hs : Size S) (hm : Meet S) (C : Block)
    (hc : C.card = 13) (htrans : ∀ b ∈ S, ∃! x, x ∈ b ∧ x ∈ C) :
    ∃ T : Family, S ⊆ T ∧ T.card = S.card + 1 ∧ Size T ∧ Meet T := by
  classical
  have fresh : C ∉ S := by
    intro h
    have h1 : C.card = 1 := Finset.card_eq_one_iff_existsUnique.mpr (by simpa using htrans C h)
    omega
  refine ⟨insert C S, Finset.subset_insert _ _, Finset.card_insert_of_notMem fresh, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact hc
    · exact hs _ h
  · intro b hb c hcc hbc
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · rcases Finset.mem_insert.mp hcc with rfl | hcc
      · exact (hbc rfl).elim
      · simpa only [and_comm] using htrans _ hcc
    · rcases Finset.mem_insert.mp hcc with rfl | hcc
      · exact htrans _ hbS
      · exact hm b hbS c hcc hbc

/-- A point of degree twelve determines the unique missing line through it. -/
theorem extend_deg12 {S : Family} (hs : Size S) (hm : Meet S) {x : Point}
    (hd : deg S x = 12) :
    ∃ T : Family, S ⊆ T ∧ T.card = S.card + 1 ∧ Size T ∧ Meet T := by
  classical
  have hx : x ∉ U S x := by simp [U]
  have hU := card_U hs hm x
  rw [hd] at hU
  apply extend_with_block hs hm (insert x (U S x)) (by rw [Finset.card_insert_of_notMem hx, hU])
  intro b hb
  by_cases hxb : x ∈ b
  · refine ⟨x, ⟨hxb, Finset.mem_insert_self _ _⟩, ?_⟩
    rintro y ⟨hyb, hy⟩
    rcases Finset.mem_insert.mp hy with he | hy
    · exact he
    · have hy' := (Finset.mem_filter.mp (show y ∈ U S x from hy)).2.2
      exact (hy' ⟨b, hb, hxb, hyb⟩).elim
  · have hi := card_inter_U hs hm hb hxb
    rw [hd] at hi
    have hu := Finset.card_eq_one_iff_existsUnique.mp hi
    obtain ⟨y, hy, hyu⟩ := hu
    obtain ⟨hyb, hyU⟩ := Finset.mem_inter.mp hy
    refine ⟨y, ⟨hyb, Finset.mem_insert_of_mem hyU⟩, ?_⟩
    rintro z ⟨hzb, hz⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (hxb hzb).elim
    · exact hyu _ (Finset.mem_inter.mpr ⟨hzb, hz⟩)

/-- Thirteen mutually unjoined points of degree eleven meet the 143 old blocks
in thirteen disjoint pencils, hence form a new block. -/
theorem extend_clique {S : Family} (hs : Size S) (hm : Meet S) {C : Block}
    (hc : C.card = 13) (hsize : S.card = 143) (hdeg : ∀ x ∈ C, deg S x = 11)
    (hun : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y ∈ U S x) :
    ∃ T : Family, S ⊆ T ∧ T.card = S.card + 1 ∧ Size T ∧ Meet T := by
  classical
  let pencil := fun x : Point => S.filter (x ∈ ·)
  have alone {b : Block} (hb : b ∈ S) {x y : Point} (hx : x ∈ C) (hy : y ∈ C)
      (hxb : x ∈ b) (hyb : y ∈ b) : x = y := by
    by_contra hne
    have h := hun x hx y hy hne
    exact (Finset.mem_filter.mp (show y ∈ U S x from h)).2.2 ⟨b,hb,hxb,hyb⟩
  have dis : (C : Set Point).PairwiseDisjoint pencil := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro b hbx hby
    obtain ⟨hb, hxb⟩ := Finset.mem_filter.mp hbx
    exact hxy (alone hb hx hy hxb (Finset.mem_filter.mp hby).2)
  have count : (C.biUnion pencil).card = S.card := by
    rw [Finset.card_biUnion dis, hsize]
    calc
      _ = ∑ _ ∈ C, (11 : Nat) := Finset.sum_congr rfl (fun x hx => hdeg x hx)
      _ = 143 := by simp [hc]
  have cover : C.biUnion pencil = S := Finset.eq_of_subset_of_card_le (by
    intro b hb
    obtain ⟨x, _, hxb⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hxb).1) count.ge
  apply extend_with_block hs hm C hc
  intro b hb
  obtain ⟨x,hx,hbx⟩ := Finset.mem_biUnion.mp (show b ∈ C.biUnion pencil by rwa [cover])
  have hxb := (Finset.mem_filter.mp hbx).2
  exact ⟨x, ⟨hxb, hx⟩, fun y hy => alone hb hy.2 hx hy.1 hxb⟩

end E723

open scoped BigOperators
namespace E723

set_option maxRecDepth 4096 in
/-- With 142 lines and no degree-12 point, the two moment identities allow at most five points of even degree. -/
theorem even_degree_count_142 (r : Fin 157 → ℕ)
    (bound : ∀ x, r x ≤ 13) (inc : (∑ x, r x) = 13*142)
    (pairs : (∑ x, r x*(r x-1)) = 142*141)
    (no12 : ∀ x, r x ≠ 12) :
    (Finset.univ.filter (fun x => r x % 2 = 0)).card ≤ 5 := by
  classical
  have pointwise (x : Fin 157) : 23 * r x + (if r x % 2 = 0 then 3 else 0) ≤
      r x * (r x - 1) + 143 := by
    have h := bound x
    have h' := no12 x
    generalize r x = a at h h' ⊢
    interval_cases a <;> norm_num at *
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pointwise x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, inc, Finset.sum_add_distrib, pairs,
    ← Finset.sum_filter] at h
  simp at h
  omega

theorem even_degree_on_line_142 (r : Fin 157 → ℕ) (b : Finset (Fin 157))
    (h : (∑ x ∈ b, (r x - 1)) = 141) : ∃ x ∈ b, r x % 2 = 0 := by
  by_contra! hodd
  have hd : (∑ x ∈ b, (r x - 1)) = 2 * ∑ x ∈ b, ((r x-1)/2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x hx => by specialize hodd x hx; omega)
  omega

theorem degree_twelve_142 (S : Finset (Finset (Fin 157))) (hsize : S.card = 142)
    (r : Fin 157 → ℕ) (bound : ∀ x, r x ≤ 13) (inc : (∑ x, r x) = 13*142)
    (pairs : (∑ x, r x*(r x-1)) = 142*141)
    (onLine : ∀ b ∈ S, (∑ x ∈ b, (r x - 1)) = 141)
    (dbl : ∀ D : Finset (Fin 157), (∑ x ∈ D, r x) = ∑ b ∈ S, (D ∩ b).card) :
    ∃ x, r x = 12 := by
  classical
  by_contra! no12
  let D : Finset (Fin 157) := Finset.univ.filter (fun x => r x % 2 = 0)
  have hD : D.card ≤ 5 := even_degree_count_142 r bound inc pairs no12
  have hup : (∑ x ∈ D, r x) ≤ D.card * 10 := by
    calc
      _ ≤ ∑ _x ∈ D, 10 := Finset.sum_le_sum (fun x hx => by
        have hp := (Finset.mem_filter.mp hx).2
        specialize no12 x
        specialize bound x
        omega)
      _ = _ := by simp
  have lo : S.card ≤ ∑ b ∈ S, (D ∩ b).card := by
    calc
      S.card = ∑ _b ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun b hb => by
        obtain ⟨x, hx, hx0⟩ := even_degree_on_line_142 r b (onLine b hb)
        exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩, hx⟩⟩)
  rw [← dbl D, hsize] at lo
  omega

/-- Every intersecting 142-line partial plane of order twelve has a one-line extension. -/
theorem extend_142 {S : Family} (hs : Size S) (hm : Meet S) (hc : S.card = 142) :
    ∃ T : Family, S ⊆ T ∧ T.card = 143 ∧ Size T ∧ Meet T := by
  obtain ⟨x, hx⟩ := degree_twelve_142 S hc (deg S) (deg_le hs hm)
    (by simpa only [hc] using sum_deg hs)
    (by simpa only [hc] using sum_pairs hm)
    (fun b hb => by simpa only [hc] using line_sum_sub hm hb) (incidence S)
  obtain ⟨T, hT, hcard, hTs, hTm⟩ := extend_deg12 hs hm hx
  exact ⟨T, hT, by omega, hTs, hTm⟩

end E723

namespace E723

/-- Add a line to an intersecting family that is at most fourteen lines short. -/
theorem extend_step (S : Family) (lo : 143 ≤ S.card) (hi : S.card < 157)
    (hs : Size S) (hm : Meet S) :
    ∃ T : Family, S ⊆ T ∧ T.card = S.card + 1 ∧ Size T ∧ Meet T := by
  rcases classify_degrees (deg S) S.card lo hi (deg_le hs hm) (sum_deg hs) (sum_pairs hm) with
    ⟨x,hx⟩ | ⟨hsize,hd⟩
  · exact extend_deg12 hs hm hx
  · obtain ⟨C,hcard,hdeg,hcl⟩ := exceptional_clique hs hm hsize hd
    exact extend_clique hs hm hcard hsize hdeg hcl

/-- Preserve the supplied lines while extending all the way to 157 lines. -/
theorem complete_from_142 (S : Family) (lo : 142 ≤ S.card) (hi : S.card ≤ 157)
    (hs : Size S) (hm : Meet S) :
    ∃ T : Family, S ⊆ T ∧ T.card = 157 ∧ Size T ∧ Meet T := by
  generalize hd : 157 - S.card = d
  induction d generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, by omega, hs, hm⟩
  | succ d ih =>
    have hstep : ∃ T : Family, S ⊆ T ∧ T.card = S.card+1 ∧ Size T ∧ Meet T := by
      by_cases h : S.card = 142
      · simpa only [h] using extend_142 hs hm h
      · exact extend_step S (by omega) (by omega) hs hm
    obtain ⟨T,hST,hT,hTs,hTm⟩ := hstep
    obtain ⟨C,hTC,hC,hCs,hCm⟩ := ih T (by omega) (by omega) hTs hTm (by omega)
    exact ⟨C, Finset.Subset.trans hST hTC, hC, hCs, hCm⟩

end E723

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R1.H2 := E723.extend_step
