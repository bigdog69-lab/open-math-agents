import Nut8.Canonical
import Nut8.Packed
import Nut8.Cover

/-!
# Prefixes of the upper triangle

Before processing (i,j), every pair incident to an earlier row and
each pair (i,k) with k < j is filled in both orientations. We track
exact partial row weights and the remaining upper bound for the
entries to vertices being discovered in this row.
-/
namespace EightOrbits.Check
open Finset

abbrev past (i j k l : ℕ) : Prop :=
  k < i ∨ l < i ∨ (k = i ∧ l < j) ∨ (l = i ∧ k < j)

def spent (B : Table) (i j : ℕ) (x : I) :=
  ∑ y : I, if past i j x.val y.val then (B x y).natAbs else 0

def code (v : ℤ) : ℕ := (v+2).toNat

theorem code_le {v : ℤ} (h : v.natAbs ≤ 2) : code v ≤ 4 := by
  unfold code
  omega

theorem code_int {v : ℤ} (h : v.natAbs ≤ 2) : (code v : ℤ) = v + 2 := by
  unfold code
  omega

theorem weight {v : ℤ} (h : v.natAbs ≤ 2) : magnitude (code v) = v.natAbs := by
  change ((v+2).toNat - 2) + (2 - (v+2).toNat) = _
  omega

theorem prior (i j k l : ℕ) (hij : i ≤ j) (_hj : j < 8) (hk : k < 8) (hl : l < 8) :
    past (nextI i j) (nextJ i j) k l ↔
      past i j k l ∨ (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  simp only [past, nextI, nextJ, Nat.beq_eq, Nat.add_eq]
  split <;> omega

theorem spent_le {B : Table} (a : Admissible B) (i j : ℕ) (x : I) : spent B i j x ≤ 3 := by
  rw [← a.rows x]
  exact sum_le_sum fun y _ => by split <;> omega

theorem spent_full {B : Table} (a : Admissible B) {i : ℕ} (j : ℕ)
    {x : I} (h : x.val < i) : spent B i j x = 3 := by
  simpa [spent,past,h] using a.rows x

theorem spent_step {B : Table} (a : Admissible B)
    (i j : I) (hij : i.val ≤ j.val) (x : I) :
    spent B (nextI i.val j.val) (nextJ i.val j.val) x =
      spent B i.val j.val x +
        if x.val = i.val ∨ x.val = j.val then (B i j).natAbs else 0 := by
  let t := if x = i then j else i
  let w := if x.val = i.val ∨ x.val = j.val then (B i j).natAbs else 0
  have hw : w = ∑ y : I, if y = t then w else 0 := by simp
  change _ = _ + w
  rw [hw, spent, spent, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [prior i.val j.val x.val y.val hij j.isLt x.isLt y.isLt]
  by_cases hxi : x = i
  · subst x
    simp only [w, t, if_pos rfl, true_or, if_true]
    by_cases hyj : y = j
    · subst y
      simp [past, not_lt.mpr hij]
      intro he hl; exact (hl.ne (Fin.ext he.symm)).elim
    · have hn : y.val ≠ j.val := fun he => hyj (Fin.ext he)
      have hne : ¬(i.val = j.val ∧ y.val = i.val) := by omega
      simp [hyj,hn,hne]
  · have hn : x.val ≠ i.val := fun he => hxi (Fin.ext he)
    simp only [w, t, if_neg hxi, hn, false_and, false_or]
    by_cases hxj : x = j
    · subst x
      by_cases hyi : y = i
      · subst y
        simp [past, not_lt.mpr hij, hn, a.symm j i]
      · have hm : y.val ≠ i.val := fun he => hyi (Fin.ext he)
        simp [hm,hyi]
    · have hm : x.val ≠ j.val := fun he => hxj (Fin.ext he)
      simp [hm]

theorem spent_zero {B : Table} (a : Admissible B) {i j : I}
    (h : spent B i.val j.val j = 0) : Fresh B i j := by
  intro k hk
  have hl := single_le_sum
    (f := fun y : I => if past i.val j.val j.val y.val then (B j y).natAbs else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ k)
  have hm : past i.val j.val j.val k.val := Or.inr (Or.inl hk)
  rw [if_pos hm] at hl
  unfold spent at h
  have he : B j k = 0 := by omega
  exact (a.symm k j).trans he

end EightOrbits.Check
