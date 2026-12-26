import Nut8.Order
import Nut8.Transform

/-!
# Local conditions for the finite search

The first diagonal is of maximum absolute value. Every column
after 0 is discovered in an earlier row. Entries discovering new
vertices are positive and written in weakly decreasing order.
-/

namespace EightOrbits
open Finset
noncomputable section

def Fresh (B : Table) (i j : I) : Prop := ∀ k < i, B k j = 0

structure Canonical (B : Table) : Prop extends Admissible B where
  first : ∀ j, (B j j).natAbs ≤ (B 0 0).natAbs
  pos : ∀ i j, i < j → Fresh B i j → 0 ≤ B i j
  order : ∀ i j k, i < j → j < k → Fresh B i j → Fresh B i k →
    (B i k).natAbs ≤ (B i j).natAbs
  seen : ∀ i, 0 < i → ¬ Fresh B i i

variable {B : Table}

theorem Leading.first (lead : Leading B) (a : Admissible B) (j : I) :
    (B j j).natAbs ≤ (B 0 0).natAbs := by
  let p := Equiv.swap (0 : I) j
  have h := lead 0 0 _ (a.perm p) (fun u v hv => by simp at hv)
  simpa [perm, p] using abs_le h

theorem Leading.pos (lead : Leading B) (a : Admissible B) (i j : I)
    (hi : i < j) (hf : Fresh B i j) : 0 ≤ B i j := by
  let d : I → ℤ := fun k => if k = j then -1 else 1
  have hd : ∀ k, d k = 1 ∨ d k = -1 := fun k => by unfold d; split <;> simp
  have h : priority (switch B d i j) ≤ priority (B i j) := by
    apply lead i j _ (a.switch d hd)
    intro u v he
    have hu : u ≠ j := (lt_of_le_of_lt (he.elim le_of_lt (fun t => t.1.le)) hi).ne
    by_cases hv : v = j
    · subst v
      simp [switch, hf u (by simpa using he)]
    · simp [switch, d, hu, hv]
  simp only [switch, d, if_neg (ne_of_lt hi), if_pos rfl, one_mul, mul_neg_one] at h
  unfold priority at h
  split_ifs at h <;> omega

theorem Leading.order (lead : Leading B) (a : Admissible B) (i j k : I)
    (hi : i < j) (hj : j < k) (fj : Fresh B i j) (fk : Fresh B i k) :
    (B i k).natAbs ≤ (B i j).natAbs := by
  let p := Equiv.swap j k
  have hp (u : I) (hu : u < j) : p u = u :=
    Equiv.swap_apply_of_ne_of_ne hu.ne (hu.trans hj).ne
  have h : priority (perm B p i j) ≤ priority (B i j) := by
    apply lead i j _ (a.perm p)
    intro u v he
    rw [perm, hp u (lt_of_le_of_lt (he.elim le_of_lt (fun t => t.1.le)) hi)]
    by_cases hv : v = j
    · subst v
      rw [show p j = k from Equiv.swap_apply_left _ _, fk u (by simpa using he), fj u (by simpa using he)]
    by_cases hw : v = k
    · subst v
      rw [show p k = j from Equiv.swap_apply_right _ _, fj u (by simpa [hj.not_gt] using he), fk u (by simpa [hj.not_gt] using he)]
    rw [show p v = v from Equiv.swap_apply_of_ne_of_ne hv hw]
  rw [perm, hp i hi, show p j = k from Equiv.swap_apply_left _ _] at h
  exact abs_le h

theorem Leading.later (lead : Leading B) (a : Admissible B) (i j k : I)
    (hi : i ≤ j) (hj : j < k) (fj : Fresh B i j) : Fresh B i k := by
  classical
  let S := univ.filter fun u => u < i ∧ B u k ≠ 0
  intro v hv
  by_contra hne
  have hS : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,hv,hne⟩⟩
  let b := S.min' hS
  obtain ⟨hb,hn⟩ := (mem_filter.mp (S.min'_mem hS)).2
  have hk : Fresh B b k := by
    intro u hu
    by_contra hc
    have hm : b ≤ u := S.min'_le _ (mem_filter.mpr ⟨mem_univ _, hu.trans hb, hc⟩)
    exact hu.not_ge hm
  have h := lead.order a b j k (hb.trans_le hi) hj (fun u hu => fj u (hu.trans hb)) hk
  rw [fj b hb] at h
  exact hn (by simpa using h)

theorem canonical_exists (h : ∃ B, Admissible B) : ∃ B, Canonical B := by
  obtain ⟨B,a,lead⟩ := leading_exists h
  refine ⟨B,a,lead.first a,lead.pos a,lead.order a,fun i hi fi => ?_⟩
  obtain ⟨u,v,hu,hv,he⟩ := crosses a.symm a.line (fun k => k < i)
    ⟨0,hi⟩ ⟨i,lt_irrefl _⟩
  rcases lt_or_eq_of_le (le_of_not_gt hv) with hl|rfl
  · exact he (lead.later a i i v le_rfl hl fi u hu)
  · exact he (fi u hu)

end
end EightOrbits
