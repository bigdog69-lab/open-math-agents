import Nut8.Prefix
import Nut8.Path

namespace EightOrbits.Check
open Finset

structure Fits (B : Table) (i j b u c : ℕ) : Prop where
  mat : ∀ x y : I, getB b x.val y.val =
    if past i j x.val y.val then code (B x y) else 0
  row : ∀ x : I, used u x.val = spent B i j x
  cap : ∀ x y : I, x.val = i → j ≤ y.val → x < y → Fresh B x y → (B x y).natAbs ≤ c

variable {B : Table} {b u c : ℕ}

theorem Fits.start (a : Canonical B) : Fits B 0 0 0 0 2 := by
  refine ⟨?_,?_,fun x y _ _ _ _ => a.bound x y⟩
  · intro x y
    simp [getB_eq, digit, past]
  · intro x
    simp [used_eq, digit, spent, past]

theorem Fits.finish (a : Canonical B) (f : Fits B 8 8 b u c) : Represents b B := by
  intro x y
  rw [f.mat x y, if_pos (Or.inl x.isLt), code_int (a.bound x y)]

variable {i j : I}

theorem Fits.budget (a : Canonical B) (hij : i.val ≤ j.val)
    (f : Fits B i.val j.val b u c) :
    used u i.val + (B i j).natAbs ≤ 3 ∧ used u j.val + (B i j).natAbs ≤ 3 ∧
      (j.val = 7 → used u i.val + (B i j).natAbs = 3) := by
  have he (x : I) (h : x.val = i.val ∨ x.val = j.val) :
      spent B (nextI i.val j.val) (nextJ i.val j.val) x =
        used u x.val + (B i j).natAbs := by
    rw [spent_step a.toAdmissible i j hij, if_pos h, f.row]
  rw [← he i (Or.inl rfl), ← he j (Or.inr rfl)]
  refine ⟨spent_le a.toAdmissible _ _ _,spent_le a.toAdmissible _ _ _,fun hj => ?_⟩
  exact spent_full a.toAdmissible _ (by simp [nextI,hj])

theorem beqF (x y : ℕ) : Nat.beq x y = false ↔ x ≠ y := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem Fits.accept (a : Canonical B) (hij : i.val ≤ j.val)
    (f : Fits B i.val j.val b u c) :
    allowed i.val j.val b u c (code (B i j)) = true := by
  obtain ⟨h1,h2,h3⟩ := f.budget a hij
  have hw := weight (a.bound i j)
  simp only [allowed, hw, Nat.add_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  refine ⟨⟨⟨h1,h2⟩,?_⟩,?_⟩
  · split
    · next h => exact Nat.beq_eq.mpr (h3 h)
    · rfl
  · by_cases h : i.val = j.val
    · have he := Fin.ext h
      subst j
      rw [if_pos rfl]
      have hn : code (B i i) ≠ 1 := by have := a.diag i; unfold code; omega
      simp only [Bool.and_eq_true, Bool.not_eq_true', beqF]
      refine ⟨hn, ?_⟩
      by_cases hi : i.val = 0
      · simp [hi]
      · have hz : used u i.val ≠ 0 := by
          intro h
          rw [f.row] at h
          exact a.seen i (show 0 < i.val by omega) (spent_zero a.toAdmissible h)
        have hb : getB b 0 0 = code (B 0 0) := by
          have e := f.mat 0 0
          simpa [past,show 0 < i.val by omega] using e
        simp [beqF, hi, hz, hb, weight (a.bound 0 0), a.first i, Nat.ble_eq]
    · rw [if_neg h]
      split
      · next hz =>
          have hf := spent_zero a.toAdmissible ((f.row j).symm.trans hz)
          have lt : i < j := show i.val < j.val by omega
          have hp := a.pos i j lt hf
          have hc := f.cap i j rfl le_rfl lt hf
          have he : 2 ≤ code (B i j) := by unfold code; omega
          simp [Nat.ble_eq, he, hc]
      · rfl

theorem Fits.commit (a : Canonical B) (hij : i.val ≤ j.val)
    (f : Fits B i.val j.val b u c) :
    Fits B (nextI i.val j.val) (nextJ i.val j.val)
      (putB b i.val j.val (code (B i j))) (putU u i.val j.val (magnitude (code (B i j))))
      (nextCap i.val j.val u c (code (B i j))) := by
  have h1 : getB b i.val j.val = 0 := by
    rw [f.mat, if_neg (by unfold past; omega)]
  have h2 : getB b j.val i.val = 0 := by
    rw [f.mat, if_neg (by unfold past; omega)]
  have hv := code_le (a.bound i j)
  have hw := weight (a.bound i j)
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [get_putB _ _ _ _ _ _ i.isLt j.isLt y.isLt h1 h2 (by omega), f.mat]
    simp only [prior i.val j.val x.val y.val hij j.isLt x.isLt y.isLt]
    by_cases h : (x.val = i.val ∧ y.val = j.val) ∨ (x.val = j.val ∧ y.val = i.val)
    · rw [if_pos h, if_pos (Or.inr h)]
      rcases h with h|h
      · rw [Fin.ext h.1,Fin.ext h.2]
      · rw [Fin.ext h.1,Fin.ext h.2,a.symm j i]
    · simp [h]
  · intro x
    obtain ⟨hu,hv,_⟩ := f.budget a hij
    rw [hw, used_putU _ _ _ _ _ (by omega) (by omega), f.row, spent_step a.toAdmissible _ _ hij]
  · intro x y hx hy hxy hfy
    simp only [nextI, nextJ, nextCap, Nat.beq_eq, Nat.add_eq] at hx hy ⊢
    by_cases hj : j.val = 7
    · rw [if_pos hj]
      exact a.bound x y
    rw [if_neg hj] at hx hy ⊢
    have he : x = i := Fin.ext hx
    subst x
    split
    · next hf =>
        have hh : i.val ≠ j.val ∧ used u j.val = 0 := by
          simpa [fresh, Bool.and_eq_true, Nat.beq_eq, beqF] using hf
        have fj := spent_zero a.toAdmissible ((f.row j).symm.trans hh.2)
        rw [hw]
        exact a.order i j y (show i.val < j.val by omega) hy fj hfy
    · exact f.cap i y rfl (by omega) hxy hfy
end EightOrbits.Check
