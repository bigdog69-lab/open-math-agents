import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring

namespace StablePack
open Finset

lemma sign_sound {t L y : ℤ} (_hL : 0 < L) (ht : -L ≤ t) (hn : t < 0)
    (he : y % (2*L) < L) (h : ∃ q, y = t+2*L*q) : False := by
  obtain ⟨q,rfl⟩ := h
  have hq : (t+2*L*q) % (2*L) = (t+2*L) % (2*L) := by
    rw [Int.add_mul_emod_self_left]
    simpa only [mul_one] using (Int.add_mul_emod_self_left t (2*L) 1).symm
  rw [hq,Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega

lemma radix_sound {α : Type*} (s : Finset α) (c : α → ℤ) (e : α → ℕ)
    {B : ℤ} (hB : 1 ≤ B) (m : ℕ) (T : ℤ) (hT : 0 ≤ T)
    (h0 : 2*((∑ i ∈ s, |c i|)+T)+1 ≤ B)
    (ht : (2*((∑ i ∈ s, c i * B^(e i)) - T*B^m)+B^m) % (2*B^(m+1)) < B^(m+1)) :
    T ≤ ∑ i ∈ s, if e i=m then c i else 0 := by
  let low (i : α) := if e i<m then c i * B^(e i) else 0
  let mid (i : α) := if e i=m then c i else 0
  let top (i : α) := if m<e i then c i * B^(e i-(m+1)) else 0
  let w (i : α) := if e i≤m then c i * B^(e i) else 0
  have hpos : 0 < B := by omega
  have hp : 0 < B^m := pow_pos hpos _
  have ha (i : α) : |w i| ≤ |c i| * B^m := by
    unfold w
    split
    · rename_i hi
      rw [abs_mul,abs_of_pos (pow_pos hpos _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hi) (abs_nonneg _)
    · rw [abs_zero]; positivity
  have hb : 2*(∑ i ∈ s, low i) < B^m := by
    have h1 (i : α) : 2 * low i * B ≤ 2 * |c i| * B^m := by
      unfold low
      split
      · rename_i hi
        have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.succ_le_of_lt hi))
          (abs_nonneg (c i))
        have hc := mul_le_mul_of_nonneg_right (le_abs_self (c i)) (pow_pos hpos (e i+1)).le
        rw [pow_succ] at hc he
        linarith only [hc,he]
      · simp; positivity
    have h2 := Finset.sum_le_sum (s:=s) fun i _=> h1 i
    rw [←sum_mul,←mul_sum,←sum_mul,←mul_sum] at h2
    apply (mul_lt_mul_iff_left₀ hpos).mp
    linarith only [h2,mul_lt_mul_of_pos_right
      (show 2*(∑ i ∈ s, |c i|) < B by omega) hp]
  have hv : -(B^(m+1)) ≤ 2*((∑ i ∈ s, w i)-T*B^m)+B^m := by
    have h1 := Finset.sum_le_sum (s:=s) (fun i _=> (neg_le_abs (w i)).trans (ha i))
    rw [sum_neg_distrib,← sum_mul] at h1
    rw [pow_succ]
    linarith only [h1,mul_le_mul_of_nonneg_right h0 hp.le,hp]
  have hp1 : (∑ i ∈ s, w i) = (∑ i ∈ s, low i)+(∑ i ∈ s, mid i)*B^m := by
    rw [sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (e i) m with h|h|h
    · simp [w,low,mid,h,h.le,h.ne]
    · simp [w,low,mid,h]
    · simp [w,low,mid,not_le.mpr h,not_lt.mpr h.le,h.ne']
  by_contra! hs
  change (∑ i ∈ s, mid i)<T at hs
  have hh : 2*((∑ i ∈ s, w i)-T*B^m)+B^m < 0 := by
    rw [hp1]
    have hy : (∑ i ∈ s, mid i)+1 ≤ T := by omega
    linarith only [hb,mul_le_mul_of_nonneg_right hy hp.le]
  refine sign_sound (pow_pos hpos _) hv hh ht ⟨∑ i ∈ s, top i,?_⟩
  have h2 : (∑ i ∈ s, c i * B^(e i)) =
      (∑ i ∈ s, w i)+ B^(m+1)*(∑ i ∈ s, top i) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_or_gt (e i) m with h|h
    · simp [w,top,h,not_lt.mpr h]
    · simp only [w,top,if_neg (not_le.mpr h),if_pos h,zero_add]
      rw [mul_left_comm,←pow_add,Nat.add_sub_of_le h]
  rw [h2]
  ring

end StablePack
