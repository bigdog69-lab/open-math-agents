import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3
import Mathlib

import Compact

namespace StablePack
open Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
variable {k : ℕ}

lemma move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
    (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
  let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
  have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
    rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
    simp [f]
  rw [e]
  apply sum_subset
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    have := mem_range.mp ht
    exact mem_range.mpr (by omega)
  · intro b hb hn
    by_cases h : j ≤ b
    · have hlt : m-i < b-j := by
        by_contra e'
        exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
      simp [f,h,Nat.choose_eq_zero_of_lt hlt]
    simp [f,h]

/-- Compute all coefficients with two short one-dimensional sums. -/
lemma weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
    weight m (y-x.val) i.val g =
      ∑ b : Fin (m+1),g b.val * AquilaGeneral.V m y x i b := by
  unfold weight AquilaGeneral.V
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  let C (j : ℕ) := (-1:ℤ)^j * (i.val.choose j:ℤ) * ((y-x.val+i.val).choose j:ℤ)
  let f (j b : ℕ) := g b * (if j ≤ b then C j * ((m-i.val).choose (b-j):ℤ) else 0)
  change _ = ∑ j : Fin (m+1),∑ b : Fin (m+1),f j.val b.val
  have hf (j : ℕ) : (∑ b : Fin (m+1),f j b.val) = ∑ b ∈ range (m+1),f j b :=
    Fin.sum_univ_eq_sum_range (f j) (m+1)
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ b ∈ range (m+1),f j b)]
  trans ∑ j ∈ range (i.val+1),∑ b ∈ range (m+1),f j b
  · apply sum_congr rfl
    intro j hj
    have hji : j ≤ i.val := by have := mem_range.mp hj; omega
    rw [← Finset.mul_sum,move_sum hji (by omega : i.val ≤ m) g,Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    dsimp [f,C]
    split <;> ring
  · apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hlt : i.val < j := by simp at hj; omega
    simp [f,C,Nat.choose_eq_zero_of_lt hlt]

theorem local_bound {m : ℕ} (W : ℕ → ℕ → ℝ)
    (rows : ∀ x : Fin (m+1), ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V m m x i b : ℝ)) ∧
        (x.val=m → 2*W 0 0 - ((m+m).choose m:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=m ∧ i.val%2 ≠ x.val%2 → u i=0))
    (x : Fin (m+1))
    (g : ℕ → ℤ) (T : ℕ) (ok : valid (1 <<< 512) m T x.val g=true) :
    (if x.val=m then (T:ℝ) * (2*W 0 0 - ((m+m).choose m:ℝ)) else 0) ≤
      ∑ b ∈ range (m+1),(g b:ℝ)*W x.val b := by
  obtain ⟨u,hu,hw,hlast,hpar⟩ := rows x
  let wgt (i : Fin (m+1)) : ℤ := weight m (m-x.val) i.val g
  let Q (i : Fin (m+1)) : ℝ := if x.val=m ∧ i=Fin.last m then T else 0
  have h1 (i : Fin (m+1)) : u i * Q i ≤ u i * (wgt i:ℝ) := by
    by_cases e : x.val=m ∧ i.val%2 ≠ x.val%2
    · rw [hpar i e]
      simp
    apply mul_le_mul_of_nonneg_left _ (hu i)
    have h := handles (Nat.le_of_lt_succ x.isLt) ok i.val (Nat.le_of_lt_succ i.isLt) e
    dsimp [wgt,Q]
    by_cases he : x.val=m ∧ i=Fin.last m
    · have h' : x.val=m ∧ i.val=m := ⟨he.1,congrArg Fin.val he.2⟩
      rw [if_pos he]
      rw [if_pos h'] at h
      exact_mod_cast h
    · have h' : ¬ (x.val=m ∧ i.val=m) := fun hh => he ⟨hh.1,Fin.ext hh.2⟩
      rw [if_neg he]
      rw [if_neg h'] at h
      exact_mod_cast h
  have h2 : (∑ i,u i*Q i) ≤ ∑ i,u i*(wgt i:ℝ) := sum_le_sum fun i _=>h1 i
  refine le_trans ?_ (h2.trans_eq ?_)
  · by_cases e : x.val=m
    · simp only [Q, e, true_and, if_true, mul_ite, mul_zero, sum_ite_eq',mem_univ]
      rw [mul_comm (u _)]
      exact mul_le_mul_of_nonneg_left (hlast e) (by positivity)
    · simp [Q,e]
  · rw [← Fin.sum_univ_eq_sum_range (fun b => (g b:ℝ)*W x.val b)]
    simp_rw [hw,wgt,weight_eq,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    ring

lemma skew_sign (P : Upper) (i j : ℕ) : skew P i j = -skew P j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [skew,h,not_lt.mpr h.le]
  · simp [skew,h]
  · simp [skew,h,not_lt.mpr h.le]

lemma skew_dot (P : Upper) (W : ℕ → ℕ → ℝ) (hsym : ∀ x b, W x b=W b x) :
    (∑ x ∈ range (k+1), ∑ b ∈ range (k+1), (skew P x b:ℝ)*W x b) = 0 := by
  let Z (x b : ℕ) := (skew P x b:ℝ)*W x b
  have h : (∑ x ∈ range (k+1), ∑ b ∈ range (k+1), Z x b) =
      -(∑ x ∈ range (k+1), ∑ b ∈ range (k+1), Z x b) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro b _
    dsimp only [Z]
    rw [skew_sign P b x, hsym b x, Int.cast_neg, neg_mul]
  change (∑ x ∈ range (k+1), ∑ b ∈ range (k+1), Z x b) = 0
  linarith only [h]

/-- One anchored matrix suffices at the remaining verified middle cuts. -/
theorem simple_middle {S : ℕ} (P : Upper) (hs : 0 < S)
    (h : ∀ x : Fin (k+1), simple k S P x.val=true) :
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ) := by
  intro W hsym rows
  have hl (x : ℕ) (hx : x ∈ range (k+1)) :
      (if x=k then (S:ℝ) * (2*W 0 0 - ((k+k).choose k:ℝ)) else 0) ≤
      ∑ b ∈ range (k+1), (addStart S P x b:ℝ)*W x b := by
    let c : Fin (k+1) := ⟨x,mem_range.mp hx⟩
    exact local_bound W rows c (addStart S P x) S (h c)
  have hh := sum_le_sum hl
  have e (x : ℕ) :
      (∑ b ∈ range (k+1), (addStart S P x b:ℝ)*W x b) =
      (∑ b ∈ range (k+1), (skew P x b:ℝ)*W x b) +
      (if x=0 then (S:ℝ)*W 0 0 else 0) := by
    by_cases hx : x=0
    · subst x
      simp [addStart,add_mul,ite_mul,sum_add_distrib]
    simp [addStart,hx]
  simp_rw [e] at hh
  rw [sum_add_distrib,skew_dot P W hsym] at hh
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_self,Nat.succ_pos,if_true,zero_add] at hh
  have hd : W 0 0 ≤ ((k+k).choose k:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (S:ℝ) by exact_mod_cast hs)
    linarith only [hh]
  exact hd


end StablePack
