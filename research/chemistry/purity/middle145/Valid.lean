import Expand

namespace StablePack
open Finset

def weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range (i+1), ((-1:ℤ)^j * (i.choose j:ℤ) * ((h+i).choose j:ℤ)) *
      ∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)

lemma isolate (k h i : ℕ) (g : ℕ → ℤ) (hi : i ≤ k) :
    (∑ x ∈ terms k i, if degree k x=k then factor k h i g x else 0) =
      weight k h i g := by
  simp only [weight,terms,Finset.sum_product,Finset.mul_sum]
  refine sum_congr rfl fun r hr=>sum_congr rfl fun t ht=>?_
  have hr0 := mem_range.mp hr
  have ht0 := mem_range.mp ht
  have hrt : r+t ≤ k := by omega
  rw [sum_eq_single (r+t)]
  · rw [if_pos (show degree k (r,t,r+t)=k by unfold degree;dsimp;omega)]
    unfold factor
    ring
  · intro b hb he
    have hb0 := mem_range.mp hb
    exact if_neg (by unfold degree;dsimp;omega)
  · intro h'
    exact (h' (mem_range.mpr (by omega))).elim

def radius (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => radius g m + |g m|

lemma radius_eq (g : ℕ → ℤ) (m : ℕ) :
    radius g m = ∑ i ∈ range m, |g i| := by
  induction m with
  | zero => simp [radius]
  | succ m ih => rw [radius,ih,sum_range_succ]

def valid (B k S x : ℕ) (g : ℕ → ℤ) : Bool :=
  decide (2*((2:ℤ)^(3*k)*radius g (k+1)+S)+1 ≤ B) && line B k S x g

lemma handles {B k x S : ℕ} {g : ℕ → ℤ} (hx : x ≤ k)
    (h : valid B k S x g=true) (i : ℕ) (hi : i ≤ k) (hpar : ¬(x=k ∧ i%2 ≠ x%2)) :
    (if x=k ∧ i=k then (S:ℤ) else 0) ≤ weight k (k-x) i g := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,radius_eq,line] at h
  obtain ⟨hs,h⟩ := h
  let G := lane B g (k+1)
  let cost := if x=k ∧ i=k then S else 0
  have test (n j : ℕ) (hj : j ≤ i) (hn : i<j+n)
      (ok : loop B k S x G n j (D j (k-x+j) (-B)) (M j (k-x+j) (-B))=true) :
      judge B k i cost G (D i (k-x+i) (-B))=true := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      rw [loop,Bool.and_eq_true] at ok
      rcases hj.eq_or_lt with hji|hji
      · subst j
        rw [if_neg hpar] at ok
        exact ok.1
      · have hn' := ok.2
        dsimp only at hn'
        rw [jump_value,head_value] at hn'
        exact ih (j+1) hji (by omega) hn'
  have hzero : D 0 (k-x+0) (-B)=1 := by simp [D]
  have mzero : M 0 (k-x+0) (-B)=0 := by simp [M]
  have comp := test (k+1) 0 (by omega) (by omega) (by rw [hzero,mzero];exact h)
  simp only [judge,G,decide_eq_true_eq] at comp
  rw [←expand] at comp
  simp only [Nat.cast_pow] at comp
  have sc : (cost:ℤ) ≤ S := by unfold cost;split <;> simp
  have hb : 1 ≤ (B:ℤ) := by
    have hnn : 0 ≤ (2:ℤ)^(3*k)*(∑ b ∈ range (k+1), |g b|) := by positivity
    omega
  have bound := size_bound k (k-x) i g (by omega) hi
  have hx2 := radix_sound _ _ _ hb _ _ (Int.natCast_nonneg cost) (by linarith only [hs,sc,bound]) comp
  rw [isolate _ _ _ _ hi] at hx2
  simpa only [cost,Nat.cast_ite,Nat.cast_zero] using hx2

end StablePack
