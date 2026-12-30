import Recurrence
import Digit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.GCongr

namespace StablePack
open Finset
def terms (k i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  range (i+1) ×ˢ range (k-i+1) ×ˢ range (k+1)

def factor (k h i : ℕ) (g : ℕ → ℤ) (a : ℕ × ℕ × ℕ) : ℤ :=
  (-1:ℤ)^a.1 * i.choose a.1 * (h+i).choose a.1 *
    (k-i).choose a.2.1 * g a.2.2

def degree (k : ℕ) (a : ℕ × ℕ × ℕ) : ℕ := a.1+a.2.1+(k-a.2.2)

lemma lane_eq (B : ℕ) (g : ℕ → ℤ) (n : ℕ) :
    lane B g n = ∑ r ∈ range n, g r * (B:ℤ)^(n-1-r) := by
  induction n with
  | zero => simp [lane]
  | succ n ih =>
    rw [lane,ih,sum_range_succ,Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro b hb
      rw [show n+1-1-b=n-1-b+1 by have := mem_range.mp hb;omega, pow_succ]; ring
    · simp

lemma expand (B k h i : ℕ) (g : ℕ → ℤ) :
    (∑ a ∈ terms k i, factor k h i g a * (B:ℤ)^(degree k a)) =
      lane B g (k+1) * ((((B+1)^(k-i):ℕ):ℤ)*D i (h+i) (-B)) := by
  have h1 : (((B+1)^(k-i):ℕ):ℤ) =
      ∑ t ∈ range (k-i+1), (B:ℤ)^t*((k-i).choose t:ℤ) := by
    push_cast
    simp [add_pow]
  rw [lane_eq,h1,mul_comm _ (D _ _ _),mul_comm]
  simp only [D,terms,sum_product]
  rw [mul_assoc,Finset.sum_mul]
  refine sum_congr rfl fun r _=>?_
  rw [Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun t _=>?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun b _=>?_
  rw [neg_eq_neg_one_mul (B:ℤ),mul_pow]
  simp only [factor,degree,pow_add,Nat.add_sub_cancel]
  ring

lemma choose_sum (n : ℕ) :
    (∑ r ∈ range (n+1), (n.choose r:ℤ))=2^n := by
  exact_mod_cast Nat.sum_range_choose n

lemma size_bound (k h i : ℕ) (g : ℕ → ℤ) (hh : h ≤ k) (hi : i ≤ k) :
    (∑ a ∈ terms k i, |factor k h i g a|) ≤ 2^(3*k)*(∑ b ∈ range (k+1), |g b|) := by
  let G := ∑ b ∈ range (k+1), |g b|
  have hG : 0 ≤ G := sum_nonneg fun _ _=>abs_nonneg _
  have hc (r : ℕ) : ((h+i).choose r:ℤ) ≤ 2^(h+i) := by
    exact_mod_cast Nat.choose_le_two_pow (h+i) r
  calc
    _ ≤ ∑ r ∈ range (i+1), ∑ t ∈ range (k-i+1), ∑ b ∈ range (k+1),
        (i.choose r:ℤ)* (2^(h+i))* (k-i).choose t * |g b| := by
      simp only [terms,sum_product]
      refine sum_le_sum fun r _=>sum_le_sum fun t _=>sum_le_sum fun b _=>?_
      simp only [factor,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Int.natCast_nonneg _)]
      gcongr
      exact hc r
    _ = (2^i * 2^(h+i) *2^(k-i))*G := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,choose_sum,G]
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hG

end StablePack
