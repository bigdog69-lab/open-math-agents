import CixBlock

/-!
# An integer inverse for all positive block counts

Q is the closed complement of the graph. It consists of t equal
blocks and two singleton blocks. L inverts Q. The graph's adjacency
matrix is J-Q for the all-ones matrix J. The vector x has total two,
so its outer product minus L is the desired inverse.
-/
namespace CixFamily
open Finset Matrix
abbrev V (t : ℕ) := (Fin t × Slot) ⊕ Fin 2
variable {t : ℕ}

def block (f : ℕ → ℕ → ℤ) : V t → V t → ℤ
  | .inl (a,i), .inl (b,j) => if a = b then f i.val j.val else 0
  | .inr i, .inr j => if i = j then 1 else 0
  | _, _ => 0

def x : V t → ℤ
  | .inl (_,i) => sign i.val
  | .inr _ => 1

abbrev Q : V t → V t → ℤ := block hole
abbrev L : V t → V t → ℤ := block kernel
def B (i j : V t) : ℤ := x i * x j - L i j

theorem sign_sum : ∑ i : Slot, sign i.val = 0 := by
  rw [total_eq]
  decide +kernel

theorem total_two (t : ℕ) : ∑ i : V t, x i = 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, x, sign_sum]

theorem qx (i : V t) : ∑ k, Q i k * x k = 1 := by
  rcases i with ⟨a,i⟩|i
  · have aux : ∑ k : Slot, hole i.val k.val * sign k.val = 1 :=
      (total_eq (fun k => hole i.val k * sign k) 18).trans (signed i).2.2.1
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Q, block, x, ite_mul,
      Finset.sum_ite_irrel, aux]
  · simp [Fintype.sum_sum_type, Q, block, x]

theorem col (j : V t) : ∑ k, L k j = x j := by
  rcases j with ⟨a,j⟩|j
  · have aux : ∑ k : Slot, kernel k.val j.val = sign j.val :=
      (total_eq (fun k => kernel k j.val) 18).trans (signed j).2.2.2
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, L, block, x,
      Finset.sum_ite_irrel, aux]
  · simp [Fintype.sum_sum_type, L, block, x]

theorem ql (i j : V t) : ∑ k, Q i k * L k j = if i = j then 1 else 0 := by
  rcases i with ⟨a,i⟩|i <;> rcases j with ⟨b,j⟩|j
  · have aux : ∑ k : Slot, hole i.val k.val * kernel k.val j.val =
        if i = j then 1 else 0 :=
      (total_eq (fun k => hole i.val k * kernel k j.val) 18).trans (blockProduct i j)
    by_cases h : a = b
    · subst b
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Q, L, block, ite_mul,
        mul_ite, Finset.sum_ite_irrel, aux, eq_comm]
    · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Q, L, block, ite_mul,
        mul_ite, Finset.sum_ite_irrel, h]
  all_goals simp [Fintype.sum_sum_type, Q, L, block]

theorem product (i j : V t) :
    ∑ k, (1 - Q i k) * B k j = if i = j then 1 else 0 := by
  simp only [B, sub_mul, one_mul, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_mul, qx, col, ql, total_two]
  ring

end CixFamily
