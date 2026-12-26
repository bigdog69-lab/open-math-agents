import DCon.Classes
import DCon.Join

/-!
# Column sums in the complete join forced by an IC pattern

Normalize Q by a. In a noncore column, the core entries add to -1.
Each projective class contributes T - 1, where T is the total over
noncore rows. In particular T lies strictly between zero and one.
-/
namespace Conduct
open SimpleGraph Matrix Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def U (Q : Mat V) (a : ℚ) : Mat V := of fun i j => Q i j / a
def T (P Q : Mat V) (a : ℚ) (n : V) := ∑ x ∈ others P, U Q a x n

structure Joined (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Mat V) (a : ℚ) : Prop where
  r : Resolves (Ad G) P Q a
  s : Rules (Ad G) P Q
  g : G.Connected
  o : EdgeI G
  f : TwoC G
  join : ∀ x y, P x x ≠ 0 → P y y = 0 → G.Adj x y
  diff : ∃ i j, P i i ≠ 0 ∧ P j j ≠ 0 ∧ ¬ Linked P i j

namespace Joined
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Mat V} {a : ℚ} {m n : V}
variable (h : Joined G P Q a)
include h

theorem split (hn : P n n = 0) (i : V) :
    ∑ x ∈ cores P, Ad G i x * U Q a x n + ∑ x ∈ others P, Ad G i x * U Q a x n =
      -(if i=n then 1 else 0) := by
  rw [others,sum_add_sum_compl]
  simp only [U,of_apply,div_eq_mul_inv,← mul_assoc]
  rw [← sum_mul,← div_eq_mul_inv]
  change (Ad G * Q) i n / a = _
  rw [h.r.aq,Matrix.sub_apply,h.r.zero_col hn,Matrix.smul_apply,one_apply,smul_eq_mul]
  by_cases e : i = n
  · rw [if_pos e,mul_one,zero_sub,neg_div,div_self h.r.nonzero]
  rw [if_neg e,mul_zero,sub_zero,zero_div,neg_zero]

theorem on_core (hm : P m m = 0) (n : V) :
    ∑ x ∈ cores P, Ad G m x * U Q a x n = ∑ x ∈ cores P, U Q a x n := by
  apply sum_congr rfl
  intro x hx
  rw [Ad,adjMatrix_apply,if_pos (h.join x m (mem_cores.mp hx) hm).symm,one_mul]

theorem core_sum (hn : P n n = 0) : ∑ x ∈ cores P, U Q a x n = -1 := by
  have e := h.split hn n
  have z : ∑ x ∈ others P, Ad G n x * U Q a x n = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [Ad,adjMatrix_apply]
    by_cases en : G.Adj n x
    · simp [U,h.s.silent h.o (mem_others.mp hx) hn en.symm]
    rw [if_neg en,zero_mul]
  rw [h.on_core hn,z,add_zero,if_pos rfl] at e
  exact e

theorem rest_sum (hm : P m m = 0) (hn : P n n = 0) :
    ∑ x ∈ others P, Ad G m x * U Q a x n = if m=n then 0 else 1 := by
  have e := h.split hn m
  rw [h.on_core hm,h.core_sum hn] at e
  split_ifs at * <;> linarith

theorem block_sum (hn : P n n = 0) (i : V) (hi : P i i ≠ 0) :
    ∑ x ∈ blockOf P i, U Q a x n = T P Q a n - 1 := by
  classical
  have hin : i ≠ n := by rintro rfl; exact hi hn
  have e := h.split hn i
  have ez : ∑ x ∈ others P, Ad G i x * U Q a x n = T P Q a n := by
    apply sum_congr rfl
    intro x hx
    rw [Ad,adjMatrix_apply,if_pos (h.join i x hi (mem_others.mp hx)),one_mul]
  rw [ez,if_neg hin,neg_zero] at e
  have both : (∑ x ∈ blockOf P i, U Q a x n) +
      ∑ x ∈ cores P, Ad G i x * U Q a x n = -1 := by
    rw [blockOf,sum_filter,← sum_add_distrib,← h.core_sum hn]
    apply sum_congr rfl
    intro x hx
    have hx' := mem_cores.mp hx
    rw [Ad,adjMatrix_apply]
    by_cases ex : G.Adj i x
    · rw [if_pos ex,if_neg (h.s.no_link h.o hi hx' ex),one_mul,zero_add]
    have l := h.s.same h.f h.g hi hx' (h.join i n hi hn) (h.join x n hx' hn) ex
    rw [if_pos l,if_neg ex,zero_mul,add_zero]
  linarith

theorem bounds (hn : P n n = 0) : 0 < T P Q a n ∧ T P Q a n < 1 := by
  obtain ⟨i,j,hi,hj,diff⟩ := h.diff
  exact class_bounds hi hj diff (h.core_sum hn) (h.block_sum hn)

end Joined
end
end Conduct
