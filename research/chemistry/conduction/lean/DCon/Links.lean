import DCon.Projector
import Mathlib.Tactic.LinearCombination

/-! # The nonzero columns split into projective classes. -/
namespace Conduct

open Matrix Finset
variable {V : Type} {P : Mat V} {i j k : V}

/-- Proportional by a nonzero constant. -/
def Linked (P : Mat V) (i j : V) := ∃ c : ℚ, c ≠ 0 ∧ ∀ x, P x i = c * P x j

theorem linked_self (P : Mat V) (i : V) : Linked P i i :=
  ⟨1, one_ne_zero,fun _ => (one_mul _).symm⟩

theorem Linked.symm (h : Linked P i j) : Linked P j i := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,fun x => by rw [he x,inv_mul_cancel_left₀ hc]⟩

theorem Linked.trans (h : Linked P i j) (g : Linked P j k) : Linked P i k := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨d,hd,hf⟩ := g
  exact ⟨c*d,mul_ne_zero hc hd,fun x => by rw [he x,hf x,mul_assoc]⟩

theorem Linked.eq (h : Linked P i j) (hs : P.IsSymm) :
    P i j * P i j = P i i * P j j := by
  obtain ⟨c,_,hc⟩ := h
  have e : P i j = c * P j j := (show P i j = P j i from congrFun (congrFun hs.eq j) i).trans (hc j)
  rw [hc i,e]
  ring

variable [Fintype V] [DecidableEq V] {A Q : Mat V} {a : ℚ}

theorem Resolves.gram (r : Resolves A P Q a) (i j : V) :
    ∑ x, P x i * P x j = a * P i j := by
  have h : ∑ x, P i x * P x j = a * P i j := congrArg (fun M : Mat V => M i j) r.pp
  exact Eq.trans (sum_congr rfl fun x _ => congrArg (fun t => t * P x j)
    (show P x i = P i x from congrFun (congrFun r.ps.eq i) x)) h

theorem Resolves.linked (r : Resolves A P Q a) (hi : P i i ≠ 0) (hj : P j j ≠ 0)
    (he : P i j * P i j = P i i * P j j) : Linked P i j := by
  have hn : P i j ≠ 0 := by
    intro h
    exact mul_ne_zero hi hj (by rw [← he,h,zero_mul])
  let c := P i j / P j j
  refine ⟨c,div_ne_zero hn hj, fun x => ?_⟩
  have hz : ∑ k, (P k i - c * P k j)^2 = 0 := by
    calc
      _ = (∑ k, P k i * P k i) - (2*c) * (∑ k, P k i * P k j) +
          c^2 * (∑ k, P k j * P k j) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
      _ = 0 := by
        rw [r.gram,r.gram,r.gram]
        unfold c
        field_simp
        linear_combination -a * he
  have hx := single_le_sum (f:=fun k => (P k i - c * P k j)^2) (fun k _ => sq_nonneg _) (mem_univ x)
  rw [hz] at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _)))

end Conduct
