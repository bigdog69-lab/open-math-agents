import DCon.Totals

/-! # ICX is impossible at nullity at least two. -/
namespace Conduct
open SimpleGraph Matrix Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P Q : Mat V} {a : ℚ} {m : V}

namespace Joined
variable (h : Joined G P Q a)
include h

/-- Sum the off-core row m over all noncore columns. The right side
is the number of noncore vertices other than m. Each such vertex
can contribute strictly less than one to the left side. -/
theorem count (hm : P m m = 0) :
    ∑ x ∈ others P, Ad G m x * T P Q a x =
      ∑ x ∈ others P, (if m=x then (0:ℚ) else 1) := by
  calc
    _ = ∑ x ∈ others P, ∑ n ∈ others P, Ad G m x * U Q a x n := by
      apply sum_congr rfl
      intro x _
      rw [T,mul_sum]
      apply sum_congr rfl
      intro n _
      simp only [U,of_apply,show Q n x = Q x n from congrFun (congrFun h.r.qs.eq x) n]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun n hn => h.rest_sum hm (mem_others.mp hn)

theorem only_one (hm : P m m = 0) (x : V) (hx : x ∈ others P) : m = x := by
  by_contra ne
  have lt (y : V) (hy : y ∈ others P) (hne : m ≠ y) :
      Ad G m y * T P Q a y < (if m=y then 0 else 1) := by
    rw [Ad,adjMatrix_apply,if_neg hne]
    by_cases e : G.Adj m y
    · rw [if_pos e,one_mul]
      exact (h.bounds (mem_others.mp hy)).2
    rw [if_neg e,zero_mul]
    exact zero_lt_one
  apply (ne_of_lt (sum_lt_sum ?_ ⟨x,hx,lt x hx ne⟩)) (h.count hm)
  intro y hy
  by_cases e : m = y
  · subst y; simp [Ad,adjMatrix_apply]
  exact (lt y hy e).le

theorem ipso (hm : P m m = 0) : Ipso (Ad G) m := by
  apply (h.s.ipso _).mpr
  right
  have ht := (h.bounds hm).1
  have eq : others P = {m} := by
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨mem_others.mpr hm,fun x hx => (h.only_one hm x hx).symm⟩
  intro hh
  simp [T,eq,U,hh] at ht

end Joined

/-- Stronger than the ICX exclusion. There is no ipso insulator at
all if the graph is connected, its nullity is at least two, all edges
insulate and all distance-two pairs conduct. -/
theorem no_ICX (g : G.Connected) (he : 2 ≤ nullity (Ad G))
    (o : EdgeI G) (f : TwoC G) (m : V) : Ipso (Ad G) m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show nullity (Ad G) ≠ 0 by omega)
  have ha : (Ad G).IsSymm := G.isSymm_adjMatrix
  have hs := leading (Ad G)
  rw [hk] at hs
  have r := resolves ha hs
  have s := rules ha hk
  by_cases hm : layer (Ad G) k m m = 0
  · obtain ⟨c,d,hc,hd,ecd⟩ := s.core_edge g f r he
    have h : Joined G _ _ _ :=
      ⟨r,s,g,o,f,s.full_join g f o hc hd ecd hm,⟨c,d,hc,hd,s.no_link o hc hd ecd⟩⟩
    exact h.ipso hm
  exact (s.ipso m).mpr (Or.inl hm)

end Conduct
