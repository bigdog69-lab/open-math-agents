import CixGraph

/-! # Nonsingular graphs of class CIX at all orders 18t+2 for positive t -/
namespace CixFamily
open SimpleGraph Conduct
variable {t : ℕ}

theorem two {i j : V t} (ne : i ≠ j) (no : ¬(graph t).Adj i j) :
    (graph t).dist i j = 2 := by
  have h : (graph t).dist i j ≤
      (graph t).dist i (hub t) + (graph t).dist (hub t) j := (connected t).dist_triangle
  have a : i ≠ hub t := by
    rintro rfl
    exact no (universal ne.symm).symm
  have b : j ≠ hub t := by
    rintro rfl
    exact no (universal ne)
  rw [dist_eq_one_iff_adj.mpr (universal a), dist_eq_one_iff_adj.mpr (universal b).symm] at h
  have h₀ := (connected t).dist_eq_zero_iff.ne.mpr ne
  have h₁ := dist_eq_one_iff_adj.not.mpr no
  omega

theorem pass_iff_adj {i j : V t} (ne : i ≠ j) :
    Pair (Ad (graph t)) i j ↔ (graph t).Adj i j := by
  have ha : (Ad (graph t)).IsSymm := (graph t).isSymm_adjMatrix
  rw [inverse_pair ha (nonsingular t) ne, identification]
  change (B i j : ℚ) ≠ 0 ↔ Q i j = 0
  exact_mod_cast support ne

theorem ipso_iff (i : V t) : Ipso (Ad (graph t)) i ↔ B i i ≠ 0 := by
  rw [inverse_ipso (nonsingular t), identification]
  change (B i i : ℚ) ≠ 0 ↔ B i i ≠ 0
  exact_mod_cast Iff.rfl

theorem size (t : ℕ) : Fintype.card (V t) = 18*t+2 := by
  simp [V, Slot, Nat.mul_comm]

/-- Every positive block count gives all three required behaviours in
the characteristic polynomial formulation of the conduction question. -/
theorem cix (t : ℕ) (pos : 0 < t) : CIX0 (graph t) := by
  let a : Fin t := ⟨0,pos⟩
  let i : V t := .inl (a,0)
  let j : V t := .inl (a,9)
  have ne : i ≠ j := by simp [i,j]
  have no : ¬(graph t).Adj i j := by
    change ¬ Q i j = 0
    simp [i,j,Q,block]
    decide
  refine ⟨connected t, nonsingular t, ⟨i,hub t,?_⟩, ?_, ⟨i,j,ne,?_⟩, ?_,
    ⟨i,?_⟩, ⟨hub t,?_⟩⟩
  · rw [dist_eq_one_iff_adj.mpr (universal (show i ≠ hub t by simp [i, hub]))]
    exact ⟨0,rfl⟩
  · intro u v huv
    have hn : u ≠ v := by
      rintro rfl
      rw [dist_self] at huv
      obtain ⟨_,e⟩ := huv
      omega
    apply (pass_iff_adj hn).mpr
    by_contra bad
    rw [two hn bad] at huv
    obtain ⟨_,e⟩ := huv
    omega
  · rw [two ne no]
    exact ⟨1,rfl⟩
  · rintro u v ⟨hne,he⟩ hc
    rw [dist_eq_one_iff_adj.mpr ((pass_iff_adj hne).mp hc)] at he
    obtain ⟨_,e⟩ := he
    omega
  · rw [ipso_iff]
    simp [i,B,x,L,block]
    decide
  · rw [ipso_iff]
    simp [hub,B,x,L,block]

theorem twenty : CIX0 (graph 1) ∧ Fintype.card (V 1) = 20 :=
  ⟨cix 1 (by decide), size 1⟩

end CixFamily
