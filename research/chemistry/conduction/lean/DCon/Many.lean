import DCon.Devices

/-!
# Two kernel directions

A zero of multiplicity at least two forces two non-proportional
nonzero columns. Use a singular principal minor to produce a null
vector vanishing at a prescribed core vertex.
-/
namespace Conduct
open Matrix Finset

variable {V : Type} [Fintype V] [DecidableEq V] {A P Q : Mat V} {a : ℚ} {i : V}

theorem Resolves.extra (r : Resolves A P Q a) (hi : P i i ≠ 0)
    (hz : (cut A i).det = 0) : ∃ w : V → ℚ, w ≠ 0 ∧ A *ᵥ w = 0 ∧ w i = 0 := by
  rw [← fix_cut] at hz
  obtain ⟨w,hw,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he (j : V) : (P * fixCol A i) i j = if j = i then P i i else 0 := by
    by_cases hji : j = i
    · subst j; simp [mul_apply,fixCol,Pi.single_apply]
    · have ee : (P * fixCol A i) i j = (P * A) i j := by
        simp only [mul_apply,fixCol,updateCol_apply,if_neg hji]
      rw [ee,r.pa,if_neg hji,Matrix.zero_apply]
  have hh : (P * fixCol A i) *ᵥ w = 0 := by
    rw [← mulVec_mulVec,h,mulVec_zero]
  have hx : ∑ j, (P*fixCol A i) i j * w j = 0 := congrFun hh i
  simp_rw [he,ite_mul,zero_mul] at hx
  rw [sum_ite_eq',if_pos (mem_univ _)] at hx
  have hw0 := (mul_eq_zero.mp hx).resolve_left hi
  refine ⟨w,hw,?_,hw0⟩
  rw [← h]
  funext x
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst j; simp [hw0]
  simp [fixCol,hji]

theorem Resolves.different (r : Resolves A P Q a) (hi : P i i ≠ 0)
    (hz : (cut A i).det = 0) : ∃ j, P j j ≠ 0 ∧ ¬Linked P i j := by
  obtain ⟨w,hn,h,hw⟩ := r.extra hi hz
  have he := r.acts h
  have him : ∑ k, P k i * w k = 0 := by
    have hu : ∑ k, P i k * w k = a * w i := congrFun he i
    rw [hw,mul_zero] at hu
    exact Eq.trans (sum_congr rfl fun k _ => congrArg (fun t => t*w k)
      (show P k i = P i k from congrFun (congrFun r.ps.eq i) k)) hu
  by_contra! same
  apply hn
  funext j
  change w j = 0
  have hj : ∑ k, P j k * w k = a * w j := congrFun he j
  apply (mul_eq_zero.mp ?_).resolve_left r.nonzero
  rw [← hj]
  by_cases h0 : P j j = 0
  · simp [r.zero_col h0,show ∀ k, P j k = P k j from fun k => congrFun (congrFun r.ps.eq k) j]
  obtain ⟨c,_,hc⟩ := (same j h0).symm
  calc
    _ = c * ∑ k, P k i * w k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [show P j k = P k j from congrFun (congrFun r.ps.eq k) j,hc k,mul_assoc]
    _ = 0 := by rw [him,mul_zero]

theorem small_cut (ha : A.IsSymm) (he : 2 ≤ nullity A) (i : V) : (cut A i).det = 0 := by
  have hh : Low A.charpoly (1+1) := (leading A).1.mono he
  rw [det_eq_sign_charpoly_coeff,delete_one,lowJ ha hh i i 0 (by decide),mul_zero]

end Conduct
