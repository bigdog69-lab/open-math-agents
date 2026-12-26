import DCon.Layers

/-!
# The first two possible coefficients of the adjugate

Use P and Q without dividing by a, the first nonzero coefficient
of the characteristic polynomial. Then P^2 = a P and A Q = P - a I.
-/
namespace Conduct
open Matrix Polynomial Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

structure Resolves (A P Q : Mat V) (a : ℚ) : Prop where
  nonzero : a ≠ 0
  sym : A.IsSymm
  ps : P.IsSymm
  qs : Q.IsSymm
  ap : A * P = 0
  aq : A * Q = P - a • (1 : Mat V)
  singular : A.det = 0

theorem resolves {A : Mat V} (ha : A.IsSymm) {k : ℕ} (hs : Leading A.charpoly (k+1)) :
    Resolves A (layer A k) (layer A (k+1)) (A.charpoly.coeff (k+1)) := by
  refine ⟨hs.2,ha,symLayer ha k,symLayer ha _,kernel_layer ha hs.1,recurrence A k,?_⟩
  rw [det_eq_sign_charpoly_coeff,hs.1 0 (by omega),mul_zero]

namespace Resolves
variable {A P Q : Mat V} {a : ℚ} (r : Resolves A P Q a)
include r

theorem pa : P * A = 0 := by
  have ht := congrArg Matrix.transpose r.ap
  rwa [transpose_mul, r.ps.eq,r.sym.eq,transpose_zero] at ht

theorem qa : Q * A = P - a • (1 : Mat V) := by
  have ht := congrArg Matrix.transpose r.aq
  rwa [transpose_mul, r.qs.eq,r.sym.eq,transpose_sub,r.ps.eq,transpose_smul,transpose_one] at ht

theorem pp : P * P = a • P := by
  have h := congrArg (fun T : Mat V => P * T) r.aq
  change P * (A*Q) = P * (P-a • (1 : Mat V)) at h
  rw [← Matrix.mul_assoc, r.pa,zero_mul,mul_sub,Matrix.mul_smul,Matrix.mul_one] at h
  exact sub_eq_zero.mp h.symm

theorem acts {w : V → ℚ} (h : A *ᵥ w = 0) : P *ᵥ w = a • w := by
  have e := congrArg (fun T : Mat V => T *ᵥ w) r.qa
  change (Q * A) *ᵥ w = (P-a • (1 : Mat V)) *ᵥ w at e
  rw [← mulVec_mulVec,h,mulVec_zero,sub_mulVec,smul_mulVec,one_mulVec] at e
  exact sub_eq_zero.mp e.symm

theorem zero_col {i : V} (h : P i i = 0) (j : V) : P j i = 0 := by
  have he : ∑ k, P i k * P k i = a * P i i := congrArg (fun T : Mat V => T i i) r.pp
  have hs (k : V) : P i k = P k i := congrFun (congrFun r.ps.eq k) i
  rw [h,mul_zero] at he
  simp_rw [hs, ← sq] at he
  have hz := single_le_sum (f:=fun k => (P k i)^2) (fun k _ => sq_nonneg _) (mem_univ j)
  rw [he] at hz
  exact (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

theorem some_core : ∃ i, P i i ≠ 0 := by
  obtain ⟨w, hw,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr r.singular
  by_contra! hz
  have he := r.acts h
  have hP : P = 0 := Matrix.ext fun i j => r.zero_col (hz j) i
  rw [hP,zero_mulVec] at he
  exact hw ((smul_eq_zero.mp he.symm).resolve_left r.nonzero)

end Resolves
end
end Conduct
