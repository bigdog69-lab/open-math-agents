import DCon.Minors
import DCon.Orders
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Coefficients of the adjacency resolvent

Put J = adj(XI-A) and s = det(XI-A). The coefficient recurrence
A J(k+1) = J(k) - s(k+1) I together with symmetry proves that
all layers below the first possible pole vanish. This avoids any
assumption about a numerical spectral decomposition.
-/
namespace Conduct
open Matrix Polynomial Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Mat (V : Type) := Matrix V V ℚ

def J (A : Mat V) : Matrix V V Poly := A.charmatrix.adjugate

def layer (A : Mat V) (k : ℕ) : Mat V := Matrix.of fun i j => (J A i j).coeff k

theorem symJ {A : Mat V} (ha : A.IsSymm) : (J A).IsSymm := by
  apply Matrix.IsSymm.adjugate
  rw [Matrix.IsSymm, ← Matrix.charmatrix_transpose, ha.eq]

theorem symLayer {A : Mat V} (ha : A.IsSymm) (k : ℕ) : (layer A k).IsSymm := by
  ext i j
  change (J A j i).coeff k = (J A i j).coeff k
  rw [show J A j i = J A i j from congrFun (congrFun (symJ ha).eq i) j]

theorem pencil (A : Mat V) (i j : V) :
    X * J A i j - ∑ l, C (A i l) * J A l j =
      if i = j then A.charpoly else 0 := by
  have e := congrArg (fun M : Matrix V V Poly => M i j) (mul_adjugate A.charmatrix)
  change (A.charmatrix * J A) i j = (A.charpoly • (1 : Matrix V V Poly)) i j at e
  rw [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp_rw [charmatrix_apply, sub_mul, sum_sub_distrib] at e
  simpa [Matrix.diagonal_apply, ite_mul, mul_ite] using e

theorem bottom (A : Mat V) : A * layer A 0 = -(A.charpoly.coeff 0 • (1 : Mat V)) := by
  ext i j
  have e := congrArg (fun p : Poly => p.coeff 0) (pencil A i j)
  simp only [coeff_sub, coeff_X_mul_zero, finsetSum_coeff, coeff_C_mul,zero_sub] at e
  rw [mul_apply, neg_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  simp only [layer, of_apply]
  by_cases h : i=j
  · rw [if_pos h] at e ⊢
    simpa using congrArg Neg.neg e
  · rw [if_neg h] at e ⊢
    simpa using e

theorem recurrence (A : Mat V) (k : ℕ) :
    A * layer A (k+1) = layer A k - A.charpoly.coeff (k+1) • (1 : Mat V) := by
  ext i j
  have e := congrArg (fun p : Poly => p.coeff (k+1)) (pencil A i j)
  simp only [coeff_sub, coeff_X_mul, finsetSum_coeff, coeff_C_mul] at e
  rw [mul_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  simp only [layer, of_apply]
  by_cases h : i=j
  · rw [if_pos h] at e ⊢
    rw [mul_one]
    linarith
  · rw [if_neg h] at e ⊢
    simp only [coeff_zero] at e
    rw [mul_zero,sub_zero]
    exact (sub_eq_zero.mp e).symm


omit [DecidableEq V] in
theorem square_zero {P : Mat V} (h : P.IsSymm) (e : P * P = 0) : P = 0 := by
  ext i j
  have he : ∑ k, P i k * P k i = 0 := congrArg (fun a : Mat V => a i i) e
  have hs (k : V) : P k i = P i k := congrFun (congrFun h.eq i) k
  simp_rw [hs, ← sq] at he
  have hz := single_le_sum (f:=fun k => (P i k)^2) (fun k _ => sq_nonneg _) (mem_univ j)
  rw [he] at hz
  exact (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

theorem left_zero {A : Mat V} (ha : A.IsSymm) (k : ℕ) (e : A * layer A k = 0) :
    layer A k * A = 0 := by
  have ht := congrArg Matrix.transpose e
  rwa [transpose_mul,(symLayer ha k).eq,ha.eq,transpose_zero] at ht

theorem kernel_layer {A : Mat V} (ha : A.IsSymm) {k : ℕ}
    (hs : Low A.charpoly (k+1)) : A * layer A k = 0 := by
  induction k with
  | zero => rw [bottom, hs 0 (by omega),zero_smul,neg_zero]
  | succ k ih =>
    have he := ih (hs.mono (by omega))
    have ht := left_zero ha k he
    have h := recurrence A k
    rw [hs _ (by omega), zero_smul, sub_zero] at h
    have h0 : layer A k * layer A k = 0 := by
      nth_rw 2 [← h]
      rw [← Matrix.mul_assoc,ht,zero_mul]
    rw [h,square_zero (symLayer ha _) h0]

theorem lowJ {A : Mat V} (ha : A.IsSymm) {k : ℕ}
    (hs : Low A.charpoly (k+1)) (i j : V) : Low (J A i j) k := by
  intro l hl
  have he := kernel_layer ha (k:=l) (hs.mono (by omega))
  have ht := left_zero ha l he
  have h := recurrence A l
  rw [hs _ (by omega),zero_smul,sub_zero] at h
  have h0 : layer A l * layer A l = 0 := by
    nth_rw 2 [← h]
    rw [← Matrix.mul_assoc,ht,zero_mul]
  exact congrArg (fun P : Mat V => P i j) (square_zero (symLayer ha l) h0)

end
end Conduct
