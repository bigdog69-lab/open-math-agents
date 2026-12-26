import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring

/-!
# The two-terminal determinant identity

One or two deleted vertices correspond to replacing their columns
of X I - A by the corresponding unit vectors. The determinant of
the replacement is the required principal minor.
-/
namespace Conduct
open Matrix Finset

variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]

def fixCol (M : Matrix V V R) (i : V) := M.updateCol i (Pi.single i 1)

theorem adj_col (M : Matrix V V R) (i j : V) :
    M.adjugate i j = (M.updateCol i (Pi.single j 1)).det := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  rfl

theorem fix_det (M : Matrix V V R) (i : V) : (fixCol M i).det = M.adjugate i i :=
  (adj_col M i i).symm

theorem swap_cols (M : Matrix V V R) (i j : V) (h : i ≠ j) :
    ((fixCol M j).updateCol i (M.col j)).det = -M.adjugate i j := by
  have e : (fixCol M j).updateCol i (M.col j) =
      (M.updateCol i (Pi.single j 1)).submatrix id (Equiv.swap i j) := by
    ext a b
    by_cases hi : b = i
    · subst b
      simp [h.symm,col]
    by_cases hj : b = j
    · subst b
      simp [h.symm,fixCol]
    simp [fixCol,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [e,det_permute',Equiv.Perm.sign_swap h,adj_col]
  simp


theorem jacobi (M : Matrix V V R) (i j : V) (h : i ≠ j) :
    M.det * (fixCol (fixCol M j) i).det =
      M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i := by
  let T := fixCol M j
  have he (k : V) : (T.adjugate*M) i k =
      (if k = i then T.det else 0) - if k = j then M.adjugate i j else 0 := by
    by_cases hj : k = j
    · subst k
      have hc : (T.adjugate*M) i j = T.cramer (M.col j) i := by
        rw [cramer_eq_adjugate_mulVec]
        rfl
      rw [hc, cramer_apply, show T = fixCol M j from rfl, swap_cols _ _ _ h]
      simp [h.symm]
    · have hc : (T.adjugate*M) i k = (T.adjugate*T) i k := by
        simp only [mul_apply, T, fixCol, updateCol_apply, if_neg hj]
      rw [hc, adjugate_mul, Matrix.smul_apply, one_apply]
      by_cases hi : k = i
      · subst k; simp [hj]
      · simp [hj,hi,Ne.symm hi]
  have e := congrArg (fun N : Matrix V V R => N i i)
    (show (T.adjugate*M)*M.adjugate = M.det • T.adjugate by
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one])
  change ((T.adjugate*M)*M.adjugate) i i = M.det * T.adjugate i i at e
  rw [mul_apply] at e
  simp_rw [he,sub_mul,ite_mul,zero_mul] at e
  rw [sum_sub_distrib,sum_ite_eq',sum_ite_eq', if_pos (mem_univ _),if_pos (mem_univ _)] at e
  rw [fix_det]
  change M.det * T.adjugate i i = _
  rw [← e, show T = fixCol M j from rfl, fix_det, mul_comm (M.adjugate j j)]


abbrev Away (i : V) := {x // x ≠ i}

def cut (M : Matrix V V R) (i : V) : Matrix (Away i) (Away i) R :=
  M.submatrix Subtype.val Subtype.val

theorem fix_cut (M : Matrix V V R) (i : V) :
    (fixCol M i).det = (cut M i).det := by
  let X := {x : V // x = i}
  let e : X ⊕ Away i ≃ V := Equiv.sumCompl (fun x => x = i)
  let B : Matrix X (Away i) R := M.submatrix Subtype.val Subtype.val
  have he : (fixCol M i).submatrix e e =
      fromBlocks (1 : Matrix X X R) B 0 (cut M i) := by
    ext a b
    rcases a with a|a <;> rcases b with b|b
    · have h : a = b := Subtype.ext (a.property.trans b.property.symm)
      change (fixCol M i) a.val b.val = (1 : Matrix X X R) a b
      rw [h, b.property]
      simp [fixCol]
    · change (fixCol M i) a.val b.val = M a.val b.val
      simp [fixCol,b.property]
    · change (fixCol M i) a.val b.val = 0
      simp [fixCol,b.property,a.property]
    · change (fixCol M i) a.val b.val = M a.val b.val
      simp [fixCol,b.property]
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks_zero₂₁,det_one,one_mul]

omit [Fintype V] in
theorem cut_fix (M : Matrix V V R) (i j : V) (h : i ≠ j) :
    cut (fixCol M j) i = fixCol (cut M i) ⟨j,h.symm⟩ := by
  ext a b
  simp only [cut,fixCol,submatrix_apply,updateCol_apply, Pi.single_apply,Subtype.ext_iff]

theorem adj_cut (M : Matrix V V R) (i : V) :
    M.adjugate i i = (cut M i).det := (fix_det M i).symm.trans (fix_cut M i)

theorem minor_identity (M : Matrix V V R) (i j : V) (h : i ≠ j) :
    M.det * (cut (cut M i) ⟨j,h.symm⟩).det =
      M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i := by
  have e := jacobi M i j h
  rw [fix_cut, cut_fix M i j h, fix_cut] at e
  exact e

theorem cut_char (A : Matrix V V R) (i : V) : cut A.charmatrix i = (cut A i).charmatrix := by
  apply Matrix.ext; intro x y
  by_cases h : x = y
  · subst y
    exact (charmatrix_apply_eq A x.val).trans (charmatrix_apply_eq (cut A i) x).symm
  have hn : x.val ≠ y.val := fun e => h (Subtype.ext e)
  exact (charmatrix_apply_ne A _ _ hn).trans (charmatrix_apply_ne (cut A i) _ _ h).symm

end Conduct
