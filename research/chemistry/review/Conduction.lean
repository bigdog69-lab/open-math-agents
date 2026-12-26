/- Complete Lean proof by @bigdog69-lab with OpenAI Codex (GPT-6).
   Standalone review copy assembled from the files named below.
   Lean 4.33.1, mathlib4 0df444a360eaa60ab8c11dca51a86af692955474.
   The end of this file prints the axiom dependencies. -/
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- conduction/lean/DCon/Orders.lean
section
/-!
# Orders at zero and the distinct-terminal conduction rule

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
The order of the zero polynomial is infinite. "Low p k" is the
assertion that p has order at least k, including this case.
-/
namespace Conduct
open Polynomial

abbrev Poly := Polynomial ℚ

def Low (p : Poly) (k : ℕ) : Prop := ∀ i < k, p.coeff i = 0

def Leading (p : Poly) (k : ℕ) : Prop := Low p k ∧ p.coeff k ≠ 0

/-- The order of j is the least order among the four polynomials.
We require the least order to be finite, automatic because s is monic. -/
def Pass (s t u v j : Poly) : Prop :=
  ∃ k, Leading j k ∧ Low s k ∧ Low t k ∧ Low u k ∧ Low v k ∧
    (s.coeff k ≠ 0 ∨ t.coeff k ≠ 0 ∨ u.coeff k ≠ 0 ∨ v.coeff k ≠ 0)

variable {p q s t u v j : Poly} {k l : ℕ}

theorem Leading.atOrder (hp : p ≠ 0) : Leading p p.natTrailingDegree :=
  ⟨fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h,coeff_natTrailingDegree_ne_zero.mpr hp⟩

theorem Low.mono (h : Low p k) (e : l ≤ k) : Low p l := fun i hi => h i (hi.trans_le e)

theorem Low.next (h : Low p k) (e : p.coeff k = 0) : Low p (k+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h _ hlt
  · exact e

theorem Low.mul (hp : Low p k) (hq : Low q l) : Low (p*q) (k+l) := by
  apply X_pow_dvd_iff.mp
  rw [pow_add]
  exact mul_dvd_mul (X_pow_dvd_iff.mpr hp) (X_pow_dvd_iff.mpr hq)

theorem Low.sub (hp : Low p k) (hq : Low q k) : Low (p-q) k := by
  intro i hi
  rw [coeff_sub,hp _ hi,hq _ hi,sub_zero]

theorem Low.coeff_mul (hp : Low p k) (hq : Low q l) :
    (p*q).coeff (k+l) = p.coeff k * q.coeff l := by
  obtain ⟨a,rfl⟩ := X_pow_dvd_iff.mpr hp
  obtain ⟨b,rfl⟩ := X_pow_dvd_iff.mpr hq
  rw [mul_mul_mul_comm, ← pow_add]
  have he (r : Poly) (n : ℕ) : (X^n * r).coeff n = r.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul r n 0
  rw [he,he,he]
  exact (constantCoeff : Poly →+* ℚ).map_mul a b

theorem Leading.cancel (hp : Leading p k) (h : Low (p*q) (k+l)) : Low q l := by
  by_cases hq : q = 0
  · subst q
    intro i _
    simp
  have hl := Leading.atOrder hq
  have hn : (p*q).coeff (k+q.natTrailingDegree) ≠ 0 := by
    rw [hp.1.coeff_mul hl.1]
    exact mul_ne_zero hp.2 hl.2
  exact hl.1.mono (by by_contra! he; exact hn (h _ (by omega)))

theorem Pass.atMin (h : Pass s t u v j) (hj : Low j k)
    (hmin : s.coeff k ≠ 0 ∨ t.coeff k ≠ 0 ∨ u.coeff k ≠ 0) :
    j.coeff k ≠ 0 ∧ Low v k := by
  obtain ⟨i,⟨hi,hne⟩,hs,ht,hu,hv,_⟩ := h
  have hl : k ≤ i := by by_contra! e; exact hne (hj i e)
  have he : i ≤ k := by
    by_contra! e
    rcases hmin with h|h|h
    · exact h (hs _ e)
    · exact h (ht _ e)
    · exact h (hu _ e)
  obtain rfl := le_antisymm hl he
  exact ⟨hne,hv⟩

theorem offCore (hs : Leading s k) (ht : Low t k) (hu : Low u k) (hj : Low j k)
    (id : s*v = t*u - j*j) : Pass s t u v j ↔ j.coeff k ≠ 0 := by
  refine ⟨fun p => (p.atMin hj (Or.inl hs.2)).1, fun h => ?_⟩
  have hv : Low v k := hs.cancel (by rw [id]; exact (ht.mul hu).sub (hj.mul hj))
  exact ⟨k,⟨hj,h⟩,hs.1,ht,hu,hv,Or.inl hs.2⟩

theorem onCore (hs : Leading s (k+1)) (ht : Leading t k) (hu : Leading u k)
    (hj : Low j k) (id : s*v = t*u - j*j) :
    Pass s t u v j ↔ j.coeff k * j.coeff k = t.coeff k * u.coeff k := by
  have he : (s*v).coeff (k+k) = t.coeff k*u.coeff k - j.coeff k*j.coeff k := by
    rw [id, coeff_sub,ht.1.coeff_mul hu.1,hj.coeff_mul hj]
  constructor
  · intro h
    have hv := (h.atMin hj (Or.inr (Or.inl ht.2))).2
    exact (sub_eq_zero.mp (he.symm.trans (hs.1.mul hv _ (by omega)))).symm
  · intro h
    have hn : j.coeff k ≠ 0 := fun hz => (mul_ne_zero ht.2 hu.2)
      (by rw [← h,hz,zero_mul])
    have hl : Low (s*v) (k+k) := by
      rw [id]
      exact (ht.1.mul hu.1).sub (hj.mul hj)
    have hm := hl.next (by rw [he,h,sub_self])
    have hv : Low v k := hs.cancel (by rwa [show k+1+k=k+k+1 by omega])
    exact ⟨k,⟨hj,hn⟩,hs.1.mono (by omega),ht.1,hu.1,hv,Or.inr (Or.inl ht.2)⟩

end Conduct
end

-- conduction/lean/DCon/Minors.lean
section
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
end

-- conduction/lean/DCon/Layers.lean
section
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
end

-- conduction/lean/DCon/Projector.lean
section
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
end

-- conduction/lean/DCon/Links.lean
section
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
end

-- conduction/lean/DCon/Devices.lean
section
/-!
# The polynomial model of the d-omni conduction questions

The three tests in this file agree with the definitions of Fowler,
Borg, Pickup and Sciriha, PCCP (2020), DOI 10.1039/C9CP05792G,
and the problem briefs on Left to Solve. The cut matrices delete
a row and the corresponding column, including in the empty case.
-/
namespace Conduct
open Polynomial Matrix
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def nullity (A : Mat V) : ℕ := A.charpoly.natTrailingDegree

/-- Both wires at one vertex. -/
def Ipso (A : Mat V) (i : V) : Prop := nullity (cut A i) ≤ nullity A

/-- Distinct terminals. The second deletion is in the remaining graph. -/
def Pair (A : Mat V) (i j : V) : Prop :=
  ∃ h : i ≠ j, Pass A.charpoly (cut A i).charpoly (cut A j).charpoly
    (cut (cut A i) ⟨j,h.symm⟩).charpoly (J A i j)

theorem leading (A : Mat V) : Leading A.charpoly (nullity A) :=
  Leading.atOrder A.charpoly_monic.ne_zero

theorem delete_one (A : Mat V) (i : V) : (cut A i).charpoly = J A i i := by
  rw [J,adj_cut,cut_char]
  rfl

theorem device_eq {A : Mat V} (ha : A.IsSymm) {i j : V} (h : i ≠ j) :
    A.charpoly * (cut (cut A i) ⟨j,h.symm⟩).charpoly =
      J A i i * J A j j - J A i j * J A i j := by
  have ht := minor_identity A.charmatrix i j h
  rw [cut_char,cut_char] at ht
  rw [show A.charmatrix.adjugate j i = J A i j from congrFun (congrFun (symJ ha).eq i) j] at ht
  exact ht

theorem pair_iff {A : Mat V} {i j : V} (h : i ≠ j) :
    Pair A i j ↔ Pass A.charpoly (J A i i) (J A j j)
      (cut (cut A i) ⟨j,h.symm⟩).charpoly (J A i j) := by
  unfold Pair
  rw [delete_one,delete_one]
  exact ⟨fun ⟨_,e⟩ => e, fun e => ⟨h,e⟩⟩

/-- All the information from the polynomial test which is used in
the graph arguments. -/
structure Rules (A P Q : Mat V) : Prop where
  ipso : ∀ i, Ipso A i ↔ P i i ≠ 0 ∨ Q i i ≠ 0
  core : ∀ i j, i ≠ j → P i i ≠ 0 → P j j ≠ 0 → (Pair A i j ↔ Linked P i j)
  mixed : ∀ i j, P i i ≠ 0 → P j j = 0 → ¬ Pair A i j
  outside : ∀ i j, i ≠ j → P i i = 0 → P j j = 0 → (Pair A i j ↔ Q i j ≠ 0)

theorem rules {A : Mat V} (ha : A.IsSymm) {k : ℕ} (he : nullity A = k+1) :
    Rules A (layer A k) (layer A (k+1)) := by
  have hs := leading A
  rw [he] at hs
  have r := resolves ha hs
  have hj := lowJ ha hs.1
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hc := leading (cut A i)
    rw [delete_one] at hc
    rw [Ipso,he]
    change _ ↔ (J A i i).coeff k ≠ 0 ∨ (J A i i).coeff (k+1) ≠ 0
    constructor
    · intro h
      have hl : k ≤ nullity (cut A i) := by
        by_contra! hlt
        exact hc.2 (hj i i _ hlt)
      have e : nullity (cut A i) = k ∨ nullity (cut A i) = k+1 := by omega
      rcases e with e|e
      · exact Or.inl (e ▸ hc.2)
      · exact Or.inr (e ▸ hc.2)
    · rintro (h|h) <;> by_contra! hf <;> exact h (hc.1 _ (by omega))
  · intro i j hij hi hj'
    rw [pair_iff hij,onCore hs ⟨hj _ _,hi⟩ ⟨hj _ _,hj'⟩ (hj _ _) (device_eq ha hij)]
    exact ⟨r.linked hi hj',fun h => h.eq r.ps⟩
  · intro i j hi hj' h
    have hij : i ≠ j := by rintro rfl; exact hi hj'
    have hn := ((pair_iff hij).mp h).atMin (hj i j) (Or.inr (Or.inl hi))
    exact hn.1 (r.zero_col hj' i)
  · intro i j hij hi hj'
    rw [pair_iff hij]
    exact offCore hs ((hj i i).next hi) ((hj j j).next hj')
      ((hj i j).next (r.zero_col hj' i)) (device_eq ha hij)

end
end Conduct
end

-- conduction/lean/DCon/Vanish.lean
section
/-!
# A vanishing lemma for the noncore block

If a symmetric matrix has independent core, and every off-core
edge insulates, the whole noncore-by-noncore block of Q vanishes.
Keep this block as a matrix W on *all* vertices, padded with zeros.
-/
namespace Conduct
open Matrix Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem vanish_idem {B : Mat V} (h : B*B = B) (ht : B.trace = 0) : B = 0 := by
  have hid : IsIdempotentElem (toLin' B) := by
    change (toLin' B).comp (toLin' B) = toLin' B
    rw [← toLin'_mul,h]
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid
    ((trace_toLin'_eq B).trans ht)
  exact toLin'.injective (h0.trans (map_zero _).symm)

theorem vanish_of_trace {A W : Mat V} {t : ℚ} (ht : t ≠ 0)
    (h : W*A*W = t • W) (hz : (A*W).trace = 0) : W = 0 := by
  have e : (t⁻¹ • (A*W))*(t⁻¹ • (A*W)) = t⁻¹ • (A*W) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc A W,← Matrix.mul_assoc W,
      h,Matrix.mul_smul,inv_smul_smul₀ ht]
  have z := vanish_idem e (by rw [trace_smul,hz,smul_zero])
  have h0 := (smul_eq_zero.mp z).resolve_left (inv_ne_zero ht)
  rw [Matrix.mul_assoc,h0,mul_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left ht

def outerBlock (P Q : Mat V) : Mat V :=
  of fun i j => if P i i = 0 ∧ P j j = 0 then Q i j else 0

variable {A P Q : Mat V} {a : ℚ}

theorem Resolves.zero_row (r : Resolves A P Q a) {i : V} (h : P i i = 0) (j : V) :
    P i j = 0 := (show P i j = P j i from congrFun (congrFun r.ps.eq j) i).trans (r.zero_col h j)

theorem Resolves.outer_zero (r : Resolves A P Q a)
    (hc : ∀ i j, P i i ≠ 0 → P j j ≠ 0 → A i j = 0)
    (hn : ∀ i j, P i i = 0 → P j j = 0 → A i j ≠ 0 → Q j i = 0) :
    outerBlock P Q = 0 := by
  let W := outerBlock P Q
  have wp : W * P = 0 := by
    ext i j
    rw [mul_apply,Matrix.zero_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : P k k = 0
    · rw [r.zero_row hk,mul_zero]
    · simp [W,outerBlock,hk]
  have wa (i j : V) (hj : P j j ≠ 0) : (W * A) i j = 0 := by
    by_cases hi : P i i = 0
    · have hij : i ≠ j := by rintro rfl; exact hj hi
      have e : (W*A) i j = (Q*A) i j := by
        rw [mul_apply,mul_apply]
        apply sum_congr rfl
        intro k _
        by_cases hk : P k k = 0
        · simp [W,outerBlock,hi,hk]
        · rw [hc k j hk hj,mul_zero,mul_zero]
      rw [e,r.qa,Matrix.sub_apply,r.zero_row hi,Matrix.smul_apply,one_apply_ne hij,
        smul_zero,sub_zero]
    · simp [mul_apply,W,outerBlock,hi]
  have waw : W*A*W = (-a) • W := by
    have hq : W*A*Q = (-a) • W := by
      rw [Matrix.mul_assoc,r.aq,mul_sub,wp,Matrix.mul_smul,Matrix.mul_one,zero_sub,neg_smul]
    ext i j
    by_cases hj : P j j = 0
    · rw [← hq,mul_apply,mul_apply]
      apply sum_congr rfl
      intro k _
      by_cases hk : P k k = 0
      · simp [W,outerBlock,hj,hk]
      · rw [wa i k hk,zero_mul,zero_mul]
    · simp [mul_apply,W,outerBlock,hj]
  apply vanish_of_trace (neg_ne_zero.mpr r.nonzero) waw
  change ∑ i, (A*W) i i = 0
  apply sum_eq_zero
  intro i _
  rw [mul_apply]
  apply sum_eq_zero
  intro j _
  by_cases he : A i j = 0
  · rw [he,zero_mul]
  by_cases h : P j j = 0 ∧ P i i = 0
  · simp [W,outerBlock,h,hn i j h.2 h.1 he]
  simp [W,outerBlock,h]

end
end Conduct
end

-- conduction/lean/DCon/ShortPaths.lean
section
/-! # Consequences of conduction at distances one and two -/
namespace Conduct
open Matrix SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Ad (G : SimpleGraph V) [DecidableRel G.Adj] : Mat V := G.adjMatrix ℚ

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Mat V}
  {x y z : V}

def OddI (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, Odd (G.dist x y) → ¬ Pair (Ad G) x y

def EvenC (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, x ≠ y → Even (G.dist x y) → Pair (Ad G) x y

def EdgeI (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, G.Adj x y → ¬ Pair (Ad G) x y

def TwoC (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, G.dist x y = 2 → Pair (Ad G) x y

theorem OddI.edges (o : OddI G) : EdgeI G :=
  fun _ _ e => o _ _ (by rw [dist_eq_one_iff_adj.mpr e]; exact ⟨0,rfl⟩)

theorem EvenC.twos (f : EvenC G) : TwoC G := by
  intro i j e
  have ne : i ≠ j := by rintro rfl; simp at e
  exact f i j ne (by rw [e]; exact ⟨1,rfl⟩)

theorem EdgeI.edge (o : EdgeI G) (e : G.Adj x y) : ¬ Pair (Ad G) x y :=
  o _ _ e

theorem TwoC.two (f : TwoC G) (hG : G.Connected) (hxy : x ≠ y)
    (hx : G.Adj x z) (hy : G.Adj y z) (hne : ¬G.Adj x y) : Pair (Ad G) x y := by
  have hle : G.dist x y ≤ G.dist x z + G.dist z y := hG.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hx,dist_eq_one_iff_adj.mpr hy.symm] at hle
  have h₀ := (hG.dist_eq_zero_iff).ne.mpr hxy
  have h₁ := dist_eq_one_iff_adj.not.mpr hne
  exact f _ _ (by omega)

theorem Rules.no_link (r : Rules (Ad G) P Q) (o : EdgeI G)
    (hx : P x x ≠ 0) (hy : P y y ≠ 0) (e : G.Adj x y) :
    ¬ Linked P x y := fun l => o.edge e ((r.core _ _ e.ne hx hy).mpr l)

theorem Rules.silent (r : Rules (Ad G) P Q) (o : EdgeI G)
    (hx : P x x = 0) (hy : P y y = 0) (e : G.Adj x y) : Q x y = 0 :=
  Classical.byContradiction fun h => o.edge e ((r.outside _ _ e.ne hx hy).mpr h)

theorem Rules.close (r : Rules (Ad G) P Q) (f : TwoC G) (hG : G.Connected)
    (hx : P x x ≠ 0) (hy : P y y = 0) (ex : G.Adj x z) (ey : G.Adj y z) :
    G.Adj x y := by
  have hxy : x ≠ y := by rintro rfl; exact hx hy
  exact Classical.byContradiction fun h => r.mixed x y hx hy (f.two hG hxy ex ey h)

theorem Rules.same (r : Rules (Ad G) P Q) (f : TwoC G) (hG : G.Connected)
    (hx : P x x ≠ 0) (hy : P y y ≠ 0) (ex : G.Adj x z) (ey : G.Adj y z)
    (h : ¬ G.Adj x y) : Linked P x y := by
  by_cases hxy : x = y
  · subst y; exact linked_self _ _
  exact (r.core x y hxy hx hy).mp (f.two hG hxy ex ey h)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem propagate (hG : G.Connected) {R : V → Prop} (h : R x)
    (step : ∀ i j, R i → G.Adj i j → R j) (u : V) : R u := by
  suffices ∀ a b, G.Reachable a b → R a → R b from this _ _ (hG x u) h
  rintro a b ⟨p⟩
  induction p with
  | nil => exact id
  | cons e _ ih => exact fun ha => ih (step _ _ ha e)

end
end Conduct
end

-- conduction/lean/DCon/NullOne.lean
section
/-! # ICC and IXC are impossible at nullity one. -/
namespace Conduct
open Matrix SimpleGraph Polynomial
variable {V : Type} [Fintype V] [DecidableEq V]

theorem rank_one_link {A : Mat V} (ha : A.IsSymm) (e : nullity A = 1)
    {i j : V} (hi : layer A 0 i i ≠ 0) (hj : layer A 0 j j ≠ 0) :
    Linked (layer A 0) i j := by
  by_cases hij : i = j
  · subst j; exact linked_self _ _
  have hs := leading A
  rw [e] at hs
  have r := resolves (k:=0) ha hs
  apply r.linked hi hj
  have h := congrArg (fun p : Poly => p.coeff 0) (device_eq ha hij)
  have coeff_mul_zero (u v : Poly) : (u*v).coeff 0 = u.coeff 0 * v.coeff 0 :=
    Low.coeff_mul (k:=0) (l:=0) (by intro n hn; omega) (by intro n hn; omega)
  simp only [coeff_mul_zero,coeff_sub,hs.1 0 (by decide),zero_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With an edge and nullity one, insulating at all edges already
precludes universal ipso conduction. No constraint on other pairs is used. -/
theorem fail_ipso (e : nullity (Ad G) = 1) (o : EdgeI G)
    {x y : V} (ex : G.Adj x y) : ∃ n, ¬ Ipso (Ad G) n := by
  let P := layer (Ad G) 0
  let Q := layer (Ad G) 1
  have ha : (Ad G).IsSymm := G.isSymm_adjMatrix
  have s : Rules (Ad G) P Q := rules (k:=0) ha e
  have hs := leading (Ad G)
  rw [e] at hs
  have r : Resolves (Ad G) P Q _ := resolves (k:=0) ha hs
  have no : ∀ i j, P i i ≠ 0 → P j j ≠ 0 → ¬ G.Adj i j :=
    fun _ _ hi hj h => s.no_link o hi hj h (rank_one_link ha e hi hj)
  have hc : ∀ i j, P i i ≠ 0 → P j j ≠ 0 → Ad G i j = 0 := by
    intro i j hi hj
    rw [Ad,adjMatrix_apply,if_neg (no i j hi hj)]
  have hn : ∀ i j, P i i = 0 → P j j = 0 → Ad G i j ≠ 0 → Q j i = 0 := by
    intro i j hi hj h
    have hij : G.Adj i j := by
      by_contra hh
      exact h (by rw [Ad,adjMatrix_apply,if_neg hh])
    exact s.silent o hj hi hij.symm
  have hw := r.outer_zero hc hn
  have outside : ∃ n, P n n = 0 := by
    by_contra! hall
    exact no x y (hall x) (hall y) ex
  obtain ⟨n,hn⟩ := outside
  have hq : Q n n = 0 := by
    have hh := congrArg (fun M : Mat V => M n n) hw
    simpa [outerBlock,hn] using hh
  exact ⟨n,by rw [s.ipso]; simp [hn,hq]⟩

/-- Both ICC and IXC require an odd pair, odd insulation, and ipso
conduction everywhere. This excludes both, including the vacuous
even-pair convention for X. -/
theorem no_ICC_or_IXC (hG : G.Connected) (e : nullity (Ad G) = 1)
    (existsOdd : ∃ x y, Odd (G.dist x y)) (o : EdgeI G) (allIpso : ∀ x, Ipso (Ad G) x) :
    False := by
  obtain ⟨x,y,hxy⟩ := existsOdd
  have ne : x ≠ y := by rintro rfl; simp at hxy
  let : Nontrivial V := ⟨x,y,ne⟩
  obtain ⟨z,hz⟩ := hG.preconnected.exists_adj_of_nontrivial x
  obtain ⟨n,hn⟩ := fail_ipso e o hz
  exact hn (allIpso n)

end Conduct
end

-- conduction/lean/DCon/Many.lean
section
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
end

-- conduction/lean/DCon/Join.lean
section
/-!
# Propagating the distance-two conditions

Adjacent core vertices cannot be linked. Two nonadjacent core
vertices with a common neighbour must be linked. A core and a
noncore vertex with a common neighbour must be adjacent.
-/
namespace Conduct
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P Q : Mat V} {a : ℚ} {c d n : V}

namespace Rules
variable (s : Rules (Ad G) P Q) (g : G.Connected) (f : TwoC G)
include s g f

/-- If the core is independent, all core vertices lie in the
same projective class. -/
theorem single_class (ind : ∀ i j, P i i ≠ 0 → P j j ≠ 0 → ¬G.Adj i j)
    (hc : P c c ≠ 0) (hd : P d d ≠ 0) : Linked P c d := by
  let R (x : V) := ∃ i, P i i ≠ 0 ∧ Linked P c i ∧ (x=i ∨ (P x x = 0 ∧ G.Adj i x))
  have init : R c := ⟨c,hc,linked_self P c,Or.inl rfl⟩
  have step : ∀ x y, R x → G.Adj x y → R y := by
    rintro x y ⟨i,hi,li,hx⟩ h
    rcases hx with rfl|⟨_,e⟩
    · exact ⟨x,hi,li,Or.inr ⟨Classical.byContradiction (fun hy => ind _ _ hi hy h),h⟩⟩
    by_cases hy : P y y = 0
    · exact ⟨i,hi,li,Or.inr ⟨hy,s.close f g hi hy e h.symm⟩⟩
    exact ⟨y,hy,li.trans (s.same f g hi hy e h.symm (ind i y hi hy)),Or.inl rfl⟩
  obtain ⟨i,_,li,h⟩ := propagate g init step d
  rcases h with rfl|h
  · exact li
  exact (hd h.1).elim

theorem core_edge (r : Resolves (Ad G) P Q a) (he : 2 ≤ nullity (Ad G)) :
    ∃ c d, P c c ≠ 0 ∧ P d d ≠ 0 ∧ G.Adj c d := by
  by_contra! ind
  obtain ⟨i,hi⟩ := r.some_core
  obtain ⟨j,hj,hn⟩ := r.different hi (small_cut r.sym he i)
  exact hn (s.single_class g f ind hi hj)

/-- Starting at any core vertex, we can find a noncore neighbour,
provided the noncore set is nonempty. -/
theorem boundary (hc : P c c ≠ 0) (hn : P n n = 0) :
    ∃ y, P y y = 0 ∧ G.Adj c y := by
  by_contra! h
  let R (x : V) := P x x ≠ 0 ∧ ∀ y, P y y = 0 → ¬G.Adj x y
  have init : R c := ⟨hc,h⟩
  have step : ∀ x y, R x → G.Adj x y → R y := by
    rintro x y ⟨hx,no⟩ e
    exact ⟨fun hy => no y hy e,fun z hz ez => no z hz (s.close f g hx hz e ez.symm)⟩
  exact (propagate g init step n).1 hn

/-- Once the core has an edge c--d and there is a noncore
vertex, every noncore vertex is adjacent to every core vertex. -/
theorem full_join (o : EdgeI G) (hc : P c c ≠ 0) (hd : P d d ≠ 0)
    (ecd : G.Adj c d) (hn : P n n = 0) :
    ∀ x y, P x x ≠ 0 → P y y = 0 → G.Adj x y := by
  obtain ⟨b,hb,cb⟩ := s.boundary g f hc hn
  have db := s.close f g hd hb ecd.symm cb.symm
  have separate := s.no_link o hc hd ecd
  have either (i j : V) (hi : P i i ≠ 0)
      (ij : G.Adj i j) (cj : G.Adj c j) (dj : G.Adj d j) :
      G.Adj i c ∨ G.Adj i d := by
    by_contra! hh
    exact separate ((s.same f g hi hc ij cj hh.1).symm.trans (s.same f g hi hd ij dj hh.2))
  let R (x : V) := (P x x ≠ 0 → G.Adj x c ∨ G.Adj x d) ∧
    (P x x = 0 → G.Adj c x ∧ G.Adj d x)
  have init : R c := ⟨fun _ => Or.inr ecd,fun h => (hc h).elim⟩
  have step : ∀ x y, R x → G.Adj x y → R y := by
    rintro x y ⟨h₁,h₂⟩ exy
    by_cases hx : P x x = 0
    · obtain ⟨cx,dx⟩ := h₂ hx
      exact ⟨fun hy => either y x hy exy.symm cx dx,
        fun hy => ⟨s.close f g hc hy cx exy.symm,s.close f g hd hy dx exy.symm⟩⟩
    have xb : G.Adj x b := (h₁ hx).elim
      (fun xc => s.close f g hx hb xc cb.symm)
      (fun xd => s.close f g hx hb xd db.symm)
    refine ⟨fun hy => either y b hy (s.close f g hy hb exy.symm xb.symm) cb db,?_⟩
    intro hy
    rcases h₁ hx with xc|xd
    · have cy := s.close f g hc hy xc.symm exy.symm
      exact ⟨cy,s.close f g hd hy ecd.symm cy.symm⟩
    · have dy := s.close f g hd hy xd.symm exy.symm
      exact ⟨s.close f g hc hy ecd dy.symm,dy⟩
  have all := propagate g init step
  intro x y hx hy
  obtain ⟨cy,dy⟩ := (all y).2 hy
  exact ((all x).1 hx).elim (fun xc => s.close f g hx hy xc cy.symm)
    (fun xd => s.close f g hx hy xd dy.symm)

end Rules
end Conduct
end

-- conduction/lean/DCon/Classes.lean
section
/-! # Totals over proportionality classes -/
namespace Conduct
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def cores (P : Mat V) : Finset V := univ.filter fun x => P x x ≠ 0
def others (P : Mat V) : Finset V := (cores P)ᶜ

variable {P : Mat V} {i j : V}

omit [DecidableEq V] in
@[simp] theorem mem_cores : i ∈ cores P ↔ P i i ≠ 0 := by simp [cores]
@[simp] theorem mem_others : i ∈ others P ↔ P i i = 0 := by simp [others]

open scoped Classical in
def blockOf (P : Mat V) (x : V) : Finset V := (cores P).filter (Linked P x)

omit [DecidableEq V] in
@[simp] theorem mem_blockOf : j ∈ blockOf P i ↔ P j j ≠ 0 ∧ Linked P i j := by
  classical
  simp [blockOf]

omit [DecidableEq V] in
theorem Linked.blocks (h : Linked P i j) : blockOf P i = blockOf P j := by
  ext x
  simp only [mem_blockOf]
  exact and_congr_right fun _ => ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

/-- If the total of the cores is -1, and every class has total
t - 1, then 0 < t < 1 as soon as two classes are present. -/
theorem class_bounds (hi : P i i ≠ 0) (hj : P j j ≠ 0) (hne : ¬ Linked P i j)
    {w : V → ℚ} {t : ℚ} (total : ∑ x ∈ cores P, w x = -1)
    (each : ∀ x, P x x ≠ 0 → ∑ y ∈ blockOf P x, w y = t - 1) :
    0 < t ∧ t < 1 := by
  classical
  let B := (cores P).image (blockOf P)
  have mem (x : V) (hx : P x x ≠ 0) : blockOf P x ∈ B :=
    mem_image_of_mem _ (mem_cores.mpr hx)
  have diff : blockOf P i ≠ blockOf P j := by
    intro he
    have h : j ∈ blockOf P i := he.symm ▸ mem_blockOf.mpr ⟨hj,linked_self P j⟩
    exact hne (mem_blockOf.mp h).2
  have big : 1 < B.card := one_lt_card.mpr ⟨_,mem i hi,_,mem j hj,diff⟩
  have union : B.biUnion id = cores P := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,hxs⟩ := mem_biUnion.mp hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hs
      exact mem_cores.mpr (mem_blockOf.mp hxs).1
    · intro hx
      exact mem_biUnion.mpr ⟨_,mem x (mem_cores.mp hx),mem_blockOf.mpr
        ⟨mem_cores.mp hx,linked_self P x⟩⟩
  have disj : (↑B : Set (Finset V)).PairwiseDisjoint id := by
    intro s hs u hu hsu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro z hx hy
    exact hsu ((mem_blockOf.mp hx).2.trans (mem_blockOf.mp hy).2.symm).blocks
  have h : -1 = (B.card:ℚ)*(t-1) := by
    calc
      _ = ∑ x ∈ B.biUnion id, w x := by rw [union,total]
      _ = ∑ _ ∈ B, (t-1) := by
        rw [sum_biUnion disj]
        apply sum_congr rfl
        intro s hs
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
        exact each x (mem_cores.mp hx)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have r : (1:ℚ) < B.card := by exact_mod_cast big
  have pos : (0:ℚ) < B.card := lt_trans zero_lt_one r
  constructor
  · exact (mul_lt_mul_iff_right₀ pos).mp (by rw [mul_zero]; linarith)
  · exact (mul_lt_mul_iff_right₀ pos).mp (by rw [mul_one]; linarith)

end
end Conduct
end

-- conduction/lean/DCon/Totals.lean
section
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
end

-- conduction/lean/DCon/Higher.lean
section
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
end

-- conduction/lean/DCon/Cases.lean
section
/-!
# The three singular cases

Here "X" on distinct even pairs includes an empty pair set, while
"X" for ipso devices requires mixed behaviour. These corollaries
spell out all the existence clauses. The preceding theorems give
slightly stronger statements.
-/
namespace Conduct
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def EvenPair (x y : V) := x ≠ y ∧ Even (G.dist x y)

def EvenX : Prop :=
  (¬∃ x y, EvenPair G x y) ∨
    ((∃ x y, EvenPair G x y ∧ Pair (Ad G) x y) ∧
      (∃ x y, EvenPair G x y ∧ ¬ Pair (Ad G) x y))

def ICC1 : Prop :=
  G.Connected ∧ nullity (Ad G) = 1 ∧
    (∃ x y, Odd (G.dist x y)) ∧ OddI G ∧
    (∃ x y, EvenPair G x y) ∧ EvenC G ∧ ∀ x, Ipso (Ad G) x

def IXC1 : Prop :=
  G.Connected ∧ nullity (Ad G) = 1 ∧
    (∃ x y, Odd (G.dist x y)) ∧ OddI G ∧ EvenX G ∧ ∀ x, Ipso (Ad G) x

def ICX2plus : Prop :=
  G.Connected ∧ 2 ≤ nullity (Ad G) ∧
    (∃ x y, Odd (G.dist x y)) ∧ OddI G ∧
    (∃ x y, EvenPair G x y) ∧ EvenC G ∧
    (∃ x, Ipso (Ad G) x) ∧ ∃ y, ¬ Ipso (Ad G) y

theorem exclude_ICC1 : ¬ICC1 G := by
  rintro ⟨g,e,h,o,_,_,all⟩
  exact no_ICC_or_IXC g e h o.edges all

theorem exclude_IXC1 : ¬IXC1 G := by
  rintro ⟨g,e,h,o,_,all⟩
  exact no_ICC_or_IXC g e h o.edges all

theorem exclude_ICX2plus : ¬ICX2plus G := by
  rintro ⟨g,e,_,o,_,f,_,m,no⟩
  exact no (no_ICX g e o.edges f.twos m)

end Conduct
end

-- conduction/lean/Audit.lean
section
#print axioms Conduct.exclude_ICC1
#print axioms Conduct.exclude_IXC1
#print axioms Conduct.exclude_ICX2plus
#print axioms Conduct.no_ICC_or_IXC
#print axioms Conduct.no_ICX
#print axioms Conduct.rules
#print axioms Conduct.fail_ipso
end
