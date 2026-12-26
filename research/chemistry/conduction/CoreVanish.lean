import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Vanishing of the regular block on noncore vertices

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
A lemma for the odd-even-ipso molecular conduction classification
of Fowler, Borg, Pickup and Sciriha, PCCP 22 (2020), Table 6.
For a real symmetric matrix with rational entries the scaled
negative spectral inverse on the noncore block is forced to vanish
if the core is independent and each noncore edge is insulating.
Here J is the adjugate of X I - A, and layer A k is its k-th
coefficient matrix. The last theorem states the result with these
coefficient hypotheses and no auxiliary assumptions.
-/
namespace Conduct
open Polynomial

abbrev Poly := Polynomial ℚ

def Low (p : Poly) (k : ℕ) : Prop := ∀ i < k, p.coeff i = 0

def Leading (p : Poly) (k : ℕ) : Prop := Low p k ∧ p.coeff k ≠ 0

variable {p q s t u v j : Poly} {k l : ℕ}

theorem Leading.atOrder (hp : p ≠ 0) : Leading p p.natTrailingDegree :=
  ⟨fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h,coeff_natTrailingDegree_ne_zero.mpr hp⟩

theorem Low.mono (h : Low p k) (e : l ≤ k) : Low p l := fun i hi => h i (hi.trans_le e)

end Conduct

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

namespace Conduct
open Matrix Polynomial
variable {V : Type} [Fintype V] [DecidableEq V]

theorem vanish_when_independent {A : Mat V} (ha : A.IsSymm)
    {k : ℕ} (he : A.charpoly.natTrailingDegree = k+1)
    (hc : ∀ i j, layer A k i i ≠ 0 → layer A k j j ≠ 0 → A i j = 0)
    (hn : ∀ i j, layer A k i i = 0 → layer A k j j = 0 → A i j ≠ 0 →
      layer A (k+1) j i = 0) {i j : V}
    (hi : layer A k i i = 0) (hj : layer A k j j = 0) :
    layer A (k+1) i j = 0 := by
  have hs := Leading.atOrder A.charpoly_monic.ne_zero
  rw [he] at hs
  have hw := (resolves ha hs).outer_zero hc hn
  have e := congrArg (fun M : Mat V => M i j) hw
  simpa [outerBlock,hi,hj] using e

end Conduct
