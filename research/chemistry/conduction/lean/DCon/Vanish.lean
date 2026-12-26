import DCon.Devices
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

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
