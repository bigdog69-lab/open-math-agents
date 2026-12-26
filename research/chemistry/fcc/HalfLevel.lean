import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @bigdog69-lab
/-!
# Two discrete steps of the FCC half-level argument

The six flags are the edges of the signed-coordinate octahedron on which the
sum of the endpoint labels exceeds one. At most six of the twelve edges can
satisfy this comparison when the absolute coordinates are decreasing.

The local inputs are the increments of 48 times normalized volume and
16 times anisotropic area in the note's two cell tables. This file verifies
the cancellation at every insertion, its summed form, and the final arithmetic
rounding step. The geometric cell volumes and the isoperimetric limit are
separate mathematical inputs, not conclusions of this file.
-/

namespace FCCHalfLevel

structure Flags where
  ab : Bool
  ac : Bool
  bc : Bool
  amb : Bool
  amc : Bool
  bmc : Bool

/-- Edges with a sum exceeding one. The order of the labels is a ≥ b ≥ c ≥ 0. -/
noncomputable def patternAt (a b c : ℝ) : Flags :=
  ⟨decide (1 < a + b), decide (1 < a + c), decide (1 < b + c),
   decide (1 < a - b), decide (1 < a - c), decide (1 < b - c)⟩

def valid (s : Flags) : Bool :=
  (!s.ac || s.ab) && (!s.bc || s.ac) &&
  (!s.amb || s.amc) && (!s.bmc || s.amc) &&
  (!s.amc || s.ac) && (!s.bmc || s.bc)

lemma valid_patternAt {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    valid (patternAt a b c) = true := by
  have h1 : 1 < a + c → 1 < a + b := by intro h; linarith
  have h2 : 1 < b + c → 1 < a + c := by intro h; linarith
  have h3 : 1 < a - b → 1 < a - c := by intro h; linarith
  have h4 : 1 < b - c → 1 < a - c := by intro h; linarith
  have h5 : 1 < a - c → 1 < a + c := by intro h; linarith
  have h6 : 1 < b - c → 1 < b + c := by intro h; linarith
  simp only [valid, patternAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨⟨or_iff_not_imp_left.mpr (fun h => h1 (not_not.mp h)),
    or_iff_not_imp_left.mpr (fun h => h2 (not_not.mp h))⟩,
    or_iff_not_imp_left.mpr (fun h => h3 (not_not.mp h))⟩,
    or_iff_not_imp_left.mpr (fun h => h4 (not_not.mp h))⟩,
    or_iff_not_imp_left.mpr (fun h => h5 (not_not.mp h))⟩,
    or_iff_not_imp_left.mpr (fun h => h6 (not_not.mp h))⟩

def bit (p : Bool) : ℕ := if p then 1 else 0

/-- The eight triangles are in sign order +++, ++-, +-+, +--, -++, -+-, --+, ---. -/
def triangles (s : Flags) : List ℕ :=
  let p := bit s.ab
  let q := bit s.ac
  let r := bit s.bc
  let u := bit s.amb
  let v := bit s.amc
  let w := bit s.bmc
  [p + q + r, p + v + w, u + q, u + v, r, w, 0, 0]

/-- The six degrees are in order a, -a, b, -b, c, -c. -/
def vertices (s : Flags) : List ℕ :=
  let p := bit s.ab
  let q := bit s.ac
  let r := bit s.bc
  let u := bit s.amb
  let v := bit s.amc
  let w := bit s.bmc
  [p + q + u + v, 0, p + r + w, u, q + r, v + w]

def change (s : Flags) (tet oct : List ℤ) : ℤ :=
  ((triangles s).map fun j => tet[j]?.getD 0).sum +
  ((vertices s).map fun j => oct[j]?.getD 0).sum

def volume48 (s : Flags) : ℤ := change s [1,3,3,1] [2,8,6,8,2]
def area16 (s : Flags) : ℤ := change s [3,5,-5,-3] [8,10,0,-10,-8]

def neighbours (s : Flags) : ℤ :=
  bit s.ab + bit s.ac + bit s.bc + bit s.amb + bit s.amc + bit s.bmc

def axis (s : Flags) : ℤ := bit (!s.bc)
def diagonal (s : Flags) : ℤ := bit (!s.amc)
def isolated (s : Flags) : ℤ := bit (!s.ab)
def exceptional (s : Flags) : ℤ := bit (s.ab && !s.ac)

set_option maxHeartbeats 1500000 in
/-- Exhaust all 64 bit strings. Validity permits only ten. -/
theorem local_cancellation (s : Flags) (h : valid s = true) :
    volume48 s = 48 + 4 * axis s - 10 * diagonal s - 22 * isolated s - 6 * exceptional s ∧
    area16 s = 16 * (6 - neighbours s) - 24 * isolated s := by
  revert h
  rcases s with ⟨p,q,r,u,v,w⟩
  cases p <;> cases q <;> cases r <;> cases u <;> cases v <;> cases w <;> decide

/-- Sum over insertions with a single isolated first point. -/
theorem cancellation {ι : Type*} (A : Finset ι) (s : ι → Flags)
    (hv : ∀ i ∈ A, valid (s i) = true)
    (ho : ∑ i ∈ A, isolated (s i) = 1) :
    (∑ i ∈ A, volume48 (s i)) =
      48 * A.card + 4 * (∑ i ∈ A, axis (s i)) - 10 * (∑ i ∈ A, diagonal (s i)) -
      22 - 6 * (∑ i ∈ A, exceptional (s i)) ∧
    (∑ i ∈ A, area16 (s i)) = 16 * (6 * A.card - ∑ i ∈ A, neighbours (s i)) - 24 := by
  constructor
  · rw [Finset.sum_congr rfl fun i hi => (local_cancellation _ (hv i hi)).1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, ho]
    ring
  · rw [Finset.sum_congr rfl fun i hi => (local_cancellation _ (hv i hi)).2]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ho]
    ring

/-- An additive error of two in the FCC deficit suffices at every truncated-octahedron size. -/
theorem rounding {t m : ℤ} (ht : 0 ≤ t)
    (bound : 432 * (16*t^3 + 15*t^2 + 6*t + 1)^2 ≤ (m + 2)^3) :
    48*t^2 + 30*t + 6 ≤ m := by
  by_contra h
  have hle : m + 2 ≤ 48*t^2 + 30*t + 7 := by omega
  have cube : (m + 2)^3 ≤ (48*t^2 + 30*t + 7)^3 := by
    by_cases hpos : 0 ≤ m + 2
    · exact pow_le_pow_left₀ hpos hle 3
    · have hv : (m + 2)^3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
      exact hv.trans (by positivity)
  have gap : 0 < 2160*t^4 + 4104*t^3 + 2556*t^2 + 774*t + 89 := by positivity
  linarith only [bound, cube, gap]

end FCCHalfLevel
