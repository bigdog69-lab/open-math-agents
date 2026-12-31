import Shape

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section StabilityPart

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC


/-! We retain the measured population N as a free parameter.
    We record the two extra integrality conditions on the edge and
    singleton counts used in the sharp comparison. -/

namespace Fit

/-- Size of the nominal unreflected polytope. -/
noncomputable def nominal (m : ℝ) : ℝ := 16*m^3 + 15*m^2 + 6*m + 1

/-- Contact deficit of the nominal polytope. -/
noncomputable def base (m : ℝ) : ℝ := 48*m^2 + 30*m + 6

/-- The two terms in the expansion of the projection count. -/
noncomputable def quad (u x : ℝ) : ℝ := -x + 3*u^2/8
noncomputable def lin (z u : ℝ) : ℝ := z - 3*u/2

end Fit

open Fit

/-- Discrete input to the last step of the proof.  P and J denote the
population and projection sum of the fitted polytope.  E counts sites in
the symmetric difference.  The signed population discrepancy is σ.
The variables u, x, T denote the singleton/triple sum, quadratic energy,
and norm of the translated support shifts.  H is the population remainder.
The last line is the stability estimate after multiplication by m and
using D ≥ J(S). -/
def Fitted (m N D : ℝ) : Prop :=
  ∃ (z : ℤ) (u x T H E P J σ : ℝ),
    (∃ a : ℤ, u = a) ∧ (∃ b : ℤ, J = b) ∧
    |(z : ℝ)| ≤ 3*m/50 ∧
    ((z : ℝ) - 9*u/2)^2 ≤ 6*x ∧
    (T = 0 ∨ 1 ≤ T) ∧ T ≤ 3*m/100 ∧
    T^2 ≤ 2*x + (z : ℝ)^2/28 + 6 ∧
    |H| ≤ 78*T^3/25 + 29*T^2 + 25*T ∧
    J = base m + 2*m*z + quad u x + lin z u ∧
    P = nominal m + m^2*z + m*(quad u x + lin z u) + H ∧
    σ = N - P ∧ |σ| ≤ E ∧
    2*σ + 3*E/10 ≤ m*(D-J)

namespace Fit

/-- The bound on the signed sum of the six pair deviations follows from
the sum of their squares without taking a square root. -/
theorem six_deviations {a b c d e f x : ℝ}
    (h : a^2 + b^2 + c^2 + d^2 + e^2 + f^2 ≤ x) :
    (a+b+c+d+e+f)^2 ≤ 6*x := by
  linarith only [h,
    sq_nonneg (5*a-b-c-d-e-f), sq_nonneg (5*b-a-c-d-e-f),
    sq_nonneg (5*c-a-b-d-e-f), sq_nonneg (5*d-a-b-c-e-f),
    sq_nonneg (5*e-a-b-c-d-f), sq_nonneg (5*f-a-b-c-d-e)]

/-- Complete squares to bound both polynomial corrections. -/
theorem corrections {z u x : ℝ} (hr : (z - 9*u/2)^2 ≤ 6*x) :
    -x ≤ quad u x ∧ quad u x ≤ -7*x/9 + z^2/27 ∧
    |lin z u| ≤ z^2/10 + x/10 + 3 := by
  unfold quad lin
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [sq_nonneg u]
  · linarith only [hr, sq_nonneg (2*z - 9*u/2)]
  · linarith only [hr, sq_nonneg (z+10/3), sq_nonneg (z - 9*u/2 + 10)]
  · linarith only [hr, sq_nonneg (z-10/3), sq_nonneg (z - 9*u/2 - 10)]

/-- Absorb the cubic remainder using the size bound on T. -/
theorem remainder {m T x z H : ℝ} (hm : 10000 ≤ m)
    (hi : T = 0 ∨ 1 ≤ T) (ht : T ≤ 3*m/100)
    (htx : T^2 ≤ 2*x + z^2/28 + 6)
    (hh : |H| ≤ 78*T^3/25 + 29*T^2 + 25*T) :
    |H/m| ≤ x/5 + z^2/250 + 3/5 := by
  have hm0 : 0 < m := by linarith only [hm]
  have ht2 : T ≤ T^2 := by
    rcases hi with rfl | h
    · norm_num
    · linarith only [h, sq_nonneg (T-1)]
  have hstep : |H| ≤ T^2*m/10 := by
    linarith only [hh, ht2, mul_le_mul_of_nonneg_right ht (sq_nonneg T),
      mul_le_mul_of_nonneg_right hm (sq_nonneg T), sq_nonneg T]
  rw [abs_div, abs_of_pos hm0]
  apply (div_le_iff₀ hm0).mpr
  linarith only [hstep, mul_le_mul_of_nonneg_right htx hm0.le,
    mul_nonneg (sq_nonneg z) hm0.le]

end Fit
end FCC
end StabilityPart
