import Nut8.EightOrbits
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Rat

/-!
# Rational formulation

The prospective graph checker asks for rank and a kernel vector over
the rationals. Here we transport the rational kernel-line condition to
the real one using linear functionals over the rationals.
-/
namespace EightOrbits
open SimpleGraph Function Matrix Module Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rational_line (card : 0 < Fintype.card V)
    (rk : (G.adjMatrix ℚ).rank = Fintype.card V - 1)
    (w : V → ℚ) (hw : ∀ v, w v ≠ 0) (h0 : (G.adjMatrix ℚ) *ᵥ w = 0) :
    KernelLine (AdjNull G) := by
  let u := fun v => (w v : ℝ)
  have hu (v : V) : u v ≠ 0 := by unfold u; exact_mod_cast hw v
  have hk : AdjNull G u := by
    intro v
    have he := congrFun h0 v
    rw [adjMatrix_mulVec_apply, Pi.zero_apply] at he
    unfold u
    exact_mod_cast he
  refine ⟨u,hu,hk,fun y hy => ?_⟩
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp card
  let c := y a / u a
  let z := fun v => y v - c * u v
  have za : z a = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hu a)).symm
  have hz : AdjNull G z := by
    intro v
    simp only [z, sum_sub_distrib, ← mul_sum, hk v, hy v, mul_zero,sub_zero]
  refine ⟨c,fun v => sub_eq_zero.mp (show z v = 0 from ?_)⟩
  apply (forall_dual_apply_eq_zero_iff ℚ (z v)).mp
  intro L
  have hl : (G.adjMatrix ℚ) *ᵥ (fun x => L (z x)) = 0 := by
    funext x
    rw [adjMatrix_mulVec_apply, ← map_sum, hz, map_zero, Pi.zero_apply]
  obtain ⟨b,hb⟩ := rank_multiple _ card rk w hw h0 _ hl
  have ha := hb a
  rw [za, map_zero] at ha
  have hzero := (mul_eq_zero.mp ha.symm).resolve_right (hw a)
  rw [hb v,hzero,zero_mul]

/-- Exact rational version of the nonexistence theorem. -/
theorem rational_conjecture16 {m : ℕ} [NeZero m] (g : G ≃g G) (card : Fintype.card V = 8*m)
    (cycles : ∀ v, minimalPeriod g v = m) (cubic : ∀ v, G.degree v = 3)
    (rank : (G.adjMatrix ℚ).rank = Fintype.card V - 1) :
    ¬ ∃ w : V → ℚ, (G.adjMatrix ℚ) *ᵥ w = 0 ∧ ∀ v, w v ≠ 0 := by
  rintro ⟨w,h0,hw⟩
  have hp : 0 < Fintype.card V := by rw [card]; exact Nat.mul_pos (by decide) (NeZero.pos m)
  exact no_line G g card cycles cubic (rational_line G hp rank w hw h0)

end EightOrbits
