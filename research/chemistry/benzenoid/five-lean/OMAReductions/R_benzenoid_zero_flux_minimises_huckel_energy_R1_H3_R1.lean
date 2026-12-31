import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1
import Mathlib

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

/-- Pericondensed benzenoids with at most four cells. The finite small-cell
case has a separate proof using the Fourier coefficients through degree 16. -/
def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card ≤ 4 →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

/-- Larger pericondensed benzenoids; the first unsolved cell count is five. -/
def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 5 ≤ H.card →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.H3 := by
  intro hsmall hlarge H hB hperi θ hs hbd
  by_cases hcard : H.card ≤ 4
  · exact hsmall H hB hcard hperi θ hs hbd
  · exact hlarge H hB (by omega) hperi θ hs hbd

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1
