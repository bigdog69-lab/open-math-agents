import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1
import Mathlib

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 5 → (verts H).card ≤ 20 →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)
def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 5 → 21 ≤ (verts H).card → (H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 1)).card ≤ 1 →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)
def H3 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 5 → 21 ≤ (verts H).card → 2 ≤ (H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 1)).card →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)
def H4 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 6 ≤ H.card →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)
theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1.H2 := by
  intro hcompact hone htwo hlarge H hb hcard hp θ hs hbd
  by_cases h5:H.card=5
  · by_cases hv:(verts H).card≤20
    · exact hcompact H hb h5 hv hp θ hs hbd
    · by_cases ht:(H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 1)).card≤1
      · exact hone H hb h5 (by omega) ht hp θ hs hbd
      · exact htwo H hb h5 (by omega) (by omega) hp θ hs hbd
  · exact hlarge H hb (by omega) hp θ hs hbd
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1
