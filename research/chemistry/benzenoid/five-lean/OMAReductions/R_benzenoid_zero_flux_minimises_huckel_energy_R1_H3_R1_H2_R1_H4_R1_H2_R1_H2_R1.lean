import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 6 → (verts H).card ≤ 22 →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 6 → (verts H).card = 23 →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H3 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 6 → 24 ≤ (verts H).card →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H4 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 H hb hsize hm hno θ hs hbd
  by_cases h6:H.card=6
  · by_cases hsmall:(verts H).card≤22
    · exact h1 H hb h6 hsmall hm hno θ hs hbd
    · by_cases hmid:(verts H).card=23
      · exact h2 H hb h6 hmid hm hno θ hs hbd
      · exact h3 H hb h6 (by omega) hm hno θ hs hbd
  · exact h4 H hb (by omega) hm hno θ hs hbd
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
