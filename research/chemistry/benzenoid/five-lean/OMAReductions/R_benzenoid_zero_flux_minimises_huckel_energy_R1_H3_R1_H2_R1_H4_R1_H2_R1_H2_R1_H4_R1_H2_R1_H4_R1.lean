import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
Separate the adjacent matching case (each adjacent full triangle has
no additional edge-adjacent full triangle) from the larger clusters.
This permits arbitrarily many adjacent pairs, even sharing original
cells with other pairs, with no bound on size or total triangle count.

Credit: @nlhoahiep (problem), the merged reduction authors, @mrjohnson27
for the merged seven-cell split, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card → (8 ≤ H.card ∨ 27 ≤ (verts H).card) →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    (∀ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H → cellsOf v ⊆ H →
    (u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2) →
    ∀ w : ℤ × ℤ × Bool, cellsOf w ⊆ H → w ≠ u → w ≠ v →
      (cellsOf u ∩ cellsOf w).card ≤ 1 ∧ (cellsOf v ∩ cellsOf w).card ≤ 1) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card → (8 ≤ H.card ∨ 27 ≤ (verts H).card) →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    ¬(∀ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H → cellsOf v ⊆ H →
    (u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2) →
    ∀ w : ℤ × ℤ × Bool, cellsOf w ⊆ H → w ≠ u → w ≠ v →
      (cellsOf u ∩ cellsOf w).card ≤ 1 ∧ (cellsOf v ∩ cellsOf w).card ≤ 1) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 H hb hsize hlarge hm hno hAdj θ hs hbd
  by_cases h : (∀ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H → cellsOf v ⊆ H →
    (u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2) →
    ∀ w : ℤ × ℤ × Bool, cellsOf w ⊆ H → w ≠ u → w ≠ v →
      (cellsOf u ∩ cellsOf w).card ≤ 1 ∧ (cellsOf v ∩ cellsOf w).card ≤ 1)
  · exact h1 H hb hsize hlarge hm hno hAdj h θ hs hbd
  · exact h2 H hb hsize hlarge hm hno hAdj h θ hs hbd
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
