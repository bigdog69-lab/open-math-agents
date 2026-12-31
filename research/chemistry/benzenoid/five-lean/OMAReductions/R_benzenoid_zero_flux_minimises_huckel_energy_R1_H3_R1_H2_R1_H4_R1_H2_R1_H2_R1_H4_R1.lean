import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
Separate the arbitrary seven-or-more-cell family with pairwise edge-disjoint
full elementary dual triangles from the remaining family containing two
full elementary triangles with a common dual edge. No restriction on the
number of full triangles, nor on sharing one original cell in the first
family. The first prospective child admits a protected-core weighted
determinant induction; the second retains the genuinely adjacent cores.

Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card →
    (∃ u v : ℤ × ℤ × Bool, u ≠ v ∧ cellsOf u ⊆ H ∧ cellsOf v ⊆ H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧
      (u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2) ∧
      ∀ w : ℤ × ℤ × Bool, cellsOf w ⊆ H → w = u ∨ w = v) →
    (∀ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H → cellsOf v ⊆ H → u ≠ v →
      (cellsOf u ∩ cellsOf v).card ≤ 1) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card →
    (∃ u v : ℤ × ℤ × Bool, u ≠ v ∧ cellsOf u ⊆ H ∧ cellsOf v ⊆ H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧
      (u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2) ∧
      ∀ w : ℤ × ℤ × Bool, cellsOf w ⊆ H → w = u ∨ w = v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

theorem main : H1 → H2 →
    OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 H hb hsize hmore hno θ hθ hbθ
  by_cases h : ∀ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H → cellsOf v ⊆ H → u ≠ v →
      (cellsOf u ∩ cellsOf v).card ≤ 1
  · exact h1 H hb hsize hmore hno h θ hθ hbθ
  · push_neg at h
    obtain ⟨u, v, hu, hv, hne, hcard⟩ := h
    exact h2 H hb hsize hmore hno ⟨u, v, hu, hv, hne, by omega⟩ θ hθ hbθ
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
