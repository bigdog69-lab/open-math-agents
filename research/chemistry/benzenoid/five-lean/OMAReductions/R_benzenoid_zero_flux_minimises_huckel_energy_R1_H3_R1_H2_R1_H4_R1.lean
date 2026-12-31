import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1
import Mathlib

/-! Split the remaining pericondensed branch by the exact number of triple
lattice vertices. The exactly-one branch has a complete independent private
Lean proof for every finite size (no phase restriction), so this route
isolates the actual unresolved multiple-interior case. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 6 ≤ H.card →
    (∃ o : ℤ × ℤ × Bool, cellsOf o ⊆ H ∧ ∀ w : ℤ × ℤ × Bool, cellsOf w ⊆ H → w=o) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 6 ≤ H.card →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

lemma three_incident_cells (v : ℤ × ℤ × Bool) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,t⟩
  cases t <;> simp [cellsOf,Finset.card_insert_of_notMem,Prod.mk.injEq] <;> omega

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1.H4 := by
  classical
  intro hone hmultiple H hb hsize hp θ hs hbd
  obtain ⟨v,hv,hcard⟩ := hp
  have he : cellsOf v∩H=cellsOf v :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard,three_incident_cells])
  have hsub : cellsOf v⊆H := Finset.inter_eq_left.mp he
  by_cases h : ∀ w : ℤ × ℤ × Bool, cellsOf w⊆H → w=v
  · exact hone H hb hsize ⟨v,hsub,h⟩ θ hs hbd
  · push_neg at h
    obtain ⟨w,hw,hne⟩ := h
    exact hmultiple H hb hsize ⟨w,v,hne,hw,hsub⟩ θ hs hbd

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1
