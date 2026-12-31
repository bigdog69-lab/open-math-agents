import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 7 → (verts H).card ≤ 25 →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 7 → (verts H).card = 26 → 2 ≤ (H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 4)).card →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H3 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 7 → (verts H).card = 26 → (H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 4)).card < 2 →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H4 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card → (8 ≤ H.card ∨ 27 ≤ (verts H).card) →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 H hb hsize hm hno hAdj θ hs hbd
  by_cases h7:H.card=7
  · by_cases hsmall:(verts H).card≤25
    · exact h1 H hb h7 hsmall hm hno hAdj θ hs hbd
    · by_cases h26:(verts H).card=26
      · by_cases hd:2≤(H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 4)).card
        · exact h2 H hb h7 h26 hd hm hno hAdj θ hs hbd
        · exact h3 H hb h7 h26 (by omega) hm hno hAdj θ hs hbd
      · exact h4 H hb hsize (Or.inr (by omega)) hm hno hAdj θ hs hbd
  · exact h4 H hb hsize (Or.inl (by omega)) hm hno hAdj θ hs hbd
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
