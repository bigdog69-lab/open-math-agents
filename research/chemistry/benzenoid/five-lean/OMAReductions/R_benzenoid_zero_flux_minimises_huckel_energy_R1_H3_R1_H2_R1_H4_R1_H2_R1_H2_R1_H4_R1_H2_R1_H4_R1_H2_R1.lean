import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
Separate the complete small full-core components (isolated vertices,
isolated adjacent pairs, and closed three-vertex paths) from larger
clusters. A rigorous private weighted determinant argument supports
the first case for arbitrary original region size.

Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy


def H1 : Prop :=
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
    (∀ u v w : ℤ × ℤ × Bool,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) →
    (v≠w ∧ (cellsOf v∩cellsOf w).card=2) →
      (∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),cellsOf a⊆H) ∧
      ∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),∀ z : ℤ × ℤ × Bool,
        cellsOf z⊆H → z∉({u,v,w}:Finset (ℤ × ℤ × Bool)) →
        (cellsOf a∩cellsOf z).card≤1) →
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
    ¬(∀ u v w : ℤ × ℤ × Bool,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) →
    (v≠w ∧ (cellsOf v∩cellsOf w).card=2) →
      (∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),cellsOf a⊆H) ∧
      ∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),∀ z : ℤ × ℤ × Bool,
        cellsOf z⊆H → z∉({u,v,w}:Finset (ℤ × ℤ × Bool)) →
        (cellsOf a∩cellsOf z).card≤1) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 H hb hsize hlarge hm hno hAdj hNM θ hs hbd
  by_cases h : (∀ u v w : ℤ × ℤ × Bool,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) →
    (v≠w ∧ (cellsOf v∩cellsOf w).card=2) →
      (∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),cellsOf a⊆H) ∧
      ∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),∀ z : ℤ × ℤ × Bool,
        cellsOf z⊆H → z∉({u,v,w}:Finset (ℤ × ℤ × Bool)) →
        (cellsOf a∩cellsOf z).card≤1)
  · exact h1 H hb hsize hlarge hm hno hAdj hNM h θ hs hbd
  · exact h2 H hb hsize hlarge hm hno hAdj hNM h θ hs hbd
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
