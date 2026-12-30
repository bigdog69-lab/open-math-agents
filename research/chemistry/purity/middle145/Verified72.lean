import Derive
import H56to62
import H63to67
import H68to72

open OMA.S_fermionic_k_body_purity_slater_maximal
namespace StablePack

theorem verified72 (d k : ℕ) (hl : 56 ≤ k) (hu : k ≤ 72) (_hd : k+k ≤ d)
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2=1) : purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  interval_cases k
  · exact FermionJoint.single (simple_middle (k := 56) Half56.P (by unfold Half56.S; decide) Half56.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 57) Half57.P (by unfold Half57.S; decide) Half57.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 58) Half58.P (by unfold Half58.S; decide) Half58.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 59) Half59.P (by unfold Half59.S; decide) Half59.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 60) Half60.P (by unfold Half60.S; decide) Half60.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 61) Half61.P (by unfold Half61.S; decide) Half61.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 62) Half62.P (by unfold Half62.S; decide) Half62.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 63) Half63.P (by unfold Half63.S; decide) Half63.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 64) Half64.P (by unfold Half64.S; decide) Half64.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 65) Half65.P (by unfold Half65.S; decide) Half65.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 66) Half66.P (by unfold Half66.S; decide) Half66.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 67) Half67.P (by unfold Half67.S; decide) Half67.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 68) Half68.P (by unfold Half68.S; decide) Half68.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 69) Half69.P (by unfold Half69.S; decide) Half69.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 70) Half70.P (by unfold Half70.S; decide) Half70.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 71) Half71.P (by unfold Half71.S; decide) Half71.ok) Ψ ha hn
  · exact FermionJoint.single (simple_middle (k := 72) Half72.P (by unfold Half72.S; decide) Half72.ok) Ψ ha hn

end StablePack

#print axioms StablePack.verified72
