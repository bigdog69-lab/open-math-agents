import FMain
import FAll

open OMA.S_fermionic_k_body_purity_slater_maximal

namespace FermionJoint
open OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3

theorem first : H1 := finite1
theorem second : H2 := finite2
theorem third : H3 := finite3

/-- The 26 dimension-free middle-cut bounds covered by this package. -/
theorem verified (d k : ℕ) (h : 15 ≤ k ∧ k ≤ 33 ∨ 40 ≤ k ∧ k ≤ 46) (hd : k+k ≤ d)
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  by_cases hex : k = 16 ∨ k = 17
  · exact exceptional d k hex hd Ψ ha hn
  by_cases h1 : k ≤ 33
  · exact single (first k (by omega)) Ψ ha hn
  by_cases h2 : k ≤ 43
  · exact single (second k (by omega) h2) Ψ ha hn
  exact single (third k (by omega) (by omega)) Ψ ha hn

end FermionJoint
#print axioms FermionJoint.verified
