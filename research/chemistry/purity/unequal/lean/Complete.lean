import Offset
import Odd

open OMA.S_fermionic_k_body_purity_slater_maximal

namespace FermionOffset

/-- The arithmetic statement of H4 as proposed in PR 373864. -/
theorem stripe_certificates (k a : ℕ) (h₁ : 15 ≤ k) (h₂ : k ≤ 16)
    (ha : k+2 ≤ a) (_hn : 28 < k+a) (_hu : a < 4096*k^5) :
    Certified k a := all_certificates k a h₁ h₂ ha

/-- All cuts of sizes 15 and 16 with at least that many particles on the other side. -/
theorem all_complements (d k a : ℕ) (h₁ : 15 ≤ k) (h₂ : k ≤ 16) (ha : k ≤ a)
    (hd : k+a ≤ d) (Ψ : (Fin (k+a) → Fin d) → ℂ) (hΨ : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2 = 1) : purity Ψ ≤ 1 / ((k+a).choose k : ℝ) := by
  rcases (show a=k ∨ a=k+1 ∨ k+2 ≤ a by omega) with h|h|h
  · subst a
    exact FermionJoint.verified d k (by omega) hd Ψ hΨ hn
  · subst a
    exact MiddleTransfer.odd_verified d k (by omega) hd Ψ hΨ hn
  · exact nonadjacent d k a h₁ h₂ h hd Ψ hΨ hn

end FermionOffset

#print axioms FermionOffset.stripe_certificates
#print axioms FermionOffset.all_complements
