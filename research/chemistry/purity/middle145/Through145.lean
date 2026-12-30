import Verified72
import Middle

/-!
Middle cuts of 112 through 145 particles, with no bound on the number
of orbitals. The odd step uses the fourth-moment identity in Middle.
The even step uses the integer checks and physical reduction in Derive.
-/

open OMA.S_fermionic_k_body_purity_slater_maximal
namespace StablePack

theorem middle145 (d k r : ℕ) (lo : 112 ≤ k+r) (hi : k+r ≤ 145)
    (h₁ : k ≤ r) (h₂ : r ≤ k+1) (hd : k+r ≤ d)
    (Ψ : (Fin (k+r) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2 = 1) :
    purity Ψ ≤ 1 / ((k+r).choose k : ℝ) := by
  have hk : 56 ≤ k := by omega
  have hu : k ≤ 72 := by omega
  rcases (show r=k ∨ r=k+1 by omega) with h|h
  · subst r
    exact verified72 d k hk hu hd Ψ ha hn
  · subst r
    exact MiddleTransfer.to_odd (verified72 d k hk hu (by omega)) Ψ ha hn

end StablePack

#print axioms StablePack.middle145
