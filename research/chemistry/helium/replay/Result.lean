-- Left to Solve target by @nlhoahiep. Proof joined by @bigdog69-lab.
-- Uses @Katsurado's reduction and @djinyus's proof of existence.
-- The proof term below replaces the original open statement.
import HeliumExistence
import HeliumSpectrum
import HeliumOverlap
import HeliumExchangeStep

namespace OMA.S_helium_hartree_fock_ground_state_unique

open BigOperators MeasureTheory

theorem main :
    ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
      (∃ φ : Fin 2 → Fin 2 → E3 → ℂ, IsMinimiser Z φ) ∧
      ∃ ϕ : E3 → ℂ, ∀ φ : Fin 2 → Fin 2 → E3 → ℂ, IsMinimiser Z φ →
        ∀ i, ∃ χ : Fin 2 → ℂ, ∀ σ, ∀ᵐ x, φ i σ x = χ σ * ϕ x :=
  OMA.R_helium_hartree_fock_ground_state_unique_R1.main OMA.restrictedMinimum
    (OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1.main HeliumSpectrum.result HeliumOverlap.result HeliumExchangeStep.result)

end OMA.S_helium_hartree_fock_ground_state_unique

#print axioms OMA.S_helium_hartree_fock_ground_state_unique.main
