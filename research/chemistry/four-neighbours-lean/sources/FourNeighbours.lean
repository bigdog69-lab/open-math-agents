import ContactCount
import CoverAnnulus

/-! Flatley and Theil, Conjecture 2.2.
Statement by @nlhoahiep, reduction by @drdedge.
The two spherical estimates and the proof by finite bounds are by @bigdog69-lab. -/

namespace OMA.S_touching_close_packed_atoms_share_four_neighbours

theorem main :
    ∀ Z : Set (EuclideanSpace ℝ (Fin 3)), (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ dist a b) →
      ∀ z ∈ Z, ∀ z' ∈ Z, dist z z' = 1 →
        (nbrs Z z).ncard = 12 → (nbrs Z z').ncard = 12 →
          4 ≤ (nbrs Z z ∩ nbrs Z z').ncard :=
  OMA.R_touching_close_packed_atoms_share_four_neighbours_R2.main PairCertificate.step1 PairCertificate.step2

#print axioms main

end OMA.S_touching_close_packed_atoms_share_four_neighbours
