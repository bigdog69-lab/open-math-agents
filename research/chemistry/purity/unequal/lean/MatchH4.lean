import Offset
import Proposal

/- Optional compatibility test for the proposed H4 in PR 373864.
   The proof of all_certificates imports only the merged R1. -/
theorem proposed_H4 :
    OMA.R_fermionic_k_body_purity_slater_maximal_R1_H3_R1.H4 := by
  intro k a lower upper gap _ _
  exact FermionOffset.all_certificates k a lower upper gap

#print axioms proposed_H4
