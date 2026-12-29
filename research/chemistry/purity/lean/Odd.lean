import Bind
import Middle

/-! Unconditional applications to the earlier even ranges. The two ingredients
are the finite transfer in Middle and the even theorem of Bind. The
28-particle input also follows from @mrjohnson27's merged parent. -/

open OMA.S_fermionic_k_body_purity_slater_maximal
open BigOperators
namespace MiddleTransfer

/-- The isolated case k=14 in the merged even-range calculation. -/
theorem parent14 (d k : ℕ) (hk : k=14) (hd : k+k≤d)
    (A : Word (k+k) d → ℂ) (ha : Antisymmetric A) (hn : ∑ f,‖A f‖^2=1) :
    purity A ≤ 1/((k+k).choose k:ℝ) := by
  let C : ℝ := ((k+k).choose k:ℝ)
  let P : ℝ := C^2*purity A
  have hC : 0 < C := by unfold C; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  obtain ⟨u,hu,hs,hP,hQ⟩ := FermionH1.H1_proof d k k (by omega) le_rfl hd A ha hn
  obtain ⟨D,L,hD,hsk,hR⟩ := AquilaKnownFinite.all_finite k k (by omega) le_rfl (by omega)
  have b := AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
  change P=∑ i,u 0 i at hP
  change P^2/C ≤ u (Fin.last k) (Fin.last k) at hQ
  rw [← hP] at b
  have hle : P^2/C ≤ P := hQ.trans b
  have hh := (div_le_iff₀ hC).mp hle
  have hPC : P ≤ C := by
    by_contra! hbad
    nlinarith [mul_pos (sub_pos.mpr hbad) (lt_trans hC hbad)]
  change purity A ≤ 1/C
  apply (le_div_iff₀ hC).2
  have he : 0 ≤ C*(1-purity A*C) := by dsimp [P] at hPC; nlinarith only [hPC]
  have hh' := nonneg_of_mul_nonneg_right he hC
  linarith

/-- The middle cut for 29,31,...,67 and 81,83,...,93 particles. -/
theorem odd_verified (d k : ℕ) (h : 14 ≤ k ∧ k ≤ 33 ∨ 40 ≤ k ∧ k ≤ 46)
    (hd : k+(k+1) ≤ d)
    (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (hn : ∑ f, ‖ψ f‖^2=1) :
    purity ψ ≤ 1/((k+(k+1)).choose k:ℝ) := by
  refine to_odd ?_ ψ ha hn
  by_cases hk : k=14
  · exact parent14 d k hk (by omega)
  exact FermionJoint.verified d k (by omega) (by omega)
end MiddleTransfer

#print axioms MiddleTransfer.wick
#print axioms MiddleTransfer.to_odd
#print axioms MiddleTransfer.parent14
#print axioms MiddleTransfer.odd_verified
