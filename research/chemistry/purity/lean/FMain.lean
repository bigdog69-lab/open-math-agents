import FBlocks
import FParameters
import FDual
import FCert32
import FCert34

section
open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace FermionJoint

lemma physical {d k : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (hC : ((k+k).choose k:ℝ)^2 * purity Ψ ≤ ((k+k).choose k:ℝ)) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  have hc : 0 < ((k+k).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [hC]

/-- The two exceptional cuts of proposed reduction #373864. These
require joint symmetry at multiple anchors, beyond a single matrix. -/
theorem exceptional : ∀ d k : ℕ, (k=16 ∨ k=17) → k+k ≤ d →
    ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  intro d k hk _ Ψ ha hn
  obtain ⟨F,h0,hf,h12,h23,hrows⟩ := parameters Ψ ha hn
  apply physical
  rw [← hf]
  apply dual (by omega : k ≤ k+k) F h0 h12 h23 hrows
  rcases hk with rfl|rfl
  · exact case32
  · exact case34

lemma single {d k : ℕ}
    (h : ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ))
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  obtain ⟨F,_,hf,_,h23,hrows⟩ := parameters Ψ ha hn
  apply physical
  rw [← hf]
  exact h (F k) (h23 k) (fun x=>hrows k k rfl x (Nat.le_of_lt_succ x.isLt))

end FermionJoint

namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3

/- The linear programs are finite. Only entries at indices 0 through k
are needed. The summand in parentheses is the signed Johnson eigenvalue
AquilaGeneral.V k k x i b. The parity restriction is essential in some
cases. Integer separating hyperplanes verify these goals without floats.
The ranges are grouped by checking time and proof size. -/
def H1 : Prop := ∀ k : ℕ, (k=15 ∨ 18 ≤ k ∧ k ≤ 33) →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (((∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val:ℤ) * ((k-x.val+i.val).choose r.val:ℤ) *
            ((k-i.val).choose (b.val-r.val):ℤ)
          else 0) : ℤ) : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ)

def H2 : Prop := ∀ k : ℕ, 40 ≤ k → k ≤ 43 →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (((∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val:ℤ) * ((k-x.val+i.val).choose r.val:ℤ) *
            ((k-i.val).choose (b.val-r.val):ℤ)
          else 0) : ℤ) : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ)

def H3 : Prop := ∀ k : ℕ, 44 ≤ k → k ≤ 46 →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (((∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val:ℤ) * ((k-x.val+i.val).choose r.val:ℤ) *
            ((k-i.val).choose (b.val-r.val):ℤ)
          else 0) : ℤ) : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ)

/-- The first gap beyond the contiguous range and the unbounded tail. -/
def H4 : Prop := ∀ d k : ℕ, (34 ≤ k ∧ k ≤ 39 ∨ 47 ≤ k) → k+k ≤ d →
    ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1 / ((k+k).choose k:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_fermionic_k_body_purity_slater_maximal_R1.H2 := by
  intro h1 h2 h3 h4 d k hk hn _ hd Ψ ha hnorm
  by_cases hex : k=16 ∨ k=17
  · exact FermionJoint.exceptional d k hex hd Ψ ha hnorm
  by_cases h : k ≤ 33
  · exact FermionJoint.single (h1 k (by omega)) Ψ ha hnorm
  by_cases h' : k < 40
  · exact h4 d k (by omega) hd Ψ ha hnorm
  by_cases h'' : k ≤ 43
  · exact FermionJoint.single (h2 k (by omega) h'') Ψ ha hnorm
  by_cases hl : k ≤ 46
  · exact FermionJoint.single (h3 k (by omega) hl) Ψ ha hnorm
  exact h4 d k (by omega) hd Ψ ha hnorm

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3
end

#print axioms OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3.main
#print axioms FermionJoint.exceptional
