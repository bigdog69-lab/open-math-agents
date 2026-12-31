import Geometry
import Tangent

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- Uses @JB-EE's lattice geometry with a uniform population range.

namespace FCC

/-- Explicit threshold. Its magnitude comes from the support theorem. -/
def M : ℕ := 10^550
def N₀ : ℕ := 16 * M^3

theorem M_large : 20000000 ≤ M := by
  have h : 10^8 ≤ M := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- Shell with an integral scale and real population estimates. -/
def Shell (m n : ℕ) : Prop :=
  M ≤ m ∧ 16*(m:ℝ)^3 ≤ n ∧ (n:ℝ) ≤ 16*(m:ℝ)^3+50*(m:ℝ)^2

theorem find_shell {n : ℕ} (hn : N₀ ≤ n) : ∃ m, Shell m n := by
  have htop : ∃ k : ℕ, n < 16*(k+1)^3 := by
    refine ⟨n,?_⟩
    have h := Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ 3 by decide)
    rw [pow_one] at h
    omega
  let m := Nat.find htop
  have hi : n < 16*(m+1)^3 := Nat.find_spec htop
  have hlo : 16*m^3 ≤ n := by
    by_cases h : m = 0
    · simp [h]
    have hprev : ¬ n < 16*(m-1+1)^3 :=
      Nat.find_min htop (show m-1 < m by omega)
    rw [Nat.sub_add_cancel (by omega)] at hprev
    omega
  have hm : M ≤ m := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show m+1 ≤ M by omega) 3
    change 16*M^3 ≤ n at hn
    omega
  refine ⟨m,hm,by exact_mod_cast hlo,?_⟩
  have hm' : 100 ≤ (m:ℝ) := by
    exact_mod_cast (show 100 ≤ m by have := M_large; omega)
  have hN : (n:ℝ) < 16*((m:ℝ)+1)^3 := by exact_mod_cast hi
  linarith only [hN,hm',mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) m)]

theorem shell_bound {m n : ℕ} (hw : Shell m n) {s : Finset Site}
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hn : s.card = n) {e : ℕ}
    (he : 2*e ≤ oriented s embed) :
    e ≤ 6*n ∧ 432*(n:ℝ)^2 ≤ (6*(n:ℝ) - e + 21/16 + 10000000/(m:ℝ))^3 := by
  obtain ⟨hm,hl,hu⟩ := hw
  have hm₀ : 20000000 ≤ m := M_large.trans hm
  have hm₁ : 10000 ≤ (m:ℝ) := by exact_mod_cast (show 10000 ≤ m by omega)
  have hm₂ : 1000 ≤ scale m := by unfold scale; omega
  obtain ⟨t,ht,hcard,hor,hb⟩ := compress hs
  have hp := projection_bound ht
  have htn := hcard.trans hn
  have hJ : J t + e ≤ 6*n := by omega
  refine ⟨by omega,?_⟩
  have hJ' : (J t:ℝ) + e ≤ 6*(n:ℝ) := by exact_mod_cast hJ
  have hshell : 432*(n:ℝ)^2 ≤ ((J t:ℝ)+21/16+10000000/(m:ℝ))^3 := by
    apply Fit.shell ⟨m,by simp⟩ hm₁ hl hu
    intro hthin
    have hm0 : 0 < (m:ℝ) := by linarith only [hm₁]
    have hcap : (J t:ℝ) ≤ 48*(m:ℝ)^2 + 120*(m:ℝ) := by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hthin,hu,sq_nonneg (m:ℝ)]
    have hc : Competitive m t := ⟨ht, by rw [htn]; exact ⟨hl,hu⟩, hb, hcap⟩
    have hf := fit_of_estimates hm₂ (full_geometry hm) (lattice_remainder (by omega)) t hc
    rw [htn] at hf
    exact hf
  exact hshell.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hJ']) 3)

/-- Integer form for a finite subset of the A₃ lattice. -/
theorem edge_bound {m n : ℕ} (hw : Shell m n) {s : Finset Site}
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hn : s.card = n) {e : ℕ}
    (he : 2*e ≤ oriented s embed) :
    432*(n:ℤ)^2 ≤ (6*(n:ℤ) - (e:ℤ) + 2)^3 := by
  obtain ⟨hle,h⟩ := shell_bound hw hs hn he
  have hm : 20000000 ≤ (m:ℝ) := by exact_mod_cast M_large.trans hw.1
  have hr : 10000000/(m:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith only [hm] : 0 < (m:ℝ))]
    linarith only [hm]
  have he' : (e:ℝ) ≤ 6*(n:ℝ) := by exact_mod_cast hle
  have hw' : 432*(n:ℝ)^2 ≤ (6*(n:ℝ) - (e:ℝ) + 2)^3 := by
    apply h.trans
    apply pow_le_pow_left₀
    · have hq : 0 ≤ 10000000/(m:ℝ) := by positivity
      linarith only [hq,he']
    · linarith only [hr]
  exact_mod_cast hw'

open OMA.S_fcc_clusters_have_most_contacts_large_n

/-- No symmetry, connectivity or optimality assumption on the FCC packing. -/
theorem uniform {n m : ℕ} (hw : Shell m n)
    (x : Fin n → Fin 3 → ℝ) (hx : ∀ i, x i ∈ A) (hp : Packing x) :
    432*(n:ℝ)^2 ≤ (6*(n:ℝ) - contacts x + 21/16 + 10000000/(m:ℝ))^3 := by
  obtain ⟨s,hs,hn,he⟩ := lift_packing x hx hp (6*(m:ℤ))
  exact (shell_bound hw hs hn he.ge).2

theorem integer_bound {n : ℕ} (hn : N₀ ≤ n)
    (x : Fin n → Fin 3 → ℝ) (hx : ∀ i, x i ∈ A) (hp : Packing x) :
    432*(n:ℤ)^2 ≤ (6*(n:ℤ) - (contacts x:ℤ) + 2)^3 := by
  obtain ⟨m,hw⟩ := find_shell hn
  obtain ⟨s,hs,hcard,he⟩ := lift_packing x hx hp (6*(m:ℤ))
  exact edge_bound hw hs hcard he.ge

end FCC
