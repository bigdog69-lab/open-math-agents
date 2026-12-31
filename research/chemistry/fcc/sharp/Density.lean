import Interval

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).

/-!
# A positive lower density of macroscopic contact gaps

The normalization takes 300 times the contact gap before cubing.
The constants simplify the count and are not optimized.
-/

namespace FCC
open Finset OMA.S_fcc_clusters_have_most_contacts_large_n

/-- For this many sites, an unrestricted packing gains at least
one three-hundredth of the cube root of its population. -/
def Gain (n : ℕ) : Prop := 0 < n ∧ n ≤ (300*(c n - cA n))^3

private theorem ranges {k q : ℕ} (hm : M ≤ twinScale k)
    (hq : 1000000*q ≤ (twinScale k)^2) :
    16*(twinScale k)^3 ≤ size k+q ∧
    size k+q < 16*(twinScale k+1)^3 ∧ Gain (size k+q) := by
  have hh := M_large.trans hm
  have h := interval hm hq
  have hc := shell_twin hm hq
  have hl : 16*(twinScale k)^3 ≤ size k+q := by exact_mod_cast hc.2.1
  have hs : size k+q < 16*(twinScale k+1)^3 := by
    have h' : ((size k+q:ℕ):ℝ) < 16*((twinScale k:ℝ)+1)^3 := by
      rw [Nat.cast_add,size_eq]
      have hq' : 1000000*(q:ℝ) ≤ (twinScale k:ℝ)^2 := by exact_mod_cast hq
      linarith only [hq',sq_nonneg (twinScale k:ℝ), Nat.cast_nonneg (α := ℝ) (twinScale k)]
    exact_mod_cast h'
  refine ⟨hl,hs,?_,?_⟩
  · have : 0 < (twinScale k)^3 := pow_pos (by omega) _
    omega
  · have hu : size k+q ≤ 16*(twinScale k)^3 + 50*(twinScale k)^2 := by
      exact_mod_cast hc.2.2
    have hl' : twinScale k ≤ 100*(c (size k+q) - cA (size k+q)) := by omega
    have hu' : size k+q ≤ (3*twinScale k)^3 := by
      have hb : 50 ≤ twinScale k := by omega
      nlinarith only [hu,Nat.mul_le_mul_right ((twinScale k)^2) hb,
        Nat.zero_le ((twinScale k)^3)]
    exact hu'.trans (Nat.pow_le_pow_left (by omega) 3)

/-- The chosen intervals at distinct odd scales do not overlap. -/
private theorem before {k l q r : ℕ} (hkl : k < l) (hm : M ≤ twinScale k)
    (hq : 1000000*q ≤ (twinScale k)^2) :
    size k+q < size l+r := by
  have h : twinScale k+1 ≤ twinScale l := by unfold twinScale; omega
  have hm' : M ≤ twinScale l := by omega
  have hlo := (ranges (q:=0) hm' (by simp)).1
  have hhi := (ranges hm hq).2.1
  have hc := Nat.pow_le_pow_left h 3
  omega

private theorem total {m n : ℕ} (hw : Shell m n) : n ≤ 17*m^3 := by
  have hh : 50 ≤ m := by have := M_large.trans hw.1; omega
  have hu : n ≤ 16*m^3+50*m^2 := by exact_mod_cast hw.2.2
  nlinarith only [hu,Nat.mul_le_mul_right (m^2) hh]

private theorem volume {b m : ℕ} (hb : 1000 ≤ b) (hm : m ≤ 4*b+3) :
    17*m^3 ≤ 1200*b^3 := by
  have ht := Nat.pow_le_pow_left hm 3
  nlinarith only [ht,hb,Nat.mul_le_mul_right b hb,Nat.mul_le_mul_right (b^2) hb]

open scoped Classical in
theorem gain_frequent (N : ℕ) (hn : 2000*M^3 ≤ N) :
    N ≤ 300000000 * ((range N).filter Gain).card := by
  classical
  obtain ⟨m,hw⟩ := find_shell (show N₀ ≤ N by unfold N₀; omega)
  have hN := total hw
  have hNm : 16*m^3 ≤ N := by exact_mod_cast hw.2.1
  let b := m/4
  have hm : 4*b ≤ m ∧ m ≤ 4*b+3 := by dsimp [b]; omega
  have hb : M ≤ b := by
    by_contra! h
    have hu : m ≤ 4*M := by omega
    have hi := Nat.pow_le_pow_left hu 3
    have hpos : 0 < M^3 := pow_pos (by have := M_large; omega) _
    nlinarith only [hi,hn,hN,hpos]
  have hb0 : 1000 ≤ b := by have := M_large; omega
  let rows := Ico b (2*b)
  let cols := range (b^2/250000+1)
  have good {k q : ℕ} (h : (k,q) ∈ rows ×ˢ cols) :
      M ≤ twinScale k ∧ 1000000*q ≤ (twinScale k)^2 ∧ twinScale k+1 ≤ m := by
    simp only [rows,cols,mem_product,mem_Ico,mem_range] at h
    unfold twinScale
    have hh : 2*b ≤ 2*k+1 := by omega
    have hh' := Nat.pow_le_pow_left hh 2
    have hq : 250000*q ≤ b^2 := by omega
    refine ⟨by omega,?_,by omega⟩
    nlinarith only [hh',hq]
  have hc : (rows ×ˢ cols).card ≤ ((range N).filter Gain).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => size p.1 + p.2)
    · rintro ⟨k,q⟩ hp
      obtain ⟨h₁,h₂,h₃⟩ := good hp
      obtain ⟨_,hs,hg⟩ := ranges h₁ h₂
      have hx := Nat.pow_le_pow_left h₃ 3
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),hg⟩
    · rintro ⟨k,q⟩ hp ⟨l,r⟩ hp' he
      obtain ⟨h₁,h₂,_⟩ := good hp
      obtain ⟨h₁',h₂',_⟩ := good hp'
      change size k+q=size l+r at he
      rcases lt_trichotomy k l with h|h|h
      · exact False.elim ((before h h₁ h₂).ne he)
      · subst l
        exact Prod.ext rfl (Nat.add_left_cancel he)
      · exact False.elim ((before h h₁' h₂').ne he.symm)
  have hv := volume hb0 hm.2
  have hcnt : (rows ×ˢ cols).card = b*(b^2/250000+1) := by
    rw [card_product,Nat.card_Ico,card_range]
    congr 1
    omega
  rw [hcnt] at hc
  have hr : b^2 ≤ 250000*(b^2/250000+1) := by omega
  nlinarith only [hN,hv,hc,Nat.mul_le_mul_left b hr]

end FCC
