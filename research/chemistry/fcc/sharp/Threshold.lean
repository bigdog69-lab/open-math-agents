import Exact

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- Cube form of the exact infimum of the eventual additive constants.

namespace FCC
open OMA.S_fcc_clusters_have_most_contacts_large_n

theorem sup_estimate {m n : ℕ} (hw : Shell m n) :
    cA n ≤ 6*n ∧
    432*(n:ℝ)^2 ≤ (6*(n:ℝ)-cA n+21/16+10000000/(m:ℝ))^3 := by
  by_cases hc : 0 < cA n
  · obtain ⟨s,hs,hn,he⟩ := lattice_max hc (6*(m:ℤ))
    exact shell_bound hw hs hn he.ge
  have hzero : cA n = 0 := by omega
  rw [hzero,Nat.cast_zero]
  refine ⟨Nat.zero_le _,?_⟩
  have h : 1 ≤ (m:ℝ) := by
    exact_mod_cast (show 1 ≤ m by have := M_large.trans hw.1; omega)
  have hm0 : 0 < (m:ℝ) := by linarith only [h]
  apply Fit.tangent hm0 (Nat.cast_nonneg _)
  linarith only [hw.2.1,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n),
    h,mul_div_cancel₀ (10000000:ℝ) hm0.ne',Nat.cast_nonneg (α := ℝ) n]

/-- Precisely the constants strictly above 21/16 give eventual upper bounds.
The cube inequality is equivalent to adding C to the leading contact bound,
since the real cube is strictly increasing. -/
theorem threshold (C : ℝ) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀, 432*(n:ℝ)^2 ≤ (6*(n:ℝ)-cA n+C)^3) ↔ 21/16 < C := by
  constructor
  · rintro ⟨n₀,hu⟩
    by_contra! hc
    let m := max M n₀
    have hm : M ≤ m := le_max_left _ _
    have hn : n₀ ≤ population m := by
      have : n₀ ≤ m := le_max_right _ _
      unfold population
      omega
    have h := hu _ hn
    have hs := sharp_nominal hm
    let D := 6*(population m:ℝ)-cA (population m)
    have hd : 0 ≤ D := by
      have h₁ : (cA (population m):ℝ) + deficit m = 6*(population m:ℝ) := by
        exact_mod_cast exact_nominal hm
      unfold D
      linarith only [h₁, Nat.cast_nonneg (α := ℝ) (deficit m)]
    have hb : (D+C)^3 ≤ (D+21/16)^3 := by
      by_cases hp : 0 ≤ D+C
      · exact pow_le_pow_left₀ hp (by linarith only [hc]) 3
      · have hneg : (D+C)^3 ≤ 0 := by
          rw [pow_succ]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hp)
        exact hneg.trans (by positivity)
    exact (not_lt_of_ge (h.trans hb)) hs
  · intro hC
    have hp : 0 < C-21/16 := by linarith only [hC]
    obtain ⟨k,hk⟩ := exists_nat_gt (10000000/(C-21/16))
    refine ⟨max N₀ (16*k^3+50*k^2+1),?_⟩
    intro n hn
    obtain ⟨m,hw⟩ := find_shell ((le_max_left _ _).trans hn)
    have hm : k ≤ m := by
      by_contra! h
      have hu : n ≤ 16*m^3+50*m^2 := by exact_mod_cast hw.2.2
      have h₂ := Nat.pow_le_pow_left h.le 2
      have h₃ := Nat.pow_le_pow_left h.le 3
      omega
    have hm' : 10000000/(C-21/16) < m :=
      hk.trans_le (Nat.cast_le.mpr hm)
    have hpos : 0 < (m:ℝ) := lt_trans (by positivity) hm'
    have he : 10000000/(m:ℝ) ≤ C-21/16 := by
      rw [div_le_iff₀ hpos, mul_comm]
      exact ((div_lt_iff₀ hp).mp hm').le
    obtain ⟨hl,hb⟩ := sup_estimate hw
    have hl' : (cA n:ℝ) ≤ 6*(n:ℝ) := by exact_mod_cast hl
    refine hb.trans (pow_le_pow_left₀ ?_ ?_ 3)
    · have ht : 0 ≤ 10000000/(m:ℝ) := by positivity
      linarith only [ht,hl']
    · linarith only [he]

end FCC
