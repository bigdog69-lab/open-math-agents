import Rigidity
import Patch

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- New intervals of non-FCC optima derived from @JB-EE's twin construction.

namespace FCC
open Finset OMA.S_fcc_clusters_have_most_contacts_large_n

/-- The twin populations, even with the additional patch, miss every
integral shell shift by at least m²/5. -/
theorem separated_shift {m N q : ℝ} (hm : 20000000 ≤ m) (hq : 1000000*q ≤ m^2)
    (hq0 : 0 ≤ q) (hn : N = Fit.nominal m - 3*(3*m+1)^2/4 + q)
    (z : ℤ) : m^2/5 ≤ |N - Fit.nominal m - m^2*(z:ℝ)| := by
  have hm₀ : 0 < m := by linarith only [hm]
  by_cases hz : z ≤ -7
  · have hz' : (z:ℝ) ≤ -7 := by exact_mod_cast hz
    apply le_trans _ (le_abs_self _)
    linarith only [hn,hq0,hm,mul_le_mul_of_nonneg_left hz' (sq_nonneg m),
      mul_le_mul_of_nonneg_left hm hm₀.le]
  · have hz' : (-6:ℝ) ≤ z := by exact_mod_cast (show -6 ≤ z by omega)
    apply le_trans _ (neg_le_abs _)
    linarith only [hn,hq,hm,mul_le_mul_of_nonneg_left hz' (sq_nonneg m),sq_nonneg m]

theorem shell_twin {k q : ℕ} (hm : M ≤ twinScale k) (hq : 1000000*q ≤ (twinScale k)^2) :
    Shell (twinScale k) (size k+q) := by
  have hm' : 20000000 ≤ (twinScale k:ℝ) := by exact_mod_cast M_large.trans hm
  have hq' : 1000000*(q:ℝ) ≤ (twinScale k:ℝ)^2 := by exact_mod_cast hq
  have h0 : 0 ≤ (twinScale k:ℝ) := by positivity
  refine ⟨hm,?_⟩
  rw [Nat.cast_add,size_eq]
  constructor <;> linarith only [h0,sq_nonneg (twinScale k:ℝ), hq',hm',
    mul_le_mul_of_nonneg_left hm' h0,Nat.cast_nonneg (α := ℝ) q]

theorem penalty {m N D q : ℝ} (hm : 20000000 ≤ m) (hq : 1000000*q ≤ m^2)
    (hq0 : 0 ≤ q) (hn : N = Fit.nominal m - 3*(3*m+1)^2/4 + q)
    (hQ : Quantized m N D) : 48*m^2 + 33*m/2 + m/35 - 715 ≤ D := by
  obtain ⟨z,hz⟩ := hQ
  have h := (separated_shift hm hq hq0 hn z).trans hz
  have hm₀ : 0 < m := by linarith only [hm]
  unfold Fit.nominal at hn
  apply le_of_mul_le_mul_left _ hm₀
  rcases le_total 0 (m*D - 16*m^3 - 2*N) with hp|hp
  · rw [max_eq_left hp] at h
    linarith only [h,hn,hm,hq0]
  · rw [max_eq_right hp] at h
    linarith only [h,hm,mul_le_mul_of_nonneg_left hm hm₀.le]

/-- At every sufficiently large odd m the reflected population starts
an interval of length at least m² / 10^6 with gap at least m / 100. -/
theorem interval {k q : ℕ} (hm : M ≤ twinScale k) (hq : 1000000*q ≤ (twinScale k)^2) :
    100*cA (size k+q) + twinScale k ≤ 100*c (size k+q) := by
  have hl := M_large.trans hm
  have hw : 1000*q.sqrt ≤ twinScale k := by
    have h := Nat.sqrt_le q
    by_contra! h'
    have hsq := Nat.mul_lt_mul_of_lt_of_lt h' h'
    nlinarith
  have low := Patch.extension (q:=q) (k:=k) (by omega)
  have hm' : 20000000 ≤ (twinScale k:ℝ) := by exact_mod_cast hl
  have hw' : 1000*(q.sqrt:ℝ) ≤ twinScale k := by exact_mod_cast hw
  have hq' : 1000000*(q:ℝ) ≤ (twinScale k:ℝ)^2 := by exact_mod_cast hq
  have hn : ((size k+q:ℕ):ℝ) = Fit.nominal (twinScale k) - 3*(3*(twinScale k:ℝ)+1)^2/4 + q := by
    rw [Nat.cast_add,size_eq]
    rfl
  have high := penalty hm' hq' (by positivity) hn (rigidity (shell_twin hm hq))
  suffices 100*(cA (size k+q):ℝ) + twinScale k ≤ 100*(c (size k+q):ℝ) by
    exact_mod_cast this
  linarith only [low,high,hm',hw']

end FCC
