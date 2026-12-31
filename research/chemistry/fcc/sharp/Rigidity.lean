import Uniform

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- Uses the stability geometry due to @JB-EE.
-- This module is independent of the constant in the threshold theorem.

namespace FCC

/-- The distance of the population from a quantized shift is controlled
by the excess projection count above the tangent at scale m.
The bound is written without division. -/
def Quantized (m N D : ℝ) : Prop :=
  ∃ z : ℤ, |N - Fit.nominal m - m^2*(z:ℝ)| ≤
    5000*m + 7 * max (m*D - 16*m^3 - 2*N) 0

namespace Fit

private theorem localized {m z x y v : ℝ} (hm : 10000 ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : |z| ≤ 3*m/50)
    (hs : |m^2*z + m*v| ≤ 50*m^2)
    (hv : |v| ≤ 13*x/10 + 3*z^2/20 + 4 + y) :
    z^2 ≤ 3000 + 4*(x+y)/25 := by
  have hm0 : 0 < m := by linarith only [hm]
  let L := 13*x/10 + 3*z^2/20 + 4 + y
  have hl : 0 ≤ L := (abs_nonneg v).trans hv
  obtain ⟨hlo, hhi⟩ := abs_le.mp hv
  obtain ⟨h1lo,h1hi⟩ := abs_le.mp hs
  have h1 : m*|z| ≤ 50*m + L := by
    apply le_of_mul_le_mul_left _ hm0
    dsimp [L]
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
      linarith only [h1hi, mul_le_mul_of_nonneg_left hlo hm0.le]
    · rw [abs_of_nonpos h]
      linarith only [h1lo, mul_le_mul_of_nonneg_left hhi hm0.le]
  have h2 : z^2 ≤ 50*|z| + 3*L/50 := by
    apply le_of_mul_le_mul_left _ hm0
    have he : m * |z|^2 = m * z^2 := by rw [sq_abs]
    linarith only [he, mul_le_mul_of_nonneg_right h1 (abs_nonneg z),
      mul_le_mul_of_nonneg_right hz hl]
  dsimp [L] at h2
  linarith only [h2, sq_nonneg (|z|-50), sq_abs z, hx, hy]

private theorem weighted_slack {m z u x h w y R : ℝ} (hm : 10000 ≤ m)
    (hR : 0 ≤ R) (hz : |z| ≤ 3*m/50) (hr : (z - 9*u/2)^2 ≤ 6*x)
    (hh : |h| ≤ x/5 + z^2/250 + 3/5)
    (hw : |w| ≤ y)
    (hs : |m^2*z + m*(quad u x + lin z u + h + w)| ≤ 50*m^2)
    (hc : -quad u x - lin z u - 2*h + 3*y/10 ≤ 7+R) :
    |quad u x + lin z u + h + w| ≤ 5000+7*R := by
  have hx : 0 ≤ x := by linarith only [hr, sq_nonneg (z - 9*u/2)]
  have hy : 0 ≤ y := (abs_nonneg w).trans hw
  obtain ⟨hqlo, hqhi, hb⟩ := corrections hr
  obtain ⟨hblo, hbhi⟩ := abs_le.mp hb
  obtain ⟨hhlo, hhhi⟩ := abs_le.mp hh
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp hw
  have hv : |quad u x + lin z u + h + w| ≤ 13*x/10 + 3*z^2/20 + 4 + y := by
    apply abs_le.mpr
    constructor
    · linarith only [hqlo, hblo, hhlo, hwlo, sq_nonneg z]
    · linarith only [hqhi, hbhi, hhhi, hwhi, sq_nonneg z, hx]
  have hz2 := localized hm hx hy hz hs hv
  have hxy : x+y ≤ 3000+5*R := by
    linarith only [hz2,hc,hqhi,hbhi,hhhi,hx,hy,hR]
  linarith only [hv,hz2,hxy,hy,hR]

theorem discrete_slack {m N D : ℝ} (hm : 10000 ≤ m)
    (hl : 16*m^3 ≤ N) (hu : N ≤ 16*m^3+50*m^2) (hf : Fitted m N D) :
    Quantized m N D := by
  obtain ⟨z,u,x,T,H,E,P,J,σ,_,_,hz,hr,hi,ht,htx,hh,hj,hp,hs,hw,hd⟩ := hf
  let S := max (m*D - 16*m^3 - 2*N) 0
  have hm0 : 0 < m := by linarith only [hm]
  have hpos : 0 ≤ S := le_max_right _ _
  have hbound : m*D - 16*m^3 - 2*N ≤ S := le_max_left _ _
  have hH : m*(H/m) = H := mul_div_cancel₀ H hm0.ne'
  have hσ : m*(σ/m) = σ := mul_div_cancel₀ σ hm0.ne'
  have hE : m*(E/m) = E := mul_div_cancel₀ E hm0.ne'
  have hS : m*(S/m) = S := mul_div_cancel₀ S hm0.ne'
  have hw' : |σ/m| ≤ E/m := by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_right hw hm0.le
  have he : N - nominal m - m^2*(z:ℝ) = m*(quad u x + lin z u + H/m + σ/m) := by
    linarith only [hp,hs,hσ,hH]
  unfold nominal at hp
  unfold base at hj
  have hb := weighted_slack hm (div_nonneg hpos hm0.le) hz hr (remainder hm hi ht htx hh) hw'
    (by
      apply abs_le.mpr
      constructor <;> linarith only [hH,hσ,hs,hp,hl,hu,hm,
          mul_le_mul_of_nonneg_left hm hm0.le])
    (by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hd,hp,hs,hH,hE,hm,congrArg (fun t : ℝ => m*t) hj,hbound,hS])
  refine ⟨z,?_⟩
  rw [he,abs_mul,abs_of_pos hm0]
  change _ ≤ 5000*m + 7*S
  linarith only [mul_le_mul_of_nonneg_left hb hm0.le,hS]

end Fit

theorem high_slack {m N D : ℝ} (hm : 10000 ≤ m) (hl : 16*m^3 ≤ N)
    (hu : N ≤ 16*m^3+50*m^2) (hd : 48*m^2+120*m ≤ D) : Quantized m N D := by
  have hm0 : 0 < m := by linarith only [hm]
  refine ⟨0,?_⟩
  rw [Int.cast_zero,mul_zero,sub_zero]
  unfold Fit.nominal
  apply abs_le.mpr
  constructor <;> linarith only [hm,hl,hu,sq_nonneg m,mul_le_mul_of_nonneg_left hd hm0.le,
    le_max_left (m*D - 16*m^3 - 2*N) 0]

open OMA.S_fcc_clusters_have_most_contacts_large_n

/-- A population whose FCC optimum has bounded additive error must be
within O(m) sites of an integer support shift. -/
theorem rigidity {m n : ℕ} (hw : Shell m n) :
    Quantized m n (6*(n:ℝ)-cA n) := by
  obtain ⟨hm,hl,hu⟩ := hw
  have hm₀ : 20000000 ≤ m := M_large.trans hm
  have hm₁ : 10000 ≤ (m:ℝ) := by exact_mod_cast (show 10000 ≤ m by omega)
  have hm0 : 0 < (m:ℝ) := by linarith only [hm₁]
  by_cases hc : 0 < cA n
  · obtain ⟨s,hs,hn,he⟩ := lattice_max hc (6*(m:ℤ))
    obtain ⟨t,ht,hcard,hor,hb⟩ := compress hs
    have hp := projection_bound ht
    have htn := hcard.trans hn
    have hJ : J t + cA n ≤ 6*n := by omega
    have hJ' : (J t:ℝ) + cA n ≤ 6*(n:ℝ) := by exact_mod_cast hJ
    by_cases hcap : (J t:ℝ) ≤ 48*(m:ℝ)^2 + 120*(m:ℝ)
    · have hc' : Competitive m t := ⟨ht, by rw [htn]; exact ⟨hl,hu⟩, hb, hcap⟩
      have hm₂ : 1000 ≤ scale m := by unfold scale; omega
      have hf := fit_of_estimates hm₂ (full_geometry hm) (lattice_remainder (by omega)) t hc'
      rw [htn] at hf
      obtain ⟨z,hz⟩ := Fit.discrete_slack hm₁ hl hu hf
      refine ⟨z,hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (max_le_max ?_ le_rfl) (by norm_num)))⟩
      linarith only [mul_le_mul_of_nonneg_left hJ' hm0.le]
    · exact high_slack hm₁ hl hu (by linarith only [hcap,hJ'])
  · rw [show cA n=0 by omega, Nat.cast_zero]
    apply high_slack hm₁ hl hu
    linarith only [hl,hm₁,mul_le_mul_of_nonneg_left hm₁ hm0.le,
      mul_le_mul_of_nonneg_right hm₁ (sq_nonneg (m:ℝ))]

end FCC
