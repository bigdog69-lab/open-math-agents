import Mathlib
/-!
# High-parameter flux comparison

By bigdog69-lab with OpenAI Codex.

A rational certificate for the walk-sum tail and a lower sum for the
integrated leading term. The lattice count is input, checked separately.
-/
namespace FluxTail
def c : ℚ := 13 / 32

def small : ℚ :=
  768 * c^12 / 12 + 21120 * c^16 / 16 + 446400 * c^20 / 20 +
  9060096 * c^24 / 24 + 177866304 * c^28 / 28 + 3386045184 * c^32 / 32

def at36 : ℚ := 969299556 * 36 * c^36

def ratio : ℚ := (2*c)^4 * (44/40)^3

def later : ℚ := 12 * 90603522 * 16 * 40^3 * c^40 / (36^2 * (1-ratio))

theorem cost : 0 ≤ ratio ∧ ratio < 1 ∧ small + at36 + later < 7 / 2000 := by
  norm_num [ratio,small,at36,later,c]

def lowerStep (n : ℕ) : ℚ :=
  let k : ℚ := n+1
  let s := k/32
  let p := (16+12*s^2)/(16+20*s^2+4*s^4)
  p^6 * (k^5-(k-1)^5) / (80*32^5)

def lowerSum (n : ℕ) : ℚ :=
  match n with
  | 0 => 0
  | i+1 => lowerSum i + lowerStep i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem lower : 259 / 100000 < lowerSum 32 := by
  norm_num [lowerSum, lowerStep]

theorem gap : 159 / 100000 < lowerSum 32 - (7 / 2000)*(2 / 7) := by
  linarith [lower]

#print axioms cost
#print axioms gap
end FluxTail

namespace FluxTail
noncomputable section
def p (t : ℝ) : ℝ := 1 / (t + 2 / (t + 1 / (t+2/t)))
def q (s : ℝ) : ℝ := (16+12*s^2)/(16+20*s^2+4*s^4)

theorem scale {t : ℝ} (ht : 2 ≤ t) : t*p t = q (2/t) := by
  have hp : 0 < t := by linarith
  unfold p q
  field_simp
  ring

theorem rate {t : ℝ} (ht : 2 ≤ t) : 7/10 ≤ t*p t := by
  have hp : 0 < t := by linarith
  have h : 4 ≤ t^2 := by nlinarith
  have i : 16 ≤ t^4 := by nlinarith [sq_le_sq' (show -t^2 ≤ 4 by linarith) h, sq_nonneg (t^2-4)]
  rw [scale ht]
  unfold q
  field_simp
  nlinarith only [h,i,sq_nonneg (t^2-4)]

theorem q_decreases {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : q b ≤ q a := by
  have hb' := ha.trans hb
  unfold q
  field_simp
  have e : 0 ≤ (b^2-a^2) * (128+64*(a^2+b^2)+48*a^2*b^2) := by
    have h : 0 ≤ b^2-a^2 := sub_nonneg.mpr (pow_le_pow_left₀ ha hb 2)
    positivity
  linarith only [e]

theorem fifth {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) : (1+x/6)^5 ≤ 1+x := by
  have h₂ := mul_le_mul_of_nonneg_right hu hx
  have h₃ := mul_le_mul_of_nonneg_right hu (show 0 ≤ x^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hu (show 0 ≤ x^3 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hu (show 0 ≤ x^4 by positivity)
  linarith only [hx,h₂,h₃,h₄,h₅]

theorem mean_test {v : ℝ} (hv : 1 ≤ v) :
    1 ≤ ((13/32:ℝ)/v^2) * ((13/32:ℝ)/v^2 + 2*v^3 + 1/(18*v^3)) := by
  have h : 0 < v := by linarith
  have h₁ : 0 ≤ (v-1) := by linarith
  field_simp
  linarith only [h₁, sq_nonneg (v-1), pow_nonneg h₁ 3, pow_nonneg h₁ 4, pow_nonneg h₁ 5,
    pow_nonneg h₁ 6]

theorem mean_cap {R v : ℝ} (hv : 1 ≤ v)
    (hr : R*(R + 2*v^3 + 1/(18*v^3)) ≤ 1) :
    R ≤ 13/32/v^2 := by
  have h : 0 < v := by linarith
  by_contra! hlt
  have he := mean_test hv
  have hh := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    hlt.le (show 13/32/v^2+2*v^3+1/(18*v^3) < R+2*v^3+1/(18*v^3) by linarith)
    (by positivity) (show 0 < R by exact lt_trans (by positivity) hlt)
  exact hh.not_ge (hr.trans he)

theorem uniform {t F S : ℝ} (ht : 2 ≤ t) (hs : 0 ≤ S)
    (pay : (2*(p t)^6 - (7/2000)*(2/t)^8)*S ≤ F) :
    S/(100*t^6) ≤ F := by
  have h : 0 < t := by linarith
  have hr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/10) (rate ht) 6
  have hg : 0 ≤ 2*(t*p t)^6 - 2*(7/10)^6 := by linarith
  have hl : 1/(100*t^6) ≤ 2*(p t)^6 - (7/2000)*(2/t)^8 := by
    field_simp
    linarith only [mul_nonneg hg (sq_nonneg t), show 4 ≤ t^2 by nlinarith]
  exact le_trans (by simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right hl hs) pay

#print axioms scale
#print axioms rate
#print axioms q_decreases
#print axioms fifth
#print axioms mean_cap
#print axioms uniform
end
end FluxTail
