import Fitted

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 31 December 2026.
-- Control of the shift adapts @JB-EE's control_shift and obstruction from
-- lefttosolve2/open-math-agents #422164 to a whole shell of populations.

/-!
# Quantitative FCC estimate from a fitted polytope

For an arbitrary population N and projection sum D in the m-th cubic shell,
compare against the tangent at scale m. In the nontrivial case the small
slack controls all support shifts. Move the tangent to scale m+(15+z)/48.
Completion of squares then gives the additive 21/16 with an explicit remainder.
-/

namespace FCC.Fit

/-- An upper bound for the cube root via a tangent at population 16 s³. -/
theorem tangent {s N X : ℝ} (hs : 0 < s) (hN : 0 ≤ N)
    (ht : 16*s^3 + 2*N ≤ s*X) : 432*N^2 ≤ X^3 := by
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ 16*s^3+2*N) ht 3
  apply le_of_mul_le_mul_left _ (pow_pos hs 3)
  linarith only [hw, mul_nonneg (sq_nonneg (16*s^3-N))
    (by positivity : 0 ≤ 16*s^3+8*N)]

/-- The tangent displacement is determined by the weighted support shift. -/
theorem square_completion {z u x : ℝ} (hr : (z-9*u/2)^2 ≤ 6*x) :
    quad u x + lin z u + 9/2 ≤ 48*((15+z)/48)^2 := by
  unfold quad lin
  linarith only [hr, sq_nonneg (u-(z-1)/4)]


/-- An integer square is 0 or 1 modulo 3. -/
private theorem sq_residue (a : ℤ) :
    ∃ b : ℤ, a^2 = 3*b ∨ a^2 = 3*b+1 := by
  obtain ⟨k,h⟩ : ∃ k : ℤ, a=3*k ∨ a=3*k+1 ∨ a=3*k+2 := ⟨a/3,by omega⟩
  rcases h with h|h|h
  · exact ⟨3*k^2, Or.inl (by rw [h]; ring)⟩
  · exact ⟨3*k^2+2*k, Or.inr (by rw [h]; ring)⟩
  · exact ⟨3*k^2+4*k+1, Or.inr (by rw [h]; ring)⟩

/-- The continuous bound misses 3/16. The only way for the last square
to be smaller is to vanish. Then integrality of Q and squares modulo 3
give an even larger gain. No rounding of the population is used. -/
theorem discrete_completion {z : ℤ} {u x : ℝ}
    (hu : ∃ a : ℤ, u = a) (hq : ∃ b : ℤ, quad u x + lin z u = b)
    (hr : ((z:ℝ)-9*u/2)^2 ≤ 6*x) :
    quad u x + lin z u + 75/16 ≤ 48*((15+(z:ℝ))/48)^2 := by
  obtain ⟨a,rfl⟩ := hu
  by_cases he : 4*a-z+1=0
  · obtain ⟨b,hb⟩ := hq
    have hz : z=4*a+1 := by omega
    have he' : 48*((15+(z:ℝ))/48)^2 = ((a:ℝ)+4)^2/3 := by
      rw [hz]
      push_cast
      ring
    have h := square_completion hr
    rw [hb,he'] at h ⊢
    have hi : 6*b+27 ≤ 2*(a+4)^2 := by
      exact_mod_cast (show 6*(b:ℝ)+27 ≤ 2*((a:ℝ)+4)^2 by linarith only [h])
    obtain ⟨k,hk⟩ := sq_residue (a+4)
    have hj : 3*b+15 ≤ (a+4)^2 := by omega
    have hj' : 3*(b:ℝ)+15 ≤ ((a:ℝ)+4)^2 := by exact_mod_cast hj
    linarith only [hj']
  · have h1 : (1:ℤ) ≤ (4*a-z+1)^2 :=
      Int.add_one_le_iff.mpr (sq_pos_of_ne_zero he)
    have h2 : (1:ℝ) ≤ (4*(a:ℝ)-z+1)^2 := by exact_mod_cast h1
    unfold quad lin
    linarith only [hr,h2]

private theorem control_window {m z x y v : ℝ} (hm : 10000 ≤ m)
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

private theorem uniform_bounds {m z u x h w y : ℝ} (hm : 10000 ≤ m)
    (hz : |z| ≤ 3*m/50) (hr : (z - 9*u/2)^2 ≤ 6*x)
    (hh : |h| ≤ x/5 + z^2/250 + 3/5)
    (hw : |w| ≤ y)
    (hs : |m^2*z + m*(quad u x + lin z u + h + w)| ≤ 50*m^2)
    (hc : -quad u x - lin z u - 2*h + 3*y/10 ≤ 7) :
    z^2 ≤ 3600 ∧ x ≤ 3000 ∧ |quad u x + lin z u| ≤ 4000 ∧ |w| ≤ 3000 := by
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
  have hz2 := control_window hm hx hy hz hs hv
  have hxy : x+y ≤ 3000 := by
    linarith only [hz2, hc, hqhi, hbhi, hhhi, hx, hy]
  refine ⟨by linarith only [hz2,hxy], by linarith only [hxy,hy], ?_,
    by linarith only [hw,hxy,hx]⟩
  apply abs_le.mpr
  constructor <;> linarith only [hz2,hxy,hqlo,hblo,hqhi,hbhi,hx,hy]

private theorem remainder_bound {T x z H : ℝ}
    (hz : z^2 ≤ 3600) (hx : x ≤ 3000)
    (htx : T^2 ≤ 2*x + z^2/28 + 6)
    (hh : |H| ≤ 78*T^3/25 + 29*T^2 + 25*T) : H ≤ 2000000 := by
  have ht : T ≤ 80 := by linarith only [htx,hz,hx,sq_nonneg (T-80)]
  linarith only [hh,le_abs_self H,htx,hz,hx,ht,mul_le_mul_of_nonneg_right ht (sq_nonneg T)]

private theorem recentered {m r Q H w D N : ℝ} (hm : 10000 ≤ m) (hn : 0 ≤ N)
    (hr : |r| ≤ 2) (hq : |Q| ≤ 4000) (hw : |w| ≤ 3000) (hh : H ≤ 2000000)
    (hc : Q + 75/16 ≤ 48*r^2)
    (hp : N = 16*m^3 + 48*r*m^2 + m*(6+Q+w) + 1 + H)
    (hd : 48*m^2 + 96*r*m + 6+Q+2*w ≤ D) :
    432*N^2 ≤ (D+21/16+10000000/m)^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hy : 0 < m+r := by linarith only [hm,(abs_le.mp hr).1]
  apply tangent hy hn
  have hprod : |r * (117/16 + Q + 2*w)| ≤ 22000 := by
    rw [abs_mul]
    have hb : |117/16 + Q + 2*w| ≤ 11000 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hq).1,(abs_le.mp hq).2,
        (abs_le.mp hw).1,(abs_le.mp hw).2]
    linarith only [mul_le_mul hr hb (abs_nonneg _) (by norm_num)]
  have hcube : r^3 ≤ 8 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) hr 3
    rw [← abs_pow] at h3
    linarith only [h3,le_abs_self (r^3)]
  have hfrac : 5000000 ≤ (m+r)*(10000000/m) := by
    rw [← mul_div_assoc, le_div_iff₀ hm0]
    linarith only [hm,(abs_le.mp hr).1]
  linarith only [mul_le_mul_of_nonneg_left hd hy.le,
    mul_le_mul_of_nonneg_left hc hm0.le, (abs_le.mp hprod).1,hcube,hh,hfrac,hp]

/-- The entire shell has one uniform additive bound. The nontrivial
case uses the local geometry through the Fitted hypothesis. -/
theorem shell {m N D : ℝ}
    (hmi : ∃ b : ℤ, m = b) (hm : 10000 ≤ m) (hl : 16*m^3 ≤ N) (hu : N ≤ 16*m^3+50*m^2)
    (fit : m*D ≤ 16*m^3 + 2*N → Fitted m N D) :
    432*N^2 ≤ (D+21/16+10000000/m)^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hn : 0 ≤ N := le_trans (by positivity) hl
  by_cases hcomp : m*D ≤ 16*m^3 + 2*N
  case neg =>
    apply tangent hm0 hn
    linarith only [hcomp, hm, (mul_div_cancel₀ (10000000:ℝ) hm0.ne')]
  obtain ⟨z,u,x,T,H,E,P,J,σ,hui,hji,hz,hr,hi,ht,htx,hh,hj,hp,hs,hw,hd⟩ := fit hcomp
  have hH : m*(H/m) = H := mul_div_cancel₀ H hm0.ne'
  have hσ : m*(σ/m) = σ := mul_div_cancel₀ σ hm0.ne'
  have hE : m*(E/m) = E := mul_div_cancel₀ E hm0.ne'
  have he : 0 ≤ E := (abs_nonneg _).trans hw
  have hw' : |σ/m| ≤ E/m := by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_right hw hm0.le
  unfold nominal at hp
  unfold base at hj
  obtain ⟨hz2,hx,hq,hw''⟩ := uniform_bounds hm hz hr (remainder hm hi ht htx hh) hw'
    (by
      apply abs_le.mpr
      constructor <;> linarith only [hH,hσ,hs,hp,hl,hu,hm,
          mul_le_mul_of_nonneg_left hm hm0.le])
    (by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hd,hp,hs,hH,hE,hm,congrArg (fun t : ℝ => m*t) hj,hcomp])
  have hr' : |(15+(z:ℝ))/48| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hz2,sq_nonneg ((z:ℝ)-60),sq_nonneg ((z:ℝ)+60)]
  have hqi : ∃ b : ℤ, quad u x + lin z u = b := by
    obtain ⟨b,hb⟩ := hji
    obtain ⟨a,ha⟩ := hmi
    refine ⟨b - (48*a^2+30*a+6) - 2*a*z,?_⟩
    rw [ha,hb] at hj
    push_cast
    linarith only [hj]
  apply recentered hm hn hr' hq hw'' (remainder_bound hz2 hx htx hh) (discrete_completion hui hqi hr)
  · linarith only [hp,hs,hσ]
  · have hj' : J+2*(σ/m) ≤ D := by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hσ,hd,he]
    linarith only [hj,hj']

end FCC.Fit
