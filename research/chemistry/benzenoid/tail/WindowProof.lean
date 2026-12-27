import SignedCovers
import TailBounds

/-!
# A finite low-parameter statistic and the Hückel stability bound

bigdog69-lab with OpenAI Codex. See the accompanying note for the
nonbacktracking walk proof of the high-parameter hypothesis. This
file proves the calculus argument and implications for traceAbs.
-/

namespace FluxTail
open Set Filter Topology
noncomputable section

theorem grid_piece {K d : ℝ → ℝ} {S : ℝ} (hs : 0 ≤ S)
    (lim : Tendsto K (𝓝[>] 0) (𝓝 (K 0)))
    (der : ∀ s, 0 < s → s ≤ 1 → HasDerivAt K (d s) s)
    (low : ∀ s, 0 < s → s ≤ 1 → S*(q s)^6*s^4/16 ≤ d s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    K a + S*(q b)^6*(b^5-a^5)/80 ≤ K b := by
  let U := fun s : ℝ => K s - S*(q b)^6*s^5/80
  have leq (s : ℝ) (ht : s ∈ Ioc (0 : ℝ) b) :
      HasDerivAt U (d s - S*(q b)^6*s^4/16) s := by
    have g : HasDerivAt (fun x : ℝ => S*(q b)^6*x^5/80) (S*(q b)^6*s^4/16) s := by
      convert (((hasDerivAt_id' s).pow 5).const_mul (S*(q b)^6)).div_const 80 using 1
      all_goals first | rfl | (norm_num; ring)
    exact (der s ht.1 (ht.2.trans hb)).sub g
  have mono : MonotoneOn U (Ioc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 b)
    · exact fun t ht => (leq t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (leq t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : t ∈ Ioc (0:ℝ) b := interior_subset ht
      rw [(leq t h).deriv,sub_nonneg]
      apply le_trans _ (low t h.1 (h.2.trans hb))
      have hq : 0 ≤ q b := by unfold q; positivity
      have h6 := pow_le_pow_left₀ hq (q_decreases h.1.le h.2) 6
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hs) (by positivity)) (by norm_num)
  have hp := ha.trans_lt hab
  have cmp : U a ≤ U b := by
    rcases ha.eq_or_lt with hz|hp'
    · subst a
      have hlim : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
        lim.sub (((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 5).const_mul (S*(q b)^6) |>.div_const 80)
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
        (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with x hx hxt
      exact mono ⟨hx,hxt.le⟩ ⟨hp,le_rfl⟩ hxt.le
    · exact mono ⟨hp',hab.le⟩ ⟨hp,le_rfl⟩ hab.le
  unfold U at cmp
  linarith only [cmp]

theorem lower_grid {K d : ℝ → ℝ} {S : ℝ} (hs : 0 ≤ S)
    (hz : K 0 = 0) (lim : Tendsto K (𝓝[>] 0) (𝓝 (K 0)))
    (der : ∀ s, 0 < s → s ≤ 1 → HasDerivAt K (d s) s)
    (low : ∀ s, 0 < s → s ≤ 1 → S*(q s)^6*s^4/16 ≤ d s) :
    S*(lowerSum 32 : ℝ) ≤ K 1 := by
  have aux : ∀ n : ℕ, n ≤ 32 → S*(lowerSum n : ℝ) ≤ K (n/32) := by
    intro n hn
    induction n with
    | zero => simp [lowerSum,hz]
    | succ i ih =>
      have h : (i:ℝ)+1 ≤ 32 := by exact_mod_cast hn
      have he := grid_piece hs lim der low (a := i/32) (b := ((i:ℝ)+1)/32)
        (by positivity) (by linarith) (by linarith)
      have hw : (lowerStep i : ℝ) = (q (((i:ℝ)+1)/32))^6 *
          ((((i:ℝ)+1)/32)^5 - ((i:ℝ)/32)^5)/80 := by
        unfold lowerStep q
        push_cast
        simp only [add_sub_cancel_right]
        ring
      rw [lowerSum, Rat.cast_add, hw, Nat.cast_succ]
      linarith only [ih (by omega), he]
  simpa using aux 32 le_rfl

end
end FluxTail


namespace FluxTail
open Filter Topology
noncomputable section

/-- Lower bound for the difference of values of a primitive of F at infinity and 2. -/
theorem tail_gap {S M : ℝ} (hs : 0 ≤ S)
    (G F : ℝ → ℝ) (hG : Tendsto G atTop (𝓝 M))
    (hG' : ∀ t, 2 ≤ t → HasDerivAt G (F t) t)
    (pay : ∀ t, 2 ≤ t → (2*(p t)^6 - (7/2000)*(2/t)^8)*S ≤ F t) :
    G 2 + (159/100000)*S ≤ M := by
  let K := fun s : ℝ => if s = 0 then (0:ℝ) else M - G (2/s) + S*s^7/1000
  let d := fun s : ℝ => 2*F (2/s)/s^2 + 7*S*s^6/1000
  have hz : K 0 = 0 := by simp [K]
  have lim : Tendsto K (𝓝[>] 0) (𝓝 (K 0)) := by
    have hi : Tendsto (fun s : ℝ => 2/s) (𝓝[>] 0) atTop := by
      simp only [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
    have hj : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he := ((hG.comp hi).const_sub M).add (((hj.pow 7).const_mul S).div_const 1000)
    rw [hz]
    simp only [sub_self, zero_pow (by decide : 7 ≠ 0),mul_zero,zero_div,add_zero] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with x hx
    simp [K,ne_of_gt (show 0 < x from hx)]
  have h2 (s : ℝ) (h : 0 < s) (he : s ≤ 1) : 2 ≤ 2/s := by
    rw [le_div_iff₀ h]
    linarith
  have der (s : ℝ) (h : 0 < s) (he : s ≤ 1) : HasDerivAt K (d s) s := by
    have hy := (hasDerivAt_const s (2:ℝ)).div (hasDerivAt_id' s) h.ne'
    have ha := ((hG' (2/s) (h2 s h he)).comp s hy).const_sub M
    have hc := ha.add ((((hasDerivAt_id' s).pow 7).const_mul S).div_const 1000)
    have hf : K =ᶠ[𝓝 s] (fun y => M - G (2/y) + S*y^7/1000) := by
      filter_upwards [eventually_gt_nhds h] with y hy
      simp only [K, if_neg hy.ne']
    rw [hf.hasDerivAt_iff]
    convert hc using 1 <;> try rfl
    unfold d
    ring
  have low (s : ℝ) (h : 0 < s) (he : s ≤ 1) : S*(q s)^6*s^4/16 ≤ d s := by
    have hr := scale (h2 s h he)
    rw [div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)] at hr
    have hw := pay (2/s) (h2 s h he)
    rw [div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)] at hw
    rw [←hr]
    unfold d
    field_simp
    linarith only [hw]
  have grid := lower_grid hs hz lim der low
  have hb : (259:ℝ)/100000 < (lowerSum 32 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr lower
    push_cast at h
    exact h
  simp [K] at grid
  linarith only [grid,mul_le_mul_of_nonneg_right hb.le hs]
end
end FluxTail


/-!
The spectral primitive, log-product and trace lemmas used below are imported
from SignedCovers.lean, where they are credited to damred (PR 376040).
-/
namespace FluxTail
noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Peri.FluxCoulson Peri.FluxSpectrum
open Filter Topology Set Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B : Matrix ι ι ℂ}

def potential (ha : A.IsHermitian) (t : ℝ) : ℝ :=
  (∑ i, primitive |ha.eigenvalues i| t)/2

def logDet (A : Matrix ι ι ℂ) (t : ℝ) : ℝ := Real.log ‖(scaled A t).det‖

theorem deriv_potential (ha : A.IsHermitian) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (potential ha) (logDet A t) t := by
  have hsum : 2 * logDet A t = ∑ i, Real.log (1+(|ha.eigenvalues i|/t)^2) := by
    have he := congrArg Real.log (determinant_norm_sq A ha t ht)
    rw [Real.log_pow,Real.log_prod (fun _ _ => by positivity)] at he
    simpa [logDet] using he
  have h := ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    deriv_primitive |ha.eigenvalues i| t ht (abs_nonneg _)))).div_const 2
  rw [←hsum,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

theorem limit_potential (ha : A.IsHermitian) :
    Tendsto (potential ha) atTop (𝓝 (π*traceAbs A/2)) := by
  have h := (tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top |ha.eigenvalues i| (abs_nonneg _))).div_const 2
  unfold potential
  simpa [traceAbs, root_mass _ ha, Finset.mul_sum] using h

theorem at_zero (ha : A.IsHermitian) :
    Tendsto (potential ha) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero |ha.eigenvalues i| (abs_nonneg _))).div_const 2
  unfold potential
  simpa using h

/-- The complete effect of the low interval is a single spectral statistic. -/
def lowMass (ha : A.IsHermitian) := potential ha 2

theorem spectral_tail (ha : A.IsHermitian) (hb : B.IsHermitian) {S : ℝ} (hs : 0 ≤ S)
    (high : ∀ t : ℝ, 2 ≤ t →
      (2*(p t)^6 - (7/2000)*(2/t)^8)*S ≤ logDet B t - logDet A t) :
    lowMass hb - lowMass ha + (159/100000)*S ≤ π*traceAbs B/2 - π*traceAbs A/2 := by
  apply tail_gap hs (fun t => potential hb t - potential ha t) (fun t => logDet B t - logDet A t)
    ((limit_potential hb).sub (limit_potential ha)) _ high
  intro t ht
  have h : 0 < t := by linarith
  exact (deriv_potential hb h).sub (deriv_potential ha h)

theorem low_comparison (ha : A.IsHermitian) (hb : B.IsHermitian)
    (low : ∀ t : ℝ, 0 < t → t ≤ 2 → logDet A t ≤ logDet B t) :
    lowMass ha ≤ lowMass hb := by
  let G := fun x => potential hb x - potential ha x
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 2) :
      HasDerivAt G (logDet B t - logDet A t) t :=
    (deriv_potential hb ht.1).sub (deriv_potential ha ht.1)
  have hm : MonotoneOn G (Ioc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 2)
    · exact fun t ht => (he t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (he t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : t ∈ Ioc (0:ℝ) 2 := interior_subset ht
      rw [(he t h).deriv]
      exact sub_nonneg.mpr (low t h.1 h.2)
  have hz : Tendsto G (𝓝[>] 0) (𝓝 0) := by simpa [G] using (at_zero hb).sub (at_zero ha)
  have hp : (0:ℝ)<2 := by norm_num
  apply sub_nonneg.mp
  change 0 ≤ G 2
  apply le_of_tendsto hz
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with x hx hxt
  exact hm ⟨hx,hxt.le⟩ ⟨hp,le_rfl⟩ hxt.le

theorem stability (ha : A.IsHermitian) (hb : B.IsHermitian) {S : ℝ} (hs : 0 ≤ S)
    (high : ∀ t : ℝ, 2 ≤ t →
      (2*(p t)^6 - (7/2000)*(2/t)^8)*S ≤ logDet B t - logDet A t)
    (low : lowMass ha ≤ lowMass hb) :
    traceAbs A + S/1000 ≤ traceAbs B := by
  have hc := spectral_tail ha hb hs high
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [hc, low, mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hs,hs]

theorem criterion (ha : A.IsHermitian) (hb : B.IsHermitian) {S : ℝ} (hs : 0 ≤ S)
    (high : ∀ t : ℝ, 2 ≤ t →
      (2*(p t)^6 - (7/2000)*(2/t)^8)*S ≤ logDet B t - logDet A t)
    (low : lowMass ha ≤ lowMass hb + (159/100000)*S) :
    traceAbs A ≤ traceAbs B := by
  have hc := spectral_tail ha hb hs high
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [hc, low]

end
end FluxTail
#print axioms FluxTail.grid_piece
#print axioms FluxTail.lower_grid
#print axioms FluxTail.tail_gap
#print axioms FluxTail.spectral_tail
#print axioms FluxTail.low_comparison
#print axioms FluxTail.criterion
#print axioms FluxTail.stability
