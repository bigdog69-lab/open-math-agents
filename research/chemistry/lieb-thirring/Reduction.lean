import OMAStatements.S_lieb_thirring_semiclassical_gamma_one_three_dimensions

-- Credit to @bigdog69-lab with Codex (GPT-6).
-- Kinetic duality follows L. Schimmer, arXiv:2203.06051, section 2.
-- This proof uses finite cells, a polynomial optimization and an extra
-- reduction to families that cannot be split by their cell masses.
-- The underlying statement was formalized by @nlhoahiep.

/- Proof guide
   Write d = 6π². On a cell of volume w and mass u, the optimal
   square-root well depth b satisfies w b³ = d u. At this value
   5d b² u - 2 w b⁵ = 3 w b⁵. Thus the two remaining obligations
   concern only cell masses, energies and the calibrated b.
   Cell optimization and minimality give the finite inequality.
   Approximation of the square root of the negative part and dominated
   convergence recover the general potential. The final theorem separates
   the one-orbital estimate from the connected many-orbital estimate.
   Neither sharp kinetic estimate is assumed to be known. -/

namespace OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1

open OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-- Exact maximizer for the local potential. Zero-volume cells carry no mass. -/
lemma cell_cubic {d w u : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (hz : w = 0 → u = 0) : ∃ b : ℝ, 0 ≤ b ∧ w*b^3 = d*u := by
  by_cases h : w = 0
  · exact ⟨0, le_rfl, by rw [h, hz h, zero_mul, mul_zero]⟩
  have hv : 0 ≤ d * u / w := by positivity
  refine ⟨(d*u/w) ^ ((3 : ℕ)⁻¹ : ℝ), Real.rpow_nonneg hv _, ?_⟩
  rw [Real.rpow_inv_natCast_pow hv (by decide : (3 : ℕ) ≠ 0)]
  exact mul_div_cancel₀ _ h

/-- The stationary slope majorizes any other nonnegative slope. -/
lemma cell_gain {d w u t b : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (h : w*b^3 = d*u) :
    5*d*t^2*u - 2*w*t^5 ≤ 3*w*b^5 := by
  have he : 0 ≤ w * (b-t)^2 * (2*t^3 + 4*b*t^2 + 6*b^2*t + 3*b^3) := by positivity
  calc
    _ = 5 * (d*u) * t^2 - 2*w*t^5 := by ring
    _ ≤ _ := by rw [← h]; linarith only [he]

lemma cell_equality {d w u b : ℝ} (h : w*b^3 = d*u) :
    5*d*b^2*u - 2*w*b^5 = 3*w*b^5 := by
  calc
    _ = 5 * (d*u) * b^2 - 2*w*b^5 := by ring
    _ = _ := by rw [← h]; ring

section
variable {ι κ : Type} [DecidableEq ι] {d : ℝ}
  (J : Finset κ) (w : κ → ℝ) (m : κ → ι → ℝ) (T : ι → ℝ)

/-- A minimal failing set binds every one of its orbitals strictly. -/
lemma cell_bind (hd : 0 < d) (S : Finset ι) (b : κ → ℝ) (hb : ∀ k ∈ J, 0 ≤ b k)
    (ih : ∀ (U : Finset ι), U ⊂ S → ∀ r : κ → ℝ, (∀ k ∈ J, 0 ≤ r k) →
      ∑ k ∈ J, (5*d*r k^2*(∑ i ∈ U, m k i) - 2*w k*r k^5) ≤ 5*d*∑ i ∈ U, T i)
    (h : 5*d*(∑ i ∈ S, T i) < ∑ k ∈ J, (5*d*b k^2*(∑ i ∈ S, m k i) - 2*w k*b k^5)) :
    ∀ j ∈ S, T j < ∑ k ∈ J, b k^2*m k j := by
  intro j hj
  have ht := ih _ (Finset.erase_ssubset hj) b hb
  have eq : (∑ k ∈ J, (5*d*b k^2*(∑ i ∈ S, m k i) - 2*w k*b k^5)) =
      (∑ k ∈ J, (5*d*b k^2*(∑ i ∈ S.erase j, m k i) - 2*w k*b k^5)) +
        5*d*∑ k ∈ J, b k^2*m k j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_erase_add S (m k) hj]
    ring
  rw [eq, ← Finset.sum_erase_add S T hj, mul_add] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 5*d by positivity)
  exact lt_of_add_lt_add_left (lt_of_lt_of_le h (add_le_add_left ht _))

/-- If no cell meets both parts, assign its potential to the part that carries
its mass. The two costs then add exactly, contradicting minimality. -/
lemma cell_cut (S : Finset ι) (hm : ∀ k ∈ J, ∀ i, 0 ≤ m k i)
    (b : κ → ℝ) (hb : ∀ k ∈ J, 0 ≤ b k)
    (ih : ∀ (U : Finset ι), U ⊂ S → ∀ r : κ → ℝ, (∀ k ∈ J, 0 ≤ r k) →
      ∑ k ∈ J, (5*d*r k^2*(∑ i ∈ U, m k i) - 2*w k*r k^5) ≤ 5*d*∑ i ∈ U, T i)
    (h : 5*d*(∑ i ∈ S, T i) < ∑ k ∈ J, (5*d*b k^2*(∑ i ∈ S, m k i) - 2*w k*b k^5)) :
    ∀ U : Finset ι, U ⊂ S → U.Nonempty →
      ∃ k ∈ J, 0 < (∑ i ∈ U, m k i) ∧ 0 < ∑ i ∈ S \ U, m k i := by
  classical
  intro U hu he
  by_contra hno
  let f := fun k => if 0 < (∑ i ∈ U, m k i) then b k else 0
  let g := fun k => if 0 < (∑ i ∈ U, m k i) then 0 else b k
  have hf := ih U hu f (fun k hk => by dsimp [f]; split <;> first | exact hb k hk | exact le_rfl)
  have hg := ih _ (Finset.sdiff_ssubset hu.1 he) g
    (fun k hk => by dsimp [g]; split <;> first | exact hb k hk | exact le_rfl)
  have hfg := add_le_add hg hf
  rw [← Finset.sum_add_distrib, ← mul_add, Finset.sum_sdiff hu.1] at hfg
  apply h.not_ge
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hfg
  intro k hk
  rw [← Finset.sum_sdiff hu.1 (f := m k)]
  by_cases hp : 0 < ∑ i ∈ U, m k i
  · have hz : (∑ i ∈ S \ U, m k i) = 0 :=
      le_antisymm (le_of_not_gt fun hp' => hno ⟨k, hk, hp, hp'⟩)
        (Finset.sum_nonneg fun i _ => hm k hk i)
    simp [f, g, hp, hz]
  · have hz : (∑ i ∈ U, m k i) = 0 :=
      le_antisymm (le_of_not_gt hp) (Finset.sum_nonneg fun i _ => hm k hk i)
    simp [f, g, hz]
end

section
variable {ι κ : Type} [DecidableEq ι] {d : ℝ}
  (J : Finset κ) (w : κ → ℝ) (m : κ → ι → ℝ) (T : ι → ℝ)

/-- It suffices to prove a kinetic estimate at the calibrated slopes of
strictly bound, inseparable families. All other cases follow by deletion
and splitting, before passing to general potentials. -/
lemma cell_master (hd : 0 < d) (hw : ∀ k ∈ J, 0 ≤ w k)
    (hm : ∀ k ∈ J, ∀ i, 0 ≤ m k i)
    (hz : ∀ k ∈ J, w k = 0 → ∀ i, m k i = 0)
    (kinetic : ∀ (S : Finset ι) (b : κ → ℝ), S.Nonempty →
      (∀ k ∈ J, 0 ≤ b k) →
      (∀ k ∈ J, w k*b k^3 = d*(∑ i ∈ S, m k i)) →
      (∀ j ∈ S, T j < ∑ k ∈ J, b k^2*m k j) →
      (∀ U : Finset ι, U ⊂ S → U.Nonempty →
      ∃ k ∈ J, 0 < (∑ i ∈ U, m k i) ∧ 0 < ∑ i ∈ S \ U, m k i) →
      3*(∑ k ∈ J, w k*b k^5) ≤ 5*d*∑ i ∈ S, T i)
    (S : Finset ι) :
    ∀ r : κ → ℝ, (∀ k ∈ J, 0 ≤ r k) →
      ∑ k ∈ J, (5*d*r k^2*(∑ i ∈ S, m k i) - 2*w k*r k^5) ≤ 5*d*∑ i ∈ S, T i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r hr
    rcases S.eq_empty_or_nonempty with hS|hS
    · subst S
      rw [Finset.sum_empty, mul_zero]
      refine Finset.sum_nonpos fun k hk => ?_
      rw [Finset.sum_empty, mul_zero, sub_nonpos]
      have := hr k hk
      have := hw k hk
      positivity
    have ex : ∀ k ∈ J, ∃ b : ℝ, 0 ≤ b ∧ w k*b^3 = d*∑ i ∈ S, m k i :=
      fun k hk => cell_cubic hd (hw k hk) (Finset.sum_nonneg fun i _ => hm k hk i)
        (fun h => Finset.sum_eq_zero fun i _ => hz k hk h i)
    choose! b hb he using ex
    have heq : (∑ k ∈ J, (5*d*b k^2*(∑ i ∈ S, m k i) - 2*w k*b k^5)) = 3*∑ k ∈ J, w k*b k^5 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [cell_equality (he k hk), mul_assoc]
    have upper : (∑ k ∈ J, (5*d*r k^2*(∑ i ∈ S, m k i) - 2*w k*r k^5)) ≤ 3*∑ k ∈ J, w k*b k^5 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← mul_assoc]
      exact cell_gain (hw k hk) (hr k hk) (hb k hk) (he k hk)
    refine le_trans upper ?_
    by_contra! fail
    rw [← heq] at fail
    exact fail.not_ge (heq.le.trans (kinetic S b hS hb he
      (cell_bind J w m T hd S b hb ih fail) (cell_cut J w m T S hm b hb ih fail)))
end

section
variable {ι κ : Type} {d : ℝ}
  (J : Finset κ) (w : κ → ℝ) (m : κ → ι → ℝ) (T : ι → ℝ)

/-- Reorder the finite trace and undo the positive normalization. -/
lemma cell_collect (hd : 0 < d) {C : ℝ} (hc : 5*d*C = 2)
    (S : Finset ι) (r : κ → ℝ)
    (h : (∑ k ∈ J, (5*d*r k^2*(∑ i ∈ S, m k i) - 2*w k*r k^5)) ≤ 5*d*∑ i ∈ S, T i) :
    -C*(∑ k ∈ J, w k*r k^5) ≤ ∑ i ∈ S, (T i + -(∑ k ∈ J, r k^2*m k i)) := by
  have eq : (∑ k ∈ J, (5*d*r k^2*(∑ i ∈ S, m k i) - 2*w k*r k^5)) =
      5*d*(∑ i ∈ S, ∑ k ∈ J, r k^2*m k i) - 2*(∑ k ∈ J, w k*r k^5) := by
    rw [show (∑ i ∈ S, ∑ k ∈ J, r k^2*m k i) =
      ∑ k ∈ J, ∑ i ∈ S, r k^2*m k i from Finset.sum_comm]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [eq] at h
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  apply le_of_mul_le_mul_left _ (show 0 < 5*d by positivity)
  rw [← mul_assoc, mul_neg, hc]
  linarith only [h]
end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Nonnegative simple functions approximating the square root of the
negative part from below, with control of the fifth moment. -/
lemma slopes_approx {V : X → ℝ} (hV : MemLp V (5/2) μ) :
    ∃ s : ℕ → SimpleFunc X ℝ, (∀ n x, 0 ≤ s n x) ∧
      (∀ᵐ x ∂μ, ∀ n, (s n x)^2 ≤ max (-V x) 0) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => (s n x)^2) atTop (𝓝 (max (-V x) 0))) ∧
      (∀ n, Integrable (fun x => (s n x)^5) μ) ∧
      ∀ n, (∫ x, (s n x)^5 ∂μ) ≤ ∫ x, max (-V x) 0 ^ (5/2 : ℝ) ∂μ := by
  have hm := hV.1.aemeasurable
  let W := fun x => ENNReal.ofReal (Real.sqrt (max (-(hm.mk V x)) 0))
  have hw : Measurable W :=
    ((hm.measurable_mk.neg.max measurable_const).sqrt).ennreal_ofReal
  let s := fun n => (SimpleFunc.eapprox W n).map ENNReal.toReal
  have hs : ∀ n x, 0 ≤ s n x := fun n x => ENNReal.toReal_nonneg
  have cap : ∀ᵐ x ∂μ, ∀ n, s n x ≤ Real.sqrt (max (-V x) 0) := by
    filter_upwards [hm.ae_eq_mk] with x hx
    intro n
    have hx' : (W x).toReal = Real.sqrt (max (-V x) 0) := by
      rw [show V x = hm.mk V x from hx]
      exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
    rw [← hx']
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    exact (le_iSup (fun i => SimpleFunc.eapprox W i x) n).trans_eq
      (SimpleFunc.iSup_eapprox_apply hw x)
  have he : ∀ x : X, Real.sqrt (max (-V x) 0) ^ 5 = max (-V x) 0 ^ (5/2 : ℝ) := by
    intro x
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (le_max_right _ _)]
    norm_num
  have hf : Integrable (fun x => max (-V x) 0 ^ (5/2 : ℝ)) μ := by
    have hv := hV.integrable_norm_rpow (by norm_num) (by finiteness)
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at hv
    refine hv.mono_nonneg ((hm.neg.max aemeasurable_const).pow_const _).aestronglyMeasurable
      (.of_forall fun x => Real.rpow_nonneg (le_max_right _ _) _) (.of_forall fun x => ?_)
    exact Real.rpow_le_rpow (le_max_right _ _)
      (max_le (by rw [Real.norm_eq_abs]; exact neg_le_abs _) (norm_nonneg _)) (by norm_num)
  have cap5 : ∀ n, ∀ᵐ x ∂μ, (s n x)^5 ≤ max (-V x) 0 ^ (5/2 : ℝ) := by
    intro n
    filter_upwards [cap] with x hx
    exact (pow_le_pow_left₀ (hs n x) (hx n) 5).trans_eq (he x)
  have hi : ∀ n, Integrable (fun x => (s n x)^5) μ := fun n =>
    hf.mono_nonneg ((s n).measurable.pow_const _).aestronglyMeasurable
      (.of_forall fun x => pow_nonneg (hs n x) _) (cap5 n)
  refine ⟨s, hs, ?_, ?_, hi, fun n => integral_mono_ae (hi n) hf (cap5 n)⟩
  · filter_upwards [cap] with x hx
    intro n
    exact (pow_le_pow_left₀ (hs n x) (hx n) 2).trans_eq (Real.sq_sqrt (le_max_right _ _))
  · filter_upwards [hm.ae_eq_mk] with x hx
    have h : Tendsto (fun n => s n x) atTop (𝓝 (W x).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox hw x)
    have hlim := h.pow 2
    dsimp only [W] at hlim
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (le_max_right _ _)] at hlim
    rw [show V x = hm.mk V x from hx]
    exact hlim
end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Nonzero level sets are the cells. There is no finite-volume condition
on the zero set. -/
lemma fiber_sum (s : SimpleFunc X ℝ) (f : ℝ → X → ℝ) (h0 : ∀ x, f 0 x = 0)
    (hi : ∀ k ∈ s.range.erase 0, IntegrableOn (f k) (s ⁻¹' {k}) μ) :
    (∫ x, f (s x) x ∂μ) = ∑ k ∈ s.range.erase 0, ∫ x in s ⁻¹' {k}, f k x ∂μ := by
  classical
  let g := fun k : ℝ => (s ⁻¹' {k}).indicator (f k)
  have h : (fun x => f (s x) x) = fun x => ∑ k ∈ s.range.erase 0, g k x := by
    funext x
    by_cases hx : s x = 0
    · rw [hx, h0]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have hn : s x ≠ k := by rw [hx]; exact (Finset.mem_erase.mp hk).1.symm
      exact indicator_of_notMem (show x ∉ (s ⁻¹' {k}) from hn) (f k)
    · rw [Finset.sum_eq_single_of_mem (s x) (Finset.mem_erase.mpr ⟨hx, s.mem_range_self x⟩)]
      · exact (indicator_of_mem (show x ∈ (s ⁻¹' {s x}) from rfl) (f (s x))).symm
      · intro k _ hk
        exact indicator_of_notMem (show x ∉ (s ⁻¹' {k}) from Ne.symm hk) (f k)
  rw [h, integral_finsetSum _ (fun k hk =>
    (hi k hk).integrable_indicator (s.measurableSet_fiber k))]
  exact Finset.sum_congr rfl fun k _ => integral_indicator (s.measurableSet_fiber k)

lemma fiber_finite {s : SimpleFunc X ℝ} (hs : ∀ x, 0 ≤ s x)
    (hi : Integrable (fun x => (s x)^5) μ) (k : ℝ) (hk : k ∈ s.range.erase 0) :
    μ (s ⁻¹' {k}) ≠ ∞ := by
  rcases Finset.mem_erase.mp hk with ⟨hne, hm⟩
  obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp hm
  have hp := lt_of_le_of_ne (hs x) (Ne.symm hne)
  refine (lt_of_le_of_lt (measure_mono ?_) (hi.measure_ge_lt_top (pow_pos hp 5))).ne
  intro y hy
  exact le_of_eq (congrArg (fun a : ℝ => a^5) (show s y = s x from hy).symm)

lemma fiber_fifth {s : SimpleFunc X ℝ} (hs : ∀ x, 0 ≤ s x)
    (hi : Integrable (fun x => (s x)^5) μ) :
    (∫ x, (s x)^5 ∂μ) = ∑ k ∈ s.range.erase 0, μ.real (s ⁻¹' {k}) * k^5 := by
  rw [fiber_sum s (fun k _ => k^5) (by simp)
    (fun k hk => integrableOn_const (fiber_finite hs hi k hk))]
  exact Finset.sum_congr rfl fun k _ => setIntegral_const _

lemma fiber_mass (s : SimpleFunc X ℝ) {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, (s x)^2 * f x ∂μ) =
      ∑ k ∈ s.range.erase 0, k^2 * ∫ x in s ⁻¹' {k}, f x ∂μ := by
  rw [fiber_sum s (fun k x => k^2 * f x) (by simp)
    (fun k _ => (hf.const_mul (k^2)).integrableOn)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Clipping the simple-potential terms from below allows the Bochner
integral convention to be handled without a separate Sobolev theorem.
On integrable products, dominated convergence applies to the negative part.
On other products, the clipped terms and the target are all zero. -/
lemma clip_limit {V f : X → ℝ} (hm : AEMeasurable V μ)
    (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x) (s : ℕ → SimpleFunc X ℝ)
    (hcap : ∀ᵐ x ∂μ, ∀ n, (s n x)^2 ≤ max (-V x) 0)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (s n x)^2) atTop (𝓝 (max (-V x) 0))) :
    Tendsto (fun n => max (∫ x, V x*f x ∂μ) (-(∫ x, (s n x)^2*f x ∂μ))) atTop
      (𝓝 (∫ x, V x*f x ∂μ)) := by
  by_cases hi : Integrable (fun x => V x*f x) μ
  · let G := fun x => max (-V x) 0 * f x
    have gb : ∀ x, G x ≤ ‖V x*f x‖ := by
      intro x
      rw [norm_mul, Real.norm_of_nonneg (hp x)]
      exact mul_le_mul_of_nonneg_right
        (max_le (by rw [Real.norm_eq_abs]; exact neg_le_abs _) (norm_nonneg _)) (hp x)
    have hg : Integrable G μ :=
      hi.norm.mono_nonneg (((hm.neg.max aemeasurable_const).mul hf.1.aemeasurable).aestronglyMeasurable)
        (.of_forall fun x => mul_nonneg (le_max_right _ _) (hp x)) (.of_forall gb)
    have h : Tendsto (fun n => ∫ x, (s n x)^2*f x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖V x*f x‖)
        (fun n => ((s n).measurable.pow_const _).aestronglyMeasurable.mul hf.1)
        hi.norm ?_ ?_
      · intro n
        filter_upwards [hcap] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp x))]
        exact (mul_le_mul_of_nonneg_right (hx n) (hp x)).trans (gb x)
      · filter_upwards [hlim] with x hx
        exact hx.mul tendsto_const_nhds
    have hle : -(∫ x, G x ∂μ) ≤ ∫ x, V x*f x ∂μ := by
      rw [← integral_neg]
      refine integral_mono hg.neg hi fun x => ?_
      change -(max (-V x) 0*f x) ≤ V x*f x
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le.mpr (le_max_left _ _)) (hp x)
    have hmax := (tendsto_const_nhds (x := ∫ x, V x*f x ∂μ)).max h.neg
    rw [max_eq_left hle] at hmax
    exact hmax
  · rw [integral_undef hi]
    have he : ∀ n, max 0 (-(∫ x, (s n x)^2*f x ∂μ)) = 0 := fun n =>
      max_eq_left (neg_nonpos.mpr (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hp x)))
    simp only [he]
    exact tendsto_const_nhds
end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {ι : Type} [DecidableEq ι]

/-- Continuum transfer on an arbitrary measure space. No regularity
of the density beyond nonnegativity and integrability is used. -/
lemma kinetic_transfer {d C : ℝ} (hd : 0 < d) (hc : 5*d*C = 2) (hp : 0 ≤ C)
    (f : ι → X → ℝ) (hf : ∀ i, Integrable (f i) μ) (hn : ∀ i x, 0 ≤ f i x)
    (T : ι → ℝ)
    (kin : ∀ (J : Finset ℝ) (E : ℝ → Set X),
      (∀ k ∈ J, MeasurableSet (E k)) → (∀ k ∈ J, μ (E k) ≠ ∞) →
      (↑J : Set ℝ).PairwiseDisjoint E →
      ∀ (S : Finset ι) (b : ℝ → ℝ), S.Nonempty →
      (∀ k ∈ J, 0 ≤ b k) →
      (∀ k ∈ J, μ.real (E k)*b k^3 = d*(∑ i ∈ S, ∫ x in E k, f i x ∂μ)) →
      (∀ j ∈ S, T j < ∑ k ∈ J, b k^2*(∫ x in E k, f j x ∂μ)) →
      (∀ U : Finset ι, U ⊂ S → U.Nonempty → ∃ k ∈ J,
        0 < (∑ i ∈ U, ∫ x in E k, f i x ∂μ) ∧ 0 < ∑ i ∈ S \ U, ∫ x in E k, f i x ∂μ) →
      3*(∑ k ∈ J, μ.real (E k)*b k^5) ≤ 5*d*∑ i ∈ S, T i)
    (S : Finset ι) {V : X → ℝ} (hV : MemLp V (5/2) μ) :
    -C * (∫ x, max (-V x) 0 ^ (5/2 : ℝ) ∂μ) ≤
      ∑ i ∈ S, (T i + ∫ x, V x * f i x ∂μ) := by
  classical
  obtain ⟨s, hs, hcap, hlim, h5, hb⟩ := slopes_approx hV
  have lim : Tendsto
      (fun n => ∑ i ∈ S, (T i + max (∫ x, V x*f i x ∂μ) (-(∫ x, (s n x)^2*f i x ∂μ))))
      atTop (𝓝 (∑ i ∈ S, (T i + ∫ x, V x * f i x ∂μ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.add
      (clip_limit hV.1.aemeasurable (hf i) (hn i) s hcap hlim)
  refine ge_of_tendsto lim (.of_forall fun n => ?_)
  let J := (s n).range.erase 0
  let E := fun k : ℝ => s n ⁻¹' {k}
  let m := fun k i => ∫ x in E k, f i x ∂μ
  have hfin : ∀ k ∈ J, μ (E k) ≠ ∞ := fiber_finite (hs n) (h5 n)
  have hm : ∀ k ∈ J, ∀ i, 0 ≤ m k i := fun k _ i => integral_nonneg (hn i)
  have hz : ∀ k ∈ J, μ.real (E k) = 0 → ∀ i, m k i = 0 :=
    fun k hk h i => setIntegral_measure_zero (f i) ((measureReal_eq_zero_iff (hfin k hk)).mp h)
  have rpos : ∀ k ∈ J, (0 : ℝ) ≤ id k := by
    intro k hk
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp hk).2
    exact hs n x
  have hi := cell_master J (fun k => μ.real (E k)) m T hd
    (fun _ _ => measureReal_nonneg) hm hz
    (kin J E (fun k _ => (s n).measurableSet_fiber k) hfin
      (Set.pairwiseDisjoint_fiber (s n) _)) S id rpos
  have step := cell_collect J (fun k => μ.real (E k)) m T hd hc S id hi
  refine le_trans (mul_le_mul_of_nonpos_left (hb n) (neg_nonpos.mpr hp)) ?_
  rw [fiber_fifth (hs n) (h5 n)]
  refine step.trans (Finset.sum_le_sum fun i _ => ?_)
  apply add_le_add_right
  apply le_max_of_le_right
  rw [fiber_mass (s n) (hf i)]
  exact le_rfl
end

/-- Single-orbital kinetic estimate, in integrated cell form. The
normalization of the orbital is the project's L² normalization. -/
def H1 : Prop :=
  ∀ f : E3 → ℂ, MemLp f 2 →
    (∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) →
    inner2 f f = 1 →
    ∀ (J : Finset ℝ) (E : ℝ → Set E3),
      (∀ k ∈ J, MeasurableSet (E k)) → (∀ k ∈ J, volume (E k) ≠ ∞) →
      (↑J : Set ℝ).PairwiseDisjoint E →
      ∀ b : ℝ → ℝ, (∀ k ∈ J, 0 ≤ b k) →
      (∀ k ∈ J, volume.real (E k)*b k^3 = (6*Real.pi^2)*(∫ x in E k, ‖f x‖^2)) →
      3*(∑ k ∈ J, volume.real (E k)*b k^5) ≤ 5*(6*Real.pi^2)*dirichlet f

/-- Many-orbital kinetic estimate. The active indices are S. Each must
bind strictly at the calibrated potential. Each nontrivial cut of S
must have a cell with positive mass on both sides of the cut. -/
def H2 : Prop :=
  ∀ (n : ℕ) (φ : Fin n → E3 → ℂ),
    (∀ j, MemLp (φ j) 2 ∧
      ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad (φ j) g) →
    (∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0) →
    ∀ (J : Finset ℝ) (E : ℝ → Set E3),
      (∀ k ∈ J, MeasurableSet (E k)) → (∀ k ∈ J, volume (E k) ≠ ∞) →
      (↑J : Set ℝ).PairwiseDisjoint E →
      ∀ (S : Finset (Fin n)) (b : ℝ → ℝ), 2 ≤ S.card →
      (∀ k ∈ J, 0 ≤ b k) →
      (∀ k ∈ J, volume.real (E k)*b k^3 =
        (6*Real.pi^2)*(∑ i ∈ S, ∫ x in E k, ‖φ i x‖^2)) →
      (∀ j ∈ S, dirichlet (φ j) < ∑ k ∈ J, b k^2*(∫ x in E k, ‖φ j x‖^2)) →
      (∀ U : Finset (Fin n), U ⊂ S → U.Nonempty → ∃ k ∈ J,
        0 < (∑ i ∈ U, ∫ x in E k, ‖φ i x‖^2) ∧
        0 < ∑ i ∈ S \ U, ∫ x in E k, ‖φ i x‖^2) →
      3*(∑ k ∈ J, volume.real (E k)*b k^5) ≤
        5*(6*Real.pi^2)*∑ i ∈ S, dirichlet (φ i)

theorem main : H1 → H2 → type_of% @OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions.main := by
  intro one many V hV n φ hφ ortho
  have hd : 0 < 6*Real.pi^2 := by positivity
  have hc : 5*(6*Real.pi^2)*(1/(15*Real.pi^2)) = 2 := by
    have hp := Real.pi_pos
    field_simp
    ring
  refine kinetic_transfer hd hc (by positivity) (fun i x => ‖φ i x‖^2)
    (fun i => (hφ i).1.norm.integrable_sq)
    (fun _ _ => sq_nonneg _) (fun i => dirichlet (φ i)) ?_ Finset.univ hV
  intro J E hmeas hfin hsep S b hS hb hcal hbind hcut
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.sum_singleton] at hcal ⊢
    exact one (φ i) (hφ i).1 (hφ i).2 (by simpa using ortho i i)
      J E hmeas hfin hsep b hb hcal
  · have hcS : 2 ≤ S.card := by
      have : 0 < S.card := Finset.card_pos.mpr hS
      omega
    exact many n φ hφ ortho J E hmeas hfin hsep S b hcS hb hcal hbind hcut

end OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1
