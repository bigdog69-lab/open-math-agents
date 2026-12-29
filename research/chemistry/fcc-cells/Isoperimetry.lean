import OMAReductions.R_least_surface_cells_around_unit_spheres_fcc_R1

-- Proof by @bigdog69-lab with Codex (GPT-6).
-- Statement formalized by @nlhoahiep.

/- Sharp isoperimetry for the variational perimeter in three dimensions.

For a compact core of a finite-volume measurable set, choose a smooth
majorant f of its indicator with mass F close to the volume of the core.
Use triangular transport to the unit ball. Regularize each of the three
conditional distribution functions by adding half a common δ to its
numerator and a full δ to its denominator. This keeps all arguments of
the inverse distribution functions in their smooth open intervals.

The diagonal derivatives are nonnegative. Their product tends on the
core to 4π/(3F). Only the first derivatives along the coordinate axes
are needed. The arithmetic-geometric mean inequality bounds divergence
from below, and a slowly varying cutoff makes this field admissible.
Outer and inner regularity of Lebesgue measure finish the argument.
It works for null-measurable sets without regularity of the boundary.

The triangular map is of Knothe–Rosenblatt type. All details of
its use in the perimeter estimate are proved below.
-/

namespace FCCTransport

open OMA.S_least_surface_cells_around_unit_spheres_fcc
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

noncomputable def axis (i : Fin 3) : E3 := EuclideanSpace.single i 1

def slab {A : Type} [Zero A] (i : Fin 3) (f : E3 → A) : Prop :=
  ∃ R : ℝ, ∀ x : E3, R < |x i| → f x = 0

lemma slab_compact {f : E3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) : slab i f := by
  obtain ⟨R,hR⟩ := hf.isCompact.isBounded.subset_ball 0
  refine ⟨R,fun x hx => ?_⟩
  by_contra h
  have hlt := hR (subset_tsupport f (show x ∈ Function.support f from h))
  rw [Metric.mem_ball, dist_zero_right] at hlt
  exact (hx.not_ge ((PiLp.norm_apply_le x i).trans hlt.le))

lemma slab_deriv {i : Fin 3} {f : E3 → ℝ} (hs : slab i f) : slab i (fderiv ℝ f) := by
  obtain ⟨R,hR⟩ := hs
  refine ⟨R,fun x hx => ?_⟩
  have hc : Continuous (fun y : E3 => |y i|) := (PiLp.continuous_apply 2 _ i).abs
  have he : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hR y hy
  rw [he.fderiv_eq]
  simp

lemma line_outside {x : E3} {R t : ℝ} {i : Fin 3} (ht : R+‖x‖ < |t|) :
    R < |(x+t • axis i) i| := by
  have h : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h' : |t| ≤ |x i + t| + |x i| := by
    simpa using abs_sub (x i+t) (x i)
  simpa [axis] using (show R < |x i+t| by linarith)

lemma line_compact {A : Type} [Zero A] {i : Fin 3} {f : E3 → A}
    (hs : slab i f) (x : E3) : HasCompactSupport (fun t : ℝ => f (x+t • axis i)) := by
  obtain ⟨R,hR⟩ := hs
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(R+‖x‖)) (b := R+‖x‖)) ?_
  intro t ht
  exact abs_le.mp (le_of_not_gt (fun h => ht (hR _ (line_outside h))))

noncomputable def scanLine (s : Set ℝ) (i : Fin 3) (f : E3 → ℝ) (x : E3) :=
  ∫ t in s, f (x+t • axis i)

lemma line_mono {f : E3 → ℝ} {i : Fin 3} (hf : Continuous f) (hs : slab i f)
    (hn : ∀ x, 0 ≤ f x) (s : Set ℝ) (x : E3) :
    scanLine s i f x ∈ Icc 0 (scanLine univ i f x) := by
  have hc : Continuous (fun t : ℝ => f (x+t • axis i)) := by fun_prop
  refine ⟨integral_nonneg fun _ => hn _, ?_⟩
  unfold scanLine
  rw [Measure.restrict_univ]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => hn _)
    (hc.integrable_of_hasCompactSupport (line_compact hs x))

lemma scanLine_slab {A : Fin 3} {f : E3 → ℝ} (hs : slab A f)
    {i : Fin 3} (hi : i ≠ A) (s : Set ℝ) : slab A (scanLine s i f) := by
  obtain ⟨R,hR⟩ := hs
  refine ⟨R,fun x hx => ?_⟩
  have he (t : ℝ) : f (x+t • axis i) = 0 := by
    apply hR
    simpa [axis,hi, Ne.symm hi] using hx
  simp [scanLine, he]

lemma line_bound {i : Fin 3} {g : E3 → E3 →L[ℝ] ℝ} (hs : slab i g)
    (hc : Continuous g) (x : E3) (s : Set ℝ) :
    ∃ b : ℝ → ℝ, Integrable b (volume.restrict s) ∧
      ∀ t : ℝ, ∀ y ∈ Metric.closedBall x 1, ‖g (y+t • axis i)‖ ≤ b t := by
  obtain ⟨R,hR⟩ := hs
  let J := Icc (-(R+‖x‖+1)) (R+‖x‖+1)
  have hj : IsCompact J := isCompact_Icc
  have hg : Continuous (fun z : E3 × ℝ => g (z.1 + z.2 • axis i)) := by fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod hj).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨J.indicator (fun _ => M), ((integrable_indicator_iff hj.measurableSet).mpr
    (integrableOn_const hj.measure_lt_top.ne)).integrableOn, ?_⟩
  intro t y hy
  by_cases ht : t ∈ J
  · rw [indicator_of_mem ht]
    exact hM (y,t) ⟨hy,ht⟩
  have hlt : R+‖x‖+1 < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
  have hy' : ‖y‖ ≤ ‖x‖+1 := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    linarith [norm_sub_norm_le y x]
  rw [indicator_of_notMem ht, hR _ (line_outside (by linarith)),norm_zero]

noncomputable def dScan (s : Set ℝ) (i : Fin 3) (f : E3 → ℝ) (x : E3) :=
  ∫ t in s, fderiv ℝ f (x+t • axis i)

lemma scan_diff {f : E3 → ℝ} {i : Fin 3} (hf : ContDiff ℝ 1 f) (hs : slab i f)
    (s : Set ℝ) (x : E3) :
    ContinuousAt (dScan s i f) x ∧
    HasFDerivAt (scanLine s i f) (dScan s i f x) x := by
  let F := fun (y : E3) (t : ℝ) => f (y+t • axis i)
  let G := fun (y : E3) (t : ℝ) => fderiv ℝ f (y+t • axis i)
  have hc := hf.continuous
  have hd := hf.continuous_fderiv one_ne_zero
  have cf (y : E3) : Continuous (F y) := by unfold F; fun_prop
  have cg (y : E3) : Continuous (G y) := by unfold G; fun_prop
  have ch (t : ℝ) : Continuous (fun y => G y t) := by unfold G; fun_prop
  have dF (y : E3) (t : ℝ) : HasFDerivAt (fun z => F z t) (G y t) y := by
    have ha : HasFDerivAt (fun z : E3 => z + t • axis i) (ContinuousLinearMap.id ℝ E3) y :=
      (hasFDerivAt_id y).add_const _
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp y ha
  obtain ⟨b,hb,bd⟩ := line_bound (slab_deriv hs) hd x s
  have nb := Metric.closedBall_mem_nhds x zero_lt_one
  constructor
  · apply continuousAt_of_dominated (F := G) (μ := volume.restrict s)
      (Eventually.of_forall fun y => (cg y).aestronglyMeasurable) _ hb
      (Eventually.of_forall fun t => (ch t).continuousAt)
    filter_upwards [nb] with y hy
    exact Eventually.of_forall fun t => bd t y hy
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := G) nb (Eventually.of_forall fun y => (cf y).aestronglyMeasurable)
      ((cf x).integrable_of_hasCompactSupport (line_compact hs x))
      (cg x).aestronglyMeasurable (Eventually.of_forall bd) hb
      (Eventually.of_forall fun t y _ => dF y t)

lemma scan_smooth {f : E3 → ℝ} {i : Fin 3} (hf : ContDiff ℝ 1 f) (hs : slab i f)
    (s : Set ℝ) : ContDiff ℝ 1 (scanLine s i f) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨dScan s i f,
    continuous_iff_continuousAt.mpr fun x => (scan_diff hf hs s x).1,
    fun x => (scan_diff hf hs s x).2⟩

noncomputable def marginal (i : Fin 3) (f : E3 → ℝ) : E3 → ℝ := scanLine univ i f
noncomputable def cdf (δ : ℝ) (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ :=
  (δ/2 + scanLine (Iic 0) i f x) / (marginal i f x + δ)

def flat (j : Fin 3) (f : E3 → ℝ) : Prop := ∀ (x : E3) (t : ℝ), f (x+t • axis j) = f x

lemma scan_flat {j : Fin 3} {f : E3 → ℝ} (h : flat j f) (s : Set ℝ) (i : Fin 3) :
    flat j (scanLine s i f) := by
  intro x t
  unfold scanLine
  simp_rw [add_right_comm x (t • axis j), h _ t]

lemma marg_flat (i : Fin 3) (f : E3 → ℝ) : flat i (marginal i f) := by
  intro x t
  simp only [marginal,scanLine,Measure.restrict_univ,add_assoc,← add_smul]
  exact integral_add_left_eq_self (fun r : ℝ => f (x+r • axis i)) t

lemma cdf_flat {j : Fin 3} {f : E3 → ℝ} (h : flat j f) (δ : ℝ) (i : Fin 3) :
    flat j (cdf δ i f) := by
  intro x t
  unfold cdf marginal
  rw [scan_flat h _ _ x t,scan_flat h _ _ x t]

lemma marg_nn {f : E3 → ℝ} (hn : ∀ x, 0 ≤ f x) (i : Fin 3) (x : E3) :
    0 ≤ marginal i f x := integral_nonneg fun _ => hn _

lemma marg_pos {f : E3 → ℝ} {i : Fin 3} (hf : Continuous f) (hs : slab i f)
    (hn : ∀ x, 0 ≤ f x) {x : E3} (hx : 0 < f x) : 0 < marginal i f x := by
  have hc : Continuous (fun t : ℝ => f (x+t • axis i)) := by fun_prop
  unfold marginal scanLine
  rw [Measure.restrict_univ]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (line_compact hs x)
    (fun _ => hn _) (x := 0) (by simpa using hx.ne')

lemma scan_axis {f : E3 → ℝ} {i : Fin 3} (hf : ContDiff ℝ 1 f) (hs : slab i f)
    (x : E3) : HasDerivAt (fun t : ℝ => scanLine (Iic 0) i f (x+t • axis i)) (f x) 0 := by
  let g := fun t : ℝ => f (x+t • axis i)
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have ha (t : ℝ) : HasDerivAt (fun r : ℝ => x+r • axis i) (axis i) t := by
    simpa using (((hasDerivAt_id' t).smul_const (axis i)).const_add x)
  have he (t : ℝ) : deriv g t = fderiv ℝ f (x+t • axis i) (axis i) :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (ha t)).deriv
  have hi : Integrable (fun t : ℝ => fderiv ℝ f (x+t • axis i))
      (volume.restrict (Iic 0)) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      (f := fun t : ℝ => x+t • axis i) (by fun_prop)).integrable_of_hasCompactSupport
        (line_compact (slab_deriv hs) x)
  have hu : dScan (Iic 0) i f x (axis i) = f x := by
    unfold dScan
    rw [ContinuousLinearMap.integral_apply hi]
    simp_rw [← he]
    rw [HasCompactSupport.integral_Iic_deriv_eq hg (line_compact hs x)]
    simp [g]
  have hx : HasFDerivAt (scanLine (Iic 0) i f) (dScan (Iic 0) i f x)
      (x + (0:ℝ) • axis i) := by simpa using (scan_diff hf hs (Iic 0) x).2
  exact (hx.comp_hasDerivAt 0 (ha 0)).congr_deriv hu

lemma cdf_diff {f : E3 → ℝ} {i : Fin 3} (hf : ContDiff ℝ 1 f) (hs : slab i f)
    (hn : ∀ x, 0 ≤ f x) {δ : ℝ} (hd : 0 < δ) :
    ContDiff ℝ 1 (cdf δ i f) ∧ (∀ x, cdf δ i f x ∈ Ioo 0 1) ∧
    ∀ x, HasDerivAt (fun t : ℝ => cdf δ i f (x+t • axis i)) (f x / (marginal i f x + δ)) 0 := by
  have hp (x) : 0 < marginal i f x + δ := add_pos_of_nonneg_of_pos (marg_nn hn i x) hd
  refine ⟨(contDiff_const.add (scan_smooth hf hs _)).div
    ((scan_smooth hf hs univ).add contDiff_const) (fun x => (hp x).ne'),?_,?_⟩
  · intro x
    have h : _ ∈ Icc 0 (marginal i f x) := line_mono hf.continuous hs hn (Iic 0) x
    refine ⟨div_pos (by linarith [h.1]) (hp x), (div_lt_one (hp x)).mpr ?_⟩
    linarith [h.2]
  · intro x
    unfold cdf
    simp_rw [marg_flat i f x]
    exact ((scan_axis hf hs x).const_add (δ/2)).div_const _

noncomputable def coords : E3 ≃ᵐ ℝ × ℝ × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

lemma coords_mp : MeasurePreserving coords volume volume := by
  apply MeasurePreserving.trans
  · exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  · exact (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)

lemma coords_eq (a b c : ℝ) :
    coords.symm (a,b,c) = a • axis 0 + b • axis 1 + c • axis 2 := by
  apply coords.injective
  rw [MeasurableEquiv.apply_symm_apply]
  let v := a • axis 0 + b • axis 1 + c • axis 2
  change (a,b,c) = (v 0,v 1,v 2)
  simp [v,axis]

lemma total_mass {f : E3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (x : E3) :
    marginal 0 (marginal 1 (marginal 2 f)) x = ∫ u, f u := by
  let g := fun z : ℝ × ℝ × ℝ => f (x + coords.symm z)
  have hi : Integrable g (volume.prod (volume.prod volume)) := by
    have h : Integrable (fun y : E3 => f (x+y)) :=
      (hf.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
        (hc.comp_homeomorph (Homeomorph.addLeft x))
    exact (coords_mp.symm.integrable_comp_emb coords.symm.measurableEmbedding).mpr h
  have he : (∫ z, g z) = ∫ y, f y :=
    (coords_mp.symm.integral_comp' (fun y => f (x+y))).trans (integral_add_left_eq_self f x)
  rw [← he]
  simp only [marginal,scanLine,Measure.restrict_univ]
  change _ = ∫ z, g z ∂ volume.prod (volume.prod volume)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with a ha
  rw [integral_prod _ ha]
  simp only [g,coords_eq,add_assoc]

/-- An inverse CDF and the density before inversion. -/
def quantile (g w : ℝ → ℝ) : Prop :=
  Continuous w ∧ (∀ a ∈ Ioo (-1:ℝ) 1, 0 < w a) ∧
  ∀ t ∈ Ioo (0:ℝ) 1, g t ∈ Ioo (-1:ℝ) 1 ∧ HasDerivAt g (w (g t))⁻¹ t

lemma make_quantile {P w : ℝ → ℝ} (hc : Continuous P) (h₀ : P (-1) = 0)
    (h₁ : P 1 = 1) (hw : Continuous w) (hp : ∀ a ∈ Ioo (-1:ℝ) 1, 0 < w a)
    (hd : ∀ a ∈ Ioo (-1:ℝ) 1, HasDerivAt P (w a) a) :
    ∃ g, quantile g w := by
  have hm : StrictMonoOn P (Icc (-1) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro a h
    rw [(hd a h).deriv]
    exact hp a h
  have hex (t : ℝ) : ∃ a : ℝ, t ∈ Ioo (0:ℝ) 1 → a ∈ Ioo (-1:ℝ) 1 ∧ P a = t := by
    by_cases h : t ∈ Ioo (0:ℝ) 1
    · obtain ⟨a,ha,he⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 1 by norm_num)
        hc.continuousOn (show t ∈ Icc (P (-1)) (P 1) by rw [h₀,h₁]; exact Ioo_subset_Icc_self h)
      refine ⟨a,fun _ => ⟨⟨ha.1.lt_of_ne ?_, ha.2.lt_of_ne ?_⟩, he⟩⟩
      · intro heq
        exact h.1.ne (by rw [← he,← heq,h₀])
      · intro heq
        exact h.2.ne (by rw [← he,heq,h₁])
    · exact ⟨0,fun ht => (h ht).elim⟩
  choose g hg using hex
  refine ⟨g,hw,hp,fun t ht => ⟨(hg t ht).1,?_⟩⟩
  have hu := (hg t ht).1
  have he := (hg t ht).2
  have nh := isOpen_Ioo.mem_nhds ht
  refine HasDerivAt.of_local_left_inverse ?_ (hd _ hu) (hp _ hu).ne' ?_
  · apply tendsto_order.mpr
    constructor
    · intro b h
      obtain ⟨c,hc₁,hc₂⟩ := exists_between (max_lt hu.1 h)
      have hci : c ∈ Icc (-1:ℝ) 1 := ⟨(max_lt_iff.mp hc₁).1.le, (hc₂.trans hu.2).le⟩
      have hct : P c < t := (hm hci (Ioo_subset_Icc_self hu) hc₂).trans_eq he
      filter_upwards [nh,lt_mem_nhds hct] with y hy hy'
      refine (max_lt_iff.mp hc₁).2.trans ?_
      apply (hm.lt_iff_lt hci (Ioo_subset_Icc_self (hg y hy).1)).mp
      rw [(hg y hy).2]
      exact hy'
    · intro b h
      obtain ⟨c,hc₁,hc₂⟩ := exists_between (lt_min hu.2 h)
      have hci : c ∈ Icc (-1:ℝ) 1 := ⟨(hu.1.trans hc₁).le, (lt_min_iff.mp hc₂).1.le⟩
      have hct : t < P c := he.symm.trans_lt (hm (Ioo_subset_Icc_self hu) hci hc₁)
      filter_upwards [nh,gt_mem_nhds hct] with y hy hy'
      refine lt_trans ?_ (lt_min_iff.mp hc₂).2
      apply (hm.lt_iff_lt (Ioo_subset_Icc_self (hg y hy).1) hci).mp
      rw [(hg y hy).2]
      exact hy'
  · filter_upwards [nh] with y hy
    exact (hg y hy).2

lemma quantile_smooth {g w : ℝ → ℝ} (h : quantile g w) {f : E3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hf' : ∀ x, f x ∈ Ioo 0 1) : ContDiff ℝ 1 (fun x => g (f x)) := by
  have hd (x) := (h.2.2 _ (hf' x)).2
  have hc : Continuous (fun x => g (f x)) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt.comp hf.continuous.continuousAt
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun x => (w (g (f x)))⁻¹ • fderiv ℝ f x, ?_, ?_⟩
  · exact ((h.1.comp hc).inv₀ fun x => (h.2.1 _ (h.2.2 _ (hf' x)).1).ne').smul
      (hf.continuous_fderiv one_ne_zero)
  · intro x
    have hx := (hd x).hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt
    refine hx.congr_fderiv ?_
    ext v
    simp [mul_comm]

noncomputable def rad (a : ℝ) := Real.sqrt (1-a^2)
noncomputable def weightA (a : ℝ) := 3*(1-a^2)/4
noncomputable def weightB (a : ℝ) := 2*rad a/Real.pi

lemma gap_pos {a : ℝ} (h : a ∈ Ioo (-1:ℝ) 1) : 0 < 1-a^2 := by
  nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

lemma rad_pos {a : ℝ} (h : a ∈ Ioo (-1:ℝ) 1) : 0 < rad a :=
  Real.sqrt_pos.mpr (gap_pos h)

lemma rad_sq {a : ℝ} (h : a ∈ Ioo (-1:ℝ) 1) : (rad a)^2 = 1-a^2 :=
  Real.sq_sqrt (gap_pos h).le

lemma ball_A : ∃ g, quantile g weightA := by
  apply make_quantile (P := fun a => 1/2+3*a/4-a^3/4)
  · fun_prop
  · norm_num
  · norm_num
  · unfold weightA; fun_prop
  · intro a ha
    have := gap_pos ha
    unfold weightA
    positivity
  intro a _
  have h := hasDerivAt_id' a
  apply ((((h.const_mul 3).div_const 4).const_add (1/2)).sub
    ((h.pow 3).div_const 4)).congr_deriv
  unfold weightA
  ring

lemma ball_B : ∃ g, quantile g weightB := by
  have hp := Real.pi_pos
  apply make_quantile (P := fun a => 1/2+(Real.arcsin a+a*rad a)/Real.pi)
  · unfold rad; fun_prop
  · norm_num [rad,Real.arcsin_neg_one]
    field_simp
    ring
  · norm_num [rad,Real.arcsin_one]
    field_simp
    ring
  · unfold weightB rad; fun_prop
  · intro a ha
    have := rad_pos ha
    unfold weightB
    positivity
  intro a ha
  have h := hasDerivAt_id' a
  have hd : HasDerivAt rad (-(2*a^1*1)/(2*rad a)) a := by
    unfold rad
    simpa using (((h.pow 2).const_sub 1).sqrt (gap_pos ha).ne')
  have hu : HasDerivAt Real.arcsin (1/rad a) a :=
    Real.hasDerivAt_arcsin ha.1.ne' ha.2.ne
  apply (((hu.add (h.mul hd)).div_const Real.pi).const_add (1/2)).congr_deriv
  have ht := rad_pos ha
  unfold weightB
  field_simp
  nlinarith [rad_sq ha]

lemma rad_smooth {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hr : ∀ x, f x ∈ Ioo (-1:ℝ) 1) :
    ContDiff ℝ 1 (fun x => rad (f x)) := by
  unfold rad
  exact (contDiff_const.sub (hf.pow 2)).sqrt (fun x => (gap_pos (hr x)).ne')

noncomputable def frame (a b c : E3 → ℝ) (x : E3) : E3 :=
  !₂[a x, rad (a x) * b x, rad (a x) * rad (b x) * (2*c x - 1)]

lemma frame_good {a b c : E3 → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c)
    (ra : ∀ x, a x ∈ Ioo (-1:ℝ) 1) (rb : ∀ x, b x ∈ Ioo (-1:ℝ) 1)
    (rc : ∀ x, c x ∈ Ioo 0 1) :
    ContDiff ℝ 1 (frame a b c) ∧ ∀ x, ‖frame a b c x‖ ≤ 1 := by
  constructor
  · apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact ha
    · exact (rad_smooth ha ra).mul hb
    · exact ((rad_smooth ha ra).mul (rad_smooth hb rb)).mul
        ((contDiff_const.mul hc).sub contDiff_const)
  intro x
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  change a x ^ 2 + (rad (a x)*b x)^2 +
    (rad (a x)*rad (b x)*(2*c x-1))^2 ≤ (1:ℝ)^2
  have h : (2*c x-1)^2 ≤ 1 := by
    nlinarith [mul_pos (rc x).1 (sub_pos.mpr (rc x).2)]
  rw [mul_pow (rad (a x)*rad (b x))]
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (sq_nonneg _)))
  rw [mul_pow,mul_pow,rad_sq (ra x),rad_sq (rb x)]
  exact le_of_eq (by ring)

lemma diagonal_of_hasDeriv {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (i : Fin 3)
    (x : E3) {d : ℝ} (h : HasDerivAt (fun t : ℝ => φ (x+t • axis i) i) d 0) :
    fderiv ℝ φ x (EuclideanSpace.single i 1) i = d := by
  have ht : HasDerivAt (fun r : ℝ => x+r • axis i) (axis i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x)
  have hx : HasFDerivAt φ (fderiv ℝ φ x) (x + (0:ℝ) • axis i) := by
    simpa using (hφ.differentiable one_ne_zero x).hasFDerivAt
  exact (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt
    0 (hx.comp_hasDerivAt 0 ht)).unique h

lemma frame_div {a b c : E3 → ℝ} (hφ : ContDiff ℝ 1 (frame a b c))
    (ha₁ : flat 1 a) (ha₂ : flat 2 a) (hb₂ : flat 2 b)
    (x : E3) {u v w : ℝ}
    (ha : HasDerivAt (fun t : ℝ => a (x+t • axis 0)) u 0)
    (hb : HasDerivAt (fun t : ℝ => b (x+t • axis 1)) v 0)
    (hc : HasDerivAt (fun t : ℝ => c (x+t • axis 2)) w 0) :
    divergence (frame a b c) x =
      u + rad (a x)*v + rad (a x)*rad (b x)*(2*w) := by
  unfold divergence
  rw [Fin.sum_univ_three,diagonal_of_hasDeriv hφ 0 x ha]
  congr 1
  · congr 1
    apply diagonal_of_hasDeriv hφ 1 x
    change HasDerivAt (fun t : ℝ => rad (a (x+t • axis 1))*b (x+t • axis 1)) _ 0
    simp_rw [ha₁ x]
    exact hb.const_mul _
  · apply diagonal_of_hasDeriv hφ 2 x
    change HasDerivAt (fun t : ℝ => rad (a (x+t • axis 2))*rad (b (x+t • axis 2))*
      (2*c (x+t • axis 2)-1)) _ 0
    simp_rw [ha₂ x,hb₂ x]
    exact ((hc.const_mul 2).sub_const 1).const_mul _

lemma amgm_cube {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * (u*v*w) ≤ (u+v+w)^3 := by
  have he : (u+v+w)^3 - 27*(u*v*w) =
      (u+v+w)/2*((u-v)^2+(v-w)^2+(w-u)^2) +
      3*(u*(v-w)^2+v*(w-u)^2+w*(u-v)^2) := by ring
  rw [← sub_nonneg,he]
  positivity

lemma diagonal_bound {a b r s t F δ : ℝ} (ha : a ∈ Ioo (-1:ℝ) 1)
    (hb : b ∈ Ioo (-1:ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hF : 0 ≤ F) (hd : 0 < δ) {d : ℝ}
    (he : d = (weightA a)⁻¹ * (r / (F + δ)) +
      rad a * ((weightB b)⁻¹ * (s / (r + δ))) +
      rad a * rad b * (2 * (t / (s + δ)))) :
    0 ≤ d ∧ 36 * Real.pi * r * s * t ≤ d^3 * ((F+δ)*(r+δ)*(s+δ)) := by
  have hp := Real.pi_pos
  have h₁ := rad_pos ha
  have h₂ := rad_pos hb
  have hA : weightA a = 3*(rad a)^2/4 := by rw [rad_sq ha]; rfl
  rw [he,hA]
  unfold weightB
  constructor
  · positivity
  have hm := amgm_cube
    (u := (3*(rad a)^2/4)⁻¹*(r/(F+δ)))
    (v := rad a*((2*rad b/Real.pi)⁻¹*(s/(r+δ))))
    (w := rad a*rad b*(2*(t/(s+δ)))) (by positivity) (by positivity) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
  exact le_of_eq (by field_simp; ring)

lemma uniform_gap {r s : E3 → ℝ} (hr : Continuous r) (hs : Continuous s)
    {K : Set E3} (hK : IsCompact K) (hr' : ∀ x ∈ K, 0 < r x) (hs' : ∀ x ∈ K, 0 < s x)
    {t F : ℝ} (ht : t^3*F < 36*Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K,
      t^3*((F+δ)*(r x+δ)*(s x+δ)) < 36*Real.pi * r x * s x := by
  let U := {p : E3 × ℝ |
    t^3*((F+p.2)*(r p.1+p.2)*(s p.1+p.2)) < 36*Real.pi * r p.1 * s p.1}
  have ho : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hi : K ×ˢ {(0 : ℝ)} ⊆ U := by
    rintro ⟨x,δ⟩ ⟨hx,hδ⟩
    change δ = 0 at hδ
    subst δ
    have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht (hr' x hx)) (hs' x hx)
    simpa only [U,mem_ofPred_eq,add_zero,mul_assoc] using h
  obtain ⟨A,B,_,hb,ha,hb',sub⟩ := generalized_tube_lemma hK isCompact_singleton ho hi
  have hB := hb.mem_nhds (hb' (mem_singleton (0 : ℝ)))
  obtain ⟨δ,hδ,hδ'⟩ := (show (Ioi (0:ℝ) ∩ B).Nonempty from
    nonempty_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hB) :
      Ioi (0:ℝ) ∩ B ∈ 𝓝[>] (0:ℝ)))
  exact ⟨δ,hδ,fun x hx => sub (show (x,δ) ∈ A ×ˢ B from ⟨ha hx,hδ'⟩)⟩

/-- Regularized triangular transport, with only the diagonal derivatives used. -/
lemma transporting {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {K : Set E3} (hK : IsCompact K) (ho : ∀ x ∈ K, f x = 1)
    {t : ℝ} (ht : t^3*(∫ x, f x) < 36*Real.pi) :
    ∃ φ : E3 → E3, ContDiff ℝ 1 φ ∧ (∀ x, ‖φ x‖ ≤ 1) ∧
      (∀ x, 0 ≤ divergence φ x) ∧ ∀ x ∈ K, t ≤ divergence φ x := by
  let s := marginal 2 f
  let r := marginal 1 s
  have hsl : slab 1 s := scanLine_slab (slab_compact hc 1) (by decide : (2:Fin 3) ≠ 1) univ
  have hrl : slab 0 r := scanLine_slab
    (scanLine_slab (slab_compact hc 0) (by decide : (2:Fin 3) ≠ 0) univ)
    (by decide : (1:Fin 3) ≠ 0) univ
  have hs : ContDiff ℝ 1 s := scan_smooth hf (slab_compact hc 2) univ
  have hr : ContDiff ℝ 1 r := scan_smooth hs hsl univ
  have ns : ∀ x, 0 ≤ s x := marg_nn hn 2
  have nr : ∀ x, 0 ≤ r x := marg_nn ns 1
  have ps (x) (hx : x ∈ K) : 0 < s x :=
    marg_pos hf.continuous (slab_compact hc 2) hn (by rw [ho x hx]; norm_num)
  have pr (x) (hx : x ∈ K) : 0 < r x := marg_pos hs.continuous hsl ns (ps x hx)
  obtain ⟨δ,hd,gap⟩ := uniform_gap hr.continuous hs.continuous hK pr ps ht
  obtain ⟨A,hA⟩ := ball_A
  obtain ⟨B,hB⟩ := ball_B
  let a := fun x => A (cdf δ 0 r x)
  let b := fun x => B (cdf δ 1 s x)
  let c := cdf δ 2 f
  obtain ⟨hu,ru,du⟩ := cdf_diff hr hrl nr hd
  obtain ⟨hv,rv,dv⟩ := cdf_diff hs hsl ns hd
  obtain ⟨hw,rw',dw⟩ := cdf_diff hf (slab_compact hc 2) hn hd
  have ra : ∀ x, a x ∈ Ioo (-1:ℝ) 1 := fun x => (hA.2.2 _ (ru x)).1
  have rb : ∀ x, b x ∈ Ioo (-1:ℝ) 1 := fun x => (hB.2.2 _ (rv x)).1
  obtain ⟨hφ,hb⟩ := frame_good (quantile_smooth hA hu ru)
    (quantile_smooth hB hv rv) hw ra rb rw'
  have h₁ : flat 1 a := fun x l => congrArg A (cdf_flat (marg_flat 1 s) δ 0 x l)
  have h₂ : flat 2 a := fun x l => congrArg A
    (cdf_flat (scan_flat (marg_flat 2 f) univ 1) δ 0 x l)
  have h₃ : flat 2 b := fun x l => congrArg B (cdf_flat (marg_flat 2 f) δ 1 x l)
  have bound (x) : 0 ≤ divergence (frame a b c) x ∧
      36*Real.pi*r x*s x*f x ≤ divergence (frame a b c) x ^ 3 *
        (((∫ y, f y) + δ)*(r x+δ)*(s x+δ)) := by
    apply diagonal_bound (ra x) (rb x) (nr x) (ns x) (hn x) (integral_nonneg hn) hd
    rw [← total_mass hf.continuous hc x]
    apply frame_div hφ h₁ h₂ h₃
    · have hdA : HasDerivAt A (weightA (a x))⁻¹ (cdf δ 0 r (x+(0:ℝ) • axis 0)) := by
        simpa only [zero_smul,add_zero] using (hA.2.2 _ (ru x)).2
      exact hdA.comp 0 (du x)
    · have hdB : HasDerivAt B (weightB (b x))⁻¹ (cdf δ 1 s (x+(0:ℝ) • axis 1)) := by
        simpa only [zero_smul,add_zero] using (hB.2.2 _ (rv x)).2
      exact hdB.comp 0 (dv x)
    · exact dw x
  refine ⟨frame a b c,hφ,hb,fun x => (bound x).1,fun x hx => ?_⟩
  have bd := (bound x).2
  rw [ho x hx,mul_one] at bd
  have hF : 0 ≤ ∫ y, f y := integral_nonneg hn
  have hrx := pr x hx
  have hsx := ps x hx
  have he : t^3 < divergence (frame a b c) x ^ 3 :=
    lt_of_mul_lt_mul_right ((gap x hx).trans_le bd) (by positivity)
  by_contra! h
  exact he.not_ge (pow_le_pow_left₀ (bound x).1 h.le _)

lemma div_cont {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) : Continuous (divergence φ) := by
  unfold divergence
  apply continuous_finsetSum
  intro i _
  exact (PiLp.continuous_apply 2 _ i).comp
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

lemma div_smul {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ)
    (x : E3) : divergence (g • φ) x = g x * divergence φ x + fderiv ℝ g x (φ x) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hv : (∑ i, φ x i • EuclideanSpace.single i 1) = φ x := by
    simpa [e] using e.sum_repr (φ x)
  unfold divergence
  rw [fderiv_smul (hg.differentiable one_ne_zero x) (hφ.differentiable one_ne_zero x)]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply,PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  conv_rhs => rw [← hv, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

lemma slow_bump {K : Set E3} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ g : E3 → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ K, g x = 1) ∧ ∀ (x y : E3), ‖y‖ ≤ 1 → ‖fderiv ℝ g x y‖ ≤ ε := by
  let b : ContDiffBump (0:E3) := ⟨1,2,zero_lt_one,by norm_num⟩
  have hb : ContDiff ℝ 1 (b : E3 → ℝ) := b.contDiff (n := 1)
  obtain ⟨M,hM⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv one_ne_zero)
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, t*R < 1 ∧ M*t < ε := by
    have h1 : Continuous (fun t : ℝ => t*R) := by fun_prop
    have h2 : Continuous (fun t : ℝ => M*t) := by fun_prop
    exact ((h1.continuousWithinAt.eventually (gt_mem_nhds (by simp))).and
      (h2.continuousWithinAt.eventually (gt_mem_nhds (by simpa using he))))
  obtain ⟨t,⟨ht,hmt⟩,ht'⟩ := (hl.and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  refine ⟨fun x => b (t • x), hb.comp (show ContDiff ℝ 1 (fun u : E3 => t • u) by fun_prop),
    b.hasCompactSupport.comp_smul ht'.ne', fun x => ⟨b.nonneg,b.le_one⟩, ?_, ?_⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    have hr := hR hx
    rw [Metric.mem_ball,dist_zero_right] at hr
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul, Real.norm_eq_abs,abs_of_pos ht']
    exact ((mul_lt_mul_of_pos_left hr ht').trans ht).le
  intro x y hy
  have ha : HasFDerivAt (fun z : E3 => t • z) (t • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul t
  have hh := (hb.differentiable one_ne_zero _).hasFDerivAt.comp x ha
  change ‖fderiv ℝ ((b : E3 → ℝ) ∘ (fun z : E3 => t • z)) x y‖ ≤ ε
  rw [hh.fderiv]
  change ‖fderiv ℝ (b : E3 → ℝ) (t • x) (t • y)‖ ≤ ε
  refine ((fderiv ℝ (b : E3 → ℝ) (t • x)).le_opNorm _).trans ?_
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos ht']
  exact (mul_le_mul (hM _) (mul_le_of_le_one_right ht'.le hy) (by positivity) hm).trans hmt.le

lemma outer_cutoff {K : Set E3} (hk : IsCompact K) {b : ℝ} (hb : volume.real K < b) :
    ∃ f : E3 → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x ∈ K, f x = 1) ∧ (∫ x, f x) < b := by
  obtain ⟨U,hu,ho,hu'⟩ := Set.exists_isOpen_lt_of_lt K (ENNReal.ofReal b)
    ((ENNReal.lt_ofReal_iff_toReal_lt hk.measure_lt_top.ne).mpr hb)
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball 0
  obtain ⟨f,hf,hfe,hfu,hfk⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := 1) (modelWithCornersSelf ℝ E3)
      (ho.inter Metric.isOpen_ball) hk.isClosed (subset_inter hu hr)
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    rw [hfu]
    exact inter_subset_right.trans Metric.ball_subset_closedBall
  have hc : ContDiff ℝ 1 f := by simpa using contMDiff_iff_contDiff.mp hf
  have he (x) : f x ∈ Icc (0:ℝ) 1 := hfe ⟨x,rfl⟩
  refine ⟨f,hc,hfc,fun x => (he x).1,fun x hx => (hfk x).mp hx,?_⟩
  have hfin : volume U ≠ ∞ := (hu'.trans ENNReal.ofReal_lt_top).ne
  have hh : Integrable (U.indicator fun _ => (1:ℝ)) :=
    (integrable_indicator_iff ho.measurableSet).mpr (integrableOn_const hfin)
  refine lt_of_le_of_lt (integral_mono (hc.continuous.integrable_of_hasCompactSupport hfc) hh
    (fun x => ?_)) ?_
  · by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (he x).2
    rw [indicator_of_notMem hx]
    exact le_of_eq (not_ne_iff.mp fun h => hx (by
      have h' : x ∈ Function.support f := h
      rw [hfu] at h'
      exact h'.1))
  rw [integral_indicator ho.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hu'

lemma field_compact_core {K : Set E3} (hk : IsCompact K) {t : ℝ} (ht : 0 < t)
    (hlt : t^3 * volume.real K < 36 * Real.pi) :
    ∃ φ : E3 → E3, ContDiff ℝ 1 φ ∧ (∀ x, ‖φ x‖ ≤ 1) ∧
      (∀ x, 0 ≤ divergence φ x) ∧ ∀ x ∈ K, t ≤ divergence φ x := by
  obtain ⟨f,hf,hc,hn,ho,h⟩ := outer_cutoff hk
    ((lt_div_iff₀' (show 0 < t^3 by positivity)).mpr hlt)
  exact transporting hf hc hn hk ho ((lt_div_iff₀' (by positivity)).mp h)

lemma div_int {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (divergence φ) := by
  apply (div_cont hφ).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ).isCompact
  intro x hx
  apply subset_tsupport (fderiv ℝ φ)
  intro h
  change fderiv ℝ φ x = 0 at h
  exact hx (by simp [divergence,h])

lemma perimeter_core {D : Set E3} (hD : NullMeasurableSet D volume)
    (hd : volume D ≠ ∞) {K : Set E3} (hK : K ⊆ D) (hk : IsCompact K) {t : ℝ}
    (ht : 0 < t) (hlt : t^3 * volume.real K < 36 * Real.pi)
    (hfin : perimeter D ≠ ∞) : t * volume.real K ≤ (perimeter D).toReal := by
  obtain ⟨φ,hφ,bφ,nφ,dφ⟩ := field_compact_core hk ht hlt
  by_contra! h
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (perimeter D).toReal < t * volume.real K - ε * volume.real D := by
    have hc : Continuous (fun ε : ℝ => t * volume.real K - ε * volume.real D) := by fun_prop
    exact hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa using h))
  obtain ⟨ε,he,he'⟩ := (hsmall.and self_mem_nhdsWithin).exists
  obtain ⟨g,hg,cg,bg,og,dg⟩ := slow_bump hk (show 0 < ε from he')
  have hc : ContDiff ℝ 1 (g • φ) := hg.smul hφ
  have hs : HasCompactSupport (g • φ) := cg.smul_right
  have hb (x) : ‖(g • φ) x‖ ≤ 1 := by
    change ‖g x • φ x‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (bg x).1]
    exact (mul_le_of_le_one_right (bg x).1 (bφ x)).trans (bg x).2
  have hu : ENNReal.ofReal (∫ x in D, divergence (g • φ) x) ≤ perimeter D :=
    le_iSup₂_of_le (g • φ) ⟨hc,hs,hb⟩ le_rfl
  have hv := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hu
  refine he.not_ge (le_trans ?_ hv)
  have hi : IntegrableOn (K.indicator fun _ => t) D volume :=
    (integrableOn_const hd).indicator hk.measurableSet
  have hj : IntegrableOn (fun _ => ε) D volume := integrableOn_const hd
  have eq : t * volume.real K - ε * volume.real D =
      ∫ x in D, K.indicator (fun _ => t) x - ε := by
    rw [integral_sub hi hj,setIntegral_indicator hk.measurableSet,inter_eq_right.mpr hK,
      setIntegral_const,setIntegral_const]
    simp only [smul_eq_mul,mul_comm]
  rw [eq]
  apply setIntegral_mono_on₀ (hi.sub hj) (div_int hc hs).integrableOn hD
  intro x _
  change K.indicator (fun _ => t) x - ε ≤ divergence (g • φ) x
  rw [div_smul hg hφ]
  have h1 : |fderiv ℝ g x (φ x)| ≤ ε := dg x _ (bφ x)
  have h2 : K.indicator (fun _ => t) x ≤ g x * divergence φ x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,og x hx,one_mul]
      exact dφ x hx
    rw [indicator_of_notMem hx]
    exact mul_nonneg (bg x).1 (nφ x)
  linarith [(abs_le.mp h1).1]

/-- The sharp isoperimetric inequality for the perimeter in the statement.
No boundedness, connectivity or boundary regularity assumption on D. -/
lemma sharp_iso {D : Set E3} (hD : NullMeasurableSet D volume) (hd : volume D ≠ ∞)
    (hfin : perimeter D ≠ ∞) :
    36*Real.pi * (volume.real D)^2 ≤ (perimeter D).toReal^3 := by
  let V := volume.real D
  let P := (perimeter D).toReal
  have hp : 0 ≤ P := ENNReal.toReal_nonneg
  by_contra! h
  change P^3 < 36*Real.pi * V^2 at h
  have hv : 0 < V := by
    have hv' : 0 ≤ V := ENNReal.toReal_nonneg
    exact hv'.lt_of_ne fun e => by rw [← e] at h; linarith [pow_nonneg hp 3]
  have hgap : (P/V)^3 * V < 36*Real.pi := by
    rw [div_pow]
    field_simp
    linarith
  have he : ∀ᶠ t : ℝ in 𝓝[>] (P/V), t^3 * V < 36*Real.pi :=
    (show Continuous (fun t : ℝ => t^3*V) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds hgap)
  obtain ⟨t,ht',ht⟩ := (he.and self_mem_nhdsWithin).exists
  change P/V < t at ht
  have hT : 0 < t := lt_of_le_of_lt (div_nonneg hp hv.le) ht
  have hlt : P/t < V := (div_lt_iff₀' hT).mpr ((div_lt_iff₀ hv).mp ht)
  obtain ⟨A,hA,hm,he'⟩ := hD.exists_measurable_subset_ae_eq
  have ha : volume A = volume D := measure_congr he'
  have hpt := div_nonneg hp hT.le
  obtain ⟨K,hK,hc,hrK⟩ := hm.exists_lt_isCompact_of_ne_top
    (ha.symm ▸ hd : volume A ≠ ∞) (r := ENNReal.ofReal (P/t))
    (by rw [ha]; exact (ENNReal.ofReal_lt_iff_lt_toReal hpt hd).mpr hlt)
  have hs := hK.trans hA
  have hk : P/t < volume.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal hpt hc.measure_lt_top.ne).mp hrK
  have hz : t^3 * volume.real K < 36 * Real.pi :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hs hd) (by positivity)).trans_lt ht'
  exact ((div_lt_iff₀' hT).mp hk).not_ge (perimeter_core hD hd hs hc hT hz hfin)

end FCCTransport

theorem OMA.solution : OMA.R_least_surface_cells_around_unit_spheres_fcc_R1.H1 := fun _ hD hv hp => FCCTransport.sharp_iso hD hv hp
