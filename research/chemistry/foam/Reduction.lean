import OMAStatements.S_one_cell_foam_body_centred_cubic_optimal

-- Credit to @bigdog69-lab with Codex (GPT-6).
-- Statement formalized by @nlhoahiep.

/- Directional obstruction for the one-cell foam problem

   Fix a fundamental domain D and a nonzero lattice vector v. A large
   compact subset K of D misses its translate by v. Choose a smooth test
   between -1 and 1 which equals -1 on K and 1 on K+v. Translating this
   test through D and applying the mean value theorem gives a directional
   derivative integral arbitrarily close to 2 vol(D) from below.

   Do this independently in any finite family of lattice directions.
   Form the vector field by summing the scalar tests multiplied by
   weighted lattice vectors. Containment of the resulting zonotope in
   the unit ball makes this a legal field in the perimeter definition.
   Thus every such domain has perimeter at least twice its volume
   times the sum of weights. This works without a boundary regularity
   hypothesis, boundedness, connectivity or convexity.

   What remains is a reference upper bound and a comparison only for
   low-perimeter cells passing all these simultaneous directional tests.
   Both are obligations. No optimality among polyhedra is assumed. -/

namespace OMA.R_one_cell_foam_body_centred_cubic_optimal_R1

open OMA.S_one_cell_foam_body_centred_cubic_optimal
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

lemma basis_of_det {b : Fin 3 → E3} (hb : det b ≠ 0) :
    ∃ B : Module.Basis (Fin 3) ℝ E3, ⇑B = b := by
  have hl : LinearIndependent ℝ b := by
    apply LinearIndependent.of_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearEquiv.toLinearMap
    exact Matrix.linearIndependent_cols_of_det_ne_zero
      (A := Matrix.of fun i j : Fin 3 => b j i) hb
  have hn : Fintype.card (Fin 3) = Module.finrank ℝ E3 := finrank_euclideanSpace.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hl hn,
    coe_basisOfLinearIndependentOfCardEqFinrank hl hn⟩

lemma domain_volume {b : Fin 3 → E3} (hb : det b ≠ 0) {D : Set E3}
    (hD : IsAddFundamentalDomain (lattice b) D volume) :
    volume D = ENNReal.ofReal |det b| := by
  obtain ⟨B, rfl⟩ := basis_of_det hb
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet : e.toBasis.det B = det B := by
    rw [Module.Basis.det_apply]
    rfl
  have hunit : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    exact e.volume_parallelepiped
  have : Countable (lattice B) := by unfold lattice; infer_instance
  have : VAddInvariantMeasure (lattice B) E3 volume :=
    inferInstanceAs (VAddInvariantMeasure (lattice B).toAddSubgroup E3 volume)
  have hB : IsAddFundamentalDomain (lattice B) (ZSpan.fundamentalDomain B) volume :=
    ZSpan.isAddFundamentalDomain B volume
  rw [hD.measure_eq hB, ZSpan.measure_fundamentalDomain B volume e.toBasis, hunit,
    hdet, mul_one]

lemma volume_shift_deriv {D : Set E3} (hd : volume D ≠ ∞) {f : E3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E3) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ x in D, f (x + r • v))
      (∫ x in D, fderiv ℝ f (x + t • v) v) t := by
  let F := fun (r : ℝ) (x : E3) => f (x + r • v)
  let G := fun (r : ℝ) (x : E3) => fderiv ℝ f (x + r • v) v
  have cont (r : ℝ) : Continuous (F r) :=
    hf.continuous.comp (continuous_id.add continuous_const)
  have cG (r : ℝ) : Continuous (G r) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.add continuous_const)).clm_apply
      continuous_const
  have sup (r : ℝ) : HasCompactSupport (F r) :=
    hc.comp_homeomorph (Homeomorph.addRight (r • v))
  obtain ⟨M, hm⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hG (r : ℝ) (x : E3) : ‖G r x‖ ≤ M * ‖v‖ :=
    ((fderiv ℝ f (x + r • v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _))
  have hF (x : E3) (r : ℝ) : HasDerivAt (fun u => F u x) (G r x) r := by
    have ha : HasDerivAt (fun u : ℝ => x + u • v) v r := by
      simpa using (((hasDerivAt_id' r).smul_const v).const_add x)
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r ha)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict D) (bound := fun _ => M * ‖v‖) (F := F) (F' := G)
    (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 t)
    (Eventually.of_forall fun r => (cont r).aestronglyMeasurable)
    ((cont t).integrable_of_hasCompactSupport (sup t))
    (cG t).aestronglyMeasurable
    (Eventually.of_forall fun x r _ => hG r x)
    (integrableOn_const hd)
    (Eventually.of_forall fun x r _ => hF x r)).2

lemma scalar_divergence (v w : E3) {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (x : E3) :
    divergence (fun u => f (u + w) • v) x = fderiv ℝ f (x + w) v := by
  have hs : HasFDerivAt (fun u : E3 => u + w) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).add_const w
  have hg : HasFDerivAt (fun u => f (u + w)) (fderiv ℝ f (x + w)) x :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp x hs
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hv : (∑ i, v i • EuclideanSpace.single i 1) = v := by
    simpa [e] using e.sum_repr v
  unfold divergence
  rw [(hg.smul_const v).fderiv]
  calc
    _ = ∑ i, fderiv ℝ f (x + w) (v i • EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = _ := by rw [← map_sum, hv]

lemma cutoff {K L : Set E3} (hk : IsCompact K) (hl : IsCompact L)
    (hkl : Disjoint K L) : ∃ f : E3 → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
    (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, f x = 1) ∧ (∀ x ∈ L, f x = 0) := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball 0
  have hu : IsOpen (Metric.ball 0 r \ L) := Metric.isOpen_ball.sdiff hl.isClosed
  have hs : K ⊆ Metric.ball 0 r \ L := fun x hx =>
    ⟨hr hx, fun hx' => Set.disjoint_left.mp hkl hx hx'⟩
  obtain ⟨f, hf, hb, hfU, hone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := 1) (modelWithCornersSelf ℝ E3)
      hu hk.isClosed hs
  refine ⟨f, ?_, ?_, fun x => hb ⟨x,rfl⟩, fun x hx => (hone x).mp hx, ?_⟩
  · simpa using contMDiff_iff_contDiff.mp hf
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    rw [hfU]
    exact sdiff_subset.trans Metric.ball_subset_closedBall
  · intro x hx
    by_contra hx'
    have h : x ∈ Function.support f := hx'
    rw [hfU] at h
    exact h.2 hx

lemma signed_cutoff {K : Set E3} (hk : IsCompact K) (v : E3)
    (hd : ∀ x ∈ K, x + v ∉ K) :
    ∃ f : E3 → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
    (∀ x, ‖f x‖ ≤ 1) ∧ ∀ x ∈ K, f (x + v) - f x = 2 := by
  let L : Set E3 := (fun x => x + v) '' K
  have hl : IsCompact L := hk.image (continuous_id.add continuous_const)
  have hkl : Disjoint K L := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨x, hx', rfl⟩
    exact hd x hx' hx
  obtain ⟨g,hg,cg,bg,go,gz⟩ := cutoff hl hk hkl.symm
  obtain ⟨f,hf,cf,bf,fo,fz⟩ := cutoff hk hl hkl
  refine ⟨fun x => g x - f x, hg.sub hf, cg.sub cf, ?_, ?_⟩
  · intro x
    rw [Real.norm_eq_abs, abs_le]
    have hgx := bg x
    have hfx := bf x
    exact ⟨by linarith [hgx.1, hfx.2], by linarith [hgx.2,hfx.1]⟩
  · intro x hx
    have h : x + v ∈ L := ⟨x,hx,rfl⟩
    change (g (x + v) - f (x + v)) - (g x - f x) = 2
    rw [go _ h, fz _ h, gz _ hx, fo _ hx]
    norm_num

lemma large_separated_core {b : Fin 3 → E3} {D : Set E3}
    (hD : IsAddFundamentalDomain (lattice b) D volume) (hd : volume D ≠ ∞)
    {v : E3} (hv : v ∈ lattice b) (hne : v ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < volume.real D) :
    ∃ K ⊆ D, IsCompact K ∧ r < volume.real K ∧ ∀ x ∈ K, x + v ∉ K := by
  let z : lattice b := ⟨v, hv⟩
  have hz : (0 : lattice b) ≠ z := by
    intro e
    exact hne (congrArg Subtype.val e.symm)
  have hdj : volume (D ∩ (z +ᵥ D)) = 0 := by
    have hh : volume (((0 : lattice b) +ᵥ D) ∩ (z +ᵥ D)) = 0 := hD.aedisjoint hz
    simpa using hh
  have he : D \ (z +ᵥ D) =ᵐ[volume] D := sdiff_ae_eq_self.mpr hdj
  obtain ⟨A,hA,hm,he'⟩ := (hD.nullMeasurableSet.congr he.symm).exists_measurable_subset_ae_eq
  have ha : volume A = volume D := measure_congr (he'.trans he)
  obtain ⟨K,hK,hc,hrK⟩ := hm.exists_lt_isCompact_of_ne_top
    (ha.symm ▸ hd : volume A ≠ ∞) (r := ENNReal.ofReal r)
    (by rw [ha]; exact (ENNReal.ofReal_lt_iff_lt_toReal hr hd).mpr hr')
  have hs := hK.trans hA
  refine ⟨K, hs.trans sdiff_subset, hc, ?_, ?_⟩
  · exact (ENNReal.ofReal_lt_iff_lt_toReal hr hc.measure_lt_top.ne).mp hrK
  · intro x hx hx'
    apply (hs hx').2
    rw [add_comm]
    exact vadd_mem_vadd_set (a := z) (hs hx).1

lemma directional_test {b : Fin 3 → E3} {D : Set E3}
    (hDom : IsAddFundamentalDomain (lattice b) D volume) (hd : volume D ≠ ∞)
    {v : E3} (hv : v ∈ lattice b) (hne : v ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2 * volume.real D) :
    ∃ g : E3 → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      (∀ x, ‖g x‖ ≤ 1) ∧ r < ∫ x in D, fderiv ℝ g x v := by
  let q := (r + 2 * volume.real D) / 4
  obtain ⟨K,hK,hc,hq,hs⟩ := large_separated_core hDom hd hv hne
    (r := q) (by unfold q; positivity) (by unfold q; linarith)
  have hD := hDom.nullMeasurableSet
  obtain ⟨f,hf,hfc,hb,he⟩ := signed_cutoff hc v hs
  have hi : IntegrableOn f D volume :=
    (hf.continuous.integrable_of_hasCompactSupport hfc).integrableOn
  have hi' : IntegrableOn (fun x => f (x + v)) D volume :=
    ((hf.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (hfc.comp_homeomorph (Homeomorph.addRight v))).integrableOn
  have h4 : IntegrableOn (K.indicator fun _ => (4:ℝ)) D volume :=
    (integrableOn_const hd).indicator hc.measurableSet
  have h2 : IntegrableOn (fun _ => (2:ℝ)) D volume := integrableOn_const hd
  have bound : 4 * volume.real K - 2 * volume.real D ≤
      (∫ x in D, f (x + v)) - (∫ x in D, f x) := by
    rw [← integral_sub hi' hi]
    have eq : 4 * volume.real K - 2 * volume.real D =
        ∫ x in D, K.indicator (fun _ => (4:ℝ)) x - 2 := by
      rw [integral_sub h4 h2, setIntegral_indicator hc.measurableSet, inter_eq_right.mpr hK,
        setIntegral_const, setIntegral_const]
      simp only [smul_eq_mul, mul_comm]
    rw [eq]
    apply setIntegral_mono_on₀ (h4.sub h2) (hi'.sub hi) hD
    intro x _
    change K.indicator (fun _ => (4:ℝ)) x - 2 ≤ f (x + v) - f x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, he x hx]
      norm_num
    · rw [indicator_of_notMem hx]
      have h0 := abs_le.mp (show |f x| ≤ 1 by simpa using hb x)
      have h1 := abs_le.mp (show |f (x + v)| ≤ 1 by simpa using hb (x + v))
      linarith [h0.2,h1.1]
  let F := fun t : ℝ => ∫ x in D, f (x + t • v)
  let G := fun t : ℝ => ∫ x in D, fderiv ℝ f (x + t • v) v
  have deriv : ∀ t, HasDerivAt F (G t) t := volume_shift_deriv hd hf hfc v
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (deriv t).continuousAt
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one cont.continuousOn
    (fun u _ => deriv u)
  have eq : (∫ x in D, f (x + v)) - (∫ x in D, f x) = G t := by simpa [F] using ht.symm
  let g := fun x : E3 => f (x + t • v)
  refine ⟨g, hf.comp (contDiff_id.add contDiff_const),
    hfc.comp_homeomorph (Homeomorph.addRight (t • v)), fun _ => hb _, ?_⟩
  have dg (x : E3) : fderiv ℝ g x = fderiv ℝ f (x + t • v) := by
    have hs' : HasFDerivAt (fun u : E3 => u + t • v) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).add_const _
    exact (show HasFDerivAt g (fderiv ℝ f (x + t • v)) x from
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp x hs').fderiv
  simp_rw [dg]
  change r < G t
  rw [← eq]
  apply lt_of_lt_of_le _ bound
  unfold q at hq
  linarith

lemma divergence_sum {n : ℕ} (ψ : Fin n → E3 → E3)
    (h : ∀ i, ContDiff ℝ 1 (ψ i)) (x : E3) :
    divergence (fun y => ∑ i, ψ i y) x = ∑ i, divergence (ψ i) x := by
  unfold divergence
  rw [fderiv_fun_sum (A := ψ) (fun i _ => (h i).differentiable one_ne_zero x)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_apply]
  exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k)
    (fun i => fderiv ℝ (ψ i) x (EuclideanSpace.single k 1)) Finset.univ

lemma many_directions {b : Fin 3 → E3} {D : Set E3}
    (hD : IsAddFundamentalDomain (lattice b) D volume) (hd : volume D ≠ ∞)
    (hp : perimeter D ≠ ∞) {n : ℕ} (v : Fin n → E3) (a : Fin n → ℝ)
    (hv : ∀ i, v i ∈ lattice b ∧ v i ≠ 0) (ha : ∀ i, 0 ≤ a i)
    (hball : ∀ z : Fin n → ℝ, (∀ i, ‖z i‖ ≤ 1) →
      ‖∑ i, z i • (a i • v i)‖ ≤ 1) :
    2 * volume.real D * (∑ i, a i) ≤ (perimeter D).toReal := by
  by_contra! h
  let w := ∑ i, a i
  have hw : 0 < w := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => ha i)) ?_
    intro hz
    change (perimeter D).toReal < 2 * volume.real D * w at h
    rw [← hz, mul_zero] at h
    exact ENNReal.toReal_nonneg.not_gt h
  obtain ⟨r, hlo, hhi⟩ := exists_between ((div_lt_iff₀ hw).mpr h)
  have hr : 0 ≤ r := le_trans (by positivity) hlo.le
  choose g hg hc hb ht using fun i =>
    directional_test hD hd (hv i).1 (hv i).2 hr hhi
  let ψ := fun i (x : E3) => g i x • (a i • v i)
  let φ := fun x => ∑ i, ψ i x
  have hψ (i) : ContDiff ℝ 1 (ψ i) := (hg i).smul contDiff_const
  have hφ : ContDiff ℝ 1 φ := ContDiff.sum (f := ψ) (fun i _ => hψ i)
  have cφ : HasCompactSupport φ := by
    have h0 : HasCompactSupport (0 : E3 → E3) := by
      apply HasCompactSupport.of_support_subset_isCompact isCompact_empty
      simp
    have s : HasCompactSupport (∑ i, ψ i) :=
      Finset.sum_induction ψ HasCompactSupport (fun _ _ => HasCompactSupport.add)
        h0 (fun i _ => (hc i).smul_right (f' := fun _ => a i • v i))
    have e : φ = ∑ i, ψ i := by ext x : 1; simp [φ, Finset.sum_apply]
    exact e.symm ▸ s
  have tφ : ∀ x, ‖φ x‖ ≤ 1 := fun x => hball (fun i => g i x) (fun i => hb i x)
  have lim : ENNReal.ofReal (∫ x in D, divergence φ x) ≤ perimeter D :=
    le_iSup_of_le φ (le_iSup_of_le ⟨hφ,cφ,tφ⟩ le_rfl)
  have lhs := (ENNReal.ofReal_le_iff_le_toReal hp).mp lim
  let A := fun i (x : E3) => a i * fderiv ℝ (g i) x (v i)
  have eq : divergence φ = fun x => ∑ i, A i x := by
    funext x
    rw [show divergence φ x = _ from divergence_sum ψ hψ x]
    apply Finset.sum_congr rfl
    intro i _
    simpa [A, ψ] using scalar_divergence (a i • v i) 0 (hg i) x
  have hi (i) : IntegrableOn (A i) D volume := by
    have c : Continuous (A i) := continuous_const.mul
      (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have s : HasCompactSupport (A i) := by
      apply HasCompactSupport.of_support_subset_isCompact ((hc i).fderiv ℝ)
      intro x hx
      apply subset_closure
      by_contra hz
      have he : fderiv ℝ (g i) x = 0 := not_not.mp hz
      exact hx (by simp [A, he])
    exact (c.integrable_of_hasCompactSupport s).integrableOn
  rw [eq, integral_finsetSum _ (fun i _ => hi i)] at lhs
  have hl : r * w ≤ ∑ i, ∫ x in D, A i x := by
    rw [mul_comm]
    unfold w
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    unfold A
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ht i).le (ha i)
  exact ((div_lt_iff₀ hw).mp hlo).not_ge (hl.trans lhs)

/-- The one-generator test already excludes short vectors. -/
lemma shortest {b : Fin 3 → E3} (h : (
      ∀ (n : ℕ) (v : Fin n → E3) (a : Fin n → ℝ),
      (∀ i, v i ∈ lattice b ∧ v i ≠ 0) → (∀ i, 0 ≤ a i) →
      (∀ z : Fin n → ℝ, (∀ i, ‖z i‖ ≤ 1) → ‖∑ i, z i • (a i • v i)‖ ≤ 1) →
      ∑ i, a i < 8 / 3)) {v : E3} (hv : v ∈ lattice b)
    (hne : v ≠ 0) : 3 / 8 < ‖v‖ := by
  have hn := norm_pos_iff.mpr hne
  have hw := h 1 (fun _ => v) (fun _ => ‖v‖⁻¹) (fun _ => ⟨hv,hne⟩)
    (fun _ => by positivity) (fun z hz => by
      simpa [Fin.sum_univ_one, norm_smul, inv_mul_cancel₀ hn.ne'] using hz 0)
  have hp : 1 / ‖v‖ < 8 / 3 := by simpa [one_div, Fin.sum_univ_one] using hw
  linarith [(div_lt_iff₀ hn).mp hp]

/-- Reference competitor. The truncated octahedron suggests the upper
bound 3(1 + 2√3) / 4^(2/3), slightly smaller than the rational cutoff. -/
def H1 : Prop :=
  leastArea bcc ≤ ENNReal.ofReal (16 / 3)

/-- Compare only cells below that cutoff on unimodular lattices passing
the simultaneous directional tests. The single-vector test alone forces
every nonzero lattice vector to have norm strictly above 3/8. -/
def H2 : Prop :=
  ∀ b : Fin 3 → E3, |det b| = 1 → (
      ∀ (n : ℕ) (v : Fin n → E3) (a : Fin n → ℝ),
      (∀ i, v i ∈ lattice b ∧ v i ≠ 0) → (∀ i, 0 ≤ a i) →
      (∀ z : Fin n → ℝ, (∀ i, ‖z i‖ ≤ 1) → ‖∑ i, z i • (a i • v i)‖ ≤ 1) →
      ∑ i, a i < 8 / 3) →
  ∀ D : Set E3, IsAddFundamentalDomain (lattice b) D volume →
    perimeter D < ENNReal.ofReal (16 / 3) → leastArea bcc ≤ perimeter D

theorem main : H1 → H2 → type_of% @OMA.S_one_cell_foam_body_centred_cubic_optimal.main := by
  intro upper compare b hb
  have hne : det b ≠ 0 := abs_pos.mp (by rw [hb]; norm_num)
  unfold leastArea
  refine le_iInf fun D => le_iInf fun hD => ?_
  by_cases hd : perimeter D < ENNReal.ofReal (16 / 3)
  · have hp : perimeter D ≠ ∞ := (hd.trans_le le_top).ne
    have hm : volume D = 1 := by rw [domain_volume hne hD, hb, ENNReal.ofReal_one]
    have hr : volume.real D = 1 := by simp [measureReal_def, hm]
    apply compare b hb _ D hD hd
    intro n v a hv ha hball
    have step := many_directions hD (by simp [hm]) hp v a hv ha hball
    rw [hr] at step
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hd
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 16/3)] at hlt
    linarith
  · exact le_trans upper (le_of_not_gt hd)

end OMA.R_one_cell_foam_body_centred_cubic_optimal_R1
