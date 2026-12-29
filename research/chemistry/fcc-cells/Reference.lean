import OMAReductions.R_least_surface_cells_around_unit_spheres_fcc_R1

-- Proof by @bigdog69-lab with Codex (GPT-6).
-- Statement formalized by @nlhoahiep.

/- A rhombic dodecahedron as an admissible FCC competitor.

The twelve face inequalities follow from the shortest lattice moves.
The nearest-point argument gives coverage. Strictness at one of two
points in the cell forces their lattice difference to vanish by parity.
The boundary is null and the closed unit ball is in the cell.

To bound the perimeter, perturb by x ↦ x + t φ(x) for a test field φ.
The image lies in the (1+t)-dilate of the cell. For t small the map
is injective. Integrating its Jacobian and comparing derivatives at
zero bounds the integral of the divergence by three times the volume.
This avoids any assumption about the regularity of polyhedral edges.
-/

namespace FCCReference

open OMA.S_least_surface_cells_around_unit_spheres_fcc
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

lemma lattice_closed {b : Fin 3 → E3} (hb : det b ≠ 0) :
    IsClosed (lattice b : Set E3) := by
  obtain ⟨B, rfl⟩ := basis_of_det hb
  unfold lattice
  exact AddSubgroup.isClosed_of_discrete
    (H := (Submodule.span ℤ (range B)).toAddSubgroup)



lemma rho_pos : 0 < (Real.sqrt 2) := by positivity

lemma rho_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

lemma fcc_det : det fcc = -4 * (Real.sqrt 2) := by
  have h : det fcc = -2 * (Real.sqrt 2)^2 * (Real.sqrt 2) := by
    simp [det, Matrix.det_fin_three, fcc]
    ring
  rw [h, rho_sq]
  ring

lemma fcc_volume : |det fcc| = 4 * (Real.sqrt 2) := by
  rw [fcc_det, abs_of_neg (by have := rho_pos; linarith)]
  ring

lemma fcc_regular : det fcc ≠ 0 := abs_pos.mp (by rw [fcc_volume]; positivity)

lemma even_coords {v : E3} (hv : v ∈ lattice fcc) :
    ∃ (z : Fin 3 → ℤ), (∃ k : ℤ, z 0 + z 1 + z 2 = 2 * k) ∧
    ∀ i, v i = (z i : ℝ) * (Real.sqrt 2) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  refine ⟨![c 0+c 1,c 0+c 2,c 1+c 2],⟨c 0+c 1+c 2, ?_⟩,?_⟩
  · simp
    ring
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, fcc] <;> ring

def rhomb (a : ℝ) : Set E3 := {x | ∀ i j, i ≠ j → |x i| + |x j| ≤ a}

lemma rhomb_closed (a : ℝ) : IsClosed (rhomb a) := by
  unfold rhomb
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (((PiLp.continuous_apply 2 _ i).abs).add
      (PiLp.continuous_apply 2 _ j).abs) continuous_const

lemma rhomb_compact (a : ℝ) : IsCompact (rhomb a) := by
  refine (isCompact_closedBall (0:E3) (3*a)).of_isClosed_subset (rhomb_closed a) ?_
  intro x hx
  have e1 := hx 0 1 (by decide)
  have e2 := hx 1 2 (by decide)
  have e3 := hx 2 0 (by decide)
  have h : |x 0| + |x 1| + |x 2| ≤ 3*a := by
    linarith [abs_nonneg (x 0),abs_nonneg (x 1), abs_nonneg (x 2)]
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_trans ?_ h
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

lemma rhomb_smul (a : ℝ) {r : ℝ} (hr : 0 < r) : rhomb (r*a) = r • rhomb a := by
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ hr.ne' x⟩
    intro i j h
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    rw [← mul_add, inv_mul_le_iff₀ hr]
    exact hx i j h
  · rintro ⟨y,hy,rfl⟩ i j h
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hy i j h) hr.le

lemma rhomb_scale (a : ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (rhomb (r*a)) = r^3 * volume.real (rhomb a) := by
  unfold Measure.real
  rw [rhomb_smul a hr, Measure.addHaar_smul_of_nonneg _ hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp

lemma rhomb_ball : Metric.closedBall (0:E3) 1 ⊆ rhomb (Real.sqrt 2) := by
  intro x hx i j hij
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have he : ‖x i‖^2+‖x j‖^2 ≤ ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => ‖x k‖^2) (Finset.subset_univ {i,j}) (fun k _ _ => sq_nonneg _)
    simpa [hij] using h
  simp only [Real.norm_eq_abs] at he
  apply le_of_sq_le_sq _ rho_pos.le
  nlinarith [rho_sq, sq_nonneg (|x i|-|x j|),norm_nonneg x]

lemma lattice_pair (i j : Fin 3) (h : i ≠ j) :
    EuclideanSpace.single i (Real.sqrt 2) + EuclideanSpace.single j (Real.sqrt 2) ∈ lattice fcc ∧
    EuclideanSpace.single i (Real.sqrt 2) - EuclideanSpace.single j (Real.sqrt 2) ∈ lattice fcc := by
  have ha (k : Fin 3) : fcc k ∈ lattice fcc :=
    Submodule.subset_span (mem_range_self k)
  obtain ⟨k,hk,hk'⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have plus (s t : Fin 3) (hst : s ≠ t) :
      EuclideanSpace.single s (Real.sqrt 2) + EuclideanSpace.single t (Real.sqrt 2) ∈ lattice fcc := by
    obtain ⟨r,hr⟩ : ∃ r, EuclideanSpace.single s (Real.sqrt 2) + EuclideanSpace.single t (Real.sqrt 2) = fcc r := by
      fin_cases s <;> fin_cases t <;> first | contradiction | (
        first | refine ⟨0, ?_⟩; ext a; fin_cases a <;> simp [fcc]; done
              | refine ⟨1, ?_⟩; ext a; fin_cases a <;> simp [fcc]; done
              | refine ⟨2, ?_⟩; ext a; fin_cases a <;> simp [fcc])
    exact hr.symm ▸ ha r
  refine ⟨plus i j h, ?_⟩
  simpa only [add_sub_add_right_eq_sub] using
    (lattice fcc).sub_mem (plus i k hk) (plus j k hk')

lemma nearest {x : E3} (h : ∀ w ∈ lattice fcc, ‖x‖ ≤ ‖x-w‖)
    (w : E3) (hw : w ∈ lattice fcc) (he : ‖w‖^2 = 4) : |inner ℝ x w| ≤ 2 := by
  have bound (u : E3) (hu : u ∈ lattice fcc) (hh : ‖u‖^2 = 4) : inner ℝ x u ≤ 2 := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2
    rw [norm_sub_sq_real, hh] at hn
    linarith
  apply abs_le.mpr
  have hneg := bound (-w) ((lattice fcc).neg_mem hw) (by rw [norm_neg,he])
  rw [inner_neg_right] at hneg
  exact ⟨by linarith,bound w hw he⟩

lemma fcc_cover (x : E3) : ∃ v ∈ lattice fcc, v + x ∈ rhomb (Real.sqrt 2) := by
  obtain ⟨v,hv,hx⟩ := (lattice_closed fcc_regular).exists_infDist_eq_dist
    ⟨0,(lattice fcc).zero_mem⟩ x
  let y := x-v
  have hn (w) (hw : w ∈ lattice fcc) : ‖y‖ ≤ ‖y-w‖ := by
    have hh := Metric.infDist_le_dist_of_mem (x := x)
      (show v+w ∈ (lattice fcc : Set E3) from (lattice fcc).add_mem hv hw)
    rw [hx, dist_eq_norm, dist_eq_norm, ← sub_sub] at hh
    exact hh
  refine ⟨-v,(lattice fcc).neg_mem hv, ?_⟩
  rw [add_comm, ← sub_eq_add_neg]
  change y ∈ rhomb (Real.sqrt 2)
  intro i j hij
  obtain ⟨hp,hm⟩ := lattice_pair i j hij
  have h1 := nearest hn _ hp
  have h2 := nearest hn _ hm
  have hp' := h1 (by
    rw [norm_add_sq_real]
    simp [EuclideanSpace.inner_single_right, hij.symm]
    norm_num)
  have hm' := h2 (by
    rw [norm_sub_sq_real]
    simp [EuclideanSpace.inner_single_right, hij.symm]
    norm_num)
  simp [inner_add_right,inner_sub_right,EuclideanSpace.inner_single_right,abs_le] at hp' hm'
  apply (mul_le_mul_iff_right₀ rho_pos).mp
  rw [mul_add,← pow_two, rho_sq]
  rcases le_total 0 (y i) with h|h <;>
    rcases le_total 0 (y j) with h'|h' <;>
    simp [abs_of_nonneg,abs_of_nonpos,h,h'] <;> linarith

def hollow : Set E3 := {x | ∀ i j, i ≠ j → |x i| + |x j| < (Real.sqrt 2)}

lemma boundary_zero : volume (rhomb (Real.sqrt 2) \ hollow) = 0 := by
  have hm : MeasurableSet hollow := by
    unfold hollow
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        (isOpen_lt (((PiLp.continuous_apply 2 _ i).abs).add
          (PiLp.continuous_apply 2 _ j).abs) continuous_const).measurableSet
  have hs : hollow ⊆ rhomb (Real.sqrt 2) := fun _ h i j e => (h i j e).le
  have hf : volume (rhomb (Real.sqrt 2)) ≠ ∞ := (rhomb_compact _).measure_lt_top.ne
  have hu : volume hollow ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono hs)
  have hl : volume.real (rhomb (Real.sqrt 2)) ≤ volume.real hollow := by
    have ht : Tendsto (fun r : ℝ => r^3 * volume.real (rhomb (Real.sqrt 2)))
        (𝓝[<] 1) (𝓝 (1^3 * volume.real (rhomb (Real.sqrt 2)))) :=
      (by fun_prop : Continuous (fun r : ℝ => r^3 * volume.real (rhomb (Real.sqrt 2)))).continuousAt
        |>.continuousWithinAt
    rw [one_pow,one_mul] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
    rw [← rhomb_scale (Real.sqrt 2) hr.1]
    exact measureReal_mono (fun _ hx i j e =>
      lt_of_le_of_lt (hx i j e) (mul_lt_of_lt_one_left rho_pos hr.2)) hu
  have h : volume.real (rhomb (Real.sqrt 2) \ hollow) = 0 := by
    rw [measureReal_sdiff hs hm hf]
    exact sub_eq_zero.mpr (le_antisymm hl (measureReal_mono hs hf))
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right
    (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))

lemma isolated {x y : E3} (hx : x ∈ hollow) (hy : y ∈ rhomb (Real.sqrt 2))
    (hv : x-y ∈ lattice fcc) : x = y := by
  obtain ⟨z,⟨k,hk⟩,h⟩ := even_coords hv
  have h1 (i j) (he : i ≠ j) : |z i| + |z j| < 2 := by
    have lem (s) : |(z s:ℝ)| * (Real.sqrt 2) ≤ |x s|+|y s| := by
      rw [← abs_of_pos rho_pos, ← abs_mul, ← h]
      exact abs_sub _ _
    have hl : (|(z i:ℝ)|+|(z j:ℝ)|)*(Real.sqrt 2) < 2 * (Real.sqrt 2) := by
      rw [add_mul]
      linarith [lem i,lem j,hx i j he,hy i j he]
    have hu := (mul_lt_mul_iff_left₀ rho_pos).mp hl
    exact_mod_cast hu
  have z01 := h1 0 1 (by decide)
  have z12 := h1 1 2 (by decide)
  have z20 := h1 2 0 (by decide)
  have vals (i : Fin 3) : -|z i| ≤ z i ∧ z i ≤ |z i| := abs_le.mp le_rfl
  have h0 := vals 0
  have h1' := vals 1
  have h2 := vals 2
  have hs : |z 0|+|z 1|+|z 2| ≤ 1 := by omega
  have he : k = 0 := by omega
  rw [he, mul_zero] at hk
  have zeros : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 := by omega
  have hz (i) : z i = 0 := by
    fin_cases i
    · exact zeros.1
    · exact zeros.2.1
    · exact zeros.2.2
  apply sub_eq_zero.mp
  ext i
  rw [h,hz]
  simp

def reference := rhomb (Real.sqrt 2)

lemma fundamental : IsAddFundamentalDomain (lattice fcc) reference volume := by
  refine ⟨(rhomb_closed _).measurableSet.nullMeasurableSet, ?_, ?_⟩
  · refine Eventually.of_forall fun x => ?_
    obtain ⟨v,hv,hw⟩ := fcc_cover x
    exact ⟨⟨v,hv⟩, hw⟩
  · intro v w hne
    change volume ((v +ᵥ reference) ∩ (w +ᵥ reference)) = 0
    let bad := rhomb (Real.sqrt 2) \ hollow
    have hzero : volume ((v : E3) +ᵥ bad) = 0 := by
      rw [measure_vadd]
      exact boundary_zero
    refine measure_mono_null ?_ hzero
    intro z hz
    obtain ⟨x,hx,hx'⟩ := mem_vadd_set.mp hz.1
    obtain ⟨y,hy,hy'⟩ := mem_vadd_set.mp hz.2
    change (v:E3) + x = z at hx'
    change (w:E3) + y = z at hy'
    refine mem_vadd_set.mpr ⟨x,?_,hx'⟩
    refine ⟨hx, ?_⟩
    intro hi
    have hdiff : x-y = (w:E3) - (v:E3) := by
      rw [sub_eq_sub_iff_add_eq_add]
      calc
        x + (v:E3) = z := by rw [add_comm]; exact hx'
        _ = (w:E3) + y := hy'.symm
    have hxyeq := isolated hi hy (by rw [hdiff]; exact (lattice fcc).sub_mem w.2 v.2)
    rw [hxyeq] at hx'
    exact hne (Subtype.ext (add_right_cancel (hx'.trans hy'.symm)))


lemma eligible : IsAddFundamentalDomain (lattice fcc) reference volume ∧
    ∃ c : E3, volume (Metric.ball c 1 \ reference) = 0 := by
  refine ⟨fundamental,0,?_⟩
  rw [reference, sdiff_eq_empty.mpr (Metric.ball_subset_closedBall.trans rhomb_ball), measure_empty]

lemma ref_vol : volume.real reference = 4 * (Real.sqrt 2) := by
  unfold Measure.real
  rw [domain_volume fcc_regular fundamental, fcc_volume, ENNReal.toReal_ofReal (by positivity)]

noncomputable def perturb (φ : E3 → E3) (t : ℝ) (x : E3) := x + t • φ x
noncomputable def lin (φ : E3 → E3) (t : ℝ) (x : E3) :=
  ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ φ x

lemma lin_deriv {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) (t : ℝ) (x : E3) :
    HasFDerivAt (perturb φ t) (lin φ t x) x :=
  (hasFDerivAt_id x).add (((hf.differentiable one_ne_zero x).hasFDerivAt).const_smul t)

lemma lin_cont {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) (t : ℝ) :
    Continuous (fun x => (lin φ t x).det) := by
  apply ContinuousLinearMap.continuous_det.comp
  unfold lin
  exact continuous_const.add ((hf.continuous_fderiv one_ne_zero).const_smul t)

lemma div_cont {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) : Continuous (divergence φ) := by
  unfold divergence
  apply continuous_finsetSum
  intro i _
  exact (PiLp.continuous_apply 2 _ i).comp
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

lemma lin_expansion (φ : E3 → E3) (t : ℝ) (x : E3) :
    (lin φ t x).det = 1 + t * divergence φ x +
      t^2 * ((lin φ 1 x).det - 1 - divergence φ x - (fderiv ℝ φ x).det) +
      t^3 * (fderiv ℝ φ x).det := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hd (u : E3 →L[ℝ] E3) : u.det =
      (Matrix.of fun i j : Fin 3 => (u (EuclideanSpace.single j 1)) i).det := by
    exact (LinearMap.det_toMatrix e u.toLinearMap).symm
  rw [hd,hd (lin φ 1 x), hd (fderiv ℝ φ x)]
  simp [Matrix.det_fin_three, lin, divergence, Fin.sum_univ_three]
  ring

lemma int_ref {f : E3 → ℝ} (hc : Continuous f) : IntegrableOn f reference volume :=
  hc.continuousOn.integrableOn_compact (rhomb_compact (Real.sqrt 2))

lemma integrated {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) :
    ∃ p q : ℝ, ∀ t : ℝ,
      (∫ x in reference, (lin φ t x).det) =
      4 * (Real.sqrt 2) + t * (∫ x in reference, divergence φ x) + t^2 * p + t^3 * q := by
  let g := fun x => (fderiv ℝ φ x).det
  let f := fun x => (lin φ 1 x).det - 1 - divergence φ x - g x
  have cg : Continuous g := ContinuousLinearMap.continuous_det.comp
    (hf.continuous_fderiv one_ne_zero)
  have cf : Continuous f := (((lin_cont hf 1).sub continuous_const).sub (div_cont hf)).sub cg
  have c : IntegrableOn (fun _ : E3 => (1:ℝ)) reference volume := int_ref continuous_const
  refine ⟨∫ x in reference, f x, ∫ x in reference, g x, fun t => ?_⟩
  have a := (int_ref (div_cont hf)).const_mul t
  have b := (int_ref cf).const_mul (t^2)
  have d := (int_ref cg).const_mul (t^3)
  simp_rw [lin_expansion φ t]
  have e := integral_add ((c.add a).add b) d
  have j := integral_add (c.add a) b
  simp only [Pi.add_apply] at e j
  rw [e, j, integral_add c a,
    setIntegral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  simp [ref_vol]

lemma lip_field {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    ∃ M : NNReal, LipschitzWith M φ := by
  obtain ⟨m, hm⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  refine ⟨⟨m, (norm_nonneg _).trans (hm 0)⟩,
    lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable one_ne_zero) ?_⟩
  exact fun x => hm x

lemma perturb_one {φ : E3 → E3} {M : NNReal} (lip : LipschitzWith M φ)
    {t : ℝ} (ht : 0 < t) (hm : t*M < 1) : Function.Injective (perturb φ t) := by
  intro x y h
  by_contra hn
  have eq : x - y = t • (φ y - φ x) := by
    unfold perturb at h
    rw [smul_sub]
    linear_combination (norm := abel) h
  have hnorm := congrArg norm eq
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hnorm
  have bound := lipschitzWith_iff_norm_sub_le.mp lip y x
  rw [norm_sub_rev y] at bound
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact (lt_irrefl ‖x-y‖) (calc
    ‖x-y‖ = t * ‖φ y - φ x‖ := hnorm
    _ ≤ t * (M * ‖x-y‖) := mul_le_mul_of_nonneg_left bound ht.le
    _ < ‖x-y‖ := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left hp hm)


lemma perturb_bound {φ : E3 → E3} (hb : ∀ x, ‖φ x‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    perturb φ t '' reference ⊆ rhomb ((1+t)*(Real.sqrt 2)) := by
  rintro _ ⟨x,hx,rfl⟩ i j he
  have he' := rhomb_ball (show φ x ∈ Metric.closedBall (0:E3) 1 by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb x) i j he
  have hi := abs_add_le (x i) (t * φ x i)
  have hj := abs_add_le (x j) (t * φ x j)
  rw [abs_mul, abs_of_pos ht] at hi hj
  change |x i + t * φ x i| + |x j + t * φ x j| ≤ _
  linarith [hx i j he, mul_le_mul_of_nonneg_left he' ht.le]

lemma perturb_volume {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) (hb : ∀ x, ‖φ x‖ ≤ 1)
    {M : NNReal} (lip : LipschitzWith M φ) {t : ℝ} (ht : 0 < t) (hm : t*M < 1) :
    (∫ x in reference, (lin φ t x).det) ≤
      volume.real (rhomb ((1+t)*(Real.sqrt 2))) := by
  have key := integral_image_eq_integral_abs_det_fderiv_smul
    (s := reference) (f := perturb φ t) (f' := lin φ t) volume (rhomb_closed _).measurableSet
    (fun x _ => (lin_deriv hf t x).hasFDerivWithinAt) (perturb_one lip ht hm).injOn
    (fun _ => (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at key
  refine le_trans ?_ (measureReal_mono (perturb_bound hb ht) (rhomb_compact _).measure_lt_top.ne)
  rw [key]
  exact integral_mono (int_ref (lin_cont hf t)) (int_ref (lin_cont hf t).abs)
    (fun _ => le_abs_self _)

lemma fat_slope : HasDerivAt (fun t : ℝ => (1+t)^3*(4*(Real.sqrt 2))) (12*(Real.sqrt 2)) 0 := by
  apply ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 3).mul_const (4*(Real.sqrt 2))).congr_deriv
  norm_num
  ring

lemma signed_slope (A p q : ℝ) :
    HasDerivAt (fun t : ℝ => 4*(Real.sqrt 2) + t*A + t^2*p + t^3*q) A 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  apply ((((h.mul_const A).const_add (4*(Real.sqrt 2))).add ((h.pow 2).mul_const p)).add
    ((h.pow 3).mul_const q)).congr_deriv
  norm_num

lemma variation {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x in reference, divergence φ x) ≤ (12*(Real.sqrt 2)) := by
  obtain ⟨M, hM⟩ := lip_field hf hs
  obtain ⟨p,q,he⟩ := integrated hf
  refine le_of_tendsto_of_tendsto (signed_slope _ p q).tendsto_slope_zero_right
    fat_slope.tendsto_slope_zero_right ?_
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, t * M < 1 := by
    exact ((continuousAt_id.mul (continuousAt_const (y := (M:ℝ)))).continuousWithinAt.eventually
      (gt_mem_nhds (by simp)))
  filter_upwards [hz, self_mem_nhdsWithin] with t hm ht
  change 0 < t at ht
  have h := perturb_volume hf hb hM ht hm
  rw [he,rhomb_scale (Real.sqrt 2) (show 0 < 1+t by positivity)] at h
  change _ ≤ _ * volume.real reference at h
  rw [ref_vol] at h
  simp only [zero_add, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), one_pow, one_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (inv_pos.mpr ht).le

lemma reference_perimeter : perimeter reference ≤ ENNReal.ofReal (12*(Real.sqrt 2)) := by
  refine iSup_le fun φ => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
  exact variation h.1 h.2.1 h.2.2


lemma upper : leastArea fcc ≤ ENNReal.ofReal (12*(Real.sqrt 2)) :=
  iInf_le_of_le reference (iInf_le_of_le eligible reference_perimeter)

end FCCReference

theorem OMA.solution : OMA.R_least_surface_cells_around_unit_spheres_fcc_R1.H2 := FCCReference.upper
