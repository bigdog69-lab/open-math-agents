import OMAReductions.R_one_cell_foam_body_centred_cubic_optimal_R1

-- Credit to @bigdog69-lab with Codex (GPT-6).
-- Original statement formalized by @nlhoahiep.

/- A competitor for the one-cell foam problem

   Intersect the octahedron of taxicab radius 3s/2 with a half-open
   cube of radius s, where 4s³ = 1. This is a BCC fundamental domain.
   For a compactly supported C¹ test field of norm at most one, move
   each point x to x + t φ(x). For small positive t this is injective.
   Its image lies inside the cell obtained by moving every supporting
   plane out by distance t. The derivative of that cell's volume at zero
   bounds the signed first variation, giving the exact upper estimate
   3(1+2√3)s² in the stated De Giorgi convention.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise
open OMA.S_one_cell_foam_body_centred_cubic_optimal
open OMA.R_one_cell_foam_body_centred_cubic_optimal_R1

namespace FoamCap

-- Octahedra, half-open cells and scaling.

noncomputable def taxi (x : E3) : ℝ := ∑ i, |x i|

def oct (b : ℝ) : Set E3 := {x | taxi x ≤ b}

def cell (a b : ℝ) : Set E3 :=
  {x | taxi x ≤ b ∧ ∀ i, -a ≤ x i ∧ x i < a}

lemma taxi_cont : Continuous taxi := by
  unfold taxi
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).abs

lemma taxi_nonneg (x : E3) : 0 ≤ taxi x := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma taxi_neg (x : E3) : taxi (-x) = taxi x := by simp [taxi]

lemma taxi_smul (r : ℝ) (x : E3) : taxi (r • x) = |r| * taxi x := by
  simp [taxi, Finset.mul_sum, abs_mul]

lemma taxi_add (x y : E3) : taxi (x + y) ≤ taxi x + taxi y := by
  unfold taxi
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

lemma taxi_le (x : E3) : taxi x ≤ Real.sqrt 3 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
  simp only [taxi, Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 1| - |x 2|),
    sq_nonneg (|x 2| - |x 0|)]

lemma norm_le_taxi (x : E3) : ‖x‖ ≤ taxi x := by
  apply le_of_sq_le_sq _ (taxi_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [taxi, Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

lemma oct_compact (b : ℝ) : IsCompact (oct b) := by
  apply (isCompact_closedBall (0 : E3) b).of_isClosed_subset
  · exact isClosed_le taxi_cont continuous_const
  · exact fun x hx => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact le_trans (norm_le_taxi x) hx)

lemma cell_measurable (a b : ℝ) : MeasurableSet (cell a b) := by
  apply ((oct_compact b).measurableSet).inter
  change MeasurableSet {x : E3 | ∀ i, -a ≤ x i ∧ x i < a}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ i).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 _ i).measurable measurable_const)

lemma cell_finite (a b : ℝ) : volume (cell a b) ≠ ∞ :=
  ne_top_of_le_ne_top (oct_compact b).measure_lt_top.ne
    (measure_mono fun _ h => h.1)

lemma oct_volume {b : ℝ} (hb : 0 < b) :
    volume.real (oct b) = b^3 * volume.real (oct 1) := by
  have he : oct b = b • oct 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨b⁻¹ • x, ?_, smul_inv_smul₀ hb.ne' x⟩
      change taxi (b⁻¹ • x) ≤ 1
      rw [taxi_smul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_one]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      change taxi (b • y) ≤ b
      rw [taxi_smul, abs_of_pos hb]
      exact mul_le_of_le_one_right hb.le hy
  unfold Measure.real
  rw [he, Measure.addHaar_smul_of_nonneg _ hb.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [E3]

lemma scale_pos : 0 < scale := by unfold scale; positivity

lemma scale_cube : scale ^ 3 = 1/4 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma bcc_unit : |det bcc| = 1 := by
  have he : det bcc = -(4 * scale^3) := by
    simp [det, Matrix.det_fin_three, bcc]
    ring
  rw [he, scale_cube]
  norm_num

-- Coverage by the two parity classes and separation of lattice vectors.

lemma parity_coset {v : E3} (hv : v ∈ lattice bcc) :
    ∃ (k : ℤ) (z : Fin 3 → ℤ), ∀ i, v i = ((k:ℝ) + 2 * z i) * scale := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  refine ⟨c 0 + c 1 + c 2, ![0,-c 2,-c 1], ?_⟩
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three, bcc, ← Int.cast_smul_eq_zsmul ℝ] <;> ring

lemma coset_mem {v : E3} (k : ℤ) (z : Fin 3 → ℤ)
    (hv : ∀ i, v i = ((k:ℝ) + 2 * z i) * scale) : v ∈ lattice bcc := by
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨![k + z 1 + z 2, z 0 - z 2, z 0 - z 1], ?_⟩
  ext i
  rw [hv]
  fin_cases i <;> simp [Fin.sum_univ_three, bcc, ← Int.cast_smul_eq_zsmul ℝ] <;> ring

lemma bcc_distance {v : E3} (hv : v ∈ lattice bcc)
    (hbox : ∀ i, |v i| < 2*scale) (htaxi : taxi v < 3*scale) : v = 0 := by
  obtain ⟨k,z,h⟩ := parity_coset hv
  have hb (i) : -2 < k + 2*z i ∧ k + 2*z i < 2 := by
    have t := hbox i
    rw [h, abs_mul, abs_of_pos scale_pos] at t
    have hh := abs_lt.mp ((mul_lt_mul_iff_left₀ scale_pos).mp t)
    constructor
    · apply (Int.cast_lt (R := ℝ)).mp
      push_cast
      exact hh.1
    · apply (Int.cast_lt (R := ℝ)).mp
      push_cast
      exact hh.2
  by_cases he : k % 2 = 0
  · ext i
    have hz : k + 2*z i = 0 := by have := hb i; omega
    have hz' : (k:ℝ) + 2*z i = 0 := by exact_mod_cast hz
    rw [h, hz', zero_mul]
    rfl
  · have hh (i) : scale ≤ |v i| := by
      rw [h, abs_mul, abs_of_pos scale_pos]
      apply le_mul_of_one_le_left scale_pos.le
      have hz : k + 2*z i ≤ -1 ∨ 1 ≤ k + 2*z i := by omega
      have hz' : (k:ℝ) + 2*z i ≤ -1 ∨ 1 ≤ (k:ℝ) + 2*z i := by exact_mod_cast hz
      exact le_abs.mpr (hz'.symm.imp id (by intro h'; linarith))
    rw [taxi, Fin.sum_univ_three] at htaxi
    linarith [hh 0, hh 1, hh 2]

lemma wrap_interval (r : ℝ) :
    ∃ z : ℤ, -scale ≤ r + (2 * z) * scale ∧ r + (2 * z) * scale < scale := by
  let m := ⌊(r + scale) / (2*scale)⌋
  have s := scale_pos
  have hp : 0 < 2 * scale := by positivity
  have hl : (m:ℝ) * (2*scale) ≤ r + scale := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hu : r + scale < ((m:ℝ)+1) * (2*scale) :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨-m, ?_⟩
  push_cast
  constructor <;> linarith

lemma bcc_cover (x : E3) : ∃ v ∈ lattice bcc, x + v ∈ cell scale (3*scale/2) := by
  choose z hz using fun i => wrap_interval (x i)
  let u : E3 := WithLp.toLp 2 fun i => (2 * (z i:ℝ)) * scale
  have hu : u ∈ lattice bcc := coset_mem 0 z (by intro i; simp [u])
  let y := x + u
  have hy (i) : -scale ≤ y i ∧ y i < scale := hz i
  by_cases h : taxi y ≤ 3*scale/2
  · exact ⟨u,hu,h,hy⟩
  let w : E3 := WithLp.toLp 2 fun i => if y i < 0 then scale else -scale
  have hw : w ∈ lattice bcc := by
    apply coset_mem (-1) (fun i => if y i < 0 then 1 else 0)
    intro i
    by_cases he : y i < 0
    · simp [w, he]
      ring
    · simp [w, he]
  refine ⟨u+w, (lattice bcc).add_mem hu hw, ?_⟩
  rw [← add_assoc]
  have hh (i) : -scale ≤ (y+w) i ∧ (y+w) i < scale ∧
      |(y+w) i| = scale - |y i| := by
    have ⟨hlo,hhi⟩ := hy i
    have := scale_pos
    change -scale ≤ y i + (if y i < 0 then scale else -scale) ∧
      y i + (if y i < 0 then scale else -scale) < scale ∧
      |y i + (if y i < 0 then scale else -scale)| = _
    by_cases he : y i < 0
    · rw [if_pos he, abs_of_neg he, abs_of_nonneg (by linarith : 0 ≤ y i + scale)]
      constructor
      · linarith
      · constructor <;> linarith
    · rw [if_neg he, abs_of_nonneg (le_of_not_gt he),
        abs_of_neg (by linarith : y i + -scale < 0)]
      constructor
      · linarith
      · constructor <;> linarith
  refine ⟨?_, fun i => ⟨(hh i).1, (hh i).2.1⟩⟩
  change taxi (y+w) ≤ _
  simp only [taxi, Fin.sum_univ_three] at h ⊢
  linarith [(hh 0).2.2,(hh 1).2.2,(hh 2).2.2]

-- Pairing each two opposite caps by translation.

def plusCap (a b : ℝ) (i : Fin 3) : Set E3 := oct b ∩ {x | a ≤ x i}
def minusCap (a b : ℝ) (i : Fin 3) : Set E3 := oct b ∩ {x | x i < -a}
def caps (a b : ℝ) (i : Fin 3) := plusCap a b i ∪ minusCap a b i

lemma meas_plus (a b : ℝ) (i : Fin 3) : MeasurableSet (plusCap a b i) :=
  (oct_compact b).measurableSet.inter
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ i).measurable)
lemma meas_minus (a b : ℝ) (i : Fin 3) : MeasurableSet (minusCap a b i) :=
  (oct_compact b).measurableSet.inter
    (measurableSet_lt (PiLp.continuous_apply 2 _ i).measurable measurable_const)
lemma meas_caps (a b : ℝ) (i : Fin 3) : MeasurableSet (caps a b i) :=
  (meas_plus a b i).union (meas_minus a b i)

lemma taxi_shift (x : E3) (i : Fin 3) (s : ℝ) :
    taxi (x + EuclideanSpace.single i s) =
      taxi x - |x i| + |x i + s| := by
  unfold taxi
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => |x j|) (Finset.mem_univ i)]
  have eq : ∑ j ∈ Finset.univ.erase i, |(x + EuclideanSpace.single i s) j| =
      ∑ j ∈ Finset.univ.erase i, |x j| := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp [h]
  rw [eq]
  simp

lemma cap_vol {a b : ℝ} (ha : 0 < a) (i : Fin 3) :
    volume.real (caps a b i) = volume.real (oct (b-a)) := by
  let S : Set E3 := {x | 0 ≤ x i}
  have hs : MeasurableSet S := measurableSet_le measurable_const
    (PiLp.continuous_apply 2 _ i).measurable
  have plus : plusCap a b i = (fun x => x + EuclideanSpace.single i (-a)) ⁻¹'
      (oct (b-a) ∩ S) := by
    ext x
    simp only [plusCap, oct, S, mem_inter_iff, mem_preimage, mem_ofPred,
      taxi_shift, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, if_true]
    constructor
    · rintro ⟨ht,h⟩
      rw [abs_of_pos (by linarith : 0 < x i), abs_of_nonneg (by linarith : 0 ≤ x i + -a)]
      constructor <;> linarith
    · rintro ⟨ht,h⟩
      rw [abs_of_pos (by linarith : 0 < x i), abs_of_nonneg h] at ht
      constructor <;> linarith
  have minus : minusCap a b i = (fun x => x + EuclideanSpace.single i a) ⁻¹'
      (oct (b-a) \ S) := by
    ext x
    simp only [minusCap, oct, S, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_ofPred,
      taxi_shift, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, if_true, not_le]
    constructor
    · rintro ⟨ht,h⟩
      rw [abs_of_neg (by linarith : x i < 0), abs_of_neg (by linarith : x i + a < 0)]
      constructor <;> linarith
    · rintro ⟨ht,h⟩
      rw [abs_of_neg (by linarith : x i < 0), abs_of_neg h] at ht
      constructor <;> linarith
  have he : Disjoint (plusCap a b i) (minusCap a b i) := by
    rw [Set.disjoint_left]
    intro x hp hm
    have hp' : a ≤ x i := hp.2
    have hm' : x i < -a := hm.2
    linarith
  have hfin : volume (oct b) ≠ ∞ := (oct_compact b).measure_lt_top.ne
  rw [caps, measureReal_union he (meas_minus _ _ _)
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)), plus, minus]
  simp only [measureReal_def, measure_preimage_add_right]
  exact measureReal_inter_add_sdiff hs (oct_compact _).measure_lt_top.ne

-- Volume of a cut octahedron and nullity of the outer shell.

lemma cap_subset (a b : ℝ) (i : Fin 3) : caps a b i ⊆ oct b := by
  exact union_subset inter_subset_left inter_subset_left

lemma outside_lbound {a b : ℝ} {i : Fin 3} {x : E3} (hx : x ∈ caps a b i) :
    a ≤ |x i| := by
  rcases hx with h | h
  · exact le_trans h.2 (le_abs_self _)
  · exact le_trans (le_neg.mpr (le_of_lt h.2)) (neg_le_abs _)

lemma caps_disjoint {a b : ℝ} (h : b < 2*a) :
    Pairwise (Function.onFun Disjoint (caps a b)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have ht : taxi x ≤ b := cap_subset _ _ _ hi
  have hl : |x i| + |x j| ≤ taxi x := by
    have : ({i,j} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => |x k|) this
      (fun k _ _ => abs_nonneg _)
    simpa [taxi, hij] using hh
  linarith [outside_lbound hi, outside_lbound hj]

lemma cell_volume {a b : ℝ} (ha : 0 < a) (hb : a < b) (h : b < 2*a) :
    volume.real (cell a b) = (b^3 - 3 * (b-a)^3) * volume.real (oct 1) := by
  have eq : cell a b = oct b \ ⋃ i, caps a b i := by
    ext x
    constructor
    · rintro ⟨ht,hx⟩
      refine ⟨ht, ?_⟩
      intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      rcases hi with h1 | h2
      · exact (hx i).2.not_ge h1.2
      · exact (hx i).1.not_gt h2.2
    · rintro ⟨ht,hx⟩
      refine ⟨ht, fun i => ⟨?_,?_⟩⟩
      · exact le_of_not_gt fun hl => hx (mem_iUnion.mpr ⟨i,Or.inr ⟨ht,hl⟩⟩)
      · exact lt_of_not_ge fun hu => hx (mem_iUnion.mpr ⟨i,Or.inl ⟨ht,hu⟩⟩)
  have hf : volume (oct b) ≠ ∞ := (oct_compact b).measure_lt_top.ne
  have hs : (⋃ i, caps a b i) ⊆ oct b := iUnion_subset (cap_subset _ _)
  have hfi (i : Fin 3) : volume (caps a b i) ≠ ∞ :=
    ne_top_of_le_ne_top hf (measure_mono (cap_subset _ _ _))
  rw [eq, measureReal_sdiff hs (MeasurableSet.iUnion (meas_caps a b)) hf,
    measureReal_iUnion_fintype (caps_disjoint h) (meas_caps a b) hfi,
    Fin.sum_univ_three, cap_vol ha, cap_vol ha, cap_vol ha,
    oct_volume (ha.trans hb), oct_volume (sub_pos.mpr hb)]
  ring

lemma shell_zero {b : ℝ} (hb : 0 < b) :
    volume {x : E3 | taxi x = b} = 0 := by
  let U := {x : E3 | taxi x < b}
  have hm : MeasurableSet U := measurableSet_lt taxi_cont.measurable measurable_const
  have hs : U ⊆ oct b := fun x hx => (show taxi x < b from hx).le
  have hf : volume (oct b) ≠ ∞ := (oct_compact b).measure_lt_top.ne
  have hu : volume U ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono hs)
  have hl : volume.real (oct b) ≤ volume.real U := by
    rw [oct_volume hb]
    have ht : Tendsto (fun r : ℝ => r^3 * volume.real (oct 1)) (𝓝[<] b)
        (𝓝 (b^3 * volume.real (oct 1))) :=
      (by fun_prop : Continuous (fun r : ℝ => r^3 * volume.real (oct 1))).continuousAt
        |>.continuousWithinAt
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hb] with t ht'
    rw [← oct_volume ht'.1]
    exact measureReal_mono (fun _ hx => lt_of_le_of_lt hx ht'.2) hu
  have he : {x : E3 | taxi x = b} = oct b \ U := by
    ext x
    change taxi x = b ↔ taxi x ≤ b ∧ ¬ taxi x < b
    rw [not_lt, le_antisymm_iff]
  rw [he]
  have hm' : volume.real (oct b \ U) = 0 := by
    rw [measureReal_sdiff hs hm hf]
    exact sub_eq_zero.mpr (le_antisymm hl (measureReal_mono hs hf))
  exact (ENNReal.toReal_eq_zero_iff _).mp hm' |>.resolve_right
    (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))

-- A genuine fundamental domain. Its covolume also determines the octahedron volume.

def reference := cell scale (3*scale/2)

lemma isolated {x y : E3} (hx : x ∈ reference) (hy : y ∈ reference)
    (hv : x-y ∈ lattice bcc) (h : taxi x ≠ 3*scale/2) : x = y := by
  apply sub_eq_zero.mp
  apply bcc_distance hv
  · intro i
    have ⟨h₁,h₂⟩ := hx.2 i
    have ⟨h₃,h₄⟩ := hy.2 i
    change |x i - y i| < 2 * scale
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · rw [sub_eq_add_neg]
    apply lt_of_le_of_lt (taxi_add _ _)
    rw [taxi_neg]
    have h₁ := lt_of_le_of_ne hx.1 h
    linarith [hy.1]

lemma fundamental : IsAddFundamentalDomain (lattice bcc) reference volume := by
  refine ⟨(cell_measurable _ _).nullMeasurableSet, ?_, ?_⟩
  · refine Eventually.of_forall fun x => ?_
    obtain ⟨v,hv,hw⟩ := bcc_cover x
    exact ⟨⟨v,hv⟩, by change v + x ∈ reference; rw [add_comm]; exact hw⟩
  · intro v w hne
    change volume ((v +ᵥ reference) ∩ (w +ᵥ reference)) = 0
    let bad := {x : E3 | taxi x = 3*scale/2}
    have hzero : volume ((v : E3) +ᵥ bad) = 0 := by
      rw [measure_vadd]
      exact shell_zero (by have := scale_pos; positivity)
    refine measure_mono_null ?_ hzero
    intro z hz
    obtain ⟨x,hx,hx'⟩ := mem_vadd_set.mp hz.1
    obtain ⟨y,hy,hy'⟩ := mem_vadd_set.mp hz.2
    change (v:E3) + x = z at hx'
    change (w:E3) + y = z at hy'
    refine mem_vadd_set.mpr ⟨x,?_,hx'⟩
    change taxi x = 3*scale/2
    by_contra hn
    have hdiff : x-y = (w:E3) - (v:E3) := by
      rw [sub_eq_sub_iff_add_eq_add]
      calc
        x + (v:E3) = z := by rw [add_comm]; exact hx'
        _ = (w:E3) + y := hy'.symm
    have hxyeq := isolated hx hy (by rw [hdiff]; exact (lattice bcc).sub_mem w.2 v.2) hn
    rw [hxyeq] at hx'
    exact hne (Subtype.ext (add_right_cancel (hx'.trans hy'.symm)))

lemma ref_vol : volume reference = 1 := by
  have hne : det bcc ≠ 0 := abs_pos.mp (by rw [bcc_unit]; norm_num)
  rw [domain_volume hne fundamental, bcc_unit, ENNReal.ofReal_one]

lemma unit_oct : volume.real (oct 1) = 4 / 3 := by
  have ha := scale_pos
  have hv : volume.real (cell scale (3*scale/2)) = 1 := by
    change volume.real reference = _
    simp [measureReal_def, ref_vol]
  rw [cell_volume ha (by linarith) (by linarith)] at hv
  have h : (3 * scale / 2)^3 - 3 * (3 * scale / 2 - scale)^3 = 3/4 := by
    nlinarith [scale_cube]
  rw [h] at hv
  linarith

-- Cubic expansion of the integrated Jacobian of a deformation.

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
  (hc.continuousOn.integrableOn_compact (oct_compact (3*scale/2))).mono_set
    (fun _ hx => hx.1)

lemma integrated {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) :
    ∃ p q : ℝ, ∀ t : ℝ,
      (∫ x in reference, (lin φ t x).det) =
      1 + t * (∫ x in reference, divergence φ x) + t^2 * p + t^3 * q := by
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
  simp [measureReal_def, ref_vol]

-- Comparing image volume to the volume of the displaced supporting planes.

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
    perturb φ t '' reference ⊆ cell (scale + t) (3*scale/2 + Real.sqrt 3 * t) := by
  rintro _ ⟨x, hx, rfl⟩
  have small : ‖t • φ x‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (hb x)
  constructor
  · exact (taxi_add x (t • φ x)).trans (add_le_add hx.1
      ((taxi_le _).trans (mul_le_mul_of_nonneg_left small (Real.sqrt_nonneg _))))
  · intro i
    have h := (PiLp.norm_apply_le (t • φ x) i).trans small
    rw [Real.norm_eq_abs, abs_le] at h
    change -(scale+t) ≤ x i + (t • φ x) i ∧ x i + (t • φ x) i < scale+t
    obtain ⟨hl, hr⟩ := hx.2 i
    constructor <;> linarith

lemma perturb_volume {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) (hb : ∀ x, ‖φ x‖ ≤ 1)
    {M : NNReal} (lip : LipschitzWith M φ) {t : ℝ} (ht : 0 < t) (hm : t*M < 1) :
    (∫ x in reference, (lin φ t x).det) ≤
      volume.real (cell (scale + t) (3*scale/2 + Real.sqrt 3 * t)) := by
  have key := integral_image_eq_integral_abs_det_fderiv_smul
    (s := reference) (f := perturb φ t) (f' := lin φ t) volume (cell_measurable _ _)
    (fun x _ => (lin_deriv hf t x).hasFDerivWithinAt) (perturb_one lip ht hm).injOn
    (fun _ => (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at key
  refine le_trans ?_ (measureReal_mono (perturb_bound hb ht) (cell_finite _ _))
  rw [key]
  exact integral_mono (int_ref (lin_cont hf t)) (int_ref (lin_cont hf t).abs)
    (fun _ => le_abs_self _)

-- Passing to the right derivative and then to the perimeter supremum.

noncomputable def surface : ℝ := 3 * (1 + 2 * Real.sqrt 3) * scale^2

noncomputable def fat (t : ℝ) : ℝ :=
  ((3*scale/2 + Real.sqrt 3 * t)^3 -
    3 * (3*scale/2 + Real.sqrt 3 * t - (scale + t))^3) * (4/3)

lemma fat_zero : fat 0 = 1 := by
  unfold fat
  linear_combination 4 * scale_cube

lemma fat_slope : HasDerivAt fat surface 0 := by
  have ha := (hasDerivAt_id' (0:ℝ)).const_add scale
  have hb := ((hasDerivAt_id' (0:ℝ)).const_mul (Real.sqrt 3)).const_add (3*scale/2)
  apply (((hb.pow 3).sub (((hb.sub ha).pow 3).const_mul 3)).mul_const (4/3)).congr_deriv
  unfold surface
  norm_num
  ring

lemma signed_slope (A p q : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + t*A + t^2*p + t^3*q) A 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  apply ((((h.mul_const A).const_add 1).add ((h.pow 2).mul_const p)).add
    ((h.pow 3).mul_const q)).congr_deriv
  norm_num

lemma fat_vol {t : ℝ} (ht : 0 < t) :
    volume.real (cell (scale + t) (3*scale/2 + Real.sqrt 3 * t)) = fat t := by
  have h1 : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h2 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [cell_volume (add_pos scale_pos ht) (by nlinarith [scale_pos]) (by nlinarith [scale_pos]),
    unit_oct]
  rfl

lemma variation {φ : E3 → E3} (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x in reference, divergence φ x) ≤ surface := by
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
  rw [he, fat_vol ht] at h
  simp only [zero_add, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), fat_zero, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (inv_pos.mpr ht).le

lemma reference_perimeter : perimeter reference ≤ ENNReal.ofReal surface := by
  refine iSup_le fun φ => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
  exact variation h.1 h.2.1 h.2.2

lemma surface_lt : surface < 16 / 3 := by
  have h : scale < 63 / 100 := by
    apply (pow_lt_pow_iff_left₀ scale_pos.le (by norm_num : (0:ℝ) ≤ 63 / 100)
      (by decide : 3 ≠ 0)).mp
    rw [scale_cube]
    norm_num
  have h' : Real.sqrt 3 < 26 / 15 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  unfold surface
  calc
    _ ≤ 3 * (1 + 2 * (26/15)) * ((63/100:ℝ)^2) := by
      have := scale_pos
      gcongr
    _ < 16/3 := by norm_num

lemma upper : leastArea bcc ≤ ENNReal.ofReal surface :=
  iInf_le_of_le reference (iInf_le_of_le fundamental reference_perimeter)

lemma solution : H1 := upper.trans (ENNReal.ofReal_le_ofReal surface_lt.le)

end FoamCap

theorem OMA.solution : OMA.R_one_cell_foam_body_centred_cubic_optimal_R1.H1 := FoamCap.solution
