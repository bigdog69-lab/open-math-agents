import OMAReductions.R_regular_octahedra_densest_packing_18_19_R1

-- Reduction by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Statement contributed by @nlhoahiep. Parent reduction by @derek1403.
-- Sources for the question https://arxiv.org/abs/1008.2830 and https://arxiv.org/abs/1008.2398.

/- Finite codes for the translative packing bound.

A box [0,n]^3 of integer centres at pairwise taxicab distances at least
2m can be repeated with period n+2m in all directions. The target count
38 m^3 |C| ≤ 27 (n+2m)^3 is exactly the density bound for this periodic
packing. Here we prove sufficiency even for arbitrary sets of translates.

We scale by m+2 and take floors. The three errors cost at most 3, leaving
separation at least 2m. Averaging cube counts bounds the covered volume in
a ball without a fixed shape loss. We first let the ball radius tend to
infinity and then let m tend to infinity. We need no periodicity or
measurability assumption on the family.

The split comes from trapezoidal integration of parallel diamond sections.
For one centre there are two sides to its profile. On one side, divided
at occupied levels, the excess per interval of length a is a^3/3.
The tangent bound 27 a^3 ≥ 9 m^2 a - 2 m^3 gives the desired excess when
there are on average at most six intervals across both sides. This is H1.
H2 asks for the finite count on those codes for which all three coordinate
directions exceed this threshold. The two hypotheses use only finite sets
and natural numbers. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_regular_octahedra_densest_packing_18_19

namespace OMA.R_regular_octahedra_densest_packing_18_19_R1_H1_R1

lemma unit_volume : volume octahedron = ENNReal.ofReal (4 / 3) := by
  let S := {p : Fin 3 → ℝ | |p 0| + |p 1| + |p 2| ≤ 1}
  have hs : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  change volume ((WithLp.ofLp : E3 → Fin 3 → ℝ) ⁻¹' S) = _
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hs.nullMeasurableSet]
  have h := volume_sum_rpow_le (Fin 3) (p := 1) le_rfl 1
  have h2 := Real.Gamma_nat_eq_factorial 1
  have h4 := Real.Gamma_nat_eq_factorial 3
  norm_num [Nat.factorial] at h2 h4
  norm_num [Fin.sum_univ_three, h2, h4] at h
  exact h

lemma translate_volume (x : E3) :
    volume ((fun p => p + x) '' octahedron) = ENNReal.ofReal (4 / 3) := by
  rw [show (fun p => p + x) '' octahedron =
      (fun p => p + (-x)) ⁻¹' octahedron by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [mem_preimage, add_neg_cancel_right] using hp
    · intro hz
      exact ⟨z + -x, hz, by simp⟩]
  rw [measure_preimage_add_right, unit_volume]

lemma strict_inside (x z : E3)
    (h : |z 0 - x 0| + |z 1 - x 1| + |z 2 - x 2| < 1) :
    z ∈ interior ((fun p => p + x) '' octahedron) := by
  let T := {y : E3 | |y 0 - x 0| + |y 1 - x 1| + |y 2 - x 2| < 1}
  have ht : IsOpen T := isOpen_lt (by fun_prop) continuous_const
  have hs : T ⊆ (fun p => p + x) '' octahedron := by
    intro y hy
    refine ⟨y - x, ?_, sub_add_cancel _ _⟩
    change |y 0 - x 0| + |y 1 - x 1| + |y 2 - x 2| < 1 at hy
    exact hy.le
  exact interior_maximal hs ht h

lemma apart (x y : E3) (hd : Disjoint (interior ((fun p => p + x) '' octahedron))
    (interior ((fun p => p + y) '' octahedron))) :
    (2 : ℝ) ≤ ∑ i, |x i - y i| := by
  by_contra! h
  rw [Fin.sum_univ_three] at h
  let z : E3 := WithLp.toLp 2 (fun i => (x i + y i) / 2)
  have hx (i : Fin 3) : |z i - x i| = |x i - y i| / 2 := by
    change |(x i + y i) / 2 - x i| = _
    rw [show (x i + y i) / 2 - x i = (y i - x i) / 2 by ring,
      abs_div, abs_sub_comm (y i)]
    norm_num
  have hy (i : Fin 3) : |z i - y i| = |x i - y i| / 2 := by
    change |(x i + y i) / 2 - y i| = _
    rw [show (x i + y i) / 2 - y i = (x i - y i) / 2 by ring, abs_div]
    norm_num
  exact disjoint_left.mp hd (strict_inside x z (by simp only [hx]; linarith))
    (strict_inside y z (by simp only [hy]; linarith))

lemma norm_le_sum (x : E3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]⟩

lemma cube_volume (x : E3) (L : ℝ) (hL : 0 ≤ L) :
    volume {y : E3 | ∀ i, |y i - x i| ≤ L} = ENNReal.ofReal ((2 * L) ^ 3) := by
  let a : Fin 3 → ℝ := fun i => x i - L
  let b : Fin 3 → ℝ := fun i => x i + L
  have he : {y : E3 | ∀ i, |y i - x i| ≤ L} =
      (WithLp.ofLp : E3 → Fin 3 → ℝ) ⁻¹' Icc a b := by
    ext y
    change (∀ i, |y i - x i| ≤ L) ↔ ((∀ i, x i - L ≤ y i) ∧ (∀ i, y i ≤ x i + L))
    constructor
    · intro h
      constructor <;> intro i <;> linarith [(abs_le.mp (h i)).1, (abs_le.mp (h i)).2]
    · rintro ⟨h, k⟩ i
      exact abs_le.mpr ⟨by linarith [h i], by linarith [k i]⟩
  rw [he, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have hd (i : Fin 3) : b i - a i = 2 * L := by dsimp [b, a]; ring
  simp [hd, ENNReal.ofReal_pow (show 0 ≤ 2 * L by positivity)]

lemma grid_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    simp only [Nat.dist, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    simp only [Nat.dist, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

lemma grid_cost (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ (Nat.dist ⌊a⌋₊ ⌊b⌋₊ : ℝ) + 1 := by
  rw [grid_dist]
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs ((⌊a⌋₊ : ℝ) - ⌊b⌋₊), Nat.floor_le ha, Nat.lt_floor_add_one b]
  · linarith [le_abs_self ((⌊a⌋₊ : ℝ) - ⌊b⌋₊), Nat.floor_le hb, Nat.lt_floor_add_one a]

/-- Increasing the scale by two absorbs all three coordinate rounding errors. -/
lemma grid_map (S : Set E3) (z : E3) (m : ℕ) (hm : 0 < m)
    (hb : ∀ x ∈ S, ∀ i, |x i - z i| ≤ (m : ℝ))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (2 : ℝ) ≤ ∑ i, |x i - y i|) :
    ∃ f : E3 → Fin 3 → ℕ, InjOn f S ∧ (∀ x ∈ S, ∀ i, f x i ≤ 2 * m * (m + 2)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * m ≤ ∑ i, Nat.dist (f x i) (f y i) := by
  let g : E3 → Fin 3 → ℝ := fun x i => ((m : ℝ) + 2) * (x i - z i + m)
  let f : E3 → Fin 3 → ℕ := fun x i => ⌊g x i⌋₊
  have h0 (x : E3) (hx : x ∈ S) (i : Fin 3) : 0 ≤ g x i :=
    mul_nonneg (by positivity) (by linarith [(abs_le.mp (hb x hx i)).1])
  have hl (x : E3) (hx : x ∈ S) (y : E3) (hy : y ∈ S) (hne : x ≠ y) :
      2 * m ≤ ∑ i, Nat.dist (f x i) (f y i) := by
    have hi (i : Fin 3) :
        ((m : ℝ) + 2) * |x i - y i| ≤ (Nat.dist (f x i) (f y i) : ℝ) + 1 := by
      have h := grid_cost (g x i) (g y i) (h0 x hx i) (h0 y hy i)
      rw [show g x i - g y i = ((m : ℝ) + 2) * (x i - y i) by dsimp [g]; ring,
        abs_mul, abs_of_pos (show 0 < (m : ℝ) + 2 by positivity)] at h
      exact h
    have hsep := mul_le_mul_of_nonneg_left (hs x hx y hy hne)
      (show 0 ≤ (m : ℝ) + 2 by positivity)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one] at hh
    have : 2 * (m : ℝ) ≤ ∑ i, (Nat.dist (f x i) (f y i) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨f, ?_, ?_, hl⟩
  · intro x hx y hy he
    by_contra h
    have hl' := hl x hx y hy h
    simp only [he, Nat.dist_self, Finset.sum_const_zero] at hl'
    omega
  · intro x hx i
    apply Nat.floor_le_of_le
    push_cast
    have hu := (abs_le.mp (hb x hx i)).2
    dsimp [g]
    nlinarith [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ m + 2 by positivity)]

lemma local_finite (S : Set E3) (R : ℝ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (2 : ℝ) ≤ ∑ i, |x i - y i|) :
    (S ∩ Metric.closedBall (0 : E3) R).Finite := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max R 0)
  have hp : 0 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hm)
  obtain ⟨f, hi, hf, _⟩ := grid_map (S ∩ Metric.closedBall (0 : E3) R) 0 m hp
    (by
      intro x hx i
      have h := hx.2
      rw [Metric.mem_closedBall, dist_zero_right] at h
      have h' := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at h'
      simpa using h'.trans (h.trans ((le_max_left _ _).trans hm.le)))
    (fun x hx y hy => hs x hx.1 y hy.1)
  apply Set.Finite.of_finite_image (f := f) _ hi
  apply (finite_Iic (fun _ : Fin 3 => 2 * m * (m + 2))).subset
  rintro _ ⟨x, hx, rfl⟩
  exact hf x hx

/-- On some axis each centre sees, on average, at most five occupied
    levels strictly less than one radius away, including its own. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (C : Finset (Fin 3 → ℕ)), 0 < m →
    (∀ x ∈ C, ∀ i, x i ≤ n) →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * m ≤ ∑ i, Nat.dist (x i) (y i)) →
    (∃ i : Fin 3, (∑ x ∈ C, ((C.image (fun y => y i)).filter
      (fun h => Nat.dist h (x i) < m)).card) ≤ 5 * C.card) →
    38 * m ^ 3 * C.card ≤ 27 * (n + 2 * m) ^ 3

/-- The complementary codes have more than five such levels on average
    on each of the three axes. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (C : Finset (Fin 3 → ℕ)), 0 < m →
    (∀ x ∈ C, ∀ i, x i ≤ n) →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * m ≤ ∑ i, Nat.dist (x i) (y i)) →
    (∀ i : Fin 3, 5 * C.card < ∑ x ∈ C, ((C.image (fun y => y i)).filter
      (fun h => Nat.dist h (x i) < m)).card) →
    38 * m ^ 3 * C.card ≤ 27 * (n + 2 * m) ^ 3

lemma whole_grid (h1 : H1) (h2 : H2) :
  ∀ (m n : ℕ) (C : Finset (Fin 3 → ℕ)), 0 < m →
    (∀ x ∈ C, ∀ i, x i ≤ n) →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * m ≤ ∑ i, Nat.dist (x i) (y i)) →
    38 * m ^ 3 * C.card ≤ 27 * (n + 2 * m) ^ 3 := by
  intro m n C hm hb hs
  by_cases h : ∃ i : Fin 3, (∑ x ∈ C, ((C.image (fun y => y i)).filter
      (fun h => Nat.dist h (x i) < m)).card) ≤ 5 * C.card
  · exact h1 m n C hm hb hs h
  · push Not at h
    exact h2 m n C hm hb hs h

/-- A finite box estimate with an additive boundary cost independent of m. -/
lemma box_count (h1 : H1) (h2 : H2) (S : Finset E3) (z : E3)
    (m : ℕ) (hm : 0 < m) (hb : ∀ x ∈ S, ∀ i, |x i - z i| ≤ (m : ℝ))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (2 : ℝ) ≤ ∑ i, |x i - y i|) :
    (S.card : ℝ) * (4 / 3) ≤ 18 / 19 * (2 * ((m : ℝ) + 3)) ^ 3 := by
  obtain ⟨f, hi, hf, hd⟩ := grid_map (S : Set E3) z m hm hb hs
  have h := whole_grid h1 h2 m (2 * m * (m + 2)) (S.image f) hm
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hf x hx)
    (by
      intro p hp q hq hpq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      exact hd x hx y hy (fun he => hpq (congrArg f he)))
  rw [Finset.card_image_of_injOn hi] at h
  have h' : 38 * (m : ℝ) ^ 3 * S.card ≤ 27 * (2 * m * (m + 2) + 2 * (m : ℝ)) ^ 3 := by
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) ^ 3 by positivity)
  linarith only [h']

/-- Integrate the number of centres in a moving cube. A point in a cube
    around a centre of norm at most R+1 lies inside the larger ball. -/
lemma average_count (h1 : H1) (h2 : H2) (C : Finset E3) (R : ℝ)
    (m : ℕ) (hm : 0 < m) (hc : ∀ x ∈ C, ‖x‖ ≤ R + 1)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (2 : ℝ) ≤ ∑ i, |x i - y i|) :
    (C.card : ℝ) * (4 / 3) * (2 * (m : ℝ)) ^ 3 ≤
      18 / 19 * (2 * ((m : ℝ) + 3)) ^ 3 *
      volume.real (Metric.ball (0 : E3) (R + 2 + 3 * m)) := by
  classical
  let A (x : E3) := {t : E3 | ∀ i, |t i - x i| ≤ (m : ℝ)}
  let B := Metric.ball (0 : E3) (R + 2 + 3 * m)
  let d : ℝ := 18 / 19 * (2 * ((m : ℝ) + 3)) ^ 3
  have hb : MeasurableSet B := measurableSet_ball
  have ha (x : E3) : MeasurableSet (A x) := by
    change MeasurableSet {t : E3 | ∀ i, |t i - x i| ≤ (m : ℝ)}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (isClosed_le (by fun_prop) continuous_const).measurableSet)
  have hv (x : E3) : volume (A x) = ENNReal.ofReal ((2 * (m : ℝ)) ^ 3) :=
    cube_volume x m (by positivity)
  have hn (x : E3) : volume (A x) ≠ ∞ := by rw [hv]; exact ENNReal.ofReal_ne_top
  have hi (x : E3) (_ : x ∈ C) :
      Integrable ((A x).indicator (fun _ => (4 / 3 : ℝ))) volume :=
    (integrable_indicator_iff (ha x)).mpr (integrableOn_const (hn x))
  have hj : Integrable (B.indicator (fun _ => d)) volume :=
    (integrable_indicator_iff hb).mpr (integrableOn_const measure_ball_ne_top)
  have hsub (x : E3) (hx : x ∈ C) : A x ⊆ B := by
    intro t ht
    have hk : ‖t - x‖ ≤ 3 * (m : ℝ) := by
      have k := norm_le_sum (t - x)
      change ‖t - x‖ ≤ |t 0 - x 0| + |t 1 - x 1| + |t 2 - x 2| at k
      linarith [ht 0, ht 1, ht 2]
    change t ∈ Metric.ball (0 : E3) (R + 2 + 3 * m)
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hc x hx, norm_le_norm_sub_add t x]
  have count (t : E3) :
      ∑ x ∈ C, (A x).indicator (fun _ => (4 / 3 : ℝ)) t ≤ B.indicator (fun _ => d) t := by
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht]
      let F := C.filter (fun x => t ∈ A x)
      have hf (x : E3) (hx : x ∈ F) := Finset.mem_filter.mp hx
      have hct := box_count h1 h2 F t m hm
        (by
          intro x hx i
          rw [abs_sub_comm]
          exact (hf x hx).2 i)
        (fun x hx y hy => hs x (hf x hx).1 y (hf y hy).1)
      have he : ∑ x ∈ C, (A x).indicator (fun _ => (4 / 3 : ℝ)) t =
          ∑ _x ∈ F, (4 / 3 : ℝ) := by
        dsimp only [F]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun x _ => by
          by_cases h : t ∈ A x <;> simp [h])
      rw [he, Finset.sum_const, nsmul_eq_mul]
      exact hct
    · rw [indicator_of_notMem ht]
      exact le_of_eq (Finset.sum_eq_zero fun x hx =>
        indicator_of_notMem (fun hx' => ht (hsub x hx hx')) _)
  have hi' := integral_mono (integrable_finsetSum C hi) hj count
  rw [integral_finsetSum C hi, integral_indicator_const d hb] at hi'
  have hi0 (x : E3) : (∫ t, (A x).indicator (fun _ => (4 / 3 : ℝ)) t) =
      (2 * (m : ℝ)) ^ 3 * (4 / 3) := by
    rw [integral_indicator_const _ (ha x), measureReal_def, hv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [hi0, Finset.sum_const, nsmul_eq_mul, smul_eq_mul] at hi'
  change _ ≤ d * volume.real B
  linarith only [hi']

lemma cover_volume (F : Set (E3 ≃ᵢ E3)) (ht : ∀ f ∈ F, ∀ p : E3, f p = p + f 0)
    (C : Finset E3) (R : ℝ) (hc : ∀ f ∈ F, ‖f 0‖ ≤ R + 1 → f 0 ∈ C) :
    volume.real (Metric.ball (0 : E3) R ∩ ⋃ f ∈ F, f '' octahedron) ≤
      (C.card : ℝ) * (4 / 3) := by
  classical
  let body : E3 → Set E3 := fun x => (fun p => p + x) '' octahedron
  have hu : Metric.ball (0 : E3) R ∩ (⋃ f ∈ F, f '' octahedron) ⊆ ⋃ x ∈ C, body x := by
    rintro z ⟨hz, hunion⟩
    obtain ⟨f, hf, p, hp, rfl⟩ := mem_iUnion₂.mp hunion
    rw [Metric.mem_ball, dist_zero_right, ht f hf p] at hz
    have hn : ‖p‖ ≤ 1 := (norm_le_sum p).trans hp
    have hh : ‖f 0‖ ≤ R + 1 := by
      have hs := norm_sub_le (p + f 0) p
      rw [add_sub_cancel_left] at hs
      linarith
    exact mem_iUnion₂.mpr ⟨f 0, hc f hf hh, p, hp, (ht f hf p).symm⟩
  have hb (x : E3) : volume (body x) = ENNReal.ofReal (4 / 3) := translate_volume x
  have h := (measure_mono hu).trans (measure_biUnion_finset_le (μ := volume) C body)
  simp only [hb, Finset.sum_const, nsmul_eq_mul] at h
  rw [measureReal_def]
  refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  simp

lemma radius_limit (D L : ℝ) :
    Tendsto (fun R : ℝ => ENNReal.ofReal (D * (1 + L / R) ^ 3)) atTop
      (𝓝 (ENNReal.ofReal D)) := by
  have h : Tendsto (fun R : ℝ => L / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he := (tendsto_const_nhds (x := D)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).add h).pow 3)
  simpa only [add_zero, one_pow, mul_one] using ENNReal.tendsto_ofReal he

lemma ball_value (R : ℝ) (hr : 0 < R) :
    volume.real (Metric.ball (0 : E3) R) = R ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]

lemma density_bound (U : Set E3) (D L : ℝ) (hl : 0 ≤ L)
    (h : ∀ R : ℝ, 0 < R → volume.real (Metric.ball (0 : E3) R ∩ U) ≤
      D * volume.real (Metric.ball (0 : E3) (R + L))) :
    density U ≤ ENNReal.ofReal D := by
  unfold density
  rw [← (radius_limit D L).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
  have hc : 0 < volume.real (Metric.ball (0 : E3) R) := by
    rw [ball_value R hr]
    positivity
  have hx : volume.real (Metric.ball (0 : E3) R ∩ U) / volume.real (Metric.ball (0 : E3) R) ≤
      D * (1 + L / R) ^ 3 := by
    apply (div_le_iff₀ hc).mpr
    refine (h R hr).trans_eq ?_
    rw [ball_value R hr, ball_value _ (by positivity)]
    field_simp
  have hn : volume (Metric.ball (0 : E3) R ∩ U) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_ne_top
  have he := ENNReal.ofReal_le_ofReal hx
  rw [ENNReal.ofReal_div_of_pos hc, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal hn, ENNReal.ofReal_toReal measure_ball_ne_top] at he
  exact he

lemma at_scale (h1 : H1) (h2 : H2) (F : Set (E3 ≃ᵢ E3)) (hp : IsPacking F)
    (ht : ∀ f ∈ F, ∀ p : E3, f p = p + f 0) (m : ℕ) (hm : 0 < m) :
    density (⋃ f ∈ F, f '' octahedron) ≤
      ENNReal.ofReal (18 / 19 * (1 + 3 / (m : ℝ)) ^ 3) := by
  classical
  let S := (fun f : E3 ≃ᵢ E3 => f 0) '' F
  have hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (2 : ℝ) ≤ ∑ i, |x i - y i| := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ h
    have hd := hp f hf g hg (by rintro rfl; exact h rfl)
    rw [show (f : E3 → E3) = (fun p => p + f 0) from funext (ht f hf),
        show (g : E3 → E3) = (fun p => p + g 0) from funext (ht g hg)] at hd
    exact apart _ _ hd
  refine density_bound _ _ (2 + 3 * (m : ℝ)) (by positivity) ?_
  intro R _hr
  let hfin := local_finite S (R + 1) hs
  let C := hfin.toFinset
  have hh (x : E3) (hx : x ∈ C) : x ∈ S ∧ ‖x‖ ≤ R + 1 := by
    simpa only [C, Set.Finite.mem_toFinset, mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right] using hx
  have hvol := cover_volume F ht C R (by
    intro f hf h
    exact hfin.mem_toFinset.mpr ⟨⟨f, hf, rfl⟩, by simpa [Metric.mem_closedBall] using h⟩)
  have hcount := average_count h1 h2 C R m hm (fun x hx => (hh x hx).2)
    (fun x hx y hy => hs x (hh x hx).1 y (hh y hy).1)
  refine hvol.trans ?_
  rw [← add_assoc R]
  apply le_of_mul_le_mul_right _ (show 0 < (2 * (m : ℝ)) ^ 3 by positivity)
  refine hcount.trans_eq ?_
  field_simp

theorem main : H1 → H2 → OMA.R_regular_octahedra_densest_packing_18_19_R1.H1 := by
  intro h1 h2 F hp ht
  have h (f : E3 ≃ᵢ E3) (hf : f ∈ F) (p : E3) : f p = p + f 0 := by
    obtain ⟨v, hv⟩ := ht f hf
    rw [hv p, hv 0, zero_add]
  have lim := (radius_limit (18 / 19) 3).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact at_scale h1 h2 F hp h m hm

end OMA.R_regular_octahedra_densest_packing_18_19_R1_H1_R1
