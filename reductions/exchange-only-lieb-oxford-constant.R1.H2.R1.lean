import OMAReductions.R_exchange_only_lieb_oxford_constant_R1

-- Credit: @bigdog69-lab with Codex (GPT-6).
-- Finite comparison after Y. Li, arXiv:2612.19596, section IV.
-- The lattice reduction and the scalar-test framework are due to
-- @Katsurado, lefttosolve2/open-math-agents #397110.
-- We also adapt its sum manipulations for the nonnegative factorization.
-- This is a reduction of the finite comparison only. The rank-two
-- estimate is due to Li. The remaining steps concern one projection
-- and the positive kernel with its diagonal restored.

/- Guide
  1. For a nonnegative Gram decomposition of the squared overlaps,
     interpolate the row sums and the diagonal to pay the mass cost.
  2. The two-electron argument uses the two complementary tests of Li.
     The nonlinear estimate here is proved by polynomial majorants.
  3. Replicate sites, then recover the diagonal of the soft Coulomb
     kernel. Prove its positivity using conditionally negative distance.
  4. Split each matrix into equal-trace pure states by Fourier signs.
     A refined lattice realizes the same splitting without collisions.
     Their Gram matrix is a projection with small diagonal entries.
  5. In rank three, test cubic powers of the directional intensities.
     Integrate exactly using two phase sums and two ten-node rules.
     The affine part recovers the exchange energy. Positivity controls
     the residual. The mixed seventh moment bounds the cost.
  6. H1 asks only about directions above the resulting threshold.
     H2 covers rank at least four. Both exclude the Gram case above.
 -/

namespace OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1

open OMA.S_exchange_only_lieb_oxford_constant
open OMA.R_exchange_only_lieb_oxford_constant_R1
open scoped ComplexOrder

/- A nonnegative Gram factorization of the *overlaps* suffices.
   Its columns need not have mass one. The missing power of their
   masses is recovered by interpolating row sums with the diagonal. -/

lemma homogeneous_test {ι : Type} (W : ι → ι → ℝ) (B : ℝ)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (S : Finset ι) (p : ι → ℝ) (hn : ∀ i ∈ S, 0 ≤ p i) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * (p i * p j)) ≤
      B * ∑ i ∈ S, (∑ j ∈ S, p j) ^ (2 / 3 : ℝ) * p i ^ (4 / 3 : ℝ) := by
  let a := ∑ i ∈ S, p i
  have ha : 0 ≤ a := Finset.sum_nonneg hn
  rcases ha.eq_or_lt with h | h
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h.symm
    have hl : (∑ i ∈ S, ∑ j ∈ S, W i j * (p i * p j)) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hz i hi]
    rw [hl, ← Finset.mul_sum]
    change 0 ≤ B * (a ^ (2 / 3 : ℝ) * _)
    rw [← h, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), zero_mul, mul_zero]
  let q := fun i => p i / a
  have hq (i) (hi : i ∈ S) : 0 ≤ q i := div_nonneg (hn i hi) ha
  have hs : (∑ i ∈ S, q i) = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self h.ne'
  have he (i) : p i = a * q i := (mul_div_cancel₀ _ h.ne').symm
  calc
    _ = a ^ 2 * (∑ i ∈ S, ∑ j ∈ S, W i j * (q i * q j)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [he i, he j]
      ring
    _ ≤ a ^ 2 * (B * ∑ i ∈ S, q i ^ (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (ht S q hq hs) (sq_nonneg _)
    _ = _ := by
      rw [mul_left_comm, Finset.mul_sum]
      refine congrArg (B * ·) (Finset.sum_congr rfl fun i hi => ?_)
      change a ^ 2 * q i ^ (4 / 3 : ℝ) = a ^ (2 / 3 : ℝ) * p i ^ (4 / 3 : ℝ)
      rw [he i, Real.mul_rpow ha (hq i hi), ← mul_assoc,
        ← Real.rpow_add h, show (2 / 3 + 4 / 3 : ℝ) = 2 by norm_num, Real.rpow_two]

lemma row_interpolation {κ : Type} [Fintype κ] (m b : κ → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, 0 ≤ b i)
    (ρ : ℝ) (hr : (∑ i, m i * b i) = ρ) (hs : (∑ i, b i ^ 2) ≤ ρ ^ 2) :
    (∑ i, m i ^ (2 / 3 : ℝ) * b i ^ (4 / 3 : ℝ)) ≤ ρ ^ (4 / 3 : ℝ) := by
  have hn (i) : 0 ≤ m i * b i := mul_nonneg (hm i) (hb i)
  have hρ : 0 ≤ ρ := hr ▸ Finset.sum_nonneg fun i _ => hn i
  let f := fun i => (m i * b i) ^ (2 / 3 : ℝ)
  let g := fun i => b i ^ (2 / 3 : ℝ)
  have hl := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := f) (g := g)
    (show Real.HolderConjugate (3 / 2) 3 by rw [Real.holderConjugate_iff]; norm_num)
    (fun i _ => Real.rpow_nonneg (hn i) _) (fun i _ => Real.rpow_nonneg (hb i) _)
  have ef (i) : f i ^ (3 / 2 : ℝ) = m i * b i := by
    unfold f
    rw [← Real.rpow_mul (hn i),
      show (2 / 3 * (3 / 2) : ℝ) = 1 by norm_num, Real.rpow_one]
  have eg (i) : g i ^ (3 : ℝ) = b i ^ 2 := by
    unfold g
    rw [← Real.rpow_mul (hb i), show (2 / 3 * 3 : ℝ) = 2 by norm_num, Real.rpow_two]
  simp only [ef, eg, hr] at hl
  calc
    _ = ∑ i, f i * g i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f g
      rw [Real.mul_rpow (hm i) (hb i), mul_assoc,
        ← Real.rpow_add_of_nonneg (hb i) (by norm_num) (by norm_num),
        show (2 / 3 + 2 / 3 : ℝ) = 4 / 3 by norm_num]
    _ ≤ _ := hl
    _ ≤ ρ ^ (1 / (3 / 2) : ℝ) * (ρ ^ 2) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hs (by norm_num)) (Real.rpow_nonneg hρ _)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hρ, ← Real.rpow_add_of_nonneg hρ (by norm_num) (by norm_num)]
      norm_num

lemma overlap_diagonal {ι : Type}
    {N : ℕ} (S : Finset ι) (A : ι → Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i ∈ S, (A i).PosSemidef) (hm : ∑ i ∈ S, A i = 1)
    (i : ι) (hi : i ∈ S) : (A i * A i).trace.re ≤ (A i).trace.re ^ 2 := by
  classical
  have hu : (1 - A i).PosSemidef := by
    rw [← hm, ← Finset.sum_erase_eq_sub hi]
    exact Matrix.posSemidef_sum _ fun j hj => ha j (Finset.mem_of_mem_erase hj)
  obtain ⟨q, hq, _, htr, hmul⟩ := commuting_weights ({i} : Finset ι) A
    (by simpa using ha i hi) (by simpa using hu) (by simp)
  have h := hmul i (by simp) i (by simp)
  rw [h, htr i (by simp)]
  simp only [← sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hq k i

lemma overlap_sum {ι : Type} {N : ℕ} (S : Finset ι) (A : ι → Matrix (Fin N) (Fin N) ℂ)
    (hm : ∑ i ∈ S, A i = 1) (i : ι) :
    ∑ j ∈ S, (A i * A j).trace.re = (A i).trace.re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hm, mul_one]

/-- Complete positivity of the overlap matrix, with no simultaneous
    diagonalization assumption. The number of factors is unrestricted. -/
lemma cp_comparison {ι : Type} (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    {N : ℕ} (S : Finset ι) (A : ι → Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i ∈ S, (A i).PosSemidef) (hm : ∑ i ∈ S, A i = 1)
    {κ : Type} [Fintype κ] (q : κ → ι → ℝ) (hq : ∀ k i, i ∈ S → 0 ≤ q k i)
    (hmul : ∀ i ∈ S, ∀ j ∈ S, (A i * A j).trace.re = ∑ k, q k i * q k j) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
      B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) := by
  let m := fun k => ∑ j ∈ S, q k j
  have hn (k) : 0 ≤ m k := Finset.sum_nonneg (hq k)
  have hr (i) (hi : i ∈ S) : ∑ k, m k * q k i = (A i).trace.re := by
    simp only [m, Finset.sum_mul]
    rw [Finset.sum_comm, ← overlap_sum S A hm i]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hmul i hi j hj]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hs (i) (hi : i ∈ S) : ∑ k, q k i ^ 2 ≤ (A i).trace.re ^ 2 := by
    have hx := overlap_diagonal S A ha hm i hi
    rw [hmul i hi i hi] at hx
    simpa only [sq] using hx
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k, W i j * (q k i * q k j) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [hmul i hi j hj, Finset.mul_sum]
    _ = ∑ i ∈ S, ∑ k, ∑ j ∈ S, W i j * (q k i * q k j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i ∈ S, ∑ j ∈ S, W i j * (q k i * q k j) := Finset.sum_comm
    _ ≤ ∑ k, B * ∑ i ∈ S, m k ^ (2 / 3 : ℝ) * q k i ^ (4 / 3 : ℝ) :=
      Finset.sum_le_sum fun k _ => homogeneous_test W B ht S (q k) (hq k)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        row_interpolation m (fun k => q k i) hn (fun k => hq k i hi)
          _ (hr i hi) (hs i hi)) hB

/- The six-test scalar inequality, Li (arXiv:2612.19596), Eq. (64).
   We give an algebraic proof. In the squared coordinate t, the tangent
   at t = 1 suffices with a quadratic correction. A deficit below 1
   pays twice as much as the possible excess above 1. -/

lemma cube_variable (x : ℝ) (hx : 0 ≤ x) :
    ∃ y : ℝ, 0 ≤ y ∧ y ^ 3 = x ∧ (x ^ 2) ^ (4 / 3 : ℝ) = y ^ 8 := by
  refine ⟨x ^ (1 / 3 : ℝ), Real.rpow_nonneg hx _, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hx]
    norm_num
  · rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast_mul hx]
    norm_num

lemma tangent_power {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    (x ^ 2) ^ (4 / 3 : ℝ) ≤ x ^ 2 * ((2 * x / u + u ^ 2) / 3) := by
  obtain ⟨y, hy, hyx, he⟩ := cube_variable x hx
  rw [he, ← hyx, show y ^ 8 = (y ^ 3) ^ 2 * y ^ 2 by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (y - u)) (show 0 ≤ 2 * y + u by positivity)]

lemma cubic_upper {x : ℝ} (hx : 0 ≤ x) :
    ((1 + x) ^ 2) ^ (4 / 3 : ℝ) ≤
      1 + 8 / 3 * x + 20 / 9 * x ^ 2 + 40 / 81 * x ^ 3 := by
  obtain ⟨y, hy, hyx, he⟩ := cube_variable (1 + x) (by positivity)
  rw [he, show x = y ^ 3 - 1 by linarith]
  apply sub_nonneg.mp
  rw [show 1 + (8 : ℝ) / 3 * (y ^ 3 - 1) + 20 / 9 * (y ^ 3 - 1) ^ 2 +
       40 / 81 * (y ^ 3 - 1) ^ 3 - y ^ 8 =
         (y - 1) ^ 4 * (40 * y ^ 5 + 79 * y ^ 4 + 76 * y ^ 3 +
           50 * y ^ 2 + 20 * y + 5) / 81 by ring]
  positivity

lemma quartic_upper {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1) :
    ((1 - x) ^ 2) ^ (4 / 3 : ℝ) ≤
      1 - 8 / 3 * x + 20 / 9 * x ^ 2 - 40 / 81 * x ^ 3 - 10 / 243 * x ^ 4 := by
  obtain ⟨y, hy, hyx, he⟩ := cube_variable (1 - x) (sub_nonneg.mpr hl)
  have h : 0 ≤ 1 - y := by
    by_contra! e
    have hh : 1 ^ 3 < y ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    linarith
  rw [he, show x = 1 - y ^ 3 by linarith]
  apply sub_nonneg.mp
  rw [show 1 - (8 : ℝ) / 3 * (1 - y ^ 3) + 20 / 9 * (1 - y ^ 3) ^ 2 -
       40 / 81 * (1 - y ^ 3) ^ 3 - 10 / 243 * (1 - y ^ 3) ^ 4 - y ^ 8 =
        (1 - y) ^ 5 * (10 * y ^ 7 + 50 * y ^ 6 + 150 * y ^ 5 + 190 * y ^ 4 +
          143 * y ^ 3 + 75 * y ^ 2 + 25 * y + 5) / 243 by ring]
  positivity

lemma lower_tangents {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1 / 2) :
    (x ^ 2) ^ (4 / 3 : ℝ) ≤
      x ^ 2 * (4 / 9 + 40 / 81 * x + 10 / 243 * x ^ 2 - 4 / 15 * (1 - x) ^ 2) := by
  rcases le_total x (3 / 10) with h | h
  · apply (tangent_power hx (show (0 : ℝ) < 3 / 5 by norm_num)).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [hx, h, mul_nonneg hx (sub_nonneg.mpr h)]
  · apply (tangent_power hx (show (0 : ℝ) < 4 / 5 by norm_num)).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [h, hl, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]

lemma upper_tangent {x : ℝ} (hx : 0 ≤ x) (hl : (1 + 2 * x) ^ 2 ≤ 3) :
    (x ^ 2) ^ (4 / 3 : ℝ) ≤ x ^ 2 * (4 / 9 - 40 / 81 * x + 2 / 15 * (1 + x) ^ 2) := by
  apply (tangent_power hx (show (0 : ℝ) < 18 / 25 by norm_num)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hu : x ≤ 733 / 2000 := by nlinarith [sq_nonneg (x - 733 / 2000)]
  nlinarith only [hu, sq_nonneg (x - 733 / 2000)]

lemma low_side {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 1) :
    (((1 + u) / 2) ^ 2) ^ (4 / 3 : ℝ) + (((1 - u) / 2) ^ 2) ^ (4 / 3 : ℝ) ≤
      1 + 2 / 3 * (u ^ 2 - 1) - (u ^ 2 - 1) ^ 2 / 60 := by
  let x := (1 - u) / 2
  have hx : 0 ≤ x := by unfold x; linarith
  have hl' : x ≤ 1 / 2 := by unfold x; linarith
  rw [show (1 + u) / 2 = 1 - x by unfold x; ring]
  apply (add_le_add (quartic_upper hx (by linarith)) (lower_tangents hx hl')).trans
  exact le_of_eq (by unfold x; ring)

lemma high_side {u : ℝ} (hu : 1 ≤ u) (hl : u ^ 2 ≤ 3) :
    (((1 + u) / 2) ^ 2) ^ (4 / 3 : ℝ) + (((1 - u) / 2) ^ 2) ^ (4 / 3 : ℝ) ≤
      1 + 2 / 3 * (u ^ 2 - 1) + (u ^ 2 - 1) ^ 2 / 120 := by
  let x := (u - 1) / 2
  have hx : 0 ≤ x := by unfold x; linarith
  have hl' : (1 + 2 * x) ^ 2 ≤ 3 := by
    rw [show 1 + 2 * x = u by unfold x; ring]
    exact hl
  rw [show (1 + u) / 2 = 1 + x by unfold x; ring,
      show ((1 - u) / 2) ^ 2 = x ^ 2 by unfold x; ring]
  apply (add_le_add (cubic_upper hx) (upper_tangent hx hl')).trans
  exact le_of_eq (by unfold x; ring)

lemma three_costs {a b c : ℝ} (hs : a + b + c = 0) :
    (if a ≤ 0 then -(a ^ 2) / 60 else a ^ 2 / 120) +
    (if b ≤ 0 then -(b ^ 2) / 60 else b ^ 2 / 120) +
    (if c ≤ 0 then -(c ^ 2) / 60 else c ^ 2 / 120) ≤ 0 := by
  have ha : a ^ 2 = (b + c) ^ 2 := by rw [show a = -(b + c) by linarith]; ring
  have hb : b ^ 2 = (a + c) ^ 2 := by rw [show b = -(a + c) by linarith]; ring
  have hc : c ^ 2 = (a + b) ^ 2 := by rw [show c = -(a + b) by linarith]; ring
  split_ifs <;> nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

lemma power_side (u : ℝ) (hl : u ^ 2 ≤ 3) :
    (((1 + u) / 2) ^ 2) ^ (4 / 3 : ℝ) + (((1 - u) / 2) ^ 2) ^ (4 / 3 : ℝ) ≤
      1 + 2 / 3 * (u ^ 2 - 1) +
        (if u ^ 2 - 1 ≤ 0 then -((u ^ 2 - 1) ^ 2) / 60 else (u ^ 2 - 1) ^ 2 / 120) := by
  have h (v : ℝ) (hv : 0 ≤ v) (he : v ^ 2 = u ^ 2) :
      (((1 + v) / 2) ^ 2) ^ (4 / 3 : ℝ) + (((1 - v) / 2) ^ 2) ^ (4 / 3 : ℝ) ≤
      1 + 2 / 3 * (u ^ 2 - 1) +
        (if u ^ 2 - 1 ≤ 0 then -((u ^ 2 - 1) ^ 2) / 60 else (u ^ 2 - 1) ^ 2 / 120) := by
    rw [← he]
    split_ifs with h
    · rw [neg_div, ← sub_eq_add_neg]
      exact low_side hv (by nlinarith)
    · exact high_side (by nlinarith) (he.le.trans hl)
  rcases le_total 0 u with hp | hn
  · exact h u hp rfl
  · have he := h (-u) (neg_nonneg.mpr hn) (neg_sq _)
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm] at he
    exact he

lemma li_six_powers (s : Fin 3 → ℝ) (hs : ∑ i, (s i) ^ 2 = 3) :
    (∑ i, ((((1 + s i) / 2) ^ 2) ^ (4 / 3 : ℝ) +
      (((1 - s i) / 2) ^ 2) ^ (4 / 3 : ℝ))) ≤ 3 := by
  have hp (i) : s i ^ 2 ≤ 3 :=
    (Finset.single_le_sum (f := fun j => s j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hs.le
  rw [Fin.sum_univ_three] at hs ⊢
  have hc := three_costs (a := s 0 ^ 2 - 1) (b := s 1 ^ 2 - 1) (c := s 2 ^ 2 - 1)
    (by linarith)
  exact (add_le_add (add_le_add (power_side _ (hp 0)) (power_side _ (hp 1)))
    (power_side _ (hp 2))).trans (by linarith only [hs, hc])

/-- Mixing the two signs only decreases the cost. This allows mixed
    local states of arbitrary rank within the two-dimensional space. -/
lemma swap_powers {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u + v = 1) :
    (u * a + v * b) ^ (4 / 3 : ℝ) + (u * b + v * a) ^ (4 / 3 : ℝ) ≤
      a ^ (4 / 3 : ℝ) + b ^ (4 / 3 : ℝ) := by
  have hc := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4 / 3)).2
  have h1 := hc (show a ∈ Set.Ici (0 : ℝ) from ha) (show b ∈ Set.Ici (0 : ℝ) from hb) hu hv he
  have h2 := hc (show b ∈ Set.Ici (0 : ℝ) from hb) (show a ∈ Set.Ici (0 : ℝ) from ha) hu hv he
  simp only [smul_eq_mul] at h1 h2
  apply (add_le_add h1 h2).trans
  rw [show v = 1 - u by linarith]
  exact le_of_eq (by ring)

lemma mixed_pair {ρ m : ℝ} (hm : 0 ≤ m) (hl : m ≤ ρ) (x : ℝ) :
    let p := (ρ * (1 + x ^ 2) + 2 * m * x) / 4
    let q := (ρ * (1 + x ^ 2) - 2 * m * x) / 4
    0 ≤ p ∧ 0 ≤ q ∧ p ^ (4 / 3 : ℝ) + q ^ (4 / 3 : ℝ) ≤
      ρ ^ (4 / 3 : ℝ) * ((((1 + x) / 2) ^ 2) ^ (4 / 3 : ℝ) +
        (((1 - x) / 2) ^ 2) ^ (4 / 3 : ℝ)) := by
  intro p q
  have hρ := hm.trans hl
  obtain ⟨u, v, hu, hv, he, hd⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
      (u - v) * ρ = m := by
    rcases hρ.eq_or_lt with h | h
    · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by linarith⟩
    · refine ⟨(ρ + m) / (2 * ρ), (ρ - m) / (2 * ρ), by positivity,
        div_nonneg (sub_nonneg.mpr hl) (by positivity), ?_, ?_⟩ <;> field_simp <;> ring
  let a := ρ * ((1 + x) / 2) ^ 2
  let b := ρ * ((1 - x) / 2) ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hp : p = u * a + v * b := by
    unfold p a b
    rw [← hd, show v = 1 - u by linarith]
    ring
  have hq : q = u * b + v * a := by
    unfold q a b
    rw [← hd, show v = 1 - u by linarith]
    ring
  rw [hp, hq]
  refine ⟨by positivity, by positivity, (swap_powers ha hb hu hv he).trans ?_⟩
  unfold a b
  rw [Real.mul_rpow hρ (sq_nonneg _), Real.mul_rpow hρ (sq_nonneg _), mul_add]

lemma pair_identity (ρ τ m n : ℝ) (s t : Fin 3 → ℝ)
    (hs : ∑ a, s a ^ 2 = 3) (ht : ∑ a, t a ^ 2 = 3) :
    (∑ a, ((ρ * (1 + s a ^ 2) + 2 * m * s a) / 4 *
        ((τ * (1 + t a ^ 2) + 2 * n * t a) / 4) +
      (ρ * (1 + s a ^ 2) - 2 * m * s a) / 4 *
        ((τ * (1 + t a ^ 2) - 2 * n * t a) / 4))) =
    3 * ((ρ * τ + m * n / 3 * (∑ a, s a * t a)) / 2) +
      (∑ a, ρ * (s a ^ 2 - 1) * (τ * (t a ^ 2 - 1))) / 8 := by
  rw [show 3 * ((ρ * τ + m * n / 3 * (∑ a, s a * t a)) / 2) =
       ρ * τ / 4 * (∑ a, s a ^ 2) + ρ * τ / 4 * (∑ a, t a ^ 2) +
       m * n / 2 * (∑ a, s a * t a) by rw [hs, ht]; ring]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma pair_mass {ι : Type} (S : Finset ι) (ρ m x : ι → ℝ)
    (hr : ∑ i ∈ S, ρ i = 2) (hm : ∑ i ∈ S, m i * x i = 0)
    (hx : ∑ i ∈ S, ρ i * x i ^ 2 = 2) :
    (∑ i ∈ S, (ρ i * (1 + x i ^ 2) + 2 * m i * x i) / 4) = 1 ∧
      (∑ i ∈ S, (ρ i * (1 + x i ^ 2) - 2 * m i * x i) / 4) = 1 := by
  simp only [← Finset.sum_div, mul_add, mul_one, mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hr, hx, ← Finset.mul_sum, hm]
  norm_num

lemma pair_cost {ρ m : ℝ} (hm : 0 ≤ m) (hl : m ≤ ρ)
    (x : Fin 3 → ℝ) (hs : ∑ i, x i ^ 2 = 3) :
    (∑ a, (((ρ * (1 + x a ^ 2) + 2 * m * x a) / 4) ^ (4 / 3 : ℝ) +
        ((ρ * (1 + x a ^ 2) - 2 * m * x a) / 4) ^ (4 / 3 : ℝ))) ≤
      3 * ρ ^ (4 / 3 : ℝ) := by
  apply le_trans (Finset.sum_le_sum fun a _ => (mixed_pair hm hl (x a)).2.2)
  rw [← Finset.mul_sum, mul_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (li_six_powers x hs) (Real.rpow_nonneg (hm.trans hl) _)

/-- The extra term from balancing is a sum of signed energies.
    Entrywise positivity of W would not justify dropping it. -/
lemma sum_energies {ι : Type} (S : Finset ι) (W P : ι → ι → ℝ)
    (hw : ∀ q : ι → ℝ, 0 ≤ ∑ i ∈ S, ∑ j ∈ S, W i j * (q i * q j))
    (p q e : Fin 3 → ι → ℝ)
    (he : ∀ i ∈ S, ∀ j ∈ S, (∑ a, (p a i * p a j + q a i * q a j)) =
      3 * P i j + (∑ a, e a i * e a j) / 8) :
    3 * (∑ i ∈ S, ∑ j ∈ S, W i j * P i j) ≤
      ∑ a, ((∑ i ∈ S, ∑ j ∈ S, W i j * (p a i * p a j)) +
        (∑ i ∈ S, ∑ j ∈ S, W i j * (q a i * q a j))) := by
  let E := fun f : Fin 3 → ι → ℝ =>
    ∑ a, ∑ i ∈ S, ∑ j ∈ S, W i j * (f a i * f a j)
  have hh (f) : E f = ∑ i ∈ S, ∑ j ∈ S, W i j * ∑ a, f a i * f a j := by
    unfold E
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hn : 0 ≤ E e := Finset.sum_nonneg fun a _ => hw (e a)
  calc
    _ ≤ 3 * (∑ i ∈ S, ∑ j ∈ S, W i j * P i j) + E e / 8 :=
      le_add_of_nonneg_right (by positivity)
    _ = E p + E q := by
      rw [hh, hh, hh]
      simp only [Finset.mul_sum (a := (3 : ℝ)), Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have h := he i hi j hj
      rw [Finset.sum_add_distrib] at h
      linear_combination -W i j * h
    _ = _ := (Finset.sum_add_distrib).symm

lemma balanced_comparison {ι : Type} (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (S : Finset ι)
    (hw : ∀ q : ι → ℝ, 0 ≤ ∑ i ∈ S, ∑ j ∈ S, W i j * (q i * q j))
    (P : ι → ι → ℝ) (ρ m : ι → ℝ) (x : ι → Fin 3 → ℝ)
    (hρ : ∑ i ∈ S, ρ i = 2) (hm : ∀ i ∈ S, 0 ≤ m i) (hl : ∀ i ∈ S, m i ≤ ρ i)
    (hs : ∀ i ∈ S, ∑ a, x i a ^ 2 = 3)
    (hz : ∀ a, ∑ i ∈ S, m i * x i a = 0)
    (hx : ∀ a, ∑ i ∈ S, ρ i * x i a ^ 2 = 2)
    (hP : ∀ i ∈ S, ∀ j ∈ S,
      P i j = (ρ i * ρ j + m i * m j / 3 * (∑ a, x i a * x j a)) / 2) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * P i j) ≤ B * ∑ i ∈ S, ρ i ^ (4 / 3 : ℝ) := by
  let p := fun a i => (ρ i * (1 + x i a ^ 2) + 2 * m i * x i a) / 4
  let q := fun a i => (ρ i * (1 + x i a ^ 2) - 2 * m i * x i a) / 4
  let e := fun a i => ρ i * (x i a ^ 2 - 1)
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      (∑ a, (p a i * p a j + q a i * q a j)) = 3 * P i j + (∑ a, e a i * e a j) / 8 := by
    rw [hP i hi j hj]
    exact pair_identity (ρ i) (ρ j) (m i) (m j) (x i) (x j) (hs i hi) (hs j hj)
  have hp (a) (i) (hi : i ∈ S) : 0 ≤ p a i := (mixed_pair (hm i hi) (hl i hi) (x i a)).1
  have hq (a) (i) (hi : i ∈ S) : 0 ≤ q a i := (mixed_pair (hm i hi) (hl i hi) (x i a)).2.1
  have hmass (a) : (∑ i ∈ S, p a i) = 1 ∧ (∑ i ∈ S, q a i) = 1 :=
    pair_mass S ρ m (fun i => x i a) hρ (hz a) (hx a)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3 by norm_num)
  apply (sum_energies S W P hw p q e he).trans
  calc
    _ ≤ ∑ a, (B * ∑ i ∈ S, p a i ^ (4 / 3 : ℝ)) +
        ∑ a, (B * ∑ i ∈ S, q a i ^ (4 / 3 : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => add_le_add
        (ht S (p a) (hp a) (hmass a).1) (ht S (q a) (hq a) (hmass a).2)
    _ = B * ∑ i ∈ S, ∑ a, (p a i ^ (4 / 3 : ℝ) + q a i ^ (4 / 3 : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, Finset.sum_comm, Finset.sum_comm
        (f := fun a i => q a i ^ (4 / 3 : ℝ))]
      simp only [Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [mul_left_comm (3 : ℝ), Finset.mul_sum (a := (3 : ℝ))]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        pair_cost (hm i hi) (hl i hi) (x i) (hs i hi)) hB

/- Fillmore balancing here needs only two elementary plane rotations. -/

lemma rotate_one {ι : Type} (S : Finset ι) (ρ m x y : ι → ℝ)
    (hx : ∑ i ∈ S, m i * x i = 0) (hy : ∑ i ∈ S, m i * y i = 0)
    (hb : ((∑ i ∈ S, ρ i * x i ^ 2) - 2) * ((∑ i ∈ S, ρ i * y i ^ 2) - 2) ≤ 0) :
    ∃ u v : ι → ℝ, (∑ i ∈ S, m i * u i) = 0 ∧ (∑ i ∈ S, m i * v i) = 0 ∧
      (∑ i ∈ S, ρ i * u i ^ 2) = 2 ∧
      ∀ i j, u i * u j + v i * v j = x i * x j + y i * y j := by
  let f := fun t : ℝ => ∑ i ∈ S, ρ i * (Real.cos t * x i + Real.sin t * y i) ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hs : (2 : ℝ) ∈ Set.uIcc (f 0) (f (Real.pi / 2)) := by
    simp only [f, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
      zero_mul, one_mul, zero_add, add_zero, Set.mem_uIcc]
    rcases mul_nonpos_iff.mp hb with h | h
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hf.continuousOn hs
  let c := Real.cos t
  let s := Real.sin t
  refine ⟨fun i => c * x i + s * y i, fun i => c * y i - s * x i, ?_, ?_, ht, ?_⟩
  · simp only [mul_add, mul_left_comm (m _) c, mul_left_comm (m _) s, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx, hy, mul_zero, add_zero]
  · simp only [mul_sub, mul_left_comm (m _) c, mul_left_comm (m _) s, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hx, hy, mul_zero, sub_zero]
  · intro i j
    have h : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    linear_combination (x i * x j + y i * y j) * h

lemma diagonal_total {ι : Type} (S : Finset ι) (ρ x y u v : ι → ℝ)
    (h : ∀ i j, u i * u j + v i * v j = x i * x j + y i * y j) :
    (∑ i ∈ S, ρ i * u i ^ 2) + (∑ i ∈ S, ρ i * v i ^ 2) =
      (∑ i ∈ S, ρ i * x i ^ 2) + (∑ i ∈ S, ρ i * y i ^ 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← mul_add, sq, sq, sq, sq, h i i]

lemma rotate_bracket {ι : Type} (S : Finset ι) (ρ m x y z : ι → ℝ)
    (hx : ∑ i ∈ S, m i * x i = 0) (hy : ∑ i ∈ S, m i * y i = 0)
    (hz : ∑ i ∈ S, m i * z i = 0)
    (ht : (∑ i ∈ S, ρ i * x i ^ 2) + (∑ i ∈ S, ρ i * y i ^ 2) +
      (∑ i ∈ S, ρ i * z i ^ 2) = 6)
    (hb : ((∑ i ∈ S, ρ i * x i ^ 2) - 2) * ((∑ i ∈ S, ρ i * y i ^ 2) - 2) ≤ 0) :
    ∃ f : ι → Fin 3 → ℝ, (∀ a, ∑ i ∈ S, m i * f i a = 0) ∧
      (∀ a, ∑ i ∈ S, ρ i * f i a ^ 2 = 2) ∧
      ∀ i j, (∑ a, f i a * f j a) = x i * x j + y i * y j + z i * z j := by
  obtain ⟨u, v, hu, hv, h1, he⟩ := rotate_one S ρ m x y hx hy hb
  have h2 : (∑ i ∈ S, ρ i * v i ^ 2) + (∑ i ∈ S, ρ i * z i ^ 2) = 4 := by
    linarith [diagonal_total S ρ x y u v he]
  have h3 : ((∑ i ∈ S, ρ i * v i ^ 2) - 2) * ((∑ i ∈ S, ρ i * z i ^ 2) - 2) ≤ 0 := by
    rw [show (∑ i ∈ S, ρ i * z i ^ 2) - 2 = -((∑ i ∈ S, ρ i * v i ^ 2) - 2) by linarith]
    rw [mul_neg, ← sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  obtain ⟨a, b, ha, hb', h4, hed⟩ := rotate_one S ρ m v z hv hz h3
  have h5 : ∑ i ∈ S, ρ i * b i ^ 2 = 2 := by
    linarith [diagonal_total S ρ v z a b hed]
  refine ⟨fun i => ![u i, a i, b i], ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hu
    · exact ha
    · exact hb'
  · intro k
    fin_cases k
    · exact h1
    · exact h4
    · exact h5
  · intro i j
    rw [Fin.sum_univ_three]
    change u i * u j + a i * a j + b i * b j = _
    rw [add_assoc, hed i j, ← add_assoc, he i j]

lemma balance_three {ι : Type} (S : Finset ι) (ρ m : ι → ℝ)
    (x : ι → Fin 3 → ℝ) (hr : ∑ i ∈ S, ρ i = 2)
    (hx : ∀ a, ∑ i ∈ S, m i * x i a = 0)
    (hl : ∀ i ∈ S, ∑ a, x i a ^ 2 = 3) :
    ∃ f : ι → Fin 3 → ℝ, (∀ a, ∑ i ∈ S, m i * f i a = 0) ∧
      (∀ a, ∑ i ∈ S, ρ i * f i a ^ 2 = 2) ∧
      ∀ i j, (∑ a, f i a * f j a) = ∑ a, x i a * x j a := by
  let E := fun a => ∑ i ∈ S, ρ i * x i a ^ 2
  have hE : E 0 + E 1 + E 2 = 6 := by
    unfold E
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ S, ρ i * 3 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← mul_add, ← mul_add, ← Fin.sum_univ_three (fun a => x i a ^ 2), hl i hi]
      _ = _ := by rw [← Finset.sum_mul, hr]; norm_num
  by_cases h : (E 0 - 2) * (E 1 - 2) ≤ 0
  · obtain ⟨f, hf, hu, hd⟩ := rotate_bracket S ρ m (fun i => x i 0) (fun i => x i 1)
      (fun i => x i 2) (hx 0) (hx 1) (hx 2) hE h
    refine ⟨f, hf, hu, fun i j => ?_⟩
    rw [hd, Fin.sum_univ_three]
  · have h' : (E 0 - 2) * (E 2 - 2) ≤ 0 := by
      have H := congrArg (fun t => (E 0 - 2) * t) hE
      nlinarith only [H, sq_nonneg (E 0 - 2), h]
    have ht : E 0 + E 2 + E 1 = 6 := by linarith
    obtain ⟨f, hf, hu, hd⟩ := rotate_bracket S ρ m (fun i => x i 0) (fun i => x i 2)
      (fun i => x i 1) (hx 0) (hx 2) (hx 1) ht h'
    refine ⟨f, hf, hu, fun i j => ?_⟩
    rw [hd, Fin.sum_univ_three, add_right_comm]

/-- Bloch coordinates for an arbitrary resolution of identity. -/
lemma bloch_coordinates {ι : Type} (S : Finset ι) (A : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i ∈ S, (A i).PosSemidef) (hm : ∑ i ∈ S, A i = 1) :
    ∃ d : ι → Fin 3 → ℝ,
      (∀ a, ∑ i ∈ S, d i a = 0) ∧
      (∀ i ∈ S, ∑ a, d i a ^ 2 ≤ (A i).trace.re ^ 2) ∧
      ∀ i ∈ S, ∀ j ∈ S, (A i * A j).trace.re =
        ((A i).trace.re * (A j).trace.re + (∑ a, d i a * d j a)) / 2 := by
  let d := fun i => ![2 * (A i 0 1).re, 2 * (A i 0 1).im, (A i 0 0).re - (A i 1 1).re]
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S) : (A i * A j).trace.re =
        ((A i).trace.re * (A j).trace.re + (∑ a, d i a * d j a)) / 2 := by
    have di (k : Fin 2) : (A i k k).im = 0 :=
      (Complex.nonneg_iff.mp (ha i hi).diag_nonneg).2.symm
    have dj (k : Fin 2) : (A j k k).im = 0 :=
      (Complex.nonneg_iff.mp (ha j hj).diag_nonneg).2.symm
    have h₀ (k) : d k 0 = 2 * (A k 0 1).re := rfl
    have h₁ (k) : d k 1 = 2 * (A k 0 1).im := rfl
    have h₂ (k) : d k 2 = (A k 0 0).re - (A k 1 1).re := rfl
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      ← (ha i hi).isHermitian.apply 1 0, ← (ha j hj).isHermitian.apply 1 0,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      di, dj, Fin.sum_univ_three, h₀, h₁, h₂]
    ring
  refine ⟨d, ?_, ?_, h⟩
  · intro a
    fin_cases a
    · change (∑ i ∈ S, 2 * (A i 0 1).re) = 0
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.sum_apply, hm]
      simp
    · change (∑ i ∈ S, 2 * (A i 0 1).im) = 0
      rw [← Finset.mul_sum, ← Complex.im_sum, ← Matrix.sum_apply, hm]
      simp
    · change (∑ i ∈ S, ((A i 0 0).re - (A i 1 1).re)) = 0
      rw [Finset.sum_sub_distrib, ← Complex.re_sum, ← Complex.re_sum,
        ← Matrix.sum_apply, ← Matrix.sum_apply, hm]
      simp
  · intro i hi
    have hl := overlap_diagonal S A ha hm i hi
    rw [h i hi i hi, ← sq] at hl
    simp only [← sq] at hl
    linarith

lemma normalize_triple (d : Fin 3 → ℝ) :
    ∃ (m : ℝ) (s : Fin 3 → ℝ), 0 ≤ m ∧ m ^ 2 = (∑ a, d a ^ 2) ∧
      (∑ a, s a ^ 2) = 3 ∧ ∀ a, m * s a = Real.sqrt 3 * d a := by
  let m := Real.sqrt (∑ a, d a ^ 2)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hs : m ^ 2 = (∑ a, d a ^ 2) := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases hm.eq_or_lt with h | h
  · have he : ∑ a, d a ^ 2 = 0 := by rw [← hs, ← h]; norm_num
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (d a))).mp he
    refine ⟨m, fun _ => 1, hm, hs, by simp, fun a => ?_⟩
    rw [← h, show d a = 0 by nlinarith [hz a (Finset.mem_univ a)], zero_mul, mul_zero]
  · refine ⟨m, fun a => Real.sqrt 3 * d a / m, hm, hs, ?_, fun a => mul_div_cancel₀ _ h.ne'⟩
    simp only [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [← hs, mul_div_cancel_right₀ _ (by positivity)]

lemma balanced_triple {ι : Type} (S : Finset ι) (ρ : ι → ℝ) (d : ι → Fin 3 → ℝ)
    (hn : ∀ i ∈ S, 0 ≤ ρ i) (hr : ∑ i ∈ S, ρ i = 2)
    (hz : ∀ a, ∑ i ∈ S, d i a = 0) (hs : ∀ i ∈ S, ∑ a, d i a ^ 2 ≤ ρ i ^ 2) :
    ∃ (m : ι → ℝ) (x : ι → Fin 3 → ℝ),
      (∀ i ∈ S, 0 ≤ m i) ∧ (∀ i ∈ S, m i ≤ ρ i) ∧
      (∀ i ∈ S, ∑ a, x i a ^ 2 = 3) ∧
      (∀ a, ∑ i ∈ S, m i * x i a = 0) ∧ (∀ a, ∑ i ∈ S, ρ i * x i a ^ 2 = 2) ∧
      ∀ i j, (∑ a, d i a * d j a) = m i * m j / 3 * ∑ a, x i a * x j a := by
  choose m s hm hm2 hs2 he using fun i => normalize_triple (d i)
  have h0 (a) : (∑ i ∈ S, m i * s i a) = 0 := by simp only [he, ← Finset.mul_sum, hz a, mul_zero]
  obtain ⟨x, h1, h2, h3⟩ := balance_three S ρ m s hr h0 (fun i _ => hs2 i)
  refine ⟨m, x, fun i _ => hm i, fun i hi => ?_, fun i _ => ?_, h1, h2, fun i j => ?_⟩
  · have hh : m i ^ 2 ≤ ρ i ^ 2 := (hm2 i).le.trans (hs i hi)
    nlinarith only [hh, hn i hi, hm i]
  · simp only [sq, h3 i i]
    simpa only [sq] using hs2 i
  · rw [h3 i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      _ = (Real.sqrt 3) ^ 2 * (d i a * d j a) / 3 := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ = (m i * s i a) * (m j * s j a) / 3 := by rw [he, he]; ring
      _ = _ := by ring

/-- Exact two-dimensional transfer for every positive semidefinite
    interaction. No lattice or noncommutativity assumptions here. -/
lemma qubit_comparison {ι : Type} (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (S : Finset ι)
    (hw : ∀ q : ι → ℝ, 0 ≤ ∑ i ∈ S, ∑ j ∈ S, W i j * (q i * q j))
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i ∈ S, (A i).PosSemidef) (hm : ∑ i ∈ S, A i = 1) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
      B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) := by
  let ρ := fun i => (A i).trace.re
  have hn (i) (hi : i ∈ S) : 0 ≤ ρ i := (Complex.nonneg_iff.mp (ha i hi).trace_nonneg).1
  have hr : (∑ i ∈ S, ρ i) = 2 := by
    unfold ρ
    rw [← Complex.re_sum, ← Matrix.trace_sum, hm]
    norm_num
  obtain ⟨d, hz, hs, hp⟩ := bloch_coordinates S A ha hm
  obtain ⟨m, x, h₀, h₁, h₂, h₃, h₄, h₅⟩ := balanced_triple S ρ d hn hr hz hs
  apply balanced_comparison W B hB ht S hw (fun i j => (A i * A j).trace.re) ρ m x
    hr h₀ h₁ h₂ h₃ h₄
  intro i hi j hj
  rw [hp i hi j hj, h₅ i j]

/- The diagonal of the interaction in H2 vanishes. Instead use a
   positive kernel with the diagonal filled in. Replicating a site eight
   times proves the same scalar bound for this larger kernel. -/

lemma site_injection :
    let F := fun p : (Fin 3 → ℤ) × (Fin 3 → Fin 2) => fun j => 2 * p.1 j + (p.2 j : ℤ)
    Function.Injective F := by
  intro F
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  apply Prod.ext
  · funext a
    have ha : 2 * i a + (s a : ℤ) = 2 * j a + (t a : ℤ) := congrFun h a
    change i a = j a
    omega
  · funext a
    have ha : 2 * i a + (s a : ℤ) = 2 * j a + (t a : ℤ) := congrFun h a
    change s a = t a
    omega

lemma site_distance (i j : Fin 3 → ℤ) (s t : Fin 3 → Fin 2) :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let F := fun p : (Fin 3 → ℤ) × (Fin 3 → Fin 2) => fun j => 2 * p.1 j + (p.2 j : ℤ)
    dist (c (F (i,s))) (c (F (j,t))) ≤ 2 * dist (c i) (c j) + 2 := by
  intro c F
  let δ := fun s : Fin 3 → Fin 2 => (WithLp.toLp 2 (fun a => (s a : ℝ)) : E3)
  have hf (k u) : c (F (k, u)) = (2 : ℝ) • c k + δ u := by
    ext a
    change ((2 * k a + (u a : ℤ) : ℤ) : ℝ) = 2 * (k a : ℝ) + (u a : ℝ)
    push_cast
    rfl
  have hd : dist (δ s) (δ t) ≤ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) ?_⟩
    · intro a _
      change dist (s a : ℝ) (t a : ℝ) ^ 2 ≤ _
      rw [Real.dist_eq, sq_abs]
      have hh (v : Fin 2) : (0 : ℝ) ≤ v.val ∧ (v.val : ℝ) ≤ 1 := by
        exact ⟨by positivity, by exact_mod_cast (show v.val ≤ 1 by omega)⟩
      nlinarith [hh (s a), hh (t a)]
    · norm_num
  rw [hf, hf, dist_eq_norm, add_sub_add_comm, ← smul_sub, dist_eq_norm]
  rw [dist_eq_norm] at hd
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact add_le_add le_rfl hd

lemma card_offsets : Fintype.card (Fin 3 → Fin 2) = 8 := by
  rw [Fintype.card_fun]
  norm_num

lemma offset_lower :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    let F := fun p : (Fin 3 → ℤ) × (Fin 3 → Fin 2) => fun j => 2 * p.1 j + (p.2 j : ℤ)
    ∀ i j s, 4 * K i j ≤ ∑ t, W (F (i,s)) (F (j,t)) := by
  intro c W K F i j s
  have hi : Function.Injective F := site_injection
  have hd (t) : dist (c (F (i,s))) (c (F (j,t))) ≤ 2 * dist (c i) (c j) + 2 :=
    site_distance i j s t
  by_cases h : i = j
  · subst j
    have hzero : W (F (i,s)) (F (i,s)) = 0 := if_pos rfl
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), hzero, add_zero]
    calc
      _ = ∑ _t ∈ Finset.univ.erase s, (1 / 7 : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, card_offsets]
        norm_num [K]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hn : F (i,s) ≠ F (i,t) :=
          fun he => (Finset.mem_erase.mp ht).1 (congrArg Prod.snd (hi he)).symm
        unfold W
        rw [if_neg hn, ← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        have hb := hd t
        rw [dist_self] at hb
        linarith
  · calc
      _ = ∑ _t : Fin 3 → Fin 2, K i j / 2 := by
        rw [Finset.sum_const, Finset.card_univ, card_offsets, nsmul_eq_mul]
        norm_num
        ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hn : F (i,s) ≠ F (j,t) := fun he => h (congrArg Prod.fst (hi he))
        unfold W K
        rw [if_neg hn, ← one_div, div_div, ← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        linarith [hd t]

lemma oct_cost (x : ℝ) (hx : 0 ≤ x) :
    (∑ _s : Fin 3 → Fin 2, (x / 8) ^ (4 / 3 : ℝ)) = x ^ (4 / 3 : ℝ) / 2 := by
  have h : (8 : ℝ) ^ (4 / 3 : ℝ) = 16 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, card_offsets, nsmul_eq_mul,
    Real.div_rpow hx (by norm_num), h]
  push_cast
  ring

lemma lift_scalar :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    ∀ B : ℝ,
    (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ T, 0 ≤ q i) →
      (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ (S : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ S, 0 ≤ q i) →
      (∑ i ∈ S, q i) = 1 →
      (∑ i ∈ S, ∑ j ∈ S, K i j * (q i * q j)) ≤ B * ∑ i ∈ S, q i ^ (4 / 3 : ℝ) := by
  intro c W K B ht S q hq h1
  let F := fun p : (Fin 3 → ℤ) × (Fin 3 → Fin 2) => fun j => 2 * p.1 j + (p.2 j : ℤ)
  have hf : Function.Injective F := site_injection
  let T := (S ×ˢ Finset.univ).image F
  let p := fun k => q (Function.invFun F k).1 / 8
  have hp (i s) : p (F (i,s)) = q i / 8 := by
    unfold p
    rw [Function.leftInverse_invFun hf (i,s)]
  have hn (k) (hk : k ∈ T) : 0 ≤ p k := by
    obtain ⟨⟨i,s⟩, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [hp]
    exact div_nonneg (hq i (Finset.mem_product.mp hi).1) (by norm_num)
  have expand (g : (Fin 3 → ℤ) → ℝ) :
      ∑ k ∈ T, g k = ∑ i ∈ S, ∑ s, g (F (i,s)) := by
    unfold T
    rw [Finset.sum_image hf.injOn, Finset.sum_product]
  have hm : ∑ k ∈ T, p k = 1 := by
    rw [expand, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hp, Finset.sum_const, Finset.card_univ, card_offsets, nsmul_eq_mul]
    push_cast
    ring
  have hc : ∑ k ∈ T, p k ^ (4 / 3 : ℝ) = (∑ i ∈ S, q i ^ (4 / 3 : ℝ)) / 2 := by
    rw [expand, Finset.sum_div]
    simp only [hp]
    exact Finset.sum_congr rfl fun i hi => oct_cost (q i) (hq i hi)
  have hb (i j s) (hi : i ∈ S) (hj : j ∈ S) :
      K i j * (q i * q j) / 16 ≤
        ∑ t, W (F (i,s)) (F (j,t)) * (q i / 8 * (q j / 8)) := by
    rw [← Finset.sum_mul]
    have hd : 4 * K i j ≤ ∑ t, W (F (i,s)) (F (j,t)) := offset_lower i j s
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right hd
        (mul_nonneg (div_nonneg (hq i hi) (by norm_num)) (div_nonneg (hq j hj) (by norm_num))))
  have he : (∑ i ∈ S, ∑ j ∈ S, K i j * (q i * q j)) / 2 ≤
      ∑ k ∈ T, ∑ l ∈ T, W k l * (p k * p l) := by
    simp only [expand, hp]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    calc
      _ = ∑ _s : Fin 3 → Fin 2, K i j * (q i * q j) / 16 := by
        rw [Finset.sum_const, Finset.card_univ, card_offsets, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ _ := Finset.sum_le_sum fun s _ => hb i j s hi hj
  have h := he.trans (ht T p hn hm)
  rw [hc] at h
  linarith

open Matrix

/- A finite proof of positivity of resolvents of kernels of negative
   type. Shift by the least eigenvalue; a Gram decomposition then
   reduces to zero-mass test vectors. -/

lemma positive_shift {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ha : A.IsHermitian) (r : ℝ) (hr : ∀ i, r ≤ ha.eigenvalues i) :
    (A - r • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let U := ha.eigenvectorUnitary
  let d := RCLike.ofReal (K := ℝ) ∘ ha.eigenvalues
  have he : A - r • (1 : Matrix ι ι ℝ) =
      Unitary.conjStarAlgAut ℝ _ U (diagonal d - r • 1) := by
    rw [map_sub, map_smul, map_one]
    exact congrArg (· - r • (1 : Matrix ι ι ℝ)) ha.spectral_theorem
  have hd : (diagonal d - r • (1 : Matrix ι ι ℝ)).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    simpa [d] using sub_nonneg.mpr (hr i)
  rw [he, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact hd.mul_mul_conjTranspose_same _

open scoped MatrixOrder in
lemma cnd_gram {ι : Type} [Fintype ι] (D : ι → ι → ℝ)
    (hcnd : ∀ q : ι → ℝ, ∑ i, q i = 0 →
      (∑ i, ∑ j, D i j * (q i * q j)) ≤ 0)
    (T : Matrix ι ι ℝ) (ht : T.PosSemidef) (z : ι → ℝ) (hz : T *ᵥ z = 0) :
    (∑ i, ∑ j, D i j * T i j * (z i * z j)) ≤ 0 := by
  classical
  obtain ⟨V, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.nonneg
  rw [Matrix.star_eq_conjTranspose] at he
  rw [he] at hz ⊢
  have hV := (Matrix.conjTranspose_mul_self_mulVec_eq_zero V z).mp hz
  calc
    _ = ∑ i, ∑ j, ∑ k, D i j * (V k i * z i * (V k j * z j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, star_trivial]
      ring
    _ = ∑ i, ∑ k, ∑ j, D i j * (V k i * z i * (V k j * z j)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, D i j * (V k i * z i * (V k j * z j)) := Finset.sum_comm
    _ ≤ _ := Finset.sum_nonpos fun k _ => hcnd (fun i => V k i * z i) (congrFun hV k)

open Matrix

lemma quad_form {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    (∑ i, ∑ j, A i j * (z i * z j)) = z ⬝ᵥ (A *ᵥ z) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma reciprocal_eigen {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → ι → ℝ)
    (hd : ∀ i, D i i = 0) (hn : ∀ i j, 0 ≤ D i j)
    (hcnd : ∀ q : ι → ℝ, ∑ i, q i = 0 →
      (∑ i, ∑ j, D i j * (q i * q j)) ≤ 0)
    (c : ℝ) (hc : 0 < c) (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j = (c + D i j)⁻¹)
    (r : ℝ) (hr : (A - r • (1 : Matrix ι ι ℝ)).PosSemidef)
    (z : ι → ℝ) (hz : z ≠ 0) (he : A *ᵥ z = r • z) :
    0 ≤ r := by
  let T := A - r • (1 : Matrix ι ι ℝ)
  have hT : T *ᵥ z = 0 := by
    unfold T
    rw [sub_mulVec, he, smul_mulVec, one_mulVec, sub_self]
  have hg := cnd_gram D hcnd T hr z hT
  have h1 (i j) : D i j * T i j = 1 - c * A i j := by
    have h0 : D i j * (r • (1 : Matrix ι ι ℝ)) i j = 0 := by
      by_cases hij : i = j
      · simp [hij, hd]
      · simp [one_apply, hij]
    have hA' : (c + D i j) * A i j = 1 := by
      rw [hA, mul_inv_cancel₀ (add_pos_of_pos_of_nonneg hc (hn i j)).ne']
    unfold T
    rw [Matrix.sub_apply, mul_sub, h0, sub_zero]
    linarith
  have h2 : (∑ i, ∑ j, D i j * T i j * (z i * z j)) =
      (∑ i, z i) ^ 2 - c * (z ⬝ᵥ (A *ᵥ z)) := by
    rw [← quad_form, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [h1]
      ring
  rw [h2, he, dotProduct_smul, smul_eq_mul] at hg
  have hp : 0 < z ⬝ᵥ z := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  by_contra! h
  have : c * (r * (z ⬝ᵥ z)) < 0 :=
    mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos h hp)
  linarith only [hg, this, sq_nonneg (∑ i, z i)]

lemma reciprocal_positive {ι : Type} [Fintype ι] (D : ι → ι → ℝ)
    (hs : ∀ i j, D i j = D j i) (hd : ∀ i, D i i = 0) (hn : ∀ i j, 0 ≤ D i j)
    (hcnd : ∀ q : ι → ℝ, ∑ i, q i = 0 →
      (∑ i, ∑ j, D i j * (q i * q j)) ≤ 0)
    (c : ℝ) (hc : 0 < c) (q : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (c + D i j)⁻¹ * (q i * q j) := by
  classical
  let A : Matrix ι ι ℝ := of fun i j => (c + D i j)⁻¹
  have hA (i j) : A i j = (c + D i j)⁻¹ := rfl
  have h : A.IsHermitian := by
    ext i j
    rw [conjTranspose_apply, star_trivial, hA, hA, hs]
  have hp : A.PosSemidef := by
    rw [h.posSemidef_iff_eigenvalues_nonneg]
    intro a
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ h.eigenvalues ⟨a, Finset.mem_univ a⟩
    have h0 : ⇑(h.eigenvectorBasis j) ≠ 0 := by
      exact fun he => h.eigenvectorBasis.toBasis.ne_zero j ((WithLp.ofLp_eq_zero 2).mp he)
    exact (reciprocal_eigen D hd hn hcnd c hc A hA _ (positive_shift h _ fun i =>
      hj i (Finset.mem_univ i)) _ h0 (h.mulVec_eigenvectorBasis j)).trans (hj a (Finset.mem_univ a))
  change 0 ≤ ∑ i, ∑ j, A i j * (q i * q j)
  rw [quad_form]
  simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg q

open MeasureTheory

lemma integrand_cnd {ι : Type} [Fintype ι] (D : ι → ι → ℝ)
    (hs : ∀ i j, D i j = D j i) (hd : ∀ i, D i i = 0) (hn : ∀ i j, 0 ≤ D i j)
    (hcnd : ∀ q : ι → ℝ, ∑ i, q i = 0 →
      (∑ i, ∑ j, D i j * (q i * q j)) ≤ 0)
    (p : ℝ) (hp : p ≠ 1) (q : ι → ℝ) (hq : ∑ i, q i = 0)
    (t : ℝ) (ht : 0 < t) :
    (∑ i, ∑ j, Real.rpowIntegrand₀₁ p t (D i j) * (q i * q j)) ≤ 0 := by
  calc
    _ = t ^ (p - 1) * ((∑ i, q i) * (∑ i, q i)) -
        t ^ p * (∑ i, ∑ j, (t + D i j)⁻¹ * (q i * q j)) := by
      rw [Real.rpowIntegrand₀₁_eq_sub hp ht, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 0 := by
      rw [hq, zero_mul, mul_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg ht.le _)
        (reciprocal_positive D hs hd hn hcnd t ht q))

lemma sqrt_cnd {ι : Type} [Fintype ι] (D : ι → ι → ℝ)
    (hs : ∀ i j, D i j = D j i) (hd : ∀ i, D i i = 0) (hn : ∀ i j, 0 ≤ D i j)
    (hcnd : ∀ q : ι → ℝ, ∑ i, q i = 0 →
      (∑ i, ∑ j, D i j * (q i * q j)) ≤ 0)
    (q : ι → ℝ) (hq : ∑ i, q i = 0) :
    (∑ i, ∑ j, Real.sqrt (D i j) * (q i * q j)) ≤ 0 := by
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)
  let g := fun i j t => Real.rpowIntegrand₀₁ (1 / 2) t (D i j) * (q i * q j)
  have hi (i j) : Integrable (g i j) (μ.restrict (Set.Ioi 0)) := by
    have h := (hμ (D i j) (hn i j)).1
    unfold IntegrableOn at h
    exact h.mul_const _
  calc
    _ = ∫ t in Set.Ioi 0, (∑ i, ∑ j, g i j t) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold g
      rw [Real.sqrt_eq_rpow, (hμ _ (hn i j)).2, integral_mul_const]
    _ ≤ 0 := setIntegral_nonpos measurableSet_Ioi fun t ht =>
      integrand_cnd D hs hd hn hcnd _ (by norm_num : (1 / 2 : ℝ) ≠ 1) q hq t ht

open scoped RealInnerProductSpace

lemma distance_sq_cnd {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ι → E) (q : ι → ℝ) (hq : ∑ i, q i = 0) :
    (∑ i, ∑ j, dist (x i) (x j) ^ 2 * (q i * q j)) ≤ 0 := by
  let v := ∑ i, q i • x i
  calc
    _ = (∑ i, ‖x i‖ ^ 2 * q i) * (∑ j, q j) -
        2 * ⟪v, v⟫ + (∑ i, q i) * (∑ j, ‖x j‖ ^ 2 * q j) := by
      unfold v
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, sum_inner]
      simp only [inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
      ring
    _ ≤ 0 := by
      rw [hq, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖v‖]

lemma distance_cnd {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ι → E) (q : ι → ℝ) (hq : ∑ i, q i = 0) :
    (∑ i, ∑ j, dist (x i) (x j) * (q i * q j)) ≤ 0 := by
  simpa only [Real.sqrt_sq dist_nonneg] using
    sqrt_cnd (fun i j => dist (x i) (x j) ^ 2) (fun i j => by rw [dist_comm])
      (fun i => by simp) (fun i j => sq_nonneg _) (distance_sq_cnd x) q hq

/-- Positivity holds on arbitrary finite subsets of a real Hilbert space. -/
lemma soft_coulomb {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (x : ι → E) (c : ℝ) (hc : 0 < c) (q : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, (dist (x i) (x j) + c)⁻¹ * (q i * q j) := by
  have h := reciprocal_positive (fun i j : S => dist (x i) (x j))
    (fun i j => dist_comm _ _) (fun i => dist_self _) (fun i j => dist_nonneg)
    (distance_cnd fun i : S => x i) c hc (fun i => q i)
  simp only [← Finset.sum_coe_sort S]
  simpa only [add_comm c] using h

lemma restore_diagonal :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    ∀ {N : ℕ} (S : Finset (Fin 3 → ℤ)) (A : (Fin 3 → ℤ) → Matrix (Fin N) (Fin N) ℂ),
      (∀ i ∈ S, (A i).PosSemidef) →
      (∑ i ∈ S, ∑ j ∈ S, W i j * (A i * A j).trace.re) ≤
        ∑ i ∈ S, ∑ j ∈ S, K i j * (A i * A j).trace.re := by
  intro c W K N S A ha
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right ?_ (positive_trace_pair (ha i hi) (ha j hj))
  unfold W K
  split_ifs
  · positivity
  · exact le_rfl

/-- Exact lattice comparison for two electrons, including
    noncommuting matrix weights and arbitrary spin mixing. -/
lemma lattice_two :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    ∀ B : ℝ, 0 ≤ B →
      (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ T, 0 ≤ q i) →
        (∑ i ∈ T, q i) = 1 →
        (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ (S : Finset (Fin 3 → ℤ)) (A : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i ∈ S, (A i).PosSemidef) → (∑ i ∈ S, A i) = 1 →
    (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
        B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) := by
  intro c W B hB ht S A ha hm
  apply (restore_diagonal S A ha).trans
  exact qubit_comparison _ B hB (lift_scalar B ht) S (soft_coulomb S c 4 (by norm_num)) A ha hm

open Matrix

/- Walsh signs split a positive weight into equally massive rank-one
   weights in a cube. The signs remove all cross terms in the sum. -/

lemma flip_sum {β : Type} [Fintype β] [DecidableEq β] (a b : β) (h : a ≠ b) :
    (∑ s : β → Bool, (if s a then (1 : ℂ) else -1) * star (if s b then (1 : ℂ) else -1)) = 0 := by
  let f := fun s : β → Bool =>
    (if s a then (1 : ℂ) else -1) * star (if s b then (1 : ℂ) else -1)
  let flip := fun (s : β → Bool) (x : β) => if x = a then !(s x) else s x
  have hi : Function.Involutive flip := by
    intro s
    funext x
    by_cases hx : x = a <;> simp [flip, hx]
  have hf (s) : f (flip s) = -f s := by
    cases ha : s a <;> simp [flip, f, h.symm, ha]
  have he := (Equiv.ofBijective flip hi.bijective).sum_comp f
  change ∑ s, f (flip s) = ∑ s, f s at he
  simp only [hf, Finset.sum_neg_distrib] at he
  change ∑ s, f s = 0
  have h0 : (2 : ℂ) * ∑ s, f s = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he.symm
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

lemma sign_system (N : ℕ) :
    ∃ w : (Fin 3 → Fin (2 ^ N)) → Fin N → ℂ,
      (∀ s k, w s k * star (w s k) = 1) ∧
      ∑ s, vecMulVec (w s) (star (w s)) =
        Fintype.card (Fin 3 → Fin (2 ^ N)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  let e : (Fin 3 → Fin (2 ^ N)) ≃ (Fin 3 × Fin N → Bool) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, pow_mul, mul_comm])
  let w := fun s k => if e s (0,k) then (1 : ℂ) else -1
  have hw (s k) : w s k * star (w s k) = 1 := by
    unfold w
    split <;> simp
  refine ⟨w, hw, ?_⟩
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, one_apply]
  simp only [vecMulVec_apply, Pi.star_apply]
  by_cases hij : i = j
  · subst j
    simp only [hw, if_true, Finset.sum_const, Finset.card_univ]
  · rw [if_neg hij, smul_zero]
    exact (e.sum_comp (fun s => (if s (0,i) then (1 : ℂ) else -1) *
      star (if s (0,j) then (1 : ℂ) else -1))).trans
        (flip_sum _ _ (by simpa using hij))

open Matrix

lemma orthogonal_columns {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ha : A.PosSemidef) :
    ∃ (X : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), X * Xᴴ = A ∧ Xᴴ * X = diagonal d := by
  let U : Matrix (Fin N) (Fin N) ℂ := ha.isHermitian.eigenvectorUnitary
  let d := RCLike.ofReal (K := ℂ) ∘ ha.isHermitian.eigenvalues
  let r := fun i => (Real.sqrt (ha.isHermitian.eigenvalues i) : ℂ)
  let D := diagonal r
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self ha.isHermitian.eigenvectorUnitary
  have hd : Dᴴ = D := by
    unfold D
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => by simp [r])
  have hs : D * D = diagonal d := by
    unfold D
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    change (Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ) = (ha.isHermitian.eigenvalues i : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha.eigenvalues_nonneg _)]
  refine ⟨U * D, d, ?_, ?_⟩
  · rw [conjTranspose_mul, hd, ← Matrix.mul_assoc, Matrix.mul_assoc U D D, hs]
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using ha.isHermitian.spectral_theorem.symm
  · rw [conjTranspose_mul, hd, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, one_mul, hs]

lemma sign_ensemble {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ha : A.PosSemidef) :
    ∃ v : (Fin 3 → Fin (2 ^ N)) → Fin N → ℂ,
      (∀ s, (vecMulVec (v s) (star (v s))).trace = A.trace) ∧
      ∑ s, vecMulVec (v s) (star (v s)) = Fintype.card (Fin 3 → Fin (2 ^ N)) • A := by
  obtain ⟨w, hw, hs⟩ := sign_system N
  obtain ⟨X, d, h1, h2⟩ := orthogonal_columns A ha
  let v := fun s => X *ᵥ w s
  have he (s) : vecMulVec (v s) (star (v s)) =
      X * vecMulVec (w s) (star (w s)) * Xᴴ := by
    unfold v
    rw [star_mulVec, mul_vecMulVec, vecMulVec_mul]
  refine ⟨v, fun s => ?_, ?_⟩
  · rw [he, Matrix.trace_mul_cycle, h2, ← h1, Matrix.trace_mul_comm X, h2, trace_diagonal]
    change (∑ i, (diagonal d * vecMulVec (w s) (star (w s))) i i) = _
    exact Finset.sum_congr rfl fun i _ => by
      rw [diagonal_mul, vecMulVec_apply, Pi.star_apply, hw, mul_one]
  · simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum, hs]
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, h1]

open Matrix

lemma rank_scale {N : ℕ} (v : Fin N → ℂ) (r : ℝ) :
    vecMulVec (r • v) (star (r • v)) = r ^ 2 • vecMulVec v (star v) := by
  rw [star_smul, star_trivial, smul_vecMulVec, vecMulVec_smul, smul_smul, sq]

lemma offset_count (n : ℕ) : Fintype.card (Fin 3 → Fin n) = n ^ 3 := by
  rw [Fintype.card_fun]
  simp

lemma split_weight {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ha : A.PosSemidef) :
    ∃ v : (Fin 3 → Fin (2 ^ N)) → Fin N → ℂ,
      (∑ s, vecMulVec (v s) (star (v s))) = A ∧
      ∀ s, (vecMulVec (v s) (star (v s))).trace =
        ((((2 ^ N : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ • A).trace := by
  obtain ⟨u, hu, hs⟩ := sign_ensemble A ha
  rw [offset_count] at hs
  let L := ((2 ^ N : ℕ) ^ 3 : ℕ)
  have hl : (0 : ℝ) < L := by unfold L; positivity
  let r := Real.sqrt (L : ℝ)⁻¹
  have hr : r ^ 2 = (L : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  refine ⟨fun s => r • u s, ?_, fun s => ?_⟩
  · simp only [rank_scale, ← Finset.smul_sum, hs, hr]
    change (L : ℝ)⁻¹ • L • A = A
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hl.ne']
  · rw [rank_scale, hr, trace_smul, trace_smul, hu]

lemma split_family {ι : Type} {N : ℕ} (S : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (ha : ∀ i ∈ S, (A i).PosSemidef) :
    ∃ v : ι → (Fin 3 → Fin (2 ^ N)) → Fin N → ℂ, ∀ i ∈ S,
      (∑ s, vecMulVec (v i s) (star (v i s))) = A i ∧
      ∀ s, (vecMulVec (v i s) (star (v i s))).trace =
        ((((2 ^ N : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ • A i).trace := by
  classical
  let A' := fun i => if i ∈ S then A i else 0
  have hp (i) : (A' i).PosSemidef := by
    by_cases hi : i ∈ S
    · simpa only [A', if_pos hi] using ha i hi
    · simp only [A', if_neg hi]
      exact Matrix.PosSemidef.zero
  choose v hv using fun i => split_weight _ (hp i)
  exact ⟨v, fun i hi => by simpa only [A', if_pos hi] using hv i⟩

lemma base_unique {n : ℕ} (x y : ℤ) (s t : Fin n)
    (h : (n : ℤ) * x + (s : ℤ) = (n : ℤ) * y + (t : ℤ)) : x = y ∧ s = t := by
  have hs : (s : ℤ) < (n : ℤ) := by exact_mod_cast s.isLt
  have ht : (t : ℤ) < (n : ℤ) := by exact_mod_cast t.isLt
  have hn : 0 ≤ (n : ℤ) := by positivity
  have he : x = y := by
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have hh := mul_le_mul_of_nonneg_left (show x + 1 ≤ y by omega) hn
      nlinarith [(show (0 : ℤ) ≤ (t : ℤ) by positivity)]
    · exact hxy
    · have hh := mul_le_mul_of_nonneg_left (show y + 1 ≤ x by omega) hn
      nlinarith [(show (0 : ℤ) ≤ (s : ℤ) by positivity)]
  subst y
  exact ⟨rfl, by omega⟩

lemma base_injective (n : ℕ) :
    let F := fun p : (Fin 3 → ℤ) × (Fin 3 → Fin n) => fun j => (n : ℤ) * p.1 j + (p.2 j : ℤ)
    Function.Injective F := by
  intro F
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hx (a) := base_unique (i a) (j a) (s a) (t a) (congrFun h a)
  exact Prod.ext (funext fun a => (hx a).1) (funext fun a => (hx a).2)

lemma box_bound {n : ℕ} (hn : 0 < n) (s t : Fin 3 → Fin n) :
    let δ := fun v : Fin 3 → Fin n => (WithLp.toLp 2 (fun a => (v a : ℝ)) : E3)
    dist (δ s) (δ t) ≤ 2 * (n - 1 : ℝ) := by
  intro δ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by linarith, le_trans (Finset.sum_le_sum (g := fun _ => ((n : ℝ) - 1) ^ 2) ?_) ?_⟩
  · intro a _
    change dist (s a : ℝ) (t a : ℝ) ^ 2 ≤ _
    have hh (v : Fin n) : (0 : ℝ) ≤ v.val ∧ (v.val : ℝ) ≤ (n : ℝ) - 1 := by
      refine ⟨by positivity, le_sub_iff_add_le.mpr ?_⟩
      exact_mod_cast (show v.val + 1 ≤ n by omega)
    rw [Real.dist_eq]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [abs_le]
    constructor <;> linarith [hh (s a), hh (t a)]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - 1)]

lemma refined_weight (n : ℕ) (hn : 0 < n) :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    let F := fun p : (Fin 3 → ℤ) × (Fin 3 → Fin n) => fun j => (n : ℤ) * p.1 j + (p.2 j : ℤ)
    ∀ i j s t, K i j / n ≤ K (F (i,s)) (F (j,t)) := by
  intro c K F i j s t
  let δ := fun v : Fin 3 → Fin n => (WithLp.toLp 2 (fun a => (v a : ℝ)) : E3)
  have hf (k u) : c (F (k, u)) = (n : ℝ) • c k + δ u := by
    ext a
    change (((n : ℤ) * k a + (u a : ℤ) : ℤ) : ℝ) = n * (k a : ℝ) + (u a : ℝ)
    push_cast
    rfl
  have hδ : dist (δ s) (δ t) ≤ 2 * ((n : ℝ) - 1) := box_bound hn s t
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : dist ((n : ℝ) • c i) ((n : ℝ) • c j) = n * dist (c i) (c j) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
  unfold K
  rw [← one_div, div_div, ← one_div, hf, hf]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [dist_add_add_le ((n : ℝ) • c i) (δ s) ((n : ℝ) • c j) (δ t)]

lemma overlap_blocks {N : ℕ} {κ : Type} [Fintype κ]
    (A B : κ → Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (K : κ → κ → ℝ) (W n : ℝ) (hw : ∀ i j, W / n ≤ K i j) :
    W * (Matrix.trace ((∑ i, A i) * (∑ j, B j))).re / n ≤
      ∑ i, ∑ j, K i j * (Matrix.trace (A i * B j)).re := by
  rw [mul_div_right_comm, Matrix.sum_mul]
  simp only [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hw i j) (positive_trace_pair (ha i) (hb j))

lemma refined_energy {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (G : ι → κ → Matrix (Fin N) (Fin N) ℂ)
    (hp : ∀ i a, (G i a).PosSemidef)
    (hs : ∀ i, (∑ a, G i a) = A i)
    (K : ι → ι → ℝ) (L : ι × κ → ι × κ → ℝ) (n : ℝ)
    (hw : ∀ i j s t, K i j / n ≤ L (i,s) (j,t)) :
    (∑ i, ∑ j, K i j * (Matrix.trace (A i * A j)).re) / n ≤
      ∑ u : ι × κ, ∑ v : ι × κ,
        L u v * (Matrix.trace (G u.1 u.2 * G v.1 v.2)).re := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Fintype.sum_prod_type (α₁ := ι) (α₂ := κ)]
  rw [Finset.sum_div, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← hs i, ← hs j]
  exact overlap_blocks (G i) (G j) (hp i) (hp j) (fun a b => L (i,a) (j,b))
    (K i j) n (hw i j)

lemma refined_cost {ι : Type} [Fintype ι] {n N : ℕ} (hn : 0 < n)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (ha : ∀ i, (A i).PosSemidef)
    (G : ι → (Fin 3 → Fin n) → Matrix (Fin N) (Fin N) ℂ)
    (hs : ∀ i s, (G i s).trace = ((((n ^ 3 : ℕ) : ℝ)⁻¹) • A i).trace) :
    (∑ u : ι × (Fin 3 → Fin n), (G u.1 u.2).trace.re ^ (4 / 3 : ℝ)) =
      (∑ i, (A i).trace.re ^ (4 / 3 : ℝ)) / n := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hs, Finset.sum_const, Finset.card_univ, offset_count, nsmul_eq_mul]
  exact split_cost (ha i) n hn

open Matrix

lemma pure_product {N : ℕ} (v w : Fin N → ℂ) :
    (vecMulVec v (star v) * vecMulVec w (star w)).trace.re = ‖star v ⬝ᵥ w‖ ^ 2 := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v (star w), Matrix.star_dotProduct w v, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma gram_projector {ι : Type} [Fintype ι] {N : ℕ}
    (v : ι → Fin N → ℂ) (hv : ∑ i, vecMulVec (v i) (star (v i)) = 1) :
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P * P = P ∧ P.trace.re = N ∧
      (∀ i, P i i = (vecMulVec (v i) (star (v i))).trace) ∧
      ∀ i j, ‖P i j‖ ^ 2 =
        (vecMulVec (v i) (star (v i)) * vecMulVec (v j) (star (v j))).trace.re := by
  let X : Matrix (Fin N) ι ℂ := Matrix.of fun a i => v i a
  have hX : X * Xᴴ = 1 := by
    rw [← hv]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => rfl
  have he (i j) : (Xᴴ * X) i j = star (v i) ⬝ᵥ v j := rfl
  refine ⟨Xᴴ * X, Matrix.isHermitian_conjTranspose_mul_self X, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ X, hX, Matrix.mul_one]
  · rw [Matrix.trace_mul_comm, hX, Matrix.trace_one]
    simp
  · intro i
    rw [he, trace_vecMulVec, dotProduct_comm]
  · intro i j
    rw [he, pure_product]

lemma small_diagonal {ι : Type} [Fintype ι] {N : ℕ}
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (ha : ∀ i, (A i).PosSemidef)
    (hm : ∑ i, A i = 1) (i : ι) :
    (A i).trace.re ≤ N := by
  have hs : ∑ j, (A j).trace.re = N := by
    rw [← Complex.re_sum, ← trace_sum, hm, Matrix.trace_one]
    simp
  exact (Finset.single_le_sum (f := fun j => (A j).trace.re)
    (fun j _ => (Complex.nonneg_iff.mp (ha j).trace_nonneg).1) (Finset.mem_univ i)).trans hs.le

lemma split_diagonal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (h : A.trace.re ≤ N) :
    (((((2 ^ N : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ • A).trace).re ≤ (4 ^ N : ℝ)⁻¹ := by
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, inv_mul_eq_div, ← one_div]
  have hN : (N : ℝ) < 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, show (4 : ℝ) ^ N = (2 ^ N) ^ 2 by rw [← pow_mul, mul_comm N, pow_mul]; norm_num]
  exact (mul_le_mul_of_nonneg_right (h.trans hN.le) (by positivity)).trans_eq (by ring)

open Matrix

lemma scalar_injection {ι α : Type} (W : α → α → ℝ) (B : ℝ)
    (ht : ∀ (T : Finset α) (q : α → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (x : ι → α) (hx : Function.Injective x)
    (T : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ T, 0 ≤ q i) (h1 : ∑ i ∈ T, q i = 1) :
    (∑ i ∈ T, ∑ j ∈ T, W (x i) (x j) * (q i * q j)) ≤
      B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ) := by
  classical
  let p := Function.extend x q 0
  have hp (i) : p (x i) = q i := hx.extend_apply q 0 i
  have hn (i) (hi : i ∈ T.image x) : 0 ≤ p i := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    rw [hp]
    exact hq k hk
  have he : ∑ i ∈ T.image x, p i = 1 := by
    rw [Finset.sum_image hx.injOn]
    simpa only [hp] using h1
  simpa only [Finset.sum_image hx.injOn, hp] using ht (T.image x) p hn he

lemma apply_projector (K : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, K i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (N : ℕ)
    (hpr :
    ∀ (ι : Type) [Fintype ι] (x : ι → Fin 3 → ℤ), Function.Injective x →
    ∀ P : Matrix ι ι ℂ, P.IsHermitian → P * P = P → P.trace.re = N →
    (∀ i, (P i i).re ≤ (4 ^ N : ℝ)⁻¹) →
    (¬ ∃ (d : ℕ) (b : Fin d → ι → ℝ), (∀ a i, 0 ≤ b a i) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ∑ a, b a i * b a j) →
    (∃ v : ι → Fin N → ℂ,
      (∀ i, (P i i).re = (Matrix.vecMulVec (v i) (star (v i))).trace.re) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ‖star (v i) ⬝ᵥ v j‖ ^ 2) →
    (∑ i, ∑ j, K (x i) (x j) * ‖P i j‖ ^ 2) ≤
      B * ∑ i, (P i i).re ^ (4 / 3 : ℝ))
    {ι : Type} [Fintype ι] (x : ι → Fin 3 → ℤ) (hx : Function.Injective x)
    (v : ι → Fin N → ℂ) (hv : ∑ i, vecMulVec (v i) (star (v i)) = 1)
    (hl : ∀ i, (vecMulVec (v i) (star (v i))).trace.re ≤ (4 ^ N : ℝ)⁻¹) :
    let G := fun i => vecMulVec (v i) (star (v i))
    (∑ i, ∑ j, K (x i) (x j) * (G i * G j).trace.re) ≤
      B * ∑ i, (G i).trace.re ^ (4 / 3 : ℝ) := by
  classical
  intro G
  obtain ⟨P, hp, he, hr, hd, hm⟩ := gram_projector v hv
  by_cases h :
    (∃ (d : ℕ) (b : Fin d → ι → ℝ), (∀ a i, 0 ≤ b a i) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ∑ a, b a i * b a j)
  · obtain ⟨d, b, hb, hs⟩ := h
    exact cp_comparison (fun i j => K (x i) (x j)) B hB (scalar_injection K B ht x hx)
      Finset.univ G (fun i _ => posSemidef_vecMulVec_self_star _) hv b
      (fun a i _ => hb a i) (fun i _ j _ => (hm i j).symm.trans (hs i j))
  · have hP := hpr ι x hx P hp he hr (fun i => by rw [hd]; exact hl i) h
      ⟨v, fun i => congrArg Complex.re (hd i), fun i j => (hm i j).trans (pure_product _ _)⟩
    simpa only [hm, hd] using hP

open Matrix

/-- A counterexample in dimension N would give a single projection
    on the sites with every diagonal entry at most 4^(-N). -/
lemma projector_transfer :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    ∀ B : ℝ, 0 ≤ B →
      (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ T, 0 ≤ q i) →
        (∑ i ∈ T, q i) = 1 →
        (∑ i ∈ T, ∑ j ∈ T, K i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ N : ℕ,
    (∀ (ι : Type) [Fintype ι] (x : ι → Fin 3 → ℤ), Function.Injective x →
    ∀ P : Matrix ι ι ℂ, P.IsHermitian → P * P = P → P.trace.re = N →
    (∀ i, (P i i).re ≤ (4 ^ N : ℝ)⁻¹) →
    (¬ ∃ (d : ℕ) (b : Fin d → ι → ℝ), (∀ a i, 0 ≤ b a i) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ∑ a, b a i * b a j) →
    (∃ v : ι → Fin N → ℂ,
      (∀ i, (P i i).re = (Matrix.vecMulVec (v i) (star (v i))).trace.re) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ‖star (v i) ⬝ᵥ v j‖ ^ 2) →
    (∑ i, ∑ j, K (x i) (x j) * ‖P i j‖ ^ 2) ≤
      B * ∑ i, (P i i).re ^ (4 / 3 : ℝ)) →
    ∀ (ι : Type) [Fintype ι] (y : ι → Fin 3 → ℤ), Function.Injective y →
    ∀ A : ι → Matrix (Fin N) (Fin N) ℂ,
      (∀ i, (A i).PosSemidef) → (∑ i, A i) = 1 →
      (∑ i, ∑ j, K (y i) (y j) * (A i * A j).trace.re) ≤
        B * ∑ i, (A i).trace.re ^ (4 / 3 : ℝ) := by
  intro c K B hB ht N hpr ι inst y hy A ha hm
  classical
  let n := 2 ^ N
  have hn : 0 < n := by unfold n; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨v, hv⟩ := split_family Finset.univ A (fun i _ => ha i)
  let G := fun (i : ι) (s : Fin 3 → Fin n) => vecMulVec (v i s) (star (v i s))
  have hp (i s) : (G i s).PosSemidef := posSemidef_vecMulVec_self_star _
  have hs (i) : ∑ s, G i s = A i := (hv i (Finset.mem_univ i)).1
  have hc (i s) : (G i s).trace = (((n ^ 3 : ℕ) : ℝ)⁻¹ • A i).trace :=
    (hv i (Finset.mem_univ i)).2 s
  have hg : ∑ u : ι × (Fin 3 → Fin n), G u.1 u.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hs, hm]
  have hl (i s) : (G i s).trace.re ≤ (4 ^ N : ℝ)⁻¹ := by
    rw [hc]
    exact split_diagonal _ (small_diagonal A ha hm i)
  let F := fun p : (Fin 3 → ℤ) × (Fin 3 → Fin n) => fun j => (n : ℤ) * p.1 j + (p.2 j : ℤ)
  let x := fun u : ι × (Fin 3 → Fin n) => F (y u.1, u.2)
  have hx : Function.Injective x := by
    intro a b h
    have hi : Function.Injective F := base_injective n
    have he : (y a.1, a.2) = (y b.1, b.2) := hi h
    exact Prod.ext (hy (Prod.mk.inj he).1) (Prod.mk.inj he).2
  have htest :
      (∑ u : ι × (Fin 3 → Fin n), ∑ w : ι × (Fin 3 → Fin n),
        K (x u) (x w) * (G u.1 u.2 * G w.1 w.2).trace.re) ≤
      B * ∑ u : ι × (Fin 3 → Fin n), (G u.1 u.2).trace.re ^ (4 / 3 : ℝ) :=
    apply_projector K B hB ht N hpr x hx (fun u => v u.1 u.2) hg (fun u => hl u.1 u.2)
  rw [refined_cost hn A ha G hc, ← mul_div_assoc] at htest
  apply (div_le_div_iff_of_pos_right hn').mp
  exact (refined_energy A G hp hs (fun i j => K (y i) (y j))
    (fun u w => K (x u) (x w)) n (fun i j => refined_weight n hn (y i) (y j))).trans htest

/- A finite cubature on the complex two-dimensional projective space.
   Phases are eighth roots of unity. All moments through order seven
   can be computed using only finite sums. -/

lemma phase_self {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) :
    ζ * star ζ = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hζ.norm'_eq_one (by decide)]
  norm_num

lemma phase_cross {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8)
    (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (∑ s : Fin 8, (ζ ^ s.val) ^ i * (star (ζ ^ s.val)) ^ j) =
      if i = j then (8 : ℂ) else 0 := by
  let w := ζ ^ i * (star ζ) ^ j
  have he (s : Fin 8) : (ζ ^ s.val) ^ i * (star (ζ ^ s.val)) ^ j = w ^ s.val := by
    unfold w
    rw [star_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_comm s.val i, mul_comm s.val j]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun n => w ^ n)]
  split_ifs with h
  · have hw : w = 1 := by
      unfold w
      rw [h, ← mul_pow, phase_self hζ, one_pow]
    simp [hw]
  · have hw : w ^ 8 = 1 := by
      unfold w
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j,
        pow_mul, pow_mul, ← star_pow, hζ.pow_eq_one]
      simp
    have hn : w ≠ 1 := by
      intro heq
      apply h
      apply hζ.pow_inj hi hj
      have hs : w * ζ ^ j = ζ ^ i := by
        unfold w
        rw [mul_assoc, mul_comm ((star ζ) ^ j), ← mul_pow, phase_self hζ, one_pow, mul_one]
      simpa only [heq, one_mul] using hs.symm
    exact (mul_eq_zero.mp ((geom_sum_mul w 8).trans (sub_eq_zero.mpr hw))).resolve_right
      (sub_ne_zero.mpr hn)

lemma phase_monomial {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) (z : ℂ)
    (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (∑ s : Fin 8, (ζ ^ s.val * z) ^ i * (star (ζ ^ s.val * z)) ^ j) =
      if i = j then (8 : ℂ) * (↑(‖z‖ ^ 2) : ℂ) ^ i else 0 := by
  calc
    _ = (∑ s : Fin 8, (ζ ^ s.val) ^ i * (star (ζ ^ s.val)) ^ j) * (z ^ i * star z ^ j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_mul, mul_pow, mul_pow]
      ring
    _ = _ := by
      rw [phase_cross hζ i j hi hj]
      split_ifs with h
      · rw [h, ← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [zero_mul]

lemma phase_moment {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) (z : ℂ)
    {j : ℕ} (hj : j < 8) :
    (∑ s : Fin 8, (2 * (ζ ^ s.val * z).re) ^ j) =
    8 * (∑ i ∈ Finset.range (j + 1),
      if i = j - i then (‖z‖ ^ 2) ^ i * (j.choose i : ℝ) else 0) := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  have hl (s : Fin 8) : (↑((2 * (ζ ^ s.val * z).re) ^ j) : ℂ) =
      ∑ i ∈ Finset.range (j + 1), (ζ ^ s.val * z) ^ i * star (ζ ^ s.val * z) ^ (j - i) *
        (j.choose i : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.add_conj, add_pow]
    rfl
  simp only [hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := Finset.mem_range.mp hi
  rw [← Finset.sum_mul, phase_monomial hζ z i (j-i) (by omega) (by omega)]
  split_ifs <;> push_cast <;> ring

lemma phase_polynomial {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) (x : ℝ) (z : ℂ)
    {k : ℕ} (hk : k < 8) :
    (∑ s : Fin 8, (x + 2 * (ζ ^ s.val * z).re) ^ k) / 8 =
    (∑ j ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (j + 1),
          if i = j - i then (‖z‖ ^ 2) ^ i * (j.choose i : ℝ) else 0) *
          x ^ (k - j) * (k.choose j : ℝ)) := by
  simp only [add_comm x, add_pow (2 * _ : ℝ) x k]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := Finset.mem_range.mp hj
  rw [← Finset.sum_mul, ← Finset.sum_mul, phase_moment hζ z (by omega : j < 8)]
  ring

set_option maxHeartbeats 1400000 in
lemma scalar_phase_polynomial (a b : ℝ) (k : ℕ) (hk : k < 8) :
    (∑ j ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (j + 1),
          if i = j - i then (a * b) ^ i * (j.choose i : ℝ) else 0) *
          (a + b) ^ (k - j) * (k.choose j : ℝ)) =
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 * a ^ j * b ^ (k - j)) := by
  interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose] <;> ring

lemma phase_add (a b u : ℂ) (h : ‖u‖ = 1) :
    ‖a + u * b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (u * (b * star a)).re := by
  rw [add_comm a, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    norm_mul, h, one_mul, Complex.normSq_eq_norm_sq, Complex.star_def, mul_assoc, add_comm (‖b‖ ^ 2)]

lemma phase_scalar {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) (a b : ℂ)
    {k : ℕ} (hk : k < 8) :
    (∑ s : Fin 8, (‖a + ζ ^ s.val * b‖ ^ 2) ^ k) / 8 =
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 * (‖a‖ ^ 2) ^ j * (‖b‖ ^ 2) ^ (k - j)) := by
  have h (s : Fin 8) : ‖ζ ^ s.val‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one (by decide), one_pow]
  have he : ‖b * star a‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_mul, norm_star, mul_pow, mul_comm]
  simp only [phase_add a b _ (h _)]
  rw [phase_polynomial hζ _ _ hk]
  simp only [he]
  exact scalar_phase_polynomial _ _ k hk

lemma scale_norm (u : ℝ) (hu : 0 ≤ u) (a : ℂ) :
    ‖(Real.sqrt u : ℂ) * a‖ ^ 2 = u * ‖a‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu]

lemma weighted_phase {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) (a b : ℂ)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) {k : ℕ} (hk : k < 8) :
    (∑ s : Fin 8, (‖(Real.sqrt u : ℂ) * a +
      ζ ^ s.val * ((Real.sqrt (1 - u) : ℂ) * b)‖ ^ 2) ^ k) / 8 =
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 *
      (u * ‖a‖ ^ 2) ^ j * ((1 - u) * ‖b‖ ^ 2) ^ (k - j) := by
  rw [phase_scalar hζ _ _ hk]
  simp only [scale_norm u hu, scale_norm _ (sub_nonneg.mpr hu')]

/- Positive ten-node closed Newton-Cotes rule. Only moments of real
   monomials through degree eight are needed here. -/

set_option maxHeartbeats 2000000 in
lemma radial_nodes :
    ∃ (w u : Fin 10 → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ 1) ∧
    ∀ j : ℕ, j ≤ 8 → ∑ i, w i * u i ^ j = 1 / ((j : ℝ) + 1) := by
  let w := fun i : Fin 10 =>
    (![2857, 15741, 1080, 19344, 5778, 5778, 19344, 1080, 15741, 2857] i : ℝ) / 89600
  let u := fun i : Fin 10 => (i.val : ℝ) / 9
  refine ⟨w, u, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [w]
  · intro i
    unfold u
    positivity
  · intro i
    have hv : (i.val : ℝ) ≤ 9 := by exact_mod_cast (show i.val ≤ 9 by omega)
    unfold u
    linarith
  · intro j hj
    interval_cases j <;> norm_num [w, u, Fin.sum_univ_succ]

lemma beta_moment {γ : Type} [Fintype γ] (w u : γ → ℝ)
    (h : ∀ j : ℕ, j ≤ 8 → ∑ i, w i * u i ^ j = 1 / ((j : ℝ) + 1))
    (j l : ℕ) (hj : j + l ≤ 8) :
    ∑ i, w i * (u i ^ j * (1 - u i) ^ l) =
      (j.factorial : ℝ) * l.factorial / (j + l + 1).factorial := by
  induction l generalizing j with
  | zero =>
    simp only [pow_zero, mul_one, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, h j (by omega)]
    rw [Nat.factorial_succ]
    push_cast
    have hj' : (0 : ℝ) < j.factorial := by positivity
    field_simp
  | succ l ih =>
    have hh :
        (∑ i, w i * (u i ^ j * (1 - u i) ^ (l + 1))) =
        (∑ i, w i * (u i ^ j * (1 - u i) ^ l)) -
        (∑ i, w i * (u i ^ (j + 1) * (1 - u i) ^ l)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ, pow_succ]; ring
    rw [hh, ih j (by omega), ih (j + 1) (by omega),
      show j + 1 + l = j + l + 1 by omega, show j + (l + 1) = j + l + 1 by omega,
      Nat.factorial_succ j, Nat.factorial_succ l, Nat.factorial_succ (j + l + 1)]
    push_cast
    have hn : (0 : ℝ) < (j + l + 1).factorial := by positivity
    field_simp
    ring

lemma radial_first {γ : Type} [Fintype γ] (w u : γ → ℝ)
    (h : ∀ j : ℕ, j ≤ 8 → ∑ i, w i * u i ^ j = 1 / ((j : ℝ) + 1))
    {k j : ℕ} (hk : k < 8) (hj : j ≤ k) :
    (k.choose j : ℝ) * (∑ i, w i * (u i ^ j * (1 - u i) ^ (k - j))) =
      1 / (k + 1 : ℝ) := by
  rw [beta_moment w u h j (k-j) (by omega), Nat.add_sub_of_le hj, Nat.factorial_succ,
    ← mul_div_assoc, ← mul_assoc]
  have he : (k.choose j : ℝ) * j.factorial * (k - j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  rw [he]
  push_cast
  have hf : (0 : ℝ) < k.factorial := by positivity
  field_simp

lemma radial_second {γ : Type} [Fintype γ] (w u : γ → ℝ)
    (h : ∀ j : ℕ, j ≤ 8 → ∑ i, w i * u i ^ j = 1 / ((j : ℝ) + 1))
    {k j : ℕ} (hk : k < 8) (hj : j ≤ k) :
    (k.choose j : ℝ) *
      (∑ i, (2 * (1 - u i) * w i) * (u i ^ j * (1 - u i) ^ (k - j))) =
      2 / ((k : ℝ) + 1) / (k + 2 : ℝ) * ((k - j : ℕ) + 1 : ℝ) := by
  have heq :
      (∑ i, (2 * (1 - u i) * w i) * (u i ^ j * (1 - u i) ^ (k - j))) =
      2 * ∑ i, w i * (u i ^ j * (1 - u i) ^ (k - j + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ (1 - u i)]; ring
  rw [heq, beta_moment w u h j (k-j+1) (by omega),
    show j + (k - j + 1) = k + 1 by omega, Nat.factorial_succ (k - j),
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  have he : (k.choose j : ℝ) * j.factorial * (k - j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  simp only [Nat.cast_succ, Nat.cast_mul]
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
  field_simp
  linear_combination he

set_option maxHeartbeats 600000 in
lemma compose_phase {γ δ : Type} [Fintype γ] [Fintype δ]
    (w u : γ → ℝ) (p : δ → ℝ) (a : ℂ) (b : δ → ℂ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    {k : ℕ} (hk : k < 8) (B : ℝ) (C : ℕ → ℝ) (D : ℝ)
    (hb : ∀ r ≤ k, ∑ j, p j * (‖b j‖ ^ 2) ^ r = C r * B ^ r)
    (hc : ∀ m ≤ k, (k.choose m : ℝ) *
      (∑ i, w i * (u i ^ m * (1 - u i) ^ (k - m))) * C (k - m) = D) :
    (∑ v : γ × δ × Fin 8, (w v.1 * p v.2.1 / 8) *
      (‖(Real.sqrt (u v.1) : ℂ) * a + ζ ^ v.2.2.val *
        ((Real.sqrt (1 - u v.1) : ℂ) * b v.2.1)‖ ^ 2) ^ k) =
      D * (‖a‖ ^ 2 + B) ^ k := by
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, ∑ m ∈ Finset.range (k + 1), w i * p j *
        ((k.choose m : ℝ) ^ 2 * (u i * ‖a‖ ^ 2) ^ m * ((1-u i) * ‖b j‖ ^ 2) ^ (k-m)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← weighted_phase hζ a (b j) _ (hu i) (hu' i) hk]
      ring
    _ = ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) ^ 2 * (‖a‖ ^ 2) ^ m *
        (∑ i, w i * (u i ^ m * (1-u i) ^ (k-m))) *
        (∑ j, p j * (‖b j‖ ^ 2) ^ (k-m)) := by
      simp only [Finset.sum_comm (s := (Finset.univ : Finset δ)) (t := Finset.range (k+1))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum (s := (Finset.univ : Finset γ)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hb _ (Nat.sub_le _ _), ← hc m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
      ring

lemma quadrature_two {γ : Type} [Fintype γ] (w u : γ → ℝ)
    (h : ∀ j : ℕ, j ≤ 8 → ∑ i, w i * u i ^ j = 1 / ((j : ℝ) + 1))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (a b : ℂ) {k : ℕ} (hk : k < 8) :
    (∑ v : γ × Unit × Fin 8, w v.1 / 8 *
      (‖(Real.sqrt (u v.1) : ℂ) * a + ζ ^ v.2.2.val *
        ((Real.sqrt (1 - u v.1) : ℂ) * b)‖ ^ 2) ^ k) =
      1 / (k + 1 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ k := by
  simpa only [mul_one] using
    compose_phase w u (fun _ : Unit => 1) a (fun _ => b) hζ hu hu' hk
      (‖b‖ ^ 2) (fun _ => 1) (1 / (k + 1 : ℝ))
      (by intro r _; simp)
      (by intro m hm; rw [mul_one, radial_first w u h hk hm])

/- A positive cubature for the unitarily invariant measure of total
    mass three on complex lines. It integrates powers through seven. -/
set_option maxHeartbeats 850000 in
lemma quadrature_three :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (L : Ω → (Fin 3 → ℂ) → ℂ),
      (∀ i, 0 ≤ w i) ∧ (∀ i (x y : Fin 3 → ℂ) (r : ℂ), L i (x + r • y) = L i x + r * L i y) ∧
      (∀ (x : Fin 3 → ℂ) (k : ℕ), k < 8 →
        (∑ i, w i * (‖L i x‖ ^ 2) ^ k) =
          6 / (k + 1 : ℝ) / (k + 2 : ℝ) * (∑ a, ‖x a‖ ^ 2) ^ k) := by
  obtain ⟨w, u, hw, hu, hu', h⟩ := radial_nodes
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 8 := ⟨_, Complex.isPrimitiveRoot_exp 8 (by decide)⟩
  let δ := Fin 10 × Unit × Fin 8
  let p := fun v : δ => w v.1 / 8
  let b := fun (x : Fin 3 → ℂ) (v : δ) =>
    (Real.sqrt (u v.1) : ℂ) * x 1 + ζ ^ v.2.2.val *
      ((Real.sqrt (1 - u v.1) : ℂ) * x 2)
  let W := fun i => 2 * (1 - u i) * w i
  let Ω := Fin 10 × δ × Fin 8
  let L := fun (v : Ω) (x : Fin 3 → ℂ) =>
    (Real.sqrt (u v.1) : ℂ) * x 0 + ζ ^ v.2.2.val *
      ((Real.sqrt (1 - u v.1) : ℂ) * b x v.2.1)
  refine ⟨Ω, inferInstance, fun v => 3 * (W v.1 * p v.2.1 / 8), L, ?_, ?_, ?_⟩
  · intro v
    have h1 := sub_nonneg.mpr (hu' v.1)
    have h2 := hw v.1
    have h3 := hw v.2.1.1
    unfold W p
    positivity
  · intro i x y r
    simp only [L, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  intro x k hk
  have hc (m : ℕ) (hm : m ≤ k) :
      (k.choose m : ℝ) * (∑ i, W i * (u i ^ m * (1 - u i) ^ (k - m))) *
        (1 / ((k - m : ℕ) + 1 : ℝ)) = 2 / (k + 1 : ℝ) / (k + 2 : ℝ) := by
    rw [radial_second w u h hk hm]
    field_simp
  have hq := compose_phase W u p (x 0) (b x) hζ hu hu' hk (‖x 1‖ ^ 2 + ‖x 2‖ ^ 2)
    (fun r => 1 / (r + 1 : ℝ)) (2 / (k + 1 : ℝ) / (k + 2 : ℝ))
    (fun r hr => quadrature_two w u h hζ hu hu' (x 1) (x 2) (hr.trans_lt hk)) hc
  simp only [mul_assoc (3 : ℝ), ← Finset.mul_sum, Fin.sum_univ_three]
  unfold L
  rw [hq, add_assoc (‖x 0‖ ^ 2)]
  ring

lemma phase_vector (x y : Fin 3 → ℂ)
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1)
    (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, ‖(x + (z * (Real.sqrt t : ℂ)) • y) a‖ ^ 2) =
    1 + t + 2 * (z * ((Real.sqrt t : ℂ) * (star x ⬝ᵥ y))).re := by
  have hs (a : Fin 3) :
      ‖(x + (z * (Real.sqrt t : ℂ)) • y) a‖ ^ 2 =
      (‖x a‖ ^ 2 + t * ‖y a‖ ^ 2) +
        2 * (z * ((Real.sqrt t : ℂ) * (star (x a) * y a))).re := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [phase_add _ _ _ hz, scale_norm _ ht, mul_assoc _ (y a), mul_comm (y a)]
  simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_one, dotProduct,
    Pi.star_apply, ← Complex.re_sum]

set_option maxHeartbeats 900000 in
lemma polarize_design {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (L : Ω → (Fin 3 → ℂ) → ℂ)
    (hl : (∀ i (x y : Fin 3 → ℂ) (r : ℂ), L i (x + r • y) = L i x + r * L i y))
    (hq : (∀ (x : Fin 3 → ℂ) (k : ℕ), k < 8 →
        (∑ i, w i * (‖L i x‖ ^ 2) ^ k) =
          6 / (k + 1 : ℝ) / (k + 2 : ℝ) * (∑ a, ‖x a‖ ^ 2) ^ k))
    (x y : Fin 3 → ℂ)
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1)
    (k : ℕ) (hk : k < 8) (t : ℝ) (ht : 0 ≤ t) :
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 * t ^ (k-j) *
      (∑ i, w i * ((‖L i x‖ ^ 2) ^ j * (‖L i y‖ ^ 2) ^ (k-j)))) =
    6 / (k + 1 : ℝ) / (k + 2 : ℝ) * (∑ j ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (j + 1),
          if i = j - i then (t * ‖star x ⬝ᵥ y‖ ^ 2) ^ i * (j.choose i : ℝ) else 0) *
          (1+t) ^ (k - j) * (k.choose j : ℝ)) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 8 := ⟨_, Complex.isPrimitiveRoot_exp 8 (by decide)⟩
  let v := fun s : Fin 8 => x + (ζ ^ s.val * (Real.sqrt t : ℂ)) • y
  have hz (s : Fin 8) : ‖ζ ^ s.val‖ = 1 := by
    rw [norm_pow, hζ.norm'_eq_one (by decide), one_pow]
  calc
    _ = (∑ s : Fin 8, ∑ i, w i * (‖L i (v s)‖ ^ 2) ^ k) / 8 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 8))), Finset.sum_div]
      simp only [Finset.mul_sum (s := (Finset.univ : Finset Ω))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v, hl, mul_assoc (ζ ^ _) (Real.sqrt t : ℂ)]
      rw [← Finset.mul_sum, mul_div_assoc, phase_scalar hζ _ _ hk, scale_norm t ht,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow t]
      ring
    _ = _ := by
      simp only [hq _ k hk, v, phase_vector x y hx hy _ (hz _) t ht]
      rw [← Finset.mul_sum, mul_div_assoc, phase_polynomial hζ _ _ hk, scale_norm t ht]

/- Extract the coefficients of t, t, t³ by rational interpolation.
   The coefficients include division by the squared binomial. -/

set_option maxHeartbeats 500000 in
lemma polarize_2 {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (L : Ω → (Fin 3 → ℂ) → ℂ)
    (hl : (∀ i (x y : Fin 3 → ℂ) (r : ℂ), L i (x + r • y) = L i x + r * L i y))
    (hq : (∀ (x : Fin 3 → ℂ) (k : ℕ), k < 8 →
        (∑ i, w i * (‖L i x‖ ^ 2) ^ k) =
          6 / (k + 1 : ℝ) / (k + 2 : ℝ) * (∑ a, ‖x a‖ ^ 2) ^ k))
    (x y : Fin 3 → ℂ)
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) :
    ∑ i, w i * ((‖L i x‖ ^ 2) * (‖L i y‖ ^ 2)) = (1 + ‖star x ⬝ᵥ y‖ ^ 2) / 4 := by
  have e := polarize_design w L hl hq x y hx hy 2 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose] at e
  linear_combination
    (-3/8) * e 0 (by norm_num) + (1/2) * e 1 (by norm_num) - (1/8) * e 2 (by norm_num)

set_option maxHeartbeats 900000 in
lemma polarize_4 {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (L : Ω → (Fin 3 → ℂ) → ℂ)
    (hl : (∀ i (x y : Fin 3 → ℂ) (r : ℂ), L i (x + r • y) = L i x + r * L i y))
    (hq : (∀ (x : Fin 3 → ℂ) (k : ℕ), k < 8 →
        (∑ i, w i * (‖L i x‖ ^ 2) ^ k) =
          6 / (k + 1 : ℝ) / (k + 2 : ℝ) * (∑ a, ‖x a‖ ^ 2) ^ k))
    (x y : Fin 3 → ℂ)
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) :
    ∑ i, w i * ((‖L i x‖ ^ 2) ^ 3 * (‖L i y‖ ^ 2)) = (1 + 3 * ‖star x ⬝ᵥ y‖ ^ 2) / 20 := by
  have e := polarize_design w L hl hq x y hx hy 4 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose] at e
  linear_combination
    (-25/192) * e 0 (by norm_num) + (1/4) * e 1 (by norm_num) - (3/16) * e 2 (by norm_num)
      + (1/12) * e 3 (by norm_num) - (1/64) * e 4 (by norm_num)

set_option maxHeartbeats 2800000 in
lemma polarize_7 {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (L : Ω → (Fin 3 → ℂ) → ℂ)
    (hl : (∀ i (x y : Fin 3 → ℂ) (r : ℂ), L i (x + r • y) = L i x + r * L i y))
    (hq : (∀ (x : Fin 3 → ℂ) (k : ℕ), k < 8 →
        (∑ i, w i * (‖L i x‖ ^ 2) ^ k) =
          6 / (k + 1 : ℝ) / (k + 2 : ℝ) * (∑ a, ‖x a‖ ^ 2) ^ k))
    (x y : Fin 3 → ℂ)
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) :
    ∑ i, w i * ((‖L i x‖ ^ 2) ^ 4 * (‖L i y‖ ^ 2) ^ 3) =
      (1 + 12 * ‖star x ⬝ᵥ y‖ ^ 2 + 18 * (‖star x ⬝ᵥ y‖ ^ 2) ^ 2 + 4 * (‖star x ⬝ᵥ y‖ ^ 2) ^ 3) / 420 := by
  have e := polarize_design w L hl hq x y hx hy 7 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose] at e
  linear_combination
    (-967/882000) * e 0 (by norm_num) + (319/55125) * e 1 (by norm_num) - (3929/294000) * e 2 (by norm_num)
      + (389/22050) * e 3 (by norm_num) - (509/35280) * e 4 (by norm_num) + (134/18375) * e 5 (by norm_num)
      - (1849/882000) * e 6 (by norm_num) + (29/110250) * e 7 (by norm_num)

/- A tangent upper bound for the mass factor. The rational
   coefficient leaves room for a small excess in the overlap test. -/
lemma cubic_density_cost (m p t : ℝ) (hm : 0 ≤ m) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    m ^ (2 / 3 : ℝ) * (p * (10 / 3 * t ^ 3)) ^ (4 / 3 : ℝ) ≤
      p ^ (4 / 3 : ℝ) * t ^ 4 * (5 / 3 + (560 / 169) * m) := by
  have h (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (x ^ ((n : ℝ) / 3)) ^ 3 = x ^ n := by
    rw [← Real.rpow_mul_natCast hx, show (n : ℝ) / 3 * (↑(3 : ℕ) : ℝ) = n by push_cast; ring,
      Real.rpow_natCast]
  have hh : (10 / 3 : ℝ) ^ 4 * m ^ 2 ≤ (5 / 3 + 560 / 169 * m) ^ 3 := by
    calc
      _ ≤ 5 * (840 / 169 * m) ^ 2 := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ _ := by
        apply sub_nonneg.mp
        rw [show (5 / 3 + 560 / 169 * m) ^ 3 - 5 * (840 / 169 * m) ^ 2 =
          (5 - 840 / 169 * m) ^ 2 * (5 + 8 * (840 / 169 * m)) / 27 by ring]
        positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0 : ℕ))).mp
  rw [mul_pow, mul_pow (_ * t ^ 4), mul_pow (_ ^ (4 / 3 : ℝ)) (t ^ 4)]
  have h2 := h m hm 2
  have h4 := h p hp 4
  have h4' := h (p * (10 / 3 * t ^ 3)) (by positivity) 4
  push_cast at h2 h4 h4'
  rw [h2, h4', h4]
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ p ^ 4 * t ^ 12) using 1 <;> ring

set_option maxHeartbeats 900000 in
lemma averaged_mass_cost {ι Ω : Type} [Fintype ι] [Fintype Ω]
    (w : Ω → ℝ) (t : Ω → ι → ℝ) (p : ι → ℝ) (d : ι → ι → ℝ)
    (hw : ∀ s, 0 ≤ w s) (ht : ∀ s i, 0 ≤ t s i) (hp : ∀ i, 0 ≤ p i)
    (h4 : ∀ i, ∑ s, w s * t s i ^ 4 = 1 / 5)
    (h43 : ∀ i j, ∑ s, w s * (t s i ^ 4 * t s j ^ 3) =
      (1 + 12 * (d i j) + 18 * ((d i j)) ^ 2 + 4 * ((d i j)) ^ 3) / 420)
    (hd : (∑ i, p i ^ (4 / 3 : ℝ) * (∑ j, p j * (1 + 12 * (d i j) + 18 * ((d i j)) ^ 2 + 4 * ((d i j)) ^ 3))) ≤
      (507 / 20) * ∑ i, p i ^ (4 / 3 : ℝ)) :
    (∑ s, w s * ∑ i, (∑ j, (p j * (10 / 3 * t s j ^ 3))) ^ (2 / 3 : ℝ) *
      (p i * (10 / 3 * t s i ^ 3)) ^ (4 / 3 : ℝ)) ≤ ∑ i, p i ^ (4 / 3 : ℝ) := by
  let m := fun s => (∑ j, (p j * (10 / 3 * t s j ^ 3)))
  have hm (s) : 0 ≤ m s :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (mul_nonneg (by norm_num) (pow_nonneg (ht s j) 3))
  let g := fun i => (∑ j, p j * (1 + 12 * (d i j) + 18 * ((d i j)) ^ 2 + 4 * ((d i j)) ^ 3))
  have he (i) : (∑ s, w s * t s i ^ 4 * m s) = g i / 126 := by
    simp only [m, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold g
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = p j * (10 / 3) * ∑ s, w s * (t s i ^ 4 * t s j ^ 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      _ = _ := by rw [h43]; ring
  simp only [Finset.mul_sum (s := (Finset.univ : Finset ι))]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, p i ^ (4 / 3 : ℝ) * (1 / 3 + (40 / 1521) * g i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ s, w s * (p i ^ (4 / 3 : ℝ) * t s i ^ 4 * (5 / 3 + (560 / 169) * m s)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (cubic_density_cost (m s) (p i) (t s i) (hm s) (hp i) (ht s i)) (hw s)
        _ = p i ^ (4 / 3 : ℝ) * (5 / 3 * (∑ s, w s * t s i ^ 4) +
            (560 / 169) * ∑ s, w s * t s i ^ 4 * m s) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
        _ = _ := by rw [he, h4]; ring
    _ = (1 / 3) * (∑ i, p i ^ (4 / 3 : ℝ)) +
        (40 / 1521) * ∑ i, p i ^ (4 / 3 : ℝ) * g i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ ≤ _ := by
      change (∑ i, p i ^ (4 / 3 : ℝ) * g i) ≤ _ at hd
      linarith only [hd]

lemma affine_residual {Ω : Type} [Fintype Ω] (w X Y : Ω → ℝ) (d : ℝ)
    (h : ∑ i, w i = 3) (hx : ∑ i, w i * X i = 1) (hy : ∑ i, w i * Y i = 1)
    (hx3 : ∑ i, w i * X i ^ 3 = 3 / 10) (hy3 : ∑ i, w i * Y i ^ 3 = 3 / 10)
    (hxy : ∑ i, w i * (X i * Y i) = (1 + d) / 4)
    (h31 : ∑ i, w i * (X i ^ 3 * Y i) = (1 + 3 * d) / 20)
    (h13 : ∑ i, w i * (Y i ^ 3 * X i) = (1 + 3 * d) / 20) (p q : ℝ) :
    (∑ i, w i * ((p * (10 / 3 * X i ^ 3)) * (q * (10 / 3 * Y i ^ 3)))) =
    p * q * d + ∑ i, w i * ((p * (10 / 3 * X i ^ 3 - 2 * X i + 1 / 3)) *
      (q * (10 / 3 * Y i ^ 3 - 2 * Y i + 1 / 3))) := by
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  calc
    _ = p * q * (20 / 3 * (∑ i, w i * (X i ^ 3 * Y i)) +
        20 / 3 * (∑ i, w i * (Y i ^ 3 * X i)) -
        10 / 9 * (∑ i, w i * X i ^ 3) - 10 / 9 * (∑ i, w i * Y i ^ 3) -
        4 * (∑ i, w i * (X i * Y i)) + 2 / 3 * (∑ i, w i * X i) +
        2 / 3 * (∑ i, w i * Y i) - 1 / 9 * (∑ i, w i)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [h31, h13, hx3, hy3, hxy, hx, hy, h]; ring

lemma average_energy {ι Ω : Type} [Fintype ι] [Fintype Ω]
    (W : ι → ι → ℝ) (w : Ω → ℝ) (q : Ω → ι → ℝ) :
    (∑ i, ∑ j, W i j * ∑ s, w s * (q s i * q s j)) =
      ∑ s, w s * ∑ i, ∑ j, W i j * (q s i * q s j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma residual_comparison {ι Ω : Type} [Fintype ι] [Fintype Ω]
    (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (hW : ∀ q : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (q i * q j))
    (w : Ω → ℝ) (q r : Ω → ι → ℝ) (p : ι → ℝ) (d : ι → ι → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hq : ∀ s i, 0 ≤ q s i)
    (he : ∀ i j, (∑ s, w s * (q s i * q s j)) =
      p i * p j * d i j + ∑ s, w s * (r s i * r s j))
    (hc : (∑ s, w s * ∑ i, (∑ j, q s j) ^ (2 / 3 : ℝ) *
      (q s i) ^ (4 / 3 : ℝ)) ≤ ∑ i, p i ^ (4 / 3 : ℝ)) :
    (∑ i, ∑ j, W i j * (p i * p j * d i j)) ≤ B * ∑ i, p i ^ (4 / 3 : ℝ) := by
  calc
    _ ≤ ∑ s, w s * ∑ i, ∑ j, W i j * (q s i * q s j) := by
      rw [← average_energy]
      simp only [he, mul_add, Finset.sum_add_distrib]
      apply le_add_of_nonneg_right
      rw [average_energy]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (hW (r s))
    _ ≤ ∑ s, w s * (B * ∑ i, (∑ j, q s j) ^ (2 / 3 : ℝ) * (q s i) ^ (4 / 3 : ℝ)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (homogeneous_test W B ht Finset.univ (q s) (fun i _ => hq s i)) (hw s)
    _ = B * ∑ s, w s * ∑ i, (∑ j, q s j) ^ (2 / 3 : ℝ) * (q s i) ^ (4 / 3 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hB

/- This comparison uses neither frame tightness nor an upper bound on the
   individual p i. Only the averaged overlap criterion is needed. -/
set_option maxHeartbeats 1050000 in
lemma cubic_comparison {ι : Type} [Fintype ι]
    (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht_scalar : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (hW : ∀ q : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (q i * q j))
    (p : ι → ℝ) (a : ι → Fin 3 → ℂ) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∑ b, ‖a i b‖ ^ 2 = 1)
    (hd : (∑ i, p i ^ (4 / 3 : ℝ) * (∑ j, p j * (1 + 12 * (‖star (a i) ⬝ᵥ a j‖ ^ 2) + 18 * ((‖star (a i) ⬝ᵥ a j‖ ^ 2)) ^ 2 + 4 * ((‖star (a i) ⬝ᵥ a j‖ ^ 2)) ^ 3))) ≤
      (507 / 20) * ∑ i, p i ^ (4 / 3 : ℝ)) :
    (∑ i, ∑ j, W i j * (p i * p j * ‖star (a i) ⬝ᵥ a j‖ ^ 2)) ≤ B * ∑ i, p i ^ (4 / 3 : ℝ) := by
  obtain ⟨Ω, inst, w, L, hw, hl, hq⟩ := quadrature_three
  let t := fun s i => ‖L s (a i)‖ ^ 2
  let d := fun i j => ‖star (a i) ⬝ᵥ a j‖ ^ 2
  have ht (s i) : 0 ≤ t s i := sq_nonneg _
  have h : ∑ s, w s = 3 := by
    have h0 := hq 0 0 (by decide)
    norm_num at h0
    exact h0
  have h1 (i) : ∑ s, w s * t s i = 1 := by
    have hm := hq (a i) 1 (by decide)
    norm_num [ha] at hm
    exact hm
  have h3 (i) : ∑ s, w s * t s i ^ 3 = 3 / 10 := by
    have hm := hq (a i) 3 (by decide)
    norm_num [ha] at hm
    exact hm
  have h4 (i) : ∑ s, w s * t s i ^ 4 = 1 / 5 := by
    have hm := hq (a i) 4 (by decide)
    norm_num [ha] at hm
    exact hm
  have hs (i j) : d j i = d i j := by
    unfold d
    rw [Matrix.star_dotProduct (a i) (a j), norm_star]
  have h31 (i j) : ∑ s, w s * (t s i ^ 3 * t s j) = (1 + 3 * d i j) / 20 :=
    polarize_4 w L hl hq (a i) (a j) (ha i) (ha j)
  refine residual_comparison W B hB ht_scalar hW w
    (fun s i => (p i * (10 / 3 * t s i ^ 3))) (fun s i => (p i * (10 / 3 * t s i ^ 3 - 2 * t s i + 1 / 3)))
    p d hw ?_ ?_ ?_
  · exact fun s i => mul_nonneg (hp i) (mul_nonneg (by norm_num) (pow_nonneg (ht s i) _))
  · intro i j
    apply affine_residual w (fun s => t s i) (fun s => t s j) (d i j)
      h (h1 i) (h1 j) (h3 i) (h3 j) (polarize_2 w L hl hq (a i) (a j) (ha i) (ha j)) (h31 i j)
    rw [← hs i j]
    exact h31 j i
  · exact averaged_mass_cost w t p d hw ht hp h4
      (fun i j => polarize_7 w L hl hq (a i) (a j) (ha i) (ha j)) hd

lemma vector_direction_three (x : Fin 3 → ℂ) : ∃ a : Fin 3 → ℂ,
    (∑ b, ‖a b‖ ^ 2 = 1) ∧ x = (Real.sqrt (∑ b, ‖x b‖ ^ 2) : ℂ) • a := by
  let p := ∑ b, ‖x b‖ ^ 2
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hp.eq_or_lt with hz | hz
  · have hx : x = 0 := by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun b => ‖x b‖ ^ 2) fun _ _ => sq_nonneg _).mp hz.symm
      funext b
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (he b (Finset.mem_univ _)))
    refine ⟨![1, 0, 0], ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · simp [hx]
  have hr : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  refine ⟨(Real.sqrt p : ℂ)⁻¹ • x, ?_, (smul_inv_smul₀ hr x).symm⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, inv_pow, sq_abs, Real.sq_sqrt hp, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hz.ne'

lemma normalized_pair (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x y : Fin 3 → ℂ) :
    ‖star ((Real.sqrt p : ℂ) • x) ⬝ᵥ ((Real.sqrt q : ℂ) • y)‖ ^ 2 =
    p * q * ‖star x ⬝ᵥ y‖ ^ 2 := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, norm_mul,
    norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hp,
    scale_norm q hq, mul_assoc]

lemma transfer_moment {ι : Type} [Fintype ι] (p : ι → ℝ) (D d : ι → ι → ℝ)
    (h : ∀ i j, D i j = p i * p j * d i j)
    (hd : (∑ i, p i ^ (4 / 3 : ℝ) * (∑ j, p j * (1 + 12 * (D i j / (p i * p j)) + 18 * ((D i j / (p i * p j))) ^ 2 + 4 * ((D i j / (p i * p j))) ^ 3))) ≤
      (507 / 20) * ∑ i, p i ^ (4 / 3 : ℝ)) :
    (∑ i, p i ^ (4 / 3 : ℝ) * (∑ j, p j * (1 + 12 * (d i j) + 18 * ((d i j)) ^ 2 + 4 * ((d i j)) ^ 3))) ≤
      (507 / 20) * ∑ i, p i ^ (4 / 3 : ℝ) := by
  refine le_trans (le_of_eq ?_) hd
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i = 0
  · rw [hi, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0), zero_mul, zero_mul]
  apply congrArg (p i ^ (4 / 3 : ℝ) * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : p j = 0
  · rw [hj, zero_mul, zero_mul]
  rw [h, mul_comm (p i * p j), mul_div_cancel_right₀ _ (mul_ne_zero hi hj)]

open Matrix

lemma pure_diagonal {N : ℕ} (x : Fin N → ℂ) :
    (vecMulVec x (star x)).trace.re = ∑ b, ‖x b‖ ^ 2 := by
  rw [trace_vecMulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 700000 in
lemma three_frame {ι : Type} [Fintype ι]
    (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (hW : ∀ q : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (q i * q j))
    (P : Matrix ι ι ℂ)
    (hv : (∃ v : ι → Fin 3 → ℂ,
      (∀ i, (P i i).re = (Matrix.vecMulVec (v i) (star (v i))).trace.re) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ‖star (v i) ⬝ᵥ v j‖ ^ 2))
    (hd : (∑ i, (P i i).re ^ (4 / 3 : ℝ) * (∑ j, (P j j).re * (1 + 12 * (‖P i j‖ ^ 2 / ((P i i).re * (P j j).re)) + 18 * ((‖P i j‖ ^ 2 / ((P i i).re * (P j j).re))) ^ 2 + 4 * ((‖P i j‖ ^ 2 / ((P i i).re * (P j j).re))) ^ 3))) ≤
      (507 / 20) * ∑ i, (P i i).re ^ (4 / 3 : ℝ)) :
    (∑ i, ∑ j, W i j * ‖P i j‖ ^ 2) ≤ B * ∑ i, (P i i).re ^ (4 / 3 : ℝ) := by
  obtain ⟨v, hv, he⟩ := hv
  let p := fun i => (P i i).re
  have hp' (i) : p i = ∑ b, ‖v i b‖ ^ 2 := by rw [show p i = _ from hv i, pure_diagonal]
  have hp (i) : 0 ≤ p i := by rw [hp']; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  choose a ha ha' using fun i => vector_direction_three (v i)
  have heq (i j) : ‖P i j‖ ^ 2 = p i * p j * ‖star (a i) ⬝ᵥ a j‖ ^ 2 := by
    have huu (k) : v k = (Real.sqrt (p k) : ℂ) • a k := by rw [hp']; exact ha' k
    rw [he, huu i, huu j, normalized_pair _ _ (hp i) (hp j)]
  have htest := transfer_moment p (fun i j => ‖P i j‖ ^ 2)
    (fun i j => ‖star (a i) ⬝ᵥ a j‖ ^ 2) heq hd
  simp only [heq]
  exact cubic_comparison W B hB ht hW p a hp ha htest

open Matrix

/-- The remaining rank-three projections. Only unusually concentrated
    directions need be considered, in the precise averaged sense below.
    The quotient may be set to zero when either diagonal entry vanishes. -/
def H1 : Prop :=
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    ∀ B : ℝ, 0 ≤ B →
      (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ T, 0 ≤ q i) →
        (∑ i ∈ T, q i) = 1 →
        (∑ i ∈ T, ∑ j ∈ T, K i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ (ι : Type) [Fintype ι] (x : ι → Fin 3 → ℤ), Function.Injective x →
    ∀ P : Matrix ι ι ℂ, P.IsHermitian → P * P = P → P.trace.re = 3 →
    (∀ i, (P i i).re ≤ (64 : ℝ)⁻¹) →
    (¬ ∃ (d : ℕ) (b : Fin d → ι → ℝ), (∀ a i, 0 ≤ b a i) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ∑ a, b a i * b a j) →
    (((507 / 20) * ∑ i, (P i i).re ^ (4 / 3 : ℝ)) <
      (∑ i, (P i i).re ^ (4 / 3 : ℝ) * (∑ j, (P j j).re * (let d := ‖P i j‖ ^ 2 / ((P i i).re * (P j j).re)
        1 + 12 * d + 18 * d ^ 2 + 4 * d ^ 3)))) →
    (∑ i, ∑ j, K (x i) (x j) * ‖P i j‖ ^ 2) ≤
      B * ∑ i, (P i i).re ^ (4 / 3 : ℝ)

/-- Higher rank. One projection replaces an entire family of positive
    matrices, and no large diagonal or completely positive overlap matrix
    needs to be considered. -/
def H2 : Prop :=
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    ∀ B : ℝ, 0 ≤ B →
      (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ T, 0 ≤ q i) →
        (∑ i ∈ T, q i) = 1 →
        (∑ i ∈ T, ∑ j ∈ T, K i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ N : ℕ, 4 ≤ N →
    ∀ (ι : Type) [Fintype ι] (x : ι → Fin 3 → ℤ), Function.Injective x →
    ∀ P : Matrix ι ι ℂ, P.IsHermitian → P * P = P → P.trace.re = N →
    (∀ i, (P i i).re ≤ (4 ^ N : ℝ)⁻¹) →
    (¬ ∃ (d : ℕ) (b : Fin d → ι → ℝ), (∀ a i, 0 ≤ b a i) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ∑ a, b a i * b a j) →
    (∑ i, ∑ j, K (x i) (x j) * ‖P i j‖ ^ 2) ≤
      B * ∑ i, (P i i).re ^ (4 / 3 : ℝ)

lemma projection_cases (h1 : H1) (h2 : H2) :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let K := fun i j => (dist (c i) (c j) + 4)⁻¹
    ∀ B : ℝ, 0 ≤ B →
      (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ), (∀ i ∈ T, 0 ≤ q i) →
        (∑ i ∈ T, q i) = 1 →
        (∑ i ∈ T, ∑ j ∈ T, K i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ N : ℕ, 3 ≤ N →
    ∀ (ι : Type) [Fintype ι] (x : ι → Fin 3 → ℤ), Function.Injective x →
    ∀ P : Matrix ι ι ℂ, P.IsHermitian → P * P = P → P.trace.re = N →
    (∀ i, (P i i).re ≤ (4 ^ N : ℝ)⁻¹) →
    (¬ ∃ (d : ℕ) (b : Fin d → ι → ℝ), (∀ a i, 0 ≤ b a i) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ∑ a, b a i * b a j) →
    (∃ v : ι → Fin N → ℂ,
      (∀ i, (P i i).re = (Matrix.vecMulVec (v i) (star (v i))).trace.re) ∧
      ∀ i j, ‖P i j‖ ^ 2 = ‖star (v i) ⬝ᵥ v j‖ ^ 2) →
    (∑ i, ∑ j, K (x i) (x j) * ‖P i j‖ ^ 2) ≤
      B * ∑ i, (P i i).re ^ (4 / 3 : ℝ) := by
  intro c K B hB ht N hN ι inst x hx P hP he hr hl hn hv
  rcases hN.eq_or_lt with e | e
  · subst N
    by_cases hd : (∑ i, (P i i).re ^ (4 / 3 : ℝ) * (∑ j, (P j j).re * (1 + 12 * (‖P i j‖ ^ 2 / ((P i i).re * (P j j).re)) + 18 * ((‖P i j‖ ^ 2 / ((P i i).re * (P j j).re))) ^ 2 + 4 * ((‖P i j‖ ^ 2 / ((P i i).re * (P j j).re))) ^ 3))) ≤
      (507 / 20) * ∑ i, (P i i).re ^ (4 / 3 : ℝ)
    · exact three_frame (fun i j => K (x i) (x j)) B hB (scalar_injection K B ht x hx)
        (soft_coulomb Finset.univ (fun i => c (x i)) 4 (by norm_num)) P hv hd
    · rw [show (4 : ℝ) ^ 3 = 64 by norm_num] at hl
      norm_num at hr
      exact h1 B hB ht ι x hx P hP he hr hl hn (lt_of_not_ge hd)
  · exact h2 B hB ht N e ι x hx P hP he hr hl hn

open Matrix

theorem main : H1 → H2 → OMA.R_exchange_only_lieb_oxford_constant_R1.H2 := by
  intro h1 h2 B hB ht N S A ha hm hnc
  have hdim : 2 ≤ N := by
    by_contra! hlt
    obtain ⟨i, _, j, _, hn⟩ := hnc
    apply hn
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : a = k := Fin.ext (by omega)
    have h' : b = k := Fin.ext (by omega)
    rw [h, h', mul_comm]
  rcases hdim.eq_or_lt with e | e
  · subst N
    exact lattice_two B hB ht S A ha hm
  apply (restore_diagonal S A ha).trans
  have hms : (∑ i : S, A i) = 1 := by simpa only [Finset.sum_coe_sort] using hm
  have hs := projector_transfer B hB (lift_scalar B ht) N
    (projection_cases h1 h2 B hB (lift_scalar B ht) N e)
    S (fun i => i.val) Subtype.val_injective (fun i => A i.val) (fun i => ha i i.property) hms
  simp only [← Finset.sum_coe_sort S]
  exact hs

end OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1
