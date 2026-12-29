import OMAReductions.R_exchange_only_lieb_oxford_constant_R1

-- Credit: @bigdog69-lab with Codex (GPT-6).
-- Finite comparison after Y. Li, arXiv:2612.19596, section IV.
-- The lattice reduction and the scalar-test framework are due to
-- @Katsurado, lefttosolve2/open-math-agents #397110.
-- We also adapt its sum manipulations for the nonnegative factorization.
-- See README.md for the scope and the reference to the original work.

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

end OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1
