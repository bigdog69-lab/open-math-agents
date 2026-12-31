import Fitted

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section SupportPart
namespace FCC.Fit

/-! Algebra of the fourteen support shifts.
The six coordinates of a pair vector are in the order 01, 02, 03, 12, 13, 23.
The opposite pair occurs at the index obtained by reversing this order. -/

noncomputable section

def pairSum (v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![v 0 + v 1, v 0 + v 2, v 0 + v 3, v 1 + v 2, v 1 + v 3, v 2 + v 3]

def oppositeSum (v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![v 2 + v 3, v 1 + v 3, v 1 + v 2, v 0 + v 3, v 0 + v 2, v 0 + v 1]

def pairProd (v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![v 0 * v 1, v 0 * v 2, v 0 * v 3, v 1 * v 2, v 1 * v 3, v 2 * v 3]

def weighted (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  3 * (∑ i, (p i + q i)) + ∑ j, r j

def deviation (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) (j : Fin 6) : ℝ :=
  r j - (pairSum p j + oppositeSum q j)/2

def energy (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ i, (p i + q i - (∑ k, (p k + q k))/4)^2) +
    3*(∑ i, (p i - q i))^2/8 + ∑ j, (deviation p q r j)^2

def directQuad (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ j, pairProd (fun i => p i + q i) j) -
    (∑ j, ((pairSum p j - r j)^2 + (oppositeSum q j - r j)^2))/2

/-- The quadratic identity obtained by completing six squares. -/
theorem direct_quad_eq (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    directQuad p q r = quad (∑ i, (p i + q i)) (energy p q r) := by
  simp [directQuad, quad, energy, deviation, pairSum, oppositeSum, pairProd,
    Fin.sum_univ_six, Fin.sum_univ_four]
  ring

theorem deviation_sum (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    weighted p q r - 9*(∑ i, (p i + q i))/2 = ∑ j, deviation p q r j := by
  simp [weighted, deviation, pairSum, oppositeSum, Fin.sum_univ_six, Fin.sum_univ_four]
  ring

theorem energy_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    (weighted p q r - 9*(∑ i, (p i + q i))/2)^2 ≤ 6*energy p q r := by
  rw [deviation_sum, Fin.sum_univ_six]
  apply six_deviations
  unfold energy
  rw [Fin.sum_univ_six]
  exact le_add_of_nonneg_left (by positivity)

/-- Sum of six cut rectangle counts.  Lower cuts have already been
reindexed by opposite pairs. -/
def rectangles (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  ∑ j, (pairProd (fun i => 3*m + p i + q i + 1) j -
    (m + pairSum p j - r j)*(m + pairSum p j - r j + 1)/2 -
    (m + oppositeSum q j - r j)*(m + oppositeSum q j - r j + 1)/2)

/-- Exact projection polynomial, retaining the linear lattice correction. -/
theorem rectangles_eq (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    rectangles m p q r =
      base m + 2*m*weighted p q r + quad (∑ i, (p i + q i)) (energy p q r) +
        lin (weighted p q r) (∑ i, (p i + q i)) := by
  rw [← direct_quad_eq]
  simp [rectangles, base, weighted, lin, directQuad, pairProd, pairSum, oppositeSum,
    Fin.sum_univ_four, Fin.sum_univ_six]
  ring

def residual (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (p i - q i - (∑ k, (p k - q k))/4)/2

def normSq (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ i, (p i ^ 2 + q i ^ 2)) + (∑ j, r j ^ 2)

/-- Squared length bound for shifts after an integer translation. -/
theorem translated_norm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    (h : (∑ i, (residual p q i)^2) ≤ 1) :
    normSq p q r ≤ 2*energy p q r + (weighted p q r)^2/28 + 6 := by
  have hid :
      2*energy p q r + (weighted p q r)^2/28 + 6*(∑ i, (residual p q i)^2)
        - normSq p q r =
      3*(∑ i, (p i + q i - (∑ k, (p k + q k))/4)^2)/2 +
      5*(∑ i, (p i - q i))^2/8 +
      (∑ j, (deviation p q r j - pairSum (residual p q) j)^2) +
      (weighted p q r - 7*(∑ i, (p i + q i)))^2/28 := by
    simp [energy, weighted, normSq, residual, deviation, pairSum, oppositeSum,
      Fin.sum_univ_six, Fin.sum_univ_four]
    ring
  have hnn :
      0 ≤ 2*energy p q r + (weighted p q r)^2/28 + 6*(∑ i, (residual p q i)^2)
        - normSq p q r := by
    rw [hid]
    positivity
  linarith only [hnn, h]

/-- A centered vector of coordinate range at most one has squared
length at most one in dimension four. -/
theorem residual_bound (p q : Fin 4 → ℝ) (a b : ℝ)
    (h : ∀ i, a ≤ residual p q i ∧ residual p q i ≤ b) (hw : b-a ≤ 1) :
    (∑ i, (residual p q i)^2) ≤ 1 := by
  have hz : (∑ i, residual p q i) = 0 := by
    simp [residual, Fin.sum_univ_four]
    ring
  have hbox : 0 ≤ ∑ i, (residual p q i - a)*(b - residual p q i) := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (h i).1) (sub_nonneg.mpr (h i).2)
  have h0 : 0 ≤ b - a := sub_nonneg.mpr ((h 0).1.trans (h 0).2)
  have h1 : (b-a)^2 ≤ 1 := by
    linarith only [hw, mul_le_mul_of_nonneg_right hw h0]
  rw [Fin.sum_univ_four] at hz hbox ⊢
  linarith only [hbox, h1, sq_nonneg (a+b), congrArg (fun t => (a+b)*t) hz]

/-- Weighted shifts are integral whenever the fourteen levels are. -/
theorem weighted_integral (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) :
    ∃ z : ℤ, weighted (fun i => p i) (fun i => q i) (fun j => r j) = (z : ℝ) := by
  refine ⟨3 * (∑ i, (p i + q i)) + ∑ j, r j, ?_⟩
  simp [weighted]

def reals {n : ℕ} (p : Fin n → ℤ) : Fin n → ℝ := fun i => p i

theorem norm_integral (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) {T : ℝ}
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r)) :
    T = 0 ∨ 1 ≤ T := by
  rcases ht0.eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  let n := (∑ i, (p i ^ 2 + q i ^ 2)) + (∑ j, r j ^ 2)
  have hn : (n : ℝ) = T^2 := by simp [n, ht, normSq, reals]
  have hnp : 0 < (n : ℝ) := by rw [hn]; exact sq_pos_of_pos h
  have hni : 0 < n := by exact_mod_cast hnp
  have hn1 : 1 ≤ n := by omega
  have ht1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  by_contra! hlt
  linarith only [hn, ht1, hlt, mul_lt_mul_of_pos_left hlt h]

/-- Turn integer support data into the hypotheses for the final
obstruction.  The six rectangle counts are the input projection sum,
and the last inequality is the local loss estimate. -/
theorem of_support (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ)
    {m N D T H E P σ : ℝ}
    (hz : |weighted (reals p) (reals q) (reals r)| ≤ 3*m/50)
    (hr : (∑ i, (residual (reals p) (reals q) i)^2) ≤ 1)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r))
    (htm : T ≤ 3*m/100)
    (hh : |H| ≤ 78*T^3/25 + 29*T^2 + 25*T)
    (hp : P = nominal m + m^2*weighted (reals p) (reals q) (reals r) +
      m*(directQuad (reals p) (reals q) (reals r) +
        lin (weighted (reals p) (reals q) (reals r)) (∑ i, (reals p i + reals q i))) + H)
    (hs : σ = N - P)
    (hw : |σ| ≤ E)
    (hd : 2*σ + 3*E/10 ≤ m*(D-rectangles m (reals p) (reals q) (reals r)))
    (hint : ∃ b : ℤ, rectangles m (reals p) (reals q) (reals r) = b) :
    Fitted m N D := by
  obtain ⟨z, he⟩ := weighted_integral p q r
  change weighted (reals p) (reals q) (reals r) = (z : ℝ) at he
  refine ⟨z, ∑ i, (reals p i + reals q i), energy (reals p) (reals q) (reals r),
    T, H, E, P, rectangles m (reals p) (reals q) (reals r), σ,
    ?_, hint, ?_, ?_, norm_integral p q r ht0 ht, htm, ?_, hh, ?_, ?_, hs, hw, hd⟩
  · refine ⟨∑ i, (p i + q i), ?_⟩
    simp [reals]
  · rwa [← he]
  · rw [← he]
    exact energy_bound _ _ _
  · rw [ht, ← he]
    exact translated_norm _ _ _ hr
  · rw [← he]
    exact rectangles_eq _ _ _ _
  · rw [← he, ← direct_quad_eq]
    exact hp

end

end FCC.Fit

namespace FCC.Fit

/-- Balanced nearest integer translation, on the scale of eighths.
The sum of the four integer corrections must vanish. -/
theorem balanced_shift (a : Fin 4 → ℤ) :
    ∃ v : Fin 4 → ℤ, (∑ i, v i) = 0 ∧
      ∀ i j, a i - 8*v i - (a j - 8*v j) ≤ 8 := by
  let score (v : Fin 4 → ℤ) := ∑ i, (a i - 8*v i)^2
  let values (z : ℤ) := ∃ v : Fin 4 → ℤ, (∑ i, v i) = 0 ∧ z = score v
  have hb : ∃ b, ∀ z, values z → b ≤ z := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : ∃ z, values z := ⟨score 0, 0, by simp, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hmin⟩ := Int.exists_least_of_bdd hb he
  refine ⟨v, hv, ?_⟩
  intro i j
  by_cases hij : i = j
  · simp [hij]
  let w (k : Fin 4) := v k + (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hw : (∑ k, w k) = 0 := by
    simp [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, hv]
  have hstep : score w =
      score v + (64 - 16*(a i - 8*v i)) + (64 + 16*(a j - 8*v j)) := by
    calc
      score w = ∑ k, ((a k - 8*v k)^2 +
          (if k = i then 64 - 16*(a k - 8*v k) else 0) +
          (if k = j then 64 + 16*(a k - 8*v k) else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        by_cases hi : k = i
        · subst k
          simp [w, hij]
          ring
        by_cases hj : k = j
        · subst k
          simp [w, hi]
          ring
        simp [w, hi, hj]
      _ = _ := by simp [Finset.sum_add_distrib, score]
  have hopt := hmin (score w) ⟨w, hw, rfl⟩
  linarith only [hstep, hopt]

/-- There is always a sum-zero integer translation placing the four
residuals inside an interval of length one. -/
theorem integer_translation (p q : Fin 4 → ℤ) :
    ∃ v : Fin 4 → ℤ, (∑ i, v i) = 0 ∧
      (∑ i, (residual (reals (p-v)) (reals (q+v)) i)^2) ≤ 1 := by
  obtain ⟨v, hv, h⟩ := balanced_shift (fun i => 4*(p i - q i))
  refine ⟨v, hv, ?_⟩
  let z := residual (reals (p-v)) (reals (q+v))
  obtain ⟨i, _, hlo⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  obtain ⟨j, _, hhi⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  apply residual_bound _ _ (z i) (z j) (fun k =>
    ⟨hlo k (Finset.mem_univ _), hhi k (Finset.mem_univ _)⟩)
  have hji : 4*((p j : ℝ) - q j) - 8*v j -
      (4*((p i : ℝ) - q i) - 8*v i) ≤ 8 := by exact_mod_cast h j i
  simp only [z, residual, reals, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
  linarith only [hji]

/-- The linear and quadratic data survive a common translation. -/
theorem invariant (p q v : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    (hv : (∑ i, v i) = 0) :
    weighted (p-v) (q+v) (r-pairSum v) = weighted p q r ∧
    energy (p-v) (q+v) (r-pairSum v) = energy p q r ∧
    (∑ i, ((p-v) i + (q+v) i)) = ∑ i, (p i + q i) := by
  have hy (i : Fin 4) : (p-v) i + (q+v) i = p i + q i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hd : (∑ i, ((p-v) i - (q+v) i)) = ∑ i, (p i - q i) := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hv]
  have hdev (j : Fin 6) :
      deviation (p-v) (q+v) (r-pairSum v) j = deviation p q r j := by
    rw [Fin.sum_univ_four] at hv
    fin_cases j <;>
      simp [deviation, pairSum, oppositeSum] <;> linarith only [hv]
  refine ⟨?_, ?_, by simp only [hy]⟩
  · simp only [weighted, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_four] at hv
    simp [pairSum, Fin.sum_univ_six]
    linarith only [hv]
  · simp only [energy, hy, hd, hdev]

/-- Energy and weighted shift bounds before the controlled translation.
The cap e bounds each of the fourteen original fitted levels. -/
theorem initial_bounds (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {e : ℝ} (hp : ∀ i, |p i| ≤ e) (hq : ∀ i, |q i| ≤ e)
    (hr : ∀ j, |r j| ≤ e) :
    |weighted p q r| ≤ 30*e ∧ energy p q r ≤ 94*e^2 := by
  have hsum {n : ℕ} (s : Fin n → ℝ) (h : ∀ i, |s i| ≤ e) :
      |∑ i, s i| ≤ n*e := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hp4 : |∑ i, p i| ≤ 4*e := by simpa using hsum p hp
  have hq4 : |∑ i, q i| ≤ 4*e := by simpa using hsum q hq
  have hr6 : |∑ j, r j| ≤ 6*e := by simpa using hsum r hr
  constructor
  · unfold weighted
    rw [Finset.sum_add_distrib]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hp4).1, (abs_le.mp hp4).2,
      (abs_le.mp hq4).1, (abs_le.mp hq4).2, (abs_le.mp hr6).1, (abs_le.mp hr6).2]
  have hy (i : Fin 4) : (p i + q i)^2 ≤ 4*e^2 := by
    have hi : |p i + q i| ≤ 2*e := by
      linarith only [abs_add_le (p i) (q i), hp i, hq i]
    linarith only [sq_le_sq.mpr (hi.trans (le_abs_self _))]
  have hy4 : (∑ i, (p i + q i - (∑ k, (p k + q k))/4)^2) ≤ 16*e^2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    linarith only [hy 0, hy 1, hy 2, hy 3,
      sq_nonneg ((p 0 + q 0) + (p 1 + q 1) + (p 2 + q 2) + (p 3 + q 3))]
  have hd : (∑ i, (p i - q i))^2 ≤ 64*e^2 := by
    rw [Finset.sum_sub_distrib]
    have h : |(∑ i, p i) - ∑ i, q i| ≤ 8*e := by
      linarith only [abs_sub (∑ i, p i) (∑ i, q i), hp4, hq4]
    linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))]
  have hpair (a b : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e) :
      |a+b| ≤ 2*e := by linarith only [abs_add_le a b, ha, hb]
  have hdev (j : Fin 6) : (deviation p q r j)^2 ≤ 9*e^2 := by
    have hu : |pairSum p j| ≤ 2*e := by
      fin_cases j <;> simp [pairSum] <;> apply hpair _ _ (hp _) (hp _)
    have hl : |oppositeSum q j| ≤ 2*e := by
      fin_cases j <;> simp [oppositeSum] <;> apply hpair _ _ (hq _) (hq _)
    have hm : |deviation p q r j| ≤ 3*e := by
      unfold deviation
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hr j)).1, (abs_le.mp (hr j)).2,
        (abs_le.mp hu).1, (abs_le.mp hu).2, (abs_le.mp hl).1, (abs_le.mp hl).2]
    linarith only [sq_le_sq.mpr (hm.trans (le_abs_self _))]
  have hr2 : (∑ j, (deviation p q r j)^2) ≤ 54*e^2 := by
    rw [Fin.sum_univ_six]
    linarith only [hdev 0, hdev 1, hdev 2, hdev 3, hdev 4, hdev 5]
  unfold energy
  linarith only [hy4, hd, hr2]

/-- The norm after balancing is small compared to the side length m. -/
theorem small_norm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {e m T : ℝ} (hp : ∀ i, |p i| ≤ e) (hq : ∀ i, |q i| ≤ e)
    (hr : ∀ j, |r j| ≤ e) (he : 2 ≤ e) (hem : 500*e ≤ m)
    (v : Fin 4 → ℝ) (hv : (∑ i, v i) = 0)
    (hz : (∑ i, (residual (p-v) (q+v) i)^2) ≤ 1)
    (ht : T^2 = normSq (p-v) (q+v) (r-pairSum v)) :
    |weighted (p-v) (q+v) (r-pairSum v)| ≤ 3*m/50 ∧ T ≤ 3*m/100 := by
  obtain ⟨hw, hx⟩ := initial_bounds p q r hp hq hr
  obtain ⟨hwv, hxv, _⟩ := invariant p q v r hv
  have hnorm := translated_norm (p-v) (q+v) (r-pairSum v) hz
  rw [← ht, hxv, hwv] at hnorm
  rw [hwv]
  refine ⟨by linarith only [hw, hem], ?_⟩
  have hs : T^2 ≤ (15*e)^2 := by
    linarith only [hnorm, hx, sq_le_sq.mpr (hw.trans (le_abs_self _)),
      sq_nonneg (e-2), he]
  have h15 : T ≤ 15*e := by
    have h : |T| ≤ |15*e| := sq_le_sq.mp hs
    rw [abs_of_nonneg (by linarith only [he] : 0 ≤ 15*e)] at h
    exact (le_abs_self _).trans h
  linarith only [h15, hem]

end FCC.Fit

namespace FCC.Fit

private theorem abs_of_sq_bound {a b : ℝ} (hb : 0 ≤ b) (ha : a^2 ≤ b^2) :
    |a| ≤ b := by
  have h := sq_le_sq.mp ha
  rwa [abs_of_nonneg hb] at h

private theorem three_term (a b r : ℝ) :
    (a+b-r)^2 ≤ 5*(a^2+b^2+2*r^2)/2 := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a+b+4*r)]

private theorem high_low (a b r : ℝ) :
    (a+b-r)^2 ≤ 4*(a^2+b^2)+2*r^2 := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a+b+r)]

/-- Error in one singleton layer, or its complementary triple, from
the formula counting nonnegative triples subject to three caps. -/
theorem singleton_error (m p a b c r s t T : ℝ) (ht : 0 ≤ T)
    (hn : p^2 + a^2 + b^2 + c^2 + r^2 + s^2 + t^2 ≤ T^2) :
    let H := 3*m + a+b+c-p
    let d₁ := r-p+a
    let d₂ := s-p+b
    let d₃ := t-p+c
    let f := (H+2)*(H+1)/2 -
      (H-2*m-d₁+1)*(H-2*m-d₁)/2 -
      (H-2*m-d₂+1)*(H-2*m-d₂)/2 -
      (H-2*m-d₃+1)*(H-2*m-d₃)/2
    |f - (3*m^2 + m*(3+d₁+d₂+d₃))| ≤ 5*T^2/2 + 3*T + 1 := by
  have hd : (a+b+c-p)^2 ≤ 4*T^2 := by
    linarith only [hn, sq_nonneg r, sq_nonneg s, sq_nonneg t,
      sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a+p),
      sq_nonneg (b-c), sq_nonneg (b+p), sq_nonneg (c+p)]
  have hg : (b+c-r)^2 + (a+c-s)^2 + (a+b-t)^2 ≤ 5*T^2 := by
    linarith only [hn, sq_nonneg p, three_term b c r, three_term a c s,
      three_term a b t]
  have h6 : |a+b+c+r+s+t| ≤ 3*T := by
    apply abs_of_sq_bound (by positivity)
    have h := six_deviations (a := a) (b := b) (c := c)
      (d := r) (e := s) (f := t) (x := T^2) (by linarith only [hn, sq_nonneg p])
    linarith only [h, sq_nonneg T]
  have hp : |p| ≤ T := by
    apply abs_of_sq_bound ht
    linarith only [hn, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg r,
      sq_nonneg s, sq_nonneg t]
  dsimp only
  apply abs_le.mpr
  constructor
  · linarith only [hg, sq_nonneg (a+b+c-p), (abs_le.mp h6).1, (abs_le.mp hp).2]
  · linarith only [hd, sq_nonneg T, sq_nonneg (b+c-r), sq_nonneg (a+c-s),
      sq_nonneg (a+b-t), (abs_le.mp h6).2, (abs_le.mp hp).1]

/-- Error in one pair layer from its product count. -/
theorem pair_error (m a b c d r T : ℝ) (ht : 0 ≤ T)
    (hn : a^2 + b^2 + c^2 + d^2 + r^2 ≤ T^2) :
    let α := a+b-r
    let γ := c+d-r
    |(m+1+α)*(m+1+γ) - (m^2 + m*(2+α+γ))| ≤ 5*T^2/2 + 3*T + 1 := by
  have hs : (a+b-r)^2 + (c+d-r)^2 ≤ 4*T^2 := by
    linarith only [hn, high_low a b r, high_low c d r]
  have h : |a+b-r + (c+d-r)| ≤ 3*T := by
    apply abs_of_sq_bound (by positivity)
    linarith only [hs, sq_nonneg (a+b-r-(c+d-r)), sq_nonneg T]
  dsimp only
  apply abs_le.mpr
  constructor
  · linarith only [hs, sq_nonneg T, sq_nonneg (a+b-r+(c+d-r)), (abs_le.mp h).1]
  · linarith only [hs, sq_nonneg T, sq_nonneg (a+b-r-(c+d-r)), (abs_le.mp h).2]

end FCC.Fit

namespace FCC.Fit

open Finset

/-- Step k on a coordinate with n unit steps has fractional time (k+1)/n. -/
noncomputable def fraction (n k : ℕ) : ℝ := ((k : ℝ)+1)/n

theorem moments (n : ℕ) :
    (∑ k ∈ range n, fraction n k) ≤ (n : ℝ)/2 + 1/2 ∧
    (∑ k ∈ range n, (fraction n k)^2) ≤ (n : ℝ)/3 + 2/3 := by
  have h1 (m : ℕ) : (∑ k ∈ range m, ((k : ℝ)+1)) = (m : ℝ)*(m+1)/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  have h2 (m : ℕ) : (∑ k ∈ range m, ((k : ℝ)+1)^2) =
      (m : ℝ)*(m+1)*(2*m+1)/6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  by_cases hn : n = 0
  · subst n
    norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · simp only [fraction, div_eq_mul_inv, ← sum_mul, h1]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hn0).mpr
    linarith
  · simp only [fraction, div_pow]
    simp only [div_eq_mul_inv, ← sum_mul, h2]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hn0)).mpr
    linarith only [mul_le_mul_of_nonneg_right hnn hn0.le]

theorem row_error {n : ℕ} {T : ℝ} (ht : 0 ≤ T) (f : ℕ → ℝ)
    (hf : ∀ k ∈ range n, |f k| ≤
      5*(fraction n k*T)^2/2 + 3*(fraction n k*T) + 1) :
    |∑ k ∈ range n, f k| ≤ (5*T^2/6 + 3*T/2 + 1)*n + (5*T^2/3 + 3*T/2) := by
  have h : |∑ k ∈ range n, f k| ≤
      ∑ k ∈ range n, (5*T^2/2 * (fraction n k)^2 + 3*T * fraction n k + 1) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun k hk => ?_
    linarith only [hf k hk]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  obtain ⟨h1, h2⟩ := moments n
  linarith only [h, mul_le_mul_of_nonneg_left h1 ht,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg T)]

/-- Sum the facet errors along a path of fourteen integer shifts.
The hypothesis on each unit step is expressed at its fractional time,
so reordering steps of equal time does not affect the estimate. -/
theorem path_remainder (n : Fin 14 → ℕ) (f : Fin 14 → ℕ → ℝ) {T : ℝ}
    (ht : 0 ≤ T) (hn : (∑ i, (n i : ℝ)^2) = T^2)
    (hf : ∀ i, ∀ k ∈ range (n i), |f i k| ≤
      5*(fraction (n i) k*T)^2/2 + 3*(fraction (n i) k*T) + 1) :
    |∑ i, ∑ k ∈ range (n i), f i k| ≤ 78*T^3/25 + 29*T^2 + 25*T := by
  have hs : (∑ i, (n i : ℝ))^2 ≤ 14*T^2 := by
    simpa [hn] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 14 => (1 : ℝ))
      (fun i => (n i : ℝ))
  have hl : (∑ i, (n i : ℝ)) ≤ 468*T/125 := by
    have hs' : (∑ i, (n i : ℝ))^2 ≤ (468*T/125)^2 := by
      linarith only [hs, sq_nonneg T]
    have hp := sq_le_sq.mp hs'
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 468*T/125)] at hp
    exact (le_abs_self _).trans hp
  let A := 5*T^2/6 + 3*T/2 + 1
  let B := 5*T^2/3 + 3*T/2
  have h : |∑ i, ∑ k ∈ range (n i), f i k| ≤ ∑ i, (A*n i + B) := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _ => row_error ht (f i) (hf i)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hp := mul_le_mul_of_nonneg_left hl (by dsimp [A]; positivity : 0 ≤ A)
  dsimp [A, B] at h hp
  linarith only [h, hp, ht, sq_nonneg T]

end FCC.Fit

namespace FCC.Fit

/-- Pair-coordinate shift induced by an integer translation. -/
def pairShift (v : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![v 0 + v 1, v 0 + v 2, v 0 + v 3, v 1 + v 2, v 1 + v 3, v 2 + v 3]

/-- Population information needed from counting boundary layers. The
function f records the signed error on each unit step. Its indices
distinguish the fourteen facets and the steps on each facet. -/
def LayerData (m P : ℝ) (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) : Prop :=
  let T := Real.sqrt (normSq (reals p) (reals q) (reals r))
  ∃ (n : Fin 14 → ℕ) (f : Fin 14 → ℕ → ℝ),
    (∑ i, (n i : ℝ)^2) = T^2 ∧
    (∀ i, ∀ k ∈ Finset.range (n i), |f i k| ≤
      5*(fraction (n i) k*T)^2/2 + 3*(fraction (n i) k*T) + 1) ∧
    P = nominal m + m^2*weighted (reals p) (reals q) (reals r) +
      m*(directQuad (reals p) (reals q) (reals r) +
        lin (weighted (reals p) (reals q) (reals r)) (∑ i, (reals p i + reals q i))) +
      ∑ i, ∑ k ∈ Finset.range (n i), f i k
end FCC.Fit
end SupportPart
