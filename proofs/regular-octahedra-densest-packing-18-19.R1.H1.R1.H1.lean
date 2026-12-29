import OMAReductions.R_regular_octahedra_densest_packing_18_19_R1_H1_R1

-- Proof by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Original statement by @nlhoahiep. Translative question from @derek1403.

/- Sharp layered packing bound by summing diamond sections.

Translate the box by m along its slicing axis. Take knots at 0, n+2m and
each occupied level. On each side of a centre the half diagonal r of a
section is a truncated affine function. The area is 2r². The trapezoid
rule overestimates its integral on each interval by at least a³/3,
where a is the length of the part of that interval with a positive
section. For natural numbers a,m we have 27a³ ≥ 9m²a - 2m³.

The proof telescopes the resulting cubic inequalities using natural
numbers. A centre with k levels strictly closer than m, including its
own, is charged for k+1 intervals. At mean k ≤ 5 the integrated cost
per centre is at least 38m³/27. Each sampled section fits in a square
of side n+2m by pairwise separation. This gives the claimed count. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.R_regular_octahedra_densest_packing_18_19_R1_H1_R1

namespace OctahedralLayers

lemma tangent_cube (a m : ℕ) : 9*m^2*a ≤ 27*a^3 + 2*m^3 := by
  suffices (9 : ℤ)*m^2*a ≤ 27*(a : ℤ)^3 + 2*(m : ℤ)^3 by exact_mod_cast this
  have h := mul_nonneg (sq_nonneg (3*(a : ℤ) - m))
    (show (0 : ℤ) ≤ 3*(a : ℤ) + 2*m by positivity)
  linarith only [h]

lemma trapezoid (s t m d : ℕ) (hle : s ≤ t) (hgap : t ≤ s + d) :
    54*t^3 + 9*m^2*t ≤ 54*s^3 + 9*m^2*s + 81*d*(s^2+t^2) + 2*m^3 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
  have ha : a ≤ d := by omega
  have hm := Nat.mul_le_mul_right (s^2 + (s+a)^2) ha
  linarith only [tangent_cube a m, hm]

/-- Rising and falling parts of the half diagonal of the section. Each
    is continued constantly through the other half. -/
def up (m h t : ℕ) : ℕ := m - (h - t)
def down (m h t : ℕ) : ℕ := m - (t - h)
def rad (m h t : ℕ) : ℕ := m - Nat.dist t h
def primitive (m r : ℕ) : ℕ := 54*r^3 + 9*m^2*r

lemma step_left (m h u v : ℕ) (huv : u ≤ v) (hv : v ≤ h) :
    primitive m (up m h v) ≤ primitive m (up m h u) +
      81*(v-u)*((rad m h u)^2 + (rad m h v)^2) +
      2*m^3 * (if v ≤ h ∧ Nat.dist v h < m then 1 else 0) := by
  have hu : rad m h u = up m h u := by unfold rad up Nat.dist; omega
  have he : rad m h v = up m h v := by unfold rad up Nat.dist; omega
  rw [hu, he]
  by_cases hc : Nat.dist v h < m
  · rw [if_pos ⟨hv, hc⟩, mul_one]
    exact trapezoid _ _ m (v-u) (by unfold up; omega) (by unfold up; omega)
  · rw [if_neg (by exact fun e => hc e.2), show up m h v = 0 by
        unfold up; unfold Nat.dist at hc; omega]
    simp [primitive]

lemma step_right (m h u v : ℕ) (huv : u ≤ v) (hu : h ≤ u) :
    primitive m (down m h u) ≤ primitive m (down m h v) +
      81*(v-u)*((rad m h u)^2 + (rad m h v)^2) +
      2*m^3 * (if h ≤ u ∧ Nat.dist u h < m then 1 else 0) := by
  have hx : rad m h u = down m h u := by unfold rad down Nat.dist; omega
  have he : rad m h v = down m h v := by unfold rad down Nat.dist; omega
  rw [hx, he, add_comm ((down m h u)^2)]
  by_cases hc : Nat.dist u h < m
  · rw [if_pos ⟨hu, hc⟩, mul_one]
    exact trapezoid _ _ m (v-u) (by unfold down; omega) (by unfold down; omega)
  · rw [if_neg (by exact fun e => hc e.2), show down m h u = 0 by
        unfold down; unfold Nat.dist at hc; omega]
    simp [primitive]

lemma section_step (m h u v : ℕ) (huv : u < v) (hn : v ≤ h ∨ h ≤ u) :
    primitive m (up m h v) + primitive m (down m h u) ≤
      primitive m (up m h u) + primitive m (down m h v) +
      81*(v-u)*((rad m h u)^2 + (rad m h v)^2) +
      2*m^3 * ((if h ≤ u ∧ Nat.dist u h < m then 1 else 0) +
        (if v ≤ h ∧ Nat.dist v h < m then 1 else 0)) := by
  rcases hn with hleft | hright
  · have hd : down m h u = down m h v := by unfold down; omega
    rw [hd, if_neg (show ¬ (h ≤ u ∧ Nat.dist u h < m) by omega), zero_add]
    exact (by have := step_left m h u v huv.le hleft; omega)
  · have ht : up m h v = up m h u := by unfold up; omega
    rw [ht, if_neg (show ¬ (v ≤ h ∧ Nat.dist v h < m) by omega), add_zero]
    exact (by have := step_right m h u v huv.le hright; omega)

/-- Arrange the levels into consecutive intervals by their successor map. -/
lemma make_steps (T : Finset ℕ) (N : ℕ) (h0 : 0 ∈ T) (hN : N ∈ T)
    (hb : ∀ i ∈ T, i ≤ N) :
    ∃ f : ℕ → ℕ,
      (∀ i ∈ T.erase N, i < f i ∧ f i ∈ T ∧ ∀ j ∈ T, i < j → f i ≤ j) ∧
      (∀ g : ℕ → ℕ, (∑ i ∈ T.erase N, g (f i)) + g 0 = ∑ i ∈ T, g i) := by
  let F (i : ℕ) := T.filter (i < ·)
  let f (i : ℕ) := if h : (F i).Nonempty then (F i).min' h else 0
  have hf (i : ℕ) (hi : i ∈ T.erase N) :
      i < f i ∧ f i ∈ T ∧ ∀ j ∈ T, i < j → f i ≤ j := by
    obtain ⟨hn, ht⟩ := Finset.mem_erase.mp hi
    have hx : (F i).Nonempty :=
      ⟨N, Finset.mem_filter.mpr ⟨hN, lt_of_le_of_ne (hb i ht) hn⟩⟩
    rw [show f i = (F i).min' hx by exact dif_pos hx]
    obtain ⟨hu, hv⟩ := Finset.mem_filter.mp ((F i).min'_mem hx)
    exact ⟨hv, hu, fun j hj hij => Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, hij⟩)⟩
  have hin : InjOn f (↑(T.erase N) : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · have hlu := (hf i hi).2.2 j (Finset.mem_erase.mp hj).2 h
      have hgl := (hf j hj).1
      omega
    · exact h
    · have hlu := (hf j hj).2.2 i (Finset.mem_erase.mp hi).2 h
      have hgl := (hf i hi).1
      omega
  have him : (T.erase N).image f = T.erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (hf i hi).1),
        (hf i hi).2.1⟩
    · rw [Finset.card_image_of_injOn hin, Finset.card_erase_of_mem h0,
        Finset.card_erase_of_mem hN]
  refine ⟨f, hf, fun g => ?_⟩
  rw [← Finset.sum_image hin, him, Finset.sum_erase_add _ _ h0]

lemma count_gaps (T : Finset ℕ) (N m h : ℕ)
    (hN : N ∈ T) (hh : h ∈ T) (hm : 0 < m) (ha : m ≤ h) (hb : h+m ≤ N)
    (f : ℕ → ℕ) (hf : ∀ g : ℕ → ℕ, (∑ i ∈ T.erase N, g (f i)) + g 0 = ∑ i ∈ T, g i) :
    (∑ i ∈ T.erase N, ((if h ≤ i ∧ Nat.dist i h < m then 1 else 0) +
      (if f i ≤ h ∧ Nat.dist (f i) h < m then 1 else 0))) =
      (T.filter (fun j => Nat.dist j h < m)).card + 1 := by
  let g (i : ℕ) := if i ≤ h ∧ Nat.dist i h < m then 1 else 0
  let q (i : ℕ) := if h ≤ i ∧ Nat.dist i h < m then 1 else 0
  have hq := T.sum_erase_add q hN
  have hg := hf g
  rw [show q N = 0 by unfold q Nat.dist; split <;> omega, add_zero] at hq
  rw [show g 0 = 0 by unfold g Nat.dist; split <;> omega, add_zero] at hg
  change (∑ i ∈ T.erase N, (q i + g (f i))) = _
  rw [Finset.sum_add_distrib, hq, hg, ← Finset.sum_add_distrib]
  have he (i : ℕ) : q i + g i = (if Nat.dist i h < m then 1 else 0) +
      (if i = h then 1 else 0) := by
    unfold q g Nat.dist
    split_ifs <;> omega
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hh, Finset.card_filter]

lemma sum_length (T : Finset ℕ) (N : ℕ) (hN : N ∈ T) (f : ℕ → ℕ)
    (hh : ∀ i ∈ T.erase N, i < f i ∧ f i ∈ T ∧ ∀ j ∈ T, i < j → f i ≤ j)
    (hf : ∀ g : ℕ → ℕ, (∑ i ∈ T.erase N, g (f i)) + g 0 = ∑ i ∈ T, g i) :
    ∑ i ∈ T.erase N, (f i - i) = N := by
  have hg := hf (fun i => i)
  rw [add_zero] at hg
  have he := T.sum_erase_add (fun i => i) hN
  have hs : ∑ i ∈ T.erase N, (f i - i + i) = ∑ i ∈ T.erase N, f i :=
    Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (hh i hi).1.le)
  rw [Finset.sum_add_distrib, hg] at hs
  omega

/-- The trapezoidal mass of a single diamond profile plus its charge for
    nearby levels. The two endpoint differences of primitives add to 126 m³. -/
lemma profile (T : Finset ℕ) (N m h : ℕ) (hN : N ∈ T) (hh : h ∈ T)
    (hm : 0 < m) (ha : m ≤ h) (hb : h+m ≤ N) (f : ℕ → ℕ)
    (hnext : ∀ i ∈ T.erase N, i < f i ∧ f i ∈ T ∧ ∀ j ∈ T, i < j → f i ≤ j)
    (hf : ∀ g : ℕ → ℕ, (∑ i ∈ T.erase N, g (f i)) + g 0 = ∑ i ∈ T, g i) :
    126 * m^3 ≤ (∑ i ∈ T.erase N,
      81*(f i-i)*((rad m h i)^2 + (rad m h (f i))^2)) +
      2*m^3 * ((T.filter (fun j => Nat.dist j h < m)).card + 1) := by
  let P := fun i => primitive m (up m h i)
  let Q := fun i => primitive m (down m h i)
  have hP : P 0 = 0 ∧ P N = 63*m^3 := by
    dsimp [P, primitive, up]
    rw [show h-N = 0 by omega, show m-h = 0 by omega,
      Nat.sub_zero]
    constructor <;> ring
  have hQ : Q 0 = 63*m^3 ∧ Q N = 0 := by
    dsimp [Q, primitive, down]
    rw [show m-(N-h) = 0 by omega]
    simp only [Nat.zero_sub, Nat.sub_zero]
    constructor <;> ring
  have p1 := T.sum_erase_add P hN
  have p2 := hf P
  have q1 := T.sum_erase_add Q hN
  have q2 := hf Q
  rw [hP.1] at p2
  rw [hP.2] at p1
  rw [hQ.1] at q2
  rw [hQ.2] at q1
  have hs := Finset.sum_le_sum (s := T.erase N) (fun i hi =>
    section_step m h i (f i) (hnext i hi).1
      (by
        rcases le_or_gt h i with he | he
        · exact .inr he
        · exact .inl ((hnext i hi).2.2 h hh he)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, count_gaps T N m h hN hh hm ha hb f hf] at hs
  unfold P at p1 p2
  unfold Q at q1 q2
  linarith only [hs, p1, p2, q1, q2]

def diamond (a b r : ℕ) : Set (Fin 2 → ℝ) :=
  {z | |z 0 - a| + |z 1 - b| < r}

lemma diamond_meas (a b r : ℕ) : MeasurableSet (diamond a b r) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

lemma diamond_volume (a b r : ℕ) :
    volume (diamond a b r) = ENNReal.ofReal (2 * (r : ℝ)^2) := by
  let z : Fin 2 → ℝ := ![-(a : ℝ), -(b : ℝ)]
  let S := {x : Fin 2 → ℝ | |x 0| + |x 1| < r}
  have he : diamond a b r = (fun x => x + z) ⁻¹' S := by
    ext x
    change |x 0 - a| + |x 1 - b| < r ↔ |x 0 + -(a : ℝ)| + |x 1 + -(b : ℝ)| < r
    simp only [sub_eq_add_neg]
  rw [he, measure_preimage_add_right]
  have h := volume_sum_rpow_lt (Fin 2) (p := 1) le_rfl r
  have h2 := Real.Gamma_nat_eq_factorial 1
  have h3 := Real.Gamma_nat_eq_factorial 2
  norm_num [Nat.factorial] at h2 h3
  norm_num [Fin.sum_univ_two, h2, h3] at h
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow (by positivity), mul_comm]
  simpa [S] using h

lemma diamond_disjoint (a b r c d s : ℕ)
    (h : r + s ≤ Nat.dist a c + Nat.dist b d) :
    Disjoint (diamond a b r) (diamond c d s) := by
  refine disjoint_left.mpr ?_
  intro z hx hy
  change |z 0 - a| + |z 1 - b| < r at hx
  change |z 0 - c| + |z 1 - d| < s at hy
  have h' : (r : ℝ) + s ≤ (Nat.dist a c : ℝ) + Nat.dist b d := by exact_mod_cast h
  rw [grid_dist, grid_dist] at h'
  have h0 := abs_sub_le (a : ℝ) (z 0) c
  have h1 := abs_sub_le (b : ℝ) (z 1) d
  rw [abs_sub_comm (a : ℝ) (z 0)] at h0
  rw [abs_sub_comm (b : ℝ) (z 1)] at h1
  linarith

lemma diamond_sum {α : Type} (C : Finset α) (m n : ℕ) (a b r : α → ℕ)
    (hb : ∀ x ∈ C, a x ≤ n ∧ b x ≤ n ∧ r x ≤ m)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 0 < r x → 0 < r y →
      r x + r y ≤ Nat.dist (a x) (a y) + Nat.dist (b x) (b y)) :
    2 * ∑ x ∈ C, (r x)^2 ≤ (n+2*m)^2 := by
  let D (x : α) := diamond (a x) (b x) (r x)
  let S := Icc (fun _ : Fin 2 => -(m : ℝ)) (fun _ => (n : ℝ) + m)
  have hm (x : α) (_ : x ∈ C) : MeasurableSet (D x) := diamond_meas _ _ _
  have hf (x : α) (_ : x ∈ C) : volume (D x) ≠ ∞ := by
    unfold D
    rw [diamond_volume]
    exact ENNReal.ofReal_ne_top
  have hp : (C : Set α).PairwiseDisjoint D := by
    intro x hx y hy hxy
    refine disjoint_left.mpr ?_
    intro z hu hv
    change |z 0 - a x| + |z 1 - b x| < r x at hu
    change |z 0 - a y| + |z 1 - b y| < r y at hv
    have hx' : (0 : ℝ) < r x := lt_of_le_of_lt (by positivity) hu
    have hy' : (0 : ℝ) < r y := lt_of_le_of_lt (by positivity) hv
    exact disjoint_left.mp (diamond_disjoint _ _ _ _ _ _
      (hd x hx y hy hxy (by exact_mod_cast hx') (by exact_mod_cast hy'))) hu hv
  have hu : ⋃ x ∈ C, D x ⊆ S := by
    intro z hz
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp hz
    change |z 0 - a x| + |z 1 - b x| < r x at h
    obtain ⟨ka, kb, kr⟩ := hb x hx
    have sa : (a x : ℝ) ≤ n := by exact_mod_cast ka
    have sb : (b x : ℝ) ≤ n := by exact_mod_cast kb
    have sr : (r x : ℝ) ≤ m := by exact_mod_cast kr
    have ha := abs_le.mp (show |z 0 - (a x : ℝ)| ≤ m by
      linarith [abs_nonneg (z 1 - b x)])
    have hb' := abs_le.mp (show |z 1 - (b x : ℝ)| ≤ m by
      linarith [abs_nonneg (z 0 - a x)])
    constructor <;> intro i <;> fin_cases i <;> dsimp <;>
      linarith [Nat.cast_nonneg (α := ℝ) (a x), Nat.cast_nonneg (α := ℝ) (b x)]
  have hs : volume S = ENNReal.ofReal (((n : ℝ) + 2*m)^2) := by
    unfold S
    rw [Real.volume_Icc_pi]
    simp [show (n : ℝ) + m - -(m : ℝ) = n + 2 * (m : ℝ) by ring,
      ENNReal.ofReal_pow (show 0 ≤ (n : ℝ) + 2*m by positivity)]
  have hk := measureReal_mono (μ := volume) hu (by rw [hs]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_biUnion_finset hp hm hf, measureReal_def volume S, hs,
    ENNReal.toReal_ofReal (by positivity)] at hk
  have he (x : α) : volume.real (D x) = 2 * (r x : ℝ)^2 := by
    unfold D
    rw [measureReal_def, diamond_volume, ENNReal.toReal_ofReal (by positivity)]
  simp only [he, ← Finset.mul_sum] at hk
  exact_mod_cast hk

lemma section_area (C : Finset (Fin 3 → ℕ)) (m n : ℕ) (i : Fin 3)
    (hb : ∀ x ∈ C, ∀ j, x j ≤ n)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2*m ≤ ∑ j, Nat.dist (x j) (y j))
    (t : ℕ) :
    2 * ∑ x ∈ C, (rad m (m + x i) t)^2 ≤ (n+2*m)^2 := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  refine diamond_sum C m n (fun x => x (e 1)) (fun x => x (e 2))
    (fun x => rad m (m + x i) t) ?_ ?_
  · exact fun x hx => ⟨hb x hx _, hb x hx _, Nat.sub_le _ _⟩
  intro x hx y hy heq hr hs'
  have hu := hs x hx y hy heq
  rw [← Equiv.sum_comp e, Fin.sum_univ_three, he] at hu
  unfold rad at hr hs' ⊢
  unfold Nat.dist at hr hs' hu ⊢
  omega

lemma total_area {α : Type} (C : Finset α) (N m : ℕ)
    (T : Finset ℕ) (h : α → ℕ) (f : ℕ → ℕ)
    (hL : ∑ i ∈ T.erase N, (f i - i) = N)
    (hA : ∀ t, 2 * ∑ x ∈ C, (rad m (h x) t)^2 ≤ N^2) :
    (∑ x ∈ C, ∑ i ∈ T.erase N,
      81*(f i-i)*((rad m (h x) i)^2 + (rad m (h x) (f i))^2)) ≤ 81*N^3 := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ T.erase N, 81*(f i-i)*N^2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply Nat.mul_le_mul_left
      have h1 := hA i
      have h2 := hA (f i)
      omega
    _ = 81*N^3 := by rw [← Finset.sum_mul, ← Finset.mul_sum, hL]; ring

lemma aggregate {α : Type} (C : Finset α) (N m : ℕ)
    (T : Finset ℕ) (h : α → ℕ) (h0 : 0 ∈ T) (hN : N ∈ T)
    (hb : ∀ i ∈ T, i ≤ N) (hm : 0 < m)
    (hh : ∀ x ∈ C, h x ∈ T ∧ m ≤ h x ∧ h x + m ≤ N)
    (hK : (∑ x ∈ C, (T.filter (fun j => Nat.dist j (h x) < m)).card) ≤ 5 * C.card)
    (hA : ∀ t, 2 * ∑ x ∈ C, (rad m (h x) t)^2 ≤ N^2) :
    38 * m^3 * C.card ≤ 27 * N^3 := by
  obtain ⟨f, hnext, hf⟩ := make_steps T N h0 hN hb
  have hmass := total_area C N m T h f (sum_length T N hN f hnext hf) hA
  have hs := Finset.sum_le_sum (s := C) (fun x hx =>
    profile T N m (h x) hN (hh x hx).1 hm (hh x hx).2.1 (hh x hx).2.2 f hnext hf)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hk := Nat.mul_le_mul_left (2*m^3) hK
  linarith only [hs, hmass, hk]

lemma near_levels (V : Finset ℕ) (n m a : ℕ) (ha : a ≤ n) :
    ((insert 0 (insert (n+2*m) (V.image (fun i => m+i)))).filter
      (fun i => Nat.dist i (m+a) < m)).card =
      (V.filter (fun i => Nat.dist i a < m)).card := by
  have he : (insert 0 (insert (n+2*m) (V.image (fun i => m+i)))).filter
      (fun i => Nat.dist i (m+a) < m) =
      (V.filter (fun i => Nat.dist i a < m)).image (fun i => m+i) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨rfl | rfl | ⟨i, hi, rfl⟩, h⟩
      · unfold Nat.dist at h
        omega
      · unfold Nat.dist at h
        omega
      · exact ⟨i, ⟨hi, by unfold Nat.dist at h ⊢; omega⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hk⟩, rfl⟩
      exact ⟨.inr (.inr ⟨i, hi, rfl⟩), by unfold Nat.dist at hk ⊢; omega⟩
  rw [he]
  exact Finset.card_image_of_injOn (fun _ _ _ _ heq => Nat.add_left_cancel heq)

theorem layers : OMA.R_regular_octahedra_densest_packing_18_19_R1_H1_R1.H1 := by
  intro m n C hm hb hs hnear
  obtain ⟨i, hi⟩ := hnear
  let V := C.image (fun x => x i)
  let T := insert 0 (insert (n+2*m) (V.image (fun j => m+j)))
  refine aggregate C (n+2*m) m T (fun x => m+x i) (by simp [T]) (by simp [T])
    ?_ hm ?_ ?_ (section_area C m n i hb hs)
  · intro j hj
    simp only [T, V, Finset.mem_insert, Finset.mem_image] at hj
    rcases hj with rfl | rfl | ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    · omega
    · exact le_rfl
    · have := hb x hx i
      omega
  · intro x hx
    have h := hb x hx i
    refine ⟨?_, by omega, by omega⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨x i, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩))
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hi
    intro x hx
    exact near_levels V n m (x i) (hb x hx i)

end OctahedralLayers

theorem OMA.solution : OMA.R_regular_octahedra_densest_packing_18_19_R1_H1_R1.H1 :=
  OctahedralLayers.layers
