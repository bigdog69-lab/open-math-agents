import Incidence

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section PointwisePart

/-!
# A weightCap inclusion-exclusion identity
Work first with all sites satisfying the four lower bounds. Subtract
the four upper violations. Within a pair cap any singleton violation
must be one of the two indicated coordinates. At the intersection of
two distinct caps exactly one of these two coordinates exceeds its bound,
so the signed cap correction vanishes there.
-/

namespace FCC.Simplex
open Finset

noncomputable def δ (m : ℕ) (p x : Site) (i : Fin 4) : ℝ :=
  if 3*(m:ℤ)+p i < x i then 1 else 0

noncomputable def weightCap (m : ℕ) (p x : Site) (i j : Fin 4) (r : ℤ) : ℝ :=
  if 5*(m:ℤ)+r < x i+x j then 1 - δ m p x i - δ m p x j else 0

set_option maxHeartbeats 2800000 in
theorem pointwise {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {x : Site}
    (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r)
    (hx : x ∈ simplex m q) :
    (if x ∈ poly m p q r then (1:ℝ) else 0) =
    1 - (δ m p x 0 + δ m p x 1 + δ m p x 2 + δ m p x 3) -
    (weightCap m p x 0 1 (r 0) +
      weightCap m p x 0 2 (r 1) +
      weightCap m p x 0 3 (r 2) +
      weightCap m p x 1 2 (r 3) +
      weightCap m p x 1 3 (r 4) +
      weightCap m p x 2 3 (r 5)) := by
  obtain ⟨he,hl⟩ := mem_simplex.mp hx
  unfold level at he
  have hp0 := hp.bounds 0
  have hq0 := hq.bounds 0
  have hl0 := hl 0
  have hp1 := hp.bounds 1
  have hq1 := hq.bounds 1
  have hl1 := hl 1
  have hp2 := hp.bounds 2
  have hq2 := hq.bounds 2
  have hl2 := hl 2
  have hp3 := hp.bounds 3
  have hq3 := hq.bounds 3
  have hl3 := hl 3
  have hr0 := hr.bounds 0
  have hr1 := hr.bounds 1
  have hr2 := hr.bounds 2
  have hr3 := hr.bounds 3
  have hr4 := hr.bounds 4
  have hr5 := hr.bounds 5
  by_cases h01 : 5*(m:ℤ)+r 0 < x 0+x 1
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    have z02 : weightCap m p x 0 2 (r 1) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 0 < x 0 := by omega
        have low : ¬ (3*(m:ℤ)+p 2 < x 2) := by omega
        norm_num [δ, high, low]
      · rfl
    have z03 : weightCap m p x 0 3 (r 2) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 0 < x 0 := by omega
        have low : ¬ (3*(m:ℤ)+p 3 < x 3) := by omega
        norm_num [δ, high, low]
      · rfl
    have z12 : weightCap m p x 1 2 (r 3) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 1 < x 1 := by omega
        have low : ¬ (3*(m:ℤ)+p 2 < x 2) := by omega
        norm_num [δ, high, low]
      · rfl
    have z13 : weightCap m p x 1 3 (r 4) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 1 < x 1 := by omega
        have low : ¬ (3*(m:ℤ)+p 3 < x 3) := by omega
        norm_num [δ, high, low]
      · rfl
    have z23 : weightCap m p x 2 3 (r 5) = 0 := by
      unfold weightCap
      split
      · exfalso; omega
      · rfl
    have d2 : δ m p x 2 = 0 := if_neg (by omega)
    have d3 : δ m p x 3 = 0 := if_neg (by omega)
    rw [if_neg he', z02, z03, z12, z13, z23, d2, d3, weightCap, if_pos h01]
    ring
  by_cases h02 : 5*(m:ℤ)+r 1 < x 0+x 2
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    have z01 : weightCap m p x 0 1 (r 0) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 0 < x 0 := by omega
        have low : ¬ (3*(m:ℤ)+p 1 < x 1) := by omega
        norm_num [δ, high, low]
      · rfl
    have z03 : weightCap m p x 0 3 (r 2) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 0 < x 0 := by omega
        have low : ¬ (3*(m:ℤ)+p 3 < x 3) := by omega
        norm_num [δ, high, low]
      · rfl
    have z12 : weightCap m p x 1 2 (r 3) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 2 < x 2 := by omega
        have low : ¬ (3*(m:ℤ)+p 1 < x 1) := by omega
        norm_num [δ, high, low]
      · rfl
    have z13 : weightCap m p x 1 3 (r 4) = 0 := by
      unfold weightCap
      split
      · exfalso; omega
      · rfl
    have z23 : weightCap m p x 2 3 (r 5) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 2 < x 2 := by omega
        have low : ¬ (3*(m:ℤ)+p 3 < x 3) := by omega
        norm_num [δ, high, low]
      · rfl
    have d1 : δ m p x 1 = 0 := if_neg (by omega)
    have d3 : δ m p x 3 = 0 := if_neg (by omega)
    rw [if_neg he', z01, z03, z12, z13, z23, d1, d3, weightCap, if_pos h02]
    ring
  by_cases h03 : 5*(m:ℤ)+r 2 < x 0+x 3
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    have z01 : weightCap m p x 0 1 (r 0) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 0 < x 0 := by omega
        have low : ¬ (3*(m:ℤ)+p 1 < x 1) := by omega
        norm_num [δ, high, low]
      · rfl
    have z02 : weightCap m p x 0 2 (r 1) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 0 < x 0 := by omega
        have low : ¬ (3*(m:ℤ)+p 2 < x 2) := by omega
        norm_num [δ, high, low]
      · rfl
    have z12 : weightCap m p x 1 2 (r 3) = 0 := by
      unfold weightCap
      split
      · exfalso; omega
      · rfl
    have z13 : weightCap m p x 1 3 (r 4) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 3 < x 3 := by omega
        have low : ¬ (3*(m:ℤ)+p 1 < x 1) := by omega
        norm_num [δ, high, low]
      · rfl
    have z23 : weightCap m p x 2 3 (r 5) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 3 < x 3 := by omega
        have low : ¬ (3*(m:ℤ)+p 2 < x 2) := by omega
        norm_num [δ, high, low]
      · rfl
    have d1 : δ m p x 1 = 0 := if_neg (by omega)
    have d2 : δ m p x 2 = 0 := if_neg (by omega)
    rw [if_neg he', z01, z02, z12, z13, z23, d1, d2, weightCap, if_pos h03]
    ring
  by_cases h12 : 5*(m:ℤ)+r 3 < x 1+x 2
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    have z01 : weightCap m p x 0 1 (r 0) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 1 < x 1 := by omega
        have low : ¬ (3*(m:ℤ)+p 0 < x 0) := by omega
        norm_num [δ, high, low]
      · rfl
    have z02 : weightCap m p x 0 2 (r 1) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 2 < x 2 := by omega
        have low : ¬ (3*(m:ℤ)+p 0 < x 0) := by omega
        norm_num [δ, high, low]
      · rfl
    have z03 : weightCap m p x 0 3 (r 2) = 0 := by
      unfold weightCap
      split
      · exfalso; omega
      · rfl
    have z13 : weightCap m p x 1 3 (r 4) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 1 < x 1 := by omega
        have low : ¬ (3*(m:ℤ)+p 3 < x 3) := by omega
        norm_num [δ, high, low]
      · rfl
    have z23 : weightCap m p x 2 3 (r 5) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 2 < x 2 := by omega
        have low : ¬ (3*(m:ℤ)+p 3 < x 3) := by omega
        norm_num [δ, high, low]
      · rfl
    have d0 : δ m p x 0 = 0 := if_neg (by omega)
    have d3 : δ m p x 3 = 0 := if_neg (by omega)
    rw [if_neg he', z01, z02, z03, z13, z23, d0, d3, weightCap, if_pos h12]
    ring
  by_cases h13 : 5*(m:ℤ)+r 4 < x 1+x 3
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    have z01 : weightCap m p x 0 1 (r 0) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 1 < x 1 := by omega
        have low : ¬ (3*(m:ℤ)+p 0 < x 0) := by omega
        norm_num [δ, high, low]
      · rfl
    have z02 : weightCap m p x 0 2 (r 1) = 0 := by
      unfold weightCap
      split
      · exfalso; omega
      · rfl
    have z03 : weightCap m p x 0 3 (r 2) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 3 < x 3 := by omega
        have low : ¬ (3*(m:ℤ)+p 0 < x 0) := by omega
        norm_num [δ, high, low]
      · rfl
    have z12 : weightCap m p x 1 2 (r 3) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 1 < x 1 := by omega
        have low : ¬ (3*(m:ℤ)+p 2 < x 2) := by omega
        norm_num [δ, high, low]
      · rfl
    have z23 : weightCap m p x 2 3 (r 5) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 3 < x 3 := by omega
        have low : ¬ (3*(m:ℤ)+p 2 < x 2) := by omega
        norm_num [δ, high, low]
      · rfl
    have d0 : δ m p x 0 = 0 := if_neg (by omega)
    have d2 : δ m p x 2 = 0 := if_neg (by omega)
    rw [if_neg he', z01, z02, z03, z12, z23, d0, d2, weightCap, if_pos h13]
    ring
  by_cases h23 : 5*(m:ℤ)+r 5 < x 2+x 3
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    have z01 : weightCap m p x 0 1 (r 0) = 0 := by
      unfold weightCap
      split
      · exfalso; omega
      · rfl
    have z02 : weightCap m p x 0 2 (r 1) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 2 < x 2 := by omega
        have low : ¬ (3*(m:ℤ)+p 0 < x 0) := by omega
        norm_num [δ, high, low]
      · rfl
    have z03 : weightCap m p x 0 3 (r 2) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 3 < x 3 := by omega
        have low : ¬ (3*(m:ℤ)+p 0 < x 0) := by omega
        norm_num [δ, high, low]
      · rfl
    have z12 : weightCap m p x 1 2 (r 3) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 2 < x 2 := by omega
        have low : ¬ (3*(m:ℤ)+p 1 < x 1) := by omega
        norm_num [δ, high, low]
      · rfl
    have z13 : weightCap m p x 1 3 (r 4) = 0 := by
      unfold weightCap
      split
      · have high : 3*(m:ℤ)+p 3 < x 3 := by omega
        have low : ¬ (3*(m:ℤ)+p 1 < x 1) := by omega
        norm_num [δ, high, low]
      · rfl
    have d0 : δ m p x 0 = 0 := if_neg (by omega)
    have d1 : δ m p x 1 = 0 := if_neg (by omega)
    rw [if_neg he', z01, z02, z03, z12, z13, d0, d1, weightCap, if_pos h23]
    ring
  simp only [weightCap, if_neg h01, if_neg h02, if_neg h03, if_neg h12, if_neg h13, if_neg h23, add_zero, sub_zero]
  by_cases h0 : 3*(m:ℤ)+p 0 < x 0
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    rw [if_neg he']
    unfold δ
    rw [if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  by_cases h1 : 3*(m:ℤ)+p 1 < x 1
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    rw [if_neg he']
    unfold δ
    rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  by_cases h2 : 3*(m:ℤ)+p 2 < x 2
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    rw [if_neg he']
    unfold δ
    rw [if_pos h2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  by_cases h3 : 3*(m:ℤ)+p 3 < x 3
  · have he' : x ∉ poly m p q r := by rw [mem_poly]; omega
    rw [if_neg he']
    unfold δ
    rw [if_pos h3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  have hh : x ∈ poly m p q r := by rw [mem_poly]; omega
  simp [hh, δ, h0, h1, h2, h3]

end FCC.Simplex

end PointwisePart


section CapPart

/-!
# Signed count for one pair of shifted facets
In each slice determined by the sum of the complementary pair, the two
pairs have independent integer intervals. Subtract each upper violation
separately, so that a double violation contributes minus one.
-/

namespace FCC.Simplex
open Finset

noncomputable def cap (m : ℕ) (p q : Site) (i j : Fin 4) (r : ℤ) : ℝ :=
  ∑ x ∈ simplex m q, if 5*(m:ℤ)+r < x i+x j then
    (1:ℝ) - (if 3*(m:ℤ)+p i < x i then 1 else 0) -
      (if 3*(m:ℤ)+p j < x j then 1 else 0) else 0

noncomputable def cutLoss (a b : ℝ) := b*(b+1)*(3*a-b+1)/6

variable {m : ℕ} {p q : Site} {i j k l : Fin 4} {r : ℤ}

private theorem order_one (ho : Line.Order4 i j k l) (n : Fin 4) :
    (if i = n then 1 else 0) + (if j = n then 1 else 0) +
      (if k = n then 1 else 0) + (if l = n then 1 else 0) = (1 : ℤ) := by
  have h := ho (fun x => if x = n then 1 else 0)
  have hh : level (fun x => if x = n then 1 else 0) = 1 := by
    fin_cases n <;> decide
  exact h.symm.trans hh

private theorem cover (ho : Line.Order4 i j k l) (n : Fin 4) :
    n = i ∨ n = j ∨ n = k ∨ n = l := by
  have h := order_one ho n
  by_contra! hn
  simp [Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2.1, Ne.symm hn.2.2.2] at h

private theorem assign (ho : Line.Order4 i j k l) (a b c d : ℤ) :
    ∃ x : Site, x i = a ∧ x j = b ∧ x k = c ∧ x l = d := by
  have hi := order_one ho i
  have hj := order_one ho j
  have hk := order_one ho k
  have h1 : j ≠ i ∧ k ≠ i ∧ l ≠ i := by
    rw [if_pos rfl] at hi
    split_ifs at hi <;> omega
  have h2 : k ≠ j ∧ l ≠ j := by
    rw [if_neg (Ne.symm h1.1), if_pos rfl] at hj
    split_ifs at hj <;> omega
  have h3 : l ≠ k := by
    intro h
    simp [← h, Ne.symm h1.2.2, Ne.symm h2.2] at hk
  refine ⟨fun n => if n = i then a else if n = j then b else if n = k then c else d, ?_⟩
  simp [h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3]

private noncomputable def cells (m : ℕ) (q : Site) (i j : Fin 4) (r a b : ℤ) : Finset Site :=
  (simplex m q).filter (fun x => 5*(m:ℤ)+r < x i+x j ∧ a ≤ x i ∧ b ≤ x j)

private theorem mem_cells (ho : Line.Order4 i j k l) {a b : ℤ}
    (ha : -q i ≤ a) (hb : -q j ≤ b) {x : Site} :
    x ∈ cells m q i j r a b ↔
      x i+x j+x k+x l = 6*(m:ℤ) ∧ 5*(m:ℤ)+r < x i+x j ∧
      a ≤ x i ∧ b ≤ x j ∧ -q k ≤ x k ∧ -q l ≤ x l := by
  rw [cells, mem_filter, mem_simplex, ho x]
  constructor
  · rintro ⟨⟨h,hq⟩,h1,h2,h3⟩
    exact ⟨h,h1,h2,h3,hq k,hq l⟩
  · rintro ⟨h,h1,h2,h3,h4,h5⟩
    refine ⟨⟨h,?_⟩,h1,h2,h3⟩
    intro n
    rcases cover ho n with rfl | rfl | rfl | rfl
    · exact ha.trans h2
    · exact hb.trans h3
    · exact h4
    · exact h5

private def offset (q x : Site) (k l : Fin 4) : ℕ := (x k+x l+q k+q l).toNat

private theorem capFiber (ho : Line.Order4 i j k l) {a b : ℤ}
    (ha : -q i ≤ a) (hb : -q j ≤ b) (hab : a+b ≤ 5*(m:ℤ)+r+1)
    (t : ℕ) (ht : (t:ℤ) < (m:ℤ)+q k+q l-r) :
    (((cells m q i j r a b).filter (fun x => offset q x k l = t)).card : ℝ) =
      (6*(m:ℝ)+q k+q l-t-a-b+1)*(t+1) := by
  let u := 6*(m:ℤ)+q k+q l-t-b
  have hcard : ((cells m q i j r a b).filter (fun x => offset q x k l = t)).card =
      (Icc a u ×ˢ Icc (-q k) ((t:ℤ)-q k)).card := by
    apply card_bij (fun x _ => (x i,x k))
    · intro x hx
      rw [mem_filter, mem_cells ho ha hb, offset] at hx
      rw [mem_product, mem_Icc, mem_Icc]
      dsimp [u]
      omega
    · intro x hx y hy he
      rw [mem_filter, mem_cells ho ha hb, offset] at hx hy
      rw [Prod.mk.injEq] at he
      funext n
      rcases cover ho n with hn | hn | hn | hn <;> rw [hn] <;> omega
    · rintro ⟨v,w⟩ hv
      simp only [mem_product, mem_Icc, u] at hv
      obtain ⟨x,hi,hj,hk,hl⟩ := assign ho v (6*(m:ℤ)+q k+q l-t-v) w ((t:ℤ)-q k-q l-w)
      refine ⟨x,?_,Prod.ext hi hk⟩
      rw [mem_filter, mem_cells ho ha hb, offset]
      omega
  have hu : (((Icc a u).card : ℕ) : ℤ) = 6*(m:ℤ)+q k+q l-t-a-b+1 := by
    rw [Int.card_Icc]
    dsimp [u]
    omega
  have hv : (Icc (-q k) ((t:ℤ)-q k)).card = t+1 := by
    rw [Int.card_Icc]
    omega
  rw [hcard, card_product, hv, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  congr 1
  exact_mod_cast hu

private noncomputable def raw (C B : ℝ) := B*(B+1)*(3*C+5-2*B)/6

private theorem sum_raw (n : ℕ) (C : ℝ) :
    ∑ t ∈ range n, (C-(t:ℝ)+1)*(t+1) = raw C n := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold raw
    ring

private theorem cells_count (ho : Line.Order4 i j k l) {a b : ℤ}
    (ha : -q i ≤ a) (hb : -q j ≤ b) (hab : a+b ≤ 5*(m:ℤ)+r+1)
    (hB : 0 ≤ (m:ℤ)+q k+q l-r) :
    ((cells m q i j r a b).card : ℝ) =
      raw (6*(m:ℝ)+q k+q l-a-b) ((m:ℝ)+q k+q l-r) := by
  let B := ((m:ℤ)+q k+q l-r).toNat
  have hB' : (B:ℤ) = (m:ℤ)+q k+q l-r := by unfold B; omega
  have hB'' : (B:ℝ) = (m:ℝ)+q k+q l-r := by exact_mod_cast hB'
  have hf : (↑(cells m q i j r a b) : Set Site).MapsTo (fun x => offset q x k l) (↑(range B)) := by
    intro x hx
    rw [mem_coe, mem_cells ho ha hb] at hx
    rw [mem_coe, mem_range]
    change (x k+x l+q k+q l).toNat < B
    omega
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, ← hB'', ← sum_raw]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [capFiber ho ha hb hab t (by omega)]
  ring

private theorem signed_cells (m : ℕ) (p q : Site) (i j : Fin 4) (r : ℤ) :
    cap m p q i j r =
      ((cells m q i j r (-q i) (-q j)).card : ℝ) -
      ((cells m q i j r (3*(m:ℤ)+p i+1) (-q j)).card : ℝ) -
      ((cells m q i j r (-q i) (3*(m:ℤ)+p j+1)).card : ℝ) := by
  simp only [cap, cells, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have hi := (mem_simplex.mp hx).2 i
  have hj := (mem_simplex.mp hx).2 j
  have hai : 3*(m:ℤ)+p i+1 ≤ x i ↔ 3*(m:ℤ)+p i < x i := by omega
  have haj : 3*(m:ℤ)+p j+1 ≤ x j ↔ 3*(m:ℤ)+p j < x j := by omega
  by_cases h : 5*(m:ℤ)+r < x i+x j <;> simp [h,hi,hj,hai,haj]

/-- Two independent endpoint corrections leave the signed contact cap polynomial. -/
theorem cap_count (ho : Line.Order4 i j k l) (hm : 100 ≤ m) (hp : Small m p)
    (hq : Small m q) (hr : 100*|r| ≤ 3*(m:ℤ)) :
    cap m p q i j r = cutLoss ((m:ℝ)+p i+p j-r) ((m:ℝ)+q k+q l-r) := by
  have hi := hp.bounds i
  have hj := hp.bounds j
  have hqi := hq.bounds i
  have hqj := hq.bounds j
  have hqk := hq.bounds k
  have hql := hq.bounds l
  have hrl := neg_le_abs r
  have hru := le_abs_self r
  have hB : 0 ≤ (m:ℤ)+q k+q l-r := by omega
  rw [signed_cells, cells_count ho (a := -q i) (b := -q j) (le_refl _) (le_refl _) (by omega) hB,
    cells_count ho (a := 3*(m:ℤ)+p i+1) (b := -q j) (by omega) (le_refl _) (by omega) hB,
    cells_count ho (a := -q i) (b := 3*(m:ℤ)+p j+1) (le_refl _) (by omega) (by omega) hB]
  push_cast
  unfold raw cutLoss
  ring

end FCC.Simplex

end CapPart


section SignedSumPart

namespace FCC.Simplex
open Finset

theorem inclusion_exclusion {m : ℕ} {p q : Site} {r : Fin 6 → ℤ}
    (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    ((poly m p q r).card : ℝ) = ((simplex m q).card : ℝ) -
      (∑ i : Fin 4, (((simplex m q).filter (fun x => 3*(m:ℤ)+p i < x i)).card : ℝ)) -
      (cap m p q 0 1 (r 0) + cap m p q 0 2 (r 1) + cap m p q 0 3 (r 2) +
       cap m p q 1 2 (r 3) + cap m p q 1 3 (r 4) + cap m p q 2 3 (r 5)) := by
  have hsub : poly m p q r ⊆ simplex m q := by
    intro x hx
    rw [poly, mem_filter, mem_Icc] at hx
    exact mem_simplex.mpr ⟨hx.2.1,hx.1.1⟩
  have he : ((poly m p q r).card : ℝ) =
      (∑ x ∈ simplex m q, if x ∈ poly m p q r then (1:ℝ) else 0) := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  rw [he, sum_congr rfl (fun x hx => pointwise hm hp hq hr hx), Fin.sum_univ_four]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  simp only [δ, sum_boole]
  rfl

end FCC.Simplex

end SignedSumPart


section CountFormulaPart

namespace FCC
open Simplex Fit Finset

/-- Exact cubic formula for the number of sites of the shifted polytope. -/
theorem poly_count {m : ℕ} {p q : Site} {r : Fin 6 → ℤ}
    (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    ((poly m p q r).card : ℝ) =
      tetra (6*(m:ℝ) + ∑ i, (q i:ℝ)) -
      (∑ i, tetra (3*(m:ℝ)+(∑ j, (q j:ℝ))-p i-q i-1)) -
      ∑ j, cutLoss ((m:ℝ)+pairSum (reals p) j-r j)
                   ((m:ℝ)+oppositeSum (reals q) j-r j) := by
  have hpos : 0 ≤ 6*(m:ℤ) + ∑ i, q i := by
    have h0 := hq.bounds 0
    have h1 := hq.bounds 1
    have h2 := hq.bounds 2
    have h3 := hq.bounds 3
    rw [Fin.sum_univ_four]
    omega
  rw [inclusion_exclusion hm hp hq hr, simplex_count _ _ hpos,
      sum_congr rfl (fun i _ => single_count hm hp hq i),
      cap_count (show Line.Order4 0 1 2 3 by intro x; unfold level; ring) hm hp hq (hr 0),
      cap_count (show Line.Order4 0 2 1 3 by intro x; unfold level; ring) hm hp hq (hr 1),
      cap_count (show Line.Order4 0 3 1 2 by intro x; unfold level; ring) hm hp hq (hr 2),
      cap_count (show Line.Order4 1 2 0 3 by intro x; unfold level; ring) hm hp hq (hr 3),
      cap_count (show Line.Order4 1 3 0 2 by intro x; unfold level; ring) hm hp hq (hr 4),
      cap_count (show Line.Order4 2 3 0 1 by intro x; unfold level; ring) hm hp hq (hr 5)]
  simp [pairSum, oppositeSum, Fin.sum_univ_six, reals, add_assoc]

end FCC

end CountFormulaPart
