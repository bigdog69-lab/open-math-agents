import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R2

-- Credit: @bigdog69-lab
/-!
A first variation in an arbitrary direction and a two-site upper bound.

Kiessling and Wales, arXiv 2511.15008, equation (12). The two-site
summation comes from our contributions 211e70a7d48c4d81dafa and
2316248ea051b30ce0f8. In H2 and H3, expand a closest pair and look
for velocities of the other sites and a positive semidefinite kernel.
An upper bound on the change for one or two more sites then rules
out stationarity. The small table in the proof of H2 uses four
intervals on the axis and two real features. For H3 there is an
external interval certificate with 148 features. The last step
retains only stationary configurations of at least fourteen sites.
-/
namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R2_H3_R1
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Finset
open scoped InnerProductSpace

variable {α : Type}
theorem gramTotal {d : ℕ} (y : Fin d → α → ℝ) (S : Finset α) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, (∑ k, y k a * y k b) := by
  simp_rw [sum_comm (s := S) (t := (univ : Finset (Fin d)))]
  refine sum_nonneg fun k _ => ?_
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

variable [DecidableEq α]
/-- Sum the upper bounds over distinct pairs. The diagonal terms are added back exactly. -/
theorem offDiag (S : Finset α) (u : α → ℝ) (B : α → α → ℝ)
    (s t : ℝ) (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a + u b + s * B a b ≤ t) :
    2 * S.card * (∑ a ∈ S, u a) + s * (∑ a ∈ S, ∑ b ∈ S, B a b) ≤
      S.card * (S.card - 1 : ℝ) * t + 2 * (∑ a ∈ S, u a) + s * (∑ a ∈ S, B a a) := by
  have step : (∑ a ∈ S, ∑ b ∈ S, (u a + u b + s * B a b)) ≤
      ∑ a ∈ S, ∑ b ∈ S, (t + if a = b then (2 * u a + s * B a a - t) else 0) := by
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
    by_cases he : a = b
    · subst b
      rw [if_pos rfl]
      linarith
    · rw [if_neg he, add_zero]
      exact h a ha b hb he
  simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_ite_eq] at step
  rw [sum_congr rfl (g := fun a => 2 * u a + s * B a a - t)
      (f := fun a => if a ∈ S then 2 * u a + s * B a a - t else 0)
      (fun _ ha => if_pos ha)] at step
  simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at step
  linarith only [step]

/-- The same certificate covers fewer particles when the one-site estimate holds. -/
theorem countBound {m M : ℕ} (hm : m ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (m:ℝ) * (m-1:ℝ) * t + 2 * (M-m:ℝ) * (m*t) ≤ M * (M-1:ℝ) * t := by
  have hp : 0 ≤ (M-m:ℝ)*(M-m-1:ℝ) := by
    rcases hm.eq_or_lt with rfl | hl
    · simp
    have hh : (m:ℝ) + 1 ≤ M := by exact_mod_cast hl
    exact mul_nonneg (by linarith) (by linarith)
  linarith only [mul_nonneg hp ht]

/-- A two-site upper bound gives a strict total bound for a cluster of at most M other sites. -/
theorem chargeBound {d M : ℕ} (S : Finset α) (e : α → ℝ) (C : α → α → ℝ)
    (y : Fin d → α → ℝ) (t : ℝ) (ht : 0 ≤ t) (hm : S.card ≤ M) (hM : 1 < M)
    (diag : ∀ a, C a a = 0)
    (single : ∀ a ∈ S, e a + (∑ k, y k a * y k a) ≤ t)
    (pair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      e a + (∑ k, y k a * y k a) + (e b + (∑ k, y k b * y k b)) +
      (M-1:ℝ) * (C a b + 2 * (∑ k, y k a * y k b)) ≤ t) :
    2 * (∑ a ∈ S, e a) + (∑ a ∈ S, ∑ b ∈ S, C a b) ≤ M * t := by
  have hu : (∑ a ∈ S, (e a + (∑ k, y k a * y k a))) ≤ S.card * t := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s := S) (f := fun a => e a + (∑ k, y k a * y k a))
      (g := fun _ => t) single)
  have hv := offDiag S (fun a => e a + (∑ k, y k a * y k a)) (fun a b => C a b + 2 * (∑ k, y k a * y k b))
    (M-1:ℝ) t pair
  simp_rw [diag, zero_add, sum_add_distrib, ← mul_sum] at hv
  have hpos : 0 < (M-1:ℝ) := by
    have : (1:ℝ) < M := by exact_mod_cast hM
    linarith
  have hp : 0 ≤ (M-S.card:ℝ) := sub_nonneg.mpr (by exact_mod_cast hm)
  rw [sum_add_distrib] at hu
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hv, mul_le_mul_of_nonneg_left hu hp, countBound hm ht,
    mul_nonneg hpos.le (gramTotal y S)]


variable {N : ℕ}
theorem split (i j : Fin N) (hne : i ≠ j) (f : Fin N → ℝ) :
    (∑ a, f a) = f i + f j + ∑ a ∈ ((univ.erase i).erase j), f a := by
  rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)]
  rw [add_assoc]

theorem outsideSize (i j : Fin N) (hne : i ≠ j) : (((univ.erase i).erase j)).card + 2 = N := by
  have h := card_erase_add_one (s := univ) (mem_univ i)
  have t := card_erase_add_one (s := univ.erase i) (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)
  rw [card_univ,Fintype.card_fin] at h
  omega

theorem splitTotal (i j : Fin N) (hne : i ≠ j) (C : Fin N → Fin N → ℝ)
    (hd : ∀ a, C a a = 0) (hs : ∀ a b, C b a = C a b) :
    (∑ a, ∑ b, C a b) = 2 * C i j +
      2 * (∑ a ∈ ((univ.erase i).erase j), (C i a + C j a)) +
      ∑ a ∈ ((univ.erase i).erase j), ∑ b ∈ ((univ.erase i).erase j), C a b := by
  rw [split i j hne]
  have e (a : Fin N) : (∑ b, C a b) = C i a + C j a + ∑ b ∈ ((univ.erase i).erase j), C a b := by
    rw [split i j hne, hs i a, hs j a]
  simp_rw [e, hd, hs i j, sum_add_distrib]
  ring


/-- Every first variation vanishes. -/
def H1 : Prop :=
  ∀ N : ℕ, ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ v : Fin N → EuclideanSpace ℝ (Fin 3),
      (∑ a, ∑ b, (dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) = 0

def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → N ≤ 8 → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
    Function.Injective x → ∀ i j : Fin N, i ≠ j → dist (x i) (x j) < 1 →
    (∀ a b : Fin N, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) →
    ∃ (v : Fin N → EuclideanSpace ℝ (Fin 3)) (d : ℕ) (y : Fin d → Fin N → ℝ) (w t : ℝ),
      let S := (univ.erase i).erase j
      let C := fun a b => ((dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) / w
      let K := fun a b => ∑ k, y k a * y k b
      let u := fun a => C i a + C j a + K a a
      0 < w ∧ 0 ≤ t ∧ 6 * t < 2 ∧ C i j = -1 ∧
      (∀ a ∈ S, u a ≤ t) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a + u b + 5 * (C a b + 2 * K a b) ≤ t

def H3 : Prop :=
  ∀ N : ℕ, 9 ≤ N → N ≤ 13 → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
    Function.Injective x → ∀ i j : Fin N, i ≠ j → dist (x i) (x j) < 1 →
    (∀ a b : Fin N, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) →
    ∃ (v : Fin N → EuclideanSpace ℝ (Fin 3)) (d : ℕ) (y : Fin d → Fin N → ℝ) (w t : ℝ),
      let S := (univ.erase i).erase j
      let C := fun a b => ((dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) / w
      let K := fun a b => ∑ k, y k a * y k b
      let u := fun a => C i a + C j a + K a a
      0 < w ∧ 0 ≤ t ∧ 11 * t < 2 ∧ C i j = -1 ∧
      (∀ a ∈ S, u a ≤ t) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a + u b + 10 * (C a b + 2 * K a b) ≤ t

/-- Find a better competitor for a stationary cluster with a short pair. -/
def H4 : Prop :=
  ∀ N : ℕ, 14 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective x →
    (∀ v : Fin N → EuclideanSpace ℝ (Fin 3), (∑ a, ∑ b, (dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) = 0) →
    (∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < 1) →
    ∃ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y < energy x

theorem main : H1 → H2 → H3 → H4 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R2.H3 := by
  intro variation small medium large N hn x hx _ short
  by_contra none
  have opt : IsOptimal x := ⟨hx, fun y hy => le_of_not_gt fun h => none ⟨y,hy,h⟩⟩
  have stat := variation N x opt
  by_cases hl : 14 ≤ N
  · exact none (large N hl x hx stat short)
  obtain ⟨a,b,hab,hlt⟩ := short
  let P := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  obtain ⟨⟨i,j⟩,hp,hm⟩ := exists_min_image P (fun p => dist (x p.1) (x p.2))
    ⟨(a,b), by simp [P,hab]⟩
  have ne : i ≠ j := (mem_filter.mp hp).2
  have near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b) :=
    fun a b h => hm (a,b) (by simp [P,h])
  have lt := lt_of_le_of_lt (near a b hab) hlt
  have count := outsideSize i j ne
  rcases le_or_gt N 8 with hk | hk
  · obtain ⟨v,d,y,w,t,hw,ht,bound,first,one,two⟩ :=
      small N (by omega) hk x hx i j ne lt near
    let C := fun a b => ((dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) / w
    have self : ∀ a, C a a = 0 := by simp [C]
    have symm (a b) : C b a = C a b := by
      unfold C
      rw [dist_comm (x b), ← neg_sub (v a), ← neg_sub (x a), inner_neg_left, inner_neg_right, neg_neg]
    have zero : (∑ a, ∑ b, C a b) = 0 := by
      simp only [C, ← sum_div, stat v, zero_div]
    have upper := chargeBound (M := 6) ((univ.erase i).erase j)
      (fun a => C i a + C j a) C y t ht (by omega) (by decide) self one
      (by intro a ha b hb h; norm_num; exact two a ha b hb h)
    rw [splitTotal i j ne C self symm, show C i j = -1 from first] at zero
    norm_num at upper
    linarith only [zero,upper,bound]
  · obtain ⟨v,d,y,w,t,hw,ht,bound,first,one,two⟩ :=
      medium N (by omega) (by omega) x hx i j ne lt near
    let C := fun a b => ((dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) / w
    have self : ∀ a, C a a = 0 := by simp [C]
    have symm (a b) : C b a = C a b := by
      unfold C
      rw [dist_comm (x b), ← neg_sub (v a), ← neg_sub (x a), inner_neg_left, inner_neg_right, neg_neg]
    have zero : (∑ a, ∑ b, C a b) = 0 := by
      simp only [C, ← sum_div, stat v, zero_div]
    have upper := chargeBound (M := 11) ((univ.erase i).erase j)
      (fun a => C i a + C j a) C y t ht (by omega) (by decide) self one
      (by intro a ha b hb h; norm_num; exact two a ha b hb h)
    rw [splitTotal i j ne C self symm, show C i j = -1 from first] at zero
    norm_num at upper
    linarith only [zero,upper,bound]

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R2_H3_R1
