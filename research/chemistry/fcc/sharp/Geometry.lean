import Transport

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section CenterPart

/-!
# Centers of the first transport coordinate

Balance controls the first moments of the source by pairing opposite
sides of a reflection plane. For the target, every cumulative count of
the binned transport has error at most one source row. Summing these
errors bounds the displacement of the mean.
-/

namespace FCC.Transport
open Finset

variable {s t : Finset Site} {m K : ℕ} {f : Site → ℤ}

private theorem mean_diff (hb : Balanced s) (i j : Fin 4) :
    (∑ x ∈ s, (x i : ℝ)) - (∑ x ∈ s, (x j : ℝ)) ≤ s.card := by
  by_cases hij : i = j
  · subst j; simp
  let p := fun x : Site => 1 < x i - x j
  let u := s.filter p
  let v := s.filter (fun x => ¬ p x)
  let g := fun x : Site => 1 - ((x i : ℝ) - x j)
  have hsub : u.image (flipAt i j 1) ⊆ v := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb x hx i j hij 1 (by decide) hp,
      Balance.outer_flip hij 1 x hp⟩
  have hsum : (∑ y ∈ u.image (flipAt i j 1), g y) ≤ ∑ y ∈ v, g y := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro y hy _
    have hy' : y i - y j ≤ 1 := not_lt.mp (mem_filter.mp hy).2
    exact sub_nonneg.mpr (by exact_mod_cast hy')
  have he : (∑ y ∈ u.image (flipAt i j 1), g y) = -(∑ x ∈ u, g x) := by
    rw [sum_image (Balance.invol hij 1).injective.injOn, ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    simp [g, flipAt, Ne.symm hij]
    ring
  have hh : 0 ≤ ∑ x ∈ s, g x := by
    rw [← sum_filter_add_sum_filter_not s p g]
    rw [he] at hsum
    exact neg_le_iff_add_nonneg'.mp hsum
  simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hh
  exact sub_nonneg.mp hh

private theorem mean_one (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (i : Fin 4) :
    |(∑ x ∈ s, (x i : ℝ)) - (s.card : ℝ)*3*m/2| ≤ s.card := by
  have hsum : (∑ x ∈ s, ((x 0 : ℝ) + x 1 + x 2 + x 3)) = ∑ _ ∈ s, 6*(m:ℝ) := by
    apply sum_congr rfl
    intro x hx
    have := hs _ hx
    unfold level at this
    exact_mod_cast this
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  apply abs_le.mpr
  constructor
  · linarith only [hsum, mean_diff hb 0 i, mean_diff hb 1 i, mean_diff hb 2 i, mean_diff hb 3 i]
  · linarith only [hsum, mean_diff hb i 0, mean_diff hb i 1, mean_diff hb i 2, mean_diff hb i 3]

private def invert (K : ℕ) (x : Site) : Site := fun i => 3*(K:ℤ)-x i

private theorem target_nonempty (K : ℕ) : (poly K 0 0 0).Nonempty := by
  refine ⟨![(K:ℤ), K, 2*(K:ℤ), 2*(K:ℤ)], ?_⟩
  simp [mem_poly]
  omega

private theorem target_mean (c : ℕ)
    (hf : ∀ x, f (invert K x) = c*(K:ℤ)-f x) :
    (∑ x ∈ poly K 0 0 0, (f x : ℝ)) = ((poly K 0 0 0).card : ℝ)*c*K/2 := by
  have hi : Function.Involutive (invert K) := by
    intro x
    funext i
    simp [invert]
  have hmem : ∀ x ∈ poly K 0 0 0, invert K x ∈ poly K 0 0 0 := by
    intro x hx
    simp [mem_poly, invert] at hx ⊢
    omega
  have he : (∑ x ∈ poly K 0 0 0, (f (invert K x) : ℝ)) =
      ∑ x ∈ poly K 0 0 0, (f x : ℝ) := by
    apply sum_bij (fun x _ => invert K x) hmem
    · exact fun _ _ _ _ h => hi.injective h
    · exact fun x hx => ⟨invert K x, hmem _ hx, hi x⟩
    · exact fun _ _ => rfl
  simp only [hf, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sum_sub_distrib,
    sum_const, nsmul_eq_mul] at he
  linarith

private theorem row_le_J (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (hf : ∀ x y, f x = f y → x 1 = y 1 → x 0 = y 0) (z : ℤ) :
    (row s f z).card ≤ J s := by
  apply le_trans (b := (proj s 1 2).card) _ (by unfold J; omega)
  apply card_le_card_of_injOn (fun x => (x 1,x 2))
  · intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  · intro x hx y hy he
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    have h1 : x 1 = y 1 := congrArg Prod.fst he
    have h2 : x 2 = y 2 := congrArg Prod.snd he
    have h0 := hf x y (hx'.trans hy'.symm) h1
    have he' := (hs x hx).trans (hs y hy).symm
    unfold level at he'
    funext i
    fin_cases i <;> simp <;> omega

private theorem sum_cumul {N : ℕ} (h : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ (N:ℤ)) :
    (∑ z ∈ range N, cumul s f z) = (s.card : ℝ)*N - ∑ x ∈ s, (f x : ℝ) := by
  simp only [cumul, ← sum_boole]
  rw [sum_comm]
  have he : (s.card : ℝ)*N = ∑ _ ∈ s, (N:ℝ) := by rw [sum_const, nsmul_eq_mul]
  rw [he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  specialize h x hx
  have ht : (range N).filter (fun z : ℕ => f x ≤ (z:ℤ)) = Ico (f x).toNat N := by
    ext z
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [sum_boole, ht, Nat.card_Ico, Nat.cast_sub (by omega)]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg h.1

/-- At a fixed threshold there is at most one straddling source row. -/
private theorem cumul_error (ht : t.Nonempty) (hf : ∀ z, (row s f z).card ≤ J s) (z : ℤ) :
    |cumul s (fun x => bin s t f (f x)) z * (t.card:ℝ) -
      cumul t f z * (s.card:ℝ)| ≤ (J s:ℝ)*t.card := by
  rcases s.eq_empty_or_nonempty with h|h
  · subst s; simp [cumul]; positivity
  have hp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  let g := fun x => bin s t f (f x)
  change |cumul s g z * (t.card:ℝ) - cumul t f z * (s.card:ℝ)| ≤ _
  have hle : cumul s g z * (t.card:ℝ) ≤ cumul t f z * (s.card:ℝ) := by
    let u := s.filter fun x => g x ≤ z
    rcases u.eq_empty_or_nonempty with hu|hu
    · have h0 : cumul s g z = 0 := by change (u.card:ℝ) = 0; rw [hu]; simp
      rw [h0, zero_mul]
      unfold cumul
      positivity
    obtain ⟨x,hx,hmax⟩ := exists_max_image u f hu
    have h1 : cumul s g z ≤ cumul s f (f x) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1, hmax y hy⟩
    have h2 := (bin_bounds ht s f (f x)).2.trans (cumul_mono t f (mem_filter.mp hx).2)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ((div_le_iff₀ hp).mp h2)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  suffices hge : cumul t f z * (s.card:ℝ) ≤ (cumul s g z + J s) * (t.card:ℝ) by
    linarith
  by_cases ha : ∀ x ∈ s, g x ≤ z
  · have he : cumul s g z = s.card := by rw [cumul, filter_eq_self.mpr ha]
    have hb : cumul t f z ≤ t.card := Nat.cast_le.mpr (card_filter_le _ _)
    rw [he]
    exact (mul_le_mul_of_nonneg_right hb hp.le).trans (by rw [mul_comm (t.card:ℝ)]; gcongr; simp)
  push Not at ha
  obtain ⟨y,hy,hy'⟩ := ha
  let v := s.filter fun x => z < g x
  have hv : v.Nonempty := ⟨y, mem_filter.mpr ⟨hy, hy'⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image v f hv
  have h1 : cumul s f (f x - 1) ≤ cumul s g z := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨hw, hw'⟩ := mem_filter.mp hw
    apply mem_filter.mpr
    refine ⟨hw, le_of_not_gt (fun hgt => ?_)⟩
    have hlt := hmin w (mem_filter.mpr ⟨hw,hgt⟩)
    omega
  have h2 : cumul t f z ≤ mass s t f (f x) := by
    have h3 : z < bin s t f (f x) := (mem_filter.mp hx).2
    exact (cumul_mono t f (show z ≤ bin s t f (f x)-1 by omega)).trans (bin_bounds ht s f (f x)).1
  have h3 : cumul s f (f x) ≤ cumul s g z + J s := by
    rw [cumul_step]
    exact add_le_add h1 (Nat.cast_le.mpr (hf _))
  exact ((le_div_iff₀ hp).mp h2).trans (mul_le_mul_of_nonneg_right h3 (by positivity))

private theorem bin_error (ht : t.Nonempty) (hf : ∀ z, (row s f z).card ≤ J s)
    {N : ℕ} (hr : ∀ y ∈ t, 0 ≤ f y ∧ f y ≤ (N:ℤ))
    {d : ℝ} (hd : (∑ y ∈ t, (f y:ℝ)) = (t.card:ℝ)*d) :
    |(∑ x ∈ s, (bin s t f (f x) : ℝ)) - (s.card:ℝ)*d| ≤ (N:ℝ)*J s := by
  let g := fun x => bin s t f (f x)
  have hg : ∀ x ∈ s, 0 ≤ g x ∧ g x ≤ (N:ℤ) := by
    intro x _
    obtain ⟨y,hy,he⟩ := mem_image.mp (bin_mem ht s f (f x))
    change 0 ≤ bin s t f (f x) ∧ bin s t f (f x) ≤ (N:ℤ)
    rw [← he]
    exact hr y hy
  have he :
      |∑ z ∈ range N, (cumul s g z * (t.card:ℝ) - cumul t f z * (s.card:ℝ))| ≤
        ∑ _ ∈ range N, (J s:ℝ)*t.card :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => cumul_error ht hf z))
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_cumul hg, sum_cumul hr, hd,
    sum_const, nsmul_eq_mul, card_range] at he
  have ht' : 0 < (t.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
  apply (mul_le_mul_iff_left₀ ht').mp
  change |(∑ x ∈ s, (g x : ℝ)) - (s.card:ℝ)*d| * (t.card:ℝ) ≤ _
  rw [← abs_of_pos ht', ← abs_mul, abs_of_pos ht']
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2]

private theorem endpoint_error (ht : t.Nonempty) (hf : ∀ z, (row s f z).card ≤ J s)
    {N : ℕ} (hr : ∀ y ∈ t, 0 ≤ f y ∧ f y ≤ (N:ℤ))
    {d : ℝ} (hd : (∑ y ∈ t, (f y:ℝ)) = (t.card:ℝ)*d) :
    |(∑ x ∈ s, endpoint s t f (f x)) - (s.card:ℝ)*d| ≤ s.card + (N:ℝ)*J s := by
  apply (abs_sub_le _ (∑ x ∈ s, (bin s t f (f x):ℝ)) _).trans
  apply add_le_add _ (bin_error ht hf hr hd)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h : (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
  rw [h]
  apply sum_le_sum
  intro x _
  obtain ⟨hle,hge⟩ := endpoint_bounds ht s f (f x)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith only [hge]

private theorem center (hK : 100 ≤ K) (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (c : ℕ)
    (hf : ∀ x y, f x = f y → x 1 = y 1 → x 0 = y 0)
    (hi : ∀ x, f (invert K x) = c*(K:ℤ)-f x)
    (hr : ∀ y ∈ poly K 0 0 0, 0 ≤ f y ∧ f y ≤ ((6*K:ℕ):ℤ))
    (hmom : |(∑ x ∈ s, (f x:ℝ)) - (s.card:ℝ)*c*m/2| ≤ 2*s.card) :
    |∑ x ∈ s, ((f x:ℝ) - (m:ℝ)/K * endpoint s (poly K 0 0 0) f (f x))| ≤
      10 * s.card * (1 + (m:ℝ)/K) + 6 * (m:ℝ) * J s := by
  have hd : (∑ y ∈ poly K 0 0 0, (f y:ℝ)) = ((poly K 0 0 0).card:ℝ)*(c*K/2:ℝ) := by
    rw [target_mean c hi]
    ring
  have he := endpoint_error (target_nonempty K) (row_le_J hs hf) hr hd
  push_cast at he
  let r := (m:ℝ)/K
  have hp : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hr0 : 0 ≤ r := by unfold r; positivity
  have heq : r * K = (m:ℝ) := div_mul_cancel₀ _ hp
  rw [sum_sub_distrib, ← mul_sum]
  apply (abs_sub_le _ ((s.card:ℝ)*c*m/2) _).trans
  have hscale (u : ℝ) :
      (s.card:ℝ)*c*m/2 - r*u = r*((s.card:ℝ)*(c*K/2)-u) := by
    rw [← heq]
    ring
  change _ + |(s.card:ℝ)*c*m/2 - r*_| ≤ 10 * s.card * (1+r) + 6 * (m:ℝ) * J s
  rw [hscale, abs_mul, abs_of_nonneg hr0, abs_sub_comm ((s.card:ℝ)*(c*K/2))]
  apply (add_le_add hmom (mul_le_mul_of_nonneg_left he hr0)).trans
  have hj : r*(6*(K:ℝ)*J s) = 6*(m:ℝ)*J s := by rw [← heq]; ring
  have hs0 : 0 ≤ (s.card:ℝ) := by positivity
  linarith only [hj,hs0,mul_nonneg hs0 hr0]

theorem center_one (_hm : 100 ≤ m) (hK : 100 ≤ K)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) :
    |∑ x ∈ s, ((x 0:ℝ) - (m:ℝ)/K * endpoint s (poly K 0 0 0) (fun y => y 0) (x 0))| ≤
      10 * s.card * (1 + (m:ℝ)/K) + 6 * (m:ℝ) * J s := by
  apply center (f := fun x => x 0) hK hs 3
  · exact fun _ _ h _ => h
  · intro x; simp [invert]
  · intro y hy
    simp [mem_poly] at hy ⊢
    omega
  · simp only [Nat.cast_ofNat]
    exact (mean_one hs hb 0).trans (by linarith [Nat.cast_nonneg (α := ℝ) s.card])

theorem center_pair (_hm : 100 ≤ m) (hK : 100 ≤ K)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) :
    |∑ x ∈ s, (((x 0 + x 1:ℤ):ℝ) - (m:ℝ)/K *
      endpoint s (poly K 0 0 0) (fun y => y 0+y 1) (x 0+x 1))| ≤
      10 * s.card * (1 + (m:ℝ)/K) + 6 * (m:ℝ) * J s := by
  apply center (f := fun x => x 0+x 1) hK hs 6
  · intro x y h h1; omega
  · intro x; simp [invert]; ring
  · intro y hy
    simp [mem_poly] at hy ⊢
    omega
  · have h0 := abs_le.mp (mean_one hs hb 0)
    have h1 := abs_le.mp (mean_one hs hb 1)
    simp only [Int.cast_add, sum_add_distrib, Nat.cast_ofNat]
    rw [abs_le]
    constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2]

end FCC.Transport

end CenterPart


section EndpointsPart

/-!
# Support bounds from one-sided transport estimates

At a highest source row the displacement cannot exceed its mean by much.
At a lowest row the same estimate bounds the shortfall below the mean.
The target coordinate bounds then control the whole source.
-/

namespace FCC.Transport
open Finset

variable {k m : ℕ} {s : Finset Site}

private theorem center_small (hm : 10^40 ≤ scale k) (hc : Competitive k s) :
    10^32 * (10 * s.card * (1 + (scale k:ℝ)/10^250) + 6 * (scale k:ℝ) * J s) ≤
      (s.card:ℝ)*scale k := by
  have hm' : (10:ℝ)^40 ≤ scale k := by exact_mod_cast hm
  have h0 : 0 ≤ (scale k:ℝ) := by positivity
  have hn : (scale k:ℝ)^3 ≤ s.card := by
    linarith only [hc.2.1.1, pow_nonneg h0 3]
  have hj : (J s:ℝ) ≤ 100*(scale k:ℝ)^2 := by
    have h1 : 3*(scale k:ℝ) ≤ (scale k:ℝ)^2 := by nlinarith only [hm']
    linarith only [h1,hm',hc.2.2.2]
  have hj' : (scale k:ℝ)*J s ≤ 100*s.card := by
    linarith only [mul_le_mul_of_nonneg_left hj h0, hn]
  have hn' := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) s.card)
  linarith only [hn',hj', Nat.cast_nonneg (α := ℝ) s.card]

private theorem extremal {f : Site → ℤ} {F : ℤ → ℝ} (hm : 10^40 ≤ m)
    (hf : Fat s f) (hF : Monotone F)
    (hd : 10^110*(∑ x ∈ s, dropAt F (f x)) ≤ (m:ℝ)^3)
    (he : 10^32*|∑ x ∈ s, ((f x:ℝ) - F (f x))| ≤ (s.card:ℝ)*m)
    {a : ℕ} (hbox : ∀ z, 0 ≤ F z ∧ F z ≤ a*(m:ℝ)+(m:ℝ)/10^250)
    {x : Site} (hx : x ∈ s) :
    -(m:ℤ) ≤ 10^30*f x ∧ 10^30*f x ≤ ((a:ℤ)*10^30+1)*(m:ℤ) := by
  have hs : s.Nonempty := ⟨x,hx⟩
  have hp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 10^32 by positivity), ← abs_mul, abs_le] at he
  constructor
  · obtain ⟨u, hu, hmin⟩ := exists_min_image s f hs
    have h (y : Site) (hy : y ∈ s) :
        10^32*((f y:ℝ)-F (f y)) ≤ (m:ℝ)+10^32*((f u:ℝ)-F (f u)) := by
      linarith only [spread hm hf hF hd hu hy (hmin _ hy)]
    have hsum := sum_le_sum h
    rw [← mul_sum, sum_const, nsmul_eq_mul] at hsum
    have hu' : -(2*(m:ℝ)) ≤ 10^32*((f u:ℝ)-F (f u)) := by
      apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [hsum,he.1]
    have hux : (f u:ℝ) ≤ f x := by exact_mod_cast hmin x hx
    suffices -(m:ℝ) ≤ 10^30*(f x:ℝ) by exact_mod_cast this
    linarith only [hu', hux, (hbox (f u)).1, hm0]
  · obtain ⟨v, hv, hmax⟩ := exists_max_image s f hs
    have h (y : Site) (hy : y ∈ s) :
        10^32*((f v:ℝ)-F (f v)) ≤ (m:ℝ)+10^32*((f y:ℝ)-F (f y)) := by
      linarith only [spread hm hf hF hd hy hv (hmax _ hy)]
    have hsum := sum_le_sum h
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
    have hv' : 10^32*((f v:ℝ)-F (f v)) ≤ 2*(m:ℝ) := by
      apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [hsum,he.2]
    have hxv : (f x:ℝ) ≤ f v := by exact_mod_cast hmax x hx
    suffices 10^30*(f x:ℝ) ≤ ((a:ℝ)*10^30+1)*(m:ℝ) by exact_mod_cast this
    linarith only [hv',hxv,(hbox (f v)).2,hm0]

private theorem poly_has_point {K : ℕ} (hK : 100 ≤ K) : (poly K 0 0 0).Nonempty := by
  apply card_pos.mp
  apply (Nat.cast_pos (α := ℝ)).mp
  rw [nominal_card hK]
  positivity

private theorem endpoint_range {t : Finset Site} (hn : t.Nonempty) (s : Finset Site)
    {f : Site → ℤ} {a : ℕ} (ht : ∀ y ∈ t, 0 ≤ f y ∧ f y ≤ (a:ℤ)*10^250) (z : ℤ) :
    0 ≤ endpoint s t f z ∧ endpoint s t f z ≤ (a:ℝ)*10^250+1 := by
  obtain ⟨y,hy,he⟩ := mem_image.mp (bin_mem hn s f z)
  obtain ⟨hl,hu⟩ := ht y hy
  rw [he] at hl hu
  obtain ⟨hl',hu'⟩ := endpoint_bounds hn s f z
  have htop : (bin s t f z:ℝ) ≤ (a:ℝ)*10^250 := by exact_mod_cast hu
  exact ⟨le_trans (by exact_mod_cast hl) hl', hu'.trans (add_le_add_left htop 1)⟩

private theorem axis_support (hm : 10^40 ≤ scale k) (hc : Competitive k s)
    {f : Site → ℤ} (hf : Fat s f) {a : ℕ}
    (ht : ∀ y ∈ poly (10^250) 0 0 0, 0 ≤ f y ∧ f y ≤ (a:ℤ)*10^250)
    (hd : 10^110*(∑ x ∈ s, dropAt (fun z => ((scale k:ℝ)/(10^250:ℝ)) *
      endpoint s (poly (10^250) 0 0 0) f z) (f x)) ≤ (scale k:ℝ)^3)
    (hcenter : |∑ x ∈ s, ((f x:ℝ) - (scale k:ℝ)/10^250 *
      endpoint s (poly (10^250) 0 0 0) f (f x))| ≤
      10 * s.card * (1 + (scale k:ℝ)/10^250) + 6 * (scale k:ℝ) * J s)
    {x : Site} (hx : x ∈ s) :
    -(scale k:ℤ) ≤ 10^30*f x ∧ 10^30*f x ≤ ((a:ℤ)*10^30+1)*(scale k:ℤ) := by
  have hK : 100 ≤ (10:ℕ)^250 := by norm_num
  have hn := poly_has_point hK
  have h0 : 0 ≤ (scale k:ℝ)/10^250 := by positivity
  refine extremal hm hf ?_ hd ((mul_le_mul_of_nonneg_left hcenter (by positivity)).trans
    (center_small hm hc)) ?_ hx
  · intro z w hzw
    exact mul_le_mul_of_nonneg_left (endpoint_mono hn s f hzw) h0
  · intro z
    obtain ⟨hl,hu⟩ := endpoint_range hn s ht z
    refine ⟨mul_nonneg h0 hl, ?_⟩
    apply (mul_le_mul_of_nonneg_left hu h0).trans
    exact le_of_eq (by ring)

private theorem poly_one_bound {K : ℕ} (y : Site) (hy : y ∈ poly K 0 0 0) :
    0 ≤ y 0 ∧ y 0 ≤ 3*(K:ℤ) := by
  simp [mem_poly] at hy
  omega

private theorem poly_pair_bound {K : ℕ} (y : Site) (hy : y ∈ poly K 0 0 0) :
    0 ≤ y 0+y 1 ∧ y 0+y 1 ≤ 5*(K:ℤ) := by
  simp [mem_poly] at hy
  omega

theorem endpoints (hk : 10^550 ≤ scale k) (hc : Competitive k s)
    (hd : ∀ A : Axes, A = single ∨ A = pair →
      10^110*(∑ x ∈ s, dropAt (fun z => ((scale k:ℝ)/(10^250:ℝ)) *
        endpoint s (poly (10^250) 0 0 0) A.a z) (A.a x)) ≤ (scale k:ℝ)^3) :
    ∀ x ∈ s, -(scale k : ℤ) ≤ 10^30*x 0 ∧
      10^30*x 0 ≤ (3*10^30+1)*(scale k : ℤ) ∧
      10^30*(x 0+x 1) ≤ (5*10^30+1)*(scale k : ℤ) := by
  have hm : 10^40 ≤ scale k := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hk
  have hm' : 100 ≤ scale k := by omega
  have hK : 100 ≤ (10:ℕ)^250 := by norm_num
  intro x hx
  have h1 := center_one hm' hK hc.1 hc.2.2.1
  have h2 := center_pair hm' hK hc.1 hc.2.2.1
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h1 h2
  have hsingle := axis_support hm hc (fat_one hc.1 hc.2.2.1) (a := 3)
    (by exact_mod_cast poly_one_bound (K:=10^250)) (hd single (Or.inl rfl)) h1 hx
  have hpair := axis_support hm hc (fat_pair hc.1 hc.2.2.1) (a := 5)
    (by exact_mod_cast poly_pair_bound (K:=10^250)) (hd pair (Or.inr rfl)) h2 hx
  exact ⟨hsingle.1, hsingle.2, hpair.2⟩

end FCC.Transport

end EndpointsPart


section PermutePart

/-!
# Support estimates in every coordinate direction

The six reorderings below cover all six unordered coordinate pairs in
the first two slots. Reversing the pair 03 also puts every coordinate
in the first slot at least once. The projection sum is invariant under
each of these reorderings.
-/

namespace FCC
open Finset

private def order (j : Fin 6) : Fin 4 → Fin 4 :=
  ![![0,0,3,1,1,2] j, ![1,2,0,2,3,3] j, ![2,1,1,0,0,0] j, ![3,3,2,3,2,1] j]

private def reorder (j : Fin 6) (x : Site) : Site := fun i => x (order j i)

private theorem order_inj (j : Fin 6) : Function.Injective (order j) := by
  have h : ∀ j a b, order j a = order j b → a = b := by decide
  exact fun _ _ => h j _ _

private theorem reorder_inj (j : Fin 6) : Function.Injective (reorder j) := by
  have h : ∀ j a, ∃ b, order j b = a := by decide
  intro x y he
  funext a
  obtain ⟨b,rfl⟩ := h j a
  exact congrFun he b

private theorem reorder_level (j : Fin 6) (x : Site) : level (reorder j x) = level x := by
  fin_cases j <;> simp [level,reorder,order] <;> ring

private theorem reorder_balanced {s : Finset Site} (hb : Balanced s) (j : Fin 6) :
    Balanced (s.image (reorder j)) := by
  intro z hz a b hab d hd hg
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hne : order j a ≠ order j b := fun he => hab (order_inj j he)
  refine mem_image.mpr ⟨_,hb x hx _ _ hne d hd hg,?_⟩
  funext k
  simp only [reorder,flipAt,(order_inj j).eq_iff]

private theorem proj_reorder (s : Finset Site) (j : Fin 6) (a b : Fin 4) :
    proj (s.image (reorder j)) a b = proj s (order j a) (order j b) := by
  rw [proj,image_image]
  rfl

private theorem proj_reverse (s : Finset Site) (a b : Fin 4) :
    (proj s b a).card = (proj s a b).card := by
  have he : proj s b a = (proj s a b).image Prod.swap := by
    rw [proj,proj,image_image]
    rfl
  rw [he]
  apply card_image_of_injective
  intro x y h
  simpa using congrArg Prod.swap h

private theorem reorder_J (s : Finset Site) (j : Fin 6) :
    J (s.image (reorder j)) = J s := by
  have h01 := proj_reverse s 0 1
  have h02 := proj_reverse s 0 2
  have h03 := proj_reverse s 0 3
  have h12 := proj_reverse s 1 2
  have h13 := proj_reverse s 1 3
  have h23 := proj_reverse s 2 3
  fin_cases j <;> simp [J,proj_reorder,order] <;> omega

private theorem competitive_reorder {k : ℕ} {s : Finset Site} (hs : Competitive k s) (j : Fin 6) :
    Competitive k (s.image (reorder j)) := by
  refine ⟨?_,by rw [card_image_of_injective _ (reorder_inj j)]; exact hs.2.1,
    reorder_balanced hs.2.2.1 j,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (reorder_level j y).trans (hs.1 y hy)
  · rw [reorder_J]
    exact hs.2.2.2

theorem all_support {k : ℕ}
    (h : ∀ s, Competitive k s → ∀ x ∈ s, -(scale k : ℤ) ≤ 10^30*x 0 ∧
      10^30*x 0 ≤ (3*10^30+1)*(scale k : ℤ) ∧
      10^30*(x 0+x 1) ≤ (5*10^30+1)*(scale k : ℤ))
    {s : Finset Site} (hs : Competitive k s) (x : Site) (hx : x ∈ s) :
    (∀ i, -(scale k : ℤ) ≤ 10^30*x i ∧ 10^30*x i ≤ (3*10^30+1)*(scale k : ℤ)) ∧
    ∀ j, 10^30*peelPair x j ≤ (5*10^30+1)*(scale k : ℤ) := by
  have ht (j : Fin 6) := h _ (competitive_reorder hs j) _ (mem_image_of_mem (reorder j) hx)
  constructor
  · intro i
    have hfirst : ∀ a, ∃ j, order j 0 = a := by decide
    obtain ⟨j,rfl⟩ := hfirst i
    exact ⟨(ht j).1,(ht j).2.1⟩
  · intro j
    have he : peelPair x j = reorder j x 0 + reorder j x 1 := by
      fin_cases j <;> simp [peelPair,reorder,order,add_comm]
    rw [he]
    exact (ht j).2.2

/-- Convert the rational supporting inequalities to integer shifts,
and retain the coarser envelope used by the layer selection argument. -/
theorem support_expanded {k : ℕ}
    (h : ∀ s, Competitive k s → ∀ x ∈ s, -(scale k : ℤ) ≤ 10^30*x 0 ∧
      10^30*x 0 ≤ (3*10^30+1)*(scale k : ℤ) ∧
      10^30*(x 0+x 1) ≤ (5*10^30+1)*(scale k : ℤ))
    {s : Finset Site} (hs : Competitive k s) :
    s ⊆ poly (scale k) (fun _ => ((scale k / 10^30 : ℕ) : ℤ))
      (fun _ => ((scale k / 10^30 : ℕ) : ℤ)) (fun _ => ((scale k / 10^30 : ℕ) : ℤ)) ∧
      Outer (scale k) s := by
  constructor
  · intro x hx
    obtain ⟨h₁,h₂⟩ := all_support h hs x hx
    refine Holes.mem_all.mpr ⟨hs.1 x hx,?_,?_⟩
    · intro i
      specialize h₁ i
      norm_num at h₁ ⊢
      omega
    · intro j
      specialize h₂ j
      norm_num at h₂ ⊢
      omega
  · intro x hx
    obtain ⟨h₁,h₂⟩ := all_support h hs x hx
    constructor
    · intro i
      specialize h₁ i
      norm_num at h₁
      omega
    · intro j
      specialize h₂ j
      norm_num at h₂
      omega

end FCC

end PermutePart


section ConclusionPart

/-! Combining global support control with the fitted local comparison. -/

namespace FCC
open OMA.S_fcc_clusters_have_most_contacts_large_n

theorem global_support {k : ℕ} (hk : 10^550 ≤ scale k) (s : Finset Site)
    (hc : Competitive k s) :
    s ⊆ expanded (scale k) (scale k / 10^30) ∧ Outer (scale k) s :=
  support_expanded (fun _ h => Transport.endpoints hk h (Transport.slope_estimate hk h)) hc

theorem full_geometry {k : ℕ} (hk : 10^550 ≤ scale k) : LocalGeometry k := by
  have hm : 10^30 ≤ scale k := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hk
  intro s hc
  obtain ⟨hex,ho⟩ := global_support hk s hc
  have hw := close_of_subset hm (Nat.mul_div_le _ _) hc.2.1.1 hex
  have hi := Holes.core_of_close (by omega) hc.1 hc.2.2.1 hw
  exact local_estimates (by omega) hc.1 hc.2.2.1 ho hi

end FCC

end ConclusionPart
