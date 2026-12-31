import LocalCost

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section UpperPart

/-! # A common divergence estimate for the two slice directions -/

namespace FCC.Transport
open Finset

variable {A : Axes} {s t : Finset Site} {r : ℤ} {K : ℕ}

private theorem regular (hA : A = single ∨ A = pair) (hs : ∀ x ∈ s, level x = r) :
    A.Regular s := by
  intro x hx y hy ha hb hc
  have h := (hs _ hx).trans (hs _ hy).symm
  unfold level at h
  rcases hA with rfl | rfl <;> simp only [single,pair] at ha hb hc <;>
    ext i <;> fin_cases i <;> simp <;> omega

private noncomputable def transportCenter (K : ℕ) (a b c : ℝ) : Fin 4 → ℝ :=
  ![a - 3*K/2,b - 3*K/2,c - 3*K/2,9*K/2-a-b-c]

private theorem center_near {y : Site} (hy : y ∈ poly K 0 0 0) {a b c : ℝ}
    (ha : |a-y 0| ≤ 1) (hb : |b-y 1| ≤ 1) (hc : |c-y 2| ≤ 1) (i : Fin 4) :
    |transportCenter K a b c i - (y i - 3*(K:ℝ)/2)| ≤ 3 := by
  have h : (y 0 : ℝ) + y 1 + y 2 + y 3 = 6*(K : ℝ) := by exact_mod_cast (mem_poly.mp hy).1
  simp only [abs_le] at ha hb hc ⊢
  fin_cases i <;> simp [transportCenter] <;> constructor <;> linarith

private theorem center_spec {y : Site} (hy : y ∈ poly K 0 0 0) {a b c : ℝ}
    (ha : |a-y 0| ≤ 1) (hb : |b-y 1| ≤ 1) (hc : |c-y 2| ≤ 1) :
    (∑ i, transportCenter K a b c i) = 0 ∧
    (∀ i, |transportCenter K a b c i| ≤ 3*((K:ℝ)+10)/2) ∧
    ∀ i j, i ≠ j → |transportCenter K a b c i + transportCenter K a b c j| ≤ 2*((K:ℝ)+10) := by
  have near := center_near hy ha hb hc
  rw [mem_poly] at hy
  simp only [Pi.zero_apply, neg_zero, add_zero] at hy
  refine ⟨?_,?_,?_⟩
  · simp [Fin.sum_univ_four,transportCenter]; ring
  · intro i
    have h : 0 ≤ y i ∧ y i ≤ 3*(K:ℤ) := by fin_cases i <;> simp <;> omega
    have h' : (0:ℝ) ≤ y i ∧ (y i:ℝ) ≤ 3*K := by exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (near i),h']
  · intro i j hij
    have h : (K:ℤ) ≤ y i + y j ∧ y i + y j ≤ 5*(K:ℤ) := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    have h' : (K:ℝ) ≤ y i + y j ∧ (y i:ℝ) + y j ≤ 5*K := by exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (near i),abs_le.mp (near j),h']

private noncomputable def singleMap (s : Finset Site) (K : ℕ) (x : Site) :=
  let t := poly K 0 0 0
  transportCenter K (single.val1 s t x) (single.val2 s t x) (single.val3 s t x)

private noncomputable def pairMap (s : Finset Site) (K : ℕ) (x : Site) :=
  let t := poly K 0 0 0
  transportCenter K (pair.val2 s t x) (pair.val1 s t x - pair.val2 s t x) (pair.val3 s t x)

private theorem singleW (s : Finset Site) (ht : (poly K 0 0 0).Nonempty) :
    InW (singleMap s K) (K+10) := by
  intro x
  obtain ⟨y,hy,h1,h2,h3⟩ := single.target ht s x
  simp only [single] at h1 h2 h3
  apply center_spec hy <;> rw [abs_le] <;> simp only [single] <;> constructor <;> linarith

private theorem pairW (s : Finset Site) (ht : (poly K 0 0 0).Nonempty) :
    InW (pairMap s K) (K+10) := by
  intro x
  obtain ⟨y,hy,h1,h2,h3⟩ := pair.target ht s x
  simp only [pair, Int.cast_add] at h1 h2 h3
  apply center_spec hy <;> rw [abs_le] <;> simp only [pair] <;> constructor <;> linarith

private theorem single_gain (s : Finset Site) (K : ℕ) :
    (∑ x ∈ s, single.gain s (poly K 0 0 0) x) =
    ∑ i, delta s (root i 3) (fun x => singleMap s K x i) := by
  rw [Fin.sum_univ_four]
  simp only [delta, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [root_self, sub_zero]
  simp [singleMap,transportCenter,Axes.gain,Axes.increment,Axes.val1,Axes.val2,Axes.val3,
    Axes.src2,Axes.src3,Axes.tgt2,Axes.tgt3,single,root]

private theorem pair_gain (s : Finset Site) (K : ℕ) (u : Site) :
    (∑ x ∈ s, pair.gain s (poly K 0 0 0) (x-u)) =
    grouped s (shift (pairMap s K) u) := by
  simp only [grouped,delta, ← sum_add_distrib,shift]
  apply sum_congr rfl
  intro x _
  have e (v : Site) : x - v - u = x - u - v := by rw [sub_sub,add_comm,sub_sub]
  rw [e (root 1 3),e (root 0 1),e (root 2 3)]
  generalize x - u = y
  have ha : pair.a (y - root 1 3) = pair.a y - 1 := by simp [pair,root]; ring
  have hb : pair.a (y - root 0 1) = pair.a y := by simp [pair,root]
  have hc : pair.b (y - root 0 1) = pair.b y - 1 := by simp [pair,root]
  have hd : pair.a (y - root 2 3) = pair.a y := by simp [pair,root]
  have he : pair.b (y - root 2 3) = pair.b y := by simp [pair,root]
  have hf : pair.c (y - root 2 3) = pair.c y - 1 := by simp [pair,root]
  simp [pairMap,transportCenter,Axes.gain,Axes.increment,Axes.val1,Axes.val2,Axes.val3,
    Axes.src2,Axes.src3,Axes.tgt2,Axes.tgt3,ha,hb,hc,hd,he,hf]
  ring

private theorem gain_bound (hA : A = single ∨ A = pair) (hs : ∀ x ∈ s, level x = r)
    (hb : Balanced s) (ht : (poly K 0 0 0).Nonempty) (u : Finset Site)
    (hu : ∀ x ∈ u, ∀ n ∈ range K, x + n • root 1 3 ∈ s) (hu' : u ⊆ s) :
    (K:ℝ) * (∑ x ∈ u, A.gain s (poly K 0 0 0) x) ≤ ((K:ℝ)+3)*(K+10)*J s := by
  rcases hA with rfl|rfl
  · have h := divergence hs hb (by positivity) (singleW s ht)
    rw [← single_gain] at h
    have hl := sum_le_sum_of_subset_of_nonneg hu'
      (fun x _ _ => single.gain_nonneg ht s x)
    have hz : 0 ≤ ((K:ℝ)+10) * J s := by positivity
    linarith only [hz,mul_le_mul_of_nonneg_left (hl.trans h) (Nat.cast_nonneg (α := ℝ) K)]
  · apply le_trans _ (grouped_divergence hs hb (by positivity) (pairW s ht) K)
    have h (n : ℕ) (hn : n ∈ range K) : (∑ x ∈ u, pair.gain s (poly K 0 0 0) x) ≤
        grouped s (shift (pairMap s K) (n • root 1 3)) := by
      rw [← pair_gain]
      let v := n • root 1 3
      have hsub : u.image (fun x => x+v) ⊆ s := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact hu x hx n hn
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
        pair.gain_nonneg ht s (x-v)))
      rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
      simp
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum h

private def fringe (s : Finset Site) (K : ℕ) :=
  (range K).biUnion fun n => (ends s 1 3).image (fun x => x - n • root 1 3)

private theorem fringe_bound (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) (K : ℕ) :
    (fringe s K).card ≤ K * J s := by
  have he := ends_bound hs hb (show Line.Order4 1 3 0 2 by intro x; unfold level; ring) (by decide)
  have hj : (proj s 0 2).card ≤ J s := by unfold J; omega
  apply card_biUnion_le.trans
  have hu (n : ℕ) : ((ends s 1 3).image (fun x => x - n • root 1 3)).card ≤ J s :=
    card_image_le.trans (he.trans hj)
  simpa using (sum_le_sum (s := range K) (fun n _ => hu n))

private theorem inside {x : Site} (hx : x ∈ s) (hf : x ∉ fringe s K)
    (n : ℕ) (hn : n ∈ range K) : x + n • root 1 3 ∈ s := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hn' : n ∈ range K := mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp hn))
    rw [succ_nsmul,← add_assoc]
    by_contra he
    apply hf
    exact mem_biUnion.mpr ⟨n,hn',mem_image.mpr ⟨x+n • root 1 3,
      mem_filter.mpr ⟨ih hn',he⟩,add_sub_cancel_right _ _⟩⟩

private theorem proj_bounds (hA : A = single ∨ A = pair) (hs : ∀ x ∈ s, level x = r) :
    (s.image (fun x => (A.b x,A.c x))).card ≤ J s ∧
    (s.image (fun x => (A.a x,A.c x))).card ≤ J s ∧
    (s.image (fun x => (A.a x,A.b x))).card ≤ J s := by
  rcases hA with rfl|rfl
  · change (proj s 1 2).card ≤ J s ∧ (proj s 0 2).card ≤ J s ∧ (proj s 0 1).card ≤ J s
    unfold J; omega
  · refine ⟨show (proj s 0 2).card ≤ J s by unfold J; omega,?_,?_⟩
    · let f := fun z : ℤ × ℤ => (r-z.1-z.2,z.1)
      have hsub : s.image (fun x => (pair.a x,pair.c x)) ⊆ (proj s 2 3).image f := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        refine mem_image.mpr ⟨(x 2,x 3), mem_image_of_mem (fun x : Site => (x 2,x 3)) hx,?_⟩
        have h := hs x hx
        unfold level at h
        exact Prod.ext (show r-x 2-x 3=x 0+x 1 by omega) rfl
      exact (card_le_card hsub).trans (card_image_le.trans (by unfold J; omega))
    · let f := fun z : ℤ × ℤ => (z.1+z.2,z.1)
      have hsub : s.image (fun x => (pair.a x,pair.b x)) ⊆ (proj s 0 1).image f := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨(x 0,x 1), mem_image_of_mem (fun x : Site => (x 0,x 1)) hx,rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by unfold J; omega))

private theorem coord_bounds (hA : A = single ∨ A = pair) {y : Site} (hy : y ∈ poly K 0 0 0) :
    (0 ≤ A.a y ∧ A.a y ≤ 6*(K:ℤ)) ∧ (0 ≤ A.b y ∧ A.b y ≤ 6*(K:ℤ)) ∧
    (0 ≤ A.c y ∧ A.c y ≤ 6*(K:ℤ)) := by
  rw [mem_poly] at hy
  simp only [Pi.zero_apply,neg_zero,add_zero] at hy
  rcases hA with rfl|rfl <;> simp only [single,pair] <;> omega

private theorem cost_bound (hA : A = single ∨ A = pair) (hs : ∀ x ∈ s, level x = r)
    (hK : 0 < K) : A.cost s (poly K 0 0 0) ≤ 21*K*J s := by
  have aux (f : Site → ℤ) (h : ∀ y ∈ poly K 0 0 0, 0 ≤ f y ∧ f y ≤ 6*(K:ℤ)) :
      ((poly K 0 0 0).image f).card ≤ 7*K := by
    apply le_trans _ (show (Icc (0:ℤ) (6*(K:ℤ))).card ≤ 7*K by rw [Int.card_Icc]; omega)
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr (h x hx)
  obtain ⟨hp,hq,hr⟩ := proj_bounds hA hs
  have h1 := Nat.mul_le_mul (aux A.a (fun _ h => (coord_bounds hA h).1)) hp
  have h2 := Nat.mul_le_mul (aux A.b (fun _ h => (coord_bounds hA h).2.1)) hq
  have h3 := Nat.mul_le_mul (aux A.c (fun _ h => (coord_bounds hA h).2.2)) hr
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq (by ring)

private theorem constant_no_cross (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ)
    (h : ∀ y ∈ t, f y = 0) : ¬ Cross s t f z := by
  obtain ⟨y,hy,he⟩ := mem_image.mp (bin_mem ht s f z)
  have hz : bin s t f z = 0 := he.symm.trans (h _ hy)
  have he' : t.filter (fun x => f x ≤ 0-1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    rw [h _ hx] at hf
    omega
  rw [Cross,hz,cumul,he',card_empty,Nat.cast_zero]
  exact not_lt.mpr (mass_nonneg _ _ _ _)

private theorem good_zero (hA : A = single ∨ A = pair)
    (ht : (poly 0 0 0 0).Nonempty) (s : Finset Site) (x : Site) :
    A.Good s (poly 0 0 0 0) x := by
  refine ⟨constant_no_cross ht _ _ _ ?_,
    constant_no_cross (A.tgt2_nonempty ht s x) _ _ _ ?_,
    constant_no_cross (A.tgt3_nonempty ht s x) _ _ _ ?_⟩
  · intro y hy
    have h := (coord_bounds hA hy).1
    omega
  · intro y hy
    have h := (coord_bounds hA (mem_filter.mp hy).1).2.1
    omega
  · intro y hy
    have h := (coord_bounds hA (mem_filter.mp (mem_filter.mp hy).1).1).2.2
    omega

/-- Uniform upper bound for both choices of height. Every retained site
has a full triangular Jacobian inequality. -/
theorem upper {A : Axes} (hA : A = single ∨ A = pair) {s : Finset Site} {r : ℤ}
    (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) (K : ℕ) (ht : (poly K 0 0 0).Nonempty) :
    let t := poly K 0 0 0
    A.Regular s ∧ A.Regular t ∧ ∃ u ⊆ s, s.card ≤ u.card + 1000*K*J s ∧
    (K:ℝ)*(∑ x ∈ u, A.gain s t x) ≤ ((K:ℝ)+3)*(K+10)*J s ∧ ∀ x ∈ u, A.Good s t x := by
  have hs' := regular hA hs
  refine ⟨hs',regular hA (r := 6*(K:ℤ)) (fun _ hx => (mem_poly.mp hx).1),?_⟩
  rcases K.eq_zero_or_pos with hK|hK
  · subst K
    refine ⟨s,Subset.rfl,by simp,?_,fun x _ => good_zero hA ht s x⟩
    simp only [Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨u,hu,hc,hg⟩ := Axes.exceptional hs' ht
  have hu' : u \ fringe s K ⊆ s := sdiff_subset.trans hu
  refine ⟨u \ fringe s K,hu',?_,gain_bound hA hs hb ht _ ?_ hu',?_⟩
  · have hcf := (card_le_card (inter_subset_right (s₁ := u) (s₂ := fringe s K))).trans
      (fringe_bound hs hb K)
    have hcc := cost_bound hA hs hK
    have hh := card_sdiff_add_card_inter u (fringe s K)
    rw [mul_assoc] at hcc ⊢
    omega
  · intro x hx
    exact inside (hu' hx) (mem_sdiff.mp hx).2
  · exact fun x hx => hg x (mem_sdiff.mp hx).1

end FCC.Transport

end UpperPart


section QuantitativePart

/-! Explicit but deliberately conservative separation of the three scales.
The mesh parameter is 10^250 and m is at least 10^550. -/

namespace FCC.Transport
open Finset

private theorem ratio_large {m n t : ℝ} (hm : 10^200*10^200*10^150 ≤ m) (hn : 0 < n)
    (hu : n ≤ 16*m^3 + 50*m^2) (ht : 16*(10^250)^3+15*(10^250)^2 ≤ t) :
    1 ≤ (m/10^250)^3 * (t/n) := by
  have hm₀ : 0 ≤ m := by linarith
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg m)
  have h' := mul_le_mul_of_nonneg_left ht (pow_nonneg hm₀ 3)
  rw [div_pow,div_mul_div_comm,le_div_iff₀ (by positivity)]
  linarith only [hu,h,h',sq_nonneg m]

private theorem numeric_gain {m n j u g d : ℝ}
    (hm : 10^200*10^200*10^150 ≤ m) (hn : 16*m^3 ≤ n) (hu : n ≤ 16*m^3 + 50*m^2)
    (hj : j ≤ 48*m^2+120*m) (_hsub : u ≤ n)
    (he : n ≤ u + 1000*10^250*j)
    (hg : 10^250*g ≤ (10^250+3)*(10^250+10)*j)
    (hd : 10^120*d ≤ u + 10^240 * (m/10^250*g-3*u) + 10^120 * (n-u)) :
    10^110*d ≤ m^3 := by
  have hm₀ : 0 ≤ m := by linarith
  have hm₁ : m ≤ m^2 := by nlinarith only [hm,hm₀]
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg m)
  have h' := mul_le_mul_of_nonneg_left hg hm₀
  have h'' := mul_le_mul_of_nonneg_left hj hm₀
  linarith only [hn,hu,hj,he,hd,h,h',h'',hm₁,sq_nonneg m]

set_option maxHeartbeats 1200000 in
theorem slope_estimate {k : ℕ} {s : Finset Site} (hk : 10^550 ≤ scale k)
    (hc : Competitive k s) (A : Axes) (hA : A = single ∨ A = pair) :
    10^110*(∑ x ∈ s, dropAt (fun z => ((scale k:ℝ)/(10^250:ℝ)) *
      endpoint s (poly (10^250) 0 0 0) A.a z) (A.a x)) ≤ (scale k:ℝ)^3 := by
  have hm : 10^200*10^200*10^150 ≤ (scale k:ℝ) := by
    have hmAux : 10^200*10^200*10^150 ≤ scale k := by
      rw [← pow_add,← pow_add]; exact hk
    exact_mod_cast hmAux
  have ht := nominal_card (m := 10^250) (by norm_num)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at ht
  have ht' : (poly (10^250) 0 0 0).Nonempty := by
    apply card_pos.mp
    have h : (0:ℝ) < (poly (10^250) 0 0 0).card := by rw [ht]; positivity
    exact_mod_cast h
  obtain ⟨hs,hr,u,hu,he,hg,hgood⟩ := upper hA hc.1 hc.2.2.1 (10^250) ht'
  obtain ⟨hl,hh⟩ := hc.2.1
  have hj' := hc.2.2.2
  have hp : (0:ℝ) < s.card := lt_of_lt_of_le (by have h : (0:ℝ) < scale k := by linarith
                                                 positivity) hl
  have hR := ratio_large (t := (poly (10^250) 0 0 0).card) hm hp hh (by linarith only [ht])
  have hd := total_deficit hs hr ht' hu hgood (by positivity) hR
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hg
  exact numeric_gain hm hl hh hj' (Nat.cast_le.mpr (card_le_card hu))
    (by exact_mod_cast he) hg hd

end FCC.Transport

end QuantitativePart
