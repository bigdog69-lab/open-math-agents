import Planar

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section PeelingPart

/-!
# Cost of clipping all exterior layers

The threshold is three quarters of the nominal area. An exterior layer
contains at most that many points, even after earlier layers have been
removed. Charging in order avoids repeated charges for the same line.
-/

open Finset
namespace FCC
namespace Peel

variable {m : ℕ} {s a : Finset Site} {t : ℤ} {i j k l : Fin 4}
  {p q : Site} {r : Fin 6 → ℤ}

private theorem singleton_price {b L : ℕ} (hm : 100 ≤ m) (hb : 4*b ≤ 9*m^2)
    (hl : 12*b ≤ L^2+3) : 23*b ≤ 10*m*L := by
  by_cases hc : b ≤ 30
  · by_cases hz : b = 0
    · simp [hz]
    have hl' : 1 ≤ L := by
      by_contra! h
      rw [show L = 0 by omega] at hl
      norm_num at hl
      omega
    have h := Nat.mul_le_mul (show 1000 ≤ 10*m by omega) hl'
    omega
  by_contra! h
  have hf := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
  linarith only [hf, Nat.mul_le_mul_right b hb, Nat.mul_le_mul_right (m^2) hl,
    Nat.mul_le_mul_right (m^2) (show 31 ≤ b by omega), Nat.zero_le (m^2)]

private theorem pair_price {b L : ℕ} (hb : 4*b ≤ 3*m^2)
    (hl : 4*b ≤ L^2) : 23*b ≤ 10*m*L := by
  by_contra! h
  have hf := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
  linarith only [hf, Nat.mul_le_mul_right b hb, Nat.mul_le_mul_right (m^2) hl,
    Nat.zero_le (b*m^2)]

private theorem four_ext (ho : Line.Order4 i j k l) {x y : Site} (h : level x = level y)
    (hi : x i = y i) (hj : x j = y j) (hk : x k = y k) (hl : x l = y l) : x = y := by
  by_contra he
  have hn := normSq_ge_two h he
  rw [Line.norm_order ho,hi,hj,hk,hl] at hn
  norm_num at hn

theorem single_slice_planar (ho : Line.Order4 i j k l) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (t : ℤ) :
    let a := s.filter (fun x => x i = t)
    12*a.card ≤ ((vals a j).card + (vals a k).card + (vals a l).card)^2 + 3 := by
  intro a
  let f : ℤ → ℤ := fun v => 6 * (m : ℤ) - t - v
  let c := (vals a l).image f
  have hcard : a.card ≤ (((vals a j ×ˢ vals a k).filter (fun z => z.1 + z.2 ∈ c))).card := by
    apply card_le_card_of_injOn (fun x => (x j,x k))
    · intro x hx
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩, ?_⟩
      refine mem_image.mpr ⟨x l, mem_image_of_mem _ hx, ?_⟩
      obtain ⟨hxs,hxt⟩ := mem_filter.mp hx
      have he := hs x hxs
      rw [ho x] at he
      change 6*(m:ℤ) - t - x l = x j + x k
      omega
    · intro x hx y hy he
      obtain ⟨hxs,hxt⟩ := mem_filter.mp hx
      obtain ⟨hys,hyt⟩ := mem_filter.mp hy
      have hl := (hs x hxs).trans (hs y hys).symm
      change (x j, x k) = (y j, y k) at he
      obtain ⟨hj,hk⟩ := Prod.mk.inj he
      apply four_ext ho hl (hxt.trans hyt.symm) hj hk
      rw [ho x, ho y] at hl
      omega
  have hc : c.card = (vals a l).card := by
    apply card_image_of_injective
    intro x y he
    unfold f at he
    omega
  rw [← hc]
  exact (Nat.mul_le_mul_left 12 hcard).trans (triangle_bound _ _ _)

theorem pair_slice_planar (ho : Line.Order4 i j k l) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (t : ℤ) :
    let a := s.filter (fun x => x i + x j = t)
    4*a.card ≤ ((proj a i j).card + (proj a k l).card)^2 := by
  intro a
  have hcard : a.card ≤ (proj a i j ×ˢ proj a k l).card := by
    apply card_le_card_of_injOn (fun x => ((x i,x j),(x k,x l)))
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
    · intro x hx y hy he
      simp only [Prod.mk.injEq] at he
      have hl := (hs x (mem_filter.mp hx).1).trans (hs y (mem_filter.mp hy).1).symm
      exact four_ext ho hl he.1.1 he.1.2 he.2.1 he.2.2
  have ht : 4*(proj a i j ×ˢ proj a k l).card ≤
      ((proj a i j).card + (proj a k l).card)^2 := by
    rw [card_product]
    linarith only [two_mul_le_add_sq (proj a i j).card (proj a k l).card]
  exact (Nat.mul_le_mul_left 4 hcard).trans ht


def Priced (m : ℕ) (s a : Finset Site) : Prop :=
  23*a.card + 10*m*J (s \ a) ≤ 10*m*J s

private theorem priced_of_lines {u : ℕ} (hp : 23*a.card ≤ 10*m*u)
    (hg : u + J (s \ a) ≤ J s) : Priced m s a := by
  unfold Priced
  calc
    _ ≤ 10*m*u + 10*m*J (s \ a) := Nat.add_le_add_right hp _
    _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hg

private theorem one_coordinate (hm : 100 ≤ m) (ho : Line.Order4 i j k l)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (ht : 4*(s.filter (fun x => x i = t)).card ≤ 9*m^2)
    (hg : let a := s.filter (fun x => x i = t)
          (vals a j).card+(vals a k).card+(vals a l).card + J (s \ a) ≤ J s) :
    Priced m s (s.filter (fun x => x i = t)) :=
  priced_of_lines (singleton_price hm ht (single_slice_planar ho hs t)) hg

private theorem two_coordinates (ho : Line.Order4 i j k l)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (ht : 4*(s.filter (fun x => x i + x j = t)).card ≤ 3*m^2)
    (hg : let a := s.filter (fun x => x i + x j = t)
          (proj a i j).card + (proj a k l).card + J (s \ a) ≤ J s) :
    Priced m s (s.filter (fun x => x i + x j = t)) :=
  priced_of_lines (pair_price ht (pair_slice_planar ho hs t)) hg

theorem coord_priced (hm : 100 ≤ m) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (ht : 4*(s.filter (fun x => x i = t)).card ≤ 9*m^2) :
    Priced m s (s.filter (fun x => x i = t)) := by
  let a := s.filter (fun x => x i = t)
  have g₀ := singleton_gain s i t 0
  have g₁ := singleton_gain s i t 1
  have g₂ := singleton_gain s i t 2
  have g₃ := singleton_gain s i t 3
  have p₀₁ := proj_mono s a 0 1
  have p₀₂ := proj_mono s a 0 2
  have p₀₃ := proj_mono s a 0 3
  have p₁₂ := proj_mono s a 1 2
  have p₁₃ := proj_mono s a 1 3
  have p₂₃ := proj_mono s a 2 3
  unfold a at *
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hc with rfl|rfl|rfl|rfl
  · apply one_coordinate hm (show Line.Order4 0 1 2 3 by intro x; unfold level; ring) hs ht
    dsimp only [J] at *
    omega
  · apply one_coordinate hm (show Line.Order4 1 0 2 3 by intro x; unfold level; ring) hs ht
    dsimp only [J] at *
    omega
  · apply one_coordinate hm (show Line.Order4 2 0 1 3 by intro x; unfold level; ring) hs ht
    dsimp only [J] at *
    omega
  · apply one_coordinate hm (show Line.Order4 3 0 1 2 by intro x; unfold level; ring) hs ht
    dsimp only [J] at *
    omega

theorem pair_priced (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) {v : Fin 6}
    (ht : 4*(s.filter (fun x => peelPair x v = t)).card ≤ 3*m^2) :
    Priced m s (s.filter (fun x => peelPair x v = t)) := by
  fin_cases v
  · have ho : Line.Order4 0 1 2 3 := by intro x; unfold level; ring
    apply two_coordinates (t := t) ho hs ht
    let a := s.filter (fun x => x 0 + x 1 = t)
    have h := pair_gain ho hs t
    have p02 := proj_mono s a 0 2
    have p03 := proj_mono s a 0 3
    have p12 := proj_mono s a 1 2
    have p13 := proj_mono s a 1 3
    dsimp only [J,a] at *
    omega
  · have ho : Line.Order4 0 2 1 3 := by intro x; unfold level; ring
    apply two_coordinates (t := t) ho hs ht
    let a := s.filter (fun x => x 0 + x 2 = t)
    have h := pair_gain ho hs t
    have p01 := proj_mono s a 0 1
    have p03 := proj_mono s a 0 3
    have p12 := proj_mono s a 1 2
    have p23 := proj_mono s a 2 3
    dsimp only [J,a] at *
    omega
  · have ho : Line.Order4 0 3 1 2 := by intro x; unfold level; ring
    apply two_coordinates (t := t) ho hs ht
    let a := s.filter (fun x => x 0 + x 3 = t)
    have h := pair_gain ho hs t
    have p01 := proj_mono s a 0 1
    have p02 := proj_mono s a 0 2
    have p13 := proj_mono s a 1 3
    have p23 := proj_mono s a 2 3
    dsimp only [J,a] at *
    omega
  · have ho : Line.Order4 1 2 0 3 := by intro x; unfold level; ring
    apply two_coordinates (t := t) ho hs ht
    let a := s.filter (fun x => x 1 + x 2 = t)
    have h := pair_gain ho hs t
    have p01 := proj_mono s a 0 1
    have p02 := proj_mono s a 0 2
    have p13 := proj_mono s a 1 3
    have p23 := proj_mono s a 2 3
    dsimp only [J,a] at *
    omega
  · have ho : Line.Order4 1 3 0 2 := by intro x; unfold level; ring
    apply two_coordinates (t := t) ho hs ht
    let a := s.filter (fun x => x 1 + x 3 = t)
    have h := pair_gain ho hs t
    have p01 := proj_mono s a 0 1
    have p03 := proj_mono s a 0 3
    have p12 := proj_mono s a 1 2
    have p23 := proj_mono s a 2 3
    dsimp only [J,a] at *
    omega
  · have ho : Line.Order4 2 3 0 1 := by intro x; unfold level; ring
    apply two_coordinates (t := t) ho hs ht
    let a := s.filter (fun x => x 2 + x 3 = t)
    have h := pair_gain ho hs t
    have p02 := proj_mono s a 0 2
    have p03 := proj_mono s a 0 3
    have p12 := proj_mono s a 1 2
    have p13 := proj_mono s a 1 3
    dsimp only [J,a] at *
    omega

theorem in_poly {x : Site} (hs : level x = 6*(m:ℤ)) :
    x ∈ poly m p q r ↔
    (∀ i, ¬(3*(m:ℤ)+p i < x i ∨ x i < -q i)) ∧
    (∀ v, ¬5*(m:ℤ)+r v < peelPair x v) := by
  rw [poly,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hl,hu⟩,_,h0,h1,h2,h3,h4,h5⟩
    constructor
    · intro i
      exact not_or.mpr ⟨not_lt.mpr (hu i),not_lt.mpr (hl i)⟩
    · intro v
      apply not_lt.mpr
      fin_cases v
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
  · rintro ⟨h,hv⟩
    refine ⟨⟨?_,?_⟩,hs,not_lt.mp (hv 0),not_lt.mp (hv 1),
      not_lt.mp (hv 2),not_lt.mp (hv 3),not_lt.mp (hv 4),not_lt.mp (hv 5)⟩
    · intro i
      exact not_lt.mp (not_or.mp (h i)).2
    · intro i
      exact not_lt.mp (not_or.mp (h i)).1

/-- There is no need to remove layers in a prescribed order. -/
theorem choose_layer (hm : 100 ≤ m) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (ht : ThinOutside m p q r s) {x : Site} (hx : x ∈ s \ poly m p q r) :
    ∃ a : Finset Site, a.Nonempty ∧ a ⊆ s \ poly m p q r ∧ Priced m s a := by
  obtain ⟨hxs,hxp⟩ := mem_sdiff.mp hx
  by_cases h : ∃ i, 3*(m:ℤ)+p i < x i ∨ x i < -q i
  · obtain ⟨i,hi⟩ := h
    refine ⟨s.filter (fun y => y i = x i), ⟨x,mem_filter.mpr ⟨hxs,rfl⟩⟩,?_,
      coord_priced hm hs (ht.1 i _ hi)⟩
    intro y hy
    obtain ⟨hys,hye⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hys,fun hyp => ?_⟩
    have hyi := ((in_poly (hs y hys)).mp hyp).1 i
    rw [hye] at hyi
    exact hyi hi
  have h' : ∃ v, 5*(m:ℤ)+r v < peelPair x v := by
    by_contra hn
    exact hxp ((in_poly (hs x hxs)).mpr ⟨not_exists.mp h,not_exists.mp hn⟩)
  obtain ⟨v,hv⟩ := h'
  refine ⟨s.filter (fun y => peelPair y v = peelPair x v),
    ⟨x,mem_filter.mpr ⟨hxs,rfl⟩⟩,?_, pair_priced hs (ht.2 v _ hv)⟩
  intro y hy
  obtain ⟨hys,hye⟩ := mem_filter.mp hy
  refine mem_sdiff.mpr ⟨hys,fun hyp => ?_⟩
  have hyv := ((in_poly (hs y hys)).mp hyp).2 v
  rw [hye] at hyv
  exact hyv hv

theorem peel_nat (hm : 100 ≤ m) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (ht : ThinOutside m p q r s) :
    23*(s \ poly m p q r).card + 10*m*J (s ∩ poly m p q r) ≤ 10*m*J s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s ⊆ poly m p q r
    · rw [sdiff_eq_empty_iff_subset.mpr h,inter_eq_left.mpr h]
      simp
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp h)
    obtain ⟨a,hne,ha,price⟩ := choose_layer hm hs ht hx
    have hsub : s \ a ⊂ s := by
      refine ⟨sdiff_subset, ?_⟩
      intro hbad
      obtain ⟨y,hy⟩ := hne
      exact (mem_sdiff.mp (hbad (mem_sdiff.mp (ha hy)).1)).2 hy
    have hh := ih (s \ a) hsub (fun y hy => hs y (mem_sdiff.mp hy).1) (ht.mono sdiff_subset)
    have hi : (s \ a) ∩ poly m p q r = s ∩ poly m p q r := by
      ext y
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1, fun hy => (mem_sdiff.mp (ha hy)).2 h.2⟩, h.2⟩⟩
    have hd : (s \ a) \ poly m p q r = (s \ poly m p q r) \ a := by
      ext y
      simp only [mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    rw [hi,hd] at hh
    have hc := card_sdiff_add_card_eq_card ha
    unfold Priced at price
    omega

end Peel

/-- Clipping the exterior costs at least 2.3 projected lines per m removed sites. -/
theorem peel_cost {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s : Finset Site}
    (hm : 100 ≤ m) (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (ht : ThinOutside m p q r s) :
    23*((s \ poly m p q r).card : ℝ) ≤ 10*(m:ℝ)*((J s : ℝ)-J (s ∩ poly m p q r)) := by
  have h : 23*((s \ poly m p q r).card : ℝ) +
      10*(m:ℝ)*J (s ∩ poly m p q r) ≤ 10*(m:ℝ)*J s := by
    exact_mod_cast Peel.peel_nat hm hs ht
  linarith only [h]

end FCC

end PeelingPart


section SlabPart

/-! Count how many different coordinate values can be missing from a
dense slice. The same short interval contains both the occupied values
of the competitor and the potential values of a crossing line. -/

namespace FCC.Holes
open Finset Peel

variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {x : Site} {s : Finset Site}
  {a b c d : Fin 4} {t : ℤ}

def Box (m : ℕ) (x : Site) : Prop :=
  (∀ a, -(m:ℤ) ≤ 5000*x a ∧ 5000*x a ≤ 15001*(m:ℤ)) ∧
  ∀ a b, a ≠ b → 4999*(m:ℤ) ≤ 5000*(x a+x b) ∧ 5000*(x a+x b) ≤ 25001*(m:ℤ)

theorem box_poly (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    (hx : x ∈ poly m p q r) : Box m x := by
  refine ⟨(bound_pair hp hq hr hx 0).1,?_⟩
  intro a b h
  have h' (j : Fin 6) := (bound_pair hp hq hr hx j).2
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  have h4 := h' 4
  have h5 := h' 5
  simp [peelPair] at h0 h1 h2 h3 h4 h5
  fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega

theorem box_outer (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (ho : Outer m s)
    (hx : x ∈ s) : Box m x := by
  constructor
  · intro a
    have := (ho x hx).1 a
    omega
  · intro a b hab
    have := Fitting.pair_bounds hs ho hx hab
    omega

noncomputable def band (m : ℕ) (t : ℤ) : Finset ℤ :=
  if 10000*t < (m:ℤ) then Icc (4998*(m:ℤ)/5000) (15001*(m:ℤ)/5000)
  else Icc ((-(m:ℤ))/5000) (10002*(m:ℤ)/5000)

theorem in_band (hx : Box m x) (ht : x a = t) (hnt : ¬Inner m t) (hab : a ≠ b) :
    x b ∈ band m t := by
  have hu := hx.1 b
  have hv := hx.2 a b hab
  unfold Inner at hnt
  unfold band
  split <;> rw [mem_Icc] <;> omega

theorem band_small (hm : 10000 ≤ m) (t : ℤ) : 10000*(band m t).card ≤ 20008*m := by
  unfold band
  split <;> rw [Int.card_Icc] <;> omega
theorem ext_three (hf : Line.Order4 a b c d) {x y : Site}
    (hl : level x = level y) (ha : x a = y a) (hb : x b = y b) (hc : x c = y c) :
    x = y := by
  by_contra h
  have hn := normSq_ge_two hl h
  rw [hf x, hf y] at hl
  have hd : x d = y d := by omega
  rw [Line.norm_order hf,ha,hb,hc,hd] at hn
  norm_num at hn

private theorem large_sum {n L : ℕ} (hm : 10000 ≤ m) (hn : 9*m^2 ≤ 4*n)
    (hl : 12*n ≤ L^2 + 3) : 5194*m ≤ 1000*L := by
  by_contra! h
  have hh := Nat.mul_self_le_mul_self h.le
  have h2 := Nat.mul_self_le_mul_self hm
  nlinarith only [hh,hn,hl,h2]

theorem single_shortfall (hm : 10000 ≤ m) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (ho : Outer m s) (hf : Line.Order4 a b c d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (ht : ¬Inner m t)
    (hn : 9*m^2 ≤ 4*(s.filter (fun x => x a = t)).card) :
    let T := s.filter (fun x => x a = t)
    1000*((band m t \ vals T c).card + (band m t \ vals T d).card) ≤ 814*m := by
  intro T
  have hsub (e : Fin 4) (he : a ≠ e) : vals T e ⊆ band m t := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    exact in_band (box_outer hs ho hx) hu ht he
  have hL := large_sum hm hn (single_slice_planar hf hs t)
  have h1 := card_le_card (hsub b hab)
  have h2 := card_sdiff_add_card_eq_card (hsub c hac)
  have h3 := card_sdiff_add_card_eq_card (hsub d had)
  change 5194*m ≤ 1000*((vals T b).card + (vals T c).card + (vals T d).card) at hL
  have h4 := band_small hm t
  omega

end FCC.Holes

end SlabPart


section StripsPart

/-!
# Central portions of root lines

Each projected pair has a long interval of completions in the trimmed
region. A balanced set meeting the line anywhere must contain at least
one of the completions nearest its midpoint.
-/

namespace FCC.Holes
open Finset

variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {i : Fin 6}

private theorem near_center {s : Finset Site} (hb : Balanced s) {x : Site}
    (hx : x ∈ s) {a b : Fin 4} (hab : a ≠ b) :
    ∃ y ∈ s, (∀ k, k ≠ a → k ≠ b → y k = x k) ∧ |y a - y b| ≤ 1 := by
  by_cases h : 2 ≤ x a - x b
  · let d := (x a - x b)/2
    refine ⟨flipAt a b d x, hb x hx a b hab d (by unfold d; omega) (by unfold d; omega),
      fun k ha hb => by simp [flipAt, ha, hb], ?_⟩
    simp only [flipAt, if_true, if_false, hab.symm, d, abs_le]
    omega
  by_cases h' : 2 ≤ x b - x a
  · let d := (x b - x a)/2
    refine ⟨flipAt b a d x, hb x hx b a hab.symm d (by unfold d; omega) (by unfold d; omega),
      fun k ha hb => by simp [flipAt, ha, hb], ?_⟩
    simp only [flipAt, if_true, if_false, hab, d, abs_le]
    omega
  exact ⟨x,hx,fun _ _ _ => rfl,abs_le.mpr (by omega)⟩

private theorem frame_ne (i : Fin 6) :
    A i ≠ C i ∧ A i ≠ D i ∧ B i ≠ C i ∧ B i ≠ D i ∧ C i ≠ D i := by
  revert i
  decide

private theorem frame_cases (i : Fin 6) (a : Fin 4) :
    a = A i ∨ a = B i ∨ a = C i ∨ a = D i := by
  revert i a
  decide

private theorem cross_pair (i j : Fin 6) (h : j ≠ i) (h' : j ≠ opp i) (y : Site) :
    peelPair y j = y (A i) + y (C i) ∨ peelPair y j = y (A i) + y (D i) ∨
    peelPair y j = y (B i) + y (C i) ∨ peelPair y j = y (B i) + y (D i) := by
  fin_cases i <;> fin_cases j <;> simp [A,B,C,D,opp,peelPair,add_comm] at h h' ⊢

private theorem central_fill (hm : 10000 ≤ m)
    (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r) {x y : Site}
    (hx : x ∈ poly m p q r) (hy : level y = 6*(m:ℤ))
    (he : key i y = key i x)
    (hd : |y (C i) - y (D i)| ≤ 2*(499*(m:ℤ)/1000)+1) :
    y ∈ poly m p q r ∧ trim m i y := by
  obtain ⟨hl,hcoord,hpair⟩ := mem_all.mp hx
  obtain ⟨h₁,h₂⟩ := bound_pair hp hq hr hx i
  rw [pair_eq] at h₂
  rw [key_eq,key_eq,Prod.mk.injEq] at he
  rw [abs_le] at hd
  have ht := hy
  rw [frame i y] at ht
  rw [frame i x] at hl
  have hfree (a : Fin 4) (ha : a = C i ∨ a = D i) :
      Inner m (y a) ∧ (-q a ≤ y a ∧ y a ≤ 3*(m:ℤ)+p a) := by
    have hpa := hp a
    have hqa := hq a
    have hpa₁ := neg_le_abs (p a)
    have hqa₁ := neg_le_abs (q a)
    unfold Inner
    rcases ha with rfl | rfl <;> omega
  have hC := hfree (C i) (.inl rfl)
  have hD := hfree (D i) (.inr rfl)
  have hmix (j : Fin 6) (h : j ≠ i) (h' : j ≠ opp i) :
      Middle m (peelPair y j) ∧ peelPair y j ≤ 5*(m:ℤ)+r j := by
    have ha := h₁ (A i)
    have hb := h₁ (B i)
    have hrj := hr j
    have hrj₁ := neg_le_abs (r j)
    unfold Middle
    have hc := cross_pair i j h h' y
    omega
  refine ⟨mem_all.mpr ⟨hy,?_,?_⟩,hC.1,hD.1,fun j h h' => (hmix j h h').1⟩
  · intro a
    rcases frame_cases i a with rfl | rfl | rfl | rfl
    · rw [he.1]
      exact hcoord _
    · rw [he.2]
      exact hcoord _
    · exact hC.2
    · exact hD.2
  · intro j
    by_cases h : j = i
    · subst j
      rw [pair_eq,he.1,he.2,← pair_eq]
      exact hpair _
    by_cases h' : j = opp i
    · subst j
      have h' := hpair (opp i)
      rw [pair_eq] at h' ⊢
      change y (C i) + y (D i) ≤ _
      change x (C i) + x (D i) ≤ _ at h'
      omega
    exact (hmix j h h').2

/-- Keeping the fixed coordinates, vary the first free coordinate in a
symmetric integer interval about the rounded midpoint. -/
theorem long_strip (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    {z : ℤ × ℤ} (hz : z ∈ (poly m p q r).image (key i)) :
    997*m ≤ 1000*(strip m (poly m p q r) i z).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hac,had,hbc,hbd,hcd⟩ := frame_ne i
  let c := (x (C i) + x (D i))/2
  let n := 499*(m:ℤ)/1000
  have hc : 997*m ≤ 1000*(Icc (c-n) (c+n)).card := by
    rw [Int.card_Icc]
    unfold n
    omega
  refine hc.trans (Nat.mul_le_mul_left 1000
    (card_le_card_of_surjOn (fun y : Site => y (C i)) ?_))
  intro t ht
  rw [coe_Icc,Set.mem_Icc] at ht
  let y : Site := fun k => if k = C i then t else
    if k = D i then x (C i) + x (D i) - t else x k
  have he : key i y = key i x := by
    simp only [key_eq,y,hac,had,hbc,hbd,if_false]
  have hy : level y = 6*(m:ℤ) := by
    rw [← (mem_all.mp hx).1,frame i y,frame i x]
    simp only [y,hac,had,hbc,hbd,hcd.symm,if_false,if_true]
    ring
  have hd : |y (C i) - y (D i)| ≤ 2*n+1 := by
    simp only [y,hcd.symm,if_false,if_true,abs_le]
    unfold c at ht
    omega
  obtain ⟨hmem,htrim⟩ := central_fill hm hp hq hr hx hy he hd
  exact ⟨y,strip_mem.mpr ⟨hmem,he,htrim⟩,by simp [y]⟩

/-- For a balanced competitor, a line missing from the intersection
with the polytope is absent from the entire competitor. -/
theorem absent (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    {s : Finset Site} (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s)
    {z : ℤ × ℤ} (hz : z ∈ lost (poly m p q r) s i) : z ∉ s.image (key i) := by
  obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz₁
  intro h
  obtain ⟨w,hw,he⟩ := mem_image.mp h
  obtain ⟨hac,had,hbc,hbd,hcd⟩ := frame_ne i
  obtain ⟨y,hy,hf,hd⟩ := near_center hb hw hcd
  have he' : key i y = key i x := by
    rw [← he,key_eq,key_eq,hf _ hac had,hf _ hbc hbd]
  have hyp := (central_fill hm hp hq hr hx (hs y hy) he' (hd.trans (by omega))).1
  exact hz₂ (mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,hyp⟩,he'⟩)

end FCC.Holes

end StripsPart
