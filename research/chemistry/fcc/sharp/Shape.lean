import Projection

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section RankPart

/-!
# Cumulative ranks for a finite triangular transport

Map each source row to the endpoint of its target mass interval.
A source row is exceptional only if that interval contains a boundary
between target rows in its interior.
-/

namespace FCC.Transport
open Finset

variable {s t : Finset Site} {f : Site → ℤ} {z w : ℤ}

def row (s : Finset Site) (f : Site → ℤ) (z : ℤ) := s.filter (fun x => f x = z)

noncomputable def cumul (s : Finset Site) (f : Site → ℤ) (z : ℤ) : ℝ :=
  (s.filter (fun x => f x ≤ z)).card

theorem cumul_mono (s : Finset Site) (f : Site → ℤ) : Monotone (cumul s f) := by
  intro a b hab
  unfold cumul
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hab⟩

theorem cumul_step (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    cumul s f z = cumul s f (z-1) + (row s f z).card := by
  have he : s.filter (fun x => f x ≤ z) =
      (s.filter (fun x => f x ≤ z-1)) ∪ row s f z := by
    ext x
    by_cases h : x ∈ s <;> simp [row,h]; omega
  have hd : Disjoint (s.filter (fun x => f x ≤ z-1)) (row s f z) := by
    rw [disjoint_left]
    intro x hx hx'
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hx').2
    omega
  rw [cumul, he, card_union_of_disjoint hd, Nat.cast_add, cumul]

noncomputable def mass (s t : Finset Site) (f : Site → ℤ) (z : ℤ) :=
  cumul s f z * t.card / s.card

theorem mass_nonneg (s t : Finset Site) (f : Site → ℤ) (z : ℤ) : 0 ≤ mass s t f z := by
  unfold mass cumul; positivity

theorem mass_le (s t : Finset Site) (f : Site → ℤ) (z : ℤ) :
    mass s t f z ≤ (t.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with h|h
  · subst s; simp [mass]
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm (t.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem mass_mono (s t : Finset Site) (f : Site → ℤ) : Monotone (mass s t f) := by
  intro a b hab
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cumul_mono s f hab) (by positivity)) (by positivity)

private theorem cumul_full {a : ℤ} (h : ∀ x ∈ t, f x ≤ a) : cumul t f a = t.card := by
  rw [cumul, filter_eq_self.mpr h]

noncomputable def bin (s t : Finset Site) (f : Site → ℤ) (z : ℤ) : ℤ :=
  let u := (t.image f).filter (fun a => mass s t f z ≤ cumul t f a)
  if h : u.Nonempty then u.min' h else 0

private theorem bin_aux (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    bin s t f z ∈ t.image f ∧ mass s t f z ≤ cumul t f (bin s t f z) ∧
    ∀ a ∈ t.image f, mass s t f z ≤ cumul t f a → bin s t f z ≤ a := by
  let u := (t.image f).filter (fun a => mass s t f z ≤ cumul t f a)
  have hu : u.Nonempty := by
    obtain ⟨x,hx,h⟩ := exists_max_image t f ht
    exact ⟨f x,mem_filter.mpr ⟨mem_image_of_mem f hx,by rw [cumul_full h]; exact mass_le _ _ _ _⟩⟩
  change (if h : u.Nonempty then u.min' h else 0) ∈ _ ∧ _
  have he : bin s t f z = u.min' hu := dif_pos hu
  rw [dif_pos hu,he]
  have hm := mem_filter.mp (min'_mem u hu)
  exact ⟨hm.1,hm.2,fun a ha h => min'_le _ _ (mem_filter.mpr ⟨ha,h⟩)⟩

theorem bin_mem (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    bin s t f z ∈ t.image f := (bin_aux ht s f z).1

theorem bin_row (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    (row t f (bin s t f z)).Nonempty := by
  obtain ⟨x,hx,he⟩ := mem_image.mp (bin_mem ht s f z)
  exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩

theorem bin_mono (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) :
    Monotone (bin s t f) := by
  intro a b hab
  obtain ⟨hm,h,_⟩ := bin_aux ht s f b
  exact (bin_aux ht s f a).2.2 _ hm ((mass_mono s t f hab).trans h)

theorem bin_bounds (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    cumul t f (bin s t f z-1) ≤ mass s t f z ∧ mass s t f z ≤ cumul t f (bin s t f z) := by
  refine ⟨?_,(bin_aux ht s f z).2.1⟩
  by_contra! h
  let u := t.filter (fun x => f x ≤ bin s t f z-1)
  have hu : u.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mass_nonneg s t f z).trans_lt h))
  obtain ⟨x,hx,hmax⟩ := exists_max_image u f hu
  obtain ⟨hx,hlt⟩ := mem_filter.mp hx
  have he : cumul t f (bin s t f z-1) ≤ cumul t f (f x) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hmax _ hy⟩
  have := (bin_aux ht s f z).2.2 _ (mem_image_of_mem f hx) (h.le.trans he)
  omega

noncomputable def endpoint (s t : Finset Site) (f : Site → ℤ) (z : ℤ) : ℝ :=
  let b := bin s t f z
  b + (mass s t f z - cumul t f (b-1))/(row t f b).card

theorem endpoint_bounds (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    (bin s t f z : ℝ) ≤ endpoint s t f z ∧
    endpoint s t f z ≤ (bin s t f z : ℝ)+1 := by
  obtain ⟨h1,h2⟩ := bin_bounds ht s f z
  have hp : 0 < ((row t f (bin s t f z)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (bin_row ht _ _ _))
  rw [cumul_step t f (bin s t f z)] at h2
  unfold endpoint
  exact ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h1) hp.le),
    add_le_add le_rfl ((div_le_iff₀ hp).mpr (by linarith))⟩

def Cross (s t : Finset Site) (f : Site → ℤ) (z : ℤ) : Prop :=
  mass s t f (z-1) < cumul t f (bin s t f z-1)

theorem cross_inj (ht : t.Nonempty) (hz : Cross s t f z) (hw : Cross s t f w)
    (he : bin s t f z = bin s t f w) : z = w := by
  rcases lt_trichotomy z w with h|h|h
  · have aux := (bin_bounds ht s f z).1.trans (mass_mono s t f (show z ≤ w-1 by omega))
    rw [he] at aux
    exact False.elim ((not_lt.mpr aux) hw)
  · exact h
  · have aux := (bin_bounds ht s f w).1.trans (mass_mono s t f (show w ≤ z-1 by omega))
    rw [← he] at aux
    exact False.elim ((not_lt.mpr aux) hz)

theorem endpoint_mono (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) :
    Monotone (endpoint s t f) := by
  intro z w h
  rcases (bin_mono ht s f h).eq_or_lt with e | lt
  · simp only [endpoint,e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub (mass_mono s t f h) le_rfl) (by positivity))
  · apply (endpoint_bounds ht s f z).2.trans
    apply le_trans _ (endpoint_bounds ht s f w).1
    exact_mod_cast (show bin s t f z + 1 ≤ bin s t f w by omega)

noncomputable def rate (s t : Finset Site) (f : Site → ℤ) (z : ℤ) : ℝ :=
  (row s f z).card * (t.card : ℝ) / s.card / (row t f (bin s t f z)).card

theorem rate_nonneg (s t : Finset Site) (f : Site → ℤ) (z : ℤ) : 0 ≤ rate s t f z := by
  unfold rate; positivity

theorem rate_le (ht : t.Nonempty) (h : ¬ Cross s t f z) :
    rate s t f z ≤ endpoint s t f z - endpoint s t f (z-1) := by
  have h1 : mass s t f z = mass s t f (z-1) + (row s f z).card * (t.card : ℝ) / s.card := by
    unfold mass
    rw [cumul_step,add_mul,add_div]
  rcases (bin_mono ht s f (show z-1 ≤ z by omega)).eq_or_lt with he|lt
  · simp only [endpoint,rate,he,h1]
    exact le_of_eq (by ring)
  · have h2 : endpoint s t f (z-1) ≤ (bin s t f z : ℝ) := by
      apply (endpoint_bounds ht s f (z-1)).2.trans
      exact_mod_cast (show bin s t f (z-1) + 1 ≤ bin s t f z by omega)
    have h3 : (row s f z).card * (t.card : ℝ) / s.card ≤ mass s t f z - cumul t f (bin s t f z - 1) :=
      by linarith only [h1, (not_lt.mp h : cumul t f (bin s t f z - 1) ≤ mass s t f (z-1))]
    unfold rate
    apply (div_le_div_of_nonneg_right h3 (show 0 ≤ ((row t f (bin s t f z)).card : ℝ) by positivity)).trans
    simp only [endpoint] at h2 ⊢
    linarith only [h2]

/-- Exceptional rows can be counted separately, even if the conditional
source and target sets depend on previously visited coordinates. -/
theorem cross_count {S T : Site → Finset Site} {g : Site → ℤ × ℤ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y → x = y)
    (hp : ∀ x y, g x = g y → S x = S y ∧ T x = T y)
    (ht : ∀ x, (T x).Nonempty) (hu : ∀ x, T x ⊆ t)
    {u : Finset Site} (hs : u ⊆ s) (hc : ∀ x ∈ u, Cross (S x) (T x) f (f x)) :
    u.card ≤ (t.image f).card * (s.image g).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (bin (S x) (T x) f (f x), g x))
  · intro x hx
    exact mem_product.mpr ⟨image_mono f (hu x) (bin_mem (ht x) (S x) f (f x)), mem_image_of_mem g (hs hx)⟩
  · intro x hx y hy he
    have hg : g x = g y := congrArg Prod.snd he
    have hb : bin (S x) (T x) f (f x) = bin (S y) (T y) f (f y) := congrArg Prod.fst he
    have hh := hc y hy
    obtain ⟨ha,hd⟩ := hp x y hg
    rw [← ha,← hd] at hh hb
    exact hf x (hs hx) y (hs hy) hg (cross_inj (ht x) (hc x hx) hh hb)

end FCC.Transport

end RankPart


section RectPart

/-!
# Counting the projected rectangle with two corners removed

The diagonal bounds leave the two off-diagonal corners in place. Both
removed sets are integer right triangles, allowing zero side lengths.
-/

namespace FCC
open Finset

noncomputable def cutRect (a b c d l u : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc a b) ×ˢ (Finset.Icc c d)).filter
    (fun z => l ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ u)

private noncomputable def lowCorner (a b c d l : ℤ) : Finset (ℤ × ℤ) :=
  (Icc a b ×ˢ Icc c d).filter (fun z => z.1 + z.2 < l)

private noncomputable def highCorner (a b c d u : ℤ) : Finset (ℤ × ℤ) :=
  (Icc a b ×ˢ Icc c d).filter (fun z => u < z.1 + z.2)

/-- Number the columns from right to left. Column i has i+1 points. -/
private theorem low_count (a b c d l : ℤ)
    (hl : a+c ≤ l) (h1 : l ≤ a+d) (h2 : l ≤ b+c) :
    2*((lowCorner a b c d l).card : ℤ) = (l-a-c)*(l-a-c+1) := by
  let N := (l-a-c).toNat
  let F : ℤ × ℤ → ℕ := fun p => (l-c-1-p.1).toNat
  have hn : (N:ℤ) = l-a-c := by dsimp [N]; omega
  have hf : (↑(lowCorner a b c d l) : Set (ℤ × ℤ)).MapsTo F (↑(range N)) := by
    rintro ⟨x,y⟩ h
    simp only [mem_coe, lowCorner, mem_filter, mem_product, mem_Icc] at h
    rw [mem_coe, mem_range]
    dsimp [F]
    omega
  have hrow (i : ℕ) (hi : i ∈ range N) :
      ((lowCorner a b c d l).filter (fun z => F z = i)).card = i + 1 := by
    rw [mem_range] at hi
    conv => rhs; rw [← card_range (i+1)]
    apply card_bij (fun z _ => (z.2-c).toNat)
    · rintro ⟨x,y⟩ hz
      simp only [mem_filter, lowCorner, mem_product, mem_Icc, F] at hz
      rw [mem_range]
      dsimp
      omega
    · rintro ⟨x,y⟩ hz ⟨v,w⟩ ht he
      simp only [mem_filter, lowCorner, mem_product, mem_Icc, F] at hz ht
      simp only [Prod.mk.injEq] at he ⊢
      omega
    · intro k hk
      rw [mem_range] at hk
      refine ⟨(l-c-1-i,c+k), ?_, ?_⟩
      · simp only [mem_filter, lowCorner, mem_product, mem_Icc, F]
        omega
      · dsimp
        omega
  let g := fun i : ℕ => (i:ℤ)*(i+1)
  have step (i : ℕ) : 2*((i:ℤ)+1) = g (i+1) - g i := by
    dsimp [g]
    ring
  rw [card_eq_sum_card_fiberwise hf, sum_congr rfl hrow, Nat.cast_sum, mul_sum]
  push_cast
  rw [sum_congr rfl (fun i _ => step i), sum_range_sub]
  simp [g, hn]

private theorem high_count (a b c d u : ℤ)
    (hu : u ≤ b+d) (h3 : a+d ≤ u) (h4 : b+c ≤ u) :
    2*((highCorner a b c d u).card : ℤ) = (b+d-u)*(b+d-u+1) := by
  have he : (highCorner a b c d u).card = (lowCorner a b c d (a+b+c+d-u)).card := by
    apply card_bij (fun z _ => (a+b-z.1,c+d-z.2))
    · rintro ⟨x,y⟩ h
      simp only [highCorner, lowCorner, mem_filter, mem_product, mem_Icc] at h ⊢
      omega
    · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      omega
    · rintro ⟨x,y⟩ h
      refine ⟨(a+b-x,c+d-y), ?_, ?_⟩
      · simp only [highCorner, lowCorner, mem_filter, mem_product, mem_Icc] at h ⊢
        omega
      · simp only [Prod.mk.injEq]
        omega
  rw [he, low_count _ _ _ _ _ (by omega) (by omega) (by omega)]
  ring

theorem cut_count (a b c d l u : ℤ) (hl : a+c ≤ l) (hu : u ≤ b+d)
    (h1 : l ≤ a+d) (h2 : l ≤ b+c) (h3 : a+d ≤ u) (h4 : b+c ≤ u) :
    ((cutRect a b c d l u).card : ℝ) =
      ((b:ℝ)-a+1)*((d:ℝ)-c+1) - ((b:ℝ)+d-u)*((b:ℝ)+d-u+1)/2 -
      ((l:ℝ)-a-c)*((l:ℝ)-a-c+1)/2 := by
  have hsum : (cutRect a b c d l u).card + (lowCorner a b c d l).card +
      (highCorner a b c d u).card = (Icc a b ×ˢ Icc c d).card := by
    unfold cutRect lowCorner highCorner
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      card_eq_sum_ones]
    apply sum_congr rfl
    intro z _
    split_ifs <;> omega
  have hbx : ((Icc a b).card : ℤ) = b-a+1 := by rw [Int.card_Icc]; omega
  have hdy : ((Icc c d).card : ℤ) = d-c+1 := by rw [Int.card_Icc]; omega
  have hrect : 2*((cutRect a b c d l u).card : ℤ) =
      2*(b-a+1)*(d-c+1) - (b+d-u)*(b+d-u+1) - (l-a-c)*(l-a-c+1) := by
    rw [card_product] at hsum
    have h := congrArg (Nat.cast : ℕ → ℤ) hsum
    push_cast at h
    rw [hbx,hdy] at h
    linarith only [h, low_count a b c d l hl h1 h2, high_count a b c d u hu h3 h4]
  have h := congrArg (Int.cast : ℤ → ℝ) hrect
  push_cast at h
  linarith only [h]

end FCC

end RectPart


section PolytopePart

/-!
# Perturbing the fourteen facet bounds
Every projected pair in the cut rectangle admits an integer completion.
The two remaining coordinates differ by at most one, which keeps them
and all four mixed sums strictly inside the allowed bounds.
-/

namespace FCC
open Finset

def Small {n : ℕ} (m : ℕ) (v : Fin n → ℤ) : Prop := ∀ i, 100*|v i| ≤ 3*(m:ℤ)

/-- Pair bounds are indexed in lexicographic order (01,02,03,12,13,23). -/
noncomputable def poly (m : ℕ) (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) : Finset Site :=
  (Icc (-q) (fun i => 3*(m : ℤ) + p i)).filter fun x =>
    level x = 6*(m : ℤ) ∧
    x 0 + x 1 ≤ 5*(m : ℤ) + r 0 ∧ x 0 + x 2 ≤ 5*(m : ℤ) + r 1 ∧
    x 0 + x 3 ≤ 5*(m : ℤ) + r 2 ∧ x 1 + x 2 ≤ 5*(m : ℤ) + r 3 ∧
    x 1 + x 3 ≤ 5*(m : ℤ) + r 4 ∧ x 2 + x 3 ≤ 5*(m : ℤ) + r 5

variable {m : ℕ} {p q : Fin 4 → ℤ} {r : Fin 6 → ℤ}

theorem mem_poly {x : Site} :
    x ∈ poly m p q r ↔
    x 0 + x 1 + x 2 + x 3 = 6*(m : ℤ) ∧
    (-q 0 ≤ x 0 ∧ x 0 ≤ 3*(m : ℤ) + p 0) ∧ (-q 1 ≤ x 1 ∧ x 1 ≤ 3*(m : ℤ) + p 1) ∧
    (-q 2 ≤ x 2 ∧ x 2 ≤ 3*(m : ℤ) + p 2) ∧ (-q 3 ≤ x 3 ∧ x 3 ≤ 3*(m : ℤ) + p 3) ∧
    x 0 + x 1 ≤ 5*(m : ℤ) + r 0 ∧ x 0 + x 2 ≤ 5*(m : ℤ) + r 1 ∧
    x 0 + x 3 ≤ 5*(m : ℤ) + r 2 ∧ x 1 + x 2 ≤ 5*(m : ℤ) + r 3 ∧
    x 1 + x 3 ≤ 5*(m : ℤ) + r 4 ∧ x 2 + x 3 ≤ 5*(m : ℤ) + r 5 := by
  rw [poly, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hl,hu⟩,he,h⟩
    exact ⟨he,⟨hl 0,hu 0⟩,⟨hl 1,hu 1⟩,⟨hl 2,hu 2⟩,⟨hl 3,hu 3⟩,h⟩
  · rintro ⟨he,h0,h1,h2,h3,h⟩
    refine ⟨⟨?_,?_⟩,he,h⟩
    · intro i
      fin_cases i
      · exact h0.1
      · exact h1.1
      · exact h2.1
      · exact h3.1
    · intro i
      fin_cases i
      · exact h0.2
      · exact h1.2
      · exact h2.2
      · exact h3.2

theorem Small.bounds {n : ℕ} {v : Fin n → ℤ} (h : Small m v) (i : Fin n) :
    -(3*(m:ℤ)) ≤ 100*v i ∧ 100*v i ≤ 3*(m:ℤ) := by
  have ha := h i
  have hb := le_abs_self (v i)
  have hc := neg_le_abs (v i)
  omega

private theorem completion {i j : Fin 4} {a b : Fin 6} {u v : ℤ}
    (_hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r)
    (h : (u,v) ∈ cutRect (-q i) (3*(m:ℤ)+p i) (-q j) (3*(m:ℤ)+p j)
      ((m:ℤ)-r b) (5*(m:ℤ)+r a)) :
    ∃ z w : ℤ, u+v+z+w = 6*(m:ℤ) ∧ z+w ≤ 5*(m:ℤ)+r b ∧
      (∀ k : Fin 4, -q k ≤ z ∧ z ≤ 3*(m:ℤ)+p k ∧ -q k ≤ w ∧ w ≤ 3*(m:ℤ)+p k) ∧
      (∀ k : Fin 6, u+z ≤ 5*(m:ℤ)+r k ∧ u+w ≤ 5*(m:ℤ)+r k ∧
        v+z ≤ 5*(m:ℤ)+r k ∧ v+w ≤ 5*(m:ℤ)+r k) := by
  simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
  let z := (6*(m:ℤ)-u-v)/2
  let w := 6*(m:ℤ)-u-v-z
  have hz : u+v+z+w = 6*(m:ℤ) := by unfold w; ring
  have hw : z ≤ w ∧ w ≤ z + 1 := by unfold w z; omega
  have hpi := hp.bounds i
  have hpj := hp.bounds j
  have hqi := hq.bounds i
  have hqj := hq.bounds j
  have hra := hr.bounds a
  have hrb := hr.bounds b
  refine ⟨z,w,hz,by omega,?_,?_⟩
  · intro k
    have hpk := hp.bounds k
    have hqk := hq.bounds k
    omega
  · intro k
    have hrk := hr.bounds k
    omega

theorem proj01 (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    proj (poly m p q r) 0 1 = cutRect (-q 0) (3*(m:ℤ)+p 0) (-q 1) (3*(m:ℤ)+p 1)
      ((m:ℤ)-r 5) (5*(m:ℤ)+r 0) := by
  ext ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rw [mem_poly] at hx
    simp only [Prod.mk.injEq] at he
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro h
    obtain ⟨z,w,he,hc,hb,hd⟩ := completion hm hp hq hr h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine mem_image.mpr ⟨![u,v,z,w], mem_poly.mpr ⟨?_,
      h.1.1, h.1.2, ⟨(hb 2).1, (hb 2).2.1⟩, (hb 3).2.2,
      h.2.2, (hd 1).1, (hd 2).2.1,
      (hd 3).2.2.1, (hd 4).2.2.2, hc⟩, rfl⟩
    change u+v+z+w = 6*(m:ℤ)
    omega

theorem proj02 (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    proj (poly m p q r) 0 2 = cutRect (-q 0) (3*(m:ℤ)+p 0) (-q 2) (3*(m:ℤ)+p 2)
      ((m:ℤ)-r 4) (5*(m:ℤ)+r 1) := by
  ext ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rw [mem_poly] at hx
    simp only [Prod.mk.injEq] at he
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro h
    obtain ⟨z,w,he,hc,hb,hd⟩ := completion hm hp hq hr h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine mem_image.mpr ⟨![u,z,v,w], mem_poly.mpr ⟨?_,
      h.1.1, ⟨(hb 1).1, (hb 1).2.1⟩, h.1.2, (hb 3).2.2,
      (hd 0).1, h.2.2, (hd 2).2.1,
      (add_comm z v).trans_le (hd 3).2.2.1, hc, (hd 5).2.2.2⟩, rfl⟩
    change u+z+v+w = 6*(m:ℤ)
    omega

theorem proj03 (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    proj (poly m p q r) 0 3 = cutRect (-q 0) (3*(m:ℤ)+p 0) (-q 3) (3*(m:ℤ)+p 3)
      ((m:ℤ)-r 3) (5*(m:ℤ)+r 2) := by
  ext ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rw [mem_poly] at hx
    simp only [Prod.mk.injEq] at he
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro h
    obtain ⟨z,w,he,hc,hb,hd⟩ := completion hm hp hq hr h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine mem_image.mpr ⟨![u,z,w,v], mem_poly.mpr ⟨?_,
      h.1.1, ⟨(hb 1).1, (hb 1).2.1⟩, (hb 2).2.2, h.1.2,
      (hd 0).1, (hd 1).2.1, h.2.2,
      hc, (add_comm z v).trans_le (hd 4).2.2.1, (add_comm w v).trans_le (hd 5).2.2.2⟩, rfl⟩
    change u+z+w+v = 6*(m:ℤ)
    omega

theorem proj12 (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    proj (poly m p q r) 1 2 = cutRect (-q 1) (3*(m:ℤ)+p 1) (-q 2) (3*(m:ℤ)+p 2)
      ((m:ℤ)-r 2) (5*(m:ℤ)+r 3) := by
  ext ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rw [mem_poly] at hx
    simp only [Prod.mk.injEq] at he
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro h
    obtain ⟨z,w,he,hc,hb,hd⟩ := completion hm hp hq hr h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine mem_image.mpr ⟨![z,u,v,w], mem_poly.mpr ⟨?_,
      ⟨(hb 0).1, (hb 0).2.1⟩, h.1.1, h.1.2, (hb 3).2.2,
      (add_comm z u).trans_le (hd 0).1, (add_comm z v).trans_le (hd 1).2.2.1, hc,
      h.2.2, (hd 4).2.1, (hd 5).2.2.2⟩, rfl⟩
    change z+u+v+w = 6*(m:ℤ)
    omega

theorem proj13 (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    proj (poly m p q r) 1 3 = cutRect (-q 1) (3*(m:ℤ)+p 1) (-q 3) (3*(m:ℤ)+p 3)
      ((m:ℤ)-r 1) (5*(m:ℤ)+r 4) := by
  ext ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rw [mem_poly] at hx
    simp only [Prod.mk.injEq] at he
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro h
    obtain ⟨z,w,he,hc,hb,hd⟩ := completion hm hp hq hr h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine mem_image.mpr ⟨![z,u,w,v], mem_poly.mpr ⟨?_,
      ⟨(hb 0).1, (hb 0).2.1⟩, h.1.1, (hb 2).2.2, h.1.2,
      (add_comm z u).trans_le (hd 0).1, hc, (add_comm z v).trans_le (hd 2).2.2.1,
      (hd 3).2.1, h.2.2, (add_comm w v).trans_le (hd 5).2.2.2⟩, rfl⟩
    change z+u+w+v = 6*(m:ℤ)
    omega

theorem proj23 (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    proj (poly m p q r) 2 3 = cutRect (-q 2) (3*(m:ℤ)+p 2) (-q 3) (3*(m:ℤ)+p 3)
      ((m:ℤ)-r 0) (5*(m:ℤ)+r 5) := by
  ext ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rw [mem_poly] at hx
    simp only [Prod.mk.injEq] at he
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro h
    obtain ⟨z,w,he,hc,hb,hd⟩ := completion hm hp hq hr h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine mem_image.mpr ⟨![z,w,u,v], mem_poly.mpr ⟨?_,
      ⟨(hb 0).1, (hb 0).2.1⟩, (hb 1).2.2, h.1.1, h.1.2,
      hc, (add_comm z u).trans_le (hd 1).1, (add_comm z v).trans_le (hd 2).2.2.1,
      (add_comm w u).trans_le (hd 3).2.1, (add_comm w v).trans_le (hd 4).2.2.2, h.2.2⟩, rfl⟩
    change z+w+u+v = 6*(m:ℤ)
    omega

end FCC

end PolytopePart


section PeelAuxPart

/-!
# Exterior layers of a candidate cluster

The three tangent directions to a coordinate layer are labelled by
the three free coordinate values. A pair-sum layer has two tangent
directions, labelled by the corresponding complementary projections.
Removing one layer deletes every such occupied line.
-/

namespace FCC
open Finset

def peelPair (x : Site) : Fin 6 → ℤ :=
  ![x 0+x 1, x 0+x 2, x 0+x 3, x 1+x 2, x 1+x 3, x 2+x 3]

def ThinOutside (m : ℕ) (p q : Site) (r : Fin 6 → ℤ) (s : Finset Site) : Prop :=
  (∀ i t, (3*(m:ℤ)+p i < t ∨ t < -q i) →
    4*(s.filter (fun x => x i = t)).card ≤ 9*m^2) ∧
  (∀ j t, 5*(m:ℤ)+r j < t →
    4*(s.filter (fun x => peelPair x j = t)).card ≤ 3*m^2)

theorem ThinOutside.mono {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s u : Finset Site}
    (h : ThinOutside m p q r s) (hu : u ⊆ s) : ThinOutside m p q r u := by
  constructor
  · intro i t ht
    exact (Nat.mul_le_mul_left 4 (card_le_card (filter_subset_filter _ hu))).trans (h.1 i t ht)
  · intro j t ht
    exact (Nat.mul_le_mul_left 4 (card_le_card (filter_subset_filter _ hu))).trans (h.2 j t ht)

namespace Peel

def vals (s : Finset Site) (i : Fin 4) := s.image (fun x => x i)

variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s a : Finset Site} {t : ℤ}
  {i j k l : Fin 4}

theorem proj_mono (s a : Finset Site) (i j : Fin 4) :
    (proj (s \ a) i j).card ≤ (proj s i j).card :=
  card_le_card (image_mono _ sdiff_subset)

theorem gain (ha : a ⊆ s) (h : ∀ x ∈ a, ∀ y ∈ s, x i = y i → x j = y j → y ∈ a) :
    (proj (s \ a) i j).card + (proj a i j).card ≤ (proj s i j).card := by
  have hd : Disjoint (proj (s \ a) i j) (proj a i j) := by
    rw [disjoint_left]
    intro z hy hx
    obtain ⟨x,hxa,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hyall,e⟩ := mem_image.mp hy
    obtain ⟨hys,hya⟩ := mem_sdiff.mp hyall
    exact hya (h x hxa y hys (congrArg Prod.fst e.symm) (congrArg Prod.snd e.symm))
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (image_mono _ sdiff_subset) (image_mono _ ha))

theorem singleton_gain (s : Finset Site) (i : Fin 4) (t : ℤ) (j : Fin 4) :
    let f := s.filter (fun x => x i = t)
    ((proj (s \ f) i j).card + (vals f j).card ≤ (proj s i j).card) ∧
    ((proj (s \ f) j i).card + (vals f j).card ≤ (proj s j i).card) := by
  intro f
  have hv : vals f j = (proj f i j).image Prod.snd := by
    rw [proj, image_image]
    rfl
  have hv' : vals f j = (proj f j i).image Prod.fst := by
    rw [proj, image_image]
    rfl
  constructor
  · rw [hv]
    apply (Nat.add_le_add_left card_image_le _).trans
    apply gain (filter_subset _ _)
    intro x hx y hy he _
    exact mem_filter.mpr ⟨hy, he.symm.trans (mem_filter.mp hx).2⟩
  · rw [hv']
    apply (Nat.add_le_add_left card_image_le _).trans
    apply gain (filter_subset _ _)
    intro x hx y hy _ he
    exact mem_filter.mpr ⟨hy, he.symm.trans (mem_filter.mp hx).2⟩

theorem pair_gain (ho : Line.Order4 i j k l) (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (t : ℤ) :
    let f := s.filter (fun x => x i + x j = t)
    ((proj (s \ f) i j).card + (proj f i j).card ≤ (proj s i j).card) ∧
    ((proj (s \ f) k l).card + (proj f k l).card ≤ (proj s k l).card) := by
  intro f
  constructor
  · apply gain (filter_subset _ _)
    intro x hx y hy h₁ h₂
    exact mem_filter.mpr ⟨hy, by rw [← h₁, ← h₂]; exact (mem_filter.mp hx).2⟩
  · apply gain (filter_subset _ _)
    intro x hx y hy h₁ h₂
    obtain ⟨hxs,hxt⟩ := mem_filter.mp hx
    have hxy := (hs x hxs).trans (hs y hy).symm
    rw [ho x,ho y] at hxy
    exact mem_filter.mpr ⟨hy,by omega⟩

end Peel
end FCC

end PeelAuxPart
