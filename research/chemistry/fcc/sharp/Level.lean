import Support

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section TranslationPart

namespace FCC
open Finset

def intPair (v : Site) : Fin 6 → ℤ :=
  ![v 0 + v 1, v 0 + v 2, v 0 + v 3, v 1 + v 2, v 1 + v 3, v 2 + v 3]

/-- Translation changes the fourteen labels but preserves the population. -/
theorem translate_count (m : ℕ) (p q : Site) (r : Fin 6 → ℤ) (v : Site) (hv : ∑ i, v i = 0) :
    (poly m p q r).card = (poly m (p-v) (q+v) (r-intPair v)).card := by
  rw [Fin.sum_univ_four] at hv
  apply card_bij (fun x _ => x - v)
  · intro x hx
    rw [mem_poly] at hx ⊢
    simp [intPair]
    omega
  · intro x _ y _ he
    simpa using congrArg (fun a : Site => a + v) he
  · intro y hy
    refine ⟨y+v, ?_, add_sub_cancel_right _ _⟩
    rw [mem_poly] at hy ⊢
    simp [intPair] at hy
    simp
    omega

/-- Initial bounds at the 0.2 percent scale. -/
def Tight {n : ℕ} (m : ℕ) (v : Fin n → ℤ) : Prop := ∀ i, 500*|v i| ≤ (m : ℤ)

theorem Tight.small {n m : ℕ} {v : Fin n → ℤ} (h : Tight m v) : Small m v := by
  intro i
  have := h i
  omega

namespace Fit

private theorem real_add {n : ℕ} (p q : Fin n → ℤ) :
    reals (p+q) = reals p + reals q := by
  funext i
  simp [reals]

private theorem real_sub {n : ℕ} (p q : Fin n → ℤ) :
    reals (p-q) = reals p - reals q := by
  funext i
  simp [reals]

private theorem real_pairs (v : Site) : reals (intPair v) = pairSum (reals v) := by
  funext i
  fin_cases i <;> simp [intPair, pairSum, reals]

theorem translate_rectangles (m : ℝ) (p q : Site) (r : Fin 6 → ℤ) (v : Site) (hv : ∑ i, v i = 0) :
    rectangles m (reals (p-v)) (reals (q+v)) (reals (r-intPair v)) =
    rectangles m (reals p) (reals q) (reals r) := by
  have he : ∑ i, reals v i = 0 := by simp [reals, ← Int.cast_sum, hv]
  obtain ⟨hw, hx, hu⟩ := invariant (reals p) (reals q) (reals v) (reals r) he
  rw [real_sub, real_add, real_sub, real_pairs, rectangles_eq, rectangles_eq, hw, hx, hu]

private theorem tight_real {n m : ℕ} {v : Fin n → ℤ} (h : Tight m v) (i : Fin n) :
    |reals v i| ≤ (m : ℝ)/500 := by
  have he : 500*|(v i : ℝ)| ≤ (m:ℝ) := by exact_mod_cast h i
  unfold reals
  linarith only [he]

/-- An admissible initial fit can be normalized without losing integrality. -/
theorem normalize {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} (hm : 1000 ≤ m)
    (hp : Tight m p) (hq : Tight m q) (hr : Tight m r) :
    ∃ (v : Site) (T : ℝ), (∑ i, v i) = 0 ∧
      |weighted (reals (p-v)) (reals (q+v)) (reals (r-intPair v))| ≤ 3*(m:ℝ)/50 ∧
      (∑ i, (residual (reals (p-v)) (reals (q+v)) i)^2) ≤ 1 ∧
      0 ≤ T ∧ T^2 = normSq (reals (p-v)) (reals (q+v)) (reals (r-intPair v)) ∧
      T ≤ 3*(m:ℝ)/100 := by
  obtain ⟨v, hv, hz⟩ := integer_translation p q
  have he : ∑ i, reals v i = 0 := by simp [reals, ← Int.cast_sum, hv]
  let N := normSq (reals (p-v)) (reals (q+v)) (reals (r-intPair v))
  have hn : 0 ≤ N := by unfold N normSq; positivity
  have ht := Real.sq_sqrt hn
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (2:ℝ) ≤ (m:ℝ)/500 := by linarith only [hm']
  have h₃ : 500*((m : ℝ)/500) ≤ m := by linarith
  have hz' := hz
  unfold N at ht
  have ht' := ht
  simp only [real_add,real_sub,real_pairs] at hz' ht'
  have hb := small_norm _ _ _ (tight_real hp) (tight_real hq) (tight_real hr) h₂ h₃
    (reals v) he hz' ht'
  refine ⟨v, Real.sqrt N, hv, ?_, hz, Real.sqrt_nonneg _, ht, ?_⟩
  · simp only [real_add,real_sub,real_pairs]
    exact hb.1
  · unfold N
    simp only [real_add,real_sub,real_pairs]
    exact hb.2

end Fit
end FCC

end TranslationPart


section FitLevelsPart

/-!
# Selection of the fourteen fitted levels

Choose the outermost layer attaining three quarters of the nominal area
in each boundary band. If no layer qualifies, use the innermost endpoint.
Injective balancing transfers propagate the density inwards.
-/

namespace FCC
open Finset

def Outer (m : ℕ) (s : Finset Site) : Prop :=
  ∀ x ∈ s, (∀ i, -(m:ℤ) ≤ 10000*x i ∧ 10000*x i ≤ 30001*(m:ℤ)) ∧
    (∀ j, 10000*peelPair x j ≤ 50001*(m:ℤ))

def DenseInside (m : ℕ) (p q : Site) (r : Fin 6 → ℤ) (s : Finset Site) : Prop :=
  (∀ i t, -q i ≤ t → t ≤ 3*(m:ℤ)+p i →
    (10000*t < (m:ℤ) ∨ 29999*(m:ℤ) < 10000*t) →
    9*m^2 ≤ 4*(s.filter (fun x => x i = t)).card) ∧
  (∀ j t, t ≤ 5*(m:ℤ)+r j → 49999*(m:ℤ) < 10000*t →
    3*m^2 ≤ 4*(s.filter (fun x => peelPair x j = t)).card)

namespace Fitting

variable {s : Finset Site} {m : ℕ}

/-- Use the signed coordinate (or pair sum) as a level function. Its inner
endpoint is b - ⌈m/10000⌉. The density assertion starts one integer step
above that endpoint so that it also holds when the fallback is selected. -/
theorem select (hm : 10000 ≤ m) (v : Site → ℤ) (b : ℤ) (cut : ℕ)
    (ho : ∀ x ∈ s, 10000*v x ≤ 10000*b + (m:ℤ))
    (mono : ∀ t d : ℤ, 10000*b - (m:ℤ) < 10000*t → t < d →
      (s.filter (fun x => v x = d)).card ≤ (s.filter (fun x => v x = t)).card) :
    ∃ u : ℤ, 5000*|u| ≤ (m:ℤ) ∧
      (∀ t, b+u < t → 4*(s.filter (fun x => v x = t)).card ≤ cut) ∧
      (∀ t, t ≤ b+u → 10000*b - (m:ℤ) < 10000*t →
        cut ≤ 4*(s.filter (fun x => v x = t)).card) := by
  let base := b + (-(m:ℤ))/10000
  let opts := insert base ((s.image v).filter
    (fun t => base < t ∧ cut ≤ 4*(s.filter (fun x => v x = t)).card))
  have hbase : base ∈ opts := mem_insert_self ..
  let d := opts.max' ⟨base, hbase⟩
  have hd : d ∈ opts := opts.max'_mem _
  have hbd : base ≤ d := le_max' _ _ hbase
  simp only [opts, mem_insert, mem_filter, mem_image] at hd
  refine ⟨d-b, ?_, ?_, ?_⟩
  · have hu : 10000*d ≤ 10000*b + (m:ℤ) := by
      rcases hd with he | ⟨⟨x, hx, he⟩, _⟩
      · rw [he]; unfold base
        omega
      · rw [← he]
        exact ho x hx
    rw [abs_eq_max_neg]
    unfold base at hbd
    omega
  · intro t ht
    by_contra! h
    have hp : 0 < (s.filter (fun x => v x = t)).card := by omega
    obtain ⟨x, hx⟩ := card_pos.mp hp
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    have ht' : t ∈ opts := mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨x, hx, he⟩, by omega, h.le⟩)
    have htd : t ≤ d := le_max' _ _ ht'
    omega
  · intro t ht ht'
    have hbt : base < t := by unfold base; omega
    have hh := (hd.resolve_left (by omega)).2.2
    rcases (show t ≤ d by omega).eq_or_lt with he | hl
    · rw [he]
      exact hh
    · exact hh.trans (Nat.mul_le_mul_left 4 (mono t d ht' hl))

/-- Move n units from i to j. At a fixed distance this is a translation,
even though it is realized by a different reflection at each site. -/
def transfer (i j : Fin 4) (n : ℤ) (x : Site) : Site :=
  x + fun k => if k = i then -n else if k = j then n else 0

theorem transfer_mem (hb : Balanced s) {i j : Fin 4} (hij : i ≠ j)
    {x : Site} (hx : x ∈ s) {n : ℤ} (hn : 0 < n) (hgap : n < x i - x j) :
    transfer i j n x ∈ s := by
  have he : transfer i j n x = flipAt i j (x i - x j - n) x := by
    funext k
    simp only [transfer, Pi.add_apply, flipAt]
    split
    · subst k; omega
    · split
      · subst k; omega
      · omega
  rw [he]
  exact hb x hx i j hij _ (by omega) (by omega)

theorem transfer_card (hb : Balanced s) {i j : Fin 4} (hij : i ≠ j)
    (v : Site → ℤ) {t d : ℤ} (htd : t < d)
    (hv : ∀ x n, v (transfer i j n x) = v x - n)
    (hgap : ∀ x ∈ s, v x = d → d-t < x i - x j) :
    (s.filter (fun x => v x = d)).card ≤ (s.filter (fun x => v x = t)).card := by
  apply card_le_card_of_injOn (transfer i j (d-t))
  · intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨transfer_mem hb hij hx (by omega) (hgap x hx he), ?_⟩
    rw [hv, he]
    omega
  · intro x _ y _ he
    exact add_right_cancel he

/-- Each coordinate pair is bounded on both sides, since its complement
has the same upper bound and all four coordinates sum to 6m. -/
theorem pair_bounds (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (ho : Outer m s)
    {x : Site} (hx : x ∈ s) {i j : Fin 4} (hij : i ≠ j) :
    9999*(m:ℤ) ≤ 10000*(x i + x j) ∧ 10000*(x i + x j) ≤ 50001*(m:ℤ) := by
  have hl := hs x hx
  unfold level at hl
  have h0 := (ho x hx).2 0
  have h1 := (ho x hx).2 1
  have h2 := (ho x hx).2 2
  have h3 := (ho x hx).2 3
  have h4 := (ho x hx).2 4
  have h5 := (ho x hx).2 5
  simp [peelPair] at h0 h1 h2 h3 h4 h5
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

variable (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s)
include hs hb ho

theorem upper_mono (i : Fin 4) (t d : ℤ)
    (ht : 10000*(3*(m:ℤ)) - (m:ℤ) < 10000*t) (htd : t < d) :
    (s.filter (fun x => x i = d)).card ≤ (s.filter (fun x => x i = t)).card := by
  obtain ⟨j, hji⟩ := exists_ne i
  apply transfer_card hb hji.symm (fun x => x i) htd
  · intro x n
    simp [transfer, sub_eq_add_neg]
  · intro x hx he
    have hu := (pair_bounds hs ho hx hji.symm).2
    omega

theorem lower_mono (i : Fin 4) (t d : ℤ)
    (ht : 10000*0 - (m:ℤ) < 10000*t) (htd : t < d) :
    (s.filter (fun x => -x i = d)).card ≤ (s.filter (fun x => -x i = t)).card := by
  obtain ⟨j, hji⟩ := exists_ne i
  apply transfer_card hb hji (fun x => -x i) htd
  · intro x n
    simp [transfer, hji.symm]
    omega
  · intro x hx he
    have hl := (pair_bounds hs ho hx hji.symm).1
    omega

theorem sum_mono (t d : ℤ)
    (ht : 10000*(5*(m:ℤ)) - (m:ℤ) < 10000*t) (htd : t < d)
    (i j k l : Fin 4) (hord : Line.Order4 i j k l)
    (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k) :
    (s.filter (fun x => x i+x j = d)).card ≤ (s.filter (fun x => x i+x j = t)).card := by
  apply transfer_card hb hik (fun x => x i+x j) htd
  · intro x n
    simp [transfer, hji, hjk]
    omega
  · intro x hx he
    have hl := hs x hx
    rw [hord] at hl
    have hu := ((ho x hx).1 j).2
    have hv := ((ho x hx).1 l).1
    omega

theorem pair_mono (a : Fin 6) (t d : ℤ)
    (ht : 10000*(5*(m:ℤ)) - (m:ℤ) < 10000*t) (htd : t < d) :
    (s.filter (fun x => peelPair x a = d)).card ≤
      (s.filter (fun x => peelPair x a = t)).card := by
  fin_cases a
  · exact sum_mono hs hb ho t d ht htd 0 1 2 3 (by intro x; rfl)
      (by decide) (by decide) (by decide)
  · exact sum_mono hs hb ho t d ht htd 0 2 1 3 (by intro x; unfold level; ring)
      (by decide) (by decide) (by decide)
  · exact sum_mono hs hb ho t d ht htd 0 3 1 2 (by intro x; unfold level; ring)
      (by decide) (by decide) (by decide)
  · exact sum_mono hs hb ho t d ht htd 1 2 0 3 (by intro x; unfold level; ring)
      (by decide) (by decide) (by decide)
  · exact sum_mono hs hb ho t d ht htd 1 3 0 2 (by intro x; unfold level; ring)
      (by decide) (by decide) (by decide)
  · exact sum_mono hs hb ho t d ht htd 2 3 0 1 (by intro x; unfold level; ring)
      (by decide) (by decide) (by decide)

end Fitting

/-- Fit all fourteen levels at once. Rounding the fallback inwards can
increase the displacement to ⌈m/10000⌉, at most m/5000 for m ≥ 10000. -/
theorem fit_levels {m : ℕ} {s : Finset Site} (hm : 10000 ≤ m)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s) :
    ∃ (p q : Site) (r : Fin 6 → ℤ),
      Tight m p ∧ Tight m q ∧ Tight m r ∧ ThinOutside m p q r s ∧
      DenseInside m p q r s ∧ (∀ i, 5000*|p i| ≤ (m:ℤ)) ∧
      (∀ i, 5000*|q i| ≤ (m:ℤ)) ∧ ∀ j, 5000*|r j| ≤ (m:ℤ) := by
  choose p hp using fun i : Fin 4 =>
    Fitting.select hm (fun x => x i) (3*(m:ℤ)) (9*m^2)
      (by intro x hx; have := ((ho x hx).1 i).2; omega)
      (Fitting.upper_mono hs hb ho i)
  choose q hq using fun i : Fin 4 =>
    Fitting.select hm (fun x => -x i) 0 (9*m^2)
      (by intro x hx; have := ((ho x hx).1 i).1; omega)
      (Fitting.lower_mono hs hb ho i)
  choose r hr using fun j : Fin 6 =>
    Fitting.select hm (fun x => peelPair x j) (5*(m:ℤ)) (3*m^2)
      (by intro x hx; have := (ho x hx).2 j; omega)
      (Fitting.pair_mono hs hb ho j)
  refine ⟨p, q, r, ?_, ?_, ?_, ?_, ?_, fun i => (hp i).1, fun i => (hq i).1,
    fun j => (hr j).1⟩
  · intro i; have := (hp i).1; omega
  · intro i; have := (hq i).1; omega
  · intro j; have := (hr j).1; omega
  · refine ⟨?_, fun j => (hr j).2.1⟩
    intro i t ht
    rcases ht with hup | hlo
    · exact (hp i).2.1 t hup
    · simpa only [neg_inj] using (hq i).2.1 (-t) (by omega)
  · constructor
    · intro i t hlo hup ht
      rcases ht with ht | ht
      · simpa only [neg_inj] using (hq i).2.2 (-t) (by omega) (by omega)
      · exact (hp i).2.2 t hup (by omega)
    · intro j t hj ht
      exact (hr j).2.2 t hj (by omega)

end FCC

end FitLevelsPart


section RowFillPart

/-!
# Interior rows of balanced sets

Fix a witness on one side of a requested row and minimize squared
distance while preserving its height. This levels the coordinates
within each group. Three transfers then give a square of distinct
sites in the row. Negation handles the other half of the height range.
-/

namespace FCC.Transport
open Finset Fitting

def Fat (s : Finset Site) (f : Site → ℤ) : Prop :=
  ∀ (h : ℕ), 100 ≤ h → ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℤ,
    f x + 100*(h:ℤ) ≤ t → t + 100*(h:ℤ) ≤ f y →
    h^2 ≤ (s.filter (fun z => f z = t)).card

variable {s : Finset Site} {m : ℕ} {f : Site → ℤ}

private theorem equalized (hb : Balanced s) (f : Site → ℤ) {x : Site} (hx : x ∈ s) :
    ∃ w ∈ s, f w = f x ∧ ∀ i j : Fin 4, i ≠ j →
      f (flipAt i j 1 w) = f w → w i ≤ w j + 1 := by
  let T := s.filter (fun z => f z = f x)
  have hT : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨w,hw,hmin⟩ := exists_min_image T (fun z => (normSq z 0).toNat) hT
  obtain ⟨hws,he⟩ := mem_filter.mp hw
  refine ⟨w,hws,he,?_⟩
  intro i j hij hf
  by_contra! h
  have hg : 1 < w i - w j := by omega
  have hw' : flipAt i j 1 w ∈ T :=
    mem_filter.mpr ⟨hb w hws i j hij 1 (by decide) hg,hf.trans he⟩
  exact (Balance.energy_drop hij 1 (by decide) w hg).not_ge (hmin _ hw')

private theorem neg_balanced (hb : Balanced s) :
    Balanced (s.image (fun x => -x)) := by
  intro x hx i j hij d hd hg
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  simp only [Pi.neg_apply] at hg
  refine mem_image.mpr ⟨flipAt j i d y,hb y hy j i hij.symm d hd (by omega),?_⟩
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipAt,hij]
    omega
  by_cases hj : k = j
  · subst k
    simp [flipAt,hij.symm]
    omega
  simp [flipAt,hi,hj]

/-- The center is L/k for total coordinate sum L. -/
private def UpperRows (f : Site → ℤ) (k : ℤ) : Prop :=
  ∀ {S : Finset Site} {L : ℤ}, (∀ y ∈ S, level y = L) → Balanced S →
  ∀ (h : ℕ), 100 ≤ h → ∀ x ∈ S, ∀ t : ℤ, L ≤ k*t → t + 100*(h:ℤ) ≤ f x →
    h^2 ≤ (S.filter (fun z => f z = t)).card

private theorem of_upper {k L : ℤ} (hu : UpperRows f k) (hn : ∀ z : Site, f (-z) = -f z)
    (hs : ∀ x ∈ s, level x = L) (hb : Balanced s) : Fat s f := by
  intro h hh x hx y hy t ht ht'
  by_cases hc : L ≤ k*t
  · exact hu hs hb h hh y hy t hc ht'
  let S := s.image (fun z => -z)
  have hS (z : Site) (hz : z ∈ S) : level z = -L := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← hs w hw]
    simp only [level,Pi.neg_apply]
    ring
  have hx' : -x ∈ S := mem_image_of_mem (fun z => -z) hx
  have hn' := hu hS (neg_balanced hb) h hh (-x) hx' (-t)
    (by rw [mul_neg]; omega) (by rw [hn]; omega)
  apply hn'.trans
  apply card_le_card_of_injOn (fun z => -z)
  · intro z hz
    obtain ⟨hz,hf⟩ := mem_filter.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [hn] at hf
    simp only [neg_neg]
    exact mem_filter.mpr ⟨hw,neg_injective hf⟩
  · intro z _ w _ he
    exact neg_injective he

private theorem grid (h : ℕ) :
    h^2 = ((Icc (1:ℤ) (h:ℤ)) ×ˢ (Icc (1:ℤ) (h:ℤ))).card := by
  rw [card_product,Int.card_Icc,pow_two]
  simp

private theorem upper_one : UpperRows (fun z => z 0) 4 := by
  intro S L hs hb h hh x hx t hcen ht
  obtain ⟨w,hw,he,hmin⟩ := equalized hb (fun z => z 0) hx
  change t + 100*(h:ℤ) ≤ x 0 at ht
  change w 0 = x 0 at he
  have hl := hs w hw
  unfold level at hl
  have h12 := hmin 1 2 (by decide) rfl
  have h13 := hmin 1 3 (by decide) rfl
  have h21 := hmin 2 1 (by decide) rfl
  have h23 := hmin 2 3 (by decide) rfl
  have h31 := hmin 3 1 (by decide) rfl
  have h32 := hmin 3 2 (by decide) rfl
  have hlow : w 1 < t ∧ w 2 < t ∧ w 3 < t := by omega
  let f := fun z : ℤ × ℤ =>
    transfer 0 3 (w 0 - t - z.1 - z.2)
      (transfer 0 2 z.2 (transfer 0 1 z.1 w))
  rw [grid h]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    rw [mem_Icc] at hu hv
    have h₁ := transfer_mem hb (i := 0) (j := 1) (by decide) hw
      (n := z.1) (by omega) (by omega)
    have h₂ := transfer_mem hb (i := 0) (j := 2) (by decide) h₁
      (n := z.2) (by omega) (by simp [transfer]; omega)
    have h₃ := transfer_mem hb (i := 0) (j := 3) (by decide) h₂
      (n := w 0 - t - z.1 - z.2) (by omega) (by simp [transfer]; omega)
    refine mem_filter.mpr ⟨h₃,?_⟩
    simp [f,transfer]
    omega
  · intro z _ z' _ hsame
    have hu := congrFun hsame 1
    have hv := congrFun hsame 2
    simp [f,transfer] at hu hv
    exact Prod.ext (by omega) (by omega)

private theorem upper_pair : UpperRows (fun z => z 0 + z 1) 2 := by
  intro S L hs hb h hh x hx t hcen ht
  obtain ⟨w,hw,he,hmin⟩ := equalized hb (fun z => z 0 + z 1) hx
  change t + 100*(h:ℤ) ≤ x 0 + x 1 at ht
  change w 0 + w 1 = x 0 + x 1 at he
  have hl := hs w hw
  unfold level at hl
  have h01 := hmin 0 1 (by decide) (by simp [flipAt]; omega)
  have h10 := hmin 1 0 (by decide) (by simp [flipAt]; omega)
  have h23 := hmin 2 3 (by decide) rfl
  have h32 := hmin 3 2 (by decide) rfl
  let d := w 0 + w 1 - t
  have hgap : d-1 ≤ w 0 - w 2 ∧ d-1 ≤ w 0 - w 3 ∧ d-1 ≤ w 1 - w 3 := by
    unfold d
    omega
  have hd : 100*(h:ℤ) ≤ d := by unfold d; omega
  let f := fun z : ℤ × ℤ =>
    transfer 1 3 (d - (z.1+1) - z.2)
      (transfer 0 3 z.2 (transfer 0 2 (z.1+1) w))
  rw [grid h]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    rw [mem_Icc] at hu hv
    have h₁ := transfer_mem hb (i := 0) (j := 2) (by decide) hw
      (n := z.1+1) (by omega) (by omega)
    have h₂ := transfer_mem hb (i := 0) (j := 3) (by decide) h₁
      (n := z.2) (by omega) (by simp [transfer]; omega)
    have h₃ := transfer_mem hb (i := 1) (j := 3) (by decide) h₂
      (n := d - (z.1+1) - z.2) (by omega) (by simp [transfer]; omega)
    refine mem_filter.mpr ⟨h₃,?_⟩
    simp [f,transfer,d]
    omega
  · intro z _ z' _ hsame
    have hu := congrFun hsame 2
    have hv := congrFun hsame 0
    simp [f,transfer] at hu hv
    exact Prod.ext (by omega) (by omega)

theorem fat_one (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) :
    Fat s (fun x => x 0) :=
  of_upper upper_one (fun _ => rfl) hs hb

theorem fat_pair (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) :
    Fat s (fun x => x 0+x 1) :=
  of_upper upper_pair (by intro x; simp; ring) hs hb

end FCC.Transport

end RowFillPart


section SlopePart

/-! Quantitative lower bound for the sum of three diagonal increments.
Only the first direction's compression is needed to bound the width. -/

namespace FCC.Transport
open Finset

theorem amgm_deficit {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 1 ≤ a*b*c) :
    (10:ℝ)^120 * max 0 (1-a) ≤ 1 + 10^240 * (a+b+c-3) := by
  have hp' : 4 ≤ a*(b+c)^2 := by
    linarith only [hp,mul_nonneg ha (sq_nonneg (b-c))]
  have his : ∀ z : ℝ, b+c < z → a*z^2 ≤ 4 → False := by
    intro z hz hz'
    have ha' : 0 < a := lt_of_le_of_ne ha (by rintro rfl; norm_num at hp')
    have hsq : (b+c)^2 < z^2 := by nlinarith
    linarith only [hp',hz',mul_lt_mul_of_pos_left hsq ha']
  by_cases h : a ≤ 1
  · have v : 3+(1-a)^2/4 ≤ a+b+c := by
      by_contra! hn
      apply his (2+(1-a)+(1-a)^2/4) (by linarith)
      have h' : 0 ≤ 1-a := by linarith
      linarith only [sq_nonneg (1-a), pow_nonneg h' 3, pow_nonneg h' 4, pow_nonneg h' 5]
    rw [max_eq_right (by linarith : 0 ≤ 1-a)]
    linarith only [v,sq_nonneg ((10:ℝ)^120*(1-a)-2)]
  · have v : 3 ≤ a+b+c := by
      by_contra! hn
      apply his (3-a) (by linarith)
      linarith only [mul_nonneg (show 0 ≤ 4-a by linarith) (sq_nonneg (a-1))]
    rw [max_eq_left (by linarith : 1-a ≤ 0)]
    linarith only [v]

noncomputable def dropAt (F : ℤ → ℝ) (n : ℤ) := max 0 (1 - (F n - F (n-1)))

theorem drop_nonneg (F : ℤ → ℝ) (n : ℤ) : 0 ≤ dropAt F n := le_max_left ..
private theorem telescope {s : Finset Site} {f : Site → ℤ} {F : ℤ → ℝ}
    {a b : ℤ} (hab : a ≤ b) {h : ℕ}
    (hr : ∀ t : ℤ, a < t → t ≤ b → h^2 ≤ (s.filter (fun z => f z = t)).card) :
    (h:ℝ)^2 * ((b:ℝ) - a - (F b - F a)) ≤ ∑ x ∈ s, dropAt F (f x) := by
  let G := fun n => ∑ x ∈ s.filter (fun x => f x ≤ n), dropAt F (f x)
  have haux : ∀ n : ℕ, a+n ≤ b →
      (h:ℝ)^2 * ((n:ℝ) - (F (a+n) - F a)) ≤ G (a+n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.cast_zero,add_zero,sub_self,mul_zero]
      exact sum_nonneg fun _ _ => drop_nonneg .. 
    | succ n ih =>
      intro hn
      specialize ih (by omega)
      let t := a + (↑(n+1 : ℕ) : ℤ)
      let T := s.filter (fun x => f x = t)
      have hT : (h:ℝ)^2 ≤ T.card := by exact_mod_cast hr t (by unfold t; omega) hn
      have ht : t - 1 = a+n := by unfold t; omega
      have he : G t = G (a+n) + T.card * dropAt F t := by
        have he' : s.filter (fun x => f x ≤ t) = s.filter (fun x => f x ≤ a+n) ∪ T := by
          ext x
          simp only [T,mem_union,mem_filter]
          grind
        have hd : Disjoint (s.filter (fun x => f x ≤ a+n)) T := by
          rw [disjoint_left]
          intro x hx hy
          have h1 := (mem_filter.mp hx).2
          have h2 := (mem_filter.mp hy).2
          omega
        unfold G
        rw [he',sum_union hd]
        congr 1
        calc
          _ = ∑ _x ∈ T, dropAt F t := by
            apply sum_congr rfl
            intro x hx
            rw [(mem_filter.mp hx).2]
          _ = _ := by rw [sum_const,nsmul_eq_mul]
      have hd : (h:ℝ)^2 * (1 - (F t - F (a+n))) ≤ T.card * dropAt F t := by
        apply (mul_le_mul_of_nonneg_left _ (sq_nonneg (h:ℝ))).trans
          (mul_le_mul_of_nonneg_right hT (drop_nonneg F t))
        unfold dropAt
        rw [ht]
        exact le_max_right .. 
      change (h:ℝ)^2 * ((↑(n+1:ℕ):ℝ) - (F t - F a)) ≤ G t
      rw [he,Nat.cast_succ]
      linarith only [ih,hd]
  have e : a + ((b-a).toNat:ℤ) = b := by omega
  have e' : ((b-a).toNat:ℝ) = b - (a:ℝ) := by
    rw [← Int.cast_sub,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have HH := haux (b-a).toNat e.le
  rw [e,e'] at HH
  exact HH.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => drop_nonneg ..))

theorem spread {s : Finset Site} {f : Site → ℤ} {F : ℤ → ℝ} {m : ℕ}
    (hm : 10^40 ≤ m) (hf : Fat s f) (hF : Monotone F)
    (hd : 10^110*(∑ x ∈ s, dropAt F (f x)) ≤ (m:ℝ)^3)
    {x y : Site} (hx : x ∈ s) (hy : y ∈ s) (hxy : f x ≤ f y) :
    10^32*(((f y:ℝ)-F (f y))-((f x:ℝ)-F (f x))) ≤ m := by
  let h := m / 10^35
  have hm1 : 100 ≤ h := by unfold h; omega
  have hm2 : 10^35*(h:ℝ) ≤ m := by exact_mod_cast (show 10^35*h ≤ m by unfold h; omega)
  have hm3 : (m:ℝ) ≤ 2*10^35*h := by
    exact_mod_cast (show m ≤ 2*10^35*h by unfold h; omega)
  let a := f x + 100*(h:ℤ)
  let b := f y - 100*(h:ℤ)
  have ha : (a:ℝ) = f x + 100*(h:ℝ) := by unfold a; push_cast; rfl
  have hb : (b:ℝ) = f y - 100*(h:ℝ) := by unfold b; push_cast; rfl
  by_cases hab : a ≤ b
  · have hr (t : ℤ) (hat : a < t) (htb : t ≤ b) :
        h^2 ≤ (s.filter (fun z => f z = t)).card :=
      hf h hm1 x hx y hy t hat.le (by unfold b at htb; omega)
    have ht := telescope (F := F) hab hr
    have ht' : (10:ℝ)^33 * ((b:ℝ)-a-(F b-F a)) ≤ m := by
      have h2 : (m:ℝ)^2 ≤ (2*10^35*(h:ℝ))^2 := by
        exact pow_le_pow_left₀ (by positivity) hm3 2
      have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) m)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < (h:ℝ)^2 by
        have : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
        positivity)
      linarith only [ht,hd,h3,mul_nonneg (sq_nonneg (h:ℝ)) (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [ha,hb,ht',hm2,hF (show f x ≤ a by unfold a; omega),
      hF (show b ≤ f y by unfold b; omega), Nat.cast_nonneg (α := ℝ) m]
  · have hh : (b:ℝ) ≤ a := by exact_mod_cast (show b ≤ a by omega)
    linarith only [ha,hb,hh,hm2,hF hxy,Nat.cast_nonneg (α := ℝ) m]

end FCC.Transport

end SlopePart
