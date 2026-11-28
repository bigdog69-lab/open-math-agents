import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic progression discrepancy of extremal progression-free sets

For every k ≥ 3 and every tolerance ε > 0, at most 32 sqrt(J log 2) / ε² of the
first J dyadic scales can contain an extremizer and a progression with discrepancy
at least ε. Here discrepancy is the absolute difference between the progression’s
share of the extremizer and its share of the ambient interval. Theorem
`E142Event.bad_scales_sqrt` quantifies over every interval length, extremizer
and positive-step progression at each scale. The index j = 0 denotes [1, 2].

Prepared with Codex for @bigdog69-lab during the Left to Solve event on 28 November 2026.
This file uses the extremal function in formal-conjectures revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib's Behrend bound.
The team note by @Masselorc (#181753) identified the transfer from Mathlib's
Roth number to the project's extremal function. Local verification from the
pinned checkout: `lake env lean /path/to/Distribution.lean`.
-/

namespace E142Affine

def E142NoAP (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x d : ℕ, 0 < d → (∀ i, i < k → P (x + i*d)) → False

private theorem free_iff {k : ℕ} (hk : 2 ≤ k) (A : Finset ℕ) :
    (A : Set ℕ).IsAPOfLengthFree k ↔ E142NoAP k (· ∈ A) := by
  have hk' : ¬ (k : ℕ∞) ≤ 1 := by exact_mod_cast (show ¬ k ≤ 1 by omega)
  constructor
  · intro h x d hd hpts
    let S := (Finset.range k).image (fun i ↦ x + i*d)
    apply hk' (h (S : Set ℕ) ?_ ⟨x,d,?_,?_⟩)
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact hpts i (Finset.mem_range.mp hi)
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
      dsimp [S]
      rw [Finset.card_image_of_injective _ (fun i j h ↦ Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)), Finset.card_range]
    · ext z
      simp [S]
  · intro hf t ht htAP
    obtain ⟨x,d,hc,heq⟩ := htAP
    have hpts : ∀ i, i < k → x + i*d ∈ t := by
      intro i hi
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! hz
      have hd0 : d = 0 := by omega
      subst d
      have he : t = {x} := by
        ext y
        constructor
        · intro hy
          rw [heq] at hy
          obtain ⟨i,hi,hiy⟩ := hy
          simpa using hiy.symm
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          subst y
          simpa using hpts 0 (by omega)
      have hone : ENat.card t = 1 := by rw [he, ENat.card_coe_set_eq, Set.encard_singleton]
      exact hk' (by rw [← hc, hone])
    exact (hf x d hd (fun i hi ↦ ht (hpts i hi))).elim

private abbrev cards (k N : ℕ) :=
  {Finset.card A | (A) (_ : A ⊆ Finset.Icc 1 N) (_ : (A : Set ℕ).IsAPOfLengthFree k)}

private theorem bounded (k N : ℕ) : BddAbove (cards k N) := by
  refine ⟨(Finset.Icc 1 N).card, ?_⟩
  rintro _ ⟨A,ha,_,rfl⟩
  exact Finset.card_le_card ha

/-- The extremal size used by the pinned problem is attained by a `k`-AP-free finset. -/
theorem exists_extremizer {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = Set.IsAPOfLengthFree.maxCard k n := by
  have hemp : E142NoAP k (· ∈ (∅ : Finset ℕ)) := by
    intro a d _ h
    simpa using h 0 (by omega)
  have hne : (cards k n).Nonempty := ⟨0, ∅, Finset.empty_subset _, (free_iff hk _).mpr hemp, rfl⟩
  obtain ⟨A, ha, hf, hc⟩ := Nat.sSup_mem hne (bounded k n)
  exact ⟨A, ha, hf, hc⟩

theorem le_max {k : ℕ} (hk : 2 ≤ k) {N : ℕ} {A : Finset ℕ} (ha : A ⊆ Finset.Icc 1 N)
    (hf : E142NoAP k (· ∈ A)) : A.card ≤ Set.IsAPOfLengthFree.maxCard k N :=
  le_csSup (bounded k N) ⟨A,ha,(free_iff hk A).mpr hf,rfl⟩

/-- Count on the index interval of an arbitrary progression with positive step. -/
theorem card_indices_le {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (a d m : ℕ) (hd : 0 < d) :
    ((Finset.range m).filter (fun i => a + i*d ∈ A)).card ≤
      Set.IsAPOfLengthFree.maxCard k m := by
  let I := (Finset.range m).filter (fun i => a + i*d ∈ A)
  let B := I.image Nat.succ
  have hsub : B ⊆ Finset.Icc 1 m := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
  have hfree : E142NoAP k (· ∈ B) := by
    intro x e he hp
    have hx0 := hp 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at hx0
    have hx := (Finset.mem_Icc.mp (hsub hx0)).1
    apply (free_iff hk A).mp hf (a + (x-1)*d) (e*d) (Nat.mul_pos he hd)
    intro j hj
    obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp (hp j hj)
    have hi' : i = (x-1) + j*e := by omega
    have h := (Finset.mem_filter.mp hi).2
    change a + i*d ∈ A at h
    rw [hi', Nat.add_mul, Nat.mul_assoc] at h
    simpa only [Nat.add_assoc] using h
  have hcard : B.card = I.card := Finset.card_image_of_injective _ Nat.succ_injective
  simpa only [hcard] using le_max hk hsub hfree

/-- Intersecting a `k`-AP-free set with a length-`m` progression costs at most `r_k(m)` points. -/
theorem card_inter_le {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (a d m : ℕ) (hd : 0 < d) :
    (A ∩ ((Finset.range m).image fun i => a + i*d)).card ≤ Set.IsAPOfLengthFree.maxCard k m := by
  let I := (Finset.range m).filter (fun i => a + i*d ∈ A)
  have heq : A ∩ ((Finset.range m).image fun i => a + i*d) = I.image (fun i => a+i*d) := by
    ext z
    constructor
    · intro h
      obtain ⟨hz, i, hi, rfl⟩ := (Finset.mem_inter.mp h).imp_right Finset.mem_image.mp
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩, rfl⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hi', hA⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hA, Finset.mem_image.mpr ⟨i,hi',rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))]
  exact card_indices_le hk hf a d m hd

theorem extremizer {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ E142NoAP k (· ∈ A) ∧ A.card = Set.IsAPOfLengthFree.maxCard k n := by
  obtain ⟨A, hA, hfree, hcard⟩ := exists_extremizer (by omega : 2 ≤ k) n
  exact ⟨A, hA, (free_iff (by omega) A).mp hfree, hcard⟩

theorem max_mono {k : ℕ} (hk : 3 ≤ k) {n m : ℕ} (hle : n ≤ m) :
    Set.IsAPOfLengthFree.maxCard k n ≤ Set.IsAPOfLengthFree.maxCard k m := by
  obtain ⟨A,hA,hF,hs⟩ := extremizer hk n
  rw [← hs]
  apply le_max (by omega : 2 ≤ k) _ hF
  intro x hx
  obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hA hx)
  exact Finset.mem_Icc.mpr ⟨hx1, hxn.trans hle⟩

theorem max_zero {k : ℕ} (hk : 3 ≤ k) : Set.IsAPOfLengthFree.maxCard k 0 = 0 := by
  obtain ⟨A,hA,_,hs⟩ := extremizer hk 0
  rw [← hs]
  have h := Finset.card_le_card hA
  simpa using h


theorem subadd {k : ℕ} (hk : 3 ≤ k) (a b : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (a+b) ≤
    Set.IsAPOfLengthFree.maxCard k a + Set.IsAPOfLengthFree.maxCard k b := by
  classical
  obtain ⟨A, hAI, hA, hsize⟩ := extremizer hk (a+b)
  let L := A.filter (fun t => t ≤ a)
  let R := A.filter (fun t => ¬ t ≤ a)
  let T := R.image (fun t => t - a)
  have hL : L.card ≤ Set.IsAPOfLengthFree.maxCard k a := by
    apply le_max (by omega : 2 ≤ k)
    · intro t ht
      obtain ⟨htA, ha⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hAI htA)).1, ha⟩
    · intro x d hd h
      exact hA x d hd (fun i hi => (Finset.mem_filter.mp (h i hi)).1)
  have hT : T.card ≤ Set.IsAPOfLengthFree.maxCard k b := by
    apply le_max (by omega : 2 ≤ k)
    · intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hzA, ha⟩ := Finset.mem_filter.mp hz
      have hi := (Finset.mem_Icc.mp (hAI hzA)).2
      apply Finset.mem_Icc.mpr
      omega
    · intro x d hd h
      apply hA (x+a) d hd
      intro i hi
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (h i hi)
      obtain ⟨hzA, ha⟩ := Finset.mem_filter.mp hz
      change z - a = x + i*d at he
      have hz' : x+a+i*d = z := by omega
      simpa only [hz'] using hzA
  have hc : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv he
    have hlu := (Finset.mem_filter.mp (show u ∈ R from hu)).2
    have hlv := (Finset.mem_filter.mp (show v ∈ R from hv)).2
    change u-a = v-a at he
    omega
  have hsum : L.card + R.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun t => t ≤ a)
  omega


end E142Affine

namespace E142Dyadic

/-- Excess of the normalized prefix capacity over the prefix's length fraction. -/
def shape (f : ℕ → ℕ) (h m : ℕ) : ℚ := (f m : ℚ) / f h - (m : ℚ) / h

/-- Maximum excess over all integer prefixes, including the empty and full prefixes. -/
def envelope (f : ℕ → ℕ) (h : ℕ) : ℚ :=
  (Finset.range (h+1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (shape f h)

/-- Relative capacity lost in a doubling, compared to two independent halves. -/
def loss (f : ℕ → ℕ) (h : ℕ) : ℚ := 1 - (f (2*h) : ℚ)/(2*(f h : ℚ))

lemma le_envelope (f : ℕ → ℕ) {h m : ℕ} (hm : m ≤ h) : shape f h m ≤ envelope f h :=
  Finset.le_sup' _ (Finset.mem_range.mpr (by omega))

lemma envelope_nonneg (f : ℕ → ℕ) {h : ℕ} (hh : 0 < h) (hs : 0 < f h) : 0 ≤ envelope f h := by
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
  have sq : (f h : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  simpa [shape, hq, sq] using le_envelope f (le_refl h)

lemma abs_shape_le (f : ℕ → ℕ) (subadd : ∀ a b, f (a+b) ≤ f a + f b)
    {h m : ℕ} (hh : 0 < h) (hs : 0 < f h) (hm : m ≤ h) :
    |shape f h m| ≤ envelope f h := by
  have hq : (0 : ℚ) < h := by exact_mod_cast hh
  have sq : (0 : ℚ) < f h := by exact_mod_cast hs
  have split := subadd m (h-m)
  rw [Nat.add_sub_of_le hm] at split
  have hle : (f h : ℚ) ≤ f m + f (h-m) := by exact_mod_cast split
  have hc := div_le_div_of_nonneg_right hle sq.le
  rw [div_self sq.ne', add_div] at hc
  have en := le_envelope f (Nat.sub_le h m)
  unfold shape at en ⊢
  rw [Nat.cast_sub hm, sub_div, div_self hq.ne'] at en
  apply abs_le.mpr
  exact ⟨by linarith, le_envelope f hm⟩

theorem envelope_double (f : ℕ → ℕ) (mono : Monotone f) (subadd : ∀ a b, f (a+b) ≤ f a + f b)
    {h : ℕ} (hh : 0 < h) (hs : 0 < f h) :
    envelope f (2*h) ≤ envelope f h / 2 + loss f h := by
  have hq : (0 : ℚ) < h := by exact_mod_cast hh
  have sq : (0 : ℚ) < f h := by exact_mod_cast hs
  have tq : (0 : ℚ) < f (2*h) := by exact_mod_cast lt_of_lt_of_le hs (mono (by omega : h ≤ 2*h))
  have dble := subadd h h
  rw [← two_mul] at dble
  have cap : (f (2*h) : ℚ) ≤ 2*(f h : ℚ) := by exact_mod_cast (show f (2*h) ≤ 2*f h by omega)
  have hl : 0 ≤ loss f h := by
    unfold loss
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by simpa using cap))
  apply Finset.sup'_le _ _
  intro m hm'
  have hm : m ≤ 2*h := by have := Finset.mem_range.mp hm'; omega
  have first : (f m : ℚ) / f h - (m : ℚ) / h ≤ envelope f h := by
    by_cases small : m ≤ h
    · exact le_envelope f small
    · have rem : m-h ≤ h := by omega
      have whole : h + (m-h) = m := by omega
      have split := subadd h (m-h)
      rw [whole] at split
      have hz : (f m : ℚ) ≤ f h + f (m-h) := by exact_mod_cast split
      have term := div_le_div_of_nonneg_right hz sq.le
      rw [add_div, div_self sq.ne'] at term
      have en := le_envelope f rem
      unfold shape at en
      rw [Nat.cast_sub (by omega : h ≤ m), sub_div, div_self hq.ne'] at en
      linarith
  have fm : (f m : ℚ) ≤ f (2*h) := by exact_mod_cast mono hm
  have unit : (f m : ℚ)/f (2*h) ≤ 1 := (div_le_iff₀ tq).mpr (by simpa using fm)
  have factor := mul_le_mul_of_nonneg_right unit hl
  rw [one_mul] at factor
  have algebra : shape f (2*h) m =
      ((f m : ℚ)/f h - (m : ℚ)/h)/2 + ((f m : ℚ)/f (2*h)) * loss f h := by
    unfold shape loss
    push_cast
    field_simp
    ring
  rw [algebra]
  linarith

lemma envelope_one (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : 0 < f 1) : envelope f 1 = 0 := by
  have hq : (f 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h1
  apply le_antisymm _ (envelope_nonneg _ (by decide) h1)
  apply Finset.sup'_le _ _
  intro x hx
  have hx' := Finset.mem_range.mp hx
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> simp [shape, h0, hq]

/-- Finite dyadic summation, retaining the nonnegative terminal envelope. -/
theorem sum_envelope (f : ℕ → ℕ) (mono : Monotone f) (subadd : ∀ a b, f (a+b) ≤ f a + f b)
    (h0 : f 0 = 0) (h1 : 0 < f 1) (J : ℕ) :
    (∑ j ∈ Finset.range J, envelope f (2^(j+1))) + envelope f (2^J) ≤
      2 * ∑ j ∈ Finset.range J, loss f (2^j) := by
  induction J with
  | zero => simp [envelope_one f h0 h1]
  | succ J ih =>
    have hp : 0 < (2:ℕ)^J := pow_pos (by decide) _
    have ht := envelope_double f mono subadd hp (lt_of_lt_of_le h1 (mono (by omega)))
    rw [← Nat.pow_succ'] at ht
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

end E142Dyadic

namespace E142Actual

/-- The upstream progression-free extremal function used by Erdős #142. -/
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

lemma pos {k n : ℕ} (hk : 3 ≤ k) (hn : 0 < n) : 0 < r k n := by
  have subset : ({1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_Icc.mpr ⟨by decide, hn⟩
  have free : E142Affine.E142NoAP k (· ∈ ({1} : Finset ℕ)) := by
    intro x d hd terms
    have p := terms 0 (by omega)
    have q := terms 1 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Finset.mem_singleton] at p q
    omega
  unfold r
  have h := E142Affine.le_max (by omega : 2 ≤ k) subset free
  simp only [Finset.card_singleton] at h
  omega

lemma half {k h n : ℕ} (hk : 3 ≤ k) (hhn : h ≤ 2*n) : r k h ≤ 2*r k n := by
  unfold r
  have h := E142Affine.max_mono hk hhn
  have s := E142Affine.subadd hk n n
  rw [← two_mul] at s
  omega

lemma abs_shape_le {k h m : ℕ} (hk : 3 ≤ k) (hh : 0 < h) (hm : m ≤ h) :
    |E142Dyadic.shape (r k) h m| ≤ E142Dyadic.envelope (r k) h :=
  E142Dyadic.abs_shape_le _ (E142Affine.subadd hk) hh (pos hk hh) hm

theorem sum_envelope {k : ℕ} (hk : 3 ≤ k) (J : ℕ) :
    (∑ j ∈ Finset.range J, E142Dyadic.envelope (r k) (2^(j+1))) +
      E142Dyadic.envelope (r k) (2^J) ≤
        2 * ∑ j ∈ Finset.range J, E142Dyadic.loss (r k) (2^j) :=
  E142Dyadic.sum_envelope _ (fun _ _ => E142Affine.max_mono hk) (E142Affine.subadd hk)
    (E142Affine.max_zero hk) (pos hk (by decide)) J

end E142Actual

namespace E142Partition
open Finset

def ap (a d m : ℕ) : Finset ℕ := (range m).image fun i => a + i*d
private def enc (d r i : ℕ) := r + i*d + 1
private def stop (N d r : ℕ) := if r < N then (N-1-r)/d + 1 else 0

private lemma enc_eq {d r s i j : ℕ} (hd : 0 < d) (hr : r < d) (hs : s < d) :
    enc d r i = enc d s j ↔ r = s ∧ i = j := by
  constructor
  · intro h
    have he : r+i*d=s+j*d := by simpa [enc] using h
    have he' := congrArg (· % d) he
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at he'
    subst s
    have hh : i*d=j*d := Nat.add_left_cancel he
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hd hh⟩
  · rintro ⟨rfl,rfl⟩; rfl

private lemma ap_enc {d r s t l j : ℕ} (hd : 0 < d) (hr : r < d) (hs : s < d) :
    enc d r j ∈ ap (enc d s t) d l ↔ r = s ∧ t ≤ j ∧ j < t + l := by
  simp only [ap, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    have he : enc d r j = enc d s (t+i) := by
      rw [←h]
      simp [enc, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    obtain ⟨hrs,hjt⟩ := (enc_eq hd hr hs).mp he
    exact ⟨hrs, by omega, by omega⟩
  · rintro ⟨rfl, hj, hl⟩
    refine ⟨j-t, by omega, ?_⟩
    have hh : t+(j-t)=j := by omega
    conv_rhs => rw [←hh]
    simp [enc, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma lt_stop {N d r i : ℕ} (hd : 0 < d) :
    i < stop N d r ↔ enc d r i ≤ N := by
  unfold stop enc
  split_ifs with h
  · have : i ≤ (N-1-r)/d ↔ i*d ≤ N-1-r := Nat.le_div_iff_mul_le hd
    omega
  · omega

private lemma encode_nat (x d : ℕ) (hx : 1 ≤ x) :
    x = enc d ((x-1)%d) ((x-1)/d) := by
  have h := Nat.mod_add_div (x-1) d
  unfold enc
  rw [Nat.mul_comm] at h
  omega

/-- The complement of one progression is a disjoint union of at most d+1
progressions, all with its original common difference. Empty pieces are allowed. -/
theorem partition {N a d m : ℕ} (hd : 0 < d) (ha : 1 ≤ a)
    (hQ : ap a d m ⊆ Finset.Icc 1 N) :
    ∃ b g : Fin (d+1) → ℕ,
      Finset.Icc 1 N = ap a d m ∪ Finset.univ.biUnion (fun j => ap (b j) d (g j)) ∧
      Disjoint (ap a d m) (Finset.univ.biUnion (fun j => ap (b j) d (g j))) ∧
      Pairwise (fun i j => Disjoint (ap (b i) d (g i)) (ap (b j) d (g j))) := by
  classical
  let s := (a-1)%d
  let k := (a-1)/d
  have hs : s<d := Nat.mod_lt _ hd
  have ae : a = enc d s k := encode_nat a d ha
  let row (j : Fin (d+1)) := if j.val=d then s else j.val
  let lo (j : Fin (d+1)) := if j.val=d then k+m else 0
  let hi (j : Fin (d+1)) := if j.val=s then min k (stop N d s) else stop N d (row j)
  let b (j : Fin (d+1)) := enc d (row j) (lo j)
  let g (j : Fin (d+1)) := hi j - lo j
  have row_lt (j : Fin (d+1)) : row j < d := by
    have := j.isLt
    dsimp [row]; split_ifs <;> omega
  have mem_piece (j : Fin (d+1)) {r t : ℕ} (hr : r < d) :
      enc d r t ∈ ap (b j) d (g j) ↔ r = row j ∧ lo j ≤ t ∧ t < hi j := by
    rw [ap_enc hd hr (row_lt j)]
    dsimp [g]
    omega
  have mem_main {r t : ℕ} (hr : r<d) :
      enc d r t ∈ ap a d m ↔ r=s ∧ k≤t ∧ t<k+m := by
    rw [ae, ap_enc hd hr hs]
  have in_interval {j : Fin (d+1)} {x : ℕ} (hx : x ∈ ap (b j) d (g j)) : x ∈ Finset.Icc 1 N := by
    obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp hx
    have xp : 1≤x := by rw [←hi']; dsimp [b,enc]; omega
    let r := (x-1)%d
    let t := (x-1)/d
    have xe : x=enc d r t := encode_nat x d xp
    rw [xe,mem_piece j (Nat.mod_lt _ hd)] at hx
    obtain ⟨hr,_,ht⟩ := hx
    have hh : hi j ≤ stop N d (row j) := by
      dsimp [hi,row]; split_ifs <;> simp_all
    change r = row j at hr
    have : t < stop N d r := by rw [hr]; omega
    exact Finset.mem_Icc.mpr ⟨xp, xe ▸ (lt_stop hd).mp this⟩
  refine ⟨b,g,?_,?_,?_⟩
  · ext x
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · intro hx
      obtain ⟨xp,xN⟩ := Finset.mem_Icc.mp hx
      let r := (x-1)%d
      let t := (x-1)/d
      have hr : r<d := Nat.mod_lt _ hd
      have xe : x=enc d r t := encode_nat x d xp
      rw [xe] at xN ⊢
      have ht := (lt_stop hd).mpr xN
      by_cases hrs : r=s
      · by_cases htk : t<k
        · right
          refine ⟨⟨r, by omega⟩, (mem_piece _ hr).mpr ?_⟩
          simp [row,lo,hi,hrs,Nat.ne_of_lt hs] at ht ⊢
          omega
        · by_cases htm : t<k+m
          · exact Or.inl ((mem_main hr).mpr ⟨hrs,by omega,htm⟩)
          · right
            refine ⟨⟨d, by omega⟩, (mem_piece _ hr).mpr ?_⟩
            simp [row,lo,hi,hrs, Nat.ne_of_gt hs] at ht ⊢
            omega
      · right
        refine ⟨⟨r, by omega⟩, (mem_piece _ hr).mpr ?_⟩
        simp [row,lo,hi,hrs,Nat.ne_of_lt hr,ht]
    · rintro (h | ⟨j,h⟩)
      · exact hQ h
      · exact in_interval h
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy
    have xp := (Finset.mem_Icc.mp (hQ hx)).1
    have xe := encode_nat x d xp
    rw [xe,mem_piece j (Nat.mod_lt _ hd)] at hj
    rw [xe,mem_main (Nat.mod_lt _ hd)] at hx
    dsimp [row,lo,hi] at hj
    split_ifs at hj <;> omega
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have xp := (Finset.mem_Icc.mp (in_interval hx)).1
    have xe := encode_nat x d xp
    rw [xe,mem_piece i (Nat.mod_lt _ hd)] at hx
    rw [xe,mem_piece j (Nat.mod_lt _ hd)] at hy
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp [row,lo,hi] at hx hy
    split_ifs at hx hy <;> omega

lemma ap_card (a d m : ℕ) (hd : 0 < d) : (ap a d m).card = m := by
  unfold ap
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)

/-- A partition with exact length and intersection-count identities. -/
theorem partition_counts {N a d m : ℕ} (hd : 0 < d) (ha : 1 ≤ a)
    (hQ : ap a d m ⊆ Finset.Icc 1 N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ∃ b g : Fin (d+1) → ℕ, (∑ i, g i) + m = N ∧
      A.card = (A ∩ ap a d m).card + ∑ i, (A ∩ ap (b i) d (g i)).card := by
  classical
  obtain ⟨b,g,hcover,hdis,hpair⟩ := partition hd ha hQ
  refine ⟨b,g,?_,?_⟩
  · have h := congrArg Finset.card hcover
    rw [Finset.card_union_of_disjoint hdis, Finset.card_biUnion (fun i _ j _ hij => hpair hij)] at h
    simp only [Nat.card_Icc, ap_card _ _ _ hd] at h
    omega
  · have h := congrArg (fun T => (A ∩ T).card) hcover
    simp only [Finset.inter_eq_left.mpr hA, Finset.inter_union_distrib_left] at h
    have hdis' := Disjoint.mono (Finset.inter_subset_right (s₁ := A))
      (Finset.inter_subset_right (s₁ := A)) hdis
    rw [Finset.card_union_of_disjoint hdis', Finset.inter_biUnion,
      Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hpair hij))] at h
    exact h


/-- When N ≤ m*d, the probe fills its residue class. Omitting that whole
class leaves only d−1 indexed progressions. -/
theorem partition_counts_sharp {N a d m : ℕ} (hd : 0 < d) (ha : 1 ≤ a)
    (hQ : ap a d m ⊆ Finset.Icc 1 N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hshort : N ≤ m*d) :
    ∃ b g : Fin (d-1) → ℕ, (∑ i, g i) + m = N ∧
      A.card = (A ∩ ap a d m).card + ∑ i, (A ∩ ap (b i) d (g i)).card := by
  classical
  by_cases hm : m = 0
  · subst m
    simp only [Nat.zero_mul, Nat.le_zero] at hshort
    subst N
    have he : A = ∅ := by simpa using hA
    exact ⟨fun _ => 1, fun _ => 0, by simp, by simp [he]⟩
  have hlast : a + (m-1)*d ∈ ap a d m :=
    Finset.mem_image.mpr ⟨m-1, Finset.mem_range.mpr (by omega), rfl⟩
  have hspan := (Finset.mem_Icc.mp (hQ hlast)).2
  have hmd : m*d = (m-1)*d+d := by
    conv_lhs => rw [show m = (m-1)+1 by omega]
    simp [Nat.add_mul]
  let s := a-1
  have hs : s < d := by dsimp [s]; omega
  have ae : a = enc d s 0 := by simp [enc,s]; omega
  let row (j : Fin (d-1)) := if j.val < s then j.val else j.val+1
  have hrlt (j : Fin (d-1)) : row j < d := by
    have := j.isLt
    dsimp [row]; split_ifs <;> omega
  have hrne (j : Fin (d-1)) : row j ≠ s := by dsimp [row]; split_ifs <;> omega
  have hrinj : Function.Injective row := by
    intro i j he
    apply Fin.ext
    dsimp [row] at he; split_ifs at he <;> omega
  have hrimage {r : ℕ} (hr : r < d) (hrs : r ≠ s) : ∃ j, row j = r := by
    by_cases h : r < s
    · exact ⟨⟨r, by omega⟩, by simp [row,h]⟩
    · refine ⟨⟨r-1, by omega⟩, ?_⟩
      dsimp [row]; split_ifs <;> omega
  let b (j : Fin (d-1)) := enc d (row j) 0
  let g (j : Fin (d-1)) := stop N d (row j)
  have hmemb (j : Fin (d-1)) {r t : ℕ} (hr : r < d) :
      enc d r t ∈ ap (b j) d (g j) ↔ r = row j ∧ t < stop N d (row j) := by
    simpa only [b, g, Nat.zero_le, true_and, Nat.zero_add] using ap_enc (t:=0) (l:=g j) (j:=t) hd hr (hrlt j)
  have hmain {r t : ℕ} (hr : r<d) : enc d r t ∈ ap a d m ↔ r=s ∧ t<m := by
    rw [ae, ap_enc hd hr hs]; simp
  have inp {j : Fin (d-1)} {x} (hx : x ∈ ap (b j) d (g j)) : x ∈ Finset.Icc 1 N := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hu := (lt_stop hd).mp (Finset.mem_range.mp hi)
    simpa [b,enc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (show 1 ≤ enc d (row j) i ∧ enc d (row j) i ≤ N from ⟨by dsimp [enc]; omega,hu⟩)
  have covers : Finset.Icc 1 N = ap a d m ∪ Finset.univ.biUnion (fun j => ap (b j) d (g j)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨xp,xN⟩ := Finset.mem_Icc.mp hx
      let r := (x-1)%d
      let t := (x-1)/d
      have hr : r<d := Nat.mod_lt _ hd
      have xe : x = enc d r t := encode_nat x d xp
      have xN' : enc d r t ≤ N := xe ▸ xN
      rw [xe]
      by_cases hrs : r=s
      · left
        apply (hmain hr).mpr
        refine ⟨hrs,?_⟩
        by_contra! bad
        have hh := Nat.mul_le_mul_right d bad
        dsimp [enc] at xN'
        omega
      · obtain ⟨j,hj⟩ := hrimage hr hrs
        exact Or.inr ⟨j,(hmemb j hr).mpr ⟨hj.symm, hj ▸ (lt_stop hd).mpr xN'⟩⟩
    · rintro (h | ⟨j,h⟩)
      · exact hQ h
      · exact inp h
  have hdj : Disjoint (ap a d m) (Finset.univ.biUnion (fun j => ap (b j) d (g j))) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy
    have xe := encode_nat x d (Finset.mem_Icc.mp (hQ hx)).1
    rw [xe,hmain (Nat.mod_lt _ hd)] at hx
    rw [xe,hmemb j (Nat.mod_lt _ hd)] at hj
    exact hrne j (hj.1.symm.trans hx.1)
  have hpair : Pairwise (fun i j => Disjoint (ap (b i) d (g i)) (ap (b j) d (g j))) := by
    intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have xe := encode_nat x d (Finset.mem_Icc.mp (inp hx)).1
    rw [xe,hmemb i (Nat.mod_lt _ hd)] at hx
    rw [xe,hmemb j (Nat.mod_lt _ hd)] at hy
    exact hij (hrinj (hx.1.symm.trans hy.1))
  refine ⟨b,g,?_,?_⟩
  · have h := congrArg Finset.card covers
    rw [Finset.card_union_of_disjoint hdj, Finset.card_biUnion (fun i _ j _ hij => hpair hij)] at h
    simp only [Nat.card_Icc, ap_card _ _ _ hd] at h
    omega
  · have h := congrArg (fun T => (A ∩ T).card) covers
    simp only [Finset.inter_eq_left.mpr hA, Finset.inter_union_distrib_left] at h
    have hdj' := Disjoint.mono (Finset.inter_subset_right (s₁ := A))
      (Finset.inter_subset_right (s₁ := A)) hdj
    rw [Finset.card_union_of_disjoint hdj', Finset.inter_biUnion,
      Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hpair hij))] at h
    exact h

end E142Partition

namespace E142Transfer

/-- The step and span of a progression force the geometric size bound used above. -/
theorem short_of_span {m d n : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (span : (m-1)*d < n) : m*(d+1) ≤ 2*n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd
  have he : 2+a-1 = a+1 := by omega
  rw [he] at span
  nlinarith [show (a+1)*(1+b)+1 ≤ n by omega]

end E142Transfer

namespace E142Transfer

private theorem normalized_sharp {x θ q v u c : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hq : 1 ≤ 2*q) (hu : 0 ≤ u) (hshape : |q-v| ≤ u)
    (hi : x*q ≤ θ*v+u) (ho : q ≤ x*q+(1-θ)*v+c*u)
    (coef : 2*(c+1-θ)*θ ≤ 4) : |x-θ|^2 ≤ 4*u := by
  obtain ⟨lo,up⟩ := abs_le.mp hshape
  by_cases h : θ ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have head : (x-θ)*q ≤ (1+θ)*u := by
      nlinarith only [hi, mul_nonneg hθ (show 0 ≤ q-v+u by linarith)]
    have small : x-θ ≤ 4*u := by
      nlinarith only [head, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*q-1 by linarith),
        mul_nonneg (sub_nonneg.mpr hθ') hu]
    nlinarith only [small, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-(x-θ) by linarith), hu]
  · have zpos : 0 ≤ θ-x := by linarith
    rw [abs_of_nonpos (by linarith : x-θ ≤ 0)]
    have tail : (θ-x)*q ≤ (c+1-θ)*u := by
      nlinarith only [ho, mul_nonneg (sub_nonneg.mpr hθ') (show 0 ≤ q-v+u by linarith)]
    have unscaled : θ-x ≤ 2*(c+1-θ)*u := by
      nlinarith only [tail, mul_nonneg zpos (show 0 ≤ 2*q-1 by linarith)]
    have s1 := mul_le_mul_of_nonneg_right unscaled hθ
    have s2 := mul_le_mul_of_nonneg_right coef hu
    nlinarith only [s1, s2, mul_nonneg zpos hx]

/-- The squared discrepancy is at most four times the normalized shape envelope.
Use up to `d+1` pieces when the probe length fraction is at most `1/d`.
A probe filling a residue class needs at most `d-1` complementary pieces. -/
theorem ap_discrepancy_sq_sharp (f : ℕ → ℕ) {h n m d t c : ℕ} (g : Fin c → ℕ) {u : ℚ}
    (hn : 0 < n) (hnH : n ≤ h) (hm : m ≤ n) (hR : 0 < f h)
    (half : f h ≤ 2 * f n) (hu : 0 ≤ u)
    (shape : ∀ x ≤ h, |(f x : ℚ)/(f h : ℚ) - (x : ℚ)/(h : ℚ)| ≤ u)
    (cells : (∑ i, g i) + m = n) (inside : t ≤ f m) (total : t ≤ f n)
    (outside : f n ≤ t + ∑ i, f (g i))
    (counts : (c ≤ d+1 ∧ m*d ≤ n) ∨ (c+1 ≤ d ∧ m*(d+1) ≤ 2*n)) :
    |(t : ℚ)/(f n : ℚ) - (m : ℚ)/(n : ℚ)|^2 ≤ 4*u := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hh' : (0:ℚ) < h := by exact_mod_cast (lt_of_lt_of_le hn hnH)
  have hR' : (0:ℚ) < f h := by exact_mod_cast hR
  have hf' : (0:ℚ) < f n := by exact_mod_cast (show 0 < f n by omega)
  have hmass (i : Fin c) : g i ≤ h := by
    have hi : g i ≤ ∑ j, g j := Finset.single_le_sum (fun j _ => Nat.zero_le (g j)) (Finset.mem_univ i)
    omega
  have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show (f (g i) : ℚ)/(f h) ≤ (g i : ℚ)/h+u from by
      linarith only [(abs_le.mp (shape (g i) (hmass i))).2])
  have hsum (a : Fin c → ℕ) (b : ℚ) :
      (∑ i, (a i : ℚ)/b) = ((∑ i, a i : ℕ) : ℚ)/b := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
  rw [Finset.sum_add_distrib, hsum, hsum] at up
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at up
  have hc : ((∑ j, g j : ℕ) : ℚ) + m = n := by exact_mod_cast cells
  have hfrac : ((m : ℚ)/n)*((n : ℚ)/h) = (m : ℚ)/h := by field_simp
  have hxfrac : ((t : ℚ)/(f n))*((f n : ℚ)/(f h)) = (t : ℚ)/(f h) := by field_simp
  apply normalized_sharp (q := (f n : ℚ)/(f h)) (v := (n : ℚ)/h) (c := (c : ℚ))
  · positivity
  · apply (div_le_iff₀ hf').mpr
    simpa using (show (t : ℚ) ≤ f n by exact_mod_cast total)
  · positivity
  · apply (div_le_iff₀ hn').mpr
    simpa using (show (m : ℚ) ≤ n by exact_mod_cast hm)
  · rw [← mul_div_assoc, le_div_iff₀ hR', one_mul]
    exact_mod_cast half
  · exact hu
  · exact shape n hnH
  · rw [hxfrac, hfrac]
    have hi' : (t : ℚ)/(f h) ≤ (f m : ℚ)/(f h) := div_le_div_of_nonneg_right
      (by exact_mod_cast inside) hR'.le
    linarith only [hi', (abs_le.mp (shape m (hm.trans hnH))).2]
  · rw [hxfrac, sub_mul, one_mul, hfrac]
    have ho : (f n : ℚ) ≤ t + ((∑ i, f (g i) : ℕ) : ℚ) := by exact_mod_cast outside
    have hol := div_le_div_of_nonneg_right ho hR'.le
    rw [add_div] at hol
    have split : ((∑ j, g j : ℕ) : ℚ) / h + (m : ℚ)/h = (n : ℚ)/h := by rw [← add_div, hc]
    linarith only [hol, up, split]
  · let θ : ℚ := (m:ℚ)/n
    change 2*((c:ℚ)+1-θ)*θ ≤ 4
    have hθ : 0 ≤ θ := by dsimp [θ]; positivity
    rcases counts with ⟨hcd,hprod⟩ | ⟨hcd,hprod⟩
    · have hcd' : (c:ℚ) ≤ (d:ℚ)+1 := by exact_mod_cast hcd
      have hprod' : θ*d ≤ 1 := by
        dsimp [θ]; rw [div_mul_eq_mul_div, div_le_iff₀ hn', one_mul]
        exact_mod_cast hprod
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcd') hθ, hprod', sq_nonneg (1-θ)]
    · have hcd' : (c:ℚ)+1 ≤ d := by exact_mod_cast hcd
      have hprod' : θ*((d:ℚ)+1) ≤ 2 := by
        dsimp [θ]; rw [div_mul_eq_mul_div, div_le_iff₀ hn']
        exact_mod_cast hprod
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcd') hθ, hprod', hθ, sq_nonneg θ]

end E142Transfer

namespace E142Event
open E142Partition E142Dyadic E142Actual

/-- Deviation between a progression's share of an extremizer and its share of the interval. -/
def discrepancy (A : Finset ℕ) (n a d m : ℕ) : ℚ :=
  |((A ∩ ap a d m).card : ℚ) / A.card - (m : ℚ) / n|

private lemma bounded_probe {k h n a d m : ℕ} (hk : 3 ≤ k) (hn : 0 < n)
    (hnh : n ≤ h) (hhn : h ≤ 2*n) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hmax : A.card = r k n)
    (ha : 1 ≤ a) (hd : 0 < d) (hQ : ap a d m ⊆ Finset.Icc 1 n)
    (short : m*(d+1) ≤ 2*n) : (discrepancy A n a d m)^2 ≤ (4 : ℚ)*envelope (r k) h := by
  have exists_partition : ∃ c : ℕ, ∃ b g : Fin c → ℕ,
      ((c ≤ d+1 ∧ m*d ≤ n) ∨ (c+1 ≤ d ∧ m*(d+1) ≤ 2*n)) ∧
      (∑ i, g i) + m = n ∧
      A.card = (A ∩ ap a d m).card + ∑ i, (A ∩ ap (b i) d (g i)).card := by
    by_cases h : m*d ≤ n
    · obtain ⟨b,g,hg,hA'⟩ := partition_counts hd ha hQ hA
      exact ⟨d+1,b,g,Or.inl ⟨le_rfl,h⟩,hg,hA'⟩
    · obtain ⟨b,g,hg,hA'⟩ := partition_counts_sharp hd ha hQ hA (by omega : n ≤ m*d)
      exact ⟨d-1,b,g,Or.inr ⟨by omega,short⟩,hg,hA'⟩
  obtain ⟨c,b,g,hc,hlen,hcount⟩ := exists_partition
  have hm : m ≤ n := by omega
  have hh : 0 < h := by omega
  have hi := E142Affine.card_inter_le (by omega : 2 ≤ k) hfree a d m hd
  have cap := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := ap a d m))
  have ho : r k n ≤ (A ∩ ap a d m).card + ∑ i, r k (g i) := by
    rw [← hmax, hcount]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
      E142Affine.card_inter_le (by omega : 2 ≤ k) hfree (b i) d (g i) hd) _
  unfold discrepancy
  rw [hmax]
  exact E142Transfer.ap_discrepancy_sq_sharp (d := d) (r k) g hn hnh hm (pos hk hh) (half hk hhn)
    (envelope_nonneg _ hh (pos hk hh)) (fun _ hx => E142Actual.abs_shape_le hk hh hx)
    hlen hi (hmax ▸ cap) ho hc

/-- Every arithmetic progression in the interval obeys a common discrepancy bound. -/
theorem all_progressions {k h n a d m : ℕ} (hk : 3 ≤ k) (hn : 0 < n)
    (hnh : n ≤ h) (hhn : h ≤ 2*n) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hmax : A.card = r k n)
    (hd : 0 < d) (hQ : ap a d m ⊆ Finset.Icc 1 n) :
    (discrepancy A n a d m)^2 ≤ (4 : ℚ)*envelope (r k) h := by
  cases m with
  | zero =>
    simp only [discrepancy, ap, Finset.range_zero, Finset.image_empty, Finset.inter_empty,
      Finset.card_empty, Nat.cast_zero, zero_div, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_nonneg (by norm_num) (envelope_nonneg _ (by omega) (pos hk (by omega)))
  | succ m =>
    have ha : 1 ≤ a := (Finset.mem_Icc.mp (hQ (Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (by omega), by simp⟩))).1
    cases m with
    | zero =>
      have eqA : ap a d 1 = ap a 1 1 := by simp [ap, Finset.range_one]
      simpa only [discrepancy, eqA] using
        bounded_probe hk hn hnh hhn A hA hfree hmax ha (by decide : 0 < 1)
          (eqA ▸ hQ) (by omega : 1*(1+1) ≤ 2*n)
    | succ m =>
      have hlast : a + (m+1)*d ≤ n := (Finset.mem_Icc.mp (hQ (Finset.mem_image.mpr
        ⟨m+1,Finset.mem_range.mpr (by omega),rfl⟩))).2
      exact bounded_probe hk hn hnh hhn A hA hfree hmax ha hd hQ
        (E142Transfer.short_of_span (by omega) hd (by simpa using (show (m+1)*d < n by omega)))

/-- An arbitrary choice of extremizer and test progression at every dyadic scale. -/
structure Sample (k j : ℕ) where
  n : ℕ
  extremizer : Finset ℕ
  start : ℕ
  step : ℕ
  length : ℕ
  lower : 2^j ≤ n
  upper : n ≤ 2^(j+1)
  subset : extremizer ⊆ Finset.Icc 1 n
  free : (extremizer : Set ℕ).IsAPOfLengthFree k
  maximum : extremizer.card = r k n
  step_pos : 0 < step
  contained : ap start step length ⊆ Finset.Icc 1 n

def Sample.error {k j : ℕ} (s : Sample k j) : ℚ := discrepancy s.extremizer s.n s.start s.step s.length

/-- Finite simultaneous estimate. The samples may be chosen to maximize discrepancy. -/
theorem sum_squared {k : ℕ} (hk : 3 ≤ k) (J : ℕ) (s : ∀ j, Sample k j) :
    (∑ j ∈ Finset.range J, (s j).error^2) ≤ 8 * ∑ j ∈ Finset.range J, loss (r k) (2^j) := by
  have single (j : ℕ) : (s j).error^2 ≤ (4:ℚ)*envelope (r k) (2^(j+1)) := by
    let z := s j
    have hp : 0 < (2:ℕ)^j := pow_pos (by decide) _
    have lo := z.lower
    have hh : 2^(j+1) ≤ 2*z.n := by rw [pow_succ]; omega
    exact all_progressions hk (by omega : 0 < z.n) z.upper hh z.extremizer z.subset z.free
      z.maximum z.step_pos z.contained
  have tall := Finset.sum_le_sum (s := Finset.range J) (fun j _ => single j)
  rw [← Finset.mul_sum] at tall
  have hsum := E142Actual.sum_envelope hk J
  have hp : 0 < (2:ℕ)^J := pow_pos (by decide) _
  have he := envelope_nonneg (r k) hp (pos hk hp)
  linarith

end E142Event

namespace E142Event
open E142Partition E142Dyadic E142Actual

theorem sample_nonempty {k : ℕ} (hk : 3 ≤ k) (j : ℕ) : Nonempty (Sample k j) := by
  obtain ⟨A,ha,hf,hc⟩ := E142Affine.exists_extremizer (by omega : 2 ≤ k) (2^j)
  exact ⟨⟨2^j, A, 1, 1, 0, le_rfl, by rw [pow_succ]; omega, ha, hf, hc,
    by decide, by simp [ap]⟩⟩

end E142Event

namespace E142Actual

/-- Every 3-AP-free set in `[1,n]` is admissible for every `r_k(n)` with `3 ≤ k`. -/
theorem roth_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : rothNumberNat n ≤ r k n := by
  obtain ⟨A, hA, size, free⟩ := addRothNumber_spec (Finset.Ico 1 (n+1))
  rw [addRothNumber_Ico, Nat.add_sub_cancel] at size
  rw [← size]
  apply E142Affine.le_max (by omega : 2 ≤ k)
  · intro m hm
    have h := Finset.mem_Ico.mp (hA hm)
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  · intro x d hd points
    have ha : x ∈ A := by simpa using points 0 (by omega)
    have hb : x+d ∈ A := by simpa using points 1 (by omega)
    have hc : x+2*d ∈ A := points 2 (by omega)
    have eq := free ha hb hc (by omega)
    omega

end E142Actual

namespace E142LogLoss

/-- Every relative loss at doubling is bounded by its contribution to the log-density drop. -/
theorem sum_loss_le (f : ℕ → ℕ) (hone : f 1 = 1) (hpos : ∀ n, 0 < n → 0 < f n) (J : ℕ) :
    ((∑ j ∈ Finset.range J, E142Dyadic.loss f (2^j) : ℚ) : ℝ) ≤
      Real.log (2^J / (f (2^J) : ℝ)) := by
  induction J with
  | zero => simp [hone]
  | succ j ih =>
    let u : ℝ := f (2^j)
    let v : ℝ := f (2 * 2^j)
    have hu : 0 < u := by dsimp [u]; exact_mod_cast hpos _ (pow_pos (by decide : 0 < 2) j)
    have hv : 0 < v := by dsimp [v]; exact_mod_cast hpos _ (Nat.mul_pos (by decide) (pow_pos (by decide : 0 < 2) j))
    have hp : 0 < (2:ℝ)^j := pow_pos (by norm_num) _
    have hstep : ((E142Dyadic.loss f (2^j) : ℚ) : ℝ) ≤ Real.log (2*u/v) := by
      have z := Real.one_sub_inv_le_log_of_pos (div_pos (mul_pos (by norm_num : 0 < (2:ℝ)) hu) hv)
      simpa [E142Dyadic.loss, u, v] using z
    rw [Finset.sum_range_succ, Rat.cast_add]
    apply (add_le_add ih hstep).trans_eq
    change Real.log (2^j/u) + Real.log (2*u/v) = _
    rw [← Real.log_mul (div_pos hp hu).ne' (div_pos (mul_pos (by norm_num) hu) hv).ne']
    congr 1
    rw [show (2:ℕ)^(j+1) = 2 * 2^j by rw [pow_succ, Nat.mul_comm], pow_succ]
    change (2:ℝ)^j / u * (2 * u / v) = 2^j * 2 / v
    field_simp

theorem max_one {k : ℕ} (hk : 3 ≤ k) : E142Actual.r k 1 = 1 := by
  obtain ⟨A,ha,_,hcard⟩ := E142Affine.extremizer hk 1
  have h := Finset.card_le_card ha
  rw [Nat.card_Icc] at h
  change A.card = E142Actual.r k 1 at hcard
  have hp := E142Actual.pos hk (by decide : 0 < 1)
  omega

theorem extremal_sum_loss_le {k : ℕ} (hk : 3 ≤ k) (J : ℕ) :
    ((∑ j ∈ Finset.range J, E142Dyadic.loss (E142Actual.r k) (2^j) : ℚ) : ℝ) ≤
      Real.log (2^J / (E142Actual.r k (2^J) : ℝ)) :=
  sum_loss_le _ (max_one hk) (fun _ hn => E142Actual.pos hk hn) J

/-- Explicit endpoint estimate from the finite Behrend inequality at the chosen length. -/
theorem endpoint_le_of_lower_bound (J : ℕ) (R : ℝ) (hR : 0 < R)
    (hlower : (2:ℝ)^J * Real.exp (-4 * Real.sqrt (Real.log ((2:ℝ)^J))) ≤ R) :
    Real.log ((2:ℝ)^J/R) ≤ 4 * Real.sqrt (J * Real.log 2) := by
  have hp : 0 < (2:ℝ)^J := pow_pos (by norm_num) _
  have hl := Real.log_le_log (mul_pos hp (Real.exp_pos _)) hlower
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hl
  rw [Real.log_div hp.ne' hR.ne', Real.log_pow]
  linarith

end E142LogLoss

namespace E142LogLoss

/-- Explicit logarithmic endpoint estimate for the actual extremal function. -/
theorem extremal_endpoint_sqrt {k : ℕ} (hk : 3 ≤ k) (J : ℕ) :
    Real.log ((2:ℝ)^J/(E142Actual.r k (2^J):ℝ)) ≤ 4 * Real.sqrt (J * Real.log 2) := by
  have hN : 0 < (2:ℕ)^J := pow_pos (by decide) _
  apply endpoint_le_of_lower_bound J _ (by exact_mod_cast E142Actual.pos hk hN)
  have hB := Behrend.roth_lower_bound (N := 2^J)
  have hr : (rothNumberNat (2^J) : ℝ) ≤ E142Actual.r k (2^J) := by
    exact_mod_cast E142Actual.roth_le hk (2^J)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB.trans hr

end E142LogLoss

namespace E142Event
open E142Actual

/-- Any choices of extremizers and test progressions, one at each dyadic scale,
    have total squared discrepancy bounded by the terminal log-density loss. -/
theorem sum_squared_log {k : ℕ} (hk : 3 ≤ k) (J : ℕ) (s : ∀ j, Sample k j) :
    (∑ j ∈ Finset.range J, ((s j).error : ℝ)^2) ≤
      8 * Real.log ((2:ℝ)^J / (r k (2^J) : ℝ)) := by
  have hq := sum_squared hk J s
  have h := E142LogLoss.extremal_sum_loss_le hk J
  calc
    _ ≤ (8:ℝ) * ((∑ j ∈ Finset.range J, E142Dyadic.loss (r k) (2^j) : ℚ) : ℝ) := by
      exact_mod_cast hq
    _ ≤ _ := by linarith

/-- Uniform in k: even choosing the worst progression and extremizer at each
    dyadic scale, the sum of squared discrepancies grows at most as √J. -/
theorem sum_squared_sqrt {k : ℕ} (hk : 3 ≤ k) (J : ℕ) (s : ∀ j, Sample k j) :
    (∑ j ∈ Finset.range J, ((s j).error : ℝ)^2) ≤ 32 * Real.sqrt (J * Real.log 2) := by
  linarith [sum_squared_log hk J s, E142LogLoss.extremal_endpoint_sqrt hk J]

/-- An exceptional scale admits at least one extremizer and one progression
    whose discrepancy reaches the given real threshold. -/
noncomputable def badScales (k J : ℕ) (ε : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range J).filter (fun j => ∃ s : Sample k j, ε ≤ (s.error : ℝ))

/-- Count all exceptional scales, allowing a different interval length,
    extremizer, and progression at each scale. -/
theorem bad_scales_sqrt {k : ℕ} (hk : 3 ≤ k) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ((badScales k J ε).card : ℝ) * ε^2 ≤ 32 * Real.sqrt (J * Real.log 2) := by
  classical
  let B := badScales k J ε
  have hw (j : ℕ) : ∃ s : Sample k j, j ∈ B → ε ≤ (s.error : ℝ) := by
    by_cases hj : j ∈ B
    · obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨(sample_nonempty hk j).some, fun h => (hj h).elim⟩
  choose s hs using hw
  calc
    _ = ∑ j ∈ B, ε^2 := by simp [B]
    _ ≤ ∑ j ∈ B, ((s j).error : ℝ)^2 := Finset.sum_le_sum fun j hj =>
      pow_le_pow_left₀ he.le (hs j hj) 2
    _ ≤ ∑ j ∈ Finset.range J, ((s j).error : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_squared_sqrt hk J s

end E142Event
