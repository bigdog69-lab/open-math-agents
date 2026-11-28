import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first failure of the block bound for progression-free sets

`Threshold.initial_exact` and `Threshold.first_failure` give the exact threshold for
all k ≥ 2. `Threshold.prime_exact_iff` classifies agreement at all lengths for every
prime k. `Initial.even_recovery` and `Initial.even_next` describe the next range for
even k. All statements use the pinned `Set.IsAPOfLengthFree.maxCard`.

The numerical thresholds follow from known results of Landman, Robertson and Culver
(2005) and Maran, Reddy, Sharma and Tripathi (2018). See the companion note for exact
references. Formalized with Codex for @bigdog69-lab, Left to Solve, 28 November 2026.
The extremal-set preliminaries are adapted from our earlier AP discrepancy file.
Run `lake env lean BlockThresholds.lean` in formal-conjectures at revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Erdos142Finite

namespace Affine

def E142NoAP (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x d : ℕ, 0 < d → (∀ i, i < k → P (x + i*d)) → False

theorem free_iff {k : ℕ} (hk : 2 ≤ k) (A : Finset ℕ) :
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

end Affine

namespace Actual
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard
end Actual


namespace Slice

/-- The positive-step formulation of progression-freeness for a finite set. -/
theorem noAP_of_free {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree k) : Affine.E142NoAP k (· ∈ A) :=
  (Affine.free_iff hk A).mp hf

theorem unit_hole {k : ℕ} {A : Finset ℕ} (hf : Affine.E142NoAP k (· ∈ A))
    (a : ℕ) : ∃ i < k, a+i ∉ A := by
  by_contra! h
  apply hf a 1 (by decide)
  simpa using h

/-- Disjoint consecutive blocks of length k each contain an omitted point. -/
theorem interval_holes_of_unit {k : ℕ} (_hk : 2 ≤ k) {A : Finset ℕ}
    (hf : ∀ a : ℕ, ∃ i < k, a+i ∉ A) (a n : ℕ) :
    n / k ≤ ((Finset.Ioc a (a+n)) \ A).card := by
  classical
  have witness (j : ℕ) : ∃ i < k, a + j*k + 1 + i ∉ A := hf (a+j*k+1)
  choose t ht hm using witness
  let f := fun j => a + j*k + 1 + t j
  have ordered {i j : ℕ} (hij : i < j) : f i < f j := by
    have h := Nat.mul_le_mul_right k (show i+1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp [f]
    have := ht i
    omega
  rw [← Finset.card_range (n/k)]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have h := Nat.mul_le_mul_right k (show j+1 ≤ n/k by omega)
    have h' := Nat.div_mul_le_self n k
    rw [Nat.add_mul, Nat.one_mul] at h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨by dsimp [f]; omega,
      by dsimp [f]; have := ht j; omega⟩, hm j⟩
  · intro i _ j _ he
    rcases lt_trichotomy i j with hl|heq|hg
    · exact ((ordered hl).ne he).elim
    · exact heq
    · exact ((ordered hg).ne he.symm).elim

theorem interval_holes {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hf : Affine.E142NoAP k (· ∈ A)) (a n : ℕ) :
    n / k ≤ ((Finset.Ioc a (a+n)) \ A).card :=
  interval_holes_of_unit hk (unit_hole hf) a n

/-- The upper bound coming from the disjoint unit-step progressions. -/
theorem block_upper {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Set.IsAPOfLengthFree.maxCard k n ≤ n - n/k := by
  obtain ⟨A,hA,hF,hc⟩ := Affine.exists_extremizer hk n
  have h := interval_holes hk (noAP_of_free hk hF) 0 n
  have he : Finset.Ioc 0 (0+n) = Finset.Icc 1 n := by ext; simp [Nat.succ_le_iff]
  rw [he] at h
  have hh := Finset.card_sdiff_add_card_eq_card hA
  rw [Nat.card_Icc] at hh
  omega

/-- When x is omitted, independently count the disjoint blocks on either side. -/
theorem count_at_hole_of_unit {k n x : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (hA : A ⊆ Finset.Icc 1 n) (hf : ∀ a : ℕ, ∃ i < k, a+i ∉ A)
    (hx : x ∈ Finset.Icc 1 n) (hole : x ∉ A) :
    A.card + 1 + ((x-1)/k) + ((n-x)/k) ≤ n := by
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hxn := (Finset.mem_Icc.mp hx).2
  let L := Finset.Ioc 0 (0+(x-1)) \ A
  let R := Finset.Ioc x (x+(n-x)) \ A
  have hL : (x-1)/k ≤ L.card := interval_holes_of_unit hk hf 0 (x-1)
  have hR : (n-x)/k ≤ R.card := interval_holes_of_unit hk hf x (n-x)
  have bounds {y : ℕ} (hy : y ∈ L) : 1 ≤ y ∧ y < x := by
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hy).1
    omega
  have bounds' {y : ℕ} (hy : y ∈ R) : x < y ∧ y ≤ n := by
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hy).1
    omega
  have d : Disjoint L R :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (bounds h₁).2.not_gt (bounds' h₂).1
  have xout : x ∉ L ∪ R := by
    intro h
    rcases Finset.mem_union.mp h with hl|hr
    · exact (lt_irrefl _) (bounds hl).2
    · exact (lt_irrefl _) (bounds' hr).1
  have sub : insert x (L ∪ R) ⊆ Finset.Icc 1 n \ A := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact Finset.mem_sdiff.mpr ⟨hx,hole⟩
    rcases Finset.mem_union.mp h with hl|hr
    · obtain ⟨y1,yx⟩ := bounds hl
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨y1,by omega⟩, (Finset.mem_sdiff.mp hl).2⟩
    · obtain ⟨xy,yn⟩ := bounds' hr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,yn⟩, (Finset.mem_sdiff.mp hr).2⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem xout, Finset.card_union_of_disjoint d] at h
  have hs := Finset.card_sdiff_add_card_eq_card hA
  rw [Nat.card_Icc] at hs
  omega

theorem count_at_hole {k n x : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (hA : A ⊆ Finset.Icc 1 n) (hf : Affine.E142NoAP k (· ∈ A))
    (hx : x ∈ Finset.Icc 1 n) (hole : x ∉ A) :
    A.card + 1 + ((x-1)/k) + ((n-x)/k) ≤ n :=
  count_at_hole_of_unit hk hA (unit_hole hf) hx hole

end Slice

namespace Initial

/-- In a coprime-step progression of length k, some entry is a multiple of k. -/
theorem hits_multiple {k d : ℕ} (hk : 0 < k) (hcop : d.Coprime k) (x : ℕ) :
    ∃ i < k, k ∣ x + i*d := by
  let : NeZero k := ⟨by omega⟩
  let z : ZMod k := -(x : ZMod k) * (d : ZMod k)⁻¹
  refine ⟨z.val, z.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [z]
  rw [mul_assoc, mul_comm ((d : ZMod k)⁻¹), ZMod.coe_mul_inv_eq_one d hcop]
  simp

/-- Deleting multiples of k suffices while every feasible progression has
positive step less than the smallest prime divisor of k. -/
theorem closed_form_lower {k N : ℕ} (hk : 2 ≤ k) (bound : N ≤ (k-1) * k.minFac) :
    N - N/k ≤ Set.IsAPOfLengthFree.maxCard k N := by
  let I := Finset.Ioc 0 N
  let A := I.filter (fun y => ¬ k ∣ y)
  have hsub : A ⊆ Finset.Icc 1 N := by
    intro y hy
    exact Finset.mem_Icc.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1)
  have hfree : Affine.E142NoAP k (· ∈ A) := by
    intro x d hd hp
    have hx := (Finset.mem_Icc.mp (hsub (hp 0 (by omega)))).1
    simp only [Nat.zero_mul, Nat.add_zero] at hx
    have last := (Finset.mem_Icc.mp (hsub (hp (k-1) (by omega)))).2
    have hsmall : d < k.minFac := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left (k-1) h
      omega
    obtain ⟨i,hi,hmul⟩ := hits_multiple (by omega : 0 < k)
      (Nat.coprime_of_lt_minFac hd.ne' hsmall).symm x
    exact (Finset.mem_filter.mp (hp i hi)).2 hmul
  have hcount := Finset.card_filter_add_card_filter_not (s := I) (fun y => k ∣ y)
  change ((Finset.Ioc 0 N).filter (fun y => k ∣ y)).card + A.card = (Finset.Ioc 0 N).card at hcount
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at hcount
  have result := Affine.le_max hk hsub hfree
  omega

end Initial

namespace Critical

/-- Removing the point `1+i*p` splits the interval into two sides whose
numbers of disjoint length-`k` blocks add to exactly `p-1`. -/
theorem floor_split {k p i : ℕ}
    (hp : 0 < p) (hd : p ∣ k) (hi : i < k) :
    (i*p)/k + ((k-1-i)*p)/k = p-1 := by
  obtain ⟨s, rfl⟩ := hd
  have hsi : i < s*p := by simpa [Nat.mul_comm] using hi
  have hs : 0 < s := by by_contra! hz; simp_all
  rw [Nat.mul_comm p s, Nat.mul_div_mul_right _ _ hp, Nat.mul_div_mul_right _ _ hp]
  rw [Nat.sub_sub, Nat.add_comm 1 i, Nat.mul_sub_div i s p hsi]
  have hdiv : i/s < p := (Nat.div_lt_iff_lt_mul hs).2 hi
  omega

/-- If `p ∣ k`, the single step-`p` progression forces an additional
omission beyond the `p-1` disjoint unit-step blocks. -/
theorem critical_upper {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p) (hd : p ∣ k) :
    Set.IsAPOfLengthFree.maxCard k (p*(k-1)+1) + p ≤ p*(k-1)+1 := by
  obtain ⟨A, hA, hfree, hcard⟩ := Affine.exists_extremizer hk (p*(k-1)+1)
  have hf := Slice.noAP_of_free hk hfree
  obtain ⟨i, hi, hole⟩ : ∃ i < k, 1+i*p ∉ A := by
    by_contra! h
    exact hf 1 p hp h
  have himul : i*p ≤ (k-1)*p := Nat.mul_le_mul_right p (by omega)
  have hx : 1+i*p ∈ Finset.Icc 1 (p*(k-1)+1) := by
    rw [Nat.mul_comm p (k-1)]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcount := Slice.count_at_hole hk hA hf hx hole
  have hleft : 1+i*p-1=i*p := by omega
  have hright : p*(k-1)+1-(1+i*p) = (k-1-i)*p := by
    rw [Nat.mul_comm p (k-1), Nat.mul_sub_right_distrib (k-1) i p]
    omega
  rw [hleft, hright, hcard] at hcount
  have hsplit := floor_split hp hd hi
  omega

end Critical

namespace Slice

open Actual

/-- An extremizer at one length is still admissible at any larger length. -/
theorem mono_length {k n m : ℕ} (hk : 2 ≤ k) (hnm : n ≤ m) : r k n ≤ r k m := by
  obtain ⟨A, ha, hf, hc⟩ := Affine.exists_extremizer hk n
  unfold r
  rw [← hc]
  apply Affine.le_max hk _ ((Affine.free_iff hk A).mp hf)
  exact ha.trans (Finset.Icc_subset_Icc_right hnm)

/-- Both lengths adjacent to the first failure contain exactly `p - 1` full `k`-blocks. -/
theorem boundary_quotients {k p : ℕ} (hp : 2 ≤ p) (hpk : p ≤ k) :
    p * (k-1) / k = p-1 ∧ (p * (k-1) + 1) / k = p-1 := by
  have hp' : p-1+1 = p := by omega
  have hk' : k-1+1 = k := by omega
  have hl : (p-1)*k+k = p*k := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hp']
  have hr : p*(k-1)+p = p*k := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hk']
  constructor <;> apply Nat.div_eq_of_lt_le <;> (try rw [hp']) <;> omega

/-- The preceding extremizer witnesses the sharp lower bound at the boundary. -/
theorem endpoint_lower {k p : ℕ} (hp : 2 ≤ p) (hpk : p ≤ k)
    (hinit : r k (p*(k-1)) = p*(k-1) - p*(k-1)/k) :
    p*(k-1)+1-p ≤ r k (p*(k-1)+1) := by
  have hm := mono_length (k := k) (by omega : 2 ≤ k) (Nat.le_succ (p*(k-1)))
  change r k (p*(k-1)) ≤ r k (p*(k-1)+1) at hm
  rw [hinit, (boundary_quotients hp hpk).1] at hm
  omega

/-- At the first failed block bound, the extremal function stays constant. -/
theorem endpoint_plateau {k p : ℕ} (hp : 2 ≤ p) (hpk : p ≤ k)
    (hinit : r k (p*(k-1)) = p*(k-1) - p*(k-1)/k)
    (hupper : r k (p*(k-1)+1) ≤ p*(k-1)+1-p) :
    r k (p*(k-1)+1) = r k (p*(k-1)) ∧
      r k (p*(k-1)+1) = p*(k-1)+1-p := by
  have heq := Nat.le_antisymm hupper (endpoint_lower hp hpk hinit)
  rw [hinit, (boundary_quotients hp hpk).1]
  omega

end Slice

namespace Slice

/-- Splitting immediately after u preserves the number of full k-blocks
when the removed point lies in the residual part modulo k. -/
private theorem floor_split_no_carry {k n u : ℕ} (hk : 0 < k) (hu : u < n)
    (hr : u % k < n % k) :
    u/k + (n-(u+1))/k = n/k := by
  have huq : u/k ≤ n/k := Nat.div_le_div_right (by omega)
  have h₁ := Nat.div_add_mod n k
  have h₂ := Nat.div_add_mod u k
  have hrn := Nat.mod_lt n hk
  have hrewrite : (n/k-u/k)*k = k*(n/k) - k*(u/k) := by
    rw [Nat.mul_comm, Nat.mul_sub]
  have he : (n-(u+1))/k = n/k-u/k := by
    apply Nat.div_eq_of_lt_le
    · rw [hrewrite]
      omega
    · rw [Nat.add_mul, Nat.one_mul, hrewrite]
      omega
  omega

/-- If a divisor d of k supports a k-term progression in [1,n], and the
terminal partial block has length greater than k-d, that progression forces
one more omission than the disjoint unit-step blocks alone require. -/
theorem divisor_obstruction {k d n : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hdvd : d ∣ k) (hspan : 1+(k-1)*d ≤ n) (htail : k-d < n%k) :
    Set.IsAPOfLengthFree.maxCard k n + n/k + 1 ≤ n := by
  obtain ⟨A, hA, hfree, hcard⟩ := Affine.exists_extremizer hk n
  have hf := noAP_of_free hk hfree
  obtain ⟨i, hi, hole⟩ : ∃ i < k, 1+i*d ∉ A := by
    by_contra! h
    exact hf 1 d hd h
  have hu : i*d < n := by
    have := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    omega
  have hx : 1+i*d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcount := count_at_hole hk hA hf hx hole
  have hrem : d ∣ (i*d)%k := (Nat.dvd_mod_iff hdvd).2 (dvd_mul_left d i)
  have hmod := Nat.mod_lt (i*d) (show 0 < k by omega)
  have hgap : d ≤ k - (i*d)%k := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdvd hrem)
  have hs := floor_split_no_carry (by omega : 0 < k) hu (by omega : (i*d)%k < n%k)
  rw [hcard] at hcount
  have hl : 1+i*d-1 = i*d := by omega
  rw [hl, Nat.add_comm 1 (i*d)] at hcount
  omega

/-- Once a step-k progression fits, the unit-block bound is strict
at every length which is not a multiple of k. -/
theorem obstruction_at_nonmultiple {k n : ℕ} (hk : 2 ≤ k)
    (hspan : 1+(k-1)*k ≤ n) (hn : ¬ k ∣ n) :
    Set.IsAPOfLengthFree.maxCard k n + n/k + 1 ≤ n := by
  apply divisor_obstruction hk (d := k) (by omega) (dvd_refl k) hspan
  have h : n%k ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  omega

end Slice

namespace Critical

private theorem interval_cap {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (a m : ℕ) :
    (A ∩ Finset.Ioc a (a+m)).card ≤ Set.IsAPOfLengthFree.maxCard k m := by
  have H := Affine.card_inter_le hk hf (a+1) 1 m (by decide)
  have hI : ((Finset.range m).image (fun i => a+1+i*1)) = Finset.Ioc a (a+m) := by
    ext x
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      have h := Finset.mem_range.mp hi
      simp only [Nat.mul_one, Finset.mem_Ioc]
      omega
    · intro h
      obtain ⟨ax,xm⟩ := Finset.mem_Ioc.mp h
      exact Finset.mem_image.mpr ⟨x-(a+1), Finset.mem_range.mpr (by omega), by simp; omega⟩
  rwa [hI] at H

private theorem split_interval {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (a+b) ≤
      Set.IsAPOfLengthFree.maxCard k a + Set.IsAPOfLengthFree.maxCard k b := by
  obtain ⟨A,ha,hf,hc⟩ := Affine.exists_extremizer hk (a+b)
  let L := A ∩ Finset.Ioc 0 a
  let R := A ∩ Finset.Ioc a (a+b)
  have he : A = L ∪ R := by
    ext x
    simp only [L,R,Finset.mem_union,Finset.mem_inter,Finset.mem_Ioc]
    constructor
    · intro h
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (ha h)
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨h, by omega, hxa⟩
      · exact Or.inr ⟨h, by omega, hi⟩
    · rintro (h|h) <;> exact h.1
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun x hx hx' =>
    (Finset.mem_Ioc.mp (Finset.mem_inter.mp hx').2).1.not_ge
      (Finset.mem_Ioc.mp (Finset.mem_inter.mp hx).2).2
  rw [← hc, he, Finset.card_union_of_disjoint hdis]
  exact Nat.add_le_add (by simpa [L] using interval_cap hk hf 0 a) (interval_cap hk hf a b)

/-- Repeat a finite interval bound, retaining the unit-step bound on the remainder. -/
theorem tile_loss {k L p : ℕ} (hk : 2 ≤ k)
    (tile : Set.IsAPOfLengthFree.maxCard k L + p ≤ L) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N + (N/L)*p + (N%L)/k ≤ N := by
  have all (q t : ℕ) :
      Set.IsAPOfLengthFree.maxCard k (t+q*L) + q*p + t/k ≤ t+q*L := by
    induction q with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      have h := Slice.block_upper hk t
      have h' := Nat.div_le_self t k
      omega
    | succ q ih =>
      simp only [Nat.succ_mul, ← Nat.add_assoc]
      have h := split_interval hk (t+q*L) L
      omega
  have h := all (N/L) (N%L)
  have he : N%L + (N/L)*L = N := by simpa only [Nat.mul_comm L] using Nat.mod_add_div N L
  simpa only [he] using h

/-- Each full critical segment of length `L=p*(k-1)+1` forces `p` holes. -/
theorem tiled_upper {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p) (hd : p ∣ k) (N : ℕ) :
    let L := p*(k-1)+1
    Set.IsAPOfLengthFree.maxCard k N + (N/L)*p + (N%L)/k ≤ N :=
  tile_loss hk (critical_upper hk hp hd) N

end Critical

namespace Grid

/-- A strictly decreasing permutation of a finite interval reverses its order. -/
theorem index_sum {k : ℕ} {t : Fin k → Fin k} (ht : StrictAnti t) (i : Fin k) :
    (t i : ℕ) + (i : ℕ) = k-1 := by
  have he : StrictMono (Fin.rev ∘ t) := Fin.rev_strictAnti.comp ht
  have he' : (t i).rev = i := he.apply_eq
  have hval := congrArg Fin.val he'
  simp only [Fin.val_rev] at hval
  have h1 := (t i).isLt
  omega

/-- Reversed grid positions cannot meet the progression starting at two with step `k−1`. -/
theorem hole_ne_two_progression {k : ℕ} (hk : 3 ≤ k) {t : Fin k → Fin k}
    (ht : StrictAnti t) (i : Fin k) (j : ℕ) :
    1 + (i : ℕ)*k + (t i : ℕ) ≠ 2+j*(k-1) := by
  have hs := index_sum ht i
  have he : (i : ℕ)*k = (i : ℕ)*(k-1)+(i : ℕ) := by
    rw [← Nat.mul_succ, show (k-1).succ = k by omega]
  have hh : 1 + (i : ℕ)*k + (t i : ℕ) = 1 + ((i : ℕ)+1)*(k-1) := by
    rw [he, Nat.add_mul, Nat.one_mul]
    omega
  rw [hh]
  intro h
  have hmod := congrArg (fun x : ℕ => x%(k-1)) h
  simp only [Nat.add_mul_mod_self_right] at hmod
  by_cases h3 : k = 3
  · subst k
    norm_num at hmod
  · rw [Nat.mod_eq_of_lt (show 1 < k-1 by omega), Nat.mod_eq_of_lt (show 2 < k-1 by omega)] at hmod
    omega

end Grid

namespace Slice

private lemma antitone_of_neighbors {k : ℕ} {t : Fin k → Fin k}
    (h : ∀ i j : Fin k, i.val+1 = j.val → t j ≤ t i) : Antitone t := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ n => exact Fin.antitone_iff_succ_le.mpr fun i => h i.castSucc i.succ rfl

/-- At length k², saturating the unit-block bound would require a unique
omission in each row and column, hence strictly decreasing column indices. -/
theorem square_shape {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (k*k)) (hf : Affine.E142NoAP k (· ∈ A))
    (hdense : k*k ≤ A.card + k) :
    ∃ t : Fin k → Fin k, StrictAnti t ∧
      ∀ x ∈ Finset.Icc 1 (k*k), x ∉ A → ∃ i : Fin k, 1+i.val*k+(t i).val=x := by
  classical
  have row (i : Fin k) : ∃ z : Fin k, 1+i.val*k+z.val ∉ A := by
    by_contra! h
    apply hf (1+i.val*k) 1 (by decide)
    intro j hj
    simpa using h ⟨j,hj⟩
  choose t ht using row
  let f (i : Fin k) := 1+i.val*k+(t i).val
  have ordered : StrictMono f := by
    intro i j hij
    have h := Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from hij)
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp [f]
    have := (t i).isLt
    omega
  have rowBound (i : Fin k) : f i ≤ k*k := by
    have h := Nat.mul_le_mul_right k (show i.val+1 ≤ k from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp [f]
    have := (t i).isLt
    omega
  let H := Finset.Icc 1 (k*k) \ A
  have sub : Finset.univ.image f ⊆ H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega,rowBound i⟩,ht i⟩
  have he : Finset.univ.image f = H := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ ordered.injective, Finset.card_univ, Fintype.card_fin]
    have h := Finset.card_sdiff_add_card_eq_card hA
    rw [Nat.card_Icc] at h
    dsimp [H]
    omega
  have holes {x : ℕ} (hx : x ∈ Finset.Icc 1 (k*k)) (hn : x ∉ A) : ∃ i, f i = x := by
    have hx' : x ∈ H := Finset.mem_sdiff.mpr ⟨hx,hn⟩
    rw [← he] at hx'
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx'
    exact ⟨i,hi⟩
  have surj : Function.Surjective t := by
    intro b
    obtain ⟨j,hj,hm⟩ : ∃ j < k, 1+b.val+j*k ∉ A := by
      by_contra! h
      exact hf (1+b.val) k (by omega) h
    have hjk := Nat.mul_le_mul_right k (show j+1 ≤ k by omega)
    rw [Nat.add_mul,Nat.one_mul] at hjk
    have hb := b.isLt
    obtain ⟨i,hi⟩ := holes (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
    change 1+i.val*k+(t i).val=1+b.val+j*k at hi
    have hr : (t i).val + i.val*k = b.val + j*k := by omega
    have hr' := congrArg (fun v => v%k) hr
    refine ⟨i, Fin.ext ?_⟩
    simpa only [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (t i).isLt, Nat.mod_eq_of_lt b.isLt] using hr'
  have inj := (Finite.injective_iff_surjective (f := t)).mpr surj
  have anti : Antitone t := by
    apply antitone_of_neighbors
    intro i j hij
    by_contra! h
    have hg : f i + k < f j := by
      have heq : j.val*k=i.val*k+k := by rw [← hij, Nat.add_mul, Nat.one_mul]
      have hlt : (t i).val < (t j).val := h
      dsimp [f]
      omega
    apply hf (f i+1) 1 (by decide)
    intro a ha
    by_contra hm
    have ha' : f i < f i+1+a*1 := by rw [Nat.mul_one]; omega
    have hb' : f i+1+a*1 < f j := by simpa using (show f i+1+a < f j by omega)
    obtain ⟨w,hw⟩ := holes (Finset.mem_Icc.mpr ⟨by omega, by have := rowBound j; omega⟩) hm
    have hiw := ordered.lt_iff_lt.mp (show f i < f w by omega)
    have hwj := ordered.lt_iff_lt.mp (show f w < f j by omega)
    change i.val < w.val at hiw
    change w.val < j.val at hwj
    omega
  exact ⟨t, fun _ _ h => lt_of_le_of_ne (anti h.le) (fun heq => h.ne (inj heq).symm),
      fun _ hx hn => holes hx hn⟩

/-- Every k-term-progression-free set in [1,k²] omits at least k+1 points,
as the only arrangement saturating the unit blocks and columns misses a
whole step-(k−1) progression. -/
theorem square_obstruction {k : ℕ} (hk : 3 ≤ k) :
    Set.IsAPOfLengthFree.maxCard k (k*k) + k + 1 ≤ k*k := by
  obtain ⟨A,hA,hfree,hcard⟩ := Affine.exists_extremizer (by omega : 2 ≤ k) (k*k)
  have hf := noAP_of_free (by omega : 2 ≤ k) hfree
  by_contra! h
  obtain ⟨t, ht, holes⟩ := square_shape (by omega : 2 ≤ k) hA hf (by omega)
  apply hf 2 (k-1) (by omega)
  intro j hj
  by_contra hm
  have hjc := Nat.mul_le_mul_right (k-1) (show j ≤ k-1 by omega)
  have htail : k-1+1=k := by omega
  have hsq : (k-1)*(k-1)+2 ≤ k*k := by
    conv_rhs => rw [←htail]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  obtain ⟨i, he⟩ := holes _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
  exact Grid.hole_ne_two_progression hk ht i j he

/-- A two-term progression is any pair of distinct natural numbers. -/
private theorem two_term_card {A : Finset ℕ}
    (hf : Affine.E142NoAP 2 (· ∈ A)) : A.card ≤ 1 := by
  have no_pair {x y : ℕ} (hxy : x < y) (hx : x ∈ A) (hy : y ∈ A) : False := by
    apply hf x (y-x) (by omega)
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa using hx
    · simpa [Nat.add_sub_of_le hxy.le] using hy
  apply Finset.card_le_one.mpr
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · exact (no_pair h hx hy).elim
  · exact h
  · exact (no_pair h hy hx).elim

/-- Square obstruction, including k=2. -/
theorem square_obstruction_all {k : ℕ} (hk : 2 ≤ k) :
    Set.IsAPOfLengthFree.maxCard k (k*k) + k + 1 ≤ k*k := by
  rcases eq_or_lt_of_le hk with rfl|hlt
  · obtain ⟨A,_,hfree,hcard⟩ := Affine.exists_extremizer (by decide : 2 ≤ 2) (2*2)
    have h := two_term_card (noAP_of_free (by decide : 2 ≤ 2) hfree)
    omega
  · exact square_obstruction hlt

end Slice

namespace Slice

/-- The improved square bound gives an extra missing point in each full square-sized block. -/
theorem square_tiled {k : ℕ} (hk : 2 ≤ k)
    (square : Set.IsAPOfLengthFree.maxCard k (k*k) + k + 1 ≤ k*k) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N + N/k + N/(k*k) ≤ N := by
  have hs := Critical.tile_loss hk (p := k+1) (by simpa only [← Nat.add_assoc] using square) N
  let L := k*k
  let q := N/L
  let t := N%L
  have he : t+q*L=N := by simpa [t,q,Nat.mul_comm L] using Nat.mod_add_div N L
  have hdiv : N/k=t/k+q*k := by
    rw [← he]
    change (t+q*(k*k))/k=t/k+q*k
    rw [← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by omega : 0 < k)]
  change Set.IsAPOfLengthFree.maxCard k N + q*(k+1) + t/k ≤ N at hs
  rw [Nat.mul_add, Nat.mul_one] at hs
  change Set.IsAPOfLengthFree.maxCard k N + N/k + q ≤ N
  omega

/-- After the first step-k progression fits the elementary unit-block bound is
always strict, including at multiples of k. -/
theorem permanent_of_square {k N : ℕ} (hk : 2 ≤ k)
    (square : Set.IsAPOfLengthFree.maxCard k (k*k) + k + 1 ≤ k*k)
    (hN : 1+(k-1)*k ≤ N) :
    Set.IsAPOfLengthFree.maxCard k N + N/k + 1 ≤ N := by
  by_cases above : k*k ≤ N
  · have h := square_tiled hk square N
    have hp := Nat.div_pos above (Nat.mul_pos (by omega : 0<k) (by omega))
    omega
  · apply obstruction_at_nonmultiple hk hN
    rintro ⟨q,hq⟩
    have hqk : q < k := by
      apply (Nat.mul_lt_mul_left (by omega : 0<k)).mp
      omega
    have hm := Nat.mul_le_mul_right k (show q ≤ k-1 by omega)
    rw [Nat.mul_comm q k] at hm
    omega

end Slice

namespace Threshold

/-- Up to the first obstruction, the disjoint unit-step blocks give the exact answer. -/
theorem initial_exact {k N : ℕ} (hk : 2 ≤ k) (hN : N ≤ k.minFac*(k-1)) :
    Set.IsAPOfLengthFree.maxCard k N = N - N/k := by
  exact le_antisymm (Slice.block_upper hk N)
    (Initial.closed_form_lower hk (by simpa [Nat.mul_comm] using hN))

/-- The first failure of the block bound is a plateau, exactly one below that bound. -/
theorem first_failure {k : ℕ} (hk : 2 ≤ k) :
    let n := k.minFac*(k-1)+1
    Set.IsAPOfLengthFree.maxCard k n = Set.IsAPOfLengthFree.maxCard k (n-1) ∧
      Set.IsAPOfLengthFree.maxCard k n + 1 = n - n/k := by
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hpk := Nat.minFac_le (show 0 < k by omega)
  have hu := Critical.critical_upper hk hp.pos (Nat.minFac_dvd k)
  obtain ⟨hpl, hv⟩ := Slice.endpoint_plateau hp.two_le hpk
    (initial_exact hk (le_refl _)) (by dsimp [Actual.r]; omega)
  have hb := (Slice.boundary_quotients hp.two_le hpk).2
  dsimp [Actual.r] at hpl hv ⊢
  have hx : k.minFac ≤ k.minFac * (k-1) := by
    simpa using Nat.mul_le_mul_left k.minFac (show 1 ≤ k-1 by omega)
  constructor
  · simpa only [Nat.add_sub_cancel] using hpl
  · rw [hv, hb]
    have := hp.two_le
    omega

end Threshold

namespace Threshold

/-- For each prime length, classify equality in the block bound at every interval length. -/
theorem prime_exact_iff {k : ℕ} (hp : k.Prime) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N = N - N/k ↔ N ≤ k*(k-1) := by
  constructor
  · intro h
    by_contra! hn
    have hs : 1+(k-1)*k ≤ N := by rw [Nat.mul_comm (k-1) k]; omega
    have hstrict := Slice.permanent_of_square hp.two_le
      (Slice.square_obstruction_all hp.two_le) hs
    have hdiv := Nat.div_le_self N k
    omega
  · intro hn
    exact initial_exact hp.two_le (by simpa only [hp.minFac_eq] using hn)

/-- Every disjoint square of lengths contributes one further omission. -/
theorem extra_holes {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N + N/k + N/(k*k) ≤ N :=
  Slice.square_tiled hk (Slice.square_obstruction_all hk) N

end Threshold

namespace Forced

/-- If fewer than `d` points are omitted and no `k` consecutive points are all
present, every contained `k`-term progression of step `d ∣ k` is forced. -/
theorem all_terms_of_few_holes {k d n : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hdvd : d ∣ k) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (unit : ∀ a : ℕ, ∃ i < k, a+i ∉ A) (few : n < A.card + d)
    {a : ℕ} (ha : 1 ≤ a) (hend : a + (k-1)*d ≤ n) :
    ∀ i < k, a+i*d ∈ A := by
  intro i hi
  by_contra hhole
  have hmul : i*d ≤ (k-1)*d := Nat.mul_le_mul_right d (by omega)
  have hx : a+i*d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcount := Slice.count_at_hole_of_unit hk hA unit hx hhole
  have hL : i*d/k ≤ (a+i*d-1)/k := Nat.div_le_div_right (by omega)
  have hR : (k-1-i)*d/k ≤ (n-(a+i*d))/k := by
    apply Nat.div_le_div_right
    rw [Nat.mul_sub_right_distrib]
    omega
  have hsplit := Critical.floor_split hd hdvd hi
  omega

/-- In the interval of length `d*(k-1)+t`, the first `t` residue rows are all
present. When `t ≤ d`, these are `t` pairwise disjoint `k`-term progressions. -/
theorem forced_rows {k d t : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hdvd : d ∣ k)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (d*(k-1)+t))
    (unit : ∀ a : ℕ, ∃ i < k, a+i ∉ A) (few : d*(k-1)+t < A.card+d) :
    ∀ a ∈ Finset.Icc 1 t, ∀ i < k, a+i*d ∈ A := by
  intro a has
  obtain ⟨left,right⟩ := Finset.mem_Icc.mp has
  apply all_terms_of_few_holes hk hd hdvd hA unit few left
  rw [Nat.mul_comm (k-1) d]
  omega

/-- Distinct starts between `1` and `d` give disjoint rows. -/
theorem rows_disjoint {k d a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ d) :
    Disjoint ((Finset.range k).image (fun i => a+i*d))
      ((Finset.range k).image (fun j => b+j*d)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
  rcases le_or_gt i j with h|h
  · have := Nat.mul_le_mul_right d h
    omega
  · have hmul := Nat.mul_le_mul_right d (show j+1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

end Forced

namespace Slice

/-- At length 3k−2, a set missing at most two points that avoids both the unit
and the double step can omit only k and 2k−1 when k is even. -/
theorem only_two_holes_of_steps {k : ℕ} (hk : 4 ≤ k) (he : Even k)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (3*k-2))
    (h₁ : ∀ a : ℕ, ∃ i < k, a+i ∉ A)
    (h₂ : ∀ a : ℕ, ∃ i < k, a+i*2 ∉ A)
    (hcard : 3*k-4 ≤ A.card) {x : ℕ} (hx : x ∈ Finset.Icc 1 (3*k-2))
    (hm : x ∉ A) : x = k ∨ x = 2*k-1 := by
  let H := Finset.Icc 1 (3*k-2) \ A
  have hH : H.card ≤ 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hA
    rw [Nat.card_Icc] at h
    dsimp [H]
    omega
  obtain ⟨i,hi,hia⟩ := h₁ 1
  obtain ⟨j,hj,hjb⟩ := h₁ (2*k-1)
  let a := 1+i
  let b := 2*k-1+j
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hak : a ≤ k := by dsimp [a]; omega
  have hb1 : 2*k-1 ≤ b := by dsimp [b]; omega
  have hbn : b ≤ 3*k-2 := by dsimp [b]; omega
  have hab : a < b := by omega
  have ha : a ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha1,by omega⟩, hia⟩
  have hb : b ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hbn⟩, hjb⟩
  have hs : {a,b} ⊆ H := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have heq : {a,b} = H := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_pair hab.ne]; exact hH)
  have hole {v : ℕ} (hv : v ∈ Finset.Icc 1 (3*k-2)) (hh : v ∉ A) : v = a ∨ v = b := by
    have : v ∈ H := Finset.mem_sdiff.mpr ⟨hv,hh⟩
    rwa [← heq, Finset.mem_insert, Finset.mem_singleton] at this
  obtain ⟨l,hl,hlm⟩ := h₁ (a+1)
  have c := hole (Finset.mem_Icc.mpr (show 1 ≤ a+1+l ∧ a+1+l ≤ 3*k-2 by omega)) hlm
  have hgap : b ≤ a+k := by omega
  obtain ⟨s, hs, hsm⟩ := h₂ 1
  obtain ⟨t, ht, htm⟩ := h₂ 2
  have odd := hole (Finset.mem_Icc.mpr (show 1 ≤ 1+s*2 ∧ 1+s*2 ≤ 3*k-2 by omega)) hsm
  have even := hole (Finset.mem_Icc.mpr (show 1 ≤ 2+t*2 ∧ 2+t*2 ≤ 3*k-2 by omega)) htm
  have final := hole hx hm
  obtain ⟨q,hq⟩ := he
  omega

theorem only_two_holes {k : ℕ} (hk : 4 ≤ k) (he : Even k) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (3*k-2)) (hf : Affine.E142NoAP k (· ∈ A))
    (hcard : 3*k-4 ≤ A.card) {x : ℕ} (hx : x ∈ Finset.Icc 1 (3*k-2))
    (hm : x ∉ A) : x = k ∨ x = 2*k-1 := by
  apply only_two_holes_of_steps hk he hA (unit_hole hf) _ hcard hx hm
  intro a
  by_contra! h
  exact hf a 2 (by decide) h

end Slice

namespace Initial

/-- Delete the two holes k and 2k-1. At the upper endpoint a third possible
step occurs; its unique progression meets both holes when k ≡ 1 modulo 3. -/
theorem two_hole_witness {k N : ℕ} (hk : 2 ≤ k) (hEven : Even k)
    (low : 2*k ≤ N) (high : N ≤ 3*k-2) (h3 : N = 3*k-2 → k % 3 = 1) :
    Set.IsAPOfLengthFree.maxCard k N = N - 2 := by
  have hdiv : N / k = 2 := (Nat.div_eq_iff (by omega)).mpr (by omega)
  apply le_antisymm (by simpa [hdiv] using Slice.block_upper hk N)
  let A := ((Finset.Icc 1 N).erase k).erase (2*k-1)
  have hsub : A ⊆ Finset.Icc 1 N := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have hn1 : k ∉ A := by simp [A]
  have hn2 : 2*k-1 ∉ A := by simp [A]
  have hfree : Affine.E142NoAP k (· ∈ A) := by
    intro x d hd hp
    have hx := (Finset.mem_Icc.mp (hsub (hp 0 (by omega)))).1
    simp only [Nat.zero_mul, Nat.add_zero] at hx
    have last := (Finset.mem_Icc.mp (hsub (hp (k-1) (by omega)))).2
    have hstep : d ≤ 3 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left (k-1) h
      omega
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl|rfl|rfl
    · simp only [Nat.mul_one] at last hp
      by_cases hxk : x ≤ k
      · have h := hp (k-x) (by omega)
        rw [show x+(k-x)=k by omega] at h
        exact hn1 h
      · have h := hp (2*k-1-x) (by omega)
        rw [show x+(2*k-1-x)=2*k-1 by omega] at h
        exact hn2 h
    · obtain ⟨s,hs⟩ := hEven
      by_cases hxpar : x % 2 = 0
      · have h := hp ((k-x)/2) (by omega)
        rw [show x+(k-x)/2*2=k by omega] at h
        exact hn1 h
      · have h := hp ((2*k-1-x)/2) (by omega)
        rw [show x+(2*k-1-x)/2*2=2*k-1 by omega] at h
        exact hn2 h
    · have hmod := h3 (by omega)
      have h := hp ((k-1)/3) (by omega)
      exact hn1 (by rwa [show x+(k-1)/3*3=k by omega] at h)
  have hm1 : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (by omega)
  have hm2 : 2*k-1 ∈ (Finset.Icc 1 N).erase k :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr (by omega)⟩
  have hc : A.card = N-2 := by
    simp only [A, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, Nat.card_Icc]
    omega
  rw [← hc]
  exact Affine.le_max hk hsub hfree

/-- For even k the block bound becomes sharp again on the full interval
from 2k to 3(k-1). -/
theorem even_recovery {k N : ℕ} (hk : 2 ≤ k) (hEven : Even k)
    (low : 2*k ≤ N) (high : N ≤ 3*(k-1)) :
    Set.IsAPOfLengthFree.maxCard k N = N - 2 :=
  two_hole_witness hk hEven low (by omega) (by omega)

end Initial

namespace Initial

/-- At the next length a unique step-three progression fits. It intersects the
only admissible pair of two holes exactly when k is 1 modulo 3. -/
theorem even_next {k : ℕ} (hk : 4 ≤ k) (he : Even k) :
    Set.IsAPOfLengthFree.maxCard k (3*k-2) =
      if k%3 = 1 then 3*k-4 else 3*k-5 := by
  by_cases hmod : k%3 = 1
  · rw [if_pos hmod]
    have h := two_hole_witness (k := k) (N := 3*k-2) (by omega) he (by omega) le_rfl
      (fun _ => hmod)
    omega
  · rw [if_neg hmod]
    apply le_antisymm
    · obtain ⟨A,hA,hfree,hcard⟩ := Affine.exists_extremizer (k := k) (by omega) (3*k-2)
      have hf := Slice.noAP_of_free (by omega : 2 ≤ k) hfree
      by_contra! hgt
      obtain ⟨i, hi, miss⟩ : ∃ i < k, 1+i*3 ∉ A := by
        by_contra! h
        exact hf 1 3 (by decide) h
      have hpos : 1+i*3 ∈ Finset.Icc 1 (3*k-2) := Finset.mem_Icc.mpr (by omega)
      have hwhere := Slice.only_two_holes hk he hA hf (by omega) hpos miss
      omega
    · have hprev := even_recovery (k := k) (N := 3*(k-1)) (by omega) he (by omega) le_rfl
      have hm := Slice.mono_length (k := k) (show 2 ≤ k by omega)
        (show 3*(k-1) ≤ 3*k-2 by omega)
      change Set.IsAPOfLengthFree.maxCard k _ ≤ Set.IsAPOfLengthFree.maxCard k _ at hm
      omega

end Initial

namespace Forced

/-- For a nondivisor `d`, shift a lattice of holes spaced `k` apart so that
one hole lies on the first `d`-step row while fewer than `d` points are deleted. -/
theorem counterexample_of_not_dvd {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (nondivisor : ¬ d ∣ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (d*(k-1)+1) ∧
      (∀ a : ℕ, ∃ i < k, a+i ∉ A) ∧ d*(k-1)+1 < A.card+d ∧
      ∃ i < k, 1+i*d ∉ A := by
  classical
  let n := d*(k-1)+1
  let x := 1+(k/d)*d
  let H := (Finset.range (d-1)).image (fun j => x+j*k)
  let A := Finset.Icc 1 n \ H
  have hd' : 1 < d := by
    by_contra! h
    have : d=1 := by omega
    simp_all
  have hrem := Nat.mod_lt k hd
  have hrem' : 0 < k%d := Nat.pos_of_ne_zero fun he => nondivisor (Nat.dvd_of_mod_eq_zero he)
  have hid := Nat.mod_add_div k d
  rw [Nat.mul_comm d (k/d)] at hid
  have hx1 : 1 ≤ x := by dsimp [x]; omega
  have hxk : x ≤ k := by dsimp [x]; omega
  have deqn : d*(k-1)+d = d*k := by rw [← Nat.mul_succ]; congr 1; omega
  have keqn : (d-1)*k+k = d*k := by rw [← Nat.succ_mul]; congr 1; omega
  have after : n < x+(d-1)*k := by dsimp [n,x]; omega
  refine ⟨A, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · intro a
    by_cases za : a=0
    · refine ⟨0,by omega,?_⟩
      intro h
      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1
      omega
    let q := (a+k-1-x)/k
    have hq := Nat.mod_add_div (a+k-1-x) k
    have hr := Nat.mod_lt (a+k-1-x) (by omega : 0 < k)
    change (a+k-1-x)%k + k*q = a+k-1-x at hq
    rw [Nat.mul_comm k q] at hq
    have left : a ≤ x+q*k := by omega
    have right : x+q*k < a+k := by omega
    refine ⟨x+q*k-a, by omega, ?_⟩
    rw [show a+(x+q*k-a) = x+q*k by omega]
    intro mem
    obtain ⟨interval, hole⟩ := Finset.mem_sdiff.mp mem
    by_cases small : q < d-1
    · exact hole (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr small, rfl⟩)
    · have hm := Nat.mul_le_mul_right k (show d-1 ≤ q by omega)
      have hi := (Finset.mem_Icc.mp interval).2
      omega
  · have hH : H.card ≤ d-1 := by simpa only [Finset.card_range] using
        (Finset.card_image_le (s := Finset.range (d-1)) (f := fun j => x+j*k))
    have hAB : (Finset.Icc 1 n).card ≤ A.card + H.card := Finset.card_le_card_sdiff_add_card
    rw [Nat.card_Icc] at hAB
    change n < A.card + d
    omega
  · refine ⟨k/d, Nat.div_lt_self (by omega) hd', ?_⟩
    intro h
    apply (Finset.mem_sdiff.mp h).2
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [x]⟩

/-- Divisibility is exactly the criterion for the two-step forcing property,
which can already be tested at the smallest length where the row fits. -/
theorem forced_iff_dvd {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    d ∣ k ↔ ∀ A ⊆ Finset.Icc 1 (d*(k-1)+1),
      (∀ a : ℕ, ∃ i < k, a+i ∉ A) → d*(k-1)+1 < A.card+d →
      ∀ i < k, 1+i*d ∈ A := by
  constructor
  · intro h A hA unit few
    apply all_terms_of_few_holes hk hd h hA unit few (by decide : 1 ≤ 1)
    rw [Nat.mul_comm (k-1) d]
    omega
  · intro all
    by_contra h
    obtain ⟨A, hA, unit, few, i, hi, missing⟩ := counterexample_of_not_dvd hk hd h
    exact missing (all A hA unit few i hi)

end Forced

namespace Initial

/-- Three deleted points suffice at length `3k−1` for every even `k ≥ 4`, and
    the step-two obstruction proves that no two deleted points suffice. -/
theorem even_last {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    Set.IsAPOfLengthFree.maxCard k (3*k-1) = 3*k-4 := by
  have hdiv : (3*k-1)/k = 2 := (Nat.div_eq_iff (by omega)).mpr (by omega)
  have hrem : (3*k-1)%k = k-1 := by
    have h := Nat.div_add_mod (3*k-1) k
    rw [hdiv] at h
    omega
  have hup := Slice.divisor_obstruction (k := k) (n := 3*k-1) (d := 2)
    (by omega) (by decide) heven.two_dvd (by omega) (by omega)
  apply Nat.le_antisymm (by omega)
  let z := if k%3=1 then 3*k-1 else 3*k-2
  have hz : 3*k-2 ≤ z ∧ z ≤ 3*k-1 := by dsimp [z]; split_ifs <;> omega
  let A := (((Finset.Icc 1 (3*k-1)).erase k).erase (2*k-1)).erase z
  have hsub : A ⊆ Finset.Icc 1 (3*k-1) :=
    (Finset.erase_subset ..).trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..))
  have h1 : k ∉ A := by simp [A]
  have h2 : 2*k-1 ∉ A := by simp [A]
  have h3 : z ∉ A := by simp [A]
  have hfree : Affine.E142NoAP k (· ∈ A) := by
    intro x d hd terms
    have hx := (Finset.mem_Icc.mp (hsub (terms 0 (by omega)))).1
    simp only [Nat.zero_mul, Nat.add_zero] at hx
    have last := (Finset.mem_Icc.mp (hsub (terms (k-1) (by omega)))).2
    have ds : d ≤ 3 := by
      by_contra! large
      have h := Nat.mul_le_mul_left (k-1) large
      omega
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
    · simp only [Nat.mul_one] at last terms
      by_cases hx1 : x ≤ k
      · exact h1 (by simpa only [show x+(k-x) = k by omega] using terms (k-x) (by omega))
      by_cases hx2 : x ≤ 2*k-1
      · exact h2 (by simpa only [show x+(2*k-1-x) = 2*k-1 by omega] using terms (2*k-1-x) (by omega))
      exact h3 (by simpa only [show x+(z-x) = z by omega] using terms (z-x) (by omega))
    · obtain ⟨s,hs⟩ := heven
      by_cases hpar : x%2 = 0
      · exact h1 (by simpa only [show x+((k-x)/2)*2=k by omega] using terms ((k-x)/2) (by omega))
      · exact h2 (by simpa only [show x+((2*k-1-x)/2)*2=2*k-1 by omega] using terms ((2*k-1-x)/2) (by omega))
    · have hit (y : ℕ) (hxy : x ≤ y) (hbound : y ≤ x+(k-1)*3) (hmod : (y-x)%3=0) : y ∈ A := by
        simpa only [show x+((y-x)/3)*3=y by omega] using terms ((y-x)/3) (by omega)
      by_cases hxmod : x%3 = k%3
      · exact h1 (hit k (by omega) (by omega) (by omega))
      by_cases hymod : x%3 = (2*k-1)%3
      · exact h2 (hit (2*k-1) (by omega) (by omega) (by omega))
      apply h3 (hit z (by omega) ?_ ?_) <;> dsimp [z] <;> split_ifs <;> omega
  have hkIn : k ∈ Finset.Icc 1 (3*k-1) := Finset.mem_Icc.mpr (by omega)
  have h2In : 2*k-1 ∈ (Finset.Icc 1 (3*k-1)).erase k :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr (by omega)⟩
  have hzIn : z ∈ ((Finset.Icc 1 (3*k-1)).erase k).erase (2*k-1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr (by omega)⟩⟩
  have hc : A.card = 3*k-4 := by
    simp only [A, Finset.card_erase_of_mem hzIn, Finset.card_erase_of_mem h2In,
      Finset.card_erase_of_mem hkIn, Nat.card_Icc]
    omega
  exact hc ▸ Affine.le_max (by omega : 2 ≤ k) hsub hfree

end Initial

namespace Threshold
open Set.IsAPOfLengthFree

/-- Minimum required omissions cannot fall when the interval grows. -/
private theorem omissions_mono {k n m : ℕ} (hk : 2 ≤ k) (hm : n ≤ m) :
    n + maxCard k m ≤ m + maxCard k n := by
  obtain ⟨A, ha, hf, hc⟩ := Affine.exists_extremizer hk m
  let B := A.filter (· ≤ n)
  let C := A.filter (fun x => ¬ x ≤ n)
  have hb : B ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨xa, xn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (ha xa)).1, xn⟩
  have hbf : Affine.E142NoAP k (· ∈ B) := by
    intro a d hd hterms
    exact Slice.noAP_of_free hk hf a d hd (fun i hi => (Finset.mem_filter.mp (hterms i hi)).1)
  have hall : B.card + C.card = A.card := Finset.card_filter_add_card_filter_not _
  have hC : C ⊆ Finset.Ioc n m := by
    intro x hx
    obtain ⟨xa,xn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp (ha xa)).2⟩
  have hbN := Affine.le_max hk hb hbf
  have hcN := Finset.card_le_card hC
  rw [Nat.card_Ioc] at hcN
  omega

/-- First interval length for which two holes cannot meet every `k`-term progression. -/
def twoHoleCutoff (k : ℕ) : ℕ :=
  if k % 6 = 1 ∨ k % 6 = 5 then 3*k else if k % 6 = 4 then 3*k-1 else 3*k-2

private theorem feasible_iff_before {k w : ℕ} (hk : 2 ≤ k) (hw : 0 < w)
    (prev : w-1 ≤ maxCard k (w-1)+2) (fail : maxCard k w+2 < w) (n : ℕ) :
    n ≤ maxCard k n+2 ↔ n < w := by
  constructor
  · intro h
    by_contra! hh
    have := omissions_mono hk hh
    omega
  · intro h
    have := omissions_mono (k := k) hk (show n ≤ w-1 by omega)
    omega

/-- The complete two-hole threshold, equivalently the mixed van der Waerden
    number with forbidden lengths `2, 2, k`. -/
theorem two_holes_iff {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    N ≤ maxCard k N+2 ↔ N < twoHoleCutoff k := by
  have hk' : 2 ≤ k := by omega
  have hp := (Nat.minFac_prime (show k ≠ 1 by omega)).two_le
  have h2div := Nat.minFac_eq_two_iff k
  by_cases h2 : Even k
  · obtain ⟨j,hj⟩ := h2
    have hk4 : 4 ≤ k := by omega
    have hprev := Initial.even_recovery (k := k) (N := 3*k-3) hk' ⟨j,hj⟩ (by omega) (by omega)
    have hnext := Initial.even_next hk4 ⟨j,hj⟩
    have hlast := Initial.even_last hk4 ⟨j,hj⟩
    by_cases hmod : k%3=1
    · rw [if_pos hmod] at hnext
      rw [twoHoleCutoff, if_neg (by omega), if_pos (by omega)]
      apply feasible_iff_before hk' (by omega) _ (by omega)
      rw [show 3*k-1-1=3*k-2 by omega, hnext]
      omega
    · rw [if_neg hmod] at hnext
      rw [twoHoleCutoff, if_neg (by omega), if_neg (by omega)]
      apply feasible_iff_before hk' (by omega) _ (by omega)
      rw [show 3*k-2-1=3*k-3 by omega, hprev]
      omega
  · have hodd : k%2 ≠ 0 := by
      intro h
      apply h2
      exact ⟨k/2, by omega⟩
    have hn2 : k.minFac ≠ 2 := fun h => hodd (Nat.mod_eq_zero_of_dvd (h2div.mp h))
    have hp3 : 3 ≤ k.minFac := by omega
    by_cases h3 : k%3=0
    · have hs := Nat.mul_le_mul_right (k-1) hp3
      have hprev := initial_exact (N := 3*k-3) hk' (by omega)
      have hu := Critical.critical_upper (k := k) (p := 3) hk' (by decide) (Nat.dvd_of_mod_eq_zero h3)
      have hd : (3*k-3)/k = 2 := (Nat.div_eq_iff (by omega)).mpr (by omega)
      rw [hd] at hprev
      have he : 3*(k-1)+1=3*k-2 := by omega
      rw [he] at hu
      rw [twoHoleCutoff, if_neg (by omega), if_neg (by omega)]
      apply feasible_iff_before hk' (by omega) _ (by omega)
      rw [show 3*k-2-1=3*k-3 by omega, hprev]
      omega
    · have hn3 : k.minFac ≠ 3 := by
        intro hh
        have hd := Nat.minFac_dvd k
        rw [hh] at hd
        exact h3 (Nat.mod_eq_zero_of_dvd hd)
      have hs := Nat.mul_le_mul_right (k-1) (show 4 ≤ k.minFac by omega)
      have hprev := initial_exact (N := 3*k-1) hk' (by omega)
      have hu := Slice.block_upper hk' (3*k)
      have hd : (3*k-1)/k = 2 := (Nat.div_eq_iff (by omega)).mpr (by omega)
      have he : (3*k)/k = 3 := Nat.mul_div_cancel _ (by omega)
      rw [hd] at hprev
      rw [he] at hu
      rw [twoHoleCutoff, if_pos (by omega)]
      apply feasible_iff_before hk' (by omega) (by omega) (by omega)

end Threshold

end Erdos142Finite
