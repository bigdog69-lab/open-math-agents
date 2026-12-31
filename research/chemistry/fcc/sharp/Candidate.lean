import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Have
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin


-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422164
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379200
/-!
# Uniform FCC contact bound for the H3 proposal

This file adapts the projection and fitted-polytope estimates in @JB-EE's
refutation of eventual FCC optimality. We use every sufficiently large
population and replace the final obstruction by a recentered tangent
and an arithmetic correction. No closure assumption on the input is
needed. The FCC definitions below are by @vmancier.
-/


namespace OMA.S_fcc_clusters_have_most_contacts_large_n

/-- Squared Euclidean distance in `ℝ³` (points as `Fin 3 → ℝ`). -/
def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Number of contacts (pairs `i < j` at distance exactly 1) of the points `x`. -/
noncomputable def contacts {n : ℕ} (x : Fin n → Fin 3 → ℝ) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}

/-- The points are centres of balls of diameter 1 with disjoint interiors: all distances at least 1. -/
def Packing {n : ℕ} (x : Fin n → Fin 3 → ℝ) : Prop := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

/-- `c(n)`: the largest number of contacts among `n` balls of diameter 1 with disjoint interiors. -/
noncomputable def c (n : ℕ) : ℕ := sSup {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m}

/-- The face-centred cubic lattice `{(a, b, c)/√2 : a + b + c even}`, shortest vectors of length 1. -/
def A : Set (Fin 3 → ℝ) := {x | ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧ ∀ i, x i = v i / Real.sqrt 2}

/-- `c_A(n)`: the same maximum with all centres in `A`. -/
noncomputable def cA (n : ℕ) : ℕ :=
  sSup {m | ∃ x : Fin n → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}

end OMA.S_fcc_clusters_have_most_contacts_large_n

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section BasePart

namespace FCC

abbrev Site := Fin 4 → ℤ

def level (x : Site) : ℤ := x 0 + x 1 + x 2 + x 3

end FCC

end BasePart


section GeometryPart

/-!
Geometric realization of the sum-level lattice and its reflected half.
All squared distances use the coordinates and scaling from the problem.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC

def normSq (x y : Site) : ℤ :=
  (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2 + (x 3 - y 3)^2

private noncomputable def xyz (a b c : ℝ) : Fin 3 → ℝ :=
  ![a / Real.sqrt 2, b / Real.sqrt 2, c / Real.sqrt 2]

private theorem sqDist_xyz (a b c d e f : ℝ) :
    sqDist (xyz a b c) (xyz d e f) = ((a - d)^2 + (b - e)^2 + (c - f)^2) / 2 := by
  simp only [sqDist, Fin.sum_univ_succ]
  change (a / Real.sqrt 2 - d / Real.sqrt 2)^2 +
      ((b / Real.sqrt 2 - e / Real.sqrt 2)^2 +
      ((c / Real.sqrt 2 - f / Real.sqrt 2)^2 + 0)) = _
  simp only [← sub_div, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

/-- Pair sums give the physical coordinates. The fourth coordinate is fixed by the level. -/
noncomputable def embed (x : Site) : Fin 3 → ℝ :=
  xyz (x 0 + (x 1 : ℝ)) (x 0 + (x 2 : ℝ)) (x 1 + (x 2 : ℝ))

theorem embed_mem (x : Site) : embed x ∈ A := by
  refine ⟨![x 0 + x 1, x 0 + x 2, x 1 + x 2], ?_, ?_⟩
  · refine ⟨x 0 + x 1 + x 2, ?_⟩
    change (x 0 + x 1) + (x 0 + x 2) + (x 1 + x 2) = _
    ring
  · intro i
    fin_cases i <;> simp [embed, xyz]

theorem embed_surj (r : ℤ) {z : Fin 3 → ℝ} (hz : z ∈ A) :
    ∃ x : Site, level x = r ∧ embed x = z := by
  obtain ⟨v, ⟨k, hk⟩, hv⟩ := hz
  refine ⟨![k - v 2, k - v 1, k - v 0, r - k], ?_, ?_⟩
  · change (k - v 2) + (k - v 1) + (k - v 0) + (r - k) = r
    omega
  · have hk' : (v 0 : ℝ) + v 1 + v 2 = k + (k : ℝ) := by exact_mod_cast hk
    funext i
    rw [hv i]
    fin_cases i <;> simp [embed, xyz] <;> linarith

theorem sqDist_embed {x y : Site} (h : level x = level y) :
    sqDist (embed x) (embed y) = (normSq x y : ℝ) / 2 := by
  unfold level at h
  have h' : (x 0 : ℝ) + x 1 + x 2 + x 3 = (y 0 : ℝ) + y 1 + y 2 + y 3 := by
    exact_mod_cast h
  have h3 : (x 3 : ℝ) = (y 0 : ℝ) + y 1 + y 2 + y 3 - x 0 - x 1 - x 2 := by
    linarith
  simp only [embed, sqDist_xyz, normSq]
  push_cast
  rw [h3]
  ring

private theorem int_sq_bounds (d : ℤ) : d ≤ d^2 ∧ -d ≤ d^2 := by
  rcases lt_trichotomy d 0 with h | h | h
  · have h' : d ≤ -1 := by omega
    constructor <;> nlinarith
  · subst d
    norm_num
  · have h' : 1 ≤ d := by omega
    constructor <;> nlinarith

/-- If an integral vector sums to zero, a nonzero component requires an
opposite contribution elsewhere. Together they cost at least two squared units. -/
theorem normSq_ge_two {x y : Site} (h : level x = level y) (hne : x ≠ y) :
    2 ≤ normSq x y := by
  by_contra hlt
  unfold level at h
  unfold normSq at hlt
  have h0 := int_sq_bounds (x 0 - y 0)
  have h1 := int_sq_bounds (x 1 - y 1)
  have h2 := int_sq_bounds (x 2 - y 2)
  have h3 := int_sq_bounds (x 3 - y 3)
  apply hne
  funext i
  fin_cases i <;> simp <;> omega

theorem embed_sep {x y : Site} (h : level x = level y) (hne : x ≠ y) :
    1 ≤ sqDist (embed x) (embed y) := by
  rw [sqDist_embed h]
  have h' : (2 : ℝ) ≤ normSq x y := by exact_mod_cast normSq_ge_two h hne
  linarith

theorem embed_contact {x y : Site} (h : level x = level y) :
    sqDist (embed x) (embed y) = 1 ↔ normSq x y = 2 := by
  rw [sqDist_embed h]
  constructor
  · intro he
    have he' : (normSq x y : ℝ) = 2 := by linarith
    exact_mod_cast he'
  · intro he
    rw [he]
    norm_num

/-- The normal to the layer is (1,1,-1) in physical coordinates.
Before division by √2 the layer has equation X + Y - Z = 2t. -/
private noncomputable def mirror (t : ℤ) (x : Site) : Fin 3 → ℝ :=
  let d := 4 * ((t : ℝ) - x 0) / 3
  xyz (x 0 + (x 1 : ℝ) + d) (x 0 + (x 2 : ℝ) + d) (x 1 + (x 2 : ℝ) - d)

/-- Original points have tag false. Only the strict half has a second copy. -/
def Valid (t : ℤ) (p : Site × Bool) : Prop :=
  p.1 0 ≤ t ∧ (p.2 = true → p.1 0 < t)

noncomputable def realize (t : ℤ) (p : Site × Bool) : Fin 3 → ℝ :=
  if p.2 = true then mirror t p.1 else embed p.1

theorem sqDist_realize (t : ℤ) (p q : Site × Bool) :
    sqDist (realize t p) (realize t q) = sqDist (embed p.1) (embed q.1) +
      (if p.2 = q.2 then 0 else
        8 / 3 * ((t : ℝ) - p.1 0) * ((t : ℝ) - q.1 0)) := by
  rcases p with ⟨x, _ | _⟩ <;> rcases q with ⟨y, _ | _⟩ <;>
    simp [realize, mirror, embed, sqDist_xyz] <;> ring

theorem realize_same {t : ℤ} {p q : Site × Bool}
    (hs : p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t) :
    sqDist (realize t p) (realize t q) = sqDist (embed p.1) (embed q.1) := by
  rw [sqDist_realize]
  rcases hs with he | he | he <;> simp [he]

theorem realize_across {t : ℤ} {p q : Site × Bool}
    (hs : p.2 ≠ q.2) (hp : p.1 0 < t) (hq : q.1 0 < t) :
    8 / 3 ≤ sqDist (realize t p) (realize t q) := by
  have hp' : 1 ≤ (t : ℝ) - p.1 0 := by
    exact_mod_cast (show 1 ≤ t - p.1 0 by omega)
  have hq' : 1 ≤ (t : ℝ) - q.1 0 := by
    exact_mod_cast (show 1 ≤ t - q.1 0 by omega)
  have hm := one_le_mul_of_one_le_of_one_le hp' hq'
  have hd : 0 ≤ sqDist (embed p.1) (embed q.1) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [sqDist_realize, if_neg hs]
  linarith

private theorem plane_false {t : ℤ} {p : Site × Bool}
    (hp : Valid t p) (he : p.1 0 = t) : p.2 = false := by
  cases h : p.2 with
  | false => rfl
  | true => exact False.elim ((hp.2 h).ne he)

theorem realize_sep {t : ℤ} {p q : Site × Bool} (hp : Valid t p) (hq : Valid t q)
    (h : level p.1 = level q.1) (hne : p ≠ q) :
    1 ≤ sqDist (realize t p) (realize t q) := by
  by_cases hs : p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t
  · rw [realize_same hs]
    apply embed_sep h
    intro he
    apply hne
    refine Prod.ext he ?_
    rcases hs with hs | hs | hs
    · exact hs
    · rw [plane_false hp hs, plane_false hq (he ▸ hs)]
    · rw [plane_false hq hs, plane_false hp (he.symm ▸ hs)]
  · push Not at hs
    have hb := realize_across hs.1 (lt_of_le_of_ne hp.1 hs.2.1) (lt_of_le_of_ne hq.1 hs.2.2)
    linarith

theorem realize_contact {t : ℤ} {p q : Site × Bool} (hp : Valid t p) (hq : Valid t q)
    (h : level p.1 = level q.1) :
    sqDist (realize t p) (realize t q) = 1 ↔
      normSq p.1 q.1 = 2 ∧ (p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t) := by
  by_cases hs : p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t
  · rw [realize_same hs, embed_contact h, and_iff_left hs]
  · rw [iff_false_intro hs, and_false, iff_false]
    push Not at hs
    have hb := realize_across hs.1 (lt_of_le_of_ne hp.1 hs.2.1) (lt_of_le_of_ne hq.1 hs.2.2)
    linarith

theorem realize_packing {n : ℕ} {r t : ℤ} {f : Fin n → Site × Bool}
    (hf : Function.Injective f) (hv : ∀ i, Valid t (f i))
    (hr : ∀ i, level (f i).1 = r) : Packing (fun i => realize t (f i)) := by
  intro i j hij
  exact realize_sep (hv i) (hv j) ((hr i).trans (hr j).symm) (hf.ne hij)

end FCC

end GeometryPart


section CountPart

/-!
# Counting contacts before and after reflection

The problem counts contacts in increasing index order. Counting both orientations
makes the choice of indexing irrelevant. Reflection preserves contacts within
each copy and the inclusion-exclusion identity counts the common plane once.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC

variable {α β : Type*}

theorem dist_comm_sq (x y : Fin 3 → ℝ) : sqDist x y = sqDist y x := by
  unfold sqDist
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dist_self_sq (x : Fin 3 → ℝ) : sqDist x x = 0 := by
  simp [sqDist]

noncomputable def arrows (s : Finset α) (f : α → Fin 3 → ℝ) : Finset (α × α) :=
  (s ×ˢ s).filter fun p => sqDist (f p.1) (f p.2) = 1

@[simp] theorem mem_arrows {s : Finset α} {f : α → Fin 3 → ℝ} {a b : α} :
    (a,b) ∈ arrows s f ↔ a ∈ s ∧ b ∈ s ∧ sqDist (f a) (f b) = 1 := by
  simp [arrows, and_assoc]

noncomputable def oriented (s : Finset α) (f : α → Fin 3 → ℝ) : ℕ :=
  (arrows s f).card

/-- Transport the oriented count through a contact-preserving bijection. -/
theorem oriented_congr (s : Finset α) (t : Finset β)
    (f : α → Fin 3 → ℝ) (g : β → Fin 3 → ℝ) (φ : α → β)
    (hmap : ∀ i ∈ s, φ i ∈ t)
    (hinj : Function.Injective φ)
    (hsur : ∀ j ∈ t, ∃ i ∈ s, φ i = j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (φ i)) (g (φ j)) = 1 ↔ sqDist (f i) (f j) = 1) :
    oriented s f = oriented t g := by
  unfold oriented
  apply Finset.card_bij (fun z _ => (φ z.1, φ z.2))
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,h⟩ := mem_arrows.mp hij
    exact mem_arrows.mpr ⟨hmap i hi, hmap j hj, (hd i hi j hj).mpr h⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,h⟩ := mem_arrows.mp hij
    obtain ⟨a,ha,rfl⟩ := hsur i hi
    obtain ⟨b,hb,rfl⟩ := hsur j hj
    exact ⟨(a,b), mem_arrows.mpr ⟨ha, hb, (hd a ha b hb).mp h⟩, rfl⟩

/-- A contact gives exactly two oriented contacts, even for the empty packing. -/
theorem oriented_univ {n : ℕ} (x : Fin n → Fin 3 → ℝ) :
    oriented Finset.univ x = 2 * contacts x := by
  let u := (arrows Finset.univ x).filter (fun p => p.1 < p.2)
  let v := (arrows Finset.univ x).filter (fun p => p.2 < p.1)
  have hu : ∀ a b : Fin n, (a,b) ∈ u ↔ sqDist (x a) (x b) = 1 ∧ a < b := by
    simp [u]
  have hv : ∀ a b : Fin n, (a,b) ∈ v ↔ sqDist (x a) (x b) = 1 ∧ b < a := by
    simp [v]
  have hcnt : contacts x = u.card := by
    have hs : {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1} =
        (↑u : Set (Fin n × Fin n)) := by
      ext ⟨a,b⟩
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, hu, and_comm]
    unfold contacts
    rw [hs, Set.ncard_coe_finset]
  have hcard : u.card = v.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · rintro ⟨a,b⟩ h
      obtain ⟨hd,hab⟩ := (hu a b).mp h
      exact (hv b a).mpr ⟨(dist_comm_sq _ _).trans hd, hab⟩
    · intro a _ b _ h
      simpa using congrArg Prod.swap h
    · rintro ⟨a,b⟩ h
      obtain ⟨hd,hba⟩ := (hv a b).mp h
      exact ⟨(b,a), (hu b a).mpr ⟨(dist_comm_sq _ _).trans hd, hba⟩, rfl⟩
  have hd : Disjoint u v := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    exact lt_asymm ((hu i j).mp hi).2 ((hv i j).mp hj).2
  have he : arrows Finset.univ x = u ∪ v := by
    ext ⟨i,j⟩
    simp only [mem_arrows, Finset.mem_univ, true_and, Finset.mem_union, hu, hv]
    constructor
    · intro h
      rcases lt_trichotomy i j with hij|rfl|hji
      · exact Or.inl ⟨h, hij⟩
      · simp [dist_self_sq] at h
      · exact Or.inr ⟨h, hji⟩
    · rintro (h|h) <;> exact h.1
  unfold oriented
  rw [he, Finset.card_union_of_disjoint hd, hcnt, hcard, two_mul]

/-- Finite-set packings give lower bounds for the actual supremum in the question. -/
theorem oriented_le_twice_c (s : Finset α) (f : α → Fin 3 → ℝ)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ sqDist (f i) (f j)) :
    oriented s f ≤ 2 * c s.card := by
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let φ : Fin s.card → α := fun i => (e i).val
  let x : Fin s.card → Fin 3 → ℝ := fun i => f (φ i)
  have hinj : Function.Injective φ := fun _ _ h => e.injective (Subtype.ext h)
  have hp' : Packing x := by
    intro i j hij
    exact hp _ (e i).property _ (e j).property (hinj.ne hij)
  have hsur : ∀ j ∈ s, ∃ i ∈ Finset.univ, φ i = j := by
    intro j hj
    exact ⟨e.symm ⟨j,hj⟩, Finset.mem_univ _, by simp [φ]⟩
  have he := oriented_congr Finset.univ s x f φ (fun i _ => (e i).property)
    hinj hsur (fun _ _ _ _ => Iff.rfl)
  rw [← he, oriented_univ]
  apply Nat.mul_le_mul_left
  unfold c
  apply le_csSup _ (show contacts x ∈ {m | ∃ y : Fin s.card → Fin 3 → ℝ,
    Packing y ∧ contacts y = m} from ⟨x,hp',rfl⟩)
  refine ⟨Nat.card (Fin s.card × Fin s.card), ?_⟩
  rintro _ ⟨y,_,rfl⟩
  unfold contacts
  exact Set.ncard_le_card _

section Glue

variable [DecidableEq α]

/-- No new contacts appear when the open sides are strictly separated. -/
theorem oriented_union (s t : Finset α) (f : α → Fin 3 → ℝ)
    (hc : ∀ i ∈ s, ∀ j ∈ t, i ∉ t → j ∉ s → sqDist (f i) (f j) ≠ 1) :
    oriented (s ∪ t) f + oriented (s ∩ t) f = oriented s f + oriented t f := by
  have hu : arrows (s ∪ t) f = arrows s f ∪ arrows t f := by
    ext ⟨i,j⟩
    simp only [mem_arrows, Finset.mem_union]
    constructor
    · rintro ⟨hi,hj,h⟩
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Or.inl ⟨hi,hj,h⟩
      · by_cases hit : i ∈ t
        · exact Or.inr ⟨hit,hj,h⟩
        by_cases hjs : j ∈ s
        · exact Or.inl ⟨hi,hjs,h⟩
        exact False.elim (hc i hi j hj hit hjs h)
      · by_cases his : i ∈ s
        · exact Or.inl ⟨his,hj,h⟩
        by_cases hjt : j ∈ t
        · exact Or.inr ⟨hi,hjt,h⟩
        exact False.elim (hc j hj i hi hjt his ((dist_comm_sq _ _).trans h))
      · exact Or.inr ⟨hi,hj,h⟩
    · rintro (⟨hi,hj,h⟩ | ⟨hi,hj,h⟩)
      · exact ⟨Or.inl hi, Or.inl hj, h⟩
      · exact ⟨Or.inr hi, Or.inr hj, h⟩
  have hi : arrows (s ∩ t) f = arrows s f ∩ arrows t f := by
    ext ⟨i,j⟩
    simp only [mem_arrows, Finset.mem_inter]
    tauto
  unfold oriented
  rw [hu, hi, Finset.card_union_add_card_inter]

private def fixedCopy (s : Finset α) : Finset (α × Bool) :=
  s.image (fun i => (i,false))

private def flippedCopy (s p : Finset α) : Finset (α × Bool) :=
  s.image (fun i => (i,decide (i ∉ p)))

/-- Label the original points by false and the new reflected points by true.
The plane belongs to both copies, with false as the common label. -/
def twins (s p : Finset α) : Finset (α × Bool) :=
  fixedCopy s ∪ flippedCopy s p

private theorem mem_fixedCopy {s : Finset α} {i : α} {b : Bool} :
    (i,b) ∈ fixedCopy s ↔ i ∈ s ∧ b = false := by
  simp [fixedCopy, eq_comm]

private theorem mem_flippedCopy {s p : Finset α} {i : α} {b : Bool} :
    (i,b) ∈ flippedCopy s p ↔ i ∈ s ∧ b = decide (i ∉ p) := by
  simp [flippedCopy, eq_comm]

@[simp] theorem mem_twins {s p : Finset α} {a : α} {b : Bool} :
    (a,b) ∈ twins s p ↔ a ∈ s ∧ (b = false ∨ a ∉ p) := by
  cases b <;> by_cases h : a ∈ p <;>
    simp [twins, mem_fixedCopy, mem_flippedCopy, h]

private theorem copy_inter (s p : Finset α) (hp : p ⊆ s) :
    fixedCopy s ∩ flippedCopy s p = fixedCopy p := by
  ext ⟨a,b⟩
  rw [Finset.mem_inter, mem_fixedCopy, mem_flippedCopy, mem_fixedCopy]
  by_cases h : a ∈ p
  · simp [h, hp h]
  · cases b <;> simp [h]

theorem card_twins (s p : Finset α) (hp : p ⊆ s) :
    (twins s p).card + p.card = 2 * s.card := by
  have hf (t : Finset α) : (fixedCopy t).card = t.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hr : (flippedCopy s p).card = s.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have h := Finset.card_union_add_card_inter (fixedCopy s) (flippedCopy s p)
  rw [copy_inter s p hp, hf, hf, hr, ← two_mul] at h
  exact h

private theorem oriented_copy (s : Finset α) (b : α → Bool)
    (f : α → Fin 3 → ℝ) (g : α × Bool → Fin 3 → ℝ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (i,b i)) (g (j,b j)) = 1 ↔ sqDist (f i) (f j) = 1) :
    oriented (s.image (fun i => (i,b i))) g = oriented s f := by
  symm
  apply oriented_congr s _ f g (fun i => (i,b i))
  · exact fun _ h => Finset.mem_image_of_mem _ h
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun _ h => Finset.mem_image.mp h
  · exact hd

/-- Exact contact identity for a half and its reflection, counting the plane only once. -/
theorem oriented_twins (s p : Finset α)
    (f : α → Fin 3 → ℝ) (g : α × Bool → Fin 3 → ℝ)
    (hp : p ⊆ s)
    (hf : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (i,false)) (g (j,false)) = 1 ↔ sqDist (f i) (f j) = 1)
    (ht : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (i,decide (i ∉ p))) (g (j,decide (j ∉ p))) = 1 ↔
      sqDist (f i) (f j) = 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ∉ p → j ∉ p → sqDist (g (i,false)) (g (j,true)) ≠ 1) :
    oriented (twins s p) g + oriented p f = 2 * oriented s f := by
  have hfix : oriented (fixedCopy s) g = oriented s f :=
    oriented_copy s (fun _ => false) f g hf
  have hflip : oriented (flippedCopy s p) g = oriented s f :=
    oriented_copy s (fun i => decide (i ∉ p)) f g ht
  have hplane : oriented (fixedCopy p) g = oriented p f :=
    oriented_copy p (fun _ => false) f g (fun i hi j hj => hf i (hp hi) j (hp hj))
  unfold twins
  rw [← hplane, ← copy_inter s p hp, oriented_union, hfix, hflip, two_mul]
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj hi' hj'
  obtain ⟨his,rfl⟩ := mem_fixedCopy.mp hi
  obtain ⟨hjs,rfl⟩ := mem_flippedCopy.mp hj
  have hip : i ∉ p := by
    intro h
    exact hi' (mem_flippedCopy.mpr ⟨his, by simp [h]⟩)
  have hjp : j ∉ p := by
    intro h
    exact hj' (mem_fixedCopy.mpr ⟨hjs, by simp [h]⟩)
  simpa [hjp] using hc i his j hjs hip hjp

end Glue

noncomputable def between (s t : Finset α) (f : α → Fin 3 → ℝ) : ℕ :=
  ((s ×ˢ t).filter (fun p => sqDist (f p.1) (f p.2) = 1)).card

theorem between_comm (s t : Finset α) (f : α → Fin 3 → ℝ) :
    between s t f = between t s f := by
  unfold between
  apply Finset.card_bij (fun p _ => p.swap)
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk] at h ⊢
    exact ⟨⟨h.1.2,h.1.1⟩, (dist_comm_sq _ _).trans h.2⟩
  · intro i _ j _ h
    simpa using congrArg Prod.swap h
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h
    refine ⟨(j,i), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2,h.1.1⟩,
      (dist_comm_sq _ _).trans h.2⟩

theorem between_union [DecidableEq α] (s t u : Finset α) (f : α → Fin 3 → ℝ)
    (hd : Disjoint s t) :
    between (s ∪ t) u f = between s u f + between t u f := by
  unfold between
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro z ha hb
  exact Finset.disjoint_left.mp hd
    (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1

theorem oriented_disjoint [DecidableEq α] (s t : Finset α) (f : α → Fin 3 → ℝ)
    (hd : Disjoint s t) :
    oriented (s ∪ t) f = oriented s f + oriented t f + 2 * between s t f := by
  change between (s ∪ t) (s ∪ t) f = between s s f + between t t f + 2 * between s t f
  rw [between_union _ _ _ _ hd, between_comm s (s ∪ t), between_comm t (s ∪ t),
    between_union _ _ _ _ hd, between_union _ _ _ _ hd, between_comm t s]
  omega

end FCC

end CountPart


section LayersPart

/-!
The closed half is a stack of triangular-lattice slices. Fixing another
coordinate cuts such a slice into integer intervals, so the slice cardinality
can be computed without any limiting or volume argument.
-/

namespace FCC
open Finset

noncomputable def layer (m t : ℕ) : Finset Site :=
  (Icc (fun _ : Fin 4 => (0 : ℤ)) (fun _ => (t : ℤ) + 3 * m)).filter
    (fun x => level x = 6 * (m : ℤ) ∧ x 0 = (t : ℤ) ∧
      ∀ i : Fin 4, i ≠ 0 → max ((m : ℤ) - t) 0 ≤ x i ∧ x i ≤ 3 * (m : ℤ))

theorem mem_layer {m t : ℕ} {x : Site} :
    x ∈ layer m t ↔ level x = 6 * (m : ℤ) ∧ x 0 = (t : ℤ) ∧
      ∀ i : Fin 4, i ≠ 0 → max ((m : ℤ) - t) 0 ≤ x i ∧ x i ≤ 3 * (m : ℤ) := by
  rw [layer, mem_filter, mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · intro i
    change 0 ≤ x i
    by_cases hi : i = 0
    · rw [hi, h.2.1]; omega
    · have := h.2.2 i hi
      omega
  · intro i
    change x i ≤ (t : ℤ) + 3 * m
    by_cases hi : i = 0
    · rw [hi, h.2.1]; omega
    · have := h.2.2 i hi
      omega

noncomputable def stack (m a : ℕ) := (range (a+1)).biUnion (layer m)

theorem mem_stack {m a : ℕ} {x : Site} :
    x ∈ stack m a ↔ ∃ t ≤ a, x ∈ layer m t := by
  simp [stack]

theorem layer_subset_stack {m a t : ℕ} (ht : t ≤ a) : layer m t ⊆ stack m a :=
  fun _ hx => mem_stack.mpr ⟨t, ht, hx⟩

theorem layers_disjoint {m t u : ℕ} (h : t ≠ u) : Disjoint (layer m t) (layer m u) := by
  rw [disjoint_left]
  intro x ht hu
  exact h (by exact_mod_cast ((mem_layer.mp ht).2.1.symm.trans (mem_layer.mp hu).2.1))

theorem card_stack (m a : ℕ) :
    (stack m a).card = ∑ t ∈ range (a+1), (layer m t).card := by
  unfold stack
  exact card_biUnion (fun _ _ _ _ h => layers_disjoint h)

private theorem row_interval {m t : ℕ} {u : ℤ}
    (hu : max ((m : ℤ)-t) 0 ≤ u) (hv : u ≤ 3 * (m : ℤ)) :
    ((layer m t).filter (fun x => x 1 = u)).card =
      (Icc (max (max ((m : ℤ)-t) 0) (3 * (m : ℤ)-t-u))
        (min (3 * (m : ℤ)) (6 * (m : ℤ)-t-u-max ((m : ℤ)-t) 0))).card := by
  apply card_bij (fun x _ => x 2)
  · intro x hx
    obtain ⟨⟨hs, h0, he⟩, h1⟩ := (mem_filter.trans (and_congr_left' mem_layer)).mp hx
    have h2 := he 2 (by decide)
    have h3 := he 3 (by decide)
    unfold level at hs
    rw [mem_Icc]
    omega
  · intro x hx y hy hxy
    simp only [mem_filter, mem_layer, level] at hx hy
    funext i
    fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega
  · intro v hv'
    rw [mem_Icc] at hv'
    refine ⟨![(t : ℤ), u, v, 6*(m : ℤ)-t-u-v], ?_, rfl⟩
    rw [mem_filter, mem_layer]
    refine ⟨⟨?_, rfl, ?_⟩, rfl⟩
    · simp [level]
    · intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact ⟨hu,hv⟩
      · change max ((m : ℤ)-t) 0 ≤ v ∧ v ≤ 3*(m : ℤ)
        omega
      · change max ((m : ℤ)-t) 0 ≤ 6*(m : ℤ)-t-u-v ∧ 6*(m : ℤ)-t-u-v ≤ 3*(m : ℤ)
        omega

theorem row_count {m t : ℕ} {u : ℤ} (_hm : 1 ≤ m) (ht : 2*t < 3*m)
    (hu : max ((m : ℤ)-t) 0 ≤ u) (hv : u ≤ 3 * (m : ℤ)) :
    (((layer m t).filter (fun x => x 1 = u)).card : ℤ) =
      3 * (m : ℤ) - max ((m : ℤ)-t) 0 + 1 - |u - (3 * (m : ℤ) - t - max ((m : ℤ)-t) 0)| := by
  rw [row_interval hu hv, Int.card_Icc, abs_eq_max_neg]
  omega

theorem row_nonempty {m t : ℕ} {u : ℤ} (hm : 1 ≤ m) (ht : 2*t < 3*m)
    (hu : max ((m : ℤ)-t) 0 ≤ u) (hv : u ≤ 3 * (m : ℤ)) :
    ∃ x ∈ layer m t, x 1 = u := by
  have h := row_count hm ht hu hv
  rw [abs_eq_max_neg] at h
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((layer m t).filter (fun x => x 1 = u)).card by omega)
  exact ⟨x, mem_filter.mp hx⟩

end FCC

end LayersPart


section NeighborsPart

/-!
# Contacts inside a layer and between consecutive layers
The three free coordinates are cyclically symmetric. In a single layer
every oriented contact fixes precisely one free coordinate. Between adjacent
layers it changes precisely one free coordinate.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC
namespace Neighbor

def rot (x : Site) : Site := ![x 0, x 2, x 3, x 1]

def turn (p : Site × Site) : Site × Site := (rot p.1, rot p.2)

theorem rot_cube (x : Site) : rot (rot (rot x)) = x := by
  funext i
  fin_cases i <;> rfl

theorem turn_cube (p : Site × Site) : turn (turn (turn p)) = p := by
  simp [turn, rot_cube]

theorem same_card (s : Finset (Site × Site)) (hs : ∀ p ∈ s, turn p ∈ s)
    (P : Site × Site → Prop) [DecidablePred P] :
    (s.filter fun p => P (turn p)).card = (s.filter P).card := by
  apply card_bij (fun p _ => turn p)
  · intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs _ h, h'⟩
  · intro p _ q _ h
    simpa only [turn_cube] using congrArg (fun r => turn (turn r)) h
  · intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    refine ⟨turn (turn p), mem_filter.mpr ⟨hs _ (hs _ h), ?_⟩, turn_cube p⟩
    simpa only [turn_cube] using h'

theorem triple (s : Finset (Site × Site)) (hs : ∀ p ∈ s, turn p ∈ s)
    (P : Site × Site → Prop) [DecidablePred P]
    (h : ∀ p ∈ s, (if P p then 1 else 0) + (if P (turn p) then 1 else 0) +
      (if P (turn (turn p)) then 1 else 0) = (1 : ℕ)) :
    s.card = 3 * (s.filter P).card := by
  calc
    s.card = ∑ _p ∈ s, (1 : ℕ) := by simp
    _ = (s.filter P).card + (s.filter fun p => P (turn p)).card +
        (s.filter fun p => P (turn (turn p))).card := by
      simp only [card_filter, ← sum_add_distrib]
      apply sum_congr rfl
      exact fun p hp => (h p hp).symm
    _ = 3 * (s.filter P).card := by
      have ht := same_card s hs (fun p => P (turn p))
      rw [ht, same_card s hs P]
      omega

theorem lower_mem {m t : ℕ} {x : Site} :
    x ∈ layer m t ↔ x 0 + x 1 + x 2 + x 3 = 6 * (m : ℤ) ∧ x 0 = (t : ℤ) ∧
      (max ((m : ℤ) - t) 0 ≤ x 1 ∧ x 1 ≤ 3 * (m : ℤ)) ∧
      (max ((m : ℤ) - t) 0 ≤ x 2 ∧ x 2 ≤ 3 * (m : ℤ)) ∧
      (max ((m : ℤ) - t) 0 ≤ x 3 ∧ x 3 ≤ 3 * (m : ℤ)) := by
  rw [mem_layer]
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2 1 (by decide), h.2.2 2 (by decide),
    h.2.2 3 (by decide)⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  intro i hi
  fin_cases i
  · exact False.elim (hi rfl)
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem rot_mem {m t : ℕ} {x : Site} (hx : x ∈ layer m t) : rot x ∈ layer m t := by
  rw [lower_mem] at hx ⊢
  simp [rot]
  omega

noncomputable def edges (m t u : ℕ) : Finset (Site × Site) :=
  ((layer m t) ×ˢ (layer m u)).filter (fun p => sqDist (embed p.1) (embed p.2) = 1)

theorem mem_edges {m t u : ℕ} {x y : Site} :
    (x,y) ∈ edges m t u ↔ x ∈ layer m t ∧ y ∈ layer m u ∧ normSq x y = 2 := by
  rw [edges, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    exact ⟨hx, hy, (embed_contact ((mem_layer.mp hx).1.trans (mem_layer.mp hy).1.symm)).mp h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨hx, hy⟩, (embed_contact ((mem_layer.mp hx).1.trans (mem_layer.mp hy).1.symm)).mpr h⟩

theorem turn_edges {m t u : ℕ} : ∀ p ∈ edges m t u, turn p ∈ edges m t u := by
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,h⟩ := mem_edges.mp hp
  refine mem_edges.mpr ⟨rot_mem hx, rot_mem hy, ?_⟩
  unfold normSq at h
  simp [normSq, rot]
  linarith

theorem sq_values {a b : ℤ} (h : (a - b)^2 ≤ 2) :
    (a = b ∧ (a - b)^2 = 0) ∨ (a ≠ b ∧ (a - b)^2 = 1) := by
  have hl : -1 ≤ a - b := by
    by_contra hlt
    have : a - b ≤ -2 := by omega
    nlinarith
  have hu : a - b ≤ 1 := by
    by_contra hlt
    have : 2 ≤ a - b := by omega
    nlinarith
  rcases (show a - b = -1 ∨ a - b = 0 ∨ a - b = 1 by omega) with he | he | he <;>
    rw [he] <;> norm_num <;> omega

theorem sq_split (a b c d e f : ℤ)
    (h : (a-b)^2 + (c-d)^2 + (e-f)^2 = 2 ∨ (a-b)^2 + (c-d)^2 + (e-f)^2 = 1) :
    ((a = b ∧ (a-b)^2 = 0) ∨ (a ≠ b ∧ (a-b)^2 = 1)) ∧
    ((c = d ∧ (c-d)^2 = 0) ∨ (c ≠ d ∧ (c-d)^2 = 1)) ∧
    ((e = f ∧ (e-f)^2 = 0) ∨ (e ≠ f ∧ (e-f)^2 = 1)) := by
  have ha := sq_nonneg (a-b)
  have hc := sq_nonneg (c-d)
  have he := sq_nonneg (e-f)
  exact ⟨sq_values (by omega), sq_values (by omega), sq_values (by omega)⟩

theorem same_sum {m t : ℕ} {x y : Site} (h : (x,y) ∈ edges m t t) :
    (x 1-y 1)^2 + (x 2-y 2)^2 + (x 3-y 3)^2 = 2 := by
  obtain ⟨hx,hy,h⟩ := mem_edges.mp h
  simpa [normSq, (mem_layer.mp hx).2.1, (mem_layer.mp hy).2.1] using h

theorem next_sum {m t : ℕ} {x y : Site} (h : (x,y) ∈ edges m t (t+1)) :
    (x 1-y 1)^2 + (x 2-y 2)^2 + (x 3-y 3)^2 = 1 := by
  obtain ⟨hx,hy,h⟩ := mem_edges.mp h
  simp only [normSq, (mem_layer.mp hx).2.1, (mem_layer.mp hy).2.1, Nat.cast_add,
    Nat.cast_one] at h
  linarith

theorem same_third (m t : ℕ) :
    (edges m t t).card = 3 * ((edges m t t).filter fun p => p.1 1 = p.2 1).card := by
  apply triple _ turn_edges
  rintro ⟨x,y⟩ hp
  have h := same_sum hp
  have h' := sq_split _ _ _ _ _ _ (Or.inl h)
  change (if x 1 = y 1 then 1 else 0) + (if x 2 = y 2 then 1 else 0) +
    (if x 3 = y 3 then 1 else 0) = (1 : ℕ)
  split_ifs <;> omega

theorem next_third (m t : ℕ) :
    (edges m t (t+1)).card =
      3 * ((edges m t (t+1)).filter fun p => p.1 1 ≠ p.2 1).card := by
  apply triple _ turn_edges
  rintro ⟨x,y⟩ hp
  have h := next_sum hp
  have h' := sq_split _ _ _ _ _ _ (Or.inr h)
  change (if x 1 ≠ y 1 then 1 else 0) + (if x 2 ≠ y 2 then 1 else 0) +
    (if x 3 ≠ y 3 then 1 else 0) = (1 : ℕ)
  split_ifs <;> omega

/-- Every forward contact changing the first free coordinate must transfer
one unit from that coordinate to the layer coordinate. -/
theorem forward_unique {m t : ℕ} {x y : Site} (hp : (x,y) ∈ edges m t (t+1))
    (h : x 1 ≠ y 1) : y = ![x 0 + 1, x 1 - 1, x 2, x 3] := by
  have h' := next_sum hp
  have hi := sq_split _ _ _ _ _ _ (Or.inr h')
  obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
  rw [lower_mem] at hx hy
  have h2 : x 2 = y 2 := by omega
  have h3 : x 3 = y 3 := by omega
  funext i
  fin_cases i <;> simp <;> omega

theorem forward_card (m t : ℕ) :
    ((edges m t (t+1)).filter fun p => p.1 1 ≠ p.2 1).card =
      ((layer m t).filter fun x => ¬ x 1 = 0).card := by
  apply card_bij (fun p _ => p.1)
  · rintro ⟨x,y⟩ hp
    change (x,y) ∈ _ at hp
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    have he := forward_unique hp hne
    obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
    refine mem_filter.mpr ⟨hx, ?_⟩
    have h1 := (lower_mem.mp hy).2.2.1.1
    rw [he] at h1
    change max ((m : ℤ) - ↑(t+1)) 0 ≤ x 1 - 1 at h1
    change x 1 ≠ 0
    omega
  · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq hx
    change x = z at hx
    subst z
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    obtain ⟨hq,hne'⟩ := mem_filter.mp hq
    rw [forward_unique hp hne, forward_unique hq hne']
  · intro x hx
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    let y : Site := ![x 0 + 1, x 1 - 1, x 2, x 3]
    refine ⟨(x,y), mem_filter.mpr ⟨mem_edges.mpr ⟨hx, ?_, ?_⟩, ?_⟩, rfl⟩
    · rw [lower_mem] at hx ⊢
      simp [y]
      omega
    · simp [normSq, y]
    · change x 1 ≠ x 1 - 1
      omega

theorem zero_row {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t < 3*m) :
    ((layer m t).filter fun x => x 1 = 0).card = if t < m then 0 else t+1 := by
  split_ifs with h
  · rw [card_filter_eq_zero_iff]
    intro x hx
    have h1 := (lower_mem.mp hx).2.2.1
    omega
  · have h0 := row_count (m := m) (t := t) (u := 0) hm ht (by omega) (by omega)
    rw [abs_eq_max_neg] at h0
    omega

/-- Terminal sites have no successor in the (0,0,1,-1) direction. -/
def terminal (m t : ℕ) (x : Site) : Prop :=
  x 2 = 3 * (m : ℤ) ∨ x 3 = max ((m : ℤ)-t) 0

instance (m t : ℕ) : DecidablePred (terminal m t) := by
  intro x
  unfold terminal
  infer_instance

theorem terminal_card {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t < 3*m) :
    ((layer m t).filter (terminal m t)).card = 3*m + 1 - (m-t) := by
  let r := max ((m : ℤ)-t) 0
  have hw : (Icc r (3*(m : ℤ))).card = 3*m + 1 - (m-t) := by
    rw [Int.card_Icc]
    unfold r
    omega
  rw [← hw]
  apply card_bij (fun x _ => x 1)
  · intro x hx
    exact mem_Icc.mpr (lower_mem.mp (mem_filter.mp hx).1).2.2.1
  · intro x hx y hy he
    simp only [mem_filter, lower_mem, terminal] at hx hy
    funext i
    fin_cases i <;> simp <;> omega
  · intro u hu
    obtain ⟨hl,hh⟩ := mem_Icc.mp hu
    obtain ⟨x,hx,h1⟩ := row_nonempty hm ht hl hh
    rw [lower_mem] at hx
    let a := min (3*(m : ℤ)-x 2) (x 3 - r)
    refine ⟨![x 0,x 1,x 2+a,x 3-a], mem_filter.mpr ⟨?_,?_⟩, h1⟩
    · rw [lower_mem]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp
      unfold a r
      omega
    · simp [terminal]
      unfold a r
      omega

noncomputable def rowEdges (m t : ℕ) :=
  (edges m t t).filter fun p => p.1 1 = p.2 1

theorem row_swap {m t : ℕ} {x y : Site} (h : (x,y) ∈ rowEdges m t) :
    (y,x) ∈ rowEdges m t := by
  obtain ⟨hp,he⟩ := mem_filter.mp h
  obtain ⟨hx,hy,hp⟩ := mem_edges.mp hp
  refine mem_filter.mpr ⟨mem_edges.mpr ⟨hy,hx,?_⟩, Eq.symm he⟩
  unfold normSq at hp ⊢
  linarith

theorem row_distinct {m t : ℕ} {x y : Site} (h : (x,y) ∈ rowEdges m t) :
    x 2 ≠ y 2 := by
  obtain ⟨hp,he⟩ := mem_filter.mp h
  change x 1 = y 1 at he
  have h' := same_sum hp
  have hi := sq_split _ _ _ _ _ _ (Or.inl h')
  omega

theorem row_split (m t : ℕ) :
    (rowEdges m t).card = 2 * ((rowEdges m t).filter fun p => p.1 2 < p.2 2).card := by
  let P := fun p : Site × Site => p.1 2 < p.2 2
  have h : ((rowEdges m t).filter P).card = ((rowEdges m t).filter fun p => ¬ P p).card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨row_swap hp, lt_asymm (show x 2 < y 2 from he)⟩
    · intro p _ q _ he
      simpa using congrArg Prod.swap he
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have he' := row_distinct hp
      change ¬ x 2 < y 2 at he
      exact ⟨(y,x), mem_filter.mpr ⟨row_swap hp, (show y 2 < x 2 by omega)⟩, rfl⟩
  have hc := card_filter_add_card_filter_not (s := rowEdges m t) P
  rw [← h] at hc
  rw [two_mul]
  exact hc.symm

theorem row_unique {m t : ℕ} {x y : Site} (hp : (x,y) ∈ rowEdges m t)
    (h : x 2 < y 2) : y = ![x 0, x 1, x 2 + 1, x 3 - 1] := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  change x 1 = y 1 at he
  have h' := same_sum hp
  have h2 : y 2 = x 2 + 1 := by
    by_contra he'
    have : x 2 + 2 ≤ y 2 := by omega
    nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 3 - y 3)]
  obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
  rw [lower_mem] at hx hy
  funext i
  fin_cases i <;> simp <;> omega

theorem row_card (m t : ℕ) :
    ((rowEdges m t).filter fun p => p.1 2 < p.2 2).card =
      ((layer m t).filter fun x => ¬ terminal m t x).card := by
  apply card_bij (fun p _ => p.1)
  · rintro ⟨x,y⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hu := row_unique hp he
    obtain ⟨hx,hy,_⟩ := mem_edges.mp (mem_filter.mp hp).1
    refine mem_filter.mpr ⟨hx, ?_⟩
    rw [hu,lower_mem] at hy
    simp at hy
    change ¬ terminal m t x
    unfold terminal
    omega
  · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq hx
    change x = z at hx
    subst z
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hq,he'⟩ := mem_filter.mp hq
    rw [row_unique hp he, row_unique hq he']
  · intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    unfold terminal at hne
    let y : Site := ![x 0, x 1, x 2 + 1, x 3 - 1]
    refine ⟨(x,y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges.mpr ⟨hx, ?_, ?_⟩, rfl⟩,
      ?_⟩, rfl⟩
    · rw [lower_mem] at hx ⊢
      simp [y]
      omega
    · simp [normSq, y]
    · change x 2 < x 2 + 1
      omega

end Neighbor
open Neighbor

/-- Each of the three families of rows loses one forward edge per row.
The factor two counts the two orientations of every remaining edge. -/
theorem oriented_layer {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t < 3*m) :
    oriented (layer m t) embed + 6 * (3*m+1-(m-t)) = 6*(layer m t).card := by
  change (edges m t t).card + _ = _
  rw [same_third]
  change 3 * (rowEdges m t).card + _ = _
  rw [row_split, row_card]
  have hc := card_filter_add_card_filter_not (s := layer m t) (terminal m t)
  rw [terminal_card hm ht] at hc
  omega

/-- Each source has three possible forward transfers. A zero coordinate
prevents precisely its own transfer, with t+1 such sources per coordinate
once the layer reaches the central band. -/
theorem between_layers {m t : ℕ} (hm : 1 ≤ m) (ht : 2*(t+1) < 3*m) :
    between (layer m t) (layer m (t+1)) embed + 3 * (if t < m then 0 else t+1) =
      3*(layer m t).card := by
  change (edges m t (t+1)).card + _ = _
  rw [next_third, forward_card]
  have hc := card_filter_add_card_filter_not (s := layer m t) (fun x => x 1 = 0)
  rw [zero_row hm (by omega)] at hc
  omega

end FCC

end NeighborsPart

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section ProjectionPart

/-!
# Projection lower bound on the contact deficit
Fixing two coordinates selects a root line. Every contact belongs to
precisely one of the six families. Each occupied line has at least one
site that cannot start a forward contact, even when the line has gaps.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

def proj (s : Finset Site) (i j : Fin 4) := s.image (fun x => (x i, x j))

def J (s : Finset Site) :=
  (proj s 0 1).card + (proj s 0 2).card + (proj s 0 3).card +
  (proj s 1 2).card + (proj s 1 3).card + (proj s 2 3).card

namespace Line

/-- An ordering of the four coordinates, certified through the sum functional. -/
def Order4 (i j k l : Fin 4) : Prop :=
  ∀ x : Site, level x = x i + x j + x k + x l

variable {i j k l : Fin 4} {s : Finset Site} {r : ℤ} {x y z : Site}

theorem norm_order (ho : Order4 i j k l) (x y : Site) :
    normSq x y = (x i - y i)^2 + (x j - y j)^2 + (x k - y k)^2 + (x l - y l)^2 :=
  ho (fun a => (x a - y a)^2)

noncomputable def fixed (s : Finset Site) (i j : Fin 4) :=
  (arrows s embed).filter (fun p => p.1 i = p.2 i ∧ p.1 j = p.2 j)

theorem mem_fixed :
    (x,y) ∈ fixed s i j ↔
      (x ∈ s ∧ y ∈ s ∧ sqDist (embed x) (embed y) = 1) ∧ (x i = y i ∧ x j = y j) := by
  rw [fixed, mem_filter, mem_arrows]

theorem swap (h : (x,y) ∈ fixed s i j) : (y,x) ∈ fixed s i j := by
  obtain ⟨⟨hx,hy,hd⟩,hi,hj⟩ := mem_fixed.mp h
  exact mem_fixed.mpr ⟨⟨hy,hx,(dist_comm_sq _ _).trans hd⟩,hi.symm,hj.symm⟩

theorem step (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r)
    (h : (x,y) ∈ fixed s i j) : (x k - y k)^2 = 1 := by
  obtain ⟨⟨hx,hy,hd⟩,hi,hj⟩ := mem_fixed.mp h
  have he := (hs _ hx).trans (hs _ hy).symm
  have hsq := (embed_contact he).mp hd
  rw [ho x, ho y] at he
  have hl : x l - y l = -(x k - y k) := by omega
  rw [norm_order ho, hi, hj, hl] at hsq
  linarith

theorem forward_step (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r)
    (h : (x,y) ∈ fixed s i j) (hk : x k < y k) : y k = x k + 1 := by
  have hsq := step ho hs h
  by_contra hn
  have : x k + 2 ≤ y k := by omega
  nlinarith

theorem dest_unique (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r)
    (hy : (x,y) ∈ fixed s i j) (hz : (x,z) ∈ fixed s i j)
    (hky : x k < y k) (hkz : x k < z k) : y = z := by
  have he := (forward_step ho hs hy hky).trans (forward_step ho hs hz hkz).symm
  obtain ⟨⟨_,hys,_⟩,hiy,hjy⟩ := mem_fixed.mp hy
  obtain ⟨⟨_,hzs,_⟩,hiz,hjz⟩ := mem_fixed.mp hz
  have hlev := (hs _ hys).trans (hs _ hzs).symm
  have hl := hlev
  rw [ho y, ho z] at hl
  have hly : y l = z l := by omega
  by_contra hn
  have hsq := normSq_ge_two hlev hn
  rw [norm_order ho, ← hiy, ← hiz, ← hjy, ← hjz, he, hly] at hsq
  norm_num at hsq

theorem two_sides (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r) :
    (fixed s i j).card = 2 * ((fixed s i j).filter fun p => p.1 k < p.2 k).card := by
  let P := fun p : Site × Site => p.1 k < p.2 k
  have h : ((fixed s i j).filter P).card = ((fixed s i j).filter fun p => ¬ P p).card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨swap hp, lt_asymm (show x k < y k from he)⟩
    · intro p _ q _ he
      simpa using congrArg Prod.swap he
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hn : x k ≠ y k := by
        intro hh
        have hsq := step ho hs hp
        rw [hh] at hsq
        norm_num at hsq
      change ¬ x k < y k at he
      exact ⟨(y,x), mem_filter.mpr ⟨swap hp, (show y k < x k by omega)⟩, rfl⟩
  have hc := card_filter_add_card_filter_not (s := fixed s i j) P
  rw [← h] at hc
  rw [two_mul]
  exact hc.symm

theorem line_bound (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r) :
    (fixed s i j).card + 2 * (proj s i j).card ≤ 2 * s.card := by
  classical
  let P := fun x : Site => ∃ y ∈ s, x i = y i ∧ x j = y j ∧ x k < y k
  let A := s.filter P
  let B := s.filter (fun x => ¬ P x)
  have hA : ((fixed s i j).filter fun p => p.1 k < p.2 k).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      obtain ⟨⟨hx,hy,_⟩,hi,hj⟩ := mem_fixed.mp hp
      exact mem_filter.mpr ⟨hx,y,hy,hi,hj,hk⟩
    · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
      change x = z at he
      subst z
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      obtain ⟨hq,hk'⟩ := mem_filter.mp hq
      rw [dest_unique ho hs hp hq hk hk']
  have hB : (proj s i j).card ≤ B.card := by
    have hsub : proj s i j ⊆ proj B i j := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      let F := s.filter (fun y => y i = x i ∧ y j = x j)
      have hF : F.Nonempty := ⟨x, mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
      obtain ⟨y,hy,hmax⟩ := exists_max_image F (fun z => z k) hF
      obtain ⟨hy,hi,hj⟩ := mem_filter.mp hy
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,?_⟩, Prod.ext hi hj⟩
      rintro ⟨z,hz,hiz,hjz,hk⟩
      have hzF : z ∈ F := mem_filter.mpr ⟨hz,hiz.symm.trans hi,hjz.symm.trans hj⟩
      exact (not_lt_of_ge (hmax z hzF)) hk
    exact (card_le_card hsub).trans card_image_le
  have hab : A.card + B.card = s.card := card_filter_add_card_filter_not (s := s) P
  rw [two_sides ho hs]
  omega

theorem one_fixed (h : normSq x y = 2) :
    (if x 0 = y 0 ∧ x 1 = y 1 then 1 else 0) +
    (if x 0 = y 0 ∧ x 2 = y 2 then 1 else 0) +
    (if x 0 = y 0 ∧ x 3 = y 3 then 1 else 0) +
    (if x 1 = y 1 ∧ x 2 = y 2 then 1 else 0) +
    (if x 1 = y 1 ∧ x 3 = y 3 then 1 else 0) +
    (if x 2 = y 2 ∧ x 3 = y 3 then 1 else 0) = (1 : ℕ) := by
  unfold normSq at h
  have h0 := sq_nonneg (x 0 - y 0)
  have h1 := sq_nonneg (x 1 - y 1)
  have h2 := sq_nonneg (x 2 - y 2)
  have h3 := sq_nonneg (x 3 - y 3)
  have a := Neighbor.sq_values (a := x 0) (b := y 0) (by omega)
  have b := Neighbor.sq_values (a := x 1) (b := y 1) (by omega)
  have c := Neighbor.sq_values (a := x 2) (b := y 2) (by omega)
  have d := Neighbor.sq_values (a := x 3) (b := y 3) (by omega)
  rcases a with ⟨ha,ua⟩ | ⟨ha,ua⟩ <;> rcases b with ⟨hb,ub⟩ | ⟨hb,ub⟩ <;>
    rcases c with ⟨hc,uc⟩ | ⟨hc,uc⟩ <;> rcases d with ⟨hd,ud⟩ | ⟨hd,ud⟩ <;>
    simp [ha,hb,hc,hd] <;> omega

theorem partition (hs : ∀ x ∈ s, level x = r) :
    oriented s embed =
      (fixed s 0 1).card + (fixed s 0 2).card + (fixed s 0 3).card +
      (fixed s 1 2).card + (fixed s 1 3).card + (fixed s 2 3).card := by
  unfold oriented
  rw [card_eq_sum_ones]
  simp only [fixed, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,hd⟩ := mem_arrows.mp hp
  exact (one_fixed ((embed_contact ((hs _ hx).trans (hs _ hy).symm)).mp hd)).symm

end Line

theorem projection_bound {s : Finset Site} {r : ℤ} (h : ∀ x ∈ s, level x = r) :
    oriented s embed + 2 * J s ≤ 12 * s.card := by
  have h01 := Line.line_bound (show Line.Order4 0 1 2 3 from fun _ => rfl) h
  have h02 := Line.line_bound (show Line.Order4 0 2 1 3 by intro x; unfold level; ring) h
  have h03 := Line.line_bound (show Line.Order4 0 3 1 2 by intro x; unfold level; ring) h
  have h12 := Line.line_bound (show Line.Order4 1 2 0 3 by intro x; unfold level; ring) h
  have h13 := Line.line_bound (show Line.Order4 1 3 0 2 by intro x; unfold level; ring) h
  have h23 := Line.line_bound (show Line.Order4 2 3 0 1 by intro x; unfold level; ring) h
  rw [Line.partition h, J]
  linarith only [h01, h02, h03, h12, h13, h23]

end FCC

end ProjectionPart


section BalancePart

/-!
A discrete reflection moves all sites on the far side of a coordinate
difference plane to the near side whenever the reflected site is empty.
The identities below are valid on the full four-dimensional integer grid.
-/

namespace FCC
open Finset

def flipAt (i j : Fin 4) (d : ℤ) (x : Site) : Site :=
  fun k => if k = i then x j + d else if k = j then x i - d else x k

def Balanced (s : Finset Site) : Prop :=
  ∀ x ∈ s, ∀ i j : Fin 4, i ≠ j → ∀ d : ℤ, 0 < d → d < x i - x j → flipAt i j d x ∈ s

namespace Balance

variable {i j : Fin 4} (h : i ≠ j) (d : ℤ)

private theorem total (f : Site) : level f = ∑ k, f k := by
  simp only [Fin.sum_univ_succ, level]
  change f 0 + f 1 + f 2 + f 3 = f 0 + (f 1 + (f 2 + (f 3 + 0)))
  ring

include h

private theorem two (f g : Site) (he : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    level f - level g = f i - g i + (f j - g j) := by
  rw [total, total, ← sum_sub_distrib]
  have es : ({i,j} : Finset (Fin 4)) ⊆ univ := subset_univ _
  rw [← sum_subset es, sum_pair h]
  intro k _ hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact sub_eq_zero.mpr (he k hn.1 hn.2)

theorem invol : Function.Involutive (flipAt i j d) := by
  intro x
  funext k
  by_cases hi : k = i
  · subst k; simp [flipAt, h.symm]
  by_cases hj : k = j
  · subst k; simp [flipAt, h.symm]
  simp [flipAt, hi, hj]

theorem same_level (x : Site) : level (flipAt i j d x) = level x := by
  apply sub_eq_zero.mp
  rw [two h _ _ (by intros k hi hj; simp [flipAt,hi,hj])]
  simp [flipAt,h.symm]; ring

theorem dist_identity (x y : Site) :
    normSq (flipAt i j d x) y - normSq x y =
      2*(x i - x j - d)*(y i - y j - d) := by
  change level (fun k => (flipAt i j d x k - y k)^2) -
    level (fun k => (x k - y k)^2) = _
  rw [two h _ _ (by intros k hi hj; simp [flipAt,hi,hj])]
  simp only [flipAt, if_true, if_false, h.symm]
  ring

theorem isom (x y : Site) :
    normSq (flipAt i j d x) (flipAt i j d y) = normSq x y := by
  apply sub_eq_zero.mp
  change level (fun k => (flipAt i j d x k - flipAt i j d y k)^2) -
    level (fun k => (x k - y k)^2) = 0
  rw [two h _ _ (by intros k hi hj; simp [flipAt,hi,hj])]
  simp only [flipAt, if_true, if_false, h.symm]
  ring

theorem outer_flip (x : Site) (hx : d < x i - x j) :
    ¬ d < flipAt i j d x i - flipAt i j d x j := by
  simp only [flipAt, if_true, if_false, h.symm]
  omega

omit h in
private theorem nonpos_dist {x y : Site} (he : normSq x y ≤ 0) : x = y := by
  unfold normSq at he
  have hs (k : Fin 4) : 0 ≤ (x k - y k)^2 := sq_nonneg _
  funext k
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have k0 := hs 0
  have k1 := hs 1
  have k2 := hs 2
  have k3 := hs 3
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

/-- At unit distance, a pair on opposite open sides of the plane
has to consist of two reflected images of each other. -/
theorem crossing (x y : Site) (hx : d < x i - x j) (hy : ¬ d < y i - y j)
    (hc : normSq x y = 2) : flipAt i j d y = y ∨ flipAt i j d x = y := by
  by_cases hy' : y i - y j = d
  · left
    funext k
    unfold flipAt
    split
    · subst k; omega
    · split
      · subst k; omega
      · rfl
  right
  apply nonpos_dist
  have h1 : 1 ≤ x i - x j - d := by omega
  have h2 : 1 ≤ -(y i - y j - d) := by omega
  have h3 := mul_le_mul h1 h2 (by norm_num) (by omega)
  linarith only [dist_identity h d x y, h3, hc]

theorem energy_drop (hd : 0 < d) (x : Site) (hx : d < x i - x j) :
    (normSq (flipAt i j d x) 0).toNat < (normSq x 0).toNat := by
  have e := dist_identity h d x 0
  simp only [Pi.zero_apply] at e
  have hp : 0 < (x i - x j - d)*d := mul_pos (by omega) hd
  have hn (a : Site) : 0 ≤ normSq a 0 := by
    unfold normSq
    positivity
  have : normSq (flipAt i j d x) 0 < normSq x 0 := by linarith only [e,hp]
  have := hn (flipAt i j d x)
  omega

end Balance
end FCC

end BalancePart


section DivergencePart

/-!
# Discrete divergence on the four-coordinate lattice

A tetrahedron based one level down counts a directed boundary edge
whenever exactly its starting vertex is present. The cost of its occupied
indices is bounded by the corresponding supporting value of the crystal.
-/

namespace FCC.Transport
open Finset

def root (i j : Fin 4) : Site :=
  fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)

noncomputable def delta (s : Finset Site) (v : Site) (f : Site → ℝ) : ℝ :=
  ∑ x ∈ s, (f x - f (x-v))

def InW (Y : Site → Fin 4 → ℝ) (B : ℝ) : Prop :=
  ∀ x, (∑ i, Y x i) = 0 ∧ (∀ i, |Y x i| ≤ 3*B/2) ∧
    ∀ i j, i ≠ j → |Y x i + Y x j| ≤ 2*B

theorem root_self (i : Fin 4) : root i i = 0 := by
  ext k; simp [root]

theorem root_add (i j k : Fin 4) : root i j + root j k = root i k := by
  ext a; simp [root]

theorem root_sub (i j k : Fin 4) : root i j - root k j = root i k := by
  ext a; simp [root]

theorem root_neg (i j : Fin 4) : -root i j = root j i := by
  ext a; simp [root]

variable {s : Finset Site} {r : ℤ} {i j k l : Fin 4}

def ends (s : Finset Site) (i j : Fin 4) := s.filter fun x => x+root i j ∉ s

private theorem same_other (ho : Line.Order4 i j k l) (t : Fin 4) (hi : t ≠ i) (hj : t ≠ j) :
    t = k ∨ t = l := by
  by_contra! hn
  have h := ho (fun u => if t = u then 1 else 0)
  have h' : level (fun u => if t = u then 1 else 0) = 1 := by
    fin_cases t <;> decide
  simp only [hi, hj, hn.1, hn.2, h', if_false] at h
  omega

private theorem end_extreme {x y : Site}
    (hs : ∀ z ∈ s, level z = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j) (hx : x ∈ ends s i j)
    (hy : y ∈ s) (hk : x k = y k) (hl : x l = y l) : y i ≤ x i := by
  obtain ⟨hxs, hxn⟩ := mem_filter.mp hx
  have hsum := (hs _ hxs).trans (hs _ hy).symm
  rw [ho x, ho y] at hsum
  have hgap : x j - x i ≤ 1 := by
    by_contra! hg
    have hmem := hb x hxs j i hne.symm (x j - x i - 1) (by omega) (by omega)
    apply hxn
    convert hmem using 1
    ext t
    by_cases ht : t = i
    · subst t; simp [root, flipAt, hne]; omega
    by_cases hu : t = j
    · subst t; simp [root, flipAt, hne.symm]; omega
    simp [root, flipAt, ht, hu]
  by_contra! h
  apply hxn
  by_cases hstep : y i = x i + 1
  · have he : x + root i j = y := by
      ext t
      by_cases ht : t = i
      · subst t; simp [root,hne,hstep]
      by_cases hu : t = j
      · subst t; simp [root,hne.symm]; omega
      simp [root,ht,hu]
      rcases same_other ho t ht hu with rfl | rfl <;> assumption
    rwa [he]
  · have hmem := hb y hy i j hne (x i + 1 - y j) (by omega) (by omega)
    convert hmem using 1
    ext t
    by_cases ht : t = i
    · subst t; simp [root, flipAt, hne]
    by_cases hu : t = j
    · subst t; simp [root, flipAt, hne.symm]; omega
    simp [root, flipAt, ht, hu]
    rcases same_other ho t ht hu with rfl | rfl <;> assumption

theorem ends_bound (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j) :
    (ends s i j).card ≤ (proj s k l).card := by
  apply card_le_card_of_injOn (fun x => (x k,x l))
  · intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  · intro x hx y hy he
    have hk : x k = y k := congrArg Prod.fst he
    have hl : x l = y l := congrArg Prod.snd he
    have hxs := (mem_filter.mp hx).1
    have hys := (mem_filter.mp hy).1
    have hi := end_extreme hs hb ho hne hx hys hk hl
    have hi' := end_extreme hs hb ho hne hy hxs hk.symm hl.symm
    have hsum := (hs _ hxs).trans (hs _ hys).symm
    rw [ho x, ho y] at hsum
    ext t
    by_cases h : t = i
    · subst t; omega
    by_cases h' : t = j
    · subst t; omega
    rcases same_other ho t h h' with rfl | rfl <;> assumption

private def baseSet (s : Finset Site) : Finset Site :=
  univ.biUnion (fun i : Fin 4 => s.image (fun x => x-root i 3))

private theorem base_mem {x : Site} (hx : x ∈ s) (i : Fin 4) :
    x-root i 3 ∈ baseSet s :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩

private theorem vertex_reindex (s : Finset Site) (Y : Site → Fin 4 → ℝ) (i : Fin 4) :
    (∑ t ∈ baseSet s, if t+root i 3 ∈ s then Y t i else 0) =
    ∑ x ∈ s, Y (x-root i 3) i := by
  rw [← sum_filter]
  apply sum_bij (fun t _ => t+root i 3)
  · intro t ht; exact (mem_filter.mp ht).2
  · intro t _ t' _ h; exact add_right_cancel h
  · intro x hx
    refine ⟨x-root i 3, mem_filter.mpr ⟨base_mem hx i,?_⟩, sub_add_cancel _ _⟩
    simpa using hx
  · intro t _; simp

private noncomputable def direct (s : Finset Site) (t : Site) (i j : Fin 4) : ℝ :=
  if t+root i 3 ∈ s ∧ t+root j 3 ∉ s then 1 else 0

private theorem direct_sum (s : Finset Site) (i j : Fin 4) :
    (∑ t ∈ baseSet s, direct s t i j) = ((ends s j i).card : ℝ) := by
  unfold direct
  rw [sum_boole]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply card_bij (fun t _ => t+root i 3)
  · intro t ht
    obtain ⟨_,ha,hb⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ha,?_⟩
    have he : root i 3 + root j i = root j 3 := by rw [add_comm,root_add]
    rwa [add_assoc,he]
  · intro t _ t' _ h
    exact add_right_cancel h
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    refine ⟨x-root i 3, mem_filter.mpr ⟨base_mem ha i,by simpa using ha,?_⟩, sub_add_cancel _ _⟩
    rwa [sub_add_eq_add_sub, add_sub_assoc, root_sub]

private noncomputable def cut (s : Finset Site) (t : Site) (i j : Fin 4) : ℝ :=
  (direct s t i j + direct s t j i)/2

private theorem cut_sum (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j) :
    (∑ t ∈ baseSet s, cut s t i j) ≤ ((proj s k l).card : ℝ) := by
  have hoj : Line.Order4 j i k l := by intro x; rw [ho x, add_comm (x j)]
  have ha : ((ends s i j).card : ℝ) ≤ (proj s k l).card := by
    exact_mod_cast ends_bound hs hb ho hne
  have hb' : ((ends s j i).card : ℝ) ≤ (proj s k l).card := by
    exact_mod_cast ends_bound hs hb hoj hne.symm
  unfold cut
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, direct_sum]
  linarith only [ha,hb']

private noncomputable def totalCut (s : Finset Site) (t : Site) :=
  cut s t 0 1 + cut s t 0 2 + cut s t 0 3 + cut s t 1 2 + cut s t 1 3 + cut s t 2 3

private theorem total_bound (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) :
    (∑ t ∈ baseSet s, totalCut s t) ≤ (J s : ℝ) := by
  have h01 := cut_sum hs hb (show Line.Order4 0 1 2 3 from fun _ => rfl) (by decide)
  have h02 := cut_sum hs hb (show Line.Order4 0 2 1 3 by intro x; unfold level; ring) (by decide)
  have h03 := cut_sum hs hb (show Line.Order4 0 3 1 2 by intro x; unfold level; ring) (by decide)
  have h12 := cut_sum hs hb (show Line.Order4 1 2 0 3 by intro x; unfold level; ring) (by decide)
  have h13 := cut_sum hs hb (show Line.Order4 1 3 0 2 by intro x; unfold level; ring) (by decide)
  have h23 := cut_sum hs hb (show Line.Order4 2 3 0 1 by intro x; unfold level; ring) (by decide)
  simp only [totalCut, sum_add_distrib, J, Nat.cast_add]
  linarith only [h01,h02,h03,h12,h13,h23]

set_option maxHeartbeats 1200000 in
private theorem support (s : Finset Site) (t : Site) {Y : Site → Fin 4 → ℝ} {B : ℝ}
    (hY : InW Y B) :
    -(∑ i, if t + root i 3 ∈ s then Y t i else 0) ≤ B * totalCut s t := by
  obtain ⟨he,hs,hp⟩ := hY t
  rw [Fin.sum_univ_four] at he ⊢
  have ha := abs_le.mp (hs 0)
  have hb := abs_le.mp (hs 1)
  have hc := abs_le.mp (hs 2)
  have hd := abs_le.mp (hs 3)
  have ha01 := abs_le.mp (hp 0 1 (by decide))
  have ha02 := abs_le.mp (hp 0 2 (by decide))
  have ha03 := abs_le.mp (hp 0 3 (by decide))
  by_cases h0 : t+root 0 3 ∈ s <;> by_cases h1 : t+root 1 3 ∈ s <;>
    by_cases h2 : t+root 2 3 ∈ s <;> by_cases h3 : t+root 3 3 ∈ s <;>
    simp [totalCut, cut, direct, h0,h1,h2,h3] <;> linarith

theorem divergence {Y : Site → Fin 4 → ℝ} {B : ℝ}
    (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) (hB : 0 ≤ B) (hY : InW Y B) :
    (∑ i : Fin 4, delta s (root i 3) (fun x => Y x i)) ≤ B * J s := by
  calc
    _ = -(∑ t ∈ baseSet s, ∑ i, if t+root i 3 ∈ s then Y t i else 0) := by
      unfold delta
      simp only [sum_sub_distrib]
      rw [sum_comm (s := univ) (t := s), sum_comm (s := baseSet s) (t := univ)]
      simp only [vertex_reindex, (fun x => (hY x).1), sum_const_zero, zero_sub]
    _ ≤ B*(∑ t ∈ baseSet s, totalCut s t) := by
      rw [← sum_neg_distrib, mul_sum]
      exact sum_le_sum fun t _ => support s t hY
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_bound hs hb) hB

private theorem vertex_reindex' (s : Finset Site) (f : Site → ℝ) (i j : Fin 4) :
    (∑ t ∈ baseSet s, if t+root i 3 ∈ s then f (t+root j 3) else 0) =
    ∑ x ∈ s, f (x-root i j) := by
  have he (x : Site) : x - root i 3 + root j 3 = x - root i j := by
    rw [← root_sub i 3 j, sub_sub_eq_add_sub, sub_add_eq_add_sub]
  simpa only [he] using vertex_reindex s (fun t _ => f (t+root j 3)) i

theorem delta_abs (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j)
    {f : Site → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    |delta s (root i j) f| ≤ 2*M*(proj s k l).card := by
  have hj : (∑ t ∈ baseSet s, if t+root j 3 ∈ s then f (t+root j 3) else 0) =
      ∑ x ∈ s, f x := by simpa only [root_self, sub_zero] using vertex_reindex' s f j j
  rw [delta, sum_sub_distrib, ← hj, ← vertex_reindex' s f i j, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (cut_sum hs hb ho hne) (show 0 ≤ 2*M by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have h := hf (t + root j 3)
  by_cases hi : t + root i 3 ∈ s <;> by_cases hj' : t + root j 3 ∈ s <;>
    simp [cut, direct, hi, hj'] <;> linarith

noncomputable def grouped (s : Finset Site) (Y : Site → Fin 4 → ℝ) : ℝ :=
  delta s (root 1 3) (fun x => Y x 0 + Y x 1) +
  delta s (root 0 1) (fun x => Y x 0) + delta s (root 2 3) (fun x => Y x 2)

def shift (Y : Site → Fin 4 → ℝ) (u : Site) := fun x => Y (x-u)

theorem InW.shift {Y : Site → Fin 4 → ℝ} {B : ℝ} (hY : InW Y B) (u : Site) :
    InW (Transport.shift Y u) B := fun x => hY (x-u)

private theorem grouped_eq (s : Finset Site) (Y : Site → Fin 4 → ℝ) :
    grouped s Y = (∑ i,delta s (root i 3) (fun x => Y x i)) +
    delta s (root 0 1) (fun x=>Y x 0) - delta s (root 0 1) (fun x=>Y (x-root 1 3) 0) := by
  rw [Fin.sum_univ_four, grouped]
  simp only [delta, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [root_self,sub_zero,sub_sub,root_add]
  ring

theorem delta_add (s : Finset Site) (u v : Site) (f : Site → ℝ) :
    delta s (u+v) f = delta s u f + delta s v (fun x => f (x-u)) := by
  simp only [delta, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [sub_sub, add_comm v]
  ring

theorem delta01 (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    {f : Site → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    |delta s (root 0 1) f| ≤ M * J s := by
  have ha := delta_abs hs hb (show Line.Order4 0 1 2 3 from fun _ => rfl) (by decide) hM hf
  have hb' : |delta s (root 0 1) f| ≤ 2*M*(proj s 1 3).card + 2*M*(proj s 0 3).card := by
    rw [← root_add 0 2 1, delta_add]
    apply (abs_add_le _ _).trans
    exact add_le_add
      (delta_abs hs hb (show Line.Order4 0 2 1 3 by intro x; unfold level; ring) (by decide) hM hf)
      (delta_abs hs hb (show Line.Order4 2 1 0 3 by intro x; unfold level; ring) (by decide) hM
        (fun x => hf (x-root 0 2)))
  have hc : 0 ≤ M * ((proj s 0 1).card + (proj s 0 2).card + (proj s 1 2).card : ℝ) :=
    by positivity
  simp only [J,Nat.cast_add]
  linarith only [ha,hb',hc]

theorem shift_succ (Y : Site → Fin 4 → ℝ) (u : Site) (n : ℕ) (x : Site) :
    shift Y (n • u) (x-u) = shift Y ((n+1) • u) x := by
  unfold shift
  rw [sub_sub, add_comm u, succ_nsmul]

theorem grouped_divergence {Y : Site → Fin 4 → ℝ} {B : ℝ}
    (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) (hB : 0 ≤ B) (hY : InW Y B) (R : ℕ) :
    (∑ n ∈ range R, grouped s (shift Y (n • root 1 3))) ≤
      ((R : ℝ)+3) * B * J s := by
  let F := fun n : ℕ => delta s (root 0 1) (fun x => shift Y (n • root 1 3) x 0)
  have hF (n : ℕ) : |F n| ≤ 3*B/2 * J s :=
    delta01 hs hb (by positivity) (fun x => ((hY.shift (n • root 1 3) x).2.1 0))
  have aux (n : ℕ) : grouped s (shift Y (n • root 1 3)) ≤ B * J s - (F (n+1) - F n) := by
    rw [grouped_eq]
    simp only [shift_succ]
    have h := divergence hs hb hB (hY.shift (n • root 1 3))
    unfold F
    linarith
  apply (sum_le_sum (fun n _ => aux n)).trans
  rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul]
  linarith only [(abs_le.mp (hF R)).1,(abs_le.mp (hF 0)).2]

end FCC.Transport

end DivergencePart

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

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section StabilityPart

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC


/-! We retain the measured population N as a free parameter.
    We record the two extra integrality conditions on the edge and
    singleton counts used in the sharp comparison. -/

namespace Fit

/-- Size of the nominal unreflected polytope. -/
noncomputable def nominal (m : ℝ) : ℝ := 16*m^3 + 15*m^2 + 6*m + 1

/-- Contact deficit of the nominal polytope. -/
noncomputable def base (m : ℝ) : ℝ := 48*m^2 + 30*m + 6

/-- The two terms in the expansion of the projection count. -/
noncomputable def quad (u x : ℝ) : ℝ := -x + 3*u^2/8
noncomputable def lin (z u : ℝ) : ℝ := z - 3*u/2

end Fit

open Fit

/-- Discrete input to the last step of the proof.  P and J denote the
population and projection sum of the fitted polytope.  E counts sites in
the symmetric difference.  The signed population discrepancy is σ.
The variables u, x, T denote the singleton/triple sum, quadratic energy,
and norm of the translated support shifts.  H is the population remainder.
The last line is the stability estimate after multiplication by m and
using D ≥ J(S). -/
def Fitted (m N D : ℝ) : Prop :=
  ∃ (z : ℤ) (u x T H E P J σ : ℝ),
    (∃ a : ℤ, u = a) ∧ (∃ b : ℤ, J = b) ∧
    |(z : ℝ)| ≤ 3*m/50 ∧
    ((z : ℝ) - 9*u/2)^2 ≤ 6*x ∧
    (T = 0 ∨ 1 ≤ T) ∧ T ≤ 3*m/100 ∧
    T^2 ≤ 2*x + (z : ℝ)^2/28 + 6 ∧
    |H| ≤ 78*T^3/25 + 29*T^2 + 25*T ∧
    J = base m + 2*m*z + quad u x + lin z u ∧
    P = nominal m + m^2*z + m*(quad u x + lin z u) + H ∧
    σ = N - P ∧ |σ| ≤ E ∧
    2*σ + 3*E/10 ≤ m*(D-J)

namespace Fit

/-- The bound on the signed sum of the six pair deviations follows from
the sum of their squares without taking a square root. -/
theorem six_deviations {a b c d e f x : ℝ}
    (h : a^2 + b^2 + c^2 + d^2 + e^2 + f^2 ≤ x) :
    (a+b+c+d+e+f)^2 ≤ 6*x := by
  linarith only [h,
    sq_nonneg (5*a-b-c-d-e-f), sq_nonneg (5*b-a-c-d-e-f),
    sq_nonneg (5*c-a-b-d-e-f), sq_nonneg (5*d-a-b-c-e-f),
    sq_nonneg (5*e-a-b-c-d-f), sq_nonneg (5*f-a-b-c-d-e)]

/-- Complete squares to bound both polynomial corrections. -/
theorem corrections {z u x : ℝ} (hr : (z - 9*u/2)^2 ≤ 6*x) :
    -x ≤ quad u x ∧ quad u x ≤ -7*x/9 + z^2/27 ∧
    |lin z u| ≤ z^2/10 + x/10 + 3 := by
  unfold quad lin
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [sq_nonneg u]
  · linarith only [hr, sq_nonneg (2*z - 9*u/2)]
  · linarith only [hr, sq_nonneg (z+10/3), sq_nonneg (z - 9*u/2 + 10)]
  · linarith only [hr, sq_nonneg (z-10/3), sq_nonneg (z - 9*u/2 - 10)]

/-- Absorb the cubic remainder using the size bound on T. -/
theorem remainder {m T x z H : ℝ} (hm : 10000 ≤ m)
    (hi : T = 0 ∨ 1 ≤ T) (ht : T ≤ 3*m/100)
    (htx : T^2 ≤ 2*x + z^2/28 + 6)
    (hh : |H| ≤ 78*T^3/25 + 29*T^2 + 25*T) :
    |H/m| ≤ x/5 + z^2/250 + 3/5 := by
  have hm0 : 0 < m := by linarith only [hm]
  have ht2 : T ≤ T^2 := by
    rcases hi with rfl | h
    · norm_num
    · linarith only [h, sq_nonneg (T-1)]
  have hstep : |H| ≤ T^2*m/10 := by
    linarith only [hh, ht2, mul_le_mul_of_nonneg_right ht (sq_nonneg T),
      mul_le_mul_of_nonneg_right hm (sq_nonneg T), sq_nonneg T]
  rw [abs_div, abs_of_pos hm0]
  apply (div_le_iff₀ hm0).mpr
  linarith only [hstep, mul_le_mul_of_nonneg_right htx hm0.le,
    mul_nonneg (sq_nonneg z) hm0.le]

end Fit
end FCC
end StabilityPart

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section SupportPart
namespace FCC.Fit

/-! Algebra of the fourteen support shifts.
The six coordinates of a pair vector are in the order 01, 02, 03, 12, 13, 23.
The opposite pair occurs at the index obtained by reversing this order. -/

noncomputable section

def pairSum (v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![v 0 + v 1, v 0 + v 2, v 0 + v 3, v 1 + v 2, v 1 + v 3, v 2 + v 3]

def oppositeSum (v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![v 2 + v 3, v 1 + v 3, v 1 + v 2, v 0 + v 3, v 0 + v 2, v 0 + v 1]

def pairProd (v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![v 0 * v 1, v 0 * v 2, v 0 * v 3, v 1 * v 2, v 1 * v 3, v 2 * v 3]

def weighted (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  3 * (∑ i, (p i + q i)) + ∑ j, r j

def deviation (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) (j : Fin 6) : ℝ :=
  r j - (pairSum p j + oppositeSum q j)/2

def energy (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ i, (p i + q i - (∑ k, (p k + q k))/4)^2) +
    3*(∑ i, (p i - q i))^2/8 + ∑ j, (deviation p q r j)^2

def directQuad (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ j, pairProd (fun i => p i + q i) j) -
    (∑ j, ((pairSum p j - r j)^2 + (oppositeSum q j - r j)^2))/2

/-- The quadratic identity obtained by completing six squares. -/
theorem direct_quad_eq (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    directQuad p q r = quad (∑ i, (p i + q i)) (energy p q r) := by
  simp [directQuad, quad, energy, deviation, pairSum, oppositeSum, pairProd,
    Fin.sum_univ_six, Fin.sum_univ_four]
  ring

theorem deviation_sum (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    weighted p q r - 9*(∑ i, (p i + q i))/2 = ∑ j, deviation p q r j := by
  simp [weighted, deviation, pairSum, oppositeSum, Fin.sum_univ_six, Fin.sum_univ_four]
  ring

theorem energy_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    (weighted p q r - 9*(∑ i, (p i + q i))/2)^2 ≤ 6*energy p q r := by
  rw [deviation_sum, Fin.sum_univ_six]
  apply six_deviations
  unfold energy
  rw [Fin.sum_univ_six]
  exact le_add_of_nonneg_left (by positivity)

/-- Sum of six cut rectangle counts.  Lower cuts have already been
reindexed by opposite pairs. -/
def rectangles (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  ∑ j, (pairProd (fun i => 3*m + p i + q i + 1) j -
    (m + pairSum p j - r j)*(m + pairSum p j - r j + 1)/2 -
    (m + oppositeSum q j - r j)*(m + oppositeSum q j - r j + 1)/2)

/-- Exact projection polynomial, retaining the linear lattice correction. -/
theorem rectangles_eq (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    rectangles m p q r =
      base m + 2*m*weighted p q r + quad (∑ i, (p i + q i)) (energy p q r) +
        lin (weighted p q r) (∑ i, (p i + q i)) := by
  rw [← direct_quad_eq]
  simp [rectangles, base, weighted, lin, directQuad, pairProd, pairSum, oppositeSum,
    Fin.sum_univ_four, Fin.sum_univ_six]
  ring

def residual (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (p i - q i - (∑ k, (p k - q k))/4)/2

def normSq (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ i, (p i ^ 2 + q i ^ 2)) + (∑ j, r j ^ 2)

/-- Squared length bound for shifts after an integer translation. -/
theorem translated_norm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    (h : (∑ i, (residual p q i)^2) ≤ 1) :
    normSq p q r ≤ 2*energy p q r + (weighted p q r)^2/28 + 6 := by
  have hid :
      2*energy p q r + (weighted p q r)^2/28 + 6*(∑ i, (residual p q i)^2)
        - normSq p q r =
      3*(∑ i, (p i + q i - (∑ k, (p k + q k))/4)^2)/2 +
      5*(∑ i, (p i - q i))^2/8 +
      (∑ j, (deviation p q r j - pairSum (residual p q) j)^2) +
      (weighted p q r - 7*(∑ i, (p i + q i)))^2/28 := by
    simp [energy, weighted, normSq, residual, deviation, pairSum, oppositeSum,
      Fin.sum_univ_six, Fin.sum_univ_four]
    ring
  have hnn :
      0 ≤ 2*energy p q r + (weighted p q r)^2/28 + 6*(∑ i, (residual p q i)^2)
        - normSq p q r := by
    rw [hid]
    positivity
  linarith only [hnn, h]

/-- A centered vector of coordinate range at most one has squared
length at most one in dimension four. -/
theorem residual_bound (p q : Fin 4 → ℝ) (a b : ℝ)
    (h : ∀ i, a ≤ residual p q i ∧ residual p q i ≤ b) (hw : b-a ≤ 1) :
    (∑ i, (residual p q i)^2) ≤ 1 := by
  have hz : (∑ i, residual p q i) = 0 := by
    simp [residual, Fin.sum_univ_four]
    ring
  have hbox : 0 ≤ ∑ i, (residual p q i - a)*(b - residual p q i) := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (h i).1) (sub_nonneg.mpr (h i).2)
  have h0 : 0 ≤ b - a := sub_nonneg.mpr ((h 0).1.trans (h 0).2)
  have h1 : (b-a)^2 ≤ 1 := by
    linarith only [hw, mul_le_mul_of_nonneg_right hw h0]
  rw [Fin.sum_univ_four] at hz hbox ⊢
  linarith only [hbox, h1, sq_nonneg (a+b), congrArg (fun t => (a+b)*t) hz]

/-- Weighted shifts are integral whenever the fourteen levels are. -/
theorem weighted_integral (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) :
    ∃ z : ℤ, weighted (fun i => p i) (fun i => q i) (fun j => r j) = (z : ℝ) := by
  refine ⟨3 * (∑ i, (p i + q i)) + ∑ j, r j, ?_⟩
  simp [weighted]

def reals {n : ℕ} (p : Fin n → ℤ) : Fin n → ℝ := fun i => p i

theorem norm_integral (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) {T : ℝ}
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r)) :
    T = 0 ∨ 1 ≤ T := by
  rcases ht0.eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  let n := (∑ i, (p i ^ 2 + q i ^ 2)) + (∑ j, r j ^ 2)
  have hn : (n : ℝ) = T^2 := by simp [n, ht, normSq, reals]
  have hnp : 0 < (n : ℝ) := by rw [hn]; exact sq_pos_of_pos h
  have hni : 0 < n := by exact_mod_cast hnp
  have hn1 : 1 ≤ n := by omega
  have ht1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  by_contra! hlt
  linarith only [hn, ht1, hlt, mul_lt_mul_of_pos_left hlt h]

/-- Turn integer support data into the hypotheses for the final
obstruction.  The six rectangle counts are the input projection sum,
and the last inequality is the local loss estimate. -/
theorem of_support (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ)
    {m N D T H E P σ : ℝ}
    (hz : |weighted (reals p) (reals q) (reals r)| ≤ 3*m/50)
    (hr : (∑ i, (residual (reals p) (reals q) i)^2) ≤ 1)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r))
    (htm : T ≤ 3*m/100)
    (hh : |H| ≤ 78*T^3/25 + 29*T^2 + 25*T)
    (hp : P = nominal m + m^2*weighted (reals p) (reals q) (reals r) +
      m*(directQuad (reals p) (reals q) (reals r) +
        lin (weighted (reals p) (reals q) (reals r)) (∑ i, (reals p i + reals q i))) + H)
    (hs : σ = N - P)
    (hw : |σ| ≤ E)
    (hd : 2*σ + 3*E/10 ≤ m*(D-rectangles m (reals p) (reals q) (reals r)))
    (hint : ∃ b : ℤ, rectangles m (reals p) (reals q) (reals r) = b) :
    Fitted m N D := by
  obtain ⟨z, he⟩ := weighted_integral p q r
  change weighted (reals p) (reals q) (reals r) = (z : ℝ) at he
  refine ⟨z, ∑ i, (reals p i + reals q i), energy (reals p) (reals q) (reals r),
    T, H, E, P, rectangles m (reals p) (reals q) (reals r), σ,
    ?_, hint, ?_, ?_, norm_integral p q r ht0 ht, htm, ?_, hh, ?_, ?_, hs, hw, hd⟩
  · refine ⟨∑ i, (p i + q i), ?_⟩
    simp [reals]
  · rwa [← he]
  · rw [← he]
    exact energy_bound _ _ _
  · rw [ht, ← he]
    exact translated_norm _ _ _ hr
  · rw [← he]
    exact rectangles_eq _ _ _ _
  · rw [← he, ← direct_quad_eq]
    exact hp

end

end FCC.Fit

namespace FCC.Fit

/-- Balanced nearest integer translation, on the scale of eighths.
The sum of the four integer corrections must vanish. -/
theorem balanced_shift (a : Fin 4 → ℤ) :
    ∃ v : Fin 4 → ℤ, (∑ i, v i) = 0 ∧
      ∀ i j, a i - 8*v i - (a j - 8*v j) ≤ 8 := by
  let score (v : Fin 4 → ℤ) := ∑ i, (a i - 8*v i)^2
  let values (z : ℤ) := ∃ v : Fin 4 → ℤ, (∑ i, v i) = 0 ∧ z = score v
  have hb : ∃ b, ∀ z, values z → b ≤ z := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : ∃ z, values z := ⟨score 0, 0, by simp, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hmin⟩ := Int.exists_least_of_bdd hb he
  refine ⟨v, hv, ?_⟩
  intro i j
  by_cases hij : i = j
  · simp [hij]
  let w (k : Fin 4) := v k + (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hw : (∑ k, w k) = 0 := by
    simp [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, hv]
  have hstep : score w =
      score v + (64 - 16*(a i - 8*v i)) + (64 + 16*(a j - 8*v j)) := by
    calc
      score w = ∑ k, ((a k - 8*v k)^2 +
          (if k = i then 64 - 16*(a k - 8*v k) else 0) +
          (if k = j then 64 + 16*(a k - 8*v k) else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        by_cases hi : k = i
        · subst k
          simp [w, hij]
          ring
        by_cases hj : k = j
        · subst k
          simp [w, hi]
          ring
        simp [w, hi, hj]
      _ = _ := by simp [Finset.sum_add_distrib, score]
  have hopt := hmin (score w) ⟨w, hw, rfl⟩
  linarith only [hstep, hopt]

/-- There is always a sum-zero integer translation placing the four
residuals inside an interval of length one. -/
theorem integer_translation (p q : Fin 4 → ℤ) :
    ∃ v : Fin 4 → ℤ, (∑ i, v i) = 0 ∧
      (∑ i, (residual (reals (p-v)) (reals (q+v)) i)^2) ≤ 1 := by
  obtain ⟨v, hv, h⟩ := balanced_shift (fun i => 4*(p i - q i))
  refine ⟨v, hv, ?_⟩
  let z := residual (reals (p-v)) (reals (q+v))
  obtain ⟨i, _, hlo⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  obtain ⟨j, _, hhi⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  apply residual_bound _ _ (z i) (z j) (fun k =>
    ⟨hlo k (Finset.mem_univ _), hhi k (Finset.mem_univ _)⟩)
  have hji : 4*((p j : ℝ) - q j) - 8*v j -
      (4*((p i : ℝ) - q i) - 8*v i) ≤ 8 := by exact_mod_cast h j i
  simp only [z, residual, reals, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
  linarith only [hji]

/-- The linear and quadratic data survive a common translation. -/
theorem invariant (p q v : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    (hv : (∑ i, v i) = 0) :
    weighted (p-v) (q+v) (r-pairSum v) = weighted p q r ∧
    energy (p-v) (q+v) (r-pairSum v) = energy p q r ∧
    (∑ i, ((p-v) i + (q+v) i)) = ∑ i, (p i + q i) := by
  have hy (i : Fin 4) : (p-v) i + (q+v) i = p i + q i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hd : (∑ i, ((p-v) i - (q+v) i)) = ∑ i, (p i - q i) := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hv]
  have hdev (j : Fin 6) :
      deviation (p-v) (q+v) (r-pairSum v) j = deviation p q r j := by
    rw [Fin.sum_univ_four] at hv
    fin_cases j <;>
      simp [deviation, pairSum, oppositeSum] <;> linarith only [hv]
  refine ⟨?_, ?_, by simp only [hy]⟩
  · simp only [weighted, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_four] at hv
    simp [pairSum, Fin.sum_univ_six]
    linarith only [hv]
  · simp only [energy, hy, hd, hdev]

/-- Energy and weighted shift bounds before the controlled translation.
The cap e bounds each of the fourteen original fitted levels. -/
theorem initial_bounds (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {e : ℝ} (hp : ∀ i, |p i| ≤ e) (hq : ∀ i, |q i| ≤ e)
    (hr : ∀ j, |r j| ≤ e) :
    |weighted p q r| ≤ 30*e ∧ energy p q r ≤ 94*e^2 := by
  have hsum {n : ℕ} (s : Fin n → ℝ) (h : ∀ i, |s i| ≤ e) :
      |∑ i, s i| ≤ n*e := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hp4 : |∑ i, p i| ≤ 4*e := by simpa using hsum p hp
  have hq4 : |∑ i, q i| ≤ 4*e := by simpa using hsum q hq
  have hr6 : |∑ j, r j| ≤ 6*e := by simpa using hsum r hr
  constructor
  · unfold weighted
    rw [Finset.sum_add_distrib]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hp4).1, (abs_le.mp hp4).2,
      (abs_le.mp hq4).1, (abs_le.mp hq4).2, (abs_le.mp hr6).1, (abs_le.mp hr6).2]
  have hy (i : Fin 4) : (p i + q i)^2 ≤ 4*e^2 := by
    have hi : |p i + q i| ≤ 2*e := by
      linarith only [abs_add_le (p i) (q i), hp i, hq i]
    linarith only [sq_le_sq.mpr (hi.trans (le_abs_self _))]
  have hy4 : (∑ i, (p i + q i - (∑ k, (p k + q k))/4)^2) ≤ 16*e^2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    linarith only [hy 0, hy 1, hy 2, hy 3,
      sq_nonneg ((p 0 + q 0) + (p 1 + q 1) + (p 2 + q 2) + (p 3 + q 3))]
  have hd : (∑ i, (p i - q i))^2 ≤ 64*e^2 := by
    rw [Finset.sum_sub_distrib]
    have h : |(∑ i, p i) - ∑ i, q i| ≤ 8*e := by
      linarith only [abs_sub (∑ i, p i) (∑ i, q i), hp4, hq4]
    linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))]
  have hpair (a b : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e) :
      |a+b| ≤ 2*e := by linarith only [abs_add_le a b, ha, hb]
  have hdev (j : Fin 6) : (deviation p q r j)^2 ≤ 9*e^2 := by
    have hu : |pairSum p j| ≤ 2*e := by
      fin_cases j <;> simp [pairSum] <;> apply hpair _ _ (hp _) (hp _)
    have hl : |oppositeSum q j| ≤ 2*e := by
      fin_cases j <;> simp [oppositeSum] <;> apply hpair _ _ (hq _) (hq _)
    have hm : |deviation p q r j| ≤ 3*e := by
      unfold deviation
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hr j)).1, (abs_le.mp (hr j)).2,
        (abs_le.mp hu).1, (abs_le.mp hu).2, (abs_le.mp hl).1, (abs_le.mp hl).2]
    linarith only [sq_le_sq.mpr (hm.trans (le_abs_self _))]
  have hr2 : (∑ j, (deviation p q r j)^2) ≤ 54*e^2 := by
    rw [Fin.sum_univ_six]
    linarith only [hdev 0, hdev 1, hdev 2, hdev 3, hdev 4, hdev 5]
  unfold energy
  linarith only [hy4, hd, hr2]

/-- The norm after balancing is small compared to the side length m. -/
theorem small_norm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {e m T : ℝ} (hp : ∀ i, |p i| ≤ e) (hq : ∀ i, |q i| ≤ e)
    (hr : ∀ j, |r j| ≤ e) (he : 2 ≤ e) (hem : 500*e ≤ m)
    (v : Fin 4 → ℝ) (hv : (∑ i, v i) = 0)
    (hz : (∑ i, (residual (p-v) (q+v) i)^2) ≤ 1)
    (ht : T^2 = normSq (p-v) (q+v) (r-pairSum v)) :
    |weighted (p-v) (q+v) (r-pairSum v)| ≤ 3*m/50 ∧ T ≤ 3*m/100 := by
  obtain ⟨hw, hx⟩ := initial_bounds p q r hp hq hr
  obtain ⟨hwv, hxv, _⟩ := invariant p q v r hv
  have hnorm := translated_norm (p-v) (q+v) (r-pairSum v) hz
  rw [← ht, hxv, hwv] at hnorm
  rw [hwv]
  refine ⟨by linarith only [hw, hem], ?_⟩
  have hs : T^2 ≤ (15*e)^2 := by
    linarith only [hnorm, hx, sq_le_sq.mpr (hw.trans (le_abs_self _)),
      sq_nonneg (e-2), he]
  have h15 : T ≤ 15*e := by
    have h : |T| ≤ |15*e| := sq_le_sq.mp hs
    rw [abs_of_nonneg (by linarith only [he] : 0 ≤ 15*e)] at h
    exact (le_abs_self _).trans h
  linarith only [h15, hem]

end FCC.Fit

namespace FCC.Fit

private theorem abs_of_sq_bound {a b : ℝ} (hb : 0 ≤ b) (ha : a^2 ≤ b^2) :
    |a| ≤ b := by
  have h := sq_le_sq.mp ha
  rwa [abs_of_nonneg hb] at h

private theorem three_term (a b r : ℝ) :
    (a+b-r)^2 ≤ 5*(a^2+b^2+2*r^2)/2 := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a+b+4*r)]

private theorem high_low (a b r : ℝ) :
    (a+b-r)^2 ≤ 4*(a^2+b^2)+2*r^2 := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a+b+r)]

/-- Error in one singleton layer, or its complementary triple, from
the formula counting nonnegative triples subject to three caps. -/
theorem singleton_error (m p a b c r s t T : ℝ) (ht : 0 ≤ T)
    (hn : p^2 + a^2 + b^2 + c^2 + r^2 + s^2 + t^2 ≤ T^2) :
    let H := 3*m + a+b+c-p
    let d₁ := r-p+a
    let d₂ := s-p+b
    let d₃ := t-p+c
    let f := (H+2)*(H+1)/2 -
      (H-2*m-d₁+1)*(H-2*m-d₁)/2 -
      (H-2*m-d₂+1)*(H-2*m-d₂)/2 -
      (H-2*m-d₃+1)*(H-2*m-d₃)/2
    |f - (3*m^2 + m*(3+d₁+d₂+d₃))| ≤ 5*T^2/2 + 3*T + 1 := by
  have hd : (a+b+c-p)^2 ≤ 4*T^2 := by
    linarith only [hn, sq_nonneg r, sq_nonneg s, sq_nonneg t,
      sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a+p),
      sq_nonneg (b-c), sq_nonneg (b+p), sq_nonneg (c+p)]
  have hg : (b+c-r)^2 + (a+c-s)^2 + (a+b-t)^2 ≤ 5*T^2 := by
    linarith only [hn, sq_nonneg p, three_term b c r, three_term a c s,
      three_term a b t]
  have h6 : |a+b+c+r+s+t| ≤ 3*T := by
    apply abs_of_sq_bound (by positivity)
    have h := six_deviations (a := a) (b := b) (c := c)
      (d := r) (e := s) (f := t) (x := T^2) (by linarith only [hn, sq_nonneg p])
    linarith only [h, sq_nonneg T]
  have hp : |p| ≤ T := by
    apply abs_of_sq_bound ht
    linarith only [hn, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg r,
      sq_nonneg s, sq_nonneg t]
  dsimp only
  apply abs_le.mpr
  constructor
  · linarith only [hg, sq_nonneg (a+b+c-p), (abs_le.mp h6).1, (abs_le.mp hp).2]
  · linarith only [hd, sq_nonneg T, sq_nonneg (b+c-r), sq_nonneg (a+c-s),
      sq_nonneg (a+b-t), (abs_le.mp h6).2, (abs_le.mp hp).1]

/-- Error in one pair layer from its product count. -/
theorem pair_error (m a b c d r T : ℝ) (ht : 0 ≤ T)
    (hn : a^2 + b^2 + c^2 + d^2 + r^2 ≤ T^2) :
    let α := a+b-r
    let γ := c+d-r
    |(m+1+α)*(m+1+γ) - (m^2 + m*(2+α+γ))| ≤ 5*T^2/2 + 3*T + 1 := by
  have hs : (a+b-r)^2 + (c+d-r)^2 ≤ 4*T^2 := by
    linarith only [hn, high_low a b r, high_low c d r]
  have h : |a+b-r + (c+d-r)| ≤ 3*T := by
    apply abs_of_sq_bound (by positivity)
    linarith only [hs, sq_nonneg (a+b-r-(c+d-r)), sq_nonneg T]
  dsimp only
  apply abs_le.mpr
  constructor
  · linarith only [hs, sq_nonneg T, sq_nonneg (a+b-r+(c+d-r)), (abs_le.mp h).1]
  · linarith only [hs, sq_nonneg T, sq_nonneg (a+b-r-(c+d-r)), (abs_le.mp h).2]

end FCC.Fit

namespace FCC.Fit

open Finset

/-- Step k on a coordinate with n unit steps has fractional time (k+1)/n. -/
noncomputable def fraction (n k : ℕ) : ℝ := ((k : ℝ)+1)/n

theorem moments (n : ℕ) :
    (∑ k ∈ range n, fraction n k) ≤ (n : ℝ)/2 + 1/2 ∧
    (∑ k ∈ range n, (fraction n k)^2) ≤ (n : ℝ)/3 + 2/3 := by
  have h1 (m : ℕ) : (∑ k ∈ range m, ((k : ℝ)+1)) = (m : ℝ)*(m+1)/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  have h2 (m : ℕ) : (∑ k ∈ range m, ((k : ℝ)+1)^2) =
      (m : ℝ)*(m+1)*(2*m+1)/6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  by_cases hn : n = 0
  · subst n
    norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · simp only [fraction, div_eq_mul_inv, ← sum_mul, h1]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hn0).mpr
    linarith
  · simp only [fraction, div_pow]
    simp only [div_eq_mul_inv, ← sum_mul, h2]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hn0)).mpr
    linarith only [mul_le_mul_of_nonneg_right hnn hn0.le]

theorem row_error {n : ℕ} {T : ℝ} (ht : 0 ≤ T) (f : ℕ → ℝ)
    (hf : ∀ k ∈ range n, |f k| ≤
      5*(fraction n k*T)^2/2 + 3*(fraction n k*T) + 1) :
    |∑ k ∈ range n, f k| ≤ (5*T^2/6 + 3*T/2 + 1)*n + (5*T^2/3 + 3*T/2) := by
  have h : |∑ k ∈ range n, f k| ≤
      ∑ k ∈ range n, (5*T^2/2 * (fraction n k)^2 + 3*T * fraction n k + 1) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun k hk => ?_
    linarith only [hf k hk]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  obtain ⟨h1, h2⟩ := moments n
  linarith only [h, mul_le_mul_of_nonneg_left h1 ht,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg T)]

/-- Sum the facet errors along a path of fourteen integer shifts.
The hypothesis on each unit step is expressed at its fractional time,
so reordering steps of equal time does not affect the estimate. -/
theorem path_remainder (n : Fin 14 → ℕ) (f : Fin 14 → ℕ → ℝ) {T : ℝ}
    (ht : 0 ≤ T) (hn : (∑ i, (n i : ℝ)^2) = T^2)
    (hf : ∀ i, ∀ k ∈ range (n i), |f i k| ≤
      5*(fraction (n i) k*T)^2/2 + 3*(fraction (n i) k*T) + 1) :
    |∑ i, ∑ k ∈ range (n i), f i k| ≤ 78*T^3/25 + 29*T^2 + 25*T := by
  have hs : (∑ i, (n i : ℝ))^2 ≤ 14*T^2 := by
    simpa [hn] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 14 => (1 : ℝ))
      (fun i => (n i : ℝ))
  have hl : (∑ i, (n i : ℝ)) ≤ 468*T/125 := by
    have hs' : (∑ i, (n i : ℝ))^2 ≤ (468*T/125)^2 := by
      linarith only [hs, sq_nonneg T]
    have hp := sq_le_sq.mp hs'
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 468*T/125)] at hp
    exact (le_abs_self _).trans hp
  let A := 5*T^2/6 + 3*T/2 + 1
  let B := 5*T^2/3 + 3*T/2
  have h : |∑ i, ∑ k ∈ range (n i), f i k| ≤ ∑ i, (A*n i + B) := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _ => row_error ht (f i) (hf i)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hp := mul_le_mul_of_nonneg_left hl (by dsimp [A]; positivity : 0 ≤ A)
  dsimp [A, B] at h hp
  linarith only [h, hp, ht, sq_nonneg T]

end FCC.Fit

namespace FCC.Fit

/-- Pair-coordinate shift induced by an integer translation. -/
def pairShift (v : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![v 0 + v 1, v 0 + v 2, v 0 + v 3, v 1 + v 2, v 1 + v 3, v 2 + v 3]

/-- Population information needed from counting boundary layers. The
function f records the signed error on each unit step. Its indices
distinguish the fourteen facets and the steps on each facet. -/
def LayerData (m P : ℝ) (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) : Prop :=
  let T := Real.sqrt (normSq (reals p) (reals q) (reals r))
  ∃ (n : Fin 14 → ℕ) (f : Fin 14 → ℕ → ℝ),
    (∑ i, (n i : ℝ)^2) = T^2 ∧
    (∀ i, ∀ k ∈ Finset.range (n i), |f i k| ≤
      5*(fraction (n i) k*T)^2/2 + 3*(fraction (n i) k*T) + 1) ∧
    P = nominal m + m^2*weighted (reals p) (reals q) (reals r) +
      m*(directQuad (reals p) (reals q) (reals r) +
        lin (weighted (reals p) (reals q) (reals r)) (∑ i, (reals p i + reals q i))) +
      ∑ i, ∑ k ∈ Finset.range (n i), f i k
end FCC.Fit
end SupportPart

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

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section TrianglePart

/-!
# A triangular map between finite lattice sets

Work in three integer coordinates. Exceptional rows are charged to a
target coordinate and a source projection. Outside them the product of
the three diagonal increments is at least the target to source size ratio.
-/

namespace FCC.Transport
open Finset

structure Axes where
  a : Site → ℤ
  b : Site → ℤ
  c : Site → ℤ

namespace Axes

variable (A : Axes) (s t : Finset Site)

def Regular (A : Axes) (s : Finset Site) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, A.a x = A.a y → A.b x = A.b y → A.c x = A.c y → x = y

def src2 (x : Site) := row s A.a (A.a x)
def src3 (x : Site) := row (A.src2 s x) A.b (A.b x)
noncomputable def tgt2 (x : Site) := row t A.a (bin s t A.a (A.a x))
noncomputable def tgt3 (x : Site) :=
  row (A.tgt2 s t x) A.b (bin (A.src2 s x) (A.tgt2 s t x) A.b (A.b x))

noncomputable def val1 (x : Site) := endpoint s t A.a (A.a x)
noncomputable def val2 (x : Site) := endpoint (A.src2 s x) (A.tgt2 s t x) A.b (A.b x)
noncomputable def val3 (x : Site) := endpoint (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)

noncomputable def increment (s t : Finset Site) (f : Site → ℤ) (z : ℤ) :=
  endpoint s t f z - endpoint s t f (z-1)

noncomputable def gain (x : Site) :=
  increment s t A.a (A.a x) +
  increment (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) +
  increment (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)

def Good (x : Site) : Prop :=
  ¬ Cross s t A.a (A.a x) ∧
  ¬ Cross (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) ∧
  ¬ Cross (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)

def cost :=
  (t.image A.a).card * (s.image (fun x => (A.b x,A.c x))).card +
  (t.image A.b).card * (s.image (fun x => (A.a x,A.c x))).card +
  (t.image A.c).card * (s.image (fun x => (A.a x,A.b x))).card

variable {s t}

theorem tgt2_nonempty (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    (A.tgt2 s t x).Nonempty := bin_row ht _ _ _

theorem tgt3_nonempty (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    (A.tgt3 s t x).Nonempty := bin_row (A.tgt2_nonempty ht s x) _ _ _

theorem target (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    ∃ y ∈ t, ((A.a y : ℝ) ≤ A.val1 s t x ∧ A.val1 s t x ≤ A.a y + (1 : ℝ)) ∧
      ((A.b y : ℝ) ≤ A.val2 s t x ∧ A.val2 s t x ≤ A.b y + (1 : ℝ)) ∧
      ((A.c y : ℝ) ≤ A.val3 s t x ∧ A.val3 s t x ≤ A.c y + (1 : ℝ)) := by
  obtain ⟨y,hy,hc⟩ := mem_image.mp
    (bin_mem (A.tgt3_nonempty ht s x) (A.src3 s x) A.c (A.c x))
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  refine ⟨y,hy,?_,?_,?_⟩
  · rw [ha]; exact endpoint_bounds ht _ _ _
  · rw [hb]; exact endpoint_bounds (A.tgt2_nonempty ht s x) _ _ _
  · rw [hc]; exact endpoint_bounds (A.tgt3_nonempty ht s x) _ _ _

theorem increment_nonneg (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    0 ≤ increment s t f z := sub_nonneg.mpr (endpoint_mono ht s f (by omega))

theorem gain_nonneg (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    0 ≤ A.gain s t x :=
  add_nonneg (add_nonneg (increment_nonneg ht _ _ _)
    (increment_nonneg (A.tgt2_nonempty ht s x) _ _ _))
    (increment_nonneg (A.tgt3_nonempty ht s x) _ _ _)

variable {A}

theorem exceptional (hs : A.Regular s) (ht : t.Nonempty) :
    ∃ u ⊆ s, s.card ≤ u.card + A.cost s t ∧ ∀ x ∈ u, A.Good s t x := by
  classical
  let p := s.filter (fun x => Cross s t A.a (A.a x))
  let q := s.filter (fun x => Cross (A.src2 s x) (A.tgt2 s t x) A.b (A.b x))
  let r := s.filter (fun x => Cross (A.src3 s x) (A.tgt3 s t x) A.c (A.c x))
  have hp : p.card ≤ (t.image A.a).card * (s.image (fun x => (A.b x,A.c x))).card := by
    apply cross_count (S := fun _ => s) (T := fun _ => t) _ _ (fun _ => ht)
      (fun _ => Subset.rfl) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
    · exact fun x hx y hy h e => hs x hx y hy e (congrArg Prod.fst h) (congrArg Prod.snd h)
    · exact fun _ _ _ => ⟨rfl,rfl⟩
  have hq : q.card ≤ (t.image A.b).card * (s.image (fun x => (A.a x,A.c x))).card := by
    apply cross_count (S := A.src2 s) (T := A.tgt2 s t) _ _ (A.tgt2_nonempty ht s)
      (fun _ => filter_subset _ _) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
    · exact fun x hx y hy h e => hs x hx y hy (congrArg Prod.fst h) e (congrArg Prod.snd h)
    · intro x y h
      have ha : A.a x = A.a y := congrArg Prod.fst h
      simp only [src2,tgt2,ha,and_self]
  have hr : r.card ≤ (t.image A.c).card * (s.image (fun x => (A.a x,A.b x))).card := by
    apply cross_count (S := A.src3 s) (T := A.tgt3 s t) _ _ (A.tgt3_nonempty ht s)
      (fun _ => (filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2)
    · exact fun x hx y hy h e => hs x hx y hy (congrArg Prod.fst h) (congrArg Prod.snd h) e
    · intro x y h
      have ha : A.a x = A.a y := congrArg Prod.fst h
      have hb : A.b x = A.b y := congrArg Prod.snd h
      simp only [src3,tgt3,src2,tgt2,ha,hb,and_self]
  refine ⟨s \ (p ∪ q ∪ r), sdiff_subset,?_,?_⟩
  · have h := card_union_le p q
    have h' := card_union_le (p ∪ q) r
    have hsub : p ∪ q ∪ r ⊆ s := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    rw [card_sdiff_of_subset hsub]
    unfold cost
    omega
  · intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    simpa only [Good,mem_union, p,q,r,mem_filter,h,true_and,not_or, and_assoc] using hn

private theorem full_fiber (hs : A.Regular s) {x : Site} (hx : x ∈ s) :
    (row (A.src3 s x) A.c (A.c x)).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨x, ?_⟩
  ext y
  rw [mem_singleton]
  constructor
  · intro hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    exact hs y hy x hx ha hb hc
  · rintro rfl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩,rfl⟩

private theorem target_fiber (ht : A.Regular t) (ht' : t.Nonempty) (s : Finset Site) (x : Site) :
    (row (A.tgt3 s t x) A.c (bin (A.src3 s x) (A.tgt3 s t x) A.c (A.c x))).card = 1 := by
  obtain ⟨y,hy⟩ := bin_row (A.tgt3_nonempty ht' s x) (A.src3 s x) A.c (A.c x)
  apply card_eq_one.mpr
  refine ⟨y, ?_⟩
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨hy,hcy⟩ := mem_filter.mp hy
    obtain ⟨hy,hby⟩ := mem_filter.mp hy
    obtain ⟨hy,hay⟩ := mem_filter.mp hy
    obtain ⟨hz,hcz⟩ := mem_filter.mp hz
    obtain ⟨hz,hbz⟩ := mem_filter.mp hz
    obtain ⟨hz,haz⟩ := mem_filter.mp hz
    exact ht z hz y hy (haz.trans hay.symm) (hbz.trans hby.symm) (hcz.trans hcy.symm)
  · rintro rfl; exact hy

theorem rate_product (hs : A.Regular s) (ht : A.Regular t) (ht' : t.Nonempty)
    {x : Site} (hx : x ∈ s) :
    rate s t A.a (A.a x) *
    rate (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) *
    rate (A.src3 s x) (A.tgt3 s t x) A.c (A.c x) = (t.card : ℝ) / s.card := by
  have h1 : 0 < ((A.src2 s x).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩)
  have h2 : 0 < ((A.src3 s x).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩)
  have h3 : 0 < ((A.tgt2 s t x).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (A.tgt2_nonempty ht' s x))
  have h4 : 0 < ((A.tgt3 s t x).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (A.tgt3_nonempty ht' s x))
  have h5 : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  unfold rate
  rw [full_fiber hs hx,target_fiber ht ht' s x,Nat.cast_one]
  change (A.src2 s x).card * (t.card : ℝ) / s.card / (A.tgt2 s t x).card *
    ((A.src3 s x).card * ((A.tgt2 s t x).card : ℝ) / (A.src2 s x).card / (A.tgt3 s t x).card) *
    (1 * ((A.tgt3 s t x).card : ℝ) / (A.src3 s x).card / 1) = _
  field_simp

end Axes

def single : Axes := ⟨fun x => x 0, fun x => x 1, fun x => x 2⟩
def pair : Axes := ⟨fun x => x 0 + x 1, fun x => x 0, fun x => x 2⟩

end FCC.Transport

end TrianglePart


section MissingPart

/-! Missing lines in a sparse set of holes. Intersections between
different directions are bounded before any multiplicity is discarded. -/

namespace FCC.Holes
open Finset

private theorem union_bound {α : Type} [DecidableEq α] (s : Finset (Fin 6))
    (F : Fin 6 → Finset α) (A : Fin 6 → ℕ)
    (h : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ A i * A j) :
    (∑ i ∈ s, (F i).card) ≤ (s.biUnion F).card + (∑ i ∈ s, A i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : (F i ∩ s.biUnion F).card ≤ A i * ∑ j ∈ s, A j := by
      rw [inter_biUnion, mul_sum]
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro j hj
      exact h i j (by rintro rfl; contradiction)
    rw [sum_insert hi, sum_insert hi, biUnion_insert]
    have hc := card_union_add_card_inter (F i) (s.biUnion F)
    nlinarith [Nat.zero_le (A i * ∑ j ∈ s, A j)]

def key (i : Fin 6) (x : Site) : ℤ × ℤ :=
  ![(x 0,x 1),(x 0,x 2),(x 0,x 3),(x 1,x 2),(x 1,x 3),(x 2,x 3)] i

private theorem separate {i j : Fin 6} (hne : i ≠ j) {x y : Site}
    (he : level x = level y) (hi : key i x = key i y) (hj : key j x = key j y) :
    x = y := by
  unfold level at he
  have h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
    fin_cases i <;> fin_cases j <;> simp [key] at hne hi hj <;> omega
  funext k
  fin_cases k <;> simp <;> omega

def lost (P S : Finset Site) (i : Fin 6) :=
  P.image (key i) \ (S ∩ P).image (key i)

def hit (P S : Finset Site) (i : Fin 6) :=
  P.filter fun x => key i x ∈ lost P S i

theorem hit_sub (P S : Finset Site) (i : Fin 6) : hit P S i ⊆ P \ S := by
  intro x hx
  obtain ⟨hp, h⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨hp, fun hs => (mem_sdiff.mp h).2
    (mem_image_of_mem _ (mem_inter.mpr ⟨hs,hp⟩))⟩

private theorem overlap (P S : Finset Site) {d : ℤ} (hd : ∀ x ∈ P, level x = d)
    (i j : Fin 6) (hne : i ≠ j) :
    (hit P S i ∩ hit P S j).card ≤ (lost P S i).card * (lost P S j).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (key i x,key j x))
  · intro x hx
    obtain ⟨hi,hj⟩ := mem_inter.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  · intro x hx y hy he
    have hx' := hd x (mem_filter.mp (mem_inter.mp hx).1).1
    have hy' := hd y (mem_filter.mp (mem_inter.mp hy).1).1
    exact separate hne (hx'.trans hy'.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem lost_sum (P S : Finset Site) :
    (∑ i, (lost P S i).card) + J (S ∩ P) = J P := by
  have Jkey (T : Finset Site) : J T = ∑ i, (T.image (key i)).card := by
    rw [Fin.sum_univ_six]
    rfl
  rw [Jkey, Jkey, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hs : (S ∩ P).image (key i) ⊆ P.image (key i) :=
    image_mono (key i) inter_subset_right
  exact card_sdiff_add_card_eq_card hs


end FCC.Holes

end MissingPart


section TrimPart

namespace FCC.Holes
open Finset

def A : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def B : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
def opp : Fin 6 → Fin 6 := ![5,4,3,2,1,0]
def C (i : Fin 6) := A (opp i)
def D (i : Fin 6) := B (opp i)

theorem key_eq (i : Fin 6) (x : Site) : key i x = (x (A i),x (B i)) := by
  fin_cases i <;> rfl
theorem pair_eq (x : Site) (i : Fin 6) : peelPair x i = x (A i) + x (B i) := by
  fin_cases i <;> rfl
theorem frame (i : Fin 6) : Line.Order4 (A i) (B i) (C i) (D i) := by
  intro x
  fin_cases i <;> simp [A,B,C,D,opp,level] <;> ring

def Inner (m : ℕ) (u : ℤ) : Prop := (m:ℤ) ≤ 10000*u ∧ 10000*u ≤ 29999*(m:ℤ)
def Middle (m : ℕ) (u : ℤ) : Prop := 10001*(m:ℤ) ≤ 10000*u ∧ 10000*u ≤ 49999*(m:ℤ)
def Core (m : ℕ) (s : Finset Site) : Prop :=
  ∀ i (x : Site), Inner m (x (A i)) → Inner m (x (B i)) →
    Middle m (peelPair x i) → key i x ∈ s.image (key i)

def trim (m : ℕ) (i : Fin 6) (x : Site) : Prop :=
  Inner m (x (C i)) ∧ Inner m (x (D i)) ∧
  (∀ j, j ≠ i → j ≠ opp i → Middle m (peelPair x j))

noncomputable def strip (m : ℕ) (P : Finset Site) (i : Fin 6) (z : ℤ × ℤ) := by
  classical
  exact P.filter (fun x => key i x = z ∧ trim m i x)

theorem strip_mem {m : ℕ} {P : Finset Site} {i : Fin 6} {z : ℤ × ℤ} {x : Site} :
    x ∈ strip m P i z ↔ x ∈ P ∧ key i x = z ∧ trim m i x := by
  classical
  exact mem_filter

def Narrow {n : ℕ} (m : ℕ) (v : Fin n → ℤ) : Prop := ∀ i, 5000*|v i| ≤ (m:ℤ)
variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {i : Fin 6} {x y : Site}

theorem mem_all : x ∈ poly m p q r ↔ level x = 6*(m:ℤ) ∧
    (∀ a, -q a ≤ x a ∧ x a ≤ 3*(m:ℤ)+p a) ∧
    ∀ j, peelPair x j ≤ 5*(m:ℤ)+r j := by
  rw [mem_poly]
  simp [Fin.forall_fin_succ,level,peelPair,and_assoc]

theorem bound_pair (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    (hx : x ∈ poly m p q r) (i : Fin 6) :
    (∀ a, -(m:ℤ) ≤ 5000*x a ∧ 5000*x a ≤ 15001*(m:ℤ)) ∧
    4999*(m:ℤ) ≤ 5000*peelPair x i ∧ 5000*peelPair x i ≤ 25001*(m:ℤ) := by
  obtain ⟨hl,hu,hv⟩ := mem_all.mp hx
  constructor
  · intro a
    specialize hu a
    specialize hp a
    specialize hq a
    have hpa := le_abs_self (p a)
    have hqa := le_abs_self (q a)
    omega
  have h := hv i
  have h' := hv (opp i)
  rw [pair_eq] at h h' ⊢
  rw [frame i x] at hl
  unfold C D at hl
  have hr1 := hr i
  have hr2 := hr (opp i)
  have hi := le_abs_self (r i)
  have hi2 := le_abs_self (r (opp i))
  omega

end FCC.Holes

end TrimPart


section PlanarPart

/-!
# A sharp count for three families of parallel lines

Integer pairs lie on lines of constant first coordinate, second coordinate
and sum. Peel the least first coordinate and the greatest second coordinate.
Along that union no sum can occur twice. A quadratic induction keeps the
unit rounding correction before the final symmetric bound is taken.
-/

namespace FCC
open Finset
namespace Planar

def cells (A B C : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ B).filter (fun z => z.1 + z.2 ∈ C)

theorem mem_cells {A B C : Finset ℤ} {z : ℤ × ℤ} :
    z ∈ cells A B C ↔ z.1 ∈ A ∧ z.2 ∈ B ∧ z.1+z.2 ∈ C := by
  simp [cells, and_assoc]

private theorem product_bounds (A B C : Finset ℤ) :
    (cells A B C).card ≤ A.card*B.card ∧
    (cells A B C).card ≤ A.card*C.card ∧
    (cells A B C).card ≤ B.card*C.card := by
  simp only [← card_product]
  refine ⟨card_le_card (filter_subset _ _), ?_, ?_⟩
  · apply card_le_card_of_injOn (fun z => (z.1,z.1+z.2))
    · intro z hz
      obtain ⟨ha,_,hc⟩ := mem_cells.mp hz
      exact mem_product.mpr ⟨ha,hc⟩
    · intro z _ w _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
  · apply card_le_card_of_injOn (fun z => (z.2,z.1+z.2))
    · intro z hz
      obtain ⟨_,hb,hc⟩ := mem_cells.mp hz
      exact mem_product.mpr ⟨hb,hc⟩
    · intro z _ w _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.1

private theorem peel {A B C : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty) :
    (cells A B C).card ≤ (cells (A.erase (A.min' ha)) (B.erase (B.max' hb)) C).card +
      C.card := by
  let a := A.min' ha
  let b := B.max' hb
  let T := cells (A.erase a) (B.erase b) C
  have hs : T ⊆ cells A B C := by
    intro z hz
    obtain ⟨hz₁,hz₂,hz₃⟩ := mem_cells.mp hz
    exact mem_cells.mpr ⟨(mem_erase.mp hz₁).2, (mem_erase.mp hz₂).2, hz₃⟩
  have hline {z : ℤ × ℤ} (hz : z ∈ cells A B C \ T) :
      a ≤ z.1 ∧ z.2 ≤ b ∧ (z.1 = a ∨ z.2 = b) := by
    obtain ⟨hz,hT⟩ := mem_sdiff.mp hz
    obtain ⟨ha',hb',hc⟩ := mem_cells.mp hz
    refine ⟨min'_le _ _ ha', le_max' _ _ hb', ?_⟩
    by_contra! he
    exact hT (mem_cells.mpr ⟨mem_erase.mpr ⟨he.1,ha'⟩, mem_erase.mpr ⟨he.2,hb'⟩, hc⟩)
  have hcard : (cells A B C \ T).card ≤ C.card := by
    apply card_le_card_of_injOn (fun z => z.1+z.2)
    · intro z hz
      exact (mem_cells.mp (mem_sdiff.mp hz).1).2.2
    · intro z hz w hw he
      change z.1 + z.2 = w.1 + w.2 at he
      have h₁ := hline hz
      have h₂ := hline hw
      exact Prod.ext (by omega) (by omega)
  change (cells A B C).card ≤ T.card + C.card
  have := card_sdiff_add_card_eq_card hs
  omega

/-- In the range where the three lengths satisfy the triangle inequalities
up to one, each peeling step preserves this stronger quadratic bound. -/
private theorem quadratic_bound (C : Finset ℤ) (n : ℕ) (A B : Finset ℤ)
    (hn : A.card ≤ n)
    (ha : A.card ≤ B.card + C.card + 1)
    (hb : B.card ≤ A.card + C.card + 1)
    (hc : C.card ≤ A.card + B.card + 1) :
    4*(cells A B C).card + A.card^2 + B.card^2 + C.card^2 ≤
      2*(A.card*B.card + A.card*C.card + B.card*C.card) + 1 := by
  induction n generalizing A B with
  | zero =>
    have h : A.card+B.card ≤ C.card+1 := by omega
    have hp := (product_bounds A B C).1
    zify at hp hc h ⊢
    linarith only [hp,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
  | succ n ih =>
    by_cases h : A.card+B.card ≤ C.card+1
    · have hp := (product_bounds A B C).1
      zify at hp hc h ⊢
      linarith only [hp,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
    have hA : A.Nonempty := card_pos.mp (by omega)
    have hB : B.Nonempty := card_pos.mp (by omega)
    have ha' := card_erase_add_one (min'_mem A hA)
    have hb' := card_erase_add_one (max'_mem B hB)
    have hp := peel (C := C) hA hB
    have hr := ih (A.erase (A.min' hA)) (B.erase (B.max' hB))
      (by omega) (by omega) (by omega) (by omega)
    rw [← ha', ← hb']
    linarith only [hr,hp]

private theorem wide_bound {a b c n : ℕ} (hw : a+b ≤ c) (hp : n ≤ a*b) :
    12*n ≤ (a+b+c)^2 + 3 := by
  have h : 2*(a+b) ≤ a+b+c := by omega
  linarith only [hp, two_mul_le_add_sq a b, Nat.mul_le_mul h h]

end Planar

/-- The planar slice estimate for pairs with three prescribed projections. -/
theorem triangle_bound (A B C : Finset ℤ) :
    12 * (((A ×ˢ B).filter (fun z => z.1 + z.2 ∈ C)).card) ≤
      (A.card + B.card + C.card)^2 + 3 := by
  change 12 * (Planar.cells A B C).card ≤ _
  obtain ⟨hab,hac,hbc⟩ := Planar.product_bounds A B C
  by_cases ha : A.card ≤ B.card + C.card + 1
  · by_cases hb : B.card ≤ A.card + C.card + 1
    · by_cases hc : C.card ≤ A.card + B.card + 1
      · have ht := Planar.quadratic_bound C _ A B le_rfl ha hb hc
        linarith only [ht, two_mul_le_add_sq A.card B.card,
          two_mul_le_add_sq A.card C.card, two_mul_le_add_sq B.card C.card]
      · exact Planar.wide_bound (by omega) hab
    · rw [add_right_comm A.card B.card C.card]
      exact Planar.wide_bound (by omega) hac
  · rw [add_assoc A.card B.card C.card, add_comm A.card]
    exact Planar.wide_bound (by omega) hbc

/-- The corresponding rectangular estimate for two projections. -/
theorem rectangle_bound (A B : Finset ℤ) :
    4*(A ×ˢ B).card ≤ (A.card+B.card)^2 := by
  rw [card_product]
  linarith only [two_mul_le_add_sq A.card B.card]

end FCC

end PlanarPart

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

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section IncidencePart

/-!
# Counting missing lines through their trimmed portions

Sum the lower bounds for strip lengths and upper bounds for ordered
collisions. A site covered k times contributes 2k incidences after
doubling, bounded by two units plus its k(k−1) ordered collisions.
-/

namespace FCC.Holes
open Finset

noncomputable def swarm (m : ℕ) (P s : Finset Site) (i : Fin 6) := by
  classical
  exact P.filter fun x => key i x ∈ lost P s i ∧ trim m i x

variable {m : ℕ} {P s : Finset Site} {i : Fin 6} {x : Site}

theorem swarm_mem : x ∈ swarm m P s i ↔ x ∈ P ∧ key i x ∈ lost P s i ∧ trim m i x := by
  classical
  exact mem_filter

/-- Second-order inclusion-exclusion with both orders of each pair. -/
private theorem count_ordered (F : Fin 6 → Finset Site) (u : Finset (Fin 6)) :
    2*(∑ i ∈ u, (F i).card) ≤ 2*(u.biUnion F).card +
      ∑ i ∈ u, ∑ j ∈ u.erase i, (F i ∩ F j).card := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have hi' : (F i ∩ u.biUnion F).card ≤ ∑ j ∈ u, (F i ∩ F j).card := by
      rw [inter_biUnion]
      exact card_biUnion_le
    have hcross :
        (∑ j ∈ u, ∑ k ∈ (insert i u).erase j, (F j ∩ F k).card) =
        (∑ j ∈ u, (F i ∩ F j).card) +
        (∑ j ∈ u, ∑ k ∈ u.erase j, (F j ∩ F k).card) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hij : i ≠ j := by rintro rfl; contradiction
      rw [erase_insert_of_ne hij, sum_insert (by simp [hi]), inter_comm (F j) (F i)]
    rw [sum_insert hi, biUnion_insert, sum_insert hi, erase_insert hi, hcross]
    have hcard := card_union_add_card_inter (F i) (u.biUnion F)
    omega

private theorem split_swarm (m : ℕ) (P s T : Finset Site) (i : Fin 6) :
    (swarm m P s i ∩ T).card = ∑ z ∈ lost P s i, (strip m P i z ∩ T).card := by
  have hmap : Set.MapsTo (key i) (↑(swarm m P s i ∩ T) : Set Site) (↑(lost P s i)) :=
    fun _ hx => (swarm_mem.mp (mem_inter.mp hx).1).2.1
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro z hz
  congr 1
  ext x
  simp only [mem_filter, mem_inter, swarm_mem, strip_mem]
  constructor
  · rintro ⟨⟨⟨hp, _, ht⟩, hx⟩, he⟩
    exact ⟨⟨hp, he, ht⟩, hx⟩
  · rintro ⟨⟨hp, he, ht⟩, hx⟩
    exact ⟨⟨⟨hp, he.symm ▸ hz, ht⟩, hx⟩, he⟩

private theorem swarm_size (m : ℕ) (P s : Finset Site) (i : Fin 6) :
    (swarm m P s i).card = ∑ z ∈ lost P s i, (strip m P i z).card := by
  have h := split_swarm m P s P i
  have hs : swarm m P s i ⊆ P := fun _ hx => (swarm_mem.mp hx).1
  have ht (z : ℤ × ℤ) : strip m P i z ⊆ P := fun _ hx => (strip_mem.mp hx).1
  simpa only [inter_eq_left.mpr hs, fun z => inter_eq_left.mpr (ht z)] using h

private theorem count_one (i : Fin 6)
    (hl : ∀ z ∈ lost P s i, 997*m ≤ 1000*(strip m P i z).card)
    (hc : ∀ z ∈ lost P s i,
      1000*(∑ j ∈ univ.erase i, (strip m P i z ∩ swarm m P s j).card) ≤ 814*m) :
    590*m*(lost P s i).card +
      500*(∑ j ∈ univ.erase i, (swarm m P s i ∩ swarm m P s j).card) ≤
      1000*(swarm m P s i).card := by
  have h (z : ℤ × ℤ) (hz : z ∈ lost P s i) :
      590*m + 500*(∑ j ∈ univ.erase i, (strip m P i z ∩ swarm m P s j).card) ≤
        1000*(strip m P i z).card := by
    specialize hl z hz
    specialize hc z hz
    omega
  simp only [swarm_size, split_swarm]
  rw [sum_comm, mul_sum, mul_sum]
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_comm (590*m)] using sum_le_sum h

/-- A lost projection requires at least 0.59 m missing sites on average,
allowing for intersections with strips in each of the other directions. -/
theorem incidence
    (hl : ∀ i, ∀ z ∈ lost P s i, 997*m ≤ 1000*(strip m P i z).card)
    (hc : ∀ i, ∀ z ∈ lost P s i,
      1000*(∑ j ∈ univ.erase i, (strip m P i z ∩ swarm m P s j).card) ≤ 814*m) :
    10*(m:ℝ)*((J P:ℝ)-J (s ∩ P)) ≤ 17*((P \ s).card:ℝ) := by
  let F := swarm m P s
  let L := ∑ i, (lost P s i).card
  have htotal : 590*m*L +
      500*(∑ i, ∑ j ∈ univ.erase i, (F i ∩ F j).card) ≤ 1000*∑ i, (F i).card := by
    unfold L
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => count_one i (hl i) (hc i))
  have hsub : (univ.biUnion F).card ≤ (P \ s).card := by
    apply card_le_card
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨hp, hz, _⟩ := swarm_mem.mp hi
    exact hit_sub P s i (mem_filter.mpr ⟨hp, hz⟩)
  have hcount := count_ordered F univ
  have hw : 10*m*L ≤ 17*(P \ s).card := by
    rw [mul_assoc] at htotal ⊢
    omega
  have he : (L:ℝ) + J (s ∩ P) = J P := by exact_mod_cast lost_sum P s
  rw [← he, add_sub_cancel_right]
  exact_mod_cast hw

end FCC.Holes

end IncidencePart


section CrossPart

/-! At a coordinate facet, only the two other lines tangent to the
facet can intersect a trimmed line. Their projections are bounded
by the two shortfalls on that same coordinate slice. -/

namespace FCC.Holes
open Finset Peel

variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s : Finset Site}
  {i j : Fin 6} {x : Site} {a b c d : Fin 4}

private def retains (j : Fin 6) (a c : Fin 4) : Prop :=
  (A j = a ∧ B j = c) ∨ (A j = c ∧ B j = a)

private theorem faces (i : Fin 6) (a b : Fin 4)
    (h : (a = A i ∧ b = B i) ∨ (a = B i ∧ b = A i)) :
    a ≠ b ∧ a ≠ C i ∧ a ≠ D i ∧
    ∃ u v : Fin 6, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧
      retains u a (C i) ∧ retains v a (D i) ∧
      ∀ j, j ≠ i → j ≠ u → j ≠ v → C j = a ∨ D j = a := by
  unfold retains
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide

private theorem cross_values (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q)
    (hr : Narrow m r) (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s)
    (hf : Line.Order4 a b c d) (hac : a ≠ c) (ht : ¬Inner m (x a))
    (hij : retains j a c)
    (hkey : ∀ y : Site, key i y = key i x → y a = x a ∧ y b = x b) :
    (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card ≤
      (band m (x a) \ vals (s.filter (fun y => y a = x a)) c).card := by
  apply card_le_card_of_injOn (fun y : Site => y c)
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hy
    obtain ⟨hP,hk,_⟩ := strip_mem.mp h1
    have ha := (hkey y hk).1
    refine mem_sdiff.mpr ⟨in_band (box_poly hp hq hr hP) ha ht hac,?_⟩
    intro hh
    obtain ⟨w,hw,he⟩ := mem_image.mp hh
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have ha' := hw'.trans ha.symm
    apply absent hm hp hq hr hs hb (swarm_mem.mp h2).2.1
    refine mem_image.mpr ⟨w,hw,?_⟩
    change w c = y c at he
    rw [key_eq,key_eq]
    rcases hij with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,ha',he]
  · intro y hy w hw he
    obtain ⟨hy,hky,_⟩ := strip_mem.mp (mem_inter.mp hy).1
    obtain ⟨hw,hkw,_⟩ := strip_mem.mp (mem_inter.mp hw).1
    exact ext_three hf ((mem_all.mp hy).1.trans (mem_all.mp hw).1.symm)
      ((hkey y hky).1.trans (hkey w hkw).1.symm)
      ((hkey y hky).2.trans (hkey w hkw).2.symm) he
theorem single_cross (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q)
    (hr : Narrow m r) (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s)
    (ho : Outer m s) (hd : DenseInside m p q r s) (hx : x ∈ poly m p q r)
    (h : (a = A i ∧ b = B i) ∨ (a = B i ∧ b = A i)) (ht : ¬Inner m (x a)) :
    1000*(∑ j ∈ (univ.erase i),
      (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card) ≤ 814*m := by
  have hf : Line.Order4 a b (C i) (D i) := by
    intro y
    rw [frame i y]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hg : Line.Order4 a b (D i) (C i) := by intro y; rw [hf y]; omega
  have hkey (y : Site) (hk : key i y = key i x) : y a = x a ∧ y b = x b := by
    rw [key_eq,key_eq,Prod.mk.injEq] at hk
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨hab,hac,had,u,v,hu,hv,huv,hru,hrv,hrest⟩ := faces i a b h
  have hx' := (mem_all.mp hx).2.1 a
  have hn := hd.1 a _ hx'.1 hx'.2 (by unfold Inner at ht; omega)
  have hL := single_shortfall hm hs ho hf hab hac had ht hn
  let F := fun j => (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card
  have he : (∑ j ∈ univ.erase i, F j) = F u + F v := by
    rw [← sum_pair huv]
    symm
    apply sum_subset
    · intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl <;> simp [hu,hv]
    · intro j hj hneg
      simp only [mem_insert, mem_singleton,not_or] at hneg
      have he := hrest j (mem_erase.mp hj).1 hneg.1 hneg.2
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
      have ha := (hkey y (strip_mem.mp hy1).2.1).1
      obtain ⟨h1,h2,_⟩ := (swarm_mem.mp hy2).2.2
      apply ht
      rw [← ha]
      rcases he with he|he
      · rwa [he] at h1
      · rwa [he] at h2
  change 1000*(∑ j ∈ univ.erase i, F j) ≤ 814*m
  rw [he]
  exact le_trans (Nat.mul_le_mul_left 1000 (Nat.add_le_add
    (cross_values hm hp hq hr hs hb hf hac ht hru hkey)
    (cross_values hm hp hq hr hs hb hg had ht hrv hkey))) hL

end FCC.Holes

end CrossPart


section PairCrossPart

/-!
# Collisions at a pair-sum boundary

A strip near a pair-sum facet can meet a trimmed swarm only in the
complementary direction. Count the collisions by a free coordinate.
All such values are absent from the dense slice with the same pair sum.
-/

namespace FCC.Holes
open Finset Peel

variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s : Finset Site}
  {i : Fin 6} {x y : Site} {t : ℤ}

private theorem pair_same (he : key i y = key i x) : peelPair y i = peelPair x i := by
  rw [key_eq,key_eq,Prod.mk.injEq] at he
  rw [pair_eq,pair_eq,he.1,he.2]

private theorem opposite_sum (i : Fin 6) (x : Site) :
    peelPair x i + peelPair x (opp i) = level x := by
  rw [pair_eq,pair_eq,frame i x]
  unfold C D
  ring

private theorem dense_pair (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (hd : DenseInside m p q r s) (hx : x ∈ poly m p q r)
    (ht : ¬ Middle m (peelPair x i)) :
    3*m^2 ≤ 4*(s.filter (fun y => peelPair y i = peelPair x i)).card := by
  obtain ⟨hx₁,_,hx₂⟩ := mem_all.mp hx
  by_cases h : 49999*(m:ℤ) < 10000*peelPair x i
  · exact hd.2 i _ (hx₂ i) h
  have h₁ := opposite_sum i x
  have h₂ : 49999*(m:ℤ) < 10000*peelPair x (opp i) := by
    unfold Middle at ht
    omega
  have he : s.filter (fun y => peelPair y i = peelPair x i) =
      s.filter (fun y => peelPair y (opp i) = peelPair x (opp i)) := by
    apply filter_congr
    intro y hy
    have hy₁ := hs y hy
    have hy₂ := opposite_sum i y
    omega
  rw [he]
  exact hd.2 (opp i) _ (hx₂ _) h₂

private noncomputable def free_range (m : ℕ) (t : ℤ) : Finset ℤ :=
  if 49999*(m:ℤ) < 10000*t then Icc ((-(m:ℤ))/1000) (1001*(m:ℤ)/1000)
  else Icc (1999*(m:ℤ)/1000) (3001*(m:ℤ)/1000)

private theorem range_size (hm : 10000 ≤ m) (t : ℤ) :
    1000*(free_range m t).card ≤ 1003*m := by
  unfold free_range
  split <;> rw [Int.card_Icc] <;> omega

private theorem in_range (hx : Box m x) (hl : level x = 6*(m:ℤ))
    (he : peelPair x i = t) (ht : ¬Middle m t) : x (C i) ∈ free_range m t := by
  have hc := hx.1 (C i)
  have hd := hx.1 (D i)
  rw [pair_eq] at he
  rw [frame i x] at hl
  unfold Middle at ht
  unfold free_range
  split <;> rw [mem_Icc] <;> omega

private theorem large_C {T : Finset Site} (hm : 10000 ≤ m)
    (hs : ∀ x ∈ T, level x = 6*(m:ℤ)) (ho : ∀ x ∈ T, Box m x)
    (ht : ∀ x ∈ T, peelPair x i = t) (hn : 3*m^2 ≤ 4*T.card) :
    240*m ≤ 1000*(vals T (C i)).card := by
  have h₁ : 1000*(vals T (A i)).card ≤ 3010*m := by
    let u := Icc ((-(m:ℤ))/5000) (15001*(m:ℤ)/5000)
    have hu : vals T (A i) ⊆ u := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have hv := (ho x hx).1 (A i)
      exact mem_Icc.mpr (by omega)
    have hc : 1000*u.card ≤ 3010*m := by
      unfold u
      rw [Int.card_Icc]
      omega
    exact (Nat.mul_le_mul_left _ (card_le_card hu)).trans hc
  have h₂ : T.card ≤ (vals T (A i)).card * (vals T (C i)).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun x => (x (A i),x (C i)))
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    · intro x hx y hy he
      obtain ⟨ha,hc⟩ := Prod.mk.inj he
      have hb := (ht x hx).trans (ht y hy).symm
      rw [pair_eq,pair_eq] at hb
      exact ext_three (frame i) ((hs x hx).trans (hs y hy).symm) ha (by omega) hc
  apply le_of_mul_le_mul_left _ (show 0 < m by omega)
  nlinarith only [hn,h₂,Nat.mul_le_mul_right (vals T (C i)).card h₁,Nat.zero_le (m^2)]

private theorem only_opposite (P s : Finset Site) (ht : ¬ Middle m (peelPair x i)) :
    (∑ j ∈ univ.erase i, (strip m P i (key i x) ∩ swarm m P s j).card) =
      (strip m P i (key i x) ∩ swarm m P s (opp i)).card := by
  have ho : opp i ≠ i := by fin_cases i <;> decide
  apply sum_eq_single_of_mem (opp i) (mem_erase.mpr ⟨ho,mem_univ _⟩)
  intro j hj h
  have h₁ := (mem_erase.mp hj).1.symm
  have h₂ : i ≠ opp j := by
    intro he
    have h₃ : ∀ k, opp (opp k) = k := by decide
    exact h ((h₃ j).symm.trans (congrArg opp he.symm))
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hstrip,hswarm⟩ := mem_inter.mp hy
  have he := pair_same (strip_mem.mp hstrip).2.1
  have hmid := (swarm_mem.mp hswarm).2.2.2.2 i h₁ h₂
  exact ht (he ▸ hmid)

theorem pair_cross (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s)
    (hd : DenseInside m p q r s) (hx : x ∈ poly m p q r) (ht : ¬ Middle m (peelPair x i)) :
    1000*(∑ j ∈ univ.erase i,
      (strip m (poly m p q r) i (key i x) ∩ swarm m (poly m p q r) s j).card) ≤ 814*m := by
  rw [only_opposite _ _ ht]
  let P := poly m p q r
  let T := s.filter (fun y => peelPair y i = peelPair x i)
  let W := strip m P i (key i x) ∩ swarm m P s (opp i)
  have hl (y : Site) (hy : y ∈ T) : level y = 6*(m:ℤ) := hs _ (mem_filter.mp hy).1
  have hbox (y : Site) (hy : y ∈ T) : Box m y :=
    box_outer hs ho (mem_filter.mp hy).1
  have hval (y : Site) (hy : y ∈ T) : peelPair y i = peelPair x i := (mem_filter.mp hy).2
  have hc := large_C hm hl hbox hval (dense_pair hs hd hx ht)
  have hsub : vals T (C i) ⊆ free_range m (peelPair x i) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact in_range (hbox y hy) (hl y hy) (hval y hy) ht
  have hw : W.card ≤ (free_range m (peelPair x i) \ vals T (C i)).card := by
    apply card_le_card_of_injOn (fun y => y (C i))
    · intro y hy
      obtain ⟨hstrip,hswarm⟩ := mem_inter.mp hy
      obtain ⟨hyp,hkey,_⟩ := strip_mem.mp hstrip
      have he := pair_same hkey
      have hyl := (mem_all.mp hyp).1
      refine mem_sdiff.mpr ⟨in_range (box_poly hp hq hr hyp) hyl he ht,?_⟩
      intro hv
      obtain ⟨z,hz,hc'⟩ := mem_image.mp hv
      apply absent hm hp hq hr hs hb (swarm_mem.mp hswarm).2.1
      refine mem_image.mpr ⟨z,(mem_filter.mp hz).1,?_⟩
      rw [key_eq,key_eq,Prod.mk.injEq]
      change z (C i) = y (C i) at hc'
      refine ⟨hc',?_⟩
      change z (D i) = y (D i)
      have hz₁ := hl z hz
      have hz₂ := hval z hz
      rw [frame i y] at hyl
      rw [frame i z] at hz₁
      rw [pair_eq] at he hz₂
      omega
    · intro y hy z hz he
      obtain ⟨hyp,hyk,_⟩ := strip_mem.mp (mem_inter.mp hy).1
      obtain ⟨hzp,hzk,_⟩ := strip_mem.mp (mem_inter.mp hz).1
      have hkeys := hyk.trans hzk.symm
      rw [key_eq,key_eq,Prod.mk.injEq] at hkeys
      exact ext_three (frame i) ((mem_all.mp hyp).1.trans (mem_all.mp hzp).1.symm)
        hkeys.1 hkeys.2 he
  have hcard := card_sdiff_add_card_eq_card hsub
  have hsize := range_size hm (peelPair x i)
  change 1000*W.card ≤ 814*m
  omega

end FCC.Holes

end PairCrossPart


section SimplexPart

/-!
# Lower coordinate bounds in a fixed affine level

Translation makes all four coordinates nonnegative. For fixed first
coordinate, two more coordinates fill an integer right triangle and the
last coordinate is determined. The resulting sum telescopes.
-/

namespace FCC.Simplex
open Finset

noncomputable def tetra (t : ℝ) := (t+1)*(t+2)*(t+3)/6

noncomputable def simplex (m : ℕ) (q : Site) : Finset Site :=
  (Icc (-q) (fun i => 6*(m:ℤ) + (∑ j, q j) - q i)).filter
    (fun x => level x = 6*(m:ℤ))

private theorem sum4 (q : Site) : (∑ i, q i) = q 0 + q 1 + q 2 + q 3 := by
  simp only [Fin.sum_univ_succ]
  change q 0 + (q 1 + (q 2 + (q 3 + 0))) = _
  ring

theorem mem_simplex {m : ℕ} {q x : Site} :
    x ∈ simplex m q ↔ level x = 6*(m:ℤ) ∧ ∀ i, -q i ≤ x i := by
  rw [simplex, mem_filter, mem_Icc]
  refine ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨⟨h.2, ?_⟩, h.1⟩⟩
  intro i
  change x i ≤ 6*(m:ℤ) + (∑ j, q j) - q i
  rw [sum4]
  obtain ⟨he,hx⟩ := h
  unfold level at he
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

private theorem mem4 {m : ℕ} {q x : Site} :
    x ∈ simplex m q ↔ x 0 + x 1 + x 2 + x 3 = 6*(m:ℤ) ∧
      -q 0 ≤ x 0 ∧ -q 1 ≤ x 1 ∧ -q 2 ≤ x 2 ∧ -q 3 ≤ x 3 := by
  rw [mem_simplex]
  refine ⟨fun h => ⟨h.1,h.2 0,h.2 1,h.2 2,h.2 3⟩, fun h => ⟨h.1, ?_⟩⟩
  intro i
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

private def residual (q x : Site) : ℕ :=
  (x 1 + q 1 + x 2 + q 2 + x 3 + q 3).toNat

private theorem fiber (m : ℕ) (q : Site) (i : ℕ)
    (hi : (i:ℤ) ≤ 6*(m:ℤ) + ∑ j, q j) :
    ((simplex m q).filter (fun x => residual q x = i)).card = (cutRect 0 i 0 i 0 i).card := by
  rw [sum4] at hi
  apply card_bij (fun x _ => (x 1 + q 1, x 2 + q 2))
  · intro x hx
    rw [mem_filter, mem4] at hx
    unfold residual at hx
    simp only [cutRect, mem_filter, mem_product, mem_Icc]
    omega
  · intro x hx y hy he
    rw [mem_filter, mem4] at hx hy
    unfold residual at hx hy
    simp only [Prod.mk.injEq] at he
    funext j
    fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega
  · rintro ⟨u,v⟩ h
    simp only [cutRect, mem_filter, mem_product, mem_Icc] at h
    refine ⟨![6*(m:ℤ)+q 1+q 2+q 3-i, u-q 1, v-q 2, (i:ℤ)-u-v-q 3], ?_, ?_⟩
    · rw [mem_filter, mem4]
      simp [residual]
      omega
    · simp

private theorem fiber_count (m : ℕ) (q : Site) (i : ℕ)
    (hi : (i:ℤ) ≤ 6*(m:ℤ) + ∑ j, q j) :
    (((simplex m q).filter (fun x => residual q x = i)).card : ℝ) =
      ((i:ℝ)+1)*((i:ℝ)+2)/2 := by
  rw [fiber m q i hi, cut_count _ _ _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]
  push_cast
  ring

theorem simplex_count (m : ℕ) (q : Site) (h : 0 ≤ 6*(m:ℤ) + ∑ i, q i) :
    ((simplex m q).card : ℝ) = tetra (6*(m:ℝ) + ∑ i, (q i:ℝ)) := by
  let N := (6*(m:ℤ) + ∑ j, q j).toNat
  have hn : (N:ℤ) = 6*(m:ℤ) + ∑ j, q j := Int.toNat_of_nonneg h
  have hf : (↑(simplex m q) : Set Site).MapsTo (residual q) (↑(range (N+1))) := by
    intro x hx
    rw [mem_coe, mem4] at hx
    rw [mem_coe, mem_range]
    rw [sum4] at hn
    unfold residual
    omega
  let f := fun i : ℕ => (i:ℝ)*(i+1)*(i+2)/6
  have step (i : ℕ) (hi : i ∈ range (N+1)) :
      (((simplex m q).filter (fun x => residual q x = i)).card : ℝ) = f (i+1) - f i := by
    rw [mem_range] at hi
    rw [fiber_count _ _ _ (by omega)]
    dsimp [f]
    push_cast
    ring
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, sum_congr rfl step, sum_range_sub]
  have hn' : (N:ℝ) = 6*(m:ℝ) + ∑ i, (q i:ℝ) := by
    have hc := congrArg (Int.cast : ℤ → ℝ) hn
    push_cast at hc
    exact hc
  simp [f, tetra, hn']
  ring

/-- A single upper-bound violation changes just one coordinate lower bound. -/
theorem single_count {m : ℕ} {p q : Site} (hm : 100 ≤ m)
    (hp : Small m p) (hq : Small m q) (i : Fin 4) :
    (((simplex m q).filter (fun x => 3*(m:ℤ) + p i < x i)).card : ℝ) =
      tetra (3*(m:ℝ)+(∑ j, (q j:ℝ))-p i-q i-1) := by
  let q' : Site := fun j => if j = i then -(3*(m:ℤ) + p i + 1) else q j
  have hpi := hp.bounds i
  have hqi := hq.bounds i
  have eq : ((simplex m q).filter (fun x => 3*(m:ℤ) + p i < x i)) = simplex m q' := by
    ext x
    rw [mem_filter, mem_simplex, mem_simplex]
    constructor
    · rintro ⟨⟨he,hx⟩,h⟩
      refine ⟨he, fun j => ?_⟩
      by_cases hj : j = i
      · subst j; simp only [q', if_true]; omega
      · simpa [q', hj] using hx j
    · rintro ⟨he,hx⟩
      have hi := hx i
      simp only [q', if_true] at hi
      refine ⟨⟨he, fun j => ?_⟩, by omega⟩
      by_cases hj : j = i
      · subst j; omega
      · simpa [q', hj] using hx j
  have hs : 6*(m:ℤ) + (∑ j, q' j) = 3*(m:ℤ) + (∑ j, q j) - p i - q i - 1 := by
    rw [sum4, sum4]
    fin_cases i <;> simp [q'] <;> ring
  have hpos : 0 ≤ 6*(m:ℤ) + ∑ j, q' j := by
    rw [hs, sum4]
    have h0 := hq.bounds 0
    have h1 := hq.bounds 1
    have h2 := hq.bounds 2
    have h3 := hq.bounds 3
    omega
  rw [eq, simplex_count m q' hpos]
  have hr := congrArg (Int.cast : ℤ → ℝ) hs
  push_cast at hr
  rw [hr]

end FCC.Simplex

end SimplexPart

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

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section CompetitorsPart

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

/-- Pull an arbitrary indexed FCC packing back to the desired integral
sum level. The set of sites has no multiplicities. -/
theorem lift_packing {n : ℕ} (x : Fin n → Fin 3 → ℝ)
    (hx : ∀ i, x i ∈ A) (hp : Packing x) (r : ℤ) :
    ∃ s : Finset Site, (∀ y ∈ s, level y = r) ∧ s.card = n ∧
      oriented s embed = 2 * contacts x := by
  classical
  choose f hl he using fun i => embed_surj r (hx i)
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hh := hp i j hn
    rw [← he i, ← he j, hij, dist_self_sq] at hh
    norm_num at hh
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hl i
  · rw [card_image_of_injective _ hi]
    simp
  · rw [← oriented_univ x]
    symm
    apply oriented_congr _ _ _ _ f (fun i h => mem_image_of_mem _ h) hi
    · exact fun y hy => mem_image.mp hy
    · intro i _ j _
      rw [he, he]

/-- A positive lattice optimum is attained, including when the domain
of the supremum is represented as a set of natural numbers. -/
theorem lattice_max {n : ℕ} (hc : 0 < cA n) (r : ℤ) :
    ∃ s : Finset Site, (∀ y ∈ s, level y = r) ∧ s.card = n ∧
      oriented s embed = 2 * cA n := by
  let S := {m : ℕ | ∃ x : Fin n → Fin 3 → ℝ,
    (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}
  change 0 < sSup S at hc
  have hn : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hc
    simp at hc
  have hb : BddAbove S := by
    by_contra h
    rw [Nat.sSup_of_not_bddAbove h] at hc
    exact (lt_irrefl _ hc)
  have hm : cA n ∈ S := Nat.sSup_mem hn hb
  obtain ⟨x,hx,hp,he⟩ := hm
  rw [← he]
  exact lift_packing x hx hp r

end FCC

end CompetitorsPart


section PolarPart

/-!
# Polarization on the integer lattice

Move only the outer points with unoccupied reflected positions. Each contact
incident to a moving point is reflected at both endpoints. A contact image
can be recognized as reflected by the presence of an endpoint outside the old set.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

def energy (x : Site) : ℕ := (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2).toNat

private def moveArrow (M : Finset Site) (R : Site → Site) (p : Site × Site) : Site × Site :=
  if p.1 ∈ M ∨ p.2 ∈ M then (R p.1, R p.2) else p

private def recoverArrow (s : Finset Site) (R : Site → Site) (p : Site × Site) : Site × Site :=
  if p.1 ∈ s ∧ p.2 ∈ s then p else (R p.1, R p.2)

private theorem recover_move {s M : Finset Site} {R : Site → Site}
    (hR : Function.Involutive R) (hm : ∀ x ∈ M, R x ∉ s)
    (p : Site × Site) (hp : p ∈ arrows s embed) :
    recoverArrow s R (moveArrow M R p) = p := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy,_⟩ := mem_arrows.mp hp
  by_cases h : x ∈ M ∨ y ∈ M
  · have hnot : ¬ (R x ∈ s ∧ R y ∈ s) := by
      rintro ⟨ha,hb⟩
      exact h.elim (fun h' => hm x h' ha) (fun h' => hm y h' hb)
    simp only [moveArrow, if_pos h, recoverArrow, if_neg hnot, hR x, hR y]
  · simp [moveArrow, h, recoverArrow, hx, hy]

theorem polar_step {s : Finset Site} {r : ℤ} (hs : ∀ x ∈ s, level x = r)
    (R : Site → Site) (outer : Site → Prop)
    (hR : Function.Involutive R) (hl : ∀ x, level (R x) = level x)
    (hd : ∀ x y, normSq (R x) (R y) = normSq x y)
    (ho : ∀ x, outer x → ¬ outer (R x))
    (he : ∀ x, outer x → energy (R x) < energy x)
    (hc : ∀ x y, outer x → ¬ outer y → normSq x y = 2 → R y = y ∨ R x = y)
    (hm : ∃ x ∈ s, outer x ∧ R x ∉ s) :
    ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ (∑ x ∈ t, energy x) < ∑ x ∈ s, energy x := by
  classical
  let M := s.filter (fun x => outer x ∧ R x ∉ s)
  let t := (s \ M) ∪ M.image R
  have hM {x : Site} : x ∈ M ↔ x ∈ s ∧ outer x ∧ R x ∉ s := mem_filter
  have hsub : M ⊆ s := filter_subset _ _
  have habs : ∀ x ∈ M, R x ∉ s := fun _ hx => (hM.mp hx).2.2
  have hdis : Disjoint (s \ M) (M.image R) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact habs x hx (mem_sdiff.mp hy).1
  have keep {x : Site} (hx : x ∈ s) (hn : x ∉ M) : x ∈ t :=
    mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,hn⟩))
  have moved {x : Site} (hx : x ∈ M) : R x ∈ t :=
    mem_union.mpr (Or.inr (mem_image_of_mem R hx))
  have neighbor {x y : Site} (hx : x ∈ M) (hy : y ∈ s)
      (h : sqDist (embed x) (embed y) = 1) : R y ∈ t := by
    by_cases hm' : y ∈ M
    · exact moved hm'
    by_cases hyo : outer y
    · have hys : R y ∈ s := by
        by_contra hh
        exact hm' (hM.mpr ⟨hy,hyo,hh⟩)
      exact keep hys (fun hmem => ho y hyo (hM.mp hmem).2.1)
    have hn := (embed_contact ((hs x (hsub hx)).trans (hs y hy).symm)).mp h
    rcases hc x y (hM.mp hx).2.1 hyo hn with hfix | hhit
    · rw [hfix]
      exact keep hy hm'
    · exact False.elim (habs x hx (hhit.symm ▸ hy))
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hy | hy
    · exact hs x (mem_sdiff.mp hy).1
    · obtain ⟨y,hyM,rfl⟩ := mem_image.mp hy
      exact (hl y).trans (hs y (hsub hyM))
  · unfold t
    rw [card_union_of_disjoint hdis, card_image_of_injective _ hR.injective,
      card_sdiff_add_card_eq_card hsub]
  · unfold oriented
    apply card_le_card_of_injOn (moveArrow M R)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy,h⟩ := mem_arrows.mp hp
      by_cases hm' : x ∈ M ∨ y ∈ M
      · simp only [moveArrow, if_pos hm']
        have hxy : level x = level y := (hs _ hx).trans (hs _ hy).symm
        have hxy' : level (R x) = level (R y) := by rw [hl, hl, hxy]
        have hc' : sqDist (embed (R x)) (embed (R y)) = 1 :=
          (embed_contact hxy').mpr ((hd x y).trans ((embed_contact hxy).mp h))
        apply mem_arrows.mpr
        rcases hm' with hx' | hy'
        · exact ⟨moved hx', neighbor hx' hy h, hc'⟩
        · exact ⟨neighbor hy' hx ((dist_comm_sq _ _).trans h), moved hy', hc'⟩
      · simp only [moveArrow, if_neg hm']
        exact mem_arrows.mpr ⟨keep hx (fun h' => hm' (.inl h')),
          keep hy (fun h' => hm' (.inr h')), h⟩
    · intro p hp q hq heq
      calc
        p = recoverArrow s R (moveArrow M R p) := (recover_move hR habs p hp).symm
        _ = recoverArrow s R (moveArrow M R q) := congrArg (recoverArrow s R) heq
        _ = q := recover_move hR habs q hq
  · have hnon : M.Nonempty := by
      obtain ⟨x,hx,h⟩ := hm
      exact ⟨x,hM.mpr ⟨hx,h⟩⟩
    have hdec : (∑ x ∈ M, energy (R x)) < ∑ x ∈ M, energy x :=
      sum_lt_sum_of_nonempty hnon (fun x hx => he x (hM.mp hx).2.1)
    unfold t
    rw [sum_union hdis, sum_image hR.injective.injOn]
    calc
      _ < (∑ x ∈ s \ M, energy x) + ∑ x ∈ M, energy x :=
        Nat.add_lt_add_left hdec _
      _ = _ := sum_sdiff hsub

end FCC

end PolarPart


section CompressionPart

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

/-- A single plane reflection improves the energy of any nonbalanced set. -/
theorem improve {s : Finset Site} {r : ℤ} (hs : ∀ x ∈ s, level x = r)
    (hb : ¬ Balanced s) :
    ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ (∑ x ∈ t, energy x) < ∑ x ∈ s, energy x := by
  unfold Balanced at hb
  push Not at hb
  obtain ⟨x,hx,i,j,hij,d,hd,ho,hm⟩ := hb
  refine polar_step hs (flipAt i j d) (fun y => d < y i - y j)
    (Balance.invol hij d) (Balance.same_level hij d) (Balance.isom hij d)
    (Balance.outer_flip hij d) ?_ (Balance.crossing hij d) ⟨x,hx,ho,hm⟩
  intro y hy
  simpa only [normSq, Pi.zero_apply, sub_zero, energy] using Balance.energy_drop hij d hd y hy

/-- Finite compression by minimizing total squared norm. No assumption
of symmetry or of convexity of the initial FCC set is made. -/
theorem compress {s : Finset Site} {r : ℤ} (hs : ∀ x ∈ s, level x = r) :
    ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ Balanced t := by
  classical
  let P := fun w : ℕ => ∃ t : Finset Site, (∀ x ∈ t, level x = r) ∧ t.card = s.card ∧
      oriented s embed ≤ oriented t embed ∧ (∑ x ∈ t, energy x) = w
  have hP : ∃ w, P w := ⟨_,s,hs,rfl,le_rfl,rfl⟩
  obtain ⟨t,ht,hcard,hedge,hw⟩ := Nat.find_spec hP
  refine ⟨t,ht,hcard,hedge,?_⟩
  by_contra hb
  obtain ⟨u,hu,hcard',hedge',hless⟩ := improve ht hb
  rw [hw] at hless
  exact Nat.find_min hP hless ⟨u,hu,hcard'.trans hcard,hedge.trans hedge',rfl⟩

end FCC

end CompressionPart

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.


namespace FCC

/-- All sufficiently large scales, without a parity restriction. -/
def scale (k : ℕ) : ℕ := k

/-- Compare every population in a cubic shell at once. -/
def Competitive (k : ℕ) (s : Finset Site) : Prop :=
  (∀ x ∈ s, level x = 6 * (scale k : ℤ)) ∧
  (16 * (scale k:ℝ)^3 ≤ s.card ∧ (s.card:ℝ) ≤ 16 * (scale k:ℝ)^3 + 50 * (scale k:ℝ)^2) ∧
  Balanced s ∧ (J s : ℝ) ≤ 48 * (scale k:ℝ)^2 + 120 * (scale k:ℝ)

end FCC

section LocalCostPart

namespace FCC
open Finset

/-- The two geometric line estimates separated at the intersection. -/
def LineCosts (m : ℝ) (s p : Finset Site) : Prop :=
  23 * ((s \ p).card : ℝ) ≤ 10*m*((J s : ℝ)-J (s ∩ p)) ∧
  10*m*((J p : ℝ)-J (s ∩ p)) ≤ 17 * ((p \ s).card : ℝ)

/-- Gain in the projection count relative to the signed population difference. -/
theorem stability_cost {m : ℝ} {s p : Finset Site} (h : LineCosts m s p) :
    ∃ E : ℝ, |(s.card : ℝ)-p.card| ≤ E ∧
      2*((s.card : ℝ)-p.card)+3*E/10 ≤ m*((J s : ℝ)-J p) := by
  have ha : ((s \ p).card : ℝ) + (s ∩ p).card = s.card := by
    exact_mod_cast card_sdiff_add_card_inter s p
  have hb : ((p \ s).card : ℝ) + (s ∩ p).card = p.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter p s
  have hp : (0 : ℝ) ≤ (s \ p).card := by positivity
  have hq : (0 : ℝ) ≤ (p \ s).card := by positivity
  refine ⟨((s \ p).card : ℝ) + (p \ s).card, abs_le.mpr ⟨?_,?_⟩, ?_⟩
  · linarith only [ha,hb,hp]
  · linarith only [ha,hb,hq]
  · linarith only [ha,hb,hp,h.1,h.2]

namespace Fit

noncomputable def predicted (m : ℝ) (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) : ℝ :=
  nominal m + m^2*weighted (reals p) (reals q) (reals r) +
  m*(directQuad (reals p) (reals q) (reals r) +
    lin (weighted (reals p) (reals q) (reals r)) (∑ i, (reals p i + reals q i)))

/-- A sufficient finite certificate using the actual set of comparison sites.
The projection equation and the population remainder refer to the same shifts. -/
theorem of_set {k : ℕ} {s P : Finset Site}
    (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) {T : ℝ}
    (hz : |weighted (reals p) (reals q) (reals r)| ≤ 3*(scale k : ℝ)/50)
    (hr : (∑ i, (residual (reals p) (reals q) i)^2) ≤ 1)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r))
    (htm : T ≤ 3*(scale k : ℝ)/100)
    (hh : |(P.card : ℝ)-predicted (scale k) p q r| ≤ 78*T^3/25 + 29*T^2 + 25*T)
    (hj : (J P : ℝ) = rectangles (scale k) (reals p) (reals q) (reals r))
    (hc : LineCosts (scale k) s P) :
    Fitted (scale k) s.card (J s) := by
  obtain ⟨E,hw,hd⟩ := stability_cost hc
  rw [hj] at hd
  refine of_support p q r (P := P.card) hz hr ht0 ht htm hh ?_ ?_ hw hd ?_
  · unfold predicted
    ring
  · rfl
  · exact ⟨(J P:ℤ), by simpa using hj.symm⟩

end Fit
end FCC

end LocalCostPart


section PolynomialPart

/-!
A polynomial remainder bound for the fourteen perturbed supports.
The exact count formula is separated from the inequalities, so this
file does not need an ordering of unit steps on the boundary.
-/

namespace FCC.Fit

noncomputable section

/-- Inclusion-exclusion expression with four individual upper caps
and six cuts on the coordinate pairs. -/
def exactSize (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  let f := fun t : ℝ => (t+1)*(t+2)*(t+3)/6
  let Q := ∑ i, q i
  f (6*m+Q) - (∑ i, f (3*m+Q-p i-q i-1)) -
    ∑ j, (let a := m + pairSum p j - r j
          let b := m + oppositeSum q j - r j
          b*(b+1)*(3*a-b+1)/6)

private def vertexTerm (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  p i ^ 3 - 3*(p i)^2*((∑ k, q k)-q i)

private def edgeTerm (a b r : ℝ) : ℝ :=
  2*r^3 - 3*(a+b)*r^2 + 6*a*b*r

private def cubicTerm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ i, vertexTerm p q i) + (∑ i, vertexTerm q p i) +
    ∑ j, edgeTerm (pairSum p j) (oppositeSum q j) (r j)

private def quadraticTerm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ j, (pairSum p j + oppositeSum q j)*r j) - normSq p q r

private def linearTerm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  2*(∑ i, p i) + 2*(∑ i, q i) + ∑ j, r j

private theorem expansion (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    6*(exactSize m p q r - (nominal m + m^2*weighted p q r +
      m*(directQuad p q r + lin (weighted p q r) (∑ i, (p i+q i))))) =
      cubicTerm p q r + 3*quadraticTerm p q r + linearTerm p q r := by
  simp [exactSize, nominal, weighted, directQuad, lin, cubicTerm, quadraticTerm,
    linearTerm, vertexTerm, edgeTerm, pairSum, oppositeSum, pairProd, normSq,
    Fin.sum_univ_four, Fin.sum_univ_six]
  ring

private theorem product_bound (a b r T : ℝ) (ht : 0 ≤ T) (hr : |r| ≤ T)
    (hab : a^2+b^2 ≤ 2*T^2) :
    |6*a*b*r| ≤ T*(a^2+b^2) + 5*T*r^2 := by
  rcases ht.eq_or_lt with h | h
  · have he : r = 0 := abs_nonpos_iff.mp (by linarith only [hr, h])
    simp [he, ← h]
  have hab' : 2*|a| * |b| ≤ a^2+b^2 := by
    linarith only [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
  have h' : 12*T*|r| ≤ 4*T^2 + 9*r^2 := by
    linarith only [sq_nonneg (2*T-3*|r|), sq_abs r]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_right hab' (mul_nonneg ht (abs_nonneg r)),
    mul_le_mul_of_nonneg_right h' (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    mul_le_mul_of_nonneg_right hab (sq_nonneg r), mul_nonneg (sq_nonneg T) (sq_nonneg r)]

private theorem edge_bound (a b r T : ℝ) (ht : 0 ≤ T) (hr : |r| ≤ T)
    (hab : a^2+b^2 ≤ 2*T^2) :
    |edgeTerm a b r| ≤ T*(a^2+b^2) + 13*T*r^2 := by
  have hx : (a+b)^2 ≤ (2*T)^2 := by
    linarith only [hab, sq_nonneg (a-b)]
  have ha : |a+b| ≤ 2*T := by
    have ha' := sq_le_sq.mp hx
    rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*T)] at ha'
  have hlo : -8*T ≤ 2*r - 3*(a+b) := by
    linarith only [(abs_le.mp hr).1, (abs_le.mp ha).2]
  have hhi : 2*r - 3*(a+b) ≤ 8*T := by
    linarith only [(abs_le.mp hr).2, (abs_le.mp ha).1]
  obtain ⟨hp, hq⟩ := abs_le.mp (product_bound a b r T ht hr hab)
  unfold edgeTerm
  apply abs_le.mpr
  constructor
  · linarith only [hp, mul_le_mul_of_nonneg_right hlo (sq_nonneg r)]
  · linarith only [hq, mul_le_mul_of_nonneg_right hhi (sq_nonneg r)]

private theorem vertex_bound (p q : Fin 4 → ℝ) (T : ℝ)
    (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) (i : Fin 4) :
    |vertexTerm p q i| ≤ 10*T*(p i)^2 := by
  have h3 : |(∑ k, q k)-q i| ≤ 3*T := by
    rw [Fin.sum_univ_four]
    apply abs_le.mpr
    fin_cases i <;> constructor <;> simp <;>
      linarith only [(abs_le.mp (hq 0)).1, (abs_le.mp (hq 0)).2,
        (abs_le.mp (hq 1)).1, (abs_le.mp (hq 1)).2,
        (abs_le.mp (hq 2)).1, (abs_le.mp (hq 2)).2,
        (abs_le.mp (hq 3)).1, (abs_le.mp (hq 3)).2]
  have hlo : -10*T ≤ p i - 3*((∑ k, q k)-q i) := by
    linarith only [(abs_le.mp (hp i)).1, (abs_le.mp h3).2]
  have hhi : p i - 3*((∑ k, q k)-q i) ≤ 10*T := by
    linarith only [(abs_le.mp (hp i)).2, (abs_le.mp h3).1]
  unfold vertexTerm
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hlo (sq_nonneg (p i))]
  · linarith only [mul_le_mul_of_nonneg_right hhi (sq_nonneg (p i))]

private def sqSum {n : ℕ} (p : Fin n → ℝ) : ℝ := ∑ i, (p i)^2

private theorem sqSum_nonneg {n : ℕ} (p : Fin n → ℝ) : 0 ≤ sqSum p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem coordinate_bound {n : ℕ} (p : Fin n → ℝ) {T : ℝ}
    (ht : 0 ≤ T) (h : sqSum p ≤ T^2) (i : Fin n) :
    |p i| ≤ T := by
  have hi : (p i)^2 ≤ sqSum p :=
    Finset.single_le_sum (f := fun j => (p j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have ha := sq_le_sq.mp (hi.trans h)
  rwa [abs_of_nonneg ht] at ha

private theorem pair_bounds (p : Fin 4 → ℝ) (j : Fin 6) :
    (pairSum p j)^2 ≤ 2*sqSum p ∧ (oppositeSum p j)^2 ≤ 2*sqSum p := by
  fin_cases j <;> constructor <;>
    simp [pairSum, oppositeSum, sqSum, Fin.sum_univ_four] <;>
    linarith only [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3),
      sq_nonneg (p 0-p 1), sq_nonneg (p 0-p 2), sq_nonneg (p 0-p 3),
      sq_nonneg (p 1-p 2), sq_nonneg (p 1-p 3), sq_nonneg (p 2-p 3)]

private theorem all_pairs (p : Fin 4 → ℝ) :
    (∑ j, (pairSum p j)^2) ≤ 6*sqSum p ∧
    (∑ j, (oppositeSum p j)^2) ≤ 6*sqSum p := by
  simp [sqSum, pairSum, oppositeSum, Fin.sum_univ_six, Fin.sum_univ_four]
  constructor <;>
    linarith only [sq_nonneg (p 0-p 1), sq_nonneg (p 0-p 2), sq_nonneg (p 0-p 3),
      sq_nonneg (p 1-p 2), sq_nonneg (p 1-p 3), sq_nonneg (p 2-p 3)]

private theorem sum_vertices (p q : Fin 4 → ℝ) {T : ℝ}
    (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) :
    |∑ i, vertexTerm p q i| ≤ 10*T*sqSum p := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [sqSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => vertex_bound p q T hp hq i

private theorem cubic_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {T : ℝ} (ht : 0 ≤ T) (hs : T^2 = sqSum p + sqSum q + sqSum r)
    (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) (hr : ∀ j, |r j| ≤ T) :
    |cubicTerm p q r| ≤ 16*T^3 := by
  have hpoint (j : Fin 6) :
      (pairSum p j)^2 + (oppositeSum q j)^2 ≤ 2*T^2 := by
    linarith only [(pair_bounds p j).1, (pair_bounds q j).2, hs, sqSum_nonneg r]
  have he : |∑ j, edgeTerm (pairSum p j) (oppositeSum q j) (r j)| ≤
      ∑ j, (T*((pairSum p j)^2 + (oppositeSum q j)^2) + 13*T*(r j)^2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => edge_bound _ _ _ T ht (hr j) (hpoint j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum] at he
  change _ ≤ T*((∑ j, (pairSum p j)^2) + ∑ j, (oppositeSum q j)^2) +
    13*T*sqSum r at he
  have hv := sum_vertices p q hp hq
  have hw := sum_vertices q p hq hp
  unfold cubicTerm
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) he).trans
  linarith only [hv, hw, congrArg (fun z => T*z) hs,
    mul_le_mul_of_nonneg_left (all_pairs p).1 ht,
    mul_le_mul_of_nonneg_left (all_pairs q).2 ht, mul_nonneg ht (sqSum_nonneg r)]

private theorem quadratic_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {T : ℝ} (ht : T^2 = normSq p q r) (hs : T^2 = sqSum p + sqSum q + sqSum r) :
    |quadraticTerm p q r| ≤ 7*T^2 := by
  have hpoint (a b c : ℝ) : |(a+b)*c| ≤ (a^2+b^2)+c^2 := by
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg (a+c), sq_nonneg (b+c), sq_nonneg a, sq_nonneg b]
    · linarith only [sq_nonneg (a-c), sq_nonneg (b-c), sq_nonneg a, sq_nonneg b]
  have h : |∑ j, (pairSum p j + oppositeSum q j)*r j| ≤
      ∑ j, (((pairSum p j)^2+(oppositeSum q j)^2) + (r j)^2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun _ _ => hpoint _ _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  change _ ≤ (∑ j, (pairSum p j)^2) + (∑ j, (oppositeSum q j)^2) + sqSum r at h
  unfold quadraticTerm
  rw [← ht]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg T)]
  linarith only [h, hs, sqSum_nonneg r, (all_pairs p).1, (all_pairs q).2]

private theorem linear_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {T : ℝ} (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) (hr : ∀ j, |r j| ≤ T) :
    |linearTerm p q r| ≤ 22*T := by
  have hsum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ T) :
      |∑ i, x i| ≤ n*T := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  have h1 : |∑ i, p i| ≤ 4*T := by simpa using hsum p hp
  have h2 : |∑ i, q i| ≤ 4*T := by simpa using hsum q hq
  have h3 : |∑ j, r j| ≤ 6*T := by simpa using hsum r hr
  unfold linearTerm
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1]
  · linarith only [(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2]

/-- Direct bound on the remainder after the leading size terms.
This slightly sharper inequality holds for real as well as integral shifts. -/
theorem exactSize_bound_real {m T : ℝ} (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq p q r) :
    |exactSize m p q r - (nominal m + m^2*weighted p q r +
      m*(directQuad p q r + lin (weighted p q r) (∑ i, (p i+q i))))| ≤
      8*T^3/3 + 7*T^2/2 + 11*T/3 := by
  have hs : T^2 = sqSum p + sqSum q + sqSum r := by
    simpa [normSq, sqSum, Finset.sum_add_distrib] using ht
  have hp := coordinate_bound p ht0 (by linarith only [hs, sqSum_nonneg q, sqSum_nonneg r])
  have hq := coordinate_bound q ht0 (by linarith only [hs, sqSum_nonneg p, sqSum_nonneg r])
  have hr := coordinate_bound r ht0 (by linarith only [hs, sqSum_nonneg p, sqSum_nonneg q])
  obtain ⟨hc1, hc2⟩ := abs_le.mp (cubic_bound p q r ht0 hs hp hq hr)
  obtain ⟨hq1, hq2⟩ := abs_le.mp (quadratic_bound p q r ht hs)
  obtain ⟨hl1, hl2⟩ := abs_le.mp (linear_bound p q r hp hq hr)
  apply abs_le.mpr
  constructor
  · linarith only [expansion m p q r, hc1, hq1, hl1]
  · linarith only [expansion m p q r, hc2, hq2, hl2]

/-- An exact size count implies the error bound required by the finite
stability argument, without any assumption on how the levels are moved. -/
theorem exactSize_bound {m T : ℝ} (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r)) :
    |exactSize m (reals p) (reals q) (reals r) - predicted m p q r| ≤
      78*T^3/25 + 29*T^2 + 25*T := by
  unfold predicted
  apply (exactSize_bound_real _ _ _ ht0 ht).trans
  linarith only [ht0, sq_nonneg T, show 0 ≤ T^3 by positivity]

/-- The norm hypothesis for the remainder estimate puts all fourteen
integer levels in the coordinate ranges needed for the cut counts. -/
theorem exactSize_coordinates {m : ℕ} {T : ℝ} (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r))
    (hm : T ≤ 3*(m : ℝ)/100) :
    (∀ i, 100*|p i| ≤ 3*(m : ℤ)) ∧ (∀ i, 100*|q i| ≤ 3*(m : ℤ)) ∧
      ∀ j, 100*|r j| ≤ 3*(m : ℤ) := by
  have hs : T^2 = sqSum (reals p) + sqSum (reals q) + sqSum (reals r) := by
    simpa [normSq, sqSum, Finset.sum_add_distrib] using ht
  have cap {n : ℕ} (x : Fin n → ℤ) (hh : sqSum (reals x) ≤ T^2) (i : Fin n) :
      100*|x i| ≤ 3*(m : ℤ) := by
    have hv : |(x i : ℝ)| ≤ T := coordinate_bound (reals x) ht0 hh i
    have hi : 100*|(x i : ℝ)| ≤ 3*(m : ℝ) := by linarith only [hv, hm]
    exact_mod_cast hi
  refine ⟨cap p ?_, cap q ?_, cap r ?_⟩ <;>
    linarith only [hs, sqSum_nonneg (reals p), sqSum_nonneg (reals q), sqSum_nonneg (reals r)]

end

end FCC.Fit

end PolynomialPart


section ProjectionFormulaPart

namespace FCC
open Fit

variable {m : ℕ} {p q : Fin 4 → ℤ} {r : Fin 6 → ℤ}

private theorem cut_size (hp : Small m p) (hq : Small m q) (hr : Small m r)
    (i j : Fin 4) (a b : Fin 6) :
    ((cutRect (-q i) (3*(m:ℤ)+p i) (-q j) (3*(m:ℤ)+p j)
      ((m:ℤ)-r b) (5*(m:ℤ)+r a)).card : ℝ) =
    (3*(m:ℝ) + p i + q i + 1)*(3*(m:ℝ) + p j + q j + 1) -
    ((m:ℝ) + (p i + (p j:ℝ)) - r a)*((m:ℝ) + (p i + (p j:ℝ)) - r a+1)/2 -
    ((m:ℝ) + (q i + (q j:ℝ)) - r b)*((m:ℝ) + (q i + (q j:ℝ)) - r b+1)/2 := by
  have hpi := hp.bounds i
  have hpj := hp.bounds j
  have hqi := hq.bounds i
  have hqj := hq.bounds j
  have hra := hr.bounds a
  have hrb := hr.bounds b
  rw [cut_count _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  push_cast
  ring

/-- Exact number of occupied lines of the fitted polytope. The rectangle
calculation counts actual fibers, even at the corners. -/
theorem J_poly (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    (J (poly m p q r) : ℝ) = rectangles m (reals p) (reals q) (reals r) := by
  rw [J, proj01 hm hp hq hr, proj02 hm hp hq hr, proj03 hm hp hq hr,
    proj12 hm hp hq hr, proj13 hm hp hq hr, proj23 hm hp hq hr]
  simp only [Nat.cast_add, cut_size hp hq hr]
  simp [rectangles, Fin.sum_univ_six, pairProd, pairSum, oppositeSum, reals]
  ring

end FCC

end ProjectionFormulaPart


section RemainingPart

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC
open Fit

/-- Compare every compressed rival with some slightly shifted polytope.
The two bounds in LineCosts count the losses at their intersection. -/
def LocalGeometry (k : ℕ) : Prop :=
  ∀ s, Competitive k s → ∃ (p q : Site) (r : Fin 6 → ℤ),
    Tight (scale k) p ∧ Tight (scale k) q ∧ Tight (scale k) r ∧
    LineCosts (scale k) s (poly (scale k) p q r)

/-- Bound the error in the cubic population formula uniformly over
small integer shifts, after removing a common translation. -/
def LatticeRemainder (m : ℕ) : Prop :=
  ∀ (p q : Site) (r : Fin 6 → ℤ) (T : ℝ), 0 ≤ T →
    T^2 = Fit.normSq (reals p) (reals q) (reals r) → T ≤ 3*(m:ℝ)/100 →
    |((poly m p q r).card : ℝ) - predicted m p q r| ≤ 78*T^3/25 + 29*T^2 + 25*T

/-- One way to prove the second estimate is to verify the actual
layer-by-layer telescoping identity, including its stepwise error. -/
theorem remainder_of_layers {m : ℕ}
    (h : ∀ (p q : Site) (r : Fin 6 → ℤ),
      Real.sqrt (Fit.normSq (reals p) (reals q) (reals r)) ≤ 3*(m:ℝ)/100 →
      LayerData m (poly m p q r).card p q r) : LatticeRemainder m := by
  intro p q r T ht0 ht htm
  have hsq : Real.sqrt (Fit.normSq (reals p) (reals q) (reals r)) = T := by
    rw [← ht, Real.sqrt_sq ht0]
  have hdata := h p q r (hsq.trans_le htm)
  unfold LayerData at hdata
  rw [hsq] at hdata
  obtain ⟨n,f,hn,hf,he⟩ := hdata
  have hb := path_remainder n f ht0 hn hf
  rw [he]
  unfold predicted
  simpa only [add_sub_cancel_left] using hb

/-- All hypotheses required by the verified integer obstruction follow
from these two explicit estimates. -/
theorem fit_of_estimates {k : ℕ} (hk : 1000 ≤ scale k)
    (hgeom : LocalGeometry k) (hpop : LatticeRemainder (scale k))
    (s : Finset Site) (hs : Competitive k s) : Fitted (scale k) s.card (J s) := by
  obtain ⟨p,q,r,hp,hq,hr,hcost⟩ := hgeom s hs
  obtain ⟨v,T,hv,hz,he,ht0,ht,htm⟩ := Fit.normalize hk hp hq hr
  have hh := hpop (p-v) (q+v) (r-intPair v) T ht0 ht htm
  rw [← translate_count _ p q r v hv] at hh
  refine Fit.of_set (k := k) _ _ _ hz he ht0 ht htm hh ?_ hcost
  rw [translate_rectangles _ _ _ _ _ hv]
  exact J_poly (by omega) hp.small hq.small hr.small

end FCC

end RemainingPart


section FinalStepPart

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC
open Fit

/-- The signed inclusion-exclusion polynomial counts all lattice points exactly. -/
theorem exact_population {m : ℕ} {p q : Site} {r : Fin 6 → ℤ}
    (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    ((poly m p q r).card : ℝ) = exactSize m (reals p) (reals q) (reals r) := by
  rw [poly_count hm hp hq hr]
  rfl

theorem lattice_remainder {m : ℕ} (hm : 100 ≤ m) : LatticeRemainder m := by
  intro p q r T ht0 ht htm
  obtain ⟨hp,hq,hr⟩ := exactSize_coordinates p q r ht0 ht htm
  rw [exact_population hm hp hq hr]
  exact exactSize_bound p q r ht0 ht


end FCC

end FinalStepPart

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section LocalPart

namespace FCC
open Finset Holes

theorem dense_holes {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s : Finset Site}
    (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s)
    (hd : DenseInside m p q r s) (hcore : Core m s) :
    10*(m:ℝ)*((J (poly m p q r):ℝ)-J (s ∩ poly m p q r)) ≤
      17*((poly m p q r \ s).card:ℝ) := by
  apply incidence
  · intro i z hz
    exact long_strip hm hp hq hr (mem_sdiff.mp hz).1
  intro i z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp hz).1
  by_cases ha : Inner m (x (A i))
  · by_cases he : Inner m (x (B i))
    · have ht : ¬Middle m (peelPair x i) :=
        fun h => absent hm hp hq hr hs hb hz (hcore i x ha he h)
      exact pair_cross hm hp hq hr hs hb ho hd hx ht
    · exact single_cross hm hp hq hr hs hb ho hd hx (Or.inr ⟨rfl,rfl⟩) he
  · exact single_cross hm hp hq hr hs hb ho hd hx (Or.inl ⟨rfl,rfl⟩) ha

theorem local_estimates {m : ℕ} {s : Finset Site} (hm : 10000 ≤ m)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s)
    (hcore : Core m s) :
    ∃ (p q : Site) (r : Fin 6 → ℤ), Tight m p ∧ Tight m q ∧ Tight m r ∧
      LineCosts m s (poly m p q r) := by
  obtain ⟨p,q,r,hp,hq,hr,ht,hd,h₁,h₂,h₃⟩ := fit_levels hm hs hb ho
  exact ⟨p,q,r,hp,hq,hr,peel_cost (by omega) hs ht,
    dense_holes hm h₁ h₂ h₃ hs hb ho hd hcore⟩


end FCC

end LocalPart


section CorePart

/-!
# From a small deficit to an occupied core

An absent site well inside the reference polytope forces a box of
absences. Transfer independently from a smallest coordinate to each
of the other three. Reversing any positive transfer is a balancing
reflection, so all of these new sites must be absent too.
-/

namespace FCC.Holes
open Finset

variable {m : ℕ} {x : Site} {s : Finset Site} {a b c d : Fin 4}

private def deep (m : ℕ) (x : Site) : Prop :=
  level x = 6*(m:ℤ) ∧ (∀ j, Inner m (x j)) ∧ ∀ i, Middle m (peelPair x i)

private def push (a d : Fin 4) (n : ℕ) (x : Site) : Site :=
  fun k => if k = a then x a + n else if k = d then x d - n else x k

private theorem push_missing (hb : Balanced s) (hx : x ∉ s) (had : a ≠ d)
    (hle : x d ≤ x a) (n : ℕ) : push a d n x ∉ s := by
  by_cases hn : n = 0
  · have he : push a d n x = x := by
      funext k
      unfold push
      split
      · subst k; simp [hn]
      · split
        · subst k; simp [hn]
        · rfl
    rwa [he]
  intro hy
  have he : flipAt a d (x a - x d + n) (push a d n x) = x := by
    funext k
    simp only [flipAt, push, if_true, if_false, had.symm]
    split
    · subst k; omega
    · split
      · subst k; omega
      · rfl
  apply hx
  rw [← he]
  exact hb _ hy a d had _ (by omega) (by simp [push, had.symm]; omega)

private theorem push_bound (a d : Fin 4) (n : ℕ) (x : Site) (k : Fin 4) :
    -(n:ℤ) ≤ push a d n x k - x k ∧ push a d n x k - x k ≤ (n:ℤ) := by
  unfold push
  split
  · subst k; omega
  · split
    · subst k; omega
    · omega

private def spread (a b c d : Fin 4) (x : Site) (t : ℕ × ℕ × ℕ) : Site :=
  push c d t.2.2 (push b d t.2.1 (push a d t.1 x))

private theorem others (d : Fin 4) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Line.Order4 a b c d := by
  fin_cases d
  · exact ⟨1,2,3,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; unfold level; ring!⟩
  · exact ⟨0,2,3,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; unfold level; ring!⟩
  · exact ⟨0,1,3,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; unfold level; ring!⟩
  · exact ⟨0,1,2,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; rfl⟩

private theorem spread_inside (hx : deep m x) (t : ℕ × ℕ × ℕ)
    (ha : t.1 ≤ m/1000000) (hb : t.2.1 ≤ m/1000000) (hc : t.2.2 ≤ m/1000000)
    (hl : level (spread a b c d x t) = level x) :
    spread a b c d x t ∈ poly m 0 0 0 := by
  let y := spread a b c d x t
  have he (k : Fin 4) :
      -(3*(m:ℤ)) ≤ 1000000*(y k - x k) ∧ 1000000*(y k - x k) ≤ 3*(m:ℤ) := by
    have h1 := push_bound a d t.1 x k
    have h2 := push_bound b d t.2.1 (push a d t.1 x) k
    have h3 := push_bound c d t.2.2 (push b d t.2.1 (push a d t.1 x)) k
    unfold y spread
    omega
  change y ∈ poly m 0 0 0
  refine mem_all.mpr ⟨hl.trans hx.1, ?_, ?_⟩
  · intro k
    have hu := hx.2.1 k
    unfold Inner at hu
    have := he k
    simp only [Pi.zero_apply, neg_zero, add_zero]
    omega
  · intro i
    have hv := (hx.2.2 i).2
    rw [pair_eq] at hv ⊢
    have h1 := he (A i)
    have h2 := he (B i)
    simp only [Pi.zero_apply, add_zero]
    omega

private theorem deep_mem (hb : Balanced s)
    (hc : 10^24 * (poly m 0 0 0 \ s).card ≤ m^3) (hx : deep m x) : x ∈ s := by
  by_contra hn
  obtain ⟨d, _, hd⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨a, b, c, hab, hac, had, hbc, hbd, hcd, ho⟩ := others d
  let N := m/1000000 + 1
  let T := range N ×ˢ (range N ×ˢ range N)
  have hbox : T.card ≤ (poly m 0 0 0 \ s).card := by
    apply card_le_card_of_injOn (spread a b c d x)
    · intro t ht
      change t ∈ T at ht
      simp only [T, mem_product, mem_range, N] at ht
      apply mem_sdiff.mpr
      constructor
      · apply spread_inside hx t (by omega) (by omega) (by omega)
        rw [ho, ho x]
        simp [spread, push, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
          hbc.symm, hbd.symm, hcd.symm]
        omega
      · have h1 := push_missing hb hn had (hd a (mem_univ _)) t.1
        have h2 := push_missing hb h1 hbd (by
          have := hd b (mem_univ _)
          simp [push, had.symm, hab.symm, hbd]
          omega) t.2.1
        exact push_missing hb h2 hcd (by
          have := hd c (mem_univ _)
          simp [push, had.symm, hbd.symm, hac.symm, hbc.symm, hcd]
          omega) t.2.2
    · intro t _ u _ he
      have ha := congrFun he a
      have hb' := congrFun he b
      have hc' := congrFun he c
      simp [spread, push, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, hbc.symm] at ha hb' hc'
      exact Prod.ext ha (Prod.ext hb' hc')
  have hN : m < 10^8*N := by unfold N; omega
  have hlt := Nat.pow_lt_pow_left hN (show 3 ≠ 0 by decide)
  rw [mul_pow, ← pow_mul] at hlt
  have he : T.card = N^3 := by simp [T, pow_succ, mul_assoc]
  rw [he] at hbox
  exact hlt.not_ge ((Nat.mul_le_mul_left (10^24) hbox).trans hc)

private theorem deep_iff (u v z w : ℤ) :
    deep m ![u,v,z,w] ↔ u+v+z+w = 6*(m:ℤ) ∧
      Inner m u ∧ Inner m v ∧ Inner m z ∧ Inner m w ∧
      Middle m (u+v) ∧ Middle m (u+z) ∧ Middle m (u+w) ∧
      Middle m (v+z) ∧ Middle m (v+w) ∧ Middle m (z+w) := by
  simp [deep, level, Fin.forall_fin_succ, peelPair, and_assoc]

/-- Keep the two specified coordinates and split the remaining sum as
evenly as possible. All six pair sums stay in the interior. -/
private theorem deep_completion (hm : 100000000 ≤ m) (i : Fin 6)
    (hu : Inner m (x (A i))) (hv : Inner m (x (B i))) (hs : Middle m (peelPair x i)) :
    ∃ y, deep m y ∧ key i y = key i x := by
  rw [pair_eq] at hs
  rw [key_eq i x]
  generalize x (A i) = u at hu hs ⊢
  generalize x (B i) = v at hv hs ⊢
  let z := (6*(m:ℤ)-u-v)/2
  let w := 6*(m:ℤ)-u-v-z
  have hsum : u+v+z+w = 6*(m:ℤ) := by unfold w; omega
  have hzw : z ≤ w ∧ w ≤ z+1 := by unfold w z; omega
  have h : Inner m z ∧ Inner m w ∧ Middle m (z+w) ∧ Middle m (u+z) ∧
      Middle m (u+w) ∧ Middle m (v+z) ∧ Middle m (v+w) := by
    unfold Inner Middle at *
    omega
  obtain ⟨hz, hw, hzw', huz, huw, hvz, hvw⟩ := h
  fin_cases i
  · exact ⟨![u,v,z,w], (deep_iff ..).mpr
      ⟨hsum, hu, hv, hz, hw, hs, huz, huw, hvz, hvw, hzw'⟩, rfl⟩
  · exact ⟨![u,z,v,w], (deep_iff ..).mpr
      ⟨by omega, hu, hz, hv, hw, huz, hs, huw, add_comm v z ▸ hvz, hzw', hvw⟩, rfl⟩
  · exact ⟨![u,z,w,v], (deep_iff ..).mpr
      ⟨by omega, hu, hz, hw, hv, huz, huw, hs, hzw', add_comm v z ▸ hvz,
        add_comm v w ▸ hvw⟩, rfl⟩
  · exact ⟨![z,u,v,w], (deep_iff ..).mpr
      ⟨by omega, hz, hu, hv, hw, add_comm u z ▸ huz, add_comm v z ▸ hvz, hzw',
        hs, huw, hvw⟩, rfl⟩
  · exact ⟨![z,u,w,v], (deep_iff ..).mpr
      ⟨by omega, hz, hu, hw, hv, add_comm u z ▸ huz, hzw', add_comm v z ▸ hvz,
        huw, hs, add_comm v w ▸ hvw⟩, rfl⟩
  · exact ⟨![z,w,u,v], (deep_iff ..).mpr
      ⟨by omega, hz, hw, hu, hv, hzw', add_comm u z ▸ huz, add_comm v z ▸ hvz,
        add_comm u w ▸ huw, add_comm v w ▸ hvw, hs⟩, rfl⟩

theorem core_of_close (hm : 100000000 ≤ m) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (hb : Balanced s) (hc : 10^24 * (poly m 0 0 0 \ s).card ≤ m^3) : Core m s := by
  -- The estimate also holds for balanced sets spanning several levels.
  have _ := hs
  intro i x hu hv hs
  obtain ⟨y, hy, he⟩ := deep_completion hm i hu hv hs
  exact mem_image.mpr ⟨y, deep_mem hb hc hy, he⟩

end FCC.Holes

end CorePart


section EnvelopePart

namespace FCC
open Finset Holes Fit

/-- The nominal polytope with every facet relaxed by the same amount. -/
noncomputable def expanded (m u : ℕ) :=
  poly m (fun _ => u) (fun _ => u) (fun _ => u)

theorem expanded_count {m u : ℕ} (hm : 100 ≤ m) (hu : 100*u ≤ m) :
    ((expanded m u).card : ℝ) =
      16*(m:ℝ)^3+15*(m:ℝ)^2+6*(m:ℝ)+1+
      30*(m:ℝ)^2*u+ 18*(m:ℝ)*u^2+ 10*(u:ℝ)^3/3+ 18*(m:ℝ)*u+5*(u:ℝ)^2+11*(u:ℝ)/3 := by
  have hh {n : ℕ} : Small m (fun _ : Fin n => u) := by
    intro i
    rw [abs_of_nonneg (by positivity : 0 ≤ (u:ℤ))]
    omega
  rw [expanded, exact_population hm hh hh hh]
  simp [exactSize,reals,pairSum,oppositeSum,Fin.sum_univ_six]
  ring

theorem nominal_card {m : ℕ} (hm : 100 ≤ m) :
    ((poly m 0 0 0).card : ℝ) = 16*(m:ℝ)^3+15*(m:ℝ)^2+6*(m:ℝ)+1 := by
  simpa [expanded,show (fun _ : Fin 4 => (0:ℤ)) = 0 from rfl,
    show (fun _ : Fin 6 => (0:ℤ)) = 0 from rfl] using expanded_count (u := 0) hm (by omega)

private theorem numeric_close {m u : ℝ} (hm : 1 ≤ m) (hu : 0 ≤ u)
    (hu' : 10^28*(u+1) ≤ m) :
    10^24 * (15*m^2+6*m+1+30*m^2*u+18*m*u^2+10*u^3/3+18*m*u+5*u^2+11*u/3) ≤ m^3 := by
  have h := mul_le_mul_of_nonneg_right hu' (sq_nonneg m)
  have h₁ : m ≤ m^2 := by nlinarith
  have h₂ : u ≤ m := by linarith
  have h₃ : u^2 ≤ m^2 := by nlinarith
  linarith only [h,h₁,h₃,hm,h₂,mul_le_mul_of_nonneg_right h₃ hu,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m by linarith),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (show 0 ≤ m by linarith) hu),
    mul_nonneg (sq_nonneg m) hu]

theorem close_of_subset {k : ℕ} {s : Finset Site} {u : ℕ}
    (hm : 10^30 ≤ scale k) (hu : 10^30*u ≤ scale k)
    (hn : 16 * (scale k:ℝ)^3 ≤ s.card) (hs : s ⊆ expanded (scale k) u) :
    10^24 * (poly (scale k) 0 0 0 \ s).card ≤ (scale k)^3 := by
  have hm' : 1 ≤ (scale k:ℝ) := by exact_mod_cast (show 1 ≤ scale k by omega)
  have hs' : poly (scale k) 0 0 0 ⊆ expanded (scale k) u := by
    intro x hx
    rw [mem_all] at hx
    refine mem_all.mpr ⟨hx.1,?_,?_⟩
    · intro i
      have h := hx.2.1 i
      simp only [Pi.zero_apply] at h
      omega
    · intro j
      have h := hx.2.2 j
      simp only [Pi.zero_apply] at h
      omega
  have h := (card_le_card (sdiff_subset_sdiff hs' (Subset.refl s)))
  have hw : ((poly (scale k) 0 0 0 \ s).card:ℝ) + s.card ≤ (expanded (scale k) u).card := by
    exact_mod_cast (Nat.add_le_add_right h s.card).trans_eq (card_sdiff_add_card_eq_card hs)
  rw [expanded_count (by omega) (by omega)] at hw
  have hc := numeric_close (u := u) hm' (by positivity)
    (by exact_mod_cast (show 10^28*(u+1) ≤ scale k by omega))
  suffices (10:ℝ)^24 * (poly (scale k) 0 0 0 \ s).card ≤ (scale k:ℝ)^3 by exact_mod_cast this
  linarith only [hw,hn,hc,hm',sq_nonneg (scale k:ℝ)]

end FCC

end EnvelopePart


section GainPart

namespace FCC.Transport
open Finset

noncomputable def transportF (s t : Finset Site) (f : Site → ℤ) (L : ℝ) (z : ℤ) :=
  L * endpoint s t f z

theorem point_deficit {A : Axes} {s t : Finset Site} {x : Site} {L : ℝ}
    (hs : A.Regular s) (ht : A.Regular t) (ht' : t.Nonempty) (hx : x ∈ s)
    (hg : A.Good s t x) (hL : 0 ≤ L) (hp : 1 ≤ L^3 * (t.card / (s.card : ℝ))) :
    10^120 * dropAt (transportF s t A.a L) (A.a x) ≤
      1 + 10^240 * (L * A.gain s t x - 3) := by
  let a := rate s t A.a (A.a x)
  let b := rate (A.src2 s x) (A.tgt2 s t x) A.b (A.b x)
  let c := rate (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)
  have hprod : 1 ≤ (L*a)*(L*b)*(L*c) := by
    have e : a*b*c = (t.card:ℝ) / s.card := A.rate_product hs ht ht' hx
    rw [← e] at hp
    linarith only [hp]
  have h := amgm_deficit (mul_nonneg hL (rate_nonneg _ _ _ _))
    (mul_nonneg hL (rate_nonneg _ _ _ _)) (mul_nonneg hL (rate_nonneg _ _ _ _)) hprod
  have h1 : a ≤ Axes.increment s t A.a (A.a x) := rate_le ht' hg.1
  have h2 : b ≤ Axes.increment (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) :=
    rate_le (A.tgt2_nonempty ht' s x) hg.2.1
  have h3 : c ≤ Axes.increment (A.src3 s x) (A.tgt3 s t x) A.c (A.c x) :=
    rate_le (A.tgt3_nonempty ht' s x) hg.2.2
  have hu : dropAt (transportF s t A.a L) (A.a x) ≤ max 0 (1-L*a) := by
    unfold dropAt transportF
    rw [← mul_sub]
    exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left h1 hL) 1)
  have he : L*a + L*b + L*c ≤ L * A.gain s t x := by
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hL
  exact (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 10^120)).trans
    (h.trans (by linarith only [he]))

theorem total_deficit {A : Axes} {s t u : Finset Site} {L : ℝ}
    (hs : A.Regular s) (ht : A.Regular t) (ht' : t.Nonempty) (hu : u ⊆ s)
    (hg : ∀ x ∈ u, A.Good s t x) (hL : 0 ≤ L) (hp : 1 ≤ L^3 * (t.card / (s.card : ℝ))) :
    10^120 * (∑ x ∈ s, dropAt (transportF s t A.a L) (A.a x)) ≤
      u.card + 10^240 * (L * (∑ x ∈ u, A.gain s t x) - 3*u.card) +
      10^120 * ((s.card:ℝ)-u.card) := by
  let F := transportF s t A.a L
  let D := fun x => dropAt F (A.a x)
  have h₁ : 10^120 * (∑ x ∈ u, D x) ≤
      u.card + 10^240 * (L * (∑ x ∈ u, A.gain s t x) - 3*u.card) := by
    have e := sum_le_sum (s := u) (fun x hx => point_deficit hs ht ht' (hu hx) (hg x hx) hL hp)
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (u.card:ℝ) 3] at e
    exact e
  have h₂ : (∑ x ∈ s \ u, D x) ≤ (s.card:ℝ)-u.card := by
    have e (x : Site) (_hx : x ∈ s \ u) : D x ≤ 1 := by
      have hmono : Monotone F := (endpoint_mono ht' s A.a).const_mul hL
      exact max_le zero_le_one (sub_le_self _ (sub_nonneg.mpr (hmono (by omega))))
    have hh := sum_le_sum e
    rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at hh
    exact hh
  change 10^120 * (∑ x ∈ s, D x) ≤ _
  rw [← sum_sdiff hu]
  linarith only [h₁,h₂]

end FCC.Transport

end GainPart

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

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 31 December 2026.
-- Control of the shift adapts @JB-EE's control_shift and obstruction from
-- lefttosolve2/open-math-agents #422164 to a whole shell of populations.

/-!
# Quantitative FCC estimate from a fitted polytope

For an arbitrary population N and projection sum D in the m-th cubic shell,
compare against the tangent at scale m. In the nontrivial case the small
slack controls all support shifts. Move the tangent to scale m+(15+z)/48.
Completion of squares then gives the additive 21/16 with an explicit remainder.
-/

namespace FCC.Fit

/-- An upper bound for the cube root via a tangent at population 16 s³. -/
theorem tangent {s N X : ℝ} (hs : 0 < s) (hN : 0 ≤ N)
    (ht : 16*s^3 + 2*N ≤ s*X) : 432*N^2 ≤ X^3 := by
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ 16*s^3+2*N) ht 3
  apply le_of_mul_le_mul_left _ (pow_pos hs 3)
  linarith only [hw, mul_nonneg (sq_nonneg (16*s^3-N))
    (by positivity : 0 ≤ 16*s^3+8*N)]

/-- The tangent displacement is determined by the weighted support shift. -/
theorem square_completion {z u x : ℝ} (hr : (z-9*u/2)^2 ≤ 6*x) :
    quad u x + lin z u + 9/2 ≤ 48*((15+z)/48)^2 := by
  unfold quad lin
  linarith only [hr, sq_nonneg (u-(z-1)/4)]


/-- An integer square is 0 or 1 modulo 3. -/
private theorem sq_residue (a : ℤ) :
    ∃ b : ℤ, a^2 = 3*b ∨ a^2 = 3*b+1 := by
  obtain ⟨k,h⟩ : ∃ k : ℤ, a=3*k ∨ a=3*k+1 ∨ a=3*k+2 := ⟨a/3,by omega⟩
  rcases h with h|h|h
  · exact ⟨3*k^2, Or.inl (by rw [h]; ring)⟩
  · exact ⟨3*k^2+2*k, Or.inr (by rw [h]; ring)⟩
  · exact ⟨3*k^2+4*k+1, Or.inr (by rw [h]; ring)⟩

/-- The continuous bound misses 3/16. The only way for the last square
to be smaller is to vanish. Then integrality of Q and squares modulo 3
give an even larger gain. No rounding of the population is used. -/
theorem discrete_completion {z : ℤ} {u x : ℝ}
    (hu : ∃ a : ℤ, u = a) (hq : ∃ b : ℤ, quad u x + lin z u = b)
    (hr : ((z:ℝ)-9*u/2)^2 ≤ 6*x) :
    quad u x + lin z u + 75/16 ≤ 48*((15+(z:ℝ))/48)^2 := by
  obtain ⟨a,rfl⟩ := hu
  by_cases he : 4*a-z+1=0
  · obtain ⟨b,hb⟩ := hq
    have hz : z=4*a+1 := by omega
    have he' : 48*((15+(z:ℝ))/48)^2 = ((a:ℝ)+4)^2/3 := by
      rw [hz]
      push_cast
      ring
    have h := square_completion hr
    rw [hb,he'] at h ⊢
    have hi : 6*b+27 ≤ 2*(a+4)^2 := by
      exact_mod_cast (show 6*(b:ℝ)+27 ≤ 2*((a:ℝ)+4)^2 by linarith only [h])
    obtain ⟨k,hk⟩ := sq_residue (a+4)
    have hj : 3*b+15 ≤ (a+4)^2 := by omega
    have hj' : 3*(b:ℝ)+15 ≤ ((a:ℝ)+4)^2 := by exact_mod_cast hj
    linarith only [hj']
  · have h1 : (1:ℤ) ≤ (4*a-z+1)^2 :=
      Int.add_one_le_iff.mpr (sq_pos_of_ne_zero he)
    have h2 : (1:ℝ) ≤ (4*(a:ℝ)-z+1)^2 := by exact_mod_cast h1
    unfold quad lin
    linarith only [hr,h2]

private theorem control_window {m z x y v : ℝ} (hm : 10000 ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : |z| ≤ 3*m/50)
    (hs : |m^2*z + m*v| ≤ 50*m^2)
    (hv : |v| ≤ 13*x/10 + 3*z^2/20 + 4 + y) :
    z^2 ≤ 3000 + 4*(x+y)/25 := by
  have hm0 : 0 < m := by linarith only [hm]
  let L := 13*x/10 + 3*z^2/20 + 4 + y
  have hl : 0 ≤ L := (abs_nonneg v).trans hv
  obtain ⟨hlo, hhi⟩ := abs_le.mp hv
  obtain ⟨h1lo,h1hi⟩ := abs_le.mp hs
  have h1 : m*|z| ≤ 50*m + L := by
    apply le_of_mul_le_mul_left _ hm0
    dsimp [L]
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
      linarith only [h1hi, mul_le_mul_of_nonneg_left hlo hm0.le]
    · rw [abs_of_nonpos h]
      linarith only [h1lo, mul_le_mul_of_nonneg_left hhi hm0.le]
  have h2 : z^2 ≤ 50*|z| + 3*L/50 := by
    apply le_of_mul_le_mul_left _ hm0
    have he : m * |z|^2 = m * z^2 := by rw [sq_abs]
    linarith only [he, mul_le_mul_of_nonneg_right h1 (abs_nonneg z),
      mul_le_mul_of_nonneg_right hz hl]
  dsimp [L] at h2
  linarith only [h2, sq_nonneg (|z|-50), sq_abs z, hx, hy]

private theorem uniform_bounds {m z u x h w y : ℝ} (hm : 10000 ≤ m)
    (hz : |z| ≤ 3*m/50) (hr : (z - 9*u/2)^2 ≤ 6*x)
    (hh : |h| ≤ x/5 + z^2/250 + 3/5)
    (hw : |w| ≤ y)
    (hs : |m^2*z + m*(quad u x + lin z u + h + w)| ≤ 50*m^2)
    (hc : -quad u x - lin z u - 2*h + 3*y/10 ≤ 7) :
    z^2 ≤ 3600 ∧ x ≤ 3000 ∧ |quad u x + lin z u| ≤ 4000 ∧ |w| ≤ 3000 := by
  have hx : 0 ≤ x := by linarith only [hr, sq_nonneg (z - 9*u/2)]
  have hy : 0 ≤ y := (abs_nonneg w).trans hw
  obtain ⟨hqlo, hqhi, hb⟩ := corrections hr
  obtain ⟨hblo, hbhi⟩ := abs_le.mp hb
  obtain ⟨hhlo, hhhi⟩ := abs_le.mp hh
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp hw
  have hv : |quad u x + lin z u + h + w| ≤ 13*x/10 + 3*z^2/20 + 4 + y := by
    apply abs_le.mpr
    constructor
    · linarith only [hqlo, hblo, hhlo, hwlo, sq_nonneg z]
    · linarith only [hqhi, hbhi, hhhi, hwhi, sq_nonneg z, hx]
  have hz2 := control_window hm hx hy hz hs hv
  have hxy : x+y ≤ 3000 := by
    linarith only [hz2, hc, hqhi, hbhi, hhhi, hx, hy]
  refine ⟨by linarith only [hz2,hxy], by linarith only [hxy,hy], ?_,
    by linarith only [hw,hxy,hx]⟩
  apply abs_le.mpr
  constructor <;> linarith only [hz2,hxy,hqlo,hblo,hqhi,hbhi,hx,hy]

private theorem remainder_bound {T x z H : ℝ}
    (hz : z^2 ≤ 3600) (hx : x ≤ 3000)
    (htx : T^2 ≤ 2*x + z^2/28 + 6)
    (hh : |H| ≤ 78*T^3/25 + 29*T^2 + 25*T) : H ≤ 2000000 := by
  have ht : T ≤ 80 := by linarith only [htx,hz,hx,sq_nonneg (T-80)]
  linarith only [hh,le_abs_self H,htx,hz,hx,ht,mul_le_mul_of_nonneg_right ht (sq_nonneg T)]

private theorem recentered {m r Q H w D N : ℝ} (hm : 10000 ≤ m) (hn : 0 ≤ N)
    (hr : |r| ≤ 2) (hq : |Q| ≤ 4000) (hw : |w| ≤ 3000) (hh : H ≤ 2000000)
    (hc : Q + 75/16 ≤ 48*r^2)
    (hp : N = 16*m^3 + 48*r*m^2 + m*(6+Q+w) + 1 + H)
    (hd : 48*m^2 + 96*r*m + 6+Q+2*w ≤ D) :
    432*N^2 ≤ (D+21/16+10000000/m)^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hy : 0 < m+r := by linarith only [hm,(abs_le.mp hr).1]
  apply tangent hy hn
  have hprod : |r * (117/16 + Q + 2*w)| ≤ 22000 := by
    rw [abs_mul]
    have hb : |117/16 + Q + 2*w| ≤ 11000 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hq).1,(abs_le.mp hq).2,
        (abs_le.mp hw).1,(abs_le.mp hw).2]
    linarith only [mul_le_mul hr hb (abs_nonneg _) (by norm_num)]
  have hcube : r^3 ≤ 8 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) hr 3
    rw [← abs_pow] at h3
    linarith only [h3,le_abs_self (r^3)]
  have hfrac : 5000000 ≤ (m+r)*(10000000/m) := by
    rw [← mul_div_assoc, le_div_iff₀ hm0]
    linarith only [hm,(abs_le.mp hr).1]
  linarith only [mul_le_mul_of_nonneg_left hd hy.le,
    mul_le_mul_of_nonneg_left hc hm0.le, (abs_le.mp hprod).1,hcube,hh,hfrac,hp]

/-- The entire shell has one uniform additive bound. The nontrivial
case uses the local geometry through the Fitted hypothesis. -/
theorem shell {m N D : ℝ}
    (hmi : ∃ b : ℤ, m = b) (hm : 10000 ≤ m) (hl : 16*m^3 ≤ N) (hu : N ≤ 16*m^3+50*m^2)
    (fit : m*D ≤ 16*m^3 + 2*N → Fitted m N D) :
    432*N^2 ≤ (D+21/16+10000000/m)^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hn : 0 ≤ N := le_trans (by positivity) hl
  by_cases hcomp : m*D ≤ 16*m^3 + 2*N
  case neg =>
    apply tangent hm0 hn
    linarith only [hcomp, hm, (mul_div_cancel₀ (10000000:ℝ) hm0.ne')]
  obtain ⟨z,u,x,T,H,E,P,J,σ,hui,hji,hz,hr,hi,ht,htx,hh,hj,hp,hs,hw,hd⟩ := fit hcomp
  have hH : m*(H/m) = H := mul_div_cancel₀ H hm0.ne'
  have hσ : m*(σ/m) = σ := mul_div_cancel₀ σ hm0.ne'
  have hE : m*(E/m) = E := mul_div_cancel₀ E hm0.ne'
  have he : 0 ≤ E := (abs_nonneg _).trans hw
  have hw' : |σ/m| ≤ E/m := by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_right hw hm0.le
  unfold nominal at hp
  unfold base at hj
  obtain ⟨hz2,hx,hq,hw''⟩ := uniform_bounds hm hz hr (remainder hm hi ht htx hh) hw'
    (by
      apply abs_le.mpr
      constructor <;> linarith only [hH,hσ,hs,hp,hl,hu,hm,
          mul_le_mul_of_nonneg_left hm hm0.le])
    (by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hd,hp,hs,hH,hE,hm,congrArg (fun t : ℝ => m*t) hj,hcomp])
  have hr' : |(15+(z:ℝ))/48| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hz2,sq_nonneg ((z:ℝ)-60),sq_nonneg ((z:ℝ)+60)]
  have hqi : ∃ b : ℤ, quad u x + lin z u = b := by
    obtain ⟨b,hb⟩ := hji
    obtain ⟨a,ha⟩ := hmi
    refine ⟨b - (48*a^2+30*a+6) - 2*a*z,?_⟩
    rw [ha,hb] at hj
    push_cast
    linarith only [hj]
  apply recentered hm hn hr' hq hw'' (remainder_bound hz2 hx htx hh) (discrete_completion hui hqi hr)
  · linarith only [hp,hs,hσ]
  · have hj' : J+2*(σ/m) ≤ D := by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hσ,hd,he]
    linarith only [hj,hj']

end FCC.Fit

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- Uses @JB-EE's lattice geometry with a uniform population range.

namespace FCC

/-- Explicit threshold. Its magnitude comes from the support theorem. -/
def M : ℕ := 10^550
def N₀ : ℕ := 16 * M^3

theorem M_large : 20000000 ≤ M := by
  have h : 10^8 ≤ M := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- Shell with an integral scale and real population estimates. -/
def Shell (m n : ℕ) : Prop :=
  M ≤ m ∧ 16*(m:ℝ)^3 ≤ n ∧ (n:ℝ) ≤ 16*(m:ℝ)^3+50*(m:ℝ)^2

theorem find_shell {n : ℕ} (hn : N₀ ≤ n) : ∃ m, Shell m n := by
  have htop : ∃ k : ℕ, n < 16*(k+1)^3 := by
    refine ⟨n,?_⟩
    have h := Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ 3 by decide)
    rw [pow_one] at h
    omega
  let m := Nat.find htop
  have hi : n < 16*(m+1)^3 := Nat.find_spec htop
  have hlo : 16*m^3 ≤ n := by
    by_cases h : m = 0
    · simp [h]
    have hprev : ¬ n < 16*(m-1+1)^3 :=
      Nat.find_min htop (show m-1 < m by omega)
    rw [Nat.sub_add_cancel (by omega)] at hprev
    omega
  have hm : M ≤ m := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show m+1 ≤ M by omega) 3
    change 16*M^3 ≤ n at hn
    omega
  refine ⟨m,hm,by exact_mod_cast hlo,?_⟩
  have hm' : 100 ≤ (m:ℝ) := by
    exact_mod_cast (show 100 ≤ m by have := M_large; omega)
  have hN : (n:ℝ) < 16*((m:ℝ)+1)^3 := by exact_mod_cast hi
  linarith only [hN,hm',mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) m)]

theorem shell_bound {m n : ℕ} (hw : Shell m n) {s : Finset Site}
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hn : s.card = n) {e : ℕ}
    (he : 2*e ≤ oriented s embed) :
    e ≤ 6*n ∧ 432*(n:ℝ)^2 ≤ (6*(n:ℝ) - e + 21/16 + 10000000/(m:ℝ))^3 := by
  obtain ⟨hm,hl,hu⟩ := hw
  have hm₀ : 20000000 ≤ m := M_large.trans hm
  have hm₁ : 10000 ≤ (m:ℝ) := by exact_mod_cast (show 10000 ≤ m by omega)
  have hm₂ : 1000 ≤ scale m := by unfold scale; omega
  obtain ⟨t,ht,hcard,hor,hb⟩ := compress hs
  have hp := projection_bound ht
  have htn := hcard.trans hn
  have hJ : J t + e ≤ 6*n := by omega
  refine ⟨by omega,?_⟩
  have hJ' : (J t:ℝ) + e ≤ 6*(n:ℝ) := by exact_mod_cast hJ
  have hshell : 432*(n:ℝ)^2 ≤ ((J t:ℝ)+21/16+10000000/(m:ℝ))^3 := by
    apply Fit.shell ⟨m,by simp⟩ hm₁ hl hu
    intro hthin
    have hm0 : 0 < (m:ℝ) := by linarith only [hm₁]
    have hcap : (J t:ℝ) ≤ 48*(m:ℝ)^2 + 120*(m:ℝ) := by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hthin,hu,sq_nonneg (m:ℝ)]
    have hc : Competitive m t := ⟨ht, by rw [htn]; exact ⟨hl,hu⟩, hb, hcap⟩
    have hf := fit_of_estimates hm₂ (full_geometry hm) (lattice_remainder (by omega)) t hc
    rw [htn] at hf
    exact hf
  exact hshell.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hJ']) 3)

/-- Integer form for a finite subset of the A₃ lattice. -/
theorem edge_bound {m n : ℕ} (hw : Shell m n) {s : Finset Site}
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hn : s.card = n) {e : ℕ}
    (he : 2*e ≤ oriented s embed) :
    432*(n:ℤ)^2 ≤ (6*(n:ℤ) - (e:ℤ) + 2)^3 := by
  obtain ⟨hle,h⟩ := shell_bound hw hs hn he
  have hm : 20000000 ≤ (m:ℝ) := by exact_mod_cast M_large.trans hw.1
  have hr : 10000000/(m:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith only [hm] : 0 < (m:ℝ))]
    linarith only [hm]
  have he' : (e:ℝ) ≤ 6*(n:ℝ) := by exact_mod_cast hle
  have hw' : 432*(n:ℝ)^2 ≤ (6*(n:ℝ) - (e:ℝ) + 2)^3 := by
    apply h.trans
    apply pow_le_pow_left₀
    · have hq : 0 ≤ 10000000/(m:ℝ) := by positivity
      linarith only [hq,he']
    · linarith only [hr]
  exact_mod_cast hw'

open OMA.S_fcc_clusters_have_most_contacts_large_n

/-- No symmetry, connectivity or optimality assumption on the FCC packing. -/
theorem uniform {n m : ℕ} (hw : Shell m n)
    (x : Fin n → Fin 3 → ℝ) (hx : ∀ i, x i ∈ A) (hp : Packing x) :
    432*(n:ℝ)^2 ≤ (6*(n:ℝ) - contacts x + 21/16 + 10000000/(m:ℝ))^3 := by
  obtain ⟨s,hs,hn,he⟩ := lift_packing x hx hp (6*(m:ℤ))
  exact (shell_bound hw hs hn he.ge).2

theorem integer_bound {n : ℕ} (hn : N₀ ≤ n)
    (x : Fin n → Fin 3 → ℝ) (hx : ∀ i, x i ∈ A) (hp : Packing x) :
    432*(n:ℤ)^2 ≤ (6*(n:ℤ) - (contacts x:ℤ) + 2)^3 := by
  obtain ⟨m,hw⟩ := find_shell hn
  obtain ⟨s,hs,hcard,he⟩ := lift_packing x hx hp (6*(m:ℤ))
  exact edge_bound hw hs hcard he.ge

end FCC

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).

namespace FCC.Cells
open OMA.S_fcc_clusters_have_most_contacts_large_n
open Finset

abbrev V := Fin 3 → ℤ

def cell (r : ℤ) (v : V) : Site :=
  let h := (v 0+v 1+v 2)/2
  ![h-v 2,h-v 1,h-v 0,r-h]

noncomputable def fcc (v : V) : Fin 3 → ℝ := fun i => (v i:ℝ)/Real.sqrt 2

theorem inj (r : ℤ) : Function.Injective (cell r) := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [cell] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> omega

theorem cell_props (r : ℤ) {v : V} (he : Even (∑ i, v i)) :
    level (cell r v) = r ∧ embed (cell r v) = fcc v := by
  rw [Fin.sum_univ_three] at he
  obtain ⟨k,hk⟩ := he
  let h := (v 0+v 1+v 2)/2
  have hh : h = k := by dsimp [h]; omega
  constructor
  · change h-v 2 + (h-v 1) + (h-v 0) + (r-h) = r
    omega
  · have h0 : ((h-v 2:ℤ):ℝ) + (h-v 1:ℤ) = v 0 := by
      exact_mod_cast (show h-v 2+(h-v 1) = v 0 by omega)
    have h1 : ((h-v 2:ℤ):ℝ) + (h-v 0:ℤ) = v 1 := by
      exact_mod_cast (show h-v 2+(h-v 0) = v 1 by omega)
    have h2 : ((h-v 1:ℤ):ℝ) + (h-v 0:ℤ) = v 2 := by
      exact_mod_cast (show h-v 1+(h-v 0) = v 2 by omega)
    funext i
    fin_cases i
    · exact congrArg (fun a : ℝ => a / Real.sqrt 2) h0
    · exact congrArg (fun a : ℝ => a / Real.sqrt 2) h1
    · exact congrArg (fun a : ℝ => a / Real.sqrt 2) h2

theorem contact_iff (x y : V) :
    sqDist (fcc x) (fcc y) = 1 ↔ ∑ i, (x i-y i)^2 = 2 := by
  have h : sqDist (fcc x) (fcc y) = (↑(∑ i, (x i-y i)^2) : ℝ)/2 := by
    simp only [sqDist,fcc,← sub_div,div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Fin.sum_univ_three]
    push_cast
    ring
  rw [h,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),one_mul]
  exact_mod_cast Iff.rfl

def directed (s : Finset V) : ℕ :=
  ((s ×ˢ s).filter (fun p => ∑ i, (p.1 i-p.2 i)^2 = 2)).card

theorem directed_eq (s : Finset V) {r : ℤ} (h : ∀ v ∈ s, Even (∑ i, v i)) :
    directed s = oriented (s.image (cell r)) embed := by
  classical
  have ha : directed s = oriented s fcc := by
    unfold directed oriented
    apply congrArg Finset.card
    ext ⟨x,y⟩
    simp only [mem_arrows,mem_filter,mem_product,contact_iff,and_assoc]
  rw [ha]
  apply oriented_congr s _ _ _ (cell r) (fun _ hv => mem_image_of_mem _ hv) (inj r)
    (fun _ hm => mem_image.mp hm)
  intro v hv w hw
  rw [(cell_props r (h v hv)).2,(cell_props r (h w hw)).2]

/-- No compression assumption is needed. -/
theorem integer_sites (s : Finset V) (hs : N₀ ≤ s.card)
    (hev : ∀ v ∈ s, Even (∑ i, v i)) :
    432*(s.card:ℤ)^2 ≤ (6*(s.card:ℤ) - ((directed s / 2:ℕ):ℤ) + 2)^3 := by
  obtain ⟨m,h⟩ := find_shell hs
  apply edge_bound h (s := s.image (cell (6*(m:ℤ))))
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (cell_props _ (hev w hw)).1
  · exact card_image_of_injective _ (inj _)
  · rw [← directed_eq _ hev]
    omega

end FCC.Cells

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.H3 := by
  refine ⟨FCC.N₀, ?_⟩
  intro A hA hEven _
  exact FCC.Cells.integer_sites A hA hEven
