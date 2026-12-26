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

-- Credit: @bigdog69-lab
/-!
# Compressing a finite FCC cluster by affine root reflections

Count directed edges to avoid choosing an order on lattice points. Each move
reflects all unpaired sites on one side of a plane. Edges that keep both
endpoints stay in place. Every other edge reflects to a new edge.
-/

namespace FCCPolar

abbrev Point := Fin 3 → ℤ

def dist2 (x y : Point) : ℤ := ∑ i, (x i - y i)^2
def site (x : Point) : Prop := Even (∑ i, x i)
def cost (x : Point) : ℤ := ∑ i, (100*x i - 2^i.val)^2
def edges (A : Finset Point) : Finset (Point × Point) :=
  (A ×ˢ A).filter (fun p => dist2 p.1 p.2 = 2)
def moment (A : Finset Point) : ℤ := ∑ x ∈ A, cost x

def ht (r : Point) (t : ℤ) (x : Point) : ℤ := (∑ i, x i * r i) - t
def flip (r : Point) (t : ℤ) (x : Point) : Point := fun i => x i - ht r t x * r i

section Geometry

variable {r : Point} {t : ℤ}

lemma nonneg (x y : Point) : 0 ≤ dist2 x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma zero_distance {x y : Point} (h : dist2 x y ≤ 0) : x = y := by
  have he : ∑ i, (x i - y i)^2 = 0 := le_antisymm h (nonneg x y)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => (x i - y i)^2) (fun _ _ => sq_nonneg _)).mp he
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi i (Finset.mem_univ i)))

lemma symm (x y : Point) : dist2 x y = dist2 y x := by
  unfold dist2
  exact Finset.sum_congr rfl fun i _ => by ring

lemma root_site (hr : ∑ i, r i ^ 2 = 2) : site r := by
  have h : Even (∑ i, r i ^ 2) := by rw [hr]; exact ⟨1, rfl⟩
  have parity (z : ℤ) : Even (z ^ 2) ↔ Even z :=
    ⟨fun hz => (Int.even_pow.mp hz).1, fun hz => Int.even_pow.mpr ⟨hz, by decide⟩⟩
  simp only [site, Fin.sum_univ_three, Int.even_add, parity] at h ⊢
  exact h

lemma flip_site (hr : ∑ i, r i ^ 2 = 2) {x : Point} (hx : site x) :
    site (flip r t x) := by
  unfold site flip
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact Even.sub hx (Even.mul_left (root_site hr) _)

lemma height_flip (hr : ∑ i, r i ^ 2 = 2) (x : Point) :
    ht r t (flip r t x) = -ht r t x := by
  have hv (i : Fin 3) : flip r t x i * r i = x i * r i - ht r t x * r i^2 := by
    unfold flip
    ring
  change (∑ i, flip r t x i * r i) - t = -ht r t x
  simp only [hv, Finset.sum_sub_distrib, ← Finset.mul_sum, hr, ht]
  ring

lemma twice (hr : ∑ i, r i ^ 2 = 2) : Function.Involutive (flip r t) := by
  intro x
  funext i
  change flip r t x i - ht r t (flip r t x) * r i = x i
  rw [height_flip hr]
  unfold flip
  ring

lemma across (hr : ∑ i, r i ^ 2 = 2) (x y : Point) :
    dist2 (flip r t x) y = dist2 x y + 2 * ht r t x * ht r t y := by
  have hv (i : Fin 3) :
      (flip r t x i - y i)^2 =
        (x i - y i)^2 - 2 * ht r t x * (x i * r i - y i * r i) + (ht r t x)^2 * r i^2 := by
    unfold flip
    ring
  simp only [dist2, hv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr]
  unfold ht
  ring

lemma isometry (hr : ∑ i, r i ^ 2 = 2) (x y : Point) :
    dist2 (flip r t x) (flip r t y) = dist2 x y := by
  rw [across hr, height_flip hr, symm x, across hr, symm y x]
  ring

lemma difference (hr : ∑ i, r i ^ 2 = 2) (x : Point) :
    cost (flip r t x) - cost x =
      (-200) * ht r t x * (100 * t - ∑ i : Fin 3, (2 : ℤ)^i.val * r i) := by
  have hv (i : Fin 3) : (100 * flip r t x i - 2^i.val)^2 =
      (100*x i - 2^i.val)^2 -
        200 * ht r t x * (100 * (x i * r i) - 2^i.val * r i) +
        10000 * (ht r t x)^2 * r i^2 := by
    unfold flip
    ring
  simp only [cost, hv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr]
  unfold ht
  ring

/-- The two endpoints of an edge cannot be strictly on opposite sides of
the reflecting plane unless reflection exchanges them. -/
lemma same_side (hr : ∑ i, r i ^ 2 = 2) {x y : Point}
    (hxy : dist2 x y = 2) (hne : flip r t x ≠ y)
    (hx : cost (flip r t x) < cost x) : cost (flip r t y) ≤ cost y := by
  have h0 : 0 < dist2 (flip r t x) y := lt_of_not_ge (fun h => hne (zero_distance h))
  rw [across hr, hxy, mul_assoc] at h0
  have hp : 0 ≤ ht r t x * ht r t y := by omega
  have hv : (cost (flip r t x) - cost x) * (cost (flip r t y) - cost y) =
      ht r t x * ht r t y * ((-200) * (100 * t - ∑ i : Fin 3, (2 : ℤ)^i.val * r i))^2 := by
    rw [difference hr, difference hr]
    ring
  have h : 0 ≤ (cost (flip r t x) - cost x) * (cost (flip r t y) - cost y) := by
    rw [hv]
    exact mul_nonneg hp (sq_nonneg _)
  by_contra hbad
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (sub_pos.mpr (not_le.mp hbad)))

end Geometry

section Polarize

variable (A : Finset Point) (r : Point) (t : ℤ)

def move (x : Point) : Point :=
  if cost (flip r t x) < cost x ∧ flip r t x ∉ A then flip r t x else x

def polar : Finset Point := A.image (move A r t)

lemma moves {x : Point} (h : cost (flip r t x) < cost x) (fresh : flip r t x ∉ A) :
    move A r t x = flip r t x := if_pos ⟨h,fresh⟩

lemma stays {x : Point} (h : flip r t x ∈ A) : move A r t x = x :=
  if_neg (fun bad => bad.2 h)

lemma distinct (hr : ∑ i, r i ^ 2 = 2) :
    Set.InjOn (move A r t) (↑A : Set Point) := by
  intro x hx y hy e
  change x ∈ A at hx
  change y ∈ A at hy
  unfold move at e
  split at e <;> rename_i ex
  · split at e <;> rename_i ey
    · exact (twice hr).injective e
    · exact False.elim (ex.2 (e.symm ▸ hy))
  · split at e <;> rename_i ey
    · exact False.elim (ey.2 (e ▸ hx))
    · exact e

lemma cardinality (hr : ∑ i, r i ^ 2 = 2) : (polar A r t).card = A.card :=
  Finset.card_image_of_injOn (distinct A r t hr)

lemma in_lattice (hr : ∑ i, r i ^ 2 = 2) (hA : ∀ x ∈ A, site x) :
    ∀ y ∈ polar A r t, site y := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  unfold move
  split
  · exact flip_site hr (hA x hx)
  · exact hA x hx

lemma reflected_in (hr : ∑ i, r i ^ 2 = 2) {x : Point}
    (hx : x ∈ A) (h : cost (flip r t x) ≤ cost x) :
    flip r t x ∈ polar A r t ∨ cost (flip r t x) = cost x := by
  rcases h.eq_or_lt with he|hlt
  · exact Or.inr he
  left
  by_cases hf : flip r t x ∈ A
  · exact Finset.mem_image.mpr ⟨flip r t x,hf,stays A r t ((twice hr x).symm ▸ hx)⟩
  · exact Finset.mem_image.mpr ⟨x,hx,moves A r t hlt hf⟩

lemma affects {x : Point} (hx : x ∈ A) (hout : x ∉ polar A r t) :
    cost (flip r t x) < cost x ∧ flip r t x ∉ A := by
  by_contra h
  exact hout (Finset.mem_image.mpr ⟨x,hx,if_neg h⟩)

lemma moved_pair (hr : ∑ i, r i ^ 2 = 2) {x y : Point}
    (hx : x ∈ A) (hy : y ∈ A) (he : dist2 x y = 2) (hout : x ∉ polar A r t) :
    flip r t x ∈ polar A r t ∧ flip r t y ∈ polar A r t ∧ flip r t x ∉ A := by
  obtain ⟨hlt,hf⟩ := affects A r t hx hout
  refine ⟨Finset.mem_image.mpr ⟨x,hx,moves A r t hlt hf⟩, ?_, hf⟩
  have hne : flip r t x ≠ y := fun eq => hf (eq.symm ▸ hy)
  rcases reflected_in A r t hr hy (same_side hr he hne hlt) with h|h
  · exact h
  have step : ht r t y = 0 := by
    have h1 := difference (t := t) hr y
    have h2 := difference (t := t) hr x
    have prod : ht r t y * (cost (flip r t x) - cost x) = 0 := by
      rw [h2]
      have zero : (-200) * ht r t y * (100 * t - ∑ i : Fin 3, (2 : ℤ)^i.val * r i) = 0 := by
        rw [← h1, h, sub_self]
      rw [show ht r t y * ((-200) * ht r t x * (100 * t - ∑ i : Fin 3, (2 : ℤ)^i.val * r i))
        = ht r t x * ((-200) * ht r t y * (100 * t - ∑ i : Fin 3, (2 : ℤ)^i.val * r i)) by ring,
        zero, mul_zero]
    exact (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr hlt.ne)
  have same : flip r t y = y := by funext i; simp only [flip, step, zero_mul, sub_zero]
  exact Finset.mem_image.mpr ⟨y,hy,by rw [stays A r t (show flip r t y ∈ A by rwa [same]), same]⟩

end Polarize

section Comparison

variable (A : Finset Point) (r : Point) (t : ℤ)

def imagePair (p : Point × Point) : Point × Point :=
  if p.1 ∈ polar A r t ∧ p.2 ∈ polar A r t then p
  else (flip r t p.1,flip r t p.2)

lemma transfer (hr : ∑ i, r i ^ 2 = 2) {p : Point × Point} (hp : p ∈ edges A) :
    imagePair A r t p ∈ edges (polar A r t) ∧
      (imagePair A r t p ∈ edges A ↔ imagePair A r t p = p) := by
  have ep := hp
  obtain ⟨⟨hx,hy⟩,he⟩ := (show (p.1 ∈ A ∧ p.2 ∈ A) ∧ dist2 p.1 p.2 = 2 by
    simpa only [edges,Finset.mem_filter,Finset.mem_product] using hp)
  unfold imagePair
  split
  · rename_i h
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h,he⟩,iff_of_true ep rfl⟩
  · rename_i hn
    have hq : (flip r t p.1 ∈ polar A r t ∧ flip r t p.2 ∈ polar A r t) ∧
        ¬(flip r t p.1 ∈ A ∧ flip r t p.2 ∈ A) := by
      by_cases h : p.1 ∈ polar A r t
      · obtain ⟨h2,h1,fresh⟩ := moved_pair A r t hr hy hx ((symm _ _).trans he) (fun h2 => hn ⟨h,h2⟩)
        exact ⟨⟨h1,h2⟩,fun e => fresh e.2⟩
      · obtain ⟨h1,h2,fresh⟩ := moved_pair A r t hr hx hy he h
        exact ⟨⟨h1,h2⟩,fun e => fresh e.1⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hq.1,(isometry hr _ _).trans he⟩, ?_⟩
    constructor
    · intro bad
      exact False.elim (hq.2 (Finset.mem_product.mp (Finset.mem_filter.mp bad).1))
    · intro same
      rw [same]
      exact ep

lemma edges_le (hr : ∑ i, r i ^ 2 = 2) :
    (edges A).card ≤ (edges (polar A r t)).card := by
  refine Finset.card_le_card_of_injOn (imagePair A r t) ?_ ?_
  · exact fun p hp => (transfer A r t hr hp).1
  · intro p hp q hq e
    have e1 := (transfer A r t hr hp).2
    have e2 := (transfer A r t hr hq).2
    by_cases h : imagePair A r t p ∈ edges A
    · exact (e1.mp h).symm.trans (e.trans (e2.mp (e ▸ h)))
    have k : imagePair A r t q ∉ edges A := fun j => h (e.symm ▸ j)
    have sw (v : Point × Point) (hh : imagePair A r t v ∉ edges A)
        (hv : imagePair A r t v ∈ edges A ↔ imagePair A r t v = v) :
        imagePair A r t v = (flip r t v.1,flip r t v.2) := by
      have hn := mt hv.mpr hh
      unfold imagePair at hn ⊢
      split
      · rename_i hc
        exact False.elim (hn (if_pos hc))
      · rfl
    rw [sw p h e1,sw q k e2] at e
    exact Prod.ext ((twice hr).injective (congrArg Prod.fst e))
      ((twice hr).injective (congrArg Prod.snd e))

lemma strict_decrease (hr : ∑ i, r i ^ 2 = 2) {x : Point}
    (hx : x ∈ A) (h : cost (flip r t x) < cost x) (fresh : flip r t x ∉ A) :
    moment (polar A r t) < moment A := by
  unfold moment polar
  rw [Finset.sum_image (distinct A r t hr)]
  refine Finset.sum_lt_sum ?_ ⟨x,hx,?_⟩
  · intro y hy
    unfold move
    split
    · rename_i step
      exact step.1.le
    · exact le_rfl
  · rwa [moves A r t h fresh]

end Comparison

/-- Compression about (1,2,4)/100 along every root line. -/
def compressed (A : Finset Point) : Prop :=
  ∀ x ∈ A, ∀ r : Point, (∑ i, r i^2) = 2 → ∀ m : ℤ,
    cost (fun i => x i - m * r i) < cost x → (fun i => x i - m * r i) ∈ A

lemma moment_nonnegative (A : Finset Point) : 0 ≤ moment A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Every finite FCC cluster can be compressed without losing contacts. -/
theorem compress (A : Finset Point) (hA : ∀ x ∈ A, site x) :
    ∃ B : Finset Point, B.card = A.card ∧ (∀ x ∈ B, site x) ∧
      (edges A).card ≤ (edges B).card ∧ compressed B := by
  classical
  let good (B : Finset Point) :=
    B.card = A.card ∧ (∀ x ∈ B, site x) ∧ (edges A).card ≤ (edges B).card
  let P (n : ℕ) := ∃ B, good B ∧ (moment B).toNat = n
  have start : ∃ n, P n := ⟨_,A,⟨rfl,hA,le_rfl⟩,rfl⟩
  obtain ⟨B,⟨hcard,hsite,hcount⟩,hmin⟩ := Nat.find_spec start
  refine ⟨B,hcard,hsite,hcount,?_⟩
  intro x hx r hr m hm
  let t : ℤ := (∑ i, x i * r i) - m
  have height : ht r t x = m := by unfold ht t; omega
  have exact_flip : flip r t x = fun i => x i - m * r i := by
    funext i
    change x i - ht r t x * r i = x i - m * r i
    rw [height]
  rw [← exact_flip] at hm ⊢
  by_contra missing
  have decrease := strict_decrease B r t hr hx hm missing
  have new_good : good (polar B r t) :=
    ⟨(cardinality B r t hr).trans hcard, in_lattice B r t hr hsite,
     hcount.trans (edges_le B r t hr)⟩
  have bound : Nat.find start ≤ (moment (polar B r t)).toNat :=
    Nat.find_min' start ⟨polar B r t,new_good,rfl⟩
  have hn := moment_nonnegative (polar B r t)
  omega

end FCCPolar

namespace FCCPolar

open OMA.S_truncated_octahedron_clusters_most_contacts

/-- A unit contact in the project's scaling has integer squared length two. -/
lemma scale {x y : Fin 3 → ℝ} {v w : Point}
    (hv : ∀ i, x i = v i / Real.sqrt 2) (hw : ∀ i, y i = w i / Real.sqrt 2)
    (h : sqDist x y = 1) : dist2 v w = 2 := by
  have he : (dist2 v w : ℝ) = 2 * sqDist x y := by
    unfold dist2 sqDist
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Int.cast_pow, Int.cast_sub, hv, hw, ← sub_div, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [h, mul_one] at he
  exact_mod_cast he

/-- Encode each contact twice, once for each direction. -/
lemma integer_cluster {n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x)
    (h : ∀ i, ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧
       ∀ j, x i j = v j / Real.sqrt 2) :
    ∃ A : Finset Point, A.card = n ∧ (∀ y ∈ A, site y) ∧ 2 * contacts x ≤ (edges A).card := by
  classical
  choose v hv he using h
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hxy : x i = x j := by
      funext k
      rw [he, he j, hij]
    have hn := hp i j hne
    simp [hxy, sqDist] at hn
    exact (not_le_of_gt zero_lt_one) hn
  let A := Finset.univ.image v
  have mem (i : Fin n) : v i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hc : A.card = n := by
    rw [show A = Finset.univ.image v from rfl, Finset.card_image_of_injOn hinj.injOn,
      Finset.card_univ,Fintype.card_fin]
  refine ⟨A,hc,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    unfold site
    rw [Fin.sum_univ_three]
    exact hv i
  let B := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1)
  have hb : contacts x = B.card := by
    have hm : {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1} = ↑B := by
      ext p
      simp only [B, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
    unfold contacts
    rw [hm,Set.ncard_coe_finset]
  let C : Finset (Bool × Fin n × Fin n) := Finset.univ ×ˢ B
  have hc' : C.card = 2 * contacts x := by
    unfold C
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,hb]
  let direct (p : Bool × Fin n × Fin n) : Point × Point :=
    if p.1 then (v p.2.1, v p.2.2) else (v p.2.2, v p.2.1)
  have from_C (p : Bool × Fin n × Fin n) (hC : p ∈ C) :
      p.2.1 < p.2.2 ∧ sqDist (x p.2.1) (x p.2.2) = 1 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp hC).2).2
  rw [← hc']
  refine Finset.card_le_card_of_injOn direct ?_ ?_
  · rintro ⟨b,i,j⟩ hb'
    have edge := scale (he i) (he j) (from_C _ hb').2
    cases b
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem j,mem i⟩,(symm _ _).trans edge⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem i,mem j⟩,edge⟩
  · rintro ⟨b,i,j⟩ hi ⟨a,k,l⟩ hk eq
    have hij : i < j := (from_C _ hi).1
    have hkl : k < l := (from_C _ hk).1
    cases b <;> cases a <;> simp only [direct, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, hinj.eq_iff] at eq <;> rcases eq with ⟨h₁,h₂⟩ <;> subst k <;> subst l
    · rfl
    · exact False.elim ((not_lt_of_ge hij.le) hkl)
    · exact False.elim ((not_lt_of_ge hij.le) hkl)
    · rfl

end FCCPolar

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.H2 := by
  intro n x hx hf
  obtain ⟨A,hc,ha,he⟩ := FCCPolar.integer_cluster x hx hf
  obtain ⟨B,hb,hs,hm,closed⟩ := FCCPolar.compress A ha
  exact ⟨B,hb.trans hc,hs,he.trans hm,closed⟩
