import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1

-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/reductions/truncated-octahedron-clusters-most-contacts.R2.lean
-- Credit: @drdedge for the parent interface and the paired layer score.

/-!
# Angular bounds for real pairs

Join two points of the same layer if they have a shared neighbor in
the opposite layer. Distinct neighbors of a point in this graph have
a unit chord between their unit directions or more. This gives a
Harborth bound on both shared-neighbor graphs even though their edge
lengths can vary. Full triples also charge disjoint unit triangles.
-/

namespace LayerAngles

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Patch := Finset Pt

def sq (p q : Pt) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def sep (P : Patch) := ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ sq p q
def count (P Q : Patch) (r : ℝ) :=
  ∑ x ∈ P, ∑ y ∈ Q, if sq x y = r then (1:ℝ) else 0

lemma swap_sq (x y : Pt) : sq x y = sq y x := by unfold sq; ring

@[simp] lemma sq_refl (x : Pt) : sq x x = 0 := by simp [sq]

lemma sub_sq (x y : Pt) : (x-y).1^2 + (x-y).2^2 = sq x y := rfl

end
end PlanePair

namespace PlanePair
open Finset
open scoped Classical

lemma variance (S : Patch) (x : Pt → ℝ) :
    (∑ p ∈ S, ∑ q ∈ S, (x p-x q)^2) =
       2*S.card*(∑ p ∈ S, (x p)^2) - 2*(∑ p ∈ S, x p)^2 := by
  have sub (p q : Pt) : (x p-x q)^2 = (x p)^2 + (x q)^2 - (2*x p)*x q := by ring
  simp only [sub,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    ← sum_mul]
  ring

lemma shell (S : Patch) (a : Pt) :
    (∑ p ∈ S, ∑ q ∈ S, sq p q) ≤ 2*S.card*(∑ p ∈ S, sq a p) := by
  let x := fun p : Pt => a.1 - p.1
  let y := fun p : Pt => a.2 - p.2
  have e (p q : Pt) : sq p q = (x p-x q)^2 + (y p-y q)^2 := by unfold x y sq; ring
  have h : (∑ p ∈ S, ∑ q ∈ S, sq p q) = (∑ p ∈ S, ∑ q ∈ S, (x p-x q)^2) +
      (∑ p ∈ S, ∑ q ∈ S, (y p-y q)^2) := by
    simp only [e,sum_add_distrib]
  have w : (∑ p ∈ S, sq a p) = (∑ p ∈ S, (x p)^2) + (∑ p ∈ S, (y p)^2) :=
    sum_add_distrib
  rw [h,variance,variance,w]
  linarith only [sq_nonneg (∑ p ∈ S, x p),sq_nonneg (∑ p ∈ S, y p)]

lemma at_most_three (Q : Patch) (h : sep Q) (a : Pt) :
    (∑ y ∈ Q, if sq a y = 1/3 then (1:ℝ) else 0) ≤ 3 := by
  let S := Q.filter fun y => sq a y = 1/3
  have sub : S ⊆ Q := filter_subset _ _
  have c : #S ≤ 3 := by
    have low (p : Pt) (hp : p ∈ S) :
        (S.card:ℝ)-1 ≤ ∑ q ∈ S, sq p q := by
      have bond : ∀ q ∈ S, (1:ℝ) - (if q=p then 1 else 0) ≤ sq p q := by
        intro q hq
        by_cases he : q = p
        · subst q; simp
        · rw [if_neg he,sub_zero]
          exact h p (sub hp) q (sub hq) (Ne.symm he)
      have a' := sum_le_sum bond
      simpa [sum_sub_distrib,hp] using a'
    have t := (sum_le_sum low).trans (shell S a)
    have v : (∑ p ∈ S, sq a p) = ∑ _ ∈ S, (1/3:ℝ) :=
      sum_congr rfl fun p hp => (mem_filter.mp hp).2
    rw [v,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at t
    have : (S.card:ℝ) ≤ 3 := by nlinarith
    exact_mod_cast this
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast c

lemma count_symm (P Q : Patch) (r : ℝ) : count P Q r = count Q P r := by
  unfold count
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  simp only [swap_sq p q]

lemma cross_left (P Q : Patch) (h : sep Q) :
    count P Q (1/3) ≤ 3*P.card := by
  have u := sum_le_sum (s := P) fun p _ => at_most_three Q h p
  rw [sum_const,nsmul_eq_mul,mul_comm] at u
  exact u

lemma cross_right (P Q : Patch) (h : sep P) :
    count P Q (1/3) ≤ 3*Q.card := by
  rw [count_symm]; exact cross_left Q P h

end PlanePair

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

def dot (u v : Pt) : ℝ := u.1*v.1 + u.2*v.2
def len (u : Pt) := dot u u
def ray (x a : Pt) : Pt := (Real.sqrt (sq x a))⁻¹ • (a-x)
def share (Q : Patch) (x a : Pt) :=
  x ≠ a ∧ ∃ y ∈ Q, sq x y = 1/3 ∧ sq a y = 1/3

lemma share_symm {Q : Patch} {x a : Pt} (h : share Q x a) : share Q a x := by
  obtain ⟨ne,y,hy,hx,ha⟩ := h
  exact ⟨ne.symm,y,hy,ha,hx⟩

lemma len_sub (a x : Pt) : len (a-x) = sq a x := by
  simp only [len,dot,sq,Prod.fst_sub,Prod.snd_sub,pow_two]

lemma len_nn (u : Pt) : 0 ≤ len u := by
  simp only [len,dot,← pow_two]; positivity

lemma unit_ray {x a : Pt} (h : 1 ≤ sq x a) : len (ray x a) = 1 := by
  have e : len (ray x a) = ((Real.sqrt (sq x a))⁻¹)^2 * len (a-x) := by
    simp only [len,dot,ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  rw [e,len_sub,swap_sq a x,inv_pow,Real.sq_sqrt (by linarith),inv_mul_cancel₀ (by linarith)]

lemma ray_one (x a : Pt) (h : sq x a = 1) : ray x a = a-x := by simp [ray,h]

lemma cone {x a y : Pt} (h : 1 ≤ sq x a) (u : sq x y = 1/3) (v : sq a y = 1/3) :
    1 ≤ 2*dot (ray x a) (y-x) := by
  have l : 2*dot (a-x) (y-x) = sq x a := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub,sq] at *
    linarith only [u,v]
  have e : 2*dot (ray x a) (y-x) = (Real.sqrt (sq x a))⁻¹ * (2*dot (a-x) (y-x)) := by
    simp only [dot,ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  have p : 0 < Real.sqrt (sq x a) := Real.sqrt_pos.mpr (by linarith)
  rw [e,l, le_inv_mul_iff₀ p]
  nlinarith [Real.sq_sqrt (show 0 ≤ sq x a by linarith)]

/-- The two different supporting centers are at least a unit apart.
Completing two squares gives at least a unit chord between the rays. -/
lemma two_cones {a b y z : Pt}
    (ua : len a = 1) (ub : len b = 1) (ry : len y = 1/3) (rz : len z = 1/3)
    (s : 1 ≤ len (y-z)) (x : 1 ≤ 2*dot a y) (w : 1 ≤ 2*dot b z) :
    1 ≤ len (a-b) := by
  have l := len_nn (a+b-(3:ℝ) • (y+z))
  have m := len_nn (a-b-(y-z))
  simp only [len,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linarith only [ua,ub,ry,rz,s,x,w,l,m]

lemma distinct_rays {x a b y z : Pt} (ha : 1 ≤ sq x a) (hb : 1 ≤ sq x b)
    (hy : sq x y = 1/3) (ay : sq a y = 1/3)
    (hz : sq x z = 1/3) (bz : sq b z = 1/3) (s : 1 ≤ sq y z) :
    1 ≤ len (ray x a-ray x b) := by
  apply two_cones (unit_ray ha) (unit_ray hb) _ _ _ (cone ha hy ay) (cone hb hz bz)
  · rw [len_sub,swap_sq]; exact hy
  · rw [len_sub,swap_sq]; exact hz
  · rwa [sub_sub_sub_cancel_right,len_sub]

lemma unique_center {x a y z : Pt} (ha : 1 ≤ sq x a)
    (hy : sq x y = 1/3) (ay : sq a y = 1/3)
    (hz : sq x z = 1/3) (az : sq a z = 1/3)
    (s : 1 ≤ sq y z) : False := by
  have d := distinct_rays ha ha hy ay hz az s
  norm_num [len,dot] at d

lemma equilateral {x a b y : Pt} (ha : 1 ≤ sq x a) (hb : 1 ≤ sq x b)
    (hc : 1 ≤ sq a b) (hy : sq x y = 1/3) (ay : sq a y = 1/3) (by' : sq b y = 1/3) :
    sq x a = 1 ∧ sq x b = 1 ∧ sq a b = 1 := by
  have t : sq x a + sq x b + sq a b ≤ 3 := by
    have m := len_nn (x+a+b-(3:ℝ) • y)
    simp only [len,dot,sq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linarith only [hy,ay,by',m]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem separated_rays (P Q : Patch) (hp : sep P) (hq : sep Q) (x : Pt) (hx : x ∈ P)
    (a : Pt) (ha : a ∈ P) (b : Pt) (hb : b ∈ P) (ne : a ≠ b)
    (u : share Q x a) (v : share Q x b) : 1 ≤ len (ray x a-ray x b) := by
  obtain ⟨nx,y,hy,xy,ay⟩ := u
  obtain ⟨nb,z,hz,xz,bz⟩ := v
  have l := hp x hx a ha nx
  have m := hp x hx b hb nb
  by_cases eq : y = z
  · subst z
    have n := hp a ha b hb ne
    obtain ⟨ea,eb,_⟩ := equilateral l m n xy ay bz
    rw [ray_one _ _ ea,ray_one _ _ eb,sub_sub_sub_cancel_right,len_sub]
    exact n
  exact distinct_rays l m xy ay xz bz (hq y hy z hz eq)

end
end PlanePair

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/proofs/Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H3.lean (via LTS Wiki)
-- Credit: @minimumnz, Left to Solve #17353, for the sector-chain
-- and antichain proof of the Harborth inequality.
-- Adapted to Cartesian pairs, squared distances and ordered sums.
namespace PlanePair
open Finset
open scoped Classical

/-! ### Part 1: Box-peeling antichain inequality -/

private def IsAntichain3 (A : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p.1 ≤ q.1 → p.2.1 ≤ q.2.1 → p.2.2 ≤ q.2.2 → p = q

private lemma peel_step (a b c m : ℤ) (ha : c ≤ a) (hb : c ≤ b)
    (h : 12 * m ≤ (a + b + c - 2) ^ 2 + 3) :
    12 * (m + c) ≤ (a + b + c) ^ 2 + 3 := by
  by_cases he : a + b = 2 * c
  · have h₁ : a = c := by omega
    have h₂ : b = c := by omega
    subst a
    subst b
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' c <;>
      ring_nf at h ⊢ <;> omega
  · have h' : 2 * c + 1 ≤ a + b := by omega
    linarith [show (a + b + c) ^ 2 - (a + b + c - 2) ^ 2 = 4 * (a + b + c) - 4 by ring]

private lemma antichain_box_bound :
    ∀ d a b c : ℕ, a + b + c = d →
    ∀ A : Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ A, p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c) →
      IsAntichain3 A →
      12 * A.card ≤ d ^ 2 + 3 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b c habc A hbox hanti
    -- Reduce to the case `c ≤ a` and `c ≤ b` by permuting coordinates.
    suffices hmin : ∀ (a' b' c' : ℕ), a' + b' + c' = d → c' ≤ a' → c' ≤ b' →
        ∀ B : Finset (ℕ × ℕ × ℕ),
          (∀ p ∈ B, p.1 < a' ∧ p.2.1 < b' ∧ p.2.2 < c') →
          IsAntichain3 B → 12 * B.card ≤ d ^ 2 + 3 by
      by_cases hca : c ≤ a
      · by_cases hcb : c ≤ b
        · exact hmin a b c habc hca hcb A hbox hanti
        · -- `b < c ≤ a`: swap `b` and `c`
          let B := A.image (fun p => (p.1, p.2.2, p.2.1))
          have hcard : B.card = A.card := by
            apply card_image_of_injective
            intro p q h
            rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1, h.2.2, h.2.1⟩
          rw [← hcard]
          refine hmin a c b (by omega) (by omega) (by omega) B ?_ ?_
          · intro p hp
            rcases mem_image.mp hp with ⟨q, hq, rfl⟩
            have hq' := hbox q hq
            exact ⟨hq'.1, hq'.2.2, hq'.2.1⟩
          · intro p hp q hq h1 h2 h3
            rcases mem_image.mp hp with ⟨p', hp', rfl⟩
            rcases mem_image.mp hq with ⟨q', hq', rfl⟩
            have := hanti p' hp' q' hq' h1 h3 h2
            subst this; rfl
      · by_cases hab : a ≤ b
        · -- `a < c` and `a ≤ b`: swap `a` and `c`
          let B := A.image (fun p => (p.2.2, p.2.1, p.1))
          have hcard : B.card = A.card := by
            apply card_image_of_injective
            intro p q h
            rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.2.2, h.2.1, h.1⟩
          rw [← hcard]
          refine hmin c b a (by omega) (by omega) (by omega) B ?_ ?_
          · intro p hp
            rcases mem_image.mp hp with ⟨q, hq, rfl⟩
            have hq' := hbox q hq
            exact ⟨hq'.2.2, hq'.2.1, hq'.1⟩
          · intro p hp q hq h1 h2 h3
            rcases mem_image.mp hp with ⟨p', hp', rfl⟩
            rcases mem_image.mp hq with ⟨q', hq', rfl⟩
            have := hanti p' hp' q' hq' h3 h2 h1
            subst this; rfl
        · -- `b < a < c`: swap `b` and `c`
          let B := A.image (fun p => (p.1, p.2.2, p.2.1))
          have hcard : B.card = A.card := by
            apply card_image_of_injective
            intro p q h
            rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1, h.2.2, h.2.1⟩
          rw [← hcard]
          refine hmin a c b (by omega) (by omega) (by omega) B ?_ ?_
          · intro p hp
            rcases mem_image.mp hp with ⟨q, hq, rfl⟩
            have hq' := hbox q hq
            exact ⟨hq'.1, hq'.2.2, hq'.2.1⟩
          · intro p hp q hq h1 h2 h3
            rcases mem_image.mp hp with ⟨p', hp', rfl⟩
            rcases mem_image.mp hq with ⟨q', hq', rfl⟩
            have := hanti p' hp' q' hq' h1 h3 h2
            subst this; rfl
    intro a' b' c' habc' hca hcb B hB hBanti
    by_cases hc0 : c' = 0
    · have hBe : B = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        have := (hB p hp).2.2
        omega
      simp [hBe]
    · have hc_pos : 1 ≤ c' := Nat.pos_of_ne_zero hc0
      have ha_pos : 1 ≤ a' := by omega
      have hb_pos : 1 ≤ b' := by omega
      let L := B.filter (fun p => p.2.1 = 0 ∨ p.1 = a' - 1)
      let R := B.filter (fun p => ¬ (p.2.1 = 0 ∨ p.1 = a' - 1))
      have hcard_split : L.card + R.card = B.card :=
        card_filter_add_card_filter_not _
      have hL_le : L.card ≤ c' := by
        have hsub : L.image (fun p => p.2.2) ⊆ range c' := by
          intro z hz
          rcases mem_image.mp hz with ⟨p, hp, rfl⟩
          exact mem_range.mpr (hB p (mem_filter.mp hp).1).2.2
        have hinj : Set.InjOn (fun p : ℕ × ℕ × ℕ => p.2.2) (L : Set (ℕ × ℕ × ℕ)) := by
          intro p hp q hq heq
          have hp' := mem_filter.mp (mem_coe.mp hp)
          have hq' := mem_filter.mp (mem_coe.mp hq)
          have hpb := hB p hp'.1
          have hqb := hB q hq'.1
          -- On the L-shape `y = 0 ∨ x = a' - 1`, any two `(x, y)` are comparable!
          have hcomp : (p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1) ∨ (q.1 ≤ p.1 ∧ q.2.1 ≤ p.2.1) := by
            rcases hp'.2 with hpy | hpx <;> rcases hq'.2 with hqy | hqx
            · rcases le_total p.1 q.1 with h | h
              · exact Or.inl ⟨h, by omega⟩
              · exact Or.inr ⟨h, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
            · rcases le_total p.2.1 q.2.1 with h | h
              · exact Or.inl ⟨by omega, h⟩
              · exact Or.inr ⟨by omega, h⟩
          rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hBanti p hp'.1 q hq'.1 h1 h2 heq.le
          · exact (hBanti q hq'.1 p hp'.1 h1 h2 heq.ge).symm
        calc L.card = (L.image (fun p => p.2.2)).card := (card_image_of_injOn hinj).symm
          _ ≤ (range c').card := card_le_card hsub
          _ = c' := card_range c'
      let R' := R.image (fun p => (p.1, p.2.1 - 1, p.2.2))
      have hR_card : R'.card = R.card := by
        apply card_image_of_injOn
        intro p hp q hq heq
        have hp' := mem_filter.mp (mem_coe.mp hp)
        have hq' := mem_filter.mp (mem_coe.mp hq)
        rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
        simp only [Prod.mk.injEq] at heq ⊢
        refine ⟨heq.1, ?_, heq.2.2⟩
        have hp2 : p2 ≠ 0 := fun h => hp'.2 (Or.inl h)
        have hq2 : q2 ≠ 0 := fun h => hq'.2 (Or.inl h)
        omega
      have hR'_box : ∀ p ∈ R', p.1 < a' - 1 ∧ p.2.1 < b' - 1 ∧ p.2.2 < c' := by
        intro p hp
        rcases mem_image.mp hp with ⟨q, hq, rfl⟩
        have hq' := mem_filter.mp hq
        have hqb := hB q hq'.1
        have hq1 : q.1 ≠ a' - 1 := fun h => hq'.2 (Or.inr h)
        have hq2 : q.2.1 ≠ 0 := fun h => hq'.2 (Or.inl h)
        dsimp only
        exact ⟨by have := hqb.1; omega, by have := hqb.2.1; omega, hqb.2.2⟩
      have hR'_anti : IsAntichain3 R' := by
        intro p hp q hq h1 h2 h3
        rcases mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases mem_image.mp hq with ⟨q', hq', rfl⟩
        have hp'' := mem_filter.mp hp'
        have hq'' := mem_filter.mp hq'
        have hp2 : p'.2.1 ≠ 0 := fun h => hp''.2 (Or.inl h)
        have hq2 : q'.2.1 ≠ 0 := fun h => hq''.2 (Or.inl h)
        dsimp only at h1 h2 h3
        have heq := hBanti p' hp''.1 q' hq''.1 h1 (by omega) h3
        subst heq; rfl
      have hih := ih (d - 2) (by omega) (a' - 1) (b' - 1) c' (by omega) R' hR'_box hR'_anti
      rw [hR_card] at hih
      have hpeel := peel_step (a' : ℤ) (b' : ℤ) (c' : ℤ) (R.card : ℤ)
        (by exact_mod_cast hca) (by exact_mod_cast hcb)
        (by
          have h1 : (a' : ℤ) + (b' : ℤ) + (c' : ℤ) - 2 = ((d - 2 : ℕ) : ℤ) := by omega
          rw [h1]
          exact_mod_cast hih)
      have hfinal : (12 : ℤ) * (B.card : ℤ) ≤ ((a' : ℤ) + (b' : ℤ) + (c' : ℤ)) ^ 2 + 3 := by
        have hbc : (B.card : ℤ) ≤ (R.card : ℤ) + (c' : ℤ) := by omega
        linarith
      have hd_eq : (a' : ℤ) + (b' : ℤ) + (c' : ℤ) = (d : ℤ) := by omega
      rw [hd_eq] at hfinal
      exact_mod_cast hfinal

/-! ### Part 2: Linear forms and local sector uniqueness -/

private noncomputable def lam (t : ℝ) (i : Fin 3) (p : Pt) : ℝ :=
  let X := p.1 - t * p.2
  let Y := p.2 + t * p.1
  match i with
  | 0 => 2 * X
  | 1 => -X + Real.sqrt 3 * Y
  | 2 => -X - Real.sqrt 3 * Y

private lemma lam_sum_zero (t : ℝ) (p : Pt) :
    lam t 0 p + lam t 1 p + lam t 2 p = 0 := by
  simp only [lam]
  ring

private lemma lam_sub (t : ℝ) (i : Fin 3) (p q : Pt) :
    lam t i (p - q) = lam t i p - lam t i q := by
  fin_cases i <;> simp only [lam, Prod.fst_sub,Prod.snd_sub] <;> ring

private lemma F_lam_eq (t : ℝ) (i : Fin 3) (w : Pt) :
    let j : Fin 3 := i + 1
    let k : Fin 3 := i + 2
    (lam t j w) ^ 2 + (lam t j w) * (lam t k w) + (lam t k w) ^ 2 =
      3 * (1 + t ^ 2) * (w.1^2 + w.2^2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  match i with
  | 0 => change (lam t 1 w) ^ 2 + lam t 1 w * lam t 2 w + (lam t 2 w) ^ 2 = _; dsimp only [lam]; ring_nf; rw [h3]; ring
  | 1 => change (lam t 2 w) ^ 2 + lam t 2 w * lam t 0 w + (lam t 0 w) ^ 2 = _; dsimp only [lam]; ring_nf; rw [h3]; ring
  | 2 => change (lam t 0 w) ^ 2 + lam t 0 w * lam t 1 w + (lam t 1 w) ^ 2 = _; dsimp only [lam]; ring_nf; rw [h3]; ring

private lemma sector_F_lt {u v s w D : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (hw : 0 < w)
    (h1 : u ^ 2 + u * v + v ^ 2 = D) (h2 : s ^ 2 + s * w + w ^ 2 = D) :
    (u - s) ^ 2 + (u - s) * (v - w) + (v - w) ^ 2 < D := by
  have huv : D < (u + v) ^ 2 := by nlinarith
  have hsw : D < (s + w) ^ 2 := by nlinarith
  have hprod : D < (u + v) * (s + w) := by
    rcases le_total (u + v) (s + w) with h | h
    · exact huv.trans_le (by nlinarith)
    · exact hsw.trans_le (by nlinarith)
  nlinarith

private lemma exists_generic_t (S : Finset Pt) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ i : Fin 3, lam t i p ≠ lam t i q := by
  -- For each `p ≠ q` and `i : Fin 3`, `lam t i (p - q) = A_i(p - q) + t * B_i(p - q)`
  -- where `(A_i, B_i) ≠ (0, 0)`, so it has at most one root `t`.
  let badPair : Pt × Pt × Fin 3 → Finset ℝ := fun ⟨p, q, i⟩ =>
    let dx := p.1 - q.1
    let dy := p.2 - q.2
    let a := match i with
      | 0 => 2 * dx
      | 1 => -dx + Real.sqrt 3 * dy
      | 2 => -dx - Real.sqrt 3 * dy
    let b := match i with
      | 0 => -2 * dy
      | 1 => dy + Real.sqrt 3 * dx
      | 2 => dy - Real.sqrt 3 * dx
    if b = 0 then ∅ else {-a / b}
  let bad : Finset ℝ := (S.offDiag ×ˢ (univ : Finset (Fin 3))).biUnion
    (fun x => badPair (x.1.1, x.1.2, x.2))
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq i heq => ht ?_⟩
  apply mem_biUnion.mpr
  refine ⟨((p, q), i), mem_product.mpr ⟨mem_offDiag.mpr ⟨hp, hq, hpq⟩, mem_univ i⟩, ?_⟩
  have h0 : lam t i (p - q) = 0 := by rw [lam_sub, heq, sub_self]
  have hneq : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    apply Prod.ext
    · exact sub_eq_zero.mp h.1
    · exact sub_eq_zero.mp h.2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  match i with
  | 0 =>
    dsimp only [badPair]
    have hlin : 2 * (p.1 - q.1) + t * (-2 * (p.2 - q.2)) = 0 := by
      dsimp only [lam] at h0; simp only [Prod.fst_sub,Prod.snd_sub] at h0; linear_combination h0
    by_cases hb : -2 * (p.2 - q.2) = 0
    · exfalso
      rw [hb, mul_zero, add_zero] at hlin
      rcases hneq with hx | hy
      · exact hx (by linarith)
      · exact hy (by linarith)
    · rw [if_neg hb, mem_singleton]
      exact (eq_div_iff hb).mpr (by linear_combination hlin)
  | 1 =>
    dsimp only [badPair]
    have hlin : (-((p.1 - q.1)) + Real.sqrt 3 * (p.2 - q.2)) +
        t * ((p.2 - q.2) + Real.sqrt 3 * (p.1 - q.1)) = 0 := by
      dsimp only [lam] at h0; simp only [Prod.fst_sub,Prod.snd_sub] at h0; linear_combination h0
    by_cases hb : (p.2 - q.2) + Real.sqrt 3 * (p.1 - q.1) = 0
    · exfalso
      rw [hb, mul_zero, add_zero] at hlin
      have hsq : 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 0 := by
        have h1 : (-(p.1 - q.1) + Real.sqrt 3 * (p.2 - q.2)) ^ 2 = 0 := by rw [hlin]; ring
        have h2 : ((p.2 - q.2) + Real.sqrt 3 * (p.1 - q.1)) ^ 2 = 0 := by rw [hb]; ring
        linear_combination h1 + h2 - ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * h3
      rcases hneq with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (p.2 - q.2)]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (p.1 - q.1)]
    · rw [if_neg hb, mem_singleton]
      exact (eq_div_iff hb).mpr (by linear_combination hlin)
  | 2 =>
    dsimp only [badPair]
    have hlin : (-((p.1 - q.1)) - Real.sqrt 3 * (p.2 - q.2)) +
        t * ((p.2 - q.2) - Real.sqrt 3 * (p.1 - q.1)) = 0 := by
      dsimp only [lam] at h0; simp only [Prod.fst_sub,Prod.snd_sub] at h0; linear_combination h0
    by_cases hb : (p.2 - q.2) - Real.sqrt 3 * (p.1 - q.1) = 0
    · exfalso
      rw [hb, mul_zero, add_zero] at hlin
      have hsq : 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 0 := by
        have h1 : (-(p.1 - q.1) - Real.sqrt 3 * (p.2 - q.2)) ^ 2 = 0 := by rw [hlin]; ring
        have h2 : ((p.2 - q.2) - Real.sqrt 3 * (p.1 - q.1)) ^ 2 = 0 := by rw [hb]; ring
        linear_combination h1 + h2 - ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * h3
      rcases hneq with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (p.2 - q.2)]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (p.1 - q.1)]
    · rw [if_neg hb, mem_singleton]
      exact (eq_div_iff hb).mpr (by linear_combination hlin)

/-! ### Part 3: Chains, ranks, and edge-chain counting -/

private lemma chain_add_edges_le {V : Type*} [DecidableEq V]
    (S : Finset V) (Q R : V → V → Prop) (E : Finset (V × V))
    (hQ_trans : ∀ {x y z}, Q x y → Q y z → Q x z)
    (hQR_disj : ∀ {x y}, Q x y → ¬ R x y ∧ ¬ R y x)
    (hQ_irrefl : ∀ x, ¬ Q x x)
    (hE_mem : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ Q e.1 e.2)
    (hE_fst : Set.InjOn Prod.fst (E : Set (V × V)))
    (hE_snd : Set.InjOn Prod.snd (E : Set (V × V)))
    (C : Finset V) (hCS : C ⊆ S)
    (hC_chain : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) :
    C.card + E.card ≤ S.card := by
  let D : Finset V := S.filter (fun x => x ∈ C ∨ ∃ c ∈ C, Q x c)
  let φ : V × V → V := fun e => if e.2 ∈ D then e.1 else e.2
  have hφ_maps : ∀ e ∈ E, φ e ∈ S \ C := by
    intro e he
    have he' := hE_mem e he
    dsimp only [φ]
    split_ifs with h2D
    · rw [mem_sdiff]
      refine ⟨he'.1, fun h1C => ?_⟩
      have h2' := (mem_filter.mp h2D).2
      rcases h2' with h2C | ⟨c, hcC, hQ2c⟩
      · have hne : e.1 ≠ e.2 := fun h => hQ_irrefl e.1 (h ▸ he'.2.2)
        rcases hC_chain e.1 h1C e.2 h2C hne with hR | hR
        · exact (hQR_disj he'.2.2).1 hR
        · exact (hQR_disj he'.2.2).2 hR
      · have hQ1c : Q e.1 c := hQ_trans he'.2.2 hQ2c
        have hne : e.1 ≠ c := fun h => hQ_irrefl e.1 (h ▸ hQ1c)
        rcases hC_chain e.1 h1C c hcC hne with hR | hR
        · exact (hQR_disj hQ1c).1 hR
        · exact (hQR_disj hQ1c).2 hR
    · rw [mem_sdiff]
      refine ⟨he'.2.1, fun h2C => h2D (mem_filter.mpr ⟨he'.2.1, Or.inl h2C⟩)⟩
  have h1_in_D : ∀ e ∈ E, e.2 ∈ D → e.1 ∈ D := by
    intro e he h2D
    have he' := hE_mem e he
    have h2' := (mem_filter.mp h2D).2
    refine mem_filter.mpr ⟨he'.1, Or.inr ?_⟩
    rcases h2' with h2C | ⟨c, hcC, hQ2c⟩
    · exact ⟨e.2, h2C, he'.2.2⟩
    · exact ⟨c, hcC, hQ_trans he'.2.2 hQ2c⟩
  have hφ_inj : Set.InjOn φ (E : Set (V × V)) := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only [φ] at heq
    by_cases h1 : e₁.2 ∈ D <;> by_cases h2 : e₂.2 ∈ D <;> simp only [h1, h2, ↓reduceIte] at heq
    · exact hE_fst he₁ he₂ heq
    · exact absurd (heq ▸ h1_in_D e₁ (mem_coe.mp he₁) h1) h2
    · exact absurd (heq.symm ▸ h1_in_D e₂ (mem_coe.mp he₂) h2) h1
    · exact hE_snd he₁ he₂ heq
  have hle : E.card ≤ (S \ C).card :=
    card_le_card_of_injOn φ (fun e he => mem_coe.mpr (hφ_maps e (mem_coe.mp he))) hφ_inj
  rw [card_sdiff_of_subset hCS] at hle
  have hC_le : C.card ≤ S.card := card_le_card hCS
  omega

private noncomputable def rk {V : Type*} [DecidableEq V] (S : Finset V) (R : V → V → Prop) (p : V) : ℕ :=
  (S.powerset.filter (fun C =>
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∧ ∀ x ∈ C, R x p)).sup card

private lemma rk_exists_chain {V : Type*} [DecidableEq V] (S : Finset V) (R : V → V → Prop) (p : V) :
    ∃ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∧ (∀ x ∈ C, R x p) ∧ C.card = rk S R p := by
  let F := S.powerset.filter (fun C =>
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∧ ∀ x ∈ C, R x p)
  have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S, by simp, by simp⟩⟩
  obtain ⟨C, hCF, hCmax⟩ := exists_mem_eq_sup F hne card
  have hCF' := mem_filter.mp hCF
  exact ⟨C, mem_powerset.mp hCF'.1, hCF'.2.1, hCF'.2.2, hCmax.symm⟩

private lemma rk_lt {V : Type*} [DecidableEq V] (S : Finset V) (R : V → V → Prop)
    (hR_irrefl : ∀ x, ¬ R x x) (hR_trans : ∀ {x y z}, R x y → R y z → R x z)
    {p q : V} (hp : p ∈ S) (hpq : R p q) : rk S R p < rk S R q := by
  obtain ⟨C, hCS, hCchain, hClt, hCcard⟩ := rk_exists_chain S R p
  have hpC : p ∉ C := fun h => hR_irrefl p (hClt p h)
  have hmem : insert p C ∈ S.powerset.filter (fun D =>
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → R x y ∨ R y x) ∧ ∀ x ∈ D, R x q) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hCS), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inr (hClt y hy')
      · exact Or.inl (hClt x hx')
      · exact hCchain x hx' y hy' hxy
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hpq
      · exact hR_trans (hClt x hx') hpq
  have hle : (insert p C).card ≤ rk S R q := le_sup (f := card) hmem
  rw [card_insert_of_notMem hpC, hCcard] at hle
  omega

private lemma rk_lt_sub {V : Type*} [DecidableEq V]
    (S : Finset V) (Q R : V → V → Prop) (E : Finset (V × V))
    (hQ_trans : ∀ {x y z}, Q x y → Q y z → Q x z)
    (hQR_disj : ∀ {x y}, Q x y → ¬ R x y ∧ ¬ R y x)
    (hQ_irrefl : ∀ x, ¬ Q x x)
    (hR_irrefl : ∀ x, ¬ R x x)
    (hE_mem : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ Q e.1 e.2)
    (hE_fst : Set.InjOn Prod.fst (E : Set (V × V)))
    (hE_snd : Set.InjOn Prod.snd (E : Set (V × V)))
    {p : V} (hp : p ∈ S) : rk S R p < S.card - E.card := by
  obtain ⟨C, hCS, hCchain, hClt, hCcard⟩ := rk_exists_chain S R p
  have hpC : p ∉ C := fun h => hR_irrefl p (hClt p h)
  have hbd := chain_add_edges_le S Q R E hQ_trans hQR_disj hQ_irrefl hE_mem hE_fst hE_snd
    (insert p C) (insert_subset hp hCS) (by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inr (hClt y hy')
      · exact Or.inl (hClt x hx')
      · exact hCchain x hx' y hy' hxy)
  rw [card_insert_of_notMem hpC, hCcard] at hbd
  omega

private lemma lam_ray (t : ℝ) (i : Fin 3) (x a : Pt) :
    lam t i (ray x a) =
      (Real.sqrt (sq x a))⁻¹ * (lam t i a - lam t i x) := by
  rw [← lam_sub]
  fin_cases i <;>
    simp only [lam,ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private lemma cone_exclusion (t : ℝ) (i : Fin 3) (a b : Pt)
    (ha : len a = 1) (hb : len b = 1) (hs : 1 ≤ len (a-b))
    (p : 0 < lam t (i+1) a) (q : 0 < lam t (i+2) a)
    (r : 0 < lam t (i+1) b) (w : 0 < lam t (i+2) b) : False := by
  have eq (z : Pt) : (lam t (i+1) z)^2 + lam t (i+1) z * lam t (i+2) z +
      (lam t (i+2) z)^2 = 3*(1+t^2)*len z := by
    rw [F_lam_eq]
    simp only [len,dot,pow_two]
  have h := sector_F_lt p q r w
    ((eq a).trans (by rw [ha,mul_one])) ((eq b).trans (by rw [hb,mul_one]))
  rw [← lam_sub,← lam_sub,eq] at h
  nlinarith only [sq_nonneg t, h,hs]

private lemma backwards (t : ℝ) (i : Fin 3) (x a : Pt)
    (d : 1 ≤ sq x a) (h : lam t i a < lam t i x) :
    0 < lam t i (-ray x a) := by
  have n (v : Pt) : lam t i (-v) = -lam t i v := by
    fin_cases i <;> simp only [lam,Prod.fst_neg,Prod.snd_neg] <;> ring
  rw [n,lam_ray,← mul_neg,neg_sub]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) (sub_pos.mpr h)

private lemma forwards (t : ℝ) (i : Fin 3) (x a : Pt)
    (d : 1 ≤ sq x a) (h : lam t i x < lam t i a) :
    0 < lam t i (ray x a) := by
  rw [lam_ray]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) (sub_pos.mpr h)

private lemma neg_len (a : Pt) : len (-a) = len a := by
  simp only [len,dot,Prod.fst_neg,Prod.snd_neg,neg_mul_neg]

/- Harborth's edge bound under an angular hypothesis on a spanning graph.
No equality of the edge lengths is needed. -/
set_option maxHeartbeats 1600000 in
theorem angular (S : Patch) (hsep : sep S) (G : Pt → Pt → Prop) [DecidableRel G]
    (symm : ∀ {p q}, G p q → G q p) (ne : ∀ {p q}, G p q → p ≠ q)
    (gap : ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G x a → G x b →
      1 ≤ len (ray x a-ray x b)) :
    ∃ e : ℕ, e ≤ 3*S.card ∧
      (∑ x ∈ S, ∑ y ∈ S, if G x y then (1:ℝ) else 0) = 2*(e:ℝ) ∧
      12*S.card ≤ (3*S.card - e)^2 + 3 := by
  classical
  obtain ⟨t, ht_gen⟩ := exists_generic_t S
  let Q : Fin 3 → Pt → Pt → Prop := fun i p q =>
    lam t (i + 1) p < lam t (i + 1) q ∧
    lam t (i + 2) p < lam t (i + 2) q
  let R : Fin 3 → Pt → Pt → Prop := fun i p q =>
    lam t (i + 1) p < lam t (i + 1) q ∧
    lam t (i + 2) q < lam t (i + 2) p
  let E : Fin 3 → Finset (Pt × Pt) := fun i =>
    (S ×ˢ S).filter (fun e => G e.1 e.2 ∧ Q i e.1 e.2)
  have hQ_trans : ∀ i {x y z}, Q i x y → Q i y z → Q i x z :=
    fun i _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hQ_irrefl : ∀ i x, ¬ Q i x x := fun i x h => lt_irrefl _ h.1
  have hR_trans : ∀ i {x y z}, R i x y → R i y z → R i x z :=
    fun i _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  have hR_irrefl : ∀ i x, ¬ R i x x := fun i x h => lt_irrefl _ h.1
  have hQR_disj : ∀ i {x y}, Q i x y → ¬ R i x y ∧ ¬ R i y x :=
    fun i _ _ hQ => ⟨fun hR => lt_asymm hQ.2 hR.2, fun hR => lt_asymm hQ.1 hR.1⟩
  have hE_mem : ∀ i e, e ∈ E i → e.1 ∈ S ∧ e.2 ∈ S ∧ Q i e.1 e.2 := by
    intro i e he
    have he' := mem_filter.mp he
    have hp := mem_product.mp he'.1
    exact ⟨hp.1, hp.2, he'.2.2⟩
  have hE_fst : ∀ i, Set.InjOn Prod.fst (E i : Set (Pt × Pt)) := by
    intro i e₁ he₁ e₂ he₂ heq
    have h1 := mem_filter.mp (mem_coe.mp he₁)
    have h2 := mem_filter.mp (mem_coe.mp he₂)
    have hp1 := mem_product.mp h1.1
    have hp2 := mem_product.mp h2.1
    rcases e₁ with ⟨p, q₁⟩; rcases e₂ with ⟨p', q₂⟩
    dsimp only at heq; subst heq
    by_contra hne
    have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
    have l := hsep p hp1.1 q₁ hp1.2 (ne h1.2.1)
    have m := hsep p hp1.1 q₂ hp2.2 (ne h2.2.1)
    have u := gap p hp1.1 q₁ hp1.2 q₂ hp2.2 hqne h1.2.1 h2.2.1
    exact cone_exclusion t i _ _ (unit_ray l) (unit_ray m) u
      (forwards _ _ _ _ l h1.2.2.1) (forwards _ _ _ _ l h1.2.2.2)
      (forwards _ _ _ _ m h2.2.2.1) (forwards _ _ _ _ m h2.2.2.2)
  have hE_snd : ∀ i, Set.InjOn Prod.snd (E i : Set (Pt × Pt)) := by
    intro i e₁ he₁ e₂ he₂ heq
    have h1 := mem_filter.mp (mem_coe.mp he₁)
    have h2 := mem_filter.mp (mem_coe.mp he₂)
    have hp1 := mem_product.mp h1.1
    have hp2 := mem_product.mp h2.1
    rcases e₁ with ⟨p₁, q⟩; rcases e₂ with ⟨p₂, q'⟩
    dsimp only at heq; subst heq
    by_contra hne
    have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
    have l := hsep q hp1.2 p₁ hp1.1 (ne h1.2.1).symm
    have m := hsep q hp1.2 p₂ hp2.1 (ne h2.2.1).symm
    have u := gap q hp1.2 p₁ hp1.1 p₂ hp2.1 hpne (symm h1.2.1) (symm h2.2.1)
    exact cone_exclusion t i (-ray q p₁) (-ray q p₂) (by rw [neg_len,unit_ray l])
      (by rw [neg_len,unit_ray m]) (by rw [show -ray q p₁ - -ray q p₂ = -(ray q p₁ - ray q p₂) by abel,neg_len]; exact u)
      (backwards _ _ _ _ l h1.2.2.1) (backwards _ _ _ _ l h1.2.2.2)
      (backwards _ _ _ _ m h2.2.2.1) (backwards _ _ _ _ m h2.2.2.2)
  let mark := fun i p q => if G p q ∧ Q i p q then (1:ℝ) else 0
  let arm := fun p q => mark 0 p q + mark 1 p q + mark 2 p q
  have part (i : Fin 3) : (∑ p ∈ S, ∑ q ∈ S, mark i p q) = (E i).card := by
    rw [← sum_product']
    change (∑ x ∈ S ×ˢ S, if G x.1 x.2 ∧ Q i x.1 x.2 then (1:ℝ) else 0) = _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have pair (p : Pt) (hp : p ∈ S) (q : Pt) (hq : q ∈ S) :
      (if G p q then (1:ℝ) else 0) = arm p q + arm q p := by
    by_cases he : G p q
    · have hne : p ≠ q := ne he
      have d := ht_gen p hp q hq hne
      have hd₀ := d 0
      have hd₁ := d 1
      have hd₂ := d 2
      have sp := lam_sum_zero t p
      have st := lam_sum_zero t q
      have er := symm he
      simp only [arm,mark,Q, he,er,true_and,if_true,
        show (0:Fin 3)+1=1 from rfl,show (0:Fin 3)+2=2 from rfl,
        show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,
        show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
      rcases hd₀.lt_or_gt with h0|h0 <;>
        rcases hd₁.lt_or_gt with h1|h1 <;>
        rcases hd₂.lt_or_gt with h2|h2 <;>
        norm_num [h0,h1,h2,not_lt.mpr h0.le,not_lt.mpr h1.le,not_lt.mpr h2.le] <;>
        linarith only [h0,h1,h2,sp,st]
    · have er : ¬ G q p := fun h => he (symm h)
      simp [arm,mark,he,er]
  let e := (E 0).card + (E 1).card + (E 2).card
  have eq : (∑ x ∈ S, ∑ y ∈ S, if G x y then (1:ℝ) else 0) = 2 * (e:ℝ) := by
    have w : (∑ p ∈ S, ∑ q ∈ S, arm p q) = e := by
      simp only [arm,sum_add_distrib,part,e,Nat.cast_add]
    calc
      _ = ∑ p ∈ S, ∑ q ∈ S, (arm p q + arm q p) :=
        sum_congr rfl fun p hp => sum_congr rfl fun q hq => pair p hp q hq
      _ = _ := by simp only [sum_add_distrib]; rw [w, sum_comm, w, two_mul]
  -- Each `e_i ≤ n`.
  have he_le : ∀ i : Fin 3, (E i).card ≤ S.card := fun i => by
    have := chain_add_edges_le S (Q i) (R i) (E i)
      (hQ_trans i) (hQR_disj i) (hQ_irrefl i) (hE_mem i) (hE_fst i) (hE_snd i)
      ∅ (empty_subset S) (by simp)
    simpa using this
  -- Map `S` into `[0, n - e₀) × [0, n - e₁) × [0, n - e₂)` via rank triples.
  let f : Pt → ℕ × ℕ × ℕ := fun p =>
    (rk S (R 0) p, rk S (R 1) p, rk S (R 2) p)
  have hf_box : ∀ p ∈ S,
      (f p).1 < S.card - (E 0).card ∧
      (f p).2.1 < S.card - (E 1).card ∧
      (f p).2.2 < S.card - (E 2).card := by
    intro p hp
    exact ⟨rk_lt_sub S (Q 0) (R 0) (E 0) (hQ_trans 0) (hQR_disj 0) (hQ_irrefl 0)
        (hR_irrefl 0) (hE_mem 0) (hE_fst 0) (hE_snd 0) hp,
      rk_lt_sub S (Q 1) (R 1) (E 1) (hQ_trans 1) (hQR_disj 1) (hQ_irrefl 1)
        (hR_irrefl 1) (hE_mem 1) (hE_fst 1) (hE_snd 1) hp,
      rk_lt_sub S (Q 2) (R 2) (E 2) (hQ_trans 2) (hQR_disj 2) (hQ_irrefl 2)
        (hR_irrefl 2) (hE_mem 2) (hE_fst 2) (hE_snd 2) hp⟩
  have hf_incomp : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      (∃ i : Fin 3, R i p q) ∧ (∃ j : Fin 3, R j q p) := by
    intro p hp q hq hpq
    have hd0 := ht_gen p hp q hq hpq 0
    have hd1 := ht_gen p hp q hq hpq 1
    have hd2 := ht_gen p hp q hq hpq 2
    have hsp := lam_sum_zero t p
    have hsq := lam_sum_zero t q
    rcases lt_or_gt_of_ne hd0 with h0 | h0 <;>
      rcases lt_or_gt_of_ne hd1 with h1 | h1 <;>
      rcases lt_or_gt_of_ne hd2 with h2 | h2
    · linarith
    · exact ⟨⟨0, h1, h2⟩, ⟨1, h2, h0⟩⟩
    · exact ⟨⟨2, h0, h1⟩, ⟨0, h1, h2⟩⟩
    · exact ⟨⟨2, h0, h1⟩, ⟨1, h2, h0⟩⟩
    · exact ⟨⟨1, h2, h0⟩, ⟨2, h0, h1⟩⟩
    · exact ⟨⟨0, h1, h2⟩, ⟨2, h0, h1⟩⟩
    · exact ⟨⟨1, h2, h0⟩, ⟨0, h1, h2⟩⟩
    · linarith
  have hf_inj : Set.InjOn f (S : Set Pt) := by
    intro p hp q hq heq
    by_contra hpq
    obtain ⟨⟨i, hR⟩, _⟩ := hf_incomp p (mem_coe.mp hp) q (mem_coe.mp hq) hpq
    have hlt := rk_lt S (R i) (hR_irrefl i) (hR_trans i) (mem_coe.mp hp) hR
    fin_cases i
    · have h0 : rk S (R 0) p < rk S (R 0) q := hlt
      have := congrArg Prod.fst heq; dsimp only [f] at this; omega
    · have h1 : rk S (R 1) p < rk S (R 1) q := hlt
      have := congrArg (fun x => x.2.1) heq; dsimp only [f] at this; omega
    · have h2 : rk S (R 2) p < rk S (R 2) q := hlt
      have := congrArg (fun x => x.2.2) heq; dsimp only [f] at this; omega
  have hf_anti : IsAntichain3 (S.image f) := by
    intro x hx y hy h1 h2 h3
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases mem_image.mp hy with ⟨q, hq, rfl⟩
    by_contra hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    obtain ⟨_, ⟨j, hR⟩⟩ := hf_incomp p hp q hq hpq
    have hlt := rk_lt S (R j) (hR_irrefl j) (hR_trans j) hq hR
    fin_cases j
    · have h0 : rk S (R 0) q < rk S (R 0) p := hlt
      dsimp only [f] at h1; omega
    · have h1' : rk S (R 1) q < rk S (R 1) p := hlt
      dsimp only [f] at h2; omega
    · have h2' : rk S (R 2) q < rk S (R 2) p := hlt
      dsimp only [f] at h3; omega

  have h0 := he_le 0
  have h1 := he_le 1
  have h2 := he_le 2
  have le : e ≤ 3*S.card := by unfold e; omega
  refine ⟨e,le,eq,?_⟩
  have hbound := antichain_box_bound
    (3 * S.card - e)
    (S.card - (E 0).card) (S.card - (E 1).card) (S.card - (E 2).card)
    (by unfold e; omega)
    (S.image f)
    (by
      intro x hx
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      exact hf_box p hp)
    hf_anti
  rwa [card_image_of_injOn hf_inj] at hbound

theorem planar (S : Patch) (h : sep S) :
    ∃ e : ℕ, e ≤ 3*S.card ∧ count S S 1 = 2*(e:ℝ) ∧
      12*S.card ≤ (3*S.card - e)^2 + 3 := by
  refine angular S h (fun x a => sq x a = 1) (fun u => (swap_sq _ _).trans u)
    (fun e v => by subst v; simp at e) ?_
  intro x hx a ha b hb ne u v
  rw [ray_one _ _ u,ray_one _ _ v,sub_sub_sub_cancel_right,len_sub]
  exact h a ha b hb ne

end PlanePair

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

def ringAt (P : Patch) (y : Pt) := P.filter fun x => sq y x = 1/3

def arcs (S : Patch) (G : Pt → Pt → Prop) [DecidableRel G] :=
  ∑ x ∈ S, ∑ a ∈ S, if G x a then (1:ℝ) else 0

lemma count_in_ring (P : Patch) (y : Pt) :
    (∑ x ∈ P, if sq y x = 1/3 then (1:ℝ) else 0) = (ringAt P y).card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl

lemma all_rings (P Q : Patch) :
    (∑ y ∈ Q, ((ringAt P y).card:ℝ)) = count P Q (1/3) := by
  rw [count_symm]
  simp only [count,count_in_ring]

lemma count_nat (P Q : Patch) : ∃ r : ℕ, count P Q (1/3) = (r:ℝ) := by
  exact ⟨∑ y ∈ Q, (ringAt P y).card,by rw [Nat.cast_sum,all_rings]⟩

lemma arcs_mono (P : Patch) (G H : Pt → Pt → Prop) [DecidableRel G] [DecidableRel H]
    (le : ∀ x ∈ P, ∀ a ∈ P, G x a → H x a) : arcs P G ≤ arcs P H := by
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro a ha
  by_cases e : G x a
  · rw [if_pos e,if_pos (le x hx a ha e)]
  rw [if_neg e]; split <;> norm_num

lemma every_arc (S : Patch) :
    arcs S (fun x a => x ≠ a) = S.card*((S.card:ℝ)-1) := by
  have t (x : Pt) (hx : x ∈ S) :
      (∑ a ∈ S, if x ≠ a then (1:ℝ) else 0) = (S.card:ℝ)-1 := by
    have q (a : Pt) :
        (if x ≠ a then (1:ℝ) else 0) = 1 - if a=x then 1 else 0 := by
      by_cases e : a = x <;> simp [e,Ne.symm]
    simp only [q,sum_sub_distrib]
    simp [hx]
  rw [arcs,sum_congr rfl t,sum_const,nsmul_eq_mul]

lemma arc_lower (P Q : Patch) (y : Pt) (hy : y ∈ Q) :
    4*((ringAt P y).card:ℝ) - 6 ≤ arcs (ringAt P y) (share Q) := by
  have g (x : Pt) (hx : x ∈ ringAt P y) (a : Pt) (ha : a ∈ ringAt P y)
      (e : x ≠ a) : share Q x a :=
    ⟨e,y,hy,(swap_sq x y).trans (mem_filter.mp hx).2,(swap_sq a y).trans (mem_filter.mp ha).2⟩
  refine le_trans ?_ (arcs_mono (ringAt P y) (fun x a => x ≠ a) (share Q) g)
  rw [every_arc]
  rcases (show (ringAt P y).card ≤ 2 ∨ 3 ≤ (ringAt P y).card by omega) with u|u
  · have : ((ringAt P y).card:ℝ) ≤ 2 := by exact_mod_cast u
    nlinarith
  · have : 3 ≤ ((ringAt P y).card:ℝ) := by exact_mod_cast u
    nlinarith

lemma unit_arc_lower (P : Patch) (hp : sep P) (y : Pt) :
    6*((ringAt P y).card:ℝ)-12 ≤ arcs (ringAt P y) (fun x a => sq x a = 1) := by
  by_cases e : (ringAt P y).card ≤ 2
  · have t : ((ringAt P y).card:ℝ) ≤ 2 := by exact_mod_cast e
    exact le_trans (show 6*((ringAt P y).card:ℝ)-12 ≤ 0 by linarith)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
  have h := at_most_three P hp y
  rw [count_in_ring] at h
  have n : (ringAt P y).card = 3 := by
    have : (ringAt P y).card ≤ 3 := by exact_mod_cast h
    omega
  have g (x : Pt) (hx : x ∈ ringAt P y) (a : Pt) (ha : a ∈ ringAt P y)
      (u : x ≠ a) : sq x a = 1 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (((ringAt P y).erase x).erase a).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨u.symm,ha⟩),card_erase_of_mem hx,n]; decide)
    obtain ⟨za,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨mx,qx⟩ := mem_filter.mp hx
    obtain ⟨ma,qa⟩ := mem_filter.mp ha
    obtain ⟨mz,qz⟩ := mem_filter.mp hz
    exact (equilateral (hp x mx a ma u) (hp x mx z mz zx.symm) (hp a ma z mz za.symm)
      ((swap_sq _ _).trans qx) ((swap_sq _ _).trans qa) ((swap_sq _ _).trans qz)).1
  refine le_trans ?_ (arcs_mono (ringAt P y) (fun x a => x ≠ a) (fun x a => sq x a = 1) g)
  rw [every_arc,n]; norm_num

lemma arcs_unique (P Q : Patch) (hp : sep P) (hq : sep Q)
    (G : Pt → Pt → Prop) [DecidableRel G] (ne : ∀ x a, G x a → x ≠ a) :
    (∑ y ∈ Q, arcs (ringAt P y) G) ≤ arcs P G := by
  let b := fun (x a y : Pt) =>
    if sq y x = 1/3 then if sq y a = 1/3 then if G x a then (1:ℝ) else 0 else 0 else 0
  have t (y : Pt) : arcs (ringAt P y) G = ∑ x ∈ P, ∑ a ∈ P, b x a y := by
    simp only [arcs,ringAt,sum_filter,b]
    apply sum_congr rfl
    intro x _
    by_cases c : sq y x = 1/3 <;> simp only [c,if_true,if_false,sum_const_zero]
  simp only [t]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  by_cases e : G x a
  · let R := Q.filter fun y => sq y x = 1/3 ∧ sq y a = 1/3
    have bound : R.card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨my,xy,ay⟩ := mem_filter.mp hy
      obtain ⟨mz,xz,az⟩ := mem_filter.mp hz
      by_contra h
      exact unique_center (hp x hx a ha (ne _ _ e)) ((swap_sq _ _).trans xy)
        ((swap_sq _ _).trans ay) ((swap_sq _ _).trans xz)
        ((swap_sq _ _).trans az) (hq y my z mz h)
    have f (y : Pt) : b x a y =
        if sq y x = 1/3 ∧ sq y a = 1/3 then (1:ℝ) else 0 := by
      unfold b; split_ifs <;> norm_num <;> tauto
    simp only [f,if_pos e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast bound
  · simp [b,e]

end
end PlanePair

namespace PlanePair
open Finset
open scoped Classical

lemma loss (p : ℕ) :
    ∃ m : ℕ, 12*p ≤ m^2+3 ∧ ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k := by
  have e : ∃ m : ℕ, 12*p ≤ m^2+3 := ⟨12*p,by nlinarith⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ h => Nat.find_min' e h⟩

theorem losses (P Q : Patch) (hp : sep P) (hq : sep Q) {r : ℕ}
    (hr : count P Q (1/3) = (r:ℝ)) :
    ∃ e m : ℕ, count P P 1 = 2*(e:ℝ) ∧
      12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
      e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧
      3*r ≤ 6*Q.card+e ∧ 2*r+m ≤ 3*P.card+3*Q.card := by
  obtain ⟨m,u,v⟩ := loss P.card
  obtain ⟨a,l,w,j⟩ := angular P hp (share Q) share_symm (fun h => h.1)
    (separated_rays P Q hp hq)
  obtain ⟨e,k,t,i⟩ := planar P hp
  refine ⟨e,m,t,u,v,by have := v _ i; omega,?_,?_,?_⟩
  · have b := cross_left P Q hq
    rw [hr] at b
    exact_mod_cast b
  · have d := (sum_le_sum (s := Q) fun y _ => unit_arc_lower P hp y).trans
      (arcs_unique P Q hp hq (fun x b => sq x b = 1) (by
        intro x b eq u; subst b; simp at eq))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,all_rings,hr] at d
    change _ ≤ count P P 1 at d
    have g : 3*(r:ℝ) ≤ 6*Q.card + e := by linarith only [d,t]
    exact_mod_cast g
  · have d := (sum_le_sum (s := Q) fun y hy => arc_lower P Q y hy).trans
      (arcs_unique P Q hp hq (share Q) (fun _ _ h => h.1))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,all_rings,hr] at d
    change arcs P (share Q) = _ at w
    have g : 2*(r:ℝ) ≤ (a:ℝ) + 3*Q.card := by linarith only [d,w]
    have g' : 2*r ≤ a + 3*Q.card := by exact_mod_cast g
    have z := v _ j
    omega

theorem caps (P Q : Patch) (hp : sep P) (hq : sep Q) :
    ∃ e r m n : ℕ, count P P 1 = 2*(e:ℝ) ∧ count P Q (1/3) = (r:ℝ) ∧
      12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
      12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
      e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
      3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
      2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card := by
  obtain ⟨r,hr⟩ := count_nat P Q
  obtain ⟨e,m,h,u,v,a,b,c,d⟩ := losses P Q hp hq hr
  obtain ⟨w,n,_,j,k,g,l,x,y⟩ := losses Q P hq hp ((count_symm _ _ _).trans hr)
  exact ⟨e,r,m,n,h,hr,u,v,j,k,a,b,l,c,by omega,d,by omega⟩

end PlanePair

end LayerAngles

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1.H3 := by
  exact LayerAngles.PlanePair.caps
