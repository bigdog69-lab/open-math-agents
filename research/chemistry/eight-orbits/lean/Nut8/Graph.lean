import Nut8.Line
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic symmetry of a nut graph

Write the eight cycles in cyclic coordinates. All translations act on the
kernel line by a common character with values in {1, -1}. The signed
quotient uses this character, without any choice of signs per row.
-/
namespace EightOrbits
open Finset SimpleGraph
noncomputable section
variable {m : ℕ} [NeZero m]

abbrev Vert (m : ℕ) := I × ZMod m

def Cyclic (G : SimpleGraph (Vert m)) : Prop :=
  ∀ (i j : I) (s t r : ZMod m), G.Adj (i,s) (j,t) ↔ G.Adj (i,s+r) (j,t+r)

def GraphNull (G : SimpleGraph (Vert m)) [DecidableRel G.Adj] (w : Vert m → ℝ) : Prop :=
  ∀ v, ∑ u ∈ G.neighborFinset v, w u = 0

variable (G : SimpleGraph (Vert m)) [DecidableRel G.Adj]

def shifts (i j : I) : Finset (ZMod m) := univ.filter fun r => G.Adj (i,0) (j,r)

theorem shifts_degree (i : I) :
    ∑ j, #(shifts G i j) = G.degree (i,0) := by
  have e : G.neighborFinset (i,0) = univ.filter (G.Adj (i,0)) := by ext; simp
  rw [← card_neighborFinset_eq_degree, e, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by rw [shifts, card_eq_sum_ones, sum_filter]

theorem split_row (h : Cyclic G) (w : Vert m → ℝ) (i : I) (t : ZMod m) :
    ∑ u ∈ G.neighborFinset (i,t), w u =
      ∑ j, ∑ r ∈ shifts G i j, w (j,r+t) := by
  have e : G.neighborFinset (i,t) = univ.filter (G.Adj (i,t)) := by ext; simp
  rw [e, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [shifts, sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun r => ?_
  have ht : G.Adj (i,0) (j,r) ↔ G.Adj (i,t) (j,r+t) := by
    simpa only [zero_add] using h i j 0 r t
  by_cases ha : G.Adj (i,t) (j,r+t) <;> simp [ht, ha]

theorem rotate_preserves (h : Cyclic G) (r : ZMod m)
    {w : Vert m → ℝ} (hw : GraphNull G w) :
    GraphNull G (fun v => w (v.1, v.2+r)) := by
  rintro ⟨i,t⟩
  rw [split_row G h]
  have e := hw (i,t+r)
  rw [split_row G h] at e
  simpa only [add_assoc] using e

theorem action_sign (h : Cyclic G) (w : Vert m → ℝ) (hw : ∀ v, w v ≠ 0)
    (h0 : GraphNull G w)
    (hu : ∀ y, GraphNull G y → ∃ c : ℝ, ∀ v, y v = c * w v)
    (r : ZMod m) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i t, w (i,t+r) = s * w (i,t) := by
  obtain ⟨c, hc⟩ := hu _ (rotate_preserves G h r h0)
  let f : ZMod m → ℝ := fun t => w (0,t) ^ 2
  have hp : 0 < ∑ t, f t :=
    sum_pos (fun t _ => sq_pos_of_ne_zero (hw (0,t))) univ_nonempty
  have he : c^2 * ∑ t, f t = ∑ t, f t := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun t => ?_
    have ht : w (0,t+r) = c * w (0,t) := hc (0,t)
    simp [f, ht, mul_pow]
  have hc2 : c^2 = (1:ℝ)^2 := mul_right_cancel₀ hp.ne' (by simpa only [one_pow, one_mul] using he)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2 with e|e
  · refine ⟨1, Or.inl rfl, fun i t => ?_⟩
    simpa only [Int.cast_one, e] using hc (i,t)
  · refine ⟨-1, Or.inr rfl, fun i t => ?_⟩
    simpa only [Int.cast_neg, Int.cast_one, e] using hc (i,t)

structure Character (s : ZMod m → ℤ) : Prop where
  sign : ∀ r, s r = 1 ∨ s r = -1
  zero : s 0 = 1
  add : ∀ r t, s (r+t) = s r * s t
  neg : ∀ r, s (-r) = s r

omit [NeZero m] in
theorem character_of_action (w : Vert m → ℝ) (hw : ∀ v, w v ≠ 0)
    (s : ZMod m → ℤ) (hs : ∀ r, s r = 1 ∨ s r = -1)
    (act : ∀ r i t, w (i,t+r) = s r * w (i,t)) : Character s := by
  have hv (r : ZMod m) : w (0,r) = s r * w (0,0) := by
    simpa only [zero_add] using act r 0 0
  have hz : s 0 = 1 := by
    have hr : (s 0 : ℝ) = 1 :=
      mul_right_cancel₀ (hw (0,0)) (by rw [one_mul]; exact (hv 0).symm)
    exact_mod_cast hr
  have ha (r t : ZMod m) : s (r+t) = s r * s t := by
    have hr : (s (r+t) : ℝ) = (s r : ℝ) * s t := by
      apply mul_right_cancel₀ (hw (0,0))
      rw [← hv (r+t), add_comm r t, act, hv t, mul_assoc]
    exact_mod_cast hr
  refine ⟨hs, hz, ha, fun r => ?_⟩
  have e := ha (-r) r
  rw [neg_add_cancel, hz] at e
  rcases hs r with h|h <;> rw [h] at e ⊢ <;> omega

def quot (s : ZMod m → ℤ) : Table := fun i j => ∑ r ∈ shifts G i j, s r

def extend (s : ZMod m → ℤ) (z : I → ℝ) (v : Vert m) : ℝ := s v.2 * z v.1

theorem shifts_rev (h : Cyclic G) (i j : I) (r : ZMod m) (hr : r ∈ shifts G i j) :
    -r ∈ shifts G j i := by
  have he : G.Adj (j,r) (i,0) := ((mem_filter.mp hr).2).symm
  apply mem_filter.mpr
  exact ⟨mem_univ _, by simpa using (h j i r 0 (-r)).mp he⟩

theorem quot_symm (h : Cyclic G) {s : ZMod m → ℤ} (hs : Character s) (i j : I) :
    quot G s i j = quot G s j i := by
  refine sum_bij (fun a _ => -a) (shifts_rev G h i j)
    (fun _ _ _ _ e => neg_injective e) (fun b hb => ?_) (fun a _ => (hs.neg a).symm)
  exact ⟨-b, shifts_rev G h j i b hb, neg_neg b⟩

theorem intertwine (h : Cyclic G) {s : ZMod m → ℤ} (hs : Character s)
    (z : I → ℝ) (i : I) (t : ZMod m) :
    ∑ u ∈ G.neighborFinset (i,t), extend s z u =
      s t * ∑ j, (quot G s i j : ℝ) * z j := by
  rw [split_row G h, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [quot, Int.cast_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [extend, hs.add, Int.cast_mul]
  ring

theorem line_quot (h : Cyclic G) (line : KernelLine (GraphNull G)) :
    ∃ s, Character s ∧ KernelLine (Null (quot G s)) := by
  obtain ⟨w, hw, h0, hu⟩ := line
  choose s hs act using action_sign G h w hw h0 hu
  have hS := character_of_action w hw s hs act
  let u := fun i : I => w (i,0)
  have he : extend s u = w := by
    funext v
    exact (show w v = s v.2 * w (v.1,0) by simpa using act v.2 v.1 0).symm
  refine ⟨s, hS, u, fun i => hw (i,0), ?_, ?_⟩
  · intro i
    have e := intertwine G h hS u i 0
    rw [he, h0, hS.zero, Int.cast_one, one_mul] at e
    exact e.symm
  · intro z hz
    have hg : GraphNull G (extend s z) := by
      rintro ⟨i,t⟩
      rw [intertwine G h hS, hz, mul_zero]
    obtain ⟨c,hc⟩ := hu _ hg
    exact ⟨c, fun i => by simpa [extend, hS.zero, u] using hc (i,0)⟩

/-- In a cyclic group the only possible nonzero self-inverse
residue has value m / 2. -/
theorem single_diag (h : Cyclic G) (s : ZMod m → ℤ) (i : I)
    (e : #(shifts G i i) = 1) :
    quot G s i i = s ((m / 2 : ℕ) : ZMod m) := by
  obtain ⟨r,hr⟩ := card_eq_one.mp e
  have hmem : r ∈ shifts G i i := by simp [hr]
  have hn : r ≠ 0 := by
    intro he
    subst r
    exact (G.loopless.irrefl (i,0)) (mem_filter.mp hmem).2
  have he : -r = r := by simpa [hr] using shifts_rev G h i i r hmem
  have : NeZero r := ⟨hn⟩
  have hv := ZMod.val_neg_of_ne_zero r
  rw [he] at hv
  have hlt := ZMod.val_lt r
  have hhalf : m / 2 = r.val := by omega
  rw [quot, hr, sum_singleton, hhalf, ZMod.natCast_zmod_val]

end
end EightOrbits
