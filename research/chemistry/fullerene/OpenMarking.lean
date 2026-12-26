import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A cubic graph has a two-level zero mode exactly when it has an open marking

The analytic hypothesis permits both signs at every vertex. The graph is
finite and simple. Connectedness, planarity and nullity one are not needed.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-/

namespace OpenMarking
open SimpleGraph Matrix Finset

def bounded (x : ℝ) : Prop := 1 ≤ |x| ∧ |x| ≤ 2

lemma row {x y z : ℝ} (a : bounded x) (b : bounded y) (c : bounded z)
    (h : x + (y + z) = 0) :
    (|x| = 2 ∧ |y| = 1 ∧ |z| = 1) ∨
    (|x| = 1 ∧ |y| = 2 ∧ |z| = 1) ∨
    (|x| = 1 ∧ |y| = 1 ∧ |z| = 2) := by
  unfold bounded at a b c
  rcases abs_cases x with a' | a' <;>
    rcases abs_cases y with b' | b' <;>
    rcases abs_cases z with c' | c'
  · exfalso; linarith
  · right; right; constructor; · linarith
    constructor <;> linarith
  · right; left; constructor; · linarith
    constructor <;> linarith
  · left; constructor; · linarith
    constructor <;> linarith
  · left; constructor; · linarith
    constructor <;> linarith
  · right; left; constructor; · linarith
    constructor <;> linarith
  · right; right; constructor; · linarith
    constructor <;> linarith
  · exfalso; linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def OpenCode (D : Finset V) : Prop :=
  ∀ v, #((G.neighborFinset v).filter (· ∈ D)) = 1

lemma extract (cubic : ∀ v, G.degree v = 3) {f : V → ℝ}
    (b : ∀ x, bounded (f x)) (k : G.adjMatrix ℝ *ᵥ f = 0) :
    OpenCode G (univ.filter fun v => |f v| = 2) := by
  intro v
  obtain ⟨x,y,z,hxy,hxz,hyz,nb⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree v).trans (cubic v))
  have h := congrFun k v
  rw [G.adjMatrix_mulVec_apply, nb, sum_insert (by simp [hxy,hxz]),
      sum_insert (by simp [hyz]),sum_singleton] at h
  rw [nb, show ({z} : Finset V) = insert z ∅ by rfl]
  rcases row (b x) (b y) (b z) h with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ <;>
    simp only [Finset.filter_insert, Finset.filter_empty] <;> norm_num [p,q,r]

noncomputable def value (D : Finset V) (x : V) : ℝ :=
  1 - 3 * (if x ∈ D then 1 else 0)

lemma realize (cubic : ∀ v, G.degree v = 3) {D : Finset V} (h : OpenCode G D) :
    G.adjMatrix ℝ *ᵥ value D = 0 := by
  funext v
  rw [G.adjMatrix_mulVec_apply]
  unfold value
  rw [sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, h v, sum_const,
    G.card_neighborFinset_eq_degree, cubic v]
  norm_num

theorem equivalence (cubic : ∀ v, G.degree v = 3) :
    (∃ f : V → ℝ, (∀ x, bounded (f x)) ∧ G.adjMatrix ℝ *ᵥ f = 0) ↔
    ∃ D : Finset V, OpenCode G D := by
  constructor
  · rintro ⟨f,b,k⟩
    exact ⟨_, extract G cubic b k⟩
  · rintro ⟨D,h⟩
    refine ⟨value D, ?_, realize G cubic h⟩
    intro x
    unfold bounded value
    split <;> norm_num

theorem size_identity (cubic : ∀ v, G.degree v = 3) {D : Finset V}
    (h : OpenCode G D) : Fintype.card V = D.card * 3 := by
  have r (v : V) : ((G.neighborFinset v).filter (· ∈ D)) =
      D.filter (G.Adj v) := by
    ext x
    simp [and_comm]
  have s (x : V) : (∑ v : V, if G.Adj v x then 1 else 0) = 3 := by
    have e : univ.filter (fun v => G.Adj v x) = G.neighborFinset x := by
      ext v
      simp [adj_comm]
    rw [Finset.sum_boole, e, G.card_neighborFinset_eq_degree, cubic x]
    rfl
  calc
    Fintype.card V = ∑ _ : V, (1 : ℕ) := by simp
    _ = ∑ v : V, ∑ x ∈ D, if G.Adj v x then 1 else 0 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_boole, ← r, h v]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      simp [s]

end OpenMarking
