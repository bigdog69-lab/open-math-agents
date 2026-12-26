import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases

/-!
# Exact matching cost for four pentagon triples
Each triple has one central site and two outer sites.
The geometric construction supplies equally cheap disjoint cross pairs.
This file proves the matching formula given the resulting distance hypotheses.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-/

namespace FourTriples

abbrev Site := Fin 4 × Fin 3
abbrev Edge := Site × Site
abbrev Metric := Site → Site → ℕ

def ends : List Edge → List Site
  | [] => []
  | (x, y) :: ms => x :: y :: ends ms

def witness : List Edge :=
  [((0, 1), (1, 1)), ((2, 1), (3, 1)), ((0, 0), (0, 2)),
   ((1, 0), (1, 2)), ((2, 0), (2, 2)), ((3, 0), (3, 2))]

def Perfect (ms : List Edge) : Prop :=
  (ends ms).Perm (ends witness) ∧ ∀ e ∈ ms, e.1 ≠ e.2

theorem covers (v : Site) : v ∈ ends witness := by
  obtain ⟨a,b⟩ := v
  fin_cases a <;> fin_cases b <;> decide

theorem unique_sites : (ends witness).Nodup := by decide

def weight (v : Site) : ℕ := if v.2 = 0 then 0 else 1
def atTrip (i : Fin 4) (v : Site) : ℕ := if v.1 = i then 1 else 0
def tally (f : Site → ℕ) (ms : List Edge) := ((ends ms).map f).sum

def pairsCost (c : Metric) : List Edge → ℕ
  | [] => 0
  | (x,y) :: ms => c x y + pairsCost c ms

def cross (x y : Site) : ℕ := if x.1 = y.1 then 0 else 1
def exitCount (i : Fin 4) (x y : Site) : ℕ :=
  if x.1 = y.1 then 0 else atTrip i x + atTrip i y
def stayCount (i : Fin 4) (x y : Site) : ℕ :=
  if x.1 = y.1 then atTrip i x else 0

lemma total {ms : List Edge} (h : Perfect ms) (f : Site → ℕ) :
    tally f ms = tally f witness := (h.1.map f).sum_eq

lemma total_here (i : Fin 4) : tally (atTrip i) witness = 3 := by
  fin_cases i <;> decide

lemma visits (i : Fin 4) (ms : List Edge) :
    tally (atTrip i) ms =
      pairsCost (exitCount i) ms + 2 * pairsCost (stayCount i) ms := by
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    change atTrip i x + (atTrip i y + tally (atTrip i) ms) = _
    simp only [ih, pairsCost]
    by_cases h : x.1 = y.1
    · have he : atTrip i x = atTrip i y := by simp only [atTrip, h]
      simp only [exitCount, stayCount, if_pos h, he]
      omega
    · simp only [exitCount, stayCount, if_neg h]
      omega

lemma leaves {ms : List Edge} (h : Perfect ms) (i : Fin 4) :
    1 ≤ pairsCost (exitCount i) ms := by
  have e := visits i ms
  rw [total h, total_here] at e
  omega

lemma exits (ms : List Edge) :
    pairsCost (exitCount 0) ms + pairsCost (exitCount 1) ms +
    pairsCost (exitCount 2) ms + pairsCost (exitCount 3) ms = 2 * pairsCost cross ms := by
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    have he : exitCount 0 x y + exitCount 1 x y + exitCount 2 x y +
        exitCount 3 x y = 2 * cross x y := by
      unfold exitCount cross atTrip
      generalize x.1 = u
      generalize y.1 = v
      fin_cases u <;> fin_cases v <;> decide
    simp only [pairsCost]
    omega

lemma two_exits {ms : List Edge} (h : Perfect ms) : 2 ≤ pairsCost cross ms := by
  have e := exits ms
  have a := leaves h 0
  have b := leaves h 1
  have c := leaves h 2
  have d := leaves h 3
  omega

/-- Fixed order of the two disjoint cheapest cross pairs is a choice of labels. -/
structure Data (c : Metric) (d : ℕ) : Prop where
  pos : 1 ≤ d
  apart : ∀ x y, x ≠ y → 1 ≤ c x y
  tri : ∀ x y z, c x z ≤ c x y + c y z
  spoke : ∀ x y, x.1 = y.1 → x ≠ y → (x.2 = 0 ∨ y.2 = 0) → c x y = 1
  gap : ∀ x y, x.1 = y.1 → x ≠ y → x.2 ≠ 0 → y.2 ≠ 0 → 2 ≤ c x y
  far : ∀ x y, x.1 ≠ y.1 → x.2 ≠ 0 → y.2 ≠ 0 → d ≤ c x y
  near01 : c (0, 1) (1, 1) = d
  near23 : c (2, 1) (3, 1) = d

variable {c : Metric} {d : ℕ}

def outer (x : Site) : Site := (x.1, if x.2 = 0 then 1 else x.2)

lemma outer_ne (x : Site) : (outer x).2 ≠ 0 := by
  simp only [outer]
  split <;> simp_all

lemma detour (h : Data c d) (x y : Site) :
    c (outer x) y + weight x ≤ c x y + 1 ∧ c y (outer x) + weight x ≤ c y x + 1 := by
  by_cases a : x.2 = 0
  · have e : x ≠ outer x := fun e => (outer_ne x) (by rw [← e]; exact a)
    have r := h.spoke x (outer x) rfl e (.inl a)
    have s := h.spoke (outer x) x rfl e.symm (.inr a)
    have u := h.tri (outer x) x y
    have v := h.tri y x (outer x)
    simp only [weight, if_pos a]
    omega
  · have e : outer x = x := by simp [outer, a]
    simp [e, weight, a]

lemma edge_bound (h : Data c d) (hd : 2 ≤ d) {x y : Site} (ne : x ≠ y) :
    weight x + weight y + (d-2)*cross x y ≤ c x y := by
  have hp := h.apart x y ne
  by_cases eq : x.1 = y.1
  · simp only [cross, if_pos eq, Nat.mul_zero, weight]
    have hg := h.gap x y eq ne
    split <;> split <;> omega
  · have h1 := (detour h x (outer y)).1
    have h2 := (detour h y x).2
    have h3 := h.far (outer x) (outer y) eq (outer_ne x) (outer_ne y)
    simp only [cross, if_neg eq, Nat.mul_one]
    omega

lemma price (h : Data c d) (hd : 2 ≤ d) {ms : List Edge}
    (ne : ∀ e ∈ ms, e.1 ≠ e.2) :
    tally weight ms + (d-2) * pairsCost cross ms ≤ pairsCost c ms := by
  induction ms with
  | nil => simp [pairsCost,tally,ends]
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    have he := edge_bound h hd (ne (x,y) (by simp))
    have hi := ih (fun e he => ne e (List.mem_cons_of_mem _ he))
    change weight x + (weight y + tally weight ms) + _ ≤ _
    simp only [pairsCost, Nat.mul_add] at *
    omega

lemma six_cost (h : Data c d) {ms : List Edge} (ne : ∀ e ∈ ms, e.1 ≠ e.2) :
    (ends ms).length ≤ 2 * pairsCost c ms := by
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    have he : 1 ≤ c x y := h.apart x y (ne (x,y) (by simp))
    have hi := ih (fun e he => ne e (List.mem_cons_of_mem _ he))
    simp only [pairsCost, ends, List.length_cons]
    omega

theorem lower (h : Data c d) {ms : List Edge} (hm : Perfect ms) :
    4 + 2*d ≤ pairsCost c ms := by
  by_cases hd : 2 ≤ d
  · have p := price h hd hm.2
    rw [total hm, show tally weight witness = 8 by decide] at p
    have hq := Nat.mul_le_mul_left (d-2) (two_exits hm)
    omega
  · have s := six_cost h hm.2
    rw [hm.1.length_eq, show (ends witness).length = 12 by rfl] at s
    omega

lemma optimal (h : Data c d) : pairsCost c witness = 4 + 2*d := by
  have t (i : Fin 4) : c (i,0) (i,2) = 1 :=
    h.spoke _ _ rfl (by simp) (.inl rfl)
  simp only [witness, pairsCost, h.near01, h.near23, t]
  omega

theorem matching_formula (h : Data c d) :
    IsLeast {z | ∃ ms, Perfect ms ∧ pairsCost c ms = z} (4 + 2*d) := by
  refine ⟨⟨witness, ?_, optimal h⟩, ?_⟩
  · exact ⟨List.Perm.refl _, by simp [witness]⟩
  · rintro z ⟨ms, hm, rfl⟩
    exact lower h hm

end FourTriples
