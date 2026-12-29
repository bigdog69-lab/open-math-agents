import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# A reversible bimolecular system with infinitely many positive equilibria in one class

We specify elementary complexes by a type which only allows molecularity zero,
one or two. Each entry of the network stands for two opposite arrows. The proof
evaluates the mass-action sums from those entries. No prior ODE is assumed.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6).
-/

noncomputable section
namespace QuadraticContinuum

abbrev Species := Fin 6
abbrev State := Species → ℝ

def unit (i : Species) : State := fun j => if i = j then 1 else 0

inductive Complex where
  | empty
  | one (i : Species)
  | two (i j : Species)
  deriving DecidableEq

open Complex

def count : Complex → State
  | empty => 0
  | one i => unit i
  | two i j => unit i + unit j

def activity (x : State) : Complex → ℝ
  | empty => 1
  | one i => x i
  | two i j => x i * x j

structure Pair where
  left : Complex
  right : Complex
  kf : ℕ
  kr : ℕ
  deriving DecidableEq

def network : List Pair :=
  [⟨one 0, two 0 0, 6, 1⟩, ⟨one 1, two 1 1, 6, 1⟩,
   ⟨one 2, two 2 2, 6, 1⟩, ⟨one 3, two 3 3, 6, 1⟩,
   ⟨one 4, two 4 4, 6, 1⟩, ⟨one 5, two 5 5, 6, 1⟩,
   ⟨two 0 0, two 1 1, 1, 1⟩, ⟨two 1 1, two 2 2, 1, 1⟩,
   ⟨two 2 2, two 3 3, 1, 1⟩, ⟨two 3 3, two 4 4, 1, 1⟩,
   ⟨two 4 4, two 5 5, 1, 1⟩, ⟨two 5 5, two 0 0, 1, 1⟩,
   ⟨empty, two 0 3, 1, 7⟩, ⟨empty, two 1 4, 1, 7⟩, ⟨empty, two 2 5, 1, 7⟩]

def jump (r : Pair) : State := count r.right - count r.left

def rate (x : State) (r : Pair) : ℝ :=
  r.kf * activity x r.left - r.kr * activity x r.right

def field (x : State) : State := fun i =>
  (network.map fun r => rate x r * jump r i).sum

def space : Submodule ℝ State :=
  Submodule.span ℝ (jump '' {r | r ∈ network})

def steadyInClass (p : State) : Set State :=
  {x | (∀ i, 0 < x i) ∧ x - p ∈ space ∧ field x = 0}

theorem positive_rates : ∀ r ∈ network, r.kf > 0 ∧ r.kr > 0 := by decide

theorem distinct_complexes : ∀ r ∈ network, r.left ≠ r.right := by decide

theorem unit_mem (i : Species) : unit i ∈ space := by
  apply Submodule.subset_span
  refine ⟨⟨one i, two i i, 6, 1⟩, ?_, ?_⟩
  · change (⟨one i, two i i, 6, 1⟩ : Pair) ∈ network
    fin_cases i <;> decide
  · simp [jump, count]

theorem full_space (x : State) : x ∈ space := by
  have total : (∑ i, x i • unit i) = x := by
    funext j
    simp [unit]
  rw [← total]
  exact Submodule.sum_mem space fun i _ => space.smul_mem _ (unit_mem i)

def plane (u v : ℝ) : State :=
  ![1 + u, 1 + v, 1 + (v-u), 1-u, 1-v, 1 + (u-v)]

set_option maxHeartbeats 2000000 in
theorem on_plane (u v : ℝ) :
    field (plane u v) = fun _ => 4*(u^2-u*v+v^2) - 1 := by
  funext i
  fin_cases i <;>
    simp (config := { decide := true }) [field, network, rate, activity, jump, count, unit, plane,
      Matrix.cons_val] <;> norm_num <;> ring

def den (t : ℝ) := 2*(t^2-t+1)
def U (t : ℝ) := (t^2 - 1) / den t
def V (t : ℝ) := (t^2 - 2*t) / den t
def curve (t : ℝ) := plane (U t) (V t)

theorem den_pos (t : ℝ) : 0 < den t := by
  unfold den
  nlinarith [sq_nonneg (2*t-1)]

theorem ellipse (t : ℝ) : 4*((U t)^2-U t*V t+(V t)^2) = 1 := by
  have h := (den_pos t).ne'
  unfold U V
  field_simp
  unfold den
  ring

theorem pos_one {u v : ℝ} (h : 4*(u^2-u*v+v^2) = 1) : 0 < 1 + u := by
  nlinarith [sq_nonneg (u-2*v), sq_nonneg (1+u)]

theorem positive (t : ℝ) (i : Species) : 0 < curve t i := by
  let u := U t
  let v := V t
  have h : 4*(u^2-u*v+v^2) = 1 := ellipse t
  change 0 < plane u v i
  fin_cases i
  · exact pos_one h
  · exact pos_one (v := u) (u := v) (by linarith)
  · exact pos_one (u := v-u) (v := v) (by linarith)
  · exact pos_one (u := -u) (v := -v) (by linarith)
  · exact pos_one (u := -v) (v := -u) (by linarith)
  · exact pos_one (u := u-v) (v := u) (by linarith)

theorem velocity_zero (t : ℝ) : field (curve t) = 0 := by
  rw [curve, on_plane, ellipse, sub_self]
  rfl

theorem slope (t : ℝ) : V t = t * (U t - 1/2) := by
  have h := (den_pos t).ne'
  unfold U V
  field_simp
  unfold den
  ring

theorem endpoint (t : ℝ) (h : U t = 1/2) : t = 2 := by
  have h₀ := (den_pos t).ne'
  unfold U at h
  field_simp at h
  unfold den at h
  linarith

theorem injective_curve : Function.Injective curve := by
  intro s t h
  have hu : U s = U t := add_left_cancel (congrFun h 0 : 1 + U s = 1 + U t)
  have hv : V s = V t := add_left_cancel (congrFun h 1 : 1 + V s = 1 + V t)
  by_cases ht : U t = 1/2
  · exact (endpoint s (hu.trans ht)).trans (endpoint t ht).symm
  · rw [slope, slope, hu] at hv
    exact mul_right_cancel₀ (sub_ne_zero.mpr ht) hv

theorem infinitely_many :
    ∃ p : State, (∀ i, 0 < p i) ∧ (steadyInClass p).Infinite := by
  refine ⟨curve 0, positive 0, (Set.infinite_range_of_injective injective_curve).mono ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨positive t, full_space _, velocity_zero t⟩

end QuadraticContinuum
end
