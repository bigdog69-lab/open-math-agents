import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Scalar estimates for the maximum Wiener index

The geometric hypotheses used for these inequalities are proved on paper.
This file contains the layer arithmetic, summation over the vertices, and
the infinite extension of the finite difference comparison. All variables
except indices are integers.
-/

namespace Wiener

open Finset

/-- Losing a predecessor to a collision costs at most one vertex per
unordered pair. Inputs record the incidence counts from Section 4. -/
theorem first_layers (p r s₃ s₄ b₃ b₄ e₃ : ℤ)
    (h₃ : 12 - 2 * p - b₃ ≤ s₃) (h₄ : 3 * s₃ - (12 - 2 * p) - 2 * e₃ - b₄ ≤ s₄)
    (hb : b₃ ≤ 3 - p) (hc : b₄ ≤ 3 - r + p) (he : e₃ ≤ r) :
    9 - p ≤ s₃ ∧ 12 - 2*p - r ≤ s₄ ∧ 31 - 3*p - r ≤ 10 + s₃ + s₄ := by
  omega

/-- The two possible deficits at radii 5 and 6, scaled by two. -/
theorem deficits (p r s₃ s₄ s₅ s₆ : ℤ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₄ : 31 - 3*p - r ≤ 10 + s₃ + s₄)
    (h₅ : 7 ≤ s₅) (h₆ : 7 ≤ s₆)
    (t₅ : 30 ≤ 10 + s₃ + s₄ → 8 ≤ s₅)
    (t₆ : 30 ≤ 10 + s₃ + s₄ + s₅ → 8 ≤ s₆) :
    2 * (max 0 (8 - s₅) + max 0 (8 - s₆)) ≤ 2*p + r := by
  omega

/-- Deficit calculation at a given eccentricity. The last six
contributions are shown separately to make their weights explicit. -/
theorem layer_bound (n e p r s₃ s₄ s₅ s₆ T : ℤ)
    (he : 13 ≤ e) (h₃ : 9 - p ≤ s₃) (h₄ : 12 - 2*p - r ≤ s₄)
    (h₅₆ : 2 * (max 0 (8 - s₅) + max 0 (8 - s₆)) ≤ 2*p + r)
    (h : T ≤ n*e - 4*e*(e+1) + 7*e + 5*(e-1) + 2*(e-2) +
       (8-s₃)*(e-3) + (8-s₄)*(e-4) + (8-s₅)*(e-5) + (8-s₆)*(e-6) +
       5*1 + 3*2 + 2*3 + 2*4 + 1*5 + 1*6) :
    2*T ≤ -8*e^2 + (2*n+10+8*p+3*r)*e + 92 - (32*p+13*r) := by
  have a := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ e-3 by omega)
  have b := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ e-4 by omega)
  have c := mul_le_mul_of_nonneg_right h₅₆ (show 0 ≤ e-5 by omega)
  have d := mul_le_mul_of_nonneg_right (le_max_right (0 : ℤ) (8-s₅)) (show 0 ≤ e-5 by omega)
  have f := mul_le_mul_of_nonneg_right (le_max_right (0 : ℤ) (8-s₆)) (show 0 ≤ e-6 by omega)
  have g := le_max_left (0 : ℤ) (8-s₆)
  linarith

def base (n : ℤ) : ℤ := 4*(n+5)^2+64*46

/-- Complete the square and linearize the pentagon losses. -/
theorem vertex (n e p r T : ℤ) (hn : 170 ≤ n)
    (hp : 0 ≤ p ∧ p ≤ 3) (hr : 0 ≤ r ∧ r ≤ 3)
    (ht : T ≤ 12*n-100 ∨
      2*T ≤ -8*e^2 + (2*n+10+8*p+3*r)*e + 92 - (32*p+13*r)) :
    64*T ≤ base n + (32*n-600)*p + (12*n-257)*r := by
  unfold base
  rcases ht with ht | ht
  · have a := mul_nonneg (show 0 ≤ 32*n-600 by omega) hp.1
    have b := mul_nonneg (show 0 ≤ 12*n-257 by omega) hr.1
    linarith [sq_nonneg (n-170)]
  · have a := mul_nonneg (show 0 ≤ 33-(8*p+3*r) by omega) (show 0 ≤ 8*p+3*r by omega)
    linarith [sq_nonneg (16*e-(2*n+10+8*p+3*r))]

theorem gap (n : ℤ) (hn : 170 ≤ n) :
    0 < n^3 - 150*n^2 - 2515*n - 128775 := by
  have h : 0 ≤ n-170 := by omega
  linarith [pow_nonneg h 3, pow_nonneg h 2]

/-- The sum of transmissions equals twice the Wiener index. -/
theorem away {α : Type} (V : Finset α) (n W : ℤ)
    (hn : 170 ≤ n) (card : (V.card : ℤ) = n) (P R T : α → ℤ)
    (hp : ∑ i ∈ V, P i = 60) (hr : ∑ i ∈ V, R i = 60)
    (hw : ∑ i ∈ V, T i = 2*W)
    (localBound : ∀ i ∈ V, 64*T i ≤ base n + (32*n-600)*P i + (12*n-257)*R i) :
    30*W < n^3 + 1175*n - 20100 := by
  have z := Finset.sum_le_sum localBound
  rw [← Finset.mul_sum, hw, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp, ← Finset.mul_sum, hr, Finset.sum_const, nsmul_eq_mul, card] at z
  unfold base at z
  linarith [gap n hn]
def step (f : ℕ → ℤ) (j : ℕ) := f (j+1) - f j

private theorem propagate {f : ℕ → ℤ} (h : 0 ≤ f 0)
    (hstep : ∀ i, 0 ≤ step f i) (j : ℕ) : 0 ≤ f j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have a := hstep j
    unfold step at a
    omega

/-- D is the deficit from the conjectured value, multiplied by 30.
Use index zero for the first point in the stable polynomial range. -/
def deficit (m n : ℤ) (W : ℕ → ℤ) (i : ℕ) :=
  (n + 2*m*(i : ℤ))^3 + 1175*(n+2*m*(i : ℤ)) - 20100 - 30*W i

theorem third (m n : ℤ) (W : ℕ → ℤ)
    (h : ∀ i, step (step (step W)) i = 2*(2*m)^2) (i : ℕ) :
    step (step (step (deficit m n W))) i = 48*m^2*(m-5) := by
  have e := h i
  unfold step deficit at *
  simp only [Nat.cast_add, Nat.cast_one]
  linear_combination -30*e

theorem extend (m n : ℤ) (hm : 5 ≤ m) (W : ℕ → ℤ)
    (h : ∀ i, step (step (step W)) i = 2*(2*m)^2)
    (a : 0 ≤ deficit m n W 0) (b : 0 ≤ step (deficit m n W) 0)
    (c : 0 ≤ step (step (deficit m n W)) 0) (j : ℕ) :
    0 ≤ deficit m n W j := by
  have t : ∀ i, 0 ≤ step (step (step (deficit m n W))) i := by
    intro i
    rw [third m n W h i]
    exact mul_nonneg (mul_nonneg (by decide) (sq_nonneg _)) (by omega)
  exact propagate a (propagate b (propagate c t)) j

#print axioms first_layers
#print axioms deficits
#print axioms layer_bound
#print axioms vertex
#print axioms gap
#print axioms away
#print axioms third
#print axioms extend

end Wiener
