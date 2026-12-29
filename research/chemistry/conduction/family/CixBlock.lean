import CixProof.Invertible

/-!
# The signed inverse on a block of 18 vertices

There are nine X vertices followed by nine Y vertices. In the closed
complement, X_i misses Y_i and Y_(i+1) in the graph, and Y_i misses
Y_(i±4). All subscripts are taken modulo nine. We verify the finite
identities in the Lean kernel, then use them for every number of blocks.
-/
namespace CixFamily
open Finset
abbrev Slot := Fin 18

def sign (i : ℕ) : ℤ := if i < 9 then -1 else 1

def hole (i j : ℕ) : ℤ :=
  if i = j then 1
  else if i < 9 then
    if j < 9 then 0 else if (j+9-i)%9 ≤ 1 then 1 else 0
  else if j < 9 then
    if (i+9-j)%9 ≤ 1 then 1 else 0
  else if (j+18-i)%9 = 4 ∨ (j+18-i)%9 = 5 then 1 else 0

def u (d : ℕ) : ℤ :=
  if d%9 = 0 ∨ d%9 = 4 ∨ d%9 = 5 then 1
  else if d%9 = 1 ∨ d%9 = 8 then 0 else -1

def kernel (i j : ℕ) : ℤ :=
  let d := j+18-i
  if i < 9 then
    if j < 9 then
      (if i = j then 1 else 0) + 2*u d + u (d+8) + u (d+1)
    else -(u d + u (d+8))
  else if j < 9 then -(u (i+18-j) + u (i+26-j)) else u d

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

lemma total_eq (f : ℕ → ℤ) (l : ℕ) :
    ∑ i : Fin l, f i.val = total f l := by
  rw [Fin.sum_univ_eq_sum_range]
  induction l with
  | zero => simp [total]
  | succ l ih => rw [sum_range_succ, ih, total]

set_option maxHeartbeats 12000000 in
theorem shape : ∀ i j : Slot,
    hole i.val j.val = hole j.val i.val ∧
    (hole i.val j.val = 0 ∨ hole i.val j.val = 1) ∧
    (i ≠ j → ((sign i.val * sign j.val - kernel i.val j.val ≠ 0) ↔
        hole i.val j.val = 0)) := by decide +kernel

theorem signed : ∀ i : Slot, sign i.val ≠ 0 ∧ hole i.val i.val = 1 ∧
    total (fun j => hole i.val j * sign j) 18 = 1 ∧
    total (fun j => kernel j i.val) 18 = sign i.val := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem blockProduct : ∀ i j : Slot,
    total (fun k => hole i.val k * kernel k j.val) 18 =
    (if i = j then 1 else 0) := by decide +kernel

end CixFamily
