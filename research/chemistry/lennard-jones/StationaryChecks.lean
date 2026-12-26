import Std

/-!
Exact finite checks for the stationary Lennard-Jones half-space argument.
The analytic argument partitions depths into ten bins and bounds opposing
forces by two nonincreasing functions. This file verifies upward rounding,
all admissible sorted bin combinations and the resulting contradiction.
It does not formalize the physical or geometric part of the argument.
-/
namespace LJCut8

def D : Rat := 197/200
def U : Rat := 1003/1000
def P (d : Rat) := 2/d^12 - 1/d^6
def F (r : Rat) := (r^6 - 2)/r^13

theorem cutConstants :
    (6/13 : Rat)^6 * (7/26)^7 < (1/10)^6 ∧
    (5/4 : Rat)^6 > 26/7 ∧ U^6 < 2 ∧
    P D > 6/16 + 9/10 ∧ P U > 15/16 ∧
    U*(6/16 + 5/10) < 15/16 ∧ U*(5/16 + 6/10) < 15/16 ∧
    P (221/250) > 16/16 + (221/250)*64/10 ∧ U*9276/10000 < 15/16 := by
  decide +kernel

def b (i : Nat) := [498,400,319,256,207,169,140,116,98,83][i]?.getD 0
def t (j : Nat) :=
  [1000,1000,1000,906,644,427,280,185,124,84,59,41,30,22,16,12,9,7,6][j]?.getD 0

def u (i : Nat) : Rat := 1/(2*D^2*(1+(i:Rat)/9))^3
def B (i : Nat) := u i / 2 - (u i)^2
def T (j : Nat) : Rat :=
  let r := D*(1+(j:Rat)/9)
  if r < 5/4 then 1/10 else F r

set_option maxHeartbeats 2000000 in
theorem tables :
    (∀ i : Fin 10, u i.val ≤ 1/4 ∧ B i.val * 10000 ≤ (b i.val : Rat)) ∧
    (∀ j : Fin 19, T j.val * 10000 ≤ (t j.val : Rat)) := by
  decide +kernel

/-- All nondecreasing tuples with values from the lower bound k to 9. -/
def tuples : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, k => (List.range' k (10-k)).flatMap fun i =>
      (tuples n i).map (fun rest => i :: rest)

def viable (n : Nat) := (tuples n 0).filter fun a =>
  decide (9*(9+n) ≤ 15*(a.map (fun i => min 9 (i+1))).sum)

def cost (a b' : List Nat) : Nat :=
  (a.map b).sum + (b'.map b).sum + (a.map fun i => (b'.map fun j => t (i+j)).sum).sum

def verify (l r mx : Nat) :=
  let s := 6-l-r
  let base := 625*s + 1000*s*l
  (viable l).all fun a =>
    (viable r).all fun b' => decide (base + cost a b' ≤ mx)

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

theorem cases : (viable 2).length = 46 ∧ (viable 3).length = 209 ∧ (viable 4).length = 708 := by
  decide +kernel

theorem case22 : verify 2 2 8707 = true := by decide +kernel
theorem case23 : verify 2 3 8486 = true := by decide +kernel
theorem case24 : verify 2 4 8459 = true := by decide +kernel
theorem case33 : verify 3 3 9276 = true := by decide +kernel

end LJCut8
namespace LJCut8

/-- Exact numerical checks for the spherical cap estimate in three dimensions. -/
theorem capConstants :
    P (87/100) > 18/16 + (87/100)*81/10 ∧
    (11/10:Rat)^6 < 2 ∧ F (7/5) < 7/100 ∧
    4*(1-(951/1000:Rat)^2) < 385/1000 ∧
    (1-(951/1000:Rat))/(1+951/1000) ≥ 1/40 ∧
    18/16 + (881/1000)*(7/100*81+105/1000*9) < P (881/1000) := by
  decide +kernel

def corner (r s : Rat) := (r-s)^2 + (385/1000)*r*s

theorem corners :
    corner (11/10) (11/10) < (87/100:Rat)^2 ∧
    corner (11/10) (7/5) < (87/100:Rat)^2 ∧
    corner (7/5) (11/10) < (87/100:Rat)^2 ∧
    corner (7/5) (7/5) < (87/100:Rat)^2 := by decide +kernel

theorem capCount : ∀ k : Fin 19, 12*k.val ≤ k.val*(k.val-1)+42 := by decide +kernel

end LJCut8
