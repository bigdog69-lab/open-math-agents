import StationaryChecks

/-!
Rational checks for the weighted spherical cap bound in three dimensions.
This file verifies the 43 by 43 table of rational upper bounds and numerical
estimates. The integral estimate and angle comparison are in WeightedCaps.md.
-/
namespace LJWeighted
open LJCut8

def K : Rat := 114/100
def dMin : Rat := 865/1000
def dTop : Rat := 881/1000

theorem constants :
    P dMin > 19/16 + dMin*9 ∧
    (112/100:Rat)^6 < 2 ∧ (155/100:Rat)^6 > 26/7 ∧
    F (155/100) < 4/100 ∧
    1-K/10 > (941/1000)^2 ∧
    (82/100:Rat)*(59/1000)/K > 4/100 ∧
    19/16+dTop*(9*(59/100)^2+90*(82/100)*(59/1000))/K < P dTop := by
  decide +kernel

def lo (i : Fin 43) : Rat := (112+(i.val:Rat))/100
def hi (i : Fin 43) : Rat := (113+(i.val:Rat))/100

def upper (i : Fin 43) : Rat :=
  if (hi i)^6 ≤ 26/7 then F (hi i)
  else if (lo i)^6 ≥ 26/7 then F (lo i)
  else 1/10

def estimate (i j : Fin 43) : Rat :=
  max ((lo i-hi j)^2) ((hi i-lo j)^2) + 2*K*(hi i)*(hi j)*(upper i+upper j)

set_option maxHeartbeats 8000000 in
theorem angularTable : ∀ i j : Fin 43, estimate i j < dMin^2 := by decide +kernel

end LJWeighted
