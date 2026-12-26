import Nut8.Check

/-!
# Joining independent shards of the exhaustive check

A leaf represents a replayed subtree of any size. A split requires
a child for each allowed value of the current matrix digit. The
values 0 through 4 encode -2 through 2.
-/

namespace EightOrbits.Check

def nextI (i j : Nat) := if Nat.beq j 7 then Nat.add i 1 else i

def nextJ (i j : Nat) := if Nat.beq j 7 then Nat.add i 1 else Nat.add j 1

def nextCap (i j u c v : Nat) :=
  if Nat.beq j 7 then 2 else if fresh i j u then magnitude v else c

def Child (P : Nat → Nat → Nat → Nat → Nat → Prop) (i j b u c v : Nat) : Prop :=
  allowed i j b u c v = true →
    P (nextI i j) (nextJ i j) (putB b i j v) (putU u i j (magnitude v)) (nextCap i j u c v)

inductive Cover : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | replay {n i j b u c : Nat} (d : Nat) (h : scan n i j b u c d = 1) : Cover n i j b u c
  | join {n i j b u c : Nat}
      (h0 : Child (Cover n) i j b u c 0)
      (h1 : Child (Cover n) i j b u c 1)
      (h2 : Child (Cover n) i j b u c 2)
      (h3 : Child (Cover n) i j b u c 3)
      (h4 : Child (Cover n) i j b u c 4) : Cover (n+1) i j b u c

end EightOrbits.Check
