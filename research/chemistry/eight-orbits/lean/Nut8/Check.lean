import Init

/-!
# Exact arithmetic and finite search

This executable part uses only Init. The other modules prove the
semantics of every check. All words are natural numbers of unbounded
size. The functions below use fixed widths within these words.

Matrix digits are B[i,j]+2 in 3 bits. Vector digits are y[j]+256 in
9 bits. The two expressions compared in "miss" differ by the row of
B applied to y. We accept a rejection certificate in either case.

* Exactly one row misses zero.
* All rows give zero, but y is nonzero and vanishes somewhere.
-/
namespace EightOrbits.Check

def plus8 (f : Nat → Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (f 0) (f 1)) (Nat.add (f 2) (f 3)))
    (Nat.add (Nat.add (f 4) (f 5)) (Nat.add (f 6) (f 7)))

def getV (d j : Nat) : Nat :=
  Nat.land (Nat.shiftRight d (Nat.mul 9 j)) 511

def getB (b i j : Nat) : Nat :=
  Nat.land (Nat.shiftRight b (Nat.mul 3 (Nat.add (Nat.mul 8 i) j))) 7

def miss (b d i : Nat) : Nat :=
  let r := getB b i
  let y := getV d
  let a := Nat.add (plus8 (fun j => Nat.mul (r j) (y j))) 4096
  let c := Nat.add (Nat.mul 256 (plus8 r)) (Nat.mul 2 (plus8 y))
  if Nat.beq a c then 0 else 1

def valid (b d : Nat) : Bool :=
  let n := plus8 (miss b d)
  if Nat.beq n 1 then true else
    if Nat.beq n 0 then
      let z := plus8 (fun j => if Nat.beq (getV d j) 256 then 1 else 0)
      Nat.ble 1 z && Nat.ble z 7
    else false

/-- Used absolute row sums are 2-bit digits. -/
def used (u i : Nat) : Nat := Nat.land (Nat.shiftRight u (Nat.mul 2 i)) 3

def addU (u i w : Nat) : Nat := Nat.add u (Nat.shiftLeft w (Nat.mul 2 i))

def putU (u i j w : Nat) : Nat :=
  let p := addU u i w
  if Nat.beq i j then p else addU p j w

def addB (b i j v : Nat) : Nat :=
  Nat.add b (Nat.shiftLeft v (Nat.mul 3 (Nat.add (Nat.mul 8 i) j)))

def putB (b i j v : Nat) : Nat :=
  let p := addB b i j v
  if Nat.beq i j then p else addB p j i v

def magnitude (v : Nat) : Nat := Nat.add (Nat.sub v 2) (Nat.sub 2 v)

def fresh (i j u : Nat) : Bool :=
  (!Nat.beq i j) && Nat.beq (used u j) 0

def allowed (i j b u cap v : Nat) : Bool :=
  let w := magnitude v
  let a := Nat.add (used u i) w
  Nat.ble a 3 && Nat.ble (Nat.add (used u j) w) 3 &&
    (if Nat.beq j 7 then Nat.beq a 3 else true) &&
    (if Nat.beq i j then
       (!Nat.beq v 1) &&
       (if Nat.beq i 0 then true else
        (!Nat.beq (used u i) 0) && Nat.ble w (magnitude (getB b 0 0)))
     else if Nat.beq (used u j) 0 then
       Nat.ble 2 v && Nat.ble w cap
     else true)

def advance (fn : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (i j b u cap v d : Nat) : Nat :=
  if allowed i j b u cap v then
    let w := magnitude v
    let c := putB b i j v
    let r := putU u i j w
    if Nat.beq j 7 then
      let k := Nat.add i 1
      fn k k c r 2 d
    else
      fn i (Nat.add j 1) c r (if fresh i j u then w else cap) d
  else d

/-- Process exactly one digit per level, in the upper triangle.
In depth-first order each leaf consumes 72 bits. The result 0 signals
failure. A successful replay must finish at the sentinel 1. -/
def scan : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, b, _, _, d => if valid b d then Nat.shiftRight d 72 else 0
  | n+1, i, j, b, u, cap, d =>
    let step := advance (scan n) i j b u cap
    step 0 (step 1 (step 4 (step 3 (step 2 d))))

end EightOrbits.Check
