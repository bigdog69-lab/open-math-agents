import Std

/- Finite checks for the convexity deficit bounds.
The boundary is traversed counterclockwise. Its first edge has direction 0.
A positive turn adds 1 to the direction, and a negative one adds 5 modulo 6.
Each word under test has four entries. Include three more edges at each end.
This file verifies the finite obstructions and arithmetic. The graph argument,
counting interpretation, and transfer for the lower bound are in the paper. -/
namespace ConvexityDeficit
abbrev Point := Int × Int

def step (p : Point) (i : Nat) : Point :=
  match i % 6 with
  | 0 => (p.1+1,p.2)
  | 1 => (p.1,p.2+1)
  | 2 => (p.1-1,p.2+1)
  | 3 => (p.1-1,p.2)
  | 4 => (p.1,p.2-1)
  | _ => (p.1+1,p.2-1)

def digits := [1,2,3,4,5]
def choices := [1,5]

/-- Edge directions in one run. The next run begins with a right turn. -/
def directions : List Nat → Nat → List Nat
  | [], _ => []
  | n :: ns, a =>
    ((List.range n).map (fun j => a+j)) ++ directions ns (a+n+4)

def trace (p : Point) : List Nat → List Point
  | [] => []
  | i :: is => let q := step p i; q :: trace q is

def distinct : List Point → Bool
  | [] => true
  | p::ps => !(ps.contains p) && distinct ps

def short (p : Point) (d i j : Nat) : List Point :=
  trace p [d,d+i,d+i+j]

/-- The backward first edge leaves the initial degree-three vertex in
direction 4. At the far end the next direction is the sum of the four
digits less eight, computed modulo six. -/
def obstructed (a b c d : Nat) : Bool :=
  let n := a+b+c+d
  if n < 15 then true else
  let p : Point := (0,0)
  let core := p :: trace p (directions [a,b,c,d] 0)
  if distinct core then
    let q := core.getLastD p
    choices.all fun i => choices.all fun j =>
      choices.all fun k => choices.all fun l =>
        !distinct ((short p 4 i j) ++ core ++ (short q (n+4) k l))
  else true

def checkRow (a : Nat) : Bool :=
  digits.all fun b => digits.all fun c => digits.all fun d => obstructed a b c d

set_option maxHeartbeats 3000000 in
theorem first : checkRow 1 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem second : checkRow 2 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem third : checkRow 3 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem fourth : checkRow 4 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem fifth : checkRow 5 = true := by decide +kernel

theorem fourEntries : digits.all checkRow = true := by
  simp [digits,first,second,third,fourth,fifth]

/-- The supersolution for marked embedded trees, multiplied by a million. -/
def table := [[513642,171229,77935,34437],[171229,117936,51030,22670],
              [77935,51030,21712,9662],[34437,22670,9662,4299]]
def entry (i j : Nat) : Nat := ((table[i]?).getD [])[j]?.getD 0
def three := List.range 3
def four := List.range 4
def total := (table.map List.sum).sum
def scale : Nat := 1000000
def crosses (i j : Nat) : Nat :=
  (three.map (fun a => ((List.range (3-a)).map
    (fun b => entry i a * entry j b)).sum)).sum

theorem positiveRoot :
    50 * (50000 * scale^4 * (scale+total) + (scale+total)^5)
    < 233 * entry 0 0 * 50000 * scale^4 := by decide +kernel

theorem single :
    (three.all fun i => 50 * ((four.map (entry i)).sum) < 233 * entry (i+1) 0 &&
      entry (i+1) 0 == entry 0 (i+1)) = true := by decide +kernel

theorem double :
    (three.all fun i => three.all fun j =>
      50 * crosses i j < 233 * scale * entry (i+1) (j+1)) = true := by decide +kernel

theorem symmetric :
    (four.all fun i => four.all fun j => entry i j == entry j i) = true := by decide +kernel

theorem lowTail : 4 * 26^26 * 5^10 < 24^10 * 20^20 * 6^6 := by decide +kernel
theorem shortCodes : 5^6 * 5^10 < 24^10 := by decide +kernel
theorem highTail : 50000 * 233^400 < 240^400 := by decide +kernel

end ConvexityDeficit
#print axioms ConvexityDeficit.fourEntries
#print axioms ConvexityDeficit.positiveRoot
#print axioms ConvexityDeficit.single
#print axioms ConvexityDeficit.double
#print axioms ConvexityDeficit.lowTail
#print axioms ConvexityDeficit.highTail
