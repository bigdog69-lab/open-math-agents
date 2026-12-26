import Std

/-!
  Rational bounds and exhaustive sorted-box test for the nine-particle cut estimate.
  A normalized depth has bin min(31,floor(32*h)). The final bin is unbounded.
  All integer forces use units of 1/10000. The accompanying argument supplies
  the differentiation, geometry and conversion from depths to interval bounds.
-/

namespace LJCut9

structure Bounds where
  p : Nat
  cap : Nat
  b : List Nat
  t : List Nat
  c : List Nat

def first : Bounds where
  p := 11941
  cap := 990
  b := [526, 497, 470, 442, 416, 392, 368, 346, 326, 306, 288, 271, 256, 241, 228, 215, 203, 192, 182, 172, 163, 155, 147, 140, 133, 126, 120, 114, 109, 104, 99, 95]
  t := [990, 990, 990, 990, 990, 990, 990, 990, 990, 990, 969, 918, 851, 777, 704, 633, 566, 506, 450, 401, 357, 317, 282, 251, 224, 200, 178, 159, 143, 128, 115, 103, 93, 83, 75, 68, 61, 56, 51, 46, 42, 38, 35, 32, 29, 26, 24, 22, 20, 19, 17, 16, 15, 14, 13, 12, 11, 10, 9, 9, 8, 7, 7]
  c := [28, 56, 83, 111, 138, 166, 193, 221, 249, 276, 304, 331, 359, 386, 414, 442, 469, 497, 524, 552, 579, 607, 635, 662, 690, 717, 745, 772, 800, 827, 855, 883]

def second : Bounds where
  p := 9821
  cap := 1001
  b := [488, 459, 431, 405, 380, 356, 334, 313, 294, 276, 260, 244, 230, 216, 204, 192, 182, 172, 162, 154, 146, 138, 131, 124, 118, 112, 107, 102, 97, 93, 88, 84]
  t := [1001, 1001, 1001, 1001, 1001, 1001, 1001, 1001, 1001, 985, 936, 868, 793, 717, 643, 575, 512, 455, 404, 358, 318, 282, 251, 223, 198, 177, 158, 141, 126, 113, 101, 91, 82, 73, 66, 60, 54, 49, 44, 40, 37, 33, 30, 28, 25, 23, 21, 20, 18, 17, 15, 14, 13, 12, 11, 10, 9, 9, 8, 8, 7, 7, 6]
  c := [29, 57, 85, 113, 141, 170, 198, 226, 254, 282, 310, 339, 367, 395, 423, 451, 480, 508, 536, 564, 592, 620, 649, 677, 705, 733, 761, 790, 818, 846, 874, 902]

def P (x : Rat) := 2/x^12 - 1/x^6
def F (x : Rat) := (x^6-2)/x^13

theorem constants :
    (6/13 : Rat)^6 * (7/26)^7 < (1/10)^6 ∧
    (10/9 : Rat)^6 < 2 ∧ (5/4 : Rat)^6 > 26/7 ∧
    (1001/1000 : Rat)^6 < 2 ∧ P (97/100) > 7/16 + 12*(97/100)/10 := by
  decide +kernel

def u (D : Rat) (i : Nat) : Rat := 1 / (2 * D^2 * (1 + (i:Rat)/32))^3
def B (D : Rat) (i : Nat) : Rat := u D i / 2 - (u D i)^2
def T (D U : Rat) (j : Nat) : Rat :=
  let q := D*(1 + (j:Rat)/32)
  if q < 5/4 then U/10 else U*F q
def C (U : Rat) (j : Nat) : Rat := (9/100)*U^2*((j:Rat)+1)/32

def valid (v : Bounds) (D U : Rat) : Bool :=
  decide ((v.p:Rat) ≤ 10000 * P U ∧ 10000 * U/10 ≤ (v.cap:Rat) ∧
    v.b.length = 32 ∧ v.c.length = 32 ∧ v.t.length = 63 ∧
    (∀ i : Fin 32, u D i ≤ 1/4 ∧ 10000 * B D i ≤ ((v.b[i.val]?.getD 0 : Nat) : Rat) ∧
       10000 * C U i ≤ ((v.c[i.val]?.getD 0 : Nat) : Rat)) ∧
    (∀ i : Fin 63, 10000 * T D U i ≤ ((v.t[i.val]?.getD 0 : Nat) : Rat)))

set_option maxHeartbeats 40000000
set_option maxRecDepth 5000

theorem bothTables :
    valid first (97/100) (99/100) = true ∧
    valid second (99/100) (1001/1000) = true := by decide +kernel

abbrev Interval := Nat × Nat
abbrev Side := List Interval

/-- Move the first j shallow points across the cut. -/
def testCut (v : Bounds) (s : Nat) (a b : Side) (j : Nat) : Bool :=
  let shallow := a.take j
  let deep := a.drop j
  let deficit := 32 - (shallow.map fun i => i.2+1).sum
  let common := (b.map fun k => v.b[k.1]?.getD 0).sum + 625*s
  let extra := (deep.map fun i =>
    v.b[i.1]?.getD 0 + s*v.cap +
    (b.map fun k => v.t[i.1+k.1]?.getD 0).sum +
    (shallow.map fun k => if i.2 = 31 then v.cap else v.c[i.2-k.1]?.getD 0).sum).sum
  decide (32*(common+extra) < deficit*v.p)

def excluded (v : Bounds) (s : Nat) (a b : Side) : Bool :=
  (List.range (a.length+1)).any (testCut v s a b) ||
  (List.range (b.length+1)).any (testCut v s b a)

def widest : Side → Nat × Nat
  | [] => (0,0)
  | i :: xs =>
    let w := widest xs
    if i.2 - i.1 ≥ w.2 then (0,i.2-i.1) else (w.1+1,w.2)

def mid (a : Side) (i : Nat) : Nat :=
  let h := a[i]?.getD (0,0)
  (h.1+h.2)/2

def smaller (a : Side) (i m : Nat) : Side :=
  a.mapIdx fun k h => if k ≤ i then (h.1, min h.2 m) else h

def larger (a : Side) (i m : Nat) : Side :=
  a.mapIdx fun k h => if i ≤ k then (max h.1 (m+1), h.2) else h

/-- A split or depth exhaustion by itself never certifies a box. -/
def checked (v : Bounds) (s : Nat) : Nat → Side → Side → Bool
  | 0, _, _ => false
  | f+1, a, b =>
    if excluded v s a b then true else
    let x := widest a
    let y := widest b
    if x.2 = 0 ∧ y.2 = 0 then false
    else if x.2 ≥ y.2 then
      let m := mid a x.1
      checked v s f (smaller a x.1 m) b && checked v s f (larger a x.1 m) b
    else
      let m := mid b y.1
      checked v s f a (smaller b y.1 m) && checked v s f a (larger b y.1 m)

def full (n : Nat) : Side := List.replicate n (0,31)
def caseOf (v : Bounds) (l r : Nat) := checked v (7-l-r) 36 (full l) (full r)

theorem firstRow0 :
    caseOf first 0 0 = true ∧
    caseOf first 0 1 = true ∧
    caseOf first 0 2 = true ∧
    caseOf first 0 3 = true ∧
    caseOf first 0 4 = true ∧
    caseOf first 0 5 = true ∧
    caseOf first 0 6 = true ∧
    caseOf first 0 7 = true := by decide +kernel

theorem firstRow1 :
    caseOf first 1 1 = true ∧
    caseOf first 1 2 = true ∧
    caseOf first 1 3 = true ∧
    caseOf first 1 4 = true ∧
    caseOf first 1 5 = true ∧
    caseOf first 1 6 = true := by decide +kernel

theorem firstRow2 :
    caseOf first 2 2 = true ∧
    caseOf first 2 3 = true ∧
    caseOf first 2 4 = true ∧
    caseOf first 2 5 = true := by decide +kernel

theorem firstRow3 :
    caseOf first 3 3 = true ∧
    caseOf first 3 4 = true := by decide +kernel

theorem secondRow0 :
    caseOf second 0 0 = true ∧
    caseOf second 0 1 = true ∧
    caseOf second 0 2 = true ∧
    caseOf second 0 3 = true ∧
    caseOf second 0 4 = true ∧
    caseOf second 0 5 = true ∧
    caseOf second 0 6 = true ∧
    caseOf second 0 7 = true := by decide +kernel

theorem secondRow1 :
    caseOf second 1 1 = true ∧
    caseOf second 1 2 = true ∧
    caseOf second 1 3 = true ∧
    caseOf second 1 4 = true ∧
    caseOf second 1 5 = true ∧
    caseOf second 1 6 = true := by decide +kernel

theorem secondRow2 :
    caseOf second 2 2 = true ∧
    caseOf second 2 3 = true ∧
    caseOf second 2 4 = true ∧
    caseOf second 2 5 = true := by decide +kernel

theorem secondRow3 :
    caseOf second 3 3 = true ∧
    caseOf second 3 4 = true := by decide +kernel

def Sorted (x : Nat → Nat) : Prop := ∀ i j : Nat, i ≤ j → x i ≤ x j

def Fits (a : Side) (x : Nat → Nat) : Prop :=
  ∀ k, (h : k < a.length) → a[k].1 ≤ x k ∧ x k ≤ a[k].2

theorem splitFits {x : Nat → Nat} {a : Side} (hx : Sorted x) (ha : Fits a x)
    (i m : Nat) : Fits (smaller a i m) x ∨ Fits (larger a i m) x := by
  by_cases hm : x i ≤ m
  · left
    intro k hk
    have hk' : k < a.length := by simpa [smaller] using hk
    have hpair := ha k hk'
    simp only [smaller, List.getElem_mapIdx]
    split
    · rename_i h
      exact ⟨hpair.1, Nat.le_min.mpr ⟨hpair.2, Nat.le_trans (hx k i h) hm⟩⟩
    · exact hpair
  · right
    intro k hk
    have hk' : k < a.length := by simpa [larger] using hk
    have hpair := ha k hk'
    simp only [larger, List.getElem_mapIdx]
    split
    · rename_i h
      exact ⟨Nat.max_le.mpr ⟨hpair.1, Nat.le_trans (Nat.lt_of_not_le hm) (hx i k h)⟩, hpair.2⟩
    · exact hpair

def Grid (a : Side) : Prop :=
  ∀ k, (h : k < a.length) → a[k].2 ≤ 31

theorem gridSmaller {a : Side} (h : Grid a) (i m : Nat) : Grid (smaller a i m) := by
  intro k hk
  have q := h k (by simpa only [smaller,List.length_mapIdx] using hk)
  simp only [smaller,List.getElem_mapIdx]
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) q
  · exact q

theorem gridLarger {a : Side} (h : Grid a) (i m : Nat) : Grid (larger a i m) := by
  intro k hk
  have q := h k (by simpa only [larger,List.length_mapIdx] using hk)
  simp only [larger,List.getElem_mapIdx]
  split <;> exact q

theorem gridFull (l : Nat) : Grid (full l) := by
  intro k hk
  simp [full]

theorem covers {x y : Nat → Nat} {a b : Side} {f s : Nat} {v : Bounds}
    (hx : Sorted x) (hy : Sorted y) (ha : Fits a x) (hb : Fits b y)
    (ga : Grid a) (gb : Grid b) (h : checked v s f a b = true) :
    ∃ c d, c.length = a.length ∧ d.length = b.length ∧
      Fits c x ∧ Fits d y ∧ Grid c ∧ Grid d ∧ excluded v s c d = true := by
  induction f generalizing a b with
  | zero => simp [checked] at h
  | succ f ih =>
    rw [checked] at h
    split at h
    · exact ⟨a, b, rfl, rfl, ha, hb, ga, gb, by assumption⟩
    dsimp only at h
    split at h
    · contradiction
    split at h
    · have ho := Bool.and_eq_true_iff.mp h
      rcases splitFits hx ha (widest a).1 (mid a (widest a).1) with h₁ | h₂
      · simpa only [smaller, List.length_mapIdx] using ih h₁ hb (gridSmaller ga _ _) gb ho.1
      · simpa only [larger, List.length_mapIdx] using ih h₂ hb (gridLarger ga _ _) gb ho.2
    · have ho := Bool.and_eq_true_iff.mp h
      rcases splitFits hy hb (widest b).1 (mid b (widest b).1) with h₁ | h₂
      · simpa only [smaller, List.length_mapIdx] using ih ha h₁ ga (gridSmaller gb _ _) ho.1
      · simpa only [larger, List.length_mapIdx] using ih ha h₂ ga (gridLarger gb _ _) ho.2


theorem checkAll {v : Bounds} {l r : Nat} (hv : v = first ∨ v = second)
    (hlr : l ≤ r) (hn : l+r ≤ 7) : caseOf v l r = true := by
  match l with
  | 0 =>
    match r with
    | 0 => rcases hv with rfl | rfl
           · exact firstRow0.1
           · exact secondRow0.1
    | 1 => rcases hv with rfl | rfl
           · exact firstRow0.2.1
           · exact secondRow0.2.1
    | 2 => rcases hv with rfl | rfl
           · exact firstRow0.2.2.1
           · exact secondRow0.2.2.1
    | 3 => rcases hv with rfl | rfl
           · exact firstRow0.2.2.2.1
           · exact secondRow0.2.2.2.1
    | 4 => rcases hv with rfl | rfl
           · exact firstRow0.2.2.2.2.1
           · exact secondRow0.2.2.2.2.1
    | 5 => rcases hv with rfl | rfl
           · exact firstRow0.2.2.2.2.2.1
           · exact secondRow0.2.2.2.2.2.1
    | 6 => rcases hv with rfl | rfl
           · exact firstRow0.2.2.2.2.2.2.1
           · exact secondRow0.2.2.2.2.2.2.1
    | 7 => rcases hv with rfl | rfl
           · exact firstRow0.2.2.2.2.2.2.2
           · exact secondRow0.2.2.2.2.2.2.2
    | _+8 => omega
  | 1 =>
    match r with
    | 0 => omega
    | 1 => rcases hv with rfl | rfl
           · exact firstRow1.1
           · exact secondRow1.1
    | 2 => rcases hv with rfl | rfl
           · exact firstRow1.2.1
           · exact secondRow1.2.1
    | 3 => rcases hv with rfl | rfl
           · exact firstRow1.2.2.1
           · exact secondRow1.2.2.1
    | 4 => rcases hv with rfl | rfl
           · exact firstRow1.2.2.2.1
           · exact secondRow1.2.2.2.1
    | 5 => rcases hv with rfl | rfl
           · exact firstRow1.2.2.2.2.1
           · exact secondRow1.2.2.2.2.1
    | 6 => rcases hv with rfl | rfl
           · exact firstRow1.2.2.2.2.2
           · exact secondRow1.2.2.2.2.2
    | _+7 => omega
  | 2 =>
    match r with
    | 0 => omega
    | 1 => omega
    | 2 => rcases hv with rfl | rfl
           · exact firstRow2.1
           · exact secondRow2.1
    | 3 => rcases hv with rfl | rfl
           · exact firstRow2.2.1
           · exact secondRow2.2.1
    | 4 => rcases hv with rfl | rfl
           · exact firstRow2.2.2.1
           · exact secondRow2.2.2.1
    | 5 => rcases hv with rfl | rfl
           · exact firstRow2.2.2.2
           · exact secondRow2.2.2.2
    | _+6 => omega
  | 3 =>
    match r with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => rcases hv with rfl | rfl
           · exact firstRow3.1
           · exact secondRow3.1
    | 4 => rcases hv with rfl | rfl
           · exact firstRow3.2
           · exact secondRow3.2
    | _+5 => omega
  | _+4 => omega

theorem fitsFull {x : Nat → Nat} {l : Nat} (h : ∀ k, k < l → x k ≤ 31) :
    Fits (full l) x := by
  intro k hk
  have hk' : k < l := by simpa [full] using hk
  simpa [full] using h k hk'

/-- Every admissible sorted pair belongs to a box with a strict cut inequality. -/
theorem allProfiles {v : Bounds} {l r : Nat} {x y : Nat → Nat} (hv : v = first ∨ v = second)
    (hlr : l ≤ r) (hn : l+r ≤ 7) (hx : Sorted x) (hy : Sorted y)
    (h1 : ∀ k, k < l → x k ≤ 31) (h2 : ∀ k, k < r → y k ≤ 31) :
    ∃ a b, a.length = l ∧ b.length = r ∧ Fits a x ∧ Fits b y ∧ Grid a ∧ Grid b ∧
      excluded v (7-l-r) a b = true := by
  simpa only [full, List.length_replicate] using
    covers hx hy (fitsFull h1) (fitsFull h2) (gridFull l) (gridFull r) (checkAll hv hlr hn)

end LJCut9
