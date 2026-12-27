import Mathlib

/-! Exact polyhedral certificates for open and closed realizations of neural codes.
A geometry-free checker for integer rows is related to real membership by proof.
-/

open Set
namespace NeuralPoly

/-- The row x X + y Y + z Z ≤ b. Use z = 0 in the plane. -/
structure Row where
  x : ℤ
  y : ℤ
  z : ℤ
  b : ℤ
  deriving DecidableEq

/-- A row with a flag to distinguish a strict inequality. -/
structure Condition where
  r : Row
  strict : Bool

abbrev Point := ℝ × ℝ × ℝ

def Row.eval (r : Row) (p : Point) : ℝ :=
  r.x * p.1 + r.y * p.2.1 + r.z * p.2.2 - r.b

def Row.rev (r : Row) : Row := ⟨-r.x, -r.y, -r.z, -r.b⟩

def Row.addMul (r : Row) (k : ℕ) (s : Row) : Row :=
  ⟨r.x + k * s.x, r.y + k * s.y, r.z + k * s.z, r.b + k * s.b⟩

def Condition.holds (c : Condition) (p : Point) : Prop :=
  if c.strict then c.r.eval p < 0 else c.r.eval p ≤ 0

def Condition.opposite (c : Condition) : Condition := ⟨c.r.rev, !c.strict⟩

theorem Row.eval_rev (r : Row) (p : Point) : r.rev.eval p = -r.eval p := by
  simp [Row.eval, Row.rev]; ring

theorem Condition.flip (c : Condition) (p : Point) :
    (c.opposite.holds p ↔ ¬ c.holds p) := by
  cases c with
  | mk r s => cases s <;> simp [holds, opposite, Row.eval_rev]

theorem Row.eval_addMul (r s : Row) (k : ℕ) (p : Point) :
    (r.addMul k s).eval p = r.eval p + k * s.eval p := by
  simp [Row.eval, Row.addMul]; ring


/-- A linear combination with a zero right hand side is a contradiction
when some row with positive weight was strict. -/
def Condition.zero : Condition := ⟨⟨0,0,0,0⟩,false⟩

theorem Condition.zero_holds (p : Point) : zero.holds p := by
  simp [holds, zero, Row.eval]

def Condition.addMul (c : Condition) (k : ℕ) (d : Condition) : Condition :=
  ⟨c.r.addMul k d.r, c.strict || (k != 0 && d.strict)⟩

lemma Condition.weak {c : Condition} {p : Point} (h : c.holds p) : c.r.eval p ≤ 0 := by
  unfold holds at h
  split at h
  · exact h.le
  · exact h

theorem Condition.addMul_holds {c d : Condition} {p : Point}
    (hc : c.holds p) (hd : d.holds p) (k : ℕ) : (c.addMul k d).holds p := by
  have w := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) (weak hd)
  simp only [holds, addMul, Row.eval_addMul]
  split
  next h =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with h|⟨hk,h⟩
    · have h' : c.r.eval p < 0 := by simpa [holds,h] using hc
      exact add_neg_of_neg_of_nonpos h' w
    · have h' : d.r.eval p < 0 := by simpa [holds,h] using hd
      exact add_neg_of_nonpos_of_neg (weak hc)
        (mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero hk) h')
  exact add_nonpos (weak hc) w

def Condition.invalid (c : Condition) : Bool :=
  c.r.x == 0 && c.r.y == 0 && c.r.z == 0 &&
    (decide (c.r.b < 0) || (c.r.b == 0 && c.strict))

theorem Condition.invalid_false {c : Condition} {p : Point} (test : c.invalid)
    (h : c.holds p) : False := by
  simp [invalid] at test
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,hb⟩ := test
  rcases hb with hb|⟨hb,hs⟩
  · have hw := weak h
    simp [Row.eval,hx,hy,hz] at hw
    omega
  · simp [holds,Row.eval,hx,hy,hz,hb,hs] at h


abbrev Weighted := List (ℕ × ℕ)

def total (xs : List Condition) : Weighted → Condition
  | [] => .zero
  | (i,k) :: tail => (total xs tail).addMul k (xs[i]?.getD .zero)

def Satisfies (xs : List Condition) (p : Point) : Prop := ∀ c ∈ xs, c.holds p

theorem total_holds {xs : List Condition} {p : Point}
    (h : Satisfies xs p) (w : Weighted) : (total xs w).holds p := by
  induction w with
  | nil => exact Condition.zero_holds p
  | cons v tail ih =>
    obtain ⟨i,k⟩ := v
    simp only [total]
    apply Condition.addMul_holds ih
    cases h' : xs[i]? with
    | none => exact Condition.zero_holds p
    | some v => exact h v (List.mem_of_getElem? h')

/-- Depth-first encoding of a proof tree.
A split consumes a disjunction and places one copy of the goal per disjunct on the stack.
It is sound to leave the disjunction available for reuse. -/
inductive Op
  | close (w : Weighted)
  | split (i : ℕ)

abbrev Choices := List (List Condition)
abbrev Stack := List (List Condition)

def EachHit (opts : Choices) (p : Point) : Prop :=
  ∀ v ∈ opts, ∃ c ∈ v, c.holds p

def test (opts : Choices) : List Op → Stack → Bool
  | [], stack => stack.isEmpty
  | _ :: _, [] => false
  | .close w :: ops, a :: stack =>
     (total a w).invalid && test opts ops stack
  | .split i :: ops, a :: stack =>
     match opts[i]? with
     | none => false
     | some v => test opts ops (v.map (fun c => c :: a) ++ stack)

theorem test_sound {opts : Choices} {p : Point} (hp : EachHit opts p) (ops : List Op)
    {stack : Stack} (acc : test opts ops stack) :
    ∀ a ∈ stack, ¬ Satisfies a p := by
  induction ops generalizing stack with
  | nil => cases stack <;> simp_all only [test, List.isEmpty_nil, List.isEmpty_cons,
      Bool.false_eq_true, List.not_mem_nil, false_implies, implies_true]
  | cons op ops ih =>
    cases stack with
    | nil => simp
    | cons a stack =>
      cases op with
      | close w =>
        simp only [test, Bool.and_eq_true] at acc
        intro x hx h
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Condition.invalid_false acc.1 (total_holds h w)
        · exact ih acc.2 x hmem h
      | split i =>
        simp only [test] at acc
        split at acc
        · contradiction
        next v hv =>
          obtain ⟨c,hc,hcp⟩ := hp v (List.mem_of_getElem? hv)
          intro x hx h
          rcases List.mem_cons.mp hx with he | hx
          · subst x
            apply ih acc (c :: a) (List.mem_append_left _ (List.mem_map_of_mem hc))
            intro d hd
            rcases List.mem_cons.mp hd with rfl|hd
            · exact hcp
            exact h d hd
          exact ih acc x (List.mem_append_right _ hx) h


abbrev Drawing := List (List Row)

def group (D : Drawing) (s : Bool) (i : ℕ) : List Condition :=
  (D[i]?.getD []).map fun r => ⟨r,s⟩

def hasMask (D : Drawing) (s : Bool) (m : ℕ) (p : Point) : Prop :=
  ∀ i, i < 6 → (Satisfies (group D s i) p ↔ m.testBit i = true)

def required (D : Drawing) (s : Bool) (m : ℕ) : List Condition :=
  (List.range 6).flatMap fun i => if m.testBit i then group D s i else []

def choices (D : Drawing) (s : Bool) (m : ℕ) : Choices :=
  ((List.range 6).filter fun i => !m.testBit i).map fun i =>
    (group D s i).map Condition.opposite

theorem hasMask.required {D : Drawing} {s : Bool} {m : ℕ} {p : Point}
    (hm : hasMask D s m p) : Satisfies (NeuralPoly.required D s m) p := by
  intro c hc
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hc
  split at h
  next e => exact (hm i (List.mem_range.mp hi)).mpr e _ h
  simp at h

theorem hasMask.hit {D : Drawing} {s : Bool} {m : ℕ} {p : Point}
    (hm : hasMask D s m p) : EachHit (choices D s m) p := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨ih,hs⟩ := List.mem_filter.mp hi
  have hn : ¬ Satisfies (group D s i) p := by
    rw [hm i (List.mem_range.mp ih)]
    simpa using hs
  unfold Satisfies at hn
  push Not at hn
  obtain ⟨c,hc,hcp⟩ := hn
  exact ⟨c.opposite,List.mem_map_of_mem hc,(Condition.flip c p).mpr hcp⟩

def excluded (D : Drawing) (s : Bool) (m : ℕ) (ops : List Op) : Bool :=
  test (choices D s m) ops [required D s m]

theorem excluded_sound {D : Drawing} {s : Bool} {m : ℕ} {ops : List Op}
    (pass : excluded D s m ops) (p : Point) : ¬ hasMask D s m p :=
  fun h => test_sound h.hit ops pass _ (by simp) h.required

structure Witness where
  x : ℤ
  y : ℤ
  z : ℤ
  denom : ℕ

noncomputable def Witness.pt (w : Witness) : Point :=
  (w.x / (w.denom : ℝ), w.y / (w.denom : ℝ), w.z / (w.denom : ℝ))

def Witness.sum (w : Witness) (r : Row) : ℤ :=
  r.x*w.x + r.y*w.y + r.z*w.z - r.b*w.denom

theorem Witness.sum_eq (w : Witness) (hw : 0 < w.denom) (r : Row) :
    (w.sum r : ℝ) = r.eval w.pt * w.denom := by
  have hp : (w.denom:ℝ) ≠ 0 := by positivity
  simp only [sum,Row.eval,pt]
  push_cast
  field_simp

def Witness.check (w : Witness) (c : Condition) : Bool :=
  if c.strict then decide (w.sum c.r < 0) else decide (w.sum c.r ≤ 0)

theorem Witness.check_iff (w : Witness) (hw : 0 < w.denom) (c : Condition) :
    w.check c ↔ c.holds w.pt := by
  have hp : (0:ℝ) < w.denom := by positivity
  unfold check Condition.holds
  split
  · rw [decide_eq_true_eq, ← mul_lt_mul_iff_left₀ hp, zero_mul, ← w.sum_eq hw]
    norm_cast
  · rw [decide_eq_true_eq, ← mul_le_mul_iff_left₀ hp, zero_mul, ← w.sum_eq hw]
    norm_cast


/-- On the plane the last coordinate is fixed to zero. -/
def feasible (flat : Bool) (D : Drawing) (s : Bool) (m : ℕ) : Prop :=
  ∃ p : Point, (flat = true → p.2.2 = 0) ∧ hasMask D s m p

def witnessTest (flat : Bool) (D : Drawing) (s : Bool) (m : ℕ) (w : Witness) : Bool :=
  decide (0 < w.denom) && (!flat || w.z == 0) &&
    (List.range 6).all fun i => ((group D s i).all w.check == m.testBit i)

theorem witness_sound {flat s : Bool} {D : Drawing} {m : ℕ} {w : Witness}
    (h : witnessTest flat D s m w) : feasible flat D s m := by
  simp only [witnessTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨hw,hz⟩,hall⟩ := h
  refine ⟨w.pt,?_,?_⟩
  · intro hf
    simp [hf] at hz
    simp [Witness.pt,hz]
  · intro i hi
    rw [← hall i hi, List.all_eq_true]
    simp only [Satisfies, Witness.check_iff w hw]

inductive Evidence
  | yes (w : Witness)
  | no (ops : List Op)

def maskTest (flat : Bool) (D : Drawing) (s : Bool) (C : List ℕ) (m : ℕ) :
    Evidence → Bool
  | .yes w => C.contains m && witnessTest flat D s m w
  | .no ops => !(C.contains m) && excluded D s m ops

theorem maskTest_sound {flat s : Bool} {D : Drawing} {m : ℕ} {C : List ℕ}
    {e : Evidence} (h : maskTest flat D s C m e) : m ∈ C ↔ feasible flat D s m := by
  cases e with
  | yes w =>
    simp [maskTest] at h
    exact iff_of_true h.1 (witness_sound h.2)
  | no ops =>
    simp [maskTest] at h
    exact iff_of_false h.1 (fun ⟨p,_,hp⟩ => excluded_sound h.2 p hp)

/-- Consecutive mask numbers starting at the given index. -/
def checkFrom (flat : Bool) (D : Drawing) (s : Bool) (C : List ℕ) : ℕ → List Evidence → Bool
  | i, [] => i == 64
  | i, e :: rest => maskTest flat D s C i e && checkFrom flat D s C (i+1) rest

theorem checkFrom_sound {flat s : Bool} {D : Drawing} {C : List ℕ}
    (i : ℕ) (es : List Evidence) (h : checkFrom flat D s C i es) :
    ∀ m, i ≤ m → m < 64 → (m ∈ C ↔ feasible flat D s m) := by
  induction es generalizing i with
  | nil =>
    simp only [checkFrom, beq_iff_eq] at h
    intro m hi hm
    omega
  | cons e es ih =>
    rw [checkFrom, Bool.and_eq_true] at h
    intro m hi hm
    rcases hi.eq_or_lt with rfl | lt
    · exact maskTest_sound h.1
    exact ih _ h.2 m lt hm

def Exact (flat : Bool) (D : Drawing) (s : Bool) (C : List ℕ) : Prop :=
  ∀ m, m < 64 → (m ∈ C ↔ feasible flat D s m)

theorem certified {flat s : Bool} {D : Drawing} {C : List ℕ} (es : List Evidence)
    (h : checkFrom flat D s C 0 es) : Exact flat D s C :=
  fun m => checkFrom_sound _ _ h m (Nat.zero_le _)

end NeuralPoly
