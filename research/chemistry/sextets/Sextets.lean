import Init

/-!
The 19-hexagon counterexample to Klavžar, Salem and Taranenko, Conjecture 4.1.
The graph and all matchings are built from integers. See paper.pdf for the
embedding and for the proof covering the entire infinite family.
-/

namespace FixedSextets

set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

abbrev Point := Int × Int
abbrev Bond := Point × Point

def H : List Point :=
  [
    (-2, -2), (-2, 0), (-2, 1),
    (-1, -2), (-1, -1), (-1, 0),
    (-1, 1), (-1, 2), (0, -3),
    (0, -1), (0, 0), (0, 1),
    (0, 2), (1, -2), (1, -1),
    (1, 0), (1, 1), (2, -2),
    (2, -1)]

def P : List Point :=
  [
    (-2, -2), (-1, -2), (-1, 0),
    (0, -3), (0, 0), (0, 1),
    (1, -1)]

def S : List Point :=
  [
    (-2, -2), (-1, 0), (0, -3),
    (0, 1), (1, -1)]

-- This order also proves uniqueness by successively forcing pairs.
def first : List Bond :=
  [
    ((-6, -8), (-7, -7)), ((-7, -5), (-6, -4)), ((-5, -7), (-5, -5)),
    ((-4, -10), (-3, -11)), ((-4, -8), (-3, -7)), ((-4, -4), (-3, -5)),
    ((-4, -2), (-5, -1)), ((-5, 1), (-4, 2)), ((-4, 4), (-3, 5)),
    ((-2, -10), (-2, -8)), ((-2, -4), (-1, -5)), ((-2, -2), (-3, -1)),
    ((-3, 1), (-2, 2)), ((-2, 4), (-1, 5)), ((-1, -7), (0, -8)),
    ((-1, -1), (-1, 1)), ((-1, 7), (0, 8)), ((0, -4), (1, -5)),
    ((0, -2), (1, -1)), ((0, 2), (1, 1)), ((0, 4), (1, 5)),
    ((1, -7), (2, -8)), ((1, 7), (2, 8)), ((2, -4), (2, -2)),
    ((2, 2), (2, 4)), ((3, -7), (3, -5)), ((3, 7), (3, 5)),
    ((4, -4), (4, -2)), ((3, -1), (3, 1)), ((4, 2), (4, 4))]

def second : List Bond :=
  [
    ((-7, -7), (-6, -8)), ((-7, -5), (-6, -4)), ((-5, -7), (-5, -5)),
    ((-5, -1), (-5, 1)), ((-4, -10), (-3, -11)), ((-4, -8), (-3, -7)),
    ((-4, -4), (-4, -2)), ((-4, 2), (-4, 4)), ((-3, -5), (-2, -4)),
    ((-3, -1), (-2, -2)), ((-3, 1), (-2, 2)), ((-3, 5), (-2, 4)),
    ((-2, -10), (-2, -8)), ((-1, -7), (-1, -5)), ((-1, -1), (-1, 1)),
    ((-1, 5), (-1, 7)), ((0, -8), (1, -7)), ((0, -4), (1, -5)),
    ((0, -2), (1, -1)), ((0, 2), (1, 1)), ((0, 4), (1, 5)),
    ((0, 8), (1, 7)), ((2, -8), (3, -7)), ((2, -4), (2, -2)),
    ((2, 2), (2, 4)), ((2, 8), (3, 7)), ((3, -5), (4, -4)),
    ((3, -1), (4, -2)), ((3, 1), (4, 2)), ((3, 5), (4, 4))]

def witness : Point := (-4, -4)

-- Integer plane coordinates are scaled by (√3/2, 1/2).
def corners (f : Point) : List Point :=
  let x := 2*f.1 + f.2
  let y := 3*f.2
  [(x+1,y+1), (x,y+2), (x-1,y+1), (x-1,y-1), (x,y-2), (x+1,y-1)]

def sides (f : Point) : List Bond :=
  let v := corners f
  v.zip (v.drop 1 ++ v.take 1)

def neighbors (a : Point) : List Point :=
  (H.flatMap sides).filterMap fun e =>
    if e.1 == a then some e.2 else if e.2 == a then some e.1 else none

def V := H.flatMap corners
def after := V.filter fun v => !((S.flatMap corners).contains v)

def mate : List Bond → Point → Point
  | [], v => v
  | (a,b)::tl, v =>
    if v == a then b else if v == b then a else mate tl v

abbrev M := mate first
abbrev N := mate second

-- Perfect matchings on any induced vertex set. Duplicates in V do not matter.
def Perfect (vs : List Point) (m : Point → Point) : Prop :=
  ∀ v ∈ vs, m v ∈ vs ∧ m v ∈ neighbors v ∧ m (m v) = v

def isPerfect (vs : List Point) (m : Point → Point) : Bool :=
  vs.all (fun v => vs.contains (m v) && (neighbors v).contains (m v) && m (m v) == v)

theorem of_check {vs m} (ok : isPerfect vs m = true) : Perfect vs m := by
  intro v hv
  obtain ⟨hab, hc⟩ := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok v hv))
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
  exact ⟨List.contains_iff_mem.mp ha, List.contains_iff_mem.mp hb, beq_iff_eq.mp hc⟩

-- An alternating face has all six vertices paired within the face.
def alt (m : Point → Point) (f : Point) : Bool :=
  (corners f).all fun x => (corners f).contains (m x)

def respects (m : Point → Point) : Prop := ∀ f ∈ P, alt m f = true

-- A matched pair cannot be split by any face in P.
def allowed (a : Point) : List Point :=
  (neighbors a).filter fun b =>
    P.all fun f => (corners f).contains a == (corners f).contains b

theorem in_allowed {m : Point → Point} (perf : Perfect V m)
    (pres : respects m) (a : Point) (ha : a ∈ V) : m a ∈ allowed a := by
  have hm := perf a ha
  refine List.mem_filter.mpr ⟨hm.2.1, List.all_eq_true.mpr ?_⟩
  intro f hf
  have inside := List.all_eq_true.mp (pres f hf)
  refine beq_iff_eq.mpr (Bool.eq_iff_iff.mpr ⟨?_, ?_⟩)
  · intro h
    exact inside a (List.contains_iff_mem.mp h)
  · intro h
    have back := inside (m a) (List.contains_iff_mem.mp h)
    rw [hm.2.2] at back
    exact back

def peel (old : List Point) : List Bond → Bool
  | [] => true
  | (a,b)::rest =>
    (V.contains a && !(old.contains a)) &&
    ((allowed a).all fun v => old.contains v || v == b) &&
    peel (a::b::old) rest

theorem force {m : Point → Point} (perf : Perfect V m) (pres : respects m)
    (old : List Point) (closed : ∀ x ∈ old, m x ∈ old)
    (L : List Bond) (ok : peel old L = true) :
    ∀ e ∈ L, m e.1 = e.2 ∧ m e.2 = e.1 := by
  induction L generalizing old with
  | nil =>
    intro e he
    exact False.elim (List.not_mem_nil he)
  | cons e tail ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨hab,hnext⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
    obtain ⟨hv,hn⟩ := Bool.and_eq_true_iff.mp ha
    have hv' := List.contains_iff_mem.mp hv
    have hit : m a = b := by
      have h := List.all_eq_true.mp hb _ (in_allowed perf pres a hv')
      rcases Bool.or_eq_true_iff.mp h with bad | good
      · have h' := closed (m a) (List.contains_iff_mem.mp bad)
        rw [(perf a hv').2.2] at h'
        rw [List.contains_iff_mem.mpr h'] at hn
        contradiction
      · exact beq_iff_eq.mp good
    have back : m b = a := by
      have h := (perf a hv').2.2
      rw [hit] at h
      exact h
    have enlarged : ∀ x ∈ a::b::old, m x ∈ a::b::old := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hit]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [back]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (closed _ hx))
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hh
    · exact ⟨hit, back⟩
    · exact ih _ enlarged hnext _ hh

-- Make the relation between the list of forced pairs and the function M explicit.
def lookupChecked : Bool :=
  V.all fun x =>
    first.any fun e => (x == e.1 && M x == e.2) || (x == e.2 && M x == e.1)

theorem prescribed_unique {m : Point → Point} (perf : Perfect V m) (pres : respects m) :
    ∀ x ∈ V, m x = M x := by
  have ok : peel [] first = true := by decide +kernel
  have lookup : lookupChecked = true := by decide +kernel
  have pairs := force perf pres [] (fun _ h => False.elim (List.not_mem_nil h)) first ok
  intro x hx
  obtain ⟨e,he,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp lookup x hx)
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rw [beq_iff_eq.mp h₂, beq_iff_eq.mp h₁]
    exact (pairs _ he).1
  · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rw [beq_iff_eq.mp h₂, beq_iff_eq.mp h₁]
    exact (pairs _ he).2

theorem identified : H.filter (alt M) = P := by decide +kernel

theorem maximal (m : Point → Point) (perf : Perfect V m) (pres : respects m) :
    ∀ f ∈ H, alt m f = true → f ∈ P := by
  intro f hf ha
  rw [← identified]
  refine List.mem_filter.mpr ⟨hf, List.all_eq_true.mpr ?_⟩
  intro x hx
  have h := List.all_eq_true.mp ha x hx
  rw [prescribed_unique perf pres x (List.mem_flatMap.mpr ⟨f,hf,hx⟩)] at h
  exact h

-- Use the order inherited from P to represent arbitrary subsets without repeats.
def choices : List Point → List (List Point)
  | [] => [[]]
  | h::t => choices t ++ (choices t).map (h :: ·)

theorem listed {A B : List Point} (s : A.Sublist B) : A ∈ choices B := by
  induction s with
  | slnil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons _ _ ih =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def good (L : List Point) : Bool := decide (L.flatMap corners).Nodup

theorem optimum (T : List Point) (sub : T.Sublist P) (disj : (T.flatMap corners).Nodup) :
    T.length < 5 ∨ T = S := by
  have chk : (choices P).all (fun l => (!good l || decide (l.length < 5)) || l == S) = true := by
    decide +kernel
  have h := List.all_eq_true.mp chk _ (listed sub)
  rcases Bool.or_eq_true_iff.mp h with left | right
  · rcases Bool.or_eq_true_iff.mp left with h | h
    · have g : good T = true := decide_eq_true disj
      rw [g] at h
      contradiction
    · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr (beq_iff_eq.mp right)

theorem counterexample :
    H.length = 19 ∧ H.Nodup ∧
    Perfect V M ∧ H.filter (alt M) = P ∧
    (∀ m, Perfect V m → respects m → ∀ f ∈ H, alt m f = true → f ∈ P) ∧
    S.Sublist P ∧ (S.flatMap corners).Nodup ∧ S.length = 5 ∧
    (∀ T : List Point, T.Sublist P → (T.flatMap corners).Nodup → T.length < 5 ∨ T = S) ∧
    Perfect after M ∧ Perfect after N ∧ witness ∈ after ∧ M witness ≠ N witness := by
  refine ⟨by decide +kernel, by decide +kernel, of_check ?_, identified, maximal,
    ?_, ?_, rfl, optimum, of_check ?_, of_check ?_, ?_, ?_⟩ <;> decide +kernel

end FixedSextets
