import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases

/-!
# Perfect matching costs on three regular Klein four-orbits

The twelve sites have the form (group element, orbit). The group acts
by simultaneous translation on the first coordinate. Normalize origins
so the cheapest B-C and C-A edges each join equal group labels.
No triangle inequality or bounds on the magnitude of the costs are used.
Written by @bigdog69-lab with OpenAI Codex (GPT-6).
-/

/- Elementary counting for the four odd triples, adapted from our FourTriples.lean. -/
namespace KleinSites

abbrev Site := Fin 4 × Fin 3
abbrev Edge := Site × Site
abbrev Metric := Site → Site → ℕ

def ends : List Edge → List Site
  | [] => []
  | (x, y) :: ms => x :: y :: ends ms

def witness : List Edge :=
  [((0, 1), (1, 1)), ((2, 1), (3, 1)), ((0, 0), (0, 2)),
   ((1, 0), (1, 2)), ((2, 0), (2, 2)), ((3, 0), (3, 2))]

def Perfect (ms : List Edge) : Prop :=
  (ends ms).Perm (ends witness) ∧ ∀ e ∈ ms, e.1 ≠ e.2

def atTrip (i : Fin 4) (v : Site) : ℕ := if v.1 = i then 1 else 0
def tally (f : Site → ℕ) (ms : List Edge) := ((ends ms).map f).sum

def pairsCost (c : Metric) : List Edge → ℕ
  | [] => 0
  | (x,y) :: ms => c x y + pairsCost c ms

def cross (x y : Site) : ℕ := if x.1 = y.1 then 0 else 1
def exitCount (i : Fin 4) (x y : Site) : ℕ :=
  if x.1 = y.1 then 0 else atTrip i x + atTrip i y
def stayCount (i : Fin 4) (x y : Site) : ℕ :=
  if x.1 = y.1 then atTrip i x else 0

lemma total {ms : List Edge} (h : Perfect ms) (f : Site → ℕ) :
    tally f ms = tally f witness := (h.1.map f).sum_eq

lemma total_here (i : Fin 4) : tally (atTrip i) witness = 3 := by
  fin_cases i <;> decide

lemma visits (i : Fin 4) (ms : List Edge) :
    tally (atTrip i) ms =
      pairsCost (exitCount i) ms + 2 * pairsCost (stayCount i) ms := by
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    change atTrip i x + (atTrip i y + tally (atTrip i) ms) = _
    simp only [ih, pairsCost]
    by_cases h : x.1 = y.1
    · have he : atTrip i x = atTrip i y := by simp only [atTrip, h]
      simp only [exitCount, stayCount, if_pos h, he]
      omega
    · simp only [exitCount, stayCount, if_neg h]
      omega

lemma leaves {ms : List Edge} (h : Perfect ms) (i : Fin 4) :
    1 ≤ pairsCost (exitCount i) ms := by
  have e := visits i ms
  rw [total h, total_here] at e
  omega

lemma exits (ms : List Edge) :
    pairsCost (exitCount 0) ms + pairsCost (exitCount 1) ms +
    pairsCost (exitCount 2) ms + pairsCost (exitCount 3) ms = 2 * pairsCost cross ms := by
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    have he : exitCount 0 x y + exitCount 1 x y + exitCount 2 x y +
        exitCount 3 x y = 2 * cross x y := by
      unfold exitCount cross atTrip
      generalize x.1 = u
      generalize y.1 = v
      fin_cases u <;> fin_cases v <;> decide
    simp only [pairsCost]
    omega

lemma two_exits {ms : List Edge} (h : Perfect ms) : 2 ≤ pairsCost cross ms := by
  have e := exits ms
  have a := leaves h 0
  have b := leaves h 1
  have c := leaves h 2
  have d := leaves h 3
  omega

end KleinSites

namespace Klein
open KleinSites

abbrev Color := Fin 4
abbrev Orbit := Fin 3
abbrev Row := Color → ℕ

def shift (x y : Color) : Color :=
  ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

@[simp] theorem shift_cancel : ∀ u v : Color, shift u (shift u v) = v := by decide
@[simp] theorem shift_zero : ∀ v : Color, shift 0 v = v := by decide
@[simp] theorem shift_self : ∀ v : Color, shift v v = 0 := by decide
theorem shift_ne : ∀ u v : Color, u ≠ v → shift u v ≠ 0 := by decide
theorem shift_comm : ∀ u v : Color, shift u v = shift v u := by decide

structure Table where
  a : Row
  b : Row
  c : Row
  p : Row
  q : Row
  r : Row

def which (w : Table) : Orbit → Orbit → Row
  | 0, 0 => w.a
  | 1, 1 => w.b
  | 2, 2 => w.c
  | 1, 2 | 2, 1 => w.p
  | 2, 0 | 0, 2 => w.q
  | _, _ => w.r

def price (w : Table) (x y : Site) := which w x.2 y.2 (shift x.1 y.1)
def away (f : Row) := min (f 1) (min (f 2) (f 3))
def best (f : Row) := min (f 0) (away f)

theorem away_le (f : Row) (i : Color) (hi : i ≠ 0) : away f ≤ f i := by
  unfold away
  fin_cases i <;> simp at hi ⊢

theorem away_hit (f : Row) : ∃ i : Color, i ≠ 0 ∧ f i = away f := by
  by_cases h : f 1 ≤ min (f 2) (f 3)
  · exact ⟨1, by decide, (min_eq_left h).symm⟩
  · unfold away
    rw [min_eq_right (le_of_not_ge h)]
    by_cases q : f 2 ≤ f 3
    · exact ⟨2, by decide, (min_eq_left q).symm⟩
    · exact ⟨3, by decide, (min_eq_right (le_of_not_ge q)).symm⟩

theorem best_hit (f : Row) : ∃ i : Color, f i = best f := by
  unfold best
  by_cases h : f 0 ≤ away f
  · exact ⟨0, (min_eq_left h).symm⟩
  obtain ⟨i, _, hi⟩ := away_hit f
  exact ⟨i, hi.trans (min_eq_right (le_of_not_ge h)).symm⟩

def Normal (w : Table) := (∀ i, w.p 0 ≤ w.p i) ∧ (∀ i, w.q 0 ≤ w.q i)

def half (w : Table) : ℕ :=
  min (away w.a + away w.b + away w.c)
  (min (away w.a + 2 * w.p 0)
  (min (away w.b + 2 * w.q 0)
  (min (away w.c + 2 * best w.r)
  (min (away w.p + w.q 0 + w.r 0)
  (min (w.p 0 + away w.q + w.r 0)
       (w.p 0 + w.q 0 + away w.r))))))

/- Three ways to pair the sites. -/
def side (u : Color) : Color := if u = 1 then 2 else 1

def inside (i : Orbit) (u : Color) : List Edge :=
  [((0,i),(u,i)), ((side u,i),(shift (side u) u,i))]

def between (i j : Orbit) (u : Color) : List Edge :=
  [((0,i),(shift 0 u,j)), ((1,i),(shift 1 u,j)),
   ((2,i),(shift 2 u,j)), ((3,i),(shift 3 u,j))]

def wedge (i j k : Orbit) (x y : Color) : List Edge :=
  [((x,j),(y,k)), ((x,k),(x,i)), ((y,i),(y,j))]

def mixed (i j k : Orbit) (u : Color) :=
  wedge i j k 0 u ++ wedge i j k (side u) (shift (side u) u)

theorem cost_app (c : Metric) (m n : List Edge) :
    pairsCost c (m ++ n) = pairsCost c m + pairsCost c n := by
  induction m with
  | nil => simp [pairsCost]
  | cons e m ih => cases e; simp [pairsCost, ih, Nat.add_assoc]

@[simp] theorem in_cost (w : Table) (i : Orbit) (u : Color) :
    pairsCost (price w) (inside i u) = 2 * which w i i u := by
  simp [inside, pairsCost, price]
  omega

@[simp] theorem bet_cost (w : Table) (i j : Orbit) (u : Color) :
    pairsCost (price w) (between i j u) = 4 * which w i j u := by
  simp [between, pairsCost, price]
  omega

@[simp] theorem mix_cost (w : Table) (i j k : Orbit) (u : Color) :
    pairsCost (price w) (mixed i j k u) =
      2 * (which w j k u + which w k i 0 + which w i j 0) := by
  simp [mixed, wedge, pairsCost, price]
  omega

instance (m : List Edge) : Decidable (Perfect m) := by unfold Perfect; infer_instance

theorem perfect_in : ∀ u v w : Color, u ≠ 0 → v ≠ 0 → w ≠ 0 →
    Perfect (inside 0 u ++ inside 1 v ++ inside 2 w) := by decide +kernel

theorem perfect_a : ∀ u v : Color, u ≠ 0 →
    Perfect (inside 0 u ++ between 1 2 v) := by decide +kernel

theorem perfect_b : ∀ u v : Color, u ≠ 0 →
    Perfect (inside 1 u ++ between 2 0 v) := by decide +kernel

theorem perfect_c : ∀ u v : Color, u ≠ 0 →
    Perfect (inside 2 u ++ between 0 1 v) := by decide +kernel

theorem perfect_mix : ∀ u : Color, u ≠ 0 →
    Perfect (mixed 0 1 2 u) ∧ Perfect (mixed 1 2 0 u) ∧ Perfect (mixed 2 0 1 u) := by
  decide +kernel

def Attains (w : Table) (v : ℕ) : Prop :=
  ∃ m, Perfect m ∧ pairsCost (price w) m = 2 * v

lemma attain_min (w : Table) {i j : ℕ} (a : Attains w i) (b : Attains w j) :
    Attains w (min i j) := by
  rcases min_choice i j with h|h
  · rwa [h]
  · rwa [h]

theorem upper (w : Table) : Attains w (half w) := by
  obtain ⟨a, ha, ea⟩ := away_hit w.a
  obtain ⟨b, hb, eb⟩ := away_hit w.b
  obtain ⟨c, hc, ec⟩ := away_hit w.c
  obtain ⟨p, hp, ep⟩ := away_hit w.p
  obtain ⟨q, hq, eq⟩ := away_hit w.q
  obtain ⟨r, hr, er⟩ := away_hit w.r
  obtain ⟨t, et⟩ := best_hit w.r
  unfold half
  refine attain_min w ?_ (attain_min w ?_ (attain_min w ?_ (attain_min w ?_
    (attain_min w ?_ (attain_min w ?_ ?_)))))
  · refine ⟨_, perfect_in a b c ha hb hc, ?_⟩
    simp only [cost_app, in_cost, which, ea, eb, ec]
    omega
  · refine ⟨_, perfect_a a 0 ha, ?_⟩
    simp only [cost_app, in_cost, bet_cost, which, ea]
    omega
  · refine ⟨_, perfect_b b 0 hb, ?_⟩
    simp only [cost_app, in_cost, bet_cost, which, eb]
    omega
  · refine ⟨_, perfect_c c t hc, ?_⟩
    simp only [cost_app, in_cost, bet_cost, which, ec, et]
    omega
  · refine ⟨_, (perfect_mix p hp).1, ?_⟩
    simp only [mix_cost, which, ep]
  · refine ⟨_, (perfect_mix q hq).2.1, ?_⟩
    simp only [mix_cost, which, eq]
    omega
  · refine ⟨_, (perfect_mix r hr).2.2, ?_⟩
    simp only [mix_cost, which, er]
    omega

/- Signed site potentials and a common bonus for edges leaving a color class. -/
lemma allocate (L a b c p q r : ℤ)
    (h : L ≤ a + b + c) (u : L ≤ a + 2*p) (v : L ≤ b + 2*q) (t : L ≤ c + 2*r)
    (d : L ≤ p + q + r) :
    ∃ A B C : ℤ, A + B + C = L ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧
      B + C ≤ 2*p ∧ C + A ≤ 2*q ∧ A + B ≤ 2*r := by
  let A := min a (2*q + 2*r - L)
  have ha : A ≤ a ∧ L - 2*p ≤ A ∧ L - A ≤ b + c ∧ A ≤ 2*q + 2*r - L := by
    dsimp [A]
    omega
  let B := min b (2*r - A)
  have hb : B ≤ b ∧ L - 2*q ≤ B ∧ L - A - B ≤ c ∧ A + B ≤ 2*r := by
    dsimp [B]
    omega
  exact ⟨A, B, L - A - B, by omega⟩

lemma resources (K a b c p q r : ℤ)
    (h : K ≤ a + b + c) (u : K ≤ a + 2*p) (v : K ≤ b + 2*q) (t : K ≤ c + 2*r) :
    ∃ A B C D : ℤ, 0 ≤ D ∧ A + B + C + D = K ∧
       A + D ≤ a ∧ B + D ≤ b ∧ C + D ≤ c ∧
       B + C ≤ 2*p ∧ C + A ≤ 2*q ∧ A + B ≤ 2*r ∧
       D = max 0 (K - p - q - r) := by
  let D := max 0 (K - p - q - r)
  have s : K - D ≤ (a - D) + (b - D) + (c - D) := by dsimp [D]; omega
  have e : K - D ≤ p + q + r := by dsimp [D]; omega
  obtain ⟨A,B,C,hs⟩ := allocate _ _ _ _ p q r s (by omega) (by omega) (by omega) e
  exact ⟨A,B,C,D, by dsimp [D] at *; omega⟩

structure Dual (w : Table) (K A B C D : ℤ) : Prop where
  gap : 0 ≤ D
  value : A + B + C + D = K
  a : A + D ≤ away w.a
  b : B + D ≤ away w.b
  c : C + D ≤ away w.c
  p : B + C ≤ 2 * (w.p 0 : ℤ)
  q : C + A ≤ 2 * (w.q 0 : ℤ)
  r : A + B ≤ 2 * (w.r 0 : ℤ)
  ps : B + C + 2 * D ≤ 2 * (away w.p : ℤ)
  qs : C + A + 2 * D ≤ 2 * (away w.q : ℤ)
  rs : A + B + 2 * D ≤ 2 * (away w.r : ℤ)

theorem dual_exists (w : Table) (hn : Normal w) :
    ∃ A B C D : ℤ, Dual w (half w) A B C D := by
  let K := half w
  have hk : K ≤ half w := le_rfl
  simp only [half, le_min_iff] at hk
  rcases hk with ⟨ha,hb,hc,hd,hp,hq,hr⟩
  obtain ⟨A,B,C,D,hD,hV,hu,hv,ht,u,v,t,e⟩ :=
    resources K (away w.a) (away w.b) (away w.c) (w.p 0) (w.q 0) (best w.r)
      (by omega) (by omega) (by omega) (by omega)
  have P : w.p 0 ≤ away w.p := by simp [away, hn.1]
  have Q : w.q 0 ≤ away w.q := by simp [away, hn.2]
  have R1 : best w.r ≤ w.r 0 := min_le_left _ _
  have R2 : best w.r ≤ away w.r := min_le_right _ _
  have key : D = 0 ∨ best w.r = w.r 0 := by
    unfold best at e ⊢
    omega
  exact ⟨A,B,C,D,hD,hV,hu,hv,ht,u,v,by omega,by omega,by omega,by omega⟩


def pot (A B C : ℤ) : Site → ℤ := fun s =>
  if s.2 = 0 then A else if s.2 = 1 then B else C

private theorem loop_bound {U D : ℤ} {f : Row}
    (h : U + D ≤ (away f : ℤ)) (i j : Color) (hij : i ≠ j) :
    U + U + 2 * D * ((if i = j then 0 else 1 : ℕ) : ℤ) ≤ 2 * (f (shift i j) : ℤ) := by
  have := away_le f _ (shift_ne _ _ hij)
  rw [if_neg hij]
  omega

private theorem pair_bound {U V D : ℤ} {f : Row}
    (h : U + V ≤ 2 * (f 0 : ℤ)) (h' : U + V + 2 * D ≤ 2 * (away f : ℤ))
    (i j : Color) :
    U + V + 2 * D * ((if i = j then 0 else 1 : ℕ) : ℤ) ≤ 2 * (f (shift i j) : ℤ) := by
  by_cases he : i = j
  · subst j
    simpa using h
  · have := away_le f _ (shift_ne _ _ he)
    rw [if_neg he]
    omega

theorem one_edge {w : Table} {K A B C D : ℤ} (h : Dual w K A B C D)
    (x y : Site) (hne : x ≠ y) :
    pot A B C x + pot A B C y + 2 * D * (cross x y : ℤ) ≤ 2 * (price w x y : ℤ) := by
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  fin_cases s <;> fin_cases t <;>
    simp [pot, price, cross, which] at hne ⊢
  · exact loop_bound h.a i j hne
  · exact pair_bound h.r h.rs i j
  · simpa only [add_comm A C] using pair_bound h.q h.qs i j
  · simpa only [add_comm A B] using pair_bound h.r h.rs i j
  · exact loop_bound h.b i j hne
  · exact pair_bound h.p h.ps i j
  · exact pair_bound h.q h.qs i j
  · simpa only [add_comm B C] using pair_bound h.p h.ps i j
  · exact loop_bound h.c i j hne

theorem sum_edges {w : Table} {K A B C D : ℤ} (h : Dual w K A B C D)
    (m : List Edge) (hne : ∀ e ∈ m, e.1 ≠ e.2) :
    ((ends m).map (pot A B C)).sum + 2 * D * (pairsCost cross m : ℤ)
      ≤ 2 * (pairsCost (price w) m : ℤ) := by
  induction m with
  | nil => simp [ends, pairsCost]
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    have hxy : x ≠ y := hne (x,y) List.mem_cons_self
    have hx := one_edge h x y hxy
    have hi := ih (fun f hf => hne f (List.mem_cons_of_mem _ hf))
    simp only [ends, List.map_cons, List.sum_cons, pairsCost, Int.natCast_add, Int.mul_add]
    omega

theorem lower (w : Table) (hn : Normal w) (m : List Edge) (h : Perfect m) :
    2 * half w ≤ pairsCost (price w) m := by
  obtain ⟨A,B,C,D,H⟩ := dual_exists w hn
  have hsum := sum_edges H m h.2
  have ht : ((ends m).map (pot A B C)).sum = 4 * (A+B+C) := by
    rw [(h.1.map (pot A B C)).sum_eq]
    simp [witness, ends, pot]
    omega
  have hgap := H.gap
  have he : (2 : ℤ) ≤ (pairsCost cross m : ℤ) := by
    have := two_exits h
    omega
  have hle := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * D by omega)
  have hv := H.value
  omega

/-- The minimum is twice a minimum of seven explicit quantities. -/
theorem matching_formula (w : Table) (hn : Normal w) :
    IsLeast {v | ∃ m, Perfect m ∧ pairsCost (price w) m = v} (2 * half w) := by
  refine ⟨upper w, ?_⟩
  rintro z ⟨m, hm, rfl⟩
  exact lower w hn m hm

theorem matching_even (w : Table) (hn : Normal w) (z : ℕ)
    (h : IsLeast {v | ∃ m, Perfect m ∧ pairsCost (price w) m = v} z) :
    ∃ k : ℕ, z = 2 * k := by
  have h' := matching_formula w hn
  exact ⟨half w, le_antisymm (h.2 h'.1) (h'.2 h.1)⟩


/- Relabeling: start with an arbitrary symmetric invariant cost matrix. -/
def translate (u : Color) (x : Site) : Site := (shift u x.1, x.2)
def Invariant (d : Metric) :=
  ∀ u x y, d (translate u x) (translate u y) = d x y

def row (d : Metric) (i j : Orbit) (u : Color) := d (0,i) (u,j)
def readTable (d : Metric) : Table :=
  ⟨row d 0 0, row d 1 1, row d 2 2, row d 1 2, row d 2 0, row d 0 1⟩

theorem rows_symm (d : Metric) (hs : ∀ x y, d x y = d y x) (h : Invariant d)
    (i j : Orbit) (u : Color) : row d i j u = row d j i u := by
  change d (0,i) (u,j) = d (0,j) (u,i)
  rw [hs, ← h u]
  simp [translate, shift_comm u 0]

theorem representation (d : Metric) (hs : ∀ x y, d x y = d y x) (h : Invariant d) :
    d = price (readTable d) := by
  funext x y
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  have e : d (i,s) (j,t) = row d s t (shift i j) := by
    rw [← h i]
    simp [translate,row]
  rw [e]
  fin_cases s <;> fin_cases t <;>
    first | rfl | exact rows_symm d hs h _ _ _

def origin (u v : Color) (i : Orbit) : Color := if i = 0 then u else if i = 1 then v else 0
def rebase (u v : Color) (x : Site) : Site := (shift (origin u v x.2) x.1, x.2)

theorem rebase_twice (u v : Color) (x : Site) : rebase u v (rebase u v x) = x := by
  simp [rebase]

theorem commute : ∀ u v w : Color, shift u (shift v w) = shift v (shift u w) := by decide

theorem rebase_translate (u v i : Color) (x : Site) :
    rebase u v (translate i x) = translate i (rebase u v x) := by
  simp only [rebase, translate, commute _ i]

theorem rebase_sites : ∀ u v : Color,
    ((ends witness).map (rebase u v)).Perm (ends witness) := by decide +kernel

def moved (u v : Color) (ms : List Edge) : List Edge :=
  ms.map (fun z => (rebase u v z.1, rebase u v z.2))

theorem moved_ends (u v : Color) (ms : List Edge) :
    ends (moved u v ms) = (ends ms).map (rebase u v) := by
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    cases e
    simp only [moved,List.map_cons,ends] at *
    rw [ih]

theorem moved_perfect (u v : Color) (ms : List Edge) (h : Perfect ms) :
    Perfect (moved u v ms) := by
  constructor
  · rw [moved_ends]
    exact (h.1.map _).trans (rebase_sites u v)
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    intro heq
    have bad := congrArg (rebase u v) (show rebase u v f.1 = rebase u v f.2 from heq)
    rw [rebase_twice, rebase_twice] at bad
    exact h.2 f hf bad

def aligned (d : Metric) (u v : Color) : Metric :=
  fun x y => d (rebase u v x) (rebase u v y)

theorem moved_price (d : Metric) (u v : Color) (m : List Edge) :
    pairsCost (aligned d u v) m = pairsCost d (moved u v m) := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    cases e
    simp only [pairsCost, moved, List.map_cons, aligned] at *
    rw [ih]

theorem moved_twice (u v : Color) (ms : List Edge) : moved u v (moved u v ms) = ms := by
  simp [moved, Function.comp_def, rebase_twice]

theorem best_le (f : Row) (i : Color) : best f ≤ f i := by
  by_cases hi : i = 0
  · subst i
    exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (away_le _ _ hi)


theorem align_normal (d : Metric) (hs : ∀ x y, d x y = d y x) (h : Invariant d) :
    ∃ u v : Color, Normal (readTable (aligned d u v)) := by
  obtain ⟨u,hu⟩ := best_hit (row d 2 0)
  obtain ⟨v,hv⟩ := best_hit (row d 2 1)
  refine ⟨u,v,?_,?_⟩
  · intro i
    have hl := best_le (row d 2 1) (shift i v)
    rw [← hv] at hl
    have rt := h i (0,2) (shift i v,1)
    simp only [translate, shift_cancel, shift_comm i 0, shift_zero] at rt
    change d (0,2) (v,1) ≤ d (0,2) (shift i v,1) at hl
    rw [← rt] at hl
    simp [readTable, row, aligned, rebase, origin, shift_comm v 0]
    simpa only [hs (v,1)] using hl
  · intro i
    have hl := best_le (row d 2 0) (shift u i)
    rw [← hu] at hl
    simpa [readTable, row, aligned, rebase, origin, shift_comm u 0] using hl

/-- A symmetric nonnegative integer cost invariant under the regular action on
each of three orbits of four sites has an even optimal matching cost. -/
theorem invariant_minimum (d : Metric) (hs : ∀ x y, d x y = d y x) (h : Invariant d) :
    ∃ k : ℕ, IsLeast {z | ∃ m, Perfect m ∧ pairsCost d m = z} (2 * k) := by
  obtain ⟨u,v,hn⟩ := align_normal d hs h
  have hf : Invariant (aligned d u v) := by
    intro i x y
    simp only [aligned, rebase_translate, h i]
  have hd : ∀ x y, aligned d u v x y = aligned d u v y x := fun x y => hs _ _
  have formula := matching_formula _ hn
  rw [← representation _ hd hf] at formula
  refine ⟨half (readTable (aligned d u v)), ?_, ?_⟩
  · obtain ⟨m,hm,hw⟩ := formula.1
    exact ⟨moved u v m, moved_perfect u v m hm, (moved_price _ _ _ _).symm.trans hw⟩
  · rintro z ⟨m,hm,rfl⟩
    apply formula.2
    exact ⟨moved u v m, moved_perfect u v m hm, by rw [moved_price, moved_twice]⟩

end Klein
