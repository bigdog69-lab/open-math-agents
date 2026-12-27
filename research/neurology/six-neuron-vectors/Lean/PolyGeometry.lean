import PolyCheck

open Set
namespace NeuralPoly

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Label := Fin 6
abbrev Word := Finset Label
abbrev Code := Finset Word

def index (w : Word) : ℕ :=
  (if 0 ∈ w then 1 else 0) + (if 1 ∈ w then 2 else 0) +
  (if 2 ∈ w then 4 else 0) + (if 3 ∈ w then 8 else 0) +
  (if 4 ∈ w then 16 else 0) + (if 5 ∈ w then 32 else 0)

def decode (C : List ℕ) : Code := Finset.univ.filter fun w => index w ∈ C

theorem decodes (C : List ℕ) (w : Word) : w ∈ decode C ↔ index w ∈ C := by simp [decode]

set_option maxHeartbeats 1000000 in
theorem index_lt : ∀ w : Word, index w < 64 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem index_bit : ∀ (w : Word) (i : Label), (index w).testBit i.val = true ↔ i ∈ w := by
  decide +kernel

def coord {d : ℕ} (i : ℕ) (p : Space d) : ℝ := if h : i < d then p ⟨i,h⟩ else 0

def xyz {d : ℕ} (p : Space d) : Point := (coord 0 p,coord 1 p,coord 2 p)

def dim (flat : Bool) : ℕ := if flat then 2 else 3

theorem spatial {flat : Bool} (p : Point) (hp : flat = true → p.2.2 = 0) :
    ∃ x : Space (dim flat), xyz x = p := by
  cases flat
  · exact ⟨WithLp.toLp 2 ![p.1,p.2.1,p.2.2],rfl⟩
  · refine ⟨WithLp.toLp 2 ![p.1,p.2.1],?_⟩
    change (p.1,p.2.1,(0:ℝ)) = p
    rw [← hp rfl]


theorem spatial_back (flat : Bool) (p : Space (dim flat)) :
    flat = true → (xyz p).2.2 = 0 := by
  intro h
  subst flat
  rfl

/-- Exact equality of membership patterns over the whole ambient space. -/
def Realizes {E : Type*} (U : Label → Set E) (C : Code) : Prop :=
  ∀ w : Word, w ∈ C ↔ ∃ x, ∀ i, x ∈ U i ↔ i ∈ w

def regions (flat : Bool) (D : Drawing) (s : Bool) (i : Label) :
    Set (Space (dim flat)) :=
  {p | Satisfies (group D s i.val) (xyz p)}

theorem realized {flat s : Bool} {D : Drawing} {C : List ℕ} (h : Exact flat D s C) :
    Realizes (regions flat D s) (decode C) := by
  intro w
  rw [decodes, h _ (index_lt w)]
  constructor
  · rintro ⟨p,hz,hp⟩
    obtain ⟨x,hx⟩ := spatial p hz
    refine ⟨x,fun i => ?_⟩
    change Satisfies (group D s i.val) (xyz x) ↔ _
    rw [hx, hp i.val i.isLt, index_bit]
  · rintro ⟨x,hx⟩
    refine ⟨xyz x,spatial_back _ _,fun i hi => ?_⟩
    exact (hx ⟨i,hi⟩).trans (index_bit w ⟨i,hi⟩).symm

theorem coord_continuous (d i : ℕ) : Continuous (coord (d:=d) i) := by
  unfold coord
  by_cases h : i < d
  · simp only [dif_pos h]
    fun_prop
  · simp [h, continuous_const]

theorem eval_continuous (d : ℕ) (r : Row) : Continuous fun x : Space d => r.eval (xyz x) := by
  unfold Row.eval xyz
  have hx := coord_continuous d 0
  have hy := coord_continuous d 1
  have hz := coord_continuous d 2
  dsimp
  fun_prop

theorem coord_line {d : ℕ} (i : ℕ) (x y : Space d) (a b : ℝ) :
    coord i (a • x + b • y) = a * coord i x + b * coord i y := by
  by_cases h : i < d <;> simp [coord,h]

theorem eval_line {d : ℕ} (r : Row) (x y : Space d) {a b : ℝ} (h : a+b=1) :
    r.eval (xyz (a • x + b • y)) =
      a * r.eval (xyz x) + b * r.eval (xyz y) := by
  simp only [xyz,Row.eval,coord_line]
  linear_combination (r.b : ℝ) * h


theorem mem_region {flat s : Bool} {D : Drawing} {i : Label} {x : Space (dim flat)} :
    x ∈ regions flat D s i ↔
    ∀ r ∈ D[i.val]?.getD [], (if s then r.eval (xyz x) < 0 else r.eval (xyz x) ≤ 0) := by
  simp [regions, Satisfies, group, Condition.holds]

theorem regions_convex (flat : Bool) (D : Drawing) (s : Bool) (i : Label) :
    Convex ℝ (regions flat D s i) := by
  intro x hx y hy a b ha hb hab
  rw [mem_region] at hx hy ⊢
  intro r hr
  specialize hx r hr
  specialize hy r hr
  rw [eval_line r x y hab]
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy)
  | true =>
    simp only [↓reduceIte] at hx hy ⊢
    rcases ha.eq_or_lt with h | h
    · subst a
      simp at hab
      simpa [hab] using hy
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.le)

theorem regions_open (flat : Bool) (D : Drawing) (i : Label) :
    IsOpen (regions flat D true i) := by
  let R := (D[i.val]?.getD []).toFinset
  have eq : regions flat D true i =
      ⋂ r ∈ (R : Set Row), {x : Space (dim flat) | r.eval (xyz x) < 0} := by
    ext x
    simp [R,mem_region]
  rw [eq]
  exact isOpen_biInter_finset fun r _ => isOpen_lt (eval_continuous _ r) continuous_const

theorem regions_closed (flat : Bool) (D : Drawing) (i : Label) :
    IsClosed (regions flat D false i) := by
  let R := (D[i.val]?.getD []).toFinset
  have eq : regions flat D false i =
      ⋂ r ∈ (R : Set Row), {x : Space (dim flat) | r.eval (xyz x) ≤ 0} := by
    ext x
    simp [R,mem_region]
  rw [eq]
  exact isClosed_biInter fun r _ => isClosed_le (eval_continuous _ r) continuous_const

open Filter Topology in
theorem regions_closure (flat : Bool) (D : Drawing) (i : Label)
    (hi : (regions flat D true i).Nonempty) :
    closure (regions flat D true i) = regions flat D false i := by
  obtain ⟨x,hx⟩ := hi
  refine le_antisymm (closure_minimal ?_ (regions_closed flat D i)) ?_
  · intro y hy
    simp only [mem_region, ↓reduceIte, Bool.false_eq_true] at hy ⊢
    exact fun r hr => (hy r hr).le
  intro y hy
  let f : ℝ → Space (dim flat) := fun t => (1-t) • y + t • x
  have ct : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 y) := by
    have h0 := ct.continuousAt (x:=0)
    simpa [f] using (h0.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  apply isClosed_closure.mem_of_tendsto lim
  have hlo : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hhi : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlo,hhi] with t ht ht'
  apply subset_closure
  simp only [mem_region, ↓reduceIte, Bool.false_eq_true] at hx hy ⊢
  intro r hr
  unfold f
  rw [eval_line r y x (show 1-t+t=1 by ring)]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr ht'.le) (hy r hr)) (mul_neg_of_pos_of_neg ht (hx r hr))


def OpenAt (C : Code) (d : ℕ) : Prop :=
  ∃ U : Label → Set (Space d), Realizes U C ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

def ClosedAt (C : Code) (d : ℕ) : Prop :=
  ∃ U : Label → Set (Space d), Realizes U C ∧ ∀ i, IsClosed (U i) ∧ Convex ℝ (U i)

/-- Jeffs, Definitions 1.5 and 1.6. -/
def JointAt (C : Code) (d : ℕ) : Prop :=
  (∃ U : Label → Set (Space d), Realizes U C ∧ (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
    Realizes (fun i => closure (U i)) C) ∨
  (∃ U : Label → Set (Space d), Realizes U C ∧ (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) ∧
    Realizes (fun i => interior (U i)) C)

theorem JointAt.both {C : Code} {d : ℕ} (h : JointAt C d) : OpenAt C d ∧ ClosedAt C d := by
  rcases h with ⟨U,hr,hU,hc⟩|⟨U,hr,hU,hi⟩
  · exact ⟨⟨U,hr,hU⟩, ⟨_,hc,fun i => ⟨isClosed_closure,(hU i).2.closure⟩⟩⟩
  · exact ⟨⟨_,hi,fun i => ⟨isOpen_interior,(hU i).2.interior⟩⟩, ⟨U,hr,hU⟩⟩

theorem open_upper {flat : Bool} {D : Drawing} {C : List ℕ}
    (ho : Exact flat D true C) : OpenAt (decode C) (dim flat) :=
  ⟨_, realized ho, fun i => ⟨regions_open flat D i, regions_convex flat D true i⟩⟩

theorem closed_upper {flat : Bool} {D : Drawing} {C : List ℕ}
    (hc : Exact flat D false C) : ClosedAt (decode C) (dim flat) :=
  ⟨_, realized hc, fun i => ⟨regions_closed flat D i, regions_convex flat D false i⟩⟩

def AllUsed (C : Code) := ∀ i : Label, ∃ w ∈ C, i ∈ w

theorem joint_upper {flat : Bool} {D : Drawing} {C : List ℕ}
    (ho : Exact flat D true C) (hc : Exact flat D false C) (hn : AllUsed (decode C)) :
    JointAt (decode C) (dim flat) := by
  have eq : (fun i => closure (regions flat D true i)) = regions flat D false := by
    funext i
    obtain ⟨w,hw,hi⟩ := hn i
    obtain ⟨x,hx⟩ := (realized ho w).mp hw
    exact regions_closure flat D i ⟨x, (hx i).mpr hi⟩
  refine Or.inl ⟨_,realized ho,fun i => ⟨regions_open _ _ i, regions_convex _ _ _ i⟩,?_⟩
  rw [eq]
  exact realized hc

open scoped ENat

/-- The least admissible dimension, with infinity when none exists. -/
def Minimum (P : ℕ → Prop) (d : ℕ∞) : Prop :=
  (∀ n : ℕ, P n → d ≤ n) ∧ (∀ n : ℕ, d = n → P n)

def VectorIs (C : Code) (o c j : ℕ∞) : Prop :=
  Minimum (OpenAt C) o ∧ Minimum (ClosedAt C) c ∧ Minimum (JointAt C) j

end
end NeuralPoly
