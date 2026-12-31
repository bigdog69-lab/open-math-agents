import Level

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section TrianglePart

/-!
# A triangular map between finite lattice sets

Work in three integer coordinates. Exceptional rows are charged to a
target coordinate and a source projection. Outside them the product of
the three diagonal increments is at least the target to source size ratio.
-/

namespace FCC.Transport
open Finset

structure Axes where
  a : Site → ℤ
  b : Site → ℤ
  c : Site → ℤ

namespace Axes

variable (A : Axes) (s t : Finset Site)

def Regular (A : Axes) (s : Finset Site) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, A.a x = A.a y → A.b x = A.b y → A.c x = A.c y → x = y

def src2 (x : Site) := row s A.a (A.a x)
def src3 (x : Site) := row (A.src2 s x) A.b (A.b x)
noncomputable def tgt2 (x : Site) := row t A.a (bin s t A.a (A.a x))
noncomputable def tgt3 (x : Site) :=
  row (A.tgt2 s t x) A.b (bin (A.src2 s x) (A.tgt2 s t x) A.b (A.b x))

noncomputable def val1 (x : Site) := endpoint s t A.a (A.a x)
noncomputable def val2 (x : Site) := endpoint (A.src2 s x) (A.tgt2 s t x) A.b (A.b x)
noncomputable def val3 (x : Site) := endpoint (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)

noncomputable def increment (s t : Finset Site) (f : Site → ℤ) (z : ℤ) :=
  endpoint s t f z - endpoint s t f (z-1)

noncomputable def gain (x : Site) :=
  increment s t A.a (A.a x) +
  increment (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) +
  increment (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)

def Good (x : Site) : Prop :=
  ¬ Cross s t A.a (A.a x) ∧
  ¬ Cross (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) ∧
  ¬ Cross (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)

def cost :=
  (t.image A.a).card * (s.image (fun x => (A.b x,A.c x))).card +
  (t.image A.b).card * (s.image (fun x => (A.a x,A.c x))).card +
  (t.image A.c).card * (s.image (fun x => (A.a x,A.b x))).card

variable {s t}

theorem tgt2_nonempty (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    (A.tgt2 s t x).Nonempty := bin_row ht _ _ _

theorem tgt3_nonempty (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    (A.tgt3 s t x).Nonempty := bin_row (A.tgt2_nonempty ht s x) _ _ _

theorem target (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    ∃ y ∈ t, ((A.a y : ℝ) ≤ A.val1 s t x ∧ A.val1 s t x ≤ A.a y + (1 : ℝ)) ∧
      ((A.b y : ℝ) ≤ A.val2 s t x ∧ A.val2 s t x ≤ A.b y + (1 : ℝ)) ∧
      ((A.c y : ℝ) ≤ A.val3 s t x ∧ A.val3 s t x ≤ A.c y + (1 : ℝ)) := by
  obtain ⟨y,hy,hc⟩ := mem_image.mp
    (bin_mem (A.tgt3_nonempty ht s x) (A.src3 s x) A.c (A.c x))
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  refine ⟨y,hy,?_,?_,?_⟩
  · rw [ha]; exact endpoint_bounds ht _ _ _
  · rw [hb]; exact endpoint_bounds (A.tgt2_nonempty ht s x) _ _ _
  · rw [hc]; exact endpoint_bounds (A.tgt3_nonempty ht s x) _ _ _

theorem increment_nonneg (ht : t.Nonempty) (s : Finset Site) (f : Site → ℤ) (z : ℤ) :
    0 ≤ increment s t f z := sub_nonneg.mpr (endpoint_mono ht s f (by omega))

theorem gain_nonneg (ht : t.Nonempty) (s : Finset Site) (x : Site) :
    0 ≤ A.gain s t x :=
  add_nonneg (add_nonneg (increment_nonneg ht _ _ _)
    (increment_nonneg (A.tgt2_nonempty ht s x) _ _ _))
    (increment_nonneg (A.tgt3_nonempty ht s x) _ _ _)

variable {A}

theorem exceptional (hs : A.Regular s) (ht : t.Nonempty) :
    ∃ u ⊆ s, s.card ≤ u.card + A.cost s t ∧ ∀ x ∈ u, A.Good s t x := by
  classical
  let p := s.filter (fun x => Cross s t A.a (A.a x))
  let q := s.filter (fun x => Cross (A.src2 s x) (A.tgt2 s t x) A.b (A.b x))
  let r := s.filter (fun x => Cross (A.src3 s x) (A.tgt3 s t x) A.c (A.c x))
  have hp : p.card ≤ (t.image A.a).card * (s.image (fun x => (A.b x,A.c x))).card := by
    apply cross_count (S := fun _ => s) (T := fun _ => t) _ _ (fun _ => ht)
      (fun _ => Subset.rfl) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
    · exact fun x hx y hy h e => hs x hx y hy e (congrArg Prod.fst h) (congrArg Prod.snd h)
    · exact fun _ _ _ => ⟨rfl,rfl⟩
  have hq : q.card ≤ (t.image A.b).card * (s.image (fun x => (A.a x,A.c x))).card := by
    apply cross_count (S := A.src2 s) (T := A.tgt2 s t) _ _ (A.tgt2_nonempty ht s)
      (fun _ => filter_subset _ _) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
    · exact fun x hx y hy h e => hs x hx y hy (congrArg Prod.fst h) e (congrArg Prod.snd h)
    · intro x y h
      have ha : A.a x = A.a y := congrArg Prod.fst h
      simp only [src2,tgt2,ha,and_self]
  have hr : r.card ≤ (t.image A.c).card * (s.image (fun x => (A.a x,A.b x))).card := by
    apply cross_count (S := A.src3 s) (T := A.tgt3 s t) _ _ (A.tgt3_nonempty ht s)
      (fun _ => (filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2)
    · exact fun x hx y hy h e => hs x hx y hy (congrArg Prod.fst h) (congrArg Prod.snd h) e
    · intro x y h
      have ha : A.a x = A.a y := congrArg Prod.fst h
      have hb : A.b x = A.b y := congrArg Prod.snd h
      simp only [src3,tgt3,src2,tgt2,ha,hb,and_self]
  refine ⟨s \ (p ∪ q ∪ r), sdiff_subset,?_,?_⟩
  · have h := card_union_le p q
    have h' := card_union_le (p ∪ q) r
    have hsub : p ∪ q ∪ r ⊆ s := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    rw [card_sdiff_of_subset hsub]
    unfold cost
    omega
  · intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    simpa only [Good,mem_union, p,q,r,mem_filter,h,true_and,not_or, and_assoc] using hn

private theorem full_fiber (hs : A.Regular s) {x : Site} (hx : x ∈ s) :
    (row (A.src3 s x) A.c (A.c x)).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨x, ?_⟩
  ext y
  rw [mem_singleton]
  constructor
  · intro hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    exact hs y hy x hx ha hb hc
  · rintro rfl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩,rfl⟩

private theorem target_fiber (ht : A.Regular t) (ht' : t.Nonempty) (s : Finset Site) (x : Site) :
    (row (A.tgt3 s t x) A.c (bin (A.src3 s x) (A.tgt3 s t x) A.c (A.c x))).card = 1 := by
  obtain ⟨y,hy⟩ := bin_row (A.tgt3_nonempty ht' s x) (A.src3 s x) A.c (A.c x)
  apply card_eq_one.mpr
  refine ⟨y, ?_⟩
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨hy,hcy⟩ := mem_filter.mp hy
    obtain ⟨hy,hby⟩ := mem_filter.mp hy
    obtain ⟨hy,hay⟩ := mem_filter.mp hy
    obtain ⟨hz,hcz⟩ := mem_filter.mp hz
    obtain ⟨hz,hbz⟩ := mem_filter.mp hz
    obtain ⟨hz,haz⟩ := mem_filter.mp hz
    exact ht z hz y hy (haz.trans hay.symm) (hbz.trans hby.symm) (hcz.trans hcy.symm)
  · rintro rfl; exact hy

theorem rate_product (hs : A.Regular s) (ht : A.Regular t) (ht' : t.Nonempty)
    {x : Site} (hx : x ∈ s) :
    rate s t A.a (A.a x) *
    rate (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) *
    rate (A.src3 s x) (A.tgt3 s t x) A.c (A.c x) = (t.card : ℝ) / s.card := by
  have h1 : 0 < ((A.src2 s x).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩)
  have h2 : 0 < ((A.src3 s x).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩)
  have h3 : 0 < ((A.tgt2 s t x).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (A.tgt2_nonempty ht' s x))
  have h4 : 0 < ((A.tgt3 s t x).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (A.tgt3_nonempty ht' s x))
  have h5 : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  unfold rate
  rw [full_fiber hs hx,target_fiber ht ht' s x,Nat.cast_one]
  change (A.src2 s x).card * (t.card : ℝ) / s.card / (A.tgt2 s t x).card *
    ((A.src3 s x).card * ((A.tgt2 s t x).card : ℝ) / (A.src2 s x).card / (A.tgt3 s t x).card) *
    (1 * ((A.tgt3 s t x).card : ℝ) / (A.src3 s x).card / 1) = _
  field_simp

end Axes

def single : Axes := ⟨fun x => x 0, fun x => x 1, fun x => x 2⟩
def pair : Axes := ⟨fun x => x 0 + x 1, fun x => x 0, fun x => x 2⟩

end FCC.Transport

end TrianglePart


section MissingPart

/-! Missing lines in a sparse set of holes. Intersections between
different directions are bounded before any multiplicity is discarded. -/

namespace FCC.Holes
open Finset

private theorem union_bound {α : Type} [DecidableEq α] (s : Finset (Fin 6))
    (F : Fin 6 → Finset α) (A : Fin 6 → ℕ)
    (h : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ A i * A j) :
    (∑ i ∈ s, (F i).card) ≤ (s.biUnion F).card + (∑ i ∈ s, A i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : (F i ∩ s.biUnion F).card ≤ A i * ∑ j ∈ s, A j := by
      rw [inter_biUnion, mul_sum]
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro j hj
      exact h i j (by rintro rfl; contradiction)
    rw [sum_insert hi, sum_insert hi, biUnion_insert]
    have hc := card_union_add_card_inter (F i) (s.biUnion F)
    nlinarith [Nat.zero_le (A i * ∑ j ∈ s, A j)]

def key (i : Fin 6) (x : Site) : ℤ × ℤ :=
  ![(x 0,x 1),(x 0,x 2),(x 0,x 3),(x 1,x 2),(x 1,x 3),(x 2,x 3)] i

private theorem separate {i j : Fin 6} (hne : i ≠ j) {x y : Site}
    (he : level x = level y) (hi : key i x = key i y) (hj : key j x = key j y) :
    x = y := by
  unfold level at he
  have h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
    fin_cases i <;> fin_cases j <;> simp [key] at hne hi hj <;> omega
  funext k
  fin_cases k <;> simp <;> omega

def lost (P S : Finset Site) (i : Fin 6) :=
  P.image (key i) \ (S ∩ P).image (key i)

def hit (P S : Finset Site) (i : Fin 6) :=
  P.filter fun x => key i x ∈ lost P S i

theorem hit_sub (P S : Finset Site) (i : Fin 6) : hit P S i ⊆ P \ S := by
  intro x hx
  obtain ⟨hp, h⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨hp, fun hs => (mem_sdiff.mp h).2
    (mem_image_of_mem _ (mem_inter.mpr ⟨hs,hp⟩))⟩

private theorem overlap (P S : Finset Site) {d : ℤ} (hd : ∀ x ∈ P, level x = d)
    (i j : Fin 6) (hne : i ≠ j) :
    (hit P S i ∩ hit P S j).card ≤ (lost P S i).card * (lost P S j).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (key i x,key j x))
  · intro x hx
    obtain ⟨hi,hj⟩ := mem_inter.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  · intro x hx y hy he
    have hx' := hd x (mem_filter.mp (mem_inter.mp hx).1).1
    have hy' := hd y (mem_filter.mp (mem_inter.mp hy).1).1
    exact separate hne (hx'.trans hy'.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem lost_sum (P S : Finset Site) :
    (∑ i, (lost P S i).card) + J (S ∩ P) = J P := by
  have Jkey (T : Finset Site) : J T = ∑ i, (T.image (key i)).card := by
    rw [Fin.sum_univ_six]
    rfl
  rw [Jkey, Jkey, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hs : (S ∩ P).image (key i) ⊆ P.image (key i) :=
    image_mono (key i) inter_subset_right
  exact card_sdiff_add_card_eq_card hs


end FCC.Holes

end MissingPart


section TrimPart

namespace FCC.Holes
open Finset

def A : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def B : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
def opp : Fin 6 → Fin 6 := ![5,4,3,2,1,0]
def C (i : Fin 6) := A (opp i)
def D (i : Fin 6) := B (opp i)

theorem key_eq (i : Fin 6) (x : Site) : key i x = (x (A i),x (B i)) := by
  fin_cases i <;> rfl
theorem pair_eq (x : Site) (i : Fin 6) : peelPair x i = x (A i) + x (B i) := by
  fin_cases i <;> rfl
theorem frame (i : Fin 6) : Line.Order4 (A i) (B i) (C i) (D i) := by
  intro x
  fin_cases i <;> simp [A,B,C,D,opp,level] <;> ring

def Inner (m : ℕ) (u : ℤ) : Prop := (m:ℤ) ≤ 10000*u ∧ 10000*u ≤ 29999*(m:ℤ)
def Middle (m : ℕ) (u : ℤ) : Prop := 10001*(m:ℤ) ≤ 10000*u ∧ 10000*u ≤ 49999*(m:ℤ)
def Core (m : ℕ) (s : Finset Site) : Prop :=
  ∀ i (x : Site), Inner m (x (A i)) → Inner m (x (B i)) →
    Middle m (peelPair x i) → key i x ∈ s.image (key i)

def trim (m : ℕ) (i : Fin 6) (x : Site) : Prop :=
  Inner m (x (C i)) ∧ Inner m (x (D i)) ∧
  (∀ j, j ≠ i → j ≠ opp i → Middle m (peelPair x j))

noncomputable def strip (m : ℕ) (P : Finset Site) (i : Fin 6) (z : ℤ × ℤ) := by
  classical
  exact P.filter (fun x => key i x = z ∧ trim m i x)

theorem strip_mem {m : ℕ} {P : Finset Site} {i : Fin 6} {z : ℤ × ℤ} {x : Site} :
    x ∈ strip m P i z ↔ x ∈ P ∧ key i x = z ∧ trim m i x := by
  classical
  exact mem_filter

def Narrow {n : ℕ} (m : ℕ) (v : Fin n → ℤ) : Prop := ∀ i, 5000*|v i| ≤ (m:ℤ)
variable {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {i : Fin 6} {x y : Site}

theorem mem_all : x ∈ poly m p q r ↔ level x = 6*(m:ℤ) ∧
    (∀ a, -q a ≤ x a ∧ x a ≤ 3*(m:ℤ)+p a) ∧
    ∀ j, peelPair x j ≤ 5*(m:ℤ)+r j := by
  rw [mem_poly]
  simp [Fin.forall_fin_succ,level,peelPair,and_assoc]

theorem bound_pair (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    (hx : x ∈ poly m p q r) (i : Fin 6) :
    (∀ a, -(m:ℤ) ≤ 5000*x a ∧ 5000*x a ≤ 15001*(m:ℤ)) ∧
    4999*(m:ℤ) ≤ 5000*peelPair x i ∧ 5000*peelPair x i ≤ 25001*(m:ℤ) := by
  obtain ⟨hl,hu,hv⟩ := mem_all.mp hx
  constructor
  · intro a
    specialize hu a
    specialize hp a
    specialize hq a
    have hpa := le_abs_self (p a)
    have hqa := le_abs_self (q a)
    omega
  have h := hv i
  have h' := hv (opp i)
  rw [pair_eq] at h h' ⊢
  rw [frame i x] at hl
  unfold C D at hl
  have hr1 := hr i
  have hr2 := hr (opp i)
  have hi := le_abs_self (r i)
  have hi2 := le_abs_self (r (opp i))
  omega

end FCC.Holes

end TrimPart


section PlanarPart

/-!
# A sharp count for three families of parallel lines

Integer pairs lie on lines of constant first coordinate, second coordinate
and sum. Peel the least first coordinate and the greatest second coordinate.
Along that union no sum can occur twice. A quadratic induction keeps the
unit rounding correction before the final symmetric bound is taken.
-/

namespace FCC
open Finset
namespace Planar

def cells (A B C : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ B).filter (fun z => z.1 + z.2 ∈ C)

theorem mem_cells {A B C : Finset ℤ} {z : ℤ × ℤ} :
    z ∈ cells A B C ↔ z.1 ∈ A ∧ z.2 ∈ B ∧ z.1+z.2 ∈ C := by
  simp [cells, and_assoc]

private theorem product_bounds (A B C : Finset ℤ) :
    (cells A B C).card ≤ A.card*B.card ∧
    (cells A B C).card ≤ A.card*C.card ∧
    (cells A B C).card ≤ B.card*C.card := by
  simp only [← card_product]
  refine ⟨card_le_card (filter_subset _ _), ?_, ?_⟩
  · apply card_le_card_of_injOn (fun z => (z.1,z.1+z.2))
    · intro z hz
      obtain ⟨ha,_,hc⟩ := mem_cells.mp hz
      exact mem_product.mpr ⟨ha,hc⟩
    · intro z _ w _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
  · apply card_le_card_of_injOn (fun z => (z.2,z.1+z.2))
    · intro z hz
      obtain ⟨_,hb,hc⟩ := mem_cells.mp hz
      exact mem_product.mpr ⟨hb,hc⟩
    · intro z _ w _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.1

private theorem peel {A B C : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty) :
    (cells A B C).card ≤ (cells (A.erase (A.min' ha)) (B.erase (B.max' hb)) C).card +
      C.card := by
  let a := A.min' ha
  let b := B.max' hb
  let T := cells (A.erase a) (B.erase b) C
  have hs : T ⊆ cells A B C := by
    intro z hz
    obtain ⟨hz₁,hz₂,hz₃⟩ := mem_cells.mp hz
    exact mem_cells.mpr ⟨(mem_erase.mp hz₁).2, (mem_erase.mp hz₂).2, hz₃⟩
  have hline {z : ℤ × ℤ} (hz : z ∈ cells A B C \ T) :
      a ≤ z.1 ∧ z.2 ≤ b ∧ (z.1 = a ∨ z.2 = b) := by
    obtain ⟨hz,hT⟩ := mem_sdiff.mp hz
    obtain ⟨ha',hb',hc⟩ := mem_cells.mp hz
    refine ⟨min'_le _ _ ha', le_max' _ _ hb', ?_⟩
    by_contra! he
    exact hT (mem_cells.mpr ⟨mem_erase.mpr ⟨he.1,ha'⟩, mem_erase.mpr ⟨he.2,hb'⟩, hc⟩)
  have hcard : (cells A B C \ T).card ≤ C.card := by
    apply card_le_card_of_injOn (fun z => z.1+z.2)
    · intro z hz
      exact (mem_cells.mp (mem_sdiff.mp hz).1).2.2
    · intro z hz w hw he
      change z.1 + z.2 = w.1 + w.2 at he
      have h₁ := hline hz
      have h₂ := hline hw
      exact Prod.ext (by omega) (by omega)
  change (cells A B C).card ≤ T.card + C.card
  have := card_sdiff_add_card_eq_card hs
  omega

/-- In the range where the three lengths satisfy the triangle inequalities
up to one, each peeling step preserves this stronger quadratic bound. -/
private theorem quadratic_bound (C : Finset ℤ) (n : ℕ) (A B : Finset ℤ)
    (hn : A.card ≤ n)
    (ha : A.card ≤ B.card + C.card + 1)
    (hb : B.card ≤ A.card + C.card + 1)
    (hc : C.card ≤ A.card + B.card + 1) :
    4*(cells A B C).card + A.card^2 + B.card^2 + C.card^2 ≤
      2*(A.card*B.card + A.card*C.card + B.card*C.card) + 1 := by
  induction n generalizing A B with
  | zero =>
    have h : A.card+B.card ≤ C.card+1 := by omega
    have hp := (product_bounds A B C).1
    zify at hp hc h ⊢
    linarith only [hp,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
  | succ n ih =>
    by_cases h : A.card+B.card ≤ C.card+1
    · have hp := (product_bounds A B C).1
      zify at hp hc h ⊢
      linarith only [hp,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
    have hA : A.Nonempty := card_pos.mp (by omega)
    have hB : B.Nonempty := card_pos.mp (by omega)
    have ha' := card_erase_add_one (min'_mem A hA)
    have hb' := card_erase_add_one (max'_mem B hB)
    have hp := peel (C := C) hA hB
    have hr := ih (A.erase (A.min' hA)) (B.erase (B.max' hB))
      (by omega) (by omega) (by omega) (by omega)
    rw [← ha', ← hb']
    linarith only [hr,hp]

private theorem wide_bound {a b c n : ℕ} (hw : a+b ≤ c) (hp : n ≤ a*b) :
    12*n ≤ (a+b+c)^2 + 3 := by
  have h : 2*(a+b) ≤ a+b+c := by omega
  linarith only [hp, two_mul_le_add_sq a b, Nat.mul_le_mul h h]

end Planar

/-- The planar slice estimate for pairs with three prescribed projections. -/
theorem triangle_bound (A B C : Finset ℤ) :
    12 * (((A ×ˢ B).filter (fun z => z.1 + z.2 ∈ C)).card) ≤
      (A.card + B.card + C.card)^2 + 3 := by
  change 12 * (Planar.cells A B C).card ≤ _
  obtain ⟨hab,hac,hbc⟩ := Planar.product_bounds A B C
  by_cases ha : A.card ≤ B.card + C.card + 1
  · by_cases hb : B.card ≤ A.card + C.card + 1
    · by_cases hc : C.card ≤ A.card + B.card + 1
      · have ht := Planar.quadratic_bound C _ A B le_rfl ha hb hc
        linarith only [ht, two_mul_le_add_sq A.card B.card,
          two_mul_le_add_sq A.card C.card, two_mul_le_add_sq B.card C.card]
      · exact Planar.wide_bound (by omega) hab
    · rw [add_right_comm A.card B.card C.card]
      exact Planar.wide_bound (by omega) hac
  · rw [add_assoc A.card B.card C.card, add_comm A.card]
    exact Planar.wide_bound (by omega) hbc

/-- The corresponding rectangular estimate for two projections. -/
theorem rectangle_bound (A B : Finset ℤ) :
    4*(A ×ˢ B).card ≤ (A.card+B.card)^2 := by
  rw [card_product]
  linarith only [two_mul_le_add_sq A.card B.card]

end FCC

end PlanarPart
