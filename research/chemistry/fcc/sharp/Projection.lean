import Lattice

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section ProjectionPart

/-!
# Projection lower bound on the contact deficit
Fixing two coordinates selects a root line. Every contact belongs to
precisely one of the six families. Each occupied line has at least one
site that cannot start a forward contact, even when the line has gaps.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC

def proj (s : Finset Site) (i j : Fin 4) := s.image (fun x => (x i, x j))

def J (s : Finset Site) :=
  (proj s 0 1).card + (proj s 0 2).card + (proj s 0 3).card +
  (proj s 1 2).card + (proj s 1 3).card + (proj s 2 3).card

namespace Line

/-- An ordering of the four coordinates, certified through the sum functional. -/
def Order4 (i j k l : Fin 4) : Prop :=
  ∀ x : Site, level x = x i + x j + x k + x l

variable {i j k l : Fin 4} {s : Finset Site} {r : ℤ} {x y z : Site}

theorem norm_order (ho : Order4 i j k l) (x y : Site) :
    normSq x y = (x i - y i)^2 + (x j - y j)^2 + (x k - y k)^2 + (x l - y l)^2 :=
  ho (fun a => (x a - y a)^2)

noncomputable def fixed (s : Finset Site) (i j : Fin 4) :=
  (arrows s embed).filter (fun p => p.1 i = p.2 i ∧ p.1 j = p.2 j)

theorem mem_fixed :
    (x,y) ∈ fixed s i j ↔
      (x ∈ s ∧ y ∈ s ∧ sqDist (embed x) (embed y) = 1) ∧ (x i = y i ∧ x j = y j) := by
  rw [fixed, mem_filter, mem_arrows]

theorem swap (h : (x,y) ∈ fixed s i j) : (y,x) ∈ fixed s i j := by
  obtain ⟨⟨hx,hy,hd⟩,hi,hj⟩ := mem_fixed.mp h
  exact mem_fixed.mpr ⟨⟨hy,hx,(dist_comm_sq _ _).trans hd⟩,hi.symm,hj.symm⟩

theorem step (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r)
    (h : (x,y) ∈ fixed s i j) : (x k - y k)^2 = 1 := by
  obtain ⟨⟨hx,hy,hd⟩,hi,hj⟩ := mem_fixed.mp h
  have he := (hs _ hx).trans (hs _ hy).symm
  have hsq := (embed_contact he).mp hd
  rw [ho x, ho y] at he
  have hl : x l - y l = -(x k - y k) := by omega
  rw [norm_order ho, hi, hj, hl] at hsq
  linarith

theorem forward_step (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r)
    (h : (x,y) ∈ fixed s i j) (hk : x k < y k) : y k = x k + 1 := by
  have hsq := step ho hs h
  by_contra hn
  have : x k + 2 ≤ y k := by omega
  nlinarith

theorem dest_unique (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r)
    (hy : (x,y) ∈ fixed s i j) (hz : (x,z) ∈ fixed s i j)
    (hky : x k < y k) (hkz : x k < z k) : y = z := by
  have he := (forward_step ho hs hy hky).trans (forward_step ho hs hz hkz).symm
  obtain ⟨⟨_,hys,_⟩,hiy,hjy⟩ := mem_fixed.mp hy
  obtain ⟨⟨_,hzs,_⟩,hiz,hjz⟩ := mem_fixed.mp hz
  have hlev := (hs _ hys).trans (hs _ hzs).symm
  have hl := hlev
  rw [ho y, ho z] at hl
  have hly : y l = z l := by omega
  by_contra hn
  have hsq := normSq_ge_two hlev hn
  rw [norm_order ho, ← hiy, ← hiz, ← hjy, ← hjz, he, hly] at hsq
  norm_num at hsq

theorem two_sides (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r) :
    (fixed s i j).card = 2 * ((fixed s i j).filter fun p => p.1 k < p.2 k).card := by
  let P := fun p : Site × Site => p.1 k < p.2 k
  have h : ((fixed s i j).filter P).card = ((fixed s i j).filter fun p => ¬ P p).card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨swap hp, lt_asymm (show x k < y k from he)⟩
    · intro p _ q _ he
      simpa using congrArg Prod.swap he
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hn : x k ≠ y k := by
        intro hh
        have hsq := step ho hs hp
        rw [hh] at hsq
        norm_num at hsq
      change ¬ x k < y k at he
      exact ⟨(y,x), mem_filter.mpr ⟨swap hp, (show y k < x k by omega)⟩, rfl⟩
  have hc := card_filter_add_card_filter_not (s := fixed s i j) P
  rw [← h] at hc
  rw [two_mul]
  exact hc.symm

theorem line_bound (ho : Order4 i j k l) (hs : ∀ x ∈ s, level x = r) :
    (fixed s i j).card + 2 * (proj s i j).card ≤ 2 * s.card := by
  classical
  let P := fun x : Site => ∃ y ∈ s, x i = y i ∧ x j = y j ∧ x k < y k
  let A := s.filter P
  let B := s.filter (fun x => ¬ P x)
  have hA : ((fixed s i j).filter fun p => p.1 k < p.2 k).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      obtain ⟨⟨hx,hy,_⟩,hi,hj⟩ := mem_fixed.mp hp
      exact mem_filter.mpr ⟨hx,y,hy,hi,hj,hk⟩
    · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
      change x = z at he
      subst z
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      obtain ⟨hq,hk'⟩ := mem_filter.mp hq
      rw [dest_unique ho hs hp hq hk hk']
  have hB : (proj s i j).card ≤ B.card := by
    have hsub : proj s i j ⊆ proj B i j := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      let F := s.filter (fun y => y i = x i ∧ y j = x j)
      have hF : F.Nonempty := ⟨x, mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
      obtain ⟨y,hy,hmax⟩ := exists_max_image F (fun z => z k) hF
      obtain ⟨hy,hi,hj⟩ := mem_filter.mp hy
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,?_⟩, Prod.ext hi hj⟩
      rintro ⟨z,hz,hiz,hjz,hk⟩
      have hzF : z ∈ F := mem_filter.mpr ⟨hz,hiz.symm.trans hi,hjz.symm.trans hj⟩
      exact (not_lt_of_ge (hmax z hzF)) hk
    exact (card_le_card hsub).trans card_image_le
  have hab : A.card + B.card = s.card := card_filter_add_card_filter_not (s := s) P
  rw [two_sides ho hs]
  omega

theorem one_fixed (h : normSq x y = 2) :
    (if x 0 = y 0 ∧ x 1 = y 1 then 1 else 0) +
    (if x 0 = y 0 ∧ x 2 = y 2 then 1 else 0) +
    (if x 0 = y 0 ∧ x 3 = y 3 then 1 else 0) +
    (if x 1 = y 1 ∧ x 2 = y 2 then 1 else 0) +
    (if x 1 = y 1 ∧ x 3 = y 3 then 1 else 0) +
    (if x 2 = y 2 ∧ x 3 = y 3 then 1 else 0) = (1 : ℕ) := by
  unfold normSq at h
  have h0 := sq_nonneg (x 0 - y 0)
  have h1 := sq_nonneg (x 1 - y 1)
  have h2 := sq_nonneg (x 2 - y 2)
  have h3 := sq_nonneg (x 3 - y 3)
  have a := Neighbor.sq_values (a := x 0) (b := y 0) (by omega)
  have b := Neighbor.sq_values (a := x 1) (b := y 1) (by omega)
  have c := Neighbor.sq_values (a := x 2) (b := y 2) (by omega)
  have d := Neighbor.sq_values (a := x 3) (b := y 3) (by omega)
  rcases a with ⟨ha,ua⟩ | ⟨ha,ua⟩ <;> rcases b with ⟨hb,ub⟩ | ⟨hb,ub⟩ <;>
    rcases c with ⟨hc,uc⟩ | ⟨hc,uc⟩ <;> rcases d with ⟨hd,ud⟩ | ⟨hd,ud⟩ <;>
    simp [ha,hb,hc,hd] <;> omega

theorem partition (hs : ∀ x ∈ s, level x = r) :
    oriented s embed =
      (fixed s 0 1).card + (fixed s 0 2).card + (fixed s 0 3).card +
      (fixed s 1 2).card + (fixed s 1 3).card + (fixed s 2 3).card := by
  unfold oriented
  rw [card_eq_sum_ones]
  simp only [fixed, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,hd⟩ := mem_arrows.mp hp
  exact (one_fixed ((embed_contact ((hs _ hx).trans (hs _ hy).symm)).mp hd)).symm

end Line

theorem projection_bound {s : Finset Site} {r : ℤ} (h : ∀ x ∈ s, level x = r) :
    oriented s embed + 2 * J s ≤ 12 * s.card := by
  have h01 := Line.line_bound (show Line.Order4 0 1 2 3 from fun _ => rfl) h
  have h02 := Line.line_bound (show Line.Order4 0 2 1 3 by intro x; unfold level; ring) h
  have h03 := Line.line_bound (show Line.Order4 0 3 1 2 by intro x; unfold level; ring) h
  have h12 := Line.line_bound (show Line.Order4 1 2 0 3 by intro x; unfold level; ring) h
  have h13 := Line.line_bound (show Line.Order4 1 3 0 2 by intro x; unfold level; ring) h
  have h23 := Line.line_bound (show Line.Order4 2 3 0 1 by intro x; unfold level; ring) h
  rw [Line.partition h, J]
  linarith only [h01, h02, h03, h12, h13, h23]

end FCC

end ProjectionPart


section BalancePart

/-!
A discrete reflection moves all sites on the far side of a coordinate
difference plane to the near side whenever the reflected site is empty.
The identities below are valid on the full four-dimensional integer grid.
-/

namespace FCC
open Finset

def flipAt (i j : Fin 4) (d : ℤ) (x : Site) : Site :=
  fun k => if k = i then x j + d else if k = j then x i - d else x k

def Balanced (s : Finset Site) : Prop :=
  ∀ x ∈ s, ∀ i j : Fin 4, i ≠ j → ∀ d : ℤ, 0 < d → d < x i - x j → flipAt i j d x ∈ s

namespace Balance

variable {i j : Fin 4} (h : i ≠ j) (d : ℤ)

private theorem total (f : Site) : level f = ∑ k, f k := by
  simp only [Fin.sum_univ_succ, level]
  change f 0 + f 1 + f 2 + f 3 = f 0 + (f 1 + (f 2 + (f 3 + 0)))
  ring

include h

private theorem two (f g : Site) (he : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    level f - level g = f i - g i + (f j - g j) := by
  rw [total, total, ← sum_sub_distrib]
  have es : ({i,j} : Finset (Fin 4)) ⊆ univ := subset_univ _
  rw [← sum_subset es, sum_pair h]
  intro k _ hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact sub_eq_zero.mpr (he k hn.1 hn.2)

theorem invol : Function.Involutive (flipAt i j d) := by
  intro x
  funext k
  by_cases hi : k = i
  · subst k; simp [flipAt, h.symm]
  by_cases hj : k = j
  · subst k; simp [flipAt, h.symm]
  simp [flipAt, hi, hj]

theorem same_level (x : Site) : level (flipAt i j d x) = level x := by
  apply sub_eq_zero.mp
  rw [two h _ _ (by intros k hi hj; simp [flipAt,hi,hj])]
  simp [flipAt,h.symm]; ring

theorem dist_identity (x y : Site) :
    normSq (flipAt i j d x) y - normSq x y =
      2*(x i - x j - d)*(y i - y j - d) := by
  change level (fun k => (flipAt i j d x k - y k)^2) -
    level (fun k => (x k - y k)^2) = _
  rw [two h _ _ (by intros k hi hj; simp [flipAt,hi,hj])]
  simp only [flipAt, if_true, if_false, h.symm]
  ring

theorem isom (x y : Site) :
    normSq (flipAt i j d x) (flipAt i j d y) = normSq x y := by
  apply sub_eq_zero.mp
  change level (fun k => (flipAt i j d x k - flipAt i j d y k)^2) -
    level (fun k => (x k - y k)^2) = 0
  rw [two h _ _ (by intros k hi hj; simp [flipAt,hi,hj])]
  simp only [flipAt, if_true, if_false, h.symm]
  ring

theorem outer_flip (x : Site) (hx : d < x i - x j) :
    ¬ d < flipAt i j d x i - flipAt i j d x j := by
  simp only [flipAt, if_true, if_false, h.symm]
  omega

omit h in
private theorem nonpos_dist {x y : Site} (he : normSq x y ≤ 0) : x = y := by
  unfold normSq at he
  have hs (k : Fin 4) : 0 ≤ (x k - y k)^2 := sq_nonneg _
  funext k
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have k0 := hs 0
  have k1 := hs 1
  have k2 := hs 2
  have k3 := hs 3
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

/-- At unit distance, a pair on opposite open sides of the plane
has to consist of two reflected images of each other. -/
theorem crossing (x y : Site) (hx : d < x i - x j) (hy : ¬ d < y i - y j)
    (hc : normSq x y = 2) : flipAt i j d y = y ∨ flipAt i j d x = y := by
  by_cases hy' : y i - y j = d
  · left
    funext k
    unfold flipAt
    split
    · subst k; omega
    · split
      · subst k; omega
      · rfl
  right
  apply nonpos_dist
  have h1 : 1 ≤ x i - x j - d := by omega
  have h2 : 1 ≤ -(y i - y j - d) := by omega
  have h3 := mul_le_mul h1 h2 (by norm_num) (by omega)
  linarith only [dist_identity h d x y, h3, hc]

theorem energy_drop (hd : 0 < d) (x : Site) (hx : d < x i - x j) :
    (normSq (flipAt i j d x) 0).toNat < (normSq x 0).toNat := by
  have e := dist_identity h d x 0
  simp only [Pi.zero_apply] at e
  have hp : 0 < (x i - x j - d)*d := mul_pos (by omega) hd
  have hn (a : Site) : 0 ≤ normSq a 0 := by
    unfold normSq
    positivity
  have : normSq (flipAt i j d x) 0 < normSq x 0 := by linarith only [e,hp]
  have := hn (flipAt i j d x)
  omega

end Balance
end FCC

end BalancePart


section DivergencePart

/-!
# Discrete divergence on the four-coordinate lattice

A tetrahedron based one level down counts a directed boundary edge
whenever exactly its starting vertex is present. The cost of its occupied
indices is bounded by the corresponding supporting value of the crystal.
-/

namespace FCC.Transport
open Finset

def root (i j : Fin 4) : Site :=
  fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)

noncomputable def delta (s : Finset Site) (v : Site) (f : Site → ℝ) : ℝ :=
  ∑ x ∈ s, (f x - f (x-v))

def InW (Y : Site → Fin 4 → ℝ) (B : ℝ) : Prop :=
  ∀ x, (∑ i, Y x i) = 0 ∧ (∀ i, |Y x i| ≤ 3*B/2) ∧
    ∀ i j, i ≠ j → |Y x i + Y x j| ≤ 2*B

theorem root_self (i : Fin 4) : root i i = 0 := by
  ext k; simp [root]

theorem root_add (i j k : Fin 4) : root i j + root j k = root i k := by
  ext a; simp [root]

theorem root_sub (i j k : Fin 4) : root i j - root k j = root i k := by
  ext a; simp [root]

theorem root_neg (i j : Fin 4) : -root i j = root j i := by
  ext a; simp [root]

variable {s : Finset Site} {r : ℤ} {i j k l : Fin 4}

def ends (s : Finset Site) (i j : Fin 4) := s.filter fun x => x+root i j ∉ s

private theorem same_other (ho : Line.Order4 i j k l) (t : Fin 4) (hi : t ≠ i) (hj : t ≠ j) :
    t = k ∨ t = l := by
  by_contra! hn
  have h := ho (fun u => if t = u then 1 else 0)
  have h' : level (fun u => if t = u then 1 else 0) = 1 := by
    fin_cases t <;> decide
  simp only [hi, hj, hn.1, hn.2, h', if_false] at h
  omega

private theorem end_extreme {x y : Site}
    (hs : ∀ z ∈ s, level z = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j) (hx : x ∈ ends s i j)
    (hy : y ∈ s) (hk : x k = y k) (hl : x l = y l) : y i ≤ x i := by
  obtain ⟨hxs, hxn⟩ := mem_filter.mp hx
  have hsum := (hs _ hxs).trans (hs _ hy).symm
  rw [ho x, ho y] at hsum
  have hgap : x j - x i ≤ 1 := by
    by_contra! hg
    have hmem := hb x hxs j i hne.symm (x j - x i - 1) (by omega) (by omega)
    apply hxn
    convert hmem using 1
    ext t
    by_cases ht : t = i
    · subst t; simp [root, flipAt, hne]; omega
    by_cases hu : t = j
    · subst t; simp [root, flipAt, hne.symm]; omega
    simp [root, flipAt, ht, hu]
  by_contra! h
  apply hxn
  by_cases hstep : y i = x i + 1
  · have he : x + root i j = y := by
      ext t
      by_cases ht : t = i
      · subst t; simp [root,hne,hstep]
      by_cases hu : t = j
      · subst t; simp [root,hne.symm]; omega
      simp [root,ht,hu]
      rcases same_other ho t ht hu with rfl | rfl <;> assumption
    rwa [he]
  · have hmem := hb y hy i j hne (x i + 1 - y j) (by omega) (by omega)
    convert hmem using 1
    ext t
    by_cases ht : t = i
    · subst t; simp [root, flipAt, hne]
    by_cases hu : t = j
    · subst t; simp [root, flipAt, hne.symm]; omega
    simp [root, flipAt, ht, hu]
    rcases same_other ho t ht hu with rfl | rfl <;> assumption

theorem ends_bound (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j) :
    (ends s i j).card ≤ (proj s k l).card := by
  apply card_le_card_of_injOn (fun x => (x k,x l))
  · intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  · intro x hx y hy he
    have hk : x k = y k := congrArg Prod.fst he
    have hl : x l = y l := congrArg Prod.snd he
    have hxs := (mem_filter.mp hx).1
    have hys := (mem_filter.mp hy).1
    have hi := end_extreme hs hb ho hne hx hys hk hl
    have hi' := end_extreme hs hb ho hne hy hxs hk.symm hl.symm
    have hsum := (hs _ hxs).trans (hs _ hys).symm
    rw [ho x, ho y] at hsum
    ext t
    by_cases h : t = i
    · subst t; omega
    by_cases h' : t = j
    · subst t; omega
    rcases same_other ho t h h' with rfl | rfl <;> assumption

private def baseSet (s : Finset Site) : Finset Site :=
  univ.biUnion (fun i : Fin 4 => s.image (fun x => x-root i 3))

private theorem base_mem {x : Site} (hx : x ∈ s) (i : Fin 4) :
    x-root i 3 ∈ baseSet s :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩

private theorem vertex_reindex (s : Finset Site) (Y : Site → Fin 4 → ℝ) (i : Fin 4) :
    (∑ t ∈ baseSet s, if t+root i 3 ∈ s then Y t i else 0) =
    ∑ x ∈ s, Y (x-root i 3) i := by
  rw [← sum_filter]
  apply sum_bij (fun t _ => t+root i 3)
  · intro t ht; exact (mem_filter.mp ht).2
  · intro t _ t' _ h; exact add_right_cancel h
  · intro x hx
    refine ⟨x-root i 3, mem_filter.mpr ⟨base_mem hx i,?_⟩, sub_add_cancel _ _⟩
    simpa using hx
  · intro t _; simp

private noncomputable def direct (s : Finset Site) (t : Site) (i j : Fin 4) : ℝ :=
  if t+root i 3 ∈ s ∧ t+root j 3 ∉ s then 1 else 0

private theorem direct_sum (s : Finset Site) (i j : Fin 4) :
    (∑ t ∈ baseSet s, direct s t i j) = ((ends s j i).card : ℝ) := by
  unfold direct
  rw [sum_boole]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply card_bij (fun t _ => t+root i 3)
  · intro t ht
    obtain ⟨_,ha,hb⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ha,?_⟩
    have he : root i 3 + root j i = root j 3 := by rw [add_comm,root_add]
    rwa [add_assoc,he]
  · intro t _ t' _ h
    exact add_right_cancel h
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    refine ⟨x-root i 3, mem_filter.mpr ⟨base_mem ha i,by simpa using ha,?_⟩, sub_add_cancel _ _⟩
    rwa [sub_add_eq_add_sub, add_sub_assoc, root_sub]

private noncomputable def cut (s : Finset Site) (t : Site) (i j : Fin 4) : ℝ :=
  (direct s t i j + direct s t j i)/2

private theorem cut_sum (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j) :
    (∑ t ∈ baseSet s, cut s t i j) ≤ ((proj s k l).card : ℝ) := by
  have hoj : Line.Order4 j i k l := by intro x; rw [ho x, add_comm (x j)]
  have ha : ((ends s i j).card : ℝ) ≤ (proj s k l).card := by
    exact_mod_cast ends_bound hs hb ho hne
  have hb' : ((ends s j i).card : ℝ) ≤ (proj s k l).card := by
    exact_mod_cast ends_bound hs hb hoj hne.symm
  unfold cut
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, direct_sum]
  linarith only [ha,hb']

private noncomputable def totalCut (s : Finset Site) (t : Site) :=
  cut s t 0 1 + cut s t 0 2 + cut s t 0 3 + cut s t 1 2 + cut s t 1 3 + cut s t 2 3

private theorem total_bound (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) :
    (∑ t ∈ baseSet s, totalCut s t) ≤ (J s : ℝ) := by
  have h01 := cut_sum hs hb (show Line.Order4 0 1 2 3 from fun _ => rfl) (by decide)
  have h02 := cut_sum hs hb (show Line.Order4 0 2 1 3 by intro x; unfold level; ring) (by decide)
  have h03 := cut_sum hs hb (show Line.Order4 0 3 1 2 by intro x; unfold level; ring) (by decide)
  have h12 := cut_sum hs hb (show Line.Order4 1 2 0 3 by intro x; unfold level; ring) (by decide)
  have h13 := cut_sum hs hb (show Line.Order4 1 3 0 2 by intro x; unfold level; ring) (by decide)
  have h23 := cut_sum hs hb (show Line.Order4 2 3 0 1 by intro x; unfold level; ring) (by decide)
  simp only [totalCut, sum_add_distrib, J, Nat.cast_add]
  linarith only [h01,h02,h03,h12,h13,h23]

set_option maxHeartbeats 1200000 in
private theorem support (s : Finset Site) (t : Site) {Y : Site → Fin 4 → ℝ} {B : ℝ}
    (hY : InW Y B) :
    -(∑ i, if t + root i 3 ∈ s then Y t i else 0) ≤ B * totalCut s t := by
  obtain ⟨he,hs,hp⟩ := hY t
  rw [Fin.sum_univ_four] at he ⊢
  have ha := abs_le.mp (hs 0)
  have hb := abs_le.mp (hs 1)
  have hc := abs_le.mp (hs 2)
  have hd := abs_le.mp (hs 3)
  have ha01 := abs_le.mp (hp 0 1 (by decide))
  have ha02 := abs_le.mp (hp 0 2 (by decide))
  have ha03 := abs_le.mp (hp 0 3 (by decide))
  by_cases h0 : t+root 0 3 ∈ s <;> by_cases h1 : t+root 1 3 ∈ s <;>
    by_cases h2 : t+root 2 3 ∈ s <;> by_cases h3 : t+root 3 3 ∈ s <;>
    simp [totalCut, cut, direct, h0,h1,h2,h3] <;> linarith

theorem divergence {Y : Site → Fin 4 → ℝ} {B : ℝ}
    (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) (hB : 0 ≤ B) (hY : InW Y B) :
    (∑ i : Fin 4, delta s (root i 3) (fun x => Y x i)) ≤ B * J s := by
  calc
    _ = -(∑ t ∈ baseSet s, ∑ i, if t+root i 3 ∈ s then Y t i else 0) := by
      unfold delta
      simp only [sum_sub_distrib]
      rw [sum_comm (s := univ) (t := s), sum_comm (s := baseSet s) (t := univ)]
      simp only [vertex_reindex, (fun x => (hY x).1), sum_const_zero, zero_sub]
    _ ≤ B*(∑ t ∈ baseSet s, totalCut s t) := by
      rw [← sum_neg_distrib, mul_sum]
      exact sum_le_sum fun t _ => support s t hY
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_bound hs hb) hB

private theorem vertex_reindex' (s : Finset Site) (f : Site → ℝ) (i j : Fin 4) :
    (∑ t ∈ baseSet s, if t+root i 3 ∈ s then f (t+root j 3) else 0) =
    ∑ x ∈ s, f (x-root i j) := by
  have he (x : Site) : x - root i 3 + root j 3 = x - root i j := by
    rw [← root_sub i 3 j, sub_sub_eq_add_sub, sub_add_eq_add_sub]
  simpa only [he] using vertex_reindex s (fun t _ => f (t+root j 3)) i

theorem delta_abs (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    (ho : Line.Order4 i j k l) (hne : i ≠ j)
    {f : Site → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    |delta s (root i j) f| ≤ 2*M*(proj s k l).card := by
  have hj : (∑ t ∈ baseSet s, if t+root j 3 ∈ s then f (t+root j 3) else 0) =
      ∑ x ∈ s, f x := by simpa only [root_self, sub_zero] using vertex_reindex' s f j j
  rw [delta, sum_sub_distrib, ← hj, ← vertex_reindex' s f i j, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (cut_sum hs hb ho hne) (show 0 ≤ 2*M by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have h := hf (t + root j 3)
  by_cases hi : t + root i 3 ∈ s <;> by_cases hj' : t + root j 3 ∈ s <;>
    simp [cut, direct, hi, hj'] <;> linarith

noncomputable def grouped (s : Finset Site) (Y : Site → Fin 4 → ℝ) : ℝ :=
  delta s (root 1 3) (fun x => Y x 0 + Y x 1) +
  delta s (root 0 1) (fun x => Y x 0) + delta s (root 2 3) (fun x => Y x 2)

def shift (Y : Site → Fin 4 → ℝ) (u : Site) := fun x => Y (x-u)

theorem InW.shift {Y : Site → Fin 4 → ℝ} {B : ℝ} (hY : InW Y B) (u : Site) :
    InW (Transport.shift Y u) B := fun x => hY (x-u)

private theorem grouped_eq (s : Finset Site) (Y : Site → Fin 4 → ℝ) :
    grouped s Y = (∑ i,delta s (root i 3) (fun x => Y x i)) +
    delta s (root 0 1) (fun x=>Y x 0) - delta s (root 0 1) (fun x=>Y (x-root 1 3) 0) := by
  rw [Fin.sum_univ_four, grouped]
  simp only [delta, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [root_self,sub_zero,sub_sub,root_add]
  ring

theorem delta_add (s : Finset Site) (u v : Site) (f : Site → ℝ) :
    delta s (u+v) f = delta s u f + delta s v (fun x => f (x-u)) := by
  simp only [delta, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [sub_sub, add_comm v]
  ring

theorem delta01 (hs : ∀ x ∈ s, level x = r) (hb : Balanced s)
    {f : Site → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    |delta s (root 0 1) f| ≤ M * J s := by
  have ha := delta_abs hs hb (show Line.Order4 0 1 2 3 from fun _ => rfl) (by decide) hM hf
  have hb' : |delta s (root 0 1) f| ≤ 2*M*(proj s 1 3).card + 2*M*(proj s 0 3).card := by
    rw [← root_add 0 2 1, delta_add]
    apply (abs_add_le _ _).trans
    exact add_le_add
      (delta_abs hs hb (show Line.Order4 0 2 1 3 by intro x; unfold level; ring) (by decide) hM hf)
      (delta_abs hs hb (show Line.Order4 2 1 0 3 by intro x; unfold level; ring) (by decide) hM
        (fun x => hf (x-root 0 2)))
  have hc : 0 ≤ M * ((proj s 0 1).card + (proj s 0 2).card + (proj s 1 2).card : ℝ) :=
    by positivity
  simp only [J,Nat.cast_add]
  linarith only [ha,hb',hc]

theorem shift_succ (Y : Site → Fin 4 → ℝ) (u : Site) (n : ℕ) (x : Site) :
    shift Y (n • u) (x-u) = shift Y ((n+1) • u) x := by
  unfold shift
  rw [sub_sub, add_comm u, succ_nsmul]

theorem grouped_divergence {Y : Site → Fin 4 → ℝ} {B : ℝ}
    (hs : ∀ x ∈ s, level x = r) (hb : Balanced s) (hB : 0 ≤ B) (hY : InW Y B) (R : ℕ) :
    (∑ n ∈ range R, grouped s (shift Y (n • root 1 3))) ≤
      ((R : ℝ)+3) * B * J s := by
  let F := fun n : ℕ => delta s (root 0 1) (fun x => shift Y (n • root 1 3) x 0)
  have hF (n : ℕ) : |F n| ≤ 3*B/2 * J s :=
    delta01 hs hb (by positivity) (fun x => ((hY.shift (n • root 1 3) x).2.1 0))
  have aux (n : ℕ) : grouped s (shift Y (n • root 1 3)) ≤ B * J s - (F (n+1) - F n) := by
    rw [grouped_eq]
    simp only [shift_succ]
    have h := divergence hs hb hB (hY.shift (n • root 1 3))
    unfold F
    linarith
  apply (sum_le_sum (fun n _ => aux n)).trans
  rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul]
  linarith only [(abs_le.mp (hF R)).1,(abs_le.mp (hF 0)).2]

end FCC.Transport

end DivergencePart
