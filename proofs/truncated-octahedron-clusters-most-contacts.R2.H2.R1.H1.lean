import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1

-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/reductions/truncated-octahedron-clusters-most-contacts.R2.lean
-- Credit: @drdedge for the parent interface and the paired layer score.

/-!
# Gluing lattice interfaces

Translate the second layer pair. On the forbidden translations A−X
there is always an exposed neighbor. A double hit is possible as soon
as one patch has an internal edge. Overlaps of the upper layers can
be repaired by padding. For a singleton in the upper layer we use
a separate row count to detect whether one new contact is guaranteed.
-/

namespace LayerGluing

namespace Interface
open Finset
noncomputable section

abbrev Site := ℤ × ℤ
abbrev Tile := Finset Site

def C (A B : Tile) (v : Site) : ℝ :=
  ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0

def inside (A : Tile) : ℝ := C A A (1,0) + C A A (0,1) + C A A (1,-1)
def bonds (A B : Tile) : ℝ := C B A (0,0) + C B A (1,0) + C B A (0,1)
def score (A B : Tile) : ℝ := inside A + bonds A B

def move (A : Tile) (t : Site) := A.image (· + t)
def Dirs : Tile := {(1,0),(0,1),(1,-1)}
def signed : Tile := {(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)}
def edge (A : Tile) := ∃ a ∈ A, ∃ v ∈ Dirs, a + v ∈ A

variable {A B X Y : Tile} {v t : Site}

lemma C_nonneg (A B : Tile) (v : Site) : 0 ≤ C A B v :=
  sum_nonneg fun _ _ => by split <;> norm_num

lemma C_upper (A B : Tile) (v : Site) : C A B v ≤ A.card := by
  have h : C A B v ≤ ∑ _ ∈ A, (1:ℝ) := sum_le_sum (fun x _ => by split <;> norm_num)
  simpa using h

lemma C_count (A B : Tile) (v : Site) :
    C A B v = ((A.filter fun x => x + v ∈ B).card : ℝ) := by
  simp [C]

lemma C_rev (A B : Tile) (v : Site) : C A B v = C B A (-v) := by
  simp only [C, ← sum_filter]
  refine sum_bij' (fun x _ => x + v) (fun x _ => x + -v) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨b,by simpa using a⟩
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨b,by simpa using a⟩
  all_goals intros; simp

lemma C_at {x : Site} (a : x ∈ A) (b : x+v ∈ B) : 1 ≤ C A B v := by
  rw [C_count]
  have h := card_pos.mpr (show (A.filter fun y => y + v ∈ B).Nonempty from
    ⟨x,mem_filter.mpr ⟨a,b⟩⟩)
  exact_mod_cast h

lemma C_mono (h : A ⊆ X) (B : Tile) (v : Site) : C A B v ≤ C X B v := by
  rw [C_count,C_count]
  exact_mod_cast card_le_card (filter_subset_filter _ h)

lemma C_union (A X B : Tile) (h : Disjoint A X) (v : Site) :
    C (A ∪ X) B v = C A B v + C X B v := sum_union h

lemma C_union_right (A X B : Tile) (h : Disjoint A X) (v : Site) :
    C B (A ∪ X) v = C B A v + C B X v := by
  rw [C_rev, C_union A X B h, ← C_rev B A v, ← C_rev B X v]

@[simp] lemma mem_move (a : Site) (t : Site) (A : Tile) :
    a+t ∈ move A t ↔ a ∈ A := by simp [move]

@[simp] lemma card_move (A : Tile) (t : Site) : (move A t).card = A.card :=
  card_image_of_injective _ (add_left_injective t)

lemma C_move (A B : Tile) (t v : Site) : C (move A t) (move B t) v = C A B v := by
  unfold C
  conv_lhs => arg 1; unfold move
  rw [sum_image (add_left_injective t).injOn]
  exact sum_congr rfl fun x _ => by simp only [add_right_comm x t v, mem_move]

lemma score_move (A B : Tile) (t : Site) : score (move A t) (move B t) = score A B := by
  simp only [score,inside,bonds,C_move]

end
end Interface

namespace Interface
open Finset
noncomputable section

variable {A B X Y S : Tile} {v t : Site}

def touch (S : Tile) (t : Site) : ℝ := ∑ v ∈ signed, if t+v ∈ S then (1:ℝ) else 0

lemma hit_one (h : S.Nonempty) : ∃ t ∉ S, 1 ≤ touch S t := by
  obtain ⟨a,ha,hs⟩ := S.exists_max_image (fun x => x.1) h
  let t := a+(1,0)
  have d : t ∉ S := by
    intro he
    have := hs t he
    simp [t] at this
  refine ⟨t,d,?_⟩
  have u : ({(-1,0)} : Tile) ⊆ signed := by decide
  have v : t+(-1,0) = a := by ext <;> simp [t]
  have upper := sum_le_sum_of_subset_of_nonneg u (f := fun w => if t+w ∈ S then (1:ℝ) else 0)
    (fun _ _ _ => by split <;> norm_num)
  simpa only [touch,sum_singleton,v,if_pos ha] using upper

lemma touch_two {u w : Site} (hs : u ∈ signed) (ht : w ∈ signed)
    (hne : u ≠ w) (hu : t+u ∈ S) (hw : t+w ∈ S) : 2 ≤ touch S t := by
  have sub : ({u,w} : Tile) ⊆ signed := by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
  have l := sum_le_sum_of_subset_of_nonneg sub (f := fun v => if t+v ∈ S then (1:ℝ) else 0)
    (fun _ _ _ => by split <;> norm_num)
  rw [sum_insert (by simpa using hne),sum_singleton,if_pos hu,if_pos hw,one_add_one_eq_two] at l
  exact l

/-- Move a unit edge as far as possible along the second side of
a unit triangle. One of the next two sites is outside the set. -/
lemma hit_two (h : edge S) : ∃ t ∉ S, 2 ≤ touch S t := by
  obtain ⟨a,ha,v,hv,hav⟩ := h
  obtain ⟨w,h0,h1,h2,h3,h4,h5⟩ : ∃ w : Site, 0 < w.1+w.2 ∧
      -w ∈ signed ∧ v-w ∈ signed ∧ -v ∈ signed ∧ -w ≠ v-w ∧ -w ≠ -v := by
    simp [Dirs] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨(0,1),by decide⟩
    · exact ⟨(1,0),by decide⟩
    · exact ⟨(1,0),by decide⟩
  let F := S.filter fun s => s+v ∈ S
  obtain ⟨b,hb,m⟩ := F.exists_max_image (fun s => s.1 + s.2)
    ⟨a,mem_filter.mpr ⟨ha,hav⟩⟩
  obtain ⟨bs,be⟩ := mem_filter.mp hb
  by_cases r : b+w ∈ S
  · have no : b+w+v ∉ S := by
      intro e
      have := m (b+w) (mem_filter.mpr ⟨r,e⟩)
      simp only [Prod.fst_add,Prod.snd_add] at this
      omega
    refine ⟨b+w+v,no,touch_two h1 h3 h5 ?_ ?_⟩
    · rwa [show b+w+v+-w=b+v by abel]
    · simpa using r
  · refine ⟨b+w,r,touch_two h1 h2 h4 ?_ ?_⟩
    · simpa using bs
    · rwa [show b+w+(v-w)=b+v by abel]

def clashes (A X : Tile) := image₂ (· - ·) A X

lemma mem_clashes : t ∈ clashes A X ↔ ∃ a ∈ A, ∃ x ∈ X, a-x = t := mem_image₂

lemma clashA (h : edge A) (k : X.Nonempty) : edge (clashes A X) := by
  obtain ⟨a,ha,v,hv,hw⟩ := h
  obtain ⟨x,hx⟩ := k
  exact ⟨a-x,mem_clashes.mpr ⟨a,ha,x,hx,rfl⟩,v,hv,
    mem_clashes.mpr ⟨a+v,hw,x,hx,by abel⟩⟩

lemma clashX (h : A.Nonempty) (k : edge X) : edge (clashes A X) := by
  obtain ⟨x,hx,v,hv,hw⟩ := k
  obtain ⟨a,ha⟩ := h
  exact ⟨a-(x+v),mem_clashes.mpr ⟨a,ha,x+v,hw,rfl⟩,v,hv,
    mem_clashes.mpr ⟨a,ha,x,hx,by abel⟩⟩

lemma no_clash (h : t ∉ clashes A X) : Disjoint A (move X t) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hy ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact h (mem_clashes.mpr ⟨x+t,hy,x,hx,by abel⟩)

end
end Interface

namespace Interface
open Finset
noncomputable section
variable {A B X Y S : Tile} {v t : Site}

lemma clash_bound (A X : Tile) (t v : Site) :
    (if t+v ∈ clashes A X then (1:ℝ) else 0) ≤ C (move X t) A v := by
  split
  · rename_i h
    obtain ⟨a,ha,x,hx,h⟩ := mem_clashes.mp h
    apply C_at ((mem_move x t X).mpr hx)
    rwa [show x+t+v=a by rw [add_assoc,← h]; abel]
  · exact C_nonneg _ _ _

lemma inside_union (h : t ∉ clashes A X) :
    inside A + inside X + touch (clashes A X) t ≤ inside (A ∪ move X t) := by
  have d := no_clash h
  have part (v : Site) :
      C A A v + C X X v + (if t+v ∈ clashes A X then (1:ℝ) else 0) +
        (if t+-v ∈ clashes A X then (1:ℝ) else 0) ≤
        C (A ∪ move X t) (A ∪ move X t) v := by
    rw [C_union _ _ _ d,C_union_right _ _ _ d,C_union_right _ _ _ d,C_move,
      C_rev A (move X t)]
    linarith only [clash_bound A X t v, clash_bound A X t (-v)]
  have h1 := part (1,0)
  have h2 := part (0,1)
  have h3 := part (1,-1)
  rw [show -((1,0) : Site) = (-1,0) from rfl] at h1
  rw [show -((0,1) : Site) = (0,-1) from rfl] at h2
  rw [show -((1,-1) : Site) = (-1,1) from rfl] at h3
  unfold touch signed inside
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  linarith only [h1,h2,h3]

lemma bonds_mono (A : Tile) (h : B ⊆ Y) : bonds A B ≤ bonds A Y := by
  exact add_le_add (add_le_add (C_mono h _ _) (C_mono h _ _)) (C_mono h _ _)

lemma bonds_union (d : Disjoint A X) (B Y : Tile) :
    bonds A B + bonds X Y ≤ bonds (A ∪ X) (B ∪ Y) := by
  have a := bonds_mono A (subset_union_left (s₂ := Y) (s₁ := B))
  have b := bonds_mono X (subset_union_right (s₂ := Y) (s₁ := B))
  simp only [bonds,C_union_right A X _ d]
  unfold bonds at a b
  linarith only [a,b]

lemma enlarge (B : Tile) (k : ℕ) (h : B.card ≤ k) :
    ∃ W : Tile, B ⊆ W ∧ W.card = k := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨B,Subset.rfl,rfl⟩
  | succ i _ ih =>
    obtain ⟨W,hw,hc⟩ := ih
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset W
    exact ⟨insert x W,hw.trans (subset_insert x W),by rw [card_insert_of_notMem hx,hc]⟩

lemma join_at (B Y : Tile) (h : t ∉ clashes A X) :
    ∃ U V : Tile, U.card = A.card + X.card ∧ V.card = B.card + Y.card ∧
      score A B + score X Y + touch (clashes A X) t ≤ score U V := by
  have hxy : (B ∪ move Y t).card ≤ B.card + Y.card := by
    simpa only [card_move] using card_union_le B (move Y t)
  obtain ⟨V,hv,hc⟩ := enlarge _ _ hxy
  refine ⟨A ∪ move X t,V,by rw [card_union_of_disjoint (no_clash h),card_move],hc,?_⟩
  have ha := inside_union h
  have hb := (bonds_union (no_clash h) B (move Y t)).trans (bonds_mono _ hv)
  simp only [bonds,C_move] at hb
  unfold score bonds
  linarith only [ha,hb]

lemma join_rich (B Y : Tile) (a : A.Nonempty) (x : X.Nonempty) (h : edge A ∨ edge X) :
    ∃ U V : Tile, U.card = A.card + X.card ∧ V.card = B.card + Y.card ∧
      score A B + score X Y + 2 ≤ score U V := by
  have f : edge (clashes A X) := h.elim (fun r => clashA r x) (clashX a)
  obtain ⟨t,ht,hu⟩ := hit_two f
  obtain ⟨U,V,cu,cv,l⟩ := join_at B Y ht
  exact ⟨U,V,cu,cv,by linarith⟩

end
end Interface

namespace Interface
open Finset
noncomputable section
variable {A B X Y : Tile} {v t : Site}

lemma missing (h : C B A v < A.card) : ∃ y ∉ B, y+v ∈ A := by
  rw [C_rev] at h
  by_contra! bad
  have all (x : Site) (hx : x ∈ A) : x + -v ∈ B := by
    by_contra no
    exact bad _ no (by simpa using hx)
  have he : C A B (-v) = A.card := by
    rw [C_count,filter_true_of_mem all]
  exact (ne_of_lt h) he

lemma singleton_gain {y : Site} (h : y ∈ A ∨ y+(1,0) ∈ A ∨ y+(0,1) ∈ A) :
    1 ≤ bonds A {y} := by
  have h1 := C_nonneg {y} A (0,0)
  have h2 := C_nonneg {y} A (1,0)
  have h3 := C_nonneg {y} A (0,1)
  have hy : y ∈ ({y} : Tile) := mem_singleton_self _
  unfold bonds
  rcases h with a|a|a
  · have b : y+(0,0) ∈ A := by change y+0 ∈ A; simpa
    linarith only [C_at hy b,h2,h3]
  · linarith only [C_at hy a,h1,h3]
  · linarith only [C_at hy a,h1,h2]

lemma bonds_insert (A : Tile) (y : Site) (h : y ∉ B) :
    bonds A (insert y B) = bonds A B + bonds A {y} := by
  have d : Disjoint ({y} : Tile) B := by simp [h]
  rw [show insert y B = {y} ∪ B from rfl]
  simp only [bonds,C_union _ _ _ d]
  ring

lemma add_b (A B : Tile) :
    ∃ V : Tile, V.card = B.card + 1 ∧
      min (bonds A B+1) (3*A.card) ≤ bonds A V := by
  by_cases h : bonds A B < 3 * A.card
  · obtain ⟨y,hy,hh⟩ : ∃ y ∉ B, y ∈ A ∨ y+(1,0) ∈ A ∨ y+(0,1) ∈ A := by
      have l : C B A (0,0) < A.card ∨ C B A (1,0) < A.card ∨ C B A (0,1) < A.card := by
        unfold bonds at h
        by_contra! e
        linarith
      rcases l with t | t | t
      · obtain ⟨y,a,b⟩ := missing t
        change y+0 ∈ A at b
        exact ⟨y,a,Or.inl (by simpa using b)⟩
      · obtain ⟨y,a,b⟩ := missing t
        exact ⟨y,a,Or.inr (Or.inl b)⟩
      · obtain ⟨y,a,b⟩ := missing t
        exact ⟨y,a,Or.inr (Or.inr b)⟩
    refine ⟨insert y B,card_insert_of_notMem hy, (min_le_left _ _).trans ?_⟩
    rw [bonds_insert _ _ hy]
    exact add_le_add le_rfl (singleton_gain hh)
  · obtain ⟨V,hv,hc⟩ := enlarge B (B.card+1) (by omega)
    exact ⟨V,hc, (min_le_right _ _).trans ((le_of_not_gt h).trans (bonds_mono A hv))⟩

lemma many_b (A : Tile) (m : ℕ) : ∃ B : Tile, B.card = m ∧
    min (m:ℝ) (3*A.card) ≤ bonds A B := by
  induction m with
  | zero => exact ⟨∅,rfl,by simp [bonds,C]⟩
  | succ k ih =>
    obtain ⟨B,hb,he⟩ := ih
    obtain ⟨V,hv,hh⟩ := add_b A B
    refine ⟨V,by omega,le_trans ?_ hh⟩
    apply le_min _ (min_le_right _ _)
    rw [Nat.cast_succ]
    rcases le_total (k:ℝ) (3*A.card) with e | e
    · rw [min_eq_left e] at he
      exact (min_le_left _ _).trans (add_le_add he le_rfl)
    · rw [min_eq_right e] at he
      exact (min_le_right _ _).trans (by linarith)

lemma few_cross (h : ¬edge A) (B : Tile) : bonds A B ≤ B.card := by
  have pt (y : Site) :
      (if y+(0,0) ∈ A then (1:ℝ) else 0) + (if y+(1,0) ∈ A then (1:ℝ) else 0)
        + (if y+(0,1) ∈ A then (1:ℝ) else 0) ≤ 1 := by
    have no (z v : Site) (a : z ∈ A) (b : v ∈ Dirs) : z+v ∉ A :=
      fun c => h ⟨z,a,v,b,c⟩
    have l : y+(0,0) ∈ A → y+(1,0) ∉ A := fun a => no y _ (by change y+0 ∈ A at a; simpa using a) (by decide)
    have m : y+(0,0) ∈ A → y+(0,1) ∉ A := fun a => no y _ (by change y+0 ∈ A at a; simpa using a) (by decide)
    have n : y+(0,1) ∈ A → y+(1,0) ∉ A := by
      intro a
      have t := no (y+(0,1)) (1,-1) a (by decide)
      rwa [add_assoc,show ((0,1):Site)+(1,-1)=(1,0) from rfl] at t
    split_ifs <;> norm_num
    all_goals tauto
  have t := sum_le_sum (s := B) fun y _ => pt y
  simpa only [bonds,C,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using t

end
end Interface

namespace Interface
open Finset
noncomputable section
variable {A B X Y : Tile} {v t : Site}

lemma C_empty (h : ¬edge A) (hv : v ∈ Dirs) : C A A v = 0 := by
  apply sum_eq_zero
  intro x hx
  exact if_neg (fun a => h ⟨x,hx,v,hv,a⟩)

lemma inside_zero (h : ¬edge A) : inside A = 0 := by
  unfold inside
  rw [C_empty h (by decide),C_empty h (by decide),C_empty h (by decide)]
  norm_num

lemma inside_nonneg (A : Tile) : 0 ≤ inside A :=
  add_nonneg (add_nonneg (C_nonneg _ _ _) (C_nonneg _ _ _)) (C_nonneg _ _ _)

lemma bonds_cap (A B : Tile) : bonds A B ≤ 3*A.card := by
  have p (v : Site) : C B A v ≤ A.card := by rw [C_rev]; exact C_upper _ _ _
  unfold bonds
  linarith only [p (0,0),p (1,0),p (0,1)]

lemma with_edge (a : 2 ≤ A.card) (B : Tile) :
    ∃ U V : Tile, U.card = A.card ∧ V.card = B.card ∧ edge U ∧ score A B ≤ score U V := by
  by_cases h : edge A
  · exact ⟨A,B,rfl,rfl,h,le_rfl⟩
  have n : ({(0,0),(1,0)} : Tile).card ≤ A.card := le_trans (by decide : _ ≤ 2) a
  obtain ⟨U,hu,hc⟩ := enlarge _ _ n
  have he : edge U := by
    exact ⟨(0,0),hu (by decide),(1,0),by decide,hu (by decide)⟩
  obtain ⟨V,hv,hw⟩ := many_b U B.card
  refine ⟨U,V,hc,hv,he,?_⟩
  have b := le_min (few_cross h B) (bonds_cap A B)
  rw [hc] at hw
  unfold score
  rw [inside_zero h]
  exact add_le_add (inside_nonneg U) (b.trans hw)

/-- Lattice gluing with one charged layer and one uncharged layer. -/
theorem join (A B X Y : Tile) (a : 0 < A.card) (x : 0 < X.card) :
    ∃ U V : Tile, U.card = A.card + X.card ∧ V.card = B.card + Y.card ∧
      score A B + score X Y + (if A.card + X.card = 2 then 1 else 2) ≤ score U V := by
  have ha := card_pos.mp a
  have hx := card_pos.mp x
  by_cases p : A.card + X.card = 2
  · have h : (clashes A X).Nonempty := by
      obtain ⟨r,hr⟩ := ha
      obtain ⟨s,hs⟩ := hx
      exact ⟨r-s,mem_clashes.mpr ⟨r,hr,s,hs,rfl⟩⟩
    obtain ⟨t,ht,he⟩ := hit_one h
    obtain ⟨U,V,cu,cv,l⟩ := join_at B Y ht
    rw [if_pos p]
    exact ⟨U,V,cu,cv,(add_le_add le_rfl he).trans l⟩
  rw [if_neg p]
  rcases (show 2 ≤ A.card ∨ 2 ≤ X.card by omega) with q|q
  · obtain ⟨K,L,hk,hl,he,hw⟩ := with_edge q B
    obtain ⟨U,V,cu,cv,l⟩ := join_rich L Y (A := K) (by rw [← card_pos,hk]; exact a) hx (Or.inl he)
    exact ⟨U,V,by rw [cu,hk],by rw [cv,hl],by linarith only [hw,l]⟩
  · obtain ⟨K,L,hk,hl,he,hw⟩ := with_edge q Y
    obtain ⟨U,V,cu,cv,l⟩ := join_rich B L ha (X := K) (by rw [← card_pos,hk]; exact x) (Or.inr he)
    exact ⟨U,V,by rw [cu,hk],by rw [cv,hl],by linarith only [hw,l]⟩

end
end Interface

namespace Interface
open Finset

def cover (A : Tile) : Tile := A ∪ move A (-1,0) ∪ move A (0,-1)

lemma shifted {A : Tile} (z v : Site) : z ∈ move A (-v) ↔ z+v ∈ A := by
  simpa only [add_neg_cancel_right] using mem_move (z+v) (-v) A

lemma mem_cover {A : Tile} {z : Site} :
    z ∈ cover A ↔ z ∈ A ∨ z+(1,0) ∈ A ∨ z+(0,1) ∈ A := by
  simp only [cover,mem_union,or_assoc]
  rw [← shifted,← shifted]
  rfl

end Interface

namespace Interface
open Finset

def levels (A : Tile) := A.image Prod.snd
def width (A : Tile) (r : ℤ) := (A.filter (fun z => z.2 = r)).card
def index (D : Finset ℤ) (r : ℤ) := (D.filter (· < r)).card

lemma row_pos {A : Tile} {r : ℤ} (h : r ∈ levels A) : 0 < width A r := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩

lemma split_rows (A : Tile) (r : ℤ) :
    (A.filter fun z => z.2 < r).card + width A r + (A.filter fun z => r < z.2).card = A.card := by
  have sub : A.filter (fun z => z.2 < r) ∪ A.filter (fun z => z.2 = r) ∪
      A.filter (fun z => r < z.2) = A := by
    ext z
    simp only [mem_union,mem_filter]
    rcases lt_trichotomy z.2 r with i|i|i <;> tauto
  have x : Disjoint (A.filter fun z => z.2 < r) (A.filter fun z => z.2 = r) := by
    simp only [disjoint_left,mem_filter]
    rintro z ⟨_,a⟩ ⟨_,b⟩; omega
  have y : Disjoint (A.filter (fun z => z.2 < r) ∪ A.filter (fun z => z.2 = r))
      (A.filter fun z => r < z.2) := by
    simp only [disjoint_left,mem_union,mem_filter]
    rintro z (⟨_,a⟩|⟨_,a⟩) ⟨_,b⟩ <;> omega
  exact (by rw [width,← card_union_of_disjoint x,← card_union_of_disjoint y,sub])

/-- At and above the cut each row adds a site to the left. Below the
cut there is room for a shifted copy of all rows up to and including it. -/
lemma cover_rows (A : Tile) (r : ℤ) :
    A.card + (levels A).card + width A r ≤ (cover A).card + index (levels A) r := by
  let U := A.filter fun z => ¬z.2 < r
  let V := (cover A).filter fun z => ¬z.2 < r
  have sub : U ⊆ V := fun z h => mem_filter.mpr
    ⟨mem_cover.mpr (Or.inl (mem_filter.mp h).1),(mem_filter.mp h).2⟩
  have gain : (levels A).filter (fun s => ¬s < r) ⊆ (V \ U).image Prod.snd := by
    intro s h
    obtain ⟨hs,lt⟩ := mem_filter.mp h
    obtain ⟨x,hx,hm⟩ := exists_min_image (A.filter fun z => z.2 = s) Prod.fst
      (show (A.filter fun z => z.2 = s).Nonempty from card_pos.mp (row_pos hs))
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have k : (x-(1,0)).2 = s := by simpa
    have l : x-(1,0) ∈ cover A := mem_cover.mpr (Or.inr (Or.inl (by simpa)))
    refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,by rwa [k]⟩,?_⟩,k⟩
    intro he
    have m := hm (x-(1,0)) (mem_filter.mpr ⟨(mem_filter.mp he).1,k⟩)
    simp at m
  have down : (A.filter fun z => ¬r < z.2).card ≤
      ((cover A).filter fun z => z.2 < r).card := by
    apply card_le_card_of_injOn (· - (0,1)) _ (by intro a _ b _ h; exact sub_left_inj.mp h)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_cover.mpr (Or.inr (Or.inr (by simpa))),
      by simp only [Prod.snd_sub]; omega⟩
  have t := (card_le_card gain).trans card_image_le
  have e := card_sdiff_add_card_eq_card sub
  have a := split_rows A r
  have b := card_filter_add_card_filter_not (s := cover A) (fun z => z.2 < r)
  have c := card_filter_add_card_filter_not (s := A) (fun z => z.2 < r)
  have d := card_filter_add_card_filter_not (s := A) (fun z => r < z.2)
  have i := card_filter_add_card_filter_not (s := levels A) (· < r)
  unfold index
  unfold U V at *
  omega

end Interface

namespace Interface
open Finset

lemma indices (D : Finset ℤ) :
    Set.InjOn (index D) D ∧ D.image (index D) = range D.card := by
  have inc {r s : ℤ} (hr : r ∈ D) (h : r < s) : index D r < index D s := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · exact fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.trans h⟩
    · intro k
      have := (mem_filter.mp (k (mem_filter.mpr ⟨hr,h⟩))).2
      exact lt_irrefl _ this
  have inj : Set.InjOn (index D) D := by
    intro r hr s hs eq
    rcases lt_trichotomy r s with a|a|a
    · exact ((inc hr a).ne eq).elim
    · exact a
    · exact ((inc hs a).ne eq.symm).elim
  refine ⟨inj,eq_of_subset_of_card_le ?_ (by rw [card_range,card_image_of_injOn inj])⟩
  intro i hi
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (card_lt_card ⟨filter_subset _ _,
    fun k => lt_irrefl r (mem_filter.mp (k hr)).2⟩)

end Interface

namespace Interface
open Finset

/-- If the support fits inside B, the extra sites must support a
triangular number at least as large as A. -/
lemma covered (A B : Tile) (ha : 0 < A.card) (h : cover A ⊆ B) :
    2*A.card + (B.card-A.card) ≤ (B.card-A.card)^2 := by
  let D := levels A
  let H := D.card
  have ne : 0 < H := card_pos.mpr ((card_pos.mp ha).image Prod.snd)
  obtain ⟨hinj,hi⟩ := indices D
  obtain ⟨v,hv,vv⟩ := mem_image.mp (hi.symm ▸ (mem_range.mpr ne) :
    0 ∈ D.image (index D))
  let g := B.card - A.card
  have l := card_le_card h
  have hg : H+1 ≤ g := by
    have t := cover_rows A v
    have a := row_pos hv
    change A.card+H+width A v ≤ (cover A).card + index D v at t
    unfold g
    omega
  have s : A.card = ∑ r ∈ D, width A r :=
    card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ a => mem_image_of_mem _ a)
  have bound : A.card ≤ ∑ i ∈ range H, (g-H+i) := by
    rw [show range H = D.image (index D) from hi.symm, sum_image hinj,s]
    apply sum_le_sum
    intro r _
    have t := cover_rows A r
    change A.card+H+width A r ≤ (cover A).card + index D r at t
    unfold g at *
    omega
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at bound
  have q := sum_range_id_mul_two H
  have e : g-H+H=g := by omega
  have j : H-1+1=H := by omega
  change 2*A.card+g ≤ g^2
  nlinarith only [q,bound,congrArg (· * H) e,congrArg (· * H) j,hg]

lemma append_one (A B : Tile) (ha : 0 < A.card) :
    ∃ V : Tile, V.card = B.card+1 ∧
      score A B + (if (B.card-A.card)^2 < 2*A.card+(B.card-A.card) then 1 else 0)
        ≤ score A V := by
  split_ifs with s
  · have no : ¬(cover A ⊆ B) := fun h => (covered A B ha h).not_gt s
    obtain ⟨y,hy,hb⟩ := not_subset.mp no
    refine ⟨insert y B,card_insert_of_notMem hb,?_⟩
    rw [score,score,bonds_insert _ _ hb]
    linarith only [singleton_gain (mem_cover.mp hy)]
  · obtain ⟨V,i,u⟩ := enlarge B (B.card+1) (by omega)
    rw [add_zero]
    exact ⟨V,u,add_le_add le_rfl (bonds_mono A i)⟩

theorem extend (A B X Y : Tile) (a : 0 < A.card) (x : 0 < X.card ∨ Y.card = 1) :
    ∃ U V : Tile, U.card = A.card + X.card ∧ V.card = B.card + Y.card ∧
      score A B + score X Y +
        (if X.card = 0 then
           if (B.card-A.card)^2 < 2*A.card+(B.card-A.card) then 1 else 0
         else if A.card+X.card=2 then 1 else 2) ≤ score U V := by
  by_cases h : X.card = 0
  · obtain ⟨V,hv,u⟩ := append_one A B a
    have e : score X Y = 0 := by
      rw [card_eq_zero.mp h]
      simp [score,inside,bonds,C]
    rw [if_pos h,e,add_zero]
    exact ⟨A,V,by omega,by omega,u⟩
  rw [if_neg h]
  exact join A B X Y a (by omega)

end Interface

end LayerGluing

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1.H1 := by
  exact LayerGluing.Interface.extend
