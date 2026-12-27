import Mathlib

-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/reductions/truncated-octahedron-clusters-most-contacts.R2.lean
-- Credit: @drdedge for the parent interface and the paired layer score.

/-!
# Turning the triangular layer comparison into a scalar inequality

Write p for the number of sites in the charged layer, q for the next
layer, t for the internal plus interlayer contact count, and m for
the least natural number with 12 p ≤ m² + 3.

The first three steps supply gluing, an exact lattice optimum test
and a bound from the angles of edges with a common center. The last
step involves only the real configuration and integer arithmetic.
We can assume a maximum at its sizes and a strict improvement over
every split. The first test already settles p−2 ≤ q ≤ p+1,
q + floor(m/2) ≤ p, p + ceil(m/2) ≤ q and either layer of size
at most three.
-/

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
noncomputable section

def panel (a b : ℕ) : Tile := Ico (0:ℤ) a ×ˢ Ico (0:ℤ) b
def low (a b d : ℕ) : Tile := (panel a b).filter fun z => z.1+z.2 < (d:ℤ)
def high (a b e : ℕ) : Tile :=
  (panel a b).filter fun z => (a:ℤ)+b < z.1+z.2+e+2
def crop (a b d e : ℕ) : Tile :=
  (panel a b).filter fun z => (d:ℤ) ≤ z.1+z.2 ∧ z.1+z.2+e+2 ≤ (a:ℤ)+b

lemma in_panel {a b : ℕ} {z : Site} :
    z ∈ panel a b ↔ (0 ≤ z.1 ∧ z.1 < a) ∧ (0 ≤ z.2 ∧ z.2 < b) := by
  simp only [panel,mem_product,mem_Ico]

lemma in_crop {a b d e : ℕ} {z : Site} :
    z ∈ crop a b d e ↔ ((0 ≤ z.1 ∧ z.1 < a) ∧ (0 ≤ z.2 ∧ z.2 < b)) ∧
      (d:ℤ) ≤ z.1+z.2 ∧ z.1+z.2+e+2 ≤ (a:ℤ)+b := by
  simp only [crop,mem_filter,in_panel]

lemma card_low (a b d : ℕ) (u : d ≤ a) (v : d ≤ b) :
    2*(low a b d).card = d*(d+1) := by
  induction d with
  | zero =>
    have : low a b 0 = ∅ := by
      ext z
      simp only [low,mem_filter,in_panel,notMem_empty,iff_false]
      omega
    simp [this]
  | succ d ih =>
    let D := (panel a b).filter fun z => z.1 + z.2 = (d:ℤ)
    have dc : D.card = (Icc (0:ℤ) d).card := by
      refine card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        simp only [D,mem_filter,in_panel,mem_Icc] at hz ⊢
        omega
      · intro z hz w hw eq
        simp only [D,mem_filter,in_panel] at hz hw
        exact Prod.ext eq (by omega)
      · intro i hi
        refine ⟨(i,(d:ℤ)-i),?_,rfl⟩
        simp only [D,mem_filter,in_panel,mem_Icc] at hi ⊢
        omega
    have un : low a b (d+1) = low a b d ∪ D := by
      ext z
      simp only [low,D,mem_union,mem_filter,in_panel]
      omega
    have dj : Disjoint (low a b d) D := by
      refine disjoint_left.mpr ?_
      intro z h k
      simp only [low,D,mem_filter] at h k
      omega
    rw [un,card_union_of_disjoint dj,dc,Int.card_Icc]
    have hh : ((d:ℤ)+1-0).toNat = d+1 := by omega
    rw [hh,mul_add,ih (by omega) (by omega)]
    ring

lemma card_high (a b e : ℕ) : (high a b e).card = (low a b e).card := by
  let f : Site → Site := fun x => ((a:ℤ)-1-x.1,(b:ℤ)-1-x.2)
  have eq (x : Site) : f (f x) = x := by ext <;> simp [f]
  refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_ (fun x _ => eq x) (fun x _ => eq x)
  all_goals
    intro z hz
    simp only [mem_filter,low,high,f,in_panel] at hz ⊢
    omega

lemma crop_card {a b d e : ℕ} (da : d ≤ a) (db : d ≤ b)
    (ea : e ≤ a) (eb : e ≤ b) (de : d+e < a+b) :
    2*(crop a b d e).card + d*(d+1) + e*(e+1) = 2*(a*b) := by
  have un : panel a b = crop a b d e ∪ low a b d ∪ high a b e := by
    ext z
    simp only [mem_union,crop,low,high,mem_filter,in_panel]
    omega
  have dj : Disjoint (crop a b d e) (low a b d) := by
    refine disjoint_left.mpr fun z h k => ?_
    simp only [crop,low,mem_filter] at h k
    omega
  have dj' : Disjoint (crop a b d e ∪ low a b d) (high a b e) := by
    refine disjoint_left.mpr fun z h k => ?_
    simp only [crop,mem_union,high,low,mem_filter] at h k
    omega
  have t : (panel a b).card = a*b := by simp [panel,card_product,Int.card_Ico]
  rw [un,card_union_of_disjoint dj',card_union_of_disjoint dj,card_high] at t
  have t1 := card_low a b d da db
  have t2 := card_low a b e ea eb
  omega

end
end Interface

namespace Interface
open Finset

/-- Anchors of triangles with all three or at least one of their vertices in A. -/
def full (A : Tile) : Tile := A.filter fun z => z+(1,0) ∈ A ∧ z+(0,1) ∈ A
def cover (A : Tile) : Tile := A ∪ move A (-1,0) ∪ move A (0,-1)

lemma mem_full {A : Tile} {z : Site} :
    z ∈ full A ↔ z ∈ A ∧ z+(1,0) ∈ A ∧ z+(0,1) ∈ A := mem_filter

lemma shifted {A : Tile} (z v : Site) : z ∈ move A (-v) ↔ z+v ∈ A := by
  simpa only [add_neg_cancel_right] using mem_move (z+v) (-v) A

lemma mem_cover {A : Tile} {z : Site} :
    z ∈ cover A ↔ z ∈ A ∨ z+(1,0) ∈ A ∨ z+(0,1) ∈ A := by
  simp only [cover,mem_union,or_assoc]
  rw [← shifted,← shifted]
  rfl

lemma full_crop {a b d e : ℕ} (da : d < a) (db : d < b) (ea : e ≤ a) (eb : e ≤ b)
    (gap : d+e+2 ≤ a+b) (he : 0 < e) :
    (crop a b d e).card + e + 1 ≤ (full (crop a b d e)).card + (a+b) := by
  have sub : crop (a-1) (b-1) d (e-1) ⊆ full (crop a b d e) := by
    intro z h
    simp only [mem_full,in_crop,Prod.fst_add,Prod.snd_add] at h ⊢
    omega
  have u := card_le_card sub
  have c := crop_card da.le db.le ea eb (by omega)
  have q := crop_card (a := a-1) (b := b-1) (d := d) (e := e-1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq : (a-1)*(b-1) + (a+b) = a*b+1 := by
    have e1 : a-1+1=a := by omega
    have e2 : b-1+1=b := by omega
    conv_rhs => rw [← e1,← e2]
    rw [show a+b=(a-1+1)+(b-1+1) by omega]
    ring
  have eq' : (e-1)*(e-1+1) + 2*e = e*(e+1) := by
    have e3 : e - 1 + 1 = e := by omega
    rw [e3]
    rw [show (e - 1)*e + 2*e = (e - 1+1)*e + e by ring,e3]
    ring
  omega

lemma cover_crop {a b d e : ℕ} (da : d ≤ a) (db : d ≤ b) (ea : e ≤ a) (eb : e ≤ b)
    (gap : d+e < a+b) :
    (cover (crop a b d e)).card + d ≤ (crop a b d e).card + (a+b) := by
  have sub : move (cover (crop a b d e)) (1,1) ⊆ crop (a+1) (b+1) (d+1) e := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simp only [mem_cover,in_crop,Prod.fst_add,Prod.snd_add] at hw ⊢
    omega
  have u := card_le_card sub
  rw [card_move] at u
  have c := crop_card da db ea eb gap
  have t := crop_card (a := a+1) (b := b+1) (d := d+1) (e := e)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq : (a+1)*(b+1) = a*b+(a+b)+1 := by ring
  have eq' : (d+1)*(d+1+1) = d*(d+1)+2*d+2 := by ring
  omega

/-- On removing the site of greatest 2x+y, at most one full triangle
is lost, and the triangle anchored at that site ceases to be covered. -/
lemma shave {A : Tile} (h : 0 < A.card) : ∃ B : Tile, B.card + 1 = A.card ∧
    (full A).card ≤ (full B).card + 1 ∧ (cover B).card + 1 ≤ (cover A).card := by
  obtain ⟨z,hz,hm⟩ := A.exists_max_image (fun p => 2*p.1+p.2) (card_pos.mp h)
  let B := A.erase z
  have small : B ⊆ A := erase_subset _ _
  refine ⟨B,card_erase_add_one hz,?_,?_⟩
  · have sub : full A ⊆ insert (z-(1,0)) (full B) := by
      intro y hy
      obtain ⟨h₀,h₁,h₂⟩ := mem_full.mp hy
      have m := hm (y+(1,0)) h₁
      simp only [Prod.fst_add,Prod.snd_add] at m
      by_cases e : y+(1,0)=z
      · exact mem_insert.mpr (Or.inl (eq_sub_iff_add_eq.mpr e))
      have e₀ : y ≠ z := by intro e; subst y; omega
      have e₂ : y+(0,1) ≠ z := by
        intro he
        rw [← he] at m
        simp only [Prod.fst_add,Prod.snd_add] at m
        omega
      exact mem_insert_of_mem (mem_full.mpr ⟨mem_erase.mpr ⟨e₀,h₀⟩,
        mem_erase.mpr ⟨e,h₁⟩,mem_erase.mpr ⟨e₂,h₂⟩⟩)
    exact (card_le_card sub).trans (card_insert_le _ _)
  · have sub : insert z (cover B) ⊆ cover A := by
      intro y hy
      rcases mem_insert.mp hy with e|e
      · exact mem_cover.mpr (Or.inl (e ▸ hz))
      · exact mem_cover.mpr ((mem_cover.mp e).imp (fun u => small u) (Or.imp (fun u => small u) (fun u => small u)))
    have nz : z ∉ cover B := by
      intro r
      rcases mem_cover.mp r with e|e|e
      · exact notMem_erase _ _ e
      · have := hm _ (small e)
        simp only [Prod.fst_add,Prod.snd_add] at this
        omega
      · have := hm _ (small e)
        simp only [Prod.fst_add,Prod.snd_add] at this
        omega
    simpa [card_insert_of_notMem nz] using card_le_card sub

lemma shave_to (p f g : ℕ) (A : Tile) (hp : p ≤ A.card)
    (u : A.card ≤ (full A).card + f) (v : (cover A).card ≤ A.card + g) :
    ∃ B : Tile, B.card = p ∧ p ≤ (full B).card + f ∧ (cover B).card ≤ p+g := by
  by_cases b : p = A.card
  · exact ⟨A,b.symm,by omega,by omega⟩
  obtain ⟨B,t,tf,tc⟩ := shave (A := A) (by omega)
  exact shave_to p f g B (by omega) (by omega) (by omega)
termination_by A.card
decreasing_by omega

end Interface

namespace Interface
open Finset

lemma crop_more {a b d e : ℕ} (da : d < a) (db : d < b) (ea : e ≤ a) (eb : e ≤ b)
    (gap : d+e+2 ≤ a+b) :
    (crop a b d e).card + e + 1 ≤ (full (crop a b d e)).card + (a+b) := by
  by_cases h : 0 < e
  · exact full_crop da db ea eb gap h
  obtain rfl : e = 0 := by omega
  by_cases one : a = 1 ∧ b = 1
  · have c := crop_card da.le db.le ea eb (by omega)
    rw [one.1,one.2] at *
    omega
  have sub : crop (a-1) (b-1) d 0 ⊆ full (crop a b d 0) := by
    intro z h
    simp only [mem_full,in_crop,Prod.fst_add,Prod.snd_add] at h ⊢
    omega
  have u := card_le_card sub
  have c := crop_card da.le db.le ea eb (by omega)
  have q := crop_card (a := a-1) (b := b-1) (d := d) (e := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq : (a-1)*(b-1) + (a+b) = a*b+1 := by
    have e1 : a-1+1=a := by omega
    have e2 : b-1+1=b := by omega
    conv_rhs => rw [← e1,← e2]
    rw [show a+b=(a-1+1)+(b-1+1) by omega]
    ring
  omega

/-- The asymmetric construction. The two parameters are the losses in
occupied triangles and in the size of the exterior, respectively. -/
theorem shape {f g p : ℕ} (u : f+3 ≤ 2*g) (v : g ≤ 2*f)
    (cap : 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g) :
    ∃ A : Tile, A.card = p ∧ p ≤ (full A).card + f ∧
      (cover A).card ≤ p + g := by
  suffices ∃ a b d e : ℕ, d < a ∧ d < b ∧ e ≤ a ∧ e ≤ b ∧
      d+e+2 ≤ a+b ∧ f+e+1=a+b ∧ g+d=a+b ∧
      2*p+d*(d+1)+e*(e+1) ≤ 2*(a*b) by
    obtain ⟨a,b,d,e,da,db,ea,eb,gap,en,dn,c⟩ := this
    have hc := crop_card da.le db.le ea eb (by omega)
    have hf := crop_more da db ea eb gap
    have hs := cover_crop da.le db.le ea eb (by omega)
    exact shave_to p f g (crop a b d e) (by omega) (by omega) (by omega)
  let d := f-(f+g)/3
  let e := g-((f+g)/3+1)
  have h : f+g = 3*((f+g)/3) ∨ f+g = 3*((f+g)/3)+1 ∨
      f+g = 3*((f+g)/3)+2 := by omega
  rcases h with h | h | h
  · have x : f = 2*d+e+1 := by unfold d e; omega
    have y : g = d+2*e+2 := by unfold d e; omega
    refine ⟨d+e+1,d+e+1,d,e,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [x,y] at cap
    nlinarith only [cap]
  · have x : f = 2*d+e := by unfold d e; omega
    have y : g = d+2*e+1 := by unfold d e; omega
    refine ⟨d+e,d+e+1,d,e,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [x,y] at cap
    nlinarith only [cap]
  · let j := e-1
    have x : f = 2*d+j := by unfold j d e; omega
    have y : g = d+2*j+2 := by unfold j d e; omega
    refine ⟨d+j+1,d+j+1,d,j+1,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [x,y] at cap
    nlinarith only [cap]

end Interface

namespace Interface
open Finset
noncomputable section

/-- Triangles with at least two corners in the patch. -/
def pairSet (A : Tile) : Tile :=
  (cover A).filter fun z => (z ∈ A ∧ z+(1,0) ∈ A) ∨
    (z ∈ A ∧ z+(0,1) ∈ A) ∨ (z+(1,0) ∈ A ∧ z+(0,1) ∈ A)

lemma mem_pairSet (A : Tile) (z : Site) :
    z ∈ pairSet A ↔ (z ∈ A ∧ z+(1,0) ∈ A) ∨
    (z ∈ A ∧ z+(0,1) ∈ A) ∨ (z+(1,0) ∈ A ∧ z+(0,1) ∈ A) := by
  simp only [pairSet,mem_filter,mem_cover]
  tauto

lemma full_le (A : Tile) : full A ⊆ pairSet A := by
  intro z hz
  obtain ⟨u,v,_⟩ := mem_full.mp hz
  exact (mem_pairSet _ _).mpr (Or.inl ⟨u,v⟩)

lemma pair_le (A : Tile) : pairSet A ⊆ cover A := filter_subset _ _

lemma indicator (B X : Tile) :
    (∑ z ∈ B, if z ∈ X then (1:ℝ) else 0) = ((B ∩ X).card:ℝ) := by
  have eq : B.filter (· ∈ X) = B ∩ X := by ext; simp
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]

lemma bonds_count (A B : Tile) :
    bonds A B = ((B ∩ cover A).card : ℝ) + ((B ∩ pairSet A).card : ℝ) +
      ((B ∩ full A).card : ℝ) := by
  rw [← indicator,← indicator,← indicator,← sum_add_distrib,← sum_add_distrib]
  unfold bonds C
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have e : z+(0,0) = z := add_zero z
  simp only [mem_cover,mem_pairSet,mem_full,e]
  by_cases u : z ∈ A <;> by_cases v : z+(1,0) ∈ A <;> by_cases w : z+(0,1) ∈ A <;>
    norm_num [u,v,w]

lemma all_bonds (A : Tile) : bonds A (cover A) = 3*A.card := by
  have t (d : Site) (h : d=(0,0) ∨ d=(1,0) ∨ d=(0,1)) :
      C (cover A) A d = A.card := by
    have a (z : Site) (hz : z ∈ A) : z + -d ∈ cover A := by
      rw [mem_cover]
      rcases h with rfl|rfl|rfl
      · left; change z + -0 ∈ A; simpa
      · exact Or.inr (Or.inl (by rw [add_assoc,neg_add_cancel,add_zero]; exact hz))
      · exact Or.inr (Or.inr (by rw [add_assoc,neg_add_cancel,add_zero]; exact hz))
    rw [C_rev,C_count,filter_true_of_mem a]
  unfold bonds
  rw [t _ (by decide),t _ (by decide),t _ (by decide)]
  ring

lemma split_count (A : Tile) :
    ((cover A).card:ℝ) + ((pairSet A).card:ℝ) + ((full A).card:ℝ) = 3*A.card := by
  have h := all_bonds A
  rw [bonds_count,inter_self,inter_eq_right.mpr (pair_le A),
    inter_eq_right.mpr ((full_le A).trans (pair_le A))] at h
  exact h

lemma sum_edges (A : Tile) (v w : Site) (hv : v=(0,0) ∨ v=(1,0) ∨ v=(0,1)) :
    (∑ z ∈ cover A, if z+v ∈ A ∧ z+w ∈ A then (1:ℝ) else 0) = C A A (w-v) := by
  rw [C,← sum_filter,← sum_filter]
  refine sum_bij' (fun z _ => z+v) (fun z _ => z-v) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_,a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨a,by rwa [show z+v+(w-v) = z+w by abel]⟩
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    have h : z-v+v ∈ A := by simpa
    refine mem_filter.mpr ⟨?_,h,by rwa [show z-v+w=z+(w-v) by abel]⟩
    rw [mem_cover]
    rcases hv with rfl|rfl|rfl
    · left; change z - 0 ∈ A; simpa
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  all_goals intros; simp

lemma inside_count (A : Tile) :
    inside A = ((pairSet A).card:ℝ) + 2*((full A).card:ℝ) := by
  have t := sum_edges A (0,0) (1,0) (by decide)
  have u := sum_edges A (0,0) (0,1) (by decide)
  have v := sum_edges A (0,1) (1,0) (by decide)
  have p := indicator (cover A) (pairSet A)
  have f := indicator (cover A) (full A)
  rw [inter_eq_right.mpr (pair_le A)] at p
  rw [inter_eq_right.mpr ((full_le A).trans (pair_le A))] at f
  rw [show ((1,0) : Site)-(0,0) = (1,0) by decide] at t
  rw [show ((0,1) : Site)-(0,0) = (0,1) by decide] at u
  rw [show ((1,0) : Site)-(0,1) = (1,-1) by decide] at v
  rw [inside,← t,← u,← v,← p,← f,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have e : z+(0,0) = z := add_zero z
  simp only [mem_pairSet,mem_full,e]
  by_cases a : z ∈ A <;> by_cases b : z+(1,0) ∈ A <;> by_cases c : z+(0,1) ∈ A <;>
    norm_num [a,b,c]

lemma inside_budget (A : Tile) :
    inside A + (cover A).card = 3*A.card + (full A).card := by
  rw [inside_count]
  linarith only [split_count A]

end
end Interface

namespace Interface
open Finset
noncomputable section

/-- Fill the positions of valence three first, followed by those of
valence two and one. Unused sites have valence zero. -/
theorem fill (A : Tile) (q : ℕ) :
    ∃ B : Tile, B.card = q ∧
      ∀ z : ℝ, z ≤ 3*q → z ≤ 2*q + (full A).card →
      z + (cover A).card ≤ q + 3*A.card → z ≤ 3*A.card → z ≤ bonds A B := by
  have ft := full_le A
  have tc := pair_le A
  have fc := ft.trans tc
  have eq := split_count A
  by_cases f : q ≤ (full A).card
  · obtain ⟨B,_,hB,hc⟩ := exists_subsuperset_card_eq (empty_subset (full A)) (by simp) f
    refine ⟨B,hc,?_⟩
    intro z a _ _ _
    rw [bonds_count, inter_eq_left.mpr (hB.trans fc),
      inter_eq_left.mpr (hB.trans ft), inter_eq_left.mpr hB,hc]
    linarith only [a]
  by_cases t : q ≤ (pairSet A).card
  · obtain ⟨B,hf,ht,hc⟩ := exists_subsuperset_card_eq ft (le_of_not_ge f) t
    refine ⟨B,hc,?_⟩
    intro z _ a _ _
    rw [bonds_count,inter_eq_left.mpr (ht.trans tc),inter_eq_left.mpr ht,
      inter_eq_right.mpr hf,hc]
    linarith only [a]
  by_cases c : q ≤ (cover A).card
  · obtain ⟨B,ht,hs,hc⟩ := exists_subsuperset_card_eq tc (le_of_not_ge t) c
    refine ⟨B,hc,?_⟩
    intro z _ _ a _
    rw [bonds_count,inter_eq_left.mpr hs,inter_eq_right.mpr ht,
      inter_eq_right.mpr (ft.trans ht),hc]
    linarith only [a,eq]
  · obtain ⟨B,hb,hc⟩ := enlarge (cover A) q (le_of_not_ge c)
    refine ⟨B,hc,?_⟩
    intro z _ _ _ a
    rw [← all_bonds A] at a
    exact a.trans (bonds_mono A hb)

end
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

/-- Below a cut, each nonempty row loses its rightmost point as a full
anchor. At and above the cut a full anchor needs a site strictly above. -/
lemma full_rows (A : Tile) (r : ℤ) :
    (full A).card + index (levels A) r + width A r ≤ A.card := by
  let L := A.filter fun z => z.2 < r
  let F := (full A).filter fun z => z.2 < r
  have sub : F ⊆ L := fun z h => mem_filter.mpr
    ⟨(mem_full.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have loss : (levels A).filter (· < r) ⊆ (L \ F).image Prod.snd := by
    intro s h
    obtain ⟨hs,lt⟩ := mem_filter.mp h
    obtain ⟨x,hx,hm⟩ := exists_max_image (A.filter fun z => z.2 = s) Prod.fst
      (show (A.filter fun z => z.2 = s).Nonempty from card_pos.mp (row_pos hs))
    obtain ⟨a,b⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,b ▸ lt⟩,?_⟩,b⟩
    intro he
    have h' := (mem_full.mp (mem_filter.mp he).1).2.1
    have m := hm (x+(1,0)) (mem_filter.mpr ⟨h',by simpa⟩)
    simp at m
  have rise : ((full A).filter fun z => ¬z.2 < r).card ≤ (A.filter fun z => r < z.2).card := by
    apply card_le_card_of_injOn (· + (0,1)) _ (add_left_injective _).injOn
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_full.mp a).2.2,by simp only [Prod.snd_add]; omega⟩
  have t : index (levels A) r ≤ (L \ F).card := (card_le_card loss).trans card_image_le
  have e := card_sdiff_add_card_eq_card sub
  have a := split_rows A r
  have b := card_filter_add_card_filter_not (s := full A) (fun z => z.2 < r)
  unfold L F at *
  omega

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

-- Credit: @drdedge for the next two ramp-summation lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/reductions/truncated-octahedron-clusters-most-contacts.R2.lean
private lemma twice_ramp (x k : ℕ) :
    2 * ((∑ i ∈ range k, (x+i) : ℕ) : ℝ) =
      2*(k : ℝ)*x + k^2 - k := by
  have ht : (∑ i ∈ range k, i) * 2 + k = k^2 := by
    rw [sum_range_id_mul_two]
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have he : ((∑ i ∈ range k, i : ℕ) : ℝ) * 2 + k = (k : ℝ)^2 := by exact_mod_cast ht
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.cast_add,Nat.cast_mul]
  linarith only [he]

private lemma cap_area (h X Y m : ℕ) (hu : X ≤ Y+h) (hv : Y ≤ X+h)
    (hm : m ≤ ∑ i ∈ range h, min (X+i) (Y+h-i)) :
    3 * (4*(m : ℝ)-1) ≤ (2*(h : ℝ)+X+Y)^2 - 3*((X : ℝ)-Y-1)^2 := by
  let j := (h+Y+1-X)/2
  let k := h-j
  have hj : j ≤ h := by dsimp [j]; omega
  have hk : j+k = h := Nat.add_sub_of_le hj
  have he : m ≤ (∑ i ∈ range j, (X+i)) + ∑ i ∈ range k, (Y+1+i) := by
    refine hm.trans ?_
    rw [show range h = range (j+k) by rw [hk],sum_range_add,
      ← sum_range_reflect (fun i => Y+1+i) k]
    apply Nat.add_le_add
    · exact sum_le_sum fun i _ => min_le_left _ _
    · apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact (min_le_right _ _).trans (by omega)
  have hb : (m : ℝ) ≤ ((∑ i ∈ range j, (X+i) : ℕ) : ℝ) +
      ((∑ i ∈ range k, (Y+1+i) : ℕ) : ℝ) := by exact_mod_cast he
  have hjk : (h : ℝ) = j + (k : ℝ) := by exact_mod_cast hk.symm
  have h1 : 2*j + X ≤ h+Y+2 := by dsimp [j]; omega
  have h2 : h+Y ≤ 2*j+X := by dsimp [j]; omega
  have ha : 2*(j : ℝ) + X ≤ h+(Y : ℝ)+2 := by exact_mod_cast h1
  have hc : (h : ℝ)+Y ≤ 2*(j : ℝ)+X := by exact_mod_cast h2
  have hr : (2*(j : ℝ)+X-h-Y-1)^2 ≤ 1^2 := sq_le_sq' (by linarith only [hc])
    (by linarith only [ha])
  have hl := twice_ramp X j
  have ht := twice_ramp (Y+1) k
  rw [Nat.cast_add,Nat.cast_one] at ht
  rw [hjk] at hr ⊢
  linarith only [hb,hr,hl,ht,sq_nonneg ((j : ℝ)+k-X-Y)]

/-- Rounding the row bound gives an integral two-budget isoperimetric
inequality. For the minimal second budget we may tighten the first one. -/
lemma normalize {p f g : ℕ} (hg : 2 ≤ g) (rel : g ≤ 2*f) (t : f ≤ 2*g)
    (h : 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g) :
    ∃ e : ℕ, e ≤ f ∧ e+3 ≤ 2*g ∧ g ≤ 2*e ∧
      6*p+e^2+g^2+3*e ≤ 4*e*g+3*g := by
  by_cases b : f+3 ≤ 2*g
  · exact ⟨f,le_rfl,b,rel,h⟩
  let e := 2*g-3
  have a : e+3=2*g := by omega
  refine ⟨e,by omega,a.le,by omega,?_⟩
  have b' : 3*(2*p+g) ≤ 3*g^2+2 := by
    rcases (show f+2 = 2*g ∨ f+1 = 2*g ∨ f = 2*g by omega) with u|u|u
    all_goals nlinarith only [h,congrArg (· ^ 2) u]
  have c : 2*p+g ≤ g^2 := by omega
  nlinarith only [c,congrArg (· ^ 2) a,congrArg (· * g) a,a]

set_option maxHeartbeats 800000 in
theorem envelope (A : Tile) (ha : 0 < A.card) :
    ∃ f g : ℕ, f+3 ≤ 2*g ∧ g ≤ 2*f ∧
      6*A.card+f^2+g^2+3*f ≤ 4*f*g+3*g ∧
      (full A).card + f ≤ A.card ∧ A.card + g ≤ (cover A).card := by
  let D := levels A
  let h := D.card
  have ne : 0 < h := card_pos.mpr ((card_pos.mp ha).image Prod.snd)
  obtain ⟨hinj,hi⟩ := indices D
  have ih (r : ℤ) (hr : r ∈ D) : index D r < h := by
    apply mem_range.mp
    rw [← hi]; exact mem_image_of_mem _ hr
  obtain ⟨u,hu,uu⟩ := mem_image.mp (hi.symm ▸ (mem_range.mpr (show h-1 < D.card by omega)) :
    h-1 ∈ D.image (index D))
  obtain ⟨v,hv,vv⟩ := mem_image.mp (hi.symm ▸ (mem_range.mpr ne) :
    0 ∈ D.image (index D))
  let b := A.card - (full A).card
  let c := (cover A).card - A.card
  have hb : h ≤ b := by
    have t := full_rows A u
    have a := row_pos hu
    unfold b
    change index (levels A) u = h-1 at uu
    omega
  have hc : h+1 ≤ c := by
    have t := cover_rows A v
    have a := row_pos hv
    change A.card+h+width A v ≤ (cover A).card + index D v at t
    unfold c
    omega
  let f := min b (c+h)
  let g := min c (b+h)
  let X := g-h
  let Y := f-h
  have gf : g ≤ 2*f := by unfold g f; omega
  have g2 : 2 ≤ g := by unfold g; omega
  have fg : f ≤ 2*g := by unfold g f; omega
  have h₁ : X ≤ Y+h := by unfold X Y f g; omega
  have h₂ : Y ≤ X+h := by unfold X Y f g; omega
  have row (r : ℤ) (hr : r ∈ D) :
      width A r ≤ min (X + index D r) (Y+h-index D r) := by
    have l := full_rows A r
    have t := cover_rows A r
    change (full A).card+index D r+width A r ≤ A.card at l
    change A.card+h+width A r ≤ (cover A).card + index D r at t
    have a := ih r hr
    unfold X Y f g
    unfold b c at *
    omega
  have bound : A.card ≤ ∑ i ∈ range h, min (X+i) (Y+h-i) := by
    rw [show range h = D.image (index D) from hi.symm, sum_image hinj]
    have s : A.card = ∑ r ∈ D, width A r :=
      card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ ha => mem_image_of_mem _ ha)
    rw [s]; exact sum_le_sum row
  have hs := cap_area h X Y A.card h₁ h₂ bound
  have x : (g:ℝ) = X + (h:ℝ) := by exact_mod_cast (show g = X+h by unfold X g; omega)
  have y : (f:ℝ) = Y + (h:ℝ) := by exact_mod_cast (show f = Y+h by unfold Y f; omega)
  have hz : 6*A.card+f^2+g^2+3*f ≤ 4*f*g+3*g := by
    have e : 6*(A.card:ℝ)+(f:ℝ)^2+(g:ℝ)^2+3*f ≤ 4*f*g+3*g := by
      rw [x,y]; linarith only [hs]
    exact_mod_cast e
  obtain ⟨e,he,eu,ev,k⟩ := normalize g2 gf fg hz
  refine ⟨e,g,eu,ev,k,?_⟩
  unfold f g at *
  unfold b c at *
  omega

end Interface

namespace Interface
open Finset

lemma bonds_bounds (A B : Tile) :
    bonds A B ≤ 3*B.card ∧
    bonds A B ≤ 2*B.card + (full A).card ∧
    bonds A B + (cover A).card ≤ B.card + 3*A.card ∧
    bonds A B ≤ 3*A.card := by
  have first (X : Tile) : ((B ∩ X).card:ℝ) ≤ (B.card:ℝ) := by
    exact_mod_cast (card_le_card (inter_subset_left (s₁ := B) (s₂ := X)))
  have second (X : Tile) : ((B ∩ X).card:ℝ) ≤ (X.card:ℝ) := by
    exact_mod_cast (card_le_card (inter_subset_right (s₁ := B) (s₂ := X)))
  rw [bonds_count]
  exact ⟨by linarith only [first (cover A),first (pairSet A),first (full A)],
    by linarith only [first (cover A),first (pairSet A),second (full A)],
    by linarith only [first (cover A),second (pairSet A),second (full A),split_count A],
    by linarith only [second (cover A),second (pairSet A),second (full A),split_count A]⟩

/-- Exact finite arithmetic test for an attainable lattice score. -/
theorem sharp (p q : ℕ) (hp : 0 < p) (r : ℝ) :
    (∃ A B : Tile, A.card = p ∧ B.card = q ∧ r ≤ score A B) ↔
    ∃ f g : ℕ, f+3 ≤ 2*g ∧ g ≤ 2*f ∧
      6*p+f^2+g^2+3*f ≤ 4*f*g+3*g ∧
      r+f+g ≤ 3*p+3*q ∧ r+f+g ≤ 6*p ∧
      r+2*f+g ≤ 4*p+2*q ∧ r+f+2*g ≤ 5*p+q := by
  constructor
  · rintro ⟨A,B,rfl,rfl,h⟩
    obtain ⟨f,g,u,v,c,ha,hb⟩ := envelope A hp
    refine ⟨f,g,u,v,c,?_⟩
    have a : ((full A).card:ℝ) + f ≤ A.card := by exact_mod_cast ha
    have b : (A.card:ℝ) + g ≤ (cover A).card := by exact_mod_cast hb
    have i := inside_budget A
    obtain ⟨x,y,z,w⟩ := bonds_bounds A B
    unfold score at h
    exact ⟨by linarith only [a,b,h,i,x],by linarith only [a,b,h,i,w],
      by linarith only [a,b,h,i,y],by linarith only [a,b,h,i,z]⟩
  · rintro ⟨f,g,u,v,c,x,w,y,z⟩
    obtain ⟨A,rfl,ha,hb⟩ := shape u v c
    obtain ⟨B,rfl,t⟩ := fill A q
    have a : (A.card:ℝ) ≤ ((full A).card:ℝ) + f := by exact_mod_cast ha
    have b : ((cover A).card:ℝ) ≤ (A.card:ℝ) + g := by exact_mod_cast hb
    have i := inside_budget A
    refine ⟨A,B,rfl,rfl,?_⟩
    have hh := t (r-inside A) (by linarith only [a,b,i,x]) (by linarith only [a,b,i,y])
      (by linarith only [a,b,i,z]) (by linarith only [a,b,i,w])
    unfold score
    linarith only [hh]

end Interface

namespace Interface

lemma size_barriers {p f g : ℕ} (c : 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g) :
    2*p ≤ f^2+f ∧ 2*p+g ≤ g^2 := by
  have x : 3*(2*p) ≤ 3*(f^2+f)+2 := by
    rcases (show g ≤ 2*f+1 ∨ 2*f+2 ≤ g by omega) with t|t <;> nlinarith only [t,c]
  have y : 3*(2*p+g) ≤ 3*g^2+2 := by
    rcases (show f+2 ≤ 2*g ∨ 2*g ≤ f+1 by omega) with t|t <;> nlinarith only [t,c]
  omega

lemma tighten {p f g : ℕ} (hp : 0 < p) (c : 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g) :
    ∃ i j : ℕ, i ≤ f ∧ j ≤ g ∧ i+3 ≤ 2*j ∧ j ≤ 2*i ∧
      6*p+i^2+j^2+3*i ≤ 4*i*j+3*j := by
  obtain ⟨u,v⟩ := size_barriers c
  have h : 1 ≤ f := by
    by_contra! a
    rw [show f=0 by omega] at u
    simp at u
    omega
  have k : 2 ≤ g := by
    by_contra! a
    have : g^2 ≤ 1 := by nlinarith
    omega
  by_cases b : 2*f < g
  · exact ⟨f,2*f,le_rfl,b.le,by omega,le_rfl,by nlinarith only [u]⟩
  by_cases t : f ≤ 2*g
  · obtain ⟨i,a,l,m,n⟩ := normalize k (by omega) t c
    exact ⟨i,g,a,le_rfl,l,m,n⟩
  let i := 2*g-3
  have a : i+3 = 2*g := by omega
  exact ⟨i,g,by omega,le_rfl,a.le,by omega,
    by nlinarith only [v,congrArg (· ^ 2) a,congrArg (· * g) a,a]⟩

theorem optimum (p q : ℕ) (hp : 0 < p) (r : ℝ) :
    (∃ A B : Tile, A.card = p ∧ B.card = q ∧ r ≤ score A B) ↔
    ∃ f g : ℕ, 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g ∧
      r+f+g ≤ 3*p+3*q ∧ r+f+g ≤ 6*p ∧
      r+2*f+g ≤ 4*p+2*q ∧ r+f+2*g ≤ 5*p+q := by
  rw [sharp p q hp]
  constructor
  · rintro ⟨f,g,_,_,c,t⟩; exact ⟨f,g,c,t⟩
  · rintro ⟨f,g,c,h,k,l,m⟩
    obtain ⟨i,j,a,b,u,v,w⟩ := tighten hp c
    have x : (i:ℝ) ≤ f := by exact_mod_cast a
    have y : (j:ℝ) ≤ g := by exact_mod_cast b
    exact ⟨i,j,u,v,w,by linarith only [x,y,h],by linarith only [x,y,k],
      by linarith only [x,y,l],by linarith only [x,y,m]⟩

end Interface

namespace Interface

/-- Score in natural arithmetic. Here f is the loss of full triangles
and g is the excess number of anchors in the exterior. -/
theorem integral (p q t : ℕ) (hp : 0 < p) :
    (∃ A B : Tile, A.card = p ∧ B.card = q ∧ (t:ℝ) ≤ score A B) ↔
    ∃ f g : ℕ, 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g ∧
      t+f+g ≤ 3*p+3*q ∧ t+f+g ≤ 6*p ∧
      t+2*f+g ≤ 4*p+2*q ∧ t+f+2*g ≤ 5*p+q := by
  rw [optimum p q hp]
  norm_cast

def roof (p q t : ℕ) : ℕ := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
def offset (p q t : ℕ) : ℕ := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
def feasible (p R k : ℕ) : Prop := 12*p+3*(3*k-R)^2 ≤ k^2+3

lemma cap_left (p f g : ℕ) (d : f+1 ≤ g) :
    6*p+f^2+g^2+3*f ≤ 4*f*g+3*g ↔
    12*p+3*(g-(f+1))^2 ≤ (f+g)^2+3 := by
  obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le d
  rw [h,Nat.add_sub_cancel_left]
  constructor <;> intro a <;> nlinarith only [a]

lemma cap_right (p f g : ℕ) (d : g ≤ f+1) :
    6*p+f^2+g^2+3*f ≤ 4*f*g+3*g ↔
    12*p+3*(f+1-g)^2 ≤ (f+g)^2+3 := by
  let j := f+1-g
  have h : j+g=f+1 := by omega
  have l := congrArg (· ^ 2) h
  have r := congrArg (· * g) h
  change _ ↔ 12*p+3*j^2 ≤ _
  constructor <;> intro a <;> nlinarith only [a,l,r,h]

lemma test_of_pair {p q t f g : ℕ} (a : t < 3*p+3*q) (b : t < 6*p)
    (c : 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g)
    (u : t+f+g ≤ 3*p+3*q) (v : t+f+g ≤ 6*p)
    (x : t+2*f+g ≤ 4*p+2*q) (y : t+f+2*g ≤ 5*p+q) :
    f+g ≤ roof p q t ∧ feasible p (offset p q t) (f+g) := by
  constructor
  · unfold roof; omega
  unfold feasible offset
  rcases le_total (f+1) g with e|e
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _)
      ((cap_left p f g e).mp c)
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _)
      ((cap_right p f g e).mp c)

lemma halves (p k : ℕ) (h : 12*p ≤ k^2+3) :
    6*p+(k/2)^2+((k+1)/2)^2+3*(k/2) ≤ 4*(k/2)*((k+1)/2)+3*((k+1)/2) := by
  let f := k/2
  rcases (show k=2*f ∨ k=2*f+1 by omega) with t|t
  · have a : (k+1)/2=f := by omega
    rw [a]
    have l : 12*p ≤ 4*f^2+3 := by rw [t] at h; nlinarith only [h]
    have u : 3*p ≤ f^2 := by omega
    change 6*p+f^2+f^2+3*f ≤ 4*f*f+3*f
    nlinarith only [u]
  · have a : (k+1)/2=f+1 := by omega
    rw [a]
    rw [t] at h
    change 6*p+f^2+(f+1)^2+3*f ≤ 4*f*(f+1)+3*(f+1)
    nlinarith only [h]

set_option maxHeartbeats 600000 in
lemma pair_of_test {p q t k : ℕ} (a : t < 3*p+3*q) (b : t < 6*p)
    (l : k ≤ roof p q t) (h : feasible p (offset p q t) k) :
    ∃ f g : ℕ, 6*p+f^2+g^2+3*f ≤ 4*f*g+3*g ∧
      t+f+g ≤ 3*p+3*q ∧ t+f+g ≤ 6*p ∧
      t+2*f+g ≤ 4*p+2*q ∧ t+f+2*g ≤ 5*p+q := by
  let F := 4*p+2*q-(t+k)
  let G := 5*p+q-(t+k)
  unfold roof at l
  have e : F+(t+k)=4*p+2*q := by unfold F; omega
  have j : G+(t+k)=5*p+q := by unfold G; omega
  have z : k ≤ F+G := by omega
  by_cases left : F < k/2
  · let g := k-F
    refine ⟨F,g,?_,by omega,by omega,by omega,by omega⟩
    apply (cap_left p F g (by omega)).mpr
    rw [show F+g=k by omega]
    unfold feasible offset at h
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _) h
  by_cases right : G < (k+1)/2
  · let f := k-G
    refine ⟨f,G,?_,by omega,by omega,by omega,by omega⟩
    apply (cap_right p f G (by omega)).mpr
    rw [show f+G=k by omega]
    unfold feasible offset at h
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _) h
  exact ⟨k/2,(k+1)/2,halves p k (by unfold feasible at h; omega),
    by omega,by omega,by omega,by omega⟩

end Interface

namespace Interface

/-- Once the first test fails the positive part stays active.
The remaining test is a concave quadratic in the line count. -/
lemma quad {p R k : ℕ} (h : R ≤ 3*k) :
    feasible p R k ↔ 12*p+26*k^2+3*R^2 ≤ 18*k*R+3 := by
  let u := 3*k-R
  have v : u+R = 3*k := by omega
  have x := congrArg (· ^ 2) v
  have y := congrArg (· * R) v
  change 12*p+3*u^2 ≤ _ ↔ _
  constructor <;> intro a <;> nlinarith only [a,x,y]

def peak (m B R : ℕ) : ℕ := max m (min B ((9*R+13)/26))

lemma best {m B R k p : ℕ} (a : m ≤ k) (b : k ≤ B) (u : 12*p ≤ m^2+3)
    (h : feasible p R k) (fail : ¬feasible p R m) :
    feasible p R (peak m B R) := by
  let j := peak m B R
  have z : R ≤ 3*m := by
    by_contra! c
    unfold feasible at fail
    rw [Nat.sub_eq_zero_of_le c.le] at fail
    omega
  have v : m ≤ j := le_max_left _ _
  have d := (quad (p := p) (show R ≤ 3*k by omega)).mp h
  apply (quad (p := p) (show R ≤ 3*j by omega)).mpr
  rcases lt_trichotomy k j with s | s | s
  · have eq : 26*(k+j) ≤ 18*R := by unfold j peak at *; omega
    have r := Nat.mul_le_mul_left (j-k) eq
    have e : j-k+k=j := by omega
    nlinarith only [d,r,congrArg (· * (k+j)) e,congrArg (· * R) e]
  · rwa [← s]
  · have eq : 18*R ≤ 26*(k+j) := by unfold j peak at *; omega
    have r := Nat.mul_le_mul_left (k-j) eq
    have e : k-j+j=k := by omega
    nlinarith only [d,r,congrArg (· * (k+j)) e,congrArg (· * R) e]

theorem two_tests (p q t m : ℕ) (hp : 0 < p)
    (a : t < 3*p+3*q) (b : t < 6*p)
    (u : 12*p ≤ m^2+3) (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) :
    (∃ A B : Tile, A.card = p ∧ B.card = q ∧ (t:ℝ) ≤ score A B) ↔
      m ≤ roof p q t ∧ (feasible p (offset p q t) m ∨
        feasible p (offset p q t) (peak m (roof p q t) (offset p q t))) := by
  rw [integral _ _ _ hp]
  constructor
  · rintro ⟨f,g,c,d,e,x,y⟩
    obtain ⟨l,h⟩ := test_of_pair a b c d e x y
    have m' := v (f+g) (by unfold feasible at h; omega)
    exact ⟨m'.trans l,or_iff_not_imp_left.mpr (best m' l u h)⟩
  rintro ⟨l,h|h⟩
  · exact pair_of_test a b l h
  · exact pair_of_test a b (max_le l (min_le_left _ _)) h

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

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Patch := Finset Pt

def sq (p q : Pt) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def sep (P : Patch) := ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ sq p q
def count (P Q : Patch) (r : ℝ) :=
  ∑ x ∈ P, ∑ y ∈ Q, if sq x y = r then (1:ℝ) else 0

lemma swap_sq (x y : Pt) : sq x y = sq y x := by unfold sq; ring

@[simp] lemma sq_refl (x : Pt) : sq x x = 0 := by simp [sq]

lemma sub_sq (x y : Pt) : (x-y).1^2 + (x-y).2^2 = sq x y := rfl

end
end PlanePair

namespace PlanePair
open Finset
open scoped Classical

lemma variance (S : Patch) (x : Pt → ℝ) :
    (∑ p ∈ S, ∑ q ∈ S, (x p-x q)^2) =
       2*S.card*(∑ p ∈ S, (x p)^2) - 2*(∑ p ∈ S, x p)^2 := by
  have sub (p q : Pt) : (x p-x q)^2 = (x p)^2 + (x q)^2 - (2*x p)*x q := by ring
  simp only [sub,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    ← sum_mul]
  ring

lemma shell (S : Patch) (a : Pt) :
    (∑ p ∈ S, ∑ q ∈ S, sq p q) ≤ 2*S.card*(∑ p ∈ S, sq a p) := by
  let x := fun p : Pt => a.1 - p.1
  let y := fun p : Pt => a.2 - p.2
  have e (p q : Pt) : sq p q = (x p-x q)^2 + (y p-y q)^2 := by unfold x y sq; ring
  have h : (∑ p ∈ S, ∑ q ∈ S, sq p q) = (∑ p ∈ S, ∑ q ∈ S, (x p-x q)^2) +
      (∑ p ∈ S, ∑ q ∈ S, (y p-y q)^2) := by
    simp only [e,sum_add_distrib]
  have w : (∑ p ∈ S, sq a p) = (∑ p ∈ S, (x p)^2) + (∑ p ∈ S, (y p)^2) :=
    sum_add_distrib
  rw [h,variance,variance,w]
  linarith only [sq_nonneg (∑ p ∈ S, x p),sq_nonneg (∑ p ∈ S, y p)]

lemma at_most_three (Q : Patch) (h : sep Q) (a : Pt) :
    (∑ y ∈ Q, if sq a y = 1/3 then (1:ℝ) else 0) ≤ 3 := by
  let S := Q.filter fun y => sq a y = 1/3
  have sub : S ⊆ Q := filter_subset _ _
  have c : #S ≤ 3 := by
    have low (p : Pt) (hp : p ∈ S) :
        (S.card:ℝ)-1 ≤ ∑ q ∈ S, sq p q := by
      have bond : ∀ q ∈ S, (1:ℝ) - (if q=p then 1 else 0) ≤ sq p q := by
        intro q hq
        by_cases he : q = p
        · subst q; simp
        · rw [if_neg he,sub_zero]
          exact h p (sub hp) q (sub hq) (Ne.symm he)
      have a' := sum_le_sum bond
      simpa [sum_sub_distrib,hp] using a'
    have t := (sum_le_sum low).trans (shell S a)
    have v : (∑ p ∈ S, sq a p) = ∑ _ ∈ S, (1/3:ℝ) :=
      sum_congr rfl fun p hp => (mem_filter.mp hp).2
    rw [v,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at t
    have : (S.card:ℝ) ≤ 3 := by nlinarith
    exact_mod_cast this
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast c

lemma count_symm (P Q : Patch) (r : ℝ) : count P Q r = count Q P r := by
  unfold count
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  simp only [swap_sq p q]

lemma cross_left (P Q : Patch) (h : sep Q) :
    count P Q (1/3) ≤ 3*P.card := by
  have u := sum_le_sum (s := P) fun p _ => at_most_three Q h p
  rw [sum_const,nsmul_eq_mul,mul_comm] at u
  exact u

lemma cross_right (P Q : Patch) (h : sep P) :
    count P Q (1/3) ≤ 3*Q.card := by
  rw [count_symm]; exact cross_left Q P h

end PlanePair

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

def dot (u v : Pt) : ℝ := u.1*v.1 + u.2*v.2
def len (u : Pt) := dot u u
def ray (x a : Pt) : Pt := (Real.sqrt (sq x a))⁻¹ • (a-x)
def share (Q : Patch) (x a : Pt) :=
  x ≠ a ∧ ∃ y ∈ Q, sq x y = 1/3 ∧ sq a y = 1/3

lemma share_symm {Q : Patch} {x a : Pt} (h : share Q x a) : share Q a x := by
  obtain ⟨ne,y,hy,hx,ha⟩ := h
  exact ⟨ne.symm,y,hy,ha,hx⟩

lemma len_sub (a x : Pt) : len (a-x) = sq a x := by
  simp only [len,dot,sq,Prod.fst_sub,Prod.snd_sub,pow_two]

lemma len_nn (u : Pt) : 0 ≤ len u := by
  simp only [len,dot,← pow_two]; positivity

lemma unit_ray {x a : Pt} (h : 1 ≤ sq x a) : len (ray x a) = 1 := by
  have e : len (ray x a) = ((Real.sqrt (sq x a))⁻¹)^2 * len (a-x) := by
    simp only [len,dot,ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  rw [e,len_sub,swap_sq a x,inv_pow,Real.sq_sqrt (by linarith),inv_mul_cancel₀ (by linarith)]

lemma ray_one (x a : Pt) (h : sq x a = 1) : ray x a = a-x := by simp [ray,h]

lemma cone {x a y : Pt} (h : 1 ≤ sq x a) (u : sq x y = 1/3) (v : sq a y = 1/3) :
    1 ≤ 2*dot (ray x a) (y-x) := by
  have l : 2*dot (a-x) (y-x) = sq x a := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub,sq] at *
    linarith only [u,v]
  have e : 2*dot (ray x a) (y-x) = (Real.sqrt (sq x a))⁻¹ * (2*dot (a-x) (y-x)) := by
    simp only [dot,ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  have p : 0 < Real.sqrt (sq x a) := Real.sqrt_pos.mpr (by linarith)
  rw [e,l, le_inv_mul_iff₀ p]
  nlinarith [Real.sq_sqrt (show 0 ≤ sq x a by linarith)]

/-- The two different supporting centers are at least a unit apart.
Completing two squares gives at least a unit chord between the rays. -/
lemma two_cones {a b y z : Pt}
    (ua : len a = 1) (ub : len b = 1) (ry : len y = 1/3) (rz : len z = 1/3)
    (s : 1 ≤ len (y-z)) (x : 1 ≤ 2*dot a y) (w : 1 ≤ 2*dot b z) :
    1 ≤ len (a-b) := by
  have l := len_nn (a+b-(3:ℝ) • (y+z))
  have m := len_nn (a-b-(y-z))
  simp only [len,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linarith only [ua,ub,ry,rz,s,x,w,l,m]

lemma distinct_rays {x a b y z : Pt} (ha : 1 ≤ sq x a) (hb : 1 ≤ sq x b)
    (hy : sq x y = 1/3) (ay : sq a y = 1/3)
    (hz : sq x z = 1/3) (bz : sq b z = 1/3) (s : 1 ≤ sq y z) :
    1 ≤ len (ray x a-ray x b) := by
  apply two_cones (unit_ray ha) (unit_ray hb) _ _ _ (cone ha hy ay) (cone hb hz bz)
  · rw [len_sub,swap_sq]; exact hy
  · rw [len_sub,swap_sq]; exact hz
  · rwa [sub_sub_sub_cancel_right,len_sub]

lemma unique_center {x a y z : Pt} (ha : 1 ≤ sq x a)
    (hy : sq x y = 1/3) (ay : sq a y = 1/3)
    (hz : sq x z = 1/3) (az : sq a z = 1/3)
    (s : 1 ≤ sq y z) : False := by
  have d := distinct_rays ha ha hy ay hz az s
  norm_num [len,dot] at d

lemma equilateral {x a b y : Pt} (ha : 1 ≤ sq x a) (hb : 1 ≤ sq x b)
    (hc : 1 ≤ sq a b) (hy : sq x y = 1/3) (ay : sq a y = 1/3) (by' : sq b y = 1/3) :
    sq x a = 1 ∧ sq x b = 1 ∧ sq a b = 1 := by
  have t : sq x a + sq x b + sq a b ≤ 3 := by
    have m := len_nn (x+a+b-(3:ℝ) • y)
    simp only [len,dot,sq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linarith only [hy,ay,by',m]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem separated_rays (P Q : Patch) (hp : sep P) (hq : sep Q) (x : Pt) (hx : x ∈ P)
    (a : Pt) (ha : a ∈ P) (b : Pt) (hb : b ∈ P) (ne : a ≠ b)
    (u : share Q x a) (v : share Q x b) : 1 ≤ len (ray x a-ray x b) := by
  obtain ⟨nx,y,hy,xy,ay⟩ := u
  obtain ⟨nb,z,hz,xz,bz⟩ := v
  have l := hp x hx a ha nx
  have m := hp x hx b hb nb
  by_cases eq : y = z
  · subst z
    have n := hp a ha b hb ne
    obtain ⟨ea,eb,_⟩ := equilateral l m n xy ay bz
    rw [ray_one _ _ ea,ray_one _ _ eb,sub_sub_sub_cancel_right,len_sub]
    exact n
  exact distinct_rays l m xy ay xz bz (hq y hy z hz eq)

end
end PlanePair

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/proofs/Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H3.lean (via LTS Wiki)
-- Credit: @minimumnz, Left to Solve #17353, for the sector-chain
-- and antichain proof of the Harborth inequality.
-- Adapted to Cartesian pairs, squared distances and ordered sums.
namespace PlanePair
open Finset
open scoped Classical

/-! ### Part 1: Box-peeling antichain inequality -/

private def IsAntichain3 (A : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p.1 ≤ q.1 → p.2.1 ≤ q.2.1 → p.2.2 ≤ q.2.2 → p = q

private lemma peel_step (a b c m : ℤ) (ha : c ≤ a) (hb : c ≤ b)
    (h : 12 * m ≤ (a + b + c - 2) ^ 2 + 3) :
    12 * (m + c) ≤ (a + b + c) ^ 2 + 3 := by
  by_cases he : a + b = 2 * c
  · have h₁ : a = c := by omega
    have h₂ : b = c := by omega
    subst a
    subst b
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' c <;>
      ring_nf at h ⊢ <;> omega
  · have h' : 2 * c + 1 ≤ a + b := by omega
    linarith [show (a + b + c) ^ 2 - (a + b + c - 2) ^ 2 = 4 * (a + b + c) - 4 by ring]

private lemma antichain_box_bound :
    ∀ d a b c : ℕ, a + b + c = d →
    ∀ A : Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ A, p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c) →
      IsAntichain3 A →
      12 * A.card ≤ d ^ 2 + 3 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b c habc A hbox hanti
    -- Reduce to the case `c ≤ a` and `c ≤ b` by permuting coordinates.
    suffices hmin : ∀ (a' b' c' : ℕ), a' + b' + c' = d → c' ≤ a' → c' ≤ b' →
        ∀ B : Finset (ℕ × ℕ × ℕ),
          (∀ p ∈ B, p.1 < a' ∧ p.2.1 < b' ∧ p.2.2 < c') →
          IsAntichain3 B → 12 * B.card ≤ d ^ 2 + 3 by
      by_cases hca : c ≤ a
      · by_cases hcb : c ≤ b
        · exact hmin a b c habc hca hcb A hbox hanti
        · -- `b < c ≤ a`: swap `b` and `c`
          let B := A.image (fun p => (p.1, p.2.2, p.2.1))
          have hcard : B.card = A.card := by
            apply card_image_of_injective
            intro p q h
            rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1, h.2.2, h.2.1⟩
          rw [← hcard]
          refine hmin a c b (by omega) (by omega) (by omega) B ?_ ?_
          · intro p hp
            rcases mem_image.mp hp with ⟨q, hq, rfl⟩
            have hq' := hbox q hq
            exact ⟨hq'.1, hq'.2.2, hq'.2.1⟩
          · intro p hp q hq h1 h2 h3
            rcases mem_image.mp hp with ⟨p', hp', rfl⟩
            rcases mem_image.mp hq with ⟨q', hq', rfl⟩
            have := hanti p' hp' q' hq' h1 h3 h2
            subst this; rfl
      · by_cases hab : a ≤ b
        · -- `a < c` and `a ≤ b`: swap `a` and `c`
          let B := A.image (fun p => (p.2.2, p.2.1, p.1))
          have hcard : B.card = A.card := by
            apply card_image_of_injective
            intro p q h
            rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.2.2, h.2.1, h.1⟩
          rw [← hcard]
          refine hmin c b a (by omega) (by omega) (by omega) B ?_ ?_
          · intro p hp
            rcases mem_image.mp hp with ⟨q, hq, rfl⟩
            have hq' := hbox q hq
            exact ⟨hq'.2.2, hq'.2.1, hq'.1⟩
          · intro p hp q hq h1 h2 h3
            rcases mem_image.mp hp with ⟨p', hp', rfl⟩
            rcases mem_image.mp hq with ⟨q', hq', rfl⟩
            have := hanti p' hp' q' hq' h3 h2 h1
            subst this; rfl
        · -- `b < a < c`: swap `b` and `c`
          let B := A.image (fun p => (p.1, p.2.2, p.2.1))
          have hcard : B.card = A.card := by
            apply card_image_of_injective
            intro p q h
            rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1, h.2.2, h.2.1⟩
          rw [← hcard]
          refine hmin a c b (by omega) (by omega) (by omega) B ?_ ?_
          · intro p hp
            rcases mem_image.mp hp with ⟨q, hq, rfl⟩
            have hq' := hbox q hq
            exact ⟨hq'.1, hq'.2.2, hq'.2.1⟩
          · intro p hp q hq h1 h2 h3
            rcases mem_image.mp hp with ⟨p', hp', rfl⟩
            rcases mem_image.mp hq with ⟨q', hq', rfl⟩
            have := hanti p' hp' q' hq' h1 h3 h2
            subst this; rfl
    intro a' b' c' habc' hca hcb B hB hBanti
    by_cases hc0 : c' = 0
    · have hBe : B = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        have := (hB p hp).2.2
        omega
      simp [hBe]
    · have hc_pos : 1 ≤ c' := Nat.pos_of_ne_zero hc0
      have ha_pos : 1 ≤ a' := by omega
      have hb_pos : 1 ≤ b' := by omega
      let L := B.filter (fun p => p.2.1 = 0 ∨ p.1 = a' - 1)
      let R := B.filter (fun p => ¬ (p.2.1 = 0 ∨ p.1 = a' - 1))
      have hcard_split : L.card + R.card = B.card :=
        card_filter_add_card_filter_not _
      have hL_le : L.card ≤ c' := by
        have hsub : L.image (fun p => p.2.2) ⊆ range c' := by
          intro z hz
          rcases mem_image.mp hz with ⟨p, hp, rfl⟩
          exact mem_range.mpr (hB p (mem_filter.mp hp).1).2.2
        have hinj : Set.InjOn (fun p : ℕ × ℕ × ℕ => p.2.2) (L : Set (ℕ × ℕ × ℕ)) := by
          intro p hp q hq heq
          have hp' := mem_filter.mp (mem_coe.mp hp)
          have hq' := mem_filter.mp (mem_coe.mp hq)
          have hpb := hB p hp'.1
          have hqb := hB q hq'.1
          -- On the L-shape `y = 0 ∨ x = a' - 1`, any two `(x, y)` are comparable!
          have hcomp : (p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1) ∨ (q.1 ≤ p.1 ∧ q.2.1 ≤ p.2.1) := by
            rcases hp'.2 with hpy | hpx <;> rcases hq'.2 with hqy | hqx
            · rcases le_total p.1 q.1 with h | h
              · exact Or.inl ⟨h, by omega⟩
              · exact Or.inr ⟨h, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
            · rcases le_total p.2.1 q.2.1 with h | h
              · exact Or.inl ⟨by omega, h⟩
              · exact Or.inr ⟨by omega, h⟩
          rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hBanti p hp'.1 q hq'.1 h1 h2 heq.le
          · exact (hBanti q hq'.1 p hp'.1 h1 h2 heq.ge).symm
        calc L.card = (L.image (fun p => p.2.2)).card := (card_image_of_injOn hinj).symm
          _ ≤ (range c').card := card_le_card hsub
          _ = c' := card_range c'
      let R' := R.image (fun p => (p.1, p.2.1 - 1, p.2.2))
      have hR_card : R'.card = R.card := by
        apply card_image_of_injOn
        intro p hp q hq heq
        have hp' := mem_filter.mp (mem_coe.mp hp)
        have hq' := mem_filter.mp (mem_coe.mp hq)
        rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩
        simp only [Prod.mk.injEq] at heq ⊢
        refine ⟨heq.1, ?_, heq.2.2⟩
        have hp2 : p2 ≠ 0 := fun h => hp'.2 (Or.inl h)
        have hq2 : q2 ≠ 0 := fun h => hq'.2 (Or.inl h)
        omega
      have hR'_box : ∀ p ∈ R', p.1 < a' - 1 ∧ p.2.1 < b' - 1 ∧ p.2.2 < c' := by
        intro p hp
        rcases mem_image.mp hp with ⟨q, hq, rfl⟩
        have hq' := mem_filter.mp hq
        have hqb := hB q hq'.1
        have hq1 : q.1 ≠ a' - 1 := fun h => hq'.2 (Or.inr h)
        have hq2 : q.2.1 ≠ 0 := fun h => hq'.2 (Or.inl h)
        dsimp only
        exact ⟨by have := hqb.1; omega, by have := hqb.2.1; omega, hqb.2.2⟩
      have hR'_anti : IsAntichain3 R' := by
        intro p hp q hq h1 h2 h3
        rcases mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases mem_image.mp hq with ⟨q', hq', rfl⟩
        have hp'' := mem_filter.mp hp'
        have hq'' := mem_filter.mp hq'
        have hp2 : p'.2.1 ≠ 0 := fun h => hp''.2 (Or.inl h)
        have hq2 : q'.2.1 ≠ 0 := fun h => hq''.2 (Or.inl h)
        dsimp only at h1 h2 h3
        have heq := hBanti p' hp''.1 q' hq''.1 h1 (by omega) h3
        subst heq; rfl
      have hih := ih (d - 2) (by omega) (a' - 1) (b' - 1) c' (by omega) R' hR'_box hR'_anti
      rw [hR_card] at hih
      have hpeel := peel_step (a' : ℤ) (b' : ℤ) (c' : ℤ) (R.card : ℤ)
        (by exact_mod_cast hca) (by exact_mod_cast hcb)
        (by
          have h1 : (a' : ℤ) + (b' : ℤ) + (c' : ℤ) - 2 = ((d - 2 : ℕ) : ℤ) := by omega
          rw [h1]
          exact_mod_cast hih)
      have hfinal : (12 : ℤ) * (B.card : ℤ) ≤ ((a' : ℤ) + (b' : ℤ) + (c' : ℤ)) ^ 2 + 3 := by
        have hbc : (B.card : ℤ) ≤ (R.card : ℤ) + (c' : ℤ) := by omega
        linarith
      have hd_eq : (a' : ℤ) + (b' : ℤ) + (c' : ℤ) = (d : ℤ) := by omega
      rw [hd_eq] at hfinal
      exact_mod_cast hfinal

/-! ### Part 2: Linear forms and local sector uniqueness -/

private noncomputable def lam (t : ℝ) (i : Fin 3) (p : Pt) : ℝ :=
  let X := p.1 - t * p.2
  let Y := p.2 + t * p.1
  match i with
  | 0 => 2 * X
  | 1 => -X + Real.sqrt 3 * Y
  | 2 => -X - Real.sqrt 3 * Y

private lemma lam_sum_zero (t : ℝ) (p : Pt) :
    lam t 0 p + lam t 1 p + lam t 2 p = 0 := by
  simp only [lam]
  ring

private lemma lam_sub (t : ℝ) (i : Fin 3) (p q : Pt) :
    lam t i (p - q) = lam t i p - lam t i q := by
  fin_cases i <;> simp only [lam, Prod.fst_sub,Prod.snd_sub] <;> ring

private lemma F_lam_eq (t : ℝ) (i : Fin 3) (w : Pt) :
    let j : Fin 3 := i + 1
    let k : Fin 3 := i + 2
    (lam t j w) ^ 2 + (lam t j w) * (lam t k w) + (lam t k w) ^ 2 =
      3 * (1 + t ^ 2) * (w.1^2 + w.2^2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  match i with
  | 0 => change (lam t 1 w) ^ 2 + lam t 1 w * lam t 2 w + (lam t 2 w) ^ 2 = _; dsimp only [lam]; ring_nf; rw [h3]; ring
  | 1 => change (lam t 2 w) ^ 2 + lam t 2 w * lam t 0 w + (lam t 0 w) ^ 2 = _; dsimp only [lam]; ring_nf; rw [h3]; ring
  | 2 => change (lam t 0 w) ^ 2 + lam t 0 w * lam t 1 w + (lam t 1 w) ^ 2 = _; dsimp only [lam]; ring_nf; rw [h3]; ring

private lemma sector_F_lt {u v s w D : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (hw : 0 < w)
    (h1 : u ^ 2 + u * v + v ^ 2 = D) (h2 : s ^ 2 + s * w + w ^ 2 = D) :
    (u - s) ^ 2 + (u - s) * (v - w) + (v - w) ^ 2 < D := by
  have huv : D < (u + v) ^ 2 := by nlinarith
  have hsw : D < (s + w) ^ 2 := by nlinarith
  have hprod : D < (u + v) * (s + w) := by
    rcases le_total (u + v) (s + w) with h | h
    · exact huv.trans_le (by nlinarith)
    · exact hsw.trans_le (by nlinarith)
  nlinarith

private lemma exists_generic_t (S : Finset Pt) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ i : Fin 3, lam t i p ≠ lam t i q := by
  -- For each `p ≠ q` and `i : Fin 3`, `lam t i (p - q) = A_i(p - q) + t * B_i(p - q)`
  -- where `(A_i, B_i) ≠ (0, 0)`, so it has at most one root `t`.
  let badPair : Pt × Pt × Fin 3 → Finset ℝ := fun ⟨p, q, i⟩ =>
    let dx := p.1 - q.1
    let dy := p.2 - q.2
    let a := match i with
      | 0 => 2 * dx
      | 1 => -dx + Real.sqrt 3 * dy
      | 2 => -dx - Real.sqrt 3 * dy
    let b := match i with
      | 0 => -2 * dy
      | 1 => dy + Real.sqrt 3 * dx
      | 2 => dy - Real.sqrt 3 * dx
    if b = 0 then ∅ else {-a / b}
  let bad : Finset ℝ := (S.offDiag ×ˢ (univ : Finset (Fin 3))).biUnion
    (fun x => badPair (x.1.1, x.1.2, x.2))
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq i heq => ht ?_⟩
  apply mem_biUnion.mpr
  refine ⟨((p, q), i), mem_product.mpr ⟨mem_offDiag.mpr ⟨hp, hq, hpq⟩, mem_univ i⟩, ?_⟩
  have h0 : lam t i (p - q) = 0 := by rw [lam_sub, heq, sub_self]
  have hneq : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    apply Prod.ext
    · exact sub_eq_zero.mp h.1
    · exact sub_eq_zero.mp h.2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  match i with
  | 0 =>
    dsimp only [badPair]
    have hlin : 2 * (p.1 - q.1) + t * (-2 * (p.2 - q.2)) = 0 := by
      dsimp only [lam] at h0; simp only [Prod.fst_sub,Prod.snd_sub] at h0; linear_combination h0
    by_cases hb : -2 * (p.2 - q.2) = 0
    · exfalso
      rw [hb, mul_zero, add_zero] at hlin
      rcases hneq with hx | hy
      · exact hx (by linarith)
      · exact hy (by linarith)
    · rw [if_neg hb, mem_singleton]
      exact (eq_div_iff hb).mpr (by linear_combination hlin)
  | 1 =>
    dsimp only [badPair]
    have hlin : (-((p.1 - q.1)) + Real.sqrt 3 * (p.2 - q.2)) +
        t * ((p.2 - q.2) + Real.sqrt 3 * (p.1 - q.1)) = 0 := by
      dsimp only [lam] at h0; simp only [Prod.fst_sub,Prod.snd_sub] at h0; linear_combination h0
    by_cases hb : (p.2 - q.2) + Real.sqrt 3 * (p.1 - q.1) = 0
    · exfalso
      rw [hb, mul_zero, add_zero] at hlin
      have hsq : 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 0 := by
        have h1 : (-(p.1 - q.1) + Real.sqrt 3 * (p.2 - q.2)) ^ 2 = 0 := by rw [hlin]; ring
        have h2 : ((p.2 - q.2) + Real.sqrt 3 * (p.1 - q.1)) ^ 2 = 0 := by rw [hb]; ring
        linear_combination h1 + h2 - ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * h3
      rcases hneq with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (p.2 - q.2)]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (p.1 - q.1)]
    · rw [if_neg hb, mem_singleton]
      exact (eq_div_iff hb).mpr (by linear_combination hlin)
  | 2 =>
    dsimp only [badPair]
    have hlin : (-((p.1 - q.1)) - Real.sqrt 3 * (p.2 - q.2)) +
        t * ((p.2 - q.2) - Real.sqrt 3 * (p.1 - q.1)) = 0 := by
      dsimp only [lam] at h0; simp only [Prod.fst_sub,Prod.snd_sub] at h0; linear_combination h0
    by_cases hb : (p.2 - q.2) - Real.sqrt 3 * (p.1 - q.1) = 0
    · exfalso
      rw [hb, mul_zero, add_zero] at hlin
      have hsq : 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 0 := by
        have h1 : (-(p.1 - q.1) - Real.sqrt 3 * (p.2 - q.2)) ^ 2 = 0 := by rw [hlin]; ring
        have h2 : ((p.2 - q.2) - Real.sqrt 3 * (p.1 - q.1)) ^ 2 = 0 := by rw [hb]; ring
        linear_combination h1 + h2 - ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * h3
      rcases hneq with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (p.2 - q.2)]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (p.1 - q.1)]
    · rw [if_neg hb, mem_singleton]
      exact (eq_div_iff hb).mpr (by linear_combination hlin)

/-! ### Part 3: Chains, ranks, and edge-chain counting -/

private lemma chain_add_edges_le {V : Type*} [DecidableEq V]
    (S : Finset V) (Q R : V → V → Prop) (E : Finset (V × V))
    (hQ_trans : ∀ {x y z}, Q x y → Q y z → Q x z)
    (hQR_disj : ∀ {x y}, Q x y → ¬ R x y ∧ ¬ R y x)
    (hQ_irrefl : ∀ x, ¬ Q x x)
    (hE_mem : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ Q e.1 e.2)
    (hE_fst : Set.InjOn Prod.fst (E : Set (V × V)))
    (hE_snd : Set.InjOn Prod.snd (E : Set (V × V)))
    (C : Finset V) (hCS : C ⊆ S)
    (hC_chain : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) :
    C.card + E.card ≤ S.card := by
  let D : Finset V := S.filter (fun x => x ∈ C ∨ ∃ c ∈ C, Q x c)
  let φ : V × V → V := fun e => if e.2 ∈ D then e.1 else e.2
  have hφ_maps : ∀ e ∈ E, φ e ∈ S \ C := by
    intro e he
    have he' := hE_mem e he
    dsimp only [φ]
    split_ifs with h2D
    · rw [mem_sdiff]
      refine ⟨he'.1, fun h1C => ?_⟩
      have h2' := (mem_filter.mp h2D).2
      rcases h2' with h2C | ⟨c, hcC, hQ2c⟩
      · have hne : e.1 ≠ e.2 := fun h => hQ_irrefl e.1 (h ▸ he'.2.2)
        rcases hC_chain e.1 h1C e.2 h2C hne with hR | hR
        · exact (hQR_disj he'.2.2).1 hR
        · exact (hQR_disj he'.2.2).2 hR
      · have hQ1c : Q e.1 c := hQ_trans he'.2.2 hQ2c
        have hne : e.1 ≠ c := fun h => hQ_irrefl e.1 (h ▸ hQ1c)
        rcases hC_chain e.1 h1C c hcC hne with hR | hR
        · exact (hQR_disj hQ1c).1 hR
        · exact (hQR_disj hQ1c).2 hR
    · rw [mem_sdiff]
      refine ⟨he'.2.1, fun h2C => h2D (mem_filter.mpr ⟨he'.2.1, Or.inl h2C⟩)⟩
  have h1_in_D : ∀ e ∈ E, e.2 ∈ D → e.1 ∈ D := by
    intro e he h2D
    have he' := hE_mem e he
    have h2' := (mem_filter.mp h2D).2
    refine mem_filter.mpr ⟨he'.1, Or.inr ?_⟩
    rcases h2' with h2C | ⟨c, hcC, hQ2c⟩
    · exact ⟨e.2, h2C, he'.2.2⟩
    · exact ⟨c, hcC, hQ_trans he'.2.2 hQ2c⟩
  have hφ_inj : Set.InjOn φ (E : Set (V × V)) := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only [φ] at heq
    by_cases h1 : e₁.2 ∈ D <;> by_cases h2 : e₂.2 ∈ D <;> simp only [h1, h2, ↓reduceIte] at heq
    · exact hE_fst he₁ he₂ heq
    · exact absurd (heq ▸ h1_in_D e₁ (mem_coe.mp he₁) h1) h2
    · exact absurd (heq.symm ▸ h1_in_D e₂ (mem_coe.mp he₂) h2) h1
    · exact hE_snd he₁ he₂ heq
  have hle : E.card ≤ (S \ C).card :=
    card_le_card_of_injOn φ (fun e he => mem_coe.mpr (hφ_maps e (mem_coe.mp he))) hφ_inj
  rw [card_sdiff_of_subset hCS] at hle
  have hC_le : C.card ≤ S.card := card_le_card hCS
  omega

private noncomputable def rk {V : Type*} [DecidableEq V] (S : Finset V) (R : V → V → Prop) (p : V) : ℕ :=
  (S.powerset.filter (fun C =>
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∧ ∀ x ∈ C, R x p)).sup card

private lemma rk_exists_chain {V : Type*} [DecidableEq V] (S : Finset V) (R : V → V → Prop) (p : V) :
    ∃ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∧ (∀ x ∈ C, R x p) ∧ C.card = rk S R p := by
  let F := S.powerset.filter (fun C =>
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∧ ∀ x ∈ C, R x p)
  have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S, by simp, by simp⟩⟩
  obtain ⟨C, hCF, hCmax⟩ := exists_mem_eq_sup F hne card
  have hCF' := mem_filter.mp hCF
  exact ⟨C, mem_powerset.mp hCF'.1, hCF'.2.1, hCF'.2.2, hCmax.symm⟩

private lemma rk_lt {V : Type*} [DecidableEq V] (S : Finset V) (R : V → V → Prop)
    (hR_irrefl : ∀ x, ¬ R x x) (hR_trans : ∀ {x y z}, R x y → R y z → R x z)
    {p q : V} (hp : p ∈ S) (hpq : R p q) : rk S R p < rk S R q := by
  obtain ⟨C, hCS, hCchain, hClt, hCcard⟩ := rk_exists_chain S R p
  have hpC : p ∉ C := fun h => hR_irrefl p (hClt p h)
  have hmem : insert p C ∈ S.powerset.filter (fun D =>
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → R x y ∨ R y x) ∧ ∀ x ∈ D, R x q) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hCS), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inr (hClt y hy')
      · exact Or.inl (hClt x hx')
      · exact hCchain x hx' y hy' hxy
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hpq
      · exact hR_trans (hClt x hx') hpq
  have hle : (insert p C).card ≤ rk S R q := le_sup (f := card) hmem
  rw [card_insert_of_notMem hpC, hCcard] at hle
  omega

private lemma rk_lt_sub {V : Type*} [DecidableEq V]
    (S : Finset V) (Q R : V → V → Prop) (E : Finset (V × V))
    (hQ_trans : ∀ {x y z}, Q x y → Q y z → Q x z)
    (hQR_disj : ∀ {x y}, Q x y → ¬ R x y ∧ ¬ R y x)
    (hQ_irrefl : ∀ x, ¬ Q x x)
    (hR_irrefl : ∀ x, ¬ R x x)
    (hE_mem : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ Q e.1 e.2)
    (hE_fst : Set.InjOn Prod.fst (E : Set (V × V)))
    (hE_snd : Set.InjOn Prod.snd (E : Set (V × V)))
    {p : V} (hp : p ∈ S) : rk S R p < S.card - E.card := by
  obtain ⟨C, hCS, hCchain, hClt, hCcard⟩ := rk_exists_chain S R p
  have hpC : p ∉ C := fun h => hR_irrefl p (hClt p h)
  have hbd := chain_add_edges_le S Q R E hQ_trans hQR_disj hQ_irrefl hE_mem hE_fst hE_snd
    (insert p C) (insert_subset hp hCS) (by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inr (hClt y hy')
      · exact Or.inl (hClt x hx')
      · exact hCchain x hx' y hy' hxy)
  rw [card_insert_of_notMem hpC, hCcard] at hbd
  omega

private lemma lam_ray (t : ℝ) (i : Fin 3) (x a : Pt) :
    lam t i (ray x a) =
      (Real.sqrt (sq x a))⁻¹ * (lam t i a - lam t i x) := by
  rw [← lam_sub]
  fin_cases i <;>
    simp only [lam,ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private lemma cone_exclusion (t : ℝ) (i : Fin 3) (a b : Pt)
    (ha : len a = 1) (hb : len b = 1) (hs : 1 ≤ len (a-b))
    (p : 0 < lam t (i+1) a) (q : 0 < lam t (i+2) a)
    (r : 0 < lam t (i+1) b) (w : 0 < lam t (i+2) b) : False := by
  have eq (z : Pt) : (lam t (i+1) z)^2 + lam t (i+1) z * lam t (i+2) z +
      (lam t (i+2) z)^2 = 3*(1+t^2)*len z := by
    rw [F_lam_eq]
    simp only [len,dot,pow_two]
  have h := sector_F_lt p q r w
    ((eq a).trans (by rw [ha,mul_one])) ((eq b).trans (by rw [hb,mul_one]))
  rw [← lam_sub,← lam_sub,eq] at h
  nlinarith only [sq_nonneg t, h,hs]

private lemma backwards (t : ℝ) (i : Fin 3) (x a : Pt)
    (d : 1 ≤ sq x a) (h : lam t i a < lam t i x) :
    0 < lam t i (-ray x a) := by
  have n (v : Pt) : lam t i (-v) = -lam t i v := by
    fin_cases i <;> simp only [lam,Prod.fst_neg,Prod.snd_neg] <;> ring
  rw [n,lam_ray,← mul_neg,neg_sub]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) (sub_pos.mpr h)

private lemma forwards (t : ℝ) (i : Fin 3) (x a : Pt)
    (d : 1 ≤ sq x a) (h : lam t i x < lam t i a) :
    0 < lam t i (ray x a) := by
  rw [lam_ray]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) (sub_pos.mpr h)

private lemma neg_len (a : Pt) : len (-a) = len a := by
  simp only [len,dot,Prod.fst_neg,Prod.snd_neg,neg_mul_neg]

/- Harborth's edge bound under an angular hypothesis on a spanning graph.
No equality of the edge lengths is needed. -/
set_option maxHeartbeats 1600000 in
theorem angular (S : Patch) (hsep : sep S) (G : Pt → Pt → Prop) [DecidableRel G]
    (symm : ∀ {p q}, G p q → G q p) (ne : ∀ {p q}, G p q → p ≠ q)
    (gap : ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G x a → G x b →
      1 ≤ len (ray x a-ray x b)) :
    ∃ e : ℕ, e ≤ 3*S.card ∧
      (∑ x ∈ S, ∑ y ∈ S, if G x y then (1:ℝ) else 0) = 2*(e:ℝ) ∧
      12*S.card ≤ (3*S.card - e)^2 + 3 := by
  classical
  obtain ⟨t, ht_gen⟩ := exists_generic_t S
  let Q : Fin 3 → Pt → Pt → Prop := fun i p q =>
    lam t (i + 1) p < lam t (i + 1) q ∧
    lam t (i + 2) p < lam t (i + 2) q
  let R : Fin 3 → Pt → Pt → Prop := fun i p q =>
    lam t (i + 1) p < lam t (i + 1) q ∧
    lam t (i + 2) q < lam t (i + 2) p
  let E : Fin 3 → Finset (Pt × Pt) := fun i =>
    (S ×ˢ S).filter (fun e => G e.1 e.2 ∧ Q i e.1 e.2)
  have hQ_trans : ∀ i {x y z}, Q i x y → Q i y z → Q i x z :=
    fun i _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hQ_irrefl : ∀ i x, ¬ Q i x x := fun i x h => lt_irrefl _ h.1
  have hR_trans : ∀ i {x y z}, R i x y → R i y z → R i x z :=
    fun i _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  have hR_irrefl : ∀ i x, ¬ R i x x := fun i x h => lt_irrefl _ h.1
  have hQR_disj : ∀ i {x y}, Q i x y → ¬ R i x y ∧ ¬ R i y x :=
    fun i _ _ hQ => ⟨fun hR => lt_asymm hQ.2 hR.2, fun hR => lt_asymm hQ.1 hR.1⟩
  have hE_mem : ∀ i e, e ∈ E i → e.1 ∈ S ∧ e.2 ∈ S ∧ Q i e.1 e.2 := by
    intro i e he
    have he' := mem_filter.mp he
    have hp := mem_product.mp he'.1
    exact ⟨hp.1, hp.2, he'.2.2⟩
  have hE_fst : ∀ i, Set.InjOn Prod.fst (E i : Set (Pt × Pt)) := by
    intro i e₁ he₁ e₂ he₂ heq
    have h1 := mem_filter.mp (mem_coe.mp he₁)
    have h2 := mem_filter.mp (mem_coe.mp he₂)
    have hp1 := mem_product.mp h1.1
    have hp2 := mem_product.mp h2.1
    rcases e₁ with ⟨p, q₁⟩; rcases e₂ with ⟨p', q₂⟩
    dsimp only at heq; subst heq
    by_contra hne
    have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
    have l := hsep p hp1.1 q₁ hp1.2 (ne h1.2.1)
    have m := hsep p hp1.1 q₂ hp2.2 (ne h2.2.1)
    have u := gap p hp1.1 q₁ hp1.2 q₂ hp2.2 hqne h1.2.1 h2.2.1
    exact cone_exclusion t i _ _ (unit_ray l) (unit_ray m) u
      (forwards _ _ _ _ l h1.2.2.1) (forwards _ _ _ _ l h1.2.2.2)
      (forwards _ _ _ _ m h2.2.2.1) (forwards _ _ _ _ m h2.2.2.2)
  have hE_snd : ∀ i, Set.InjOn Prod.snd (E i : Set (Pt × Pt)) := by
    intro i e₁ he₁ e₂ he₂ heq
    have h1 := mem_filter.mp (mem_coe.mp he₁)
    have h2 := mem_filter.mp (mem_coe.mp he₂)
    have hp1 := mem_product.mp h1.1
    have hp2 := mem_product.mp h2.1
    rcases e₁ with ⟨p₁, q⟩; rcases e₂ with ⟨p₂, q'⟩
    dsimp only at heq; subst heq
    by_contra hne
    have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
    have l := hsep q hp1.2 p₁ hp1.1 (ne h1.2.1).symm
    have m := hsep q hp1.2 p₂ hp2.1 (ne h2.2.1).symm
    have u := gap q hp1.2 p₁ hp1.1 p₂ hp2.1 hpne (symm h1.2.1) (symm h2.2.1)
    exact cone_exclusion t i (-ray q p₁) (-ray q p₂) (by rw [neg_len,unit_ray l])
      (by rw [neg_len,unit_ray m]) (by rw [show -ray q p₁ - -ray q p₂ = -(ray q p₁ - ray q p₂) by abel,neg_len]; exact u)
      (backwards _ _ _ _ l h1.2.2.1) (backwards _ _ _ _ l h1.2.2.2)
      (backwards _ _ _ _ m h2.2.2.1) (backwards _ _ _ _ m h2.2.2.2)
  let mark := fun i p q => if G p q ∧ Q i p q then (1:ℝ) else 0
  let arm := fun p q => mark 0 p q + mark 1 p q + mark 2 p q
  have part (i : Fin 3) : (∑ p ∈ S, ∑ q ∈ S, mark i p q) = (E i).card := by
    rw [← sum_product']
    change (∑ x ∈ S ×ˢ S, if G x.1 x.2 ∧ Q i x.1 x.2 then (1:ℝ) else 0) = _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have pair (p : Pt) (hp : p ∈ S) (q : Pt) (hq : q ∈ S) :
      (if G p q then (1:ℝ) else 0) = arm p q + arm q p := by
    by_cases he : G p q
    · have hne : p ≠ q := ne he
      have d := ht_gen p hp q hq hne
      have hd₀ := d 0
      have hd₁ := d 1
      have hd₂ := d 2
      have sp := lam_sum_zero t p
      have st := lam_sum_zero t q
      have er := symm he
      simp only [arm,mark,Q, he,er,true_and,if_true,
        show (0:Fin 3)+1=1 from rfl,show (0:Fin 3)+2=2 from rfl,
        show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,
        show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
      rcases hd₀.lt_or_gt with h0|h0 <;>
        rcases hd₁.lt_or_gt with h1|h1 <;>
        rcases hd₂.lt_or_gt with h2|h2 <;>
        norm_num [h0,h1,h2,not_lt.mpr h0.le,not_lt.mpr h1.le,not_lt.mpr h2.le] <;>
        linarith only [h0,h1,h2,sp,st]
    · have er : ¬ G q p := fun h => he (symm h)
      simp [arm,mark,he,er]
  let e := (E 0).card + (E 1).card + (E 2).card
  have eq : (∑ x ∈ S, ∑ y ∈ S, if G x y then (1:ℝ) else 0) = 2 * (e:ℝ) := by
    have w : (∑ p ∈ S, ∑ q ∈ S, arm p q) = e := by
      simp only [arm,sum_add_distrib,part,e,Nat.cast_add]
    calc
      _ = ∑ p ∈ S, ∑ q ∈ S, (arm p q + arm q p) :=
        sum_congr rfl fun p hp => sum_congr rfl fun q hq => pair p hp q hq
      _ = _ := by simp only [sum_add_distrib]; rw [w, sum_comm, w, two_mul]
  -- Each `e_i ≤ n`.
  have he_le : ∀ i : Fin 3, (E i).card ≤ S.card := fun i => by
    have := chain_add_edges_le S (Q i) (R i) (E i)
      (hQ_trans i) (hQR_disj i) (hQ_irrefl i) (hE_mem i) (hE_fst i) (hE_snd i)
      ∅ (empty_subset S) (by simp)
    simpa using this
  -- Map `S` into `[0, n - e₀) × [0, n - e₁) × [0, n - e₂)` via rank triples.
  let f : Pt → ℕ × ℕ × ℕ := fun p =>
    (rk S (R 0) p, rk S (R 1) p, rk S (R 2) p)
  have hf_box : ∀ p ∈ S,
      (f p).1 < S.card - (E 0).card ∧
      (f p).2.1 < S.card - (E 1).card ∧
      (f p).2.2 < S.card - (E 2).card := by
    intro p hp
    exact ⟨rk_lt_sub S (Q 0) (R 0) (E 0) (hQ_trans 0) (hQR_disj 0) (hQ_irrefl 0)
        (hR_irrefl 0) (hE_mem 0) (hE_fst 0) (hE_snd 0) hp,
      rk_lt_sub S (Q 1) (R 1) (E 1) (hQ_trans 1) (hQR_disj 1) (hQ_irrefl 1)
        (hR_irrefl 1) (hE_mem 1) (hE_fst 1) (hE_snd 1) hp,
      rk_lt_sub S (Q 2) (R 2) (E 2) (hQ_trans 2) (hQR_disj 2) (hQ_irrefl 2)
        (hR_irrefl 2) (hE_mem 2) (hE_fst 2) (hE_snd 2) hp⟩
  have hf_incomp : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      (∃ i : Fin 3, R i p q) ∧ (∃ j : Fin 3, R j q p) := by
    intro p hp q hq hpq
    have hd0 := ht_gen p hp q hq hpq 0
    have hd1 := ht_gen p hp q hq hpq 1
    have hd2 := ht_gen p hp q hq hpq 2
    have hsp := lam_sum_zero t p
    have hsq := lam_sum_zero t q
    rcases lt_or_gt_of_ne hd0 with h0 | h0 <;>
      rcases lt_or_gt_of_ne hd1 with h1 | h1 <;>
      rcases lt_or_gt_of_ne hd2 with h2 | h2
    · linarith
    · exact ⟨⟨0, h1, h2⟩, ⟨1, h2, h0⟩⟩
    · exact ⟨⟨2, h0, h1⟩, ⟨0, h1, h2⟩⟩
    · exact ⟨⟨2, h0, h1⟩, ⟨1, h2, h0⟩⟩
    · exact ⟨⟨1, h2, h0⟩, ⟨2, h0, h1⟩⟩
    · exact ⟨⟨0, h1, h2⟩, ⟨2, h0, h1⟩⟩
    · exact ⟨⟨1, h2, h0⟩, ⟨0, h1, h2⟩⟩
    · linarith
  have hf_inj : Set.InjOn f (S : Set Pt) := by
    intro p hp q hq heq
    by_contra hpq
    obtain ⟨⟨i, hR⟩, _⟩ := hf_incomp p (mem_coe.mp hp) q (mem_coe.mp hq) hpq
    have hlt := rk_lt S (R i) (hR_irrefl i) (hR_trans i) (mem_coe.mp hp) hR
    fin_cases i
    · have h0 : rk S (R 0) p < rk S (R 0) q := hlt
      have := congrArg Prod.fst heq; dsimp only [f] at this; omega
    · have h1 : rk S (R 1) p < rk S (R 1) q := hlt
      have := congrArg (fun x => x.2.1) heq; dsimp only [f] at this; omega
    · have h2 : rk S (R 2) p < rk S (R 2) q := hlt
      have := congrArg (fun x => x.2.2) heq; dsimp only [f] at this; omega
  have hf_anti : IsAntichain3 (S.image f) := by
    intro x hx y hy h1 h2 h3
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases mem_image.mp hy with ⟨q, hq, rfl⟩
    by_contra hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    obtain ⟨_, ⟨j, hR⟩⟩ := hf_incomp p hp q hq hpq
    have hlt := rk_lt S (R j) (hR_irrefl j) (hR_trans j) hq hR
    fin_cases j
    · have h0 : rk S (R 0) q < rk S (R 0) p := hlt
      dsimp only [f] at h1; omega
    · have h1' : rk S (R 1) q < rk S (R 1) p := hlt
      dsimp only [f] at h2; omega
    · have h2' : rk S (R 2) q < rk S (R 2) p := hlt
      dsimp only [f] at h3; omega

  have h0 := he_le 0
  have h1 := he_le 1
  have h2 := he_le 2
  have le : e ≤ 3*S.card := by unfold e; omega
  refine ⟨e,le,eq,?_⟩
  have hbound := antichain_box_bound
    (3 * S.card - e)
    (S.card - (E 0).card) (S.card - (E 1).card) (S.card - (E 2).card)
    (by unfold e; omega)
    (S.image f)
    (by
      intro x hx
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      exact hf_box p hp)
    hf_anti
  rwa [card_image_of_injOn hf_inj] at hbound

theorem planar (S : Patch) (h : sep S) :
    ∃ e : ℕ, e ≤ 3*S.card ∧ count S S 1 = 2*(e:ℝ) ∧
      12*S.card ≤ (3*S.card - e)^2 + 3 := by
  refine angular S h (fun x a => sq x a = 1) (fun u => (swap_sq _ _).trans u)
    (fun e v => by subst v; simp at e) ?_
  intro x hx a ha b hb ne u v
  rw [ray_one _ _ u,ray_one _ _ v,sub_sub_sub_cancel_right,len_sub]
  exact h a ha b hb ne

end PlanePair

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

def ringAt (P : Patch) (y : Pt) := P.filter fun x => sq y x = 1/3

def arcs (S : Patch) (G : Pt → Pt → Prop) [DecidableRel G] :=
  ∑ x ∈ S, ∑ a ∈ S, if G x a then (1:ℝ) else 0

lemma count_in_ring (P : Patch) (y : Pt) :
    (∑ x ∈ P, if sq y x = 1/3 then (1:ℝ) else 0) = (ringAt P y).card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl

lemma all_rings (P Q : Patch) :
    (∑ y ∈ Q, ((ringAt P y).card:ℝ)) = count P Q (1/3) := by
  rw [count_symm]
  simp only [count,count_in_ring]

lemma count_nat (P Q : Patch) : ∃ r : ℕ, count P Q (1/3) = (r:ℝ) := by
  exact ⟨∑ y ∈ Q, (ringAt P y).card,by rw [Nat.cast_sum,all_rings]⟩

lemma arcs_mono (P : Patch) (G H : Pt → Pt → Prop) [DecidableRel G] [DecidableRel H]
    (le : ∀ x ∈ P, ∀ a ∈ P, G x a → H x a) : arcs P G ≤ arcs P H := by
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro a ha
  by_cases e : G x a
  · rw [if_pos e,if_pos (le x hx a ha e)]
  rw [if_neg e]; split <;> norm_num

lemma every_arc (S : Patch) :
    arcs S (fun x a => x ≠ a) = S.card*((S.card:ℝ)-1) := by
  have t (x : Pt) (hx : x ∈ S) :
      (∑ a ∈ S, if x ≠ a then (1:ℝ) else 0) = (S.card:ℝ)-1 := by
    have q (a : Pt) :
        (if x ≠ a then (1:ℝ) else 0) = 1 - if a=x then 1 else 0 := by
      by_cases e : a = x <;> simp [e,Ne.symm]
    simp only [q,sum_sub_distrib]
    simp [hx]
  rw [arcs,sum_congr rfl t,sum_const,nsmul_eq_mul]

lemma arc_lower (P Q : Patch) (y : Pt) (hy : y ∈ Q) :
    4*((ringAt P y).card:ℝ) - 6 ≤ arcs (ringAt P y) (share Q) := by
  have g (x : Pt) (hx : x ∈ ringAt P y) (a : Pt) (ha : a ∈ ringAt P y)
      (e : x ≠ a) : share Q x a :=
    ⟨e,y,hy,(swap_sq x y).trans (mem_filter.mp hx).2,(swap_sq a y).trans (mem_filter.mp ha).2⟩
  refine le_trans ?_ (arcs_mono (ringAt P y) (fun x a => x ≠ a) (share Q) g)
  rw [every_arc]
  rcases (show (ringAt P y).card ≤ 2 ∨ 3 ≤ (ringAt P y).card by omega) with u|u
  · have : ((ringAt P y).card:ℝ) ≤ 2 := by exact_mod_cast u
    nlinarith
  · have : 3 ≤ ((ringAt P y).card:ℝ) := by exact_mod_cast u
    nlinarith

lemma unit_arc_lower (P : Patch) (hp : sep P) (y : Pt) :
    6*((ringAt P y).card:ℝ)-12 ≤ arcs (ringAt P y) (fun x a => sq x a = 1) := by
  by_cases e : (ringAt P y).card ≤ 2
  · have t : ((ringAt P y).card:ℝ) ≤ 2 := by exact_mod_cast e
    exact le_trans (show 6*((ringAt P y).card:ℝ)-12 ≤ 0 by linarith)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
  have h := at_most_three P hp y
  rw [count_in_ring] at h
  have n : (ringAt P y).card = 3 := by
    have : (ringAt P y).card ≤ 3 := by exact_mod_cast h
    omega
  have g (x : Pt) (hx : x ∈ ringAt P y) (a : Pt) (ha : a ∈ ringAt P y)
      (u : x ≠ a) : sq x a = 1 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (((ringAt P y).erase x).erase a).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨u.symm,ha⟩),card_erase_of_mem hx,n]; decide)
    obtain ⟨za,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨mx,qx⟩ := mem_filter.mp hx
    obtain ⟨ma,qa⟩ := mem_filter.mp ha
    obtain ⟨mz,qz⟩ := mem_filter.mp hz
    exact (equilateral (hp x mx a ma u) (hp x mx z mz zx.symm) (hp a ma z mz za.symm)
      ((swap_sq _ _).trans qx) ((swap_sq _ _).trans qa) ((swap_sq _ _).trans qz)).1
  refine le_trans ?_ (arcs_mono (ringAt P y) (fun x a => x ≠ a) (fun x a => sq x a = 1) g)
  rw [every_arc,n]; norm_num

lemma arcs_unique (P Q : Patch) (hp : sep P) (hq : sep Q)
    (G : Pt → Pt → Prop) [DecidableRel G] (ne : ∀ x a, G x a → x ≠ a) :
    (∑ y ∈ Q, arcs (ringAt P y) G) ≤ arcs P G := by
  let b := fun (x a y : Pt) =>
    if sq y x = 1/3 then if sq y a = 1/3 then if G x a then (1:ℝ) else 0 else 0 else 0
  have t (y : Pt) : arcs (ringAt P y) G = ∑ x ∈ P, ∑ a ∈ P, b x a y := by
    simp only [arcs,ringAt,sum_filter,b]
    apply sum_congr rfl
    intro x _
    by_cases c : sq y x = 1/3 <;> simp only [c,if_true,if_false,sum_const_zero]
  simp only [t]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  by_cases e : G x a
  · let R := Q.filter fun y => sq y x = 1/3 ∧ sq y a = 1/3
    have bound : R.card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨my,xy,ay⟩ := mem_filter.mp hy
      obtain ⟨mz,xz,az⟩ := mem_filter.mp hz
      by_contra h
      exact unique_center (hp x hx a ha (ne _ _ e)) ((swap_sq _ _).trans xy)
        ((swap_sq _ _).trans ay) ((swap_sq _ _).trans xz)
        ((swap_sq _ _).trans az) (hq y my z mz h)
    have f (y : Pt) : b x a y =
        if sq y x = 1/3 ∧ sq y a = 1/3 then (1:ℝ) else 0 := by
      unfold b; split_ifs <;> norm_num <;> tauto
    simp only [f,if_pos e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast bound
  · simp [b,e]

end
end PlanePair

namespace PlanePair
open Finset
open scoped Classical

lemma loss (p : ℕ) :
    ∃ m : ℕ, 12*p ≤ m^2+3 ∧ ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k := by
  have e : ∃ m : ℕ, 12*p ≤ m^2+3 := ⟨12*p,by nlinarith⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ h => Nat.find_min' e h⟩

theorem losses (P Q : Patch) (hp : sep P) (hq : sep Q) {r : ℕ}
    (hr : count P Q (1/3) = (r:ℝ)) :
    ∃ e m : ℕ, count P P 1 = 2*(e:ℝ) ∧
      12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
      e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧
      3*r ≤ 6*Q.card+e ∧ 2*r+m ≤ 3*P.card+3*Q.card := by
  obtain ⟨m,u,v⟩ := loss P.card
  obtain ⟨a,l,w,j⟩ := angular P hp (share Q) share_symm (fun h => h.1)
    (separated_rays P Q hp hq)
  obtain ⟨e,k,t,i⟩ := planar P hp
  refine ⟨e,m,t,u,v,by have := v _ i; omega,?_,?_,?_⟩
  · have b := cross_left P Q hq
    rw [hr] at b
    exact_mod_cast b
  · have d := (sum_le_sum (s := Q) fun y _ => unit_arc_lower P hp y).trans
      (arcs_unique P Q hp hq (fun x b => sq x b = 1) (by
        intro x b eq u; subst b; simp at eq))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,all_rings,hr] at d
    change _ ≤ count P P 1 at d
    have g : 3*(r:ℝ) ≤ 6*Q.card + e := by linarith only [d,t]
    exact_mod_cast g
  · have d := (sum_le_sum (s := Q) fun y hy => arc_lower P Q y hy).trans
      (arcs_unique P Q hp hq (share Q) (fun _ _ h => h.1))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,all_rings,hr] at d
    change arcs P (share Q) = _ at w
    have g : 2*(r:ℝ) ≤ (a:ℝ) + 3*Q.card := by linarith only [d,w]
    have g' : 2*r ≤ a + 3*Q.card := by exact_mod_cast g
    have z := v _ j
    omega

theorem caps (P Q : Patch) (hp : sep P) (hq : sep Q) :
    ∃ e r m n : ℕ, count P P 1 = 2*(e:ℝ) ∧ count P Q (1/3) = (r:ℝ) ∧
      12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
      12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
      e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
      3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
      2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card := by
  obtain ⟨r,hr⟩ := count_nat P Q
  obtain ⟨e,m,h,u,v,a,b,c,d⟩ := losses P Q hp hq hr
  obtain ⟨w,n,_,j,k,g,l,x,y⟩ := losses Q P hq hp ((count_symm _ _ _).trans hr)
  exact ⟨e,r,m,n,h,hr,u,v,j,k,a,b,l,c,by omega,d,by omega⟩

end PlanePair

open scoped Classical
namespace LayerProblem
def comparison : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  ∀ P Q : Finset (ℝ × ℝ), 0 < P.card → S P → S Q →
    (∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ D p q) →
    ∃ A B : Finset (ℤ × ℤ), A.card = P.card ∧ B.card = Q.card ∧
      (E P P 1)/2 + E P Q (1/3) ≤
      (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
      (C B A (0,0) + C B A (1,0) + C B A (0,1))
end LayerProblem
namespace LayerComparison
open Finset
open scoped Classical

/-- Gluing two interfaces gains two contacts except for a pair of
singletons. Adding a lone site upstairs also gains one until the
support can fit in the existing second layer. -/
def H1 : Prop :=
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  let L := fun A B : Finset (ℤ × ℤ) =>
    (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
    (C B A (0,0) + C B A (1,0) + C B A (0,1))
  ∀ A B X Y : Finset (ℤ × ℤ), 0 < A.card → (0 < X.card ∨ Y.card = 1) →
    ∃ M N : Finset (ℤ × ℤ), M.card = A.card + X.card ∧ N.card = B.card + Y.card ∧
      L A B + L X Y +
        (if X.card = 0 then
           if (B.card-A.card)^2 < 2*A.card+(B.card-A.card) then 1 else 0
         else if A.card+X.card=2 then 1 else 2) ≤ L M N

/-- The attainable scores are characterized by two integer tests,
independent of the size and geometry of the patches. -/
def H2 : Prop :=
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  let L := fun A B : Finset (ℤ × ℤ) =>
    (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
    (C B A (0,0) + C B A (1,0) + C B A (0,1))
  ∀ p q t m : ℕ, 0 < p → t < 3*p+3*q → t < 6*p →
    12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
    let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
    let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
    let K := max m (min B ((9*R+13)/26))
    ((∃ A Z : Finset (ℤ × ℤ), A.card = p ∧ Z.card = q ∧ (t:ℝ) ≤ L A Z) ↔
      m ≤ B ∧ (12*p+3*(3*m-R)^2 ≤ m^2+3 ∨ 12*p+3*(3*K-R)^2 ≤ K^2+3))

/-- Bounds from the two shared-center graphs and the unit graphs.
No separation assumption between layers is needed here. -/
def H3 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  ∀ P Q : Finset (ℝ × ℝ), S P → S Q →
    ∃ e r m n : ℕ, E P P 1 = 2*(e:ℝ) ∧ E P Q (1/3) = (r:ℝ) ∧
      12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
      12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
      e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
      3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
      2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card

/-- Remaining geometric inequality in the two narrow size ranges.
Only the case in which the first integer test fails is required. -/
def H4 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let V := fun P Q : Finset (ℝ × ℝ) =>
    0 < P.card ∧ S P ∧ S Q ∧ (∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ D x y)
  let U := fun P Q : Finset (ℝ × ℝ) => E P P 1 / 2 + E P Q (1/3)
  ∀ P Q : Finset (ℝ × ℝ), ∀ p q t m : ℕ,
    V P Q → P.card = p → Q.card = q → U P Q = (t:ℝ) →
    4 ≤ p → 4 ≤ q →
    12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
    ((q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2)) →
    (∀ X Y, V X Y → X.card = p → Y.card = q → U X Y ≤ t) →
    (∀ X Y, V X Y → X.card = p → Y.card+1 = q →
      U X Y + (if (Y.card-p)^2 < 2*p+(Y.card-p) then 1 else 0) < t) →
    (∀ A B X Y, V A B → V X Y → A.card+X.card = p → B.card+Y.card = q →
      U A B + U X Y + 2 < t) →
    let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
    let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
    let K := max m (min B ((9*R+13)/26))
    m^2+3 < 12*p+3*(3*m-R)^2 → 12*p+3*(3*K-R)^2 ≤ K^2+3

lemma low_gap (p m R : ℕ) (h : 12*p ≤ m^2+3) (u : (R%2)=1)
    (big : m^2+3 < 12*p+3*(3*m-R)^2) : 2 ≤ 3*m-R := by
  by_contra! c
  rcases (show 3*m-R=0 ∨ 3*m-R=1 by omega) with v|v
  · rw [v] at big; omega
  have e : m = 2*(m/2) := by omega
  rw [v,e] at big
  rw [e] at h
  rw [mul_pow] at h big
  omega

lemma sizes (p q e r m n : ℕ) (hp : 0 < p)
    (u : 12*p ≤ m^2+3) (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k)
    (w : 12*q ≤ n^2+3) (s : e+m ≤ 3*p) (a : r ≤ 3*p) (b : r ≤ 3*q)
    (y : 3*r+n ≤ 6*p+3*q) (c : 2*r+m ≤ 3*p+3*q) (d : 2*r+n ≤ 3*p+3*q)
    (bad : m^2+3 < 12*p+3*(3*m-(min (8*p+4*q+2) (10*p+2*q)-(2*(e+r)+1)))^2) :
    4 ≤ p ∧ 4 ≤ q ∧
      ((q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2)) := by
  let R := min (8*p+4*q+2) (10*p+2*q)-(2*(e+r)+1)
  have t : 3 ≤ m := by
    by_contra! j
    have : m^2 ≤ 4 := by nlinarith
    omega
  have alt : R+2*(e+r)+1 = 8*p+4*q+2 ∨ R+2*(e+r)+1 = 10*p+2*q := by
    unfold R; omega
  change m^2+3 < 12*p+3*(3*m-R)^2 at bad
  have l := low_gap p m R u (by omega) bad
  have mid : q ≠ p+1 := by
    intro eq
    have j : 3*m-R ≤ 2 := by omega
    have nm : n ≤ m := by omega
    have : n^2 ≤ m^2 := Nat.pow_le_pow_left nm _
    have h : (3*m-R)^2 ≤ 4 := by nlinarith
    omega
  have gap : (q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2) := by omega
  have f : 4 ≤ p := by
    by_contra! he
    have h : m ≤ 6 := v 6 (by omega)
    have : q ≥ 4 := by omega
    have j : 7 ≤ n := by
      by_contra! hn
      have : n^2 ≤ 36 := by nlinarith
      omega
    omega
  refine ⟨f,?_,gap⟩
  by_contra! hn
  have p6 : p ≤ 6 := by
    by_contra! ht
    let k := 2*p-5
    have eq : k+5=2*p := by omega
    have hi : 12*p ≤ k^2+3 := by
      have g : 9 ≤ k := by omega
      nlinarith only [eq,g]
    have := v k hi
    omega
  have g : m ≤ 9 := v 9 (by omega)
  have k : (3*m-R)^2 ≤ 4 := by
    have : 3*m-R ≤ 2 := by omega
    nlinarith
  have : 9 ≤ m := by omega
  have : 81 ≤ m^2 := by nlinarith
  omega

section
variable (V : Finset (ℝ × ℝ) → Finset (ℝ × ℝ) → Prop)
variable (U : Finset (ℝ × ℝ) → Finset (ℝ × ℝ) → ℝ)
variable (L : Finset (ℤ × ℤ) → Finset (ℤ × ℤ) → ℝ)

/-- Integrality and the coarse contact bound suffice to take a maximizer.
No compactness or rigidity assumptions are necessary. -/
lemma maximal_pair
    (nums : ∀ X Y, V X Y → ∃ t : ℕ, U X Y = (t:ℝ) ∧ t ≤ 6*X.card)
    (P Q : Finset (ℝ × ℝ)) (ok : V P Q) :
    ∃ X Y, V X Y ∧ X.card=P.card ∧ Y.card=Q.card ∧
      ∀ A B, V A B → A.card=P.card → B.card=Q.card → U A B ≤ U X Y := by
  let S := {d : ℕ | ∃ X Y t, V X Y ∧ X.card=P.card ∧ Y.card=Q.card ∧
    U X Y = (t:ℕ) ∧ t+d=6*P.card}
  obtain ⟨a,ha,h⟩ := nums P Q ok
  obtain ⟨X,Y,t,o,x,y,e,u⟩ := Nat.sInf_mem (s := S) ⟨6*P.card-a,P,Q,a,ok,rfl,rfl,ha,by omega⟩
  refine ⟨X,Y,o,x,y,?_⟩
  intro A B k r s
  obtain ⟨w,hw,l⟩ := nums A B k
  have f := Nat.sInf_le (s := S) (m := 6*P.card-w) ⟨A,B,w,k,r,s,hw,by omega⟩
  rw [hw,e]
  exact_mod_cast (show w ≤ t by omega)

set_option maxHeartbeats 1000000 in
lemma compare_pair (pos : ∀ P Q, V P Q → 0 < P.card)
    (zero : L ∅ {(0,0)} = 0)
    (combine : ∀ A B X Y : Finset (ℤ × ℤ), 0 < A.card → (0 < X.card ∨ Y.card = 1) →
        ∃ M N : Finset (ℤ × ℤ), M.card = A.card + X.card ∧ N.card = B.card + Y.card ∧
          L A B + L X Y +
            (if X.card = 0 then
               if (B.card-A.card)^2 < 2*A.card+(B.card-A.card) then 1 else 0
             else if A.card+X.card=2 then 1 else 2) ≤ L M N)
    (arith : ∀ p q t m : ℕ, 0 < p → t < 3*p+3*q → t < 6*p →
        12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
        let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
        let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
        let K := max m (min B ((9*R+13)/26))
        ((∃ A Z : Finset (ℤ × ℤ), A.card = p ∧ Z.card = q ∧ (t:ℝ) ≤ L A Z) ↔
          m ≤ B ∧ (12*p+3*(3*m-R)^2 ≤ m^2+3 ∨ 12*p+3*(3*K-R)^2 ≤ K^2+3)))
    (bounds : ∀ P Q : Finset (ℝ × ℝ), V P Q →
        ∃ e r m n : ℕ, U P Q = ((e+r:ℕ):ℝ) ∧
          12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
          12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
          e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
          3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
          2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card)
    (core : ∀ P Q : Finset (ℝ × ℝ), ∀ p q t m : ℕ,
        V P Q → P.card = p → Q.card = q → U P Q = (t:ℝ) →
        4 ≤ p → 4 ≤ q →
        12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
        ((q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2)) →
        (∀ X Y, V X Y → X.card = p → Y.card = q → U X Y ≤ t) →
        (∀ X Y, V X Y → X.card = p → Y.card+1 = q →
          U X Y + (if (Y.card-p)^2 < 2*p+(Y.card-p) then 1 else 0) < t) →
        (∀ A B X Y, V A B → V X Y → A.card+X.card = p → B.card+Y.card = q →
          U A B + U X Y + 2 < t) →
        let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
        let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
        let K := max m (min B ((9*R+13)/26))
        m^2+3 < 12*p+3*(3*m-R)^2 → 12*p+3*(3*K-R)^2 ≤ K^2+3) :
    ∀ P Q, V P Q → ∃ A B, A.card=P.card ∧ B.card=Q.card ∧ U P Q ≤ L A B := by
  have nums : ∀ P Q, V P Q → ∃ t : ℕ, U P Q = (t:ℝ) ∧ t ≤ 6*P.card := by
    intro P Q h
    obtain ⟨e,r,_,_,eq,_,_,_,_,a,b,_⟩ := bounds P Q h
    exact ⟨e+r,eq,by omega⟩
  suffices all : ∀ i : ℕ, ∀ P Q, V P Q → P.card+Q.card=i →
      ∃ A B, A.card=P.card ∧ B.card=Q.card ∧ U P Q ≤ L A B by
    exact fun P Q h => all _ P Q h rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro X Y k sum
    obtain ⟨P,Q,h,l,r,maxi⟩ := maximal_pair V U nums X Y k
    have better := maxi X Y k rfl rfl
    rw [← l,← r] at maxi sum
    have hp := pos P Q h
    obtain ⟨e,w,m,n,eq,u,v,d,_,a,b,c,_,z,s,j⟩ := bounds P Q h
    let t := e+w
    change U P Q = (t:ℝ) at eq
    have hm : 3 ≤ m := by
      by_contra! g
      have : m^2 ≤ 4 := by nlinarith
      omega
    have hu : t < 3*P.card+3*Q.card := by unfold t; omega
    have hv : t < 6*P.card := by unfold t; omega
    have test := (arith P.card Q.card t m hp hu hv u v).mpr
    have out : ∃ A B, A.card=P.card ∧ B.card=Q.card ∧ (t:ℝ) ≤ L A B := by
      by_contra no
      have fail := mt test no
      have cost : m ≤ min (min (3*P.card+3*Q.card-t) (6*P.card-t))
          ((9*P.card+3*Q.card-2*t)/3) := by unfold t; omega
      have bad : m^2+3 < 12*P.card+
          3*(3*m-(min (8*P.card+4*Q.card+2) (10*P.card+2*Q.card)-(2*t+1)))^2 :=
        lt_of_not_ge fun e => fail ⟨cost,Or.inl e⟩
      obtain ⟨p4,q4,gap⟩ := sizes _ _ _ _ _ _ hp u v d a b c z s j bad
      have small (A B) (o : V A B) (x : A.card+B.card < i) :
          ∃ M N, M.card=A.card ∧ N.card=B.card ∧ U A B ≤ L M N :=
        ih _ x A B o rfl
      apply fail
      refine ⟨cost,Or.inr (core P Q _ _ t m h rfl rfl eq p4 q4 u v gap
        (by rw [← eq]; exact maxi) ?_ ?_ bad)⟩
      · intro A B o pa qb
        obtain ⟨M,N,x,y,f⟩ := small A B o (by omega)
        obtain ⟨G,H,g,j',c'⟩ := combine M N ∅ {(0,0)} (by omega)
          (Or.inr (card_singleton _))
        rw [zero,add_zero,if_pos (card_empty : (∅ : Finset (ℤ × ℤ)).card=0),x,pa,y] at c'
        rw [card_empty] at g
        rw [card_singleton] at j'
        exact lt_of_not_ge fun he => no ⟨G,H,by omega,by omega,
          he.trans ((add_le_add f le_rfl).trans c')⟩
      · intro A B D F o o' pu qv
        have w' := pos A B o
        have z' := pos D F o'
        obtain ⟨M,N,x,y,f⟩ := small A B o (by omega)
        obtain ⟨I,J,x',y',f'⟩ := small D F o' (by omega)
        obtain ⟨G,H,g,j',u'⟩ := combine M N I J (by omega) (Or.inl (by omega))
        rw [if_neg (show I.card ≠ 0 by omega),if_neg (show M.card+I.card ≠ 2 by omega)] at u'
        exact lt_of_not_ge fun he => no ⟨G,H,by omega,by omega,
          he.trans ((add_le_add (add_le_add f f') le_rfl).trans u')⟩
    obtain ⟨A,B,y,z',f⟩ := out
    exact ⟨A,B,y.trans l,z'.trans r,better.trans (eq.le.trans f)⟩

end

theorem main : H1 → H2 → H3 → H4 → LayerProblem.comparison := by
  intro combine arith bounds core P Q hp a b c
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  let L := fun A B : Finset (ℤ × ℤ) =>
    (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
    (C B A (0,0) + C B A (1,0) + C B A (0,1))
  let V := fun P Q : Finset (ℝ × ℝ) =>
    0 < P.card ∧ S P ∧ S Q ∧ (∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ D x y)
  let U := fun P Q : Finset (ℝ × ℝ) => E P P 1 / 2 + E P Q (1/3)
  have num : ∀ P Q : Finset (ℝ × ℝ), V P Q →
        ∃ e r m n : ℕ, U P Q = ((e+r:ℕ):ℝ) ∧
          12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
          12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
          e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
          3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
          2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card := by
    intro X Y h
    obtain ⟨e,r,m,n,l,k,u⟩ := bounds X Y h.2.1 h.2.2.1
    refine ⟨e,r,m,n,?_,u⟩
    change E X X 1 / 2 + E X Y (1/3) = _
    change E X X 1 = 2*(e:ℝ) at l
    change E X Y (1/3) = (r:ℝ) at k
    rw [l,k,Nat.cast_add]
    ring
  have hit := compare_pair V U L (fun _ _ h => h.1) (by simp [L,C]) combine arith num core
  exact hit P Q ⟨hp,a,b,c⟩

end LayerComparison

theorem LayerComparison.reduced : LayerComparison.H4 → LayerProblem.comparison :=
  LayerComparison.main Interface.extend Interface.two_tests PlanePair.caps

namespace PlanePair
open Interface

/-- The first test fails only in the two narrow ranges in the conclusion.
The unrestricted comparison on the complement does not even require
separation between layers. -/
theorem necessary (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (h : ¬ ∃ A B : Tile, A.card = P.card ∧ B.card = Q.card ∧
      count P P 1 / 2 + count P Q (1/3) ≤ score A B) :
    ∃ m : ℕ, 12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
      4 ≤ P.card ∧ 4 ≤ Q.card ∧
      ((Q.card+3 ≤ P.card ∧ P.card < Q.card+m/2) ∨
       (P.card+2 ≤ Q.card ∧ Q.card < P.card+(m+1)/2)) := by
  obtain ⟨e,r,m,n,pp,pq,u,v,w,_,s,a,b,_,z,c,d⟩ := caps P Q hp hq
  have pos : 3 ≤ m := by
    by_contra! l
    have : m^2 ≤ 4 := by nlinarith
    omega
  have eq : count P P 1 / 2 + count P Q (1/3) = ((e+r:ℕ):ℝ) := by
    rw [pp,pq,Nat.cast_add]
    ring
  rw [eq,two_tests _ _ _ m pa (by omega) (by omega) u v] at h
  have cost : m ≤ roof P.card Q.card (e+r) := by unfold roof; omega
  exact ⟨m,u,v,LayerComparison.sizes _ _ _ _ _ _ pa u v w s a b z c d
    (lt_of_not_ge fun hh => h ⟨cost,Or.inl hh⟩)⟩

theorem middle (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (range : P.card ≤ Q.card+2 ∧ Q.card ≤ P.card+1) :
    ∃ A B : Tile, A.card = P.card ∧ B.card = Q.card ∧
      count P P 1 / 2 + count P Q (1/3) ≤ score A B := by
  by_contra h
  obtain ⟨m,_,_,_,_,l⟩ := necessary P Q hp hq pa h
  omega

theorem outside (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (small : P.card ≤ 3 ∨ Q.card ≤ 3 ∨
      (∃ k : ℕ, 12*P.card ≤ k^2+3 ∧
        (Q.card+k/2 ≤ P.card ∨ P.card+(k+1)/2 ≤ Q.card))) :
    ∃ A B : Tile, A.card = P.card ∧ B.card = Q.card ∧
      count P P 1 / 2 + count P Q (1/3) ≤ score A B := by
  by_contra h
  obtain ⟨m,_,u,v,w,l⟩ := necessary P Q hp hq pa h
  rcases small with a|b|⟨k,i,d⟩
  · omega
  · omega
  · have := u k i; omega

end PlanePair

namespace PlanePair
open Finset Interface
open scoped Classical
noncomputable section

def loc (i : ℤ) (x : Site) : Pt :=
  ((x.1:ℝ)+x.2/2+(i:ℝ)/2, Real.sqrt 3*((x.2:ℝ)/2+(i:ℝ)/6))

def patchAt (i : ℤ) (A : Tile) : Patch := A.image (loc i)

lemma width_eq (i : ℤ) (x y : Site) :
    2*sq (loc i x) (loc i y) = (((x.1-y.1)^2+(x.2-y.2)^2+
      (x.1-y.1+(x.2-y.2))^2:ℤ):ℝ) := by
  have s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [loc,sq,Int.cast_add,Int.cast_sub,Int.cast_pow]
  ring_nf; rw [s]; ring

lemma one_square {x : ℤ} (h : x ≠ 0) : 1 ≤ x^2 := by
  rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with a|a <;> nlinarith

lemma width_ge {x y : Site} (i : ℤ) (h : x ≠ y) : 1 ≤ sq (loc i x) (loc i y) := by
  let a := x.1-y.1
  let b := x.2-y.2
  have u : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! t
    exact h (Prod.ext (sub_eq_zero.mp t.1) (sub_eq_zero.mp t.2))
  have k : 2 ≤ a^2+b^2+(a+b)^2 := by
    by_cases j : a+b = 0
    · have l := one_square (x := a) (by omega)
      have m := one_square (x := b) (by omega)
      nlinarith
    have l := one_square j
    rcases u with u|u <;> nlinarith [one_square u]
  have v : (2:ℝ) ≤ ((a^2+b^2+(a+b)^2:ℤ):ℝ) := by exact_mod_cast k
  rw [← width_eq i x y] at v
  linarith

lemma loc_inj (i : ℤ) : Function.Injective (loc i) := by
  intro x y e
  by_contra h
  have t := width_ge i h
  rw [e,sq_refl] at t
  norm_num at t

lemma card_patch (i : ℤ) (A : Tile) : (patchAt i A).card = A.card :=
  card_image_of_injective _ (loc_inj i)

lemma sep_patch (i : ℤ) (A : Tile) : sep (patchAt i A) := by
  intro x hx y hy h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  exact width_ge i (fun e => h (congrArg _ e))

lemma between_eq (x y : Site) :
    let a := x.1-y.1
    let b := x.2-y.2
    2*(sq (loc 0 x) (loc 1 y)-1/3) =
      ((a*(a-1)+b*(b-1)+(a+b)*(a+b-1):ℤ):ℝ) := by
  have s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [loc,sq,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_zero]
  ring_nf; rw [s]; ring

lemma between (A B : Tile) :
    ∀ x ∈ patchAt 0 A, ∀ y ∈ patchAt 1 B, 1/3 ≤ sq x y := by
  intro x hx y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  have z (u : ℤ) : 0 ≤ u*(u-1) := by
    rcases (show u ≤ 0 ∨ 1 ≤ u by omega) with h|h <;> nlinarith
  have v : 0 ≤ 2*(sq (loc 0 a) (loc 1 b)-1/3) := by
    rw [between_eq]
    exact_mod_cast add_nonneg (add_nonneg (z _) (z _)) (z _)
  linarith

lemma steps (A B D : Tile) (i j : ℤ) (r : ℝ)
    (h : ∀ x : Site, ∀ v ∈ D, sq (loc i x) (loc j (x+v)) = r) :
    (∑ v ∈ D, C A B v) ≤ count (patchAt i A) (patchAt j B) r := by
  unfold C count patchAt
  rw [sum_comm,sum_image (loc_inj i).injOn]
  apply sum_le_sum
  intro x _
  rw [sum_image (loc_inj j).injOn,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (x+·) _ (add_right_injective x).injOn
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).2,h x y (mem_filter.mp hy).1⟩

lemma internal_lower (A : Tile) : 2*inside A ≤ count (patchAt 0 A) (patchAt 0 A) 1 := by
  have p : ∀ x : Site, ∀ v ∈ signed, sq (loc 0 x) (loc 0 (x+v)) = 1 := by
    intro x v hv
    have y := width_eq 0 x (x+v)
    simp only [Prod.fst_add,Prod.snd_add,sub_add_cancel_left] at y
    simp [signed] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at y <;> linarith
  have h := steps A A signed 0 0 1 p
  have a := C_rev A A (1,0)
  have b := C_rev A A (0,1)
  have c := C_rev A A (1,-1)
  change C A A (1,0) = C A A (-1,0) at a
  change C A A (0,1) = C A A (0,-1) at b
  change C A A (1,-1) = C A A (-1,1) at c
  unfold signed at h
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton] at h
  unfold inside
  linarith only [a,b,c,h]

lemma inter_lower (A B : Tile) : bonds A B ≤ count (patchAt 0 A) (patchAt 1 B) (1/3) := by
  have p : ∀ x : Site, ∀ v ∈ ({(0,0),(1,0),(0,1)} : Tile),
      sq (loc 1 x) (loc 0 (x+v)) = 1/3 := by
    intro x v hv
    rw [swap_sq]
    have h := between_eq (x+v) x
    simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left] at h
    simp at hv
    rcases hv with rfl|rfl|rfl <;> norm_num at h <;> linarith
  have u := steps B A _ 1 0 _ p
  rw [sum_insert (by decide),sum_insert (by decide),sum_singleton,count_symm] at u
  rw [bonds,add_assoc]
  exact u

theorem realize (A B : Tile) :
    ∃ P Q : Patch, P.card=A.card ∧ Q.card=B.card ∧ sep P ∧ sep Q ∧
      (∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ sq x y) ∧
      score A B ≤ count P P 1/2 + count P Q (1/3) := by
  refine ⟨patchAt 0 A,patchAt 1 B,card_patch _ _,card_patch _ _,sep_patch _ _,sep_patch _ _,
    between A B,add_le_add ?_ (inter_lower A B)⟩
  linarith only [internal_lower A]

end
end PlanePair

namespace PlanePair
open Interface Finset
open scoped Classical

def bestScore (p q t : ℕ) : Prop :=
  (∃ P Q : Patch, P.card=p ∧ Q.card=q ∧ sep P ∧ sep Q ∧
    (∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ sq x y) ∧ count P P 1/2+count P Q (1/3) = t) ∧
  (∀ P Q : Patch, P.card=p → Q.card=q → sep P → sep Q →
    count P P 1/2+count P Q (1/3) ≤ t)

def upper (p q m n : ℕ) : ℕ :=
  min (3*p) (min (3*q) (min ((6*p+3*q-n)/3) ((3*p+3*q-max m n)/2)))

lemma crude {p m : ℕ} (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) : m ≤ 3*p := by
  by_cases h : p=0
  · subst p; exact v 0 (by decide)
  apply v
  have a : 1 ≤ p := by omega
  nlinarith

lemma maximal_score (p q m n : ℕ)
    (_u : 12*p ≤ m^2+3) (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k)
    (_z : 12*q ≤ n^2+3) (w : ∀ k : ℕ, 12*q ≤ k^2+3 → n ≤ k)
    (P Q : Patch) (a : P.card = p) (b : Q.card = q) (l : sep P) (j : sep Q) :
    count P P 1/2+count P Q (1/3) ≤ ((3*p-m+upper p q m n:ℕ):ℝ) := by
  subst p; subst q
  obtain ⟨e,r,i,k,pp,pq,x,y,h,g,c,_,_,_,d,A,B⟩ := caps P Q l j
  have s := v _ x
  have t := w _ h
  have re : e+r ≤ 3*P.card-m+upper P.card Q.card m n := by
    unfold upper
    omega
  rw [pp,pq]
  have rr : (e:ℝ)+(r:ℝ) ≤ ((3*P.card-m+upper P.card Q.card m n:ℕ):ℝ) :=
    by exact_mod_cast re
  linarith only [rr]

lemma from_witness (p q m n : ℕ)
    (u : 12*p ≤ m^2+3) (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k)
    (z : 12*q ≤ n^2+3) (w : ∀ k : ℕ, 12*q ≤ k^2+3 → n ≤ k)
    (ex : ∃ A B : Tile, A.card=p ∧ B.card=q ∧
      ((3*p-m+upper p q m n:ℕ):ℝ) ≤ score A B) :
    bestScore p q (3*p-m+upper p q m n) := by
  have t := maximal_score p q m n u v z w
  obtain ⟨A,B,a,b,h⟩ := ex
  obtain ⟨P,Q,pa,qb,l,j,c,k⟩ := realize A B
  exact ⟨⟨P,Q,pa.trans a,qb.trans b,l,j,c,
    le_antisymm (t P Q (pa.trans a) (qb.trans b) l j) (h.trans k)⟩,t⟩

/-- Attainment and universal upper bound, including realizability with
the required separation between the layers. -/
theorem sharp_real (p q m n : ℕ) (hp : 0 < p)
    (u : 12*p ≤ m^2+3) (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k)
    (z : 12*q ≤ n^2+3) (w : ∀ k : ℕ, 12*q ≤ k^2+3 → n ≤ k)
    (good : p ≤ 3 ∨ q ≤ 3 ∨ q+m/2 ≤ p ∨ p+(m+1)/2 ≤ q ∨
      (p ≤ q+2 ∧ q ≤ p+1)) :
    bestScore p q (3*p-m+upper p q m n) := by
  apply from_witness p q m n u v z w
  let e := 3*p-m
  let r := upper p q m n
  have a : e+m = 3*p := by have := crude v; omega
  have low : 3 ≤ m := by
    by_contra! hm
    have : m^2 ≤ 4 := by nlinarith
    omega
  have b : r ≤ 3*p ∧ r ≤ 3*q ∧ 3*r+n ≤ 6*p+3*q ∧
      2*r+m ≤ 3*p+3*q ∧ 2*r+n ≤ 3*p+3*q := by
    have mp := crude v
    have nq := crude w
    unfold r upper
    omega
  apply (two_tests p q (e+r) m hp (by omega) (by omega) u v).mpr
  refine ⟨by unfold roof; omega,Or.inl ?_⟩
  by_contra! h
  obtain ⟨h₁,h₂,d⟩ := LayerComparison.sizes p q e r m n hp u v z a.le b.1 b.2.1
    b.2.2.1 b.2.2.2.1 b.2.2.2.2 (lt_of_not_ge h)
  omega

theorem equal_layers (p m : ℕ) (hp : 0 < p)
    (u : 12*p ≤ m^2+3) (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) :
    bestScore p p (6*p-m-(m+1)/2) := by
  have a := sharp_real p p m m hp u v u v (by omega)
  have c := crude v
  have e : 3*p-m+upper p p m m = 6*p-m-(m+1)/2 := by
    unfold upper
    omega
  rwa [e] at a

end PlanePair

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

/-- Elementary Cartesian identities. -/
lemma cs_dot (a b : Pt) : (dot a b)^2 ≤ len a * len b := by
  simp only [dot,len]
  linarith only [sq_nonneg (a.1*b.2-a.2*b.1)]

lemma expand_sub (a b : Pt) : len (a-b) = len a + len b - 2*dot a b := by
  simp only [dot,len,Prod.fst_sub,Prod.snd_sub]
  ring

lemma expand_add (a b : Pt) : len (a+b) = len a + len b + 2*dot a b := by
  simp only [dot,len,Prod.fst_add,Prod.snd_add]
  ring

lemma dot_add (a b c : Pt) : dot a (b+c) = dot a b + dot a c := by
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring

lemma len_zero {a : Pt} (ha : len a = 0) : a = 0 := by
  simp only [len,dot,← pow_two] at ha
  exact Prod.ext (show a.1 = 0 by nlinarith [sq_nonneg a.2])
    (show a.2 = 0 by nlinarith [sq_nonneg a.1])

lemma centroid {x y a b : Pt}
    (h : sq x y = 1/3) (i : sq x a = 1/3) (j : sq x b = 1/3)
    (u : sq y a = 1) (v : sq y b = 1) (w : sq a b = 1) :
    (3:ℝ) • (x-y) = (a-y)+(b-y) := by
  apply sub_eq_zero.mp
  apply len_zero
  simp only [dot,len,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sq] at *
  linarith only [h,i,j,u,v,w]

lemma gram_plane (n a b : Pt) :
    len n*(len a*len b-(dot a b)^2) =
      len b*(dot n a)^2+len a*(dot n b)^2-2*dot a b*dot n a*dot n b := by
  simp only [len,dot]
  ring

lemma in_cone (n a b x : Pt) (u : len a = 1) (v : len b = 1) (w : len (a-b) = 1)
    (e : (3:ℝ) • x = a+b) (p : 0 < dot n a) (q : 0 < dot n b) :
    0 < dot n x ∧ len n < 12*(dot n x)^2 := by
  have t : 3*dot n x = dot n a+dot n b := by
    rw [← dot_add,← e]
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [expand_sub,u,v] at w
  have f : dot a b = 1/2 := by linarith only [w]
  have g := gram_plane n a b
  rw [u,v,f] at g
  exact ⟨by linarith only [t,p,q],by linarith only [g,congrArg (· ^ 2) t,mul_pos p q]⟩

lemma exclusive (n x z : Pt) (p : 0 < dot n x ∧ len n < 12*(dot n x)^2)
    (q : 0 < dot n z ∧ len n < 12*(dot n z)^2)
    (u : len x = 1/3) (v : len z = 1/3) (s : 1 ≤ len (x-z)) : False := by
  rw [expand_sub,u,v] at s
  have b : len (x+z) ≤ 1/3 := by rw [expand_add,u,v]; linarith only [s]
  have h := (cs_dot n (x+z)).trans (mul_le_mul_of_nonneg_left b (len_nn n))
  rw [dot_add] at h
  rcases le_total (dot n x) (dot n z) with t|t
  · have e := pow_le_pow_left₀ (show 0 ≤ 2*dot n x by linarith only [p.1])
      (show 2*dot n x ≤ dot n x + dot n z by linarith only [t]) 2
    linarith only [p.2,h,e]
  · have e := pow_le_pow_left₀ (show 0 ≤ 2*dot n z by linarith only [q.1])
      (show 2*dot n z ≤ dot n x + dot n z by linarith only [t]) 2
    linarith only [q.2,h,e]

def far (S : Patch) (o y : Pt) := ∀ a ∈ S, sq o a ≤ sq o y

lemma face_positive {S : Patch} {o y : Pt} (h : far S o y) {a : Pt}
    (ha : a ∈ S) (d : sq y a = 1) : 0 < dot (o-y) (a-y) := by
  have u : len (o-y-(a-y)) ≤ len (o-y) := by
    rw [sub_sub_sub_cancel_right,len_sub,len_sub]
    exact h a ha
  have k : len (a-y) = 1 := by rw [len_sub,swap_sq,d]
  rw [expand_sub,k] at u
  linarith

lemma center_cone {Q : Patch} {o x y : Pt} (hq : sep Q) (ext : far Q o y)
    (hy : y ∈ Q) (hx : sq x y = 1/3) (sat : (ringAt Q x).card = 3) :
    0 < dot (o-y) (x-y) ∧ len (o-y) < 12*(dot (o-y) (x-y))^2 := by
  have yh : y ∈ ringAt Q x := mem_filter.mpr ⟨hy,hx⟩
  have two := card_erase_of_mem yh
  rw [sat] at two
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((ringAt Q x).erase y).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (((ringAt Q x).erase y).erase a).card by
    rw [card_erase_of_mem ha,two]; decide)
  obtain ⟨ay,ha⟩ := mem_erase.mp ha
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨by',hb⟩ := mem_erase.mp hb
  obtain ⟨a0,xa⟩ := mem_filter.mp ha
  obtain ⟨b0,xb⟩ := mem_filter.mp hb
  obtain ⟨u,v,w⟩ := equilateral (hq y hy a a0 ay.symm) (hq y hy b b0 by'.symm)
    (hq a a0 b b0 ba.symm) ((swap_sq _ _).trans hx) ((swap_sq _ _).trans xa) ((swap_sq _ _).trans xb)
  exact in_cone (o-y) (a-y) (b-y) (x-y)
    (by rw [len_sub,swap_sq,u]) (by rw [len_sub,swap_sq,v])
    (by rw [sub_sub_sub_cancel_right,len_sub,w]) (centroid hx xa xb u v w)
    (face_positive ext a0 u) (face_positive ext b0 v)

theorem far_leaf (P Q : Patch) (hp : sep P) (hq : sep Q)
    (sat : ∀ x ∈ P, (ringAt Q x).card = 3) (o y : Pt) (hy : y ∈ Q) (ext : far Q o y) :
    (ringAt P y).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨c,d⟩ := mem_filter.mp hz
  by_contra ne
  exact exclusive (o-y) (x-y) (z-y)
    (center_cone hq ext hy ((swap_sq _ _).trans b) (sat x a))
    (center_cone hq ext hy ((swap_sq _ _).trans d) (sat z c))
    (by rw [len_sub,swap_sq,b]) (by rw [len_sub,swap_sq,d])
    (by rw [sub_sub_sub_cancel_right,len_sub]; exact hp x a z c ne)

end
end PlanePair

namespace PlanePair
open Finset
open scoped Classical

lemma off_line (Q : Patch) (hq : sep Q) (c : Pt)
    (hc : (ringAt Q c).card = 3) (n u : Pt) (nn : 0 < len n) :
    ∃ x ∈ Q, dot n (x-u) ≠ 0 := by
  by_contra! line
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (ringAt Q c).card by omega)
  have two := card_erase_of_mem hx
  rw [hc] at two
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((ringAt Q c).erase x).card by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (((ringAt Q c).erase x).erase y).card by
    rw [card_erase_of_mem hy,two]; decide)
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨zy,hz⟩ := mem_erase.mp hz
  obtain ⟨zx',hz⟩ := mem_erase.mp hz
  obtain ⟨a,ca⟩ := mem_filter.mp hx
  obtain ⟨b,cb⟩ := mem_filter.mp hy
  obtain ⟨d,cd⟩ := mem_filter.mp hz
  obtain ⟨l,m,k⟩ := equilateral (hq x a y b yx.symm) (hq x a z d zx'.symm)
    (hq y b z d zy.symm) ((swap_sq _ _).trans ca) ((swap_sq _ _).trans cb) ((swap_sq _ _).trans cd)
  have s (r : Pt) (hr : r ∈ Q) : dot n (r-x) = 0 := by
    have h := dot_add n (r-x) (x-u)
    rw [show r-x+(x-u)=r-u by abel,line _ hr,line _ a] at h
    linarith
  have vx : len (y-x) = 1 := by rw [len_sub,swap_sq,l]
  have wx : len (z-x) = 1 := by rw [len_sub,swap_sq,m]
  have f : dot (y-x) (z-x) = 1/2 := by
    have t : len (y-x-(z-x)) = 1 := by rw [sub_sub_sub_cancel_right,len_sub,k]
    rw [expand_sub,vx,wx] at t
    linarith
  have h := gram_plane n (y-x) (z-x)
  rw [s y b,s z d,vx,wx,f] at h
  linarith only [nn,h]

lemma tilt (u n x : Pt) (t : ℝ) :
    sq (u+t • n) x = len (t • n)+len (x-u)-2*(t*dot n (x-u)) := by
  rw [← len_sub,show u+t • n-x=t • n-(x-u) by abel,expand_sub]
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma far_three (Q : Patch) (hq : sep Q) (c : Pt) (hc : (ringAt Q c).card = 3)
    (S : Patch) (h : ∀ o y, y ∈ Q → far Q o y → y ∈ S) : 3 ≤ S.card := by
  have l := card_le_card (show ringAt Q c ⊆ Q from filter_subset _ _)
  have he : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,fu⟩ := Q.exists_max_image (sq c) he
  obtain ⟨v,hv,fv⟩ := Q.exists_max_image (sq u) he
  have uv : 1 ≤ sq u v := by
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (Q.erase u).card by rw [card_erase_of_mem hu]; omega)
    obtain ⟨a,b⟩ := mem_erase.mp hd
    exact (hq u hu d b a.symm).trans (fv d b)
  have ne : u ≠ v := by intro e; subst v; rw [sq_refl] at uv; norm_num at uv
  let n : Pt := (u.2-v.2,v.1-u.1)
  have perp : dot n (v-u) = 0 := by simp only [dot,n,Prod.fst_sub,Prod.snd_sub]; ring
  have D : len n = sq u v := by simp only [len,dot,n,sq]; ring
  obtain ⟨x,hx,a⟩ := off_line Q hq c hc n u (by linarith only [D,uv])
  let t := -(sq u v) / dot n (x-u)
  have e : t * dot n (x-u) = -sq u v := div_mul_cancel₀ _ a
  obtain ⟨w,hw,fw⟩ := Q.exists_max_image (sq (u+t • n)) he
  have p : sq (u+t • n) u < sq (u+t • n) x := by
    rw [tilt,tilt,e,sub_self]
    have l₀ : len 0 = 0 := by simp [len,dot]
    have d₀ : dot n 0 = 0 := by simp [dot]
    rw [l₀,d₀]
    linarith only [uv,len_nn (x-u)]
  have q : sq (u+t • n) v < sq (u+t • n) x := by
    rw [tilt,tilt,e,perp,len_sub v u,swap_sq v u]
    linarith only [uv,len_nn (x-u)]
  have uw : u ≠ w := fun e => (p.trans_le (fw x hx)).ne (by rw [e])
  have vw : v ≠ w := fun e => (q.trans_le (fw x hx)).ne (by rw [e])
  have sub : ({u,v,w} : Patch) ⊆ S := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact h c _ hu fu
    · exact h u _ hv fv
    · exact h _ _ hw fw
  simpa [ne,uw,vw] using card_le_card sub

lemma leaves (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (sat : ∀ x ∈ P, (ringAt Q x).card = 3) :
    3 ≤ (Q.filter fun y => (ringAt P y).card ≤ 1).card := by
  obtain ⟨x,hx⟩ := card_pos.mp pa
  exact far_three Q hq x (sat x hx) _ fun o y hy ext =>
    mem_filter.mpr ⟨hy,far_leaf P Q hp hq sat o y hy ext⟩

end PlanePair

namespace PlanePair
open Finset
open scoped Classical

theorem saturated (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (h : count P Q (1/3) = 3*P.card)
    {m : ℕ} (v : ∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) :
    3*P.card+m+3 ≤ 3*Q.card := by
  have zero : (∑ x ∈ P, (3-((ringAt Q x).card:ℝ))) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,all_rings,count_symm,h]; ring
  have pos (x : Pt) (_ : x ∈ P) : 0 ≤ (3-((ringAt Q x).card:ℝ)) := by
    rw [← count_in_ring]
    exact sub_nonneg.mpr (at_most_three Q hq x)
  have sat (x : Pt) (hx : x ∈ P) : (ringAt Q x).card = 3 := by
    have t := (sum_eq_zero_iff_of_nonneg pos).mp zero x hx
    have e : ((ringAt Q x).card:ℝ) = 3 := by linarith only [t]
    exact_mod_cast e
  let K := Q.filter fun y => (ringAt P y).card ≤ 1
  have sub : K ⊆ Q := filter_subset _ _
  have l : 3 ≤ K.card := leaves P Q hp hq pa sat
  have cover : count P K (1/3) ≤ (K.card:ℝ) := by
    have r := sum_le_sum (s := K) (fun y hy =>
      show ((ringAt P y).card:ℝ) ≤ 1 by exact_mod_cast (mem_filter.mp hy).2)
    rwa [all_rings,sum_const,nsmul_eq_mul,mul_one] at r
  have eq : count P (Q \ K) (1/3) + count P K (1/3) = count P Q (1/3) := by
    rw [← all_rings,← all_rings,← all_rings]
    exact sum_sdiff sub
  have small : sep (Q \ K) := fun x a y b => hq x (mem_sdiff.mp a).1 y (mem_sdiff.mp b).1
  obtain ⟨r,hr⟩ := count_nat P (Q \ K)
  obtain ⟨_,k,_,u,_,_,_,_,j⟩ := losses P (Q \ K) hp small hr
  have h₁ : 3*(P.card:ℝ) ≤ (r:ℝ)+K.card := by linarith only [cover,eq,hr,h]
  have h₂ : 3*P.card ≤ r+K.card := by exact_mod_cast h₁
  have := v k u
  have e := card_sdiff_add_card_eq_card sub
  omega

end PlanePair

namespace Interface

def front (p d h k : ℕ) : Prop :=
  k ≤ h ∧ 3*k ≤ 2*h+3*d ∧ 12*p+3*(3*k-(2*h+2*d-1))^2 ≤ k^2+3

/-- Specialized numerical criterion in the regime of complete saturation. -/
theorem frontier (p d h : ℕ) (pos : 0 < p) (a : 3 ≤ h) (b : h ≤ 3*p) :
    (∃ A B : Tile, A.card=p ∧ B.card=p+d ∧ ((6*p-h:ℕ):ℝ) ≤ score A B) ↔
    ∃ k : ℕ, front p d h k := by
  have l : 6*p-h < 3*p+3*(p+d) := by omega
  have r : 6*p-h < 6*p := by omega
  have eq : offset p (p+d) (6*p-h) = 2*h+2*d-1 := by unfold offset; omega
  rw [integral _ _ _ pos]
  constructor
  · rintro ⟨f,g,c,u,v,x,y⟩
    obtain ⟨k,t⟩ := test_of_pair l r c u v x y
    unfold roof at k
    rw [eq] at t
    exact ⟨f+g,by omega,by omega,t⟩
  · rintro ⟨k,u,v,c⟩
    refine pair_of_test l r (k := k) (by unfold roof; omega) ?_
    rw [eq]
    exact c

lemma imbalance {a b i j m : ℕ} (ai : 12*a ≤ i^2+3) (bj : 12*b ≤ j^2+3)
    (u : j ≤ i) (v : 3 ≤ j) (lo : (m-1)^2+3 < 12*(a+b))
    (big : 6*(i+j)+9 ≤ 7*m) : 5*j < i := by
  have g : 6*(i+j)+2 ≤ 7*(m-1) := by omega
  have t := Nat.pow_le_pow_left g 2
  have h : 72*i*j < 13*(i^2+j^2) := by
    nlinarith only [ai,bj,lo,t,show 6 ≤ i+j by omega]
  by_contra! le
  have n := Nat.mul_le_mul_left (i-j) le
  have e : i-j+j=i := by omega
  have k : 13*(i^2+j^2) ≤ 72*i*j := by
    nlinarith only [n,congrArg (· * i) e,congrArg (· * j) e,Nat.zero_le (i*j)]
  omega

lemma lift_size {k j : ℕ} (a : 4*j ≤ k) (b : 3 ≤ j) :
    k^2+j^2+3 ≤ (k+j/3)^2 := by
  have c : j ≤ 5*(j/3) := by omega
  have u := Nat.mul_le_mul a c
  have h : 9 ≤ j^2 := by nlinarith only [b]
  nlinarith only [h,u,Nat.zero_le ((j/3)^2)]

set_option maxHeartbeats 800000 in
theorem lift_front {a b d s i j m : ℕ} (pa : 0 < a)
    (ai : 12*a ≤ i^2+3) (bj : 12*b ≤ j^2+3)
    (ij : j ≤ i) (jo : 3 ≤ j)
    (u : 12*(a+b) ≤ m^2+3)
    (v : ∀ r : ℕ, 12*(a+b) ≤ r^2+3 → m ≤ r)
    (le : m+3 ≤ 3*d) (rel : 3*s ≤ 3*d+j)
    (ih : ∃ k : ℕ, front a s i k) :
    ∃ t : ℕ, front (a+b) d (i+j) t := by
  obtain ⟨k,hk,lk,ck⟩ := ih
  have p : 3 ≤ k := by
    by_contra! h
    have : k^2 ≤ 4 := by nlinarith
    omega
  have t : m ≤ k+j := v _ (by nlinarith [Nat.mul_le_mul p jo])
  let R := 2*(i+j)+2*d-1
  by_cases f : 12*(a+b)+3*(3*m-R)^2 ≤ m^2+3
  · exact ⟨m,by omega,by omega,f⟩
  have e := LayerComparison.low_gap (a+b) m R u (by unfold R; omega) (lt_of_not_ge f)
  have big : 6*(i+j)+9 ≤ 7*m := by unfold R at e; omega
  have lo : (m-1)^2+3 < 12*(a+b) := by
    by_contra! w
    have := v _ w
    omega
  have high := imbalance ai bj ij jo lo big
  have g := lift_size (show 4*j ≤ k by omega) jo
  refine ⟨k+j/3,by omega,by omega,?_⟩
  have cmp : 3*(k+j/3)-(2*(i+j)+2*d-1) ≤ 3*k-(2*i+2*s-1) := by omega
  have h := Nat.pow_le_pow_left cmp 2
  omega

end Interface

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

def vecs (Q : Patch) (x : Pt) : Patch := (ringAt Q x).image (· - x)

lemma vec_iff {Q : Patch} {x a : Pt} :
    a ∈ vecs Q x ↔ x+a ∈ ringAt Q x := by
  simp only [vecs,mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩; rwa [show x+(y-x) = y by abel]
  intro h
  exact ⟨x+a,h,by abel⟩

lemma vec_mem {Q : Patch} {x y : Pt} (h : y ∈ ringAt Q x) : y-x ∈ vecs Q x :=
  mem_image_of_mem _ h

lemma vec_len {Q : Patch} {x a : Pt} (h : a ∈ vecs Q x) : len a = 1/3 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  rw [len_sub,swap_sq]
  exact (mem_filter.mp hy).2

lemma vec_card (Q : Patch) (x : Pt) : (vecs Q x).card = (ringAt Q x).card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

lemma frame {Q : Patch} {x a : Pt} (hq : sep Q)
    (s : (ringAt Q x).card = 3) (ha : a ∈ vecs Q x) :
    ∃ b c : Pt, vecs Q x = {a,b,c} ∧ len a = 1/3 ∧ len b = 1/3 ∧ len c = 1/3 ∧
      dot a b = -1/6 ∧ a+b+c=0 := by
  have card := (vec_card Q x).trans s
  have two := card_erase_of_mem ha
  rw [card] at two
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((vecs Q x).erase a).card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (((vecs Q x).erase a).erase b).card by
    rw [card_erase_of_mem hb,two]; decide)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨cb,hc⟩ := mem_erase.mp hc
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  have eq : ({a,b,c} : Patch) = vecs Q x := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨ha,hb,hc⟩
    · simp [card,ba.symm,ca.symm,cb.symm]
  have la := vec_len ha
  have lb := vec_len hb
  have lc := vec_len hc
  obtain ⟨ma,xa⟩ := mem_filter.mp (vec_iff.mp ha)
  obtain ⟨mb,xb⟩ := mem_filter.mp (vec_iff.mp hb)
  obtain ⟨mc,xc⟩ := mem_filter.mp (vec_iff.mp hc)
  obtain ⟨u,v,w⟩ := equilateral (hq _ ma _ mb (by simpa using ba.symm))
    (hq _ ma _ mc (by simpa using ca.symm)) (hq _ mb _ mc (by simpa using cb.symm))
    ((swap_sq _ _).trans xa) ((swap_sq _ _).trans xb) ((swap_sq _ _).trans xc)
  have d : len (a-b) = 1 := by rw [← u,← len_sub,add_sub_add_left_eq_sub]
  have e := centroid xa xb xc u v w
  refine ⟨b,c,eq.symm,la,lb,lc,?_,?_⟩
  · rw [expand_sub,la,lb] at d
    linarith only [d]
  · apply Prod.ext
    · have t := congrArg Prod.fst e
      simp only [Prod.smul_fst,smul_eq_mul,Prod.fst_add,Prod.fst_sub,Prod.fst_zero] at *
      linarith only [t]
    · have t := congrArg Prod.snd e
      simp only [Prod.smul_snd,smul_eq_mul,Prod.snd_add,Prod.snd_sub,Prod.snd_zero] at *
      linarith only [t]

lemma vec_sum {a b c : Pt} (h : a+b+c=0) (x : Pt) :
    dot x a + dot x b + dot x c = 0 := by
  rw [← dot_add,← dot_add,h]; simp [dot]

lemma on_circle {Q : Patch} {x a : Pt} (hq : sep Q)
    (s : (ringAt Q x).card = 3) (ha : a ∈ vecs Q x)
    (z : Pt) (u : len z = 1/3) (v : len (z-a) = 1) : z ∈ vecs Q x := by
  obtain ⟨b,c,h,la,lb,lc,d,e⟩ := frame hq s ha
  have p : dot z a = -1/6 := by rw [expand_sub,u,la] at v; linarith only [v]
  have g := gram_plane z a b
  rw [u,la,lb,d,p] at g
  have w : (dot z b-1/3)*(dot z b+1/6) = 0 := by linarith only [g]
  rcases mul_eq_zero.mp w with t|t
  · have eq : z = b := sub_eq_zero.mp (len_zero (by
      rw [expand_sub,u,lb]; linarith only [t]))
    rw [h,eq]; simp
  · have eq : z = c := sub_eq_zero.mp (len_zero (by
      rw [expand_sub,u,lc]; linarith only [t,p,vec_sum e z]))
    rw [h,eq]; simp

lemma vec_unit {Q : Patch} {x a b : Pt} (hq : sep Q)
    (s : (ringAt Q x).card = 3) (ha : a ∈ vecs Q x) (hb : b ∈ vecs Q x)
    (ne : a ≠ b) : len (b-a) = 1 := by
  obtain ⟨d,c,h,la,ld,lc,t,e⟩ := frame hq s ha
  have l : dot b a = dot a b := by simp only [dot]; ring
  have u := vec_sum e a
  change len a + _ + _ = _ at u
  rw [expand_sub,vec_len hb,la,l]
  rw [h] at hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with k | rfl | rfl
  · exact (ne k.symm).elim
  · linarith only [t]
  · linarith only [la,t,u]

lemma vec_completion {Q : Patch} {x z a : Pt} (hq : sep Q)
    (sx : (ringAt Q x).card = 3) (sz : (ringAt Q z).card = 3)
    (hx : a ∈ vecs Q x) (hz : a ∈ vecs Q z) : vecs Q x = vecs Q z := by
  apply eq_of_subset_of_card_le _ (by rw [vec_card,vec_card,sx,sz])
  intro b hb
  by_cases e : a=b
  · exact e ▸ hz
  exact on_circle hq sz hz b (vec_len hb) (vec_unit hq sx hx hb e)

end
end PlanePair

namespace PlanePair
open Finset
open scoped Classical

lemma disk_center {Q : Patch} {x : Pt} (hq : sep Q) (s : (ringAt Q x).card = 3)
    (z : Pt) (d : sq x z ≤ 1) : ∃ y ∈ ringAt Q x, sq z y < 1 := by
  by_contra! bad
  let u := z-x
  have m : len u ≤ 1 := by unfold u; rw [len_sub,swap_sq]; exact d
  have bound (a : Pt) (ha : a ∈ vecs Q x) : 2*dot u a + 2/3 ≤ len u := by
    have h : 1 ≤ len (u-a) := by
      rw [show u-a=z-(x+a) by unfold u; abel,len_sub]
      exact bad _ (vec_iff.mp ha)
    rw [expand_sub,vec_len ha] at h
    linarith only [h]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (vecs Q x).card by rw [vec_card,s]; decide)
  obtain ⟨b,c,e,la,lb,lc,i,j⟩ := frame hq s ha
  have f := bound a ha
  have g := bound b (by rw [e]; simp)
  have h := bound c (by rw [e]; simp)
  have l := vec_sum j u
  have o := gram_plane u a b
  rw [la,lb,i] at o
  have w : (dot u a)^2+(dot u b)^2+(dot u c)^2 = len u/2 := by
    have t : dot u c = -(dot u a+dot u b) := by linarith only [l]
    rw [t]
    linarith only [o]
  have clip (p q r : ℝ) (hp : 2*p + 2/3 ≤ len u)
      (hq : 2*q + 2/3 ≤ len u) (hr : 2*r + 2/3 ≤ len u)
      (e : p+q+r=0) : p^2 ≤ (1/3)^2 :=
    sq_le_sq' (by linarith only [hq,hr,e,m]) (by linarith only [hp,m])
  have t : len u ≤ 2/3 := by
    linarith only [w,clip _ _ _ f g h l,clip _ _ _ g f h (by linarith only [l]),
      clip _ _ _ h g f (by linarith only [l])]
  have a0 : dot u a = 0 := by linarith only [f,g,h,l,t]
  have b0 : dot u b = 0 := by linarith only [f,g,h,l,t]
  rw [a0,b0] at o
  linarith only [o,f,a0]

theorem neighbors_common {Q : Patch} {x z : Pt} (hq : sep Q)
    (sx : (ringAt Q x).card = 3) (sz : (ringAt Q z).card = 3) (u : sq x z = 1) :
    ∃ y ∈ Q, sq x y = 1/3 ∧ sq z y = 1/3 := by
  obtain ⟨y,hy,d⟩ := disk_center hq sx z u.le
  obtain ⟨w,hw,t⟩ := disk_center hq sz y d.le
  obtain ⟨a,b⟩ := mem_filter.mp hy
  obtain ⟨c,f⟩ := mem_filter.mp hw
  have yw : y = w := by_contra fun h => t.not_ge (hq y a w c h)
  exact ⟨y,a,b,by rwa [yw]⟩

theorem propagate {Q : Patch} {x z : Pt} (hq : sep Q)
    (sx : (ringAt Q x).card = 3) (sz : (ringAt Q z).card = 3) (u : sq x z = 1) :
    vecs Q x = vecs Q z ∧ ∃ a ∈ vecs Q x, ∃ b ∈ vecs Q x, z = x+(a-b) := by
  obtain ⟨y,hy,v,w⟩ := neighbors_common hq sx sz u
  have a : y-x ∈ vecs Q x := vec_mem (mem_filter.mpr ⟨hy,v⟩)
  have b : y-z ∈ vecs Q z := vec_mem (mem_filter.mpr ⟨hy,w⟩)
  have p : y-z ∈ vecs Q x := on_circle hq sx a _ (vec_len b) (by
    rw [show y-z-(y-x)=x-z by abel,len_sub,u])
  exact ⟨vec_completion hq sx sz p b,_,a,_,p,by abel⟩

end PlanePair

namespace PlanePair
open Interface Finset
open scoped Classical
noncomputable section

def chart (o a b c : Pt) (i : Site) := o+i.1 • (a-b)+i.2 • (a-c)

lemma dot_shift (u v w o : Pt) (i : Site) :
    dot u (o+i.1 • v+i.2 • w) = dot u o + (i.1:ℝ)*dot u v + (i.2:ℝ)*dot u w := by
  have l (j : ℤ) (a : Pt) : (j • a).1 = j • a.1 := rfl
  have r (j : ℤ) (a : Pt) : (j • a).2 = j • a.2 := rfl
  simp only [dot,Prod.fst_add,Prod.snd_add,l,r]
  simp only [zsmul_eq_mul]
  ring

lemma chart_inj (o a b c : Pt)
    (la : len a = 1/3) (lb : len b = 1/3) (lc : len c = 1/3)
    (d : dot a b = -1/6) (e : a+b+c=0) : Function.Injective (chart o a b c) := by
  have ab : len (a-b) = 1 := by rw [expand_sub,la,lb,d]; norm_num
  have da : dot a c = -1/6 := by
    have h := vec_sum e a
    change len a + _ + _ = _ at h
    linarith only [h,la,d]
  have db : dot b c = -1/6 := by
    have h := vec_sum e b
    have j : dot b a = dot a b := by simp only [dot]; ring
    change _ + len b + _ = _ at h
    linarith only [h,j,lb,d]
  have ac : len (a-c) = 1 := by rw [expand_sub,la,lc,da]; norm_num
  have bc : len (b-c) = 1 := by rw [expand_sub,lb,lc,db]; norm_num
  have la' : dot (a-b) (a-c) = 1/2 := by
    have h : len (a-b-(a-c)) = 1 := by rw [show a-b-(a-c) = c-b by abel,
      len_sub,swap_sq,← len_sub,bc]
    rw [expand_sub,ab,ac] at h
    linarith only [h]
  have lb' : dot (a-c) (a-b) = 1/2 := by rw [← la']; simp only [dot]; ring
  intro i j h
  have cast (u : Pt) := congrArg (dot u) h
  have l := cast (a-b)
  have m := cast (a-c)
  change dot (a-b) (a-b) = 1 at ab
  change dot (a-c) (a-c) = 1 at ac
  simp only [chart,dot_shift,ab,ac,la',lb'] at l m
  have x : (i.1:ℝ)=j.1 := by linarith only [l,m]
  have y : (i.2:ℝ)=j.2 := by linarith only [l,m]
  exact Prod.ext (by exact_mod_cast x) (by exact_mod_cast y)

lemma chart_axis (o a b c : Pt) (i : Site) :
    chart o a b c (i+(1,0))+b = chart o a b c i+a ∧
    chart o a b c (i+(0,1))+c = chart o a b c i+a := by
  simp only [chart,Prod.fst_add,Prod.snd_add,add_smul,one_smul,zero_smul]
  constructor <;> abel

lemma chart_delta {o a b c u v : Pt} (i : Site) (hu : u ∈ ({a,b,c} : Patch))
    (hv : v ∈ ({a,b,c} : Patch)) (ne : u ≠ v) :
    ∃ d ∈ signed, chart o a b c i+(u-v) = chart o a b c (i+d) := by
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  · exact (ne rfl).elim
  · refine ⟨(1,0),by decide,?_⟩
    simp only [chart,Prod.fst_add,Prod.snd_add,add_smul,one_smul,zero_smul]; abel
  · refine ⟨(0,1),by decide,?_⟩
    simp only [chart,Prod.fst_add,Prod.snd_add,add_smul,one_smul,zero_smul]; abel
  · refine ⟨(-1,0),by decide,?_⟩
    simp only [chart,Prod.fst_add,Prod.snd_add,add_smul,neg_smul,one_smul,zero_smul]; abel
  · exact (ne rfl).elim
  · refine ⟨(-1,1),by decide,?_⟩
    simp only [chart,Prod.fst_add,Prod.snd_add,add_smul,neg_smul,one_smul]; abel
  · refine ⟨(0,-1),by decide,?_⟩
    simp only [chart,Prod.fst_add,Prod.snd_add,add_smul,neg_smul,one_smul,zero_smul]; abel
  · refine ⟨(1,-1),by decide,?_⟩
    simp only [chart,Prod.fst_add,Prod.snd_add,add_smul,neg_smul,one_smul]; abel
  · exact (ne rfl).elim

theorem chart_neighbor {Q : Patch} {o a b c x y : Pt} (i : Site)
    (hq : sep Q) (sx : (ringAt Q x).card = 3) (sy : (ringAt Q y).card = 3)
    (u : sq x y = 1) (h : x = chart o a b c i) (w : vecs Q x = {a,b,c}) :
    vecs Q y = {a,b,c} ∧ ∃ d ∈ signed, y = chart o a b c (i+d) := by
  obtain ⟨e,r,hr,s,hs,eq⟩ := propagate hq sx sy u
  have n : r ≠ s := by
    intro k
    rw [k,sub_self,add_zero] at eq
    rw [eq,sq_refl] at u
    norm_num at u
  rw [w] at hr hs
  obtain ⟨d,hd,j⟩ := chart_delta (o := o) i hr hs n
  exact ⟨e.symm.trans w,d,hd,by rw [eq,h,j]⟩

end
end PlanePair

namespace PlanePair
open Interface Finset
open scoped Classical

lemma chart_count (F : Site → Pt) (A : Tile) (hf : Function.Injective F)
    (steps : ∀ i ∈ A, ∀ j ∈ A, sq (F i) (F j) = 1 → ∃ d ∈ signed, F j = F (i+d)) :
    count (A.image F) (A.image F) 1 ≤ 2*inside A := by
  have l : count (A.image F) (A.image F) 1 ≤ ∑ d ∈ signed, C A A d := by
    unfold count C
    rw [sum_image hf.injOn]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [sum_image hf.injOn,← sum_filter,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (· - x) _ (by intro a _ b _ h; exact sub_left_inj.mp h)
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    obtain ⟨d,hd,e⟩ := steps x hx y a b
    change y-x ∈ signed.filter (fun d => x+d ∈ A)
    rw [hf e,add_sub_cancel_left]
    exact mem_filter.mpr ⟨hd,by rwa [← hf e]⟩
  have a := C_rev A A (1,0)
  have b := C_rev A A (0,1)
  have c := C_rev A A (1,-1)
  change C A A (1,0) = C A A (-1,0) at a
  change C A A (0,1) = C A A (0,-1) at b
  change C A A (1,-1) = C A A (-1,1) at c
  unfold signed at l
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton] at l
  unfold inside
  linarith only [a,b,c,l]

lemma chart_cover (A : Tile) (Q : Patch) (o a b c : Pt)
    (hf : Function.Injective (chart o a b c))
    (w : ∀ i ∈ A, vecs Q (chart o a b c i) = {a,b,c}) :
    (cover A).card ≤ Q.card := by
  have hit (i : Site) (hi : i ∈ A) (x : Pt) (hx : x ∈ ({a,b,c} : Patch)) :
      chart o a b c i+x ∈ Q := by
    rw [← w i hi] at hx
    exact (mem_filter.mp (vec_iff.mp hx)).1
  apply card_le_card_of_injOn (fun i => chart o a b c i+a) _ ((add_left_injective a).comp hf).injOn
  intro i hi
  obtain ⟨u,v⟩ := chart_axis o a b c i
  change chart o a b c i+a ∈ Q
  rcases mem_cover.mp hi with d | d | d
  · exact hit _ d _ (by simp)
  · rw [← u]; exact hit _ d _ (by simp)
  · rw [← v]; exact hit _ d _ (by simp)

theorem chart_fit (P Q : Patch) (hq : sep Q) (sat : ∀ x ∈ P, (ringAt Q x).card = 3)
    (o a b c : Pt) (hf : Function.Injective (chart o a b c))
    (w : ∀ x ∈ P, vecs Q x = {a,b,c} ∧ ∃ i : Site, x = chart o a b c i) :
    ∃ A B : Tile, A.card = P.card ∧ B.card = Q.card ∧
      count P P 1/2+3*P.card ≤ score A B := by
  let F := chart o a b c
  have sub : (P : Set Pt) ⊆ Set.range F := by
    intro x hx
    obtain ⟨i,h⟩ := (w x hx).2
    exact ⟨i,h.symm⟩
  let A := P.preimage F hf.injOn
  have image : A.image F = P  := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_preimage.mp hi
    intro h
    obtain ⟨i,rfl⟩ := sub h
    exact mem_image.mpr ⟨i,mem_preimage.mpr h,rfl⟩
  have card : A.card=P.card := by rw [← image,card_image_of_injective _ hf]
  have mem (i : Site) (hi : i ∈ A) : F i ∈ P := mem_preimage.mp hi
  have support := chart_cover A Q o a b c hf (fun i hi => (w _ (mem i hi)).1)
  obtain ⟨B,hb,cb⟩ := enlarge (cover A) Q.card support
  have inside' : count P P 1 ≤ 2*inside A := by
    rw [← image]
    apply chart_count F A hf
    intro i hi j hj e
    exact (chart_neighbor i hq (sat _ (mem i hi)) (sat _ (mem j hj)) e rfl
      (w _ (mem i hi)).1).2
  have cross : 3*P.card ≤ bonds A B := by
    rw [← card,← all_bonds]
    exact bonds_mono A hb
  exact ⟨A,B,card,cb,by unfold score; linarith only [inside',cross]⟩

end PlanePair

namespace PlanePair
open Finset
open scoped Classical

/-- Every site of R accounts for at most three unoriented unit edges. -/
lemma supports_edges (B R : Patch) (hb : sep B)
    (shared : ∀ x ∈ B, ∀ a ∈ B, sq x a = 1 → share R x a) :
    count B B 1 ≤ 6*R.card := by
  let b := fun (x a y : Pt) =>
    if sq y x = 1/3 then if sq y a = 1/3 then if x ≠ a then (1:ℝ) else 0 else 0 else 0
  have t (y : Pt) : arcs (ringAt B y) (fun x a => x ≠ a) =
      ∑ x ∈ B, ∑ a ∈ B, b x a y := by
    simp only [arcs,ringAt,sum_filter,b]
    apply sum_congr rfl
    intro x _
    by_cases c : sq y x = 1/3 <;> simp only [c,if_true,if_false,sum_const_zero]
  have ub (y : Pt) : arcs (ringAt B y) (fun x a => x ≠ a) ≤ 6 := by
    have p := at_most_three B hb y
    rw [count_in_ring] at p
    rw [every_arc]
    nlinarith [Nat.cast_nonneg (α := ℝ) (ringAt B y).card]
  have z := sum_le_sum (s := R) fun y _ => ub y
  rw [sum_const,nsmul_eq_mul,mul_comm] at z
  apply le_trans _ z
  simp only [t]
  rw [sum_comm (s := R)]
  apply sum_le_sum
  intro x hx
  rw [sum_comm (s := R)]
  apply sum_le_sum
  intro a ha
  have pos (y : Pt) (_ : y ∈ R) : 0 ≤ b x a y := by unfold b; split_ifs <;> norm_num
  split
  · rename_i eq
    obtain ⟨ne,y,hy,xy,ay⟩ := shared x hx a ha eq
    apply le_trans _ (single_le_sum pos hy)
    unfold b
    rw [swap_sq y x,swap_sq y a,if_pos xy,if_pos ay,if_pos ne]
  exact sum_nonneg pos

noncomputable def supportOf (A Q : Patch) := Q.filter fun y => ∃ x ∈ A, sq x y = 1/3

lemma support_star {A Q : Patch} {x : Pt} (hx : x ∈ A) :
    ringAt (supportOf A Q) x = ringAt Q x := by
  ext y
  simp only [ringAt,supportOf,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,x,hx,h.2⟩,h.2⟩⟩

lemma reserve (A B Q : Patch) (hb : sep B) (hq : sep Q)
    (cut : ∀ x ∈ A, ∀ z ∈ B, 1 < sq x z)
    (sat : ∀ x ∈ B, (ringAt Q x).card = 3) :
    count B B 1 ≤ 6*(Q \ supportOf A Q).card := by
  apply supports_edges _ _ hb
  intro x hx z hz d
  obtain ⟨y,hy,u,v⟩ := neighbors_common hq (sat x hx) (sat z hz) d
  have n : x ≠ z := by intro k; rw [k,sq_refl] at d; norm_num at d
  refine ⟨n,y,mem_sdiff.mpr ⟨hy,?_⟩,u,v⟩
  intro e
  obtain ⟨_,a,h,w⟩ := mem_filter.mp e
  have l := cut a h x hx
  have t := cut a h z hz
  have b := equilateral l.le t.le d.ge w u v
  exact l.ne b.1.symm

lemma sep_sub {P S : Patch} (h : sep P) (s : S ⊆ P) : sep S :=
  fun x a y b => h x (s a) y (s b)

lemma count_cut (A B : Patch) (d : Disjoint A B)
    (cut : ∀ x ∈ A, ∀ z ∈ B, 1 < sq x z) :
    count (A ∪ B) (A ∪ B) 1 = count A A 1 + count B B 1 := by
  have u : count A B 1 = 0 := sum_eq_zero fun x hx =>
    sum_eq_zero fun z hz => if_neg (cut x hx z hz).ne'
  have v : count B A 1 = 0 := by rw [count_symm,u]
  unfold count at *
  simp only [sum_union d,sum_add_distrib,u,v,zero_add,add_zero]

end PlanePair

namespace PlanePair
open Finset Interface
open scoped Classical

def topMatch (P Q : Patch) : Prop :=
  ∃ A B : Tile, A.card=P.card ∧ B.card=Q.card ∧
    count P P 1/2+3*P.card ≤ score A B

lemma full_count (P Q : Patch) (s : ∀ x ∈ P, (ringAt Q x).card = 3) :
    count P Q (1/3) = 3*P.card := by
  rw [count_symm,← all_rings]
  rw [sum_congr rfl (show ∀ x ∈ P, ((ringAt Q x).card:ℝ) = 3 by
    intro x hx; exact_mod_cast s x hx),sum_const,nsmul_eq_mul,mul_comm]

lemma edge_loss (A : Patch) (h : sep A) (a : 0 < A.card) :
    ∃ i : ℕ, count A A 1/2 + i = 3*A.card ∧ 3 ≤ i ∧ i ≤ 3*A.card ∧
      12*A.card ≤ i^2+3 := by
  obtain ⟨e,l,u,v⟩ := planar A h
  refine ⟨3*A.card-e,?_,?_,by omega,v⟩
  · rw [u,Nat.cast_sub l,Nat.cast_mul,Nat.cast_ofNat]; ring
  · by_contra! b
    have : (3*A.card-e)^2 ≤ 4 := by nlinarith
    omega

lemma match_front {A Q : Patch} {i : ℕ} (a : 0 < A.card) (io : 3 ≤ i)
    (ub : i ≤ 3*A.card) (val : count A A 1/2+i = 3*A.card)
    (h : A.card ≤ Q.card) :
    topMatch A Q ↔ ∃ k, front A.card (Q.card-A.card) i k := by
  have l := frontier A.card (Q.card-A.card) i a io ub
  have e : ((6*A.card-i:ℕ):ℝ) = count A A 1/2+3*A.card := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [val]
  rw [e,Nat.add_sub_of_le h] at l
  exact l

set_option maxHeartbeats 500000 in
lemma split_sat (P Q A B : Patch) (hp : sep P) (hq : sep Q)
    (sat : ∀ x ∈ P, (ringAt Q x).card = 3)
    (pa : 0 < A.card) (pb : 0 < B.card)
    (dis : Disjoint A B) (un : A ∪ B=P)
    (cut : ∀ x ∈ A, ∀ y ∈ B, 1 < sq x y)
    {i j : ℕ} (ci : count A A 1/2+i = 3*A.card) (ui : i ≤ 3*A.card) (vi : 12*A.card ≤ i^2+3)
    (cj : count B B 1/2+j = 3*B.card) (oj : 3 ≤ j) (uj : j ≤ 3*B.card)
    (vj : 12*B.card ≤ j^2+3) (ord : j ≤ i)
    (ih : ∀ X R : Patch, X.card < P.card → 0 < X.card → sep X → sep R →
      (∀ x ∈ X, (ringAt R x).card = 3) → topMatch X R) :
    topMatch P Q := by
  have t : A.card + B.card = P.card := (card_union_of_disjoint dis).symm.trans
    (congrArg Finset.card un)
  have sa : A ⊆ P := by rw [← un]; exact subset_union_left
  have sb : B ⊆ P := by rw [← un]; exact subset_union_right
  have hb := sep_sub hp sb
  have ha := sep_sub hp sa
  let R := supportOf A Q
  have sr : R ⊆ Q := filter_subset _ _
  have hr := sep_sub hq sr
  have star (x : Pt) (hx : x ∈ A) : (ringAt R x).card = 3 := by
    change (ringAt (supportOf A Q) x).card = 3
    rw [support_star hx]
    exact sat x (sa hx)
  have bound : A.card ≤ R.card := by
    have l := cross_right A R ha
    rw [full_count _ _ star] at l
    exact_mod_cast (show (A.card:ℝ) ≤ R.card by linarith only [l])
  have win := ih A R (by omega) pa ha hr star
  have good := (match_front pa (by omega) ui ci bound).mp win
  have room : count B B 1 ≤ 6*(Q \ R).card :=
    reserve A B Q hb hq cut (fun x hx => sat x (sb hx))
  have ru : 3*B.card ≤ 3*(Q \ R).card+j := by
    have q : 3*(B.card:ℝ) ≤ 3*((Q \ R).card:ℝ)+j := by linarith only [cj,room]
    exact_mod_cast q
  have sum := card_sdiff_add_card_eq_card sr
  have cp : count P P 1/2+((i+j:ℕ):ℝ) = 3*P.card := by
    rw [show count P P 1 = _ from un ▸ count_cut A B dis cut,← t,Nat.cast_add,Nat.cast_add]
    linarith only [ci,cj]
  obtain ⟨m,u,v⟩ := loss P.card
  have floor := saturated P Q hp hq (by omega) (full_count P Q sat) v
  apply (match_front (by omega) (i := i+j) (by omega) (by omega) cp (by omega)).mpr
  have rel : 3*(R.card-A.card) ≤ 3*(Q.card-P.card)+j := by omega
  have result := lift_front (d := Q.card-P.card) pa vi vj ord oj (m := m) (by rwa [t])
    (by rwa [t]) (by omega) rel good
  rwa [t] at result

end PlanePair

namespace PlanePair
open Interface Finset
open scoped Classical

/-- If every lower atom contacts three upper atoms, the charged
comparison holds at arbitrary sizes, including disconnected inputs. -/
theorem full_contact (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (sat : ∀ x ∈ P, (ringAt Q x).card = 3) : topMatch P Q := by
  suffices all : ∀ n : ℕ, ∀ A B : Patch, A.card=n → 0 < A.card → sep A → sep B →
      (∀ x ∈ A, (ringAt B x).card = 3) → topMatch A B from all _ P Q rfl pa hp hq sat
  clear hp hq pa sat P Q
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P Q s pa hp hq sat
    obtain ⟨o,ho⟩ := card_pos.mp pa
    obtain ⟨a,ha⟩ := card_pos.mp
      (show 0 < (vecs Q o).card by rw [vec_card,sat o ho]; decide)
    obtain ⟨b,c,eq,la,lb,lc,d,e⟩ := frame hq (sat o ho) ha
    let good := fun y => vecs Q y = ({a,b,c} : Patch) ∧ ∃ i : Site, y = chart o a b c i
    by_cases h : ∀ y ∈ P, good y
    · exact chart_fit P Q hq sat o a b c (chart_inj _ _ _ _ la lb lc d e) h
    let A := P.filter good
    let B := P \ A
    have sa : A ⊆ P := filter_subset _ _
    have sb : B ⊆ P := sdiff_subset
    have ua : 0 < A.card := card_pos.mpr
      ⟨o,mem_filter.mpr ⟨ho,eq,0,by simp [chart]⟩⟩
    have ub : 0 < B.card := by
      push Not at h
      obtain ⟨y,hy,k⟩ := h
      exact card_pos.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun w => k (mem_filter.mp w).2⟩⟩
    have un : A ∪ B = P := union_sdiff_of_subset sa
    have dis : Disjoint A B := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
    have cut (x : Pt) (hx : x ∈ A) (y : Pt) (hy : y ∈ B) : 1 < sq x y := by
      obtain ⟨yp,yn⟩ := mem_sdiff.mp hy
      have ne : x ≠ y := fun e => yn (e ▸ hx)
      rcases (hp x (sa hx) y yp ne).eq_or_lt with k|k
      · have gx : good x := (mem_filter.mp hx).2
        obtain ⟨w,i,r⟩ := gx
        obtain ⟨v,t,_,f⟩ := chart_neighbor i hq (sat x (sa hx)) (sat y yp) k.symm r w
        exact (yn (mem_filter.mpr ⟨yp,v,i+t,f⟩)).elim
      exact k
    have smaller : ∀ X R : Patch, X.card < P.card → 0 < X.card → sep X → sep R →
        (∀ x ∈ X, (ringAt R x).card = 3) → topMatch X R :=
      fun X R l => ih X.card (by omega) X R rfl
    obtain ⟨i,ci,oi,ui,vi⟩ := edge_loss A (sep_sub hp sa) ua
    obtain ⟨j,cj,oj,uj,vj⟩ := edge_loss B (sep_sub hp sb) ub
    rcases le_total j i with z|z
    · exact split_sat P Q A B hp hq sat ua ub dis un cut ci ui vi cj oj uj vj z smaller
    · exact split_sat P Q B A hp hq sat ub ua dis.symm (by rw [union_comm]; exact un)
        (fun x hx y hy => by rw [swap_sq]; exact cut y hy x hx)
        cj uj vj ci oi ui vi z smaller

theorem saturated_comparison (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (h : count P Q (1/3) = 3*P.card) :
    ∃ A B : Tile, A.card=P.card ∧ B.card=Q.card ∧
      count P P 1/2+count P Q (1/3) ≤ score A B := by
  have zero : (∑ x ∈ P, (3-((ringAt Q x).card:ℝ))) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,all_rings,count_symm,h]; ring
  have pos (x : Pt) (_ : x ∈ P) : 0 ≤ (3-((ringAt Q x).card:ℝ)) := by
    rw [← count_in_ring]
    exact sub_nonneg.mpr (at_most_three Q hq x)
  have sat (x : Pt) (hx : x ∈ P) : (ringAt Q x).card = 3 := by
    have t := (sum_eq_zero_iff_of_nonneg pos).mp zero x hx
    have e : ((ringAt Q x).card:ℝ) = 3 := by linarith only [t]
    exact_mod_cast e
  rw [h]
  exact full_contact P Q hp hq pa sat

end PlanePair

/-!
# Comparing arbitrary layers

The short comparison below is unconditional. The area induction and
construction at arbitrary sizes take explicit geometric input in the
form of the boundary estimates in the paper. In particular the theorem
Shell.from_cuts should not be read as a formal proof of that input.
The argument extends the idea of removing boundary sites in Lemma 4.2
of L. De Luca and G. Friesecke, arXiv:1605.00034.
-/

namespace PlanePair
open Interface Finset
open scoped Classical

lemma ring_bound {P : Patch} (hp : sep P) (x : Pt) : (ringAt P x).card ≤ 3 := by
  have h := at_most_three P hp x
  rw [count_in_ring] at h
  exact_mod_cast h

lemma erase_count {P Q : Patch} {x : Pt} (hx : x ∈ P) :
    count (P.erase x) Q (1/3) + (ringAt Q x).card = count P Q (1/3) := by
  rw [count_symm (P.erase x),count_symm P,← all_rings,← all_rings,sum_erase_add _ _ hx]

lemma all_full {P Q : Patch} (hq : sep Q)
    (h : count P Q (1/3) = 3*P.card) :
    ∀ x ∈ P, (ringAt Q x).card = 3 := by
  intro x hx
  have a := cross_left (P.erase x) Q hq
  have c := erase_count (Q := Q) hx
  have z : ((P.erase x).card:ℝ)+1=P.card := by exact_mod_cast card_erase_add_one hx
  have t : (3:ℝ) ≤ (ringAt Q x).card := by linarith only [a,c,h,z]
  exact le_antisymm (ring_bound hq _) (by exact_mod_cast t)

/-- With a single missing first-layer incidence, some upper site
can be removed at the cost of at most one contact. -/
theorem leaf_of_one_loss (P Q : Patch) (hp : sep P) (hq : sep Q)
    (size : 2 ≤ P.card) (h : count P Q (1/3)+1 = 3*P.card) :
    ∃ y ∈ Q, (ringAt P y).card ≤ 1 := by
  have miss : ∃ x ∈ P, (ringAt Q x).card ≠ 3 := by
    by_contra! all
    linarith only [full_count P Q all,h]
  obtain ⟨x,hx,low⟩ := miss
  have two : (ringAt Q x).card ≤ 2 := by have := ring_bound hq x; omega
  let A := P.erase x
  have b : A.card + 1=P.card := card_erase_add_one hx
  have a := cross_left A Q hq
  have c : count A Q (1/3) + (ringAt Q x).card = count P Q (1/3) := erase_count hx
  have z : (A.card:ℝ)+1=P.card := by exact_mod_cast b
  have d : ((ringAt Q x).card:ℝ) ≤ 2 := by exact_mod_cast two
  have sat := all_full (P:=A) hq (by linarith only [z,c,a,d,h])
  let K := Q.filter fun y => (ringAt A y).card ≤ 1
  have e : 3 ≤ K.card := leaves A Q (sep_sub hp (erase_subset _ _)) hq (by omega) sat
  have no : ¬ K ⊆ ringAt Q x := fun s => by have := card_le_card s; omega
  obtain ⟨y,hy,ne⟩ := not_subset.mp no
  obtain ⟨u,v⟩ := mem_filter.mp hy
  have eq : ringAt A y = ringAt P y := by
    ext w
    simp only [ringAt,A,mem_filter,mem_erase]
    refine ⟨fun k => ⟨k.1.2,k.2⟩,fun k => ⟨⟨?_,k.1⟩,k.2⟩⟩
    intro j
    subst w
    exact ne (mem_filter.mpr ⟨u,(swap_sq _ _).trans k.2⟩)
  exact ⟨y,u,by rw [← eq]; exact v⟩

theorem one_loss_cost (P Q : Patch) (hp : sep P) (hq : sep Q)
    (size : 2 ≤ P.card) (h : count P Q (1/3)+1 = 3*P.card) :
    ∃ n : ℕ, 12*(Q.card-1) ≤ n^2+3 ∧ 3*P.card+n ≤ 3*Q.card+1 := by
  obtain ⟨y,hy,v⟩ := leaf_of_one_loss P Q hp hq size h
  obtain ⟨t,eq⟩ := count_nat (Q.erase y) P
  obtain ⟨_,n,_,l,_,_,_,_,u⟩ := losses _ P (sep_sub hq (erase_subset _ _)) hp eq
  have c := erase_count (Q := P) hy
  rw [count_symm Q,eq] at c
  have d : ((ringAt P y).card:ℝ) ≤ 1 := by exact_mod_cast v
  have w : 3*(P.card:ℝ) ≤ t+2 := by linarith only [d,c,h]
  have w' : 3*P.card ≤ t+2 := by exact_mod_cast w
  rw [card_erase_of_mem hy] at l u
  have := card_pos.mpr (show Q.Nonempty from ⟨y,hy⟩)
  exact ⟨n,l,by omega⟩

end PlanePair

namespace PlanePair
open Interface Finset
open scoped Classical

set_option maxHeartbeats 900000 in
lemma short_bad {p q r e m n : ℕ} (u : 12*p ≤ m^2+3)
    (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k)
    (w : 12*q ≤ n^2+3) (se : e+m ≤ 3*p)
    (a : r < 3*p) (b : r ≤ 3*q) (d : 2*r+n ≤ 3*p+3*q)
    (extra : r=3*q → 3*q+n+3 ≤ 3*p)
    (one : r+1=3*p → ∃ j : ℕ, 12*(q-1) ≤ j^2+3 ∧ 3*p+j ≤ 3*q+1)
    (s : 4 ≤ p) (t : 4 ≤ q)
    (gap : (q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2))
    (bad : m^2+3 < 12*p+3*(3*m-offset p q (e+r))^2) :
    10 ≤ p ∧ 6 ≤ q := by
  have huge : 10 ≤ p → 6 ≤ q := by
    intro pos
    have l : m ≤ 2*p-9 := by
      apply v
      have h : 2*p-9+9=2*p := by omega
      nlinarith
    omega
  suffices x : 10 ≤ p from ⟨x,huge x⟩
  by_contra! small
  have up : m ≤ 11 := v 11 (by omega)
  have nn : 7 ≤ n := by
    by_contra! h
    have := Nat.pow_le_pow_left (show n ≤ 6 by omega) 2
    omega
  let z := 3*m-offset p q (e+r)
  have l : 2 ≤ z := LayerComparison.low_gap p m _ u (by unfold offset; omega) bad
  have gap2 (h : z ≤ 2) : 12*p+9 > m^2 := by
    have j : z^2 ≤ 4 := by nlinarith
    change m^2+3 < 12*p+3*z^2 at bad
    omega
  have m11 : m=11 → z ≤ 2 → False := by
    intro h k
    have g := gap2 k
    rw [h] at g
    omega
  have m9 : m=9 → z ≤ 2 → 7 ≤ p := by
    intro h k
    have g := gap2 k
    rw [h] at g
    omega
  have odd : z ≠ 2 ∨ m%2=1 := by unfold z offset; omega

  have four : 7 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_left (show m ≤ 6 by omega) 2
    omega
  have cap (zz : z ≤ 2) : m=7 ∨ (m=9 ∧ 7 ≤ p) := by
    have ne : m ≠ 11 := fun h => m11 h zz
    have hi : m=9 → 7 ≤ p := fun h => m9 h zz
    clear one
    omega
  rcases gap with ⟨f,g⟩ | ⟨f,g⟩
  · clear one
    have zz : z ≤ 2 := by unfold z offset; omega
    have := cap zz
    unfold z offset at *
    omega
  have weak : q=p+3 → r+1=3*p → p ≤ 6 := by
    intro mid rx
    obtain ⟨j,hj,cj⟩ := one rx
    clear one
    have sj := Nat.pow_le_pow_left (show j ≤ 10 by omega) 2
    omega
  clear one
  have nm : m+1 ≤ n := by
    by_contra! low
    have ha : n^2 ≤ m^2 := Nat.pow_le_pow_left (by omega) _
    have h₁ := v 7
    have h₂ := v 8
    have h₃ := v 9
    have h₄ := v 10
    by_cases a₁ : p=4
    · have := Nat.pow_le_pow_left (show m ≤ 7 by omega) 2; omega
    by_cases a₂ : p=5
    · have := Nat.pow_le_pow_left (show m ≤ 8 by omega) 2; omega
    by_cases a₃ : p≤7
    · have := Nat.pow_le_pow_left (show m ≤ 9 by omega) 2; omega
    by_cases a₄ : p=8
    · have := Nat.pow_le_pow_left (show m ≤ 10 by omega) 2; omega
    have := Nat.pow_le_pow_left up 2
    omega
  have h := v 9
  have zz : z ≤ 2 := by unfold z offset; omega
  have nk : 9 ≤ n := by
    by_contra! h
    have := Nat.pow_le_pow_left (show n ≤ 8 by omega) 2
    omega
  have nl : 7 ≤ p → 11 ≤ n := by
    intro pp
    by_contra! hn
    have := Nat.pow_le_pow_left (show n ≤ 10 by omega) 2
    omega
  have := cap zz
  unfold z offset at *
  omega

end PlanePair

namespace PlanePair
open Interface Finset
open scoped Classical

/-- Below either cutoff the lattice realizes the true optimal score
for arbitrary layers. The bound does not require cross-layer separation. -/
theorem short_comparison (P Q : Patch) (hp : sep P) (hq : sep Q) (pa : 0 < P.card)
    (small : P.card ≤ 9 ∨ Q.card ≤ 5) :
    ∃ A B : Tile, A.card=P.card ∧ B.card=Q.card ∧
      count P P 1/2+count P Q (1/3) ≤ score A B := by
  obtain ⟨e,r,m,n,pp,pq,u,v,w,x,s,a,b,_,y,c,d⟩ := caps P Q hp hq
  by_cases full : r=3*P.card
  · exact saturated_comparison P Q hp hq pa (by rw [pq]; exact_mod_cast full)
  have ar : r < 3*P.card := by omega
  have pos : 3 ≤ m := by
    by_contra! l
    have : m^2 ≤ 4 := by nlinarith
    omega
  have eq : count P P 1/2+count P Q (1/3) = ((e+r:ℕ):ℝ) := by
    rw [pp,pq,Nat.cast_add]; ring
  rw [eq,two_tests _ _ _ m pa (by omega) (by omega) u v]
  refine ⟨by unfold roof; omega,Or.inl ?_⟩
  by_contra! bad
  have fail := lt_of_not_ge bad
  obtain ⟨size,big,gap⟩ := LayerComparison.sizes P.card Q.card e r m n pa u v w s a b y c d fail
  have extra (h : r=3*Q.card) : 3*Q.card+n+3 ≤ 3*P.card := by
    apply saturated Q P hq hp (by omega) _ x
    rw [count_symm,pq]
    exact_mod_cast h
  have one (h : r+1=3*P.card) :
      ∃ j : ℕ, 12*(Q.card-1) ≤ j^2+3 ∧ 3*P.card+j ≤ 3*Q.card+1 := by
    apply one_loss_cost P Q hp hq (by omega)
    rw [pq]
    exact_mod_cast h
  obtain ⟨hi,hj⟩ := short_bad u v w s ar b d extra one size big gap fail
  omega

end PlanePair

namespace Shell
/-- X is 2 f + 1 on the triangle side, 2 g − 1 on the support side. -/
def Fits (p k X : ℕ) : Prop := 12*p+3*(k-X)^2 ≤ k^2+3

def Safe (k X : ℕ) : Prop := 3 ≤ k ∧ 2*k+3 ≤ 3*X

lemma Safe.low {k X : ℕ} (a : Safe k X) : 3*(k-X)+3 ≤ k := by unfold Safe at a; omega

lemma Fits.increaseX {p k X Y : ℕ} (h : Fits p k X) (l : X ≤ Y) : Fits p k Y := by
  have := Nat.pow_le_pow_left (show k-Y ≤ k-X by omega) 2
  unfold Fits at *
  omega

lemma Fits.increase {p j k X : ℕ} (h : Fits p j X) (a : j ≤ k)
    (odd : X%2=1) (cap : 2*k ≤ 3*X+3) : Fits p k X := by
  unfold Fits at *
  by_cases e : k ≤ X
  · have := Nat.pow_le_pow_left a 2
    rw [Nat.sub_eq_zero_of_le e]
    omega
  by_cases close : 2*k ≤ 3*X
  · by_cases c : j ≤ X
    · have t := Nat.pow_le_pow_left (show j ≤ X by omega) 2
      have w : k-X+X=k := by omega
      nlinarith
    have z := Nat.sub_add_cancel (show X ≤ j by omega)
    have w := Nat.sub_add_cancel (show X ≤ k by omega)
    nlinarith [Nat.mul_le_mul_left (k-j) close]
  have w := Nat.sub_add_cancel (show X ≤ k by omega)
  have g : 24*p ≤ 3*X^2+6 := by
    by_cases c : j ≤ X
    · have t := Nat.pow_le_pow_left c 2
      omega
    have z := Nat.sub_add_cancel (show X ≤ j by omega)
    nlinarith [sq_nonneg ((2:ℤ)*j-3*X)]
  have b : 8*p+1 ≤ X^2 := by
    have l : X = 2*(X/2)+1 := by omega
    obtain ⟨m,hm⟩ : ∃ m : ℕ, X/2*(X/2+1) = 2*m := by
      have ev := Nat.even_mul_succ_self (X/2)
      obtain ⟨n,t⟩ := ev
      exact ⟨n,by omega⟩
    have e : X^2 = 8*m+1 := by nlinarith
    omega
  have r : 9*X^2+4*k^2 ≤ 12*X*k+9 := by
    nlinarith [Nat.pow_le_pow_left (show 2*k-3*X ≤ 3 by omega) 2,
      show 2*k-3*X+3*X=2*k by omega]
  nlinarith

end Shell

namespace Shell
open Finset

lemma single_fit {k X : ℕ} (s : Safe k X) : Fits 1 k X := by
  have u := s.low
  unfold Fits
  have a := Nat.pow_le_pow_left u 2
  nlinarith

lemma small_area {k p X : ℕ} (s : Safe k X) (a : p+3 ≤ k) : Fits p k X := by
  have u := s.low
  unfold Fits
  by_cases e : 9 ≤ k
  · have h := Nat.pow_le_pow_left u 2
    nlinarith
  have l : k-X ≤ 1 := by omega
  by_cases d : k-X=0
  · rw [d]; nlinarith [sq_nonneg ((k:ℤ)-6)]
  rw [show k-X=1 by omega]
  have b : k=6 ∨ k=7 ∨ k=8 := by omega
  rcases b with hv|hv|hv <;> rw [hv] <;> omega

lemma after_peel {p n b k j X Y : ℕ} (sp : Safe k X) (_sj : Safe j Y)
    (outside : b+3 ≤ k) (size : n+b=p)
    (shrink : j+6 ≤ k) (drop : Y+6 ≤ X)
    (odd : X%2=1) (h : Fits n j Y) : Fits p k X := by
  have tj : Fits n j (X-6) := h.increaseX (by omega)
  have tk : Fits n (k-6) (X-6) :=
    tj.increase (by omega) (by omega) (by unfold Safe at *; omega)
  have r : (k-6)-(X-6)=k-X := by omega
  unfold Fits at *
  rw [r] at tk
  have w : k-6+6=k := by omega
  nlinarith

lemma articulation {p n a b k X Y Z : ℕ} (pos : 0 < p) (l : Safe a Y) (m : Safe b Z)
    (sk : Safe k X) (odd : X%2=1) (hk : a+b ≤ k+3)
    (hx : Y+Z=X+3) (u : Fits p a Y) (v : Fits n b Z) :
    Fits (p+n-1) k X := by
  have e := l.low
  have f := m.low
  have t : a+b-3+3=a+b := by omega
  suffices w : Fits (p+n-1) (a+b-3) X from w.increase (by omega) odd (by unfold Safe at sk; omega)
  have d := Nat.pow_le_pow_left (show a+b-3-X ≤ (a-Y)+(b-Z) by omega) 2
  have c := Nat.mul_le_mul (show 3*(a-Y) ≤ a-3 by omega) (show 3*(b-Z) ≤ b-3 by omega)
  have cross : 3*((a-Y)*(b-Z))+3*a+3*b ≤ a*b+9 := by
    have rew : (a-3+3)*(b-3+3)=a*b := by
      rw [show a-3+3=a by omega,show b-3+3=b by omega]
    linarith only [c,rew,show a-3+3=a by omega,show b-3+3=b by omega,Nat.zero_le ((a-Y)*(b-Z))]
  unfold Fits at *
  linarith only [cross,u,v,t,congrArg (· ^ 2) t,d,show p+n-1+1=p+n by omega]

lemma components {p n a b k X Y Z : ℕ} (l : Safe a Y) (m : Safe b Z)
    (sk : Safe k X) (odd : X%2=1) (hk : a+b ≤ k)
    (hx : Y+Z ≤ X+1) (u : Fits p a Y) (v : Fits n b Z) :
    Fits (p+n) k X := by
  have e := l.low
  have f := m.low
  suffices w : Fits (p+n) (a+b) X from w.increase hk odd (by unfold Safe at sk; omega)
  have d := Nat.pow_le_pow_left (show a+b-X ≤ (a-Y)+(b-Z)+1 by omega) 2
  have c := Nat.mul_le_mul e f
  unfold Fits at *
  linarith only [u,v,c,d,Nat.zero_le (a-Y),Nat.zero_le (b-Z),Nat.zero_le ((a-Y)*(b-Z))]

end Shell

namespace Shell
open Interface Finset

/-- Projection to two triangle budgets at a common perimeter. -/
lemma crop_pair (p k f g : ℕ) (kg : k ≤ f+g) (g0 : 1 ≤ g)
    (u : Fits p k (2*f+1)) (v : Fits p k (2*g-1)) :
    ∃ i j : ℕ, i ≤ f ∧ j ≤ g ∧ i+j=k ∧ 6*p+i^2+j^2+3*i ≤ 4*i*j+3*j := by
  unfold Fits at *
  by_cases a : f < k/2
  · refine ⟨f,k-f,le_rfl,by omega,by omega,?_⟩
    rw [cap_left _ _ _ (by omega),show f+(k-f)=k by omega,
        show k-f-(f+1)=k-(2*f+1) by omega]
    exact u
  by_cases b : g < (k+1)/2
  · refine ⟨k-g,g,by omega,le_rfl,by omega,?_⟩
    rw [cap_right _ _ _ (by omega),show k-g+g=k by omega,
        show k-g+1-g=k-(2*g-1) by omega]
    exact v
  exact ⟨k/2,(k+1)/2,by omega,by omega,by omega,halves _ _ (by omega)⟩

theorem dominate {p k s e F R : ℕ} (hp : 0 < p)
    (k1 : k+e ≤ 3*p) (k2 : k+s ≤ 3*p) (fs : F+R=s) (flux : 2*F ≤ R) (small : R+1 ≤ 2*p)
    (u : Fits p k (2*(p-F)+1)) (v : Fits p k (2*(2*p-R)-1)) :
    ∃ A : Tile, A.card=p ∧ (max e s:ℕ) ≤ inside A ∧
      F ≤ (full A).card ∧ R+(cover A).card ≤ 3*p ∧
      (∀ q r : ℕ, r ≤ 3*p → r ≤ 3*q → r ≤ 2*q+F → r ≤ q+R →
        ∃ B : Tile, B.card=q ∧ (r:ℝ) ≤ bonds A B) := by
  obtain ⟨i,j,fi,gj,ij,w⟩ := crop_pair p k (p-F) (2*p-R) (by omega) (by omega) u v
  obtain ⟨a,b,ai,bj,t,h,c⟩ := tighten hp w
  obtain ⟨A,pa,x,y⟩ := shape t h c
  have ff : F ≤ (full A).card := by
    have l : 2*F ≤ R := by
      -- F counts degree-three anchors. Each contributes two to R.
      exact flux
    omega
  have gg : R+(cover A).card ≤ 3*p := by omega
  have l : max e s + (cover A).card ≤ 3*A.card+(full A).card := by omega
  have inside : ((max e s:ℕ):ℝ) ≤ Interface.inside A := by
    have ll : ((max e s:ℕ):ℝ)+(cover A).card ≤ 3*(A.card:ℝ)+(full A).card :=
      by exact_mod_cast l
    linarith only [ll,inside_budget A]
  refine ⟨A,pa,inside,ff,gg,?_⟩
  intro q r a b c d
  obtain ⟨B,pb,w⟩ := fill A q
  refine ⟨B,pb,w r (by exact_mod_cast b) ?_ ?_ ?_⟩
  · exact_mod_cast (show r ≤ 2*q+(full A).card by omega)
  · exact_mod_cast (show r+(cover A).card ≤ q+3*A.card by omega)
  · exact_mod_cast (show r ≤ 3*A.card by omega)

end Shell

namespace Shell

/-- Finite induction for a single row of the three area estimates.
The five constructors describe a point, a strip with empty core,
a nonempty peeling step, and splits with zero or one common vertex. -/
inductive Certified : ℕ → ℕ → ℕ → Prop where
 | one {k X : ℕ} (s : Safe k X) : Certified 1 k X
 | empty {p k X : ℕ} (s : Safe k X) (width : p+3 ≤ k) : Certified p k X
 | peel {n p b k j X Y : ℕ} (s : Safe k X) (t : Safe j Y) (odd : X%2=1)
     (bound : b+3 ≤ k) (total : n+b=p)
     (edges : j+6 ≤ k) (triangles : Y+6 ≤ X)
     (core : Certified n j Y) : Certified p k X
 | split {p n a b k X Y Z : ℕ} (pos : 0 < p)
     (l : Safe a Y) (m : Safe b Z) (s : Safe k X) (odd : X%2=1)
     (edge : a+b ≤ k) (size : Y+Z ≤ X+1) (left : Certified p a Y) (right : Certified n b Z) :
     Certified (p+n) k X
 | cut {p n a b k X Y Z : ℕ} (pos : 0 < p)
     (l : Safe a Y) (m : Safe b Z) (s : Safe k X) (odd : X%2=1)
     (edge : a+b ≤ k+3) (size : Y+Z=X+3) (left : Certified p a Y) (right : Certified n b Z) :
     Certified (p+n-1) k X

theorem Certified.area {p k X : ℕ} (c : Certified p k X) : Fits p k X := by
  induction c with
  | one s => exact single_fit s
  | empty s h => exact small_area s h
  | peel s t o b v e r _ ih => exact after_peel s t b v e r o ih
  | split _ l m s o e a _ _ ih jh => exact components l m s o e a ih jh
  | cut pos l m s o e a _ _ ih jh => exact articulation pos l m s o e a ih jh

open Interface

/-- Geometric input is explicit. K, F and R are the perimeter,
the number of full triangles and the sum of valences beyond one. -/
theorem from_cuts {p q k s e r F R : ℕ} (hp : 0 < p)
    (k1 : k+e ≤ 3*p) (k2 : k+s ≤ 3*p) (fs : F+R=s) (flux : 2*F ≤ R)
    (small : R+1 ≤ 2*p) (r1 : r ≤ 3*p) (r2 : r ≤ 3*q) (r3 : r ≤ 2*q+F) (r4 : r ≤ q+R)
    (u : Certified p k (2*(p-F)+1)) (v : Certified p k (2*(2*p-R)-1)) :
    ∃ A B : Tile, A.card=p ∧ B.card=q ∧ (e:ℝ) ≤ inside A ∧ (r:ℝ) ≤ bonds A B := by
  obtain ⟨A,a,h,_,_,step⟩ := dominate hp k1 k2 fs flux small u.area v.area
  obtain ⟨B,b,k⟩ := step q r r1 r2 r3 r4
  exact ⟨A,B,a,b,le_trans (by exact_mod_cast le_max_left e s) h,k⟩

end Shell

#print axioms Interface.shape
#print axioms Interface.two_tests
#print axioms PlanePair.separated_rays
#print axioms PlanePair.sharp_real
#print axioms PlanePair.saturated_comparison
#print axioms PlanePair.leaf_of_one_loss
#print axioms PlanePair.one_loss_cost
#print axioms PlanePair.short_comparison
#print axioms Shell.Fits.increase
#print axioms Shell.after_peel
#print axioms Shell.articulation
#print axioms Shell.components
#print axioms Shell.Certified.area
#print axioms Shell.dominate
#print axioms Shell.from_cuts
