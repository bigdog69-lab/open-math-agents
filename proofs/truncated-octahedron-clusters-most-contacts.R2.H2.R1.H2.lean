import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1

-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/reductions/truncated-octahedron-clusters-most-contacts.R2.lean
-- Credit: @drdedge for the parent interface and the paired layer score.

/-!
# Sharp lattice optimum for a single interface

Count filled triangles and occupied anchors, fit complementary bounds
to every row and then construct nearly hexagonal patches with the
prescribed losses. The inverse test uses a single integer quadratic
after checking the least perimeter. The proof includes achievability
and necessity, for every positive first size and every second size.
-/

namespace LayerOptimum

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
variable {A B X Y : Tile} {v t : Site}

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

lemma C_mono (h : A ⊆ X) (B : Tile) (v : Site) : C A B v ≤ C X B v := by
  rw [C_count,C_count]
  exact_mod_cast card_le_card (filter_subset_filter _ h)

@[simp] lemma mem_move (a : Site) (t : Site) (A : Tile) :
    a+t ∈ move A t ↔ a ∈ A := by simp [move]

@[simp] lemma card_move (A : Tile) (t : Site) : (move A t).card = A.card :=
  card_image_of_injective _ (add_left_injective t)

end
end Interface

namespace Interface
open Finset
noncomputable section
variable {A B X Y S : Tile} {v t : Site}

lemma bonds_mono (A : Tile) (h : B ⊆ Y) : bonds A B ≤ bonds A Y := by
  exact add_le_add (add_le_add (C_mono h _ _) (C_mono h _ _)) (C_mono h _ _)

lemma enlarge (B : Tile) (k : ℕ) (h : B.card ≤ k) :
    ∃ W : Tile, B ⊆ W ∧ W.card = k := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨B,Subset.rfl,rfl⟩
  | succ i _ ih =>
    obtain ⟨W,hw,hc⟩ := ih
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset W
    exact ⟨insert x W,hw.trans (subset_insert x W),by rw [card_insert_of_notMem hx,hc]⟩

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

end LayerOptimum

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1.H2 := by
  exact LayerOptimum.Interface.two_tests
