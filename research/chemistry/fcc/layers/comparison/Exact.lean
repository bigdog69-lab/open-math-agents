import Mathlib

-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/reductions/truncated-octahedron-clusters-most-contacts.R2.lean
-- Credit: @drdedge for the parent interface and the paired layer score.
-- Source: https://arxiv.org/abs/1605.00034
-- Credit: L. De Luca and G. Friesecke, Lemma 4.2, for the idea
-- of stripping a planar boundary in a crystallization proof.
-- Source: https://lefttoask.com/contribute/aa2ee6be321775a34c5f
-- Our written outline of the two-layer comparison.

/-!
# Separate comparison of the two contact counts

Associate two graphs to the first layer. U consists of unit pairs.
V consists of pairs that share a contact in the second layer.
Write F for the number of triple contacts and R for the sum of
second-layer degrees in excess of one. Then V has F+R edges.

The proof obtains three area inequalities. For the F bounds take
the exterior circuits of U and V separately. For the R bound use
their union. The circuit proof uses signed horizontal crossings,
potentials on directed edges and the sum of the turning angles.
The local charges at a boundary point account for either graph
and for centers supported by two or three neighbors. Cuts split
the two budgets additively. This yields the bounds by induction.

Clip a balanced pair of integer parameters to the two budgets.
The resulting triangular patch has at least as many internal edges
as either U or V. Fill anchors in order of decreasing valence to
also preserve or increase the number of cross-layer contacts.
The comparison preserves both cardinalities.
-/

/-!
This standalone version also establishes the equivalence of the
real and lattice optima. Theorems TwoGoals.exact_test and
TwoGoals.exact_total verify executable arithmetic decisions for the
two threshold problems. The final examples use kernel reduction.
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
def signed : Tile := {(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)}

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

namespace PlanePair
open Finset
open scoped Classical
noncomputable section

def ringAt (P : Patch) (y : Pt) := P.filter fun x => sq y x = 1/3

lemma count_in_ring (P : Patch) (y : Pt) :
    (∑ x ∈ P, if sq y x = 1/3 then (1:ℝ) else 0) = (ringAt P y).card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl

lemma all_rings (P Q : Patch) :
    (∑ y ∈ Q, ((ringAt P y).card:ℝ)) = count P Q (1/3) := by
  rw [count_symm]
  simp only [count,count_in_ring]

lemma count_nat (P Q : Patch) : ∃ r : ℕ, count P Q (1/3) = (r:ℝ) := by
  exact ⟨∑ y ∈ Q, (ringAt P y).card,by rw [Nat.cast_sum,all_rings]⟩

end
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

/-!
A direction is measured in units of 30 degrees, counterclockwise
from a generic horizontal ray. Directions to distinct neighbors
at the same site are distinct. No geometry is needed in this file.
-/
namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
def band (a : ℝ) : ℝ := bit (6 < a)
def line (a : ℝ) := a-6*band a
def cmp (a b : ℝ) : ℝ := bit (b < a) - bit (a < b)
def K (a b : ℝ) : ℝ := cmp a b + band b - band a

def arc (a b : ℝ) : ℝ := b-a+12*bit (b < a)
def sweep (a b : ℝ) : ℝ := band b-band a+2*bit (b<a)
def blank (a b c : ℝ) : Prop :=
  (a < b ∧ (c ≤ a ∨ b ≤ c)) ∨ (b < a ∧ b ≤ c ∧ c ≤ a)

@[simp] lemma bit_true {p : Prop} [Decidable p] (h : p) : bit p = 1 := if_pos h
@[simp] lemma bit_false {p : Prop} [Decidable p] (h : ¬p) : bit p = 0 := if_neg h

lemma K_swap (a b : ℝ) : K a b = -K b a := by unfold K cmp; ring
@[simp] lemma K_same (a : ℝ) : K a a = 0 := by unfold K cmp; ring
lemma K_hi {a b : ℝ} (l : 6 < a) (t : a < b) : K a b = -1 := by
  unfold K cmp band
  rw [bit_false (not_lt.mpr t.le),bit_true t,bit_true l,bit_true (l.trans t)]
  norm_num

lemma blank_charge {a b c : ℝ} (s : blank a b c) :
    K b c - K a c = bit (c=a)+bit (c=b)-sweep a b := by
  unfold K cmp sweep
  rcases s with ⟨l,u|v⟩|⟨l,u,v⟩
  · rcases lt_or_eq_of_le u with u|rfl
    · simp [bit,u,u.trans l,ne_of_lt u,ne_of_lt (u.trans l),
        not_lt.mpr u.le,not_lt.mpr (u.trans l).le,not_lt.mpr l.le]
    · simp [bit,l,ne_of_lt l,not_lt.mpr l.le];ring
  · rcases lt_or_eq_of_le v with v|rfl
    · simp [bit,v,l.trans v,(ne_of_lt v).symm,(ne_of_lt (l.trans v)).symm,
        not_lt.mpr v.le,not_lt.mpr (l.trans v).le,not_lt.mpr l.le]
    · simp [bit,l,(ne_of_lt l).symm,not_lt.mpr l.le];ring
  · rcases lt_or_eq_of_le u with u|rfl
    · rcases lt_or_eq_of_le v with v|rfl
      · simp [bit,l,u,v,(ne_of_lt u).symm,ne_of_lt v,not_lt.mpr u.le,not_lt.mpr v.le];ring
      · simp [bit,l,(ne_of_lt l).symm,not_lt.mpr l.le];ring
    · simp [bit,l,ne_of_lt l,not_lt.mpr l.le];ring

lemma blank_unique {a b c : ℝ} (s : blank a b c) (t : blank a c b) : b=c := by
  unfold blank at *
  rcases s with ⟨_,_|_⟩|⟨_,_,_⟩ <;> rcases t with ⟨_,_|_⟩|⟨_,_,_⟩ <;> linarith

lemma blank_prev {a b c : ℝ} (s : blank a b c) (t : blank c b a) : a=c := by
  unfold blank at *
  rcases s with ⟨_,_|_⟩|⟨_,_,_⟩ <;> rcases t with ⟨_,_|_⟩|⟨_,_,_⟩ <;> linarith

lemma width_law {a b : ℝ} (d : a ≠ b) :
    arc b a = line a-line b+6*(2-sweep a b) := by
  unfold arc line sweep
  rcases lt_or_gt_of_ne d with h|h
  · rw [bit_true h,bit_false (not_lt.mpr h.le)];ring
  · rw [bit_true h,bit_false (not_lt.mpr h.le)];ring

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

abbrev Graph := Pt → Pt → Prop
abbrev Bearing := Pt → Pt → ℝ

/-- A plane drawing with directions in units of thirty degrees.
The crossing identity is a signed comparison of two line segments
at the two ends of their common interval of heights. -/
structure Atlas (P : Patch) (G : Graph) (A : Bearing) where
  ends : ∀ {x y}, G x y → x ∈ P ∧ y ∈ P ∧ x ≠ y
  symm : ∀ {x y}, G x y → G y x
  rays : ∀ {x u v}, G x u → G x v → A x u = A x v → u=v
  along : ∀ {x y}, G x y → line (A x y) = line (A y x)
  top : Pt
  mem : top ∈ P
  upper : ∀ {x}, G top x → 6 < A top x
  T : Pt → Pt → Pt → ℝ
  high : ∀ {x y}, G x y → T top x y = 0
  last : ∀ {x y}, G x y → T y x y = 0
  first : ∀ {x y}, G x y → T x x y = 0
  cross : ∀ {u x c d}, G u x → G c d →
    T x c d - T u c d - T d u x + T c u x =
      bit (c=u) * K (A u x) (A u d) - bit (d=u) * K (A u x) (A u c) -
      bit (c=x) * K (A x u) (A x d) + bit (d=x) * K (A x u) (A x c)

/-- Biconnectivity expressed by preservation of locally constant functions. -/
structure Firm (P : Patch) (G : Graph) : Prop where
  conn : ∀ f : Pt → ℝ, (∀ c d, G c d → f c=f d) → ∀ x ∈ P, ∀ y ∈ P, f x=f y
  away : ∀ z ∈ P, ∀ f : Pt → ℝ, (∀ c d, G c d → c ≠ z → d ≠ z → f c=f d) →
    ∀ x ∈ P, ∀ y ∈ P, x ≠ z → y ≠ z → f x=f y
  two : ∀ x ∈ P, ∃ u v, G x u ∧ G x v ∧ u ≠ v

def nextGap (G : Graph) (A : Bearing) (u x v : Pt) : Prop :=
  G x u ∧ G x v ∧ u ≠ v ∧ ∀ z, G x z → blank (A x u) (A x v) (A x z)

variable {P : Patch} {G : Graph} {A : Bearing}

namespace Atlas
variable (D : Atlas P G A)
include D

lemma choose_next (h : Firm P G) {x u : Pt} (edge : G x u) :
    ∃ v, nextGap G A u x v := by
  have nb := h.two x (D.ends edge).1
  let B := P.filter fun z => G x z
  have mem (z : Pt) : z ∈ B ↔ G x z :=
    ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨(D.ends a).2.1,a⟩⟩
  by_cases up : ∃ z, G x z ∧ A x u < A x z
  · obtain ⟨a,ga,la⟩ := up
    obtain ⟨v,hv,best⟩ := exists_min_image (B.filter fun z => A x u < A x z) (A x)
      ⟨a,mem_filter.mpr ⟨(mem _).mpr ga,la⟩⟩
    obtain ⟨bv,l⟩ := mem_filter.mp hv
    refine ⟨v,edge,(mem _).mp bv,fun e => l.ne (congrArg (A x) e),?_⟩
    intro z gz
    refine Or.inl ⟨l,?_⟩
    rcases le_or_gt (A x z) (A x u) with e|e
    · exact Or.inl e
    · exact Or.inr (best z (mem_filter.mpr ⟨(mem _).mpr gz,e⟩))
  push Not at up
  obtain ⟨v,bv,best⟩ := exists_min_image B (A x) ⟨u,(mem _).mpr edge⟩
  have lo (z) (gz : G x z) := best z ((mem _).mpr gz)
  have l : A x v < A x u := by
    obtain ⟨a,b,ga,gb,n⟩ := nb
    by_contra! j
    have ea := D.rays ga edge (le_antisymm (up a ga) (j.trans (lo a ga)))
    have eb := D.rays gb edge (le_antisymm (up b gb) (j.trans (lo b gb)))
    exact n (ea.trans eb.symm)
  exact ⟨v,edge,(mem _).mp bv,fun e => l.ne (congrArg (A x) e.symm),
    fun z gz => Or.inr ⟨l,lo z gz,up z gz⟩⟩

lemma at_top (h : Firm P G) :
    ∃ w, G D.top w ∧ ∀ z, G D.top z → A D.top w ≤ A D.top z := by
  obtain ⟨u,_,a,_⟩ := h.two _ D.mem
  obtain ⟨w,hw,min⟩ := exists_min_image (P.filter (G D.top)) (A D.top)
    ⟨u,mem_filter.mpr ⟨(D.ends a).2.1,a⟩⟩
  exact ⟨w,(mem_filter.mp hw).2,fun z g => min z (mem_filter.mpr ⟨(D.ends g).2.1,g⟩)⟩

lemma top_back {u w} (gap : nextGap G A u D.top w)
    (low : ∀ z, G D.top z → A D.top w ≤ A D.top z) :
    A D.top w < A D.top u ∧ sweep (A D.top u) (A D.top w) = 2 := by
  have l : A D.top w < A D.top u :=
    lt_of_le_of_ne (low _ gap.1) (fun e => gap.2.2.1 (D.rays gap.1 gap.2.1 e.symm))
  refine ⟨l,?_⟩
  unfold sweep band
  rw [bit_true (D.upper gap.1),bit_true (D.upper gap.2.1),bit_true l]
  norm_num

end Atlas
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P : Patch} {G : Graph} {A : Bearing}

namespace Atlas
variable (D : Atlas P G A)

/-- A function on test edges, associated with the right side of a directed edge.
We compare two such functions up to the difference of a vertex potential. -/
def label (x a c d : Pt) : ℝ :=
  D.T x c d + bit (c=x)*(K (A x a) (A x d) - bit (d=a)) -
    bit (d=x)*(K (A x a) (A x c) - bit (c=a))

def near (u x v z : Pt) : ℝ :=
  D.T z u x + bit (z=x)*sweep (A x u) (A x v)

lemma mark (x a c d : Pt) :
    D.label x a c d =
    D.T x c d + bit (c=x)*K (A x a) (A x d) - bit (d=x)*K (A x a) (A x c)
    - bit (c=x)*bit (d=a) + bit (d=x)*bit (c=a) := by
  unfold label
  ring

include D in
lemma end_mark {u x v c d : Pt} (g : nextGap G A u x v) (edge : G c d) :
    bit (c=x)*K (A x v) (A x d) - bit (c=x)*K (A x u) (A x d) =
      bit (c=x)*(bit (d=u)+bit (d=v)-sweep (A x u) (A x v)) := by
  by_cases e : c=x
  · subst c
    have a : A x d = A x u ↔ d=u := ⟨D.rays edge g.1,congrArg _⟩
    have b : A x d = A x v ↔ d=v := ⟨D.rays edge g.2.1,congrArg _⟩
    have h := blank_charge (g.2.2.2 d edge)
    rw [← mul_sub,h]
    simp only [bit,a,b]
  rw [bit_false e]
  ring

lemma transport {u x v c d : Pt} (g : nextGap G A u x v) (edge : G c d) :
    D.label x v c d - D.label u x c d = D.near u x v d - D.near u x v c := by
  have a := D.end_mark g edge
  have b := D.end_mark g (D.symm edge)
  have h := D.cross (D.symm g.1) edge
  rw [mark,mark]
  unfold near
  linear_combination a - b + h

lemma label_self {x a} (g : G x a) : D.label x a x a = -1 := by
  have n := (D.ends g).2.2
  simp [label,bit,D.first g,n.symm]

def Flag (w x a : Pt) (f : Pt → ℝ) : Prop :=
  G x a ∧ f D.top=0 ∧ ∀ c d, G c d →
    D.label x a c d-D.label D.top w c d = f d-f c

def Visit (w x a : Pt) : Prop := ∃ f, D.Flag w x a f

lemma start {w} (g : G D.top w) : D.Visit w D.top w :=
  ⟨fun _ => 0,g,rfl,fun _ _ _ => by simp⟩

lemma shift_flag {w u x v f} (e : D.Flag w u x f) (g : nextGap G A u x v) :
    D.Flag w x v (fun z => f z+D.near u x v z-D.near u x v D.top) := by
  refine ⟨g.2.1,by dsimp; rw [e.2.1,zero_add,sub_self],?_⟩
  intro c d edge
  linarith only [e.2.2 c d edge,D.transport g edge]

lemma unique_value (h : Firm P G) {w x a f g} (u : D.Flag w x a f)
    (v : D.Flag w x a g) (z : Pt) (hz : z ∈ P) : f z=g z := by
  have t := h.conn (fun y => f y-g y) (by
    intro c d edge
    linarith only [u.2.2 c d edge,v.2.2 c d edge]) z hz D.top D.mem
  linarith only [t,u.2.1,v.2.1]

lemma unique_flag (h : Firm P G) {w x a b} (u : D.Visit w x a) (v : D.Visit w x b) :
    a=b := by
  obtain ⟨f,s⟩ := u
  obtain ⟨g,t⟩ := v
  obtain ⟨hx,ha,xa⟩ := D.ends s.1
  obtain ⟨_,hb,xb⟩ := D.ends t.1
  have eq := h.away x hx (fun y => f y-g y) (by
    intro c d edge nc nd
    have e : D.label x a c d = D.label x b c d := by simp [label,bit,nc,nd]
    linarith only [s.2.2 c d edge,t.2.2 c d edge,e]) a ha b hb xa.symm xb.symm
  by_contra ab
  have a₁ := s.2.2 x a s.1
  have a₂ := t.2.2 x a s.1
  have b₁ := s.2.2 x b t.1
  have b₂ := t.2.2 x b t.1
  simp only [label,bit,if_true,xa.symm,xb.symm,ab,Ne.symm ab,if_false,K_same] at a₁ a₂ b₁ b₂
  linarith only [eq,a₁,a₂,b₁,b₂,K_swap (A x a) (A x b)]

end Atlas
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

/-- The two neighbors delimiting the outer sector on a finite boundary. -/
structure Circuit (P : Patch) (G : Graph) (A : Bearing) where
  B : Patch
  sub : B ⊆ P
  pos : B.Nonempty
  prev : Pt → Pt
  step : Pt → Pt
  back : ∀ x ∈ B, prev x ∈ B
  next : ∀ x ∈ B, step x ∈ B
  right : ∀ x ∈ B, step (prev x)=x
  left : ∀ x ∈ B, prev (step x)=x
  gap : ∀ x ∈ B, nextGap G A (prev x) x (step x)

variable {P : Patch} {G : Graph} {A : Bearing}

namespace Circuit
variable (C : Circuit P G A)

def turn (x : Pt) := sweep (A x (C.prev x)) (A x (C.step x))
def width (x : Pt) := arc (A x (C.step x)) (A x (C.prev x))

lemma shift (f : Pt → ℝ) : ∑ x ∈ C.B, f (C.step x) = ∑ x ∈ C.B, f x :=
  sum_bij' (fun x _ => C.step x) (fun x _ => C.prev x) C.next C.back C.left C.right
    (fun _ _ => rfl)

lemma unshift (f : Pt → ℝ) : ∑ x ∈ C.B, f (C.prev x) = ∑ x ∈ C.B, f x :=
  sum_bij' (fun x _ => C.prev x) (fun x _ => C.step x) C.back C.next C.right C.left
    (fun _ _ => rfl)

lemma angles (D : Atlas P G A) (h : ∑ x ∈ C.B, C.turn x = C.B.card+2) :
    ∑ x ∈ C.B, C.width x = 6*C.B.card-12 := by
  have rev : ∑ x ∈ C.B, line (A x (C.prev x)) = ∑ x ∈ C.B, line (A x (C.step x)) := by
    rw [← C.shift (fun x => line (A x (C.prev x)))]
    apply sum_congr rfl
    intro x hx
    rw [C.left x hx]
    exact (D.along (C.gap x hx).2.1).symm
  have s : ∑ x ∈ C.B, C.width x =
      ∑ x ∈ C.B, (line (A x (C.prev x))-line (A x (C.step x))+6*(2-C.turn x)) := by
    apply sum_congr rfl
    intro x hx
    have g := C.gap x hx
    exact width_law (fun e => g.2.2.1 (D.rays g.1 g.2.1 e))
  rw [s,sum_add_distrib,sum_sub_distrib,rev,sub_self,zero_add,← mul_sum,sum_sub_distrib,
    h,sum_const,nsmul_eq_mul]
  ring

end Circuit

namespace Atlas
variable (D : Atlas P G A)

lemma assemble (h : Firm P G) {w} (g : G D.top w) :
    ∃ C : Circuit P G A, D.top ∈ C.B ∧ C.step D.top=w ∧
      ∃ f : Pt → Pt → ℝ, ∀ x ∈ C.B, D.Flag w x (C.step x) (f x) := by
  let B := P.filter fun x => ∃ a, D.Visit w x a
  have t : D.top ∈ B := mem_filter.mpr ⟨D.mem,w,D.start g⟩
  have pick (x) (hx : x ∈ B) : ∃ y f, D.Flag w x y f := (mem_filter.mp hx).2
  choose! step f ok using pick
  have flag (x) (hx : x ∈ B) : D.Visit w x (step x) := ⟨f x,ok x hx⟩
  have cont (x) (hx : x ∈ B) :
      step x ∈ B ∧ nextGap G A x (step x) (step (step x)) := by
    have e := ok x hx
    obtain ⟨y,l⟩ := D.choose_next h (D.symm e.1)
    have j : D.Visit w (step x) y := ⟨_,D.shift_flag e l⟩
    have u : step x ∈ B := mem_filter.mpr ⟨(D.ends e.1).2.1,y,j⟩
    exact ⟨u,by rw [D.unique_flag h (flag _ u) j]; exact l⟩
  have inj : Set.InjOn step B := by
    intro x hx y hy e
    have a := (cont _ hx).2
    have b := (cont _ hy).2
    rw [e] at a
    exact D.rays a.1 b.1 (blank_prev (a.2.2.2 y b.1) (b.2.2.2 x a.1))
  have img : B.image step = B := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr inj).symm.le
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (cont x hx).1
  have inv (y) (hy : y ∈ B) : ∃ x ∈ B, step x=y := mem_image.mp (img.symm ▸ hy)
  choose! prev back right using inv
  let C : Circuit P G A := ⟨B,filter_subset _ _,⟨_,t⟩,prev,step,back,
    fun x hx => (cont x hx).1,right,
    fun x hx => inj (back _ (cont x hx).1) hx (right _ (cont x hx).1),
    fun y hy => by
      have r := (cont _ (back y hy)).2
      rwa [right y hy] at r⟩
  exact ⟨C,t,D.unique_flag h (flag _ t) (D.start g),f,ok⟩

end Atlas
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P : Patch} {G : Graph} {A : Bearing}

namespace Atlas
variable (D : Atlas P G A)

lemma top_label {w x y z} (t : G D.top w)
    (low : ∀ a, G D.top a → A D.top w ≤ A D.top a)
    (cx : x = D.top → y=w) (cy : y = D.top → z=w)
    (e : G x y) (g : nextGap G A x y z) :
    D.label D.top w x y = bit (y=D.top)-bit (x=D.top) := by
  by_cases a : x=D.top
  · have b := cx a
    rw [a,b,D.label_self t,bit_true rfl,bit_false (D.ends t).2.2.symm]
    norm_num
  by_cases b : y=D.top
  · have r := cy b
    rw [b,r] at g
    have d := D.top_back g low
    have neq : x ≠ w := g.2.2.1
    rw [label,D.high e,bit_false a,bit_true b,bit_false neq,
      K_hi (D.upper t) d.1]
    ring
  rw [label,D.high e,bit_false a,bit_false b]
  ring

lemma count_turns (C : Circuit P G A) (h : Firm P G) {w : Pt} {f : Pt → Pt → ℝ}
    (top : D.top ∈ C.B) (first : C.step D.top=w) (t : G D.top w)
    (low : ∀ a, G D.top a → A D.top w ≤ A D.top a)
    (ok : ∀ x ∈ C.B, D.Flag w x (C.step x) (f x)) :
    ∑ x ∈ C.B, C.turn x=C.B.card+2 := by
  have shift (x) (hx : x ∈ C.B) :
      f (C.step x) (C.step x) = f x x-1 + C.turn (C.step x)
        - 3*bit (C.step x=D.top) + bit (x=D.top) := by
    have n := C.next x hx
    have g := C.gap _ n
    rw [C.left _ hx] at g
    have z := (ok x hx).1
    have u := D.top_label t low (fun e => by rw [e,first])
      (fun e => by rw [e,first]) z g
    have a := (ok x hx).2.2 _ _ z
    rw [D.label_self z,u] at a
    have b := D.unique_value h (ok _ n) (D.shift_flag (ok x hx) g)
      (C.step x) (C.sub n)
    have s : D.near x (C.step x) (C.step (C.step x)) D.top =
        2*bit (C.step x=D.top) := by
      rw [near,D.high z]
      by_cases e : C.step x=D.top
      · have j := g
        rw [e,first] at j
        rw [e,first,(D.top_back j low).2]
        simp [bit]
      · rw [bit_false e,bit_false (Ne.symm e)]
        ring
    rw [b,s,near,D.last z,bit_true rfl,Circuit.turn,C.left _ hx]
    linarith only [a]
  have sum := sum_congr rfl shift
  have one : ∑ x ∈ C.B, bit (x=D.top) = 1 := by
    simp only [bit,sum_ite_eq',if_pos top]
  rw [C.shift (fun x => f x x),sum_add_distrib,sum_sub_distrib,sum_add_distrib,
    sum_sub_distrib,sum_const,nsmul_eq_mul,C.shift C.turn,← mul_sum,
    C.shift (fun x => bit (x=D.top)),one] at sum
  linarith only [sum]

include D in
theorem boundary (h : Firm P G) :
    ∃ C : Circuit P G A, ∑ x ∈ C.B, C.width x=6*C.B.card-12 := by
  obtain ⟨w,top,low⟩ := D.at_top h
  obtain ⟨C,t,u,f,hf⟩ := D.assemble h top
  exact ⟨C,C.angles D (D.count_turns C h t u top low hf)⟩

end Atlas
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

/-- A rotation and positive rescaling, chosen so the heights are distinct. -/
def hor (t : ℝ) (x : Pt) := x.1-t*x.2
def ht (t : ℝ) (x : Pt) := x.2+t*x.1

lemma generic (P : Patch) : ∃ t : ℝ, Set.InjOn (ht t) P := by
  let bad := (P ×ˢ P).image (fun z => (z.2.2-z.1.2)/(z.1.1-z.2.1))
  obtain ⟨t,h⟩ : ∃ t : ℝ, t ∉ bad := by
    by_cases m : bad.Nonempty
    · obtain ⟨c,_,v⟩ := bad.exists_max_image (fun x => x) m
      exact ⟨c+1,fun k => by have z : c+1 ≤ c := v _ k; linarith⟩
    exact ⟨0,fun k => m ⟨0,k⟩⟩
  refine ⟨t,?_⟩
  intro p hp q hq e
  unfold ht at e
  by_cases a : p.1=q.1
  · rw [a] at e
    exact Prod.ext a (by linarith only [e])
  exfalso
  apply h
  exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,by
    change (q.2-p.2)/(p.1-q.1)=t
    rw [div_eq_iff (sub_ne_zero.mpr a)]
    linarith only [e]⟩

def mix (a b : Pt) (u : ℝ) : Pt :=
  ((1-u)*a.1+u*b.1,(1-u)*a.2+u*b.2)

lemma sq_mix (a b c : Pt) (u : ℝ) :
    sq (mix a b u) c=(1-u)*sq a c+u*sq b c-u*(1-u)*sq a b := by
  simp only [mix,PlanePair.sq];ring

lemma separate_mix {a b c : Pt} {u : ℝ} (h : 1 ≤ sq a c) (j : 1 ≤ sq b c)
    (d : sq a b ≤ 4/3) (l : 0 ≤ u) (r : u ≤ 1) : 2/3 ≤ sq (mix a b u) c := by
  rw [sq_mix]
  have a' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr r)
  have b' := mul_le_mul_of_nonneg_left j l
  have c' := mul_le_mul_of_nonneg_left d (mul_nonneg l (sub_nonneg.mpr r))
  linarith only [a',b',c',sq_nonneg (2*u-1)]

lemma skew {a b c d : Pt} {u v : ℝ} (ac : 1 ≤ sq a c) (bc : 1 ≤ sq b c)
    (ad : 1 ≤ sq a d) (bd : 1 ≤ sq b d) (ab : sq a b ≤ 4/3) (cd : sq c d ≤ 4/3)
    (l : 0 ≤ u) (r : u ≤ 1) (s : 0 ≤ v) (t : v ≤ 1) :
    mix a b u ≠ mix c d v := by
  have e := separate_mix ac bc ab l r
  have f := separate_mix ad bd ab l r
  rw [swap_sq] at e f
  have x := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr t)
  have y := mul_le_mul_of_nonneg_left f s
  have z := mul_le_mul_of_nonneg_left cd (mul_nonneg s (sub_nonneg.mpr t))
  have k : 1/3 ≤ sq (mix c d v) (mix a b u) := by
    rw [sq_mix];linarith only [x,y,z,sq_nonneg (2*v-1)]
  intro h
  rw [h,sq_refl] at k
  norm_num at k

def depth (t : ℝ) (a b : Pt) (h : ℝ) := (h-ht t a)/(ht t b-ht t a)
def wall (t : ℝ) (a b : Pt) (h : ℝ) :=
  hor t a+depth t a b h*(hor t b-hor t a)

lemma mix_ht {t : ℝ} {a b : Pt} (ne : ht t a ≠ ht t b) (h : ℝ) :
    ht t (mix a b (depth t a b h))=h := by
  have e : depth t a b h*(ht t b-ht t a)=h-ht t a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ne))
  simp only [ht,mix] at *
  linarith only [e]

lemma mix_hor (t : ℝ) (a b : Pt) (h : ℝ) :
    hor t (mix a b (depth t a b h))=wall t a b h := by
  simp only [hor,mix,wall]
  ring

lemma same_cart {t : ℝ} {a b : Pt} (l : ht t a=ht t b) (m : hor t a=hor t b) : a=b := by
  have w : (1:ℝ)+t^2 ≠ 0 := by positivity
  unfold ht at l
  unfold hor at m
  refine Prod.ext (mul_left_cancel₀ w ?_) (mul_left_cancel₀ w ?_)
  · linear_combination m+t*l
  · linear_combination l-t*m

lemma depth_closed {t h : ℝ} {a b : Pt} (ne : ht t a ≠ ht t b)
    (h1 : h ∈ Set.uIcc (ht t a) (ht t b)) :
    0 ≤ depth t a b h ∧ depth t a b h ≤ 1 := by
  unfold depth
  rcases lt_or_gt_of_ne ne with l|l
  · rw [Set.uIcc_of_le l.le] at h1
    exact ⟨div_nonneg (sub_nonneg.mpr h1.1) (by linarith),
      (div_le_iff₀ (by linarith : 0 < ht t b-ht t a)).mpr (by linarith only [h1.2])⟩
  rw [Set.uIcc_of_ge l.le] at h1
  exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h1.2) (by linarith),
    (div_le_iff_of_neg (by linarith : ht t b-ht t a < 0)).mpr (by linarith only [h1.1])⟩

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def sig (r : ℝ) := cmp r 0

lemma sig_pos {a : ℝ} (h : 0 < a) : sig a = 1 := by
  unfold sig cmp
  rw [bit_true h,bit_false (not_lt.mpr h.le), sub_zero]
lemma sig_neg {a : ℝ} (h : a < 0) : sig a = -1 := by
  unfold sig cmp
  rw [bit_true h,bit_false (not_lt.mpr h.le), zero_sub]
lemma sig_opp (a : ℝ) : sig (-a) = -sig a := by
  unfold sig cmp
  simp only [neg_pos,neg_neg_iff_pos]
  ring
lemma sig_mul_right {b : ℝ} (h : 0 < b) (a : ℝ) : sig (a*b) = sig a := by
  unfold sig cmp
  have m : a*b < 0 ↔ a < 0 := by simpa only [zero_mul] using (mul_lt_mul_iff_of_pos_right h : a*b < 0*b ↔ a < 0)
  simp only [mul_pos_iff_of_pos_right h,m]

lemma sig_Icc {f : ℝ → ℝ} {u v : ℝ} (c : Continuous f)
    (h : ∀ x ∈ Set.uIcc u v, f x ≠ 0) : sig (f u) = sig (f v) := by
  have avoid : 0 ∉ Set.uIcc (f u) (f v) := by
    intro e
    obtain ⟨x,hx,ex⟩ := intermediate_value_uIcc c.continuousOn e
    exact h x hx ex
  rcases lt_or_gt_of_ne (h u Set.left_mem_uIcc) with hu|hu <;>
    rcases lt_or_gt_of_ne (h v Set.right_mem_uIcc) with hv|hv
  · rw [sig_neg hu,sig_neg hv]
  · exact (avoid (by rw [Set.uIcc_of_le (hu.trans hv).le];exact ⟨hu.le,hv.le⟩)).elim
  · exact (avoid (by rw [Set.uIcc_of_ge (hv.trans hu).le];exact ⟨hv.le,hu.le⟩)).elim
  · rw [sig_pos hu,sig_pos hv]

lemma wall_cont (t : ℝ) (a b : Pt) : Continuous (wall t a b) :=
  continuous_const.add (((continuous_id'.sub continuous_const).div_const _).mul continuous_const)

/-- The two horizontal coordinates stay in the same order throughout
the interval on which both segments are defined. -/
lemma same_order {t : ℝ} {a b c d : Pt} (h1 : ht t a ≠ ht t b) (h2 : ht t c ≠ ht t d)
    (ac : 1 ≤ sq a c) (bc : 1 ≤ sq b c) (ad : 1 ≤ sq a d) (bd : 1 ≤ sq b d)
    (ab : sq a b ≤ 4/3) (cd : sq c d ≤ 4/3) :
    ∃ s, ∀ h ∈ Set.uIcc (ht t a) (ht t b), h ∈ Set.uIcc (ht t c) (ht t d) →
    sig (wall t c d h-wall t a b h) = s := by
  by_cases m : ∃ h, h ∈ Set.uIcc (ht t a) (ht t b) ∧ h ∈ Set.uIcc (ht t c) (ht t d)
  · obtain ⟨h,ha,hc⟩ := m
    refine ⟨sig (wall t c d h-wall t a b h),fun r ra rc =>
      sig_Icc ((wall_cont t c d).sub (wall_cont t a b)) ?_⟩
    intro x hx e
    obtain ⟨u,v⟩ := depth_closed h1 (Set.uIcc_subset_uIcc ra ha hx)
    obtain ⟨w,y⟩ := depth_closed h2 (Set.uIcc_subset_uIcc rc hc hx)
    apply skew ac bc ad bd ab cd u v w y
    apply same_cart (t:=t)
    · rw [mix_ht h1,mix_ht h2]
    · rw [mix_hor,mix_hor]
      exact (sub_eq_zero.mp e).symm
  exact ⟨0,fun h a b => (m ⟨h,a,b⟩).elim⟩

def orient (t : ℝ) (x a b : Pt) := (hor t a - hor t x)*(ht t b - ht t x) -
  (ht t a - ht t x)*(hor t b - hor t x)
def cut (t : ℝ) (x a b : Pt) := if
    (ht t a < ht t x ∧ ht t x < ht t b) ∨ (ht t b < ht t x ∧ ht t x < ht t a)
  then sig (orient t x a b) else 0

@[simp] lemma cut_first (t : ℝ) (a b : Pt) : cut t a a b = 0 := by simp [cut]
@[simp] lemma cut_last (t : ℝ) (a b : Pt) : cut t b a b = 0 := by simp [cut]
lemma orient_swap (t : ℝ) (x a b : Pt) : orient t x a b = -orient t x b a := by
  unfold orient;ring
lemma cut_reverse (t : ℝ) (x a b : Pt) : cut t x a b = -cut t x b a := by
  unfold cut
  rw [orient_swap t x a b,sig_opp]
  split <;> split <;> (first | rfl | exact (neg_zero).symm | tauto)
lemma orient_by_wall {t : ℝ} {a b : Pt} (ne : ht t a ≠ ht t b) (x : Pt) :
    orient t x a b = (wall t a b (ht t x)-hor t x)*(ht t b-ht t a) := by
  have e : depth t a b (ht t x)*(ht t b-ht t a)=ht t x-ht t a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ne))
  unfold orient wall
  linear_combination (hor t a - hor t b)*e
lemma cut_eq {t s : ℝ} {a b x : Pt} (h : ht t a ≠ ht t b)
    (u : ht t a ≠ ht t x) (v : ht t b ≠ ht t x)
    (k : ht t x ∈ Set.uIcc (ht t a) (ht t b) → sig (wall t a b (ht t x)-hor t x) = s) :
    cut t x a b = (bit (ht t a < ht t x)-bit (ht t b < ht t x))*s := by
  unfold cut
  rcases lt_or_gt_of_ne u with r|r <;> rcases lt_or_gt_of_ne v with l|l
  · rw [if_neg (by grind),bit_true r,bit_true l,sub_self,zero_mul]
  · have w := r.trans l
    rw [if_pos (Or.inl ⟨r,l⟩),bit_true r,bit_false (not_lt.mpr l.le),
      sub_zero,one_mul,orient_by_wall h,sig_mul_right (sub_pos.mpr w)]
    exact k (by rw [Set.uIcc_of_le w.le];exact ⟨r.le,l.le⟩)
  · have w := l.trans r
    rw [if_pos (Or.inr ⟨l,r⟩),bit_false (not_lt.mpr r.le),bit_true l,zero_sub,neg_one_mul,
      orient_by_wall h,← neg_sub (ht t a) (ht t b),mul_neg,sig_opp,
      sig_mul_right (sub_pos.mpr w)]
    exact congrArg Neg.neg (k (by rw [Set.uIcc_of_ge w.le];exact ⟨l.le,r.le⟩))
  · rw [if_neg (by grind),bit_false (not_lt.mpr r.le),bit_false (not_lt.mpr l.le),sub_self,zero_mul]

lemma wall_first (t : ℝ) (a b : Pt) : wall t a b (ht t a)=hor t a := by simp [wall,depth]
lemma wall_last {t : ℝ} {a b : Pt} (ne : ht t a ≠ ht t b) :
    wall t a b (ht t b)=hor t b := by
  unfold wall depth
  rw [div_self (sub_ne_zero.mpr ne.symm)];ring
lemma bit_order {a b : ℝ} (h : a ≠ b) : bit (a<b) + bit (b<a) = 1 := by
  rcases lt_or_gt_of_ne h with l|l <;> rw [bit_true l,bit_false (not_lt.mpr l.le)] <;> ring

lemma cross_away {t : ℝ} {a b c d : Pt} (h1 : ht t a ≠ ht t b) (h2 : ht t c ≠ ht t d)
    (u : ht t a ≠ ht t c) (v : ht t a ≠ ht t d) (w : ht t b ≠ ht t c) (z : ht t b ≠ ht t d)
    (ac : 1 ≤ sq a c) (bc : 1 ≤ sq b c) (ad : 1 ≤ sq a d) (bd : 1 ≤ sq b d)
    (ab : sq a b ≤ 4/3) (cd : sq c d ≤ 4/3) :
    cut t b c d - cut t a c d - cut t d a b + cut t c a b = 0 := by
  obtain ⟨s,hs⟩ := same_order h1 h2 ac bc ad bd ab cd
  have h3 := cut_eq (s:=s) h2 w.symm z.symm (fun k => by
    simpa only [wall_last h1] using hs _ Set.right_mem_uIcc k)
  have h4 := cut_eq (s:=s) h2 u.symm v.symm (fun k => by
    simpa only [wall_first] using hs _ Set.left_mem_uIcc k)
  have h5 := cut_eq (s:=-s) h1 v z (fun k => by
    rw [← neg_sub,sig_opp]
    simpa only [wall_last h2] using congrArg Neg.neg (hs _ k Set.right_mem_uIcc))
  have h6 := cut_eq (s:=-s) h1 u w (fun k => by
    rw [← neg_sub,sig_opp]
    simpa only [wall_first] using congrArg Neg.neg (hs _ k Set.left_mem_uIcc))
  rw [h3,h4,h5,h6]
  linear_combination s * bit_order w - s * bit_order z - s * bit_order u + s * bit_order v

end
end RimWalk

namespace RimWalk
open PlanePair Finset Real
open scoped Classical
noncomputable section

def tick : ℝ := π/6
lemma pos_tick : 0 < tick := by unfold tick; positivity
lemma six_tick : 6*tick=π := by unfold tick;ring
lemma dozen_tick : 12*tick=2*π := by unfold tick;ring
def vec (t : ℝ) (x y : Pt) : ℂ := ⟨hor t y-hor t x,ht t y-ht t x⟩
def theta (z : ℂ) := if 0 ≤ z.im then z.arg else z.arg+2*π
def ang (t : ℝ) (x y : Pt) := theta (vec t x y)/tick

lemma ang_tick (t : ℝ) (x y : Pt) : ang t x y * tick = theta (vec t x y) :=
  div_mul_cancel₀ _ pos_tick.ne'
lemma vec_flip (t : ℝ) (x y : Pt) : vec t y x = -vec t x y := by
  apply Complex.ext <;> simp [vec]
lemma vec_ne {t : ℝ} {x y : Pt} (h : ht t x ≠ ht t y) : vec t x y ≠ 0 := by
  intro e
  exact h.symm (sub_eq_zero.mp (show ht t y - ht t x = 0 from congrArg Complex.im e))

lemma ang_up {t : ℝ} {x y : Pt} (h : ht t x < ht t y) :
    0 < ang t x y ∧ ang t x y < 6 := by
  have m : 0 < (vec t x y).im := sub_pos.mpr h
  have l := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr m.le)
    (fun e => m.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  have r := lt_of_le_of_ne (Complex.arg_le_pi (vec t x y))
    (fun e => m.ne' (Complex.arg_eq_pi_iff.mp e).2)
  unfold ang theta
  rw [if_pos m.le]
  exact ⟨div_pos l pos_tick,(div_lt_iff₀ pos_tick).mpr (by rwa [six_tick])⟩

lemma ang_flip {t : ℝ} {x y : Pt} (h : ht t x < ht t y) :
    ang t y x = ang t x y + 6 := by
  have m : 0 < (vec t x y).im := sub_pos.mpr h
  have k : (vec t y x).im < 0 := sub_neg.mpr h
  apply mul_right_cancel₀ pos_tick.ne'
  rw [add_mul,ang_tick,ang_tick,six_tick]
  unfold theta
  rw [if_pos m.le,if_neg (not_le.mpr k),vec_flip t x y,
    Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inl m)]
  ring

lemma ang_down {t : ℝ} {x y : Pt} (h : ht t y < ht t x) :
    6 < ang t x y ∧ ang t x y < 12 := by
  obtain ⟨a,b⟩ := ang_up h
  rw [ang_flip h]
  constructor <;> linarith

lemma ang_line_up {t : ℝ} {x y : Pt} (h : ht t x < ht t y) :
    line (ang t x y) = line (ang t y x) := by
  unfold line band
  rw [bit_true (ang_down h).1,bit_false (not_lt.mpr (ang_up h).2.le),ang_flip h]
  ring
lemma ang_line {t : ℝ} {x y : Pt} (h : ht t x ≠ ht t y) :
    line (ang t x y) = line (ang t y x) := by
  rcases lt_or_gt_of_ne h with u|u
  · exact ang_line_up u
  · exact (ang_line_up u).symm

def Range (a : ℝ) := 0 < a ∧ a < 12
lemma ang_range {t : ℝ} {x y : Pt} (h : ht t x ≠ ht t y) : Range (ang t x y) := by
  rcases lt_or_gt_of_ne h with u|u
  · obtain ⟨l,r⟩ := ang_up u
    exact ⟨l,by linarith⟩
  obtain ⟨l,r⟩ := ang_down u
  exact ⟨by linarith,r⟩

lemma ang_cos {t : ℝ} {x y : Pt} (h : ht t x ≠ ht t y) :
    cos (ang t x y * tick) = (hor t y - hor t x) / ‖vec t x y‖ := by
  rw [ang_tick]
  unfold theta
  split
  · exact Complex.cos_arg (vec_ne h)
  · rw [cos_add_two_pi];exact Complex.cos_arg (vec_ne h)

lemma ang_sin (t : ℝ) (x y : Pt) :
    sin (ang t x y * tick) = (ht t y - ht t x) / ‖vec t x y‖ := by
  rw [ang_tick]
  unfold theta
  split
  · exact Complex.sin_arg _
  · rw [sin_add_two_pi];exact Complex.sin_arg _

lemma sine_rule {t : ℝ} {x a b : Pt} (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b) :
    sin ((ang t x a - ang t x b) * tick) =
      orient t x b a / (‖vec t x a‖ * ‖vec t x b‖) := by
  rw [sub_mul,sin_sub,ang_sin,ang_sin,ang_cos ha,ang_cos hb,div_mul_div_comm,div_mul_div_comm,
    ← sub_div]
  unfold orient
  ring

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

lemma sig_of_sin {u v : ℝ} (l : u-v < 6) (r : v-u < 6) :
    sig (Real.sin ((u-v)*tick)) = cmp u v := by
  rcases lt_trichotomy u v with h|e|h
  · rw [sig_neg (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_neg_of_pos (sub_neg.mpr h)
      pos_tick) (by rw [← six_tick,← neg_mul];exact mul_lt_mul_of_pos_right (by linarith) pos_tick))]
    unfold cmp
    rw [bit_true h,bit_false (not_lt.mpr h.le),zero_sub]
  · rw [e,sub_self,zero_mul,Real.sin_zero]
    unfold sig cmp
    rw [sub_self,sub_self]
  · rw [sig_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr h) pos_tick)
      (by rw [← six_tick];exact mul_lt_mul_of_pos_right l pos_tick))]
    unfold cmp
    rw [bit_true h,bit_false (not_lt.mpr h.le),sub_zero]

lemma orient_K {t : ℝ} {x a b : Pt} (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (l : ang t x a - ang t x b < 6) (r : ang t x b - ang t x a < 6)
    (k : band (ang t x a) = band (ang t x b)) :
    sig (orient t x b a) = K (ang t x a) (ang t x b) := by
  have p : 0 < ‖vec t x a‖ * ‖vec t x b‖ :=
    mul_pos (norm_pos_iff.mpr (vec_ne ha)) (norm_pos_iff.mpr (vec_ne hb))
  have h := sig_of_sin l r
  rw [sine_rule ha hb,div_eq_mul_inv,sig_mul_right (inv_pos.mpr p)] at h
  unfold K
  rw [k,h,add_sub_cancel_right]

lemma orient_turn (t : ℝ) (x a b : Pt) : orient t a x b = orient t x b a := by
  unfold orient;ring

lemma cross_at {t : ℝ} {x a b : Pt} (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (d : ht t a ≠ ht t b) :
    cut t a x b - cut t b x a = K (ang t x a) (ang t x b) := by
  have h (s : sig (orient t x b a) = K (ang t x a) (ang t x b))
      (g : (ht t x < ht t a ∧ ht t x < ht t b) ∨ (ht t a < ht t x ∧ ht t b < ht t x)) :
      cut t a x b - cut t b x a = K (ang t x a) (ang t x b) := by
    unfold cut
    rw [orient_turn t x a b,orient_turn t x b a,orient_swap t x a b,sig_opp,s]
    split
    · rw [if_neg (by grind),sub_zero]
    rw [if_pos (by grind),zero_sub,neg_neg]
  rcases lt_or_gt_of_ne ha with p|p <;> rcases lt_or_gt_of_ne hb with q|q
  · obtain ⟨u,v⟩ := ang_up p
    obtain ⟨w,z⟩ := ang_up q
    apply h _ (Or.inl ⟨p,q⟩)
    exact orient_K ha hb (by linarith) (by linarith) (by
      unfold band; rw [bit_false (not_lt.mpr v.le),bit_false (not_lt.mpr z.le)])
  · have v := (ang_up p).2
    have w := (ang_down q).1
    unfold cut K cmp band
    rw [if_neg (by grind),if_neg (by grind),bit_true (v.trans w),bit_false (not_lt.mpr
      (v.trans w).le),bit_false (not_lt.mpr v.le),bit_true w]
    norm_num
  · have v := (ang_down p).1
    have w := (ang_up q).2
    unfold cut K cmp band
    rw [if_neg (by grind),if_neg (by grind),bit_true (w.trans v),bit_false (not_lt.mpr
      (w.trans v).le),bit_true v,bit_false (not_lt.mpr w.le)]
    norm_num
  · obtain ⟨u,v⟩ := ang_down p
    obtain ⟨w,z⟩ := ang_down q
    apply h _ (Or.inr ⟨p,q⟩)
    exact orient_K ha hb (by linarith) (by linarith) (by
      unfold band; rw [bit_true u,bit_true w])

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {t : ℝ} {P : Patch} {G : Graph}

structure Drawing (P : Patch) (G : Graph) : Prop where
  separated : sep P
  symm : ∀ {x y}, G x y → G y x
  ends : ∀ {x y}, G x y → x ∈ P ∧ y ∈ P ∧ x ≠ y
  short : ∀ {x y}, G x y → sq x y ≤ 4/3

lemma diff_ht (hi : Set.InjOn (ht t) P) {x y : Pt} (hx : x ∈ P) (hy : y ∈ P) (n : x ≠ y) :
    ht t x ≠ ht t y := fun eq => n (hi hx hy eq)

namespace Drawing
variable (D : Drawing P G)
include D

lemma hne (hi : Set.InjOn (ht t) P) {x y : Pt} (g : G x y) : ht t x ≠ ht t y :=
  diff_ht hi (D.ends g).1 (D.ends g).2.1 (D.ends g).2.2

lemma cross (hi : Set.InjOn (ht t) P) {a b c d : Pt} (g : G a b) (j : G c d) :
    cut t b c d - cut t a c d - cut t d a b + cut t c a b =
      bit (c=a) * K (ang t a b) (ang t a d) - bit (d=a) * K (ang t a b) (ang t a c) -
      bit (c=b) * K (ang t b a) (ang t b d) + bit (d=b) * K (ang t b a) (ang t b c) := by
  obtain ⟨ha,hb,h⟩ := D.ends g
  obtain ⟨hc,hd,k⟩ := D.ends j
  have u := D.hne hi g
  have v := D.hne hi j
  by_cases ca : c=a
  · subst c
    by_cases db : d=b
    · subst d;simp [h,h.symm]
    simp [bit,k.symm,h,db]
    exact cross_at u v (diff_ht hi hb hd (Ne.symm db))
  by_cases da : d=a
  · subst d
    by_cases cb : c=b
    · subst c;simp [h,h.symm]
    simp [bit,ca,cb,h]
    rw [cut_reverse t b c a]
    linarith only [cross_at u v.symm (diff_ht hi hb hc (Ne.symm cb))]
  by_cases cb : c=b
  · subst c
    simp [bit,ca,da,k.symm]
    rw [cut_reverse t d a b]
    linarith only [cross_at u.symm v (diff_ht hi ha hd (Ne.symm da))]
  by_cases db : d=b
  · subst d
    simp [bit,ca,da,cb]
    rw [cut_reverse t a c b,cut_reverse t c a b]
    linarith only [cross_at u.symm v.symm (diff_ht hi ha hc (Ne.symm ca))]
  rw [bit_false ca,bit_false da,bit_false cb,bit_false db,zero_mul,zero_mul,zero_mul,zero_mul,
    sub_self,sub_zero,add_zero]
  exact cross_away u v (diff_ht hi ha hc (Ne.symm ca)) (diff_ht hi ha hd (Ne.symm da))
    (diff_ht hi hb hc (Ne.symm cb)) (diff_ht hi hb hd (Ne.symm db))
    (D.separated _ ha _ hc (Ne.symm ca)) (D.separated _ hb _ hc (Ne.symm cb))
    (D.separated _ ha _ hd (Ne.symm da)) (D.separated _ hb _ hd (Ne.symm db)) (D.short g) (D.short j)

lemma atlas (ne : P.Nonempty) (hi : Set.InjOn (ht t) P)
    (rays : ∀ {x u v}, G x u → G x v → ang t x u = ang t x v → u=v) :
    Nonempty (Atlas P G (ang t)) := by
  obtain ⟨p,hp,m⟩ := P.exists_max_image (ht t) ne
  refine ⟨⟨D.ends,D.symm,rays,fun g => ang_line (D.hne hi g),p,hp,?_,cut t,?_,
    fun _ => cut_last _ _ _,fun _ => cut_first _ _ _,fun g j => D.cross hi g j⟩⟩
  · intro x g
    exact (ang_down (lt_of_le_of_ne (m _ (D.ends g).2.1) (D.hne hi g).symm)).1
  · intro x y g
    have u := m _ (D.ends g).1
    have v := m _ (D.ends g).2.1
    unfold cut
    exact if_neg (by grind)

end Drawing
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def cosd (a b : ℝ) := Real.cos ((a-b)*tick)
lemma cosd_comm (a b : ℝ) : cosd a b = cosd b a := by
  unfold cosd
  rw [← neg_sub b a,neg_mul,Real.cos_neg]
lemma cosd_refl (a : ℝ) : cosd a a = 1 := by simp [cosd]
lemma cosd_add (a b c : ℝ) : cosd (c+a) (c+b) = cosd a b := by
  unfold cosd;rw [add_sub_add_left_eq_sub]
lemma cosd_next (a b : ℝ) : cosd (a+12) b = cosd a b := by
  unfold cosd
  rw [show (a+12-b)*tick=(a-b)*tick+2*Real.pi by rw [← dozen_tick];ring,Real.cos_add_two_pi]
lemma cosd_prev (a b : ℝ) : cosd (a-12) b = cosd a b := by
  unfold cosd
  rw [show (a-12-b)*tick=(a-b)*tick-2*Real.pi by rw [← dozen_tick];ring,Real.cos_sub_two_pi]

def rad (x a : Pt) := Real.sqrt (sq x a)
lemma rad_nonneg (x a : Pt) : 0 ≤ rad x a := Real.sqrt_nonneg _
lemma rad_sq (x a : Pt) : rad x a ^ 2 = sq x a :=
  Real.sq_sqrt (by unfold PlanePair.sq; positivity)
lemma rad_one {x a : Pt} (k : sq x a = 1) : rad x a = 1 := by simp [rad,k]
lemma rad_le {x a : Pt} (k : 1 ≤ sq x a) : 1 ≤ rad x a := by
  nlinarith only [rad_sq x a,rad_nonneg x a,k]
lemma rad_pos {x a : Pt} (k : 0 < sq x a) : 0 < rad x a := Real.sqrt_pos.mpr k

lemma norm_vec (t : ℝ) (x a : Pt) : ‖vec t x a‖ = Real.sqrt (1+t^2)*rad x a := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (rad_nonneg x a))).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mul_pow,rad_sq,
    Real.sq_sqrt (by positivity)]
  simp only [vec,hor,ht,PlanePair.sq];ring

lemma dot_polar {t : ℝ} {x a b : Pt} (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b) :
    cosd (ang t x a) (ang t x b)*rad x a*rad x b = dot (a-x) (b-x) := by
  have p : 0 < ‖vec t x a‖ * ‖vec t x b‖ :=
    mul_pos (norm_pos_iff.mpr (vec_ne ha)) (norm_pos_iff.mpr (vec_ne hb))
  have l : cosd (ang t x a) (ang t x b)*(‖vec t x a‖ * ‖vec t x b‖) =
      (1+t^2)*dot (a-x) (b-x) := by
    unfold cosd
    rw [sub_mul,Real.cos_sub,ang_cos ha,ang_cos hb,ang_sin,ang_sin,div_mul_div_comm,
      div_mul_div_comm,← add_div,div_mul_cancel₀ _ p.ne']
    simp only [ht,hor,dot,Prod.fst_sub,Prod.snd_sub];ring
  rw [norm_vec,norm_vec,mul_mul_mul_comm (Real.sqrt _),← pow_two,
    Real.sq_sqrt (by positivity)] at l
  apply mul_left_cancel₀ (show 1+t^2 ≠ 0 by positivity)
  rw [← l];ring

lemma cosine_law {t : ℝ} {x a b : Pt} (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b) :
    2*(cosd (ang t x a) (ang t x b)*rad x a*rad x b) = sq x a + sq x b - sq a b := by
  rw [dot_polar ha hb]
  simp only [dot,Prod.fst_sub,Prod.snd_sub,PlanePair.sq];ring

lemma dot_dir {t : ℝ} {x a b : Pt} (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (pa : 0 < sq x a) :
    dot (ray x a) (b-x) = cosd (ang t x a) (ang t x b)*rad x b := by
  have e : dot (ray x a) (b-x) = (rad x a)⁻¹ * dot (a-x) (b-x) := by
    simp only [ray,rad,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  apply mul_left_cancel₀ (rad_pos pa).ne'
  rw [e,← dot_polar ha hb,← mul_assoc,mul_inv_cancel₀ (rad_pos pa).ne']
  ring
lemma dot_dirs {t : ℝ} {x a b : Pt} (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (pa : 0 < sq x a) (pb : 0 < sq x b) :
    dot (ray x a) (ray x b) = cosd (ang t x a) (ang t x b) := by
  have e : dot (ray x a) (ray x b) = (rad x b)⁻¹ * dot (ray x a) (b-x) := by
    simp only [ray,rad,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  apply mul_left_cancel₀ (rad_pos pb).ne'
  rw [e,dot_dir ha hb pa,← mul_assoc,mul_inv_cancel₀ (rad_pos pb).ne',one_mul,mul_comm]

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def limitCos (d : ℝ) := Real.cos (d*tick)
lemma limit1 : limitCos 1 = Real.sqrt 3/2 := by
  unfold limitCos tick;rw [one_mul,Real.cos_pi_div_six]
lemma limit2 : limitCos 2 = 1/2 := by
  unfold limitCos tick
  rw [show 2*(Real.pi/6) = Real.pi/3 by ring,Real.cos_pi_div_three]
lemma limit4 : limitCos 4 = -(1/2) := by
  unfold limitCos tick
  rw [show 4*(Real.pi/6) = Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]

lemma low_cosd {a b d : ℝ} (h : cosd a b ≤ limitCos d) (l : b ≤ a) (m : d ≤ 6) :
    d ≤ a-b := by
  by_contra! j
  exact (not_lt.mpr h) (Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg (sub_nonneg.mpr l) pos_tick.le)
    ((mul_le_mul_of_nonneg_right m pos_tick.le).trans_eq six_tick)
    (mul_lt_mul_of_pos_right j pos_tick))
lemma high_cosd {a b d : ℝ} (h : limitCos d ≤ cosd a b) (l : a-b ≤ 6) (m : 0 ≤ d) :
    a-b ≤ d := by
  by_contra! j
  exact (not_lt.mpr h) (Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg m pos_tick.le)
    ((mul_le_mul_of_nonneg_right l pos_tick.le).trans_eq six_tick)
    (mul_lt_mul_of_pos_right j pos_tick))

/-- Real coordinates on an angular sector, allowing its cut at zero to be crossed. -/
def Lift (o a r : ℝ) := ∀ y, cosd (o+r) y = cosd a y

lemma Lift.pair {o a b r s : ℝ} (u : Lift o a r) (v : Lift o b s) :
    cosd r s = cosd a b := by
  rw [← cosd_add r s o,u,cosd_comm,v,cosd_comm]
lemma Lift.plus {o a r : ℝ} (u : Lift o a r) : Lift o a (r+12) := by
  intro y
  rw [← add_assoc,cosd_next,u]
lemma Lift.minus {o a r : ℝ} (u : Lift o a r) : Lift o a (r-12) := by
  intro y
  rw [← add_sub_assoc,cosd_prev,u]
lemma Lift.gap {o a b r s d : ℝ} (u : Lift o a r) (v : Lift o b s)
    (h : cosd a b ≤ limitCos d) (l : s ≤ r) (m : d ≤ 6) : d ≤ r-s :=
  low_cosd (by rwa [u.pair v]) l m
lemma Lift.either {o a b r s d : ℝ} (u : Lift o a r) (v : Lift o b s)
    (h : cosd a b ≤ limitCos d) (m : d ≤ 6) : d ≤ r-s ∨ d ≤ s-r := by
  rcases le_total s r with l|l
  · exact Or.inl (u.gap v h l m)
  · exact Or.inr (v.gap u (by rwa [cosd_comm]) l m)

lemma canonical (o a : ℝ) : Lift o a (arc o a) := by
  intro y
  unfold arc
  rw [← add_assoc,add_sub_cancel]
  by_cases k : a < o
  · rw [bit_true k,mul_one,cosd_next]
  rw [bit_false k,mul_zero,add_zero]
lemma arc_range {a b : ℝ} (u : Range a) (v : Range b) :
    0 ≤ arc a b ∧ arc a b < 12 := by
  unfold arc
  rcases u with ⟨u,w⟩
  rcases v with ⟨v,z⟩
  by_cases l : b < a
  · rw [bit_true l];constructor <;> linarith
  rw [bit_false l];constructor <;> linarith
lemma arc_id (a : ℝ) : arc a a = 0 := by simp [arc,bit]

lemma arc_interior {a b c : ℝ} (u : Range a) (v : Range b) (w : Range c) (l : blank a b c) :
    arc b c ≤ arc b a := by
  unfold arc
  rcases u with ⟨u,r⟩
  rcases v with ⟨v,s⟩
  rcases w with ⟨w,t⟩
  rcases l with ⟨k,f|f⟩|⟨k,d,e⟩
  · rw [bit_true k,bit_true (lt_of_le_of_lt f k)]
    linarith
  · rw [bit_true k,bit_false (not_lt.mpr f)]
    linarith
  · rw [bit_false (not_lt.mpr k.le),bit_false (not_lt.mpr d)]
    linarith

lemma Lift.near {o a b r : ℝ} (u : Lift o a r) (ho : Range o) (hb : Range b)
    (l : 0 ≤ r) (m : r < 12) (h : limitCos 1 ≤ cosd a b) :
    ∃ s, Lift o b s ∧ r-1 ≤ s ∧ s ≤ r+1 := by
  have k (s) (v : Lift o b s) (p : r-s ≤ 6) (q : s-r ≤ 6) :
      Lift o b s ∧ r-1 ≤ s ∧ s ≤ r+1 := by
    have f := high_cosd (show limitCos 1 ≤ cosd r s by rwa [u.pair v]) p (by norm_num)
    have g := high_cosd (show limitCos 1 ≤ cosd s r by rwa [cosd_comm,u.pair v]) q (by norm_num)
    exact ⟨v,by linarith,by linarith⟩
  obtain ⟨j,i⟩ := arc_range ho hb
  have v := canonical o b
  rcases le_or_gt (r-arc o b) 6 with p|p
  · rcases le_or_gt (arc o b-r) 6 with q|q
    · exact ⟨_,k _ v p q⟩
    · exact ⟨_,k _ v.minus (by linarith) (by linarith)⟩
  exact ⟨_,k _ v.plus (by linarith) (by linarith)⟩

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {t : ℝ} {x a b : Pt}

lemma multiple_sep {u v w : ℝ} (r : 1 ≤ v) (s : 1 ≤ w)
    (k : u*v*w ≤ (5:ℝ)/6) : u ≤ limitCos 1 := by
  rw [limit1]
  have l : 5/6 ≤ Real.sqrt 3/2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  refine le_trans ?_ l
  by_contra! j
  have p : 0 ≤ u := by linarith
  have m : 1 ≤ v*w := one_le_mul_of_one_le_of_one_le r s
  linarith only [j,k,mul_le_mul_of_nonneg_left m p]

lemma gap_short (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (ka : 1 ≤ sq x a) (kb : 1 ≤ sq x b) (u : sq x a ≤ 4/3) (v : sq x b ≤ 4/3)
    (j : 1 ≤ sq a b) : cosd (ang t x a) (ang t x b) ≤ limitCos 1 :=
  multiple_sep (rad_le ka) (rad_le kb) (by linarith only [cosine_law ha hb,u,v,j])

lemma gap_unit (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (u : sq x a = 1) (v : sq x b = 1) (j : 1 ≤ sq a b) :
    cosd (ang t x a) (ang t x b) ≤ limitCos 2 := by
  have r := cosine_law ha hb
  rw [rad_one u,rad_one v,u,v] at r
  rw [limit2]
  linarith

lemma dot_distance (u v : Pt) :
    len (u-v) = len u+len v-2*dot u v := by
  simp only [len,dot,Prod.fst_sub,Prod.snd_sub];ring

lemma gap_paired (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (ka : 1 ≤ sq x a) (kb : 1 ≤ sq x b) (j : 1 ≤ len (ray x a - ray x b)) :
    cosd (ang t x a) (ang t x b) ≤ limitCos 2 := by
  rw [dot_distance,unit_ray ka,unit_ray kb,
    dot_dirs ha hb (by linarith) (by linarith)] at j
  rw [limit2]
  linarith

lemma rad_third (v : sq x b = 1/3) : Real.sqrt 3 * rad x b = 1 := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (rad_nonneg _ _)) zero_le_one).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),rad_sq,v]
  norm_num
lemma gap_upper (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (u : sq x a = 1/3) (v : sq x b = 1/3) (j : 1 ≤ sq a b) :
    cosd (ang t x a) (ang t x b) ≤ limitCos 4 := by
  have r := cosine_law ha hb
  have e : rad x a = rad x b := by simp [rad,u,v]
  rw [e,mul_assoc,← pow_two,rad_sq,u,v] at r
  rw [limit4]
  linarith

lemma gap_edge (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (u : sq x a = 1) (v : sq x b = 1/3) (j : 1/3 ≤ sq a b) :
    cosd (ang t x a) (ang t x b) ≤ limitCos 1 := by
  have r := cosine_law ha hb
  rw [rad_one u,u,v] at r
  rw [limit1]
  apply le_of_mul_le_mul_right _ (rad_pos (by rw [v];norm_num : 0 < sq x b))
  linarith only [rad_third v,r,j]

lemma near_center (ha : ht t x ≠ ht t a) (hb : ht t x ≠ ht t b)
    (u : 1 ≤ sq x a) (v : sq x b = 1/3) (j : sq a b = 1/3) :
    limitCos 1 ≤ cosd (ang t x a) (ang t x b) := by
  have r := cone u v j
  rw [dot_dir ha hb (by linarith)] at r
  rw [limit1]
  apply le_of_mul_le_mul_right _ (rad_pos (by rw [v];norm_num : 0 < sq x b))
  linarith only [rad_third v,r]

variable {P : Patch} {G : Graph}
namespace Drawing
variable (D : Drawing P G)
include D
lemma spread (hi : Set.InjOn (ht t) P) (ga : G x a) (gb : G x b) (j : a ≠ b) :
    cosd (ang t x a) (ang t x b) ≤ limitCos 1 := by
  obtain ⟨hx,pa,na⟩ := D.ends ga
  obtain ⟨_,pb,nb⟩ := D.ends gb
  exact gap_short (D.hne hi ga) (D.hne hi gb)
    (D.separated _ hx _ pa na) (D.separated _ hx _ pb nb) (D.short ga) (D.short gb)
    (D.separated _ pa _ pb j)
lemma inject (hi : Set.InjOn (ht t) P) (ga : G x a) (gb : G x b)
    (h : ang t x a = ang t x b) : a=b := by
  by_contra j
  have k := D.spread hi ga gb j
  rw [h,cosd_refl,limit1] at k
  nlinarith only [k,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
lemma boundary (ne : P.Nonempty) (hi : Set.InjOn (ht t) P) (h : Firm P G) :
    ∃ C : Circuit P G (ang t), ∑ x ∈ C.B, C.width x = 6*C.B.card-12 := by
  obtain ⟨M⟩ := D.atlas ne hi (fun g j e => D.inject hi g j e)
  exact M.boundary h
end Drawing
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P : Patch} {G : Graph} {A : Bearing}

namespace Circuit
variable (C : Circuit P G A)
def Whole := ∀ S : Patch, S ⊆ C.B → S.Nonempty →
  (∀ x ∈ S, C.prev x ∈ S ∧ C.step x ∈ S) → C.B ⊆ S

lemma orbit {t : Pt} (htop : t ∈ C.B) :
    ∃ D : Circuit P G A, D.Whole ∧ t ∈ D.B ∧ D.B ⊆ C.B ∧ D.step=C.step := by
  let R := C.B.filter fun x => ∀ S : Patch, (∀ a ∈ C.B, a ∈ S ↔ C.step a ∈ S) →
    (x ∈ S ↔ t ∈ S)
  have h : t ∈ R := mem_filter.mpr ⟨htop,fun _ _ => Iff.rfl⟩
  have sub : R ⊆ C.B := filter_subset _ _
  have left (x) (hx : x ∈ R) : C.prev x ∈ R := by
    refine mem_filter.mpr ⟨C.back _ (sub hx),?_⟩
    intro S p
    rw [p _ (C.back _ (sub hx)),C.right _ (sub hx)]
    exact (mem_filter.mp hx).2 S p
  have right (x) (hx : x ∈ R) : C.step x ∈ R := by
    refine mem_filter.mpr ⟨C.next _ (sub hx),?_⟩
    intro S p
    rw [← p _ (sub hx)]
    exact (mem_filter.mp hx).2 S p
  let D : Circuit P G A := ⟨R,fun _ hx => C.sub (sub hx),⟨t,h⟩,C.prev,C.step,left,right,
    fun _ hx => C.right _ (sub hx),fun _ hx => C.left _ (sub hx),fun _ hx => C.gap _ (sub hx)⟩
  refine ⟨D,?_,h,sub,rfl⟩
  intro S subS pos closed
  have p (a) (ha : a ∈ C.B) : a ∈ S ↔ C.step a ∈ S := by
    refine ⟨fun k => (closed a k).2,fun k => ?_⟩
    have u : C.prev (C.step a) ∈ S := (closed _ k).1
    rwa [C.left a ha] at u
  obtain ⟨x,hx⟩ := pos
  have u := (mem_filter.mp (show x ∈ R from subS hx)).2 S p
  exact fun y hy => ((mem_filter.mp (show y ∈ R from hy)).2 S p).mpr (u.mp hx)

end Circuit

theorem Drawing.perimeter {t : ℝ} (D : Drawing P G)
    (ne : P.Nonempty) (hi : Set.InjOn (ht t) P) (h : Firm P G) :
    ∃ C : Circuit P G (ang t), C.Whole ∧ ∑ x ∈ C.B, C.width x = 6*C.B.card-12 := by
  obtain ⟨M⟩ := D.atlas ne hi (fun g j e => D.inject hi g j e)
  obtain ⟨w,top,low⟩ := M.at_top h
  obtain ⟨C,k,u,f,hf⟩ := M.assemble h top
  obtain ⟨E,whole,m,s,d⟩ := C.orbit k
  have p : E.step M.top = w := by rw [d,u]
  have z (x) (hx : x ∈ E.B) : M.Flag w x (E.step x) (f x) := by
    rw [d];exact hf _ (s hx)
  exact ⟨E,whole,E.angles M (M.count_turns E h m p top low z)⟩

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

lemma interval_bound (S : Patch) (f : Pt → ℝ) (d : ℝ) {l r : ℝ} (m : S.Nonempty)
    (gap : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → f a ≤ f b → d ≤ f b-f a)
    (inside : ∀ a ∈ S, l ≤ f a ∧ f a ≤ r) :
    d*(S.card-1:ℝ) ≤ r-l := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    obtain ⟨a,ha,best⟩ := S.exists_min_image f m
    obtain ⟨p,q⟩ := inside _ ha
    by_cases k : (S.erase a).Nonempty
    · have u (b) (h : b ∈ S.erase a) : b ∈ S := (mem_erase.mp h).2
      have v : d*(((S.erase a).card:ℝ)-1) ≤ r-(l+d) := by
        apply ih (S.erase a) (erase_ssubset ha) k
        · exact fun x hx y hy => gap x (u x hx) y (u y hy)
        · intro b hb
          have h := u b hb
          have z := gap a ha b h (mem_erase.mp hb).1 (best b h)
          exact ⟨by linarith,(inside b h).2⟩
      have w : ((S.erase a).card:ℝ)+1=S.card := by exact_mod_cast card_erase_add_one ha
      rw [← w]
      linarith
    have e : S.card = 1 := by
      have j := card_erase_add_one ha
      rw [not_nonempty_iff_eq_empty.mp k,card_empty] at j
      exact j.symm
    rw [e,Nat.cast_one,sub_self,mul_zero]
    exact sub_nonneg.mpr (p.trans q)

lemma circle_bound (S : Patch) (f : Pt → ℝ)
    (inR : ∀ a ∈ S, Range (f a))
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → cosd (f a) (f b) ≤ limitCos 2) :
    S.card ≤ 6 := by
  by_cases k : S.Nonempty
  · obtain ⟨x,hx,best⟩ := S.exists_min_image f k
    have m : 2*(S.card-1:ℝ) ≤ (f x+10)-f x := by
      apply interval_bound S f 2 k
      · intro a ha b hb n l
        exact low_cosd (sep b hb a ha n) l (by norm_num)
      intro a ha
      refine ⟨best _ ha,?_⟩
      by_cases n : x=a
      · rw [n];linarith
      have u : f a ≤ f x+12 := by linarith only [(inR a ha).2,(inR _ hx).1]
      have v := low_cosd (show cosd (f x+12) (f a) ≤ limitCos 2 by
        rw [cosd_next];exact sep _ hx _ ha n) u (by norm_num)
      linarith
    exact_mod_cast (show (S.card:ℝ) ≤ 6 by linarith)
  rw [not_nonempty_iff_eq_empty.mp k,card_empty];decide

variable {P : Patch} {G : Graph} {t : ℝ}
namespace Circuit
variable (C : Circuit P G (ang t))

def origin (x) := ang t x (C.step x)
def coordinate (x a) := arc (C.origin x) (ang t x a)
lemma at_next (x) : C.coordinate x (C.step x) = 0 := arc_id _
lemma at_back (x) : C.coordinate x (C.prev x) = C.width x := rfl
lemma position (x a) : Lift (C.origin x) (ang t x a) (C.coordinate x a) := canonical _ _

lemma in_sector (D : Drawing P G) (hi : Set.InjOn (ht t) P) {x a} (hx : x ∈ C.B)
    (e : G x a) : 0 ≤ C.coordinate x a ∧ C.coordinate x a ≤ C.width x := by
  obtain ⟨p,q,_,f⟩ := C.gap x hx
  have u := ang_range (D.hne hi p)
  have v := ang_range (D.hne hi q)
  have w := ang_range (D.hne hi e)
  exact ⟨(arc_range v w).1,arc_interior u v w (f _ e)⟩

lemma width_lt (D : Drawing P G) (hi : Set.InjOn (ht t) P) {x} (hx : x ∈ C.B) :
    C.width x < 12 :=
  (arc_range (ang_range (D.hne hi (C.gap _ hx).2.1)) (ang_range (D.hne hi (C.gap _ hx).1))).2

lemma width_bound {x} (D : Drawing P G) (hi : Set.InjOn (ht t) P)
    (hx : x ∈ C.B) {d : ℝ} (l : d ≤ 6)
    (h : cosd (ang t x (C.prev x)) (ang t x (C.step x)) ≤ limitCos d) :
    d ≤ C.width x := by
  have z : C.coordinate x (C.step x) ≤ C.coordinate x (C.prev x) := by
    rw [C.at_next]
    exact (C.in_sector D hi hx (C.gap _ hx).1).1
  have b := (C.position _ _).gap (C.position _ _) h z l
  rwa [C.at_next,C.at_back,sub_zero] at b

lemma width_ge {x} (D : Drawing P G) (hi : Set.InjOn (ht t) P)
    (hx : x ∈ C.B) : 1 ≤ C.width x := by
  obtain ⟨u,v,n,_⟩ := C.gap x hx
  exact C.width_bound D hi hx (by norm_num) (D.spread hi u v n)

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def onSet (P : Patch) (E : Graph) : Graph := fun x a => x ∈ P ∧ a ∈ P ∧ E x a
def nbr (P : Patch) (E : Graph) (x : Pt) := P.filter (E x)
def mass (P : Patch) (E : Graph) := ∑ x ∈ P, (nbr P E x).card
def bonds (P : Patch) (E : Graph) := mass P E / 2
def thin (P : Patch) (t : ℝ) (E : Graph) :=
  ∀ {x a b}, onSet P E x a → onSet P E x b → a ≠ b →
    cosd (ang t x a) (ang t x b) ≤ limitCos 2
def included (E F : Graph) := ∀ {x a}, E x a → F x a

variable {P S : Patch} {t : ℝ} {E F G : Graph} {x a : Pt}
@[simp] lemma mem_nbr : a ∈ nbr P E x ↔ a ∈ P ∧ E x a := mem_filter
lemma nbr_edge (hx : x ∈ P) (ha : a ∈ nbr P E x) : onSet P E x a :=
  ⟨hx,mem_nbr.mp ha⟩
lemma nbr_mem (h : onSet P E x a) : a ∈ nbr P E x := mem_nbr.mpr h.2
lemma nbr_sub (s : S ⊆ P) (E : Graph) (x) : nbr S E x ⊆ nbr P E x :=
  filter_subset_filter _ s
lemma nbr_included (i : included E F) (h : onSet P E x a) : onSet P F x a :=
  ⟨h.1,h.2.1,i h.2.2⟩

lemma nbr_size (P : Patch) (E : Graph) (x) :
    (nbr P E x).card = ∑ a ∈ P, if E x a then 1 else 0 := by
  unfold nbr
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
lemma mass_eq (P : Patch) (E : Graph) :
    mass P E = ∑ x ∈ P, ∑ a ∈ P, if E x a then 1 else 0 := by
  simp only [mass,nbr_size]

lemma mass_even (D : Drawing P (onSet P E)) : 2*bonds P E = mass P E := by
  obtain ⟨r,hi⟩ := generic P
  let f := fun x a => if E x a ∧ ht r x < ht r a then (1:ℕ) else 0
  have w : mass P E = ∑ x ∈ P, ∑ a ∈ P, (f x a+f a x) := by
    rw [mass_eq]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro a ha
    have h : E a x ↔ E x a :=
      ⟨fun e => (D.symm (show onSet P E a x from ⟨ha,hx,e⟩)).2.2,
        fun e => (D.symm (show onSet P E x a from ⟨hx,ha,e⟩)).2.2⟩
    by_cases k : E x a
    · rcases lt_or_gt_of_ne (D.hne hi (show onSet P E x a from ⟨hx,ha,k⟩)) with l|l <;>
        simp [f,h,k,l,not_lt.mpr l.le]
    simp [f,h,k]
  simp only [sum_add_distrib] at w
  rw [sum_comm (s:=P) (t:=P) (f:=fun x a => f a x)] at w
  unfold bonds
  omega

lemma degree_le (D : Drawing P (onSet P E)) (hi : Set.InjOn (ht t) P)
    (s : thin P t E) (hx : x ∈ P) : (nbr P E x).card ≤ 6 := by
  apply circle_bound _ (ang t x)
  · exact fun a ha => ang_range (D.hne hi (nbr_edge hx ha))
  · exact fun a ha b hb => s (nbr_edge hx ha) (nbr_edge hx hb)

namespace Circuit
variable (C : Circuit P G (ang t))

def Side (x a : Pt) : Prop := a = C.step x ∨ a = C.prev x
def ends (E : Graph) (x : Pt) := (nbr P E x).filter (C.Side x)
def mid (E : Graph) (x : Pt) := (nbr P E x).filter (fun a => ¬C.Side x a)
def core := P \ C.B

@[simp] lemma mem_core : x ∈ C.core ↔ x ∈ P ∧ x ∉ C.B := mem_sdiff
@[simp] lemma mem_mid : a ∈ C.mid E x ↔ a ∈ nbr P E x ∧ ¬C.Side x a := mem_filter
@[simp] lemma mem_ends : a ∈ C.ends E x ↔ a ∈ nbr P E x ∧ C.Side x a := mem_filter
lemma sides (hx : x ∈ C.B) (h : C.Side x a) : a ∈ C.B := by
  rcases h with rfl|rfl
  · exact C.next _ hx
  · exact C.back _ hx
lemma side_symm (hx : x ∈ C.B) (h : C.Side x a) : C.Side a x := by
  rcases h with rfl|rfl
  · exact Or.inr (C.left x hx).symm
  · exact Or.inl (C.right x hx).symm
lemma side_set (x) : (C.ends E x) ⊆ ({C.step x,C.prev x} : Patch) := by
  intro a ha
  simpa only [mem_insert,mem_singleton,Side] using (C.mem_ends.mp ha).2
lemma split (E : Graph) (x) :
    (C.ends E x).card + (C.mid E x).card = (nbr P E x).card :=
  card_filter_add_card_filter_not _
lemma ends_le (x) : (C.ends E x).card ≤ 2 :=
  (card_le_card (C.side_set x)).trans (by simpa using card_insert_le (C.step x) ({C.prev x}:Patch))
lemma core_size : C.core.card + C.B.card = P.card := card_sdiff_add_card_eq_card C.sub

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P : Patch} {t : ℝ} {E G : Graph} {x a : Pt}

namespace Circuit
variable (C : Circuit P (onSet P G) (ang t))
lemma ends_eq (hx : x ∈ C.B) (E : Graph) :
    (C.ends E x).card = (if E x (C.step x) then 1 else 0) +
      (if E x (C.prev x) then 1 else 0) := by
  have e : C.ends E x = ({C.step x,C.prev x} : Patch).filter (E x) := by
    ext a
    simp only [C.mem_ends,mem_nbr,Side,mem_filter,mem_insert,mem_singleton]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨C.sub (C.sides hx h.1),h.2⟩,h.1⟩⟩
  rw [e]
  change (nbr _ E x).card=_
  rw [nbr_size,sum_insert (by simpa using (C.gap x hx).2.2.1.symm),sum_singleton]
lemma all_ends (hx : x ∈ C.B) : (C.ends G x).card = 2 := by
  rw [C.ends_eq hx,if_pos (C.gap _ hx).2.1.2.2,if_pos (C.gap _ hx).1.2.2]

lemma extra_gap (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (i : included E G) (s : thin P t E)
    {b : Pt} (a' : onSet P E x a) (b' : onSet P G x b) (ne : a ≠ b)
    (l : C.coordinate x b ≤ C.coordinate x a) :
    1+bit (E x b) ≤ C.coordinate x a-C.coordinate x b := by
  by_cases e : E x b
  · rw [bit_true e,show (1:ℝ)+1=2 by norm_num]
    exact (C.position _ _).gap (C.position _ _) (s a' ⟨b'.1,b'.2.1,e⟩ ne) l (by norm_num)
  rw [bit_false e,add_zero]
  exact (C.position _ _).gap (C.position _ _) (D.spread hi (nbr_included i a') b' ne) l
    (by norm_num)

lemma other_gap (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (i : included E G) (s : thin P t E)
    {b : Pt} (a' : onSet P E x a) (b' : onSet P G x b) (ne : a ≠ b)
    (l : C.coordinate x a ≤ C.coordinate x b) :
    1+bit (E x b) ≤ C.coordinate x b-C.coordinate x a := by
  by_cases e : E x b
  · rw [bit_true e,show (1:ℝ)+1=2 by norm_num]
    exact (C.position _ _).gap (C.position _ _) (s ⟨b'.1,b'.2.1,e⟩ a' ne.symm) l (by norm_num)
  rw [bit_false e,add_zero]
  exact (C.position _ _).gap (C.position _ _) (D.spread hi b' (nbr_included i a') ne.symm) l
    (by norm_num)

lemma no_mid (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (s : thin P t E) (hx : x ∈ C.B) :
    bit (E x (C.step x))+bit (E x (C.prev x)) ≤ C.width x := by
  have w := C.width_ge D hi hx
  by_cases u : E x (C.step x) <;> by_cases v : E x (C.prev x)
  · obtain ⟨g,h,d,_⟩ := C.gap _ hx
    rw [bit_true u,bit_true v,show (1:ℝ)+1=2 by norm_num]
    exact C.width_bound D hi hx (by norm_num)
      (s ⟨g.1,g.2.1,v⟩ ⟨h.1,h.2.1,u⟩ d)
  all_goals simp [bit,u,v]; linarith

/-- Give a boundary bond one unit at each endpoint and all other
bonds two units at every endpoint on the boundary. -/
lemma local_bound (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (i : included E G) (s : thin P t E) (hx : x ∈ C.B) :
    2*((C.mid E x).card:ℝ)+(C.ends E x).card ≤ C.width x := by
  have j : ((C.ends E x).card:ℝ) = bit (E x (C.step x))+bit (E x (C.prev x)) := by
    rw [C.ends_eq hx];simp only [bit,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [j]
  by_cases m : (C.mid E x).Nonempty
  · have h (a) (ha : a ∈ C.mid E x) := nbr_edge (C.sub hx) (C.mem_mid.mp ha).1
    have k : 2*(((C.mid E x).card:ℝ)-1) ≤
        C.width x-(1+bit (E x (C.prev x)))-(1+bit (E x (C.step x))) := by
      apply interval_bound _ (C.coordinate x) _ m
      · intro a ha b hb n l
        exact (C.position _ _).gap (C.position _ _) (s (h b hb) (h a ha) n) l (by norm_num)
      intro a ha
      have n := (C.mem_mid.mp ha).2
      obtain ⟨p,q,_,_⟩ := C.gap _ hx
      obtain ⟨l,r⟩ := C.in_sector D hi hx (nbr_included i (h a ha))
      have u := C.extra_gap D hi i s (h a ha) q (fun e => n (Or.inl e))
        (by rw [C.at_next];exact l)
      have v := C.other_gap D hi i s (h a ha) p (fun e => n (Or.inr e)) r
      rw [C.at_next,sub_zero] at u
      rw [C.at_back] at v
      exact ⟨u,by linarith⟩
    linarith only [k]
  rw [not_nonempty_iff_eq_empty.mp m,card_empty,Nat.cast_zero,mul_zero,zero_add]
  exact C.no_mid D hi s hx

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P S : Patch} {t : ℝ} {E G : Graph} {x a : Pt}

lemma Drawing.restrict (D : Drawing P (onSet P E)) (sub : S ⊆ P) : Drawing S (onSet S E) := by
  have u {x y} (e : onSet S E x y) : onSet P E x y := ⟨sub e.1,sub e.2.1,e.2.2⟩
  exact ⟨fun _ hx _ hy => D.separated _ (sub hx) _ (sub hy),
    fun e => ⟨e.2.1,e.1,(D.symm (u e)).2.2⟩,fun e => ⟨e.1,e.2.1,(D.ends (u e)).2.2⟩,
    fun e => D.short (u e)⟩

lemma sum_degree_add (s : S ⊆ P) (E : Graph) (x) :
    (nbr (P \ S) E x).card + (nbr S E x).card = (nbr P E x).card := by
  rw [nbr_size,nbr_size,nbr_size,sum_sdiff s]

lemma degrees_comm (D : Drawing P (onSet P E)) {B : Patch} (s : S ⊆ P) (j : B ⊆ P) :
    ∑ x ∈ S, (nbr B E x).card = ∑ x ∈ B, (nbr S E x).card := by
  simp only [nbr_size]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro x hx
  have h : E x a ↔ E a x :=
    ⟨fun e => (D.symm (show onSet P E x a from ⟨s hx,j ha,e⟩)).2.2,
      fun e => (D.symm (show onSet P E a x from ⟨j ha,s hx,e⟩)).2.2⟩
  simp [h]

namespace Circuit
variable (C : Circuit P (onSet P G) (ang t))
def balanced : Prop := ∑ x ∈ C.B, C.width x = 6*C.B.card-12

lemma boundary_mass (D : Drawing P (onSet P E)) :
    mass P E = mass C.core E + (∑ x ∈ C.B, (nbr C.core E x).card) +
      ∑ x ∈ C.B, (nbr P E x).card := by
  have u : ∑ x ∈ C.core, (nbr P E x).card = mass C.core E +
      (∑ x ∈ C.B, (nbr C.core E x).card) := by
    have r : C.core ⊆ P := sdiff_subset
    rw [← degrees_comm D r C.sub,mass,← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_degree_add C.sub E x).symm
  rw [← u]
  exact (sum_sdiff C.sub).symm

lemma core_mid (E : Graph) (hx : x ∈ C.B) : nbr C.core E x ⊆ C.mid E x := by
  intro a ha
  have m := (mem_nbr.mp ha)
  obtain ⟨u,v⟩ := C.mem_core.mp m.1
  exact C.mem_mid.mpr ⟨mem_nbr.mpr ⟨u,m.2⟩,fun g => v (C.sides hx g)⟩

lemma combined (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (i : included E G) (s : thin P t E) (b : C.balanced) :
    2*(∑ x ∈ C.B, (C.mid E x).card) + (∑ x ∈ C.B, (C.ends E x).card) +12 ≤ 6*C.B.card := by
  have k := sum_le_sum (s:=C.B) (fun x hx => C.local_bound D hi i s hx)
  unfold balanced at b
  rw [sum_add_distrib,← mul_sum,b,le_sub_iff_add_le] at k
  exact_mod_cast k

lemma degree_split (E : Graph) :
    ∑ x ∈ C.B, (nbr P E x).card =
    (∑ x ∈ C.B, (C.ends E x).card) + (∑ x ∈ C.B, (C.mid E x).card) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => (C.split E x).symm

lemma edge_bounds (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (i : included E G) (s : thin P t E) (b : C.balanced) (J : Drawing P (onSet P E)) :
    bonds P E + C.B.card + 3 ≤ 3*P.card ∧ bonds P E + 6 ≤ bonds C.core E + 3*C.B.card := by
  have q := C.combined (E:=E) D hi i s b
  have c : C.core ⊆ P := sdiff_subset
  have a := C.boundary_mass J
  rw [C.degree_split,← mass_even J] at a
  have e : ∑ x ∈ C.B, (C.ends E x).card ≤ C.B.card*2 := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=C.B) fun x _ => C.ends_le (E:=E) x
  have m := sum_le_sum (s:=C.B) fun x hx => card_le_card (C.core_mid E (x:=x) hx)
  have u : (∑ x ∈ C.core, (nbr P E x).card) ≤ C.core.card*6 := by
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s:=C.core) fun x hx => degree_le J hi s (c hx)
  have w : ∑ x ∈ C.core, (nbr P E x).card = mass C.core E +
      (∑ x ∈ C.B, (nbr C.core E x).card) := by
    rw [← degrees_comm J c C.sub,mass,← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_degree_add C.sub E x).symm
  rw [w] at u
  have v := mass_even (J.restrict c)
  have z := C.core_size
  omega

lemma pure_mid (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (s : thin P t G) (b : C.balanced) :
    (∑ x ∈ C.B, (C.mid G x).card)+6 ≤ 2*C.B.card := by
  have a := C.combined D hi (E:=G) (fun h => h) s b
  rw [sum_congr (s₁:=C.B) rfl (fun x hx => C.all_ends (x:=x) hx),sum_const,smul_eq_mul] at a
  omega

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def unitLink (x a : Pt) := sq x a = 1
def joint (Q : Patch) (x a : Pt) := unitLink x a ∨ share Q x a
structure Pair (P Q : Patch) : Prop where
  lower : sep P
  upper : sep Q
  dist : ∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ sq x y

def quota (P Q : Patch) (d : ℕ) := ∑ y ∈ Q, ((ringAt P y).card-d)
abbrev tri (P Q : Patch) := quota P Q 2
abbrev extra (P Q : Patch) := quota P Q 1

variable {P Q S : Patch} {t : ℝ} {x a b y z : Pt}

lemma ring_sub (P : Patch) (y : Pt) : ringAt P y ⊆ P := filter_subset _ _
lemma ring_le (hp : sep P) (y) : (ringAt P y).card ≤ 3 := by
  have u := at_most_three P hp y
  rw [count_in_ring] at u
  exact_mod_cast u
lemma ring_eq (h : x ∈ ringAt P y) : sq x y = 1/3 := (swap_sq x y).trans (mem_filter.mp h).2
lemma in_ring (hx : x ∈ P) (e : sq x y = 1/3) : x ∈ ringAt P y :=
  mem_filter.mpr ⟨hx,(swap_sq y x).trans e⟩
lemma ring_mono (u : S ⊆ P) (y) : ringAt S y ⊆ ringAt P y := filter_subset_filter _ u
lemma share_edge (hy : y ∈ Q) (hx : x ∈ ringAt P y) (ha : a ∈ ringAt P y) (n : x ≠ a) :
    share Q x a := ⟨n,y,hy,ring_eq hx,ring_eq ha⟩
lemma full_edge (hp : sep P) (d : (ringAt P y).card = 3)
    (hx : x ∈ ringAt P y) (ha : a ∈ ringAt P y) (n : x ≠ a) : unitLink x a := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (((ringAt P y).erase x).erase a).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,ha⟩),card_erase_of_mem hx,d]; decide)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨bx,hb⟩ := mem_erase.mp hb
  have l := ring_sub P y hx
  have r := ring_sub P y ha
  have m := ring_sub P y hb
  exact (equilateral (hp _ l _ r n) (hp _ l _ m bx.symm) (hp _ r _ m ba.symm)
    (ring_eq hx) (ring_eq ha) (ring_eq hb)).1

lemma share_short (g : share Q x a) : sq x a ≤ 4/3 := by
  obtain ⟨_,y,_,hx,ha⟩ := g
  simp only [PlanePair.sq] at *
  linarith only [hx,ha,sq_nonneg (x.1+a.1-2*y.1),sq_nonneg (x.2+a.2-2*y.2)]
lemma unit_ne (g : unitLink x a) : x ≠ a := by
  intro h;subst a;unfold unitLink at g;simp at g
lemma unit_sym (g : unitLink x a) : unitLink a x := (swap_sq a x).trans g
lemma unit_in : included unitLink (joint Q) := fun e => Or.inl e
lemma share_in : included (share Q) (joint Q) := fun e => Or.inr e

namespace Pair
variable (L : Pair P Q)
include L
lemma restrict (sub : S ⊆ P) : Pair S Q :=
  ⟨fun _ hx _ ha => L.lower _ (sub hx) _ (sub ha),L.upper,fun _ hx => L.dist _ (sub hx)⟩
lemma drawU : Drawing P (onSet P unitLink) :=
  ⟨L.lower,fun g => ⟨g.2.1,g.1,unit_sym g.2.2⟩,fun g => ⟨g.1,g.2.1,unit_ne g.2.2⟩,
    fun g => by rw [show sq _ _ = 1 from g.2.2];norm_num⟩
lemma drawV : Drawing P (onSet P (share Q)) :=
  ⟨L.lower,fun g => ⟨g.2.1,g.1,share_symm g.2.2⟩,fun g => ⟨g.1,g.2.1,g.2.2.1⟩,
    fun g => share_short g.2.2⟩
lemma drawH : Drawing P (onSet P (joint Q)) := by
  refine ⟨L.lower,fun g => ⟨g.2.1,g.1,Or.imp unit_sym share_symm g.2.2⟩,
    fun g => ⟨g.1,g.2.1,Or.elim g.2.2 unit_ne (fun e => e.1)⟩,?_⟩
  intro x a g
  rcases g.2.2 with e|e
  · exact L.drawU.short ⟨g.1,g.2.1,e⟩
  exact share_short e
lemma thinU (hi : Set.InjOn (ht t) P) : thin P t unitLink := by
  intro x a b u v ne
  exact gap_unit (L.drawU.hne hi u) (L.drawU.hne hi v) u.2.2 v.2.2
    (L.lower _ u.2.1 _ v.2.1 ne)
lemma thinV (hi : Set.InjOn (ht t) P) : thin P t (share Q) := by
  intro x a b u v ne
  exact gap_paired (L.drawV.hne hi u) (L.drawV.hne hi v)
    (L.lower _ u.1 _ u.2.1 u.2.2.1) (L.lower _ v.1 _ v.2.1 v.2.2.1)
    (separated_rays _ _ L.lower L.upper _ u.1 _ u.2.1 _ v.2.1 ne u.2.2 v.2.2)

lemma no_double (hx : x ∈ P) (ha : a ∈ P) (n : x ≠ a)
    (hy : y ∈ Q) (hz : z ∈ Q) (xy : x ∈ ringAt P y) (ay : a ∈ ringAt P y)
    (xz : x ∈ ringAt P z) (az : a ∈ ringAt P z) : y=z := by
  by_contra ne
  exact unique_center (L.lower _ hx _ ha n) (ring_eq xy) (ring_eq ay)
    (ring_eq xz) (ring_eq az) (L.upper _ hy _ hz ne)
end Pair

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def tickets (S : Patch) (x : Pt) (R : Patch) :=
  (R.filter fun a => x ∈ S ∧ a ∈ S).card
def book (B : Patch) (N : Pt → Patch) (S : Patch) := ∑ x ∈ B, tickets S x (N x)

variable {P Q S B : Patch} {E : Graph} {x a y : Pt}

lemma tickets_sum (S : Patch) (x : Pt) (R : Patch) :
    tickets S x R = ∑ a ∈ R, if x ∈ S ∧ a ∈ S then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one];rfl

lemma book_split (P Q B : Patch) (N : Pt → Patch) :
    (∑ y ∈ Q, book B N (ringAt P y)) =
      ∑ x ∈ B, ∑ a ∈ N x, (Q.filter fun y => x ∈ ringAt P y ∧ a ∈ ringAt P y).card := by
  simp only [book,tickets_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

namespace Pair
variable (L : Pair P Q)
include L
lemma common_le (hx : x ∈ P) (ha : a ∈ P) (n : x ≠ a) :
    (Q.filter fun y => x ∈ ringAt P y ∧ a ∈ ringAt P y).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨u,i,j⟩ := mem_filter.mp hy
  obtain ⟨v,k,m⟩ := mem_filter.mp hz
  exact L.no_double hx ha n u v i j k m

lemma book_le (sub : B ⊆ P) {N : Pt → Patch} (endpoints : ∀ x ∈ B, ∀ a ∈ N x, a ∈ P ∧ x ≠ a) :
    (∑ y ∈ Q, book B N (ringAt P y)) ≤ ∑ x ∈ B, (N x).card := by
  rw [book_split]
  apply sum_le_sum
  intro x hx
  have u := sum_le_sum (s:=N x) fun a ha =>
    L.common_le (sub hx) (endpoints _ hx _ ha).1 (endpoints _ hx _ ha).2
  simpa using u

lemma book_exact :
    (∑ y ∈ Q, book P (nbr P (share Q)) (ringAt P y)) = mass P (share Q) := by
  rw [book_split,mass]
  apply sum_congr rfl
  intro x hx
  have p (a) (ha : a ∈ nbr P (share Q) x) :
      (Q.filter fun y => x ∈ ringAt P y ∧ a ∈ ringAt P y).card = 1 := by
    obtain ⟨ha,n,y,hy,i,j⟩ := mem_nbr.mp ha
    exact le_antisymm (L.common_le hx ha n)
      (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,in_ring hx i,in_ring ha j⟩⟩)
  rw [sum_congr rfl p,sum_const,smul_eq_mul,mul_one]
end Pair

lemma book_complete (sub : S ⊆ P)
    (no : ∀ x ∈ S, ¬ E x x) (all : ∀ x ∈ S, ∀ a ∈ S, x ≠ a → E x a) :
    book P (nbr P E) S = S.card * (S.card-1) := by
  have k (x) (_ : x ∈ P) : tickets S x (nbr P E x) =
      if x ∈ S then S.card-1 else 0 := by
    by_cases h : x ∈ S
    · rw [if_pos h]
      let R := (nbr P E x).filter fun a => x ∈ S ∧ a ∈ S
      have r : R = S.erase x := by
        ext a
        simp only [R,mem_filter,mem_nbr,mem_erase]
        refine ⟨fun e => ⟨?_,e.2.2⟩,fun e =>
          ⟨⟨sub e.2,all _ h _ e.2 e.1.symm⟩,h,e.2⟩⟩
        intro d
        exact no _ h (d ▸ e.1.2)
      change R.card=_
      rw [r,card_erase_of_mem h]
    simp [tickets,h]
  rw [book,sum_congr rfl k,← sum_filter,show P.filter (· ∈ S) = S by
    ext x;simp only [mem_filter];exact ⟨And.right,fun h => ⟨sub h,h⟩⟩,sum_const,smul_eq_mul]

lemma quota_num {n : ℕ} (h : n ≤ 3) : n*(n-1)=2*((n-2)+(n-1)) := by
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with h|h|h|h <;> rw [h]

namespace Pair
variable (L : Pair P Q)
include L
lemma bond_quota : tri P Q + extra P Q = bonds P (share Q) := by
  have e (y) (hy : y ∈ Q) : book P (nbr P (share Q)) (ringAt P y) =
      2*(((ringAt P y).card-2)+((ringAt P y).card-1)) := by
    rw [book_complete (ring_sub _ _) (fun x _ k => k.1 rfl)
      (fun _ hx _ ha n => share_edge hy hx ha n)]
    exact quota_num (ring_le L.lower y)
  have k := L.book_exact
  rw [sum_congr rfl e,← mul_sum,sum_add_distrib,← mass_even L.drawV] at k
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) k

lemma tri_le : 3*tri P Q ≤ bonds P unitLink := by
  have u := L.book_le (B:=P) (N:=nbr P unitLink) (Subset.refl _) (fun x _ a ha =>
    ⟨(mem_nbr.mp ha).1,unit_ne (mem_nbr.mp ha).2⟩)
  have h (y) (_ : y ∈ Q) : 6*((ringAt P y).card-2) ≤ book P (nbr P unitLink) (ringAt P y) := by
    have v := ring_le L.lower y
    by_cases k : (ringAt P y).card=3
    · rw [book_complete (ring_sub _ _) (fun x _ g => unit_ne g rfl)
        (fun _ hx _ ha n => full_edge L.lower k hx ha n),k]
    rw [show (ringAt P y).card-2=0 by omega,mul_zero]
    exact Nat.zero_le _
  have v := (sum_le_sum h).trans u
  rw [← mul_sum] at v
  change 6*tri P Q ≤ mass P unitLink at v
  rw [← mass_even L.drawU] at v
  omega
lemma quota_le : 2*tri P Q ≤ extra P Q := by
  unfold tri extra quota
  rw [mul_sum]
  exact sum_le_sum fun y _ => by have := ring_le L.lower y;omega
end Pair
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P Q S B : Patch} {G : Graph} {t : ℝ} {x a y : Pt}

lemma pair_count {f : Pt → ℕ} (hx : x ∈ B) (ha : a ∈ B) (n : x ≠ a) :
    f x+f a ≤ ∑ z ∈ B, f z := by
  have w : ({x,a} : Patch) ⊆ B := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  simpa [n] using sum_le_sum_of_subset w (f:=f)

lemma Firm.crossing {p q : Pt} (h : Firm P G) (D : Drawing P G) (hp : p ∈ P)
    (hq : q ∈ P) (a : p ∈ B) (b : q ∉ B) : ∃ x ∈ B, ∃ y ∉ B, G x y := by
  by_contra! no
  have k (x y) (e : G x y) : bit (x ∈ B) = bit (y ∈ B) := by
    have w : x ∈ B ↔ y ∈ B := ⟨fun u => by_contra fun m => no _ u _ m e,
      fun v => by_contra fun m => no _ v _ m (D.symm e)⟩
    simp [w]
  have z := h.conn (fun x => bit (x ∈ B)) k p hp q hq
  rw [bit_true a,bit_false b] at z
  norm_num at z

namespace Circuit
variable (C : Circuit P (onSet P G) (ang t))
lemma four (D : Drawing P (onSet P G)) (hi : Set.InjOn (ht t) P)
    (s : thin P t G) (b : C.balanced) (h : Firm P (onSet P G)) (k : C.core.Nonempty) :
    4 ≤ C.B.card := by
  obtain ⟨x,hx⟩ := C.pos
  obtain ⟨y,hy⟩ := k
  obtain ⟨p,q⟩ := C.mem_core.mp hy
  obtain ⟨a,ha,z,hz,e⟩ := h.crossing D (C.sub hx) p hx q
  have u : 0 < (C.mid G a).card := card_pos.mpr
    ⟨z,C.mem_mid.mpr ⟨nbr_mem e,fun m => hz (C.sides ha m)⟩⟩
  have j : (C.mid G a).card ≤ ∑ x ∈ C.B, (C.mid G x).card :=
    single_le_sum (f:=fun x => (C.mid G x).card) (fun _ _ => Nat.zero_le _) ha
  have v := C.pure_mid D hi s b
  omega

lemma no_small_cycle (h : C.Whole) (large : 4 ≤ C.B.card) (sub : S ⊆ C.B)
    (triple : S.card=3) :
    ∃ x ∈ S, ∃ a ∈ S, x ≠ a ∧ ¬C.Side x a := by
  by_contra! no
  have pos : S.Nonempty := card_pos.mp (by omega)
  have u : C.B ⊆ S := by
    apply h S sub pos
    intro x hx
    have w : S.erase x ⊆ ({C.step x,C.prev x} : Patch) := by
      intro a ha
      obtain ⟨n,h'⟩ := mem_erase.mp ha
      simpa only [mem_insert,mem_singleton,Side] using no _ hx _ h' n.symm
    have e : S.erase x = ({C.step x,C.prev x} : Patch) := by
      apply eq_of_subset_of_card_le w
      rw [card_erase_of_mem hx,triple]
      simpa using card_insert_le (C.step x) ({C.prev x}:Patch)
    have q : ({C.step x,C.prev x} : Patch) ⊆ S := e ▸ erase_subset x S
    exact ⟨q (by simp),q (by simp)⟩
  have v := card_le_card u
  omega

lemma pay_one (_hx : x ∈ C.B) (u : x ∈ S) (v : a ∈ S) (pa : a ∈ P) (g : G x a)
    (n : ¬C.Side x a) : 1 ≤ tickets S x (C.mid G x) :=
  card_pos.mpr ⟨a,mem_filter.mpr ⟨C.mem_mid.mpr ⟨mem_nbr.mpr ⟨pa,g⟩,n⟩,u,v⟩⟩

lemma pay_two (sub : S ⊆ P) (triple : S.card=3) (touch : ∃ x ∈ S, x ∈ C.B)
    (clique : ∀ x ∈ S, ∀ a ∈ S, x ≠ a → G x a)
    (h : C.Whole) (large : 4 ≤ C.B.card) : 2 ≤ book C.B (C.mid G) S := by
  let f := fun x => tickets S x (C.mid G x)
  have split (x a) (u : x ∈ C.B) (v : a ∈ C.B) (n : x ≠ a) (p : 1 ≤ f x) (q : 1 ≤ f a) :
      2 ≤ book C.B (C.mid G) S :=
    (show 2 ≤ f x + f a by omega).trans (pair_count u v n)
  by_cases g : S ⊆ C.B
  · obtain ⟨x,hx,a,ha,n,w⟩ := C.no_small_cycle h large g triple
    exact split x a (g hx) (g ha) n (C.pay_one (g hx) hx ha (sub ha) (clique _ hx _ ha n) w)
      (C.pay_one (g ha) ha hx (sub hx) (clique _ ha _ hx n.symm)
        (fun m => w (C.side_symm (g ha) m)))
  obtain ⟨z,hz,out⟩ := not_subset.mp g
  have lower (x) (hx : x ∈ S) (u : x ∈ C.B) : 1 ≤ f x :=
    C.pay_one u hx hz (sub hz) (clique _ hx _ hz (fun e => out (e ▸ u)))
      (fun m => out (C.sides u m))
  obtain ⟨x,hx,u⟩ := touch
  by_cases r : ∃ a ∈ S, a ∈ C.B ∧ x ≠ a
  · obtain ⟨a,ha,v,n⟩ := r
    exact split x a u v n (lower _ hx u) (lower _ ha v)
  have j : S.erase x ⊆ ((C.mid G x).filter fun a => x ∈ S ∧ a ∈ S) := by
    intro a ha
    obtain ⟨n,ha⟩ := mem_erase.mp ha
    exact mem_filter.mpr ⟨C.mem_mid.mpr ⟨mem_nbr.mpr ⟨sub ha,clique _ hx _ ha n.symm⟩,
      fun m => r ⟨a,ha,C.sides u m,n.symm⟩⟩,hx,ha⟩
  have l : 2 ≤ f x := by
    have e := card_le_card j
    rw [card_erase_of_mem hx,triple] at e
    exact e
  exact l.trans (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) u)

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def fullIn (P Q : Patch) (G : Graph) :=
  ∀ y ∈ Q, (ringAt P y).card = 3 →
    ∀ x ∈ ringAt P y, ∀ a ∈ ringAt P y, x ≠ a → G x a

variable {P Q : Patch} {t : ℝ} {G : Graph}
lemma unit_full (hp : sep P) : fullIn P Q unitLink :=
  fun _ _ n _ hx _ ha d => full_edge hp n hx ha d
lemma share_full : fullIn P Q (share Q) :=
  fun _ hy _ _ hx _ ha n => share_edge hy hx ha n

namespace Circuit
variable (C : Circuit P (onSet P G) (ang t))

lemma ring_core (y) : ringAt C.core y = ringAt P y \ C.B := by
  ext x
  simp only [ringAt,mem_filter,C.mem_core,mem_sdiff]
  tauto

lemma hit_tri (hp : sep P) (cl : fullIn P Q G) (h : C.Whole) (large : 4 ≤ C.B.card)
    (y) (hy : y ∈ Q) : 2*((ringAt P y).card-2) ≤
    2*((ringAt C.core y).card-2)+book C.B (C.mid G) (ringAt P y) := by
  have m := ring_le hp y
  by_cases e : (ringAt P y).card = 3
  · by_cases j : ∃ x ∈ ringAt P y, x ∈ C.B
    · have a := C.pay_two (ring_sub _ _) e j (cl y hy e) h large
      omega
    have a : ringAt C.core y = ringAt P y := by
      rw [C.ring_core]
      ext x
      exact ⟨fun k => (mem_sdiff.mp k).1,fun k => mem_sdiff.mpr ⟨k,fun f => j ⟨x,k,f⟩⟩⟩
    rw [a];omega
  omega

theorem triangles_lost (L : Pair P Q) (D : Drawing P (onSet P G))
    (hi : Set.InjOn (ht t) P) (s : thin P t G) (cl : fullIn P Q G)
    (h : Firm P (onSet P G)) (b : C.balanced) (u : C.Whole) (m : C.core.Nonempty) :
    tri P Q + 3 ≤ tri C.core Q + C.B.card := by
  have v := C.four D hi s b h m
  have a := sum_le_sum (C.hit_tri L.lower cl u v)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at a
  have j := L.book_le C.sub (N:=C.mid G) (fun x hx y hy => by
    have k := nbr_edge (C.sub hx) (C.mem_mid.mp hy).1
    exact ⟨k.2.1,(D.ends k).2.2⟩)
  have w := C.pure_mid D hi s b
  unfold tri quota
  omega

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def active (P Q : Patch) (x : Pt) := Q.filter fun y =>
    x ∈ ringAt P y ∧ 2 ≤ (ringAt P y).card
def edgeMark (P : Patch) (a y : Pt) := (ringAt P y).card = 2 ∧ a ∈ ringAt P y
def marks (P Q : Patch) (x a : Pt) := (active P Q x).filter (edgeMark P a)

variable {P Q : Patch} {t : ℝ} {x y a b : Pt}
@[simp] lemma mem_active : y ∈ active P Q x ↔
    y ∈ Q ∧ x ∈ ringAt P y ∧ 2 ≤ (ringAt P y).card := mem_filter
@[simp] lemma mem_marks : y ∈ marks P Q x a ↔ y ∈ active P Q x ∧ edgeMark P a y := mem_filter
lemma active_small (hq : sep Q) (x) : (active P Q x).card ≤ 3 := by
  refine (card_le_card (show active P Q x ⊆ ringAt Q x from ?_)).trans (ring_le hq x)
  intro y hy
  obtain ⟨k,h,_⟩ := mem_active.mp hy
  exact mem_filter.mpr ⟨k,ring_eq h⟩

lemma active_sum (L : Pair P Q) :
    (∑ x ∈ P, (active P Q x).card) + tri P Q = 2*extra P Q := by
  have k (x) : (active P Q x).card = ∑ y ∈ Q, if x ∈ ringAt P y ∧ 2 ≤ (ringAt P y).card
      then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one];rfl
  simp only [k]
  rw [sum_comm]
  unfold tri extra quota
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases d : 2 ≤ (ringAt P y).card
  · have v := ring_le L.lower y
    simp only [d,and_true,← sum_filter,sum_const,smul_eq_mul,mul_one,
      show P.filter (· ∈ ringAt P y) = ringAt P y by
        ext x;simp only [mem_filter];exact ⟨And.right,fun h => ⟨ring_sub _ _ h,h⟩⟩]
    omega
  simp only [d,and_false,if_false,sum_const_zero]
  omega

lemma active_other (h : y ∈ active P Q x) : ∃ a ∈ ringAt P y, x ≠ a := by
  obtain ⟨_,u,v⟩ := mem_active.mp h
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < ((ringAt P y).erase x).card by
    rw [card_erase_of_mem u]; omega)
  exact ⟨a,(mem_erase.mp m).2,(mem_erase.mp m).1.symm⟩

lemma active_avoid (h : y ∈ active P Q x) (n : x ≠ a) (j : ¬edgeMark P a y) :
    ∃ z ∈ ringAt P y, x ≠ z ∧ a ≠ z := by
  obtain ⟨_,u,v⟩ := mem_active.mp h
  by_cases e : a ∈ ringAt P y
  · have k : (ringAt P y).card ≠ 2 := fun m => j ⟨m,e⟩
    obtain ⟨z,w⟩ := card_pos.mp (show 0 < (((ringAt P y).erase x).erase a).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,e⟩),card_erase_of_mem u];omega)
    obtain ⟨za,w⟩ := mem_erase.mp w
    obtain ⟨zx,w⟩ := mem_erase.mp w
    exact ⟨z,w,zx.symm,za.symm⟩
  obtain ⟨z,w,m⟩ := active_other h
  exact ⟨z,w,m,fun k => e (k ▸ w)⟩

lemma active_link (h : y ∈ active P Q x) (ha : a ∈ ringAt P y) (n : x ≠ a) :
    onSet P (share Q) x a := by
  obtain ⟨v,u,_⟩ := mem_active.mp h
  exact ⟨ring_sub _ _ u,ring_sub _ _ ha,share_edge v u ha n⟩

lemma marks_count (L : Pair P Q) (hx : x ∈ P) (ha : a ∈ P) (n : x ≠ a) :
    (marks P Q x a).card ≤ 1 := by
  refine (card_le_card ?_).trans (L.common_le hx ha n)
  intro y hy
  obtain ⟨u,_,m⟩ := mem_marks.mp hy
  obtain ⟨v,k,_⟩ := mem_active.mp u
  exact mem_filter.mpr ⟨v,k,m⟩

lemma active_height (hi : Set.InjOn (ht t) (P ∪ Q : Patch)) (h : y ∈ active P Q x) :
    ht t x ≠ ht t y := by
  obtain ⟨v,u,_⟩ := mem_active.mp h
  apply diff_ht hi (mem_union_left _ (ring_sub _ _ u)) (mem_union_right _ v)
  intro e
  have q := ring_eq u
  rw [e,sq_refl] at q
  norm_num at q

lemma active_gap (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (h : y ∈ active P Q x) (k : b ∈ active P Q x) (n : y ≠ b) :
    cosd (ang t x y) (ang t x b) ≤ limitCos 4 := by
  obtain ⟨v,u,_⟩ := mem_active.mp h
  obtain ⟨r,w,_⟩ := mem_active.mp k
  exact gap_upper (active_height hi h) (active_height hi k) (ring_eq u) (ring_eq w)
    (L.upper _ v _ r n)

lemma height_lower (hi : Set.InjOn (ht t) (P ∪ Q : Patch)) : Set.InjOn (ht t) P :=
  fun _ hx _ hy => hi (mem_union_left _ hx) (mem_union_left _ hy)

lemma active_near (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (h : y ∈ active P Q x) (ha : a ∈ ringAt P y) (n : x ≠ a) :
    limitCos 1 ≤ cosd (ang t x a) (ang t x y) := by
  have e := active_link h ha n
  exact near_center (L.drawV.hne (height_lower hi) e) (active_height hi h)
    (L.lower _ e.1 _ e.2.1 n) (ring_eq (mem_active.mp h).2.1) (ring_eq ha)

lemma active_far (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (h : y ∈ active P Q x) (e : onSet P unitLink x a) :
    cosd (ang t x a) (ang t x y) ≤ limitCos 1 :=
  gap_edge (L.drawU.hne (height_lower hi) e) (active_height hi h) e.2.2
    (ring_eq (mem_active.mp h).2.1) (L.dist _ e.2.1 _ (mem_active.mp h).1)

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

lemma cosd_strict {r s : ℝ} (h : s < r) (k : r-s ≤ 6) : cosd r s < 1 := by
  have l := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
    ((mul_le_mul_of_nonneg_right k pos_tick.le).trans_eq six_tick)
    (mul_pos (sub_pos.mpr h) pos_tick)
  rwa [Real.cos_zero] at l

lemma cosd_turn {r s : ℝ} (h : s < r) (k : r-s < 12) : cosd r s < 1 := by
  rcases le_or_gt (r-s) 6 with m|m
  · exact cosd_strict h m
  rw [cosd_comm,← cosd_next]
  exact cosd_strict (by linarith) (by linarith)

lemma Lift.unique {o a r s : ℝ} (u : Lift o a r) (v : Lift o a s)
    (i : r-s < 12) (j : s-r < 12) : r=s := by
  have h : cosd r s = 1 := (u.pair v).trans (cosd_refl a)
  rcases lt_trichotomy r s with l|l|l
  · exact ((cosd_turn l j).ne ((cosd_comm _ _).trans h)).elim
  · exact l
  · exact ((cosd_turn l i).ne h).elim

variable {P Q : Patch} {t : ℝ} {x a y z : Pt} {r : ℝ}

namespace Circuit
variable (C : Circuit P (onSet P (joint Q)) (ang t))
def valid (x y : Pt) (r : ℝ) := Lift (C.origin x) (ang t x y) r ∧ -1 ≤ r ∧ r ≤ C.width x+1

lemma valid_close (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (h : y ∈ active P Q x) (ha : a ∈ ringAt P y) (n : x ≠ a) :
    ∃ r, C.valid x y r ∧ C.coordinate x a-1 ≤ r ∧ r ≤ C.coordinate x a+1 := by
  have p := height_lower hi
  obtain ⟨l,u⟩ := C.in_sector L.drawH p hx (nbr_included share_in (active_link h ha n))
  have v := (C.position x a).near (ang_range (L.drawH.hne p (C.gap _ hx).2.1))
    (ang_range (active_height hi h)) l (lt_of_le_of_lt u (C.width_lt L.drawH p hx))
    (active_near L hi h ha n)
  obtain ⟨s,j,w,z⟩ := v
  exact ⟨s,⟨j,by linarith,by linarith⟩,w,z⟩

lemma every_active (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (h : y ∈ active P Q x) : ∃ r, C.valid x y r := by
  obtain ⟨a,ha,n⟩ := active_other h
  obtain ⟨s,u,_⟩ := C.valid_close L hi hx h ha n
  exact ⟨s,u⟩

lemma narrow (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (h : y ∈ active P Q x) (w : C.width x < 10)
    (u : C.valid x y r) (ha : a ∈ ringAt P y) (n : x ≠ a) :
    C.coordinate x a-1 ≤ r ∧ r ≤ C.coordinate x a+1 := by
  obtain ⟨s,v,k⟩ := C.valid_close L hi hx h ha n
  have e := u.1.unique v.1 (by linarith only [u.2.2,v.2.1,w]) (by linarith only [u.2.1,v.2.2,w])
  rwa [e]

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P Q : Patch} {t : ℝ} {x a y : Pt} {r : ℝ}
namespace Circuit
variable (C : Circuit P (onSet P (joint Q)) (ang t))

/-- Unless a two-contact center uses the boundary side itself, there
is another ray in the sector at distance at least one from that side.
The center direction must have at least the same minimum clearance. -/
lemma clearance (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (h : y ∈ active P Q x) (w : C.width x < 10)
    (u : C.valid x y r) (g : onSet P (joint Q) x a) (k : ¬edgeMark P a y) :
    (1 ≤ r-C.coordinate x a ∨ 1 ≤ C.coordinate x a-r) ∧
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ C.width x ∧ s-1 ≤ r ∧ r ≤ s+1 ∧
      (1 ≤ s-C.coordinate x a ∨ 1 ≤ C.coordinate x a-s)) := by
  obtain ⟨b,hb,n,m⟩ := active_avoid h (L.drawH.ends g).2.2 k
  have p := height_lower hi
  have v := active_link h hb n
  have j := nbr_included share_in v
  obtain ⟨l,d⟩ := C.in_sector L.drawH p hx j
  obtain ⟨f,e⟩ := C.narrow L hi hx h w u hb n
  have gap := (C.position x b).either (C.position x a) (L.drawH.spread p j g m.symm)
    (by norm_num)
  refine ⟨?_,C.coordinate x b,l,d,f,e,gap⟩
  rcases g.2.2 with q|q
  · exact Or.symm ((C.position x a).either u.1 (active_far L hi h ⟨g.1,g.2.1,q⟩) (by norm_num))
  have pair := (C.position x b).either (C.position x a)
    (L.thinV p v ⟨g.1,g.2.1,q⟩ m.symm) (by norm_num)
  rcases pair with a|b
  · exact Or.inl (by linarith only [f,a])
  · exact Or.inr (by linarith only [e,b])

lemma left_guard (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (h : y ∈ active P Q x) (w : C.width x < 10)
    (u : C.valid x y r) (k : ¬edgeMark P (C.step x) y) : 1 ≤ r := by
  have z := C.clearance L hi hx h w u (C.gap _ hx).2.1 k
  rw [C.at_next] at z
  obtain ⟨j,s,l,_,v,_,a|a⟩ := z <;> rcases j with p|p <;> linarith
lemma right_guard (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (h : y ∈ active P Q x) (w : C.width x < 10)
    (u : C.valid x y r) (k : ¬edgeMark P (C.prev x) y) : r ≤ C.width x-1 := by
  have z := C.clearance L hi hx h w u (C.gap _ hx).1 k
  rw [C.at_back] at z
  obtain ⟨j,s,_,d,_,e,a|a⟩ := z <;> rcases j with p|p <;> linarith

lemma limits (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (h : y ∈ active P Q x) (w : C.width x < 10)
    (u : C.valid x y r) :
    1-2*((marks P Q x (C.step x)).card:ℝ) ≤ r ∧
    r ≤ C.width x-1+2*((marks P Q x (C.prev x)).card:ℝ) := by
  have e (a) (j : edgeMark P a y) : 1 ≤ ((marks P Q x a).card:ℝ) := by
    have m : 1 ≤ (marks P Q x a).card := card_pos.mpr ⟨y,mem_marks.mpr ⟨h,j⟩⟩
    exact_mod_cast m
  constructor
  · by_cases k : edgeMark P (C.step x) y
    · linarith only [u.2.1,e _ k]
    exact le_trans (sub_le_self _ (by positivity)) (C.left_guard L hi hx h w u k)
  by_cases k : edgeMark P (C.prev x) y
  · linarith only [u.2.2,e _ k]
  exact le_trans (C.right_guard L hi hx h w u k) (le_add_of_nonneg_right (by positivity))

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P Q : Patch} {t : ℝ} {x a y : Pt}
namespace Circuit
variable (C : Circuit P (onSet P (joint Q)) (ang t))

def light (x y : Pt) := edgeMark P (C.step x) y ∨ edgeMark P (C.prev x) y
def weight (x y : Pt) := if C.light x y then (1:ℕ) else 2
def loadAt (x : Pt) := ∑ y ∈ active P Q x, C.weight x y

lemma single_mark (L : Pair P Q) (hx : x ∈ C.B) (h : y ∈ active P Q x)
    (e : edgeMark P (C.step x) y) (j : edgeMark P (C.prev x) y) : False := by
  obtain ⟨g,k,n,_⟩ := C.gap x hx
  have a := (L.drawH.ends g).2.2
  have b := (L.drawH.ends k).2.2
  have u := (mem_active.mp h).2.1
  have s : ({x,C.prev x,C.step x} : Patch) ⊆ ringAt P y := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact u
    · exact j.2
    · exact e.2
  have r : 3 ≤ (ringAt P y).card := by simpa [a,b,n] using card_le_card s
  exact (by omega : (ringAt P y).card ≠ 2) e.1

lemma weight_balance (L : Pair P Q) (hx : x ∈ C.B) :
    C.loadAt x + (marks P Q x (C.step x)).card + (marks P Q x (C.prev x)).card =
      2*(active P Q x).card := by
  have u (a) : (marks P Q x a).card =
      ∑ y ∈ active P Q x, if edgeMark P a y then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one];rfl
  have e (y) (hy : y ∈ active P Q x) :
      C.weight x y + (if edgeMark P (C.step x) y then 1 else 0) +
      (if edgeMark P (C.prev x) y then 1 else 0) = 2 := by
    by_cases a : edgeMark P (C.step x) y
    · have b : ¬edgeMark P (C.prev x) y := C.single_mark L hx hy a
      simp [weight,light,a,b]
    by_cases b : edgeMark P (C.prev x) y <;> simp [weight,light,a,b]
  rw [loadAt,u,u,← sum_add_distrib,← sum_add_distrib,sum_congr rfl e,sum_const,smul_eq_mul,mul_comm]

lemma marks_one (L : Pair P Q) (hx : x ∈ C.B) :
    (marks P Q x (C.step x)).card ≤ 1 ∧ (marks P Q x (C.prev x)).card ≤ 1 :=
  ⟨marks_count L (C.sub hx) (C.sub (C.next x hx)) (L.drawH.ends (C.gap _ hx).2.1).2.2,
    marks_count L (C.sub hx) (C.sub (C.back x hx)) (L.drawH.ends (C.gap _ hx).1).2.2⟩

lemma active_bound (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch)) (hx : x ∈ C.B) :
    4*((active P Q x).card:ℝ) ≤ C.width x+2+
    2*((marks P Q x (C.step x)).card:ℝ)+2*((marks P Q x (C.prev x)).card:ℝ) := by
  by_cases m : (active P Q x).Nonempty
  · rcases lt_or_ge (C.width x) 10 with w|w
    · have p (y) (h : y ∈ active P Q x) := C.every_active L hi hx h
      choose! f ok using p
      have u : 4*(((active P Q x).card:ℝ)-1) ≤
          (C.width x-1+2*((marks P Q x (C.prev x)).card:ℝ)) -
          (1-2*((marks P Q x (C.step x)).card:ℝ)) := by
        apply interval_bound _ f _ m
        · intro a ha b hb n l
          exact (ok _ hb).1.gap (ok _ ha).1 (active_gap L hi hb ha n) l (by norm_num)
        exact fun y hy => C.limits L hi hx hy w (ok y hy)
      linarith only [u]
    have s : ((active P Q x).card:ℝ) ≤ 3 := by exact_mod_cast active_small L.upper x
    linarith [Nat.cast_nonneg (α:=ℝ) (marks P Q x (C.prev x)).card,
      Nat.cast_nonneg (α:=ℝ) (marks P Q x (C.step x)).card]
  rw [not_nonempty_iff_eq_empty.mp m,card_empty,Nat.cast_zero,mul_zero]
  have s := C.width_ge L.drawH (height_lower hi) hx
  linarith [Nat.cast_nonneg (α:=ℝ) (marks P Q x (C.prev x)).card,
    Nat.cast_nonneg (α:=ℝ) (marks P Q x (C.step x)).card]

lemma weight_bound (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch)) (hx : x ∈ C.B) :
    2*(C.loadAt x:ℝ) ≤ C.width x+2 := by
  have u := C.weight_balance L hx
  have v := congrArg (Nat.cast (R:=ℝ)) u
  push_cast at v
  linarith only [v,C.active_bound L hi hx]

lemma convex (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) (w : C.width x < 6) : (active P Q x).card ≤ 2 := by
  obtain ⟨a,b⟩ := C.marks_one L hx
  have l : ((marks P Q x (C.step x)).card:ℝ) ≤ 1 := by exact_mod_cast a
  have r : ((marks P Q x (C.prev x)).card:ℝ) ≤ 1 := by exact_mod_cast b
  have m : ((active P Q x).card:ℝ) < 3 := by linarith only [C.active_bound L hi hx,w,l,r]
  have j : (active P Q x).card < 3 := by exact_mod_cast m
  omega

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P Q : Patch} {t : ℝ} {x a y : Pt}

def room (P Q : Patch) : Prop := 2*extra P Q + 3 ≤ 3*P.card + tri P Q

namespace Circuit
variable (C : Circuit P (onSet P (joint Q)) (ang t))

/-- Each convex vertex misses one incident center. The factor five
uses the lower bound of one unit on every interior angle. -/
lemma at_vertex (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch))
    (hx : x ∈ C.B) : 5*((active P Q x).card:ℝ) ≤ 9+C.width x := by
  rcases lt_or_ge (C.width x) 6 with w|w
  · have s : ((active P Q x).card:ℝ) ≤ 2 := by exact_mod_cast C.convex L hi hx w
    linarith only [s,C.width_ge L.drawH (height_lower hi) hx]
  have s : ((active P Q x).card:ℝ) ≤ 3 := by exact_mod_cast active_small L.upper x
  linarith only [s,w]

lemma capacity (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch)) (b : C.balanced) :
    room P Q := by
  have a := sum_le_sum (s:=C.B) fun x hx => C.at_vertex L hi (x:=x) hx
  unfold balanced at b
  rw [← mul_sum,sum_add_distrib,b,sum_const,nsmul_eq_mul] at a
  have u : 5*(∑ x ∈ C.B, (active P Q x).card)+12 ≤ 15*C.B.card := by
    have v : 5*(∑ x ∈ C.B, ((active P Q x).card:ℝ))+12 ≤ 15*(C.B.card:ℝ) := by
      linarith only [a]
    exact_mod_cast v
  have k : (∑ x ∈ C.core, (active P Q x).card) ≤ C.core.card*3 := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=C.core) (fun x _ =>
      active_small (P:=P) L.upper x)
  have m : (∑ x ∈ C.core, (active P Q x).card) + (∑ x ∈ C.B, (active P Q x).card) =
      ∑ x ∈ P, (active P Q x).card := sum_sdiff C.sub
  have j := active_sum L
  have l := C.core_size
  unfold room
  omega

lemma total_load (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch)) (b : C.balanced) :
    (∑ x ∈ C.B, C.loadAt x) + 6 ≤ 4*C.B.card := by
  have a := sum_le_sum (s:=C.B) fun x hx => C.weight_bound L hi (x:=x) hx
  unfold balanced at b
  rw [← mul_sum,sum_add_distrib,b,sum_const,nsmul_eq_mul] at a
  have w : (∑ x ∈ C.B, (C.loadAt x:ℝ)) + 6 ≤ 4*(C.B.card:ℝ) := by linarith only [a]
  exact_mod_cast w

def charge (y x : Pt) : ℕ := if y ∈ active P Q x then C.weight x y else 0

lemma total_charge :
    (∑ y ∈ Q, ∑ x ∈ C.B, C.charge y x) = ∑ x ∈ C.B, C.loadAt x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [loadAt,show active P Q x = Q.filter (fun y => y ∈ active P Q x) by
    ext y;simp [mem_active]]
  simp only [sum_filter,charge]

lemma light_pair (L : Pair P Q) (hx : x ∈ C.B) (v : y ∈ active P Q x) (u : C.light x y) :
    (ringAt P y).card = 2 ∧ 2 ≤ ∑ a ∈ C.B, C.charge y a := by
  have f (a) (ha : a ∈ C.B) (g : onSet P (joint Q) x a) (c : edgeMark P a y) :
      (ringAt P y).card = 2 ∧ 2 ≤ ∑ a ∈ C.B, C.charge y a := by
    have d := pair_count (f:=C.charge y) hx ha (L.drawH.ends g).2.2
    have m : y ∈ active P Q a := mem_active.mpr ⟨(mem_active.mp v).1,c.2,c.1.ge⟩
    refine ⟨c.1,le_trans ?_ d⟩
    rw [charge,charge,if_pos v,if_pos m,weight,weight,if_pos u]
    split <;> decide
  rcases u with q|q
  · exact f _ (C.next _ hx) (C.gap _ hx).2.1 q
  exact f _ (C.back _ hx) (C.gap _ hx).1 q

lemma charge_center (L : Pair P Q) (y) (hy : y ∈ Q) :
    2*((ringAt P y).card-1) ≤ 2*((ringAt C.core y).card-1)+(∑ x ∈ C.B, C.charge y x) := by
  by_cases k : 2 ≤ (ringAt P y).card
  · by_cases l : ∃ x ∈ C.B, y ∈ active P Q x ∧ C.light x y
    · obtain ⟨x,hx,v,u⟩ := l
      obtain ⟨m,n⟩ := C.light_pair L hx v u
      omega
    have j (x) (hx : x ∈ C.B) : C.charge y x = if x ∈ ringAt P y then 2 else 0 := by
      by_cases e : x ∈ ringAt P y
      · have a := mem_active.mpr ⟨hy,e,k⟩
        rw [charge,if_pos a,weight,if_neg (fun r => l ⟨x,hx,a,r⟩),if_pos e]
      have a : y ∉ active P Q x := fun t => e (mem_active.mp t).2.1
      rw [charge,if_neg a,if_neg e]
    rw [sum_congr rfl j,← sum_filter,sum_const,smul_eq_mul,
      show C.B.filter (· ∈ ringAt P y) = ringAt P y ∩ C.B by ext z; simp [and_comm],
      C.ring_core]
    have u := card_sdiff_add_card_inter (ringAt P y) C.B
    omega
  omega

theorem extra_lost (L : Pair P Q) (hi : Set.InjOn (ht t) (P ∪ Q : Patch)) (b : C.balanced) :
    extra P Q + 3 ≤ extra C.core Q + 2*C.B.card := by
  have u := sum_le_sum (C.charge_center L)
  rw [← mul_sum,sum_add_distrib,← mul_sum,C.total_charge] at u
  have k := C.total_load L hi b
  unfold extra quota
  omega

end Circuit
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

structure Cut (P : Patch) (G : Graph) (A B : Patch) : Prop where
  union : A ∪ B = P
  small : (A ∩ B).card ≤ 1
  first : A.card < P.card
  second : B.card < P.card
  apart : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬G x y

variable {P A B Z : Patch} {G : Graph} {x y : Pt}

lemma cut_level (small : Z.card ≤ 1) (f : Pt → ℝ)
    (u : ∀ c d, onSet P G c d → c ∉ Z → d ∉ Z → f c=f d)
    (hx : x ∈ P) (hy : y ∈ P) (a : x ∉ Z) (b : y ∉ Z) (ne : f x ≠ f y) :
    ∃ A B, Cut P G A B := by
  let U := P.filter fun c => c ∈ Z ∨ f c=f x
  let V := P.filter fun c => c ∈ Z ∨ f c≠f x
  refine ⟨U,V,?_,?_,?_,?_,?_⟩
  · ext c
    simp only [U,V,mem_union,mem_filter];tauto
  · apply le_trans _ small
    apply card_le_card
    intro c hc
    simp only [U,V,mem_inter,mem_filter] at hc
    tauto
  · apply card_lt_card
    refine ⟨filter_subset _ _,fun e => ?_⟩
    exact (mem_filter.mp (e hy)).2.elim b ne.symm
  · apply card_lt_card
    refine ⟨filter_subset _ _,fun e => ?_⟩
    exact (mem_filter.mp (e hx)).2.elim a (fun n => n rfl)
  · intro c hc cv d hd du g
    obtain ⟨p,k⟩ := mem_filter.mp hc
    obtain ⟨q,l⟩ := mem_filter.mp hd
    have m : c ∉ Z := fun w => cv (mem_filter.mpr ⟨p,Or.inl w⟩)
    have n : d ∉ Z := fun w => du (mem_filter.mpr ⟨q,Or.inl w⟩)
    exact l.resolve_left n ((u _ _ ⟨p,q,g⟩ m n).symm.trans (k.resolve_left m))

lemma complete_or_cut (size : 3 ≤ P.card) (D : Drawing P (onSet P G)) :
    Firm P (onSet P G) ∨ ∃ A B, Cut P G A B := by
  by_cases h : ∃ A B, Cut P G A B
  · exact Or.inr h
  have conn (f : Pt → ℝ) (k : ∀ c d, onSet P G c d → f c=f d) :
      ∀ x ∈ P, ∀ y ∈ P, f x=f y := by
    intro x hx y hy
    by_contra n
    exact h (cut_level (G:=G) (Z:=∅) (by simp) f (fun c d e _ _ => k _ _ e)
      hx hy (notMem_empty _) (notMem_empty _) n)
  have away (z) (hz : z ∈ P) (f : Pt → ℝ)
      (k : ∀ c d, onSet P G c d → c ≠ z → d ≠ z → f c=f d) :
      ∀ x ∈ P, ∀ y ∈ P, x ≠ z → y ≠ z → f x=f y := by
    intro x hx y hy a b
    by_contra n
    exact h (cut_level (G:=G) (Z:={z}) (by simp) f
      (fun c d e p q => k _ _ e (by simpa using p) (by simpa using q))
      hx hy (by simpa using a) (by simpa using b) n)
  refine Or.inl ⟨conn,away,?_⟩
  intro x hx
  have one : ∃ y, onSet P G x y := by
    by_contra! no
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (P.erase x).card by
      rw [card_erase_of_mem hx];omega)
    obtain ⟨n,pa⟩ := mem_erase.mp ha
    have k (c d : Pt) (e : onSet P G c d) : bit (c=x) = bit (d=x) := by
      have u : c ≠ x := by intro p;subst c;exact no _ e
      have v : d ≠ x := by intro p;subst d;exact no _ (D.symm e)
      rw [bit_false u,bit_false v]
    have u := conn (fun c => bit (c=x)) k x hx a pa
    rw [bit_true rfl,bit_false n] at u
    norm_num at u
  obtain ⟨y,g⟩ := one
  obtain ⟨_,hy,n⟩ := D.ends g
  have second : ∃ z, onSet P G x z ∧ z ≠ y := by
    by_contra! no
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((P.erase x).erase y).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,hy⟩),card_erase_of_mem hx];omega)
    obtain ⟨m,ha⟩ := mem_erase.mp ha
    obtain ⟨p,pa⟩ := mem_erase.mp ha
    have k (c d : Pt) (e : onSet P G c d) (cy : c ≠ y) (dy : d ≠ y) :
        bit (c=x) = bit (d=x) := by
      have u : c ≠ x := by intro v;subst c;exact dy (no _ e)
      have v : d ≠ x := by intro t;subst d;exact cy (no _ (D.symm e))
      rw [bit_false u,bit_false v]
    have u := away y hy (fun c => bit (c=x)) k x hx a pa n m
    rw [bit_true rfl,bit_false p] at u
    norm_num at u
  obtain ⟨z,v,m⟩ := second
  exact ⟨y,z,g,v,m.symm⟩

namespace Cut
variable (h : Cut P G A B)
include h
lemma sizes : A.card+B.card = P.card+(A ∩ B).card := by
  rw [← h.union];exact (card_union_add_card_inter A B).symm
lemma left : A ⊆ P := h.union ▸ subset_union_left
lemma right : B ⊆ P := h.union ▸ subset_union_right
lemma positive : 0 < A.card ∧ 0 < B.card := by
  have := h.sizes;have := h.first;have := h.second;omega
lemma flip (D : Drawing P (onSet P G)) : Cut P G B A := by
  refine ⟨(union_comm _ _).trans h.union,by rw [inter_comm];exact h.small,h.second,h.first,?_⟩
  intro x hx u y hy v g
  exact h.apart _ hy v _ hx u (D.symm (show onSet P G x y from ⟨h.right hx,h.left hy,g⟩)).2.2
end Cut
end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P Q A B : Patch} {G E : Graph} {x y : Pt}
lemma sum_as_part (h : A ⊆ P) (f : Pt → ℕ) :
    (∑ x ∈ A, f x) = (∑ x ∈ P, if x ∈ A then f x else 0) := by
  rw [← sum_filter,show P.filter (· ∈ A) = A by
    ext x;exact ⟨fun u => (mem_filter.mp u).2,fun u => mem_filter.mpr ⟨h u,u⟩⟩]

namespace Cut
variable (c : Cut P G A B)
include c

lemma only (hx : x ∈ A) (j : x ∉ B) (i : included E G) :
    nbr P E x = nbr A E x := by
  refine Subset.antisymm ?_ (nbr_sub c.left _ _)
  intro a ha
  obtain ⟨p,k⟩ := mem_nbr.mp ha
  refine mem_nbr.mpr ⟨?_,k⟩
  rw [← c.union] at p
  exact (mem_union.mp p).elim id (fun h => by
    by_contra n;exact c.apart _ hx j _ h n (i k))

lemma common (hx : x ∈ A) (j : x ∈ B) (D : Drawing P (onSet P E)) :
    (nbr P E x).card = (nbr A E x).card + (nbr B E x).card := by
  have u : nbr P E x = nbr A E x ∪ nbr B E x := by
    rw [← c.union,nbr,nbr,nbr,filter_union]
  rw [u,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨l,e⟩ := mem_nbr.mp ha
  have r := (mem_nbr.mp hb).1
  have n := (D.ends (show onSet P E x a from ⟨c.left hx,c.left l,e⟩)).2.2
  exact n (card_le_one.mp c.small x (mem_inter.mpr ⟨hx,j⟩) a (mem_inter.mpr ⟨l,r⟩))

lemma add_bonds (D : Drawing P (onSet P E)) (i : included E G) :
    bonds P E = bonds A E + bonds B E := by
  have t : mass P E = mass A E + mass B E := by
    unfold mass
    rw [sum_as_part c.left,sum_as_part c.right,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [← c.union] at hx
    by_cases u : x ∈ A
    · by_cases v : x ∈ B
      · rw [if_pos u,if_pos v];exact c.common u v D
      rw [if_pos u,if_neg v,add_zero,c.only (E:=E) u v i]
    have v := (mem_union.mp hx).resolve_left u
    rw [if_neg u,if_pos v,zero_add]
    have r : nbr P E x = nbr B E x := by
      refine Subset.antisymm ?_ (nbr_sub c.right _ _)
      intro a ha
      obtain ⟨p,k⟩ := mem_nbr.mp ha
      refine mem_nbr.mpr ⟨?_,k⟩
      have w := (D.symm (show onSet P E x a from ⟨c.right v,p,k⟩)).2.2
      rw [← c.union] at p
      rcases mem_union.mp p with l|l
      · by_contra n;exact c.apart _ l n _ v u (i w)
      exact l
    rw [r]
  rw [← mass_even D,← mass_even (D.restrict c.left),← mass_even (D.restrict c.right)] at t
  omega

lemma clique (S : Patch) (sub : S ⊆ P)
    (w : ∀ x ∈ S, ∀ a ∈ S, x ≠ a → G x a) : S ⊆ A ∨ S ⊆ B := by
  by_cases l : S ⊆ A
  · exact Or.inl l
  right
  obtain ⟨b,hb,ba⟩ := not_subset.mp l
  have u := sub hb
  rw [← c.union] at u
  have bb := (mem_union.mp u).resolve_left ba
  intro x hx
  by_contra n
  have z := sub hx
  rw [← c.union] at z
  have k := (mem_union.mp z).resolve_right n
  exact c.apart _ k n _ bb ba (w _ hx _ hb (fun e => n (e ▸ bb)))

lemma add_quota {d : ℕ} (pos : 1 ≤ d)
    (j : ∀ y ∈ Q, d < (ringAt P y).card →
     ∀ x ∈ ringAt P y, ∀ a ∈ ringAt P y, x ≠ a → G x a) :
    quota P Q d = quota A Q d + quota B Q d := by
  unfold quota
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have a := ring_mono c.left y
  have b := ring_mono c.right y
  have m := card_le_card a
  have n := card_le_card b
  by_cases p : d < (ringAt P y).card
  · rcases c.clique _ (ring_sub _ _) (j y hy p) with e|e
    · have eq : ringAt P y = ringAt A y :=
        Subset.antisymm (fun _ h => mem_filter.mpr ⟨e h,(mem_filter.mp h).2⟩) a
      have r : ringAt B y ⊆ A ∩ B :=
        fun _ h => mem_inter.mpr ⟨e (b h),ring_sub _ _ h⟩
      have l := (card_le_card r).trans c.small
      rw [eq];omega
    have eq : ringAt P y = ringAt B y :=
      Subset.antisymm (fun _ h => mem_filter.mpr ⟨e h,(mem_filter.mp h).2⟩) b
    have r : ringAt A y ⊆ A ∩ B :=
      fun _ h => mem_inter.mpr ⟨ring_sub _ _ h,e (a h)⟩
    have l := (card_le_card r).trans c.small
    rw [eq];omega
  omega

lemma add_tri (L : Pair P Q) (f : fullIn P Q G) : tri P Q = tri A Q + tri B Q :=
  c.add_quota (by decide : 1 ≤ 2) fun y hy k => f y hy (by have := ring_le L.lower y;omega)
end Cut

lemma Cut.add_extra (c : Cut P (joint Q) A B) : extra P Q = extra A Q + extra B Q :=
  c.add_quota (le_refl 1) fun _ hy _ _ hx _ ha n => Or.inr (share_edge hy hx ha n)
end
end RimWalk

namespace RimWalk
open PlanePair Finset Shell
open scoped Classical
noncomputable section

/-- The perimeter is three times the number of points less the
number of bonds. The two estimates use different odd parameters. -/
structure Good (p e X : ℕ) : Prop where
  budget : e+3 ≤ 3*p
  safe : Safe (3*p-e) X
  area : Fits p (3*p-e) X

namespace Good
variable {p n m e a b X Y Z d : ℕ}

lemma basic (pos : 0 < p) (few : p ≤ 2) (u : e ≤ p-1) (g : 2*(3*p-e)+3 ≤ 3*X) :
    Good p e X := by
  have s : Safe (3*p-e) X := ⟨by omega,g⟩
  refine ⟨by omega,s,?_⟩
  by_cases h : p=1
  · subst p;exact single_fit s
  exact small_area s (by omega)

lemma glue (l : Good n a Y) (r : Good m b Z)
    (h : n+m=p+d) (small : d ≤ 1) (ad : e ≤ a+b)
    (g : 2*(3*p-e)+3 ≤ 3*X) (odd : X%2=1)
    (un : d=0 → Y+Z ≤ X+1) (cut : d=1 → Y+Z=X+3) : Good p e X := by
  have u := l.budget
  have v := r.budget
  have k : Safe (3*p-e) X := ⟨by omega,g⟩
  refine ⟨by omega,k,?_⟩
  rcases (show d=0 ∨ d=1 by omega) with q|q
  · have t := components l.safe r.safe k odd (by omega) (un q) l.area r.area
    rwa [show n+m=p by omega] at t
  have t := articulation (by omega : 0 < n) l.safe r.safe k odd
    (by omega) (cut q) l.area r.area
  rwa [show n+m-1=p by omega] at t

lemma shell (h : n+b=p) (bound : e+b+3 ≤ 3*p) (step : e+6 ≤ a+3*b)
    (g : 2*(3*p-e)+3 ≤ 3*X) (odd : X%2=1)
    (inner : 0 < n → Good n a Y ∧ Y+6 ≤ X) : Good p e X := by
  have s : Safe (3*p-e) X := ⟨by omega,g⟩
  refine ⟨by omega,s,?_⟩
  by_cases u : 0 < n
  · obtain ⟨j,l⟩ := inner u
    have z := j.budget
    exact after_peel s j.safe (by omega) h (by omega) l odd j.area
  exact small_area s (by omega)
end Good

variable {P Q : Patch} {E : Graph}

lemma few_bonds (D : Drawing P (onSet P E)) (few : P.card ≤ 2) :
    bonds P E ≤ P.card-1 := by
  have k (x) (hx : x ∈ P) : (nbr P E x).card ≤ P.card-1 := by
    have s : nbr P E x ⊆ P.erase x := by
      intro a ha
      have e := nbr_edge hx ha
      exact mem_erase.mpr ⟨(D.ends e).2.2.symm,e.2.1⟩
    exact (card_le_card s).trans_eq (card_erase_of_mem hx)
  have u := sum_le_sum k
  rw [sum_const,smul_eq_mul] at u
  have z := u.trans (Nat.mul_le_mul_right _ few)
  have v := mass_even D
  unfold mass at v
  omega

def combinedEdges (P Q : Patch) := max (bonds P unitLink) (bonds P (share Q))
def leftX (P Q : Patch) := 2*(P.card-tri P Q)+1
def rightX (P Q : Patch) := 2*(2*P.card-extra P Q)-1

lemma left_guard_num {p e f : ℕ} (u : 3*f ≤ e) :
    2*(3*p-e)+3 ≤ 3*(2*(p-f)+1) := by omega
lemma left_odd (P Q : Patch) : leftX P Q%2=1 := by unfold leftX;omega

lemma right_guard_num (L : Pair P Q) (r : room P Q) :
    2*(3*P.card-combinedEdges P Q)+3 ≤ 3*rightX P Q := by
  have m := L.bond_quota
  have h := L.quota_le
  unfold room at r
  unfold combinedEdges rightX
  omega

lemma room.space (r : room P Q) (L : Pair P Q) : extra P Q+2 ≤ 2*P.card := by
  have := L.quota_le
  unfold room at r
  omega
lemma room.odd (r : room P Q) (L : Pair P Q) : rightX P Q%2=1 := by
  have := r.space L
  unfold rightX;omega

lemma small_room (L : Pair P Q) (pos : 0 < P.card) (few : P.card ≤ 2) : room P Q := by
  have := few_bonds L.drawV few
  have := L.bond_quota
  unfold room;omega

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def kind (Q : Patch) (E : Graph) := E = unitLink ∨ E = share Q
variable {P Q A B : Patch} {E : Graph}

lemma kind.data (e : kind Q E) (L : Pair P Q) :
    Drawing P (onSet P E) ∧ (∀ t, Set.InjOn (ht t) P → thin P t E) ∧
    fullIn P Q E ∧ 3*tri P Q ≤ bonds P E := by
  rcases e with rfl|rfl
  · exact ⟨L.drawU,fun _ => L.thinU,unit_full L.lower,L.tri_le⟩
  have v := L.bond_quota
  have k := L.quota_le
  exact ⟨L.drawV,fun _ => L.thinV,share_full,by omega⟩

lemma Cut.join_left (c : Cut P E A B) (e : kind Q E) (L : Pair P Q)
    (u : Good A.card (bonds A E) (leftX A Q)) (v : Good B.card (bonds B E) (leftX B Q)) :
    Good P.card (bonds P E) (leftX P Q) := by
  obtain ⟨D,_,f,j⟩ := e.data L
  have a := c.add_bonds (E:=E) D (fun g => g)
  have r := c.add_tri L f
  have s := c.sizes
  have l := (e.data (L.restrict c.left)).2.2.2
  have m := (e.data (L.restrict c.right)).2.2.2
  have p := u.budget
  have q := v.budget
  apply Good.glue u v s c.small a.le (left_guard_num j) (left_odd _ _)
  · unfold leftX;omega
  · unfold leftX;omega

theorem left_area (L : Pair P Q) (ne : P.Nonempty) (e : kind Q E) :
    Good P.card (bonds P E) (leftX P Q) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    obtain ⟨D,s,f,k⟩ := e.data L
    have g := left_guard_num (p:=P.card) k
    rcases le_or_gt P.card 2 with few|size
    · exact Good.basic (card_pos.mpr ne) few (few_bonds D few) g
    rcases complete_or_cut size D with h|⟨A,B,c⟩
    · obtain ⟨t,hi⟩ := generic P
      obtain ⟨C,u,b⟩ := D.perimeter ne hi h
      obtain ⟨i,q⟩ := C.edge_bounds (E:=E) D hi (fun j => j) (s t hi) b D
      apply Good.shell (Y:=leftX C.core Q) C.core_size i q g (left_odd _ _)
      intro p
      have z : C.core ⊆ P := sdiff_subset
      have m := C.core_size
      have less : C.core ⊂ P := ssubset_iff_of_subset z |>.mpr (by
        obtain ⟨x,hx⟩ := C.pos
        exact ⟨x,C.sub hx,fun w => (C.mem_core.mp w).2 hx⟩)
      have j := ih _ less (L.restrict z) (card_pos.mp p)
      have v := C.triangles_lost L D hi (s t hi) f h b u (card_pos.mp p)
      have a := (e.data (L.restrict z)).2.2.2
      have w := j.budget
      exact ⟨j,by unfold leftX;omega⟩
    obtain ⟨p,q⟩ := c.positive
    have la : A ⊂ P := ⟨c.left,fun z => (not_le.mpr c.first) (card_le_card z)⟩
    have lb : B ⊂ P := ⟨c.right,fun z => (not_le.mpr c.second) (card_le_card z)⟩
    exact c.join_left e L (ih _ la (L.restrict c.left) (card_pos.mp p))
      (ih _ lb (L.restrict c.right) (card_pos.mp q))

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

def RightBound (P Q : Patch) :=
  room P Q ∧ Good P.card (combinedEdges P Q) (rightX P Q)

variable {P Q A B : Patch} {t : ℝ}

lemma Cut.join_right (c : Cut P (joint Q) A B) (L : Pair P Q)
    (u : RightBound A Q) (v : RightBound B Q) : RightBound P Q := by
  have x := c.add_bonds (E:=unitLink) L.drawU unit_in
  have y := c.add_bonds (E:=share Q) L.drawV share_in
  have a : combinedEdges P Q ≤ combinedEdges A Q + combinedEdges B Q := by
    unfold combinedEdges;omega
  have s := c.sizes
  have k := c.small
  have b := c.add_extra
  have f := c.add_tri L (fun _ hy _ _ hx _ ha n => Or.inr (share_edge hy hx ha n))
  have r : room P Q := by
    have l := u.1
    have m := v.1
    unfold room at *
    omega
  have l := u.1.space (L.restrict c.left)
  have j := v.1.space (L.restrict c.right)
  have p := r.space L
  refine ⟨r,Good.glue u.2 v.2 s k a (right_guard_num L r) (r.odd L) ?_ ?_⟩
  · unfold rightX;omega
  · unfold rightX;omega

lemma Circuit.both (C : Circuit P (onSet P (joint Q)) (ang t)) (L : Pair P Q)
    (hi : Set.InjOn (ht t) P) (b : C.balanced) :
    combinedEdges P Q+C.B.card+3 ≤ 3*P.card ∧
    combinedEdges P Q+6 ≤ combinedEdges C.core Q+3*C.B.card := by
  obtain ⟨m,n⟩ := C.edge_bounds (E:=unitLink) L.drawH hi unit_in (L.thinU hi) b L.drawU
  obtain ⟨p,q⟩ := C.edge_bounds (E:=share Q) L.drawH hi share_in (L.thinV hi) b L.drawV
  unfold combinedEdges
  omega

lemma right_small (L : Pair P Q) (pos : 0 < P.card) (few : P.card ≤ 2) : RightBound P Q := by
  have r := small_room L pos few
  exact ⟨r,Good.basic pos few (max_le (few_bonds L.drawU few) (few_bonds L.drawV few))
    (right_guard_num L r)⟩

theorem right_area (L : Pair P Q) (ne : P.Nonempty) : RightBound P Q := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases le_or_gt P.card 2 with few|size
    · exact right_small L (card_pos.mpr ne) few
    rcases complete_or_cut size L.drawH with h|⟨A,B,c⟩
    · obtain ⟨t,hi⟩ := generic (P ∪ Q)
      have p := height_lower hi
      obtain ⟨C,_,b⟩ := L.drawH.perimeter ne p h
      obtain ⟨i,q⟩ := C.both L p b
      have r := C.capacity L hi b
      refine ⟨r,Good.shell (Y:=rightX C.core Q) C.core_size i q (right_guard_num L r)
        (r.odd L) ?_⟩
      intro m
      have z : C.core ⊆ P := sdiff_subset
      have d := C.core_size
      have less : C.core ⊂ P := ssubset_iff_of_subset z |>.mpr (by
        obtain ⟨x,hx⟩ := C.pos
        exact ⟨x,C.sub hx,fun u => (C.mem_core.mp u).2 hx⟩)
      have k := L.restrict z
      have j := ih _ less k (card_pos.mp m)
      have a := j.1.space k
      have v := C.extra_lost L hi b
      exact ⟨j.2,by unfold rightX;omega⟩
    obtain ⟨p,q⟩ := c.positive
    have la : A ⊂ P := ⟨c.left,fun z => (not_le.mpr c.first) (card_le_card z)⟩
    have lb : B ⊂ P := ⟨c.right,fun z => (not_le.mpr c.second) (card_le_card z)⟩
    exact c.join_right L (ih _ la (L.restrict c.left) (card_pos.mp p))
      (ih _ lb (L.restrict c.right) (card_pos.mp q))

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P Q : Patch}

/-- The sharper of the two perimeter bounds may be used in both
estimates. This also preserves the number of pairs with a shared neighbor. -/
lemma both_areas (L : Pair P Q) (ne : P.Nonempty) :
    ∃ k : ℕ, k+bonds P unitLink ≤ 3*P.card ∧
    k+bonds P (share Q) ≤ 3*P.card ∧ extra P Q+1 ≤ 2*P.card ∧
    Shell.Fits P.card k (leftX P Q) ∧ Shell.Fits P.card k (rightX P Q) := by
  have u := left_area L ne (E:=unitLink) (Or.inl rfl)
  have v := left_area L ne (E:=share Q) (Or.inr rfl)
  obtain ⟨r,g⟩ := right_area L ne
  have n := r.space L
  have t := g.budget
  unfold combinedEdges at t
  refine ⟨3*P.card-combinedEdges P Q,by unfold combinedEdges;omega,
    by unfold combinedEdges;omega,by omega,?_,g.area⟩
  unfold combinedEdges
  rcases le_total (bonds P unitLink) (bonds P (share Q)) with a|a
  · rw [max_eq_right a];exact v.area
  · rw [max_eq_left a];exact u.area

lemma unit_score (L : Pair P Q) : count P P 1 / 2 = (bonds P unitLink:ℝ) := by
  have u : count P P 1 = (mass P unitLink:ℝ) := by
    simp only [count,mass_eq,unitLink,Nat.cast_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases e : sq x y = 1 <;> simp [e]
  rw [u,← mass_even L.drawU]
  push_cast
  ring

lemma total_contacts (L : Pair P Q) :
    ∃ r : ℕ, count P Q (1/3) = (r:ℝ) ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
    r ≤ 2*Q.card+tri P Q ∧ r ≤ Q.card+extra P Q := by
  let r := ∑ y ∈ Q, (ringAt P y).card
  have e : count P Q (1/3) = (r:ℝ) := by unfold r;rw [Nat.cast_sum,all_rings]
  have l := cross_left P Q L.upper
  have m := cross_right P Q L.lower
  rw [e] at l m
  have u (d : ℕ) : r ≤ Q.card*d+quota P Q d := by
    have a := sum_le_sum (s:=Q) fun y _ =>
      (show (ringAt P y).card ≤ d+((ringAt P y).card-d) by omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul] at a
    exact a
  exact ⟨r,e,by exact_mod_cast l,by exact_mod_cast m,by rw [mul_comm];exact u 2,
    by simpa using u 1⟩

/-- Both terms improve separately, at exactly the prescribed cardinalities. -/
theorem separate_comparison (L : Pair P Q) (pos : 0 < P.card) :
    ∃ A B : Interface.Tile, A.card=P.card ∧ B.card=Q.card ∧
    count P P 1/2 ≤ Interface.inside A ∧ count P Q (1/3) ≤ Interface.bonds A B := by
  obtain ⟨k,e,s,m,l,u⟩ := both_areas L (card_pos.mp pos)
  obtain ⟨r,v,a,b,c,d⟩ := total_contacts L
  obtain ⟨A,n,y,_,_,fill⟩ :=
    Shell.dominate pos e s L.bond_quota L.quota_le m l u
  obtain ⟨B,j,z⟩ := fill _ _ a b c d
  rw [unit_score L,v]
  exact ⟨A,B,n,j,le_trans (by exact_mod_cast le_max_left _ _) y,z⟩

theorem comparison (P Q : Patch) (pos : 0 < P.card) (hp : sep P) (hq : sep Q)
    (cross : ∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ sq x y) :
    ∃ A B : Interface.Tile, A.card=P.card ∧ B.card=Q.card ∧
      count P P 1/2 + count P Q (1/3) ≤ Interface.inside A + Interface.bonds A B := by
  obtain ⟨A,B,n,m,u,v⟩ := separate_comparison ⟨hp,hq,cross⟩ pos
  exact ⟨A,B,n,m,add_le_add u v⟩

end
end RimWalk

namespace RimWalk
open PlanePair Finset
open scoped Classical
noncomputable section

variable {P Q S : Patch}

lemma quota_right (P : Patch) (sub : S ⊆ Q) (d : ℕ) :
    quota P S d ≤ quota P Q d := sum_le_sum_of_subset sub
lemma Pair.omit (L : Pair P Q) (sub : S ⊆ Q) : Pair P S :=
  ⟨L.lower,fun _ hx _ hy => L.upper _ (sub hx) _ (sub hy),
    fun _ hx _ hy => L.dist _ hx _ (sub hy)⟩

/-- One fixed lower patch works simultaneously for every subset of
the upper sites. The upper patch may be filled anew. -/
theorem all_subsets (L : Pair P Q) (pos : 0 < P.card) :
    ∃ A : Interface.Tile, A.card=P.card ∧ count P P 1/2 ≤ Interface.inside A ∧
      (bonds P (share Q):ℝ) ≤ Interface.inside A ∧
      ∀ S ⊆ Q, ∃ B : Interface.Tile, B.card=S.card ∧
        count P S (1/3) ≤ Interface.bonds A B := by
  obtain ⟨k,e,s,m,l,u⟩ := both_areas L (card_pos.mp pos)
  obtain ⟨A,n,y,_,_,fill⟩ := Shell.dominate pos e s L.bond_quota L.quota_le m l u
  rw [unit_score L]
  refine ⟨A,n,le_trans (by exact_mod_cast le_max_left _ _) y,
    le_trans (by exact_mod_cast le_max_right _ _) y,?_⟩
  intro S sub
  obtain ⟨r,v,a,b,c,d⟩ := total_contacts (L.omit sub)
  rw [v]
  exact fill _ _ a b (c.trans (Nat.add_le_add_left (quota_right P sub 2) _))
    (d.trans (Nat.add_le_add_left (quota_right P sub 1) _))

end
end RimWalk

namespace TwoGoals
open PlanePair Finset RimWalk Shell
open scoped Classical
noncomputable section

def Possible (p q e r : ℕ) := ∃ P Q : Patch, P.card=p ∧ Q.card=q ∧ Pair P Q ∧
  (e:ℝ) ≤ count P P 1/2 ∧ (r:ℝ) ≤ count P Q (1/3)

def Area (p i j : ℕ) : Prop := 6*p+i^2+j^2+3*i ≤ 4*i*j+3*j

def Feasible (p q e r i j : ℕ) := Area p i j ∧ e+i+j ≤ 3*p ∧
    r ≤ 3*p ∧ r ≤ 3*q ∧ r+i ≤ p+2*q ∧ r+j ≤ 2*p+q

variable {p q e r i j : ℕ}

lemma realize_goals (h : Feasible p q e r i j) (hp : 0 < p) : Possible p q e r := by
  obtain ⟨c,z,u,v,f,g⟩ := h
  obtain ⟨a,b,X,Y,d,w,k⟩ := Interface.tighten hp (f:=i) (g:=j) c
  obtain ⟨A,n,l,m⟩ := Interface.shape d w k
  obtain ⟨B,t,s⟩ := Interface.fill A q
  have a1 : e+(Interface.cover A).card ≤ 3*A.card+(Interface.full A).card := by omega
  have a2 : (e:ℝ) + (Interface.cover A).card ≤ 3*A.card+(Interface.full A).card :=
    by exact_mod_cast a1
  have b1 := s r (by exact_mod_cast v)
    (by exact_mod_cast (show r ≤ 2*q+(Interface.full A).card by omega))
    (by exact_mod_cast (show r+(Interface.cover A).card ≤ q+3*A.card by omega))
    (by exact_mod_cast (show r ≤ 3*A.card by omega))
  refine ⟨patchAt 0 A,patchAt 1 B,(card_patch _ _).trans n,(card_patch _ _).trans t,
    ⟨sep_patch _ _,sep_patch _ _,between A B⟩,?_,b1.trans (inter_lower A B)⟩
  linarith only [a2,internal_lower A,Interface.inside_budget A]

lemma data_of_real (h : Possible p q e r) (hp : 0 < p) :
    ∃ k F R : ℕ, e+k ≤ 3*p ∧ k+F+R ≤ 3*p ∧ 2*F ≤ R ∧
      k+3*F ≤ 3*p ∧ k+3*R+3 ≤ 6*p ∧ R+2 ≤ 2*p ∧
      r ≤ 3*p ∧ r ≤ 3*q ∧ r ≤ 2*q+F ∧ r ≤ q+R ∧
      Fits p k (2*(p-F)+1) ∧ Fits p k (2*(2*p-R)-1) := by
  obtain ⟨P,Q,rfl,rfl,L,u,v⟩ := h
  obtain ⟨k,a,b,_,l,w⟩ := both_areas L (card_pos.mp hp)
  obtain ⟨n,eq,m,z,f,g⟩ := total_contacts L
  rw [unit_score L] at u
  rw [eq] at v
  have aa : e ≤ bonds P unitLink := by exact_mod_cast u
  have bb : r ≤ n := by exact_mod_cast v
  have j := L.bond_quota
  have t := L.quota_le
  have s := (right_area L (card_pos.mp hp)).1
  have d := s.space L
  unfold room at s
  exact ⟨k,tri P Q,extra P Q,by omega,by omega,t,by omega,by omega,d,by omega,by omega,
    by omega,by omega,l,w⟩

end
end TwoGoals

namespace TwoGoals
open PlanePair Finset RimWalk Shell

/-- The budgets are natural numbers. The final test handles a
truncated subtraction in J by requiring J to be at least three. -/
def capF (p q r : ℕ) := p+2*q-r
def capG (p q r : ℕ) := 2*p+q-r
def J (p q e r : ℕ) :=
  let f := capF p q r
  let g := capG p q r
  min (min (3*p-e) (f+g)) (min (3*f) (3*g-3))
def I (k f g : ℕ) := max (k-g) (min (k/2) f)

def test (p q e r : ℕ) : Bool :=
  let k := J p q e r
  let i := I k (capF p q r) (capG p q r)
  let j := k-i
  decide (r ≤ 3*p ∧ r ≤ 3*q ∧ 3 ≤ k ∧ 6*p+i^2+j^2+3*i ≤ 4*i*j+3*j)

lemma test_iff (p q e r : ℕ) :
    test p q e r = true ↔
    r ≤ 3*p ∧ r ≤ 3*q ∧ 3 ≤ J p q e r ∧
    Area p (I (J p q e r) (capF p q r) (capG p q r))
      (J p q e r-I (J p q e r) (capF p q r) (capG p q r)) := by
  unfold Area test
  exact decide_eq_true_iff

variable {p q e r k f g : ℕ}

lemma planned (kg : k ≤ f+g) (g0 : 1 ≤ g)
    (u : Fits p k (2*f+1)) (v : Fits p k (2*g-1)) :
    Area p (I k f g) (k-I k f g) := by
  unfold Fits at *
  unfold Area
  by_cases a : f < k/2
  · rw [show I k f g=f by unfold I;omega,
      Interface.cap_left _ _ _ (by omega),show f+(k-f)=k by omega,
      show k-f-(f+1)=k-(2*f+1) by omega]
    exact u
  by_cases b : g < (k+1)/2
  · rw [show I k f g=k-g by unfold I;omega,show k-(k-g)=g by omega,
      Interface.cap_right _ _ _ (by omega),show k-g+g=k by omega,
      show k-g+1-g=k-(2*g-1) by omega]
    exact v
  rw [show I k f g=k/2 by unfold I;omega,show k-k/2=(k+1)/2 by omega]
  exact Interface.halves _ _ (by omega)

lemma raise (kg : k ≤ f+g) (kf : k ≤ 3*f) (g0 : k+3 ≤ 3*g)
    {a : ℕ} (h : a ≤ k) (u : Fits p a (2*f+1)) (v : Fits p a (2*g-1)) :
    Area p (I k f g) (k-I k f g) :=
  planned kg (by omega) (u.increase h (by omega) (by omega))
    (v.increase h (by omega) (by omega))

lemma test_complete (h : Possible p q e r) (hp : 0 < p) : test p q e r = true := by
  obtain ⟨k,F,R,a,b,_,c,d,z,u,v,w,m,l,j⟩ := data_of_real h hp
  let f := capF p q r
  let g := capG p q r
  let n := J p q e r
  have ff : f+F ≥ p := by unfold f capF;omega
  have gg : g+R ≥ 2*p := by unfold g capG;omega
  have size : 3 ≤ k := by
    have e : 12*p ≤ k^2+3 := by unfold Fits at l;omega
    by_contra! p'
    have u' := Nat.pow_le_pow_left (show k ≤ 2 by omega) 2
    omega
  have k_le : k ≤ n := by
    change k ≤ min (min (3*p-e) (f+g)) (min (3*f) (3*g-3))
    omega
  rw [test_iff]
  refine ⟨u,v,size.trans k_le,?_⟩
  change Area p (I n f g) (n-I n f g)
  have bounds : n ≤ f+g ∧ n ≤ 3*f ∧ n+3 ≤ 3*g := by
    have t : n = min (min (3*p-e) (f+g)) (min (3*f) (3*g-3)) := rfl
    omega
  exact raise bounds.1 bounds.2.1 bounds.2.2 k_le
    (l.increaseX (by omega)) (j.increaseX (by omega))

lemma test_data (h : test p q e r = true) :
    Feasible p q e r (I (J p q e r) (capF p q r) (capG p q r))
      (J p q e r-I (J p q e r) (capF p q r) (capG p q r)) := by
  obtain ⟨u,v,l,a⟩ := (test_iff _ _ _ _).mp h
  have k : J p q e r = min (min (3*p-e) (capF p q r + capG p q r))
      (min (3*capF p q r) (3*capG p q r-3)) := rfl
  have b : J p q e r ≤ capF p q r + capG p q r := by omega
  have m : e + J p q e r ≤ 3*p := by omega
  refine ⟨a,?_,u,v,?_,?_⟩ <;> unfold I capF capG at * <;> omega

/-- Exact arithmetic test. One clipped integer pair suffices for
the whole class of finite real configurations, without enumeration. -/
theorem exact_test (hp : 0 < p) : test p q e r = true ↔ Possible p q e r :=
  ⟨fun h => realize_goals (test_data h) hp,fun h => test_complete h hp⟩

theorem exact_region (hp : 0 < p) : Possible p q e r ↔ ∃ i j, Feasible p q e r i j := by
  constructor
  · exact fun h => ⟨_,_,test_data (test_complete h hp)⟩
  · rintro ⟨i,j,h⟩
    exact realize_goals h hp

end TwoGoals

namespace TwoGoals
open PlanePair Finset RimWalk Interface

def SumPossible (p q t : ℕ) := ∃ P Q : Patch, P.card=p ∧ Q.card=q ∧ Pair P Q ∧
    (t:ℝ) ≤ count P P 1/2 + count P Q (1/3)

def lineCount (p : ℕ) := Nat.sqrt (12*p-4)+1

lemma least_lines {p : ℕ} (h : 0 < p) :
    12*p ≤ (lineCount p)^2+3 ∧ ∀ k : ℕ, 12*p ≤ k^2+3 → lineCount p ≤ k := by
  constructor
  · have l := Nat.lt_succ_sqrt' (12*p-4)
    change 12*p ≤ (Nat.sqrt (12*p-4)).succ^2+3
    omega
  intro k w
  exact Nat.sqrt_lt'.mpr (by omega)

def total (p q t : ℕ) : Bool :=
  let m := lineCount p
  let v := roof p q t
  let r := offset p q t
  let k := peak m v r
  decide (t < 3*p+3*q ∧ t < 6*p ∧ m ≤ v ∧
    (12*p+3*(3*m-r)^2 ≤ m^2+3 ∨ 12*p+3*(3*k-r)^2 ≤ k^2+3))

variable {p q t : ℕ}

lemma sum_lattice (hp : 0 < p) :
    SumPossible p q t ↔ ∃ A B : Tile, A.card=p ∧ B.card=q ∧ (t:ℝ) ≤ score A B := by
  constructor
  · rintro ⟨P,Q,rfl,rfl,L,a⟩
    obtain ⟨A,B,m,n,u,v⟩ := separate_comparison L hp
    exact ⟨A,B,m,n,a.trans (add_le_add u v)⟩
  rintro ⟨A,B,rfl,rfl,u⟩
  obtain ⟨P,Q,n,m,h,k,e,w⟩ := realize A B
  exact ⟨P,Q,n,m,⟨h,k,e⟩,u.trans w⟩

theorem exact_total (hp : 0 < p) : total p q t = true ↔ SumPossible p q t := by
  obtain ⟨u,v⟩ := least_lines hp
  rw [sum_lattice hp]
  unfold total
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact (two_tests p q t _ hp a b u v).mpr ⟨c,h⟩
  intro h
  obtain ⟨f,g,c,a,b,_⟩ := (integral p q t hp).mp h
  have k : 0 < f+g := by
    by_contra! l
    rw [show f=0 by omega,show g=0 by omega] at c
    simp at c
    omega
  have a' : t < 3*p+3*q := by omega
  have b' : t < 6*p := by omega
  exact ⟨a',b',(two_tests p q t _ hp a' b' u v).mp h⟩

def Maximum (p q t : ℕ) : Prop :=
  (∃ P Q : Patch, P.card=p ∧ Q.card=q ∧ Pair P Q ∧
    count P P 1/2 + count P Q (1/3) = t) ∧
  (∀ P Q : Patch, P.card=p → Q.card=q → Pair P Q →
    count P P 1/2 + count P Q (1/3) ≤ t)

theorem optimum_check (hp : 0 < p)
    (lo : total p q t = true) (hi : total p q (t+1) = false) : Maximum p q t := by
  have upper (P Q : Patch) (pa : P.card=p) (qb : Q.card=q) (L : Pair P Q) :
      count P P 1/2 + count P Q (1/3) ≤ t := by
    obtain ⟨r,u⟩ := count_nat P Q
    by_contra! f
    have g : t+1 ≤ RimWalk.bonds P unitLink+r := by
      rw [unit_score L,u] at f
      have k : t < RimWalk.bonds P unitLink+r := by exact_mod_cast f
      omega
    have w : SumPossible p q (t+1) :=
      ⟨P,Q,pa,qb,L,by rw [unit_score L,u];exact_mod_cast g⟩
    have e := (exact_total hp).mpr w
    rw [hi] at e
    contradiction
  obtain ⟨P,Q,pa,qb,L,f⟩ := (exact_total hp).mp lo
  exact ⟨⟨P,Q,pa,qb,L,le_antisymm (upper P Q pa qb L) f⟩,upper⟩

theorem ten_six : Maximum 10 6 36 := optimum_check (by decide) (by decide +kernel) (by decide +kernel)
theorem large_example : Maximum 102 106 564 := optimum_check (by decide) (by decide +kernel) (by decide +kernel)
theorem joint_example : Possible 10 6 19 17 ∧ Possible 10 6 18 18 ∧ ¬Possible 10 6 19 18 := by
  rw [← exact_test (by decide),← exact_test (by decide),← exact_test (by decide)]
  decide

end TwoGoals

#print axioms Interface.shape
#print axioms Interface.fill
#print axioms Interface.two_tests
#print axioms PlanePair.separated_rays
#print axioms Shell.after_peel
#print axioms Shell.articulation
#print axioms Shell.components
#print axioms Shell.dominate
#print axioms RimWalk.Drawing.perimeter
#print axioms RimWalk.Circuit.edge_bounds
#print axioms RimWalk.Circuit.triangles_lost
#print axioms RimWalk.Circuit.capacity
#print axioms RimWalk.Circuit.extra_lost
#print axioms RimWalk.left_area
#print axioms RimWalk.right_area
#print axioms RimWalk.separate_comparison
#print axioms RimWalk.comparison
#print axioms RimWalk.all_subsets
#print axioms TwoGoals.exact_region
#print axioms TwoGoals.exact_test
#print axioms TwoGoals.exact_total
#print axioms TwoGoals.optimum_check
#print axioms TwoGoals.ten_six
#print axioms TwoGoals.large_example
#print axioms TwoGoals.joint_example
