import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1
-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- Credit: @damred (geometry and straight weighted comparison)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414103
-- Source: https://github.com/bigdog69-lab/open-math-agents/commit/398e16f62944aa135d31fe44a80a14882f472c6c
/-!
# The straight four-center join, with its phase comparison proved

The only recursive input is the weighted bound on proper benzenoid
subregions. The determinant inequality for the retained ten vertices
is proved below, including all six phase variables. We apply it to
the physical coefficients of the six-sector partition. The two
endpoint product identities are supplied by that partition.

The geometric and Schur complement arguments are adapted from the
straight comparison of @damred (Git blob
7c7a67a86929e70932bb1582fe675319213173c5) and our earlier bent
comparison and scalar proofs (second link above).

Credit: @nlhoahiep (problem), the merged reduction authors, @SirMacke's
public alternate source for identifying the earlier Lieb–Loss result and
two elementary Hermitian connection lemmas, @yhay81 for the previously
merged four-cell analytic framework, @damred (straight case and shared framework).
Previously merged catacondensed proof da5a685f45c503ac9cbaecb17279c101bb1cbfee
supplies explicitly credited triangular-grid and finite Coulson helpers.

Magnetic determinant comparison for the straight four-center core.

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
Thanks to @mrjohnson27 and @damred for the scalar reductions.

A diagonal similarity removes the imaginary factors from the edge
coefficients. Expand the resulting ten by ten determinant and group
opposite phases. Use the two product identities and write the real
difference in terms of 1 - cos(w). Of the 1531 resulting coefficients,
52 are negative. Use 54 two-angle inequalities and 54 arithmetic-geometric
mean bounds, allowing different powers of the radius to cover a term.
The Lean kernel checks the entire expansion and every transfer.
No division by a real parameter is needed.
-/

section
namespace Astra2.BenzenoidCoreCombinatorics
open scoped SimpleGraph


theorem common_terminal_forces_full {V : Type*} [DecidableEq V]
    (H A B C : Finset V) (ha : A⊆H) (hb : B⊆H)
    (hA : (A∩C).card=2) (hB : (B∩C).card=2)
    (hAB : (A∩B).card≤1) (hC : C.card=3) : C⊆H := by
  have hi : (A∩C)∩(B∩C)⊆A∩B := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hile := Finset.card_le_card hi
  have hsub : (A∩C)∪(B∩C)⊆C := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h=>(Finset.mem_inter.mp h).2)
      (fun h=>(Finset.mem_inter.mp h).2)
  have hc := Finset.card_union_add_card_inter (A∩C) (B∩C)
  have hEq : (A∩C)∪(B∩C)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←hEq]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h=>ha (Finset.mem_inter.mp h).1)
    (fun h=>hb (Finset.mem_inter.mp h).1)


end Astra2.BenzenoidCoreCombinatorics

end

section

/-!
Public merged catacondensed H2 helper prefix, exact adapted namespace. Blob da5a685f45c503ac9cbaecb17279c101bb1cbfee; original credits retained. Direct standalone catacondensed H2 proof. Mathematical prior result: E. H. Lieb and M. Loss, Fluxes, Laplacians and Kasteleyn's theorem (1993), Theorem 5.1. Credit original problem @nlhoahiep; merged reduction authors; @SirMacke's pinned public alternate source for identifying the prior result and the two elementary Hermitian connection lemmas. The independent proof below uses exact F₂ triangular-grid filling and integration, induced tree counting, the Leibniz determinant bound, and an elementary derivative-based finite Coulson comparison. No dependence on any unmerged reduction.
-/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section

open Finset
open scoped BigOperators
namespace FluxParity
abbrev F₂ := ZMod 2
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x

noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i

lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]

lemma pref_step (A : ℤ) (f : ℤ → F₂) (hf : ∀ i < A, f i=0) (a : ℤ) :
    pref A f (a+1) = pref A f a + f a := by
  by_cases ha : A ≤ a
  · have hs : Ico A (a+1) = insert a (Ico A a) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [pref, hs, Finset.sum_insert (by simp), ← pref, add_comm]
  · have hlt : a < A := lt_of_not_ge ha
    rw [pref_left A f (a+1) (by omega), pref_left A f a hlt.le, hf a hlt, add_zero]

lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]

lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤a
  · induction a, ha using Int.leInduction with
    | base => simp [pref, vzero A le_rfl]
    | succ x hx ih =>
      rw [pref_step A _ (fun z hz => hzero z hz b),
        pref_step A _ (fun z hz => hzero z hz (b+1))]
      calc
        _ = (pref A (fun z => h z b) x + pref A (fun z => h z (b+1)) x) +
              (h x b + h x (b+1)) := by abel
        _ = v (x+1) b := by
          rw [ih, curl, ← add_assoc, add_self_zero, zero_add]
  · have hle : a ≤ A := le_of_lt (lt_of_not_ge ha)
    rw [pref_left A _ a hle, pref_left A _ a hle, vzero a hle, add_zero]


lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]

theorem triangle_fill (B : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ a b, b<B → h a b=0)
    (vzero : ∀ a b, b<B → v a b=0)
    (dzero : ∀ a b, b<B → d a b=0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → F₂,
      (∀ a b, U a b+D a (b-1)=h a b) ∧
      (∀ a b, U a b+D (a-1) b=v a b) ∧
      (∀ a b, U a b+D a b=d a b) ∧
      (∀ a, (∀ b, h a b=0 ∧ d a b=0) → (∀ b, U a b=0 ∧ D a b=0)) := by
  let H (x y : ℤ) := h y x+d y x
  let V (x y : ℤ) := v (y+1) (x-1)+d (y+1) (x-1)
  have hz : ∀ x<B, ∀ y, H x y=0 := by
    intro x hx y
    simp [H,hzero y x hx,dzero y x hx]
  have vz : ∀ x≤B, ∀ y, V x y=0 := by
    intro x hx y
    simp [V,vzero (y+1) (x-1) (by omega),dzero (y+1) (x-1) (by omega)]
  have curl (x y : ℤ) : H x y+H x (y+1)=V x y+V (x+1) y := by
    apply eq_of_sum_zero
    have e := even (y+1) x
    have e' : h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+
        d y x+d (y+1) (x-1)=0 := by
      simpa only [add_sub_cancel_right] using e
    unfold H V
    rw [add_sub_cancel_right]
    calc
      _ = (h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+d y x+d (y+1) (x-1))+
          (d (y+1) x+d (y+1) x) := by abel
      _ = 0 := by rw [e',add_self_zero,add_zero]
  let D (a b : ℤ) := pref B (fun x=>H x a) (b+1)
  let U (a b : ℤ) := D a b + d a b
  refine ⟨U,D,?_,?_,?_,?_⟩
  · intro a b
    have H' := shift_horizontal B H hz b a
    change D a b + pref B (fun x=>H x a) b = h a b+d a b at H'
    have HD : pref B (fun x=>H x a) b = D a (b-1) := by unfold D; rw [sub_add_cancel]
    rw [HD] at H'
    change D a b+d a b+D a (b-1)=h a b
    calc
      _ = (D a b+D a (b-1))+d a b := by abel
      _ = _ := by rw [H',add_assoc,add_self_zero,add_zero]
  · intro a b
    have V' := shift_vertical B H V hz vz curl (b+1) (a-1)
    dsimp only [V] at V'
    simp only [sub_add_cancel, add_sub_cancel_right] at V'
    change D (a-1) b+D a b=v a b+d a b at V'
    change D a b+d a b+D (a-1) b=v a b
    calc
      _ = (D (a-1) b+D a b)+d a b := by abel
      _ = _ := by rw [V',add_assoc,add_self_zero,add_zero]
  · intro a b
    change D a b+d a b+D a b=d a b
    calc _ = (D a b+D a b)+d a b := by abel
         _ = _ := by rw [add_self_zero,zero_add]
  · intro a ha b
    have HD : D a b=0 := by
      unfold D H pref
      apply Finset.sum_eq_zero
      intro i hi
      rw [(ha i).1,(ha i).2,add_zero]
    exact ⟨by simp [U,HD,(ha b).2],HD⟩

end FluxParity


open Finset
open scoped BigOperators
namespace FluxHex
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)


def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

end FluxHex

namespace FluxHex
open FluxParity
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  obtain ⟨B,hB⟩ := (H.image Prod.snd).bddBelow
  obtain ⟨A,hA⟩ := (H.image Prod.fst).bddAbove
  refine ⟨B,A,?_,?_⟩
  · intro a b hb h
    exact (not_le_of_gt hb) (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd h)))
  · intro a b ha h
    exact (not_le_of_gt ha) (hA (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst h)))


end FluxHex
end
end Astra2.BenzenoidOneInterior.Geometry
end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators
namespace FluxCycle
abbrev F₂ := ZMod 2

noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0

lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]

lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all

lemma cycle_neighbor_parity {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (x : V)
    (N : Finset V) (hN : ∀ y, G.Adj x y → y∈N) :
    (∑ y ∈ N, flag p x y)=0 := by
  classical
  let T := N.filter (p.toSubgraph.Adj x)
  have he : (↑T : Set V)=p.toSubgraph.neighborSet x := by
    ext y
    simp only [T,Finset.mem_coe, Finset.mem_filter, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun h=>h.2,fun h=>⟨hN y (p.toSubgraph.adj_sub h),h⟩⟩
  have hc : (T.card : F₂)=0 := by
    by_cases h : x∈p.support
    · have h' := hp.ncard_neighborSet_toSubgraph_eq_two h
      rw [←he, Set.ncard_coe_finset] at h'
      rw [h']
      decide
    · have ht : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (p.mem_support_of_adj_toSubgraph (Finset.mem_filter.mp hy).2)
      simp [ht]
  unfold flag
  rw [←Finset.sum_filter]
  simpa [T] using hc

end FluxCycle

namespace FluxHex
open FluxCycle
open scoped BigOperators
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

/-- The finite F₂ fill of every even edge flag vanishes on all elementary
triangles not actually contained in a hole-free physical cell set. -/
theorem finite_triangle_fill_support (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end


section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph


end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph


namespace FluxHex


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset


namespace FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- An actual finite cell set obtained from a prescribed core by successive
    single-edge leaf grafts. -/
inductive GraftedCells (core : Finset Cell) : Finset Cell → Prop where
  | base : GraftedCells core core
  | add (S : Finset Cell) (c : Cell) :
      GraftedCells core S → c∉S →
      (∃! d : Cell, d∈S ∧ cellGraph.Adj c d) →
      GraftedCells core (insert c S)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


/-- Partition the actual physical cell set by the three roots of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity FluxCycle


end FluxHex


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex


end FluxHex

end

section
namespace FluxHex


end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidTerminalCoordinates
open Finset
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H
def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]


def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]


end Astra2.BenzenoidTerminalCoordinates

end

section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset


end Astra2.BenzenoidTerminalCoordinates
end

section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset


instance decidableSingletonEdge (H : Finset Cell) (u v : Vertex) :
    Decidable (IsEdge H u v) := by
  unfold IsEdge
  infer_instance


end Astra2.BenzenoidTerminalCoordinates
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxCycle FluxParity
open scoped BigOperators

-- Symmetry of the authentic edge relation, as in @SirMacke's public alternate R1.


end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxParity FluxCycle
noncomputable def selected (H:Finset Cell) (P : ℤ→ℤ→FluxParity.F₂) : Finset Cell := by
  classical
  exact H.filter (fun c=>P c.1 c.2≠0)


end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxConnected
end FluxConnected

end

section

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph
namespace FluxPermCycle


end FluxPermCycle

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex


end FluxHex


end Astra2.BenzenoidOneInterior.Geometry
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
/- Adapted signed permutation cycle identities from merged public catacondensed
proof da5a685f45c503ac9cbaecb17279c101bb1cbfee. This generalized determinant bound
allows arbitrary nonnegative real amplitudes and zero diagonal entries. -/
open Matrix Complex Finset
open Equiv
open scoped BigOperators
namespace Astra2.BenzenoidOneInterior.WeightedDet


noncomputable def weightedPhaseMatrix {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) : Matrix ι ι ℂ := by
  classical
  exact fun i j => if i=j then (amp i j : ℂ)
    else if R i j then Complex.I*(amp i j:ℂ)*z i j else 0


end Astra2.BenzenoidOneInterior.WeightedDet
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma physical_edge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩

lemma physical_edge_opposite {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u.2.2≠v.2.2 := by
  rcases u with ⟨a,b,t⟩
  have hl : lace (a,b,t) v := ⟨h.1,h.2.1⟩
  cases t
  · rcases (lace_down a b v).mp hl with rfl|rfl|rfl <;> simp
  · rcases (lace_up a b v).mp hl with rfl|rfl|rfl <;> simp

noncomputable def phaseZ (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ℂ :=
  Complex.exp (Complex.I*(θ u v : ℂ))

lemma phaseZ_norm (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ‖phaseZ θ u v‖=1 := by
  simp [phaseZ,Complex.norm_exp,Complex.mul_re]

lemma phaseZ_star (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (u v : Vertex) : star (phaseZ θ u v)=phaseZ θ v u := by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]

noncomputable def physicalAdj {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ := by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then phaseZ θ (f i) (f j) else 0

lemma physicalAdj_hermitian {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (f : ι → Vertex) :
    (physicalAdj H θ f).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply,physicalAdj]
  by_cases h : IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (physical_edge_symm h),phaseZ_star θ hθ]
  · have hh : ¬ IsEdge H (f j) (f i) := fun he=>h (physical_edge_symm he)
    rw [if_neg h,if_neg hh,star_zero]

lemma physicalAdj_same_color {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : physicalAdj H θ f i j=0 := by
  classical
  exact if_neg (fun h=>physical_edge_opposite h hc)

noncomputable def physicalShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  1+(Complex.I*(t:ℂ)) • physicalAdj H θ f

lemma physicalShift_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    physicalShift H θ f t = WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
      (fun i j=>if i=j then 1 else t) (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,Matrix.one_apply,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

/- Source component BenzenoidSeparatedCycleEdgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the same complete triangular face; this is the exact bridge criterion. -/
theorem dual_cycle_edge_has_full_triangle (H : Finset Cell) (hB : IsBenzenoid H)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    ∃ z : Vertex,cellsOf z⊆H ∧ x.val∈cellsOf z ∧ y.val∈cellsOf z := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have HC (a b : ℤ) (hn : h a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a+1,b)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b-1,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have VC (a b : ℤ) (hn : v a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a-1,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have DC (a b : ℤ) (hn : d a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a+1,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalBridgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedComponentCellsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

noncomputable def componentCells (H : Finset Cell) (G : SimpleGraph ↑(H : Set Cell))
    (x : ↑(H : Set Cell)) : Finset Cell := by
  classical
  exact H.filter (fun c=>∃ h : c∈H,G.Reachable x ⟨c,h⟩)

lemma mem_componentCells {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    {x : ↑(H : Set Cell)} {c : Cell} :
    c∈componentCells H G x ↔ ∃ h : c∈H,G.Reachable x ⟨c,h⟩ := by
  classical
  simp only [componentCells,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h; exact ⟨h.choose,h⟩

lemma componentCells_connected {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    (hle : G≤cellGraph.induce (H : Set Cell)) (x : ↑(H : Set Cell)) :
    (cellGraph.induce (componentCells H G x : Set Cell)).Connected := by
  classical
  let C := G.connectedComponentMk x
  let f : C.toSimpleGraph →g cellGraph.induce (componentCells H G x : Set Cell) :=
    ⟨fun z=>⟨z.val.val,mem_componentCells.mpr ⟨z.val.property,
        (SimpleGraph.ConnectedComponent.exact z.property).symm⟩⟩,
      fun {_ _} h=>hle h⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨h,hh⟩ := mem_componentCells.mp z.property
    let a : C := ⟨⟨z.val,h⟩,SimpleGraph.ConnectedComponent.sound hh.symm⟩
    exact ⟨a,Subtype.ext rfl⟩
  exact SimpleGraph.Connected.map f hf C.connected_toSimpleGraph


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedHoleFreeV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalPortsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortNeighborsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortAwayCoreV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeGlobalEquivV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def bridgeInterior (R : Finset Cell) (u v : Vertex) :=
  {z : verts R // z.val≠u ∧ z.val≠v}

noncomputable instance bridgeInterior_fintype (R : Finset Cell) (u v : Vertex) :
    Fintype (bridgeInterior R u v) := by
  classical
  unfold bridgeInterior
  infer_instance

instance bridgeInterior_decEq (R : Finset Cell) (u v : Vertex) :
    DecidableEq (bridgeInterior R u v) := by
  unfold bridgeInterior
  infer_instance


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeActualNeighborsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior

open scoped Matrix ComplexOrder

/-- Exact general block determinant with the actual nonsingular inverse. -/
theorem det_sector_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (A : Matrix n n ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C A).det = D.det * (A - C*D⁻¹*B).det := by
  letI : Invertible D := hD.invertible
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]

/-- The actual lower-right inverse block of a unit-diagonal bipartite block matrix. -/
theorem inverse_opposite_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (h : IsUnit (1-C*B : Matrix n n ℂ)) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ))⁻¹)
        (Sum.inr i) (Sum.inr j) = ((1-C*B : Matrix n n ℂ)⁻¹) i j := by
  letI : Invertible (1 : Matrix m m ℂ) := invertibleOne
  letI : Invertible (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) :=
    (show IsUnit (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) by simpa using h).invertible
  letI := Matrix.fromBlocks₁₁Invertible (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ)
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp [Matrix.invOf_eq_nonsing_inv]

/-- The Schur complement of I+i t times the physical bipartite adjacency. -/
lemma bipartite_schur_eq_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (t : ℝ) :
    (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) =
    1+t^2 • (Cᴴ*C) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (Complex.I*(t:ℂ))*(Complex.I*(t:ℂ)) = -((t^2:ℝ):ℂ) := by
    push_cast
    calc
      _ = Complex.I^2*(t:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [h,neg_smul,sub_neg_eq_add]
  rfl

theorem actual_internal_inverse_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (C : Matrix m n ℂ) (t : ℝ) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) ((Complex.I*(t:ℂ)) • C)
        ((Complex.I*(t:ℂ)) • Cᴴ) (1 : Matrix n n ℂ))⁻¹)
      (Sum.inr i) (Sum.inr j) =
    ((1+t^2 • (Cᴴ*C) : Matrix n n ℂ)⁻¹) i j := by
  have hS := bipartite_schur_eq_gram C t
  have hp : (t^2 • (Cᴴ*C)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t)
  have he : (1+t^2 • (Cᴴ*C) : Matrix n n ℂ).PosDef :=
    Matrix.PosDef.one.add_posSemidef hp
  have hu : IsUnit (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) := hS ▸ he.isUnit
  rw [inverse_opposite_block _ _ hu, hS]


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

lemma scalar_contraction_bound (a c b : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hc1 : c ≤ 1)
    (hbc : b^2 ≤ a*c) (hcomp : b^2 ≤ (1-a)*(1-c)) :
    b ≤ 1/2 ∧ b^2 ≤ a ∧ b^2 ≤ c := by
  have hs : b^2 ≤ (1/2:ℝ)^2 := by
    by_cases h : a+c ≤ 1
    · have h' := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1+a+c)
      nlinarith only [hbc,h',sq_nonneg (a-c)]
    · have hsum : (1-a)+(1-c) ≤ 1 := by linarith
      have h' := mul_nonneg (sub_nonneg.mpr hsum) (by linarith : 0 ≤ 1+(1-a)+(1-c))
      nlinarith only [hcomp,h',sq_nonneg ((1-a)-(1-c))]
  have hh : b ≤ 1/2 := by
    by_contra hn
    have hpos : 0 < (b-1/2)*(b+1/2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hs,hpos]
  exact ⟨hh,hbc.trans (by simpa using mul_le_mul_of_nonneg_left hc1 ha),
    hbc.trans (by simpa using mul_le_mul_of_nonneg_right ha1 hc)⟩

lemma psd_two_offdiag_bound (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    ‖A 0 1‖^2 ≤ (A 0 0).re * (A 1 1).re := by
  have h0 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).2
  change (A 0 0).im = 0 at h0
  change (A 1 1).im = 0 at h1
  have hd : 0 ≤ A.det.re := (RCLike.nonneg_iff.mp hA.det_nonneg).1
  rw [Matrix.det_fin_two, ← hA.isHermitian.apply 1 0] at hd
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im,h0,h1,mul_zero,sub_zero] at hd
  have hn : ‖A 0 1‖^2 = (A 0 1).re^2 + (A 0 1).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith only [hd,hn]

/-- Every positive contraction on two coordinates has effective off-diagonal
    modulus at most one half, and the two diagonal Cauchy bounds. -/
theorem psd_contraction_two (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.PosSemidef) (hB : (1-A).PosSemidef) :
    ‖A 0 1‖ ≤ 1/2 ∧ ‖A 0 1‖^2 ≤ (A 0 0).re ∧
      ‖A 0 1‖^2 ≤ (A 1 1).re := by
  have ha : 0 ≤ (A 0 0).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).1
  have hc : 0 ≤ (A 1 1).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).1
  have ha' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 0 0)).1
  have hc' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 1 1)).1
  have ha1 : (A 0 0).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using ha'
  have hc1 : (A 1 1).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using hc'
  have hcomp := psd_two_offdiag_bound (1-A) hB
  have hcomp' : ‖A 0 1‖^2 ≤ (1-(A 0 0).re)*(1-(A 1 1).re) := by
    simpa [Matrix.sub_apply,Matrix.one_apply] using hcomp
  exact scalar_contraction_bound _ _ _ ha hc (norm_nonneg _) ha1 hc1
    (psd_two_offdiag_bound A hA) hcomp'


end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix


theorem gram_inverse_contraction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ((1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef ∧
    (1-(1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef := by
  let X : Matrix n n ℂ := x • (Cᴴ*C)
  let G : Matrix n n ℂ := 1+X
  have hX : X.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul hx
  have hG : G.PosDef := Matrix.PosDef.one.add_posSemidef hX
  have hGi : G⁻¹.PosSemidef := hG.inv.posSemidef
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGG := Matrix.mul_nonsing_inv G hdet
  have hG'G := Matrix.nonsing_inv_mul G hdet
  have hX2 : (X*X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hQ : (X+X*X).PosSemidef := hX.add hX2
  have hc := hQ.conjTranspose_mul_mul_same G⁻¹
  rw [hGi.isHermitian.eq] at hc
  have hform : X+X*X=G*G-G := by
    unfold G
    noncomm_ring
  have he : G⁻¹*(X+X*X)*G⁻¹=1-G⁻¹ := by
    rw [hform,mul_sub,sub_mul,←mul_assoc G⁻¹ G G,hG'G,one_mul,hGG,one_mul]
  rw [he] at hc
  exact ⟨hGi,hc⟩

end Astra2.BenzenoidOneInterior

end

section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma reindex_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (e : n ≃ m) (hA : IsUnit A) :
    (A.submatrix e e)⁻¹=A⁻¹.submatrix e e := by
  let B := A.submatrix e e
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet' : IsUnit B.det := by
    unfold B
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet
  have he : B*(A⁻¹.submatrix e e)=1 := by
    unfold B
    rw [Matrix.submatrix_mul_equiv,Matrix.mul_nonsing_inv _ hdet,Matrix.submatrix_one_equiv e]
  calc
    B⁻¹=B⁻¹*1 := by simp
    _=B⁻¹*(B*(A⁻¹.submatrix e e)) := by rw [he]
    _=A⁻¹.submatrix e e := Matrix.nonsing_inv_mul_cancel_left _ _ hdet'

def splitColor {ι : Type*} (color : ι → Bool) (s : Bool) :=
  Equiv.sumCompl (fun i=>color i≠s)

noncomputable def bipartiteBlock {ι : Type*} (color : ι → Bool) (s : Bool)
    (A : Matrix ι ι ℂ) :
    Matrix {i // color i≠s} {i // ¬color i≠s} ℂ := fun i j=>A i.val j.val

theorem bipartite_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).submatrix
      (splitColor color s) (splitColor color s) =
      Matrix.fromBlocks (1 : Matrix {i // color i≠s} {i // color i≠s} ℂ)
        ((Complex.I*(t:ℂ)) • bipartiteBlock color s A)
        ((Complex.I*(t:ℂ)) • (bipartiteBlock color s A)ᴴ)
        (1 : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ) := by
  classical
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have hc : color i.val=color j.val := by
      have hi := i.property
      have hj := j.property
      cases h₁ : color i.val <;> cases h₂ : color j.val <;> cases s <;> simp_all
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]
  · have hn : i.val≠j.val := by intro e; exact i.property (e.symm ▸ not_not.mp j.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,hn]
  · have hn : i.val≠j.val := by intro e; exact j.property (e ▸ not_not.mp i.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,Matrix.conjTranspose_apply,hn]
    exact Or.inl (hA.apply i.val j.val).symm
  · have hc : color i.val=color j.val :=
      (not_not.mp i.property).trans (not_not.mp j.property).symm
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]

theorem bipartite_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    0 < (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let C := bipartiteBlock color s A
  have hh : D.det=(1+t^2 • (Cᴴ*C) : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ).det := by
    rw [←Matrix.det_submatrix_equiv_self (splitColor color s) D]
    change (D.submatrix (splitColor color s) (splitColor color s)).det=_
    rw [show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
    rw [det_sector_schur _ _ _ _ isUnit_one,Matrix.det_one,one_mul,inv_one,Matrix.mul_one,bipartite_schur_eq_gram]
  rw [show (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det=D.det from rfl,hh]
  exact (Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t))).det_pos

theorem bipartite_same_color_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (u v : {i // ¬color i≠s}) :
    ((1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ)⁻¹) u.val v.val =
    ((1+t^2 • ((bipartiteBlock color s A)ᴴ*bipartiteBlock color s A) :
      Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ)⁻¹) u v := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (bipartite_det_positive A color s hA hz t)))
  have he : D⁻¹ u.val v.val =
      (D.submatrix (splitColor color s) (splitColor color s))⁻¹ (Sum.inr u) (Sum.inr v) := by
    rw [reindex_inverse D _ hD]
    rfl
  change D⁻¹ u.val v.val=_
  rw [he,show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
  exact actual_internal_inverse_block _ _ _ _


end Astra2.BenzenoidOneInterior
end

section

/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq


end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidFive


end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

end Astra2.BenzenoidFive

end

section

namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior

/-- Schur sector data: the internal determinant, effective terminal diagonal
    increments, and rotated modulus of the terminal coupling. -/
structure SectorData where
  D : ℝ
  α : ℝ
  β : ℝ
  b : ℝ

def SectorData.Valid (x : ℝ) (s : SectorData) : Prop :=
  0 < s.D ∧ 0 ≤ s.α ∧ 0 ≤ s.β ∧ 0 ≤ s.b ∧
  2*s.b ≤ x ∧ s.b^2 ≤ x*s.α ∧ s.b^2 ≤ x*s.β ∧ s.b^2 ≤ s.α*s.β


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

noncomputable def terminalCouplingB {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix ι (Fin 2) ℂ :=
  fun i j=>if i=e j then Complex.I*(t:ℂ)*z j else 0

noncomputable def terminalCouplingC {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix (Fin 2) ι ℂ :=
  fun i j=>if j=e i then Complex.I*(t:ℂ)*star (z i) else 0

noncomputable def effectiveSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(terminalCouplingC e z t*D⁻¹*terminalCouplingB e z t)

lemma terminalCoupling_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (P : Matrix ι ι ℂ) (t : ℝ)
    (i j : Fin 2) :
    (terminalCouplingC e z t*P*terminalCouplingB e z t) i j =
      -((t^2:ℝ):ℂ)*star (z i)*P (e i) (e j)*z j := by
  classical
  have he (k : ι) : (terminalCouplingC e z t*P) i k =
      Complex.I*(t:ℂ)*star (z i)*P (e i) k := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
    · simp [terminalCouplingC]
    · intro a _ hne; simp [terminalCouplingC,hne]
    · simp
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · rw [he]
    simp only [terminalCouplingB,if_pos rfl]
    push_cast
    calc
      _=Complex.I^2*(t:ℂ)^2*star (z i)*P (e i) (e j)*z j := by ring
      _=_ := by rw [Complex.I_sq]; ring
  · intro a _ hne; simp [terminalCouplingB,hne]
  · simp

lemma effectiveSector_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) (i j : Fin 2) :
    effectiveSector e z D t i j =
      ((t^2:ℝ):ℂ)*star (z i)*D⁻¹ (e i) (e j)*z j := by
  rw [effectiveSector,Matrix.neg_apply,terminalCoupling_product]
  ring

noncomputable def gramSector (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j=>(x:ℂ)*star (z i)*P i j*z j

lemma gramSector_posSemidef (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (x : ℝ) (hx : 0 ≤ x) (hP : P.PosSemidef) :
    (gramSector P z x).PosSemidef := by
  let U := Matrix.diagonal z
  have h := (hP.conjTranspose_mul_mul_same U).smul hx
  convert h using 1
  ext i j
  simp [gramSector,U,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  ring

lemma gramSector_diag (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hz : ∀ i,‖z i‖=1) (i : Fin 2) : gramSector P z x i i=(x:ℂ)*P i i := by
  have h : star (z i)*z i=1 := by
    apply Complex.ext
    · simp [Complex.star_def,Complex.mul_re,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
    · simp [Complex.star_def,Complex.mul_im]; ring
  unfold gramSector
  calc
    _=(x:ℂ)*P i i*(star (z i)*z i) := by ring
    _=_ := by rw [h,mul_one]

lemma gramSector_norm (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hz : ∀ i,‖z i‖=1) (i j : Fin 2) :
    ‖gramSector P z x i j‖=x*‖P i j‖ := by
  simp [gramSector,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hz]

noncomputable def dataOf (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) : SectorData :=
  ⟨d,(S 0 0).re,(S 1 1).re,‖S 0 1‖⟩

theorem gramSector_dataValid (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x d : ℝ)
    (hx : 0 ≤ x) (hd : 0 < d) (hz : ∀ i,‖z i‖=1)
    (hP : P.PosSemidef) (hQ : (1-P).PosSemidef) :
    (dataOf d (gramSector P z x)).Valid x := by
  have h := psd_contraction_two P hP hQ
  have hS := gramSector_posSemidef P z x hx hP
  have hS0 : 0 ≤ (gramSector P z x 0 0).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 0 0)).1
  have hS1 : 0 ≤ (gramSector P z x 1 1).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 1 1)).1
  change 0<d ∧ _
  refine ⟨hd,hS0,hS1,norm_nonneg _,?_,?_,?_,psd_two_offdiag_bound _ hS⟩
  · change 2*‖gramSector P z x 0 1‖≤x
    rw [gramSector_norm P z x hx hz]
    have hn := mul_le_mul_of_nonneg_left h.1 hx
    linarith
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 0 0).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg x)]
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 1 1).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg x)]


end Astra2.BenzenoidOneInterior
end


section

namespace Astra2.BenzenoidOneInterior

open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {S : ι → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

def sigmaFiberEquiv (i : ι) : {v : Σ j,S j // v.1=i} ≃ S i where
  toFun v := cast (congrArg S v.property) v.val.2
  invFun v := ⟨⟨i,v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,v⟩,h⟩
    change j=i at h
    subst j
    rfl
  right_inv := fun _=>rfl

theorem det_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ) :
    (Matrix.blockDiagonal' D).det = ∏ i,(D i).det := by
  classical
  have ht : (Matrix.blockDiagonal' D).BlockTriangular (fun v => v.1) := by
    intro u v h
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    exact Matrix.blockDiagonal'_apply_ne D u v (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Matrix.det_reindex_self (sigmaFiberEquiv (S:=S) i)]
  congr 1
  ext u v
  change Matrix.blockDiagonal' D ⟨i,u⟩ ⟨i,v⟩=D i u v
  exact Matrix.blockDiagonal'_apply_eq D i u v

lemma block_diagonal_isUnit (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) : IsUnit (Matrix.blockDiagonal' D) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det,det_dependent_block_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => (Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i)

theorem inverse_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    (Matrix.blockDiagonal' D)⁻¹=Matrix.blockDiagonal' (fun i=>(D i)⁻¹) := by
  classical
  let M := Matrix.blockDiagonal' D
  let N := Matrix.blockDiagonal' (fun i=>(D i)⁻¹)
  have he : M*N=1 := by
    rw [show M*N=Matrix.blockDiagonal' (fun i=>D i*(D i)⁻¹) from
      (Matrix.blockDiagonal'_mul _ _).symm]
    have h : (fun i=>D i*(D i)⁻¹)=(1 : ∀ i,Matrix (S i) (S i) ℂ) := by
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i))
    rw [h,Matrix.blockDiagonal'_one]
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (block_diagonal_isUnit D hD)
  calc
    M⁻¹=M⁻¹*1 := by simp
    _=M⁻¹*(M*N) := by rw [he]
    _=N := Matrix.nonsing_inv_mul_cancel_left _ _ hM

variable {γ : Type*} [Fintype γ]

def rowBlock (B : Matrix (Σ i,S i) γ ℂ) (i : ι) : Matrix (S i) γ ℂ :=
  fun u k=>B ⟨i,u⟩ k

def colBlock (C : Matrix γ (Σ i,S i) ℂ) (i : ι) : Matrix γ (S i) ℂ :=
  fun j u=>C j ⟨i,u⟩

lemma col_mul_dependent_diagonal (C : Matrix γ (Σ i,S i) ℂ)
    (D : ∀ i,Matrix (S i) (S i) ℂ) (j : γ) (i : ι) (v : S i) :
    (C*Matrix.blockDiagonal' D) j ⟨i,v⟩=(colBlock C i*D i) j v := by
  classical
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro j' _ hne
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne D u v hne,mul_zero]
  · simp

theorem schur_dependent_block_sum (D : ∀ i,Matrix (S i) (S i) ℂ)
    (C : Matrix γ (Σ i,S i) ℂ) (B : Matrix (Σ i,S i) γ ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    C*(Matrix.blockDiagonal' D)⁻¹*B=
      ∑ i, colBlock C i*(D i)⁻¹*rowBlock B i := by
  classical
  rw [inverse_dependent_block_diagonal D hD]
  ext j k
  simp only [Matrix.mul_apply,Matrix.sum_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  have hh := col_mul_dependent_diagonal C (fun i=>(D i)⁻¹) j i v
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma] at hh
  rw [hh]
  rfl


end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma complex_norm_eq_re_of_nonneg (z : ℂ) (hz : 0 ≤ z) : ‖z‖=z.re := by
  have h := congrArg Complex.re (Complex.norm_of_nonneg' hz)
  simpa using h

lemma real_of_complex_nonneg (z : ℂ) (hz : 0 ≤ z) : z=(z.re:ℂ) := by
  apply Complex.ext
  · simp
  · exact (RCLike.nonneg_iff.mp hz).2.trans (by simp)

lemma psd_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    S.det.re=(S 0 0).re*(S 1 1).re-‖S 0 1‖^2 := by
  have h0 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 1 1)).2
  change (S 0 0).im=0 at h0
  change (S 1 1).im=0 at h1
  rw [Matrix.det_fin_two,←hS.isHermitian.apply 1 0]
  simp only [Complex.sub_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    h0,h1,mul_zero,sub_zero]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring


end Astra2.BenzenoidOneInterior

end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
open Real Filter Set MeasureTheory Topology Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson


end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry
end

section
open Matrix Polynomial Complex Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum


end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
open Matrix

lemma hamiltonian_eq_physicalAdj (H : Finset Cell) (θ : Vertex → Vertex → ℝ) :
    hamiltonian H θ=physicalAdj H θ (Subtype.val : verts H→Vertex) := by
  classical
  ext u v
  simp [hamiltonian,physicalAdj,phaseZ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Root membership, cover and cross-interface constraints are sufficient
for the physical Schur assembly. A designated sector may itself have a
complete interior triangle, so an ordinary singleton-graft assumption
is neither imposed nor asserted. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  root_mem : ∀ i,core i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,cellGraph.Adj u v→u=core i∧v=core j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
/- Adapted actual geometry: BenzenoidOneInteriorSectorVerticesV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorIncidenceV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorParityV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorVertexEquivV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorPhysicalIncidenceV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end


section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))

instance decidableLace (u v : Vertex) : Decidable (lace u v) := by
  unfold lace
  infer_instance

instance decidableOpposite (a b : ℤ) (u v : Vertex) : Decidable (oppositeOnCell a b u v) := by
  unfold oppositeOnCell
  infer_instance


end Astra2.BenzenoidTerminalCoordinates
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph


def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- Two complete triangles meeting in one common vertex, no extra
adjacencies among their four tips. -/
def figureEightAdj (i j : Fin 5) : Prop :=
  i≠j ∧ (i=0∨j=0∨(i=1∧j=2)∨(i=2∧j=1)∨(i=3∧j=4)∨(i=4∧j=3))


end Astra2.BenzenoidSeparated
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph


def sharedLeft (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a,b,true),(a-1,b,true),(a,b-1,true)] k
def sharedRight (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a-1,b-1,false),(a,b-1,false),(a-1,b,false)] k


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Partition a physical cell set by three designated disjoint base clusters
    in a single-edge graft history. Cross-cluster adjacencies remain original root edges. -/
structure ClusterPartition (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells (base i) (part i)
  root_mem : ∀ i,core i∈part i
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

def leftA (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).1
def leftB (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).2.1

def sharedIndex (k : Fin 3) : Fin 3 := ![2,0,1] k


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
end Astra2.BenzenoidTwoAdjacent

end

section

namespace Astra2.BenzenoidTwoAdjacent

lemma phase_star (u : ℝ) : star (phase u) = phase (-u) := by
  apply Complex.ext
  · simp only [Complex.star_def,Complex.conj_re,phase_re,Real.cos_neg]
  · simp only [Complex.star_def,Complex.conj_im,phase_im,Real.sin_neg]

lemma same_phase_exists (z : ℂ) : ∃ φ : ℝ,z=-(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (-z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at H
  change (‖z‖:ℂ)*phase (Complex.arg (-z))= -z at H
  linear_combination H

lemma cross_phase_exists (z : ℂ) : ∃ φ : ℝ,z= -Complex.I*(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (Complex.I*z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (Complex.I*z)
  rw [norm_mul,Complex.norm_I,one_mul] at H
  change (‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))=Complex.I*z at H
  calc
    _ = -Complex.I*(Complex.I*z) := by rw [←mul_assoc,neg_mul,←pow_two,Complex.I_sq]; ring
    _ = -Complex.I*((‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))) :=
      congrArg (fun q : ℂ => -Complex.I*q) H.symm
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent
end


section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior


def CrossValid (x : ℝ) (s : SectorData) : Prop :=
  0<s.D ∧ 0≤ s.α ∧ 0≤ s.β ∧ 0≤ s.b ∧
  s.b^2≤x*s.α ∧ s.b^2≤x*s.β

end Astra2.BenzenoidTwoAdjacent

end

section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder


theorem cross_two_det_formula (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det = (((S 0 0).re*(S 1 1).re+‖S 0 1‖^2:ℝ):ℂ) := by
  have H10 : S 1 0= -star (S 0 1) := by
    calc
      _ = star (star (S 1 0)) := by simp
      _ = _ := by rw [hskew,star_neg]
  rw [Matrix.det_fin_two,H10,mul_neg,sub_neg_eq_add,Complex.star_def,Complex.mul_conj,
    real_of_complex_nonneg _ (hdiag 0),real_of_complex_nonneg _ (hdiag 1),Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma cross_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det.re=(S 0 0).re*(S 1 1).re+‖S 0 1‖^2 := by
  rw [cross_two_det_formula S hdiag hskew,Complex.ofReal_re]


end Astra2.BenzenoidTwoAdjacent

end

section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Resolvent of a skew-Hermitian shift has both row and column Gram
 matrices equal to its Hermitian real part.  This is the exact estimate
 needed for opposite-colour terminal neighbors; they need not be distinct. -/
theorem inverse_gram_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) :
    D⁻¹+(D⁻¹)ᴴ=D⁻¹*(D⁻¹)ᴴ+D⁻¹*(D⁻¹)ᴴ ∧
    D⁻¹+(D⁻¹)ᴴ=(D⁻¹)ᴴ*D⁻¹+(D⁻¹)ᴴ*D⁻¹ := by
  let R := D⁻¹
  have hRD : R*D=1 := Matrix.nonsing_inv_mul D hD
  have hDR : D*R=1 := Matrix.mul_nonsing_inv D hD
  have hDR' : Dᴴ*Rᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hRD
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  have hRD' : Rᴴ*Dᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hDR
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  change R+Rᴴ=R*Rᴴ+R*Rᴴ ∧ R+Rᴴ=Rᴴ*R+Rᴴ*R
  constructor
  · calc
      R+Rᴴ = R*(D+Dᴴ)*Rᴴ := by rw [mul_add,add_mul,hRD,one_mul,mul_assoc R Dᴴ Rᴴ,hDR',mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]
  · calc
      R+Rᴴ = Rᴴ*(D+Dᴴ)*R := by rw [mul_add,add_mul,hRD',one_mul,mul_assoc Rᴴ D R,hDR,mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]

lemma row_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((R*Rᴴ) i i).re = ∑ j, ‖R i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma col_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((Rᴴ*R) i i).re = ∑ j, ‖R j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) (i j : ι) :
    ‖D⁻¹ i j‖^2 ≤ (D⁻¹ i i).re ∧
      ‖D⁻¹ i j‖^2 ≤ (D⁻¹ j j).re := by
  let R := D⁻¹
  obtain ⟨hrow,hcol⟩ := inverse_gram_both D hD hreal
  have hr := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hrow
  have hc := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hcol
  change (R i i + Rᴴ i i).re = ((R*Rᴴ) i i+(R*Rᴴ) i i).re at hr
  change (R j j + Rᴴ j j).re = ((Rᴴ*R) j j+(Rᴴ*R) j j).re at hc
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    row_gram_re] at hr
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    col_gram_re] at hc
  have Hi : ‖R i j‖^2 ≤ ∑ k, ‖R i k‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R i k‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  have Hj : ‖R i j‖^2 ≤ ∑ k, ‖R k j‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R k j‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  exact ⟨by linarith only [Hi,hr],by linarith only [Hj,hc]⟩

end Astra2.BenzenoidTwoAdjacent
end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Partition the actual physical cell set by any finite root collection of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartitionGeneral {ι : Type*} (core : ι → Cell) (H : Finset Cell) where
  part : ι → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGauge (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-g u+g v

lemma pairGauge_antisymm (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) : ∀ u v,pairGauge θ g v u= -pairGauge θ g u v := by
  intro u v
  unfold pairGauge
  rw [hθ]
  ring

lemma pairGauge_phase (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (u v : Vertex) :
    phaseZ (pairGauge θ g) u v =
      (Complex.exp (Complex.I*(g u:ℂ)))⁻¹ * phaseZ θ u v * Complex.exp (Complex.I*(g v:ℂ)) := by
  unfold pairGauge phaseZ
  push_cast
  rw [show Complex.I*((θ u v:ℂ)-(g u:ℂ)+(g v:ℂ)) =
    -(Complex.I*(g u:ℂ))+Complex.I*(θ u v:ℂ)+Complex.I*(g v:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

/-! Reuse the genuine original verified phase, cross contraction,
cross determinant invariant and gauge modules. This import-only
aggregation introduces no new mathematical declaration. -/
end

section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Positive diagonal weights introduced by eliminating an attached physical
component can be normalized by a real diagonal congruence. -/
noncomputable def fluxScale {ι : Type*} [DecidableEq ι] (r : ι → ℝ) :
    Matrix ι ι ℂ := Matrix.diagonal (fun i=>(r i:ℂ))

noncomputable def fluxNormalize {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ) :
    Matrix ι ι ℂ := fun i j=>((r i:ℂ)⁻¹)*A i j*((r j:ℂ)⁻¹)

noncomputable def weightedShift {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>((r i^2:ℝ):ℂ))+(Complex.I*(t:ℂ)) • A

lemma fluxNormalize_hermitian {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (hA : A.IsHermitian) : (fluxNormalize A r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,fluxNormalize,star_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  rw [← Complex.star_def,hA.apply i j]
  ring

lemma fluxNormalize_same_color {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (color : ι → Bool) (hz : ∀ i j,color i=color j→A i j=0) :
    ∀ i j,color i=color j→fluxNormalize A r i j=0 := by
  intro i j h
  simp [fluxNormalize,hz i j h]

lemma fluxScale_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, r i≠0) :
    fluxScale r*fluxScale (fun i=>(r i)⁻¹)=1 ∧
    fluxScale (fun i=>(r i)⁻¹)*fluxScale r=1 := by
  constructor <;> ext i j <;> by_cases he : i=j <;> simp [fluxScale,Matrix.diagonal_mul,Matrix.one_apply, he,hr i,hr j]

theorem weightedShift_normalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,r i≠0) (t : ℝ) :
    weightedShift A r t=fluxScale r*(1+(Complex.I*(t:ℂ)) • fluxNormalize A r)*fluxScale r := by
  ext i j
  simp only [weightedShift,fluxScale,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.add_apply,Matrix.smul_apply,fluxNormalize,Matrix.one_apply,Matrix.diagonal_apply]
  have hi : (r i:ℂ)≠0 := by exact_mod_cast hr i
  have hj : (r j:ℂ)≠0 := by exact_mod_cast hr j
  have hi' : (r i:ℂ)*(r i:ℂ)⁻¹=1 := mul_inv_cancel₀ hi
  have hj' : (r j:ℂ)*(r j:ℂ)⁻¹=1 := mul_inv_cancel₀ hj
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl]
    push_cast
    calc
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i := rfl
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i*((r i:ℂ)*(r i:ℂ)⁻¹)^2 := by rw [hi']; ring
      _ = _ := by ring
  · simp only [if_neg h,zero_add]
    calc
      _ = Complex.I*(t:ℂ)*A i j*((r i:ℂ)*(r i:ℂ)⁻¹)*((r j:ℂ)*(r j:ℂ)⁻¹) := by rw [hi',hj'];ring
      _ = _ := by ring

theorem weightedShift_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    0<(weightedShift A r t).det := by
  have hp := bipartite_det_positive (fluxNormalize A r) color s
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t
  have hL : 0<(fluxScale r).det := by
    unfold fluxScale
    rw [Matrix.det_diagonal,←Complex.ofReal_prod]
    exact_mod_cast Finset.prod_pos (fun i _=>hr i)
  rw [weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t,Matrix.det_mul,Matrix.det_mul]
  exact mul_pos (mul_pos hL hp) hL

theorem weightedShift_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    (weightedShift A r t)⁻¹=fluxScale (fun i=>(r i)⁻¹)*
      (1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹*fluxScale (fun i=>(r i)⁻¹) := by
  let L := fluxScale r
  let J := fluxScale (fun i=>(r i)⁻¹)
  let N := (1+(Complex.I*(t:ℂ)) • fluxNormalize A r : Matrix ι ι ℂ)
  have hn : IsUnit N.det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (bipartite_det_positive (fluxNormalize A r) color s (fluxNormalize_hermitian A r hA)
      (fluxNormalize_same_color A r color hz) t))
  have hd : IsUnit (weightedShift A r t).det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (weightedShift_det_positive A r hr color s hA hz t))
  have hm : weightedShift A r t=L*N*L :=
    weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t
  have hlj : L*J=1 := (fluxScale_cancel r (fun i=>ne_of_gt (hr i))).1
  have hnn : N*N⁻¹=1 := Matrix.mul_nonsing_inv N hn
  have hright : weightedShift A r t*(J*N⁻¹*J)=1 := by
    rw [hm]
    calc
      _=L*(N*(L*J)*N⁻¹)*J := by noncomm_ring
      _=1 := by rw [hlj,mul_one,hnn,mul_one,hlj]
  calc
    _=(weightedShift A r t)⁻¹*1 := by simp
    _=(weightedShift A r t)⁻¹*(weightedShift A r t*(J*N⁻¹*J)) := by rw [hright]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- A real coordinate contraction preserves the positive-contraction
interval; this handles added diagonal load from another region. -/
theorem diagonal_scale_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (r : ι → ℝ) (hr : ∀ i,1≤r i) :
    (fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef ∧
    (1-fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef := by
  let J := fluxScale (fun i=>(r i)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have h1 := hP.conjTranspose_mul_mul_same J
  rw [hj] at h1
  have h2 := hQ.conjTranspose_mul_mul_same J
  rw [hj] at h2
  have h3 : (1-J*J).PosSemidef := by
    have H : 1-J*J=Matrix.diagonal (fun i=>((1-(r i)⁻¹^2:ℝ):ℂ)) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,pow_two]
      · simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,h]
    rw [H]
    apply Matrix.PosSemidef.diagonal
    intro i
    have hp : 0≤(r i)⁻¹ := inv_nonneg.mpr (by linarith [hr i])
    have hle : (r i)⁻¹≤1 := (inv_le_one₀ (by linarith [hr i])).mpr (hr i)
    change (0:ℂ)≤((1-(r i)⁻¹^2:ℝ):ℂ)
    exact_mod_cast (show 0≤1-(r i)⁻¹^2 by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hle),hle])
  refine ⟨h1,?_⟩
  have he : 1-J*P*J=(1-J*J)+J*(1-P)*J := by noncomm_ring
  rw [he]
  exact h3.add h2

theorem weighted_same_color_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef ∧
    (1-(weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := gram_inverse_contraction C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  have hQ : (1-G.submatrix e e).PosSemidef := by
    have h := hG.2.submatrix e
    convert h using 1
    ext j k
    simp [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,he.eq_iff,G]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      fluxScale (fun j=>(r (e j).val)⁻¹)*(G.submatrix e e)*fluxScale (fun j=>(r (e j).val)⁻¹) := by
    ext j k
    rw [weightedShift_inverse A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [bipartite_same_color_inverse (fluxNormalize A r) color s
      (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t (e j) (e k)]
  rw [heq]
  exact diagonal_scale_contraction _ hP hQ _ (fun j=>hr (e j).val)

/-- The weighted internal sector still obeys exactly the same two-terminal
validity cone used in the full one-interior and adjacent-two proofs. -/
theorem weighted_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e)
    (z : Fin 2 → ℂ) (hz' : ∀ j,‖z j‖=1) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef ∧
    (dataOf (weightedShift A r t).det.re
      (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t)).Valid (t^2) := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_contraction A r hr color s hA hz t e he
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hD := weightedShift_det_positive A r (fun i=>by linarith [hr i]) color s hA hz t
  rw [heq]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) (RCLike.pos_iff.mp hD).1 hz' hP.1 hP.2⟩

end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix


noncomputable def loadedAdj {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ :=
  fun i j=>(w (f i) (f j):ℂ)*physicalAdj H θ f i j

lemma loadedAdj_hermitian {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (f : ι → Vertex) : (loadedAdj H θ w f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,loadedAdj,star_mul,Complex.star_def,Complex.conj_ofReal,hw]
  rw [←Complex.star_def,(physicalAdj_hermitian H θ hθ f).apply i j]
  ring

lemma loadedAdj_same_color {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : loadedAdj H θ w f i j=0 := by
  simp [loadedAdj,physicalAdj_same_color H θ f i j hc]

noncomputable def loadedShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  weightedShift (loadedAdj H θ w f) (r ∘ f) t

lemma loadedShift_as_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) :
    loadedShift H θ w r f t =
      WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
        (fun i j=>if i=j then (r (f i))^2 else t*w (f i) (f j))
        (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def unloadedAt (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (u : Vertex) : Prop :=
  r u=1 ∧ ∀ v,w u v=1 ∧ w v u=1

theorem loaded_unloaded_row {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f i)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f j)).1]

theorem loaded_unloaded_col {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f j)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f i)).2]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder


theorem two_port_psd_spoke_representation (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hherm : star (S 1 0)=S 0 1)
    (hbound : ‖S 0 1‖^2≤(S 0 0).re*(S 1 1).re) :
    ∃ a b d φ : ℝ,0≤a ∧ 0≤b ∧ 0≤d ∧
      S 0 0=((a^2:ℝ):ℂ) ∧ S 1 1=((b^2+d:ℝ):ℂ) ∧
      S 0 1=((a*b:ℝ):ℂ)*phase φ ∧ S 1 0=star (((a*b:ℝ):ℂ)*phase φ) := by
  let α := (S 0 0).re
  let β := (S 1 1).re
  have ha : 0≤α := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hb : 0≤β := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have h00 : S 0 0=(α:ℂ) := real_of_complex_nonneg _ (hdiag 0)
  have h11 : S 1 1=(β:ℂ) := real_of_complex_nonneg _ (hdiag 1)
  have h10 : S 1 0=star (S 0 1) := by rw [←hherm,star_star]
  by_cases hα : α=0
  · have H : ‖S 0 1‖^2≤0 := by simpa [α,β,hα] using hbound
    have hn : ‖S 0 1‖=0 := by nlinarith only [H,norm_nonneg (S 0 1)]
    have hz := norm_eq_zero.mp hn
    refine ⟨0,0,β,0,le_rfl,le_rfl,hb,?_,?_,?_,?_⟩
    · rw [h00,hα];norm_num
    · rw [h11];norm_num
    · rw [hz];norm_num
    · rw [h10,hz];norm_num
  let a := Real.sqrt α
  have hapos : 0<a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hα))
  have hasq : a^2=α := Real.sq_sqrt ha
  let b := ‖S 0 1‖/a
  have hbn : 0≤b := div_nonneg (norm_nonneg _) hapos.le
  have hab : a*b=‖S 0 1‖ := by unfold b;field_simp [ne_of_gt hapos]
  have hbsq : b^2≤β := by
    unfold b
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hapos 2)).2
    rw [hasq,mul_comm]
    exact hbound
  obtain ⟨φ,hφ⟩ := same_phase_exists (-(S 0 1))
  have he : S 0 1=(‖S 0 1‖:ℂ)*phase φ := by
    simp only [norm_neg] at hφ
    linear_combination -hφ
  refine ⟨a,b,β-b^2,φ,hapos.le,hbn,sub_nonneg.mpr hbsq,?_,?_,?_,?_⟩
  · rw [h00,hasq]
  · rw [h11,show b^2+(β-b^2)=β by ring]
  · rw [hab];exact he
  · rw [hab,←he,h10]

end Astra2.BenzenoidSeparated

end

section
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder


noncomputable def spokeCol (a b φ : ℝ) : Matrix (Fin 2) Unit ℂ :=
  fun i _=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase (-φ)

noncomputable def spokeRow (a b φ : ℝ) : Matrix Unit (Fin 2) ℂ :=
  fun _ i=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase φ

noncomputable def spokePortD (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1:ℂ),(1+d:ℂ)]

noncomputable def spokeCorrection (a b d φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((a^2:ℝ):ℂ),((a*b:ℝ):ℂ)*phase φ;
    star (((a*b:ℝ):ℂ)*phase φ),((b^2+d:ℝ):ℂ)]

lemma spokePortD_sub_product (a b d φ : ℝ) :
    spokePortD d-spokeCol a b φ*spokeRow a b φ=1+spokeCorrection a b d φ := by
  have hp : phase (-φ)*phase φ=1 := by
    rw [phase,phase,←Complex.exp_add]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spokePortD,spokeCol,spokeRow,spokeCorrection,Matrix.diagonal_apply,
      Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply,phase_star,star_mul,
      Complex.star_def,Complex.conj_ofReal,←Complex.star_def]
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    calc
      _=1+(d:ℂ)-Complex.I^2*(b:ℂ)^2*(phase (-φ)*phase φ) := by ring
      _=_ := by rw [hp,Complex.I_sq];ring


end Astra2.BenzenoidSeparated


namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedSamePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,(‖T 0 1‖:ℂ);(‖T 0 1‖:ℂ),T 1 1]


theorem align_same_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedSamePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedSamePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists (-(T 0 1))
  have hz : T 0 1=(‖T 0 1‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedSamePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedSamePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(‖T 0 1‖:ℂ)*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(‖T 0 1‖:ℂ) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((‖T 0 1‖:ℂ)*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(‖T 0 1‖:ℂ)*(q*star q) := by
            rw [star_mul]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedSamePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedSamePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedSamePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedSamePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidSeparated


end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph


theorem lace_shared_card_two {u v : Vertex} (h : lace u v) :
    (cellsOf u∩cellsOf v).card=2 := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,false)∩cellsOf (a,b,true)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a,b+1,true)={(a,b+1),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a+1,b,true)={(a+1,b),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,true)∩cellsOf (a,b,false)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a,b-1,false)={(a,b),(a+1,b)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a-1,b,false)={(a,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix


def coreProtected (H : Finset Cell) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    unloadedAt W r (a,b,s) ∧ ∀ k,unloadedAt W r (terminal a b s k)

def awayFromCores (H : Finset Cell) (u : Vertex) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k


def GoodLoadedBody (H : Finset Cell) : Prop :=
  ∀ (θ : Vertex → Vertex → ℝ), (∀ u v,θ v u= -θ u v) →
  ∀ (W W' : Vertex → Vertex → ℝ),
    (∀ u v,W v u=W u v) → (∀ u v,W' v u=W' u v) →
    (∀ u v,0≤W u v) → (∀ u v,W u v≤W' u v) →
  ∀ (r r' : Vertex → ℝ), (∀ u,1≤r u) → (∀ u,r u≤r' u) →
    coreProtected H W r → coreProtected H W' r' →
  ∀ t : ℝ,0<t →
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖

lemma protected_restrict {H K : Finset Cell} (hle : K⊆H)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (hp : coreProtected H W r) :
    coreProtected K W r := by
  intro a b s h
  exact hp a b s (h.trans hle)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma core_terminal_lace (a b : ℤ) (s : Bool) (k : Fin 3) : lace (a,b,s) (terminal a b s k) := by
  cases s <;> fin_cases k <;> simp [terminal,lace_up,lace_down]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph


/-- Once a whole connected region is cut along edges whose endpoints
are specified roots, every remaining component has a root. -/
theorem root_supported_cut_cover {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j) :
    ∀ x : V,∃ i : Fin n,(G.deleteEdges E).Reachable (r i) x := by
  classical
  let F := G.deleteEdges E
  have lift {x y : V} (p : G.Walk x y) :
      (∃ i : Fin n,F.Reachable (r i) x) → (∃ i : Fin n,F.Reachable (r i) y) := by
    induction p with
    | nil => exact id
    | @cons x y z h p ih =>
      rintro ⟨i,hi⟩
      by_cases hc : s(x,y)∈E
      · obtain ⟨j,l,_,rfl⟩ := hcut x y hc
        exact ih ⟨l,SimpleGraph.Reachable.rfl⟩
      · exact ih ⟨i,hi.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : F.Adj x y).reachable⟩
  intro x
  obtain ⟨p⟩ := hG (r k) x
  exact lift p ⟨k,SimpleGraph.Reachable.rfl⟩


end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators


/-- In a disjoint connected-cell partition of a hole-free finite
benzenoid, if each retained part contains one true original external
neighbor root, then each part itself is hole-free. Removed cells in
any other part reach that part's outside root along its actual
connected cell graph. -/
theorem rooted_partition_hole_free_general {n : ℕ} (H : Finset Cell) (hB : IsBenzenoid H)
    (part : Fin n → Finset Cell) (r : Fin n → Cell)
    (hroot : ∀ i,r i∈part i)
    (hcover : ∀ c : Cell,c∈H↔∃ i,c∈part i)
    (hdis : ∀ i j : Fin n,i≠j→Disjoint (part i) (part j))
    (hconn : ∀ i,(cellGraph.induce (part i : Set Cell)).Connected)
    (hout : ∀ i,∃ d : Cell,d∉H ∧ cellGraph.Adj (r i) d)
    (i : Fin n) : IsBenzenoid (part i) := by
  classical
  refine ⟨⟨r i,hroot i⟩,hconn i,?_⟩
  let S := part i
  have hs : S⊆H := fun c hc=>(hcover c).mpr ⟨i,hc⟩
  let L := cellGraph.induce (S : Set Cell)ᶜ
  let K := cellGraph.induce (H : Set Cell)ᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑(S : Set Cell)ᶜ) : ∃ v : ↑(H : Set Cell)ᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨j,hj⟩ := (hcover _).mp hu
      have hji : j≠i := by intro e; subst j; exact u.property hj
      let g : (cellGraph.induce (part j : Set Cell)) →g L :=
        ⟨fun x=>⟨x.val,fun hx=>Finset.disjoint_left.mp (hdis j i hji) x.property hx⟩,fun {_ _} h=>h⟩
      let x : ↑(part j : Set Cell) := ⟨u.val,hj⟩
      let y : ↑(part j : Set Cell) := ⟨r j,hroot j⟩
      have e : g x=u := Subtype.ext rfl
      have hx : L.Reachable u (g y) := by
        have h := (hconn j x y).map g
        rwa [e] at h
      obtain ⟨d,hd,had⟩ := hout j
      let v : ↑(H : Set Cell)ᶜ := ⟨d,hd⟩
      have h : L.Adj (g y) (f v) := had
      exact ⟨v,hx.trans h.reachable⟩
    · let v : ↑(H : Set Cell)ᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hB.2.2.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hB.2.2 x y).map f).trans hy.symm)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Rooted original cell sectors, but without the old GraftedCells
(tree-like sector) assertion. When other complete triangles lie
inside the sectors that stronger old assertion would be false. -/
structure RootedSectorPartitionAny {ι : Type*} (root : ι→Cell) (H : Finset Cell) where
  part : ι→Finset Cell
  root_mem : ∀ i,root i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,
    cellGraph.Adj u v → u=root i∧v=root j


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- The diagonal colour signature turns the Hermitian adjoint of a
bipartite imaginary shift back into itself. Its inverse is therefore
Hermitian within a colour, and skew-Hermitian across the two colours. -/
theorem inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) (i j : ι) :
    let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
    star (D⁻¹ j i) = if color i=color j then D⁻¹ i j else -D⁻¹ i j := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let eps (i : ι) : ℂ := if color i then 1 else -1
  let J := Matrix.diagonal eps
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (bipartite_det_positive A color false hA hz t))
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hJJ : J*J=1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [J,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      cases he : color i <;> simp [eps,he]
    · simp [J,Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have hform : Dᴴ=J*D*J := by
    ext i j
    simp only [D,J,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hA.eq,Matrix.add_apply,Matrix.smul_apply,
      Matrix.diagonal_mul,Matrix.mul_diagonal]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI]
    by_cases h : color i=color j
    · rw [hz i j h]
      by_cases hij : i=j
      · subst j; cases he : color i <;> simp [eps,he,Matrix.one_apply]
      · simp [Matrix.one_apply,hij]
    · have hne : i≠j := fun e=>h (congrArg color e)
      rw [Matrix.one_apply_ne hne]
      cases hi : color i <;> cases hj : color j <;> simp_all [eps]
      all_goals ring
  have hDinv := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hDinv,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  have H := congrArg (fun M : Matrix ι ι ℂ => M i j) hInv
  rw [← Matrix.conjTranspose_nonsing_inv] at H
  simp only [Matrix.conjTranspose_apply,J,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
  change star (D⁻¹ j i)=_
  rw [H]
  cases hi : color i <;> cases hj : color j <;> simp [eps,hi,hj] <;> ring

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

lemma weighted_inverse_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    (weightedShift A r t)⁻¹ i j =
      ((r i)⁻¹:ℝ)*((1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹ i j)*((r j)⁻¹:ℝ) := by
  rw [weightedShift_inverse A r hr color s hA hz t]
  simp [fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]

lemma weighted_inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    star ((weightedShift A r t)⁻¹ j i)=
      if color i=color j then (weightedShift A r t)⁻¹ i j else -((weightedShift A r t)⁻¹ i j) := by
  have H := inverse_colour_parity (fluxNormalize A r) color
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t i j
  dsimp only at H
  rw [weighted_inverse_entry A r hr color s hA hz t j i,
    weighted_inverse_entry A r hr color s hA hz t i j]
  have hi : star (((r i)⁻¹:ℝ):ℂ)=(((r i)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  have hj : star (((r j)⁻¹:ℝ):ℂ)=(((r j)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  simp only [star_mul,hi,hj,H]
  split_ifs <;> ring

lemma weighted_inverse_diagonal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i : ι) :
    0≤(weightedShift A r t)⁻¹ i i := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  have H := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i i
  have Hr : 0≤(N⁻¹ i i).re := (sq_nonneg _).trans H.1
  have H' := inverse_colour_parity M color hM hM0 t i i
  change star (N⁻¹ i i)=if color i=color i then N⁻¹ i i else -(N⁻¹ i i) at H'
  rw [if_pos rfl] at H'
  have Hi := congrArg Complex.im H'
  simp only [Complex.star_def,Complex.conj_im] at Hi
  have hnon : 0≤N⁻¹ i i := RCLike.nonneg_iff.mpr ⟨Hr,by change (N⁻¹ i i).im=0; linarith only [Hi]⟩
  have hrinv : 0≤(((r i)⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr (hr i).le
  rw [weighted_inverse_entry A r hr color s hA hz t i i]
  exact mul_nonneg (mul_nonneg hrinv hnon) hrinv


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- An added real diagonal load of at least one preserves both
opposite-colour resolvent entry contraction inequalities. This follows
by normalization to the unit diagonal and contraction at both physical
coordinates, not by assuming the weighted inverse is unit-diagonal. -/
theorem weighted_cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ i i).re ∧
      ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ j j).re := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  obtain ⟨h0,h1⟩ := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i j
  have hinv (u : ι) : 0≤(r u)⁻¹ ∧ (r u)⁻¹≤1 :=
    ⟨inv_nonneg.mpr (hrp u).le,(inv_le_one₀ (hrp u)).mpr (hr u)⟩
  have H (u v : ι) : (weightedShift A r t)⁻¹ u v=
      (((r u)⁻¹:ℝ):ℂ)*N⁻¹ u v*(((r v)⁻¹:ℝ):ℂ) :=
    weighted_inverse_entry A r hrp color s hA hz t u v
  have Hnorm : ‖(weightedShift A r t)⁻¹ i j‖^2=
      (r i)⁻¹^2*(r j)⁻¹^2*‖N⁻¹ i j‖^2 := by
    rw [H,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hinv i).1,abs_of_nonneg (hinv j).1]
    ring
  have Hdiag (u : ι) : ((weightedShift A r t)⁻¹ u u).re=(r u)⁻¹^2*(N⁻¹ u u).re := by
    rw [H]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
      sub_zero,zero_add,add_zero]
    ring
  have hsqle (u : ι) : (r u)⁻¹^2≤1 := by
    have H := pow_le_pow_left₀ (hinv u).1 (hinv u).2 2
    simpa using H
  rw [Hnorm,Hdiag,Hdiag]
  constructor
  · have H := mul_le_mul_of_nonneg_right (hsqle j) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r i)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h0 (sq_nonneg (r i)⁻¹)
    calc
      _=(r i)⁻¹^2*((r j)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r i)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''
  · have H := mul_le_mul_of_nonneg_right (hsqle i) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r j)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h1 (sq_nonneg (r j)⁻¹)
    calc
      _=(r j)⁻¹^2*((r i)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r j)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''

/-- The actual weighted opposite-colour effective sector retains the
same quantitative cone as the original unweighted diamond sector,
provided its physical interface edges remain unit-weighted. -/
theorem weighted_cross_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1)
    (hc : color (e 0)≠color (e 1)) :
    let D := weightedShift A r t
    let S := effectiveSector e z D t
    (∀ i,0≤S i i) ∧ star (S 1 0)= -S 0 1 ∧ CrossValid (t^2) (dataOf D.det.re S) := by
  classical
  dsimp only
  let D := weightedShift A r t
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hD : 0<D.det := weightedShift_det_positive A r hrp color s hA hz t
  have he : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  have hDiag (i : Fin 2) : 0≤R i i :=
    weighted_inverse_diagonal_nonneg A r hrp color s hA hz t _
  have hx : star (R 1 0)= -R 0 1 := by
    have H := weighted_inverse_colour_parity A r hrp color s hA hz t (e 0) (e 1)
    simpa [R,D,hc] using H
  have hdpos : 0<D.det.re := (RCLike.pos_iff.mp hD).1
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hm]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hx
    rw [H]
    ring
  obtain ⟨hA,hB⟩ := weighted_cross_inverse_entry_bounds A r hr color s hA hz t (e 0) (e 1)
  rw [he]
  refine ⟨hSdiag,hSkew,hdpos,(RCLike.nonneg_iff.mp (hSdiag 0)).1,
    (RCLike.nonneg_iff.mp (hSdiag 1)).1,norm_nonneg _,?_,?_⟩
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 0 0).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 0 0).re := hA
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 1 1).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 1 1).re := hB
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]

end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def centerPairMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,Complex.I*(t:ℂ);Complex.I*(t:ℂ),1]

noncomputable def centerPairInverse (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/((1+t^2:ℝ):ℂ)) • (!![1,-Complex.I*(t:ℂ);-Complex.I*(t:ℂ),1] :
    Matrix (Fin 2) (Fin 2) ℂ)

theorem centerPair_det (t : ℝ) : (centerPairMatrix t).det = ((1+t^2:ℝ):ℂ) := by
  simp [centerPairMatrix,Matrix.det_fin_two]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem centerPair_inv (t : ℝ) : (centerPairMatrix t)⁻¹=centerPairInverse t := by
  have H : (centerPairMatrix t)*(centerPairInverse t)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centerPairMatrix,centerPairInverse,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  calc
    _ = (centerPairMatrix t)⁻¹*1 := by simp
    _ = (centerPairMatrix t)⁻¹*((centerPairMatrix t)*(centerPairInverse t)) := by rw [H]
    _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loadedShift_pairGauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (pairGauge θ g) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (pairGauge θ g) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      calc
        _ = ((d i)⁻¹*d i)*((r (f i))^2:ℝ) := by rw [inv_mul_cancel₀ (hd i),one_mul]
        _ = _ := by ring
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,pairGauge_phase,d]
        ring
      · simp [WeightedDet.weightedPhaseMatrix,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(loadedShift H θ w r f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(loadedShift H θ w r f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

def SameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=-(d.b:ℂ)*phase φ ∧ S 1 0=-(d.b:ℂ)*phase (-φ)

def CrossShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1= -Complex.I*(d.b:ℂ)*phase φ ∧ S 1 0= -Complex.I*(d.b:ℂ)*phase (-φ)

lemma same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ, SameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0= -(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _ = star (-(‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _ = _ := by
      rw [star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_ofReal]
      ring


lemma same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hzero : S 0 1≤0) : SameShape S (dataOf D S) 0 := by
  have H := neg_nonneg.mpr hzero
  have H0 : -S 0 1=(‖S 0 1‖:ℂ) := by
    rw [real_of_complex_nonneg _ H,←complex_norm_eq_re_of_nonneg _ H,norm_neg]
  have hφ : S 0 1= -(‖S 0 1‖:ℂ) := by linear_combination -H0
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using hφ
  · rw [← hS.isHermitian.apply 1 0,hφ,star_neg]
    simp [dataOf,phase_zero,Complex.star_def,Complex.conj_ofReal]

lemma cross_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    ∃ φ, CrossShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := cross_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),hφ,?_⟩
  change S 1 0= -Complex.I*(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (star (S 1 0)) := by simp
    _ = star (-S 0 1) := congrArg star hskew
    _ = star (-(-Complex.I*(‖S 0 1‖:ℂ)*phase φ)) := congrArg (fun q : ℂ=> star (-q)) hφ
    _ = _ := by
      rw [star_neg,star_mul,star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
      ring


lemma cross_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1)
    (hzero : ∃ f : ℝ,0≤f ∧ S 0 1= -Complex.I*(f:ℂ)) :
    CrossShape S (dataOf D S) 0 := by
  obtain ⟨f,hf,he⟩ := hzero
  have hn : ‖S 0 1‖=f := by
    rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hf]
  refine ⟨real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),?_,?_⟩
  · simpa [dataOf,phase_zero,hn] using he
  · change S 1 0 = -Complex.I*(‖S 0 1‖:ℂ)*phase (-0)
    calc
      _ = star (star (S 1 0)) := by simp
      _ = star (-S 0 1) := congrArg star hskew
      _ = star (-(-Complex.I*(f:ℂ))) := congrArg (fun q : ℂ=>star (-q)) he
      _ = _ := by
        rw [hn,neg_zero,phase_zero,star_neg,star_mul,star_neg]
        simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
        ring


end Astra2.BenzenoidTwoAdjacent
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma rootAny_sector_core_mem_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i : ι) : core i∈p.part i :=
  p.root_mem i


theorem rootAny_sector_vertex_shared_cell_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1


theorem rootAny_sector_vertices_inter_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := rootAny_sector_vertex_shared_cell_general p i j hne u hj c hc hcu
    have e2 := rootAny_sector_vertex_shared_cell_general p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,rootAny_sector_core_mem_general p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,rootAny_sector_core_mem_general p j,hj⟩⟩


theorem rootAny_sector_shared_vertex_edge_iff_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := rootAny_sector_vertex_shared_cell_general p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,rootAny_sector_core_mem_general p i⟩⟩


theorem rootAny_sector_edge_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩


theorem rootAny_sector_vertex_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


end


section

/- Exact source component BenzenoidSafeFiniteVertexLoadV1 ce8251a0bdf81adb49f0023fa682142612593f06 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Independently replace the weights or phase of edges whose two
endpoints are in the specified finite protected-safe vertex set. -/
noncomputable def replaceSafePair (U : Finset Vertex) (A B : Vertex→Vertex→ℝ) :
    Vertex→Vertex→ℝ := fun u v=>if u∈U∧v∈U then B u v else A u v

noncomputable def replaceSafeDiagonal (U : Finset Vertex) (r s : Vertex→ℝ) :
    Vertex→ℝ := fun u=>if u∈U then s u else r u

lemma replaceSafePair_symm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u=A u v) (hB : ∀ u v,B v u=B u v) :
    ∀ u v,replaceSafePair U A B v u=replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_antisymm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u= -A u v) (hB : ∀ u v,B v u= -B u v) :
    ∀ u v,replaceSafePair U A B v u= -replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_nonneg (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,0 ≤ A u v) (hB : ∀ u v,0 ≤ B u v) :
    ∀ u v,0 ≤ replaceSafePair U A B u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafePair_mono (U : Finset Vertex) (A A' B B' : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A u v ≤ A' u v) (hB : ∀ u v,B u v ≤ B' u v) :
    ∀ u v,replaceSafePair U A B u v ≤ replaceSafePair U A' B' u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafeDiagonal_mono (U : Finset Vertex) (r r' s s' : Vertex→ℝ)
    (hr : ∀ u,r u ≤ r' u) (hs : ∀ u,s u ≤ s' u) :
    ∀ u,replaceSafeDiagonal U r s u ≤ replaceSafeDiagonal U r' s' u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

lemma replaceSafeDiagonal_ge_one (U : Finset Vertex) (r s : Vertex→ℝ)
    (hr : ∀ u,1 ≤ r u) (hs : ∀ u,1 ≤ s u) :
    ∀ u,1 ≤ replaceSafeDiagonal U r s u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

/-- All protected rows outside the selected safe set are unchanged.
This is the actual strong weighted-body hypothesis, not a merely
formal assertion of diagonal safety. -/
theorem replaceSafe_coreProtected {H : Finset Cell}
    (U : Finset Vertex) (hU : ∀ u∈U,awayFromCores H u)
    (W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (hp : coreProtected H W r) :
    coreProtected H (replaceSafePair U W W') (replaceSafeDiagonal U r r') := by
  intro a b s h
  obtain ⟨hc,hm⟩ := hp a b s h
  have ha : (a,b,s)∉U := fun hmem=>(hU _ hmem a b s h).1 rfl
  have hb (j : Fin 3) : terminal a b s j∉U := fun hmem=>(hU _ hmem a b s h).2 j rfl
  refine ⟨?_,fun j=>?_⟩
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,ha] using hc
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,hb j] using hm j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSafeLoadedShiftEntriesV1 aff28f78236a0820dd8c9ff684e1678c4f2e9725 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- A safe finite vertex modification never alters any physical
matrix entry having at least one endpoint outside the modified set.
This includes the diagonal exactly when that physical vertex is
outside the set. -/
theorem loadedShift_safe_replace_outside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (h : f i∉U∨f j∉U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H θ W r f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j
  · subst j
    have hu : f i∉U := h.elim id id
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,hu]
  · have hh : ¬(f i∈U∧f j∈U) := by
      intro q
      rcases h with h|h
      · exact h q.1
      · exact h q.2
    simp [WeightedDet.weightedPhaseMatrix,replaceSafePair,phaseZ,hh,e]

/-- On the selected finite physical block both entries instead
use the specified external weights, phases and diagonal loads. -/
theorem loadedShift_safe_replace_inside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (hi : f i∈U) (hj : f j∈U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H φ W' r' f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j <;>
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,replaceSafePair,phaseZ,hi,hj,e]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior

/-- All complex physical off-diagonal entries can be represented by
positive real amplitudes and a phase of an imaginary adjacency. -/
lemma positive_imaginary_phase_exists (z : ℂ) :
    ∃ φ : ℝ,z=Complex.I*(‖z‖:ℂ)*Complex.exp (Complex.I*(φ:ℂ)) := by
  let w := -Complex.I*z
  refine ⟨Complex.arg w,?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I w
  have hn : ‖w‖=‖z‖ := by simp [w,norm_mul]
  rw [hn,mul_comm (Complex.arg w : ℂ) Complex.I] at H
  calc
    z = Complex.I*w := by
      change z=Complex.I*(-Complex.I*z)
      rw [show Complex.I*(-Complex.I*z)= -(Complex.I^2)*z by ring,Complex.I_sq] <;> ring
    _ = Complex.I*((‖z‖:ℂ)*Complex.exp (Complex.I*(Complex.arg w:ℂ))) :=
      congrArg (fun q : ℂ=>Complex.I*q) H.symm
    _ = _ := by ring

/-- The diagonal-independent antisymmetric phase choice for every
off-diagonal entry of a skew-Hermitian physical matrix. Assigning
each unordered pair only once bypasses any fixed lattice orientation
or separate treatment of the three possible core-pair coordinates. -/
theorem skew_physical_matrix_phase_fields {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j)) :
    ∃ θ : ι→ι→ℝ, (∀ i j,θ j i= -θ i j) ∧
      ∀ i j,i≠j→M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(θ i j:ℂ)) := by
  classical
  let α : ι→ι→ℝ := fun i j=>Classical.choose (positive_imaginary_phase_exists (M i j))
  have hα (i j : ι) : M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(α i j:ℂ)) :=
    Classical.choose_spec (positive_imaginary_phase_exists (M i j))
  let e := Fintype.equivFin ι
  let θ : ι→ι→ℝ := fun i j=>if e i<e j then α i j else if e j<e i then -α j i else 0
  refine ⟨θ,?_,?_⟩
  · intro i j
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [θ,h,not_lt_of_ge h.le]
    · have he : i=j := e.injective h
      subst j
      simp [θ]
    · simp [θ,h,not_lt_of_ge h.le]
  · intro i j hne
    rcases lt_or_gt_of_ne (show e i≠e j from fun h=>hne (e.injective h)) with h|h
    · simpa [θ,h] using hα i j
    · have hnorm : ‖M i j‖=‖M j i‖ := by
        rw [hskew j i hne.symm]
        simp
      have hstar : star (Complex.exp (Complex.I*(α j i:ℂ))) =
          Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
        rw [Complex.star_def,←Complex.exp_conj]
        congr 1
        simp [Complex.conj_I] <;> ring
      calc
        M i j = -star (M j i) := hskew j i hne.symm
        _ = -star (Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*(α j i:ℂ))) :=
          congrArg (fun z : ℂ=> -star z) (hα j i)
        _ = Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
          simp only [star_mul,hstar,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
          ring
        _ = _ := by rw [←hnorm,show θ i j= -α j i by simp [θ,h,not_lt_of_ge h.le]]

end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix


noncomputable def phaseFreeRetainedMatrix {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j=>if i=j then M i j else Complex.I*(‖M i j‖:ℂ)

noncomputable def imaginaryAmplitudeMatrix {ι κ : Type*}
    (B : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j=>Complex.I*(‖B i j‖:ℂ)

theorem phaseFreeRetained_submatrix_equiv {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (e : ι≃κ) (M : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (M.submatrix e e)=(phaseFreeRetainedMatrix M).submatrix e e := by
  ext i j
  simp [phaseFreeRetainedMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

theorem phaseFreeRetained_fromBlocks {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (Matrix.fromBlocks A B C D)=
      Matrix.fromBlocks (phaseFreeRetainedMatrix A) (imaginaryAmplitudeMatrix B)
        (imaginaryAmplitudeMatrix C) (phaseFreeRetainedMatrix D) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [phaseFreeRetainedMatrix,imaginaryAmplitudeMatrix]

theorem phaseFreeRetained_diagonal {ι : Type*} [DecidableEq ι] (d : ι→ℂ) :
    phaseFreeRetainedMatrix (Matrix.diagonal d)=Matrix.diagonal d := by
  ext i j
  by_cases h : i=j <;> simp [phaseFreeRetainedMatrix,Matrix.diagonal_apply,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- An arbitrary finite physical retained matrix with real positive
diagonal, skew-Hermitian off-diagonal entries and actual lattice edge
support can be encoded in one set of nonnegative symmetric real edge
weights, positive diagonal masses, and an antisymmetric real phase.
The zero-phase matrix with the same weights and masses is exactly
the positive-imaginary-amplitude matrix. Thus realizations of the
two- and three-spoke comparison loads use a single generic operator,
not separately guessed lattice orientations. -/
theorem physical_retained_matrix_realization {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Finset Cell) (f : ι→Vertex) (hf : Function.Injective f)
    (M : Matrix ι ι ℂ) (hdiag : ∀ i,1≤(M i i).re ∧ (M i i).im=0)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j))
    (hzero : ∀ i j,i≠j→¬IsEdge H (f i) (f j)→M i j=0)
    (t : ℝ) (ht : 0<t) :
    ∃ θ W r, (∀ u v,θ v u= -θ u v) ∧ (∀ u v,W v u=W u v) ∧
      (∀ u v,0≤W u v) ∧ (∀ u,1≤r u) ∧
      loadedShift H θ W r f t=M ∧
      loadedShift H (fun _ _=>0) W r f t=phaseFreeRetainedMatrix M := by
  classical
  obtain ⟨φ,hφ,hrepr⟩ := skew_physical_matrix_phase_fields M hskew
  let g : Vertex→ι := Function.invFun f
  have hg (i : ι) : g (f i)=i := Function.leftInverse_invFun hf i
  let θ : Vertex→Vertex→ℝ := fun u v=>φ (g u) (g v)
  let W : Vertex→Vertex→ℝ := fun u v=>‖M (g u) (g v)‖/t
  let r : Vertex→ℝ := fun u=>Real.sqrt (M (g u) (g u)).re
  have hnorm (i j : ι) : ‖M j i‖=‖M i j‖ := by
    by_cases h : i=j
    · subst j; rfl
    · rw [hskew i j h]
      simp
  have hd (i : ι) : ((r (f i))^2:ℝ)=(M i i).re := by
    simp only [r,hg]
    exact Real.sq_sqrt (zero_le_one.trans (hdiag i).1)
  have hc (i : ι) : (((r (f i))^2:ℝ):ℂ)=M i i := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hd i
    · exact (Complex.ofReal_im ((r (f i))^2)).trans (hdiag i).2.symm
  have hw (i j : ι) : t*W (f i) (f j)=‖M i j‖ := by
    simp only [W,hg]
    field_simp [ht.ne']
  have hp (i j : ι) :
      phaseZ θ (f i) (f j)=Complex.exp (Complex.I*(φ i j:ℂ)) := by
    simp [phaseZ,θ,hg]
  refine ⟨θ,W,r,fun u v=>hφ (g u) (g v),fun u v=>?_,
    fun u v=>div_nonneg (norm_nonneg _) ht.le,
    fun u=>Real.one_le_sqrt.mpr (hdiag (g u)).1,?_,?_⟩
  · dsimp [W]
    rw [hnorm (g u) (g v)]
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_pos he]
        rw [hw,hp]
        exact (hrepr i j h).symm
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_neg he]
        exact (hzero i j h he).symm
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_neg h,if_pos he]
        rw [hw,phaseZ_zero,mul_one]
      · simp [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,h,he,hzero i j h he]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- The selected physical center and the two same-colour ports.
The real weights already incorporate the common positive t. -/
noncomputable def pairStarRetainedMatrix (a b d φ : ℝ) :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (spokePortD d) (spokeCol a b φ) (spokeRow a b φ) 1

theorem pairStarRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (a b d φ : ℝ) :
    (pairStarRetainedMatrix a b d φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
        (0 : Matrix Unit (Fin 2) ℂ) 0).det =
      (1+S+spokeCorrection a b d φ).det := by
  rw [pairStarRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  calc
    spokePortD d+S-spokeCol a b φ*spokeRow a b φ =
      (spokePortD d-spokeCol a b φ*spokeRow a b φ)+S := by abel
    _ = _ := by rw [spokePortD_sub_product]; abel

theorem pairStarRetained_phaseFree (a b d φ : ℝ) (ha : 0≤a) (hb : 0≤b) :
    phaseFreeRetainedMatrix (pairStarRetainedMatrix a b d φ) =
      pairStarRetainedMatrix a b d 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (1:Matrix Unit Unit ℂ)=1 := by
    ext i j
    cases i
    cases j
    simp [phaseFreeRetainedMatrix]
  have hB : imaginaryAmplitudeMatrix (spokeCol a b φ)=spokeCol a b 0 := by
    ext i j
    fin_cases i <;>
      simp [imaginaryAmplitudeMatrix,spokeCol,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (spokeRow a b φ)=spokeRow a b 0 := by
    ext i j
    fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,spokeRow,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  simp only [pairStarRetainedMatrix,phaseFreeRetained_fromBlocks,
    spokePortD,phaseFreeRetained_diagonal,hB,hC,hD]

/-- Every diagonal mass and every off-diagonal coupling in the
star template has exactly the sign required by the original physical
loaded matrix realization. -/
theorem pairStarRetained_valid (a b d φ : ℝ) (hd : 0≤d) :
    (∀ i,1≤(pairStarRetainedMatrix a b d φ i i).re ∧
        (pairStarRetainedMatrix a b d φ i i).im=0) ∧
    (∀ i j,i≠j→pairStarRetainedMatrix a b d φ j i =
        -star (pairStarRetainedMatrix a b d φ i j)) ∧
    (∀ i j : Fin 2,i≠j→pairStarRetainedMatrix a b d φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply, hd]
    · cases j
      simp [pairStarRetainedMatrix,Matrix.one_apply]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;>
        simp_all [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply]
    · fin_cases i <;>
        simp [pairStarRetainedMatrix,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · fin_cases j <;>
        simp [pairStarRetainedMatrix,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · cases i
      cases j
      exact (h rfl).elim
  · intro i j h
    simp [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder


noncomputable def pairChainCoupling (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun _=>Complex.I*(x:ℂ))

noncomputable def pairChainOutside (q x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainCoupling x * (centerPairMatrix q)⁻¹ * pairChainCoupling x)


theorem pairChainOutside_eq (q x : ℝ) :
    pairChainOutside q x =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ);
         -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ),((x^2/(1+q^2):ℝ):ℂ)] := by
  unfold pairChainOutside
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairChainCoupling,centerPairInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,Matrix.neg_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(q:ℂ)^2)≠0 by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior

noncomputable def pairChainPhaseB (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase φ,Complex.I*(x:ℂ)]
noncomputable def pairChainPhaseC (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase (-φ),Complex.I*(x:ℂ)]

noncomputable def pairChainPhaseOutside (q x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ)

theorem pairChainPhaseOutside_eq (q x φ : ℝ) :
    pairChainPhaseOutside q x φ =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase φ;
          -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase (-φ),((x^2/(1+q^2):ℝ):ℂ)] := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![phase φ,1]
  have hQ : Qᴴ=Matrix.diagonal ![phase (-φ),1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply,phase_star]
  have hb : pairChainPhaseB x φ=Q*pairChainCoupling x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseB,Q,pairChainCoupling,Matrix.diagonal_mul,Matrix.diagonal_apply] <;> ring
  have hc : pairChainPhaseC x φ=pairChainCoupling x*Qᴴ := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseC,pairChainCoupling,Matrix.mul_diagonal,Matrix.diagonal_apply] <;> ring
  have he : pairChainPhaseOutside q x φ=Q*pairChainOutside q x*Qᴴ := by
    simp only [pairChainPhaseOutside,pairChainOutside,hb,hc,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  rw [he,pairChainOutside_eq,hQ]
  have hunit : phase φ*phase (-φ)=1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  unfold Q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal] <;> try ring
  calc
    _=((x:ℂ)^2*(1+(q:ℂ)^2)⁻¹)*(phase φ*phase (-φ)) := by ring
    _=_ := by rw [hunit,mul_one]


theorem arbitrary_opposite_load_phase_realization (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ q x a b φ : ℝ,0<q ∧ 0 ≤ x ∧ 0 ≤ a ∧ 0 ≤ b ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ=
        T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x 0=
        !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]+
          (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := real_of_complex_nonneg _ (hdiag 0)
  have h11 := real_of_complex_nonneg _ (hdiag 1)
  have h10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hskew
  obtain ⟨φ,hφ⟩ := cross_phase_exists (T 0 1)
  by_cases hz : c=0
  · have hzero : T 0 1=0 := norm_eq_zero.mp hz
    refine ⟨1,0,(T 0 0).re+ε,(T 1 1).re+ε,0,by norm_num,le_rfl,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 hε.le,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 1)).1 hε.le,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,hzero,h10,←h00,←h11,Complex.ofReal_add] <;> ring
  · let q := c/ε
    have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
    have hq : 0<q := div_pos hc' hε
    let x := Real.sqrt (c*(1+q^2)/q)
    have hxx : x^2=c*(1+q^2)/q := Real.sq_sqrt (div_nonneg (mul_nonneg hc (by positivity)) hq.le)
    have hden : 1+q^2≠0 := by positivity
    have hA : x^2/(1+q^2)=ε := by
      rw [hxx]
      dsimp [q]
      field_simp [hz,hε.ne'] <;> ring
    have hB : q*x^2/(1+q^2)=c := by
      rw [hxx];field_simp [hq.ne',hden] <;> ring
    have h10' : T 1 0= -Complex.I*(c:ℂ)*phase (-φ) := by
      rw [h10,hφ,star_mul,star_mul,star_neg,phase_star,
        show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
        show star ((c:ℝ):ℂ)=(c:ℂ) by simp [Complex.star_def]]
      ring
    refine ⟨q,x,(T 0 0).re,(T 1 1).re,φ,hq,Real.sqrt_nonneg _,
      (RCLike.nonneg_iff.mp (hdiag 0)).1,(RCLike.nonneg_iff.mp (hdiag 1)).1,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq,hA,hB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
          ←h00,←h11,←hφ,←h10',phase_zero] <;> ring
    all_goals
      first
      | exact (show -(Complex.I*(c:ℂ)*phase φ)=T 0 1 from
          calc
            _=-Complex.I*(c:ℂ)*phase φ := by ring
            _=_ := hφ.symm)
      | exact (show -(Complex.I*(c:ℂ)*phase (-φ))=T 1 0 from
          calc
            _=-Complex.I*(c:ℂ)*phase (-φ) := by ring
            _=_ := h10'.symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Filter
open scoped Matrix ComplexOrder Topology


theorem determinant_comparison_zero_diagonal_limit (A A' : Matrix (Fin 2) (Fin 2) ℂ)
    (D D' : ℝ)
    (h : ∀ ε : ℝ,0<ε →
      D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re ≤
      D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    D*A.det.re ≤ D'*A'.det.re := by
  let f : ℝ→ℝ := fun ε=>D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  let g : ℝ→ℝ := fun ε=>D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  letI : NeBot (𝓝[Set.Ioi (0:ℝ)] 0) := nhdsWithin_Ioi_neBot (le_rfl : (0:ℝ) ≤ 0)
  have he : ∀ᶠ ε in 𝓝[Set.Ioi (0:ℝ)] 0,f ε ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h ε hε
  have H := le_of_tendsto_of_tendsto hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt he
  simpa [f,g] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder


noncomputable def pairPathRetainedMatrix (q x a b φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal ![(1:ℂ)+a,1+b])
    (pairChainPhaseB x φ) (pairChainPhaseC x φ) (centerPairMatrix q)

theorem pairPathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x a b φ : ℝ) :
    (pairPathRetainedMatrix q x a b φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det =
      ((1+q^2:ℝ):ℂ) *
        (1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ).det := by
  have hd : IsUnit (centerPairMatrix q).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [pairPathRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det]
  have hD : Matrix.diagonal ![(1:ℂ)+a,1+b] =
      (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply]
  rw [hD]
  unfold pairChainPhaseOutside
  rw [show (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+S-
      pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ=
      1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+
      -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ) by abel]

theorem pairPathRetained_phaseFree (q x a b φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    phaseFreeRetainedMatrix (pairPathRetainedMatrix q x a b φ) =
      pairPathRetainedMatrix q x a b 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (centerPairMatrix q)=centerPairMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseFreeRetainedMatrix,centerPairMatrix,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hq]
  have hB : imaginaryAmplitudeMatrix (pairChainPhaseB x φ)=pairChainPhaseB x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseB,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (pairChainPhaseC x φ)=pairChainPhaseC x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseC,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  simp only [pairPathRetainedMatrix,phaseFreeRetained_fromBlocks,
    phaseFreeRetained_diagonal,hB,hC,hD]

theorem pairPathRetained_valid (q x a b φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ i,1 ≤ (pairPathRetainedMatrix q x a b φ i i).re ∧
        (pairPathRetainedMatrix q x a b φ i i).im=0) ∧
    (∀ i j,i≠j→pairPathRetainedMatrix q x a b φ j i =
        -star (pairPathRetainedMatrix q x a b φ i j)) ∧
    (∀ i j : Fin 2,i≠j→pairPathRetainedMatrix q x a b φ (.inl i) (.inl j)=0) ∧
    (∀ i j : Fin 2,i≠j→
        pairPathRetainedMatrix q x a b φ (.inl i) (.inr j)=0 ∧
        pairPathRetainedMatrix q x a b φ (.inr j) (.inl i)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [pairPathRetainedMatrix,Matrix.diagonal_apply,ha,hb]
    · fin_cases j <;> simp [pairPathRetainedMatrix,centerPairMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [pairPathRetainedMatrix,centerPairMatrix,pairChainPhaseB,pairChainPhaseC,
        Matrix.diagonal_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  constructor
  · intro i j h
    simp [pairPathRetainedMatrix,Matrix.diagonal_apply,h]
  · intro i j h
    simp [pairPathRetainedMatrix,pairChainPhaseB,pairChainPhaseC,Matrix.diagonal_apply,h,Ne.symm h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder


theorem arbitrary_opposite_load_of_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x a b φ : ℝ,0<q→0 ≤ x→0 ≤ a→0 ≤ b→
      D*(pairPathRetainedMatrix q x a b φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re ≤
      D'*(pairPathRetainedMatrix q x a b 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1) :
    D*(1+S+T).det.re ≤ D'*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply determinant_comparison_zero_diagonal_limit
  intro ε hε
  obtain ⟨q,x,a,b,φ,hq,hx,ha,hb,hT,hT0⟩ :=
    arbitrary_opposite_load_phase_realization T hdiag hskew ε hε
  have H := h q x a b φ hq hx ha hb
  rw [pairPathRetained_det,pairPathRetained_det,add_assoc (1+S),
    add_assoc (1+S'),hT,hT0,←add_assoc,←add_assoc] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0<1+q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+q^2)*(1+S+T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := by ring
    _ ≤ D'*((1+q^2)*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)+
        (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := H
    _ = _ := by ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Genuine star tests suffice for comparison against every admissible
same-colour two-port exterior. Both its diagonal and its magnitude are
encoded by actual nonnegative physical weights. -/
theorem arbitrary_same_load_of_star_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ a b d φ : ℝ,0 ≤ a→0 ≤ b→0 ≤ d→
      D*(pairStarRetainedMatrix a b d φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
          (0 : Matrix Unit (Fin 2) ℂ) 0).det.re ≤
      D'*(pairStarRetainedMatrix a b d 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) Unit ℂ)
          (0 : Matrix Unit (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedSamePort T).det.re := by
  have hb : ‖T 0 1‖^2 ≤ (T 0 0).re*(T 1 1).re := by
    have H := (RCLike.nonneg_iff.mp hT.det_nonneg).1
    change 0 ≤ T.det.re at H
    rw [psd_two_det_re _ hT] at H
    linarith
  obtain ⟨a,b,d,φ,ha,hb,hd,h0,h1,h01,h10⟩ :=
    two_port_psd_spoke_representation T (fun i=>hT.diag_nonneg)
      (hT.isHermitian.apply 0 1) hb
  have hn : ‖phase φ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hnorm : ‖T 0 1‖=a*b := by
    rw [h01,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg ha hb),hn,mul_one]
  have hTrep : spokeCorrection a b d φ=T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spokeCorrection,h0,h1,h01,h10]
  have hTzero : spokeCorrection a b d 0=alignedSamePort T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spokeCorrection,alignedSamePort,h0,h1,hnorm,phase_zero,Complex.star_def,Complex.conj_ofReal]
  have H := h a b d φ ha hb hd
  rw [pairStarRetained_det,pairStarRetained_det,hTrep,hTzero] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior

/-- A same-colour Schur correction must have the zero-phase negative
real cross entry if even the rank-one load cancelling its cross entry
cannot improve the determinant over the positive real rank-one load.
This is the sign extraction needed from a strong zero-flux sector
comparison, independent of the number of interior cores in that sector. -/
theorem same_port_sign_from_cancelling_load (z : ℂ)
    (h : Complex.normSq (z+(‖z‖:ℂ))≤0) :
    z=-(‖z‖:ℂ) := by
  have h0 : Complex.normSq (z+(‖z‖:ℂ))=0 :=
    le_antisymm h (Complex.normSq_nonneg _)
  have he : z+(‖z‖:ℂ)=0 := Complex.normSq_eq_zero.mp h0
  calc
    z = (z+(‖z‖:ℂ))-(‖z‖:ℂ) := by ring
    _ = _ := by rw [he,zero_sub]

/-- For opposite colours, a three-edge chain has negative imaginary
cross load at zero phase. If alignment with the actual complex entry
cannot improve the determinant, the entry is already negative
imaginary. No assumptions on its argument are needed. -/
theorem opposite_port_sign_from_aligned_load (z : ℂ)
    (h : Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(‖z‖:ℂ))) :
    z= -Complex.I*(‖z‖:ℂ) := by
  let c := ‖z‖
  have hc : c^2=z.re*z.re+z.im*z.im := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq]
  change Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(c:ℂ)) at h
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,mul_zero,
    sub_zero,zero_add,add_zero] at h
  have hs : z.re^2+(z.im+c)^2≤0 := by nlinarith only [hc,h]
  have hx : z.re^2=0 := le_antisymm (by linarith only [hs,sq_nonneg (z.im+c)]) (sq_nonneg _)
  have hy : (z.im+c)^2=0 := le_antisymm (by linarith only [hs,sq_nonneg z.re]) (sq_nonneg _)
  have hx' : z.re=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hx)
  have hy' : z.im+c=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hy)
  apply Complex.ext
  · simp [hx']
  · simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,zero_add]
    change z.im= -0 * 0 + -1 * c
    linarith only [hy']

end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Detected by the actual cancelled cross coupling, a zero-phase
same-colour physical sector must have its negative real cross sign.
This uses the comparison with the same weights on both sides. -/
theorem same_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hcomp : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      D*(1+S+T).det.re ≤ D*(1+S+alignedSamePort T).det.re) :
    SameShape S (dataOf D S) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,-1]
  let T := Jᴴ*S*J
  have hT : T.PosSemidef := hS.conjTranspose_mul_mul_same J
  have hT' : T=!![S 0 0,-S 0 1;-S 1 0,S 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T,J,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.diagonal_apply]
  obtain ⟨Q,h1,h2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT.isHermitian
  have hA : (alignedSamePort T).PosSemidef := by
    rw [hTQ]
    simpa using hT.conjTranspose_mul_mul_same Qᴴ
  have H := le_of_mul_le_mul_left (hcomp T hT) hD
  rw [psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hT),
    psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hA)] at H
  have Hn : ‖S 0 1+(‖S 0 1‖:ℂ)‖^2 ≤ 0 := by
    simp [hT',alignedSamePort,Matrix.one_apply,Matrix.add_apply] at H
    simp [H]
  have hz : S 0 1= -(‖S 0 1‖:ℂ) :=
    same_port_sign_from_cancelling_load _ (by rwa [Complex.normSq_eq_norm_sq])
  apply same_shape_zero D S hS
  rw [hz]
  exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg (S 0 1))

/-- The opposite-colour comparison is tested with the background
sector itself as the outside load. The maximal cross magnitude
forces the actual zero-phase imaginary direction. -/
theorem cross_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : ∀ i,0 ≤ S i i) (hskew : star (S 1 0)= -S 0 1)
    (hcomp :
      D*(1+S+S).det.re ≤ D*(1+S+
        (!![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
          -Complex.I*(‖S 0 1‖:ℂ),S 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    CrossShape S (dataOf D S) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
      -Complex.I*(‖S 0 1‖:ℂ),S 1 1]
  have hdiag (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ i,0 ≤ T i i) :
      ∀ i,0 ≤ (1+S+T) i i := by
    intro i
    simp only [Matrix.add_apply,Matrix.one_apply_eq]
    exact add_nonneg (add_nonneg zero_le_one (hs i)) (hT i)
  have hcross (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : star (T 1 0)= -T 0 1) :
      star ((1+S+T) 1 0)= -(1+S+T) 0 1 := by
    simp [Matrix.add_apply,hskew,hT,star_add,Matrix.one_apply] <;> ring
  have hAd : ∀ i,0 ≤ A i i := by
    intro i
    fin_cases i
    · simpa [A] using hs 0
    · simpa [A] using hs 1
  have hAk : star (A 1 0)= -A 0 1 := by
    simp [A,star_mul,star_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
  have H := le_of_mul_le_mul_left hcomp hD
  change (1+S+S).det.re ≤ (1+S+A).det.re at H
  rw [cross_two_det_re _ (hdiag S hs) (hcross S hskew),
    cross_two_det_re _ (hdiag A hAd) (hcross A hAk)] at H
  have Hn : Complex.normSq (S 0 1+S 0 1) ≤
      Complex.normSq (S 0 1-Complex.I*(‖S 0 1‖:ℂ)) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    simpa [A,Matrix.add_apply,Matrix.one_apply,sub_eq_add_neg,neg_mul] using H
  have hz := opposite_port_sign_from_aligned_load (S 0 1) Hn
  exact cross_shape_zero D S hs hskew ⟨‖S 0 1‖,norm_nonneg _,hz⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

/- Exact source component BenzenoidAnySchurColourParityV1 d82222cd09b48d02e736ef04f17ec76162601ec3 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

noncomputable def colourSignature {ι : Type*} [DecidableEq ι] (c : ι→Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>if c i then 1 else -1)

lemma colourSignature_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι→Bool) :
    colourSignature c*colourSignature c=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    cases hc : c i <;> simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,hc]
  · simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,h]

lemma colour_signature_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (i : m) (j : n) :
    (colourSignature cm*B*colourSignature cn) i j =
      if cm i=cn j then B i j else -B i j := by
  simp only [colourSignature,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases hi : cm i <;> cases hj : cn j <;> simp [hi,hj] <;> ring

lemma colour_signature_adjoint_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (hp : ∀ i j,star (C j i)=if cm i=cn j then B i j else -B i j) :
    Cᴴ=colourSignature cm*B*colourSignature cn := by
  ext i j
  exact (hp i j).trans (colour_signature_rect cm cn B i j).symm

lemma colour_signature_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (c : ι→Bool) (hD : IsUnit D.det)
    (hform : Dᴴ=colourSignature c*D*colourSignature c) :
    (D⁻¹)ᴴ=colourSignature c*D⁻¹*colourSignature c := by
  let J := colourSignature c
  have hJJ : J*J=1 := colourSignature_sq c
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hd := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      change Dᴴ=J*D*J at hform
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hd,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  rw [Matrix.conjTranspose_nonsing_inv,hInv]

/-- Elimination of arbitrary accumulated physical outside Schur loads
preserves the two-colour adjoint parity at the retained ports. -/
theorem schur_colour_signature {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (cm : m→Bool) (cn : n→Bool) (hD : IsUnit D.det)
    (ha : Aᴴ=colourSignature cm*A*colourSignature cm)
    (hb : Bᴴ=colourSignature cn*C*colourSignature cm)
    (hc : Cᴴ=colourSignature cm*B*colourSignature cn)
    (hd : Dᴴ=colourSignature cn*D*colourSignature cn) :
    let T := A-B*D⁻¹*C
    Tᴴ=colourSignature cm*T*colourSignature cm := by
  dsimp only
  let J := colourSignature cm
  let K := colourSignature cn
  have hk : K*K=1 := colourSignature_sq cn
  have hi := colour_signature_inverse D cn hD hd
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha,hb,hc,hi]
  change J*A*J-(J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(A-B*D⁻¹*C)*J
  have H : (J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(B*(D⁻¹*C))*J := by
    calc
      _ = J*(B*((K*K)*D⁻¹*(K*K)*C))*J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk];simp [Matrix.mul_assoc]
  rw [H,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAnySchurAccretiveEliminationV1 6438b0e33f4ea18224868074ffaf91d9ada6dde5 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- Elimination preserves the positive semidefinite Hermitian part of
a block matrix, even with general non-Hermitian cross blocks. This is
the outside-load estimate when several genuinely adjacent physical
core sectors have already been Schur-eliminated. -/
theorem accretive_schur_hermitianPart {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (hD : IsUnit D.det)
    (hpos : (Matrix.fromBlocks A B C D+(Matrix.fromBlocks A B C D)ᴴ).PosSemidef) :
    let T := A-B*D⁻¹*C
    (T+Tᴴ).PosSemidef := by
  classical
  let M := Matrix.fromBlocks A B C D
  let T := A-B*D⁻¹*C
  let F : Matrix (m⊕n) (m⊕Fin 0) ℂ :=
    Matrix.fromBlocks (1:Matrix m m ℂ) 0 (-(D⁻¹*C)) 0
  let N : Matrix (m⊕Fin 0) (m⊕Fin 0) ℂ := Matrix.fromBlocks T 0 0 0
  have hInv : D*D⁻¹=1 := Matrix.mul_nonsing_inv D hD
  have hcan : D*(-(D⁻¹*C))= -C := by
    rw [Matrix.mul_neg,←Matrix.mul_assoc,hInv,Matrix.one_mul]
  have hMF : M*F=Matrix.fromBlocks T (0:Matrix m (Fin 0) ℂ)
        (0:Matrix n m ℂ) (0:Matrix n (Fin 0) ℂ) := by
    unfold M F T
    rw [Matrix.fromBlocks_multiply,hcan]
    simp [Matrix.mul_neg,Matrix.mul_assoc,sub_eq_add_neg]
  have hF : Fᴴ*M*F=N := by
    rw [Matrix.mul_assoc,hMF]
    unfold F N
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp
  have hF' : Fᴴ*Mᴴ*F=Nᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hF
  have H := hpos.conjTranspose_mul_mul_same F
  change (Fᴴ*(M+Mᴴ)*F).PosSemidef at H
  rw [Matrix.mul_add,Matrix.add_mul,hF,hF'] at H
  have H' := H.submatrix (Sum.inl : m→m⊕Fin 0)
  have he : (N+Nᴴ).submatrix (Sum.inl : m→m⊕Fin 0) Sum.inl=T+Tᴴ := by
    ext i j
    rfl
  change (T+Tᴴ).PosSemidef
  rwa [he] at H'

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAdjacentImaginaryBlockPositiveV1 460155f4b53697a69b3e9d2b68e1b3e02717e892 -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Fresh standalone proof of the positive determinant of the
imaginary-coupled positive definite colour blocks. This rederives a
needed dependency rather than claiming restoration of the unavailable
old source BenzenoidTwoAdjacentBlockPositiveV2. -/
theorem imaginary_block_det_positive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (K : Matrix m n ℂ)
    (hP : P.PosDef) (hQ : Q.PosDef) :
    0<(Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q).det := by
  rw [Astra2.BenzenoidOneInterior.det_sector_schur _ _ _ _ hP.isUnit]
  have hs : Q-(-Complex.I • Kᴴ)*P⁻¹*(-Complex.I • K)=Q+Kᴴ*P⁻¹*K := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have h : (-Complex.I)*(-Complex.I)=(-1:ℂ) := by
      calc
        _=Complex.I^2 := by ring
        _=_ := Complex.I_sq
    rw [h,neg_one_smul,sub_neg_eq_add,Matrix.mul_assoc]
  rw [hs]
  exact mul_pos hP.det_pos (hQ.add_posSemidef (hP.inv.posSemidef.conjTranspose_mul_mul_same K)).det_pos

end Astra2.BenzenoidTwoAdjacent

/- Exact source component BenzenoidAnyAccretiveColourDetPositiveV1 8e4565626c5753d6e12bece5e7c5059b4d09cbea -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

lemma accretive_half_posDef {κ : Type*} [Fintype κ]
    (R : Matrix κ κ ℂ) (hR : (R+R).PosDef) : R.PosDef := by
  have H := hR.smul (show 0<(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (R+R)=R := by
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul] <;> ring
  rwa [he] at H

/-- A matrix with strictly positive Hermitian part and the actual
same-colour Hermitian / opposite-colour skew-Hermitian parity has
strictly positive real determinant. Unlike the basic bipartite
resolvent, its same-colour blocks can contain arbitrary genuine
previous Schur loads. -/
theorem accretive_colour_det_positive {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (color : ι→Bool)
    (hacc : (M+Mᴴ).PosDef)
    (hp : ∀ i j,star (M j i)=if color i=color j then M i j else -M i j) :
    0<M.det := by
  classical
  let X := {i : ι // color i≠false}
  let Y := {i : ι // ¬color i≠false}
  let P : Matrix X X ℂ := M.submatrix Subtype.val Subtype.val
  let Q : Matrix Y Y ℂ := M.submatrix Subtype.val Subtype.val
  let K : Matrix X Y ℂ := fun i j=>Complex.I*M i.val j.val
  have hx (i : X) : color i.val=true := by
    have H := i.property
    cases he : color i.val <;> simp_all
  have hy (i : Y) : color i.val=false := not_not.mp i.property
  have hP : P.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hx i).trans (hx j).symm))
  have hQ : Q.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hy i).trans (hy j).symm))
  have hP2 : (P+P).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : X→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : X→ι) Subtype.val=P+Pᴴ := by ext i j;rfl
    rwa [he,hP.eq] at H
  have hQ2 : (Q+Q).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : Y→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : Y→ι) Subtype.val=Q+Qᴴ := by ext i j;rfl
    rwa [he,hQ.eq] at H
  have he : M.submatrix (splitColor color false) (splitColor color false)=
      Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · change M i.val j.val= -Complex.I*(Complex.I*M i.val j.val)
      calc
        _ = -((Complex.I)^2)*M i.val j.val := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · have hne : color j.val≠color i.val := by rw [hx,hy];decide
      have hh := hp j.val i.val
      rw [if_neg hne] at hh
      have hs := congrArg star hh
      have hm : M i.val j.val= -star (M j.val i.val) := by simpa only [star_star,star_neg] using hs
      change M i.val j.val= -Complex.I*star (Complex.I*M j.val i.val)
      rw [hm,star_mul,show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I]]
      calc
        _ = (Complex.I)^2*star (M j.val i.val) := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · rfl
  rw [←Matrix.det_submatrix_equiv_self (splitColor color false) M,he]
  exact Astra2.BenzenoidTwoAdjacent.imaginary_block_det_positive P Q K (accretive_half_posDef P hP2) (accretive_half_posDef Q hQ2)

end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedOppositePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]


theorem align_opposite_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : star (T 1 0)= -T 0 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedOppositePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        ((∀ i,0 ≤ S i i) ∧ star (S 1 0)= -S 0 1)→
        (∀ i,0 ≤ (Qᴴ*S*Q) i i) ∧ star ((Qᴴ*S*Q) 1 0)= -(Qᴴ*S*Q) 0 1) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedOppositePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := cross_phase_exists (T 0 1)
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hT
  have hTalign : alignedOppositePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedOppositePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one];ring
        _=T 0 1*star q := by rw [←mul_assoc];exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0= -Complex.I*(‖T 0 1‖:ℂ) := by
        calc
          _=q*(-star (T 0 1)) := by rw [hT10]
          _=q*(-star ((-Complex.I*(‖T 0 1‖:ℂ))*q)) :=
            congrArg (fun z : ℂ=>q*(-star z)) hz
          _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_mul,star_neg,
              show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
              show star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) by simp [Complex.star_def]]
            ring
          _=_ := by rw [hq,mul_one]
      rw [h]
      ring
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  have Hdiag (S : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
    rw [hQ]
    unfold Q
    fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
    change star q*S 1 1*q=S 1 1
    rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
  have Hnorm (S : Matrix (Fin 2) (Fin 2) ℂ) : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
  refine ⟨Q,h₁,h₂,hTalign,?_,?_,?_⟩
  · intro d S
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S hS
    refine ⟨fun i=>by rw [Hdiag];exact hS.1 i,?_⟩
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,star_mul,hS.2]
  · intro S
    have heq : Qᴴ*(1+S+alignedOppositePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedOppositePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedOppositePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedOppositePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


end


section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph BigOperators

/-- The actual left three-sector layout: the central sector is an
original one-interior body, the other two are original catacondensed
bodies, all with genuine original inter-sector incidence. -/
structure SharedClusterLayout (H : Finset Cell) (a b : ℤ) (k : Fin 3) where
  p : SharedCase.SectorPartition (coreCells (leftA a b k) (leftB a b k) true) H
  rightInside : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k)
  hBpart : ∀ i,IsBenzenoid (p.part i)
  hRightUnique : ∀ w : Vertex,cellsOf w⊆p.part (sharedIndex k)→w=sharedRight a b k
  hOuterCata : ∀ i,i≠sharedIndex k→∀ w∈verts (p.part i),(cellsOf w∩p.part i).card≤2


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/- Genuine original physical lattice automorphisms, with both exact
cell and physical vertex maps. -/
namespace TripleLattice


structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d


def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]

lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]


lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)

lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]

lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]


end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)

def Auto.diag (e : Auto) (r : Vertex→ℝ) : Vertex→ℝ :=
  fun u=>r (e.vert.symm u)


lemma terminal_index_of_lace (a b : ℤ) (s : Bool) (w : Vertex) (h : lace (a,b,s) w) :
    ∃ k : Fin 3,terminal a b s k = w := by
  cases s
  · rcases (lace_down a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rcases (lace_up a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

lemma Auto.unloaded (e : Auto) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ)
    (u : Vertex) (h : unloadedAt W r u) :
    unloadedAt (e.phase W) (e.diag r) (e.vert u) := by
  exact ⟨by simpa [Auto.diag] using h.1,fun v=>by simpa [Auto.phase] using h.2 (e.vert.symm v)⟩

theorem Auto.protected (e : Auto) {H : Finset Cell}
    (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (h : coreProtected H W r) :
    coreProtected (H.image e.cell) (e.phase W) (e.diag r) := by
  intro a b s hf
  let v : Vertex := (a,b,s)
  let u := e.vert.symm v
  have hu : cellsOf u⊆H := (e.full_iff H u).mp (by simpa [u,v] using hf)
  have he : e.vert u = v := by simp [u]
  generalize hpre : u=w₀ at hu he
  obtain ⟨x,y,t⟩ := w₀
  obtain ⟨h0,h1⟩ := h x y t hu
  constructor
  · change unloadedAt (e.phase W) (e.diag r) v
    rw [←he]
    exact e.unloaded W r _ h0
  · intro j
    let w := terminal a b s j
    have hl : lace (e.vert (x,y,t)) (e.vert (e.vert.symm w)) := by
      rw [he,Equiv.apply_symm_apply]
      exact core_terminal_lace a b s j
    have hl' := (e.lace_iff _ _).mp hl
    obtain ⟨k,hk⟩:=terminal_index_of_lace x y t _ hl'
    have hw : e.vert (terminal x y t k)=w := by rw [hk,Equiv.apply_symm_apply]
    rw [←show e.vert (terminal x y t k)=terminal a b s j from hw]
    exact e.unloaded W r _ (h1 k)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- A set of full elementary triangles closed under adjacency across
a dual edge, regardless of component size or internal adjacency graph. -/
def closedFullCluster (H : Finset Cell) (C : Finset Vertex) : Prop :=
  (∀ v ∈ C,cellsOf v ⊆ H) ∧
  ∀ v ∈ C,∀ w : Vertex,cellsOf w ⊆ H → w ∉ C →
    (cellsOf v∩cellsOf w).card ≤ 1

/-- Every protected original star of a selected closed cluster is
disjoint from the protected star of an exterior full triangle.
A common terminal would be full itself, forcing an impossible
edge from the selected cluster to its complement. -/
theorem closed_cluster_one_star_disjoint (H : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C)
    (a b c d : ℤ) (s t : Bool)
    (ha : (a,b,s) ∈ C) (hb : cellsOf (c,d,t) ⊆ H) (hbc : (c,d,t) ∉ C) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧ ∀ j,terminal a b s i≠terminal c d t j := by
  have hna : (a,b,s)≠(c,d,t) := fun h=>hbc (h ▸ ha)
  have hbnd := hC.2 (a,b,s) ha (c,d,t) hb hbc
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro eq
    exact hno (eq ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro eq
    have h := core_terminal_lace c d t j
    rw [←eq] at h
    exact hno (lace_symm h)
  refine ⟨⟨hna,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
  intro j eq
  let w := terminal a b s i
  have hla : lace (a,b,s) w := core_terminal_lace a b s i
  have hlb : lace (c,d,t) w := by
    rw [show w=terminal c d t j from eq]
    exact core_terminal_lace c d t j
  let A := cellsOf (a,b,s)∩cellsOf w
  let B := cellsOf (c,d,t)∩cellsOf w
  have hA : A.card=2 := lace_shared_card_two hla
  have hB : B.card=2 := lace_shared_card_two hlb
  have hw : cellsOf w⊆H :=
    Astra2.BenzenoidCoreCombinatorics.common_terminal_forces_full
      H (cellsOf (a,b,s)) (cellsOf (c,d,t)) (cellsOf w)
      (hC.1 (a,b,s) ha) hb hA hB hbnd (cells_card w)
  by_cases hm : w ∈ C
  · have H := hC.2 w hm (c,d,t) hb hbc
    rw [Finset.inter_comm] at H
    change B.card≤1 at H
    omega
  · have H := hC.2 (a,b,s) ha w hw hm
    change A.card≤1 at H
    omega

/-- Any smaller physical region which contains no selected cluster
center as a full triangle makes every selected center and its actual
terminal vertices safe for arbitrary outside load realization.
No internal degree or cardinality bound on the selected cluster. -/
theorem closed_cluster_stars_away (H S : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C) (hsub : S⊆H)
    (hno : ∀ v∈C, ¬cellsOf v⊆S) :
    ∀ a b s,(a,b,s)∈C →
      awayFromCores S (a,b,s) ∧ ∀ j,awayFromCores S (terminal a b s j) := by
  intro a b s ha
  have H (c d : ℤ) (t : Bool) (hw : cellsOf (c,d,t)⊆S) :=
    closed_cluster_one_star_disjoint H C hC a b c d s t ha (hw.trans hsub)
      (fun h => hno (c,d,t) h hw)
  exact ⟨fun c d t hw=>(H c d t hw).1,fun j c d t hw=>(H c d t hw).2 j⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidThreeAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder


noncomputable def centerTripleMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,Complex.I*(t:ℂ),0;
    Complex.I*(t:ℂ),1,Complex.I*(t:ℂ);
    0,Complex.I*(t:ℂ),1]

noncomputable def centerTripleInverse (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1+2*(t:ℂ)^2)⁻¹ •
    !![1+(t:ℂ)^2,-Complex.I*(t:ℂ),-(t:ℂ)^2;
      -Complex.I*(t:ℂ),1,-Complex.I*(t:ℂ);
      -(t:ℂ)^2,-Complex.I*(t:ℂ),1+(t:ℂ)^2]

lemma centerTriple_denom_ne (t : ℝ) : (1+2*(t:ℂ)^2) ≠ 0 := by
  exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity)

theorem centerTriple_det (t : ℝ) :
    (centerTripleMatrix t).det = ((1+2*t^2:ℝ):ℂ) := by
  rw [centerTripleMatrix,Matrix.det_fin_three]
  simp
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem centerTriple_mul_inverse (t : ℝ) :
    centerTripleMatrix t*centerTripleInverse t=1 := by
  have hd' : (1+(t:ℂ)^2*2) ≠ 0 := by
    rw [mul_comm ((t:ℂ)^2) 2]
    exact centerTriple_denom_ne t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTripleMatrix,centerTripleInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [centerTriple_denom_ne t] <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;>
    field_simp [centerTriple_denom_ne t,hd'] <;> ring

theorem centerTriple_inv (t : ℝ) :
    (centerTripleMatrix t)⁻¹=centerTripleInverse t := by
  have H := centerTriple_mul_inverse t
  have hd : IsUnit (centerTripleMatrix t).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  calc
    _=(centerTripleMatrix t)⁻¹*1 := by simp
    _=(centerTripleMatrix t)⁻¹*(centerTripleMatrix t*centerTripleInverse t) := by rw [H]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd


end Astra2.BenzenoidThreeAdjacent

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators


def straightNativePathCluster (a b : ℤ) : Finset Vertex :=
  {(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def straightPhysicalRoot (a b : ℤ) : Fin 6 → Cell := ![(a,b),(a,b+1),(a,b+2),(a+1,b),(a+1,b+1),(a+1,b+2)]
def straightPhysicalCenter (a b : ℤ) : Fin 4 → Vertex := ![(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)]
def straightPhysicalPort (a b : ℤ) : Fin 6 → Vertex := ![(a-1,b,false),(a-1,b+1,false),(a,b-1,false),(a,b+2,true),(a+1,b,true),(a+1,b+1,true)]
def straightPhysicalEnds (i : Fin 6) : Fin 2 → Fin 6 := ![![0,2],![0,1],![1,3],![2,4],![4,5],![3,5]] i
def straightPhysicalPortCenter : Fin 6 → Fin 4 := ![1,3,1,2,0,2]
def straightPhysicalVertex (a b : ℤ) : Fin 6 ⊕ Fin 4 → Vertex :=
  Sum.elim (straightPhysicalPort a b) (straightPhysicalCenter a b)
def straightPhysicalCluster (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (straightPhysicalCenter a b)

lemma straightPhysicalCluster_native (a b : ℤ) :
    straightPhysicalCluster a b=TripleLattice.straightNativePathCluster a b := by
  ext v
  simp [straightPhysicalCluster,straightPhysicalCenter,TripleLattice.straightNativePathCluster,
    Fin.exists_fin_succ]
  constructor <;> intro h <;> rcases h with h|h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

lemma straightPhysicalRoot_image (a b : ℤ) :
    Finset.univ.image (straightPhysicalRoot a b) =
      cellsOf (a,b,false)∪cellsOf (a,b,true)∪cellsOf (a,b+1,false)∪cellsOf (a,b+1,true) := by
  ext z
  obtain ⟨i,j⟩ := z
  simp [straightPhysicalRoot,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysicalRoot_injective (a b : ℤ) : Function.Injective (straightPhysicalRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [straightPhysicalRoot,Prod.mk.injEq] <;> omega

lemma straightPhysicalEnds_injective (i : Fin 6) : Function.Injective (straightPhysicalEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [straightPhysicalEnds]

lemma straightPhysicalVertex_injective (a b : ℤ) : Function.Injective (straightPhysicalVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalVertex,straightPhysicalPort,straightPhysicalCenter,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalPort_root_iff (a b : ℤ) (i j : Fin 6) :
    straightPhysicalRoot a b i ∈ cellsOf (straightPhysicalPort a b j) ↔
      j ∈ Finset.univ.image (straightPhysicalEnds i) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalRoot,straightPhysicalPort,straightPhysicalEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysical_center_root_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    straightPhysicalRoot a b i ∈ cellsOf (straightPhysicalCenter a b j) ↔
      i ∈ ![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] j := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalRoot,straightPhysicalCenter,cellsOf,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalCenter_lace_iff (a b : ℤ) (i j : Fin 4) :
    lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      (i=0∧j=1)∨(i=1∧j=0)∨(i=0∧j=3)∨(i=3∧j=0)∨(i=2∧j=3)∨(i=3∧j=2) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalPort_center_lace_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    lace (straightPhysicalCenter a b j) (straightPhysicalPort a b i) ↔
      straightPhysicalPortCenter i=j := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalCenter,straightPhysicalPort,straightPhysicalPortCenter,
      lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalPort_is_center_terminal (a b : ℤ) (i : Fin 6) :
    ∃ j : Fin 3,straightPhysicalPort a b i=
      terminal (straightPhysicalCenter a b (straightPhysicalPortCenter i)).1
        (straightPhysicalCenter a b (straightPhysicalPortCenter i)).2.1
        (straightPhysicalCenter a b (straightPhysicalPortCenter i)).2.2 j := by
  fin_cases i <;>
    simp [straightPhysicalPort,straightPhysicalCenter,straightPhysicalPortCenter,terminal,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_port_other_sector (i j : Fin 6) :
    ∃ k : Fin 6,k≠i ∧ j∈Finset.univ.image (straightPhysicalEnds k) := by
  fin_cases i <;> fin_cases j <;> decide

lemma straightPhysical_center_other_sector (i : Fin 6) (j : Fin 4) :
    ∃ k : Fin 6,k≠i ∧ k∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] j := by
  fin_cases i <;> fin_cases j <;> decide

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open FluxCycle Finset
lemma straightPhysical_center_full {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (j : Fin 4) :
    cellsOf (straightPhysicalCenter a b j)⊆H :=
  hC.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma straightPhysical_no_full_port {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (j : Fin 6) :
    ¬cellsOf (straightPhysicalPort a b j)⊆H := by
  intro hf
  let k := straightPhysicalPortCenter j
  have hno : straightPhysicalPort a b j ∉ straightPhysicalCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := straightPhysicalVertex_injective a b
      (show straightPhysicalVertex a b (Sum.inr i)=straightPhysicalVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : straightPhysicalCenter a b k∈straightPhysicalCluster a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (straightPhysicalPort_center_lace_iff a b j k).mpr rfl
  have hcard := lace_shared_card_two hl
  have H := hC.2 _ hCk _ hf hno
  omega

lemma straightPhysical_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    straightPhysicalRoot a b i∈H := by
  have hm := Finset.mem_image_of_mem (straightPhysicalRoot a b) (Finset.mem_univ i)
  rw [straightPhysicalRoot_image] at hm
  have h0 := straightPhysical_center_full hC 0
  have h1 := straightPhysical_center_full hC 1
  have h2 := straightPhysical_center_full hC 2
  have h3 := straightPhysical_center_full hC 3
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3 hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

def straightPhysicalPathOrder : Fin 6 → Fin 6 := ![0,1,2,5,4,3]
def straightPhysicalPathInv : Fin 6 → Fin 6 := ![0,1,2,5,4,3]
lemma straightPhysicalPathOrder_inv (i : Fin 6) :
    straightPhysicalPathOrder (straightPhysicalPathInv i)=i := by fin_cases i <;> rfl
lemma straightPhysicalPathInv_order (i : Fin 6) :
    straightPhysicalPathInv (straightPhysicalPathOrder i)=i := by fin_cases i <;> rfl
def straightPhysicalCycleRoot (a b : ℤ) (i : Fin 6) : Cell :=
  straightPhysicalRoot a b (straightPhysicalPathOrder i)
lemma straightPhysicalCycleRoot_injective (a b : ℤ) :
    Function.Injective (straightPhysicalCycleRoot a b) := by
  intro i j h
  have H := straightPhysicalRoot_injective a b h
  simpa only [straightPhysicalPathInv_order] using congrArg straightPhysicalPathInv H
lemma straightPhysicalCycleRoot_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    straightPhysicalCycleRoot a b i∈H :=
  straightPhysical_root_mem hC _
lemma straightPhysical_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (straightPhysicalRoot a b i) d := by
  let j := straightPhysicalEnds i 0
  have hj : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b j) :=
    (straightPhysicalPort_root_iff a b i j).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp (straightPhysical_no_full_port hC j)
  exact ⟨d,hout,sector_cells_adj hj hd (fun e=>hout (e ▸ straightPhysical_root_mem hC i))⟩
lemma straightPhysical_cycle_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (straightPhysicalCycleRoot a b i) d :=
  straightPhysical_root_outside_neighbor H a b hC _
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset
open scoped SimpleGraph BigOperators
theorem straight_physical_outer_cycle_zero (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H)
    (h05 : flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 5)=0)
    (h14 : flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 4)=0)
    (h15 : flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 5)=0)
    (h24 : flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 4)=0)
    : ∀ i : Fin 5,flag p (straightPhysicalCycleRoot a b i.castSucc) (straightPhysicalCycleRoot a b i.succ)=0 := by
  classical
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hport0 : D (a-1) b=0 := Dout _ _ (straightPhysical_no_full_port hC 0)
  have hport1 : D (a-1) (b+1)=0 := Dout _ _ (straightPhysical_no_full_port hC 1)
  have hport2 : D a (b-1)=0 := Dout _ _ (straightPhysical_no_full_port hC 2)
  have hport3 : U a (b+2)=0 := Uout _ _ (straightPhysical_no_full_port hC 3)
  have hport4 : U (a+1) b=0 := Uout _ _ (straightPhysical_no_full_port hC 4)
  have hport5 : U (a+1) (b+1)=0 := Uout _ _ (straightPhysical_no_full_port hC 5)
  have hf05 : U a b+D a (b-1)=flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 5) := by
    change U a b+D a (b-1)=flag p (a,b) ((a+1),b)
    simpa only [h,show a+1=(a+1) by omega,show b-1=(b-1) by omega] using eH a b
  have hsum05 : U a b+D a (b-1)=0 := hf05.trans h05
  have hf14 : U a (b+1)+D a b=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 4) := by
    change U a (b+1)+D a b=flag p (a,(b+1)) ((a+1),(b+1))
    simpa only [h,show a+1=(a+1) by omega,show (b+1)-1=b by omega] using eH a (b+1)
  have hsum14 : U a (b+1)+D a b=0 := hf14.trans h14
  have hf15 : U a b+D a b=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 5) := by
    change U a b+D a b=flag p (a,(b+1)) ((a+1),b)
    rw [flag_symm p (a,(b+1)) ((a+1),b)]
    simpa only [d,show a+1=(a+1) by omega,show b+1=(b+1) by omega] using eD a b
  have hsum15 : U a b+D a b=0 := hf15.trans h15
  have hf24 : U a (b+1)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 4) := by
    change U a (b+1)+D a (b+1)=flag p (a,(b+2)) ((a+1),(b+1))
    rw [flag_symm p (a,(b+2)) ((a+1),(b+1))]
    simpa only [d,show a+1=(a+1) by omega,show (b+1)+1=(b+2) by omega] using eD a (b+1)
  have hsum24 : U a (b+1)+D a (b+1)=0 := hf24.trans h24
  have hf01 : U a b+D (a-1) b=flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 1) := by
    change U a b+D (a-1) b=flag p (a,b) (a,(b+1))
    simpa only [v,show b+1=(b+1) by omega,show a-1=(a-1) by omega] using eV a b
  have hf12 : U a (b+1)+D (a-1) (b+1)=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 2) := by
    change U a (b+1)+D (a-1) (b+1)=flag p (a,(b+1)) (a,(b+2))
    simpa only [v,show (b+1)+1=(b+2) by omega,show a-1=(a-1) by omega] using eV a (b+1)
  have hf23 : U a (b+2)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 3) := by
    change U a (b+2)+D a (b+1)=flag p (a,(b+2)) ((a+1),(b+2))
    simpa only [h,show a+1=(a+1) by omega,show (b+2)-1=(b+1) by omega] using eH a (b+2)
  have hf34 : U (a+1) (b+1)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 3) (straightPhysicalCycleRoot a b 4) := by
    change U (a+1) (b+1)+D a (b+1)=flag p ((a+1),(b+2)) ((a+1),(b+1))
    rw [flag_symm p ((a+1),(b+2)) ((a+1),(b+1))]
    simpa only [v,show (b+1)+1=(b+2) by omega,show (a+1)-1=a by omega] using eV (a+1) (b+1)
  have hf45 : U (a+1) b+D a b=flag p (straightPhysicalCycleRoot a b 4) (straightPhysicalCycleRoot a b 5) := by
    change U (a+1) b+D a b=flag p ((a+1),(b+1)) ((a+1),b)
    rw [flag_symm p ((a+1),(b+1)) ((a+1),b)]
    simpa only [v,show b+1=(b+1) by omega,show (a+1)-1=a by omega] using eV (a+1) b
  have hcore1 : U a b=0 := by
    simpa only [hport2,zero_add,add_zero] using hsum05
  have hcore0 : D a b=0 := by
    simpa only [hcore1,zero_add,add_zero] using hsum15
  have hcore3 : U a (b+1)=0 := by
    simpa only [hcore0,zero_add,add_zero] using hsum14
  have hcore2 : D a (b+1)=0 := by
    simpa only [hcore3,zero_add,add_zero] using hsum24
  intro i
  fin_cases i
  · change flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 1)=0
    simpa only [hcore1,hport0,zero_add,add_zero] using hf01.symm
  · change flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 2)=0
    simpa only [hcore3,hport1,zero_add,add_zero] using hf12.symm
  · change flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 3)=0
    simpa only [hcore2,hport3,zero_add,add_zero] using hf23.symm
  · change flag p (straightPhysicalCycleRoot a b 3) (straightPhysicalCycleRoot a b 4)=0
    simpa only [hcore2,hport5,zero_add,add_zero] using hf34.symm
  · change flag p (straightPhysicalCycleRoot a b 4) (straightPhysicalCycleRoot a b 5)=0
    simpa only [hcore0,hport4,zero_add,add_zero] using hf45.symm
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- Root-supported deletion preserves connectedness whenever the
retained genuine root edges connect all roots, regardless of shape. -/
theorem connected_delete_root_edges_of_reachable {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j)
    (hroot : ∀ i : Fin n,(G.deleteEdges E).Reachable (r i) (r k)) :
    (G.deleteEdges E).Connected := by
  classical
  let T := G.deleteEdges E
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈E
    · obtain ⟨i,j,rfl,rfl⟩ := hcut x y hc
      exact (hroot i).trans (hroot j).symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hG.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hG x y
  exact lift p

/-- Cutting a path of five genuine bridges separates all six distinct
roots, without an acyclicity assumption on the ambient graph. -/
theorem bridge_path_six_cut_separates {V : Type*} (T : SimpleGraph V)
    (r : Fin 6 → V) (hr : Function.Injective r) (E : Set (Sym2 V))
    (hpath : ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ))
    (hbridge : ∀ i : Fin 5,T.IsBridge s(r i.castSucc,r i.succ))
    (hcut : ∀ i : Fin 5,s(r i.castSucc,r i.succ)∈E) :
    ∀ i j : Fin 6,i≠j→¬(T.deleteEdges E).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges E
  let e (i : Fin 5) : Sym2 V := s(r i.castSucc,r i.succ)
  have he (i j : Fin 5) (h : i≠j) : e i≠e j := by
    intro eq
    change s(r i.castSucc,r i.succ)=s(r j.castSucc,r j.succ) at eq
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨eq,_⟩|⟨eq,eq'⟩
    · have h' := congrArg Fin.val (hr eq)
      exact h (Fin.ext h')
    · have h' := congrArg Fin.val (hr eq)
      have h'' := congrArg Fin.val (hr eq')
      simp only [Fin.val_castSucc,Fin.val_succ] at h' h''
      omega
  have hother (i j : Fin 5) (h : i≠j) :
      (T.deleteEdges {e i}).Reachable (r j.castSucc) (r j.succ) := by
    apply SimpleGraph.Adj.reachable
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hpath j,by simpa [e] using (he j i h.symm)⟩
  have hle (i : Fin 5) : F≤T.deleteEdges {e i} :=
    T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i))
  have h01 : ¬F.Reachable (r 0) (r 1) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (hp.mono (hle 0))
  have h02 : ¬F.Reachable (r 0) (r 2) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) ((hp.mono (hle 0)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h03 : ¬F.Reachable (r 0) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (((hp.mono (hle 0)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h04 : ¬F.Reachable (r 0) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) ((((hp.mono (hle 0)).trans ((hother 0 3 (by decide : (0:Fin 5)≠3)).symm)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h05 : ¬F.Reachable (r 0) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (((((hp.mono (hle 0)).trans ((hother 0 4 (by decide : (0:Fin 5)≠4)).symm)).trans ((hother 0 3 (by decide : (0:Fin 5)≠3)).symm)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h12 : ¬F.Reachable (r 1) (r 2) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) (hp.mono (hle 1))
  have h13 : ¬F.Reachable (r 1) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) ((hp.mono (hle 1)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h14 : ¬F.Reachable (r 1) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) (((hp.mono (hle 1)).trans ((hother 1 3 (by decide : (1:Fin 5)≠3)).symm)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h15 : ¬F.Reachable (r 1) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) ((((hp.mono (hle 1)).trans ((hother 1 4 (by decide : (1:Fin 5)≠4)).symm)).trans ((hother 1 3 (by decide : (1:Fin 5)≠3)).symm)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h23 : ¬F.Reachable (r 2) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) (hp.mono (hle 2))
  have h24 : ¬F.Reachable (r 2) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) ((hp.mono (hle 2)).trans ((hother 2 3 (by decide : (2:Fin 5)≠3)).symm))
  have h25 : ¬F.Reachable (r 2) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) (((hp.mono (hle 2)).trans ((hother 2 4 (by decide : (2:Fin 5)≠4)).symm)).trans ((hother 2 3 (by decide : (2:Fin 5)≠3)).symm))
  have h34 : ¬F.Reachable (r 3) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 3)) (hp.mono (hle 3))
  have h35 : ¬F.Reachable (r 3) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 3)) ((hp.mono (hle 3)).trans ((hother 3 4 (by decide : (3:Fin 5)≠4)).symm))
  have h45 : ¬F.Reachable (r 4) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 4)) (hp.mono (hle 4))
  intro i j hij hp
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact h01 hp
  · exact h02 hp
  · exact h03 hp
  · exact h04 hp
  · exact h05 hp
  · exact h01 hp.symm
  · exact hij rfl
  · exact h12 hp
  · exact h13 hp
  · exact h14 hp
  · exact h15 hp
  · exact h02 hp.symm
  · exact h12 hp.symm
  · exact hij rfl
  · exact h23 hp
  · exact h24 hp
  · exact h25 hp
  · exact h03 hp.symm
  · exact h13 hp.symm
  · exact h23 hp.symm
  · exact hij rfl
  · exact h34 hp
  · exact h35 hp
  · exact h04 hp.symm
  · exact h14 hp.symm
  · exact h24 hp.symm
  · exact h34 hp.symm
  · exact hij rfl
  · exact h45 hp
  · exact h05 hp.symm
  · exact h15 hp.symm
  · exact h25 hp.symm
  · exact h35 hp.symm
  · exact h45 hp.symm
  · exact hij rfl

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

def selectedStraightPhysicalCycleRoot (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) : ↑(H : Set Cell) :=
  ⟨straightPhysicalCycleRoot a b i,straightPhysicalCycleRoot_mem hC i⟩

def straightPhysicalChordCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {s(r 0,r 5),s(r 1,r 4),s(r 1,r 5),s(r 2,r 4)}

def straightPhysicalPathCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {e | ∃ i : Fin 5,e=s(r i.castSucc,r i.succ)}

lemma straightPhysicalChordCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈straightPhysicalChordCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  have H' : s(x,y)=s(r 0,r 5)∨s(x,y)=s(r 1,r 4)∨s(x,y)=s(r 1,r 5)∨s(x,y)=s(r 2,r 4) := by
    simpa [straightPhysicalChordCut] using h
  rcases H' with H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
    rcases H' with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨0,5,ex,ey⟩
  · exact ⟨5,0,ex,ey⟩
  · exact ⟨1,4,ex,ey⟩
  · exact ⟨4,1,ex,ey⟩
  · exact ⟨1,5,ex,ey⟩
  · exact ⟨5,1,ex,ey⟩
  · exact ⟨2,4,ex,ey⟩
  · exact ⟨4,2,ex,ey⟩
lemma straightPhysicalPathCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈straightPhysicalPathCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  obtain ⟨i,e⟩ := h
  rw [Sym2.eq_iff] at e
  rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨i.castSucc,i.succ,ex,ey⟩
  · exact ⟨i.succ,i.castSucc,ex,ey⟩

lemma straightPhysical_root_path_adj (a b : ℤ) (i : Fin 5) :
    cellGraph.Adj (straightPhysicalCycleRoot a b i.castSucc) (straightPhysicalCycleRoot a b i.succ) := by
  fin_cases i <;> simp [straightPhysicalCycleRoot,straightPhysicalPathOrder,straightPhysicalRoot,grid_neighbors,Prod.mk.injEq] <;> omega

/-- Deleting the four actual chord edges leaves a connected graph
with all five boundary path edges genuine bridges. -/
theorem straightPhysical_chord_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    let r := selectedStraightPhysicalCycleRoot H a b hC
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges (straightPhysicalChordCut r)
    T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStraightPhysicalCycleRoot H a b hC
  let E := straightPhysicalChordCut r
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>straightPhysicalCycleRoot_injective a b (congrArg Subtype.val e)
  have heSupport := straightPhysicalChordCut_support r
  have hpath (i : Fin 5) : T.Adj (r i.castSucc) (r i.succ) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨straightPhysical_root_path_adj a b i,?_⟩
    intro h
    have H' : s(r i.castSucc,r i.succ)=s(r 0,r 5)∨s(r i.castSucc,r i.succ)=s(r 1,r 4)∨s(r i.castSucc,r i.succ)=s(r 1,r 5)∨s(r i.castSucc,r i.succ)=s(r 2,r 4) := by
      simpa [E,straightPhysicalChordCut] using h
    rcases H' with H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
      rcases H' with ⟨e,e'⟩|⟨e,e'⟩ <;>
      have h := congrArg Fin.val (hr e) <;> have h' := congrArg Fin.val (hr e') <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at h h' <;> omega
  have hroot (i : Fin 6) : T.Reachable (r i) (r 0) := by
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact ((hpath 0).reachable.symm)
    · exact (((hpath 1).reachable.symm).trans ((hpath 0).reachable.symm))
    · exact ((((hpath 2).reachable.symm).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
    · exact (((((hpath 3).reachable.symm).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
    · exact ((((((hpath 4).reachable.symm).trans ((hpath 3).reachable.symm)).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
  have hconn : T.Connected := connected_delete_root_edges_of_reachable G hB.2.1 r 0 E heSupport hroot
  refine ⟨hconn,fun i=>⟨hpath i,?_⟩⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr (hpath i))).mpr
  intro u c hc he
  let φ : T →g cellGraph := ⟨Subtype.val, fun {_ _} h=>(SimpleGraph.deleteEdges_adj.mp h).1⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w∈(c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have hmap (i j : Fin 6) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (straightPhysicalCycleRoot a b i) (straightPhysicalCycleRoot a b j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hzero (i j : Fin 6) (hh : s(r i,r j)∈E) :
      flag p (straightPhysicalCycleRoot a b i) (straightPhysicalCycleRoot a b j)=0 := by
    by_contra hn
    have hc' := (hmap i j).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 hh
  have hn05 := hzero 0 5 (by simp [E,straightPhysicalChordCut])
  have hn14 := hzero 1 4 (by simp [E,straightPhysicalChordCut])
  have hn15 := hzero 1 5 (by simp [E,straightPhysicalChordCut])
  have hn24 := hzero 2 4 (by simp [E,straightPhysicalChordCut])
  have hflags := straight_physical_outer_cycle_zero H hB a b hC p hp hsup hn05 hn14 hn15 hn24 i
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  exact ((flag_nonzero p _ _).mpr ((hmap i.castSucc i.succ).mp ha)) hflags

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Removing the nine actual dual edges of a selected closed
four-center path separates the six physical roots into disjoint
nonempty connected, hole-free and strictly smaller original
benzenoids. Other full clusters may be arbitrarily large. -/
theorem straightPhysical_actual_cycle_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    ∃ p : RootedSectorPartitionAny (straightPhysicalCycleRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStraightPhysicalCycleRoot H a b hC
  have hr : Function.Injective r := fun _ _ e=>straightPhysicalCycleRoot_injective a b (congrArg Subtype.val e)
  let E := straightPhysicalChordCut r
  let T := G.deleteEdges E
  let E' := straightPhysicalPathCut r
  let F := T.deleteEdges E'
  have hdata := straightPhysical_chord_deleted_bridges H hB a b hC
  change T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) at hdata
  obtain ⟨hconnT,hpath⟩ := hdata
  have hsSupp := straightPhysicalPathCut_support r
  have hE := straightPhysicalChordCut_support r
  have hsep := bridge_path_six_cut_separates T r hr E'
    (fun i=>(hpath i).1) (fun i=>(hpath i).2) (fun i=>⟨i,rfl⟩)
  have hcover := root_supported_cut_cover T hconnT r 0 E' hsSupp
  let part : Fin 6 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 6) : straightPhysicalCycleRoot a b i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 6) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 6) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 6,c=straightPhysicalCycleRoot a b l) : c=straightPhysicalCycleRoot a b k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 6) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=straightPhysicalCycleRoot a b i ∧ v=straightPhysicalCycleRoot a b j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 6,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : RootedSectorPartitionAny (straightPhysicalCycleRoot a b) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F ≤ G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 6) : (cellGraph.induce (part i : Set Cell)).Connected :=
    componentCells_connected hle (r i)
  have hout (i : Fin 6) := straightPhysical_cycle_root_outside_neighbor H a b hC i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨rooted_partition_hole_free_general H hB part (straightPhysicalCycleRoot a b) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : straightPhysicalCycleRoot a b j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm


/-- Reindex the resolved actual boundary path back to the exact original
physical sparse-matrix sector order. No sector or adjacency is dropped. -/
theorem straightPhysical_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    ∃ p : RootedSectorPartitionAny (straightPhysicalRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  obtain ⟨p,hp⟩ := straightPhysical_actual_cycle_partition H hB a b hC
  have invinj : Function.Injective straightPhysicalPathInv := by
    intro i j h
    simpa only [straightPhysicalPathOrder_inv] using congrArg straightPhysicalPathOrder h
  let q : RootedSectorPartitionAny (straightPhysicalRoot a b) H :=
    { part := p.part ∘ straightPhysicalPathInv
      root_mem := by
         intro i
         simpa [straightPhysicalCycleRoot,straightPhysicalPathOrder_inv] using p.root_mem (straightPhysicalPathInv i)
      cover := by
         intro c
         constructor
         · intro h
           obtain ⟨i,hi⟩ := (p.cover c).mp h
           refine ⟨straightPhysicalPathOrder i,?_⟩
           change c∈p.part (straightPhysicalPathInv (straightPhysicalPathOrder i))
           rwa [straightPhysicalPathInv_order]
         · rintro ⟨i,hi⟩
           exact (p.cover c).mpr ⟨straightPhysicalPathInv i,hi⟩
      disj := by
         intro i j hij
         exact p.disj _ _ (fun h=>hij (invinj h))
      cross := by
         intro i j hij u hu v hv had
         have H := p.cross (straightPhysicalPathInv i) (straightPhysicalPathInv j)
           (fun h=>hij (invinj h)) u hu v hv had
         simpa [straightPhysicalCycleRoot,straightPhysicalPathOrder_inv] using H }
  exact ⟨q,fun i=>hp (straightPhysicalPathInv i)⟩
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators


def TripleLoadValid (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  if i=0∨i=1∨i=2 then S.PosSemidef else
    (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1

theorem triple_load_hermitianPart_psd (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : TripleLoadValid i S) : (S+Sᴴ).PosSemidef := by
  classical
  by_cases hi : i=0∨i=1∨i=2
  · have H : S.PosSemidef := by simpa [TripleLoadValid,hi] using hS
    rw [H.isHermitian.eq]
    exact H.add H
  · have H : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by
      simpa [TripleLoadValid,hi] using hS
    have h01 : star (S 0 1)= -S 1 0 := by
      have hh := congrArg star H.2
      have hh' : S 1 0= -star (S 0 1) := by simpa only [star_star,star_neg] using hh
      rw [hh',neg_neg]
    have hdiag (j : Fin 2) : star (S j j)=S j j := by
      rw [real_of_complex_nonneg _ (H.1 j)]
      simp [Complex.star_def]
    have he : S+Sᴴ=Matrix.diagonal (fun j=>S j j+S j j) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [Matrix.add_apply,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,hdiag,H.2,h01]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun j=>add_nonneg (H.1 j) (H.1 j))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable def straightPhysicalExtendB {ι : Type*} (i : Fin 6) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 6 ⊕ Fin 4) ℂ := fun u v=>match v with
    | .inl k=>if k=straightPhysicalEnds i 0 then B u 0 else if k=straightPhysicalEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def straightPhysicalExtendC {ι : Type*} (i : Fin 6) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) ι ℂ := fun u v=>match u with
    | .inl k=>if k=straightPhysicalEnds i 0 then C 0 v else if k=straightPhysicalEnds i 1 then C 1 v else 0
    | .inr _=>0

def straightPhysicalTerminalLift (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun u v=>
      if u=straightPhysicalEnds i 0 then
        if v=straightPhysicalEnds i 0 then S 0 0 else if v=straightPhysicalEnds i 1 then S 0 1 else 0
      else if u=straightPhysicalEnds i 1 then
        if v=straightPhysicalEnds i 0 then S 1 0 else if v=straightPhysicalEnds i 1 then S 1 1 else 0
      else 0

def straightPhysicalLiftSector (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ :=
  Matrix.fromBlocks (straightPhysicalTerminalLift i S) (0 : Matrix (Fin 6) (Fin 4) ℂ)
    (0 : Matrix (Fin 4) (Fin 6) ℂ) (0 : Matrix (Fin 4) (Fin 4) ℂ)

theorem straightPhysicalExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 6)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    straightPhysicalExtendC i C*P*straightPhysicalExtendB i B=straightPhysicalLiftSector i (C*P*B) := by
  have hne : straightPhysicalEnds i 1 ≠ straightPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (straightPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=straightPhysicalEnds i 0 <;> by_cases hu1 : u=straightPhysicalEnds i 1 <;>
      by_cases hv0 : v=straightPhysicalEnds i 0 <;> by_cases hv1 : v=straightPhysicalEnds i 1 <;>
      simp [straightPhysicalExtendC,straightPhysicalExtendB,straightPhysicalLiftSector,straightPhysicalTerminalLift,Matrix.mul_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [straightPhysicalExtendB,Matrix.mul_apply,straightPhysicalLiftSector]
  · simp [straightPhysicalExtendC,Matrix.mul_apply,straightPhysicalLiftSector]
  · simp [straightPhysicalExtendC,Matrix.mul_apply,straightPhysicalLiftSector]

lemma straightPhysicalLiftSector_neg (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    straightPhysicalLiftSector i (-S) = -straightPhysicalLiftSector i S := by
  have hne : straightPhysicalEnds i 1 ≠ straightPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (straightPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=straightPhysicalEnds i 0 <;> by_cases hu1 : u=straightPhysicalEnds i 1 <;>
      by_cases hv0 : v=straightPhysicalEnds i 0 <;> by_cases hv1 : v=straightPhysicalEnds i 1 <;>
      simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,Matrix.neg_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def tripleListedCorner (c : Cell) (k : Fin 6) : Vertex :=
  ![(c.1,c.2,true),(c.1-1,c.2,true),(c.1,c.2-1,true),
    (c.1-1,c.2-1,false),(c.1-1,c.2,false),(c.1,c.2-1,false)] k

def tripleShiftVertex (a b : ℤ) (w : Vertex) : Vertex :=
  (a+w.1,b+w.2.1,w.2.2)

lemma tripleListedCorner_cover (c : Cell) (w : Vertex) (hw : c∈cellsOf w) :
    ∃ k : Fin 6,w=tripleListedCorner c k := by
  obtain ⟨x,y,s⟩:=w
  obtain ⟨i,j⟩:=c
  cases s <;> simp [cellsOf,Prod.mk.injEq] at hw
  · rcases hw with h|h|h
    · exact ⟨4,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨5,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨3,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
  · rcases hw with h|h|h
    · exact ⟨0,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨1,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨2,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩

lemma tripleShiftVertex_injective (a b : ℤ) : Function.Injective (tripleShiftVertex a b) := by
  intro u v h
  obtain ⟨x,y,s⟩:=u
  obtain ⟨i,j,t⟩:=v
  simp [tripleShiftVertex,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalListedCorner_translate (a b : ℤ) (i : Fin 6) (k : Fin 6) :
    tripleListedCorner (straightPhysicalRoot a b i) k =
      tripleShiftVertex a b (tripleListedCorner (straightPhysicalRoot 0 0 i) k) := by
  fin_cases i <;> fin_cases k <;> simp [tripleListedCorner,straightPhysicalRoot,tripleShiftVertex,Prod.mk.injEq] <;> omega

lemma straightPhysicalVertex_translate (a b : ℤ) (k : Fin 6⊕Fin 4) :
    straightPhysicalVertex a b k = tripleShiftVertex a b (straightPhysicalVertex 0 0 k) := by
  rcases k with k|k <;> fin_cases k <;>
    simp [straightPhysicalVertex,straightPhysicalPort,straightPhysicalCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega


theorem straightPhysical_literal_corner_shared :
    ∀ (i j : Fin 6) (k l : Fin 6),i≠j →
      tripleListedCorner (straightPhysicalRoot 0 0 i) k = tripleListedCorner (straightPhysicalRoot 0 0 j) l →
      ∃ z : Fin 6⊕Fin 4,tripleListedCorner (straightPhysicalRoot 0 0 i) k=straightPhysicalVertex 0 0 z := by
  decide +kernel


theorem straightPhysical_root_shared_vertex (a b : ℤ) (i j : Fin 6) (hij : i≠j)
    (w : Vertex) (hi : straightPhysicalRoot a b i∈cellsOf w)
    (hj : straightPhysicalRoot a b j∈cellsOf w) :
    ∃ k : Fin 6⊕Fin 4,w=straightPhysicalVertex a b k := by
  obtain ⟨k,hk⟩:=tripleListedCorner_cover (straightPhysicalRoot a b i) w hi
  obtain ⟨l,hl⟩:=tripleListedCorner_cover (straightPhysicalRoot a b j) w hj
  rw [straightPhysicalListedCorner_translate] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=straightPhysical_literal_corner_shared i j k l hij H
  use z
  rw [hk,hz,←straightPhysicalVertex_translate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_global_other_root (a b : ℤ) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    ∃ j : Fin 6,j≠i ∧ straightPhysicalRoot a b j∈cellsOf (straightPhysicalVertex a b k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := straightPhysical_port_other_sector i k
    exact ⟨j,hji,(straightPhysicalPort_root_iff a b j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := straightPhysical_center_other_sector i k
    exact ⟨j,hji,(straightPhysical_center_root_iff a b j k).mpr hj⟩

theorem rootAny_straightPhysical_global_vertex_sector_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    straightPhysicalVertex a b k∈verts (p.part i) ↔
      straightPhysicalRoot a b i∈cellsOf (straightPhysicalVertex a b k) := by
  obtain ⟨j,hji,hj⟩ := straightPhysical_global_other_root a b i k
  have H' : straightPhysicalVertex a b k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,p.root_mem j,hj⟩
  constructor
  · intro h
    have e : straightPhysicalVertex a b k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H'⟩
    rw [rootAny_sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,p.root_mem i,h⟩

theorem rootAny_straightPhysical_sector_interior_unique {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (w : Vertex)
    (hw : ∀ k,w≠straightPhysicalVertex a b k) (i j : Fin 6)
    (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H' : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [rootAny_sector_vertices_inter_general p i j hn] at H'
  obtain ⟨k,hk⟩ := straightPhysical_root_shared_vertex a b i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H').1) ((corner_iff _ _).mp (Finset.mem_inter.mp H').2)
  exact hw k hk

/-- No selected full cluster triangle can lie wholly in one rooted
smaller sector. This invokes only the actual root membership and the
literal center incidence, not the desired energy theorem. -/
theorem straightPhysical_sector_selected_center_not_full {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (k : Fin 4) :
    ¬cellsOf (straightPhysicalCenter a b k)⊆p.part i := by
  intro hfull
  obtain ⟨j,hji,hj⟩ := straightPhysical_center_other_sector i k
  have hr := (straightPhysical_center_root_iff a b j k).mpr hj
  exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (hfull hr)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def straightPhysicalSectorKind : Fin 6 → Fin 4 := ![1,3,2,2,3,1]
def straightPhysicalActive (i : Fin 6) : Prop := straightPhysicalSectorKind i≠0
def straightPhysicalNext (a b : ℤ) : Fin 6 → Fin 2 → Vertex := ![![(a-1,b,true),(a,b-1,true)],![(a-1,b+1,true),(a-1,b+1,true)],![(a-1,b+2,true),(a-1,b+2,false)],![(a+1,b-1,true),(a+1,b-1,false)],![(a+1,b,false),(a+1,b,false)],![(a,b+2,false),(a+1,b+1,false)]]
def straightPhysicalGlobalSet (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (straightPhysicalVertex a b)

lemma straightPhysicalNext_root_mem (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) :
    straightPhysicalRoot a b i∈cellsOf (straightPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalRoot,cellsOf,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_injective (a b : ℤ) (i : Fin 6)
    (hi : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=2) :
    Function.Injective (straightPhysicalNext a b i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [straightPhysicalSectorKind,straightPhysicalNext,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_coincident (a b : ℤ) (i : Fin 6) (hi : straightPhysicalSectorKind i=3) :
    straightPhysicalNext a b i 0=straightPhysicalNext a b i 1 := by
  fin_cases i <;> simp_all [straightPhysicalSectorKind,straightPhysicalNext]

lemma straightPhysicalNext_color (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) :
    ((straightPhysicalNext a b i 0).2.2=(straightPhysicalNext a b i 1).2.2) ↔
      straightPhysicalSectorKind i≠2 := by
  fin_cases i <;> simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext]

lemma straightPhysicalNext_lace (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) :
    lace (straightPhysicalPort a b (straightPhysicalEnds i j)) (straightPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalPort,
      straightPhysicalEnds,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_not_global (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i)
    (j : Fin 2) (k : Fin 6⊕Fin 4) :
    straightPhysicalNext a b i j ≠ straightPhysicalVertex a b k := by
  rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalVertex,
      straightPhysicalCenter,straightPhysicalPort,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- This covers the actual inactive bent sector too: an exterior lace
would force the sector to be active, with the exact native next vertex. -/
lemma straightPhysicalNext_lace_unique (a b : ℤ) (i : Fin 6) (j : Fin 2) (w : Vertex)
    (hw : straightPhysicalRoot a b i∈cellsOf w)
    (hnot : ∀ k : Fin 6⊕Fin 4,w≠straightPhysicalVertex a b k)
    (hl : lace (straightPhysicalPort a b (straightPhysicalEnds i j)) w) :
    straightPhysicalActive i ∧ w=straightPhysicalNext a b i j := by
  obtain ⟨x,y,s⟩ := w
  have hn0 := hnot (.inr 0)
  have hn1 := hnot (.inr 1)
  have hn2 := hnot (.inr 2)
  have hn3 := hnot (.inr 3)
  have hp0 := hnot (.inl 0)
  have hp1 := hnot (.inl 1)
  have hp2 := hnot (.inl 2)
  have hp3 := hnot (.inl 3)
  have hp4 := hnot (.inl 4)
  have hp5 := hnot (.inl 5)
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalRoot,
      straightPhysicalPort,straightPhysicalVertex,straightPhysicalCenter,straightPhysicalEnds,cellsOf,
      lace_up,lace_down,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def rootAny_straightPhysicalInterior {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) : Finset Vertex :=
  verts (p.part i) \ straightPhysicalGlobalSet a b

lemma rootAny_straightPhysicalInterior_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (w : Vertex) :
    w∈rootAny_straightPhysicalInterior p i ↔ w∈verts (p.part i) ∧
      ∀ k,w≠straightPhysicalVertex a b k := by
  simp only [rootAny_straightPhysicalInterior,straightPhysicalGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩

def rootAny_straightPhysicalNextInside {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (j : Fin 2) : rootAny_straightPhysicalInterior p i :=
  ⟨straightPhysicalNext a b i j,(rootAny_straightPhysicalInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,p.root_mem i,straightPhysicalNext_root_mem a b i hi j⟩,
      straightPhysicalNext_not_global a b i hi j⟩⟩

lemma rootAny_straightPhysicalNextInside_injective {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i)
    (hk : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=2) :
    Function.Injective (rootAny_straightPhysicalNextInside p i hi) := by
  intro j k h
  exact straightPhysicalNext_injective a b i hk (congrArg Subtype.val h)

lemma rootAny_straightPhysicalNextInside_coincident {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3) :
    rootAny_straightPhysicalNextInside p i hi 0=rootAny_straightPhysicalNextInside p i hi 1 :=
  Subtype.ext (straightPhysicalNext_coincident a b i hk)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_center_lace_global (a b : ℤ) (j : Fin 4) (v : Vertex)
    (h : lace (straightPhysicalCenter a b j) v) :
    ∃ k : Fin 6 ⊕ Fin 4,v=straightPhysicalVertex a b k := by
  obtain ⟨x,y,t⟩ := v
  rw [Sum.exists]
  fin_cases j <;> cases t <;>
    simp_all [straightPhysicalVertex,straightPhysicalCenter,straightPhysicalPort,
      lace_up,lace_down,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysical_ports_no_lace (a b : ℤ) (i j : Fin 6) :
    ¬lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalPort,lace_up,lace_down,Prod.mk.injEq] <;> omega


theorem rootAny_straightPhysical_local_internal_port_edge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (j : Fin 2) (u : rootAny_straightPhysicalInterior p i) :
    IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val ↔
      ∃ hi : straightPhysicalActive i,u=rootAny_straightPhysicalNextInside p i hi j := by
  obtain ⟨k,hki,hk⟩ := straightPhysical_global_other_root a b i (.inl (straightPhysicalEnds i j))
  have H' : straightPhysicalPort a b (straightPhysicalEnds i j)∈verts (p.part k) :=
    (rootAny_straightPhysical_global_vertex_sector_iff p k (.inl (straightPhysicalEnds i j))).mpr hk
  rw [rootAny_sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H']
  constructor
  · intro h
    obtain ⟨c,hc,hmem⟩ := h.2.2
    rw [Finset.mem_singleton.mp hmem] at hc
    obtain ⟨hi,he⟩ := straightPhysicalNext_lace_unique a b i j u.val (Finset.mem_inter.mp hc).2
      ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).2 ⟨h.1,h.2.1⟩
    exact ⟨hi,Subtype.ext he⟩
  · rintro ⟨hi,rfl⟩
    have hl := straightPhysicalNext_lace a b i hi j
    have hport : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b (straightPhysicalEnds i j)) :=
      (straightPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hport,straightPhysicalNext_root_mem a b i hi j⟩,
      Finset.mem_singleton_self _⟩⟩

lemma rootAny_straightPhysical_local_internal_active {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) (u : rootAny_straightPhysicalInterior p i) :
    IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val ↔
      u=rootAny_straightPhysicalNextInside p i hi j := by
  rw [rootAny_straightPhysical_local_internal_port_edge]
  constructor
  · rintro ⟨h,e⟩
    exact e
  · exact fun h=>⟨hi,h⟩

theorem rootAny_straightPhysical_internal_edge_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (rootAny_sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (rootAny_straightPhysicalInterior_iff p i u.val).mp u.property
    have e := rootAny_straightPhysical_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩

lemma rootAny_straightPhysical_internal_port_missing {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i k : Fin 6)
    (hk : k∉Finset.univ.image (straightPhysicalEnds i)) (u : rootAny_straightPhysicalInterior p i) :
    ¬IsEdge H (straightPhysicalPort a b k) u.val := by
  intro h
  have he := (rootAny_straightPhysical_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (rootAny_straightPhysical_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((straightPhysicalPort_root_iff a b i k).mp hv)

lemma rootAny_straightPhysical_internal_center_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i) (j : Fin 4) :
    ¬IsEdge H (straightPhysicalCenter a b j) u.val := by
  intro h
  obtain ⟨k,hk⟩ := straightPhysical_center_lace_global a b j u.val ⟨h.1,h.2.1⟩
  exact ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).2 k hk

lemma rootAny_straightPhysical_internal_cross_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i j : Fin 6)
    (hij : i≠j) (u : rootAny_straightPhysicalInterior p i) (v : rootAny_straightPhysicalInterior p j) :
    ¬IsEdge H u.val v.val := by
  intro h
  have he := (rootAny_straightPhysical_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (rootAny_straightPhysicalInterior_iff p j v.val).mp v.property
  exact hij ((rootAny_straightPhysical_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)


theorem straightPhysical_global_edge_iff_lace {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i j : Fin 6 ⊕ Fin 4) :
    IsEdge H (straightPhysicalVertex a b i) (straightPhysicalVertex a b j) ↔
      lace (straightPhysicalVertex a b i) (straightPhysicalVertex a b j) := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro hl
    have main (k : Fin 4) (v : Vertex) (h : lace (straightPhysicalCenter a b k) v) :
      IsEdge H (straightPhysicalCenter a b k) v := by
      obtain ⟨c,hc⟩ : (cellsOf (straightPhysicalCenter a b k)∩cellsOf v).Nonempty :=
        Finset.card_pos.mp (by rw [h.2];decide)
      exact ⟨h.1,h.2,⟨c,hc,straightPhysical_center_full hC k (Finset.mem_inter.mp hc).1⟩⟩
    rcases i with i|i <;> rcases j with j|j
    · exact False.elim (straightPhysical_ports_no_lace a b i j hl)
    · exact physical_edge_symm (main j _ (lace_symm hl))
    · exact main i _ hl
    · exact main i _ hl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def rootAny_straightPhysicalLocalEmbedding {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_straightPhysicalInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>straightPhysicalPort a b (straightPhysicalEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p i x.val).mp x.property).2 (.inl (straightPhysicalEnds i y)) h)
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p i y.val).mp y.property).2 (.inl (straightPhysicalEnds i x)) h.symm)
    · exact congrArg Sum.inr ((straightPhysicalEnds_injective i) (Sum.inl.inj ((straightPhysicalVertex_injective a b)
        (show straightPhysicalVertex a b (.inl (straightPhysicalEnds i x)) =
          straightPhysicalVertex a b (.inl (straightPhysicalEnds i y)) from h))))


lemma rootAny_straightPhysicalLocalEmbedding_inl {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (u : rootAny_straightPhysicalInterior p i) :
    rootAny_straightPhysicalLocalEmbedding p i (.inl u)=u.val := rfl

lemma rootAny_straightPhysicalLocalEmbedding_inr {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    rootAny_straightPhysicalLocalEmbedding p i (.inr j)=straightPhysicalPort a b (straightPhysicalEnds i j) := rfl


lemma rootAny_straightPhysicalLocalEmbedding_no_center {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i ⊕ Fin 2) (j : Fin 4) :
    rootAny_straightPhysicalLocalEmbedding p i u≠straightPhysicalCenter a b j := by
  cases u with
  | inl u => exact ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := straightPhysicalVertex_injective a b (show straightPhysicalVertex a b (.inl (straightPhysicalEnds i k)) =
      straightPhysicalVertex a b (.inr j) from h)
    contradiction

abbrev SelectedStraightPhysicalSectorCenter (i : Fin 6) :=
  {k : Fin 4 // i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k}

def selectedStraightPhysicalWholeSectorVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) : Vertex :=
  Sum.elim (rootAny_straightPhysicalLocalEmbedding p i) (fun k=>straightPhysicalCenter a b k.val) u

lemma selectedStraightPhysicalWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) :
    selectedStraightPhysicalWholeSectorVertex p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).1
  · apply (rootAny_straightPhysical_global_vertex_sector_iff p i (.inl (straightPhysicalEnds i u))).mpr
    exact (straightPhysicalPort_root_iff a b i _).mpr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  · apply (rootAny_straightPhysical_global_vertex_sector_iff p i (.inr u.val)).mpr
    exact (straightPhysical_center_root_iff a b i u.val).mpr u.property

def selectedStraightPhysicalWholeSectorMap {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) : verts (p.part i) :=
  ⟨selectedStraightPhysicalWholeSectorVertex p i u,selectedStraightPhysicalWholeSectorVertex_mem p i u⟩

theorem selectedStraightPhysicalWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    Function.Bijective (selectedStraightPhysicalWholeSectorMap p i) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((rootAny_straightPhysicalLocalEmbedding p i).injective e)
    · exact False.elim (rootAny_straightPhysicalLocalEmbedding_no_center p i j k.val e)
    · exact False.elim (rootAny_straightPhysicalLocalEmbedding_no_center p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 6⊕Fin 4)=Sum.inr k.val :=
        straightPhysicalVertex_injective a b e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 6⊕Fin 4,w.val=straightPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      have hw : straightPhysicalVertex a b k∈verts (p.part i) := hk ▸ w.property
      have hr := (rootAny_straightPhysical_global_vertex_sector_iff p i k).mp hw
      rcases k with k|k
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((straightPhysicalPort_root_iff a b i k).mp hr)
        refine ⟨.inl (.inr j),Subtype.ext ?_⟩
        change straightPhysicalPort a b (straightPhysicalEnds i j)=w.val
        rw [hj,hk]
        rfl
      · have hk' := (straightPhysical_center_root_iff a b i k).mp hr
        exact ⟨.inr ⟨k,hk'⟩,Subtype.ext hk.symm⟩
    · have hn : ∀ k : Fin 6⊕Fin 4,w.val≠straightPhysicalVertex a b k := fun k e=>h ⟨k,e⟩
      have hmem : w.val∈rootAny_straightPhysicalInterior p i :=
        (rootAny_straightPhysicalInterior_iff p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩

noncomputable def selectedStraightPhysicalWholeSectorEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    ((rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedStraightPhysicalWholeSectorMap_bijective p i)

abbrev rootAny_StraightPhysicalAllInterior {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) :=
  Σ i : Fin 6, rootAny_straightPhysicalInterior p i


def rootAny_straightPhysicalGlobalPhysicalVertex {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (u : rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (straightPhysicalVertex a b) u


lemma rootAny_straightPhysicalGlobalPhysicalVertex_mem {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (u : rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) :
    rootAny_straightPhysicalGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨u.1,((rootAny_straightPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := straightPhysical_global_other_root a b 0 u
    exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨j,(rootAny_straightPhysical_global_vertex_sector_iff p j u).mpr hroot⟩


def rootAny_straightPhysicalGlobalMap {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (u : rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : verts H :=
  ⟨rootAny_straightPhysicalGlobalPhysicalVertex p u,rootAny_straightPhysicalGlobalPhysicalVertex_mem p u⟩


theorem rootAny_straightPhysicalGlobalMap_bijective {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) : Function.Bijective (rootAny_straightPhysicalGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change rootAny_straightPhysicalGlobalPhysicalVertex p u=rootAny_straightPhysicalGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (rootAny_straightPhysicalInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (rootAny_straightPhysicalInterior_iff p j v.val).mp v.property
      have e : i=j := rootAny_straightPhysical_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((straightPhysicalVertex_injective a b) H)
  · intro w
    by_cases h : ∃ k : Fin 6 ⊕ Fin 4,w.val=straightPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (rootAny_sector_vertex_cover_general p w.val).mp w.property
      have hn (k : Fin 6 ⊕ Fin 4) : w.val≠straightPhysicalVertex a b k := fun he=>h ⟨k,he⟩
      let wi : rootAny_straightPhysicalInterior p i := ⟨w.val,(rootAny_straightPhysicalInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩


noncomputable def rootAny_straightPhysicalGlobalEquiv {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) :
    rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4) ≃ verts H :=
  Equiv.ofBijective (rootAny_straightPhysicalGlobalMap p) (rootAny_straightPhysicalGlobalMap_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidThreeAdjacent

/-- All true root-sector diagonal masses are nonnegative. The three
same-colour two-port Schur data are PSD. For the actual five root
cells of the selected path, these facts imply the five real
determinant-deficit factors used in the compact Fourier table. -/
theorem tripleFiveSector_psd_factors
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 s m e : ℝ)
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) (ha3 : 0 ≤ a3) (hb3 : 0 ≤ b3)
    (ha4 : 0 ≤ a4) (hb4 : 0 ≤ b4) (hs : s^2 ≤ a0*b0)
    (hm : m^2 ≤ a1*b1) (he : e^2 ≤ a2*b2) :
    let U0 := 1+a0+a1
    let U1 := 1+b0+a4
    let U2 := 1+b1+a2
    let U3 := 1+b2+a3
    let U4 := 1+b3+b4
    0 ≤ U0*U1-s^2 ∧ 0 ≤ U0*U2-m^2 ∧ 0 ≤ U2*U3-e^2 ∧
      0 ≤ U0*U1*U2-U1*m^2-U2*s^2 ∧ 0 ≤ U0*U2*U3-U0*e^2-U3*m^2 := by
  dsimp only
  let U0 := 1+a0+a1
  let U1 := 1+b0+a4
  let U2 := 1+b1+a2
  let U3 := 1+b2+a3
  have h0 : 0 ≤ U0 := by unfold U0;positivity
  have h1 : 0 ≤ U1 := by unfold U1;positivity
  have h2 : 0 ≤ U2 := by unfold U2;positivity
  have h3 : 0 ≤ U3 := by unfold U3;positivity
  have hs' : s^2 ≤ a0*U1 := hs.trans (mul_le_mul_of_nonneg_left (by unfold U1;linarith) ha0)
  have hm' : m^2 ≤ a1*U2 := hm.trans (mul_le_mul_of_nonneg_left (by unfold U2;linarith) ha1)
  have hm'' : m^2 ≤ b1*U0 := by
    calc
      _ ≤ b1*a1 := by simpa only [mul_comm b1 a1] using hm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold U0;linarith) hb1
  have he' : e^2 ≤ a2*U3 := he.trans (mul_le_mul_of_nonneg_left (by unfold U3;linarith) ha2)
  change 0 ≤ U0*U1-s^2 ∧ 0 ≤ U0*U2-m^2 ∧ 0 ≤ U2*U3-e^2 ∧
      0 ≤ U0*U1*U2-U1*m^2-U2*s^2 ∧ 0 ≤ U0*U2*U3-U0*e^2-U3*m^2
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact sub_nonneg.mpr (hs'.trans (mul_le_mul_of_nonneg_right (by unfold U0;linarith) h1))
  · exact sub_nonneg.mpr (hm'.trans (mul_le_mul_of_nonneg_right (by unfold U0;linarith) h2))
  · exact sub_nonneg.mpr (he'.trans (mul_le_mul_of_nonneg_right (by unfold U2;linarith) h3))
  · have H0 : 0 ≤ U1*U2 := mul_nonneg h1 h2
    have H1 : 0 ≤ (a0*U1-s^2)*U2 := mul_nonneg (sub_nonneg.mpr hs') h2
    have H2 : 0 ≤ (a1*U2-m^2)*U1 := mul_nonneg (sub_nonneg.mpr hm') h1
    calc
      0 ≤ U1*U2+(a0*U1-s^2)*U2+(a1*U2-m^2)*U1 := add_nonneg (add_nonneg H0 H1) H2
      _=_ := by unfold U0;ring
  · have H0 : 0 ≤ U0*U3 := mul_nonneg h0 h3
    have H1 : 0 ≤ (b1*U0-m^2)*U3 := mul_nonneg (sub_nonneg.mpr hm'') h3
    have H2 : 0 ≤ (a2*U3-e^2)*U0 := mul_nonneg (sub_nonneg.mpr he') h0
    calc
      0 ≤ U0*U3+(b1*U0-m^2)*U3+(a2*U3-e^2)*U0 := add_nonneg (add_nonneg H0 H1) H2
      _=_ := by unfold U2;ring

end Astra2.BenzenoidThreeAdjacent
end

section
namespace Astra2.BenzenoidThreeAdjacent
open scoped BigOperators

/-- All 36 actual conjugate-paired Laurent coefficients for the true
three-center five-port block. X=B+2K, and the five Q/G arguments abbreviate
the genuine two- and three-diagonal PSD expressions. The coefficient
table itself is not a determinant identity until its separately checked
Fourier expansion is joined. -/
noncomputable def tripleFiveCoefficients
    (B K C s m e f g U0 U1 U2 U3 U4 Q01 Q02 Q23 Gf Gg X : ℝ) :
    Fin 36 → ℝ :=
  ![C * g * (Gg + X * (Q02 + U0 * U3)),
    K * Q02 * f * g,
    C * f * (Gf + X * (Q02 + U1 * U2)),
    C * U0 * e * g * (B + 2 * K),
    e * (B * X ^ 2 * (U0 + U1) + B * X * (Q01 + U4 * (U0 + U1) + g ^ 2) + (B + K) * (Q01 * U4 + U0 * g ^ 2)),
    C * U0 * e * g * (B + 2 * K),
    K * U0 * e * f * g,
    C * e * f * (Q01 + X * (U0 + U1)),
    C * U3 * g * m * (B + 2 * K),
    K * m * (U1 * U3 * U4 + U1 * f ^ 2 + U3 * g ^ 2),
    -B * f * g * m * (B + 2 * K),
    C * U1 * f * m * (B + 2 * K),
    C * e * g * m * (B + 2 * K),
    K * e * m * (U1 * U4 + g ^ 2),
    e * f * g * m * (B + K),
    -C * U1 * e * f * m,
    -C * e * f * m * s,
    -e * f * g * m * s,
    K * U4 * e * m * s,
    -C * e * g * m * s,
    C * f * m * s * (B + 2 * K),
    f * g * m * s * (B + K),
    K * m * s * (U3 * U4 + f ^ 2),
    -C * U3 * g * m * s,
    C * e * f * s * (B + 2 * K),
    K * e * f * g * s,
    B * e * s * (B + 2 * K) * (B + 2 * K + U4),
    C * e * g * s * (B + 2 * K),
    C * U2 * f * s * (B + 2 * K),
    K * U2 * f * g * s,
    s * (B * X ^ 2 * (U2 + U3) + B * X * (Q23 + U4 * (U2 + U3) + f ^ 2) + (B + K) * (Q23 * U4 + U2 * f ^ 2)),
    C * g * s * (Q23 + X * (U2 + U3)),
    C * U2 * f * s * (B + 2 * K),
    B * e * s * (B + 2 * K) * (B + 2 * K + U4),
    C * e * g * s * (B + 2 * K),
    C * e * f * s * (B + 2 * K)]

/-- On genuine sector scalar data the only six possibly negative
phase coefficients are the designated angular debt terms. -/
theorem tripleFiveCoefficients_nonneg_except
    (B K C s m e f g U0 U1 U2 U3 U4 Q01 Q02 Q23 Gf Gg X : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h0 : 0 ≤ U0) (h1 : 0 ≤ U1) (h2 : 0 ≤ U2) (h3 : 0 ≤ U3) (h4 : 0 ≤ U4)
    (h01 : 0 ≤ Q01) (h02 : 0 ≤ Q02) (h23 : 0 ≤ Q23)
    (hgf : 0 ≤ Gf) (hgg : 0 ≤ Gg) (hX : 0 ≤ X)
    (i : Fin 36) (hi : i ∉ ({10,15,16,17,19,23} : Finset (Fin 36))) :
    0 ≤ tripleFiveCoefficients B K C s m e f g U0 U1 U2 U3 U4 Q01 Q02 Q23 Gf Gg X i := by
  fin_cases i
  · change 0 ≤ C * g * (Gg + X * (Q02 + U0 * U3))
    positivity
  · change 0 ≤ K * Q02 * f * g
    positivity
  · change 0 ≤ C * f * (Gf + X * (Q02 + U1 * U2))
    positivity
  · change 0 ≤ C * U0 * e * g * (B + 2 * K)
    positivity
  · change 0 ≤ e * (B * X ^ 2 * (U0 + U1) + B * X * (Q01 + U4 * (U0 + U1) + g ^ 2) + (B + K) * (Q01 * U4 + U0 * g ^ 2))
    positivity
  · change 0 ≤ C * U0 * e * g * (B + 2 * K)
    positivity
  · change 0 ≤ K * U0 * e * f * g
    positivity
  · change 0 ≤ C * e * f * (Q01 + X * (U0 + U1))
    positivity
  · change 0 ≤ C * U3 * g * m * (B + 2 * K)
    positivity
  · change 0 ≤ K * m * (U1 * U3 * U4 + U1 * f ^ 2 + U3 * g ^ 2)
    positivity
  · exfalso; exact hi (by decide)
  · change 0 ≤ C * U1 * f * m * (B + 2 * K)
    positivity
  · change 0 ≤ C * e * g * m * (B + 2 * K)
    positivity
  · change 0 ≤ K * e * m * (U1 * U4 + g ^ 2)
    positivity
  · change 0 ≤ e * f * g * m * (B + K)
    positivity
  · exfalso; exact hi (by decide)
  · exfalso; exact hi (by decide)
  · exfalso; exact hi (by decide)
  · change 0 ≤ K * U4 * e * m * s
    positivity
  · exfalso; exact hi (by decide)
  · change 0 ≤ C * f * m * s * (B + 2 * K)
    positivity
  · change 0 ≤ f * g * m * s * (B + K)
    positivity
  · change 0 ≤ K * m * s * (U3 * U4 + f ^ 2)
    positivity
  · exfalso; exact hi (by decide)
  · change 0 ≤ C * e * f * s * (B + 2 * K)
    positivity
  · change 0 ≤ K * e * f * g * s
    positivity
  · change 0 ≤ B * e * s * (B + 2 * K) * (B + 2 * K + U4)
    positivity
  · change 0 ≤ C * e * g * s * (B + 2 * K)
    positivity
  · change 0 ≤ C * U2 * f * s * (B + 2 * K)
    positivity
  · change 0 ≤ K * U2 * f * g * s
    positivity
  · change 0 ≤ s * (B * X ^ 2 * (U2 + U3) + B * X * (Q23 + U4 * (U2 + U3) + f ^ 2) + (B + K) * (Q23 * U4 + U2 * f ^ 2))
    positivity
  · change 0 ≤ C * g * s * (Q23 + X * (U2 + U3))
    positivity
  · change 0 ≤ C * U2 * f * s * (B + 2 * K)
    positivity
  · change 0 ≤ B * e * s * (B + 2 * K) * (B + 2 * K + U4)
    positivity
  · change 0 ≤ C * e * g * s * (B + 2 * K)
    positivity
  · change 0 ≤ C * e * f * s * (B + 2 * K)
    positivity

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

/-- Scalar data of the actual five root sectors of a protected
three-center physical path. All same-colour sectors are PSD. Only
the endpoint pair sectors require distinct exterior vertices and
therefore the half-modulus bounds. -/
structure TripleFiveData where
  t : ℝ
  X : ℝ
  B : ℝ
  K : ℝ
  C : ℝ
  t_nonneg : 0 ≤ t
  X_eq : X = t^2
  B_nonneg : 0 ≤ B
  K_nonneg : 0 ≤ K
  C_nonneg : 0 ≤ C
  X_split : X = B+2*K
  BK : B*X = K
  CK : C^2 = B*K
  KC : K = t*C
  KX : K*(1+2*X) = X^2
  a : Fin 5 → ℝ
  b : Fin 5 → ℝ
  a_nonneg : ∀ i,0 ≤ a i
  b_nonneg : ∀ i,0 ≤ b i
  s : ℝ
  m : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  s_nonneg : 0 ≤ s
  m_nonneg : 0 ≤ m
  e_nonneg : 0 ≤ e
  f_nonneg : 0 ≤ f
  g_nonneg : 0 ≤ g
  s_half : 2*s ≤ X
  e_half : 2*e ≤ X
  m_bound : m ≤ X
  f_bound : f ≤ X
  g_bound : g ≤ X
  s_psd : s^2 ≤ a 0*b 0
  m_psd : m^2 ≤ a 1*b 1
  e_psd : e^2 ≤ a 2*b 2
  s_a : s^2 ≤ X*a 0
  s_b : s^2 ≤ X*b 0
  m_a : m^2 ≤ X*a 1
  m_b : m^2 ≤ X*b 1
  e_a : e^2 ≤ X*a 2
  e_b : e^2 ≤ X*b 2
  f_b : f^2 ≤ X*b 3
  g_b : g^2 ≤ X*b 4

namespace TripleFiveData

noncomputable def U0 (d : TripleFiveData) : ℝ := 1+d.a 0+d.a 1
noncomputable def U1 (d : TripleFiveData) : ℝ := 1+d.b 0+d.a 4
noncomputable def U2 (d : TripleFiveData) : ℝ := 1+d.b 1+d.a 2
noncomputable def U3 (d : TripleFiveData) : ℝ := 1+d.b 2+d.a 3
noncomputable def U4 (d : TripleFiveData) : ℝ := 1+d.b 3+d.b 4
noncomputable def Q01 (d : TripleFiveData) : ℝ := d.U0*d.U1-d.s^2
noncomputable def Q02 (d : TripleFiveData) : ℝ := d.U0*d.U2-d.m^2
noncomputable def Q23 (d : TripleFiveData) : ℝ := d.U2*d.U3-d.e^2
noncomputable def Gf (d : TripleFiveData) : ℝ := d.U0*d.U1*d.U2-d.U1*d.m^2-d.U2*d.s^2
noncomputable def Gg (d : TripleFiveData) : ℝ := d.U0*d.U2*d.U3-d.U0*d.e^2-d.U3*d.m^2
noncomputable def coeff (d : TripleFiveData) : Fin 36 → ℝ :=
  tripleFiveCoefficients d.B d.K d.C d.s d.m d.e d.f d.g d.U0 d.U1 d.U2 d.U3 d.U4
    d.Q01 d.Q02 d.Q23 d.Gf d.Gg d.X

lemma X_nonneg (d : TripleFiveData) : 0 ≤ d.X := by rw [d.X_eq];positivity
lemma U0_one (d : TripleFiveData) : 1 ≤ d.U0 := by unfold U0; linarith [d.a_nonneg 0,d.a_nonneg 1]
lemma U1_one (d : TripleFiveData) : 1 ≤ d.U1 := by unfold U1; linarith [d.b_nonneg 0,d.a_nonneg 4]
lemma U2_one (d : TripleFiveData) : 1 ≤ d.U2 := by unfold U2; linarith [d.b_nonneg 1,d.a_nonneg 2]
lemma U3_one (d : TripleFiveData) : 1 ≤ d.U3 := by unfold U3; linarith [d.b_nonneg 2,d.a_nonneg 3]
lemma U4_one (d : TripleFiveData) : 1 ≤ d.U4 := by unfold U4; linarith [d.b_nonneg 3,d.b_nonneg 4]
lemma U0_nonneg (d : TripleFiveData) : 0 ≤ d.U0 := zero_le_one.trans d.U0_one
lemma U1_nonneg (d : TripleFiveData) : 0 ≤ d.U1 := zero_le_one.trans d.U1_one
lemma U2_nonneg (d : TripleFiveData) : 0 ≤ d.U2 := zero_le_one.trans d.U2_one
lemma U3_nonneg (d : TripleFiveData) : 0 ≤ d.U3 := zero_le_one.trans d.U3_one
lemma U4_nonneg (d : TripleFiveData) : 0 ≤ d.U4 := zero_le_one.trans d.U4_one
lemma psd_factors (d : TripleFiveData) :
    0 ≤ d.Q01 ∧ 0 ≤ d.Q02 ∧ 0 ≤ d.Q23 ∧ 0 ≤ d.Gf ∧ 0 ≤ d.Gg := by
  exact tripleFiveSector_psd_factors (d.a 0) (d.b 0) (d.a 1) (d.b 1)
    (d.a 2) (d.b 2) (d.a 3) (d.b 3) (d.a 4) (d.b 4) d.s d.m d.e
    (d.a_nonneg 0) (d.b_nonneg 0) (d.a_nonneg 1) (d.b_nonneg 1)
    (d.a_nonneg 2) (d.b_nonneg 2) (d.a_nonneg 3) (d.b_nonneg 3)
    (d.a_nonneg 4) (d.b_nonneg 4) d.s_psd d.m_psd d.e_psd

lemma Q01_lower (d : TripleFiveData) : d.a 1*d.b 0 ≤ d.Q01 := by
  unfold Q01 U0 U1
  nlinarith only [d.s_psd,d.a_nonneg 0,d.a_nonneg 1,d.b_nonneg 0,d.a_nonneg 4,
    mul_nonneg (d.a_nonneg 0) (d.a_nonneg 4),mul_nonneg (d.a_nonneg 1) (d.a_nonneg 4)]

lemma Q23_lower (d : TripleFiveData) : d.b 1*d.b 2 ≤ d.Q23 := by
  unfold Q23 U2 U3
  nlinarith only [d.e_psd,d.b_nonneg 1,d.a_nonneg 2,d.b_nonneg 2,d.a_nonneg 3,
    mul_nonneg (d.b_nonneg 1) (d.a_nonneg 3),mul_nonneg (d.a_nonneg 2) (d.a_nonneg 3)]

lemma coeff_nonneg (d : TripleFiveData) (i : Fin 36)
    (hi : i ∉ ({10,15,16,17,19,23} : Finset (Fin 36))) : 0 ≤ d.coeff i := by
  obtain ⟨h01,h02,h23,hgf,hgg⟩ := d.psd_factors
  exact tripleFiveCoefficients_nonneg_except d.B d.K d.C d.s d.m d.e d.f d.g
    d.U0 d.U1 d.U2 d.U3 d.U4 d.Q01 d.Q02 d.Q23 d.Gf d.Gg d.X
    d.B_nonneg d.K_nonneg d.C_nonneg d.s_nonneg d.m_nonneg d.e_nonneg d.f_nonneg d.g_nonneg
    d.U0_nonneg d.U1_nonneg d.U2_nonneg d.U3_nonneg d.U4_nonneg
    h01 h02 h23 hgf hgg d.X_nonneg i hi

end TripleFiveData
end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder

/-- All entries of the actual weighted resolvent have magnitude at most
one, including the coincident outer neighbor of two physical ports. -/
theorem weighted_inverse_all_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖ ≤ 1 := by
  let R := (weightedShift A r t)⁻¹
  have H := (weighted_cross_inverse_entry_bounds A r hr color s hA hz t i i).1
  change ‖R i i‖^2 ≤ (R i i).re at H
  have Hre : (R i i).re ≤ ‖R i i‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have Hd : ‖R i i‖ ≤ 1 := by
    by_contra hn
    have Hlt := lt_of_not_ge hn
    have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i i‖ by linarith only [Hlt])
    nlinarith only [H,Hre,hpos]
  have Hij := (weighted_cross_inverse_entry_bounds A r hr color s hA hz t i j).1
  change ‖R i j‖^2 ≤ (R i i).re at Hij
  have HH := Hij.trans (Hre.trans Hd)
  change ‖R i j‖ ≤ 1
  by_contra hn
  have Hlt := lt_of_not_ge hn
  have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i j‖+1 by positivity)
  nlinarith only [HH,hpos]

/-- At every unit-weighted physical two-port exterior interface the
Schur off-diagonal amplitude cannot exceed t squared. This bound does
not assume distinct neighboring exterior vertices or same colour. -/
theorem weighted_effective_all_port_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1) :
    (dataOf (weightedShift A r t).det.re
      (effectiveSector e z (weightedShift A r t) t)).b ≤ t^2 := by
  let D := weightedShift A r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t 0 1‖ ≤ t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) hm]
  have H := weighted_inverse_all_entry_norm_le_one A r hr color s hA hz t (e 0) (e 1)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one] using H'

end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Submatrix of the actual weighted same-colour inverse is positive
semidefinite even when two retained port-neighbors coincide. Only
the upper identity contraction (not needed here) requires injectivity. -/
theorem weighted_same_color_submatrix_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := gram_inverse_contraction C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  let J := fluxScale (fun j=>(r (e j).val)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      J*(G.submatrix e e)*J := by
    ext j k
    rw [weightedShift_inverse A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,J,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [bipartite_same_color_inverse (fluxNormalize A r) color s
      (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t (e j) (e k)]
  rw [heq]
  -- Use the Hermitian real diagonal on the right, with its exact equality.
  have H := hP.conjTranspose_mul_mul_same J
  simpa only [hj] using H

/-- The central sector's two ports have the same actual exterior
neighbor. Its Schur sector is PSD for every phase and at zero phase
has nonnegative real cross sign, with no false half-modulus bound. -/
theorem weighted_coincident_port_sector_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (z : Fin 2 → ℂ) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_submatrix_psd A r hr color s hA hz t e
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  rw [heq]
  exact gramSector_posSemidef _ _ _ (sq_nonneg t) hP

lemma weighted_coincident_port_zero_cross_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (he : e 0=e 1) :
    0 ≤ effectiveSector e (fun _=>1) (weightedShift A r t) t 0 1 := by
  rw [effectiveSector_apply]
  have H := weighted_inverse_diagonal_nonneg A r (fun i=>by linarith [hr i])
    color s hA hz t (e 0)
  rw [←he]
  simp only [star_one,mul_one,one_mul]
  exact mul_nonneg (by exact_mod_cast sq_nonneg t) H

end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
noncomputable def rootAny_straightPhysicalZ {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (j : Fin 2) : ℂ :=
  phaseZ θ (rootAny_straightPhysicalNextInside p i hi j).val (straightPhysicalPort a b (straightPhysicalEnds i j))

noncomputable def rootAny_straightPhysicalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_straightPhysicalInterior p i) (Fin 2) ℂ := by
  classical
  exact fun u j=>if IsEdge (p.part i) u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) then
    Complex.I*(t:ℂ)*phaseZ θ u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) else 0

noncomputable def rootAny_straightPhysicalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (rootAny_straightPhysicalInterior p i) ℂ := by
  classical
  exact fun j u=>if IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val then
    Complex.I*(t:ℂ)*phaseZ θ (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val else 0

noncomputable def rootAny_loadedStraightPhysicalD {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_straightPhysicalInterior p i) (rootAny_straightPhysicalInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t

noncomputable def rootAny_loadedStraightPhysicalS {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -rootAny_straightPhysicalC p i θ t*(rootAny_loadedStraightPhysicalD p i θ W r t)⁻¹*rootAny_straightPhysicalB p i θ t

lemma rootAny_loadedStraightPhysicalS_eq {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedStraightPhysicalS p i θ W r t= -rootAny_straightPhysicalC p i θ t*(rootAny_loadedStraightPhysicalD p i θ W r t)⁻¹*rootAny_straightPhysicalB p i θ t := rfl
theorem rootAny_loadedStraightPhysicalD_pos {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    0<(rootAny_loadedStraightPhysicalD p i θ W r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : rootAny_straightPhysicalInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t


lemma rootAny_straightPhysical_B_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (u : rootAny_straightPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) else 0) := rfl
lemma rootAny_straightPhysical_C_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (u : rootAny_straightPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val else 0) := rfl

lemma rootAny_straightPhysicalB_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rootAny_straightPhysicalB p i θ t =
      terminalCouplingB (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) t := by
  classical
  ext u j
  rw [rootAny_straightPhysical_B_entry]
  have he : IsEdge (p.part i) u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) ↔
      u=rootAny_straightPhysicalNextInside p i hi j :=
    ⟨fun h=>(rootAny_straightPhysical_local_internal_active p i hi j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((rootAny_straightPhysical_local_internal_active p i hi j u).mpr h)⟩
  rw [he]
  by_cases h : u=rootAny_straightPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingB,rootAny_straightPhysicalZ]
  · simp [terminalCouplingB,h]

lemma rootAny_straightPhysicalC_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t : ℝ) :
    rootAny_straightPhysicalC p i θ t =
      terminalCouplingC (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) t := by
  classical
  ext j u
  rw [rootAny_straightPhysical_C_entry _ _ _ hθ,rootAny_straightPhysical_local_internal_active p i hi j u]
  by_cases h : u=rootAny_straightPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingC,rootAny_straightPhysicalZ,phaseZ_star θ hθ]
  · simp [terminalCouplingC,h]

theorem rootAny_loadedStraightPhysicalS_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedStraightPhysicalS p i θ W r t=
      effectiveSector (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ)
        (rootAny_loadedStraightPhysicalD p i θ W r t) t := by
  simp [rootAny_loadedStraightPhysicalS,rootAny_straightPhysicalB_active p i hi,
    rootAny_straightPhysicalC_active p i hi θ hθ,effectiveSector,Matrix.neg_mul]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

noncomputable def rootAny_straightPhysicalGlobalShift {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ((rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ℂ :=
  physicalShift H θ (rootAny_straightPhysicalGlobalPhysicalVertex p) t


noncomputable def rootAny_straightPhysicalGlobalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 6,rootAny_straightPhysicalInterior p i) (Fin 6 ⊕ Fin 4) ℂ := fun u v=>
      rootAny_straightPhysicalGlobalShift p θ t (.inl u) (.inr v)


noncomputable def rootAny_straightPhysicalGlobalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 6 ⊕ Fin 4) (Σ i : Fin 6,rootAny_straightPhysicalInterior p i) ℂ := fun u v=>
      rootAny_straightPhysicalGlobalShift p θ t (.inr u) (.inl v)


lemma rootAny_straightPhysicalGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_straightPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (straightPhysicalEnds i k))=rootAny_straightPhysicalB p i θ t u k := by
  classical
  rw [rootAny_straightPhysical_B_entry]
  simp [rootAny_straightPhysicalGlobalB,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_straightPhysicalGlobalPhysicalVertex,
    straightPhysicalVertex,rootAny_straightPhysical_internal_edge_iff p i u]


lemma rootAny_straightPhysicalGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_straightPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalGlobalC p θ t (.inl (straightPhysicalEnds i k)) ⟨i,u⟩=rootAny_straightPhysicalC p i θ t k u := by
  classical
  rw [rootAny_straightPhysical_C_entry _ _ _ hθ]
  have h : IsEdge H (straightPhysicalPort a b (straightPhysicalEnds i k)) u.val ↔
      IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((rootAny_straightPhysical_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((rootAny_straightPhysical_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [rootAny_straightPhysicalGlobalC,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,h]


theorem rootAny_straightPhysicalGlobalB_rowBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (rootAny_straightPhysicalGlobalB p θ t) i=straightPhysicalExtendB i (rootAny_straightPhysicalB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=straightPhysicalEnds i 0
    · subst k
      change rootAny_straightPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (straightPhysicalEnds i 0))=_
      rw [rootAny_straightPhysicalGlobalB_terminal_entry]
      simp [straightPhysicalExtendB]
    · by_cases h1 : k=straightPhysicalEnds i 1
      · subst k
        change rootAny_straightPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (straightPhysicalEnds i 1))=_
        rw [rootAny_straightPhysicalGlobalB_terminal_entry]
        simp [straightPhysicalExtendB,h0]
      · have hk : k∉Finset.univ.image (straightPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (straightPhysicalPort a b k) :=
          fun h=>rootAny_straightPhysical_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,straightPhysicalExtendB,rootAny_straightPhysicalGlobalB,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (straightPhysicalCenter a b k) :=
      fun h=>rootAny_straightPhysical_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,straightPhysicalExtendB,rootAny_straightPhysicalGlobalB,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno]


theorem rootAny_straightPhysicalGlobalC_colBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (rootAny_straightPhysicalGlobalC p θ t) i=straightPhysicalExtendC i (rootAny_straightPhysicalC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=straightPhysicalEnds i 0
    · subst k
      change rootAny_straightPhysicalGlobalC p θ t (.inl (straightPhysicalEnds i 0)) ⟨i,u⟩=_
      rw [rootAny_straightPhysicalGlobalC_terminal_entry _ _ _ hθ]
      simp [straightPhysicalExtendC]
    · by_cases h1 : k=straightPhysicalEnds i 1
      · subst k
        change rootAny_straightPhysicalGlobalC p θ t (.inl (straightPhysicalEnds i 1)) ⟨i,u⟩=_
        rw [rootAny_straightPhysicalGlobalC_terminal_entry _ _ _ hθ]
        simp [straightPhysicalExtendC,h0]
      · have hk : k∉Finset.univ.image (straightPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := rootAny_straightPhysical_internal_port_missing p i k hk u
        simp [colBlock,straightPhysicalExtendC,rootAny_straightPhysicalGlobalC,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno,h0,h1]
  · have hno := rootAny_straightPhysical_internal_center_noedge p i u k
    simp [colBlock,straightPhysicalExtendC,rootAny_straightPhysicalGlobalC,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

noncomputable def straightPhysicalCenterPotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) : Fin 4 → ℝ :=
  ![0,-θ (straightPhysicalCenter a b 0) (straightPhysicalCenter a b 1),-θ (straightPhysicalCenter a b 0) (straightPhysicalCenter a b 3) - θ (straightPhysicalCenter a b 3) (straightPhysicalCenter a b 2),-θ (straightPhysicalCenter a b 0) (straightPhysicalCenter a b 3)]

noncomputable def straightPhysicalPortPotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) (i : Fin 6) : ℝ :=
  straightPhysicalCenterPotential a b θ (straightPhysicalPortCenter i)-
    θ (straightPhysicalCenter a b (straightPhysicalPortCenter i)) (straightPhysicalPort a b i)

noncomputable def straightPhysicalTreePotential (a b : ℤ) (θ : Vertex → Vertex → ℝ)
    (w : Vertex) : ℝ :=
  (∑ i : Fin 4,if w=straightPhysicalCenter a b i then straightPhysicalCenterPotential a b θ i else 0)+
  (∑ i : Fin 6,if w=straightPhysicalPort a b i then straightPhysicalPortPotential a b θ i else 0)

noncomputable def straightPhysicalTreePhase (a b : ℤ) (θ : Vertex → Vertex→ℝ) :=
  pairGauge θ (straightPhysicalTreePotential a b θ)
lemma straightPhysicalCenter_eq_iff (a b : ℤ) (i j : Fin 4) :
    straightPhysicalCenter a b i=straightPhysicalCenter a b j↔i=j :=
  ⟨fun h=>Sum.inr.inj (straightPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma straightPhysicalPort_eq_iff (a b : ℤ) (i j : Fin 6) :
    straightPhysicalPort a b i=straightPhysicalPort a b j↔i=j :=
  ⟨fun h=>Sum.inl.inj (straightPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma straightPhysicalCenter_ne_port (a b : ℤ) (i : Fin 4) (j : Fin 6) :
    straightPhysicalCenter a b i≠straightPhysicalPort a b j := by
  intro h
  have H := straightPhysicalVertex_injective a b
    (show straightPhysicalVertex a b (.inr i)=straightPhysicalVertex a b (.inl j) from h)
  cases H


lemma straightPhysicalTreePotential_center (a b : ℤ) (θ : Vertex → Vertex→ℝ) (i : Fin 4) :
    straightPhysicalTreePotential a b θ (straightPhysicalCenter a b i) =
      straightPhysicalCenterPotential a b θ i := by
  classical
  simp [straightPhysicalTreePotential,straightPhysicalCenter_eq_iff,straightPhysicalCenter_ne_port]

lemma straightPhysicalTreePotential_port (a b : ℤ) (θ : Vertex → Vertex→ℝ) (i : Fin 6) :
    straightPhysicalTreePotential a b θ (straightPhysicalPort a b i) =
      straightPhysicalPortPotential a b θ i := by
  classical
  have hn (i : Fin 6) (j : Fin 4) : straightPhysicalPort a b i≠straightPhysicalCenter a b j :=
    (straightPhysicalCenter_ne_port a b j i).symm
  simp [straightPhysicalTreePotential,straightPhysicalPort_eq_iff,hn]

lemma straightPhysicalTreePhase_center_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (i j : Fin 4)
    (hl : lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)) :
    straightPhysicalTreePhase a b θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0 := by
  have H := hθ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)
  rw [straightPhysicalTreePhase,pairGauge,straightPhysicalTreePotential_center,straightPhysicalTreePotential_center]
  rw [straightPhysicalCenter_lace_iff] at hl
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalCenterPotential] <;> linarith

theorem straightPhysicalTreePhase_port_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (j : Fin 6) :
    straightPhysicalTreePhase a b θ (straightPhysicalCenter a b (straightPhysicalPortCenter j))
      (straightPhysicalPort a b j)=0 := by
  rw [straightPhysicalTreePhase,pairGauge,straightPhysicalTreePotential_center,straightPhysicalTreePotential_port]
  unfold straightPhysicalPortPotential
  ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the straight
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
four actual two-port contractions lower-bound both diagonal loads. -/
structure StraightScalarData where
  v : Fin 17 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs0 : v 3≤1/2
  hs5 : v 14≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h2a : (v 7)^2≤v 5
  h2b : (v 7)^2≤v 6
  h3a : (v 10)^2≤v 8
  h3b : (v 10)^2≤v 9
  h5a : (v 14)^2≤v 12
  h5b : (v 14)^2≤v 13

noncomputable def straightProd (v : Fin 17 → ℝ) : List (Fin 17) → ℝ
  | [] => 1
  | i::l => v i*straightProd v l

lemma straightProd_nonneg (d : StraightScalarData) (l : List (Fin 17)) : 0≤ straightProd d.v l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def straightCap (d : StraightScalarData) (i : Fin 17) : ℝ :=
  if i=3 ∨ i=14 then 1/2 else if i=0 then d.v i else 1

lemma straightCap_bound (d : StraightScalarData) (i : Fin 17) : d.v i≤ straightCap d i := by
  by_cases h : i=3 ∨ i=14
  · rw [straightCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs0
    · exact d.hs5
  · rw [straightCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma straightCap_nonneg (d : StraightScalarData) (i : Fin 17) : 0≤ straightCap d i :=
  (d.nonneg i).trans (straightCap_bound d i)

lemma straightProd_cap (d : StraightScalarData) (l : List (Fin 17)) :
    straightProd d.v l≤ straightProd (straightCap d) l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih =>
    exact mul_le_mul (straightCap_bound d i) ih (straightProd_nonneg d l) (straightCap_nonneg d i)

lemma straightProduct_drop (d : StraightScalarData) (l q e : List (Fin 17)) (c : ℝ)
    (h : straightProd d.v l=straightProd d.v q*straightProd d.v e)
    (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((straightProd_cap d e).trans hc) (straightProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma straightProduct_lower_replace (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : straightProd d.v l=d.v a*straightProd d.v c)
    (hk : straightProd d.v k=(d.v m)^2*straightProd d.v c) :
    straightProd d.v k≤ straightProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (straightProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the straight-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem straightAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma straightProd_append (v : Fin 17 → ℝ) (l r : List (Fin 17)) :
    straightProd v (l++r)=straightProd v l*straightProd v r := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => simp [straightProd,ih,mul_assoc]

lemma straightProd_perm (v : Fin 17 → ℝ) {l r : List (Fin 17)} (h : l.Perm r) :
    straightProd v l=straightProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [straightProd,ih]
  | swap i j l => simp [straightProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

end Astra2.BenzenoidFourAdjacent

end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma starProd_append (v : Fin 16 → ℝ) (l r : List (Fin 16)) :
    starProd v (l++r)=starProd v l*starProd v r := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => simp [starProd,ih,mul_assoc]

lemma starProd_perm (v : Fin 16 → ℝ) {l r : List (Fin 16)} (h : l.Perm r) :
    starProd v l=starProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starProd,ih]
  | swap i j l => simp [starProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starPhaseCoeff (r : List (Fin 6 × ℤ)) (i : Fin 6) : ℤ :=
  ((r.filter fun p => p.1=i).map Prod.snd).sum

lemma starPhaseCoeff_append (l r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (l++r) i=starPhaseCoeff l i+starPhaseCoeff r i := by
  simp [starPhaseCoeff,List.filter_append,List.map_append,List.sum_append]

/-- Relation between literal signed angular words and their canonical
integer coefficient vector, useful as an independently checked
certificate normalization. -/
lemma starAngle_coeff_sum (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ r = ∑ i, (starPhaseCoeff r i:ℝ)*θ i := by
  induction r with
  | nil => simp [starAngle,starPhaseCoeff]
  | cons h r ih =>
    rcases h with ⟨j,k⟩
    have H (i : Fin 6) : starPhaseCoeff ((j,k)::r) i =
        (if j=i then k else 0)+starPhaseCoeff r i := by
      by_cases e : j=i <;> simp [starPhaseCoeff,e]
    rw [starAngle,ih]
    simp_rw [H,Int.cast_add,add_mul,Finset.sum_add_distrib]
    simp [Int.cast_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

def starPhaseNorm (r : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  [(0,starPhaseCoeff r 0),(1,starPhaseCoeff r 1),(2,starPhaseCoeff r 2),
    (3,starPhaseCoeff r 3),(4,starPhaseCoeff r 4),(5,starPhaseCoeff r 5)]

lemma starPhaseNorm_coeff (r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (starPhaseNorm r) i=starPhaseCoeff r i := by
  fin_cases i <;> simp [starPhaseCoeff,starPhaseNorm]

lemma starAngle_norm (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ (starPhaseNorm r)=starAngle θ r := by
  rw [starAngle_coeff_sum,starAngle_coeff_sum]
  simp only [starPhaseNorm_coeff]

lemma starAngle_append (θ : Fin 6 → ℝ) (l r : List (Fin 6 × ℤ)) :
    starAngle θ (l++r)=starAngle θ l+starAngle θ r := by
  induction l with
  | nil => simp [starAngle]
  | cons h l ih =>
    rcases h with ⟨i,j⟩
    simp [starAngle,ih,add_assoc]

structure StarRawKey where
  scalar : List (Fin 16)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def starRawKeyCompare (a b : StarRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StarRawTerm where
  coeff : ℤ
  key : StarRawKey
  deriving DecidableEq

def starRawNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def starRawEval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) : ℂ :=
  (t.coeff:ℂ)*((starProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma starRawNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawNorm t)=starRawEval v θ t := by
  unfold starRawEval starRawNorm
  dsimp only
  rw [starProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def starRawMul (p q : StarRawTerm) : StarRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma starRawMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : StarRawTerm) :
    starRawEval v θ (starRawMul p q)=starRawEval v θ p*starRawEval v θ q := by
  unfold starRawEval starRawMul
  dsimp only
  rw [starProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
structure StraightRawKey where
  scalar : List (Fin 17)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def straightRawKeyCompare (a b : StraightRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StraightRawTerm where
  coeff : ℤ
  key : StraightRawKey
  deriving DecidableEq

def straightRawNorm (t : StraightRawTerm) : StraightRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def straightRawEval (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (t : StraightRawTerm) : ℂ :=
  (t.coeff:ℂ)*((straightProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma straightRawNorm_eval (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (t : StraightRawTerm) :
    straightRawEval v θ (straightRawNorm t)=straightRawEval v θ t := by
  unfold straightRawEval straightRawNorm
  dsimp only
  rw [straightProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def straightRawMul (p q : StraightRawTerm) : StraightRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma straightRawMul_eval (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (p q : StraightRawTerm) :
    straightRawEval v θ (straightRawMul p q)=straightRawEval v θ p*straightRawEval v θ q := by
  unfold straightRawEval straightRawMul
  dsimp only
  rw [straightProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent
end


section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
noncomputable def straightPhysicalUngaugedMatrix (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 10) (Fin 10) ℂ := !![(1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0;
Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0;
0 , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ []));
Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0;
0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,1]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ []) , (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ [(1,1)]) , (-1:ℂ)*((straightProd v [0,0,3]:ℝ):ℂ)*phase (starAngle θ [(0,1)]) , 0 , 0 , 0;
0 , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ [(1,-1)]) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,5]:ℝ):ℂ)*phase (starAngle θ []) , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,7]:ℝ):ℂ)*phase (starAngle θ [(2,1)])) , 0 , 0;
0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , (-1:ℂ)*((straightProd v [0,0,3]:ℝ):ℂ)*phase (starAngle θ [(0,-1)]) , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,2]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,8]:ℝ):ℂ)*phase (starAngle θ []) , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,10]:ℝ):ℂ)*phase (starAngle θ [(3,1)])) , 0;
0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,7]:ℝ):ℂ)*phase (starAngle θ [(2,-1)])) , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,6]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,12]:ℝ):ℂ)*phase (starAngle θ []) , 0 , (-1:ℂ)*((straightProd v [0,0,14]:ℝ):ℂ)*phase (starAngle θ [(5,1)]);
Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0 , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,10]:ℝ):ℂ)*phase (starAngle θ [(3,-1)])) , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,9]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ []) , (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ [(4,1)]);
0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0 , (-1:ℂ)*((straightProd v [0,0,14]:ℝ):ℂ)*phase (starAngle θ [(5,-1)]) , (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ [(4,-1)]) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,13]:ℝ):ℂ)*phase (starAngle θ [])]
end Astra2.BenzenoidFourAdjacent

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
def straightPhysicalRetainedOrder : Fin 10 → Fin 6⊕Fin 4 :=
  ![.inr 0,.inr 1,.inr 2,.inr 3,.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5]
lemma straightPhysicalRetainedOrder_bijective : Function.Bijective straightPhysicalRetainedOrder := by decide +kernel
noncomputable def straightPhysicalRetainedEquiv : Fin 10≃(Fin 6⊕Fin 4) :=
  Equiv.ofBijective _ straightPhysicalRetainedOrder_bijective
noncomputable def straightPhysicalScalarSector (v : Fin 17 → ℝ) (φ : Fin 6 → ℝ) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(((v 0)^2*v 1:ℝ):ℂ),(-(((v 0)^2*v 3:ℝ):ℂ))*phase (φ 0);(-(((v 0)^2*v 3:ℝ):ℂ))*phase (-φ 0),(((v 0)^2*v 2:ℝ):ℂ)],!![(((v 0)^2*v 4:ℝ):ℂ),((((v 0)^2*v 4:ℝ):ℂ))*phase (φ 1);((((v 0)^2*v 4:ℝ):ℂ))*phase (-φ 1),(((v 0)^2*v 4:ℝ):ℂ)],!![(((v 0)^2*v 5:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 7:ℝ):ℂ))*phase (φ 2);(-Complex.I*(((v 0)^2*v 7:ℝ):ℂ))*phase (-φ 2),(((v 0)^2*v 6:ℝ):ℂ)],!![(((v 0)^2*v 8:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 10:ℝ):ℂ))*phase (φ 3);(-Complex.I*(((v 0)^2*v 10:ℝ):ℂ))*phase (-φ 3),(((v 0)^2*v 9:ℝ):ℂ)],!![(((v 0)^2*v 11:ℝ):ℂ),((((v 0)^2*v 11:ℝ):ℂ))*phase (φ 4);((((v 0)^2*v 11:ℝ):ℂ))*phase (-φ 4),(((v 0)^2*v 11:ℝ):ℂ)],!![(((v 0)^2*v 12:ℝ):ℂ),(-(((v 0)^2*v 14:ℝ):ℂ))*phase (φ 5);(-(((v 0)^2*v 14:ℝ):ℂ))*phase (-φ 5),(((v 0)^2*v 13:ℝ):ℂ)]]

/-- The true original retained physical block plus all six sector
increments, before any elimination of the mixed-colour center block. -/
noncomputable def straightPhysicalLoadRetained (H : Finset Cell) (a b : ℤ)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) :=
  physicalShift H θ (straightPhysicalVertex a b) t+∑ i,straightPhysicalLiftSector i (S i)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_0 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 0 j = (straightPhysicalUngaugedMatrix v φ) 0 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_1 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 1 j = (straightPhysicalUngaugedMatrix v φ) 1 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_2 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 2 j = (straightPhysicalUngaugedMatrix v φ) 2 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_3 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 3 j = (straightPhysicalUngaugedMatrix v φ) 3 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_4 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 4 j = (straightPhysicalUngaugedMatrix v φ) 4 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_5 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 5 j = (straightPhysicalUngaugedMatrix v φ) 5 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_6 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 6 j = (straightPhysicalUngaugedMatrix v φ) 6 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_7 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 7 j = (straightPhysicalUngaugedMatrix v φ) 7 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_8 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 8 j = (straightPhysicalUngaugedMatrix v φ) 8 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_9 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 9 j = (straightPhysicalUngaugedMatrix v φ) 9 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ)
    :
    (straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv = straightPhysicalUngaugedMatrix v φ := by
  ext i j
  fin_cases i
  · exact straightPhysicalLoadRetained_scalar_rowV2_0 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_1 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_2 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_3 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_4 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_5 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_6 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_7 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_8 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_9 hC θ hθ hgC hgP v φ j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent

/-- Exact full original retained block, including every physical
mixed-colour edge. Only the six external interior blocks are eliminated. -/
theorem rootAny_loadedStraightPhysicalGlobal_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (straightPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (straightPhysicalPort a b k)) (t : ℝ) :
    loadedShift H θ W r (rootAny_straightPhysicalGlobalPhysicalVertex p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>rootAny_loadedStraightPhysicalD p i θ W r t))
        (rootAny_straightPhysicalGlobalB p θ t) (rootAny_straightPhysicalGlobalC p θ t) (physicalShift H θ (straightPhysicalVertex a b) t) := by
  classical
  have hcore (k : Fin 6 ⊕ Fin 4) : unloadedAt W r (rootAny_straightPhysicalGlobalPhysicalVertex p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,rootAny_loadedStraightPhysicalD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,rootAny_straightPhysicalGlobalPhysicalVertex]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_straightPhysicalInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,rootAny_straightPhysical_internal_edge_iff p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 6=>rootAny_loadedStraightPhysicalD p k θ W r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := rootAny_straightPhysical_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_straightPhysicalInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,rootAny_straightPhysicalGlobalPhysicalVertex,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    by_cases h : IsEdge H (straightPhysicalVertex a b u) (straightPhysicalVertex a b v) <;>
      simp [physicalShift,physicalAdj,rootAny_straightPhysicalGlobalPhysicalVertex,Matrix.one_apply,h]


theorem rootAny_loadedStraightPhysicalGlobalSchur_sum {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    rootAny_straightPhysicalGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_loadedStraightPhysicalD p i θ W r t))⁻¹*rootAny_straightPhysicalGlobalB p θ t =
      -((∑ i : Fin 6,straightPhysicalLiftSector i (rootAny_loadedStraightPhysicalS p i θ W r t)) : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ) := by
  classical
  have hD (i : Fin 6) : IsUnit (rootAny_loadedStraightPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_straightPhysicalGlobalC_colBlock p i θ hθ t,rootAny_straightPhysicalGlobalB_rowBlock p i θ t,straightPhysicalExtend_sector_mul]
  rw [←straightPhysicalLiftSector_neg,rootAny_loadedStraightPhysicalS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem rootAny_loaded_straightPhysical_full_det_factorization {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u)
    (hc : ∀ k,unloadedAt W r (straightPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (straightPhysicalPort a b k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det =
      (∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i θ W r t).det)*
        (straightPhysicalLoadRetained H a b θ t (fun i=>rootAny_loadedStraightPhysicalS p i θ W r t)).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).submatrix
      (rootAny_straightPhysicalGlobalEquiv p) (rootAny_straightPhysicalGlobalEquiv p)=loadedShift H θ W r (rootAny_straightPhysicalGlobalPhysicalVertex p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (rootAny_straightPhysicalGlobalEquiv p u).val=rootAny_straightPhysicalGlobalPhysicalVertex p u := rfl
    have hh' : (rootAny_straightPhysicalGlobalEquiv p v).val=rootAny_straightPhysicalGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(rootAny_straightPhysicalGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (rootAny_straightPhysicalGlobalEquiv p),hg',
    rootAny_loadedStraightPhysicalGlobal_fromBlocks p θ hθ W r hc hport t]
  have hD (i : Fin 6) : IsUnit (rootAny_loadedStraightPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),det_dependent_block_diagonal,
    rootAny_loadedStraightPhysicalGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,straightPhysicalLoadRetained]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidFourAdjacent
open scoped Matrix ComplexOrder BigOperators
/-- The only remaining scalar hypothesis is the original ten-vertex
determinant under the exact normalized physical cone and its two genuine
PSD polynomial substitutions. -/
def straightPhysicalScalarAlignClaim : Prop :=
  ∀ (d : StraightScalarData) (φ : Fin 6→ℝ),
    d.v 1*d.v 2=d.v 15+(d.v 3)^2 →
    d.v 12*d.v 13=d.v 16+(d.v 14)^2 →
    (straightPhysicalUngaugedMatrix d.v φ).det.re≤(straightPhysicalUngaugedMatrix d.v 0).det.re

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Eliminate an arbitrary finite genuine complement of two retained
vertices. Unlike the same-colour star special case, the original
retained block may contain mixed colours and angular retained edges. -/
def anyRetainedOutsideA {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inl j)) (fun j=>e (.inl j))
def anyRetainedOutsideB {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inl j)) (fun j=>e (.inr j))
def anyRetainedOutsideC {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inr j)) (fun j=>e (.inl j))
def anyRetainedOutsideD {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inr j)) (fun j=>e (.inr j))

noncomputable def anyRetainedOutsideLoad {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  anyRetainedOutsideA e O-1-anyRetainedOutsideB e O*(anyRetainedOutsideD e O)⁻¹*anyRetainedOutsideC e O

def anyRetainedLift {ι κ : Type*} (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  (Matrix.fromBlocks T (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) (0 : Matrix κ κ ℂ)).submatrix e.symm e.symm

lemma anyRetained_outside_reindex {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :
    O.submatrix e e=Matrix.fromBlocks (anyRetainedOutsideA e O) (anyRetainedOutsideB e O)
      (anyRetainedOutsideC e O) (anyRetainedOutsideD e O) := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> rfl

lemma anyRetained_lift_reindex {ι κ : Type*} (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (anyRetainedLift e T).submatrix e e=
      Matrix.fromBlocks T (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) (0 : Matrix κ κ ℂ) := by
  ext j k
  simp [anyRetainedLift,Matrix.submatrix_apply]

theorem anyRetained_outside_det_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ)
    (hd : IsUnit (anyRetainedOutsideD e O).det) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+anyRetainedLift e T).det=
      (anyRetainedOutsideD e O).det*(1+T+anyRetainedOutsideLoad e O).det := by
  letI : Invertible (anyRetainedOutsideD e O) := Matrix.invertibleOfIsUnitDet _ hd
  rw [←Matrix.det_submatrix_equiv_self e]
  have he : (O+anyRetainedLift e T).submatrix e e=
      O.submatrix e e+(anyRetainedLift e T).submatrix e e := by rfl
  rw [he,anyRetained_outside_reindex,anyRetained_lift_reindex,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  congr 2
  unfold anyRetainedOutsideLoad
  abel

theorem anyRetained_outsideD_det_positive {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (O : Matrix ι ι ℂ) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if c j=c k then O j k else -O j k) :
    0<(anyRetainedOutsideD e O).det := by
  let f : κ→ι := fun j=>e (.inr j)
  let D := O.submatrix f f
  have H := ((Matrix.PosDef.one : (1:Matrix ι ι ℂ).PosDef).add_posSemidef
    Matrix.PosSemidef.one).add_posSemidef hacc
  rw [add_comm (1+1) _,sub_add_cancel] at H
  have hf : Function.Injective f := fun j k h=>Sum.inr.inj (e.injective h)
  have H' := H.submatrix (e:=f) hf
  have he : (O+Oᴴ).submatrix f f=D+Dᴴ := by ext j k;rfl
  rw [he] at H'
  exact accretive_colour_det_positive D (c ∘ f) H' (fun j k=>hcol (f j) (f k))

/-- The actual complementary Schur load retains its accretive Hermitian
part and bipartite signature, even if the complement has arbitrary
finite size, phases, and mixed original colours. -/
theorem anyRetained_outside_load_signature {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (O : Matrix ι ι ℂ) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if c j=c k then O j k else -O j k) :
    let T := anyRetainedOutsideLoad e O
    (T+Tᴴ).PosSemidef ∧
      ∀ j k : Fin 2, star (T k j)=
        if c (e (.inl j))=c (e (.inl k)) then T j k else -T j k := by
  classical
  let A := anyRetainedOutsideA e O
  let B := anyRetainedOutsideB e O
  let C := anyRetainedOutsideC e O
  let D := anyRetainedOutsideD e O
  let M := Matrix.fromBlocks A B C D
  let N := Matrix.fromBlocks (A-1) B C D
  let F : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ :=
    Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1
  have he : (O+Oᴴ-(1+1)).submatrix e e=M+Mᴴ-(1+1) := by
    have H := anyRetained_outside_reindex e O
    change O.submatrix e e=M at H
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,e.injective.eq_iff]
    rw [←show M j k=O (e j) (e k) from congrFun (congrFun H.symm j) k,
      ←show M k j=O (e k) (e j) from congrFun (congrFun H.symm k) j]
  have hM : (M+Mᴴ-(1+1)).PosSemidef := by
    have H := hacc.submatrix e
    rwa [he] at H
  have hF : F.PosSemidef := by
    let L : (Fin 2⊕κ)→ℂ := Sum.elim (fun _=>0) (fun _=>1)
    have hL : F=Matrix.diagonal L := by
      ext j k
      rcases j with j|j <;> rcases k with k|k <;> simp [F,L,Matrix.diagonal_apply,Matrix.one_apply]
    rw [hL]
    exact Matrix.PosSemidef.diagonal (fun j=>by rcases j with j|j <;> simp [L])
  have hN : (N+Nᴴ).PosSemidef := by
    have H := hM.add (hF.add hF)
    have heN : M+Mᴴ-(1+1)+(F+F)=N+Nᴴ := by
      ext j k
      rcases j with j|j <;> rcases k with k|k
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
    rwa [heN] at H
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt (anyRetained_outsideD_det_positive e c O hacc hcol))
  let T := anyRetainedOutsideLoad e O
  have hT : (T+Tᴴ).PosSemidef :=
    accretive_schur_hermitianPart (A-1) B C D hD hN
  let cm : Fin 2→Bool := fun j=>c (e (.inl j))
  let cn : κ→Bool := fun j=>c (e (.inr j))
  have ha (j k : Fin 2) :
      star ((A-1) k j)=if cm j=cm k then (A-1) j k else -(A-1) j k := by
    have H := hcol (e (.inl j)) (e (.inl k))
    change star (A k j)=if cm j=cm k then A j k else -A j k at H
    by_cases h : j=k
    · subst k
      simp only [if_pos rfl] at H ⊢
      simp [Matrix.sub_apply,Matrix.one_apply,H,star_sub]
    · have h' : k≠j := Ne.symm h
      simp only [Matrix.sub_apply,Matrix.one_apply_ne h,Matrix.one_apply_ne h',sub_zero]
      exact H
  have hb (j : κ) (k : Fin 2) :
      star (B k j)=if cn j=cm k then C j k else -C j k :=
    hcol (e (.inr j)) (e (.inl k))
  have hc (j : Fin 2) (k : κ) :
      star (C k j)=if cm j=cn k then B j k else -B j k :=
    hcol (e (.inl j)) (e (.inr k))
  have hd (j k : κ) :
      star (D k j)=if cn j=cn k then D j k else -D j k :=
    hcol (e (.inr j)) (e (.inr k))
  have hform : Tᴴ=colourSignature cm*T*colourSignature cm :=
    schur_colour_signature (A-1) B C D cm cn hD
      (colour_signature_adjoint_rect cm cm _ _ ha)
      (colour_signature_adjoint_rect cn cm C B hb)
      (colour_signature_adjoint_rect cm cn B C hc)
      (colour_signature_adjoint_rect cn cn D D hd)
  refine ⟨hT,fun j k=>?_⟩
  change Tᴴ j k=_
  rw [hform,colour_signature_rect]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Precisely the accretive and bipartite signature assumptions
preserved by eliminating arbitrary original retained complements. -/
def AnyPhysicalLoadValid (c : Fin 2→Bool) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (S+Sᴴ).PosSemidef ∧
    ∀ j k : Fin 2, star (S k j)=if c j=c k then S j k else -S j k

theorem anyPhysicalLoad_same_psd (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (hc : c 0=c 1) : T.PosSemidef := by
  have hHerm : T.IsHermitian := by
    ext j k
    have hh : c j=c k := by fin_cases j <;> fin_cases k <;> simp_all
    exact (hT.2 j k).trans (if_pos hh)
  have H := hT.1
  rw [hHerm.eq] at H
  have H' := H.smul (show 0≤(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (T+T)=T := by
    ext j k
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  rwa [he] at H'

theorem anyPhysicalLoad_diagonal_nonneg (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (j : Fin 2) : 0≤T j j := by
  have H := hT.1.diag_nonneg (i:=j)
  have hh := hT.2 j j
  rw [if_pos rfl] at hh
  change 0 ≤ T j j+star (T j j) at H
  rw [hh] at H
  have Hre := (RCLike.nonneg_iff.mp H).1
  have Him := (RCLike.nonneg_iff.mp H).2
  change 0 ≤ (T j j+T j j).re at Hre
  change (T j j+T j j).im=0 at Him
  rw [Complex.add_re] at Hre
  rw [Complex.add_im] at Him
  apply RCLike.nonneg_iff.mpr
  constructor
  · change 0≤(T j j).re
    linarith only [Hre]
  · change (T j j).im=0
    linarith only [Him]

theorem anyPhysicalLoad_cross_skew (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (hc : c 0≠c 1) :
    (∀ j,0≤T j j) ∧ star (T 1 0)= -T 0 1 :=
  ⟨anyPhysicalLoad_diagonal_nonneg c T hT,(hT.2 0 1).trans (if_neg hc)⟩

lemma anyRetainedPhysicalShift_hermitianPart {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) :
    physicalShift H θ f t+(physicalShift H θ f t)ᴴ=(1+1 : Matrix ι ι ℂ) := by
  have hh := physicalAdj_hermitian H θ hθ f
  have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
    simp [Complex.star_def,Complex.conj_I]
  unfold physicalShift
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hh.eq,hI,neg_smul]
  simp only [Matrix.conjTranspose_one]
  abel

lemma anyRetainedPhysicalShift_colour {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (j k : ι) :
    star (physicalShift H θ f t k j)=if (f j).2.2=(f k).2.2
      then physicalShift H θ f t j k else -physicalShift H θ f t j k := by
  have h := (physicalAdj_hermitian H θ hθ f).apply j k
  by_cases hc : (f j).2.2=(f k).2.2
  · rw [if_pos hc]
    simp [physicalShift,physicalAdj_same_color H θ f _ _ hc,
      physicalAdj_same_color H θ f _ _ hc.symm,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,eq_comm]
  · rw [if_neg hc]
    have hn : j≠k := fun e=>hc (congrArg (fun x=>(f x).2.2) e)
    simp [physicalShift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hn,Ne.symm hn,
      star_add,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,h] <;> ring

noncomputable def anyRetainedSelector {ι κ : Type*} (e : Fin 2⊕κ≃ι) : Matrix (Fin 2) ι ℂ := by
  classical
  exact fun i j=>if e.symm j=Sum.inl i then 1 else 0

lemma anyRetained_lift_gram {ι κ : Type*}
    (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift e T=(anyRetainedSelector e)ᴴ*T*(anyRetainedSelector e) := by
  classical
  ext i j
  have hF (i : ι) (k : Fin 2) :
      (anyRetainedSelector e)ᴴ i k=(if e.symm i=Sum.inl k then 1 else 0) := by
    change star (if e.symm i=Sum.inl k then (1:ℂ) else 0)=_
    split_ifs <;> simp
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hF,anyRetainedLift,Matrix.submatrix_apply]
  cases hi : e.symm i with
  | inl a =>
    cases hj : e.symm j with
    | inl b => fin_cases a <;> fin_cases b <;> simp [anyRetainedSelector,hi,hj]
    | inr b => fin_cases a <;> simp [anyRetainedSelector,hi,hj]
  | inr a =>
    cases hj : e.symm j with
    | inl b => fin_cases b <;> simp [anyRetainedSelector,hi,hj]
    | inr b => simp [anyRetainedSelector,hi,hj]

lemma anyRetained_lift_hermitianPart {ι κ : Type*}
    (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift e T+(anyRetainedLift e T)ᴴ=anyRetainedLift e (T+Tᴴ) := by
  rw [anyRetained_lift_gram e T,anyRetained_lift_gram e (T+Tᴴ)]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

lemma anyRetained_lift_hermitianPart_psd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : (T+Tᴴ).PosSemidef) :
    (anyRetainedLift e T+(anyRetainedLift e T)ᴴ).PosSemidef := by
  rw [anyRetained_lift_hermitianPart,anyRetained_lift_gram]
  exact hT.conjTranspose_mul_mul_same (anyRetainedSelector e)

lemma anyRetained_lift_colour {ι κ : Type*} (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : ∀ j k : Fin 2,star (T k j)=if c (e (.inl j))=c (e (.inl k)) then T j k else -T j k)
    (j k : ι) :
    star (anyRetainedLift e T k j)=if c j=c k then anyRetainedLift e T j k else -anyRetainedLift e T j k := by
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨k,rfl⟩ := e.surjective k
  rcases j with j|j <;> rcases k with k|k
  · simpa [anyRetainedLift,Matrix.submatrix_apply] using hT j k
  · simp [anyRetainedLift,Matrix.submatrix_apply]
  · simp [anyRetainedLift,Matrix.submatrix_apply]
  · simp [anyRetainedLift,Matrix.submatrix_apply]

/-- Every intermediate substitution on genuine original sector endpoints
keeps the complete retained block accretive and colour-signed. No
same-colour assumption on the entire retained graph is made. -/
theorem anyRetainedPhysicalCore_valid {ι κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq κ]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (e : η→(Fin 2⊕κ≃ι))
    (S : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,AnyPhysicalLoadValid (fun j=>(f (e i (.inl j))).2.2) (S i)) :
    let O := physicalShift H θ f t+∑ i,anyRetainedLift (e i) (S i)
    (O+Oᴴ-(1+1)).PosSemidef ∧
      ∀ j k,star (O k j)=if (f j).2.2=(f k).2.2 then O j k else -O j k := by
  classical
  let L : η→Matrix ι ι ℂ := fun i=>anyRetainedLift (e i) (S i)
  have hSet (u : Finset η) : (∑ i∈u,(L i+(L i)ᴴ)).PosSemidef := by
    induction u using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
    | @insert i u hi ih =>
      rw [Finset.sum_insert hi]
      exact (anyRetained_lift_hermitianPart_psd (e i) (S i) (hS i).1).add ih
  have hL : (∑ i,(L i+(L i)ᴴ)).PosSemidef := hSet Finset.univ
  refine ⟨?_,?_⟩
  · have he : (physicalShift H θ f t+∑ i,L i)+(physicalShift H θ f t+∑ i,L i)ᴴ-(1+1)=
        ∑ i,(L i+(L i)ᴴ) := by
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sum,Finset.sum_add_distrib]
      have h := anyRetainedPhysicalShift_hermitianPart H θ hθ f t
      calc
        _ = (physicalShift H θ f t+(physicalShift H θ f t)ᴴ)-(1+1)+(∑ i,L i)+(∑ i,(L i)ᴴ) := by abel
        _ = _ := by rw [h]; abel
    change ((physicalShift H θ f t+∑ i,L i)+(physicalShift H θ f t+∑ i,L i)ᴴ-(1+1)).PosSemidef
    rwa [he]
  · intro j k
    change star ((physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) k j)=
      if (f j).2.2=(f k).2.2 then (physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) j k
      else -(physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) j k
    have hC := anyRetainedPhysicalShift_colour H θ hθ f t j k
    have hT (i : η) : star (L i k j)=if (f j).2.2=(f k).2.2 then L i j k else -L i j k :=
      anyRetained_lift_colour (e i) (fun u=>(f u).2.2) (S i) (hS i).2 j k
    simp only [Matrix.add_apply,Matrix.sum_apply,star_add,star_sum,hC,hT]
    split_ifs
    · rfl
    · rw [Finset.sum_neg_distrib]
      ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- An actual four-edge path with three internal centers and two
terminal vertices of the same colour. Independent nonnegative endpoint
amplitudes and a phase on the first bond are retained. -/
noncomputable def tripleChainB (x y φ : ℝ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![Complex.I*(x:ℂ)*phase φ,0,0;0,0,Complex.I*(y:ℂ)]

noncomputable def tripleChainC (x y φ : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![Complex.I*(x:ℂ)*phase (-φ),0;0,0;0,Complex.I*(y:ℂ)]

noncomputable def tripleChainOutside (q x y φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(tripleChainB x y φ*(centerTripleMatrix q)⁻¹*tripleChainC x y φ)

noncomputable def chainDiag (q : ℝ) : ℝ := (1+q^2)/(1+2*q^2)
noncomputable def chainCross (q : ℝ) : ℝ := q^2/(1+2*q^2)

theorem tripleChainOutside_eq (q x y φ : ℝ) :
    tripleChainOutside q x y φ =
      !![((chainDiag q*x^2:ℝ):ℂ),-((chainCross q*x*y:ℝ):ℂ)*phase φ;
          -((chainCross q*x*y:ℝ):ℂ)*phase (-φ),((chainDiag q*y^2:ℝ):ℂ)] := by
  unfold tripleChainOutside
  rw [centerTriple_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripleChainB,tripleChainC,centerTripleInverse,chainDiag,chainCross,
      Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,Fin.sum_univ_two,Fin.sum_univ_three] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> try ring
  calc
    _=(((x:ℂ)^2*(q:ℂ)^2*(1+(q:ℂ)^2*2)⁻¹)+
        (x:ℂ)^2*(1+(q:ℂ)^2*2)⁻¹)*(phase φ*phase (-φ)) := by ring
    _=_ := by rw [phase_unit,mul_one]

/-- Every strictly positive real symmetric two-port magnitude with
c²<ab admits an exact four-edge Schur realization. The internal path
weights may grow in the positive-semidefinite boundary limit. -/
theorem tripleChain_realize_magnitudes (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hdet : c^2 < a*b) :
    ∃ q x y : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      chainDiag q*x^2=a ∧ chainDiag q*y^2=b ∧ chainCross q*x*y=c := by
  let R := Real.sqrt a*Real.sqrt b
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have hR2 : R^2=a*b := by
    unfold R
    rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  have hcR : c<R := by nlinarith only [hdet,hR2,hc,hR]
  let r := c/R
  have hr0 : 0 ≤ r := div_nonneg hc hR.le
  have hr1 : r<1 := (div_lt_one hR).mpr hcR
  let q := Real.sqrt (r/(1-r))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2=r/(1-r) := Real.sq_sqrt (div_nonneg hr0 (by linarith))
  have hqr : q^2=r*(1+q^2) := by
    rw [hq2]
    field_simp [show 1-r ≠ 0 by linarith] <;> ring
  have hd : 0 < chainDiag q := by unfold chainDiag;positivity
  have hk : chainCross q=r*chainDiag q := by
    unfold chainCross chainDiag
    calc
      _=r*(1+q^2)/(1+2*q^2) := congrArg (fun z : ℝ=>z/(1+2*q^2)) hqr
      _=_ := by ring
  let x := Real.sqrt (a/chainDiag q)
  let y := Real.sqrt (b/chainDiag q)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x^2=a/chainDiag q := Real.sq_sqrt (div_nonneg ha.le hd.le)
  have hy2 : y^2=b/chainDiag q := Real.sq_sqrt (div_nonneg hb.le hd.le)
  have hxa : chainDiag q*x^2=a := by rw [hx2];field_simp [hd.ne'] <;> ring
  have hyb : chainDiag q*y^2=b := by rw [hy2];field_simp [hd.ne'] <;> ring
  have hprod2 : (chainDiag q*x*y)^2=R^2 := by
    calc
      _=(chainDiag q*x^2)*(chainDiag q*y^2) := by ring
      _=_ := by rw [hxa,hyb,hR2]
  have hprod : chainDiag q*x*y=R := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hprod2) with H|H
    · exact H
    · have hpos : 0 ≤ chainDiag q*x*y := by positivity
      linarith
  refine ⟨q,x,y,hq,hx,hy,hxa,hyb,?_⟩
  rw [hk]
  calc
    _=r*(chainDiag q*x*y) := by ring
    _=c := by rw [hprod];unfold r;field_simp [hR.ne']

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- The diagonal and off-diagonal modulus of an arbitrary same-colour
PSD load, with its zero-phase four-edge-path coupling negative real. -/
noncomputable def alignedNegativePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-(‖T 0 1‖:ℂ);-(‖T 0 1‖:ℂ),T 1 1]

/-- The actual strictly regularized PSD diagonals and exact modulus
allow a four-edge path at identical weights, independent of phase. -/
theorem arbitrary_negative_same_load_magnitude
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q x y : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      chainDiag q*x^2=(T 0 0).re+ε ∧
      chainDiag q*y^2=(T 1 1).re+ε ∧
      chainCross q*x*y=‖T 0 1‖ := by
  let a := (T 0 0).re+ε
  let b := (T 1 1).re+ε
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=0))
  have h11 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=1))
  have h0 : 0 ≤ (T 0 0).re := (RCLike.nonneg_iff.mp (hT.diag_nonneg (i:=0))).1
  have h1 : 0 ≤ (T 1 1).re := (RCLike.nonneg_iff.mp (hT.diag_nonneg (i:=1))).1
  have ha : 0 < a := by unfold a;linarith
  have hb : 0 < b := by unfold b;linarith
  have hdet : c^2 ≤ (T 0 0).re*(T 1 1).re := by
    have H := (RCLike.nonneg_iff.mp hT.det_nonneg).1
    change 0 ≤ T.det.re at H
    rw [psd_two_det_re _ hT] at H
    exact sub_nonneg.mp H
  have hstrict : c^2 < a*b := by
    unfold a b
    nlinarith only [hdet,mul_nonneg h0 hε.le,mul_nonneg h1 hε.le,mul_pos hε hε]
  exact tripleChain_realize_magnitudes a b c ha hb hc hstrict

end Astra2.BenzenoidThreeAdjacent
end

section
namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Every PSD same-colour exterior load, including the rank-one boundary,
is approximable by the actual four-edge path with arbitrarily small
positive diagonal mass surplus. The identical weights at zero phase
realize the negative-real aligned exterior load. -/
theorem arbitrary_negative_same_load_phase_realization
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q x y φ : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      tripleChainOutside q x y φ=T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      tripleChainOutside q x y 0=alignedNegativePort T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let a := (T 0 0).re+ε
  let b := (T 1 1).re+ε
  let c := ‖T 0 1‖
  have h00 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=0))
  have h11 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=1))
  obtain ⟨q,x,y,hq,hx,hy,hxa,hyb,hxy⟩ :=
    arbitrary_negative_same_load_magnitude T hT ε hε
  obtain ⟨φ,hφ⟩ := same_phase_exists (T 0 1)
  have hφ' : T 0 1= -(c:ℂ)*phase φ := hφ
  have h10 : T 1 0=star (T 0 1) := (hT.isHermitian.apply 1 0).symm
  have h10' : T 1 0= -(c:ℂ)*phase (-φ) := by
    calc
      _=star (T 0 1) := h10
      _=star (-(c:ℂ)*phase φ) := congrArg star hφ'
      _=_ := by rw [star_mul,star_neg,phase_star];simp only [Complex.star_def,Complex.conj_ofReal];ring
  have ha : ((T 0 0).re+ε:ℝ) = a := rfl
  have hb : ((T 1 1).re+ε:ℝ) = b := rfl
  have ha' : (a:ℂ)=T 0 0+(ε:ℂ) := by
    change (((T 0 0).re+ε:ℝ):ℂ)=T 0 0+(ε:ℂ)
    rw [Complex.ofReal_add,←h00]
  have hb' : (b:ℂ)=T 1 1+(ε:ℂ) := by
    change (((T 1 1).re+ε:ℝ):ℂ)=T 1 1+(ε:ℂ)
    rw [Complex.ofReal_add,←h11]
  refine ⟨q,x,y,φ,hq,hx,hy,?_,?_⟩
  · rw [tripleChainOutside_eq,hxa,hyb,hxy,ha,hb]
    ext i j
    fin_cases i <;> fin_cases j
    · change (a:ℂ)=T 0 0+(ε:ℂ)*1
      rw [mul_one,ha']
    · change -(c:ℂ)*phase φ=T 0 1+(ε:ℂ)*0
      rw [mul_zero,add_zero,←hφ']
    · change -(c:ℂ)*phase (-φ)=T 1 0+(ε:ℂ)*0
      rw [mul_zero,add_zero,←h10']
    · change (b:ℂ)=T 1 1+(ε:ℂ)*1
      rw [mul_one,hb']
  · rw [tripleChainOutside_eq,hxa,hyb,hxy,ha,hb,neg_zero,phase_zero]
    ext i j
    fin_cases i <;> fin_cases j
    · change (a:ℂ)=T 0 0+(ε:ℂ)*1
      rw [mul_one,ha']
    · change -(c:ℂ)*1= -(c:ℂ)+(ε:ℂ)*0
      ring
    · change -(c:ℂ)*1= -(c:ℂ)+(ε:ℂ)*0
      ring
    · change (b:ℂ)=T 1 1+(ε:ℂ)*1
      rw [mul_one,hb']

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

theorem align_negative_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedNegativePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedNegativePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := same_phase_exists (T 0 1)
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedNegativePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedNegativePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(-(‖T 0 1‖:ℂ)) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((-(‖T 0 1‖:ℂ))*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(-(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_neg]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedNegativePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedNegativePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedNegativePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedNegativePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidThreeAdjacent
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

lemma anyPhysicalLoad_zero (c : Fin 2→Bool) : AnyPhysicalLoadValid c 0 := by
  constructor
  · simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
  · intro j k
    simp

lemma anyPhysicalLoad_of_same_psd (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hc : c 0=c 1) (hT : T.PosSemidef) : AnyPhysicalLoadValid c T := by
  constructor
  · rw [hT.isHermitian.eq]
    exact hT.add hT
  · intro j k
    have H : c j=c k := by fin_cases j <;> fin_cases k <;> simp_all
    rw [if_pos H]
    exact hT.isHermitian.apply j k

lemma anyPhysicalLoad_of_cross (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hc : c 0≠c 1) (hT : (∀ j,0≤T j j) ∧ star (T 1 0)= -T 0 1) :
    AnyPhysicalLoadValid c T := by
  have H : TripleLoadValid 3 T := by simpa [TripleLoadValid] using hT
  refine ⟨triple_load_hermitianPart_psd 3 T H,?_⟩
  have h01 : star (T 0 1)= -T 1 0 := by
    have hh := congrArg star hT.2
    have hh' : T 1 0= -star (T 0 1) := by simpa only [star_star,star_neg] using hh
    rw [hh',neg_neg]
  have hdiag (j : Fin 2) : star (T j j)=T j j := by
    rw [real_of_complex_nonneg _ (hT.1 j)]
    simp [Complex.star_def]
  intro j k
  fin_cases j <;> fin_cases k <;> simp_all [hdiag,hT.2,h01,Ne.symm hc]

noncomputable def anyRetainedAlignedOutside (k : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
  if k=3 then alignedNegativePort T else if k=1 then alignedSamePort T else alignedOppositePort T

/-- Two-terminal exterior rotation preserves the physical scalar
data and the correct actual colour signature. Kind 0 is an inactive
outside sector; its retained endpoints can still be opposite colours. -/
theorem anyRetained_load_alignment (c : Fin 2→Bool) (k : Fin 4)
    (hc : (c 0=c 1)↔k=1∨k=3) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : AnyPhysicalLoadValid c S) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid c R ∧
      dataOf d R=dataOf d S ∧ (1+S+anyRetainedAlignedOutside k T).det=(1+R+T).det := by
  by_cases hsame : c 0=c 1
  · have hT' := anyPhysicalLoad_same_psd c T hT hsame
    have hS' := anyPhysicalLoad_same_psd c S hS hsame
    by_cases h3 : k=3
    · obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_negative_port_similarity T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,anyPhysicalLoad_of_same_psd c _ hsame (hS'.conjTranspose_mul_mul_same Q),hdata _ _,?_⟩
      simpa [anyRetainedAlignedOutside,h3] using hdet S
    · have h1 : k=1 := by rcases hc.mp hsame with h|h;exact h;contradiction
      obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,anyPhysicalLoad_of_same_psd c _ hsame (hS'.conjTranspose_mul_mul_same Q),hdata _ _,?_⟩
      simpa [anyRetainedAlignedOutside,h3,h1] using hdet S
  · have h3 : k≠3 := fun e=>hsame (hc.mpr (Or.inr e))
    have h1 : k≠1 := fun e=>hsame (hc.mpr (Or.inl e))
    have hT' := anyPhysicalLoad_cross_skew c T hT hsame
    have hS' := anyPhysicalLoad_cross_skew c S hS hsame
    obtain ⟨Q,hq1,hq2,hTQ,hdata,hvalid,hdet⟩ := align_opposite_port_similarity T hT'.2
    exact ⟨Qᴴ*S*Q,anyPhysicalLoad_of_cross c _ hsame (hvalid S hS'),hdata _ _,
      by simpa [anyRetainedAlignedOutside,h3,h1] using hdet S⟩

noncomputable def anyRetainedLoadCore {ι κ η : Type*} [DecidableEq ι] [Fintype η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (S : η→Matrix (Fin 2) (Fin 2) ℂ) :=
  physicalShift H θ f t+∑ i,anyRetainedLift (e i) (S i)

noncomputable def anyRetainedLoadScore {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (d : η→ℝ) (S : η→Matrix (Fin 2) (Fin 2) ℂ) :=
  (∏ i,d i)*(anyRetainedLoadCore H θ f t e S).det.re

lemma anyRetained_lift_zero {ι κ : Type*} (e : Fin 2⊕κ≃ι) :
    anyRetainedLift e 0=0 := by
  ext j k
  unfold anyRetainedLift
  cases hj : e.symm j <;> cases hk : e.symm k <;> simp [Matrix.submatrix_apply,hj,hk]

lemma anyRetained_lift_update {ι κ η : Type*} [DecidableEq ι] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (S : η→Matrix (Fin 2) (Fin 2) ℂ) (i : η) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLoadCore H θ f t e (Function.update S i R)=
      anyRetainedLoadCore H θ f t e (Function.update S i 0)+anyRetainedLift (e i) R := by
  classical
  have hf (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ j,anyRetainedLift (e j) (Function.update S i X j)=
        (∑ j∈Finset.univ.erase i,anyRetainedLift (e j) (S j))+anyRetainedLift (e i) X := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  unfold anyRetainedLoadCore
  rw [hf R,hf 0,anyRetained_lift_zero]
  abel

/-- Replace one genuine physical outside sector without altering any
other sector or the original retained angular graph. -/
theorem anyRetained_replace_one {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (e : η→(Fin 2⊕κ≃ι)) (kind : η→Fin 4)
    (hk : ∀ i,(f (e i (.inl 0))).2.2=(f (e i (.inl 1))).2.2 ↔ kind i=1∨kind i=3)
    (i : η) (d d' : η→ℝ) (S S' : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (S j))
    (hS' : ∀ j,AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (S' j))
    (hd : ∀ j,0≤d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) R ∧
      dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      anyRetainedLoadScore H θ f t e d S≤
        anyRetainedLoadScore H θ f t e (Function.update d i (d' i)) (Function.update S i R) := by
  classical
  let O := anyRetainedLoadCore H θ f t e (Function.update S i 0)
  have hO (j : η) : AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (Function.update S i 0 j) := by
    by_cases h : j=i
    · subst j; simpa using anyPhysicalLoad_zero (fun k=>(f (e i (.inl k))).2.2)
    · simpa [Function.update,h] using hS j
  obtain ⟨hK,hcol⟩ := anyRetainedPhysicalCore_valid H θ hθ f t e (Function.update S i 0) hO
  have hdO : 0<(anyRetainedOutsideD (e i) O).det :=
    anyRetained_outsideD_det_positive (e i) (fun u=>(f u).2.2) O hK hcol
  have hD : IsUnit (anyRetainedOutsideD (e i) O).det := isUnit_iff_ne_zero.mpr (ne_of_gt hdO)
  let T := anyRetainedOutsideLoad (e i) O
  have hT : AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) T :=
    anyRetained_outside_load_signature (e i) (fun u=>(f u).2.2) O hK hcol
  obtain ⟨R,hR,hdata,hdet⟩ :=
    anyRetained_load_alignment (fun k=>(f (e i (.inl k))).2.2) (kind i) (hk i) T hT (d' i) (S' i) (hS' i)
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hsplit : anyRetainedLoadCore H θ f t e S=O+anyRetainedLift (e i) (S i) := by
    simpa [Function.update_eq_self,O] using anyRetained_lift_update H θ f t e S i (S i)
  have hsplit' : anyRetainedLoadCore H θ f t e Ss=O+anyRetainedLift (e i) R :=
    anyRetained_lift_update H θ f t e S i R
  let z := (anyRetainedOutsideD (e i) O).det
  have hz : 0 ≤ z.re := (RCLike.pos_iff.mp hdO).1.le
  have hzi : z.im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (anyRetainedLoadCore H θ f t e S).det.re=z.re*(1+S i+T).det.re := by
    rw [hsplit,anyRetained_outside_det_factor (e i) O hD]
    change (z*(1+S i+T).det).re=_
    simp [Complex.mul_re,hzi]
  have hf' : (anyRetainedLoadCore H θ f t e Ss).det.re=z.re*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re := by
    rw [hsplit',anyRetained_outside_det_factor (e i) O hD]
    change (z*(1+R+T).det).re=_
    rw [←hdet]
    simp [Complex.mul_re,hzi]
  have hprod (f : η→ℝ) (v : ℝ) :
      ∏ j,Function.update f i v j=(∏ j∈Finset.univ.erase i,f j)*v := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hpd : (∏ j,d j)=(∏ j∈Finset.univ.erase i,d j)*d i := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hpds : (∏ j,ds j)=(∏ j∈Finset.univ.erase i,d j)*d' i := hprod d _
  have hP : 0 ≤ ∏ j∈Finset.univ.erase i,d j := Finset.prod_nonneg (fun _ _=>hd _)
  refine ⟨R,hR,hdata,?_⟩
  change (∏ j,d j)*(anyRetainedLoadCore H θ f t e S).det.re ≤ (∏ j,ds j)*(anyRetainedLoadCore H θ f t e Ss).det.re
  rw [hpd,hpds,hf,hf']
  have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hz)
  calc
    _=((∏ j∈Finset.univ.erase i,d j)*z.re)*(d i*(1+S i+T).det.re) := by ring
    _ ≤ ((∏ j∈Finset.univ.erase i,d j)*z.re)*
        (d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) := H
    _=_ := by ring

/-- All actual sector substitutions preserve scalar data of the zero-phase
target, while each intermediate retained phase remains free. -/
theorem anyRetained_replace_all_rotated {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (ports : η→(Fin 2⊕κ≃ι)) (kind : η→Fin 4)
    (hkind : ∀ i,(f (ports i (.inl 0))).2.2=(f (ports i (.inl 1))).2.2 ↔ kind i=1∨kind i=3)
    (d d' : η→ℝ) (S S' : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (S j))
    (hS' : ∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (S' j))
    (hd : ∀ j,0≤d j) (hd' : ∀ j,0≤d' j)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),AnyPhysicalLoadValid (fun k=>(f (ports i (.inl k))).2.2) T→
      d i*(1+S i+T).det.re≤d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) :
    ∃ R : η→Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (R j)) ∧
      (∀ j,dataOf (d' j) (R j)=dataOf (d' j) (S' j)) ∧
      anyRetainedLoadScore H θ f t ports d S≤anyRetainedLoadScore H θ f t ports d' R := by
  classical
  have hex (J : Finset (η)) :
      ∃ (e : η→ℝ) (R : η → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j,0 ≤ e j) ∧ (∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (R j)) ∧
        (∀ j∈J,e j=d' j ∧ dataOf (e j) (R j)=dataOf (d' j) (S' j)) ∧
        (∀ j∉J,e j=d j ∧ R j=S j) ∧
        anyRetainedLoadScore H θ f t ports d S ≤ anyRetainedLoadScore H θ f t ports e R := by
    induction J using Finset.induction_on with
    | empty => exact ⟨d,S,hd,hS,by simp,fun _ _=>⟨rfl,rfl⟩,le_rfl⟩
    | @insert k J hk ih =>
      obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := ih
      have hm (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (fun l=>(f (ports k (.inl l))).2.2) T) :
          e k*(1+R k+T).det.re ≤ d' k*(1+S' k+anyRetainedAlignedOutside (kind k) T).det.re := by
        obtain ⟨hed,hRs⟩ := hnot k hk
        rw [hed,hRs]
        exact hmid k T hT
      obtain ⟨A,hA,hdata,hcomp⟩ :=
        anyRetained_replace_one H θ hθ f t ports kind hkind k e d' R S' hR hS' he hm
      let e' := Function.update e k (d' k)
      let R' := Function.update R k A
      refine ⟨e',R',?_,?_,?_,?_,hscore.trans hcomp⟩
      · intro j
        by_cases h : j=k
        · subst j;simpa [e'] using hd' k
        · simpa [e',Function.update,h] using he j
      · intro j
        by_cases h : j=k
        · subst j;simpa [R'] using hA
        · simpa [R',Function.update,h] using hR j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact ⟨by simp [e'],by simpa [e',R'] using hdata⟩
        · have h : j≠k := fun hh=>hk (hh ▸ hj)
          simpa [e',R',Function.update,h] using hJ j hj
      · intro j hj
        have h : j≠k := fun hh=>hj (Finset.mem_insert.mpr (Or.inl hh))
        have hn : j∉J := fun hmem=>hj (Finset.mem_insert_of_mem hmem)
        simpa [e',R',Function.update,h] using hnot j hn
  obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := hex Finset.univ
  have hed : e=d' := funext (fun j=>(hJ j (Finset.mem_univ _)).1)
  have hdata (i : η) : dataOf (e i) (R i)=dataOf (d' i) (S' i) :=
    (hJ i (Finset.mem_univ _)).2
  subst e
  exact ⟨R,hR,hdata,hscore⟩
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Each pair of actual sector ports is first; the other four ports
and all four original centers form its eight-vertex complement. -/
def straightPhysicalRetainedOutsideOrder (i : Fin 6) : Fin 8 → Fin 6⊕Fin 4 :=
  ![![.inl 1,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 2,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 2,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 3,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 2,.inl 4,.inr 0,.inr 1,.inr 2,.inr 3]] i

def straightPhysicalSectorRetainedMap (i : Fin 6) : Fin 2⊕Fin 8 → Fin 6⊕Fin 4 :=
  Sum.elim (fun j=>.inl (straightPhysicalEnds i j)) (straightPhysicalRetainedOutsideOrder i)

lemma straightPhysicalSectorRetainedMap_bijective (i : Fin 6) :
    Function.Bijective (straightPhysicalSectorRetainedMap i) := by
  fin_cases i <;> decide +kernel

noncomputable def straightPhysicalSectorRetainedEquiv (i : Fin 6) : Fin 2⊕Fin 8 ≃ Fin 6⊕Fin 4 :=
  Equiv.ofBijective _ (straightPhysicalSectorRetainedMap_bijective i)

lemma straightPhysicalSectorRetainedEquiv_left (i : Fin 6) (j : Fin 2) :
    straightPhysicalSectorRetainedEquiv i (.inl j)=Sum.inl (straightPhysicalEnds i j) := rfl

lemma straightPhysicalSectorRetainedEquiv_right_ne (i : Fin 6) (k : Fin 8) (j : Fin 2) :
    straightPhysicalSectorRetainedEquiv i (.inr k)≠Sum.inl (straightPhysicalEnds i j) := by
  intro h
  have E := (straightPhysicalSectorRetainedEquiv i).injective
    (h.trans (straightPhysicalSectorRetainedEquiv_left i j).symm)
  cases E

lemma straightPhysicalLiftSector_left_left (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (j k : Fin 2) :
    straightPhysicalLiftSector i T
      (straightPhysicalSectorRetainedEquiv i (.inl j))
      (straightPhysicalSectorRetainedEquiv i (.inl k))=T j k := by
  have hn : straightPhysicalEnds i 1≠straightPhysicalEnds i 0 := by
    intro h
    exact (by decide : (1 : Fin 2)≠0) (straightPhysicalEnds_injective i h)
  rw [straightPhysicalSectorRetainedEquiv_left,straightPhysicalSectorRetainedEquiv_left]
  fin_cases j <;> fin_cases k <;>
    simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,hn,Ne.symm hn]

lemma straightPhysicalLiftSector_right_row (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 8) (v : Fin 6⊕Fin 4) :
    straightPhysicalLiftSector i T (straightPhysicalSectorRetainedEquiv i (.inr k)) v=0 := by
  rcases h : straightPhysicalSectorRetainedEquiv i (.inr k) with u|u
  · have hn0 : u≠straightPhysicalEnds i 0 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : u≠straightPhysicalEnds i 1 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases v with v|v <;> simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,hn0,hn1]
  · rcases v with v|v <;> simp [straightPhysicalLiftSector]

lemma straightPhysicalLiftSector_right_col (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 8) (u : Fin 6⊕Fin 4) :
    straightPhysicalLiftSector i T u (straightPhysicalSectorRetainedEquiv i (.inr k))=0 := by
  rcases h : straightPhysicalSectorRetainedEquiv i (.inr k) with v|v
  · have hn0 : v≠straightPhysicalEnds i 0 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : v≠straightPhysicalEnds i 1 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases u with u|u <;> simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,hn0,hn1]
  · rcases u with u|u <;> simp [straightPhysicalLiftSector]

theorem straightPhysicalLiftSector_generic (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift (straightPhysicalSectorRetainedEquiv i) T=straightPhysicalLiftSector i T := by
  ext u v
  obtain ⟨j,rfl⟩:=(straightPhysicalSectorRetainedEquiv i).surjective u
  obtain ⟨k,rfl⟩:=(straightPhysicalSectorRetainedEquiv i).surjective v
  rcases j with j|j <;> rcases k with k|k <;>
    simp [anyRetainedLift,Matrix.submatrix_apply,straightPhysicalLiftSector_left_left,
      straightPhysicalLiftSector_right_row,straightPhysicalLiftSector_right_col]

theorem straightPhysicalSectorRetained_colour (a b : ℤ) (i : Fin 6) :
    (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl 0))).2.2=
    (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl 1))).2.2 ↔
      straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 := by
  rw [straightPhysicalSectorRetainedEquiv_left,straightPhysicalSectorRetainedEquiv_left]
  fin_cases i <;> simp [straightPhysicalVertex,straightPhysicalPort,straightPhysicalEnds,straightPhysicalSectorKind]

lemma straightPhysicalLoadRetained_generic (H : Finset Cell) (a b : ℤ)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLoadCore H θ (straightPhysicalVertex a b) t straightPhysicalSectorRetainedEquiv S=
      straightPhysicalLoadRetained H a b θ t S := by
  simp [anyRetainedLoadCore,straightPhysicalLoadRetained,straightPhysicalLiftSector_generic]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the corrected bent
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
five actual two-port contractions lower-bound both diagonal loads. -/
structure BentCorrectedScalarData where
  v : Fin 18 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs4 : v 12≤1/2
  hs5 : v 15≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h1a : (v 6)^2≤v 4
  h1b : (v 6)^2≤v 5
  h2a : (v 9)^2≤v 7
  h2b : (v 9)^2≤v 8
  h4a : (v 12)^2≤v 10
  h4b : (v 12)^2≤v 11
  h5a : (v 15)^2≤v 13
  h5b : (v 15)^2≤v 14

noncomputable def bentCorrectedProd (v : Fin 18 → ℝ) : List (Fin 18) → ℝ
  | [] => 1
  | i::l => v i*bentCorrectedProd v l

lemma bentCorrectedProd_nonneg (d : BentCorrectedScalarData) (l : List (Fin 18)) : 0≤bentCorrectedProd d.v l := by
  induction l with
  | nil => simp [bentCorrectedProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def bentCorrectedCap (d : BentCorrectedScalarData) (i : Fin 18) : ℝ :=
  if i=12 ∨ i=15 then 1/2 else if i=0 then d.v i else 1

lemma bentCorrectedCap_bound (d : BentCorrectedScalarData) (i : Fin 18) : d.v i≤bentCorrectedCap d i := by
  by_cases h : i=12 ∨ i=15
  · rw [bentCorrectedCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs4
    · exact d.hs5
  · rw [bentCorrectedCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma bentCorrectedCap_nonneg (d : BentCorrectedScalarData) (i : Fin 18) : 0≤bentCorrectedCap d i :=
  (d.nonneg i).trans (bentCorrectedCap_bound d i)

lemma bentCorrectedProd_cap (d : BentCorrectedScalarData) (l : List (Fin 18)) :
    bentCorrectedProd d.v l≤bentCorrectedProd (bentCorrectedCap d) l := by
  induction l with
  | nil => simp [bentCorrectedProd]
  | cons i l ih =>
    exact mul_le_mul (bentCorrectedCap_bound d i) ih (bentCorrectedProd_nonneg d l) (bentCorrectedCap_nonneg d i)

lemma bentCorrectedProduct_drop (d : BentCorrectedScalarData) (l q e : List (Fin 18)) (c : ℝ)
    (h : bentCorrectedProd d.v l=bentCorrectedProd d.v q*bentCorrectedProd d.v e)
    (hc : bentCorrectedProd (bentCorrectedCap d) e≤c) :
    bentCorrectedProd d.v l≤c*bentCorrectedProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((bentCorrectedProd_cap d e).trans hc) (bentCorrectedProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma bentCorrectedProduct_lower_replace (d : BentCorrectedScalarData) (l k c : List (Fin 18))
    (a m : Fin 18) (h : (d.v m)^2≤d.v a)
    (hl : bentCorrectedProd d.v l=d.v a*bentCorrectedProd d.v c)
    (hk : bentCorrectedProd d.v k=(d.v m)^2*bentCorrectedProd d.v c) :
    bentCorrectedProd d.v k≤bentCorrectedProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (bentCorrectedProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the corrected bent-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem bentCorrectedAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- All genuinely physically realized exterior entries are at most
the coupling scale X=t², and each two-port modulus squared is bounded
by X times the corresponding diagonal. -/
def PathPortBounds (X : ℝ) (s : SectorData) : Prop :=
  0≤ s.α ∧ s.α≤X ∧ 0≤ s.β ∧ s.β≤X ∧ 0≤ s.b ∧ s.b≤X ∧
    s.b^2≤X*s.α ∧ s.b^2≤X*s.β

lemma pathPortBounds_of_same (X : ℝ) (s : SectorData) (h : s.Valid X)
    (hX : 0≤X) (ha : s.α≤X) (hb : s.β≤X) : PathPortBounds X s := by
  refine ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,?_,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  linarith only [h.2.2.2.2.1,hX]

lemma pathPortBounds_of_cross (X : ℝ) (s : SectorData) (h : CrossValid X s)
    (ha : s.α≤X) (hb : s.β≤X) (he : s.b≤X) : PathPortBounds X s :=
  ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,he,h.2.2.2.2.1,h.2.2.2.2.2⟩

lemma pathPortBounds_of_coincident (X : ℝ) (s : SectorData)
    (ha : s.α=s.b) (hb : s.β=s.b) (hn : 0≤ s.b) (he : s.b≤X) : PathPortBounds X s := by
  have H := mul_le_mul_of_nonneg_right he hn
  refine ⟨by simpa [ha] using hn,by simpa [ha] using he,
    by simpa [hb] using hn,by simpa [hb] using he,hn,he,?_,?_⟩
  · rw [ha];nlinarith only [H]
  · rw [hb];nlinarith only [H]

lemma path_normalize_square_le (X a b : ℝ) (hX : 0<X) (h : b^2≤X*a) :
    (b/X)^2≤a/X := by
  calc
    _=b^2/X^2 := by rw [div_pow]
    _≤(X*a)/X^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _=a/X := by field_simp [hX.ne'] <;> ring

lemma path_normalize_gap_nonneg (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : s.b^2≤ s.α*s.β) : 0≤(s.α/X)*(s.β/X)-(s.b/X)^2 := by
  rw [div_mul_div_comm,div_pow,pow_two X]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right h (mul_nonneg hX.le hX.le))

lemma path_normalize_gap_le_one (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : PathPortBounds X s) : (s.α/X)*(s.β/X)-(s.b/X)^2≤1 := by
  have ha0 := div_nonneg h.1 hX.le
  have ha1 : s.α/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.1)
  have hb0 := div_nonneg h.2.2.1 hX.le
  have hb1 : s.β/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.2.2.1)
  have H := mul_le_mul ha1 hb1 hb0 zero_le_one
  nlinarith only [H,sq_nonneg (s.b/X)]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior

/-- Exact normalization of the real original physical sector data.
The PSD gaps belong only to the actual same-colour distinct endpoint
sectors; opposite-colour sectors need no false PSD assumption. -/
noncomputable def straightOfPhysicalSectors (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 0).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 0).b^2≤(s 0).α*(s 0).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) : StraightScalarData := by
  let X := t^2
  have hX : 0<X := sq_pos_of_pos ht
  let A (i : Fin 6) := (s i).α/X
  let B (i : Fin 6) := (s i).β/X
  let C (i : Fin 6) := (s i).b/X
  let G (i : Fin 6) := A i*B i-(C i)^2
  have hA0 (i : Fin 6) : 0≤A i := div_nonneg (h i).1 hX.le
  have hB0 (i : Fin 6) : 0≤B i := div_nonneg (h i).2.2.1 hX.le
  have hC0 (i : Fin 6) : 0≤C i := div_nonneg (h i).2.2.2.2.1 hX.le
  have hA1 (i : Fin 6) : A i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.1)
  have hB1 (i : Fin 6) : B i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.1)
  have hC1 (i : Fin 6) : C i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.2.2.1)
  have hA_sq (i : Fin 6) : (C i)^2≤A i := path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.1
  have hB_sq (i : Fin 6) : (C i)^2≤B i := path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.2
  have hC_half0 : C 0≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf0]
  have hC_half5 : C 5≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf1]
  have hG00 : 0≤G 0 := path_normalize_gap_nonneg X _ hX hpsd0
  have hG01 : 0≤G 5 := path_normalize_gap_nonneg X _ hX hpsd1
  have hG1 (i : Fin 6) : G i≤1 := path_normalize_gap_le_one X _ hX (h i)
  refine ⟨![t,A 0,B 0,C 0,C 1,A 2,B 2,C 2,A 3,B 3,C 3,C 4,A 5,B 5,C 5,G 0,G 5],?_,?_,hC_half0, hC_half5, hA_sq 0, hB_sq 0, hA_sq 2, hB_sq 2, hA_sq 3, hB_sq 3, hA_sq 5, hB_sq 5⟩
  · intro i
    fin_cases i
    · exact ht.le
    · exact hA0 0
    · exact hB0 0
    · exact hC0 0
    · exact hC0 1
    · exact hA0 2
    · exact hB0 2
    · exact hC0 2
    · exact hA0 3
    · exact hB0 3
    · exact hC0 3
    · exact hC0 4
    · exact hA0 5
    · exact hB0 5
    · exact hC0 5
    · exact hG00
    · exact hG01
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hA1 0
    · exact hB1 0
    · exact hC1 0
    · exact hC1 1
    · exact hA1 2
    · exact hB1 2
    · exact hC1 2
    · exact hA1 3
    · exact hB1 3
    · exact hC1 3
    · exact hC1 4
    · exact hA1 5
    · exact hB1 5
    · exact hC1 5
    · exact hG1 0
    · exact hG1 5

theorem straightOfPhysicalSectors_psd (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 0).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 0).b^2≤(s 0).α*(s 0).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) :
    let d := straightOfPhysicalSectors t ht s h hhalf0 hhalf1 hpsd0 hpsd1
    d.v 1*d.v 2=d.v 15+(d.v 3)^2 ∧
      d.v 12*d.v 13=d.v 16+(d.v 14)^2 := by
  dsimp [straightOfPhysicalSectors]
  constructor <;> ring

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Unlike both endpoint sector outer paths, the actual middle root
has positive real zero-phase Schur sign. -/
def PositiveSameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=(d.b:ℂ)*phase φ ∧ S 1 0=(d.b:ℂ)*phase (-φ)

lemma positive_phase_exists (z : ℂ) : ∃ φ : ℝ,z=(‖z‖:ℂ)*phase φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (-z)
  rw [norm_neg] at hφ
  exact ⟨φ,by linear_combination -hφ⟩

lemma positive_same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ,PositiveSameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := positive_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0=(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _=star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _=star ((‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _=_ := by rw [star_mul,phase_star];simp only [Complex.star_def,Complex.conj_ofReal];ring

lemma positive_same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) (hzero : 0 ≤ S 0 1) :
    PositiveSameShape S (dataOf D S) 0 := by
  have H := real_of_complex_nonneg _ hzero
  rw [←complex_norm_eq_re_of_nonneg _ hzero] at H
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using H
  · rw [←hS.isHermitian.apply 1 0,H]
    simp [dataOf,phase_zero,Complex.star_def]

end Astra2.BenzenoidThreeAdjacent
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
open scoped Matrix ComplexOrder BigOperators

/-- All six exact original physical sector shapes, not a surrogate
common-colour graph. In particular kind zero has no Schur load. -/
def straightPhysicalSectorShapes (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (q : Fin 6→SectorData) (φ : Fin 6→ℝ) : Prop :=
  ∀ i,if straightPhysicalSectorKind i=1 then SameShape (S i) (q i) (φ i)
    else if straightPhysicalSectorKind i=2 then CrossShape (S i) (q i) (φ i)
    else if straightPhysicalSectorKind i=3 then PositiveSameShape (S i) (q i) (φ i)
    else S i=0

theorem straightPhysicalSectorScalarModel_eq (t : ℝ) (ht : 0<t)
    (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 0).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 0).b^2≤(q 0).α*(q 0).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : straightPhysicalSectorShapes S q φ) :
    S=straightPhysicalScalarSector
      (straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v φ := by
  have hm (x : ℝ) : t^2*(x/t^2)=x := by field_simp [ht.ne'] <;> ring
  funext i
  fin_cases i
  · have H : SameShape (S 0) (q 0) (φ 0) := by
      simpa [straightPhysicalSectorKind] using hs 0
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : PositiveSameShape (S 1) (q 1) (φ 1) := by
      simpa [straightPhysicalSectorKind] using hs 1
    obtain ⟨h0,h1,h01,h10⟩:=H
    obtain ⟨ha,hb'⟩:=hcoin 1 (by decide)
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10,ha,hb']
  · have H : CrossShape (S 2) (q 2) (φ 2) := by
      simpa [straightPhysicalSectorKind] using hs 2
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 3) (q 3) (φ 3) := by
      simpa [straightPhysicalSectorKind] using hs 3
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : PositiveSameShape (S 4) (q 4) (φ 4) := by
      simpa [straightPhysicalSectorKind] using hs 4
    obtain ⟨h0,h1,h01,h10⟩:=H
    obtain ⟨ha,hb'⟩:=hcoin 4 (by decide)
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10,ha,hb']
  · have H : SameShape (S 5) (q 5) (φ 5) := by
      simpa [straightPhysicalSectorKind] using hs 5
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]

/-- After replacing all exterior sectors, retaining actual phase
dependence at the original ten vertices, the determinant is the
corresponding exact ungauged physical scalar determinant. -/
theorem straightPhysicalSectorScalarDet_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t) (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 0).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 0).b^2≤(q 0).α*(q 0).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : straightPhysicalSectorShapes S q φ) :
    (straightPhysicalLoadRetained H a b θ t S).det =
      (straightPhysicalUngaugedMatrix (straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v φ).det := by
  rw [straightPhysicalSectorScalarModel_eq t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S φ hcoin hs]
  let d := straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  change (straightPhysicalLoadRetained H a b θ (d.v 0) (straightPhysicalScalarSector d.v φ)).det=
    (straightPhysicalUngaugedMatrix d.v φ).det
  calc
    _=(((straightPhysicalLoadRetained H a b θ (d.v 0) (straightPhysicalScalarSector d.v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv)).det :=
      (Matrix.det_submatrix_equiv_self straightPhysicalRetainedEquiv _).symm
    _=_ := by rw [straightPhysicalLoadRetained_scalar_eq hC θ hθ hgC hgP d.v φ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Zero diagonal and off-diagonal scalar data force the actual mixed
colour Schur load to be zero, including the reversed coupling. -/
theorem anyPhysicalLoad_zero_of_data (c : Fin 2→Bool)
    (R : Matrix (Fin 2) (Fin 2) ℂ) (D : ℝ) (hR : AnyPhysicalLoadValid c R)
    (hdata : dataOf D R=dataOf D 0) : R=0 := by
  have ha : (R 0 0).re=0 := by
    simpa [dataOf] using congrArg SectorData.α hdata
  have hb : (R 1 1).re=0 := by
    simpa [dataOf] using congrArg SectorData.β hdata
  have hc : ‖R 0 1‖=0 := by
    simpa [dataOf] using congrArg SectorData.b hdata
  have hdiag := anyPhysicalLoad_diagonal_nonneg c R hR
  have h00 : R 0 0=0 := by rw [real_of_complex_nonneg _ (hdiag 0),ha];simp
  have h11 : R 1 1=0 := by rw [real_of_complex_nonneg _ (hdiag 1),hb];simp
  have h01 : R 0 1=0 := norm_eq_zero.mp hc
  have h10 : R 1 0=0 := by
    have H := hR.2 0 1
    rw [h01] at H
    have H' : star (R 1 0)=0 := by simpa using H
    have H'' := congrArg star H'
    simpa using H''
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00,h11,h01,h10]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
open scoped Matrix ComplexOrder BigOperators

theorem straightPhysical_compare_all_loaded_conditional
    (hAlign : straightPhysicalScalarAlignClaim)
    {H : Finset Cell} {a b : ℤ} (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t)
    (d d' : Fin 6→ℝ) (S S' : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S i))
    (hS' : ∀ i,AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S' i))
    (hd : ∀ i,0≤d i) (hd' : ∀ i,0≤d' i)
    (hb : ∀ i,PathPortBounds (t^2) (dataOf (d' i) (S' i)))
    (hhalf0 : 2*(dataOf (d' 0) (S' 0)).b≤t^2)
    (hhalf1 : 2*(dataOf (d' 5) (S' 5)).b≤t^2)
    (hpsd0 : (dataOf (d' 0) (S' 0)).b^2≤
      (dataOf (d' 0) (S' 0)).α*(dataOf (d' 0) (S' 0)).β)
    (hpsd1 : (dataOf (d' 5) (S' 5)).b^2≤
      (dataOf (d' 5) (S' 5)).α*(dataOf (d' 5) (S' 5)).β)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 →
      (dataOf (d' i) (S' i)).α=(dataOf (d' i) (S' i)).b ∧
      (dataOf (d' i) (S' i)).β=(dataOf (d' i) (S' i)).b)
    (hzero : straightPhysicalSectorShapes S' (fun i=>dataOf (d' i) (S' i)) 0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),
      AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
        (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) T →
      d i*(1+S i+T).det.re≤
        d' i*(1+S' i+anyRetainedAlignedOutside (straightPhysicalSectorKind i) T).det.re) :
    (∏ i,d i)*(straightPhysicalLoadRetained H a b θ t S).det.re≤
      (∏ i,d' i)*(straightPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
  classical
  obtain ⟨R,hR,hdata,hscore⟩ := anyRetained_replace_all_rotated H θ hθ (straightPhysicalVertex a b) t
    straightPhysicalSectorRetainedEquiv straightPhysicalSectorKind
    (straightPhysicalSectorRetained_colour a b) d d' S S' hS hS' hd hd' hmid
  let q (i : Fin 6) := dataOf (d' i) (S' i)
  let c (i : Fin 6) (j : Fin 2) := (straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hex (i : Fin 6) : ∃ φ : ℝ,
      if straightPhysicalSectorKind i=1 then SameShape (R i) (q i) φ
      else if straightPhysicalSectorKind i=2 then CrossShape (R i) (q i) φ
      else if straightPhysicalSectorKind i=3 then PositiveSameShape (R i) (q i) φ
      else R i=0 := by
    by_cases h1 : straightPhysicalSectorKind i=1
    · have he : c i 0=c i 1 := (straightPhysicalSectorRetained_colour a b i).mpr (Or.inl h1)
      obtain ⟨φ,hφ⟩ := same_shape_exists (d' i) (R i) (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
      rw [hdata i] at hφ
      exact ⟨φ,by simpa [h1,q] using hφ⟩
    · by_cases h2 : straightPhysicalSectorKind i=2
      · have he : c i 0≠c i 1 := by
          intro H
          have E := (straightPhysicalSectorRetained_colour a b i).mp H
          rcases E with h|h <;> rw [h2] at h <;> contradiction
        obtain ⟨hd,hsk⟩ := anyPhysicalLoad_cross_skew (c i) _ (hR i) he
        obtain ⟨φ,hφ⟩ := cross_shape_exists (d' i) (R i) hd hsk
        rw [hdata i] at hφ
        exact ⟨φ,by simpa [h1,h2,q] using hφ⟩
      · by_cases h3 : straightPhysicalSectorKind i=3
        · have he : c i 0=c i 1 := (straightPhysicalSectorRetained_colour a b i).mpr (Or.inr h3)
          obtain ⟨φ,hφ⟩ := positive_same_shape_exists (d' i) (R i)
            (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
          rw [hdata i] at hφ
          exact ⟨φ,by simpa [h1,h2,h3,q] using hφ⟩
        · have hSz : S' i=0 := by simpa [straightPhysicalSectorShapes,h1,h2,h3] using hzero i
          have hrz : R i=0 := anyPhysicalLoad_zero_of_data (c i) _ (d' i) (hR i) (by rw [hdata i,hSz])
          exact ⟨0,by simp [h1,h2,h3,hrz]⟩
  choose φ hφ using hex
  let ψ := φ
  have hψ : straightPhysicalSectorShapes R q ψ := hφ
  let D := straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  obtain ⟨ha,hb'⟩ := straightOfPhysicalSectors_psd t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  have he := straightPhysicalSectorScalarDet_eq hC θ hθ hgC hgP t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 R ψ hcoin hψ
  have he' := straightPhysicalSectorScalarDet_eq hC (fun _ _=>0) (by simp) (by simp) (by simp)
    t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S' 0 hcoin hzero
  have hal : (straightPhysicalLoadRetained H a b θ t R).det.re≤
      (straightPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
    rw [he,he']
    exact hAlign D ψ ha hb'
  unfold anyRetainedLoadScore at hscore
  rw [straightPhysicalLoadRetained_generic,straightPhysicalLoadRetained_generic] at hscore
  exact hscore.trans (mul_le_mul_of_nonneg_left hal (Finset.prod_nonneg (fun i _=>hd' i)))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- All ten selected physical vertices are safe for actual external
weighted loading inside any of the six genuine smaller sectors. -/
theorem straightPhysical_sector_protected_safe {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    awayFromCores (p.part i) (straightPhysicalVertex a b k) := by
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hnot (v : Vertex) (hv : v∈straightPhysicalCluster a b) : ¬cellsOf v⊆p.part i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact straightPhysical_sector_selected_center_not_full p i j
  have H := closed_cluster_stars_away H (p.part i) (straightPhysicalCluster a b) hC hsub hnot
  have center_safe (j : Fin 4) :
      awayFromCores (p.part i) (straightPhysicalCenter a b j) ∧
        ∀ l,awayFromCores (p.part i) (terminal (straightPhysicalCenter a b j).1
          (straightPhysicalCenter a b j).2.1 (straightPhysicalCenter a b j).2.2 l) := by
    have hj : straightPhysicalCenter a b j∈straightPhysicalCluster a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    generalize he : straightPhysicalCenter a b j=v at hj ⊢
    obtain ⟨x,y,s⟩ := v
    exact H x y s hj
  rcases k with k|k
  · obtain ⟨j,hj⟩ := straightPhysicalPort_is_center_terminal a b k
    change awayFromCores (p.part i) (straightPhysicalPort a b k)
    rw [hj]
    exact (center_safe _).2 j
  · exact (center_safe k).1

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Keep the selected two boundary ports and all the selected centers
present in this actual root cell; the remaining vertices are exactly
the sector's real internal block. -/
def selectedStraightPhysicalRetainedVertex (a b : ℤ) (i : Fin 6) :
    Fin 2⊕SelectedStraightPhysicalSectorCenter i → Vertex :=
  Sum.elim (fun j=>straightPhysicalPort a b (straightPhysicalEnds i j)) (fun k=>straightPhysicalCenter a b k.val)

def selectedStraightPhysicalBlockVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i) → Vertex :=
  Sum.elim Subtype.val (selectedStraightPhysicalRetainedVertex a b i)

noncomputable def selectedStraightPhysicalBlockEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_straightPhysicalInterior p i) (Fin 2) (SelectedStraightPhysicalSectorCenter i)).symm.trans
    (selectedStraightPhysicalWholeSectorEquiv p i)

lemma selectedStraightPhysicalBlockEquiv_val {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i)) :
    (selectedStraightPhysicalBlockEquiv p i u).val=selectedStraightPhysicalBlockVertex p i u := by
  rw [selectedStraightPhysicalBlockEquiv,Equiv.trans_apply,selectedStraightPhysicalWholeSectorEquiv,Equiv.ofBijective_apply]
  change selectedStraightPhysicalWholeSectorVertex p i ((Equiv.sumAssoc _ _ _).symm u)=_
  rcases u with u|(u|u)
  · simp only [Equiv.sumAssoc_symm_apply_inl,selectedStraightPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_straightPhysicalLocalEmbedding_inl,selectedStraightPhysicalBlockVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inl,selectedStraightPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_straightPhysicalLocalEmbedding_inr,selectedStraightPhysicalBlockVertex,Sum.elim_inr,selectedStraightPhysicalRetainedVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inr,selectedStraightPhysicalWholeSectorVertex,
      Sum.elim_inr,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex]

noncomputable def selectedStraightPhysicalRetainedB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_straightPhysicalInterior p i) (Fin 2⊕SelectedStraightPhysicalSectorCenter i) ℂ :=
  fun u=>Sum.elim (rootAny_straightPhysicalB p i θ t u) (fun _=>0)

noncomputable def selectedStraightPhysicalRetainedC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕SelectedStraightPhysicalSectorCenter i) (rootAny_straightPhysicalInterior p i) ℂ :=
  Sum.elim (rootAny_straightPhysicalC p i θ t) (fun _ _=>0)

lemma selectedStraightPhysicalRetained_mem_global (a b : ℤ) (i : Fin 6)
    (j : Fin 2⊕SelectedStraightPhysicalSectorCenter i) :
    selectedStraightPhysicalRetainedVertex a b i j∈straightPhysicalGlobalSet a b := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (straightPhysicalEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩

lemma selectedStraightPhysicalInterior_not_global {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i) : u.val∉straightPhysicalGlobalSet a b := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((rootAny_straightPhysicalInterior_iff p i _).mp u.property).2 k he.symm

/-- The selected finite star modification leaves the actual loaded
sector internal block and its two genuine physical port couplings
unaltered. Every other retained-center coupling to the internal
vertices is zero by original lattice incidence. -/
theorem selectedStraightPhysicalWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j)) (t : ℝ) :
    let U := straightPhysicalGlobalSet a b
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (selectedStraightPhysicalBlockVertex p i) t =
    Matrix.fromBlocks (rootAny_loadedStraightPhysicalD p i θ W r t)
      (selectedStraightPhysicalRetainedB p i θ t) (selectedStraightPhysicalRetainedC p i θ t)
      (loadedShift (p.part i) φ W' r' (selectedStraightPhysicalRetainedVertex a b i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inl u) (.inl v) (Or.inl (selectedStraightPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₁,rootAny_loadedStraightPhysicalD,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,h]
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inl u) (.inr v) (Or.inl (selectedStraightPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show selectedStraightPhysicalRetainedB p i θ t u (.inl v)=rootAny_straightPhysicalB p i θ t u v from rfl,
        rootAny_straightPhysical_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        ((hport (straightPhysicalEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (straightPhysicalCenter a b v.val) :=
        fun h=>(rootAny_straightPhysical_internal_center_noedge p i u v.val) (physical_edge_symm ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        selectedStraightPhysicalRetainedB,hno]
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inr u) (.inl v) (Or.inr (selectedStraightPhysicalInterior_not_global p i v)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show selectedStraightPhysicalRetainedC p i θ t (.inl u) v=rootAny_straightPhysicalC p i θ t u v from rfl,
        rootAny_straightPhysical_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        ((hport (straightPhysicalEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (straightPhysicalCenter a b u.val) v.val :=
        fun h=>(rootAny_straightPhysical_internal_center_noedge p i v u.val) ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        selectedStraightPhysicalRetainedC,hno] <;> rfl
  · rw [loadedShift_safe_replace_inside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inr u) (.inr v)
        (selectedStraightPhysicalRetained_mem_global a b i u) (selectedStraightPhysicalRetained_mem_global a b i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Only the two original retained boundary ports receive a Schur
load from the actual sector interior. The selected centers have
identically zero interior couplings. -/
theorem selectedStraightPhysicalRetainedCoupling_product {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_straightPhysicalInterior p i) (rootAny_straightPhysicalInterior p i) ℂ) :
    selectedStraightPhysicalRetainedC p i θ t*X*selectedStraightPhysicalRetainedB p i θ t =
      Matrix.fromBlocks (rootAny_straightPhysicalC p i θ t*X*rootAny_straightPhysicalB p i θ t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_straightPhysicalInterior p i) :
      (selectedStraightPhysicalRetainedC p i θ t*X) (.inl j) k=(rootAny_straightPhysicalC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : SelectedStraightPhysicalSectorCenter i) (k : rootAny_straightPhysicalInterior p i) :
      (selectedStraightPhysicalRetainedC p i θ t*X) (.inr j) k=0 := by
    rw [Matrix.mul_apply]
    change (∑ u, (0:ℂ)*X u k)=0
    simp
  ext j k
  rcases j with j|j <;> rcases k with k|k
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₁₁,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hC]
    rfl
  · simp [Matrix.mul_apply,selectedStraightPhysicalRetainedB]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,selectedStraightPhysicalRetainedB]

/-- First eliminate the true physical sector interior. Its same
Schur block is retained under arbitrary modifications of the
center-star submatrix; all new loads act on the actual root cell. -/
theorem selectedStraightPhysicalWholeSector_schur {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j)) (t : ℝ) :
    let U := straightPhysicalGlobalSet a b
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t).det =
      (rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (selectedStraightPhysicalRetainedVertex a b i) t+
        Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
          (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := straightPhysicalGlobalSet a b
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t
  change M.det=_
  have hM : M.submatrix (selectedStraightPhysicalBlockEquiv p i) (selectedStraightPhysicalBlockEquiv p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (selectedStraightPhysicalBlockVertex p i) t := by
    unfold M
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockEquiv_val,
      (selectedStraightPhysicalBlockEquiv p i).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedStraightPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (selectedStraightPhysicalBlockEquiv p i),hM,
    selectedStraightPhysicalWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedStraightPhysicalRetainedCoupling_product]
  have hs : - (rootAny_straightPhysicalC p i θ t*(rootAny_loadedStraightPhysicalD p i θ W r t)⁻¹*
      rootAny_straightPhysicalB p i θ t)=rootAny_loadedStraightPhysicalS p i θ W r t := by
    rw [rootAny_loadedStraightPhysicalS_eq]
    simp [Matrix.neg_mul]
  congr 2
  rw [sub_eq_add_neg]
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [Matrix.sub_apply,Matrix.add_apply,←hs,Matrix.neg_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- Apply the exact strong physical determinant comparison of the
actual smaller sector with an arbitrary safely modified retained
star matrix. This represents every allowable outside load by actual
physical amplitudes and diagonal masses before eliminating the
selected centers. No catacondensed supposition on the sector or
artificial enlargement of its vertex set is used. -/
theorem selected_straightPhysical_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕SelectedStraightPhysicalSectorCenter i) (Fin 2⊕SelectedStraightPhysicalSectorCenter i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStraightPhysicalRetainedVertex a b i j) (selectedStraightPhysicalRetainedVertex a b i k) → M j k=0) :
    ((rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := selectedStraightPhysicalRetainedVertex a b i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i))=Sum.inr k := by
      apply (selectedStraightPhysicalBlockEquiv p i).injective
      apply Subtype.ext
      simpa only [selectedStraightPhysicalBlockEquiv_val,selectedStraightPhysicalBlockVertex,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    physical_retained_matrix_realization (p.part i) f hf M hdiag hskew hzero t ht
  let U := straightPhysicalGlobalSet a b
  let F := replaceSafePair U θ φ
  let A := replaceSafePair U W X
  let A' := replaceSafePair U W' X
  let R := replaceSafeDiagonal U r ρ
  let R' := replaceSafeDiagonal U r' ρ
  have hF := replaceSafePair_antisymm U θ φ hθ hφ
  have hA := replaceSafePair_symm U W X hW hX
  have hA' := replaceSafePair_symm U W' X hW' hX
  have hAn := replaceSafePair_nonneg U W X hn hnX
  have hAle := replaceSafePair_mono U W W' X X hwle (fun _ _=>le_rfl)
  have hR := replaceSafeDiagonal_ge_one U r ρ hr hρ
  have hRle := replaceSafeDiagonal_mono U r r' ρ ρ hrle (fun _=>le_rfl)
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hR' (u : Vertex) : 1 ≤ R' u := (hR u).trans (hRle u)
  have H := hg F hF A A' hA hA' hAn hAle R R' hR hRle
    (replaceSafe_coreProtected U hsafe W X r ρ hp)
    (replaceSafe_coreProtected U hsafe W' X r' ρ hp') t ht
  have hpos (ϕ : Vertex → Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (B : Vertex → Vertex→ℝ) (hB : ∀ u v,B v u=B u v)
      (P : Vertex→ℝ) (hP : ∀ u,1 ≤ P u) :
      0<(loadedShift (p.part i) ϕ B P (Subtype.val : verts (p.part i) → Vertex) t).det :=
    weightedShift_det_positive (loadedAdj (p.part i) ϕ B Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts (p.part i)=>z.val.2.2) false
      (loadedAdj_hermitian (p.part i) ϕ hϕ B hB Subtype.val)
      (loadedAdj_same_color (p.part i) ϕ B Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos F hF A hA R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp) A' hA' R' hR').le] at H
  have hL := selectedStraightPhysicalWholeSector_schur p i θ φ W X hθ hW r ρ hr hport t
  have hQ := selectedStraightPhysicalWholeSector_schur p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (selectedStraightPhysicalRetainedVertex a b i) t=
      phaseFreeRetainedMatrix M := hM'
  change loadedShift (p.part i) φ X ρ (selectedStraightPhysicalRetainedVertex a b i) t=M at hM
  rw [hM] at hL
  rw [hM0,hθ0] at hQ
  change (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W X)
    (replaceSafeDiagonal U r ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re ≤
    (loadedShift (p.part i) (fun _ _=>0) (replaceSafePair U W' X)
      (replaceSafeDiagonal U r' ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re at H
  rw [hL,hQ] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem selected_straightPhysical_reindexed_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : SelectedStraightPhysicalSectorCenter i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStraightPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (selectedStraightPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm k)) → M j k=0) :
    ((rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕SelectedStraightPhysicalSectorCenter i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕SelectedStraightPhysicalSectorCenter i) := hdiag (E j)
  have hs (j k : Fin 2⊕SelectedStraightPhysicalSectorCenter i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕SelectedStraightPhysicalSectorCenter i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (selectedStraightPhysicalRetainedVertex a b i j)
        (selectedStraightPhysicalRetainedVertex a b i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (selectedStraightPhysicalRetainedVertex a b i (E.symm (E j)))
          (selectedStraightPhysicalRetainedVertex a b i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_straightPhysical_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
    ext j k
    rcases j with j|j <;> rcases k with k|k <;> simp [E,Matrix.submatrix_apply]
  have hadd (A B : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ) :
      A.submatrix E E+B.submatrix E E=(A+B).submatrix E E := rfl
  rw [phaseFreeRetained_submatrix_equiv,←hblock,←hblock,hadd,hadd,
      Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
def selectedStraightPhysicalTipCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=1) :
    SelectedStraightPhysicalSectorCenter i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨straightPhysicalPortCenter (straightPhysicalEnds i 0),by fin_cases i <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=1 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalPortCenter (straightPhysicalEnds i 0)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by intro k;cases k;rfl

lemma selectedStraightPhysicalTipCenter_val (i : Fin 6) (hi : straightPhysicalSectorKind i=1) (j : Fin 2) :
    ((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val = straightPhysicalPortCenter (straightPhysicalEnds i j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl

def selectedStraightPhysicalCrossCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=2) :
    SelectedStraightPhysicalSectorCenter i ≃ Fin 2 where
  toFun := fun k=>if k.val=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else 1
  invFun := fun k=>⟨straightPhysicalPortCenter (straightPhysicalEnds i k),by
    fin_cases i <;> fin_cases k <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=2 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalPortCenter (straightPhysicalEnds i (if k=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else 1))=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro k
    fin_cases i <;> fin_cases k <;> first | contradiction | rfl

def straightPhysicalMiddleCenter (i : Fin 6) : Fin 4 := ![0,0,0,0,3,0] i
def straightPhysicalMiddleCenterIndex (i : Fin 6) (j : Fin 3) : Fin 4 :=
  ![straightPhysicalPortCenter (straightPhysicalEnds i 0),straightPhysicalMiddleCenter i,
    straightPhysicalPortCenter (straightPhysicalEnds i 1)] j
def selectedStraightPhysicalMiddleCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=3) :
    SelectedStraightPhysicalSectorCenter i ≃ Fin 3 where
  toFun := fun k=>if k.val=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else if k.val=straightPhysicalMiddleCenter i then 1 else 2
  invFun := fun j=>⟨straightPhysicalMiddleCenterIndex i j,by fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=3 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalMiddleCenterIndex i (if k=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else if k=straightPhysicalMiddleCenter i then 1 else 2)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro j
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl
lemma straightPhysical_port_center_root_mem (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    straightPhysicalRoot a b i∈cellsOf (straightPhysicalCenter a b (straightPhysicalPortCenter (straightPhysicalEnds i j))) := by
  apply (straightPhysical_center_root_iff a b i _).mpr
  have h : ∀ (i : Fin 6) (j : Fin 2),
      i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] (straightPhysicalPortCenter (straightPhysicalEnds i j)) := by decide +kernel
  exact h i j

lemma straightPhysical_sector_retained_spoke {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j))
      (straightPhysicalCenter a b (straightPhysicalPortCenter (straightPhysicalEnds i j))) := by
  have hl := lace_symm ((straightPhysicalPort_center_lace_iff a b (straightPhysicalEnds i j) _).mpr rfl)
  have hc : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b (straightPhysicalEnds i j)) :=
    (straightPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hc,straightPhysical_port_center_root_mem a b i j⟩,p.root_mem i⟩⟩

lemma straightPhysical_sector_retained_center_edge {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (j k : SelectedStraightPhysicalSectorCenter i)
    (hl : lace (straightPhysicalCenter a b j.val) (straightPhysicalCenter a b k.val)) :
    IsEdge (p.part i) (straightPhysicalCenter a b j.val) (straightPhysicalCenter a b k.val) := by
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr
    ⟨(straightPhysical_center_root_iff a b i j.val).mpr j.property,(straightPhysical_center_root_iff a b i k.val).mpr k.property⟩,
    p.root_mem i⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior.Geometry.FluxHex
open scoped Matrix ComplexOrder

/-- The selected middle root sees the actual four-edge path via its
three selected original centers. Endpoint amplitudes may differ;
both interior bonds have amplitude q. -/
noncomputable def triplePathRetainedMatrix (q x y φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 2) (Fin 2) ℂ)
    (tripleChainB x y φ) (tripleChainC x y φ) (centerTripleMatrix q)

theorem triplePathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x y φ : ℝ) :
    (triplePathRetainedMatrix q x y φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
        (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det =
      ((1+2*q^2:ℝ):ℂ)*(1+S+tripleChainOutside q x y φ).det := by
  have hd : IsUnit (centerTripleMatrix q).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerTripleMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [triplePathRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerTriple_det]
  unfold tripleChainOutside
  rw [sub_eq_add_neg]

theorem triplePathRetained_phaseFree (q x y φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phaseFreeRetainedMatrix (triplePathRetainedMatrix q x y φ) =
      triplePathRetainedMatrix q x y 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (centerTripleMatrix q)=centerTripleMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseFreeRetainedMatrix,centerTripleMatrix,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq]
  have hB : imaginaryAmplitudeMatrix (tripleChainB x y φ)=tripleChainB x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,tripleChainB,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (tripleChainC x y φ)=tripleChainC x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,tripleChainC,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hI : phaseFreeRetainedMatrix (1:Matrix (Fin 2) (Fin 2) ℂ)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseFreeRetainedMatrix,Matrix.one_apply]
  simp only [triplePathRetainedMatrix,phaseFreeRetained_fromBlocks,hI,hB,hC,hD]

theorem triplePathRetained_valid (q x y φ : ℝ) :
    (∀ i,1 ≤ (triplePathRetainedMatrix q x y φ i i).re ∧
        (triplePathRetainedMatrix q x y φ i i).im=0) ∧
    (∀ i j,i≠j → triplePathRetainedMatrix q x y φ j i =
        -star (triplePathRetainedMatrix q x y φ i j)) ∧
    (∀ i j : Fin 2,i≠j → triplePathRetainedMatrix q x y φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [triplePathRetainedMatrix,Matrix.one_apply]
    · fin_cases j <;> simp [triplePathRetainedMatrix,centerTripleMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [triplePathRetainedMatrix,centerTripleMatrix,tripleChainB,tripleChainC,
        Matrix.one_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  · intro i j h
    simp [triplePathRetainedMatrix,Matrix.one_apply,h]

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Both true endpoint stars use only the two actual physical spokes
of their own selected center. -/
theorem selected_straightPhysical_star_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=1)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalTipCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairStarRetainedMatrix x y d φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairStarRetained_valid x y d φ hd).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · cases k
    apply False.elim
    apply hn
    change IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j))
      (straightPhysicalCenter a b (((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val))
    rw [selectedStraightPhysicalTipCenter_val i hi j]
    exact straightPhysical_sector_retained_spoke p i j
  · cases j
    apply False.elim
    apply hn
    change IsEdge (p.part i) (straightPhysicalCenter a b (((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val))
      (straightPhysicalPort a b (straightPhysicalEnds i k))
    rw [selectedStraightPhysicalTipCenter_val i hi k]
    exact physical_edge_symm (straightPhysical_sector_retained_spoke p i k)
  · cases j;cases k;exact (hjk rfl).elim

theorem selected_straightPhysical_cross_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=2)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalCrossCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairPathRetainedMatrix q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairPathRetained_valid q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (straightPhysical_sector_retained_spoke p i j))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i j)))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i)
      (straightPhysicalCenter a b ((selectedStraightPhysicalCrossCenterEquiv i hi).symm j).val)
      (straightPhysicalCenter a b ((selectedStraightPhysicalCrossCenterEquiv i hi).symm k).val)
    apply straightPhysical_sector_retained_center_edge p i
    apply (straightPhysicalCenter_lace_iff a b _ _).mpr
    have hv (j : Fin 2) : ((selectedStraightPhysicalCrossCenterEquiv i hi).symm j).val =
        straightPhysicalPortCenter (straightPhysicalEnds i j) := rfl
    simp only [hv]
    have hne : j≠k := fun h=>hjk (congrArg Sum.inr h)
    have h : ∀ (i : Fin 6) (j k : Fin 2),
        straightPhysicalSectorKind i=2 → j≠k →
        let u := straightPhysicalPortCenter (straightPhysicalEnds i j)
        let v := straightPhysicalPortCenter (straightPhysicalEnds i k)
        (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=3) ∨ (u=3 ∧ v=0) ∨ (u=2 ∧ v=3) ∨ (u=3 ∧ v=2) := by decide +kernel
    exact h i j k hi hne

/-- Every nonzero edge of the actual four-edge retained path on the
middle root exists in that original root cell with its exact labels. -/
theorem selected_straightPhysical_middle_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=3) (q x y φ : ℝ) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalMiddleCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      triplePathRetainedMatrix q x y φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (triplePathRetained_valid q x y φ).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (straightPhysical_sector_retained_spoke p i 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (straightPhysical_sector_retained_spoke p i 1))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i 0)))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i 1)))
  · fin_cases j <;> fin_cases k
    all_goals first
      | exact (hjk rfl).elim
      | rfl
      | apply False.elim
        apply hn
        apply straightPhysical_sector_retained_center_edge p i
        apply (straightPhysicalCenter_lace_iff a b _ _).mpr
        have hv (j : Fin 3) : ((selectedStraightPhysicalMiddleCenterEquiv i hi).symm j).val =
            straightPhysicalMiddleCenterIndex i j := rfl
        simp only [hv]
        fin_cases i <;> first | contradiction | decide

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- On a genuine smaller rooted sector, the strong weighted physical
zero-phase comparison implies comparison against *every* admissible
same-colour two-port exterior. The artificial star weights only modify
the actual selected center and its actual spokes, all safe vertices. -/
theorem selected_straightPhysical_same_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=1) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+alignedSamePort T).det.re := by
  apply arbitrary_same_load_of_star_comparison _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalTipCenterEquiv i hi)
    (pairStarRetainedMatrix x y d φ) (pairStarRetained_valid x y d φ hd).1
    (pairStarRetained_valid x y d φ hd).2.1
    (selected_straightPhysical_star_physical_support p i hi x y d φ hd)
  rw [pairStarRetained_phaseFree x y d φ hx hy] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
/-- A genuine shared-root sector sees its two actual opposite-colour
ports and the actual selected three-edge central path. Fine physical
path realizations yield the exact general exterior by continuity. -/
theorem selected_straightPhysical_cross_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=2) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0 ≤ T i i)
    (hskew : star (T 1 0)= -T 0 1) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+
          (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
            -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply arbitrary_opposite_load_of_path_comparison _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalCrossCenterEquiv i hi)
    (pairPathRetainedMatrix q x d e φ) (pairPathRetained_valid q x d e φ hd he).1
    (pairPathRetained_valid q x d e φ hd he).2.1
    (selected_straightPhysical_cross_physical_support p i hi q x d e φ hd he)
  rw [pairPathRetained_phaseFree q x d e φ hq.le hx] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Coincident actual original exterior neighbors force equality of both
diagonal increments and the cross modulus, not merely a generic PSD
inequality. This is the essential star's positive middle-sector mass. -/
theorem starCoincident_exact_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (he : e 0=e 1) (z : Fin 2 → ℂ) (hm : ∀ i,‖z i‖=1) :
    let D := weightedShift A r t
    let d := dataOf D.det.re (effectiveSector e z D t)
    d.α=d.b ∧ d.β=d.b ∧ 0≤d.b ∧ d.b≤t^2 := by
  dsimp only
  let D := weightedShift A r t
  let P := D⁻¹.submatrix e e
  have E : effectiveSector e z D t=gramSector P z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have H := weighted_inverse_diagonal_nonneg A r (fun i=>by linarith [hr i]) color s hA hz t (e 0)
  have hpos : 0 ≤ D⁻¹ (e 0) (e 0) := H
  obtain ⟨hre,him⟩ := RCLike.nonneg_iff.mp hpos
  have hre' : 0≤(D⁻¹ (e 0) (e 0)).re := hre
  have hreal : D⁻¹ (e 0) (e 0) = (((D⁻¹ (e 0) (e 0)).re:ℝ):ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hnorm : ‖D⁻¹ (e 0) (e 0)‖ = (D⁻¹ (e 0) (e 0)).re := by
    calc
      _ = ‖(((D⁻¹ (e 0) (e 0)).re:ℝ):ℂ)‖ := congrArg norm hreal
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg hre']
  have G0 := gramSector_diag P z (t^2) hm 0
  have G1 := gramSector_diag P z (t^2) hm 1
  have Gn := gramSector_norm P z (t^2) (sq_nonneg t) hm 0 1
  have hb := weighted_effective_all_port_bound A r hr color s hA hz t e z hm
  change (effectiveSector e z D t 0 0).re=‖effectiveSector e z D t 0 1‖ ∧
    (effectiveSector e z D t 1 1).re=‖effectiveSector e z D t 0 1‖ ∧
    0≤‖effectiveSector e z D t 0 1‖ ∧ ‖effectiveSector e z D t 0 1‖≤t^2
  refine ⟨?_,?_,norm_nonneg _,hb⟩
  · rw [E,G0,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · rw [E,G1,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidFourAdjacent

def rootAny_straightPhysicalNextSameColor {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3)
    (j : Fin 2) : {u : rootAny_straightPhysicalInterior p i // ¬u.val.2.2≠(straightPhysicalNext a b i 0).2.2} :=
  ⟨rootAny_straightPhysicalNextInside p i hi j,by
    change ¬(straightPhysicalNext a b i j).2.2≠(straightPhysicalNext a b i 0).2.2
    have H : straightPhysicalSectorKind i≠2 := by rcases hk with h|h <;> rw [h] <;> decide
    have h := (straightPhysicalNext_color a b i hi).mpr H
    fin_cases j <;> simp_all⟩

lemma rootAny_straightPhysicalNextSameColor_inj {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1) :
    Function.Injective (rootAny_straightPhysicalNextSameColor p i hi (Or.inl hk)) := by
  intro j k h
  exact rootAny_straightPhysicalNextInside_injective p i hi (Or.inl hk) (congrArg Subtype.val h)

theorem rootAny_loadedStraightPhysicalSame_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStraightPhysicalS p i θ W r t).PosSemidef ∧
      (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re
        (rootAny_loadedStraightPhysicalS p i θ W r t)).Valid (t^2) := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  exact weighted_sector_valid (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) (straightPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextSameColor p i hi (Or.inl hk)) (rootAny_straightPhysicalNextSameColor_inj p i hi hk)
    (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedStraightPhysicalCoincident_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStraightPhysicalS p i θ W r t).PosSemidef ∧
      let d := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re
        (rootAny_loadedStraightPhysicalS p i θ W r t)
      d.α=d.b ∧ d.β=d.b ∧ 0≤d.b ∧ d.b≤t^2 := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  let e := rootAny_straightPhysicalNextSameColor p i hi (Or.inr hk)
  constructor
  · exact weighted_coincident_port_sector_psd (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
      (straightPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t e (rootAny_straightPhysicalZ p i hi θ)
  · exact starCoincident_exact_mass (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
      (straightPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
      (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalNextInside_coincident p i hi hk)
      (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedStraightPhysicalCoincident_zero_shape {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    PositiveSameShape (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W r t)
      (dataOf (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W r t).det.re
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W r t)) 0 := by
  have hp := (rootAny_loadedStraightPhysicalCoincident_valid p i hi hk (fun _ _=>0) (by simp) W hW r hr t).1
  apply positive_same_shape_zero _ _ hp
  rw [rootAny_loadedStraightPhysicalS_active p i hi _ (by simp)]
  convert weighted_coincident_port_zero_cross_nonneg
    (loadedAdj (p.part i) (fun _ _=>0) W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
    (straightPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ _ (by simp) W hW _) (loadedAdj_same_color _ _ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalNextInside_coincident p i hi hk) using 1
  unfold rootAny_loadedStraightPhysicalD rootAny_straightPhysicalZ
  simp [phaseZ,loadedShift]

theorem rootAny_loadedStraightPhysicalCross_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=2)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (∀ j,0≤rootAny_loadedStraightPhysicalS p i θ W r t j j) ∧
    star (rootAny_loadedStraightPhysicalS p i θ W r t 1 0)= -rootAny_loadedStraightPhysicalS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re (rootAny_loadedStraightPhysicalS p i θ W r t)) ∧
    (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re (rootAny_loadedStraightPhysicalS p i θ W r t)).b≤t^2 := by
  have hc : (rootAny_straightPhysicalNextInside p i hi 0).val.2.2≠(rootAny_straightPhysicalNextInside p i hi 1).val.2.2 := by
    intro h
    exact (straightPhysicalNext_color a b i hi).mp h hk
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  obtain ⟨h0,h1,h2⟩ := weighted_cross_sector_valid (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _) hc
  refine ⟨h0,h1,h2,?_⟩
  exact weighted_effective_all_port_bound (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

/-- Genuine physical resolvent contraction bounds every active load
entry, including its diagonal, by t squared. -/
theorem rootAny_loadedStraightPhysical_all_entry_bound {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) (j k : Fin 2) :
    ‖rootAny_loadedStraightPhysicalS p i θ W r t j k‖≤t^2 := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  let e := rootAny_straightPhysicalNextInside p i hi
  let z := rootAny_straightPhysicalZ p i hi θ
  let D := rootAny_loadedStraightPhysicalD p i θ W r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext a b;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t j k‖≤t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) (fun l=>phaseZ_norm θ _ _) j k]
  have H := weighted_inverse_all_entry_norm_le_one (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t (e j) (e k)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one,rootAny_loadedStraightPhysicalD,loadedShift] using H'
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- After genuine four-edge physical comparison and cancellation of
the positive equal center factor, every negative-aligned PSD outside
load follows by the same exact zero-diagonal-surplus limit. -/
theorem arbitrary_negative_load_of_schur_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(1+S+tripleChainOutside q x y φ).det.re ≤
      D'*(1+S'+tripleChainOutside q x y 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply Astra2.BenzenoidOneInterior.Geometry.FluxHex.determinant_comparison_zero_diagonal_limit
  intro ε hε
  obtain ⟨q,x,y,φ,hq,hx,hy,hreal,hzero⟩ :=
    arbitrary_negative_same_load_phase_realization T hT ε hε
  have H := h q x y φ hq hx hy
  rw [hreal,hzero,←add_assoc,←add_assoc] at H
  exact H

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- All actual retained four-edge path comparisons are sufficient for
arbitrary PSD negative-aligned outside loads at the middle root. -/
theorem arbitrary_negative_load_of_retained_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(triplePathRetainedMatrix q x y φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re ≤
      D'*(triplePathRetainedMatrix q x y 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_schur_path_comparison D D' S S' _ T hT
  intro q x y φ hq hx hy
  have H := h q x y φ hq hx hy
  rw [triplePathRetained_det,triplePathRetained_det] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0 < 1+2*q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+2*q^2)*(1+S+tripleChainOutside q x y φ).det.re) := by ring
    _ ≤ D'*((1+2*q^2)*(1+S'+tripleChainOutside q x y 0).det.re) := H
    _ = _ := by ring

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem selected_straightPhysical_middle_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=3) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_retained_path_comparison _ _ _ _ _ T hT
  intro q x y φ hq hx hy
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalMiddleCenterEquiv i hi)
    (triplePathRetainedMatrix q x y φ) (triplePathRetained_valid q x y φ).1
    (triplePathRetained_valid q x y φ).2.1
    (selected_straightPhysical_middle_physical_support p i hi q x y φ)
  rw [triplePathRetained_phaseFree q x y φ hq hx hy] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- All six real exterior sectors have the exact physical load
signature and normalized modulus bounds. Only the same-colour
distinct endpoints supply PSD gaps and half bounds. -/
theorem straightPhysical_sector_real_data {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex→ℝ) (hr : ∀ u,1≤r u) (t : ℝ) (i : Fin 6) :
    let T := rootAny_loadedStraightPhysicalS p i θ W r t
    let q := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re T
    AnyPhysicalLoadValid (fun j=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2) T ∧
    PathPortBounds (t^2) q ∧
    (straightPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (straightPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2) := by
  let T := rootAny_loadedStraightPhysicalS p i θ W r t
  let q := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re T
  let c (j : Fin 2) := (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  change AnyPhysicalLoadValid c T ∧ PathPortBounds (t^2) q ∧
    (straightPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (straightPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2)
  have hc : c 0=c 1 ↔ straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 :=
    straightPhysicalSectorRetained_colour a b i
  have hb (hi : straightPhysicalActive i) (j l : Fin 2) : ‖T j l‖≤t^2 :=
    rootAny_loadedStraightPhysical_all_entry_bound p i hi θ hθ W hW r hr t j l
  have ha (hi : straightPhysicalActive i) : q.α≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 0 0))
  have hβ (hi : straightPhysicalActive i) : q.β≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 1 1))
  have hkall : ∀ j : Fin 6,straightPhysicalSectorKind j=0∨straightPhysicalSectorKind j=1∨
      straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
  rcases hkall i with hk|hk|hk|hk
  · fin_cases i <;> simp [straightPhysicalSectorKind] at hk
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedStraightPhysicalSame_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inl hk)) hp,
      pathPortBounds_of_same (t^2) q hq (sq_nonneg t) (ha hi) (hβ hi),
      fun _=>hq,fun h=>False.elim ((by decide : (1:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hd,hsk,hq,hb'⟩ := rootAny_loadedStraightPhysicalCross_valid p i hi hk θ hθ W hW r hr t
    have he : c 0≠c 1 := by
      intro h;rcases hc.mp h with e|e <;> rw [hk] at e <;> contradiction
    exact ⟨anyPhysicalLoad_of_cross c T he ⟨hd,hsk⟩,
      pathPortBounds_of_cross (t^2) q hq (ha hi) (hβ hi) hb',
      fun h=>False.elim ((by decide : (2:Fin 4)≠1) (hk.symm.trans h)),
      fun h=>False.elim ((by decide : (2:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedStraightPhysicalCoincident_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inr hk)) hp,
      pathPortBounds_of_coincident (t^2) q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2,
      fun h=>False.elim ((by decide : (3:Fin 4)≠1) (hk.symm.trans h)),fun _=>hq⟩

/-- Genuine original weighted comparison for any closed four-center
straight core, conditional only on the exact scalar determinant
inequality, using strongly weighted smaller-body comparisons. -/
theorem good_loaded_selected_straightPhysical_join_conditional {H : Finset Cell}
    (hAlign : straightPhysicalScalarAlignClaim) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 4) : cellsOf (straightPhysicalCenter a b k)⊆H :=
    straightPhysical_center_full hC k
  have protect (A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (straightPhysicalCenter a b k)) ∧
        ∀ k,unloadedAt A R (straightPhysicalPort a b k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : straightPhysicalCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := straightPhysicalPort_is_center_terminal a b k
      rw [hj]
      have hk := hfull (straightPhysicalPortCenter k)
      generalize he : straightPhysicalCenter a b (straightPhysicalPortCenter k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 6) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 6) (u : Vertex) (hu' : u∈straightPhysicalGlobalSet a b) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hu'
    exact straightPhysical_sector_protected_safe hC p i k
  let ψ := straightPhysicalTreePhase a b θ
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (straightPhysicalTreePotential a b θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hgC := straightPhysicalTreePhase_center_zero a b θ hθ
  have hgP := straightPhysicalTreePhase_port_zero a b θ
  have hr' (u : Vertex) : 1≤r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hle u v)
  have hpos (φ : Vertex→Vertex→ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←loadedShift_pairGauge_det H θ W r (straightPhysicalTreePotential a b θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖≤‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    rootAny_loaded_straightPhysical_full_det_factorization p ψ hψ W hW r hr hc hm t,
    rootAny_loaded_straightPhysical_full_det_factorization p θ₀ hθ₀ W' hW' r' hr' hc' hm' t]
  let S (i : Fin 6) := rootAny_loadedStraightPhysicalS p i ψ W r t
  let S' (i : Fin 6) := rootAny_loadedStraightPhysicalS p i θ₀ W' r' t
  let e (i : Fin 6) := (rootAny_loadedStraightPhysicalD p i ψ W r t).det.re
  let e' (i : Fin 6) := (rootAny_loadedStraightPhysicalD p i θ₀ W' r' t).det.re
  let col (i : Fin 6) (j : Fin 2) := (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hcol (i : Fin 6) : col i 0=col i 1 ↔ straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 :=
    straightPhysicalSectorRetained_colour a b i
  have he (i : Fin 6) : 0<e i :=
    (RCLike.pos_iff.mp (rootAny_loadedStraightPhysicalD_pos p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 6) : 0<e' i :=
    (RCLike.pos_iff.mp (rootAny_loadedStraightPhysicalD_pos p i θ₀ hθ₀ W' hW' r' hr' t)).1
  have hdata (i : Fin 6) := straightPhysical_sector_real_data hC p hpart ψ hψ W hW r hr t i
  have hdata' (i : Fin 6) := straightPhysical_sector_real_data hC p hpart θ₀ hθ₀ W' hW' r' hr' t i
  have hS (i : Fin 6) : AnyPhysicalLoadValid (col i) (S i) := (hdata i).1
  have hS' (i : Fin 6) : AnyPhysicalLoadValid (col i) (S' i) := (hdata' i).1
  have hv0 := (hdata' 0).2.2.1 (by decide)
  have hv1 := (hdata' 5).2.2.1 (by decide)
  have hzero : straightPhysicalSectorShapes S' (fun i=>dataOf (e' i) (S' i)) 0 := by
    intro i
    by_cases h1 : straightPhysicalSectorKind i=1
    · simp only [h1,if_true]
      have hpsd := anyPhysicalLoad_same_psd (col i) _ (hS' i) ((hcol i).mpr (Or.inl h1))
      apply same_shape_of_self_load_compare (e' i) (he' i) (S' i) hpsd
      intro T hT
      exact selected_straightPhysical_same_load_compare p i h1 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
        (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
        (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
    · by_cases h2 : straightPhysicalSectorKind i=2
      · simp only [h1,h2,if_false,if_true]
        have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩ := anyPhysicalLoad_cross_skew (col i) _ (hS' i) hncol
        apply cross_shape_of_self_load_compare (e' i) (he' i) (S' i) hdiag hskew
        exact selected_straightPhysical_cross_load_compare p i h2 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
          (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
          (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht (S' i) hdiag hskew
      · by_cases h3 : straightPhysicalSectorKind i=3
        · simp only [h1,h2,h3,if_false,if_true]
          have hi : straightPhysicalActive i := by rw [straightPhysicalActive,h3];decide
          exact rootAny_loadedStraightPhysicalCoincident_zero_shape p i hi h3 W' hW' r' hr' t
        · simp only [h1,h2,h3,if_false]
          have hk : ∀ j : Fin 6,straightPhysicalSectorKind j=1∨straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
          rcases hk i with h|h|h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (h3 h).elim
  have hmid (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (col i) T) :
      e i*(1+S i+T).det.re≤e' i*(1+S' i+anyRetainedAlignedOutside (straightPhysicalSectorKind i) T).det.re := by
    by_cases h1 : straightPhysicalSectorKind i=1
    · have hT' := anyPhysicalLoad_same_psd (col i) T hT ((hcol i).mpr (Or.inl h1))
      simpa [anyRetainedAlignedOutside,h1] using selected_straightPhysical_same_load_compare p i h1
        (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
        (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
    · by_cases h2 : straightPhysicalSectorKind i=2
      · have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩:=anyPhysicalLoad_cross_skew (col i) _ hT hncol
        simpa [anyRetainedAlignedOutside,h2,alignedOppositePort] using selected_straightPhysical_cross_load_compare p i h2
          (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hdiag hskew
      · by_cases h3 : straightPhysicalSectorKind i=3
        · have hT' := anyPhysicalLoad_same_psd (col i) T hT ((hcol i).mpr (Or.inr h3))
          simpa [anyRetainedAlignedOutside,h3] using selected_straightPhysical_middle_load_compare p i h3
            (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
            (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
        · have hk : ∀ j : Fin 6,straightPhysicalSectorKind j=1∨straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
          rcases hk i with h|h|h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (h3 h).elim
  have H := straightPhysical_compare_all_loaded_conditional hAlign hC ψ hψ hgC hgP t ht e e' S S' hS hS'
    (fun i=>(he i).le) (fun i=>(he' i).le) (fun i=>(hdata' i).2.1)
    hv0.2.2.2.2.1 hv1.2.2.2.2.1 hv0.2.2.2.2.2.2.2 hv1.2.2.2.2.2.2.2
    (fun i hi=>⟨((hdata' i).2.2.2 hi).1,((hdata' i).2.2.2 hi).2.1⟩) hzero hmid
  have hprod (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      ∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i ϕ A R t).det =
        ((∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (rootAny_loadedStraightPhysicalD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


noncomputable section
namespace StraightPathFlux
open ComplexConjugate

/- We encode monomials by products of small primes. The coefficient
   and both directions of a phase are represented separately. -/
def mag (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∏ r ∈ Finset.range 64, f r ^ m.factorization r

def argF (g : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ r ∈ Finset.range 16, (p.factorization r : ℝ) * g r

lemma mag_one (f : ℕ → ℝ) : mag f 1 = 1 := by simp [mag]

lemma mag_mul (f : ℕ → ℝ) (a b : ℕ) : mag f (a*b) = mag f a * mag f b := by
  by_cases ha : a = 0
  · simp [ha,mag]
  by_cases hb : b = 0
  · simp [hb,mag]
  simp [mag,ha,hb,Nat.factorization_mul ha hb,pow_add,Finset.prod_mul_distrib]

lemma mag_pos {f : ℕ → ℝ} (h : ∀ r, 0 ≤ f r) (m : ℕ) : 0 ≤ mag f m := by
  unfold mag
  split
  · exact le_rfl
  exact Finset.prod_nonneg fun r _ => pow_nonneg (h r) _

lemma mag_prime (f : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 64) :
    mag f p = f p := by
  simp [mag,h.ne_zero,h.factorization,Finsupp.single_apply,hp]

lemma arg_one (g : ℕ → ℝ) : argF g 1 = 0 := by simp [argF]

lemma arg_mul (g : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    argF g (a*b) = argF g a + argF g b := by
  simp [argF,Nat.factorization_mul ha hb,add_mul,Finset.sum_add_distrib]

lemma arg_prime (g : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 16) :
    argF g p = g p := by
  simp [argF,h.factorization,Finsupp.single_apply,hp,ite_mul]

structure Note where
  p : ℕ
  q : ℕ

def inc (a b : ℕ) := (a+1)*(b+1)-1

lemma inc_succ (a b : ℕ) : inc a b + 1 = (a+1)*(b+1) :=
  Nat.sub_add_cancel (by nlinarith)

def both (w v : Note) : Note := ⟨inc w.p v.p,inc w.q v.q⟩
def ang (g : ℕ → ℝ) (w : Note) : ℝ := argF g (w.p+1) - argF g (w.q+1)
def nilNote : Note := ⟨0,0⟩
lemma ang_nil (g : ℕ → ℝ) : ang g nilNote = 0 := by simp [ang,nilNote]
lemma ang_both (g : ℕ → ℝ) (w v : Note) : ang g (both w v) = ang g w + ang g v := by
  simp only [ang,both,inc_succ,arg_mul g (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]
  ring

def harm (g : ℕ → ℝ) (w : Note) : ℝ := 1 - Real.cos (ang g w)
lemma harm_nn (g : ℕ → ℝ) (w : Note) : 0 ≤ harm g w :=
  sub_nonneg.mpr (Real.cos_le_one _)

def wave (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]
lemma wave_re (x : ℝ) : (wave x).re = Real.cos x := by
  simp [wave, Complex.exp_mul_I, ← Complex.ofReal_cos]
lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by simp [wave]

lemma dist_wave (x : ℝ) : ‖1-wave x‖^2 = 2*(1-Real.cos x) := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm (wave x), wave_norm]
  simp [wave_re]
  ring

lemma harm_two (g : ℕ → ℝ) (w v : Note) :
    harm g (both w v) ≤ 2*(harm g w + harm g v) := by
  have t := dist_triangle (1:ℂ) (wave (ang g w)) (wave (ang g (both w v)))
  simp only [dist_eq_norm] at t
  rw [ang_both,wave_add] at t
  rw [show wave (ang g w)-wave (ang g w)*wave (ang g v) =
       wave (ang g w)*(1-wave (ang g v)) by ring,norm_mul,wave_norm,one_mul,← wave_add,
       ← ang_both] at t
  unfold harm
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2,dist_wave (ang g w), dist_wave (ang g v),
    dist_wave (ang g (both w v)),sq_nonneg (‖1-wave (ang g w)‖-‖1-wave (ang g v)‖)]

def shortNote (w : Note) : Note :=
  let r := Nat.gcd (w.p+1) (w.q+1)
  let p := (w.p+1)/r - 1
  let q := (w.q+1)/r - 1
  if p < q then ⟨q,p⟩ else ⟨p,q⟩

lemma arg_reduce (g : ℕ → ℝ) {p d : ℕ} (h : d ∣ p+1) :
    argF g ((p+1)/d-1+1) + argF g d = argF g (p+1) := by
  have h1 : (p+1)/d*d = p+1 := Nat.div_mul_cancel h
  have ha : (p+1)/d ≠ 0 := by intro hn; rw [hn,zero_mul] at h1; omega
  have hb : d ≠ 0 := by intro hn; rw [hn,mul_zero] at h1; omega
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha), ← arg_mul _ ha hb,h1]

lemma harm_short (g : ℕ → ℝ) (w : Note) : harm g (shortNote w) = harm g w := by
  have e : argF g ((w.p+1)/Nat.gcd (w.p+1) (w.q+1)-1+1) -
      argF g ((w.q+1)/Nat.gcd (w.p+1) (w.q+1)-1+1) = ang g w := by
    unfold ang
    linarith [arg_reduce g (Nat.gcd_dvd_left (w.p+1) (w.q+1)),
      arg_reduce g (Nat.gcd_dvd_right (w.p+1) (w.q+1))]
  unfold harm shortNote
  dsimp only
  split
  · simp only [ang] at e ⊢
    rw [← Real.cos_neg (_ - _),neg_sub,e]
  · simp only [ang] at e ⊢
    rw [e]

end StraightPathFlux

namespace StraightPathFlux

structure Term where
  m : ℕ
  w : Note
  c : ℤ

def unitT : Term := ⟨1,nilNote,1⟩
def times (a b : Term) : Term := ⟨a.m*b.m,both a.w b.w,a.c*b.c⟩

def eval (f g : ℕ → ℝ) (a : Term) : ℂ :=
  (a.c:ℂ) * (mag f a.m:ℂ) * wave (ang g a.w)
def price (f g : ℕ → ℝ) (a : Term) : ℝ :=
  (a.c:ℝ) * mag f a.m * harm g a.w

lemma eval_times (f g : ℕ → ℝ) (x y : Term) :
    eval f g (times x y) = eval f g x * eval f g y := by
  simp only [eval,times,ang_both,wave_add,mag_mul,Complex.ofReal_mul,Int.cast_mul]
  ring

lemma eval_one (f g : ℕ → ℝ) : eval f g unitT = 1 := by
  simp [unitT,eval,mag_one,ang_nil,wave_zero]

lemma real_gap (f g : ℕ → ℝ) (t : Term) :
    (eval f 0 t).re - (eval f g t).re = price f g t := by
  have h : ang 0 t.w = 0 := by simp [ang,argF]
  rw [eval,eval,h,wave_zero,mul_one]
  simp [price,Complex.mul_re,Complex.mul_im,wave_re,harm]
  ring

def rowVal (f g : ℕ → ℝ) : List Term → ℝ
  | [] => 0
  | x::xs => price f g x + rowVal f g xs

def matchKey (x y : Term) : Bool :=
  x.m == y.m && x.w.p == y.w.p && x.w.q == y.w.q
def precedes (x y : Term) : Bool :=
  if x.m == y.m then
    if x.w.p == y.w.p then x.w.q < y.w.q else x.w.p < y.w.p
  else x.m < y.m

def tally (a b : Term) : Term := ⟨a.m,a.w,a.c+b.c⟩
lemma price_tally (f g : ℕ → ℝ) (a b : Term) (h : matchKey a b = true) :
    price f g (tally a b) = price f g a + price f g b := by
  rcases a with ⟨m,⟨p,q⟩,c⟩
  rcases b with ⟨n,⟨r,s⟩,d⟩
  simp only [matchKey,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  simp [price,tally,add_mul]

def insertRun (x : Term) (xs : List Term) (next : List Term → List Term) :
    List Term → List Term
  | [] => x :: xs
  | y::ys =>
    if matchKey x y then tally x y :: next ys
    else if precedes x y then x :: next (y :: ys)
    else y :: insertRun x xs next ys

def meld : List Term → List Term → List Term
  | [] => id
  | x::xs => insertRun x xs (meld xs)

lemma rowVal_meld (f g : ℕ → ℝ) (xs ys : List Term) :
    rowVal f g (meld xs ys) = rowVal f g xs + rowVal f g ys := by
  induction xs generalizing ys with
  | nil => simp [meld,rowVal]
  | cons x xs ih =>
    rw [meld,rowVal]
    induction ys with
    | nil => simp [insertRun,rowVal]
    | cons y ys iy =>
      rw [insertRun]
      split
      · next he => rw [rowVal,price_tally f g x y he,ih,rowVal]; ring
      · split
        · rw [rowVal,ih]; ring
        · rw [rowVal,iy,rowVal]; ring

def pulse (a : Term) : List Term :=
  if a.w.p == a.w.q then [] else [⟨a.m,shortNote a.w,a.c⟩]
lemma rowVal_pulse (f g : ℕ → ℝ) (a : Term) :
    rowVal f g (pulse a) = price f g a := by
  unfold pulse
  split
  · next h =>
      have he := beq_iff_eq.mp h
      simp [rowVal,price,harm,ang,he]
  · simp [rowVal,price,harm_short]

def pass : List Term → Bool
  | [] => true
  | t::ts => decide (0 ≤ t.c) && pass ts
lemma pass_sound {f : ℕ → ℝ} (hf : ∀ n,0 ≤ f n) (g : ℕ → ℝ)
    (l : List Term) (h : pass l = true) : 0 ≤ rowVal f g l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (t.c:ℝ) by exact_mod_cast h.1)
      (mag_pos hf t.m)) (harm_nn g t.w)) (ih h.2)

end StraightPathFlux

namespace StraightPathFlux
open Matrix

inductive Expr where
  | empty
  | one
  | add : Expr → Expr → Expr
  | scale : Term → Expr → Expr

def value (f g : ℕ → ℝ) : Expr → ℂ
  | .empty => 0
  | .one => 1
  | .add a b => value f g a + value f g b
  | .scale t a => eval f g t * value f g a

def tabulate : Expr → Term → List Term
  | .empty, _ => []
  | .one, t => pulse t
  | .add a b, t => meld (tabulate a t) (tabulate b t)
  | .scale s a, t => tabulate a (times t s)

lemma tabulate_sound (f g : ℕ → ℝ) (e : Expr) (t : Term) :
    rowVal f g (tabulate e t) =
      (eval f 0 t * value f 0 e).re - (eval f g t * value f g e).re := by
  induction e generalizing t with
  | empty => simp [tabulate,rowVal,value]
  | one => simp only [tabulate,rowVal_pulse,value,mul_one,real_gap]
  | add a b ia ib =>
    simp only [tabulate,rowVal_meld,ia,ib,value,mul_add,Complex.add_re]
    ring
  | scale s a ih =>
    simp only [tabulate,ih,eval_times,value,mul_assoc]

def entryVal (f g : ℕ → ℝ) : List Term → ℂ
  | [] => 0
  | a::l => eval f g a + entryVal f g l

def expand (e : Expr) : List Term → Expr
  | [] => .empty
  | a::l => .add (.scale a e) (expand e l)

lemma value_expand (f g : ℕ → ℝ) (e : Expr) (l : List Term) :
    value f g (expand e l) = entryVal f g l * value f g e := by
  induction l with
  | nil => simp [entryVal,expand,value]
  | cons a l ih => simp only [entryVal,expand,value,ih,add_mul]

def columns : (n : ℕ) → (Fin n → Expr) → Expr
  | 0, _ => .empty
  | n+1, h => .add (h 0) (columns n (fun i => h i.succ))

lemma value_columns (f g : ℕ → ℝ) (n : ℕ) (h : Fin n → Expr) :
    value f g (columns n h) = ∑ i, value f g (h i) := by
  induction n with
  | zero => simp [columns,value]
  | succ n ih => rw [columns,value,ih,Fin.sum_univ_succ]

def weight (n : ℕ) : Term := ⟨1,nilNote,(-1:ℤ)^n⟩
lemma eval_weight (f g : ℕ → ℝ) (n : ℕ) :
    eval f g (weight n) = (-1:ℂ)^n := by
  simp [weight,eval,mag_one,ang_nil,wave_zero]

def unfoldDet : (n : ℕ) → (Fin n → Fin n → List Term) → Expr
  | 0, _ => .one
  | n+1, A => columns (n+1) fun j =>
    expand (.scale (weight j.val) (unfoldDet n (fun r s => A r.succ (j.succAbove s)))) (A 0 j)

lemma value_det (f g : ℕ → ℝ) (n : ℕ) (A : Fin n → Fin n → List Term) :
    value f g (unfoldDet n A) =
      (Matrix.of fun i j => entryVal f g (A i j)).det := by
  induction n with
  | zero => simp [unfoldDet,value]
  | succ n ih =>
    rw [unfoldDet,value_columns,Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [value_expand,value,eval_weight,ih]
    change _ = (-1:ℂ)^i.val * entryVal f g (A 0 i) *
      (Matrix.of fun j k => entryVal f g (A j.succ (i.succAbove k))).det
    ring

end StraightPathFlux

namespace StraightPathFlux

def pathTable : Fin 10 → Fin 10 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [⟨2,⟨0,0⟩,1⟩], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], []],
    ![[], [], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨1,⟨0,0⟩,1⟩, ⟨12,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩], [⟨44,⟨2,0⟩,1⟩], [⟨28,⟨1,0⟩,-1⟩], [], [], []],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [⟨44,⟨0,2⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩, ⟨52,⟨0,0⟩,1⟩], [], [⟨76,⟨4,0⟩,-1⟩], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨28,⟨0,1⟩,-1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨20,⟨0,0⟩,1⟩, ⟨92,⟨0,0⟩,1⟩], [], [⟨124,⟨6,0⟩,-1⟩], []],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨76,⟨0,4⟩,1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨68,⟨0,0⟩,1⟩, ⟨164,⟨0,0⟩,1⟩], [], [⟨188,⟨12,0⟩,-1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], [⟨124,⟨0,6⟩,1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨116,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩], [⟨148,⟨10,0⟩,1⟩]],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [⟨188,⟨0,12⟩,-1⟩], [⟨148,⟨0,10⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩, ⟨172,⟨0,0⟩,1⟩]]]

def target : Expr := unfoldDet 10 pathTable
def factor : Term := ⟨1,nilNote,1⟩
def original : List Term := tabulate target factor

end StraightPathFlux

namespace StraightPathFlux

def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (15,53,49)
  | _ => (1763,59,2209)

def bound : ℕ → ℕ × ℕ × ℕ
  | 0 => (7,1,2)
  | 1 => (11,1,1)
  | 2 => (19,1,1)
  | 3 => (31,1,1)
  | 4 => (37,1,1)
  | 5 => (47,1,2)
  | 6 => (49,5,1)
  | 7 => (361,13,1)
  | 8 => (361,17,1)
  | 9 => (961,23,1)
  | 10 => (961,29,1)
  | 11 => (2209,41,1)
  | 12 => (49,15,1)
  | _ => (2209,1763,1)

lemma bound_one (i : ℕ) : 1 ≤ (bound i).2.2 := by
  unfold bound
  split <;> decide

structure Valid (f : ℕ → ℝ) : Prop where
  pos : ∀ r, 0 ≤ f r
  eq : ∀ i, mag f (rule i).1 = mag f (rule i).2.1 + mag f (rule i).2.2
  le : ∀ i, ((bound i).2.2:ℝ) * mag f (bound i).1 ≤ mag f (bound i).2.1

/- A chain of elementary bounds witnesses a comparison between
   monomials. It never divides by a real parameter. -/
def follows (m n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => m == n
  | (i,r)::l => (m == r*(bound i).1) && follows (r*(bound i).2.1) n l

lemma follows_ok {f : ℕ → ℝ} (h : Valid f) {m n : ℕ} {l : List (ℕ × ℕ)}
    (a : follows m n l = true) : mag f m ≤ mag f n := by
  induction l generalizing m with
  | nil =>
    simp [follows] at a
    rw [a]
  | cons t l ih =>
    rcases t with ⟨i,r⟩
    simp only [follows,Bool.and_eq_true,beq_iff_eq] at a
    apply le_trans _ (ih a.2)
    rw [a.1,mag_mul,mag_mul]
    apply mul_le_mul_of_nonneg_left _ (mag_pos h.pos r)
    apply le_trans _ (h.le i)
    exact le_mul_of_one_le_left (mag_pos h.pos _) (by exact_mod_cast bound_one i)

lemma mean_bound {m x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : m*m ≤ x*y) : 2*m ≤ x+y := by
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  nlinarith only [h,sq_nonneg (x-y)]

inductive Move where
  | sub : ℕ → ℕ → Note → ℤ → Move
  | drop : ℕ → ℕ → Note → ℕ → Move
  | pair : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Note → ℕ → Move
  | split2 : ℕ → Note → Note → ℕ → Move

def term (m : ℕ) (w : Note) (c : ℤ) := pulse ⟨m,w,c⟩

def lines : Move → List Term
  | .sub i m w c =>
      meld (term (m*(rule i).1) w (-c))
        (meld (term (m*(rule i).2.1) w c) (term (m*(rule i).2.2) w c))
  | .drop i m w c =>
      meld (term (m*(bound i).1) w ((c:ℤ)*(bound i).2.2))
           (term (m*(bound i).2.1) w (-(c:ℤ)))
  | .pair m x y l w c =>
      if follows (m*m) (x*y) l then
        meld (term m w (2*(c:ℤ))) (meld (term x w (-(c:ℤ))) (term y w (-(c:ℤ))))
      else []
  | .split2 m w v c =>
      meld (term m (both w v) c)
        (meld (term m w (-2*(c:ℤ))) (term m v (-2*(c:ℤ))))

lemma rowVal_term (f g : ℕ → ℝ) (m : ℕ) (w : Note) (c : ℤ) :
    rowVal f g (term m w c) = (c:ℝ) * mag f m * harm g w := rowVal_pulse _ _ _

lemma lines_ok {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) (x : Move) :
    rowVal f g (lines x) ≤ 0 := by
  cases x with
  | sub i m w c =>
      simp only [lines,rowVal_meld,rowVal_term,mag_mul,h.eq,Int.cast_neg]
      exact le_of_eq (by ring)
  | drop i m w c =>
      simp only [lines,rowVal_meld,rowVal_term,mag_mul,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
      have k := mul_le_mul_of_nonneg_left (h.le i)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mag_pos h.pos m)) (harm_nn g w))
      linarith only [k]
  | pair m x y l w c =>
      rw [lines]
      split
      · rename_i e
        have p := follows_ok h e
        rw [mag_mul,mag_mul] at p
        have k := mul_le_mul_of_nonneg_left
          (mean_bound (mag_pos h.pos x) (mag_pos h.pos y) p)
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (harm_nn g w))
        simp only [rowVal_meld,rowVal_term,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_ofNat]
        linarith only [k]
      · exact (le_refl 0 : (0:ℝ) ≤ 0)
  | split2 m w v c =>
      simp only [lines,rowVal_meld,rowVal_term,Int.cast_mul,Int.cast_natCast,Int.cast_neg,
        Int.cast_ofNat]
      have k := mul_le_mul_of_nonneg_left (harm_two g w v)
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mag_pos h.pos m))
      linarith only [k]

inductive ProofTree where
  | leaf : List Move → ProofTree
  | branch : ProofTree → ProofTree → ProofTree

def moves : List Move → List Term
  | [] => []
  | x::xs => meld (lines x) (moves xs)

def totals : ProofTree → List Term
  | .leaf l => moves l
  | .branch u v => meld (totals u) (totals v)

lemma moves_ok {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) (l : List Move) :
    rowVal f g (moves l) ≤ 0 := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [moves,rowVal_meld]
    exact add_nonpos (lines_ok h g x) ih

lemma totals_ok {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) (p : ProofTree) :
    rowVal f g (totals p) ≤ 0 := by
  induction p with
  | leaf l => exact moves_ok h g l
  | branch u v i j =>
    rw [totals,rowVal_meld]
    exact add_nonpos i j

end StraightPathFlux

namespace StraightPathFlux

def budget : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 12032 ⟨12,0⟩ 2,
      .sub 0 9728 ⟨4,0⟩ 2,
      .sub 0 529408 ⟨12,0⟩ 2,
      .sub 0 625664 ⟨12,0⟩ 2,
      .sub 0 1395712 ⟨12,0⟩ 2,
      .sub 0 37888 ⟨10,0⟩ 2,
      .sub 0 1780736 ⟨12,0⟩ 2,
      .sub 0 48128 ⟨12,0⟩ 8])
    (.leaf [.sub 0 38912 ⟨4,0⟩ 4,
      .sub 0 1128448 ⟨4,0⟩ 2,
      .sub 0 1439744 ⟨4,0⟩ 4,
      .sub 0 1673216 ⟨4,0⟩ 2,
      .sub 0 1828864 ⟨64,0⟩ 2,
      .sub 0 61411328 ⟨12,0⟩ 2,
      .sub 0 1667072 ⟨10,0⟩ 2,
      .sub 0 78352384 ⟨12,0⟩ 2]))
    (.branch
    (.leaf [.sub 0 2117632 ⟨12,0⟩ 6,
      .sub 0 72577024 ⟨12,0⟩ 2,
      .sub 0 1970176 ⟨10,0⟩ 2,
      .sub 0 92598272 ⟨12,0⟩ 2,
      .sub 0 2502656 ⟨12,0⟩ 6,
      .sub 0 2576384 ⟨10,0⟩ 2,
      .sub 0 5582848 ⟨12,0⟩ 6,
      .sub 0 6213632 ⟨10,0⟩ 2])
    (.leaf [.sub 0 7122944 ⟨12,0⟩ 6,
      .sub 0 7122944 ⟨10,12⟩ 2,
      .sub 0 192512 ⟨12,0⟩ 4,
      .sub 0 4513792 ⟨4,0⟩ 2,
      .sub 0 167010304 ⟨4,0⟩ 2,
      .sub 0 194093056 ⟨4,0⟩ 2,
      .sub 0 212148224 ⟨64,0⟩ 2,
      .sub 0 5758976 ⟨4,10⟩ 2])))
    (.branch
    (.branch
    (.leaf [.sub 0 5758976 ⟨4,0⟩ 6,
      .sub 0 247635968 ⟨4,0⟩ 2,
      .sub 0 270671872 ⟨64,10⟩ (-2),
      .sub 0 270671872 ⟨64,0⟩ 2,
      .sub 0 6692864 ⟨4,0⟩ 4,
      .sub 0 7315456 ⟨64,0⟩ 4,
      .sub 0 113360896 ⟨10,0⟩ 2,
      .sub 0 245645312 ⟨12,0⟩ 4])
    (.leaf [.sub 0 273399808 ⟨10,0⟩ 2,
      .sub 0 313409536 ⟨12,0⟩ 4,
      .sub 0 313409536 ⟨10,12⟩ 2,
      .sub 0 133971968 ⟨10,0⟩ 2,
      .sub 0 290308096 ⟨12,0⟩ 4,
      .sub 0 323108864 ⟨10,0⟩ 2,
      .sub 0 370393088 ⟨12,0⟩ 4,
      .sub 0 370393088 ⟨10,12⟩ 2]))
    (.branch
    (.leaf [.sub 0 218841088 ⟨10,0⟩ 2,
      .sub 0 22331392 ⟨12,0⟩ 2,
      .sub 0 28491776 ⟨12,0⟩ 2,
      .sub 0 668041216 ⟨4,0⟩ 2,
      .sub 0 776372224 ⟨4,0⟩ 2,
      .sub 0 848592896 ⟨64,0⟩ 2,
      .sub 0 990543872 ⟨4,0⟩ 2,
      .sub 0 1082687488 ⟨64,0⟩ 2])
    (.branch
    (.leaf [.sub 1 1792 ⟨1,0⟩ 2,
      .sub 1 15872 ⟨6,0⟩ 2,
      .sub 1 78848 ⟨1,0⟩ 2,
      .sub 1 93184 ⟨1,0⟩ 2])
    (.leaf [.sub 1 207872 ⟨1,0⟩ 2,
      .sub 1 265216 ⟨1,0⟩ 2,
      .sub 1 7168 ⟨1,0⟩ 8,
      .sub 1 11264 ⟨2,0⟩ 2,
      .sub 1 190464 ⟨6,0⟩ 2])))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 444416 ⟨13,0⟩ 2,
      .sub 1 698368 ⟨6,0⟩ 4,
      .sub 1 825344 ⟨6,0⟩ 2,
      .sub 1 63488 ⟨6,0⟩ 4,
      .sub 1 225280 ⟨2,0⟩ 2,
      .sub 1 9146368 ⟨1,0⟩ 2,
      .sub 1 11669504 ⟨1,0⟩ 2,
      .sub 1 315392 ⟨1,2⟩ 2])
    (.leaf [.sub 1 315392 ⟨1,0⟩ 6,
      .sub 1 10809344 ⟨1,0⟩ 2,
      .sub 1 13791232 ⟨1,0⟩ 2,
      .sub 1 372736 ⟨1,0⟩ 6,
      .sub 1 831488 ⟨1,0⟩ 6,
      .sub 1 1060864 ⟨1,0⟩ 6,
      .sub 1 28672 ⟨1,0⟩ 4,
      .sub 1 1036288 ⟨2,0⟩ 2]))
    (.branch
    (.leaf [.sub 1 1306624 ⟨2,0⟩ 2,
      .sub 1 1667072 ⟨2,0⟩ 2,
      .sub 1 8380416 ⟨6,0⟩ 2,
      .sub 1 9904128 ⟨6,0⟩ 2,
      .sub 1 761856 ⟨6,0⟩ 4,
      .sub 1 19554304 ⟨13,2⟩ (-2),
      .sub 1 19554304 ⟨13,0⟩ 2,
      .sub 1 23109632 ⟨13,0⟩ 2])
    (.leaf [.sub 1 1777664 ⟨13,0⟩ 4,
      .sub 1 36315136 ⟨6,0⟩ 2,
      .sub 1 2793472 ⟨6,0⟩ 6,
      .sub 1 2793472 ⟨2,6⟩ 2,
      .sub 1 3301376 ⟨6,0⟩ 2,
      .sub 1 26132480 ⟨2,0⟩ 2,
      .sub 1 33341440 ⟨2,0⟩ 2,
      .sub 1 36585472 ⟨1,2⟩ 2])))
    (.branch
    (.branch
    (.leaf [.sub 1 36585472 ⟨1,0⟩ 4,
      .sub 1 46678016 ⟨1,2⟩ 2,
      .sub 1 46678016 ⟨1,0⟩ 4,
      .sub 1 1261568 ⟨1,0⟩ 2,
      .sub 1 43237376 ⟨1,0⟩ 4,
      .sub 1 55164928 ⟨1,0⟩ 4,
      .sub 1 1490944 ⟨1,0⟩ 2,
      .sub 1 120209408 ⟨2,0⟩ 2])
    (.leaf [.sub 1 153370624 ⟨2,0⟩ 2,
      .sub 1 173195264 ⟨2,0⟩ 2,
      .sub 1 33521664 ⟨6,0⟩ 2,
      .sub 1 39616512 ⟨6,0⟩ 2,
      .sub 1 78217216 ⟨13,0⟩ 2,
      .sub 1 92438528 ⟨13,0⟩ 2,
      .sub 1 145260544 ⟨6,0⟩ 2,
      .split2 1222144 ⟨0,2⟩ ⟨13,0⟩ 2]))
    (.branch
    (.leaf [.split2 16916992 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 203003904 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 338339840 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 83105792 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 4888576 ⟨0,2⟩ ⟨13,0⟩ 4,
      .split2 180877312 ⟨6,2⟩ ⟨1,0⟩ 2,
      .split2 200431616 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 210208768 ⟨0,2⟩ ⟨13,0⟩ 2])
    (.branch
    (.leaf [.split2 15837184 ⟨0,10⟩ ⟨14,0⟩ 2,
      .split2 744347648 ⟨12,10⟩ ⟨4,0⟩ 2,
      .split2 25839616 ⟨0,76⟩ ⟨2,0⟩ 2,
      .split2 1556363264 ⟨0,10⟩ ⟨64,0⟩ 2])
    (.leaf [.split2 67667968 ⟨0,10⟩ ⟨64,0⟩ 4,
      .split2 185765888 ⟨6,14⟩ ⟨1,0⟩ 2,
      .split2 6873337856 ⟨76,4⟩ ⟨1,2⟩ 2,
      .split2 46149554176 ⟨12,0⟩ ⟨14,76⟩ 2,
      .split2 4195414016 ⟨12,10⟩ ⟨4,6⟩ 2]))))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 18676359168 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 812015616 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 316743680 ⟨4,0⟩ ⟨2,10⟩ 2,
      .split2 14886952960 ⟨12,0⟩ ⟨4,10⟩ 2,
      .split2 1353359360 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 332423168 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 12299657216 ⟨6,2⟩ ⟨1,0⟩ 2,
      .split2 14294196224 ⟨0,2⟩ ⟨13,0⟩ 2])
    (.leaf [.split2 443441152 ⟨10,0⟩ ⟨1,14⟩ 2,
      .split2 723509248 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 29663879168 ⟨6,0⟩ ⟨1,2⟩ 2,
      .split2 801726464 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 840835072 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 919052288 ⟨6,12⟩ ⟨1,2⟩ 2,
      .split2 919052288 ⟨90,0⟩ ⟨1,2⟩ 2,
      .split2 1153703936 ⟨0,2⟩ ⟨13,0⟩ 2]))
    (.branch
    (.leaf [.split2 1894703104 ⟨10,12⟩ ⟨1,4⟩ 2,
      .split2 1894703104 ⟨12,10⟩ ⟨9,0⟩ 2,
      .split2 1757093888 ⟨0,76⟩ ⟨2,0⟩ 2,
      .split2 1457020928 ⟨0,10⟩ ⟨14,0⟩ 2,
      .split2 68479983616 ⟨12,10⟩ ⟨4,0⟩ 2,
      .split2 2977390592 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 4237697024 ⟨0,76⟩ ⟨2,0⟩ 2,
      .split2 4857847808 ⟨12,76⟩ ⟨2,0⟩ 2])
    (.leaf [.split2 6225453056 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 14345609216 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 50344968192 ⟨12,0⟩ ⟨4,76⟩ 2,
      .split2 27493351424 ⟨6,14⟩ ⟨1,0⟩ 2,
      .split2 27493351424 ⟨76,4⟩ ⟨1,2⟩ 2,
      .split2 27493351424 ⟨0,14⟩ ⟨153,0⟩ 2,
      .split2 31951732736 ⟨6,14⟩ ⟨1,0⟩ 2,
      .split2 34923986944 ⟨6,194⟩ ⟨1,0⟩ 2])))
    (.branch
    (.branch
    (.leaf [.split2 117471592448 ⟨0,12⟩ ⟨153,4⟩ 2,
      .split2 184598216704 ⟨12,10⟩ ⟨4,6⟩ 2,
      .split2 184598216704 ⟨12,0⟩ ⟨14,76⟩ 2,
      .split2 184598216704 ⟨0,6⟩ ⟨194,10⟩ 2,
      .pair 1222144 14080 10824704 [(6,30482366464)] ⟨2,0⟩ 2,
      .drop 1 111104 ⟨13,0⟩ 2,
      .pair 16916992 388352 13677568 [(11,129553924096)] ⟨10,0⟩ 2,
      .drop 4 457216 ⟨64,0⟩ 2])
    (.leaf [.pair 203003904 4660224 164130816 [(11,18655765069824)] ⟨10,0⟩ 2,
      .drop 4 5486592 ⟨64,0⟩ 2,
      .pair 338339840 7767040 273551360 [(11,51821569638400)] ⟨10,0⟩ 2,
      .drop 4 9144320 ⟨64,0⟩ 2,
      .pair 83105792 957440 736079872 [(6,140950462529536)] ⟨2,0⟩ 2,
      .drop 1 7555072 ⟨13,0⟩ 2,
      .pair 4888576 56320 43298816 [(6,487717863424)] ⟨2,0⟩ 4,
      .drop 1 444416 ⟨13,0⟩ 2]))
    (.branch
    (.leaf [.pair 180877312 84603904 11669504 [(10,34044330901504)] ⟨1,0⟩ 2,
      .drop 0 25839616 ⟨2,6⟩ 2,
      .pair 200431616 2309120 1775251456 [(6,819853728415744)] ⟨2,0⟩ 2,
      .drop 1 18221056 ⟨13,0⟩ 2,
      .pair 210208768 2421760 1861849088 [(6,901790329470976)] ⟨2,0⟩ 2,
      .drop 1 19109888 ⟨13,0⟩ 2,
      .pair 15837184 416768 601812992 [] ⟨10,0⟩ 2,
      .drop 5 15837184 ⟨4,0⟩ 2])
    (.branch
    (.leaf [.pair 744347648 19588096 1018580992 [(7,1534774019620864)] ⟨10,12⟩ 2,
      .pair 25839616 416768 1602056192 [] ⟨2,0⟩ 2,
      .pair 1556363264 35728384 1258336256 [(11,1096544413548544)] ⟨10,0⟩ 2,
      .drop 4 42063872 ⟨64,0⟩ 2])
    (.leaf [.pair 67667968 1553408 54710272 [(11,2072862785536)] ⟨10,0⟩ 4,
      .drop 4 1828864 ⟨64,0⟩ 2,
      .pair 185765888 78848 621953024 [(10,35909433032704),(8,2884691296256)] ⟨1,0⟩ 2,
      .drop 0 26537984 ⟨14,6⟩ 2,
      .drop 1 624848896 ⟨4,76⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.leaf [.drop 0 89264128 ⟨4,76⟩ 2,
      .drop 3 221720576 ⟨1,2⟩ 4,
      .drop 2 11669504 ⟨1,2⟩ 4,
      .drop 5 981905408 ⟨14,76⟩ 2,
      .drop 3 1488695296 ⟨12,0⟩ 4,
      .drop 2 78352384 ⟨12,0⟩ 4,
      .pair 4195414016 1780736 8519041024 [(9,18315815572996096),(7,1166935618224128)] ⟨10,12⟩ 2,
      .drop 5 89264128 ⟨4,6⟩ 2])
    (.leaf [.pair 18676359168 428740608 15100035072 [(11,157902395550990336)] ⟨10,0⟩ 2,
      .drop 4 504766464 ⟨64,0⟩ 2,
      .pair 812015616 18640896 656523264 [(11,298492241117184)] ⟨10,0⟩ 2,
      .pair 316743680 8335360 566804480 [(8,277912905318400)] ⟨2,10⟩ 2,
      .pair 14886952960 5092904960 1567047680 [(7,613909607848345600)] ⟨12,0⟩ 2,
      .drop 5 316743680 ⟨4,10⟩ 2,
      .pair 1353359360 31068160 1094205440 [(11,829145114214400)] ⟨10,0⟩ 2,
      .pair 332423168 3829760 2944319488 [(6,2255207400472576)] ⟨2,0⟩ 2]))
    (.branch
    (.leaf [.pair 12299657216 5753065472 793526272 [(10,157420986088554496)] ⟨1,0⟩ 2,
      .drop 0 1757093888 ⟨2,6⟩ 2,
      .pair 14294196224 164679680 126605737984 [(6,4169878483473793024)] ⟨2,0⟩ 2,
      .drop 1 1299472384 ⟨13,0⟩ 2,
      .pair 443441152 5001216 12036259840 [(12,4013062352797696)] ⟨10,0⟩ 2,
      .pair 723509248 8335360 6408224768 [(6,10682972080439296)] ⟨2,0⟩ 2,
      .drop 0 4237697024 ⟨6,0⟩ 2,
      .pair 29663879168 478449664 55500161024 [(10,915656323926851584)] ⟨1,2⟩ 2])
    (.branch
    (.leaf [.pair 801726464 9236480 7101005824 [(6,13117659654651904)] ⟨2,0⟩ 2,
      .pair 840835072 9687040 7447396352 [(6,14428645271535616)] ⟨2,0⟩ 2,
      .pair 919052288 13561856 1500004352 [(13,382370804924416),(10,701477345558528)] ⟨1,2⟩ 2,
      .drop 0 131293184 ⟨6,12⟩ 2])
    (.leaf [.pair 919052288 12931072 1573175296 [(13,382370804924416),(10,701477345558528)] ⟨1,2⟩ 2,
      .drop 0 131293184 ⟨90,0⟩ 2,
      .pair 1153703936 13291520 10218520576 [(6,27163934121263104)] ⟨2,0⟩ 2,
      .drop 1 104882176 ⟨13,0⟩ 2,
      .drop 5 40312832 ⟨1,4⟩ 2]))))
    (.branch
    (.branch
    (.leaf [.pair 1894703104 35614720 1111179264 [(12,73263262291984384),(7,3044179873628160)] ⟨10,12⟩ 2,
      .pair 1894703104 21368832 1851965440 [(12,73263262291984384),(7,3044179873628160)] ⟨10,12⟩ 2,
      .drop 5 40312832 ⟨9,0⟩ 2,
      .pair 1757093888 28340224 108939821056 [] ⟨2,0⟩ 2,
      .pair 1457020928 38342656 55366795264 [] ⟨10,0⟩ 2,
      .drop 5 1457020928 ⟨4,0⟩ 2,
      .pair 68479983616 1802104832 93709451264 [(7,12990327302070992896)] ⟨10,12⟩ 2,
      .pair 2977390592 68349952 2407251968 [(11,4013062352797696)] ⟨10,0⟩ 2])
    (.leaf [.pair 4237697024 68349952 6288195584 [(9,18686863753609216)] ⟨2,0⟩ 2,
      .pair 4857847808 71684096 262737215488 [(13,10682972080439296)] ⟨2,0⟩ 2,
      .pair 6225453056 142913536 5033345024 [(11,17544710616776704)] ⟨10,0⟩ 2,
      .pair 14345609216 329322496 11598577664 [(11,93162745033129984)] ⟨10,0⟩ 2,
      .drop 4 387719168 ⟨64,0⟩ 2,
      .drop 5 1071169536 ⟨4,76⟩ 2,
      .pair 50344968192 1111179264 2220048384 [(7,7021096460535988224),(4,2466871729377509376)] ⟨12,0⟩ 2,
      .pair 27493351424 793526272 1353662464 [(10,786560221148348416),(8,63186278153191424)] ⟨1,0⟩ 2]))
    (.branch
    (.leaf [.drop 0 3927621632 ⟨14,6⟩ 2,
      .drop 0 3927621632 ⟨4,76⟩ 2,
      .pair 27493351424 316743680 243512541184 [(6,15426211684154343424)] ⟨14,0⟩ 2,
      .pair 27493351424 793526272 1353662464 [(10,786560221148348416),(8,63186278153191424)] ⟨1,2⟩ 2,
      .pair 27493351424 723509248 49198628864 [(8,2093862527766102016)] ⟨153,0⟩ 2,
      .pair 31951732736 1573175296 1780301824 [(10,1062344666839515136),(1,2800726848940539904)] ⟨1,0⟩ 2,
      .drop 0 4564533248 ⟨14,6⟩ 2,
      .drop 0 4989140992 ⟨194,6⟩ 2])
    (.branch
    (.leaf [.pair 34923986944 922206208 1500004352 [(13,552143442310856704),(10,1012933286986514432),(8,81371372084789248)] ⟨1,0⟩ 2,
      .drop 5 2499395584 ⟨153,4⟩ 2,
      .pair 117471592448 1965932544 1851965440 [(12,281623980250387972096),(9,4395795737519063040),(7,280064548373790720)] ⟨12,0⟩ 2,
      .drop 5 3927621632 ⟨4,6⟩ 2])
    (.leaf [.pair 184598216704 4074323968 7208419328 [(9,35459418949320441856),(7,2259187356881911808)] ⟨10,12⟩ 2,
      .drop 5 3927621632 ⟨14,76⟩ 2,
      .pair 184598216704 4237697024 149249622016 [(11,15426211684154343424)] ⟨6,0⟩ 2,
      .pair 184598216704 2977390592 273919934464 [(9,35459418949320441856)] ⟨194,10⟩ 2,
      .pair 184598216704 4074323968 8140177408 [(7,94394741302761619456),(4,33165719917186514944)] ⟨12,0⟩ 2])))))))

def checkPath : Bool := pass (meld original (totals budget))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
theorem arithmetic : checkPath = true := by decide +kernel

theorem scalar {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  have z := pass_sound h.pos g (meld original (totals budget)) arithmetic
  have e := totals_ok h g budget
  rw [rowVal_meld,original,tabulate_sound] at z
  have e0 : ∀ k : ℕ → ℝ, eval f k factor = 1 := by
    intro k
    simp [eval,factor,ang_nil,wave_zero,mag_one]
  rw [e0,e0] at z
  norm_num [Complex.mul_re] at z
  linarith

end StraightPathFlux

namespace StraightPathFlux

def par (v : Fin 17 → ℝ) : ℕ → ℝ
  | 2 => v 0
  | 3 => v 1
  | 5 => v 2
  | 7 => v 3
  | 11 => v 4
  | 13 => v 5
  | 17 => v 6
  | 19 => v 7
  | 23 => v 8
  | 29 => v 9
  | 31 => v 10
  | 37 => v 11
  | 41 => v 12
  | 43 => v 13
  | 47 => v 14
  | 53 => v 15
  | 59 => v 16
  | _ => 0

def phaseAt (θ : Fin 6 → ℝ) : ℕ → ℝ
  | 2 => θ 0
  | 3 => θ 1
  | 5 => θ 2
  | 7 => θ 3
  | 11 => θ 4
  | 13 => θ 5
  | _ => 0

lemma phase_zero : phaseAt 0 = 0 := by
  funext r
  unfold phaseAt
  split <;> rfl

lemma a2 (v : Fin 17 → ℝ) : mag (par v) 2 = v 0 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a3 (v : Fin 17 → ℝ) : mag (par v) 3 = v 1 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a5 (v : Fin 17 → ℝ) : mag (par v) 5 = v 2 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a7 (v : Fin 17 → ℝ) : mag (par v) 7 = v 3 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a11 (v : Fin 17 → ℝ) : mag (par v) 11 = v 4 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a13 (v : Fin 17 → ℝ) : mag (par v) 13 = v 5 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a17 (v : Fin 17 → ℝ) : mag (par v) 17 = v 6 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a19 (v : Fin 17 → ℝ) : mag (par v) 19 = v 7 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a23 (v : Fin 17 → ℝ) : mag (par v) 23 = v 8 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a29 (v : Fin 17 → ℝ) : mag (par v) 29 = v 9 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a31 (v : Fin 17 → ℝ) : mag (par v) 31 = v 10 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a37 (v : Fin 17 → ℝ) : mag (par v) 37 = v 11 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a41 (v : Fin 17 → ℝ) : mag (par v) 41 = v 12 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a43 (v : Fin 17 → ℝ) : mag (par v) 43 = v 13 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a47 (v : Fin 17 → ℝ) : mag (par v) 47 = v 14 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a53 (v : Fin 17 → ℝ) : mag (par v) 53 = v 15 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a59 (v : Fin 17 → ℝ) : mag (par v) 59 = v 16 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma z2 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 2 = θ 0 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z3 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 3 = θ 1 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z5 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 5 = θ 2 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z7 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 7 = θ 3 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z11 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 11 = θ 4 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z13 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 13 = θ 5 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma e12 (v : Fin 17 → ℝ) : mag (par v) 12 = v 0 * (v 0 * v 1) := by
  rw [show 12 = 2*(2*3) by rfl, mag_mul,mag_mul,a2,a3]
lemma e20 (v : Fin 17 → ℝ) : mag (par v) 20 = v 0 * (v 0 * v 2) := by
  rw [show 20 = 2*(2*5) by rfl, mag_mul,mag_mul,a2,a5]
lemma e28 (v : Fin 17 → ℝ) : mag (par v) 28 = v 0 * (v 0 * v 3) := by
  rw [show 28 = 2*(2*7) by rfl, mag_mul,mag_mul,a2,a7]
lemma e44 (v : Fin 17 → ℝ) : mag (par v) 44 = v 0 * (v 0 * v 4) := by
  rw [show 44 = 2*(2*11) by rfl, mag_mul,mag_mul,a2,a11]
lemma e52 (v : Fin 17 → ℝ) : mag (par v) 52 = v 0 * (v 0 * v 5) := by
  rw [show 52 = 2*(2*13) by rfl, mag_mul,mag_mul,a2,a13]
lemma e68 (v : Fin 17 → ℝ) : mag (par v) 68 = v 0 * (v 0 * v 6) := by
  rw [show 68 = 2*(2*17) by rfl, mag_mul,mag_mul,a2,a17]
lemma e76 (v : Fin 17 → ℝ) : mag (par v) 76 = v 0 * (v 0 * v 7) := by
  rw [show 76 = 2*(2*19) by rfl, mag_mul,mag_mul,a2,a19]
lemma e92 (v : Fin 17 → ℝ) : mag (par v) 92 = v 0 * (v 0 * v 8) := by
  rw [show 92 = 2*(2*23) by rfl, mag_mul,mag_mul,a2,a23]
lemma e116 (v : Fin 17 → ℝ) : mag (par v) 116 = v 0 * (v 0 * v 9) := by
  rw [show 116 = 2*(2*29) by rfl, mag_mul,mag_mul,a2,a29]
lemma e124 (v : Fin 17 → ℝ) : mag (par v) 124 = v 0 * (v 0 * v 10) := by
  rw [show 124 = 2*(2*31) by rfl, mag_mul,mag_mul,a2,a31]
lemma e148 (v : Fin 17 → ℝ) : mag (par v) 148 = v 0 * (v 0 * v 11) := by
  rw [show 148 = 2*(2*37) by rfl, mag_mul,mag_mul,a2,a37]
lemma e164 (v : Fin 17 → ℝ) : mag (par v) 164 = v 0 * (v 0 * v 12) := by
  rw [show 164 = 2*(2*41) by rfl, mag_mul,mag_mul,a2,a41]
lemma e172 (v : Fin 17 → ℝ) : mag (par v) 172 = v 0 * (v 0 * v 13) := by
  rw [show 172 = 2*(2*43) by rfl, mag_mul,mag_mul,a2,a43]
lemma e188 (v : Fin 17 → ℝ) : mag (par v) 188 = v 0 * (v 0 * v 14) := by
  rw [show 188 = 2*(2*47) by rfl, mag_mul,mag_mul,a2,a47]

theorem admissible (v : Fin 17 → ℝ) (hp : ∀ i, 0 ≤ v i) (hu : ∀ i, i ≠ 0 → v i ≤ 1)
    (hs : v 3 ≤ 1/2)
    (ht : v 14 ≤ 1/2)
    (_hsq1 : (v 3)^2 ≤ v 1)
    (hsq2 : (v 3)^2 ≤ v 2)
    (hsq5 : (v 7)^2 ≤ v 5)
    (hsq6 : (v 7)^2 ≤ v 6)
    (hsq8 : (v 10)^2 ≤ v 8)
    (hsq9 : (v 10)^2 ≤ v 9)
    (hsq12 : (v 14)^2 ≤ v 12)
    (_hsq13 : (v 14)^2 ≤ v 13)
    (he : v 1 * v 2 = v 15 + (v 3)^2)
    (hf : v 12 * v 13 = v 16 + (v 14)^2)
    : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact le_rfl
  · intro i
    rcases i with _|i
    · change mag (par v) (3*5) = mag (par v) 53 + mag (par v) (7*7)
      rw [mag_mul,mag_mul,a3,a5,a7,a53,← sq,he]
    · change mag (par v) (41*43) = mag (par v) 59 + mag (par v) (47*47)
      rw [mag_mul,mag_mul,a41,a43,a47,a59,← sq,hf]
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · change ((2:ℕ):ℝ) * mag (par v) (7) ≤ mag (par v) 1
      rw [mag_one,a7]; push_cast; linarith only [hs]
    · change ((1:ℕ):ℝ) * mag (par v) (11) ≤ mag (par v) 1
      simpa [mag_one,a11] using hu 4 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (19) ≤ mag (par v) 1
      simpa [mag_one,a19] using hu 7 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (31) ≤ mag (par v) 1
      simpa [mag_one,a31] using hu 10 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (37) ≤ mag (par v) 1
      simpa [mag_one,a37] using hu 11 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (47) ≤ mag (par v) 1
      rw [mag_one,a47]; push_cast; linarith only [ht]
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (5)
      rw [mag_mul,a7,a5,Nat.cast_one,one_mul,← sq]
      exact hsq2
    · change ((1:ℕ):ℝ) * mag (par v) (19*19) ≤ mag (par v) (13)
      rw [mag_mul,a19,a13,Nat.cast_one,one_mul,← sq]
      exact hsq5
    · change ((1:ℕ):ℝ) * mag (par v) (19*19) ≤ mag (par v) (17)
      rw [mag_mul,a19,a17,Nat.cast_one,one_mul,← sq]
      exact hsq6
    · change ((1:ℕ):ℝ) * mag (par v) (31*31) ≤ mag (par v) (23)
      rw [mag_mul,a31,a23,Nat.cast_one,one_mul,← sq]
      exact hsq8
    · change ((1:ℕ):ℝ) * mag (par v) (31*31) ≤ mag (par v) (29)
      rw [mag_mul,a31,a29,Nat.cast_one,one_mul,← sq]
      exact hsq9
    · change ((1:ℕ):ℝ) * mag (par v) (47*47) ≤ mag (par v) (41)
      rw [mag_mul,a47,a41,Nat.cast_one,one_mul,← sq]
      exact hsq12
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (3*5)
      rw [mag_mul,mag_mul,a7,a3,a5,Nat.cast_one,one_mul,← sq,he]
      exact le_add_of_nonneg_left (hp 15)
    · change ((1:ℕ):ℝ) * mag (par v) (47*47) ≤ mag (par v) (41*43)
      rw [mag_mul,mag_mul,a47,a41,a43,Nat.cast_one,one_mul,← sq,hf]
      exact le_add_of_nonneg_left (hp 16)

end StraightPathFlux

namespace StraightPathFlux
open Matrix
open scoped Matrix

def amplitude (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (c : ℂ) (l : List (Fin 17)) (u : List (Fin 6 × ℤ)) : ℂ :=
  let P (l:List (Fin 17)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  c*(P l:ℂ)*E (A θ u)

def originalMatrix (v : Fin 17 → ℝ) (φ : Fin 6 → ℝ) : Matrix (Fin 10) (Fin 10) ℂ :=
  let P (l:List (Fin 17)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  let M (θ:Fin 6 → ℝ):Matrix (Fin 10) (Fin 10) ℂ:= ( let I:= Complex.I
  let F (c:ℂ) (l:List (Fin 17)) (k:List (Fin 6×ℤ)):= c*(P l:ℂ)*E (A θ k)
  let u:= F 1 [] []
  let x:= I*(F 1 [0] [])
  let d i:= F 1 [0,0,i] []
  let p i j s:= F 1 [0,0,i] [(j,s)]
  let n i j s:= F (-1) [0,0,i] [(j,s)]
  !![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;
    0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;
    0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;
    0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;
    0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;
    0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;
    0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  M φ

def lhs : Fin 10 → ℂ := ![1,Complex.I,1,Complex.I,1,1,1,Complex.I,Complex.I,Complex.I]
def rhs : Fin 10 → ℂ := ![1,(-Complex.I),1,(-Complex.I),1,1,1,(-Complex.I),(-Complex.I),(-Complex.I)]

lemma inverse : (diagonal lhs)*(diagonal rhs) = 1 := by
  rw [diagonal_mul_diagonal]
  suffices h : (fun i => lhs i * rhs i) = fun _ => (1:ℂ) by
    rw [h,diagonal_one]
  funext i
  fin_cases i <;> norm_num [lhs,rhs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
lemma entries (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) :
    (Matrix.of fun i j => entryVal (par v) (phaseAt θ) (pathTable i j)) =
    (diagonal lhs) * (originalMatrix v θ * diagonal rhs) := by
  ext i j : 1
  rw [of_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨12,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,1] [] + amplitude v θ 1 [0,0,4] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e12,e44]; ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨2,0⟩,1⟩] = 1*((amplitude v θ 1 [0,0,4] [(1,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e44,z3]
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨1,0⟩,-1⟩] = 1*((amplitude v θ (-1) [0,0,3] [(0,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e28,z2]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨0,2⟩,1⟩] = 1*((amplitude v θ 1 [0,0,4] [(1,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e44,z3]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩, ⟨52,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,4] [] + amplitude v θ 1 [0,0,5] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e44,e52]; ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨4,0⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [0,0,7] [(2,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e76,z5]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨0,1⟩,-1⟩] = 1*((amplitude v θ (-1) [0,0,3] [(0,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e28,z2]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨20,⟨0,0⟩,1⟩, ⟨92,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,2] [] + amplitude v θ 1 [0,0,8] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e20,e92]; ring_nf
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨6,0⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [0,0,10] [(3,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e124,z7]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨0,4⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [0,0,7] [(2,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e76,z5]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨68,⟨0,0⟩,1⟩, ⟨164,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,6] [] + amplitude v θ 1 [0,0,12] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e68,e164]; ring_nf; simp [Complex.I_sq]; ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨188,⟨12,0⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [0,0,14] [(5,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e188,z13]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨0,6⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [0,0,10] [(3,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e124,z7]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨116,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,9] [] + amplitude v θ 1 [0,0,11] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e116,e148]; ring_nf; simp [Complex.I_sq]; ring
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨10,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [0,0,11] [(4,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e148,z11]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨188,⟨0,12⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [0,0,14] [(5,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e188,z13]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨0,10⟩,1⟩] = Complex.I*((amplitude v θ 1 [0,0,11] [(4,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e148,z11]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩, ⟨172,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,11] [] + amplitude v θ 1 [0,0,13] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e148,e172]; ring_nf; simp [Complex.I_sq]; ring

lemma determinant (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) :
    value (par v) (phaseAt θ) target = (originalMatrix v θ).det := by
  rw [target,value_det,entries,det_mul,det_mul,mul_left_comm]
  have h := congrArg Matrix.det inverse
  rw [det_mul,det_one] at h
  rw [h,mul_one]

end StraightPathFlux

open StraightPathFlux

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open TripleLattice

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  have claim : straightPhysicalScalarAlignClaim := by
    intro d φ hu hv
    have h := scalar (admissible d.v d.nonneg d.unitBound d.hs0 d.hs5 d.h0a d.h0b d.h2a d.h2b
      d.h3a d.h3b d.h5a d.h5b hu hv) (phaseAt φ)
    rw [← phase_zero,determinant d.v φ,determinant d.v 0] at h
    exact h
  intro H hB a b hC hsmaller
  change closedFullCluster H (straightNativePathCluster a b) at hC
  rw [←straightPhysicalCluster_native] at hC
  change GoodLoadedBody H
  obtain ⟨p,hpart⟩ := straightPhysical_actual_root_partition H hB a b hC
  have hgood (i : Fin 6) : GoodLoadedBody (p.part i) := by
    have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
    exact hsmaller (p.part i) hsub (hpart i).2 (hpart i).1
  exact good_loaded_selected_straightPhysical_join_conditional
    claim a b hC p (fun i=>(hpart i).1) hgood

end
