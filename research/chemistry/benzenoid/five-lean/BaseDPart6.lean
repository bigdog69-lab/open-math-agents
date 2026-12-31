import BaseDPart5

namespace ClusterBaseD


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- The arbitrary-size physical two-adjacent-interior geometry is a genuine
    diamond core followed by successive single-edge grafts. -/
theorem two_adjacent_graft_order (H : Finset Cell) (u v : Vertex)
    (hB : IsBenzenoid H)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=u ∨ w=v) :
    GraftedCells ((cellsOf u ∪ cellsOf v)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=(cellsOf u ∪ cellsOf v)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉(cellsOf u ∪ cellsOf v) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn (Finset.union_subset hu hv))
      obtain ⟨r,hr,hdeg⟩ := two_adjacent_physical_leaf H hB u v hu hv huv huniq hproper
      let S := H.erase r.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB r hdeg
      have hs : S⊂H := Finset.erase_ssubset r.property
      have htriS : (cellsOf u ∪ cellsOf v)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hr (e ▸ hw),(Finset.union_subset hu hv) hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=u ∨ w=v :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS (Finset.subset_union_left.trans htriS) (Finset.subset_union_right.trans htriS) huniqS
      have hnew : r.val∉S := by simp [S]
      obtain ⟨n,hn,hnuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : n.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hn.ne (Subtype.ext e.symm),n.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj r.val d := by
        refine ⟨n.val,⟨hvS,hn⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj r d' := hud
        exact congrArg Subtype.val (hnuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase r.property] using out


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Actual core intersection guarantee, assembled from the three separately
verified finite coordinate charts. -/
theorem pair_root_shared_vertex (a b : ℤ) (o : Fin 3) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b o i∈cellsOf w)
    (hj : pairRoot a b o j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b o k := by
  fin_cases o
  · exact pair_root_shared_vertex_page0 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page1 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page2 a b i j hij w hi hj

lemma pair_port_other_sector (i j : Fin 4) :
    ∃ k : Fin 4, k≠i ∧ j∈Finset.univ.image (pairEnds k) := by
  fin_cases i <;> fin_cases j <;> decide

lemma pair_center_other_sector (i : Fin 4) (j : Fin 2) :
    ∃ k : Fin 4, k≠i ∧ ((k=0 ∧ j=0) ∨ (k=1 ∧ j=1) ∨ k=2 ∨ k=3) := by
  fin_cases i <;> fin_cases j <;> decide

lemma pair_global_other_root (a b : ℤ) (o : Fin 3) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    ∃ j : Fin 4, j≠i ∧ pairRoot a b o j∈cellsOf (pairGlobalVertex a b o k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := pair_port_other_sector i k
    exact ⟨j,hji,(pairPort_root_iff a b o j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := pair_center_other_sector i k
    exact ⟨j,hji,(pairCenter_root_iff a b o j k).mpr hj⟩

theorem pair_global_vertex_sector_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    pairGlobalVertex a b o k∈verts (p.part i) ↔
      pairRoot a b o i∈cellsOf (pairGlobalVertex a b o k) := by
  obtain ⟨j,hji,hj⟩ := pair_global_other_root a b o i k
  have H : pairGlobalVertex a b o k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem_general p j,hj⟩
  constructor
  · intro h
    have e : pairGlobalVertex a b o k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H⟩
    rw [sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,sector_core_mem_general p i,h⟩

theorem pair_sector_interior_unique {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (w : Vertex)
    (hw : ∀ k, w≠pairGlobalVertex a b o k)
    (i j : Fin 4) (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter_general p i j hn] at H
  obtain ⟨k,hk⟩ := pair_root_shared_vertex a b o i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H).1) ((corner_iff _ _).mp (Finset.mem_inter.mp H).2)
  exact hw k hk

theorem pair_partition {a b : ℤ} {o : Fin 3} (H : Finset Cell) (hB : IsBenzenoid H)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (huv : lace (a,b,true) (pairLower a b o))
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,true) ∨ w=pairLower a b o) :
    Nonempty (SectorPartitionGeneral (pairRoot a b o) H) := by
  have h := two_adjacent_graft_order H (a,b,true) (pairLower a b o) hB hu hv huv huniq
  rw [←pairRoot_image] at h
  exact sector_partition_of_graft_general _ (pairRoot_injective _ _ _) H h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def pairGlobalSet (a b : ℤ) (o : Fin 3) : Finset Vertex :=
  Finset.univ.image (pairGlobalVertex a b o)

def pairInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) : Finset Vertex :=
  verts (p.part i) \ pairGlobalSet a b o

lemma pairInterior_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (w : Vertex) :
    w∈pairInterior p i ↔ w∈verts (p.part i) ∧ ∀ k, w≠pairGlobalVertex a b o k := by
  simp only [pairInterior,pairGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩

def pairNextInside {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) : pairInterior p i :=
  ⟨pairNext a b o i j, (pairInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,sector_core_mem_general p i,pairNext_root_mem a b o i j⟩,
      pairNext_not_global a b o i j⟩⟩

lemma pairNextInside_injective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) :
    Function.Injective (pairNextInside p i) := by
  intro j k h
  exact pairNext_injective a b o i (congrArg Subtype.val h)

def pairLocalEmbedding {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) :
    (pairInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>pairPort a b o (pairEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((pairInterior_iff p i x.val).mp x.property).2 (.inl (pairEnds i y)) h)
    · exact False.elim (((pairInterior_iff p i y.val).mp y.property).2 (.inl (pairEnds i x)) h.symm)
    · exact congrArg Sum.inr ((pairEnds_injective i) (Sum.inl.inj ((pairGlobalVertex_injective a b o)
        (show pairGlobalVertex a b o (.inl (pairEnds i x)) =
          pairGlobalVertex a b o (.inl (pairEnds i y)) from h))))

lemma pairLocalEmbedding_inl {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i) :
    pairLocalEmbedding p i (.inl u)=u.val := rfl
lemma pairLocalEmbedding_inr {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) :
    pairLocalEmbedding p i (.inr j)=pairPort a b o (pairEnds i j) := rfl

lemma pairLocalEmbedding_no_center {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (u : pairInterior p i ⊕ Fin 2) (j : Fin 2) :
    pairLocalEmbedding p i u≠pairCenter a b o j := by
  cases u with
  | inl u => exact ((pairInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl (pairEnds i k)) =
      pairGlobalVertex a b o (.inr j) from h)
    contradiction

/-- No sector contains a complete triple: any actual original triple is one
of the two centers, whose three root cells lie in different sectors. -/
theorem pair_actual_sector_no_triple {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (i : Fin 4) :
    ∀ w∈verts (p.part i), (cellsOf w∩p.part i).card≤2 := by
  intro w hw
  by_contra hn
  have hc := Finset.card_le_card (Finset.inter_subset_left : cellsOf w∩p.part i⊆cellsOf w)
  rw [cells_card] at hc
  have hcard : (cellsOf w∩p.part i).card=3 := by omega
  have hsub : cellsOf w⊆p.part i := by
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hcard,cells_card]
  have h := huniq w (fun c hc => (p.cover c).mpr ⟨i,hsub hc⟩)
  obtain ⟨j,hj⟩ : ∃ j : Fin 2,w=pairCenter a b o j := h.elim (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inr j)
  have he : pairRoot a b o k∈cellsOf w := hj.symm ▸ hk
  exact Finset.disjoint_left.mp (p.disj i k hki.symm) (hsub he) (sector_core_mem_general p k)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairInternalAdj {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) :
    Matrix (pairInterior p i) (pairInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val

noncomputable def pairD {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i) (pairInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

noncomputable def pairZ {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (pairNextInside p i j).val (pairPort a b o (pairEnds i j))

noncomputable def pairB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (pairNextInside p i) (pairZ p i θ) t

noncomputable def pairC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (pairInterior p i) ℂ :=
  terminalCouplingC (pairNextInside p i) (pairZ p i θ) t

noncomputable def pairS {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (pairNextInside p i) (pairZ p i θ) (pairD p i θ t) t

lemma pairS_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    pairS p i θ t= -pairC p i θ t*(pairD p i θ t)⁻¹*pairB p i θ t := by
  simp [pairS,effectiveSector,pairC,pairB,Matrix.neg_mul]

lemma pairInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (pairInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _

lemma pairInternalAdj_same {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u v : pairInterior p i) (h : u.val.2.2=v.val.2.2) : pairInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h

theorem pairD_pos {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (pairD p i θ t).det :=
  bipartite_det_positive (pairInternalAdj p i θ) (fun u=>u.val.2.2) false
    (pairInternalAdj_hermitian p i θ hθ) (pairInternalAdj_same p i θ) t

/-- Colour of every original inward physical neighbor, as follows directly
from the actual coordinate chart. -/
lemma pairNext_colour (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    (pairNext a b o i j).2.2 =
      if i=0 then true else if i=1 then false else decide (j=0) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;> rfl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairNextSameColor {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (j : Fin 2) :
    {u : pairInterior p i // ¬u.val.2.2≠decide (i=0)} :=
  ⟨pairNextInside p i j,not_not.mpr (by
    change (pairNext a b o i j).2.2 = decide (i=0)
    rcases hi with rfl|rfl <;> simp [pairNext_colour])⟩

lemma pairNextSameColor_inj {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) :
    Function.Injective (pairNextSameColor p i hi) :=
  fun _ _ h=>pairNextInside_injective p i (congrArg Subtype.val h)

noncomputable def pairP {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : pairInterior p i=>u.val.2.2) (decide (i=0)) (pairInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (pairNextSameColor p i hi) (pairNextSameColor p i hi)

theorem pairP_contraction {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (pairP p i hi θ t).PosSemidef ∧ (1-pairP p i hi θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : pairInterior p i=>u.val.2.2) (decide (i=0)) (pairInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := pairNextSameColor p i hi
  have he : Function.Injective e := pairNextSameColor_inj p i hi
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-pairP p i hi θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,pairP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh

theorem pairSameS_is_gram {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    pairS p i θ t=gramSector (pairP p i hi θ t) (pairZ p i θ) (t^2) := by
  ext j k
  unfold pairS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (pairInternalAdj p i θ)
    (fun u : pairInterior p i=>u.val.2.2) (decide (i=0)) (pairInternalAdj_hermitian p i θ hθ)
    (pairInternalAdj_same p i θ) t (pairNextSameColor p i hi j) (pairNextSameColor p i hi k)
  change (pairD p i θ t)⁻¹ (pairNextInside p i j) (pairNextInside p i k) = _ at h
  rw [h]
  rfl

theorem pairSameS_psd_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (pairS p i θ t).PosSemidef ∧
      (dataOf (pairD p i θ t).det.re (pairS p i θ t)).Valid (t^2) := by
  have hP := pairP_contraction p i hi θ t
  have hD : 0 < (pairD p i θ t).det.re :=
    (RCLike.pos_iff.mp (pairD_pos p i θ hθ t)).1
  have hz : ∀ j,‖pairZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [pairSameS_is_gram p i hi θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩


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
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder
open Matrix

noncomputable def loadedPairD {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i) (pairInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t

noncomputable def loadedPairS {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (pairNextInside p i) (pairZ p i θ) (loadedPairD p i θ W r t) t

lemma loadedPairS_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    loadedPairS p i θ W r t= -pairC p i θ t*(loadedPairD p i θ W r t)⁻¹*pairB p i θ t := by
  simp [loadedPairS,effectiveSector,pairC,pairB,Matrix.neg_mul]

theorem loadedPairD_pos {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    0<(loadedPairD p i θ W r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : pairInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t

theorem loadedPairSame_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0∨i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    (loadedPairS p i θ W r t).PosSemidef ∧
      (dataOf (loadedPairD p i θ W r t).det.re (loadedPairS p i θ W r t)).Valid (t^2) :=
  weighted_sector_valid (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : pairInterior p i=>u.val.2.2) (decide (i=0))
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (pairNextSameColor p i hi) (pairNextSameColor_inj p i hi) (pairZ p i θ)
    (fun j=>phaseZ_norm θ _ _)

theorem loadedPairCross_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=2∨i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    (∀ j,0≤loadedPairS p i θ W r t j j) ∧
    star (loadedPairS p i θ W r t 1 0)= -loadedPairS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (loadedPairD p i θ W r t).det.re (loadedPairS p i θ W r t)) := by
  have hc : (pairNextInside p i 0).val.2.2≠(pairNextInside p i 1).val.2.2 := by
    change (pairNext a b o i 0).2.2≠(pairNext a b o i 1).2.2
    rcases hi with rfl|rfl <;> simp [pairNext_colour]
  exact weighted_cross_sector_valid (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : pairInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (pairNextInside p i) (pairZ p i θ) (fun j=>phaseZ_norm θ _ _) hc

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- In a single physical root cell a port has exactly its corresponding
center edge and one inward edge. -/
theorem pair_root_port_edges (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (w : Vertex) :
    IsEdge {pairRoot a b o i} (pairPort a b o (pairEnds i j)) w ↔
      w=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ w=pairNext a b o i j := by
  obtain ⟨x,y,t⟩ := w
  fin_cases o <;> fin_cases i <;> fin_cases j <;> cases t <;>
    simp [edge_singleton_lace_iff,lace_up,lace_down,pairRoot,pairPort,pairEnds,pairCenter,
      pairLower,pairNext,pairPortCenterIndex,cellsOf,Prod.mk.injEq] <;> omega

/-- All four external terminals are mutually nonadjacent in the genuine
honeycomb lattice. In particular no terminal-to-terminal edge is lost from
the physical Schur decomposition. -/
theorem pair_ports_no_lace (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    ¬ lace (pairPort a b o i) (pairPort a b o j) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairPort,lace_up,lace_down,Prod.mk.injEq] <;> omega

/-- Each of the two physical centers has its two terminal neighbors and
the other center, and there are no other lattice neighbors. -/
theorem pair_center_lace (a b : ℤ) (o : Fin 3) (j : Fin 2) (w : Vertex) :
    lace (pairCenter a b o j) w ↔
      w=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ w=pairPort a b o k := by
  obtain ⟨x,y,t⟩ := w
  fin_cases o <;> fin_cases j <;> cases t <;>
    simp [pairCenter,pairLower,pairPort,pairPortCenterIndex,lace_up,lace_down,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

theorem pair_actual_sector_port_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (v : Vertex) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) v ↔
      v=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ v=pairNext a b o i j := by
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inl (pairEnds i j))
  have H : pairPort a b o (pairEnds i j)∈verts (p.part k) :=
    (pair_global_vertex_sector_iff p k (.inl (pairEnds i j))).mpr hk
  rw [sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H]
  exact pair_root_port_edges a b o i j v

theorem pair_local_internal_port_edge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (u : pairInterior p i) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val ↔ u=pairNextInside p i j := by
  rw [pair_actual_sector_port_edges p i j]
  have H := ((pairInterior_iff p i u.val).mp u.property).2 (.inr (pairPortCenterIndex (pairEnds i j)))
  simp only [pairGlobalVertex,Sum.elim_inr] at H
  simp only [H,false_or]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

lemma pair_lace_centers (a b : ℤ) (o : Fin 3) :
    lace (pairCenter a b o 0) (pairCenter a b o 1) := by
  fin_cases o <;> simp [pairCenter,pairLower,lace_up]

lemma pair_center_edge_in_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3) :
    IsEdge (p.part i) (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H0 : pairRoot a b o i∈cellsOf (pairCenter a b o 0) :=
    (pairCenter_root_iff a b o i 0).mpr (by tauto)
  have H1 : pairRoot a b o i∈cellsOf (pairCenter a b o 1) :=
    (pairCenter_root_iff a b o i 1).mpr (by tauto)
  exact ⟨(pair_lace_centers a b o).1,(pair_lace_centers a b o).2,
    ⟨_,Finset.mem_inter.mpr ⟨H0,H1⟩,sector_core_mem_general p i⟩⟩

lemma pair_root_sub_H {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) :
    Finset.univ.image (pairRoot a b o)⊆H := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact (p.cover _).mpr ⟨i,sector_core_mem_general p i⟩

theorem pair_actual_center_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (j : Fin 2) (v : Vertex) :
    IsEdge H (pairCenter a b o j) v ↔
      v=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ v=pairPort a b o k := by
  have hs : cellsOf (pairCenter a b o j)⊆H := by
    have H := pair_root_sub_H p
    rw [pairRoot_image] at H
    fin_cases j
    · exact Finset.subset_union_left.trans H
    · exact Finset.subset_union_right.trans H
  rw [←pair_center_lace a b o j v]
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro h
    obtain ⟨c,hc⟩ : (cellsOf (pairCenter a b o j)∩cellsOf v).Nonempty :=
      Finset.card_pos.mp (by rw [h.2];decide)
    exact ⟨h.1,h.2,⟨c,hc,hs (Finset.mem_inter.mp hc).1⟩⟩

theorem pair_internal_edge_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i)
    (v : Vertex) : IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (pairInterior_iff p i u.val).mp u.property
    have e := pair_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover_general p _ _).mpr ⟨i,h⟩

lemma pair_internal_port_missing {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i k : Fin 4)
    (hk : k∉Finset.univ.image (pairEnds i)) (u : pairInterior p i) :
    ¬ IsEdge H (pairPort a b o k) u.val := by
  intro h
  have he := (pair_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (pair_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((pairPort_root_iff a b o i k).mp hv)

lemma pair_internal_center_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i)
    (j : Fin 2) : ¬ IsEdge H (pairCenter a b o j) u.val := by
  intro h
  have hnot := ((pairInterior_iff p i u.val).mp u.property).2
  rcases (pair_actual_center_edges p j _).mp h with he|⟨k,hk,hv⟩
  · exact hnot (.inr (1-j)) he
  · exact hnot (.inl k) hv

lemma pair_internal_cross_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4)
    (hij : i≠j) (u : pairInterior p i) (v : pairInterior p j) : ¬ IsEdge H u.val v.val := by
  intro h
  have he := (pair_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (pairInterior_iff p j v.val).mp v.property
  exact hij ((pair_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma pair_B_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : pairInterior p i) (j : Fin 2) (t : ℝ) :
    pairB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (pairPort a b o (pairEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) ↔
      u=pairNextInside p i j :=
    ⟨fun h=>(pair_local_internal_port_edge p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((pair_local_internal_port_edge p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=pairNextInside p i j
  · subst u; simp [pairB,terminalCouplingB,pairZ]
  · simp [pairB,terminalCouplingB,h]

lemma pair_C_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : pairInterior p i) (j : Fin 2) (t : ℝ) :
    pairC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (pairPort a b o (pairEnds i j)) u.val else 0) := by
  classical
  rw [pair_local_internal_port_edge p i j u]
  by_cases h : u=pairNextInside p i j
  · subst u; simp [pairC,terminalCouplingC,pairZ,phaseZ_star θ hθ]
  · simp [pairC,terminalCouplingC,h]

theorem pair_local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (pairD p i θ t) (pairB p i θ t) (pairC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [pairD,localAmp,WeightedDet.weightedPhaseMatrix,pairLocalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : pairInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,pair_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,pairLocalEmbedding_inl,pairLocalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,pair_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,pairLocalEmbedding_inl,pairLocalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (pairPort a b o (pairEnds i u)) (pairPort a b o (pairEnds i v)) := by
      intro h
      exact pair_ports_no_lace a b o (pairEnds i u) (pairEnds i v) ⟨h.1,h.2.1⟩
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,pairLocalEmbedding_inr,hno,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def loadedPairLocalAmp {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ)
    (u v : pairInterior p i ⊕ Fin 2) : ℝ :=
  if u=v then (match u with | .inl z=>(r z.val)^2 | .inr _=>0)
  else t*W (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)

lemma loadedPairLocalAmp_nonneg {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,0≤W u v)
    (r : Vertex → ℝ) (t : ℝ) (ht : 0≤t)
    (u v : pairInterior p i ⊕ Fin 2) :
    0≤loadedPairLocalAmp p i W r t u v := by
  unfold loadedPairLocalAmp
  split
  · cases u <;> positivity
  · exact mul_nonneg ht (hW _ _)

lemma loadedPairLocalAmp_mono {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (W W' : Vertex → Vertex → ℝ) (hW : ∀ u v,W u v≤W' u v)
    (r r' : Vertex → ℝ) (hr : ∀ u,1≤r u) (hrle : ∀ u,r u≤r' u)
    (t : ℝ) (ht : 0≤t) (u v : pairInterior p i ⊕ Fin 2) :
    loadedPairLocalAmp p i W r t u v≤loadedPairLocalAmp p i W' r' t u v := by
  unfold loadedPairLocalAmp
  split_ifs
  · cases u with
    | inl z=>exact pow_le_pow_left₀ (zero_le_one.trans (hr _)) (hrle _) 2
    | inr _=>exact le_rfl
  · exact mul_le_mul_of_nonneg_left (hW _ _) ht

theorem loaded_pair_local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j)) (t : ℝ) :
    Matrix.fromBlocks (loadedPairD p i θ W r t) (pairB p i θ t) (pairC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v))
      (loadedPairLocalAmp p i W r t) (fun u v=>phaseZ θ (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [loadedPairD,loadedPairLocalAmp,WeightedDet.weightedPhaseMatrix,pairLocalEmbedding_inl] using
      congrFun (congrFun (loadedShift_as_weighted (p.part i) θ W r
        (Subtype.val : pairInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,pair_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,loadedPairLocalAmp,pairLocalEmbedding_inl,pairLocalEmbedding_inr,
      ((hport (pairEnds i v)).2 u.val).2]
  · rw [Matrix.fromBlocks_apply₂₁,pair_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,loadedPairLocalAmp,pairLocalEmbedding_inl,pairLocalEmbedding_inr,
      ((hport (pairEnds i u)).2 v.val).1]
  · have hno : ¬ IsEdge (p.part i) (pairPort a b o (pairEnds i u)) (pairPort a b o (pairEnds i v)) := by
      intro h;exact pair_ports_no_lace a b o (pairEnds i u) (pairEnds i v) ⟨h.1,h.2.1⟩
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,loadedPairLocalAmp,pairLocalEmbedding_inr,hno,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

abbrev PairAllInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) :=
  Σ i : Fin 4, pairInterior p i

def pairGlobalPhysicalVertex {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (u : PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (pairGlobalVertex a b o) u

lemma pairGlobalPhysicalVertex_mem {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (u : PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) :
    pairGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (sector_vertex_cover_general p _).mpr
      ⟨u.1,((pairInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := pair_global_other_root a b o 0 u
    exact (sector_vertex_cover_general p _).mpr
      ⟨j,(pair_global_vertex_sector_iff p j u).mpr hroot⟩

def pairGlobalMap {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (u : PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) : verts H :=
  ⟨pairGlobalPhysicalVertex p u,pairGlobalPhysicalVertex_mem p u⟩

theorem pairGlobalMap_bijective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) : Function.Bijective (pairGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change pairGlobalPhysicalVertex p u=pairGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (pairInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (pairInterior_iff p j v.val).mp v.property
      have e : i=j := pair_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((pairInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((pairInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((pairGlobalVertex_injective a b o) H)
  · intro w
    by_cases h : ∃ k : Fin 4 ⊕ Fin 2,w.val=pairGlobalVertex a b o k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover_general p w.val).mp w.property
      have hn (k : Fin 4 ⊕ Fin 2) : w.val≠pairGlobalVertex a b o k := fun he=>h ⟨k,he⟩
      let wi : pairInterior p i := ⟨w.val,(pairInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩

noncomputable def pairGlobalEquiv {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) :
    PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2) ≃ verts H :=
  Equiv.ofBijective (pairGlobalMap p) (pairGlobalMap_bijective p)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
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

noncomputable def centerTerminalB (t : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j=>if pairPortCenterIndex i=j then Complex.I*(t:ℂ) else 0
noncomputable def centerTerminalC (t : ℝ) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex j=i then Complex.I*(t:ℂ) else 0

noncomputable def centralContribution (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex i=pairPortCenterIndex j then (centerA (t^2):ℂ)
    else -Complex.I*((t*centerA (t^2):ℝ):ℂ)

/-- Exact elimination of the two neighboring original center vertices. -/
theorem centerPair_schur (t : ℝ) :
    -(centerTerminalB t*(centerPairMatrix t)⁻¹*centerTerminalC t)=centralContribution t := by
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTerminalB,centerTerminalC,centerPairInverse,centralContribution,pairPortCenterIndex,
      centerA,Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,Fin.sum_univ_two] <;>
    push_cast <;>
    field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
    ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring

noncomputable def pairCentralBlock (t : ℝ) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 4) (Fin 4) ℂ) (centerTerminalB t)
    (centerTerminalC t) (centerPairMatrix t)

theorem centerPair_eliminate (t : ℝ) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.fromBlocks P (centerTerminalB t) (centerTerminalC t) (centerPairMatrix t)).det =
      ((1+t^2:ℝ):ℂ)*(P+centralContribution t).det := by
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix t) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det,←sub_neg_eq_add,←centerPair_schur]
  ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGlobalShift {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2))) ((PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2))) ℂ :=
  physicalShift H θ (pairGlobalPhysicalVertex p) t

noncomputable def pairGlobalB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 4,pairInterior p i) (Fin 4 ⊕ Fin 2) ℂ := fun u v=>
      pairGlobalShift p θ t (.inl u) (.inr v)

noncomputable def pairGlobalC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 4 ⊕ Fin 2) (Σ i : Fin 4,pairInterior p i) ℂ := fun u v=>
      pairGlobalShift p θ t (.inr u) (.inl v)

theorem pairGlobalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0) (t : ℝ) :
    pairGlobalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>pairD p i θ t))
      (pairGlobalB p θ t) (pairGlobalC p θ t) (pairCentralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold pairGlobalShift pairD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,pairGlobalPhysicalVertex,pair_internal_edge_iff p i u]
      by_cases he : u=v
      · subst v; simp [IsEdge]
      · have hh : (Sigma.mk i u : Σ j : Fin 4,pairInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
        by_cases h : IsEdge (p.part i) u.val v.val
        · have hh := (pair_internal_edge_iff p i u v.val).mpr h
          simp [h,hh]
        · have hh : ¬IsEdge H u.val v.val := fun H=>(h ((pair_internal_edge_iff p i u v.val).mp H))
          simp [h,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 4=>pairD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := pair_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 4,pairInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,he,hh]
  · rfl
  · rfl

  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬ IsEdge H (pairPort a b o u) (pairPort a b o v) :=
        fun h=>pair_ports_no_lace a b o u v ⟨h.1,h.2.1⟩
      simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
        pairCentralBlock,hno,Matrix.one_apply]
    · have he : IsEdge H (pairPort a b o u) (pairCenter a b o v) ↔ pairPortCenterIndex u=v := by
        constructor
        · intro h
          rcases (pair_actual_center_edges p v _).mp (physical_edge_symm h) with h|⟨k,hk,h⟩
          · have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl u)=
                pairGlobalVertex a b o (.inr (1-v)) from h)
            contradiction
          · have H := Sum.inl.inj ((pairGlobalVertex_injective a b o)
                (show pairGlobalVertex a b o (.inl u)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact physical_edge_symm ((pair_actual_center_edges p v _).mpr (Or.inr ⟨u,h,rfl⟩))
      by_cases h : pairPortCenterIndex u=v
      · have hz : θ (pairPort a b o u) (pairCenter a b o v)=0 := by
          rw [hθ,←h,hgP,neg_zero]
        simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h,phaseZ,hz]
      · simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h]
    · have he : IsEdge H (pairCenter a b o u) (pairPort a b o v) ↔ pairPortCenterIndex v=u := by
        constructor
        · intro h
          rcases (pair_actual_center_edges p u _).mp h with h|⟨k,hk,h⟩
          · have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl v)=
                pairGlobalVertex a b o (.inr (1-u)) from h)
            contradiction
          · have H := Sum.inl.inj ((pairGlobalVertex_injective a b o)
                (show pairGlobalVertex a b o (.inl v)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact (pair_actual_center_edges p u _).mpr (Or.inr ⟨v,h,rfl⟩)
      by_cases h : pairPortCenterIndex v=u
      · have hz : θ (pairCenter a b o u) (pairPort a b o v)=0 := by rw [←h,hgP]
        simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h,phaseZ,hz]
      · simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h]
    · have h01 : IsEdge H (pairCenter a b o 0) (pairCenter a b o 1) :=
        (pair_actual_center_edges p 0 _).mpr (Or.inl rfl)
      have h10 := physical_edge_symm h01
      have hz10 : θ (pairCenter a b o 1) (pairCenter a b o 0)=0 := by rw [hθ,hgC,neg_zero]
      fin_cases u <;> fin_cases v <;>
        simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerPairMatrix,h01,h10,phaseZ,hgC,hz10] <;> simp [IsEdge]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairExtendB {ι : Type*} (i : Fin 4) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 4 ⊕ Fin 2) ℂ := fun u v=>match v with
    | .inl k=>if k=pairEnds i 0 then B u 0 else if k=pairEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def pairExtendC {ι : Type*} (i : Fin 4) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 4 ⊕ Fin 2) ι ℂ := fun u v=>match u with
    | .inl k=>if k=pairEnds i 0 then C 0 v else if k=pairEnds i 1 then C 1 v else 0
    | .inr _=>0

lemma pairGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : pairInterior p i) (k : Fin 2) (t : ℝ) :
    pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i k))=pairB p i θ t u k := by
  classical
  rw [pair_B_entry]
  simp [pairGlobalB,pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,
    pairGlobalVertex,pair_internal_edge_iff p i u]

lemma pairGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : pairInterior p i) (k : Fin 2) (t : ℝ) :
    pairGlobalC p θ t (.inl (pairEnds i k)) ⟨i,u⟩=pairC p i θ t k u := by
  classical
  rw [pair_C_entry _ _ _ hθ]
  have h : IsEdge H (pairPort a b o (pairEnds i k)) u.val ↔
      IsEdge (p.part i) (pairPort a b o (pairEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((pair_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((pair_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [pairGlobalC,pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,h]

theorem pairGlobalB_rowBlock {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (pairGlobalB p θ t) i=pairExtendB i (pairB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 0))=_
      rw [pairGlobalB_terminal_entry]
      simp [pairExtendB]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 1))=_
        rw [pairGlobalB_terminal_entry]
        simp [pairExtendB,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (pairPort a b o k) :=
          fun h=>pair_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,pairExtendB,pairGlobalB,pairGlobalShift,physicalShift,physicalAdj,
          pairGlobalPhysicalVertex,pairGlobalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (pairCenter a b o k) :=
      fun h=>pair_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,pairExtendB,pairGlobalB,pairGlobalShift,physicalShift,physicalAdj,
      pairGlobalPhysicalVertex,pairGlobalVertex,hno]

theorem pairGlobalC_colBlock {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (pairGlobalC p θ t) i=pairExtendC i (pairC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change pairGlobalC p θ t (.inl (pairEnds i 0)) ⟨i,u⟩=_
      rw [pairGlobalC_terminal_entry _ _ _ hθ]
      simp [pairExtendC]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change pairGlobalC p θ t (.inl (pairEnds i 1)) ⟨i,u⟩=_
        rw [pairGlobalC_terminal_entry _ _ _ hθ]
        simp [pairExtendC,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := pair_internal_port_missing p i k hk u
        simp [colBlock,pairExtendC,pairGlobalC,pairGlobalShift,physicalShift,physicalAdj,
          pairGlobalPhysicalVertex,pairGlobalVertex,hno,h0,h1]
  · have hno := pair_internal_center_noedge p i u k
    simp [colBlock,pairExtendC,pairGlobalC,pairGlobalShift,physicalShift,physicalAdj,
      pairGlobalPhysicalVertex,pairGlobalVertex,hno]

def pairTerminalLift (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := fun u v=>
      if u=pairEnds i 0 then
        if v=pairEnds i 0 then S 0 0 else if v=pairEnds i 1 then S 0 1 else 0
      else if u=pairEnds i 1 then
        if v=pairEnds i 0 then S 1 0 else if v=pairEnds i 1 then S 1 1 else 0
      else 0

def pairLiftSector (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (pairTerminalLift i S) (0 : Matrix (Fin 4) (Fin 2) ℂ)
    (0 : Matrix (Fin 2) (Fin 4) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ)

theorem pairExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 4)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    pairExtendC i C*P*pairExtendB i B=pairLiftSector i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [pairExtendC,pairExtendB,pairLiftSector,pairTerminalLift,pairEnds,Matrix.mul_apply]
  · simp [pairExtendB,Matrix.mul_apply,pairLiftSector]
  · simp [pairExtendC,Matrix.mul_apply,pairLiftSector]
  · simp [pairExtendC,Matrix.mul_apply,pairLiftSector]

lemma pairLiftSector_neg (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairLiftSector i (-S) = -pairLiftSector i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [pairLiftSector,pairTerminalLift,pairEnds,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

noncomputable def pairTerminalSum (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := 1+∑ i,pairTerminalLift i (S i)

theorem pairGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    pairGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>pairD p i θ t))⁻¹*pairGlobalB p θ t =
      -((∑ i : Fin 4,pairLiftSector i (pairS p i θ t)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) := by
  classical
  have hD (i : Fin 4) : IsUnit (pairD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (pairD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairGlobalC_colBlock p i θ hθ t,pairGlobalB_rowBlock p i θ t,pairExtend_sector_mul]
  rw [←pairLiftSector_neg,pairS_eq]
  congr 1
  simp [Matrix.neg_mul]

lemma pairCentralBlock_add_lifts (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    pairCentralBlock t+((∑ i : Fin 4,pairLiftSector i (S i)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) =
    Matrix.fromBlocks (pairTerminalSum S) (centerTerminalB t) (centerTerminalC t) (centerPairMatrix t) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [pairCentralBlock,pairLiftSector,pairTerminalSum,Matrix.add_apply,Matrix.sum_apply]

lemma pairCentralBlock_eliminate (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (pairCentralBlock t+((∑ i : Fin 4,pairLiftSector i (S i)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ)).det =
      ((1+t^2:ℝ):ℂ)*(pairTerminalSum S+centralContribution t).det := by
  rw [pairCentralBlock_add_lifts,centerPair_eliminate]

/-- Every original physical vertex and physical edge enters exactly its
four-sector internal determinant or the exact central two-vertex Schur
factorization. The five central spokes have been gauge normalized. -/
theorem pair_full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 4,(pairD p i θ t).det)*((1+t^2:ℝ):ℂ)*
        (pairTerminalSum (fun i=>pairS p i θ t)+centralContribution t).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (pairGlobalEquiv p) (pairGlobalEquiv p)=pairGlobalShift p θ t := by
    ext u v
    have hh : (pairGlobalEquiv p u).val=pairGlobalPhysicalVertex p u := rfl
    have hh' : (pairGlobalEquiv p v).val=pairGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,pairGlobalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (pairGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (pairGlobalEquiv p),hg',
    pairGlobalShift_fromBlocks p θ hθ hgC hgP t]
  have hD (i : Fin 4) : IsUnit (pairD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (pairD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,pairGlobalSchur_sum p θ hθ t,sub_neg_eq_add,pairCentralBlock_eliminate]
  ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- All boundary rows of the four physical sectors are unchanged;
only their genuine internal determinant blocks carry outside loads. -/
theorem loadedPairGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (pairCenter a b o k))
    (hport : ∀ k,unloadedAt W r (pairPort a b o k)) (t : ℝ) :
    loadedShift H θ W r (pairGlobalPhysicalVertex p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>loadedPairD p i θ W r t))
        (pairGlobalB p θ t) (pairGlobalC p θ t) (pairCentralBlock t) := by
  classical
  have hcore (k : Fin 4 ⊕ Fin 2) : unloadedAt W r (pairGlobalPhysicalVertex p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,loadedPairD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,pairGlobalPhysicalVertex]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 4,pairInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,pair_internal_edge_iff p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 4=>loadedPairD p k θ W r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := pair_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 4,pairInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,pairGlobalPhysicalVertex,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    exact congrFun (congrFun (pairGlobalShift_fromBlocks p θ hθ hgC hgP t) (.inr u)) (.inr v)

theorem loadedPairGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    pairGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>loadedPairD p i θ W r t))⁻¹*pairGlobalB p θ t =
      -((∑ i : Fin 4,pairLiftSector i (loadedPairS p i θ W r t)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) := by
  classical
  have hD (i : Fin 4) : IsUnit (loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedPairD_pos p i θ hθ W hW r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairGlobalC_colBlock p i θ hθ t,pairGlobalB_rowBlock p i θ t,pairExtend_sector_mul]
  rw [←pairLiftSector_neg,loadedPairS_eq]
  congr 1
  simp [Matrix.neg_mul]

theorem loaded_pair_full_det_factorization {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u)
    (hc : ∀ k,unloadedAt W r (pairCenter a b o k))
    (hport : ∀ k,unloadedAt W r (pairPort a b o k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 4,(loadedPairD p i θ W r t).det)*((1+t^2:ℝ):ℂ)*
        (pairTerminalSum (fun i=>loadedPairS p i θ W r t)+centralContribution t).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H→Vertex) t).submatrix
      (pairGlobalEquiv p) (pairGlobalEquiv p)=loadedShift H θ W r (pairGlobalPhysicalVertex p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (pairGlobalEquiv p u).val=pairGlobalPhysicalVertex p u := rfl
    have hh' : (pairGlobalEquiv p v).val=pairGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(pairGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (pairGlobalEquiv p),hg',
    loadedPairGlobal_fromBlocks p θ hθ hgC hgP W r hc hport t]
  have hD (i : Fin 4) : IsUnit (loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedPairD_pos p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),det_dependent_block_diagonal,
    loadedPairGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,pairCentralBlock_eliminate]
  ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators

lemma cross_phase_power (L : ℕ) (hL : L%4=0) (hLpos : 2≤L) :
    (Complex.I : ℂ)^(L-1)=-Complex.I := by
  rw [show L-1=4*(L/4-1)+3 by omega,pow_add,pow_mul,Complex.I_pow_four,one_pow,one_mul]
  rw [show (3:ℕ)=2+1 by norm_num,pow_add,Complex.I_sq,pow_one,neg_one_mul]

lemma cross_sign_power (L : ℕ) (hL : L%4=0) :
    (-1:ℂ)^(L+1)= -1 := by
  rw [show L+1=4*(L/4)+1 by omega,pow_add,pow_mul]
  norm_num

/-- All ordinary cycles are 2 mod 4, while the artificial directed edge
closes an opposite-colour path into a cycle of length 0 mod 4. Every
nonzero zero-flux directed term has the same positive imaginary sign. -/
lemma perm_sign_I_cross {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (L : ℕ) (rest : Multiset ℕ)
    (ht : σ.cycleType = L ::ₘ rest) (hL : L%4=0)
    (hrest : ∀ n∈rest,n%4=2) :
    ((Equiv.Perm.sign σ : ℤ):ℂ)*Complex.I^(σ.support.card-1)=Complex.I := by
  have hLpos : 2≤L := Equiv.Perm.two_le_of_mem_cycleType (by rw [ht];simp)
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType,ht]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  simp only [Multiset.sum_cons,Multiset.card_cons]
  rw [show L+rest.sum+(rest.card+1)=L+1+(rest.sum+rest.card) by omega,
    show L+rest.sum-1=(L-1)+rest.sum by omega,pow_add (-1:ℂ) (L+1) (rest.sum+rest.card),
    pow_add Complex.I (L-1) rest.sum,cross_phase_power L hL hLpos,cross_sign_power L hL]
  calc
    _ = Complex.I*((-1:ℂ)^(rest.sum+rest.card)*Complex.I^rest.sum) := by ring
    _ = _ := by rw [sign_times_I rest hrest,mul_one]

theorem weighted_cross_interface_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=0 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp z) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ := by
  classical
  let M := addArc (weightedPhaseMatrix R amp z) a b
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖=‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_prod,Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=b ∧ i=a
    · obtain ⟨hb,rfl⟩ := h
      simp [M,N,addArc,hb]
    by_cases he : σ i=i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he]
    by_cases hr : R (σ i) i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr]
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=Complex.I*(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_cross σ L rest ht hL hrest]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change ‖∑ σ ∈ S, signedTerm M σ‖ ≤ ‖∑ σ ∈ S, signedTerm N σ‖
  calc
    _ ≤ ∑ σ ∈ S, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ ∈ S, w σ := by
      apply Finset.sum_congr rfl
      intro σ hs
      rw [hnorm,hzero σ hs,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      have he : ∑ σ ∈ S, signedTerm N σ = ∑ σ ∈ S, Complex.I*(w σ:ℂ) :=
        Finset.sum_congr rfl hzero
      rw [he,← Finset.mul_sum,← Complex.ofReal_sum,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm


end Astra2.BenzenoidOneInterior.WeightedDet
end

section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

/-- At zero phase every contributing artificial-arc permutation term has
    positive imaginary sign. The actual directed coefficient is I times a nonnegative real. -/
theorem weighted_cross_interface_zero_imaginary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=0 ∧
        ∀ n∈rest,n%4=2) :
    ∃ r : ℝ, 0≤r ∧ (∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ) = Complex.I*(r:ℂ) := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=Complex.I*(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_cross σ L rest ht hL hrest]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  refine ⟨∑ σ ∈ S,w σ, Finset.sum_nonneg (fun σ _=>hw σ),?_⟩
  change (∑ σ ∈ S,signedTerm N σ)=Complex.I*((∑ σ ∈ S,w σ : ℝ):ℂ)
  rw [Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ hσ=>hzero σ hσ

end Astra2.BenzenoidOneInterior.WeightedDet
end

section

namespace Astra2.BenzenoidOneInterior.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

lemma zero_cross_arc_term_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=0 ∧
        ∀ n∈rest,n%4=2) (σ : Perm ι) (hs : σ a=b) :
    signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ =
      Complex.I*((by classical exact if ∀ i, σ i≠i→i≠a→R (σ i) i then
        ∏ i,if i=a then 1 else amp (σ i) i else 0 : ℝ):ℂ) := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=Complex.I*(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_cross σ L rest ht hL hrest]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  exact hzero σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)


/-- For an actual opposite-colour artificial arc, all zero-phase
contributing terms are I times nonnegative products. Their norm is
therefore monotone in all physical nonnegative amplitudes and masses. -/
theorem weighted_zero_cross_arc_norm_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (a b : ι) (hne : a≠b) (ha : ∀ i j,0≤amp i j)
    (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=0 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι=>σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι=>σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp' (fun _ _=>1)) a b) σ‖ := by
  classical
  let S : Finset (Perm ι) := Finset.univ.filter fun σ=>σ a=b
  let w (f : ι→ι→ℝ) (σ : Perm ι) : ℝ := if ∀ i,σ i≠i→i≠a→R (σ i) i then
    ∏ i,if i=a then 1 else f (σ i) i else 0
  have hn (f : ι→ι→ℝ) (hf : ∀ i j,0≤f i j) (σ : Perm ι) : 0≤w f σ := by
    unfold w
    split_ifs
    · exact Finset.prod_nonneg (fun i _=>by split_ifs <;> first | exact zero_le_one | exact hf _ _)
    · exact le_rfl
  have hsum (f : ι→ι→ℝ) :
      ∑ σ∈S,signedTerm (addArc (weightedPhaseMatrix R f (fun _ _=>1)) a b) σ=
        Complex.I*((∑ σ∈S,w f σ : ℝ):ℂ) := by
    rw [Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    exact zero_cross_arc_term_weight R f a b hne hcyc σ (Finset.mem_filter.mp hσ).2
  have ha' (i j : ι) : 0≤amp' i j := (ha i j).trans (hle i j)
  change ‖∑ σ∈S,signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖≤
    ‖∑ σ∈S,signedTerm (addArc (weightedPhaseMatrix R amp' (fun _ _=>1)) a b) σ‖
  rw [hsum,hsum,norm_mul,norm_mul,Complex.norm_I,one_mul,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg (fun σ _=>hn amp ha σ)),
    Real.norm_of_nonneg (Finset.sum_nonneg (fun σ _=>hn amp' ha' σ))]
  apply Finset.sum_le_sum
  intro σ _
  unfold w
  split_ifs
  · apply Finset.prod_le_prod
    · intro i _;split_ifs <;> first | exact zero_le_one | exact ha _ _
    · intro i _;split_ifs <;> first | exact le_rfl | exact hle _ _
  · exact le_rfl

end Astra2.BenzenoidOneInterior.WeightedDet
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- For any finite rooted cell partition with only root-to-root cross edges,
peel whichever entire graft branches are desired, retaining each root. -/
theorem peel_partition_to_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (hB : IsBenzenoid H)
    (T : Finset ι) :
    IsBenzenoid (Finset.univ.biUnion fun i => if i∈T then {core i} else p.part i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h : (Finset.univ.biUnion fun i=>p.part i)=H := by
      ext c
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,p.cover]
    simp only [Finset.notMem_empty,if_false,h]
    exact hB
  | insert j T hj ih =>
    let F (i : ι) := if i∈T then {core i} else p.part i
    let R := (Finset.univ.erase j).biUnion F
    have sub (i : ι) : F i⊆p.part i := by
      unfold F
      split
      · simp only [Finset.singleton_subset_iff]
        exact core_subset_of_grafted (p.graft i) (by simp)
      · exact Finset.Subset.rfl
    have hd : Disjoint (p.part j) R := by
      apply Finset.disjoint_left.mpr
      intro c hc hR
      obtain ⟨i,hi,hcF⟩ := Finset.mem_biUnion.mp hR
      have hne := (Finset.mem_erase.mp hi).1
      exact Finset.disjoint_left.mp (p.disj j i hne.symm) hc (sub i hcF)
    have hcross : ∀ u∈p.part j, u≠core j → ∀ e∈R, ¬cellGraph.Adj u e := by
      intro u hu hune e he hed
      obtain ⟨i,hi,heF⟩ := Finset.mem_biUnion.mp he
      exact hune (p.cross j i (Finset.mem_erase.mp hi).1.symm u hu e (sub i heF) hed).1
    have hOld : (Finset.univ.biUnion fun i=>F i)=p.part j ∪ R := by
      ext c
      simp only [Finset.mem_biUnion,Finset.mem_union,Finset.mem_univ,true_and,R,
        Finset.mem_erase,and_true]
      constructor
      · rintro ⟨i,hi⟩
        by_cases h : i=j
        · subst i; exact Or.inl (by simpa [F,hj] using hi)
        · exact Or.inr ⟨i,h,hi⟩
      · rintro (hc|⟨i,hi,hc⟩)
        · exact ⟨j,by simpa [F,hj] using hc⟩
        · exact ⟨i,hc⟩
    change IsBenzenoid (Finset.univ.biUnion F) at ih
    rw [hOld] at ih
    have hNew := peel_graft_branch (core j) (p.part j) R (p.graft j) hd hcross ih
    have hEq : (Finset.univ.biUnion fun i=>if i∈insert j T then {core i} else p.part i) =
        insert (core j) R := by
      ext c
      simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_univ,true_and,R,
        Finset.mem_erase,and_true]
      constructor
      · rintro ⟨i,hi⟩
        by_cases h : i=j
        · subst i; exact Or.inl (by simpa using hi)
        · exact Or.inr ⟨i,h,by simpa [F,h] using hi⟩
      · rintro (rfl|⟨i,hi,hc⟩)
        · exact ⟨j,by simp⟩
        · exact ⟨i,by simpa [F,hi] using hc⟩
    rw [hEq]
    exact hNew

/-- Every mixed partition with only one full sector is a genuine benzenoid;
all other roots remain. -/
theorem partition_single_sector_with_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {core : ι → Cell} {H : Finset Cell} (p : SectorPartitionGeneral core H)
    (hB : IsBenzenoid H) (i : ι) :
    IsBenzenoid (p.part i ∪ (Finset.univ.image core)) := by
  classical
  have H := peel_partition_to_roots p hB (Finset.univ.erase i)
  have he : (Finset.univ.biUnion fun j=>if j∈Finset.univ.erase i then {core j} else p.part j) =
      p.part i ∪ Finset.univ.image core := by
    ext c
    simp only [Finset.mem_biUnion,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j,hj⟩
      by_cases h : j=i
      · subst j; exact Or.inl (by simpa using hj)
      · have e : c=core j := by simpa [h] using hj
        exact Or.inr ⟨j,e.symm⟩
    · rintro (h|⟨j,rfl⟩)
      · exact ⟨i,by simpa using h⟩
      · by_cases h : j=i
        · subst j; exact ⟨i,by simp [core_subset_of_grafted (p.graft i) (Finset.mem_singleton_self _)]⟩
        · exact ⟨j,by simp [h]⟩
  rwa [he] at H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def sectorPlusCore {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (T : Finset (Fin 4)) : Finset Cell :=
  p.part i ∪ T.image (pairRoot a b o)

lemma sector_core_not_mem {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4) (hij : i≠j) :
    pairRoot a b o j∉p.part i := fun h =>
  Finset.disjoint_left.mp (p.disj i j hij) h (sector_core_mem_general p j)

lemma sectorPlusCore_erase {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4) (hij : i≠j)
    (T : Finset (Fin 4)) :
    (sectorPlusCore p i T).erase (pairRoot a b o j)=sectorPlusCore p i (T.erase j) := by
  ext c
  simp only [sectorPlusCore,Finset.mem_erase,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨hc,h|⟨k,hk,rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,⟨fun e=>hc (congrArg (pairRoot a b o) e),hk⟩,rfl⟩
  · rintro (hc|⟨k,⟨hk,hT⟩,rfl⟩)
    · exact ⟨fun e=>sector_core_not_mem p i j hij (e ▸ hc),Or.inl hc⟩
    · exact ⟨fun e=>hk ((pairRoot_injective a b o) e),Or.inr ⟨k,hT,rfl⟩⟩

lemma sectorPlusCore_root_neighbors {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4) (hij : i≠j)
    (T : Finset (Fin 4)) (hi : i∈T) (c : Cell) (hc : c∈sectorPlusCore p i T)
    (h : cellGraph.Adj (pairRoot a b o j) c) :
    ∃ k∈T, c=pairRoot a b o k ∧ cellGraph.Adj (pairRoot a b o j) (pairRoot a b o k) := by
  rcases Finset.mem_union.mp hc with hc|hc
  · have e := (p.cross j i hij.symm _ (sector_core_mem_general p j) c hc h).2
    exact ⟨i,hi,e,e ▸ h⟩
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨k,hk,rfl,h⟩

theorem sectorPlusCore_erase_tip {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j k l : Fin 4)
    (T : Finset (Fin 4)) (hi : i∈T) (hj : j∈T) (hk : k∈T) (hl : l∈T)
    (hij : i≠j)
    (hjk : cellGraph.Adj (pairRoot a b o j) (pairRoot a b o k))
    (hkl : cellGraph.Adj (pairRoot a b o k) (pairRoot a b o l))
    (hlj : cellGraph.Adj (pairRoot a b o l) (pairRoot a b o j))
    (honly : ∀ r∈T, cellGraph.Adj (pairRoot a b o j) (pairRoot a b o r) → r=k ∨ r=l)
    (hB : IsBenzenoid (sectorPlusCore p i T)) : IsBenzenoid (sectorPlusCore p i (T.erase j)) := by
  classical
  let S := sectorPlusCore p i T
  have H (r : Fin 4) (hr : r∈T) : pairRoot a b o r∈S :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨r,hr,rfl⟩))
  let u : ↑(S:Set Cell) := ⟨_,H j hj⟩
  let v : ↑(S:Set Cell) := ⟨_,H k hk⟩
  let w : ↑(S:Set Cell) := ⟨_,H l hl⟩
  have Honly (r : ↑(S:Set Cell)) (hr : (cellGraph.induce (S:Set Cell)).Adj u r) :
      r=v ∨ r=w := by
    obtain ⟨q,hq,he,hqa⟩ := sectorPlusCore_root_neighbors p i j hij T hi r.val r.property hr
    rcases honly q hq hqa with e|e
    · exact Or.inl (Subtype.ext (he.trans (congrArg (pairRoot a b o) e)))
    · exact Or.inr (Subtype.ext (he.trans (congrArg (pairRoot a b o) e)))
  have out := benzenoid_erase_triangle_tip S hB u v w hjk hkl hlj Honly
  change IsBenzenoid ((sectorPlusCore p i T).erase (pairRoot a b o j)) at out
  rwa [sectorPlusCore_erase p i j hij T] at out

theorem sectorPlusCore_erase_leaf {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j k : Fin 4)
    (T : Finset (Fin 4)) (hi : i∈T) (hj : j∈T) (hk : k∈T)
    (hij : i≠j)
    (hjk : cellGraph.Adj (pairRoot a b o j) (pairRoot a b o k))
    (honly : ∀ r∈T, cellGraph.Adj (pairRoot a b o j) (pairRoot a b o r) → r=k)
    (hB : IsBenzenoid (sectorPlusCore p i T)) : IsBenzenoid (sectorPlusCore p i (T.erase j)) := by
  classical
  let S := sectorPlusCore p i T
  have H (r : Fin 4) (hr : r∈T) : pairRoot a b o r∈S :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨r,hr,rfl⟩))
  let u : ↑(S:Set Cell) := ⟨_,H j hj⟩
  let v : ↑(S:Set Cell) := ⟨_,H k hk⟩
  have hdeg : (cellGraph.induce (S:Set Cell)).degree u=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v,hjk,?_⟩
    intro r hr
    obtain ⟨q,hq,he,hqa⟩ := sectorPlusCore_root_neighbors p i j hij T hi r.val r.property hr
    exact Subtype.ext (he.trans (congrArg (pairRoot a b o) (honly q hq hqa)))
  have out := benzenoid_erase_dual_leaf S hB u hdeg
  change IsBenzenoid ((sectorPlusCore p i T).erase (pairRoot a b o j)) at out
  rwa [sectorPlusCore_erase p i j hij T] at out

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- All four actual rooted sectors are genuine connected hole-free physical
benzenoids after removing three known original diamond roots. -/
theorem pair_sectors_benzenoid {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (hB : IsBenzenoid H)
    (i : Fin 4) : IsBenzenoid (p.part i) := by
  classical
  have H0 : IsBenzenoid (sectorPlusCore p i Finset.univ) :=
    partition_single_sector_with_core p hB i
  fin_cases i
  · have H1 := sectorPlusCore_erase_tip p 0 1 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 0 3 0 2 ((Finset.univ : Finset (Fin 4)).erase 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 0 2 0 (((Finset.univ : Finset (Fin 4)).erase 1).erase 3)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 1).erase 3).erase 2) = ({0}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 0 ({0}:Finset (Fin 4))=p.part 0 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 0)
    rwa [e'] at H3
  · have H1 := sectorPlusCore_erase_tip p 1 0 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 1 3 1 2 ((Finset.univ : Finset (Fin 4)).erase 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 1 2 1 (((Finset.univ : Finset (Fin 4)).erase 0).erase 3)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 3).erase 2) = ({1}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 1 ({1}:Finset (Fin 4))=p.part 1 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 1)
    rwa [e'] at H3
  · have H1 := sectorPlusCore_erase_tip p 2 0 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 2 1 2 3 ((Finset.univ : Finset (Fin 4)).erase 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 2 3 2 (((Finset.univ : Finset (Fin 4)).erase 0).erase 1)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 3) = ({2}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 2 ({2}:Finset (Fin 4))=p.part 2 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 2)
    rwa [e'] at H3
  · have H1 := sectorPlusCore_erase_tip p 3 0 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 3 1 2 3 ((Finset.univ : Finset (Fin 4)).erase 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 3 2 3 (((Finset.univ : Finset (Fin 4)).erase 0).erase 1)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2) = ({3}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 3 ({3}:Finset (Fin 4))=p.part 3 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 3)
    rwa [e'] at H3

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph

/-- An opposite-colour artificial arc is closed through two adjacent new
physical centers. Its augmented cycle has length 2 mod 4, so the
original special cycle has length 0 mod 4. -/
theorem two_artificial_cycle_mod {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o1 o2 : β) (ho1 : ∀ x, f x≠o1) (ho2 : ∀ x, f x≠o2) (hoo : G.Adj o2 o1)
    (a b : α) (hab : a≠b) (hoa : G.Adj o1 (f a)) (hob : G.Adj (f b) o2)
    (c : Perm α) (hc : c.IsCycle) (hca : c a=b)
    (hedge : ∀ i, c i≠i → i≠a → G.Adj (f (c i)) (f i)) :
    c.support.card % 4=0 := by
  classical
  let n := c.support.card
  have ha : a∈c.support := Equiv.Perm.mem_support.mpr (by rw [hca]; exact hab.symm)
  have hcOn : c.IsCycleOn (c.support : Set α) := by
    have e : (c.support : Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  have hn : 2≤n := by
    change 2≤c.support.card
    apply Finset.one_lt_card.mpr
    exact ⟨a,ha,b,by rw [←hca]; exact Equiv.Perm.apply_mem_support.mpr ha,hab⟩
  haveI : NeZero (n+2) := ⟨by omega⟩
  let e (i : Fin (n+2)) : ℕ := if i.val=0 then 0 else i.val-2
  let F (i : Fin (n+2)) : β := if i.val=1 then o1 else if i.val=2 then o2 else f ((c^(e i)) a)
  have he (i : Fin (n+2)) : e i<n := by
    unfold e
    split <;> omega
  have hf1 (i : Fin (n+2)) : F i=o1 ↔ i.val=1 := by
    by_cases h1 : i.val=1
    · simp [F,h1]
    by_cases h2 : i.val=2
    · simp [F,h1,h2,hoo.ne]
    · simp [F,h1,h2,ho1]
  have hf2 (i : Fin (n+2)) : F i=o2 ↔ i.val=2 := by
    by_cases h1 : i.val=1
    · have h2 : i.val≠2 := by omega
      simp [F,h1,h2,hoo.ne.symm]
    by_cases h2 : i.val=2
    · simp [F,h1,h2]
    · simp [F,h1,h2,ho2]
  have hinj : Function.Injective F := by
    intro i j h
    apply Fin.ext
    by_cases hi1 : i.val=1
    · have hj1 := (hf1 j).mp (h.symm.trans ((hf1 i).mpr hi1))
      omega
    by_cases hi2 : i.val=2
    · have hj2 := (hf2 j).mp (h.symm.trans ((hf2 i).mpr hi2))
      omega
    have hj1 : j.val≠1 := fun hh => hi1 ((hf1 i).mp (h.trans ((hf1 j).mpr hh)))
    have hj2 : j.val≠2 := fun hh => hi2 ((hf2 i).mp (h.trans ((hf2 j).mpr hh)))
    have hh : (c^(e i)) a=(c^(e j)) a := f.injective (by simpa [F,hi1,hi2,hj1,hj2] using h)
    have hmod := (hcOn.pow_apply_eq_pow_apply ha).mp hh
    change e i % n = e j % n at hmod
    rw [Nat.mod_eq_of_lt (he i),Nat.mod_eq_of_lt (he j)] at hmod
    unfold e at hmod
    split at hmod <;> split at hmod <;> omega
  have h0 : F (0 : Fin (n+2)) = f a := by
    simp [F,e]
  have hone : (1:Fin (n+2)).val=1 := by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+2 by omega)]
  have htwo : (2:Fin (n+2)).val=2 := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (show 2<n+2 by omega)]
  have h1 : F (1 : Fin (n+2)) = o1 := (hf1 _).mpr hone
  have h2 : F (2 : Fin (n+2)) = o2 := (hf2 _).mpr htwo
  have hp0 (r : ℕ) (hr : 0<r) (hrn : r<n) : (c^r) a≠a := by
    intro h
    have hh := (hcOn.pow_apply_eq_pow_apply ha).mp (show (c^r) a=(c^0) a by simpa using h)
    change r % n=0 % n at hh
    rw [Nat.mod_eq_of_lt hrn,Nat.zero_mod] at hh
    omega
  have hcycle : (c^n) a=a := by
    have hh : n % n = 0 % n := by simp
    have hh' : (c^n) a=(c^0) a := (hcOn.pow_apply_eq_pow_apply ha).mpr hh
    simpa using hh'
  have edge_step (i : Fin (n+2)) : G.Adj (F (i+1)) (F i) := by
    by_cases hi0 : i.val=0
    · have h : i=0 := Fin.ext hi0
      subst i
      simpa only [zero_add,h0,h1] using hoa
    by_cases hi1 : i.val=1
    · have hh : i=1 := Fin.ext (hi1.trans hone.symm)
      have hi2 : (i+1).val=2 := by
        rw [Fin.val_add,hi1,hone,Nat.mod_eq_of_lt (show 2<n+2 by omega)]
      rw [show i+1=(2:Fin (n+2)) from Fin.ext (hi2.trans htwo.symm),hh,h1,h2]
      exact hoo
    by_cases hi2 : i.val=2
    · have hh : i=2 := Fin.ext (hi2.trans htwo.symm)
      have hi3 : (i+1).val=3 := by
        rw [Fin.val_add,hi2,hone,Nat.mod_eq_of_lt (show 3<n+2 by omega)]
      have hF3 : F (i+1)=f b := by
        unfold F e
        rw [hi3]
        norm_num
        exact hca
      rw [hF3,hh,h2]
      exact hob
    have hprev : 0 < i.val-2 ∧ i.val-2 < n := by omega
    let x := (c^(i.val-2)) a
    have hmove : c x≠x := Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr ha)
    have hxa : x≠a := hp0 _ hprev.1 hprev.2
    have hFi : F i=f x := by
      unfold F e x
      rw [if_neg hi1,if_neg hi2,if_neg hi0]
    have hsucc : F (i+1)=f (c x) := by
      by_cases hil : i.val=n+1
      · have he' : (i+1).val=0 := by rw [Fin.val_add,hil,hone,show n+1+1=n+2 by omega,Nat.mod_self]
        have e0 : i+1=0 := Fin.ext he'
        rw [e0,h0]
        congr 1
        rw [show c x=(c^n) a by
          unfold x
          rw [←Perm.mul_apply,←pow_succ',show i.val-2+1=n by omega],hcycle]
      · have he' : (i+1).val=i.val+1 := by
          rw [Fin.val_add,hone,Nat.mod_eq_of_lt (by omega)]
        simp only [F,he',show i.val+1≠1 by omega,show i.val+1≠2 by omega,if_false,e,show i.val+1≠0 by omega,
          show i.val+1-2=i.val-1 by omega]
        congr 1
        unfold x
        rw [←Perm.mul_apply,←pow_succ',show i.val-2+1=i.val-1 by omega]
    rw [hsucc,hFi]
    exact hedge x hmove hxa
  let g : cycleGraph (n+2) →g G :=
    ⟨F,fun {i j} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have h' : i-j=(1:Fin (n+2)) := Fin.ext (h.trans hone.symm)
        have e' : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact edge_step j
      · have h' : j-i=(1:Fin (n+2)) := Fin.ext (h.trans hone.symm)
        have e' : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact (edge_step i).symm⟩
  have hcont : cycleGraph (n+2) ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff (show 2<n+2 by omega)).mp hcont
  have hp' := hcyc y p hp
  rw [hlen] at hp'
  change n%4=0
  omega

theorem two_artificial_cycleType {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o1 o2 : β) (ho1 : ∀ x, f x≠o1) (ho2 : ∀ x, f x≠o2) (hoo : G.Adj o2 o1)
    (a b : α) (hab : a≠b) (hoa : G.Adj o1 (f a)) (hob : G.Adj (f b) o2)
    (σ : Perm α) (hσ : σ a=b)
    (hedge : ∀ i, σ i≠i → i≠a → G.Adj (f (σ i)) (f i)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=0 ∧ ∀ l∈rest,l%4=2 := by
  classical
  let c := σ.cycleOf a
  have ha : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [hσ]; exact hab.symm)
  have hc : c∈σ.cycleFactorsFinset := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
  have hcc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hca : c a=b := by rw [show c a=σ a from Equiv.Perm.cycleOf_apply_self _ _,hσ]
  have Lpar := two_artificial_cycle_mod G hcyc f o1 o2 ho1 ho2 hoo a b hab hoa hob c hcc hca
    (fun i hi hia => by rw [hsame i (Equiv.Perm.mem_support.mpr hi)]; exact hedge i (by rwa [←hsame i (Equiv.Perm.mem_support.mpr hi)]) hia)
  let τ := σ*c⁻¹
  have hd : Equiv.Perm.Disjoint τ c := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hs : σ=τ*c := by simp [τ]
  refine ⟨c.support.card,τ.cycleType,?_,Lpar,?_⟩
  · rw [hs,hd.cycleType_mul,hcc.cycleType]
    rw [add_comm,Multiset.singleton_add]
  · let J := G.comap f
    have hJ (u : α) (p : J.Walk u u) (hp : p.IsCycle) : p.length%4=2 := by
      let g : J →g G := ⟨f,fun {_ _} h=>h⟩
      have h := hcyc (f u) (p.map g) ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hp)
      simpa only [SimpleGraph.Walk.length_map] using h
    apply cycleType_mod_of_graph J hJ τ
    intro i hi
    have hci : c i=i := (hd i).resolve_left hi
    have hia : i≠a := by intro e; subst i; rw [hca] at hci; exact hab hci.symm
    have hi' : σ i=τ i := by rw [hs,Perm.mul_apply,hci]
    change G.Adj (f (τ i)) (f i)
    rw [←hi']
    exact hedge i (by rwa [hi']) hia


end Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix ComplexOrder
open Finset Equiv Matrix

theorem pair_sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 :=
  primal_cycle_mod (p.part i) (pair_sectors_benzenoid p hB i)
    (pair_actual_sector_no_triple p huniq i) q hq

lemma pair_sector_cycleType_embedding {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := pair_sector_all_cycle_parity hB huniq p i (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

theorem pair_sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ :=
  WeightedDet.weighted_determinant_bound _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>pair_sector_cycleType_embedding hB huniq p i f σ hσ)

theorem pair_local_special_cycleType {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (σ : Perm (pairInterior p i ⊕ Fin 2)) (hσ : σ (.inr 0)=.inr 1)
    (hedge : ∀ x,σ x≠x → x≠.inr 0 →
      IsEdge (p.part i) (pairLocalEmbedding p i (σ x)) (pairLocalEmbedding p i x)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=(if i=0 ∨ i=1 then 1 else 0) ∧ ∀ n∈rest,n%4=2 := by
  classical
  let G := primalGraph (p.part i)
  let f := pairLocalEmbedding p i
  have hport (j : Fin 2) : G.Adj (pairCenter a b o (pairPortCenterIndex (pairEnds i j))) (f (.inr j)) := by
    apply (primal_adj _ _ _).mpr
    apply physical_edge_symm
    exact (pair_actual_sector_port_edges p i j _).mpr (Or.inl rfl)
  have hc (u : Vertex) (q : G.Walk u u) (hq : q.IsCycle) :=
    pair_sector_all_cycle_parity hB huniq p i q hq
  have ho (j : Fin 2) : ∀ u,f u≠pairCenter a b o j := fun u=>pairLocalEmbedding_no_center p i u j
  have hE (x : pairInterior p i ⊕ Fin 2) (hx : σ x≠x) (hx0 : x≠.inr 0) :
      G.Adj (f (σ x)) (f x) := (primal_adj _ _ _).mpr (hedge x hx hx0)
  by_cases hi : i=0 ∨ i=1
  · have H : pairPortCenterIndex (pairEnds i 0)=pairPortCenterIndex (pairEnds i 1) := by
      rcases hi with rfl|rfl <;> rfl
    have hu := hport 0
    have hv := hport 1
    rw [←H] at hv
    have out := FluxPermCycle.one_artificial_cycleType G hc f
      (pairCenter a b o (pairPortCenterIndex (pairEnds i 0))) (ho _) (.inr 0) (.inr 1)
      (by simp) hu hv.symm σ hσ hE
    simpa only [if_pos hi] using out
  · have hi' : i=2 ∨ i=3 := by fin_cases i <;> simp_all
    have E0 : pairPortCenterIndex (pairEnds i 0)=0 := by rcases hi' with rfl|rfl <;> rfl
    have E1 : pairPortCenterIndex (pairEnds i 1)=1 := by rcases hi' with rfl|rfl <;> rfl
    have hu := hport 0; rw [E0] at hu
    have hv := hport 1; rw [E1] at hv
    have he : G.Adj (pairCenter a b o 1) (pairCenter a b o 0) :=
      ((primal_adj _ _ _).mpr (pair_center_edge_in_cross p i hi')).symm
    have out := FluxPermCycle.two_artificial_cycleType G hc f
      (pairCenter a b o 0) (pairCenter a b o 1) (ho 0) (ho 1) he (.inr 0) (.inr 1)
      (by simp) hu hv.symm σ hσ hE
    simpa only [if_neg hi] using out

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Equiv

noncomputable def pairLocalMatrix {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i ⊕ Fin 2) (pairInterior p i ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (pairD p i θ t) (pairB p i θ t) (pairC p i θ t) 0

noncomputable def pairDirectedDet {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) : ℂ :=
  (WeightedDet.addArc (pairLocalMatrix p i θ t) (.inr 0) (.inr 1)).det -
    (pairLocalMatrix p i θ t).det

lemma pair_local_matrix_eq {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) :
    pairLocalMatrix p i θ t =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)) :=
  pair_local_sector_matrix_eq p i θ hθ t

lemma pair_directed_zero_entry {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (pairLocalMatrix p i θ t) (.inr 1) (.inr 0)=0 := rfl

theorem pair_directed_norm_compare {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0≤t) :
    ‖pairDirectedDet p i θ t‖≤‖pairDirectedDet p i (fun _ _=>0) t‖ := by
  classical
  unfold pairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i θ t),
    WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i (fun _ _=>0) t)]
  rw [pair_local_matrix_eq p i θ hθ t,pair_local_matrix_eq p i (fun _ _=>0) (by simp) t]
  simp only [phaseZ_zero]
  let R (u v : pairInterior p i ⊕ Fin 2) :=
    IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)
  by_cases hi : i=0 ∨ i=1
  · exact WeightedDet.weighted_interface_norm_bound R _ _ _ _ (by simp) (localAmp_nonneg t ht)
      (fun x y _=>phaseZ_norm θ _ _) (fun σ hσ hh=>by
        simpa only [if_pos hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)
  · exact WeightedDet.weighted_cross_interface_norm_bound R _ _ _ _ (by simp) (localAmp_nonneg t ht)
      (fun x y _=>phaseZ_norm θ _ _) (fun σ hσ hh=>by
        simpa only [if_neg hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

theorem pair_directed_zero_same {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (t : ℝ) (ht : 0≤t) :
    0≤pairDirectedDet p i (fun _ _=>0) t := by
  classical
  unfold pairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i (fun _ _=>0) t),
    pair_local_matrix_eq p i (fun _ _=>0) (by simp) t]
  simp only [phaseZ_zero]
  exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ (by simp) (localAmp_nonneg t ht)
    (fun σ hσ hh=>by simpa only [if_pos hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

theorem pair_directed_zero_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : ¬(i=0 ∨ i=1))
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (t : ℝ) (ht : 0≤t) :
    ∃ r : ℝ,0≤r ∧ pairDirectedDet p i (fun _ _=>0) t=Complex.I*(r:ℂ) := by
  classical
  unfold pairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i (fun _ _=>0) t),
    pair_local_matrix_eq p i (fun _ _=>0) (by simp) t]
  simp only [phaseZ_zero]
  exact WeightedDet.weighted_cross_interface_zero_imaginary _ _ _ _ (by simp) (localAmp_nonneg t ht)
    (fun σ hσ hh=>by simpa only [if_neg hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Equiv

theorem pair_weighted_norm_compare {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp amp' : ι→ι→ℝ) (ha : ∀ u v,0≤amp u v) (hle : ∀ u v,amp u v≤amp' u v)
    (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (f u) (f v)) amp
      (fun u v=>phaseZ θ (f u) (f v))).det‖≤
    ‖(WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (f u) (f v)) amp' (fun _ _=>1)).det‖ :=
  (pair_sector_weighted_norm_bound hB huniq p i f amp ha θ).trans
    (WeightedDet.weighted_zero_norm_monotone _ amp amp' ha hle
      (fun σ hσ=>pair_sector_cycleType_embedding hB huniq p i f σ hσ))

noncomputable def loadedPairLocalMatrix {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i ⊕ Fin 2) (pairInterior p i ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (loadedPairD p i θ W r t) (pairB p i θ t) (pairC p i θ t) 0

noncomputable def loadedPairDirectedDet {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) : ℂ :=
  (WeightedDet.addArc (loadedPairLocalMatrix p i θ W r t) (.inr 0) (.inr 1)).det -
    (loadedPairLocalMatrix p i θ W r t).det

lemma loaded_pair_directed_zero_entry {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    (loadedPairLocalMatrix p i θ W r t) (.inr 1) (.inr 0)=0 := rfl

theorem loaded_pair_ordinary_norms {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex → ℝ) (hn : ∀ u v,0≤W u v) (hle : ∀ u v,W u v≤W' u v)
    (r r' : Vertex → ℝ) (hr : ∀ u,1≤r u) (hrle : ∀ u,r u≤r' u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedPairD p i θ W r t).det‖≤‖(loadedPairD p i (fun _ _=>0) W' r' t).det‖ ∧
    (∀ k : Fin 2,
      ‖(Matrix.fromBlocks (loadedPairD p i θ W r t)
        ((pairB p i θ t).submatrix id (fun _ : Fin 1=>k))
        ((pairC p i θ t).submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks (loadedPairD p i (fun _ _=>0) W' r' t)
        ((pairB p i (fun _ _=>0) t).submatrix id (fun _ : Fin 1=>k))
        ((pairC p i (fun _ _=>0) t).submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖) ∧
      ‖(loadedPairLocalMatrix p i θ W r t).det‖≤‖(loadedPairLocalMatrix p i (fun _ _=>0) W' r' t).det‖ := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  refine ⟨?_,?_,?_⟩
  · change ‖(loadedPairD p i θ W r t).det‖≤‖(loadedPairD p i θ₀ W' r' t).det‖
    unfold loadedPairD
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    simp only [θ₀,phaseZ_zero]
    apply pair_weighted_norm_compare hB huniq p i ⟨Subtype.val,Subtype.val_injective⟩
    · intro u v;split_ifs
      · positivity
      · exact mul_nonneg ht (hn _ _)
    · intro u v;split_ifs
      · exact pow_le_pow_left₀ (zero_le_one.trans (hr _)) (hrle _) 2
      · exact mul_le_mul_of_nonneg_left (hle _ _) ht
  · intro k
    change ‖(Matrix.fromBlocks (loadedPairD p i θ W r t)
      ((pairB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((pairC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedPairD p i θ₀ W' r' t)
      ((pairB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((pairC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      loaded_pair_local_sector_matrix_eq _ _ _ hθ W r hport,
      loaded_pair_local_sector_matrix_eq _ _ _ hθ₀ W' r' hport',
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact pair_weighted_norm_compare hB huniq p i
      ((oneTerminalEmbedding k).trans (pairLocalEmbedding p i)) _ _
      (fun u v=>loadedPairLocalAmp_nonneg p i W hn r t ht _ _)
      (fun u v=>loadedPairLocalAmp_mono p i W W' hle r r' hr hrle t ht _ _) θ
  · change ‖(Matrix.fromBlocks (loadedPairD p i θ W r t) (pairB p i θ t) (pairC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedPairD p i θ₀ W' r' t) (pairB p i θ₀ t) (pairC p i θ₀ t) 0).det‖
    rw [loaded_pair_local_sector_matrix_eq _ _ _ hθ W r hport,
      loaded_pair_local_sector_matrix_eq _ _ _ hθ₀ W' r' hport']
    simp only [θ₀,phaseZ_zero]
    exact pair_weighted_norm_compare hB huniq p i (pairLocalEmbedding p i) _ _
      (loadedPairLocalAmp_nonneg p i W hn r t ht)
      (loadedPairLocalAmp_mono p i W W' hle r r' hr hrle t ht) θ

theorem loaded_pair_directed_norm_compare {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex → ℝ) (hn : ∀ u v,0≤W u v) (hle : ∀ u v,W u v≤W' u v)
    (r r' : Vertex → ℝ) (hr : ∀ u,1≤r u) (hrle : ∀ u,r u≤r' u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    ‖loadedPairDirectedDet p i θ W r t‖≤‖loadedPairDirectedDet p i (fun _ _=>0) W' r' t‖ := by
  classical
  unfold loadedPairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (loaded_pair_directed_zero_entry p i θ W r t),
    WeightedDet.det_arc_difference _ _ _ (loaded_pair_directed_zero_entry p i (fun _ _=>0) W' r' t)]
  unfold loadedPairLocalMatrix
  rw [loaded_pair_local_sector_matrix_eq _ _ _ hθ W r hport,
    loaded_pair_local_sector_matrix_eq _ _ _ (by simp) W' r' hport']
  simp only [phaseZ_zero]
  let R (u v : pairInterior p i ⊕ Fin 2) :=
    IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)
  let A := loadedPairLocalAmp p i W r t
  let A' := loadedPairLocalAmp p i W' r' t
  have hA := loadedPairLocalAmp_nonneg p i W hn r t ht
  have hA' := loadedPairLocalAmp_mono p i W W' hle r r' hr hrle t ht
  by_cases hi : i=0 ∨ i=1
  · have hc (σ : Perm (pairInterior p i ⊕ Fin 2)) (hσ : σ (.inr 0)=.inr 1)
        (hh : ∀ x,σ x≠x→x≠.inr 0→R (σ x) x) :=
      (show ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 from
        by simpa only [if_pos hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)
    exact (WeightedDet.weighted_interface_norm_bound R A _ _ _ (by simp) hA
      (fun x y _=>phaseZ_norm θ _ _) hc).trans
      (WeightedDet.weighted_zero_arc_norm_monotone R A A' _ _ (by simp) hA hA' hc)
  · have hc (σ : Perm (pairInterior p i ⊕ Fin 2)) (hσ : σ (.inr 0)=.inr 1)
        (hh : ∀ x,σ x≠x→x≠.inr 0→R (σ x) x) :=
      (show ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=0 ∧ ∀ n∈rest,n%4=2 from
        by simpa only [if_neg hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)
    exact (WeightedDet.weighted_cross_interface_norm_bound R A _ _ _ (by simp) hA
      (fun x y _=>phaseZ_norm θ _ _) hc).trans
      (WeightedDet.weighted_zero_cross_arc_norm_monotone R A A' _ _ (by simp) hA hA' hc)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder
open Matrix

/-- All five exact Schur data invariants of an actual same-colour
sector remain ordered under arbitrary prior safe loads. -/
theorem loaded_pair_same_invariants {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0∨i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0≤W u v) (hle : ∀ u v,W u v≤W' u v)
    (r r' : Vertex → ℝ) (hr : ∀ u,1≤r u) (hrle : ∀ u,r u≤r' u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    (dataOf (loadedPairD p i θ W r t).det.re (loadedPairS p i θ W r t)).InvariantsLE
    (dataOf (loadedPairD p i (fun _ _=>0) W' r' t).det.re
      (loadedPairS p i (fun _ _=>0) W' r' t)) := by
  classical
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hr' (u : Vertex) : 1≤r' u := (hr u).trans (hrle u)
  have D0 := loadedPairD_pos p i θ hθ W hW r hr t
  have D1 := loadedPairD_pos p i θ₀ hθ₀ W' hW' r' hr' t
  have hu0 : IsUnit (loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt D0))
  have hu1 : IsUnit (loadedPairD p i θ₀ W' r' t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt D1))
  obtain ⟨h0,h1,h2⟩ := loaded_pair_ordinary_norms hB huniq p i θ hθ W W' hn hle
    r r' hr hrle hport hport' t ht
  have h3 := loaded_pair_directed_norm_compare p i hB huniq θ hθ W W' hn hle
    r r' hr hrle hport hport' t ht
  rw [loadedPairS_eq,loadedPairS_eq]
  exact invariant_comparison_from_norms _ _ _ _ _ _ hu0 hu1 D0.le D1.le
    (by rw [←loadedPairS_eq];exact (loadedPairSame_valid p i hi θ hθ W hW r hr t).1)
    (by rw [←loadedPairS_eq];exact (loadedPairSame_valid p i hi θ₀ hθ₀ W' hW' r' hr' t).1)
    h0 h1 h2 h3

/-- The actual weighted opposite-colour sectors compare the signed-plus
determinant invariant, with all four other invariants ordered. -/
theorem loaded_pair_cross_invariants {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=2∨i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0≤W u v) (hle : ∀ u v,W u v≤W' u v)
    (r r' : Vertex → ℝ) (hr : ∀ u,1≤r u) (hrle : ∀ u,r u≤r' u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    CrossInvLE (dataOf (loadedPairD p i θ W r t).det.re (loadedPairS p i θ W r t))
      (dataOf (loadedPairD p i (fun _ _=>0) W' r' t).det.re
        (loadedPairS p i (fun _ _=>0) W' r' t)) := by
  classical
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hr' (u : Vertex) : 1≤r' u := (hr u).trans (hrle u)
  have D0 := loadedPairD_pos p i θ hθ W hW r hr t
  have D1 := loadedPairD_pos p i θ₀ hθ₀ W' hW' r' hr' t
  have hu0 : IsUnit (loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt D0))
  have hu1 : IsUnit (loadedPairD p i θ₀ W' r' t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt D1))
  obtain ⟨h0,h1,h2⟩ := loaded_pair_ordinary_norms hB huniq p i θ hθ W W' hn hle
    r r' hr hrle hport hport' t ht
  have h3 := loaded_pair_directed_norm_compare p i hB huniq θ hθ W W' hn hle
    r r' hr hrle hport hport' t ht
  rw [loadedPairS_eq,loadedPairS_eq]
  exact cross_invariant_comparison_from_norms _ _ _ _ _ _ hu0 hu1 D0.le D1.le
    (by rw [←loadedPairS_eq];exact (loadedPairCross_valid p i hi θ hθ W hW r hr t).1)
    (by rw [←loadedPairS_eq];exact (loadedPairCross_valid p i hi θ₀ hθ₀ W' hW' r' hr' t).1)
    (by rw [←loadedPairS_eq];exact (loadedPairCross_valid p i hi θ hθ W hW r hr t).2.1)
    (by rw [←loadedPairS_eq];exact (loadedPairCross_valid p i hi θ₀ hθ₀ W' hW' r' hr' t).2.1)
    h0 h1 h2 h3

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
theorem loaded_pair_directed_zero_same {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (W : Vertex → Vertex → ℝ) (hn : ∀ u v,0≤W u v) (r : Vertex → ℝ)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    0≤loadedPairDirectedDet p i (fun _ _=>0) W r t := by
  classical
  unfold loadedPairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (loaded_pair_directed_zero_entry p i (fun _ _=>0) W r t)]
  unfold loadedPairLocalMatrix
  rw [loaded_pair_local_sector_matrix_eq p i (fun _ _=>0) (by simp) W r hport t]
  simp only [phaseZ_zero]
  exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ (by simp) (loadedPairLocalAmp_nonneg p i W hn r t ht)
    (fun σ hσ hh=>by simpa only [if_pos hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

theorem loaded_pair_directed_zero_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : ¬(i=0 ∨ i=1))
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (W : Vertex → Vertex → ℝ) (hn : ∀ u v,0≤W u v) (r : Vertex → ℝ)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    ∃ q : ℝ,0≤q ∧ loadedPairDirectedDet p i (fun _ _=>0) W r t=Complex.I*(q:ℂ) := by
  classical
  unfold loadedPairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (loaded_pair_directed_zero_entry p i (fun _ _=>0) W r t)]
  unfold loadedPairLocalMatrix
  rw [loaded_pair_local_sector_matrix_eq p i (fun _ _=>0) (by simp) W r hport t]
  simp only [phaseZ_zero]
  exact WeightedDet.weighted_cross_interface_zero_imaginary _ _ _ _ (by simp) (loadedPairLocalAmp_nonneg p i W hn r t ht)
    (fun σ hσ hh=>by simpa only [if_neg hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
lemma loaded_pair_directed_det_formula {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    loadedPairDirectedDet p i θ W r t = -((loadedPairD p i θ W r t).det*loadedPairS p i θ W r t 0 1) := by
  have hD : IsUnit (loadedPairD p i θ W r t) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedPairD_pos p i θ hθ W hW r hr t)))
  unfold loadedPairDirectedDet loadedPairLocalMatrix
  rw [interface_det_signed _ _ _ hD,←loadedPairS_eq]

theorem loaded_pair_actual_same_zero {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v) (hn : ∀ u v,0≤W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    loadedPairS p i (fun _ _=>0) W r t 0 1≤0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u= -θ u v := by simp [θ]
  let D := loadedPairD p i θ W r t
  let z := loadedPairS p i θ W r t 0 1
  have hdpos : 0<D.det := loadedPairD_pos p i θ hθ W hW r hr t
  have H := loaded_pair_directed_zero_same p i hi hB huniq W hn r hport t ht
  rw [loaded_pair_directed_det_formula p i θ hθ W hW r hr t] at H
  change 0≤-(D.det*z) at H
  rw [real_of_complex_nonneg D.det hdpos.le] at H
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  have hr := (RCLike.nonneg_iff.mp H).1
  have hs := (RCLike.nonneg_iff.mp H).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hs
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hs
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hs).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩

theorem loaded_pair_actual_cross_zero {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : ¬(i=0 ∨ i=1))
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v) (hn : ∀ u v,0≤W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (t : ℝ) (ht : 0≤t) :
    ∃ f : ℝ,0≤f ∧ loadedPairS p i (fun _ _=>0) W r t 0 1= -Complex.I*(f:ℂ) := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u= -θ u v := by simp [θ]
  let D := loadedPairD p i θ W r t
  let z := loadedPairS p i θ W r t 0 1
  have hdpos : 0<D.det := loadedPairD_pos p i θ hθ W hW r hr t
  obtain ⟨q,hq,H⟩ := loaded_pair_directed_zero_cross p i hi hB huniq W hn r hport t ht
  rw [loaded_pair_directed_det_formula p i θ hθ W hW r hr t] at H
  change -(D.det*z)=Complex.I*(q:ℂ) at H
  rw [real_of_complex_nonneg D.det hdpos.le] at H
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  refine ⟨q/D.det.re,div_nonneg hq hd.le,?_⟩
  change z= -Complex.I*((q/D.det.re:ℝ):ℂ)
  push_cast
  field_simp [show (D.det.re:ℂ)≠0 by exact_mod_cast ne_of_gt hd]
  linear_combination -H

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
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- The actual physical Schur matrix after eliminating both centers is the
exact four-terminal matrix used by the kernel-checked scalar comparison. -/
theorem pair_core_representation (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (s e f g : SectorData) (φ ψ η ξ : ℝ)
    (hs : SameShape (S 0) s φ) (he : SameShape (S 1) e ψ)
    (hf : CrossShape (S 2) f η) (hg : CrossShape (S 3) g ξ) :
    pairTerminalSum S+centralContribution t =
      adjacentCore (centerA (t^2)) (t*centerA (t^2)) s e f g φ ψ η ξ := by
  obtain ⟨hs0,hs1,hs01,hs10⟩ := hs
  obtain ⟨he0,he1,he01,he10⟩ := he
  obtain ⟨hf0,hf1,hf01,hf10⟩ := hf
  obtain ⟨hg0,hg1,hg01,hg10⟩ := hg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTerminalSum,pairTerminalLift,pairEnds,centralContribution,pairPortCenterIndex,
      adjacentCore,coreMatrix,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_four,Matrix.one_apply,
      hs0,hs1,hs01,hs10,he0,he1,he01,he10,hf0,hf1,hf01,hf10,hg0,hg1,hg01,hg10] <;> push_cast <;> ring

lemma pair_center_scalar_rel (t : ℝ) :
    centerA (t^2)^2+(t*centerA (t^2))^2=centerA (t^2)*t^2 := by
  unfold centerA
  field_simp [show 1+t^2≠0 by positivity]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidTwoAdjacent

/-- Exact elementary sum-of-squares proof of nonnegative aligned block
determinant, avoiding matrix elimination or any square-root pivot. -/
theorem alignedDet_nonneg (p q U V c d1 d2 d3 d4 : ℝ)
    (hd1 : 0<d1) (hd3 : 0<d3)
    (hP : 0≤d1*d2-p^2) (hQ : 0≤d3*d4-q^2) :
    0≤alignedDet p q U V c d1 d2 d3 d4 := by
  let T := d2*d4*U^2+d1*d3*V^2+(d2*d3+d1*d4)*c^2 -
      2*p*c*(d4*U+d3*V)-2*q*c*(d2*U+d1*V)+2*p*q*(U*V+c^2)
  have he : d1*d3*T =
      (d1*d3*V-d3*p*c-d1*q*c+p*q*U)^2 +
      (d1*d2-p^2)*(d3*c-q*U)^2 +
      (d3*d4-q^2)*(d1*c-p*U)^2 +
      (d1*d2-p^2)*(d3*d4-q^2)*U^2 := by unfold T; ring
  have H : 0≤d1*d3*T := by rw [he]; positivity
  have hT : 0≤T := nonneg_of_mul_nonneg_right H (mul_pos hd1 hd3)
  have H' := add_nonneg (add_nonneg (mul_nonneg hP hQ) hT) (sq_nonneg (U*V-c^2))
  unfold alignedDet T at *
  linarith only [H']

lemma pair_block_det_positive (a u v b F G : ℝ)
    (ha : 0≤a) (hu : 0≤u) (hv : 0≤v) (hb : 0≤b)
    (hF : 0≤F) (hG : 0≤G) (hC : b^2≤u*v) :
    0<(1+a+u+F)*(1+a+v+G)-(a-b)^2 := by
  have h₁ := mul_nonneg hu hG
  have h₂ := mul_nonneg hv hF
  have h₃ := mul_nonneg hF hG
  have h₄ := mul_nonneg (by linarith : 0≤1+a) (show 0≤u+v+F+G by positivity)
  have h₅ := mul_nonneg ha hb
  nlinarith only [h₁,h₂,h₃,h₄,h₅,hC,ha]

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent

theorem aligned_cofactor_nonneg (d1 d3 d4 q U c : ℝ)
    (hd1 : 0≤d1) (hd3 : 0<d3) (hd : 0≤d3*d4-q^2) :
    0≤d1*(d3*d4-q^2)+U^2*d3-2*U*c*q+c^2*d4 := by
  have H := add_nonneg (sq_nonneg (U*d3-c*q))
    (mul_nonneg (sq_nonneg c) hd)
  have he : (U*d3-c*q)^2+c^2*(d3*d4-q^2) =
      d3*(U^2*d3-2*U*c*q+c^2*d4) := by ring
  rw [he] at H
  have H' := nonneg_of_mul_nonneg_right H hd3
  linarith only [H',mul_nonneg hd1 hd]

/-- Same-colour off-diagonal coefficient: the exact diagonal singleton
bound pays the only negative cross interaction. -/
theorem aligned_same_coefficient_nonneg (a e c f g d3 d4 : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (he : 0≤e)
    (hc : 0≤c) (hf : 0≤f) (hg : 0≤g)
    (hd3 : a≤d3) (hd4 : a≤d4)
    (hbudget : 2*f*g≤a*(d3*d4-e^2-a^2)+c^2*(d3+d4-2*a)) :
    0≤a*(d3*d4-(a-e)^2)+c*((c+f)*d4+(c+g)*d3)-
      (a-e)*((c+f)*(c+g)+c^2) := by
  have hd3' := sub_nonneg.mpr hd3
  have hd4' := sub_nonneg.mpr hd4
  have hfg := mul_nonneg hf hg
  have H := mul_le_mul_of_nonneg_right ha1 hfg
  have h₁ : 0≤a*(d3*d4-e^2-a^2)+c^2*(d3+d4-2*a)-a*f*g := by
    linarith only [hbudget,H,hfg]
  have h₂ : 0≤c*f*(d4-a) := by positivity
  have h₃ : 0≤c*g*(d3-a) := by positivity
  have h₄ : 0≤e*(2*a^2+2*c^2+c*(f+g)+f*g) := by positivity
  linarith only [h₁,h₂,h₃,h₄]

theorem aligned_cross_coefficient_nonneg (x a b e c g d2 d4 : ℝ)
    (ha : 0≤a) (hb : 0≤b) (he : 0≤e)
    (hbe : b+e≤x) (hc : 0≤c) (hg : 0≤g)
    (hd2 : a≤d2) (hd4 : a≤d4) (hcc : a^2+c^2=a*x) :
    0≤c*(d2*d4+(c+g)^2)-(c+g)*c^2+(c+g)*(a-b)*(a-e)-
      c*d2*(a-e)-c*d4*(a-b) := by
  have h1 : 0≤d2-(a-b) := by linarith
  have h2 : 0≤d4-(a-e) := by linarith
  have h3 : 0≤x-b-e := by linarith
  have H : 0≤c*((d2-(a-b))*(d4-(a-e))+g^2)+g*(a*(x-b-e)+b*e) := by positivity
  calc
    0 ≤ c*((d2-(a-b))*(d4-(a-e))+g^2)+g*(a*(x-b-e)+b*e) := H
    _ = _ := by
      linear_combination -g*hcc

end Astra2.BenzenoidTwoAdjacent
end

end ClusterBaseD
