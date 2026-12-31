import BaseBPart2

namespace ClusterBaseB


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma elbowPhysical_center_lace_global (a b : ℤ) (j : Fin 4) (v : Vertex)
    (h : lace (elbowPhysicalCenter a b j) v) :
    ∃ k : Fin 6 ⊕ Fin 4,v=elbowPhysicalVertex a b k := by
  obtain ⟨x,y,t⟩ := v
  rw [Sum.exists]
  fin_cases j <;> cases t <;>
    simp_all [elbowPhysicalVertex,elbowPhysicalCenter,elbowPhysicalPort,
      lace_up,lace_down,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma elbowPhysical_port_pair (a b : ℤ) (i j : Fin 6) :
    lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔ (i=4 ∧ j=5) ∨ (i=5 ∧ j=4) := by
  fin_cases i <;> fin_cases j <;>
    simp [elbowPhysicalPort,lace_up,lace_down,Prod.mk.injEq] <;> omega


theorem rootAny_elbowPhysical_local_internal_port_edge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (j : Fin 2) (u : rootAny_elbowPhysicalInterior p i) :
    IsEdge (p.part i) (elbowPhysicalPort a b (elbowPhysicalEnds i j)) u.val ↔
      ∃ hi : elbowPhysicalActive i,u=rootAny_elbowPhysicalNextInside p i hi j := by
  obtain ⟨k,hki,hk⟩ := elbowPhysical_global_other_root a b i (.inl (elbowPhysicalEnds i j))
  have H' : elbowPhysicalPort a b (elbowPhysicalEnds i j)∈verts (p.part k) :=
    (rootAny_elbowPhysical_global_vertex_sector_iff p k (.inl (elbowPhysicalEnds i j))).mpr hk
  rw [rootAny_sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H']
  constructor
  · intro h
    obtain ⟨c,hc,hmem⟩ := h.2.2
    rw [Finset.mem_singleton.mp hmem] at hc
    obtain ⟨hi,he⟩ := elbowPhysicalNext_lace_unique a b i j u.val (Finset.mem_inter.mp hc).2
      ((rootAny_elbowPhysicalInterior_iff p i u.val).mp u.property).2 ⟨h.1,h.2.1⟩
    exact ⟨hi,Subtype.ext he⟩
  · rintro ⟨hi,rfl⟩
    have hl := elbowPhysicalNext_lace a b i hi j
    have hport : elbowPhysicalRoot a b i∈cellsOf (elbowPhysicalPort a b (elbowPhysicalEnds i j)) :=
      (elbowPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hport,elbowPhysicalNext_root_mem a b i hi j⟩,
      Finset.mem_singleton_self _⟩⟩

lemma rootAny_elbowPhysical_local_internal_active {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (hi : elbowPhysicalActive i) (j : Fin 2) (u : rootAny_elbowPhysicalInterior p i) :
    IsEdge (p.part i) (elbowPhysicalPort a b (elbowPhysicalEnds i j)) u.val ↔
      u=rootAny_elbowPhysicalNextInside p i hi j := by
  rw [rootAny_elbowPhysical_local_internal_port_edge]
  constructor
  · rintro ⟨h,e⟩
    exact e
  · exact fun h=>⟨hi,h⟩

theorem rootAny_elbowPhysical_internal_edge_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_elbowPhysicalInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (rootAny_sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (rootAny_elbowPhysicalInterior_iff p i u.val).mp u.property
    have e := rootAny_elbowPhysical_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩

lemma rootAny_elbowPhysical_internal_port_missing {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i k : Fin 6)
    (hk : k∉Finset.univ.image (elbowPhysicalEnds i)) (u : rootAny_elbowPhysicalInterior p i) :
    ¬IsEdge H (elbowPhysicalPort a b k) u.val := by
  intro h
  have he := (rootAny_elbowPhysical_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (rootAny_elbowPhysical_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((elbowPhysicalPort_root_iff a b i k).mp hv)

lemma rootAny_elbowPhysical_internal_center_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_elbowPhysicalInterior p i) (j : Fin 4) :
    ¬IsEdge H (elbowPhysicalCenter a b j) u.val := by
  intro h
  obtain ⟨k,hk⟩ := elbowPhysical_center_lace_global a b j u.val ⟨h.1,h.2.1⟩
  exact ((rootAny_elbowPhysicalInterior_iff p i u.val).mp u.property).2 k hk

lemma rootAny_elbowPhysical_internal_cross_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i j : Fin 6)
    (hij : i≠j) (u : rootAny_elbowPhysicalInterior p i) (v : rootAny_elbowPhysicalInterior p j) :
    ¬IsEdge H u.val v.val := by
  intro h
  have he := (rootAny_elbowPhysical_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (rootAny_elbowPhysicalInterior_iff p j v.val).mp v.property
  exact hij ((rootAny_elbowPhysical_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)


theorem elbowPhysical_global_edge_iff_lace {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b)) (i j : Fin 6 ⊕ Fin 4) :
    IsEdge H (elbowPhysicalVertex a b i) (elbowPhysicalVertex a b j) ↔
      lace (elbowPhysicalVertex a b i) (elbowPhysicalVertex a b j) := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro hl
    have main (k : Fin 4) (v : Vertex) (h : lace (elbowPhysicalCenter a b k) v) :
      IsEdge H (elbowPhysicalCenter a b k) v := by
      obtain ⟨c,hc⟩ : (cellsOf (elbowPhysicalCenter a b k)∩cellsOf v).Nonempty :=
        Finset.card_pos.mp (by rw [h.2];decide)
      exact ⟨h.1,h.2,⟨c,hc,elbowPhysical_center_full hC k (Finset.mem_inter.mp hc).1⟩⟩
    rcases i with i|i <;> rcases j with j|j
    · change lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) at hl
      refine ⟨hl.1,hl.2,elbowPhysicalRoot a b 3,?_,elbowPhysical_root_mem hC 3⟩
      change elbowPhysicalRoot a b 3 ∈ cellsOf (elbowPhysicalPort a b i) ∩ cellsOf (elbowPhysicalPort a b j)
      rcases (elbowPhysical_port_pair a b i j).mp hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [elbowPhysicalPort,elbowPhysicalRoot,cellsOf]
    · exact physical_edge_symm (main j _ (lace_symm hl))
    · exact main i _ hl
    · exact main i _ hl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def rootAny_elbowPhysicalLocalEmbedding {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_elbowPhysicalInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>elbowPhysicalPort a b (elbowPhysicalEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((rootAny_elbowPhysicalInterior_iff p i x.val).mp x.property).2 (.inl (elbowPhysicalEnds i y)) h)
    · exact False.elim (((rootAny_elbowPhysicalInterior_iff p i y.val).mp y.property).2 (.inl (elbowPhysicalEnds i x)) h.symm)
    · exact congrArg Sum.inr ((elbowPhysicalEnds_injective i) (Sum.inl.inj ((elbowPhysicalVertex_injective a b)
        (show elbowPhysicalVertex a b (.inl (elbowPhysicalEnds i x)) =
          elbowPhysicalVertex a b (.inl (elbowPhysicalEnds i y)) from h))))


lemma rootAny_elbowPhysicalLocalEmbedding_inl {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) (u : rootAny_elbowPhysicalInterior p i) :
    rootAny_elbowPhysicalLocalEmbedding p i (.inl u)=u.val := rfl

lemma rootAny_elbowPhysicalLocalEmbedding_inr {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    rootAny_elbowPhysicalLocalEmbedding p i (.inr j)=elbowPhysicalPort a b (elbowPhysicalEnds i j) := rfl


lemma rootAny_elbowPhysicalLocalEmbedding_no_center {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_elbowPhysicalInterior p i ⊕ Fin 2) (j : Fin 4) :
    rootAny_elbowPhysicalLocalEmbedding p i u≠elbowPhysicalCenter a b j := by
  cases u with
  | inl u => exact ((rootAny_elbowPhysicalInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := elbowPhysicalVertex_injective a b (show elbowPhysicalVertex a b (.inl (elbowPhysicalEnds i k)) =
      elbowPhysicalVertex a b (.inr j) from h)
    contradiction

abbrev SelectedElbowPhysicalSectorCenter (i : Fin 6) :=
  {k : Fin 4 // i∈![({0,2,3}:Finset (Fin 6)),{1,3,4},{0,1,3},{2,3,5}] k}

def selectedElbowPhysicalWholeSectorVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_elbowPhysicalInterior p i⊕Fin 2)⊕SelectedElbowPhysicalSectorCenter i) : Vertex :=
  Sum.elim (rootAny_elbowPhysicalLocalEmbedding p i) (fun k=>elbowPhysicalCenter a b k.val) u

lemma selectedElbowPhysicalWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_elbowPhysicalInterior p i⊕Fin 2)⊕SelectedElbowPhysicalSectorCenter i) :
    selectedElbowPhysicalWholeSectorVertex p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((rootAny_elbowPhysicalInterior_iff p i u.val).mp u.property).1
  · apply (rootAny_elbowPhysical_global_vertex_sector_iff p i (.inl (elbowPhysicalEnds i u))).mpr
    exact (elbowPhysicalPort_root_iff a b i _).mpr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  · apply (rootAny_elbowPhysical_global_vertex_sector_iff p i (.inr u.val)).mpr
    exact (elbowPhysical_center_root_iff a b i u.val).mpr u.property

def selectedElbowPhysicalWholeSectorMap {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_elbowPhysicalInterior p i⊕Fin 2)⊕SelectedElbowPhysicalSectorCenter i) : verts (p.part i) :=
  ⟨selectedElbowPhysicalWholeSectorVertex p i u,selectedElbowPhysicalWholeSectorVertex_mem p i u⟩

theorem selectedElbowPhysicalWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) :
    Function.Bijective (selectedElbowPhysicalWholeSectorMap p i) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((rootAny_elbowPhysicalLocalEmbedding p i).injective e)
    · exact False.elim (rootAny_elbowPhysicalLocalEmbedding_no_center p i j k.val e)
    · exact False.elim (rootAny_elbowPhysicalLocalEmbedding_no_center p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 6⊕Fin 4)=Sum.inr k.val :=
        elbowPhysicalVertex_injective a b e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 6⊕Fin 4,w.val=elbowPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      have hw : elbowPhysicalVertex a b k∈verts (p.part i) := hk ▸ w.property
      have hr := (rootAny_elbowPhysical_global_vertex_sector_iff p i k).mp hw
      rcases k with k|k
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((elbowPhysicalPort_root_iff a b i k).mp hr)
        refine ⟨.inl (.inr j),Subtype.ext ?_⟩
        change elbowPhysicalPort a b (elbowPhysicalEnds i j)=w.val
        rw [hj,hk]
        rfl
      · have hk' := (elbowPhysical_center_root_iff a b i k).mp hr
        exact ⟨.inr ⟨k,hk'⟩,Subtype.ext hk.symm⟩
    · have hn : ∀ k : Fin 6⊕Fin 4,w.val≠elbowPhysicalVertex a b k := fun k e=>h ⟨k,e⟩
      have hmem : w.val∈rootAny_elbowPhysicalInterior p i :=
        (rootAny_elbowPhysicalInterior_iff p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩

noncomputable def selectedElbowPhysicalWholeSectorEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) :
    ((rootAny_elbowPhysicalInterior p i⊕Fin 2)⊕SelectedElbowPhysicalSectorCenter i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedElbowPhysicalWholeSectorMap_bijective p i)

abbrev rootAny_ElbowPhysicalAllInterior {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) :=
  Σ i : Fin 6, rootAny_elbowPhysicalInterior p i


def rootAny_elbowPhysicalGlobalPhysicalVertex {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (u : rootAny_ElbowPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (elbowPhysicalVertex a b) u


lemma rootAny_elbowPhysicalGlobalPhysicalVertex_mem {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (u : rootAny_ElbowPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) :
    rootAny_elbowPhysicalGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨u.1,((rootAny_elbowPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := elbowPhysical_global_other_root a b 0 u
    exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨j,(rootAny_elbowPhysical_global_vertex_sector_iff p j u).mpr hroot⟩


def rootAny_elbowPhysicalGlobalMap {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (u : rootAny_ElbowPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : verts H :=
  ⟨rootAny_elbowPhysicalGlobalPhysicalVertex p u,rootAny_elbowPhysicalGlobalPhysicalVertex_mem p u⟩


theorem rootAny_elbowPhysicalGlobalMap_bijective {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) : Function.Bijective (rootAny_elbowPhysicalGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change rootAny_elbowPhysicalGlobalPhysicalVertex p u=rootAny_elbowPhysicalGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (rootAny_elbowPhysicalInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (rootAny_elbowPhysicalInterior_iff p j v.val).mp v.property
      have e : i=j := rootAny_elbowPhysical_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((rootAny_elbowPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((rootAny_elbowPhysicalInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((elbowPhysicalVertex_injective a b) H)
  · intro w
    by_cases h : ∃ k : Fin 6 ⊕ Fin 4,w.val=elbowPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (rootAny_sector_vertex_cover_general p w.val).mp w.property
      have hn (k : Fin 6 ⊕ Fin 4) : w.val≠elbowPhysicalVertex a b k := fun he=>h ⟨k,he⟩
      let wi : rootAny_elbowPhysicalInterior p i := ⟨w.val,(rootAny_elbowPhysicalInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩


noncomputable def rootAny_elbowPhysicalGlobalEquiv {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) :
    rootAny_ElbowPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4) ≃ verts H :=
  Equiv.ofBijective (rootAny_elbowPhysicalGlobalMap p) (rootAny_elbowPhysicalGlobalMap_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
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
noncomputable def rootAny_elbowPhysicalZ {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (θ : Vertex → Vertex → ℝ) (j : Fin 2) : ℂ :=
  phaseZ θ (rootAny_elbowPhysicalNextInside p i hi j).val (elbowPhysicalPort a b (elbowPhysicalEnds i j))

noncomputable def rootAny_elbowPhysicalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_elbowPhysicalInterior p i) (Fin 2) ℂ := by
  classical
  exact fun u j=>if IsEdge (p.part i) u.val (elbowPhysicalPort a b (elbowPhysicalEnds i j)) then
    Complex.I*(t:ℂ)*phaseZ θ u.val (elbowPhysicalPort a b (elbowPhysicalEnds i j)) else 0

noncomputable def rootAny_elbowPhysicalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (rootAny_elbowPhysicalInterior p i) ℂ := by
  classical
  exact fun j u=>if IsEdge (p.part i) (elbowPhysicalPort a b (elbowPhysicalEnds i j)) u.val then
    Complex.I*(t:ℂ)*phaseZ θ (elbowPhysicalPort a b (elbowPhysicalEnds i j)) u.val else 0

noncomputable def rootAny_loadedElbowPhysicalD {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_elbowPhysicalInterior p i) (rootAny_elbowPhysicalInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t

noncomputable def rootAny_loadedElbowPhysicalS {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -rootAny_elbowPhysicalC p i θ t*(rootAny_loadedElbowPhysicalD p i θ W r t)⁻¹*rootAny_elbowPhysicalB p i θ t

lemma rootAny_loadedElbowPhysicalS_eq {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedElbowPhysicalS p i θ W r t= -rootAny_elbowPhysicalC p i θ t*(rootAny_loadedElbowPhysicalD p i θ W r t)⁻¹*rootAny_elbowPhysicalB p i θ t := rfl
theorem rootAny_loadedElbowPhysicalD_pos {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    0<(rootAny_loadedElbowPhysicalD p i θ W r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : rootAny_elbowPhysicalInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t


lemma rootAny_elbowPhysical_B_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (u : rootAny_elbowPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_elbowPhysicalB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (elbowPhysicalPort a b (elbowPhysicalEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (elbowPhysicalPort a b (elbowPhysicalEnds i j)) else 0) := rfl
lemma rootAny_elbowPhysical_C_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (u : rootAny_elbowPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_elbowPhysicalC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (elbowPhysicalPort a b (elbowPhysicalEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (elbowPhysicalPort a b (elbowPhysicalEnds i j)) u.val else 0) := rfl

lemma rootAny_elbowPhysicalB_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rootAny_elbowPhysicalB p i θ t =
      terminalCouplingB (rootAny_elbowPhysicalNextInside p i hi) (rootAny_elbowPhysicalZ p i hi θ) t := by
  classical
  ext u j
  rw [rootAny_elbowPhysical_B_entry]
  have he : IsEdge (p.part i) u.val (elbowPhysicalPort a b (elbowPhysicalEnds i j)) ↔
      u=rootAny_elbowPhysicalNextInside p i hi j :=
    ⟨fun h=>(rootAny_elbowPhysical_local_internal_active p i hi j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((rootAny_elbowPhysical_local_internal_active p i hi j u).mpr h)⟩
  rw [he]
  by_cases h : u=rootAny_elbowPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingB,rootAny_elbowPhysicalZ]
  · simp [terminalCouplingB,h]

lemma rootAny_elbowPhysicalC_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t : ℝ) :
    rootAny_elbowPhysicalC p i θ t =
      terminalCouplingC (rootAny_elbowPhysicalNextInside p i hi) (rootAny_elbowPhysicalZ p i hi θ) t := by
  classical
  ext j u
  rw [rootAny_elbowPhysical_C_entry _ _ _ hθ,rootAny_elbowPhysical_local_internal_active p i hi j u]
  by_cases h : u=rootAny_elbowPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingC,rootAny_elbowPhysicalZ,phaseZ_star θ hθ]
  · simp [terminalCouplingC,h]

theorem rootAny_loadedElbowPhysicalS_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedElbowPhysicalS p i θ W r t=
      effectiveSector (rootAny_elbowPhysicalNextInside p i hi) (rootAny_elbowPhysicalZ p i hi θ)
        (rootAny_loadedElbowPhysicalD p i θ W r t) t := by
  simp [rootAny_loadedElbowPhysicalS,rootAny_elbowPhysicalB_active p i hi,
    rootAny_elbowPhysicalC_active p i hi θ hθ,effectiveSector,Matrix.neg_mul]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

noncomputable def rootAny_elbowPhysicalGlobalShift {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((rootAny_ElbowPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ((rootAny_ElbowPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ℂ :=
  physicalShift H θ (rootAny_elbowPhysicalGlobalPhysicalVertex p) t


noncomputable def rootAny_elbowPhysicalGlobalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 6,rootAny_elbowPhysicalInterior p i) (Fin 6 ⊕ Fin 4) ℂ := fun u v=>
      rootAny_elbowPhysicalGlobalShift p θ t (.inl u) (.inr v)


noncomputable def rootAny_elbowPhysicalGlobalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 6 ⊕ Fin 4) (Σ i : Fin 6,rootAny_elbowPhysicalInterior p i) ℂ := fun u v=>
      rootAny_elbowPhysicalGlobalShift p θ t (.inr u) (.inl v)


lemma rootAny_elbowPhysicalGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_elbowPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_elbowPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (elbowPhysicalEnds i k))=rootAny_elbowPhysicalB p i θ t u k := by
  classical
  rw [rootAny_elbowPhysical_B_entry]
  simp [rootAny_elbowPhysicalGlobalB,rootAny_elbowPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_elbowPhysicalGlobalPhysicalVertex,
    elbowPhysicalVertex,rootAny_elbowPhysical_internal_edge_iff p i u]


lemma rootAny_elbowPhysicalGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_elbowPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_elbowPhysicalGlobalC p θ t (.inl (elbowPhysicalEnds i k)) ⟨i,u⟩=rootAny_elbowPhysicalC p i θ t k u := by
  classical
  rw [rootAny_elbowPhysical_C_entry _ _ _ hθ]
  have h : IsEdge H (elbowPhysicalPort a b (elbowPhysicalEnds i k)) u.val ↔
      IsEdge (p.part i) (elbowPhysicalPort a b (elbowPhysicalEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((rootAny_elbowPhysical_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((rootAny_elbowPhysical_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [rootAny_elbowPhysicalGlobalC,rootAny_elbowPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_elbowPhysicalGlobalPhysicalVertex,elbowPhysicalVertex,h]


theorem rootAny_elbowPhysicalGlobalB_rowBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (rootAny_elbowPhysicalGlobalB p θ t) i=elbowPhysicalExtendB i (rootAny_elbowPhysicalB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=elbowPhysicalEnds i 0
    · subst k
      change rootAny_elbowPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (elbowPhysicalEnds i 0))=_
      rw [rootAny_elbowPhysicalGlobalB_terminal_entry]
      simp [elbowPhysicalExtendB]
    · by_cases h1 : k=elbowPhysicalEnds i 1
      · subst k
        change rootAny_elbowPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (elbowPhysicalEnds i 1))=_
        rw [rootAny_elbowPhysicalGlobalB_terminal_entry]
        simp [elbowPhysicalExtendB,h0]
      · have hk : k∉Finset.univ.image (elbowPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (elbowPhysicalPort a b k) :=
          fun h=>rootAny_elbowPhysical_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,elbowPhysicalExtendB,rootAny_elbowPhysicalGlobalB,rootAny_elbowPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_elbowPhysicalGlobalPhysicalVertex,elbowPhysicalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (elbowPhysicalCenter a b k) :=
      fun h=>rootAny_elbowPhysical_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,elbowPhysicalExtendB,rootAny_elbowPhysicalGlobalB,rootAny_elbowPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_elbowPhysicalGlobalPhysicalVertex,elbowPhysicalVertex,hno]


theorem rootAny_elbowPhysicalGlobalC_colBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (rootAny_elbowPhysicalGlobalC p θ t) i=elbowPhysicalExtendC i (rootAny_elbowPhysicalC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=elbowPhysicalEnds i 0
    · subst k
      change rootAny_elbowPhysicalGlobalC p θ t (.inl (elbowPhysicalEnds i 0)) ⟨i,u⟩=_
      rw [rootAny_elbowPhysicalGlobalC_terminal_entry _ _ _ hθ]
      simp [elbowPhysicalExtendC]
    · by_cases h1 : k=elbowPhysicalEnds i 1
      · subst k
        change rootAny_elbowPhysicalGlobalC p θ t (.inl (elbowPhysicalEnds i 1)) ⟨i,u⟩=_
        rw [rootAny_elbowPhysicalGlobalC_terminal_entry _ _ _ hθ]
        simp [elbowPhysicalExtendC,h0]
      · have hk : k∉Finset.univ.image (elbowPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := rootAny_elbowPhysical_internal_port_missing p i k hk u
        simp [colBlock,elbowPhysicalExtendC,rootAny_elbowPhysicalGlobalC,rootAny_elbowPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_elbowPhysicalGlobalPhysicalVertex,elbowPhysicalVertex,hno,h0,h1]
  · have hno := rootAny_elbowPhysical_internal_center_noedge p i u k
    simp [colBlock,elbowPhysicalExtendC,rootAny_elbowPhysicalGlobalC,rootAny_elbowPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_elbowPhysicalGlobalPhysicalVertex,elbowPhysicalVertex,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

noncomputable def elbowPhysicalCenterPotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) : Fin 4 → ℝ :=
  ![0,-θ (elbowPhysicalCenter a b 0) (elbowPhysicalCenter a b 2) - θ (elbowPhysicalCenter a b 2) (elbowPhysicalCenter a b 1),-θ (elbowPhysicalCenter a b 0) (elbowPhysicalCenter a b 2),-θ (elbowPhysicalCenter a b 0) (elbowPhysicalCenter a b 3)]

noncomputable def elbowPhysicalPortPotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) (i : Fin 6) : ℝ :=
  elbowPhysicalCenterPotential a b θ (elbowPhysicalPortCenter i)-
    θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter i)) (elbowPhysicalPort a b i)

noncomputable def elbowPhysicalTreePotential (a b : ℤ) (θ : Vertex → Vertex → ℝ)
    (w : Vertex) : ℝ :=
  (∑ i : Fin 4,if w=elbowPhysicalCenter a b i then elbowPhysicalCenterPotential a b θ i else 0)+
  (∑ i : Fin 6,if w=elbowPhysicalPort a b i then elbowPhysicalPortPotential a b θ i else 0)

noncomputable def elbowPhysicalTreePhase (a b : ℤ) (θ : Vertex → Vertex→ℝ) :=
  pairGauge θ (elbowPhysicalTreePotential a b θ)
lemma elbowPhysicalCenter_eq_iff (a b : ℤ) (i j : Fin 4) :
    elbowPhysicalCenter a b i=elbowPhysicalCenter a b j↔i=j :=
  ⟨fun h=>Sum.inr.inj (elbowPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma elbowPhysicalPort_eq_iff (a b : ℤ) (i j : Fin 6) :
    elbowPhysicalPort a b i=elbowPhysicalPort a b j↔i=j :=
  ⟨fun h=>Sum.inl.inj (elbowPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma elbowPhysicalCenter_ne_port (a b : ℤ) (i : Fin 4) (j : Fin 6) :
    elbowPhysicalCenter a b i≠elbowPhysicalPort a b j := by
  intro h
  have H := elbowPhysicalVertex_injective a b
    (show elbowPhysicalVertex a b (.inr i)=elbowPhysicalVertex a b (.inl j) from h)
  cases H


lemma elbowPhysicalTreePotential_center (a b : ℤ) (θ : Vertex → Vertex→ℝ) (i : Fin 4) :
    elbowPhysicalTreePotential a b θ (elbowPhysicalCenter a b i) =
      elbowPhysicalCenterPotential a b θ i := by
  classical
  simp [elbowPhysicalTreePotential,elbowPhysicalCenter_eq_iff,elbowPhysicalCenter_ne_port]

lemma elbowPhysicalTreePotential_port (a b : ℤ) (θ : Vertex → Vertex→ℝ) (i : Fin 6) :
    elbowPhysicalTreePotential a b θ (elbowPhysicalPort a b i) =
      elbowPhysicalPortPotential a b θ i := by
  classical
  have hn (i : Fin 6) (j : Fin 4) : elbowPhysicalPort a b i≠elbowPhysicalCenter a b j :=
    (elbowPhysicalCenter_ne_port a b j i).symm
  simp [elbowPhysicalTreePotential,elbowPhysicalPort_eq_iff,hn]

lemma elbowPhysicalTreePhase_center_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (i j : Fin 4)
    (hl : lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)) :
    elbowPhysicalTreePhase a b θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0 := by
  have H := hθ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)
  rw [elbowPhysicalTreePhase,pairGauge,elbowPhysicalTreePotential_center,elbowPhysicalTreePotential_center]
  rw [elbowPhysicalCenter_lace_iff] at hl
  fin_cases i <;> fin_cases j <;>
    simp_all [elbowPhysicalCenterPotential] <;> linarith

theorem elbowPhysicalTreePhase_port_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (j : Fin 6) :
    elbowPhysicalTreePhase a b θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter j))
      (elbowPhysicalPort a b j)=0 := by
  rw [elbowPhysicalTreePhase,pairGauge,elbowPhysicalTreePotential_center,elbowPhysicalTreePotential_port]
  unfold elbowPhysicalPortPotential
  ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidSeparated Matrix
open scoped Matrix ComplexOrder BigOperators


/-- The cell at the turn cannot have a further neighbour in its own sector.
Five of its neighbours are the other roots. Filling the sixth would make
the fourth exterior attachment (indexed by 4) a full vertex. -/
theorem elbowPhysical_turn_cell {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i)) (z : Cell) (hz : z ∈ p.part 3) :
    z=elbowPhysicalRoot a b 3 := by
  have hout : (a+2,b+1) ∉ H := by
    intro hf
    apply elbowPhysical_no_full_port hC 4
    change cellsOf (a+1,b,false)⊆H
    have h₅ : (a+2,b) ∈ H := elbowPhysical_root_mem hC 5
    have h₃ : (a+1,b+1) ∈ H := elbowPhysical_root_mem hC 3
    have ea : a+1+1=a+2 := by omega
    simp [cellsOf,ea,Finset.insert_subset_iff,h₅,h₃,hf]
  have hno (y : Cell) (hy : y∈p.part 3) :
      ¬cellGraph.Adj (elbowPhysicalRoot a b 3) y := by
    have hn (j : Fin 6) (hj : (3:Fin 6)≠j) : y≠elbowPhysicalRoot a b j := by
      intro he
      exact Finset.disjoint_left.mp (p.disj 3 j hj) hy (he.symm ▸ p.root_mem j)
    have ho : y≠(a+2,b+1) := by
      intro he
      exact hout (he ▸ (p.cover y).mpr ⟨3,hy⟩)
    obtain ⟨x,w⟩ := y
    intro h
    change cellGraph.Adj (a+1,b+1) (x,w) at h
    rcases (grid_neighbors _ _ _ _).mp h with e|e|e|e|e|e
    · apply ho; rw [e]; apply Prod.ext <;> dsimp <;> omega
    · apply hn 0 (by decide); change (x,w)=(a,b+1); rw [e]; simp
    · apply hn 4 (by decide); change (x,w)=(a+1,b+2); rw [e]; apply Prod.ext <;> dsimp <;> omega
    · apply hn 2 (by decide); change (x,w)=(a+1,b); rw [e]; simp
    · apply hn 5 (by decide); change (x,w)=(a+2,b); rw [e]; apply Prod.ext <;> dsimp <;> omega
    · apply hn 1 (by decide); change (x,w)=(a,b+2); rw [e]; apply Prod.ext <;> dsimp <;> omega
  let V := (p.part 3 : Set Cell)
  have along {x y : V} (q : (cellGraph.induce V).Walk x y) :
      x.val=elbowPhysicalRoot a b 3 → y.val=elbowPhysicalRoot a b 3 := by
    induction q with
    | nil => exact id
    | @cons u v w huv q ih =>
      intro hu
      change cellGraph.Adj u.val v.val at huv
      rw [hu] at huv
      exact (hno v.val v.property huv).elim
  obtain ⟨q⟩ := (hpart 3).2.1.preconnected ⟨_,p.root_mem 3⟩ ⟨z,hz⟩
  exact along q rfl

/-- The six corners of the turn all belong to the retained block. -/
theorem elbowPhysical_turn_empty {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i)) (i : Fin 6) (hi : elbowPhysicalSectorKind i=0) :
    IsEmpty ↥(rootAny_elbowPhysicalInterior p i) := by
  have hi3 : i=3 := by fin_cases i <;> simp [elbowPhysicalSectorKind] at hi ⊢
  subst i
  constructor
  intro w
  obtain ⟨hv,hk⟩ := (rootAny_elbowPhysicalInterior_iff p 3 w.val).mp w.property
  obtain ⟨z,hz,hv⟩ := (vert_iff _ _).mp hv
  rw [elbowPhysical_turn_cell hC p hpart z hz] at hv
  have hv' := (corner_iff _ _).mpr hv
  change w.val∈corners (a+1,b+1) at hv'
  simp only [corners,add_sub_cancel_right,Finset.mem_insert,Finset.mem_singleton] at hv'
  rcases hv' with e|e|e|e|e|e
  · exact hk (.inl 5) e
  · exact hk (.inr 2) e
  · exact hk (.inr 3) e
  · exact hk (.inr 0) e
  · exact hk (.inr 1) e
  · exact hk (.inl 4) e

theorem elbowPhysical_inactive {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i)) (i : Fin 6) (hi : elbowPhysicalSectorKind i=0)
    (θ W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (t : ℝ) :
    (rootAny_loadedElbowPhysicalD p i θ W r t).det=1 ∧ rootAny_loadedElbowPhysicalS p i θ W r t=0 := by
  let := elbowPhysical_turn_empty hC p hpart i hi
  refine ⟨Matrix.det_isEmpty,?_⟩
  ext j k
  simp [rootAny_loadedElbowPhysicalS,Matrix.mul_apply]

theorem elbowPhysical_other_kind (i : Fin 6)
    (h1 : elbowPhysicalSectorKind i≠1) (h2 : elbowPhysicalSectorKind i≠2) :
    elbowPhysicalSectorKind i=0 := by
  fin_cases i <;> simp [elbowPhysicalSectorKind] at *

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


end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
def elbowPhysicalRetainedOrder : Fin 10 → Fin 6⊕Fin 4 :=
  ![.inr 0,.inr 1,.inr 2,.inr 3,.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5]
lemma elbowPhysicalRetainedOrder_bijective : Function.Bijective elbowPhysicalRetainedOrder := by decide +kernel
noncomputable def elbowPhysicalRetainedEquiv : Fin 10≃(Fin 6⊕Fin 4) :=
  Equiv.ofBijective _ elbowPhysicalRetainedOrder_bijective
noncomputable def elbowPhysicalUngaugedMatrix (v : Fin 18 → ℝ) (φ : Fin 6→ℝ) :
    Matrix (Fin 10) (Fin 10) ℂ :=
  let P (l:List (Fin 18)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  let M (θ:Fin 6 → ℝ):Matrix (Fin 10) (Fin 10) ℂ:= (
  let I:= Complex.I
  let F (c:ℂ) (l:List (Fin 18)) (k:List (Fin 6×ℤ)):= c*(P l:ℂ)*E (A θ k)
  let u:= F 1 [] []
  let x:= I*(F 1 [0] [])
  let d i:= F 1 [0,0,i] []
  let p i j s:= F 1 [0,0,i] [(j,s)]
  let n i j s:= F (-1) [0,0,i] [(j,s)]
  !![u,0,x,x,0,x,0,0,0,0;0,u,x,0,0,0,x,0,0,x;x,x,u,0,x,0,0,0,0,0;x,0,0,u,0,0,0,x,x,0;0,0,x,0,u+d 1+d 4,I*(n 3 0 1),I*(n 6 1 1),0,0,0;x,0,0,0,I*(n 3 0 (-1)),u+d 2+d 7,0,I*(n 9 2 1),0,0;0,x,0,0,I*(n 6 1 (-1)),0,u+d 5+d 10,0,0,n 12 4 1;0,0,0,x,0,I*(n 9 2 (-1)),0,u+d 8+d 13,n 15 5 1,0;0,0,0,x,0,0,0,n 15 5 (-1),u+d 14,I*(F 1 [0] [(3,1)]);0,x,0,0,0,0,n 12 4 (-1),0,I*(F 1 [0] [(3,-1)]),u+d 11])
  M φ

/-- The two exterior terminals for sector 3 are directly joined.
Their phase is the only physical phase left outside the five loads. -/
noncomputable def elbowAngles (a b : ℤ) (θ : Vertex → Vertex → ℝ) (φ : Fin 6→ℝ) : Fin 6→ℝ :=
  ![φ 0,φ 1,φ 2,θ (elbowPhysicalPort a b 4) (elbowPhysicalPort a b 5),φ 4,φ 5]

noncomputable def elbowPhysicalScalarSector (v : Fin 18 → ℝ) (φ : Fin 6 → ℝ) :
    Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(((v 0)^2*v 1:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 3:ℝ):ℂ))*phase (φ 0);(-Complex.I*(((v 0)^2*v 3:ℝ):ℂ))*phase (-φ 0),(((v 0)^2*v 2:ℝ):ℂ)],
    !![(((v 0)^2*v 4:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 6:ℝ):ℂ))*phase (φ 1);(-Complex.I*(((v 0)^2*v 6:ℝ):ℂ))*phase (-φ 1),(((v 0)^2*v 5:ℝ):ℂ)],
    !![(((v 0)^2*v 7:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 9:ℝ):ℂ))*phase (φ 2);(-Complex.I*(((v 0)^2*v 9:ℝ):ℂ))*phase (-φ 2),(((v 0)^2*v 8:ℝ):ℂ)],
    (0 : Matrix (Fin 2) (Fin 2) ℂ),
    !![(((v 0)^2*v 10:ℝ):ℂ),(-(((v 0)^2*v 12:ℝ):ℂ))*phase (φ 4);(-(((v 0)^2*v 12:ℝ):ℂ))*phase (-φ 4),(((v 0)^2*v 11:ℝ):ℂ)],
    !![(((v 0)^2*v 13:ℝ):ℂ),(-(((v 0)^2*v 15:ℝ):ℂ))*phase (φ 5);(-(((v 0)^2*v 15:ℝ):ℂ))*phase (-φ 5),(((v 0)^2*v 14:ℝ):ℂ)]]

/-- The true original retained physical block plus all six sector
increments, before any elimination of the mixed-colour center block. -/
noncomputable def elbowPhysicalLoadRetained (H : Finset Cell) (a b : ℤ)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) :=
  physicalShift H θ (elbowPhysicalVertex a b) t+∑ i,elbowPhysicalLiftSector i (S i)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem elbowPhysicalLoadRetained_scalar_row_0 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 0 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 0 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hc02 := hgC 0 2 ((elbowPhysicalCenter_lace_iff a b 0 2).mpr (by decide))
  have hc03 := hgC 0 3 ((elbowPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hCPlit1 : θ (elbowPhysicalCenter a b 0) (elbowPhysicalPort a b 1)=0 := hgP 1
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hc02,hc03,hCPlit1] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_1 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 1 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 1 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hc12 := hgC 1 2 ((elbowPhysicalCenter_lace_iff a b 1 2).mpr (by decide))
  have hCPlit2 : θ (elbowPhysicalCenter a b 1) (elbowPhysicalPort a b 2)=0 := hgP 2
  have hCPlit5 : θ (elbowPhysicalCenter a b 1) (elbowPhysicalPort a b 5)=0 := hgP 5
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hc12,hCPlit2,hCPlit5] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_2 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 2 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 2 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hc20 := hgC 2 0 ((elbowPhysicalCenter_lace_iff a b 2 0).mpr (by decide))
  have hc21 := hgC 2 1 ((elbowPhysicalCenter_lace_iff a b 2 1).mpr (by decide))
  have hCPlit0 : θ (elbowPhysicalCenter a b 2) (elbowPhysicalPort a b 0)=0 := hgP 0
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hc20,hc21,hCPlit0] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_3 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 3 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 3 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hc30 := hgC 3 0 ((elbowPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hCPlit3 : θ (elbowPhysicalCenter a b 3) (elbowPhysicalPort a b 3)=0 := hgP 3
  have hCPlit4 : θ (elbowPhysicalCenter a b 3) (elbowPhysicalPort a b 4)=0 := hgP 4
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hc30,hCPlit3,hCPlit4] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_4 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 4 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 4 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hPClit0 : θ (elbowPhysicalPort a b 0) (elbowPhysicalCenter a b 2)=0 := hP 0
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hPClit0] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_5 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 5 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 5 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hPClit1 : θ (elbowPhysicalPort a b 1) (elbowPhysicalCenter a b 0)=0 := hP 1
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hPClit1] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_6 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 6 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 6 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hPClit2 : θ (elbowPhysicalPort a b 2) (elbowPhysicalCenter a b 1)=0 := hP 2
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hPClit2] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_7 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 7 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 7 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hPClit3 : θ (elbowPhysicalPort a b 3) (elbowPhysicalCenter a b 3)=0 := hP 3
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hPClit3] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_8 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 8 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 8 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hPClit4 : θ (elbowPhysicalPort a b 4) (elbowPhysicalCenter a b 3)=0 := hP 4
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hPClit4] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_row_9 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv) 9 j = (elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ)) 9 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := elbowPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalCenter a b i) (elbowPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) ↔
      lace (elbowPhysicalPort a b i) (elbowPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (elbowPhysicalPort a b k) (elbowPhysicalCenter a b (elbowPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (elbowPhysicalPort a b i) (elbowPhysicalCenter a b j) ↔ elbowPhysicalPortCenter i=j :=
    ⟨fun h=>(elbowPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((elbowPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hPClit5 : θ (elbowPhysicalPort a b 5) (elbowPhysicalCenter a b 1)=0 := hP 5
  have chord := hθ (elbowPhysicalPort a b 4) (elbowPhysicalPort a b 5)
  fin_cases j <;>
    simp [elbowPhysicalLoadRetained,elbowPhysicalRetainedEquiv,elbowPhysicalRetainedOrder,
      elbowPhysicalScalarSector,elbowPhysicalLiftSector,elbowPhysicalTerminalLift,elbowPhysicalEnds,
      physicalShift,physicalAdj,elbowPhysicalVertex,he,heCC,heCP,hePC,hePP,elbowPhysicalCenter_lace_iff,
      elbowPhysicalPort_center_lace_iff,elbowPhysicalPortCenter,
      elbowPhysical_port_pair,
      hPC,phaseZ,phase,elbowAngles,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,elbowPhysicalUngaugedMatrix,hPClit5,chord] <;>
    push_cast <;> ring
theorem elbowPhysicalLoadRetained_scalar_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (v : Fin 18→ℝ) (φ : Fin 6→ℝ)
    :
    (elbowPhysicalLoadRetained H a b θ (v 0) (elbowPhysicalScalarSector v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv = elbowPhysicalUngaugedMatrix v (elbowAngles a b θ φ) := by
  ext i j
  fin_cases i
  · exact elbowPhysicalLoadRetained_scalar_row_0 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_1 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_2 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_3 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_4 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_5 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_6 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_7 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_8 hC θ hθ hgC hgP v φ j
  · exact elbowPhysicalLoadRetained_scalar_row_9 hC θ hθ hgC hgP v φ j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent

/-- Exact full original retained block, including every physical
mixed-colour edge. Only the six external interior blocks are eliminated. -/
theorem rootAny_loadedElbowPhysicalGlobal_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (elbowPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (elbowPhysicalPort a b k)) (t : ℝ) :
    loadedShift H θ W r (rootAny_elbowPhysicalGlobalPhysicalVertex p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>rootAny_loadedElbowPhysicalD p i θ W r t))
        (rootAny_elbowPhysicalGlobalB p θ t) (rootAny_elbowPhysicalGlobalC p θ t) (physicalShift H θ (elbowPhysicalVertex a b) t) := by
  classical
  have hcore (k : Fin 6 ⊕ Fin 4) : unloadedAt W r (rootAny_elbowPhysicalGlobalPhysicalVertex p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,rootAny_loadedElbowPhysicalD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,rootAny_elbowPhysicalGlobalPhysicalVertex]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_elbowPhysicalInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,rootAny_elbowPhysical_internal_edge_iff p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 6=>rootAny_loadedElbowPhysicalD p k θ W r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := rootAny_elbowPhysical_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_elbowPhysicalInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,rootAny_elbowPhysicalGlobalPhysicalVertex,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    by_cases h : IsEdge H (elbowPhysicalVertex a b u) (elbowPhysicalVertex a b v) <;>
      simp [physicalShift,physicalAdj,rootAny_elbowPhysicalGlobalPhysicalVertex,Matrix.one_apply,h]


theorem rootAny_loadedElbowPhysicalGlobalSchur_sum {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    rootAny_elbowPhysicalGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_loadedElbowPhysicalD p i θ W r t))⁻¹*rootAny_elbowPhysicalGlobalB p θ t =
      -((∑ i : Fin 6,elbowPhysicalLiftSector i (rootAny_loadedElbowPhysicalS p i θ W r t)) : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ) := by
  classical
  have hD (i : Fin 6) : IsUnit (rootAny_loadedElbowPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedElbowPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_elbowPhysicalGlobalC_colBlock p i θ hθ t,rootAny_elbowPhysicalGlobalB_rowBlock p i θ t,elbowPhysicalExtend_sector_mul]
  rw [←elbowPhysicalLiftSector_neg,rootAny_loadedElbowPhysicalS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem rootAny_loaded_elbowPhysical_full_det_factorization {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u)
    (hc : ∀ k,unloadedAt W r (elbowPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (elbowPhysicalPort a b k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det =
      (∏ i : Fin 6,(rootAny_loadedElbowPhysicalD p i θ W r t).det)*
        (elbowPhysicalLoadRetained H a b θ t (fun i=>rootAny_loadedElbowPhysicalS p i θ W r t)).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).submatrix
      (rootAny_elbowPhysicalGlobalEquiv p) (rootAny_elbowPhysicalGlobalEquiv p)=loadedShift H θ W r (rootAny_elbowPhysicalGlobalPhysicalVertex p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (rootAny_elbowPhysicalGlobalEquiv p u).val=rootAny_elbowPhysicalGlobalPhysicalVertex p u := rfl
    have hh' : (rootAny_elbowPhysicalGlobalEquiv p v).val=rootAny_elbowPhysicalGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(rootAny_elbowPhysicalGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (rootAny_elbowPhysicalGlobalEquiv p),hg',
    rootAny_loadedElbowPhysicalGlobal_fromBlocks p θ hθ W r hc hport t]
  have hD (i : Fin 6) : IsUnit (rootAny_loadedElbowPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedElbowPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),det_dependent_block_diagonal,
    rootAny_loadedElbowPhysicalGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,elbowPhysicalLoadRetained]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidFourAdjacent
open scoped Matrix ComplexOrder BigOperators
/-- The only remaining scalar hypothesis is the original ten-vertex
determinant under the exact normalized physical cone and its two genuine
PSD polynomial substitutions. -/
def elbowPhysicalScalarAlignClaim : Prop :=
  ∀ (d : BentCorrectedScalarData) (φ : Fin 6→ℝ),
    d.v 10*d.v 11=d.v 16+(d.v 12)^2 →
    d.v 13*d.v 14=d.v 17+(d.v 15)^2 →
    (elbowPhysicalUngaugedMatrix d.v φ).det.re≤(elbowPhysicalUngaugedMatrix d.v 0).det.re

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
def elbowPhysicalRetainedOutsideOrder (i : Fin 6) : Fin 8 → Fin 6⊕Fin 4 :=
  ![![.inl 2,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 1,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 2,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 3,.inl 4,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 2,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3]] i

def elbowPhysicalSectorRetainedMap (i : Fin 6) : Fin 2⊕Fin 8 → Fin 6⊕Fin 4 :=
  Sum.elim (fun j=>.inl (elbowPhysicalEnds i j)) (elbowPhysicalRetainedOutsideOrder i)

lemma elbowPhysicalSectorRetainedMap_bijective (i : Fin 6) :
    Function.Bijective (elbowPhysicalSectorRetainedMap i) := by
  fin_cases i <;> decide +kernel

noncomputable def elbowPhysicalSectorRetainedEquiv (i : Fin 6) : Fin 2⊕Fin 8 ≃ Fin 6⊕Fin 4 :=
  Equiv.ofBijective _ (elbowPhysicalSectorRetainedMap_bijective i)

lemma elbowPhysicalSectorRetainedEquiv_left (i : Fin 6) (j : Fin 2) :
    elbowPhysicalSectorRetainedEquiv i (.inl j)=Sum.inl (elbowPhysicalEnds i j) := rfl

lemma elbowPhysicalSectorRetainedEquiv_right_ne (i : Fin 6) (k : Fin 8) (j : Fin 2) :
    elbowPhysicalSectorRetainedEquiv i (.inr k)≠Sum.inl (elbowPhysicalEnds i j) := by
  intro h
  have E := (elbowPhysicalSectorRetainedEquiv i).injective
    (h.trans (elbowPhysicalSectorRetainedEquiv_left i j).symm)
  cases E

lemma elbowPhysicalLiftSector_left_left (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (j k : Fin 2) :
    elbowPhysicalLiftSector i T
      (elbowPhysicalSectorRetainedEquiv i (.inl j))
      (elbowPhysicalSectorRetainedEquiv i (.inl k))=T j k := by
  have hn : elbowPhysicalEnds i 1≠elbowPhysicalEnds i 0 := by
    intro h
    exact (by decide : (1 : Fin 2)≠0) (elbowPhysicalEnds_injective i h)
  rw [elbowPhysicalSectorRetainedEquiv_left,elbowPhysicalSectorRetainedEquiv_left]
  fin_cases j <;> fin_cases k <;>
    simp [elbowPhysicalLiftSector,elbowPhysicalTerminalLift,hn,Ne.symm hn]

lemma elbowPhysicalLiftSector_right_row (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 8) (v : Fin 6⊕Fin 4) :
    elbowPhysicalLiftSector i T (elbowPhysicalSectorRetainedEquiv i (.inr k)) v=0 := by
  rcases h : elbowPhysicalSectorRetainedEquiv i (.inr k) with u|u
  · have hn0 : u≠elbowPhysicalEnds i 0 := fun e=>elbowPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : u≠elbowPhysicalEnds i 1 := fun e=>elbowPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases v with v|v <;> simp [elbowPhysicalLiftSector,elbowPhysicalTerminalLift,hn0,hn1]
  · rcases v with v|v <;> simp [elbowPhysicalLiftSector]

lemma elbowPhysicalLiftSector_right_col (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 8) (u : Fin 6⊕Fin 4) :
    elbowPhysicalLiftSector i T u (elbowPhysicalSectorRetainedEquiv i (.inr k))=0 := by
  rcases h : elbowPhysicalSectorRetainedEquiv i (.inr k) with v|v
  · have hn0 : v≠elbowPhysicalEnds i 0 := fun e=>elbowPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : v≠elbowPhysicalEnds i 1 := fun e=>elbowPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases u with u|u <;> simp [elbowPhysicalLiftSector,elbowPhysicalTerminalLift,hn0,hn1]
  · rcases u with u|u <;> simp [elbowPhysicalLiftSector]

theorem elbowPhysicalLiftSector_generic (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift (elbowPhysicalSectorRetainedEquiv i) T=elbowPhysicalLiftSector i T := by
  ext u v
  obtain ⟨j,rfl⟩:=(elbowPhysicalSectorRetainedEquiv i).surjective u
  obtain ⟨k,rfl⟩:=(elbowPhysicalSectorRetainedEquiv i).surjective v
  rcases j with j|j <;> rcases k with k|k <;>
    simp [anyRetainedLift,Matrix.submatrix_apply,elbowPhysicalLiftSector_left_left,
      elbowPhysicalLiftSector_right_row,elbowPhysicalLiftSector_right_col]

theorem elbowPhysicalSectorRetained_colour (a b : ℤ) (i : Fin 6) :
    (elbowPhysicalVertex a b (elbowPhysicalSectorRetainedEquiv i (.inl 0))).2.2=
    (elbowPhysicalVertex a b (elbowPhysicalSectorRetainedEquiv i (.inl 1))).2.2 ↔
      elbowPhysicalSectorKind i=1∨elbowPhysicalSectorKind i=3 := by
  rw [elbowPhysicalSectorRetainedEquiv_left,elbowPhysicalSectorRetainedEquiv_left]
  fin_cases i <;> simp [elbowPhysicalVertex,elbowPhysicalPort,elbowPhysicalEnds,elbowPhysicalSectorKind]

lemma elbowPhysicalLoadRetained_generic (H : Finset Cell) (a b : ℤ)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLoadCore H θ (elbowPhysicalVertex a b) t elbowPhysicalSectorRetainedEquiv S=
      elbowPhysicalLoadRetained H a b θ t S := by
  simp [anyRetainedLoadCore,elbowPhysicalLoadRetained,elbowPhysicalLiftSector_generic]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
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
noncomputable def elbowOfPhysicalSectors (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 4).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 4).b^2≤(s 4).α*(s 4).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) : BentCorrectedScalarData := by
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
  have hC_half0 : C 4≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf0]
  have hC_half5 : C 5≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf1]
  have hG00 : 0≤G 4 := path_normalize_gap_nonneg X _ hX hpsd0
  have hG01 : 0≤G 5 := path_normalize_gap_nonneg X _ hX hpsd1
  have hG1 (i : Fin 6) : G i≤1 := path_normalize_gap_le_one X _ hX (h i)
  refine ⟨![t,A 0,B 0,C 0,A 1,B 1,C 1,A 2,B 2,C 2,A 4,B 4,C 4,A 5,B 5,C 5,G 4,G 5],?_,?_,hC_half0,hC_half5,hA_sq 0, hB_sq 0, hA_sq 1, hB_sq 1, hA_sq 2, hB_sq 2, hA_sq 4, hB_sq 4, hA_sq 5, hB_sq 5⟩
  · intro i
    fin_cases i
    · exact ht.le
    · exact hA0 0
    · exact hB0 0
    · exact hC0 0
    · exact hA0 1
    · exact hB0 1
    · exact hC0 1
    · exact hA0 2
    · exact hB0 2
    · exact hC0 2
    · exact hA0 4
    · exact hB0 4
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
    · exact hA1 1
    · exact hB1 1
    · exact hC1 1
    · exact hA1 2
    · exact hB1 2
    · exact hC1 2
    · exact hA1 4
    · exact hB1 4
    · exact hC1 4
    · exact hA1 5
    · exact hB1 5
    · exact hC1 5
    · exact hG1 4
    · exact hG1 5
theorem elbowOfPhysicalSectors_psd (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 4).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 4).b^2≤(s 4).α*(s 4).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) :
    let d := elbowOfPhysicalSectors t ht s h hhalf0 hhalf1 hpsd0 hpsd1
    d.v 10*d.v 11=d.v 16+(d.v 12)^2 ∧
      d.v 13*d.v 14=d.v 17+(d.v 15)^2 := by
  dsimp [elbowOfPhysicalSectors]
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
def elbowPhysicalSectorShapes (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (q : Fin 6→SectorData) (φ : Fin 6→ℝ) : Prop :=
  ∀ i,if elbowPhysicalSectorKind i=1 then SameShape (S i) (q i) (φ i)
    else if elbowPhysicalSectorKind i=2 then CrossShape (S i) (q i) (φ i)
    else if elbowPhysicalSectorKind i=3 then PositiveSameShape (S i) (q i) (φ i)
    else S i=0

theorem elbowPhysicalSectorScalarModel_eq (t : ℝ) (ht : 0<t)
    (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 4).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 4).b^2≤(q 4).α*(q 4).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,elbowPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : elbowPhysicalSectorShapes S q φ) :
    S=elbowPhysicalScalarSector
      (elbowOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v φ := by
  have hm (x : ℝ) : t^2*(x/t^2)=x := by field_simp [ht.ne'] <;> ring
  funext i
  fin_cases i
  · have H : CrossShape (S 0) (q 0) (φ 0) := by
      simpa [elbowPhysicalSectorKind] using hs 0
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [elbowPhysicalScalarSector,elbowOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 1) (q 1) (φ 1) := by
      simpa [elbowPhysicalSectorKind] using hs 1
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [elbowPhysicalScalarSector,elbowOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 2) (q 2) (φ 2) := by
      simpa [elbowPhysicalSectorKind] using hs 2
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [elbowPhysicalScalarSector,elbowOfPhysicalSectors,hm,h0,h1,h01,h10]
  · simpa [elbowPhysicalSectorKind,elbowPhysicalScalarSector] using hs 3
  · have H : SameShape (S 4) (q 4) (φ 4) := by
      simpa [elbowPhysicalSectorKind] using hs 4
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [elbowPhysicalScalarSector,elbowOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : SameShape (S 5) (q 5) (φ 5) := by
      simpa [elbowPhysicalSectorKind] using hs 5
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [elbowPhysicalScalarSector,elbowOfPhysicalSectors,hm,h0,h1,h01,h10]
theorem elbowPhysicalSectorScalarDet_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t) (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 4).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 4).b^2≤(q 4).α*(q 4).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,elbowPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : elbowPhysicalSectorShapes S q φ) :
    (elbowPhysicalLoadRetained H a b θ t S).det =
      (elbowPhysicalUngaugedMatrix (elbowOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v (elbowAngles a b θ φ)).det := by
  rw [elbowPhysicalSectorScalarModel_eq t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S φ hcoin hs]
  let d := elbowOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  change (elbowPhysicalLoadRetained H a b θ (d.v 0) (elbowPhysicalScalarSector d.v φ)).det=
    (elbowPhysicalUngaugedMatrix d.v (elbowAngles a b θ φ)).det
  calc
    _=(((elbowPhysicalLoadRetained H a b θ (d.v 0) (elbowPhysicalScalarSector d.v φ)).submatrix
      elbowPhysicalRetainedEquiv elbowPhysicalRetainedEquiv)).det :=
      (Matrix.det_submatrix_equiv_self elbowPhysicalRetainedEquiv _).symm
    _=_ := by rw [elbowPhysicalLoadRetained_scalar_eq hC θ hθ hgC hgP d.v φ]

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

theorem elbowPhysical_compare_all_loaded_conditional
    (hAlign : elbowPhysicalScalarAlignClaim)
    {H : Finset Cell} {a b : ℤ} (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j) →
      θ (elbowPhysicalCenter a b i) (elbowPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (elbowPhysicalCenter a b (elbowPhysicalPortCenter k)) (elbowPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t)
    (d d' : Fin 6→ℝ) (S S' : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,AnyPhysicalLoadValid (fun k=>(elbowPhysicalVertex a b
      (elbowPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S i))
    (hS' : ∀ i,AnyPhysicalLoadValid (fun k=>(elbowPhysicalVertex a b
      (elbowPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S' i))
    (hd : ∀ i,0≤d i) (hd' : ∀ i,0≤d' i)
    (hb : ∀ i,PathPortBounds (t^2) (dataOf (d' i) (S' i)))
    (hhalf0 : 2*(dataOf (d' 4) (S' 4)).b≤t^2)
    (hhalf1 : 2*(dataOf (d' 5) (S' 5)).b≤t^2)
    (hpsd0 : (dataOf (d' 4) (S' 4)).b^2≤
      (dataOf (d' 4) (S' 4)).α*(dataOf (d' 4) (S' 4)).β)
    (hpsd1 : (dataOf (d' 5) (S' 5)).b^2≤
      (dataOf (d' 5) (S' 5)).α*(dataOf (d' 5) (S' 5)).β)
    (hcoin : ∀ i,elbowPhysicalSectorKind i=3 →
      (dataOf (d' i) (S' i)).α=(dataOf (d' i) (S' i)).b ∧
      (dataOf (d' i) (S' i)).β=(dataOf (d' i) (S' i)).b)
    (hzero : elbowPhysicalSectorShapes S' (fun i=>dataOf (d' i) (S' i)) 0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),
      AnyPhysicalLoadValid (fun k=>(elbowPhysicalVertex a b
        (elbowPhysicalSectorRetainedEquiv i (.inl k))).2.2) T →
      d i*(1+S i+T).det.re≤
        d' i*(1+S' i+anyRetainedAlignedOutside (elbowPhysicalSectorKind i) T).det.re) :
    (∏ i,d i)*(elbowPhysicalLoadRetained H a b θ t S).det.re≤
      (∏ i,d' i)*(elbowPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
  classical
  obtain ⟨R,hR,hdata,hscore⟩ := anyRetained_replace_all_rotated H θ hθ (elbowPhysicalVertex a b) t
    elbowPhysicalSectorRetainedEquiv elbowPhysicalSectorKind
    (elbowPhysicalSectorRetained_colour a b) d d' S S' hS hS' hd hd' hmid
  let q (i : Fin 6) := dataOf (d' i) (S' i)
  let c (i : Fin 6) (j : Fin 2) := (elbowPhysicalVertex a b
      (elbowPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hex (i : Fin 6) : ∃ φ : ℝ,
      if elbowPhysicalSectorKind i=1 then SameShape (R i) (q i) φ
      else if elbowPhysicalSectorKind i=2 then CrossShape (R i) (q i) φ
      else if elbowPhysicalSectorKind i=3 then PositiveSameShape (R i) (q i) φ
      else R i=0 := by
    by_cases h1 : elbowPhysicalSectorKind i=1
    · have he : c i 0=c i 1 := (elbowPhysicalSectorRetained_colour a b i).mpr (Or.inl h1)
      obtain ⟨φ,hφ⟩ := same_shape_exists (d' i) (R i) (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
      rw [hdata i] at hφ
      exact ⟨φ,by simpa [h1,q] using hφ⟩
    · by_cases h2 : elbowPhysicalSectorKind i=2
      · have he : c i 0≠c i 1 := by
          intro H
          have E := (elbowPhysicalSectorRetained_colour a b i).mp H
          rcases E with h|h <;> rw [h2] at h <;> contradiction
        obtain ⟨hd,hsk⟩ := anyPhysicalLoad_cross_skew (c i) _ (hR i) he
        obtain ⟨φ,hφ⟩ := cross_shape_exists (d' i) (R i) hd hsk
        rw [hdata i] at hφ
        exact ⟨φ,by simpa [h1,h2,q] using hφ⟩
      · by_cases h3 : elbowPhysicalSectorKind i=3
        · have he : c i 0=c i 1 := (elbowPhysicalSectorRetained_colour a b i).mpr (Or.inr h3)
          obtain ⟨φ,hφ⟩ := positive_same_shape_exists (d' i) (R i)
            (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
          rw [hdata i] at hφ
          exact ⟨φ,by simpa [h1,h2,h3,q] using hφ⟩
        · have hSz : S' i=0 := by simpa [elbowPhysicalSectorShapes,h1,h2,h3] using hzero i
          have hrz : R i=0 := anyPhysicalLoad_zero_of_data (c i) _ (d' i) (hR i) (by rw [hdata i,hSz])
          exact ⟨0,by simp [h1,h2,h3,hrz]⟩
  choose φ hφ using hex
  let ψ := φ
  have hψ : elbowPhysicalSectorShapes R q ψ := hφ
  let D := elbowOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  obtain ⟨ha,hb'⟩ := elbowOfPhysicalSectors_psd t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  have he := elbowPhysicalSectorScalarDet_eq hC θ hθ hgC hgP t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 R ψ hcoin hψ
  have he' := elbowPhysicalSectorScalarDet_eq hC (fun _ _=>0) (by simp) (by simp) (by simp)
    t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S' 0 hcoin hzero
  have hal : (elbowPhysicalLoadRetained H a b θ t R).det.re≤
      (elbowPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
    rw [he,he']
    have e0 : elbowAngles a b (fun _ _ => 0) 0 = 0 := by
      funext i
      fin_cases i <;> rfl
    rw [e0]
    exact hAlign D (elbowAngles a b θ ψ) ha hb'

  unfold anyRetainedLoadScore at hscore
  rw [elbowPhysicalLoadRetained_generic,elbowPhysicalLoadRetained_generic] at hscore
  exact hscore.trans (mul_le_mul_of_nonneg_left hal (Finset.prod_nonneg (fun i _=>hd' i)))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- All ten selected physical vertices are safe for actual external
weighted loading inside any of the six genuine smaller sectors. -/
theorem elbowPhysical_sector_protected_safe {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    awayFromCores (p.part i) (elbowPhysicalVertex a b k) := by
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hnot (v : Vertex) (hv : v∈elbowPhysicalCluster a b) : ¬cellsOf v⊆p.part i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact elbowPhysical_sector_selected_center_not_full p i j
  have H := closed_cluster_stars_away H (p.part i) (elbowPhysicalCluster a b) hC hsub hnot
  have center_safe (j : Fin 4) :
      awayFromCores (p.part i) (elbowPhysicalCenter a b j) ∧
        ∀ l,awayFromCores (p.part i) (terminal (elbowPhysicalCenter a b j).1
          (elbowPhysicalCenter a b j).2.1 (elbowPhysicalCenter a b j).2.2 l) := by
    have hj : elbowPhysicalCenter a b j∈elbowPhysicalCluster a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    generalize he : elbowPhysicalCenter a b j=v at hj ⊢
    obtain ⟨x,y,s⟩ := v
    exact H x y s hj
  rcases k with k|k
  · obtain ⟨j,hj⟩ := elbowPhysicalPort_is_center_terminal a b k
    change awayFromCores (p.part i) (elbowPhysicalPort a b k)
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
def selectedElbowPhysicalRetainedVertex (a b : ℤ) (i : Fin 6) :
    Fin 2⊕SelectedElbowPhysicalSectorCenter i → Vertex :=
  Sum.elim (fun j=>elbowPhysicalPort a b (elbowPhysicalEnds i j)) (fun k=>elbowPhysicalCenter a b k.val)

def selectedElbowPhysicalBlockVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) :
    rootAny_elbowPhysicalInterior p i⊕(Fin 2⊕SelectedElbowPhysicalSectorCenter i) → Vertex :=
  Sum.elim Subtype.val (selectedElbowPhysicalRetainedVertex a b i)

noncomputable def selectedElbowPhysicalBlockEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_elbowPhysicalInterior p i⊕(Fin 2⊕SelectedElbowPhysicalSectorCenter i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_elbowPhysicalInterior p i) (Fin 2) (SelectedElbowPhysicalSectorCenter i)).symm.trans
    (selectedElbowPhysicalWholeSectorEquiv p i)

lemma selectedElbowPhysicalBlockEquiv_val {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_elbowPhysicalInterior p i⊕(Fin 2⊕SelectedElbowPhysicalSectorCenter i)) :
    (selectedElbowPhysicalBlockEquiv p i u).val=selectedElbowPhysicalBlockVertex p i u := by
  rw [selectedElbowPhysicalBlockEquiv,Equiv.trans_apply,selectedElbowPhysicalWholeSectorEquiv,Equiv.ofBijective_apply]
  change selectedElbowPhysicalWholeSectorVertex p i ((Equiv.sumAssoc _ _ _).symm u)=_
  rcases u with u|(u|u)
  · simp only [Equiv.sumAssoc_symm_apply_inl,selectedElbowPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_elbowPhysicalLocalEmbedding_inl,selectedElbowPhysicalBlockVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inl,selectedElbowPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_elbowPhysicalLocalEmbedding_inr,selectedElbowPhysicalBlockVertex,Sum.elim_inr,selectedElbowPhysicalRetainedVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inr,selectedElbowPhysicalWholeSectorVertex,
      Sum.elim_inr,selectedElbowPhysicalBlockVertex,selectedElbowPhysicalRetainedVertex]

noncomputable def selectedElbowPhysicalRetainedB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_elbowPhysicalInterior p i) (Fin 2⊕SelectedElbowPhysicalSectorCenter i) ℂ :=
  fun u=>Sum.elim (rootAny_elbowPhysicalB p i θ t u) (fun _=>0)

noncomputable def selectedElbowPhysicalRetainedC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕SelectedElbowPhysicalSectorCenter i) (rootAny_elbowPhysicalInterior p i) ℂ :=
  Sum.elim (rootAny_elbowPhysicalC p i θ t) (fun _ _=>0)

lemma selectedElbowPhysicalRetained_mem_global (a b : ℤ) (i : Fin 6)
    (j : Fin 2⊕SelectedElbowPhysicalSectorCenter i) :
    selectedElbowPhysicalRetainedVertex a b i j∈elbowPhysicalGlobalSet a b := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (elbowPhysicalEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩

lemma selectedElbowPhysicalInterior_not_global {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_elbowPhysicalInterior p i) : u.val∉elbowPhysicalGlobalSet a b := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((rootAny_elbowPhysicalInterior_iff p i _).mp u.property).2 k he.symm

/-- The selected finite star modification leaves the actual loaded
sector internal block and its two genuine physical port couplings
unaltered. Every other retained-center coupling to the internal
vertices is zero by original lattice incidence. -/
theorem selectedElbowPhysicalWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (elbowPhysicalPort a b j)) (t : ℝ) :
    let U := elbowPhysicalGlobalSet a b
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (selectedElbowPhysicalBlockVertex p i) t =
    Matrix.fromBlocks (rootAny_loadedElbowPhysicalD p i θ W r t)
      (selectedElbowPhysicalRetainedB p i θ t) (selectedElbowPhysicalRetainedC p i θ t)
      (loadedShift (p.part i) φ W' r' (selectedElbowPhysicalRetainedVertex a b i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [loadedShift_safe_replace_outside (p.part i) (elbowPhysicalGlobalSet a b) (selectedElbowPhysicalBlockVertex p i)
        (.inl u) (.inl v) (Or.inl (selectedElbowPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₁,rootAny_loadedElbowPhysicalD,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedElbowPhysicalBlockVertex,h]
  · rw [loadedShift_safe_replace_outside (p.part i) (elbowPhysicalGlobalSet a b) (selectedElbowPhysicalBlockVertex p i)
        (.inl u) (.inr v) (Or.inl (selectedElbowPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show selectedElbowPhysicalRetainedB p i θ t u (.inl v)=rootAny_elbowPhysicalB p i θ t u v from rfl,
        rootAny_elbowPhysical_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,selectedElbowPhysicalBlockVertex,selectedElbowPhysicalRetainedVertex,
        ((hport (elbowPhysicalEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (elbowPhysicalCenter a b v.val) :=
        fun h=>(rootAny_elbowPhysical_internal_center_noedge p i u v.val) (physical_edge_symm ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,selectedElbowPhysicalBlockVertex,selectedElbowPhysicalRetainedVertex,
        selectedElbowPhysicalRetainedB,hno]
  · rw [loadedShift_safe_replace_outside (p.part i) (elbowPhysicalGlobalSet a b) (selectedElbowPhysicalBlockVertex p i)
        (.inr u) (.inl v) (Or.inr (selectedElbowPhysicalInterior_not_global p i v)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show selectedElbowPhysicalRetainedC p i θ t (.inl u) v=rootAny_elbowPhysicalC p i θ t u v from rfl,
        rootAny_elbowPhysical_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,selectedElbowPhysicalBlockVertex,selectedElbowPhysicalRetainedVertex,
        ((hport (elbowPhysicalEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (elbowPhysicalCenter a b u.val) v.val :=
        fun h=>(rootAny_elbowPhysical_internal_center_noedge p i v u.val) ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,selectedElbowPhysicalBlockVertex,selectedElbowPhysicalRetainedVertex,
        selectedElbowPhysicalRetainedC,hno] <;> rfl
  · rw [loadedShift_safe_replace_inside (p.part i) (elbowPhysicalGlobalSet a b) (selectedElbowPhysicalBlockVertex p i)
        (.inr u) (.inr v)
        (selectedElbowPhysicalRetained_mem_global a b i u) (selectedElbowPhysicalRetained_mem_global a b i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedElbowPhysicalBlockVertex,h]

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
theorem selectedElbowPhysicalRetainedCoupling_product {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_elbowPhysicalInterior p i) (rootAny_elbowPhysicalInterior p i) ℂ) :
    selectedElbowPhysicalRetainedC p i θ t*X*selectedElbowPhysicalRetainedB p i θ t =
      Matrix.fromBlocks (rootAny_elbowPhysicalC p i θ t*X*rootAny_elbowPhysicalB p i θ t)
        (0 : Matrix (Fin 2) (SelectedElbowPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedElbowPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_elbowPhysicalInterior p i) :
      (selectedElbowPhysicalRetainedC p i θ t*X) (.inl j) k=(rootAny_elbowPhysicalC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : SelectedElbowPhysicalSectorCenter i) (k : rootAny_elbowPhysicalInterior p i) :
      (selectedElbowPhysicalRetainedC p i θ t*X) (.inr j) k=0 := by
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
  · simp [Matrix.mul_apply,selectedElbowPhysicalRetainedB]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,selectedElbowPhysicalRetainedB]

/-- First eliminate the true physical sector interior. Its same
Schur block is retained under arbitrary modifications of the
center-star submatrix; all new loads act on the actual root cell. -/
theorem selectedElbowPhysicalWholeSector_schur {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (elbowPhysicalPort a b j)) (t : ℝ) :
    let U := elbowPhysicalGlobalSet a b
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t).det =
      (rootAny_loadedElbowPhysicalD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (selectedElbowPhysicalRetainedVertex a b i) t+
        Matrix.fromBlocks (rootAny_loadedElbowPhysicalS p i θ W r t)
          (0 : Matrix (Fin 2) (SelectedElbowPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedElbowPhysicalSectorCenter i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := elbowPhysicalGlobalSet a b
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t
  change M.det=_
  have hM : M.submatrix (selectedElbowPhysicalBlockEquiv p i) (selectedElbowPhysicalBlockEquiv p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (selectedElbowPhysicalBlockVertex p i) t := by
    unfold M
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,selectedElbowPhysicalBlockEquiv_val,
      (selectedElbowPhysicalBlockEquiv p i).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedElbowPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (rootAny_loadedElbowPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (selectedElbowPhysicalBlockEquiv p i),hM,
    selectedElbowPhysicalWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedElbowPhysicalRetainedCoupling_product]
  have hs : - (rootAny_elbowPhysicalC p i θ t*(rootAny_loadedElbowPhysicalD p i θ W r t)⁻¹*
      rootAny_elbowPhysicalB p i θ t)=rootAny_loadedElbowPhysicalS p i θ W r t := by
    rw [rootAny_loadedElbowPhysicalS_eq]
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
theorem selected_elbowPhysical_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈elbowPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (elbowPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (elbowPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕SelectedElbowPhysicalSectorCenter i) (Fin 2⊕SelectedElbowPhysicalSectorCenter i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedElbowPhysicalRetainedVertex a b i j) (selectedElbowPhysicalRetainedVertex a b i k) → M j k=0) :
    ((rootAny_loadedElbowPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedElbowPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) (SelectedElbowPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedElbowPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedElbowPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedElbowPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (SelectedElbowPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedElbowPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := selectedElbowPhysicalRetainedVertex a b i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_elbowPhysicalInterior p i⊕(Fin 2⊕SelectedElbowPhysicalSectorCenter i))=Sum.inr k := by
      apply (selectedElbowPhysicalBlockEquiv p i).injective
      apply Subtype.ext
      simpa only [selectedElbowPhysicalBlockEquiv_val,selectedElbowPhysicalBlockVertex,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    physical_retained_matrix_realization (p.part i) f hf M hdiag hskew hzero t ht
  let U := elbowPhysicalGlobalSet a b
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
  have hL := selectedElbowPhysicalWholeSector_schur p i θ φ W X hθ hW r ρ hr hport t
  have hQ := selectedElbowPhysicalWholeSector_schur p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (selectedElbowPhysicalRetainedVertex a b i) t=
      phaseFreeRetainedMatrix M := hM'
  change loadedShift (p.part i) φ X ρ (selectedElbowPhysicalRetainedVertex a b i) t=M at hM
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

theorem selected_elbowPhysical_reindexed_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈elbowPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (elbowPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (elbowPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : SelectedElbowPhysicalSectorCenter i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedElbowPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (selectedElbowPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm k)) → M j k=0) :
    ((rootAny_loadedElbowPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedElbowPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedElbowPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedElbowPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕SelectedElbowPhysicalSectorCenter i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕SelectedElbowPhysicalSectorCenter i) := hdiag (E j)
  have hs (j k : Fin 2⊕SelectedElbowPhysicalSectorCenter i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕SelectedElbowPhysicalSectorCenter i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (selectedElbowPhysicalRetainedVertex a b i j)
        (selectedElbowPhysicalRetainedVertex a b i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (selectedElbowPhysicalRetainedVertex a b i (E.symm (E j)))
          (selectedElbowPhysicalRetainedVertex a b i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_elbowPhysical_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (SelectedElbowPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedElbowPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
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
def selectedElbowPhysicalTipCenterEquiv (i : Fin 6) (hi : elbowPhysicalSectorKind i=1) :
    SelectedElbowPhysicalSectorCenter i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨elbowPhysicalPortCenter (elbowPhysicalEnds i 0),by fin_cases i <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),elbowPhysicalSectorKind i=1 → ∀ (k : Fin 4),
        i∈![({0,2,3}:Finset (Fin 6)),{1,3,4},{0,1,3},{2,3,5}] k →
        elbowPhysicalPortCenter (elbowPhysicalEnds i 0)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by intro k;cases k;rfl

lemma selectedElbowPhysicalTipCenter_val (i : Fin 6) (hi : elbowPhysicalSectorKind i=1) (j : Fin 2) :
    ((selectedElbowPhysicalTipCenterEquiv i hi).symm ()).val = elbowPhysicalPortCenter (elbowPhysicalEnds i j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl

def selectedElbowPhysicalCrossCenterEquiv (i : Fin 6) (hi : elbowPhysicalSectorKind i=2) :
    SelectedElbowPhysicalSectorCenter i ≃ Fin 2 where
  toFun := fun k=>if k.val=elbowPhysicalPortCenter (elbowPhysicalEnds i 0) then 0 else 1
  invFun := fun k=>⟨elbowPhysicalPortCenter (elbowPhysicalEnds i k),by
    fin_cases i <;> fin_cases k <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),elbowPhysicalSectorKind i=2 → ∀ (k : Fin 4),
        i∈![({0,2,3}:Finset (Fin 6)),{1,3,4},{0,1,3},{2,3,5}] k →
        elbowPhysicalPortCenter (elbowPhysicalEnds i (if k=elbowPhysicalPortCenter (elbowPhysicalEnds i 0) then 0 else 1))=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro k
    fin_cases i <;> fin_cases k <;> first | contradiction | rfl

lemma elbowPhysical_port_center_root_mem (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    elbowPhysicalRoot a b i∈cellsOf (elbowPhysicalCenter a b (elbowPhysicalPortCenter (elbowPhysicalEnds i j))) := by
  apply (elbowPhysical_center_root_iff a b i _).mpr
  have h : ∀ (i : Fin 6) (j : Fin 2),
      i∈![({0,2,3}:Finset (Fin 6)),{1,3,4},{0,1,3},{2,3,5}] (elbowPhysicalPortCenter (elbowPhysicalEnds i j)) := by decide +kernel
  exact h i j

lemma elbowPhysical_sector_retained_spoke {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    IsEdge (p.part i) (elbowPhysicalPort a b (elbowPhysicalEnds i j))
      (elbowPhysicalCenter a b (elbowPhysicalPortCenter (elbowPhysicalEnds i j))) := by
  have hl := lace_symm ((elbowPhysicalPort_center_lace_iff a b (elbowPhysicalEnds i j) _).mpr rfl)
  have hc : elbowPhysicalRoot a b i∈cellsOf (elbowPhysicalPort a b (elbowPhysicalEnds i j)) :=
    (elbowPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hc,elbowPhysical_port_center_root_mem a b i j⟩,p.root_mem i⟩⟩

lemma elbowPhysical_sector_retained_center_edge {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (j k : SelectedElbowPhysicalSectorCenter i)
    (hl : lace (elbowPhysicalCenter a b j.val) (elbowPhysicalCenter a b k.val)) :
    IsEdge (p.part i) (elbowPhysicalCenter a b j.val) (elbowPhysicalCenter a b k.val) := by
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr
    ⟨(elbowPhysical_center_root_iff a b i j.val).mpr j.property,(elbowPhysical_center_root_iff a b i k.val).mpr k.property⟩,
    p.root_mem i⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Both true endpoint stars use only the two actual physical spokes
of their own selected center. -/
theorem selected_elbowPhysical_star_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (hi : elbowPhysicalSectorKind i=1)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedElbowPhysicalTipCenterEquiv i hi)
    let f := (selectedElbowPhysicalRetainedVertex a b i) ∘ E.symm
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
    change IsEdge (p.part i) (elbowPhysicalPort a b (elbowPhysicalEnds i j))
      (elbowPhysicalCenter a b (((selectedElbowPhysicalTipCenterEquiv i hi).symm ()).val))
    rw [selectedElbowPhysicalTipCenter_val i hi j]
    exact elbowPhysical_sector_retained_spoke p i j
  · cases j
    apply False.elim
    apply hn
    change IsEdge (p.part i) (elbowPhysicalCenter a b (((selectedElbowPhysicalTipCenterEquiv i hi).symm ()).val))
      (elbowPhysicalPort a b (elbowPhysicalEnds i k))
    rw [selectedElbowPhysicalTipCenter_val i hi k]
    exact physical_edge_symm (elbowPhysical_sector_retained_spoke p i k)
  · cases j;cases k;exact (hjk rfl).elim

theorem selected_elbowPhysical_cross_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (hi : elbowPhysicalSectorKind i=2)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedElbowPhysicalCrossCenterEquiv i hi)
    let f := (selectedElbowPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairPathRetainedMatrix q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairPathRetained_valid q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (elbowPhysical_sector_retained_spoke p i j))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (physical_edge_symm (elbowPhysical_sector_retained_spoke p i j)))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i)
      (elbowPhysicalCenter a b ((selectedElbowPhysicalCrossCenterEquiv i hi).symm j).val)
      (elbowPhysicalCenter a b ((selectedElbowPhysicalCrossCenterEquiv i hi).symm k).val)
    apply elbowPhysical_sector_retained_center_edge p i
    apply (elbowPhysicalCenter_lace_iff a b _ _).mpr
    have hv (j : Fin 2) : ((selectedElbowPhysicalCrossCenterEquiv i hi).symm j).val =
        elbowPhysicalPortCenter (elbowPhysicalEnds i j) := rfl
    simp only [hv]
    have hne : j≠k := fun h=>hjk (congrArg Sum.inr h)
    have h : ∀ (i : Fin 6) (j k : Fin 2),
        elbowPhysicalSectorKind i=2 → j≠k →
        let u := elbowPhysicalPortCenter (elbowPhysicalEnds i j)
        let v := elbowPhysicalPortCenter (elbowPhysicalEnds i k)
        (u=0 ∧ v=2) ∨ (u=2 ∧ v=0) ∨ (u=0 ∧ v=3) ∨ (u=3 ∧ v=0) ∨ (u=1 ∧ v=2) ∨ (u=2 ∧ v=1) := by decide +kernel
    exact h i j k hi hne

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
theorem selected_elbowPhysical_same_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (hi : elbowPhysicalSectorKind i=1) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈elbowPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (elbowPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (elbowPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedElbowPhysicalD p i θ W r t).det.re*(1+rootAny_loadedElbowPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedElbowPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedElbowPhysicalS p i (fun _ _=>0) W' r' t+alignedSamePort T).det.re := by
  apply arbitrary_same_load_of_star_comparison _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := rootAny_loadedElbowPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedElbowPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_elbowPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedElbowPhysicalTipCenterEquiv i hi)
    (pairStarRetainedMatrix x y d φ) (pairStarRetained_valid x y d φ hd).1
    (pairStarRetained_valid x y d φ hd).2.1
    (selected_elbowPhysical_star_physical_support p i hi x y d φ hd)
  rw [pairStarRetained_phaseFree x y d φ hx hy] at H
  have hi0 : (rootAny_loadedElbowPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedElbowPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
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
theorem selected_elbowPhysical_cross_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (i : Fin 6) (hi : elbowPhysicalSectorKind i=2) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈elbowPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (elbowPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (elbowPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0 ≤ T i i)
    (hskew : star (T 1 0)= -T 0 1) :
    (rootAny_loadedElbowPhysicalD p i θ W r t).det.re*(1+rootAny_loadedElbowPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedElbowPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedElbowPhysicalS p i (fun _ _=>0) W' r' t+
          (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
            -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply arbitrary_opposite_load_of_path_comparison _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := rootAny_loadedElbowPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedElbowPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_elbowPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedElbowPhysicalCrossCenterEquiv i hi)
    (pairPathRetainedMatrix q x d e φ) (pairPathRetained_valid q x d e φ hd he).1
    (pairPathRetained_valid q x d e φ hd he).2.1
    (selected_elbowPhysical_cross_physical_support p i hi q x d e φ hd he)
  rw [pairPathRetained_phaseFree q x d e φ hq.le hx] at H
  have hi0 : (rootAny_loadedElbowPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedElbowPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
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

def rootAny_elbowPhysicalNextSameColor {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (hk : elbowPhysicalSectorKind i=1∨elbowPhysicalSectorKind i=3)
    (j : Fin 2) : {u : rootAny_elbowPhysicalInterior p i // ¬u.val.2.2≠(elbowPhysicalNext a b i 0).2.2} :=
  ⟨rootAny_elbowPhysicalNextInside p i hi j,by
    change ¬(elbowPhysicalNext a b i j).2.2≠(elbowPhysicalNext a b i 0).2.2
    have H : elbowPhysicalSectorKind i≠2 := by rcases hk with h|h <;> rw [h] <;> decide
    have h := (elbowPhysicalNext_color a b i hi).mpr H
    fin_cases j <;> simp_all⟩

lemma rootAny_elbowPhysicalNextSameColor_inj {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (hk : elbowPhysicalSectorKind i=1) :
    Function.Injective (rootAny_elbowPhysicalNextSameColor p i hi (Or.inl hk)) := by
  intro j k h
  exact rootAny_elbowPhysicalNextInside_injective p i hi (Or.inl hk) (congrArg Subtype.val h)

theorem rootAny_loadedElbowPhysicalSame_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (hk : elbowPhysicalSectorKind i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedElbowPhysicalS p i θ W r t).PosSemidef ∧
      (dataOf (rootAny_loadedElbowPhysicalD p i θ W r t).det.re
        (rootAny_loadedElbowPhysicalS p i θ W r t)).Valid (t^2) := by
  rw [rootAny_loadedElbowPhysicalS_active p i hi θ hθ]
  exact weighted_sector_valid (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_elbowPhysicalInterior p i=>u.val.2.2) (elbowPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_elbowPhysicalNextSameColor p i hi (Or.inl hk)) (rootAny_elbowPhysicalNextSameColor_inj p i hi hk)
    (rootAny_elbowPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedElbowPhysicalCoincident_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (hk : elbowPhysicalSectorKind i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedElbowPhysicalS p i θ W r t).PosSemidef ∧
      let d := dataOf (rootAny_loadedElbowPhysicalD p i θ W r t).det.re
        (rootAny_loadedElbowPhysicalS p i θ W r t)
      d.α=d.b ∧ d.β=d.b ∧ 0≤d.b ∧ d.b≤t^2 := by
  rw [rootAny_loadedElbowPhysicalS_active p i hi θ hθ]
  let e := rootAny_elbowPhysicalNextSameColor p i hi (Or.inr hk)
  constructor
  · exact weighted_coincident_port_sector_psd (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_elbowPhysicalInterior p i=>u.val.2.2)
      (elbowPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t e (rootAny_elbowPhysicalZ p i hi θ)
  · exact starCoincident_exact_mass (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_elbowPhysicalInterior p i=>u.val.2.2)
      (elbowPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
      (rootAny_elbowPhysicalNextInside p i hi) (rootAny_elbowPhysicalNextInside_coincident p i hi hk)
      (rootAny_elbowPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedElbowPhysicalCoincident_zero_shape {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (hk : elbowPhysicalSectorKind i=3)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    PositiveSameShape (rootAny_loadedElbowPhysicalS p i (fun _ _=>0) W r t)
      (dataOf (rootAny_loadedElbowPhysicalD p i (fun _ _=>0) W r t).det.re
        (rootAny_loadedElbowPhysicalS p i (fun _ _=>0) W r t)) 0 := by
  have hp := (rootAny_loadedElbowPhysicalCoincident_valid p i hi hk (fun _ _=>0) (by simp) W hW r hr t).1
  apply positive_same_shape_zero _ _ hp
  rw [rootAny_loadedElbowPhysicalS_active p i hi _ (by simp)]
  convert weighted_coincident_port_zero_cross_nonneg
    (loadedAdj (p.part i) (fun _ _=>0) W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_elbowPhysicalInterior p i=>u.val.2.2)
    (elbowPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ _ (by simp) W hW _) (loadedAdj_same_color _ _ W _) t
    (rootAny_elbowPhysicalNextInside p i hi) (rootAny_elbowPhysicalNextInside_coincident p i hi hk) using 1
  unfold rootAny_loadedElbowPhysicalD rootAny_elbowPhysicalZ
  simp [phaseZ,loadedShift]

theorem rootAny_loadedElbowPhysicalCross_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (hk : elbowPhysicalSectorKind i=2)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (∀ j,0≤rootAny_loadedElbowPhysicalS p i θ W r t j j) ∧
    star (rootAny_loadedElbowPhysicalS p i θ W r t 1 0)= -rootAny_loadedElbowPhysicalS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (rootAny_loadedElbowPhysicalD p i θ W r t).det.re (rootAny_loadedElbowPhysicalS p i θ W r t)) ∧
    (dataOf (rootAny_loadedElbowPhysicalD p i θ W r t).det.re (rootAny_loadedElbowPhysicalS p i θ W r t)).b≤t^2 := by
  have hc : (rootAny_elbowPhysicalNextInside p i hi 0).val.2.2≠(rootAny_elbowPhysicalNextInside p i hi 1).val.2.2 := by
    intro h
    exact (elbowPhysicalNext_color a b i hi).mp h hk
  rw [rootAny_loadedElbowPhysicalS_active p i hi θ hθ]
  obtain ⟨h0,h1,h2⟩ := weighted_cross_sector_valid (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_elbowPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_elbowPhysicalNextInside p i hi) (rootAny_elbowPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _) hc
  refine ⟨h0,h1,h2,?_⟩
  exact weighted_effective_all_port_bound (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_elbowPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_elbowPhysicalNextInside p i hi) (rootAny_elbowPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

/-- Genuine physical resolvent contraction bounds every active load
entry, including its diagonal, by t squared. -/
theorem rootAny_loadedElbowPhysical_all_entry_bound {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H) (i : Fin 6)
    (hi : elbowPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) (j k : Fin 2) :
    ‖rootAny_loadedElbowPhysicalS p i θ W r t j k‖≤t^2 := by
  rw [rootAny_loadedElbowPhysicalS_active p i hi θ hθ]
  let e := rootAny_elbowPhysicalNextInside p i hi
  let z := rootAny_elbowPhysicalZ p i hi θ
  let D := rootAny_loadedElbowPhysicalD p i θ W r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext a b;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t j k‖≤t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) (fun l=>phaseZ_norm θ _ _) j k]
  have H := weighted_inverse_all_entry_norm_le_one (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_elbowPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t (e j) (e k)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one,rootAny_loadedElbowPhysicalD,loadedShift] using H'
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- The six sectors, including the trivial sector at the turn, have the exact physical load
signature and normalized modulus bounds. Only the same-colour
distinct endpoints supply PSD gaps and half bounds. -/
theorem elbowPhysical_sector_real_data {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex→ℝ) (hr : ∀ u,1≤r u) (t : ℝ) (i : Fin 6) :
    let T := rootAny_loadedElbowPhysicalS p i θ W r t
    let q := dataOf (rootAny_loadedElbowPhysicalD p i θ W r t).det.re T
    AnyPhysicalLoadValid (fun j=>(elbowPhysicalVertex a b
      (elbowPhysicalSectorRetainedEquiv i (.inl j))).2.2) T ∧
    PathPortBounds (t^2) q ∧
    (elbowPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (elbowPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2) := by
  let T := rootAny_loadedElbowPhysicalS p i θ W r t
  let q := dataOf (rootAny_loadedElbowPhysicalD p i θ W r t).det.re T
  let c (j : Fin 2) := (elbowPhysicalVertex a b (elbowPhysicalSectorRetainedEquiv i (.inl j))).2.2
  change AnyPhysicalLoadValid c T ∧ PathPortBounds (t^2) q ∧
    (elbowPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (elbowPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2)
  have hc : c 0=c 1 ↔ elbowPhysicalSectorKind i=1∨elbowPhysicalSectorKind i=3 :=
    elbowPhysicalSectorRetained_colour a b i
  have hb (hi : elbowPhysicalActive i) (j l : Fin 2) : ‖T j l‖≤t^2 :=
    rootAny_loadedElbowPhysical_all_entry_bound p i hi θ hθ W hW r hr t j l
  have ha (hi : elbowPhysicalActive i) : q.α≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 0 0))
  have hβ (hi : elbowPhysicalActive i) : q.β≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 1 1))
  have hkall : ∀ j : Fin 6,elbowPhysicalSectorKind j=0∨elbowPhysicalSectorKind j=1∨
      elbowPhysicalSectorKind j=2∨elbowPhysicalSectorKind j=3 := by decide +kernel
  rcases hkall i with hk|hk|hk|hk
  · have hzero : T=0 := (elbowPhysical_inactive hC p hpart i hk θ W r t).2
    refine ⟨hzero.symm ▸ anyPhysicalLoad_zero c,?_,?_,?_⟩
    · simp [q,hzero,PathPortBounds,dataOf,sq_nonneg t]
    · simp [hk]
    · simp [hk]
  · have hi : elbowPhysicalActive i := by rw [elbowPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedElbowPhysicalSame_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inl hk)) hp,
      pathPortBounds_of_same (t^2) q hq (sq_nonneg t) (ha hi) (hβ hi),
      fun _=>hq,fun h=>False.elim ((by decide : (1:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : elbowPhysicalActive i := by rw [elbowPhysicalActive,hk];decide
    obtain ⟨hd,hsk,hq,hb'⟩ := rootAny_loadedElbowPhysicalCross_valid p i hi hk θ hθ W hW r hr t
    have he : c 0≠c 1 := by
      intro h;rcases hc.mp h with e|e <;> rw [hk] at e <;> contradiction
    exact ⟨anyPhysicalLoad_of_cross c T he ⟨hd,hsk⟩,
      pathPortBounds_of_cross (t^2) q hq (ha hi) (hβ hi) hb',
      fun h=>False.elim ((by decide : (2:Fin 4)≠1) (hk.symm.trans h)),
      fun h=>False.elim ((by decide : (2:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : elbowPhysicalActive i := by rw [elbowPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedElbowPhysicalCoincident_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inr hk)) hp,
      pathPortBounds_of_coincident (t^2) q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2,
      fun h=>False.elim ((by decide : (3:Fin 4)≠1) (hk.symm.trans h)),fun _=>hq⟩

/-- Genuine original weighted comparison for any closed four-center
elbow core, conditional only on the exact scalar determinant
inequality, using strongly weighted smaller-body comparisons. -/
theorem good_loaded_selected_elbowPhysical_join_conditional {H : Finset Cell}
    (hAlign : elbowPhysicalScalarAlignClaim) (a b : ℤ)
    (hC : closedFullCluster H (elbowPhysicalCluster a b))
    (p : RootedSectorPartitionAny (elbowPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 4) : cellsOf (elbowPhysicalCenter a b k)⊆H :=
    elbowPhysical_center_full hC k
  have protect (A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (elbowPhysicalCenter a b k)) ∧
        ∀ k,unloadedAt A R (elbowPhysicalPort a b k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : elbowPhysicalCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := elbowPhysicalPort_is_center_terminal a b k
      rw [hj]
      have hk := hfull (elbowPhysicalPortCenter k)
      generalize he : elbowPhysicalCenter a b (elbowPhysicalPortCenter k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 6) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 6) (u : Vertex) (hu' : u∈elbowPhysicalGlobalSet a b) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hu'
    exact elbowPhysical_sector_protected_safe hC p i k
  let ψ := elbowPhysicalTreePhase a b θ
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (elbowPhysicalTreePotential a b θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hgC := elbowPhysicalTreePhase_center_zero a b θ hθ
  have hgP := elbowPhysicalTreePhase_port_zero a b θ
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
  rw [←loadedShift_pairGauge_det H θ W r (elbowPhysicalTreePotential a b θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖≤‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    rootAny_loaded_elbowPhysical_full_det_factorization p ψ hψ W hW r hr hc hm t,
    rootAny_loaded_elbowPhysical_full_det_factorization p θ₀ hθ₀ W' hW' r' hr' hc' hm' t]
  let S (i : Fin 6) := rootAny_loadedElbowPhysicalS p i ψ W r t
  let S' (i : Fin 6) := rootAny_loadedElbowPhysicalS p i θ₀ W' r' t
  let e (i : Fin 6) := (rootAny_loadedElbowPhysicalD p i ψ W r t).det.re
  let e' (i : Fin 6) := (rootAny_loadedElbowPhysicalD p i θ₀ W' r' t).det.re
  let col (i : Fin 6) (j : Fin 2) := (elbowPhysicalVertex a b (elbowPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hcol (i : Fin 6) : col i 0=col i 1 ↔ elbowPhysicalSectorKind i=1∨elbowPhysicalSectorKind i=3 :=
    elbowPhysicalSectorRetained_colour a b i
  have he (i : Fin 6) : 0<e i :=
    (RCLike.pos_iff.mp (rootAny_loadedElbowPhysicalD_pos p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 6) : 0<e' i :=
    (RCLike.pos_iff.mp (rootAny_loadedElbowPhysicalD_pos p i θ₀ hθ₀ W' hW' r' hr' t)).1
  have hdata (i : Fin 6) := elbowPhysical_sector_real_data hC p hpart ψ hψ W hW r hr t i
  have hdata' (i : Fin 6) := elbowPhysical_sector_real_data hC p hpart θ₀ hθ₀ W' hW' r' hr' t i
  have hS (i : Fin 6) : AnyPhysicalLoadValid (col i) (S i) := (hdata i).1
  have hS' (i : Fin 6) : AnyPhysicalLoadValid (col i) (S' i) := (hdata' i).1
  have hv0 := (hdata' 4).2.2.1 (by decide)
  have hv1 := (hdata' 5).2.2.1 (by decide)
  have hzero : elbowPhysicalSectorShapes S' (fun i=>dataOf (e' i) (S' i)) 0 := by
    intro i
    by_cases h1 : elbowPhysicalSectorKind i=1
    · simp only [h1,if_true]
      have hpsd := anyPhysicalLoad_same_psd (col i) _ (hS' i) ((hcol i).mpr (Or.inl h1))
      apply same_shape_of_self_load_compare (e' i) (he' i) (S' i) hpsd
      intro T hT
      exact selected_elbowPhysical_same_load_compare p i h1 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
        (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
        (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
    · by_cases h2 : elbowPhysicalSectorKind i=2
      · simp only [h1,h2,if_false,if_true]
        have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩ := anyPhysicalLoad_cross_skew (col i) _ (hS' i) hncol
        apply cross_shape_of_self_load_compare (e' i) (he' i) (S' i) hdiag hskew
        exact selected_elbowPhysical_cross_load_compare p i h2 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
          (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
          (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht (S' i) hdiag hskew
      · have hk := elbowPhysical_other_kind i h1 h2
        simp only [hk,show (0:Fin 4)≠1 from by decide,show (0:Fin 4)≠2 from by decide,
          show (0:Fin 4)≠3 from by decide,if_false]
        exact (elbowPhysical_inactive hC p hpart i hk θ₀ W' r' t).2
  have hmid (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (col i) T) :
      e i*(1+S i+T).det.re≤e' i*(1+S' i+anyRetainedAlignedOutside (elbowPhysicalSectorKind i) T).det.re := by
    by_cases h1 : elbowPhysicalSectorKind i=1
    · have hT' := anyPhysicalLoad_same_psd (col i) T hT ((hcol i).mpr (Or.inl h1))
      simpa [anyRetainedAlignedOutside,h1] using selected_elbowPhysical_same_load_compare p i h1
        (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
        (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
    · by_cases h2 : elbowPhysicalSectorKind i=2
      · have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩:=anyPhysicalLoad_cross_skew (col i) _ hT hncol
        simpa [anyRetainedAlignedOutside,h2,alignedOppositePort] using selected_elbowPhysical_cross_load_compare p i h2
          (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hdiag hskew
      · have hk := elbowPhysical_other_kind i h1 h2
        have hncol : col i 0≠col i 1 := by
          intro hh
          rcases (hcol i).mp hh with h|h <;> rw [hk] at h <;> contradiction
        obtain ⟨_,hskew⟩ := anyPhysicalLoad_cross_skew (col i) T hT hncol
        obtain ⟨Q,_,_,_,_,_,hdet⟩ := align_opposite_port_similarity T hskew
        have hsame : (1+alignedOppositePort T).det=(1+T).det := by simpa using hdet 0
        obtain ⟨hd,hz⟩ := elbowPhysical_inactive hC p hpart i hk ψ W r t
        obtain ⟨hd',hz'⟩ := elbowPhysical_inactive hC p hpart i hk θ₀ W' r' t
        simp [e,e',S,S',hz,hz',hd,hd',hk,anyRetainedAlignedOutside,hsame]
  have H := elbowPhysical_compare_all_loaded_conditional hAlign hC ψ hψ hgC hgP t ht e e' S S' hS hS'
    (fun i=>(he i).le) (fun i=>(he' i).le) (fun i=>(hdata' i).2.1)
    hv0.2.2.2.2.1 hv1.2.2.2.2.1 hv0.2.2.2.2.2.2.2 hv1.2.2.2.2.2.2.2
    (fun i hi=>⟨((hdata' i).2.2.2 hi).1,((hdata' i).2.2.2 hi).2.1⟩) hzero hmid
  have hprod (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      ∏ i : Fin 6,(rootAny_loadedElbowPhysicalD p i ϕ A R t).det =
        ((∏ i : Fin 6,(rootAny_loadedElbowPhysicalD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (rootAny_loadedElbowPhysicalD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end ClusterBaseB
