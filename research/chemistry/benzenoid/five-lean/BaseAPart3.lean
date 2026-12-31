import BaseAPart2

namespace ClusterBaseA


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

end ClusterBaseA
