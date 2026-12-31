import BaseDPart3

namespace ClusterBaseD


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

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  p.root_mem i

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorIncidenceV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma exists_third_sector (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma actual_center_in_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (a,b,s)∈verts (p.part i) := by
  exact (vert_iff _ _).mpr ⟨_,sector_core_mem p i,
    (corner_iff _ _).mp (core_center_mem a b s i)⟩

lemma actual_terminal_in_sector_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) :
    terminal a b s k∈verts (p.part i) ↔ i≠k := by
  have yes (j : Fin 3) (hjk : j≠k) : terminal a b s k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem p j,
      (corner_iff _ _).mp ((core_terminal_mem_iff a b s j k).mpr hjk)⟩
  refine ⟨?_,yes i⟩
  intro hi h
  obtain ⟨j,hji⟩ := exists_ne i
  have hj := yes j (by simpa only [←h] using hji)
  have hc : terminal a b s k∈verts (p.part i)∩verts (p.part j) :=
    Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hji.symm] at hc
  exact (core_terminal_mem_iff a b s i k).mp (Finset.mem_inter.mp hc).1 h

theorem actual_sector_center_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    IsEdge (p.part i) (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  obtain ⟨j,hji⟩ := exists_ne i
  rw [sector_shared_vertex_edge_iff p i j hji.symm _ _ (actual_center_in_sector p j)]
  exact core_center_neighbors a b s i v

theorem actual_sector_terminal_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge (p.part i) (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  obtain ⟨j,hij,hkj⟩ := exists_third_sector i k hik
  rw [sector_shared_vertex_edge_iff p i j hij _ _
    ((actual_terminal_in_sector_iff p j k).mpr hkj.symm)]
  exact core_terminal_neighbors a b s i k hik v

theorem actual_center_neighbors {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (v : Vertex) :
    IsEdge H (a,b,s) v ↔ ∃ k : Fin 3, v=terminal a b s k := by
  rw [sector_edge_cover p]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := (actual_sector_center_neigh p i v).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hjk⟩ := exists_ne k
    exact ⟨j,(actual_sector_center_neigh p j v).mpr ⟨k,hjk,hk⟩⟩

theorem actual_sector_terminal_next_mem {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k∈verts (p.part i) := by
  obtain ⟨_,_,⟨c,hc,hci⟩⟩ := (actual_sector_terminal_neigh p i k hik _).mpr (Or.inr rfl)
  exact (vert_iff _ _).mpr ⟨c,hci,(Finset.mem_inter.mp hc).2⟩

/-- After removal of the shared center and all three terminals, there is no
    cross-sector vertex overlap. -/
theorem sector_interior_unique {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (i j : Fin 3) (hi : u∈verts (p.part i)) (hj : u∈verts (p.part j)) : i=j := by
  by_contra hne
  obtain ⟨k,hik,hjk⟩ := exists_third_sector i j hne
  have hc : u∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hne,core_corners_inter a b s i j k hne hik hjk] at hc
  rcases Finset.mem_insert.mp hc with he|he
  · exact hu he
  · exact ht k (Finset.mem_singleton.mp he)

theorem no_cross_sector_internal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u v : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (hv : v≠(a,b,s)) (hs : ∀ k, v≠terminal a b s k)
    (i j : Fin 3) (hne : i≠j) (hi : u∈verts (p.part i)) (hj : v∈verts (p.part j)) :
    ¬ IsEdge H u v := by
  intro he
  obtain ⟨k,_,_,⟨c,hc,hck⟩⟩ := (sector_edge_cover p u v).mp he
  have huk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).1⟩
  have hvk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).2⟩
  exact hne ((sector_interior_unique p u hu ht i k hi huk).trans
    (sector_interior_unique p v hv hs k j hvk hj))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorParityV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv

def sectorWithoutCenter {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (verts (p.part i)).erase (a,b,s)

def terminalInSector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    sectorWithoutCenter p i :=
  ⟨terminal a b s k,Finset.mem_erase.mpr ⟨terminal_ne_center a b s k,
    (actual_terminal_in_sector_iff p i k).mpr hik⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorVertexEquivV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

noncomputable def sectorInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (sectorWithoutCenter p i).filter (fun v => ∀ k : Fin 3, v≠terminal a b s k)

lemma sectorInterior_mem_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    v∈sectorInterior p i ↔ v∈verts (p.part i) ∧ v≠(a,b,s) ∧ ∀ k, v≠terminal a b s k := by
  classical
  simp only [sectorInterior,sectorWithoutCenter,Finset.mem_filter,Finset.mem_erase]
  tauto

def sectorEnds (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]

lemma sectorEnds_ne (i : Fin 3) (k : Fin 2) : i≠sectorEnds i k := by
  fin_cases i <;> fin_cases k <;> decide

lemma sectorEnds_injective (i : Fin 3) : Function.Injective (sectorEnds i) := by
  fin_cases i <;> decide

lemma sectorEnds_cover (i k : Fin 3) (h : i≠k) : ∃ j : Fin 2, sectorEnds i j=k := by
  fin_cases i <;> fin_cases k <;> simp_all <;> decide

noncomputable def nextInInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    sectorInterior p i :=
  ⟨terminalNext a b s i (sectorEnds i j),(sectorInterior_mem_iff p i _).mpr
    ⟨actual_sector_terminal_next_mem p i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_center a b s i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_terminal a b s i (sectorEnds i j)⟩⟩

lemma nextInInterior_injective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextInInterior p i) := by
  intro j k h
  by_contra hne
  exact terminalNext_inj_offdiag a b s i (sectorEnds i j) (sectorEnds i k)
    (sectorEnds_ne i j) (sectorEnds_ne i k) (fun h => hne (sectorEnds_injective i h))
    (congrArg Subtype.val h)

noncomputable def localSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) → sectorWithoutCenter p i
  | Sum.inl v => ⟨v.val,Finset.mem_filter.mp v.property |>.1⟩
  | Sum.inr j => terminalInSector p i (sectorEnds i j) (sectorEnds_ne i j)

theorem localSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (localSectorVertex p i) := by
  classical
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have h' : j.val=k.val := congrArg (fun w : sectorWithoutCenter p i => w.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact False.elim ((sectorInterior_mem_iff p i j.val).mp j.property |>.2.2 _ (congrArg Subtype.val h))
    · exact False.elim ((sectorInterior_mem_iff p i k.val).mp k.property |>.2.2 _ (congrArg Subtype.val h.symm))
    · congr 1
      exact sectorEnds_injective i (terminal_injective a b s (congrArg Subtype.val h))
  · intro v
    by_cases h : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h
      have hk' : i≠k := (actual_terminal_in_sector_iff p i k).mp
        (hk ▸ (Finset.mem_erase.mp v.property).2)
      obtain ⟨j,hj⟩ := sectorEnds_cover i k hk'
      refine ⟨Sum.inr j,Subtype.ext ?_⟩
      change terminal a b s (sectorEnds i j)=v.val
      rw [hj,hk]
    · have h' : v.val∈sectorInterior p i := Finset.mem_filter.mpr ⟨v.property,fun k e=>h ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨v.val,h'⟩,Subtype.ext rfl⟩

noncomputable def localSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ≃ sectorWithoutCenter p i :=
  Equiv.ofBijective _ (localSectorVertex_bijective p i)

abbrev ThreeSectorIndex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :=
  (Σ i : Fin 3, sectorInterior p i) ⊕ (Fin 3 ⊕ Unit)

noncomputable def globalSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    ThreeSectorIndex p → verts H
  | Sum.inl ⟨i,v⟩ => ⟨v.val,(sector_vertex_cover p _).mpr
      ⟨i,((sectorInterior_mem_iff p i v.val).mp v.property).1⟩⟩
  | Sum.inr (Sum.inl k) => ⟨terminal a b s k,by
      obtain ⟨i,hik⟩ := exists_ne k
      exact (sector_vertex_cover p _).mpr ⟨i,(actual_terminal_in_sector_iff p i k).mpr hik⟩⟩
  | Sum.inr (Sum.inr _) => ⟨(a,b,s),(sector_vertex_cover p _).mpr ⟨0,actual_center_in_sector p 0⟩⟩

theorem globalSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    Function.Bijective (globalSectorVertex p) := by
  classical
  have int_m (i : Fin 3) (v : sectorInterior p i) := (sectorInterior_mem_iff p i v.val).mp v.property
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    rcases x with ⟨i,u⟩|x <;> rcases y with ⟨j,v⟩|y
    · change u.val=v.val at e
      have hj := (int_m j v).1
      rw [←e] at hj
      have hij := sector_interior_unique p u.val (int_m i u).2.1 (int_m i u).2.2 i j (int_m i u).1 hj
      subst j
      have e' : u=v := Subtype.ext e
      subst v
      rfl
    · rcases y with k|_
      · exact False.elim ((int_m i u).2.2 k e)
      · exact False.elim ((int_m i u).2.1 e)
    · rcases x with k|_
      · exact False.elim ((int_m j v).2.2 k e.symm)
      · exact False.elim ((int_m j v).2.1 e.symm)
    · rcases x with k|x <;> rcases y with l|y
      · change terminal a b s k=terminal a b s l at e
        have hkl := terminal_injective a b s e
        subst l; rfl
      · exact False.elim (terminal_ne_center a b s k e)
      · exact False.elim (terminal_ne_center a b s l e.symm)
      · cases x; cases y; rfl
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨Sum.inr (Sum.inr ()),Subtype.ext h.symm⟩
    by_cases h' : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h'
      exact ⟨Sum.inr (Sum.inl k),Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover p v.val).mp v.property
      have hm := (sectorInterior_mem_iff p i v.val).mpr ⟨hi,h,fun k e=>h' ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨i,⟨v.val,hm⟩⟩,Subtype.ext rfl⟩

noncomputable def globalSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ≃ verts H :=
  Equiv.ofBijective _ (globalSectorVertex_bijective p)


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

theorem internal_edge_iff_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
    obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
    have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover p _ _).mpr ⟨i,h⟩

theorem sector_internal_terminal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  have hs : IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (sector_edge_cover p _ _).mp h
      obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
      have e := sector_interior_unique p u.val hcenter hterm i k hi (edge_right_vertex hk)
      exact e ▸ hk
    · intro h
      exact (sector_edge_cover p _ _).mpr ⟨i,h⟩
  rw [hs,actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

theorem sector_internal_missing_terminal_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (terminal a b s i) u.val := by
  intro h
  obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
  obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_right_vertex hj)
  subst j
  exact (actual_terminal_in_sector_iff p i i).mp (edge_left_vertex hj) rfl

theorem sector_internal_not_center_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (a,b,s) u.val := by
  intro h
  obtain ⟨k,hk⟩ := (actual_center_neighbors p u.val).mp h
  exact ((sectorInterior_mem_iff p i u.val).mp u.property).2.2 k hk

theorem sector_internal_cross_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i j : Fin 3) (hne : i≠j)
    (u : sectorInterior p i) (v : sectorInterior p j) : ¬ IsEdge H u.val v.val := by
  obtain ⟨hi,huc,hut⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  obtain ⟨hj,hvc,hvt⟩ := (sectorInterior_mem_iff p j v.val).mp v.property
  exact no_cross_sector_internal_edge p u.val v.val huc hut hvc hvt i j hne hi hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Two distinct complete elementary triangles cannot have a common
physical dual edge in this class. -/
lemma edgeDisjoint_triangles_no_pair (H : Finset Cell) (hp : edgeDisjointCores H)
    {w z : Vertex} (hw : cellsOf w⊆H) (hz : cellsOf z⊆H) (hn : w≠z)
    {x y : Cell} (hxy : x≠y)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z) : False := by
  have hc : ({x,y} : Finset Cell)⊆cellsOf w∩cellsOf z := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hxw,hyw,hxz,hyz]
  have hcard : ({x,y} : Finset Cell).card=2 := Finset.card_pair hxy
  have hle := Finset.card_le_card hc
  have hbound := hp w z hw hz hn
  omega

/-- A deleted diagonal belongs to an actual full triangle and is
bypassed by the other two, retained, physical sides. -/
theorem fullDiagonal_bypass (H : Finset Cell) (x y : ↑(H:Set Cell))
    (hcut : s(x,y)∈fullDiagonalCut H) :
    ∃ (w : Vertex) (z : ↑(H:Set Cell)),cellsOf w⊆H ∧
      x.val∈cellsOf w ∧ y.val∈cellsOf w ∧ z.val∈cellsOf w ∧
      (diagonalTreeGraph H).Adj x z ∧ (diagonalTreeGraph H).Adj z y := by
  classical
  obtain ⟨a,b,hfull,p,q,hp,hq,he⟩ := hcut
  have hbypass : ∃ (w : Vertex) (z : ↑(H:Set Cell)),cellsOf w⊆H ∧
      p.val∈cellsOf w ∧ q.val∈cellsOf w ∧ z.val∈cellsOf w ∧
      (diagonalTreeGraph H).Adj p z ∧ (diagonalTreeGraph H).Adj z q := by
    rcases hfull with hU|hD
    · let z : ↑(H:Set Cell) := ⟨(a,b),hU (by simp [cellsOf])⟩
      have hz : z.val=(a,b) := rfl
      refine ⟨(a,b,true),z,hU,by rw [hp];simp [cellsOf],by rw [hq];simp [cellsOf],
        by rw [hz];simp [cellsOf],?_,?_⟩
      · apply diagonalTree_axis_adj
        · rw [hp,hz];exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
        · rw [hp,hz];exact Or.inr rfl
      · apply diagonalTree_axis_adj
        · rw [hz,hq];exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hz,hq];exact Or.inl rfl
    · let z : ↑(H:Set Cell) := ⟨(a+1,b+1),hD (by simp [cellsOf])⟩
      have hz : z.val=(a+1,b+1) := rfl
      refine ⟨(a,b,false),z,hD,by rw [hp];simp [cellsOf],by rw [hq];simp [cellsOf],
        by rw [hz];simp [cellsOf],?_,?_⟩
      · apply diagonalTree_axis_adj
        · rw [hp,hz];exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hp,hz];exact Or.inl rfl
      · apply diagonalTree_axis_adj
        · rw [hz,hq];exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
        · rw [hz,hq];exact Or.inr rfl
  obtain ⟨w,z,hw,hpw,hqw,hzw,hpz,hzq⟩ := hbypass
  rw [Sym2.eq_iff] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨w,z,hw,hpw,hqw,hzw,hpz,hzq⟩
  · exact ⟨w,z,hw,hqw,hpw,hzw,hzq.symm,hpz.symm⟩

/-- Cutting the two physical axis edges of a single complete triangle
in the diagonal-deleted spanning tree gives three nonempty connected
benzenoids. In the actual original graph their only cross-edges are
the three sides of that same complete triangle. -/
theorem edgeDisjoint_actual_sector_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H) :
    ∃ p : SharedCase.SectorPartition (coreCells a b s) H,
      ∀ i,IsBenzenoid (p.part i) ∧ edgeDisjointCores (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H:Set Cell)
  let T := diagonalTreeGraph H
  have hcm (i : Fin 3) : coreCells a b s i∈cellsOf (a,b,s) := by
    rw [←coreCells_image]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let r : Fin 3 → ↑(H:Set Cell) := fun i=>⟨coreCells a b s i,htri (hcm i)⟩
  have hr : Function.Injective r := fun _ _ e=>coreCells_injective a b s (congrArg Subtype.val e)
  have haxis02 : (r 0).val.1=(r 2).val.1 ∨ (r 0).val.2=(r 2).val.2 := by
    cases s <;> simp [r,coreCells]
  have haxis12 : (r 1).val.1=(r 2).val.1 ∨ (r 1).val.2=(r 2).val.2 := by
    cases s <;> simp [r,coreCells]
  have h02 : T.Adj (r 0) (r 2) := diagonalTree_axis_adj H _ _
    (coreCells_adj a b s 0 2 (by decide)) haxis02
  have h12 : T.Adj (r 1) (r 2) := diagonalTree_axis_adj H _ _
    (coreCells_adj a b s 1 2 (by decide)) haxis12
  let F := T.deleteEdges (threeRootCut r)
  have hsep := threeRootCut_separated T (edgeDisjoint_diagonalTreeGraph_isTree H hB hp) r hr h02 h12
  have hcover := threeRootCut_cover T (diagonalTreeGraph_connected H hB) r
  let part : Fin 3 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 3) : coreCells a b s i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 3) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hcutChosen {x y : ↑(H:Set Cell)} (hc : s(x,y)∈threeRootCut r) :
      x.val∈cellsOf (a,b,s) ∧ y.val∈cellsOf (a,b,s) := by
    have he : s(x,y)=s(r 0,r 2)∨s(x,y)=s(r 1,r 2) := by simpa [threeRootCut] using hc
    rcases he with he|he <;> rw [Sym2.eq_iff] at he <;>
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hcm 0,hcm 2⟩
    · exact ⟨hcm 2,hcm 0⟩
    · exact ⟨hcm 1,hcm 2⟩
    · exact ⟨hcm 2,hcm 1⟩
  have hcross (i j : Fin 3) (hne : i≠j) (u : Cell) (hu : u∈part i)
      (v : Cell) (hv : v∈part j) (had : cellGraph.Adj u v) :
      u=coreCells a b s i ∧ v=coreCells a b s j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv
    let x : ↑(H:Set Cell) := ⟨u,huH⟩
    let y : ↑(H:Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hboth : u∈cellsOf (a,b,s) ∧ v∈cellsOf (a,b,s) := by
      by_cases hc : s(x,y)∈fullDiagonalCut H
      · obtain ⟨w,z,hw,hx,hy,hz,hxz,hzy⟩ := fullDiagonal_bypass H x y hc
        by_cases he : w=(a,b,s)
        · exact ⟨he ▸ hx,he ▸ hy⟩
        · have hs1 : s(x,z)∉threeRootCut r := by
            intro h
            obtain ⟨h1,h2⟩ := hcutChosen h
            exact edgeDisjoint_triangles_no_pair H hp hw htri he
              (fun e=>hxz.ne (Subtype.ext e)) hx hz h1 h2
          have hs2 : s(z,y)∉threeRootCut r := by
            intro h
            obtain ⟨h1,h2⟩ := hcutChosen h
            exact edgeDisjoint_triangles_no_pair H hp hw htri he
              (fun e=>hzy.ne (Subtype.ext e)) hz hy h1 h2
          exact False.elim (hnr ((SimpleGraph.deleteEdges_adj.mpr ⟨hxz,hs1⟩ : F.Adj x z).reachable.trans
            (SimpleGraph.deleteEdges_adj.mpr ⟨hzy,hs2⟩ : F.Adj z y).reachable))
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈threeRootCut r
        · exact hcutChosen hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    have hroot_unique (k : Fin 3) (c : Cell) (hc : c∈part k) (hc' : c∈cellsOf (a,b,s)) :
        c=coreCells a b s k := by
      rw [←coreCells_image] at hc'
      obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hc'
      have hlk : l=k := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl.symm ▸ hc)
      rw [←hl,hlk]
    exact ⟨hroot_unique i u hu hboth.1,hroot_unique j v hv hboth.2⟩
  let p : SharedCase.SectorPartition (coreCells a b s) H := ⟨part,hroot,hall,hd,hcross⟩
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  have hn : (part i).Nonempty := ⟨_,hroot i⟩
  have hle : F≤G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn := componentCells_connected hle (r i)
  refine ⟨edgeDisjoint_connected_subset_benzenoid H _ hB hp hsub hn hconn,
    edgeDisjointCores_restrict hsub hp,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : coreCells a b s j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/- Adapted actual physical matrix proof: BenzenoidOneInteriorActualSectorDataV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def sectorInternalAdj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val

noncomputable def sectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

noncomputable def sectorZ {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (nextInInterior p i j).val (terminal a b s (sectorEnds i j))

noncomputable def sectorB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (sectorInterior p i) ℂ :=
  terminalCouplingC (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (sectorD p i θ t) t

lemma sectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    sectorS p i θ t= -sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t := by
  simp [sectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

lemma sectorInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (sectorInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _

lemma sectorInternalAdj_same {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u v : sectorInterior p i) (h : u.val.2.2=v.val.2.2) : sectorInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h

theorem sectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (sectorD p i θ t).det :=
  bipartite_det_positive (sectorInternalAdj p i θ) (fun u=>u.val.2.2) s
    (sectorInternalAdj_hermitian p i θ hθ) (sectorInternalAdj_same p i θ) t

noncomputable def nextSameColor {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    {u : sectorInterior p i // ¬u.val.2.2≠s} :=
  ⟨nextInInterior p i j,not_not.mpr (next_color a b s i j)⟩

lemma nextSameColor_inj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextSameColor p i) :=
  fun _ _ h=>nextInInterior_injective p i (congrArg Subtype.val h)

noncomputable def sectorP {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (nextSameColor p i) (nextSameColor p i)

theorem sectorP_contraction {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (sectorP p i θ t).PosSemidef ∧ (1-sectorP p i θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := nextSameColor p i
  have he : Function.Injective e := nextSameColor_inj p i
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-sectorP p i θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,sectorP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh

theorem sectorS_is_gram {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    sectorS p i θ t=gramSector (sectorP p i θ t) (sectorZ p i θ) (t^2) := by
  ext j k
  unfold sectorS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (sectorInternalAdj p i θ)
    (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj_hermitian p i θ hθ)
    (sectorInternalAdj_same p i θ) t (nextSameColor p i j) (nextSameColor p i k)
  change (sectorD p i θ t)⁻¹ (nextInInterior p i j) (nextInInterior p i k) = _ at h
  rw [h]
  rfl

theorem sectorS_psd_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (sectorS p i θ t).PosSemidef ∧
      (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).Valid (t^2) := by
  have hP := sectorP_contraction p i θ t
  have hD : 0 < (sectorD p i θ t).det.re :=
    (RCLike.pos_iff.mp (sectorD_pos p i θ hθ t)).1
  have hz : ∀ j,‖sectorZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [sectorS_is_gram p i θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual physical matrix proof: BenzenoidOneInteriorLocalMatrixV4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def localPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ↪ Vertex :=
  ⟨fun j=>(localSectorVertex p i j).val,
    fun _ _ h=>(localSectorVertex_bijective p i).1 (Subtype.ext h)⟩

lemma localPhysicalEmbedding_inl {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    localPhysicalEmbedding p i (.inl u)=u.val := rfl

lemma localPhysicalEmbedding_inr {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    localPhysicalEmbedding p i (.inr j)=terminal a b s (sectorEnds i j) := rfl

lemma sector_terminal_edge_local {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  rw [actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

lemma sector_B_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (terminal a b s (sectorEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) ↔
      u=nextInInterior p i j :=
    ⟨fun h=>(sector_terminal_edge_local p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((sector_terminal_edge_local p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorB,terminalCouplingB,sectorZ]
  · simp [sectorB,terminalCouplingB,h]

lemma sector_C_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (terminal a b s (sectorEnds i j)) u.val else 0) := by
  classical
  rw [sector_terminal_edge_local p i j u]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorC,terminalCouplingC,sectorZ,phaseZ_star θ hθ]
  · simp [sectorC,terminalCouplingC,h]

noncomputable def localAmp {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (t : ℝ) (u v : ι ⊕ κ) : ℝ :=
  if u=v then (match u with | .inl _=>1 | .inr _=>0) else t

lemma localAmp_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (t : ℝ)
    (ht : 0≤t) (u v : ι ⊕ κ) : 0≤localAmp t u v := by
  unfold localAmp
  split
  · cases u <;> norm_num
  · exact ht

theorem local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [sectorD,localAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inr,hno,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual physical matrix proof: BenzenoidOneInteriorGlobalBlocksV4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def globalPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ↪ Vertex :=
  ⟨fun u=>(globalSectorVertex p u).val,fun _ _ h=>(globalSectorVertex_bijective p).1 (Subtype.ext h)⟩

lemma globalPhysicalEmbedding_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    globalPhysicalEmbedding p (.inl ⟨i,u⟩)=u.val := rfl

lemma globalPhysicalEmbedding_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (k : Fin 3) :
    globalPhysicalEmbedding p (.inr (.inl k))=terminal a b s k := rfl

lemma globalPhysicalEmbedding_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (u : Unit) :
    globalPhysicalEmbedding p (.inr (.inr u))=(a,b,s) := rfl

noncomputable def globalShift {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (ThreeSectorIndex p) (ThreeSectorIndex p) ℂ :=
  physicalShift H θ (globalPhysicalEmbedding p) t

noncomputable def globalB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 3,sectorInterior p i) (Fin 3 ⊕ Unit) ℂ := fun u v=>
      globalShift p θ t (.inl u) (.inr v)

noncomputable def globalC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 3 ⊕ Unit) (Σ i : Fin 3,sectorInterior p i) ℂ := fun u v=>
      globalShift p θ t (.inr u) (.inl v)

noncomputable def centralBlock (t : ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ)
    (fun _ _=>Complex.I*(t:ℂ)) (fun _ _=>Complex.I*(t:ℂ)) (1 : Matrix Unit Unit ℂ)

theorem globalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    globalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>sectorD p i θ t))
      (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold globalShift sectorD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,globalPhysicalEmbedding_internal,internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 3=>sectorD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,he,hh]
  · rfl
  · rfl
  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬IsEdge H (terminal a b s u) (terminal a b s v) := by
        intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,centralBlock,hno,Matrix.one_apply]
      change (if u=v then (1:ℂ) else 0)=(1:Matrix (Fin 3) (Fin 3) ℂ) u v
      rw [Matrix.one_apply]
    · have he : IsEdge H (terminal a b s u) (a,b,s) :=
        physical_edge_symm ((actual_center_neighbors p _).mpr ⟨u,rfl⟩)
      have hz : θ (terminal a b s u) (a,b,s)=0 := by rw [hθ,hg,neg_zero]
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hz]
      rfl
    · have he : IsEdge H (a,b,s) (terminal a b s v) :=
        (actual_center_neighbors p _).mpr ⟨v,rfl⟩
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hg]
      rfl
    · cases u; cases v
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_center,centralBlock,IsEdge]
      change (1:ℂ)=(1:Matrix Unit Unit ℂ) () ()
      simp

noncomputable def extendB {ι : Type*} (i : Fin 3) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 3 ⊕ Unit) ℂ := fun u v=>match v with
    | .inl k=>if k=i+1 then B u 0 else if k=i+2 then B u 1 else 0
    | .inr _=>0

noncomputable def extendC {ι : Type*} (i : Fin 3) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 3 ⊕ Unit) ι ℂ := fun u v=>match u with
    | .inl k=>if k=i+1 then C 0 v else if k=i+2 then C 1 v else 0
    | .inr _=>0

lemma globalB_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i k))=sectorB p i θ t u k := by
  classical
  rw [sector_B_entry]
  simp [globalB,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,
    globalPhysicalEmbedding_terminal,internal_edge_iff_sector p i u]

lemma globalC_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalC p θ t (.inl (sectorEnds i k)) ⟨i,u⟩=sectorC p i θ t k u := by
  classical
  rw [sector_C_entry _ _ _ hθ]
  have h : IsEdge H (terminal a b s (sectorEnds i k)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mpr (physical_edge_symm he))⟩
  simp [globalC,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,h]

theorem globalB_rowBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (globalB p θ t) i=extendB i (sectorB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno : ¬IsEdge H u.val (terminal a b s i) :=
        fun h=>sector_internal_missing_terminal_noedge p i u (physical_edge_symm h)
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i j))=_
      rw [globalB_terminal_entry]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendB,sectorEnds,hneq]
  · have hno : ¬IsEdge H u.val (a,b,s) := fun h=>sector_internal_not_center_edge p i u (physical_edge_symm h)
    simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]

theorem globalC_colBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (globalC p θ t) i=extendC i (sectorC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno := sector_internal_missing_terminal_noedge p i u
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalC p θ t (.inl (sectorEnds i j)) ⟨i,u⟩=_
      rw [globalC_terminal_entry _ _ _ hθ]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendC,sectorEnds,hneq]
  · have hno := sector_internal_not_center_edge p i u
    simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual physical matrix proof: BenzenoidOneInteriorGlobalSchurV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

def liftSector4 (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (terminalBlockLift i S) (0 : Matrix (Fin 3) Unit ℂ)
    (0 : Matrix Unit (Fin 3) ℂ) (0 : Matrix Unit Unit ℂ)

theorem extend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 3)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    extendC i C*P*extendB i B=liftSector4 i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [extendC,extendB,liftSector4,terminalBlockLift,Matrix.mul_apply]
  · simp [extendB,Matrix.mul_apply,liftSector4]
  · simp [extendC,Matrix.mul_apply,liftSector4]
  · simp [extendC,extendB,Matrix.mul_apply,liftSector4]

lemma liftSector4_neg (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSector4 i (-S) = -liftSector4 i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;> simp [liftSector4,terminalBlockLift,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]

theorem globalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>sectorD p i θ t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (sectorS p i θ t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,sectorS_eq]
  congr 1
  simp [Matrix.neg_mul]

noncomputable def sectorTerminalSum (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun u v=>(if u=v then 1 else 0)+∑ i : Fin 3,terminalBlockLift i (S i) u v

lemma centralBlock_add_lifts (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) =
    Matrix.fromBlocks (sectorTerminalSum S)
      (Matrix.of (fun (_ : Fin 3) (_ : Unit)=>Complex.I*(t:ℂ)))
      (Matrix.of (fun (_ : Unit) (_ : Fin 3)=>Complex.I*(t:ℂ))) (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [centralBlock,liftSector4,Matrix.add_apply,Matrix.sum_apply]
  · change (1:Matrix (Fin 3) (Fin 3) ℂ) u v+∑ i : Fin 3,terminalBlockLift i (S i) u v =
      (sectorTerminalSum S) u v
    simp [sectorTerminalSum,Matrix.one_apply]
  all_goals rfl

lemma centralBlock_det_eliminate (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ)).det=(gluedCore (t^2) S).det := by
  rw [centralBlock_add_lifts]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext u v
  simp [sectorTerminalSum,gluedCore,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Genuine full physical determinant, indexed by all original vertices,
    decomposed into the three internal determinants and the three-terminal
    Hermitian Schur core. -/
theorem full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(sectorD p i θ t).det)*(gluedCore (t^2) (fun i=>sectorS p i θ t)).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=globalShift p θ t := by
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,globalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    globalShift_fromBlocks p θ hθ hg t]
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,globalSchur_sum p θ hθ t,sub_neg_eq_add,centralBlock_det_eliminate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end

section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset
abbrev CornerClassification : Prop :=
  ∀ (c : Cell) (v : Vertex), v∈corners c ↔ c∈cellsOf v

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

abbrev OriginCorner := {v : Vertex // v∈corners (0,0)}

/-- Finite physical fact: among the six literal corners of the origin,
two distinct corners of the same colour force a third complete
elementary triangle inside the union of the first two. -/
theorem origins_shared_same_colour_third :
    ∀ u v : OriginCorner,u.val≠v.val→u.val.2.2=v.val.2.2→
      ∃ w : OriginCorner,cellsOf w.val⊆cellsOf u.val∪cellsOf v.val ∧
        w.val≠u.val ∧ w.val≠v.val := by
  decide +kernel

/-- The different-colour nonadjacent pairs among the same six actual
corners are precisely the three opposite unordered pairs. -/
theorem origins_nonadjacent_opposite :
    ∀ u v : OriginCorner,u.val≠v.val→¬lace u.val v.val→u.val.2.2≠v.val.2.2→
      oppositeOnCell 0 0 u.val v.val := by
  decide +kernel

lemma untranslate_origin_corner (a b : ℤ) (v : Vertex) (hv : v∈corners (a,b)) :
    terminalUntranslate a b v∈corners (0,0) := by
  let E := terminalTranslateEmbedding a b
  have he : E (terminalUntranslate a b v)=v := terminalTranslate_untranslate a b v
  have hc : terminalCellTranslate a b (0,0)=(a,b) := by simp [terminalCellTranslate]
  apply (Finset.mem_map' E).mp
  rw [←terminalCorners_translate,hc,he]
  exact hv

lemma terminalLace_translate (a b : ℤ) (u v : Vertex) :
    lace (terminalTranslate a b u) (terminalTranslate a b v) ↔ lace u v := by
  have heq : terminalTranslate a b u≠terminalTranslate a b v ↔ u≠v :=
    ⟨fun h e=>h (congrArg (terminalTranslate a b) e),
      fun h e=>h (terminalTranslate_injective a b e)⟩
  simp only [lace,terminalCellsOf_translate,←Finset.map_inter,Finset.card_map,heq]

theorem shared_same_colour_forces_third (hcorner : CornerClassification) (H : Finset Cell)
    (c : Cell) (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hcu : c∈cellsOf u) (hcv : c∈cellsOf v) (hne : u≠v) (hcol : u.2.2=v.2.2) :
    ∃ w : Vertex,cellsOf w⊆H ∧ w≠u ∧ w≠v := by
  rcases c with ⟨a,b⟩
  let U : OriginCorner := ⟨terminalUntranslate a b u,
    untranslate_origin_corner a b u ((hcorner (a,b) u).mpr hcu)⟩
  let V : OriginCorner := ⟨terminalUntranslate a b v,
    untranslate_origin_corner a b v ((hcorner (a,b) v).mpr hcv)⟩
  have hU : terminalTranslate a b U.val=u := terminalTranslate_untranslate a b u
  have hV : terminalTranslate a b V.val=v := terminalTranslate_untranslate a b v
  have hn : U.val≠V.val := fun h=>hne (hU.symm.trans ((congrArg (terminalTranslate a b) h).trans hV))
  have hc : U.val.2.2=V.val.2.2 := hcol
  obtain ⟨W,hsub,hWU,hWV⟩ := origins_shared_same_colour_third U V hn hc
  refine ⟨terminalTranslate a b W.val,?_,?_,?_⟩
  · rw [terminalCellsOf_translate]
    intro c hc
    obtain ⟨d,hd,he⟩ := Finset.mem_map.mp hc
    have H := hsub hd
    rw [Finset.mem_union] at H
    rcases H with h|h
    · apply hu
      rw [←hU,terminalCellsOf_translate,←he]
      exact Finset.mem_map_of_mem (terminalCellTranslateEmbedding a b) h
    · apply hv
      rw [←hV,terminalCellsOf_translate,←he]
      exact Finset.mem_map_of_mem (terminalCellTranslateEmbedding a b) h
  · intro h
    exact hWU (terminalTranslate_injective a b (h.trans hU.symm))
  · intro h
    exact hWV (terminalTranslate_injective a b (h.trans hV.symm))

lemma oppositeOnCell_translate (a b : ℤ) (u v : Vertex)
    (h : oppositeOnCell 0 0 u v) :
    oppositeOnCell a b (terminalTranslate a b u) (terminalTranslate a b v) := by
  unfold oppositeOnCell at h ⊢
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [terminalTranslate,sub_eq_add_neg]

theorem two_shared_nonadjacent_opposite (hcorner : CornerClassification)
    (_hup : UpClassification) (_hdown : DownClassification) (H : Finset Cell)
    (a b : ℤ) (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hcu : (a,b)∈cellsOf u) (hcv : (a,b)∈cellsOf v)
    (hne : u≠v) (hnot : ¬lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : oppositeOnCell a b u v := by
  have hcol : u.2.2≠v.2.2 := by
    intro h
    obtain ⟨w,hw,hwu,hwv⟩ := shared_same_colour_forces_third hcorner H (a,b) u v hu hv hcu hcv hne h
    exact (huniq w hw).elim hwu hwv
  let U : OriginCorner := ⟨terminalUntranslate a b u,
    untranslate_origin_corner a b u ((hcorner (a,b) u).mpr hcu)⟩
  let V : OriginCorner := ⟨terminalUntranslate a b v,
    untranslate_origin_corner a b v ((hcorner (a,b) v).mpr hcv)⟩
  have hU : terminalTranslate a b U.val=u := terminalTranslate_untranslate a b u
  have hV : terminalTranslate a b V.val=v := terminalTranslate_untranslate a b v
  have hn : U.val≠V.val := fun h=>hne (hU.symm.trans ((congrArg (terminalTranslate a b) h).trans hV))
  have hnl : ¬lace U.val V.val := by
    intro h
    have H := (terminalLace_translate a b U.val V.val).mpr h
    rw [hU,hV] at H
    exact hnot H
  have hc : U.val.2.2≠V.val.2.2 := hcol
  have H := oppositeOnCell_translate a b U.val V.val (origins_nonadjacent_opposite U V hn hnl hc)
  rwa [hU,hV] at H

end Astra2.BenzenoidTerminalCoordinates
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- Two distinct complete cell triangles using same-colour corners of
one common hexagon automatically contain a third complete triangle.
This excludes same-colour shared-cell configurations for exactly two
interior vertices, without a size restriction. -/
theorem shared_same_colour_forces_third (H : Finset Cell) (c : Cell) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : c∈cellsOf u) (hcv : c∈cellsOf v)
    (hne : u≠v) (hcol : u.2.2=v.2.2) :
    ∃ w : Vertex,cellsOf w⊆H ∧ w≠u ∧ w≠v := by
  exact Astra2.BenzenoidTerminalCoordinates.shared_same_colour_forces_third
    (by intro c v; exact corner_iff c v) H c u v hu hv hcu hcv hne hcol

def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))

/-- The nonadjacent, non-disjoint two-triple case has precisely opposite
corners of the common cell, not a second same-colour configuration. -/
theorem two_shared_nonadjacent_opposite (H : Finset Cell) (a b : ℤ) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : (a,b)∈cellsOf u) (hcv : (a,b)∈cellsOf v)
    (hne : u≠v) (hnot : ¬lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : oppositeOnCell a b u v := by
  exact Astra2.BenzenoidTerminalCoordinates.two_shared_nonadjacent_opposite
    (by intro c w; exact corner_iff c w) (by intro x y w; exact lace_up x y w)
    (by intro x y w; exact lace_down x y w) H a b u v hu hv hcu hcv hne hnot huniq

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- Two complete triangles meeting in one common vertex, no extra
adjacencies among their four tips. -/
def figureEightAdj (i j : Fin 5) : Prop :=
  i≠j ∧ (i=0∨j=0∨(i=1∧j=2)∨(i=2∧j=1)∨(i=3∧j=4)∨(i=4∧j=3))

/-- If every cycle lies in a genuine figure-eight core, delete its two
tip-tip edges. The remaining graph is a genuine spanning tree. -/
theorem figure_eight_delete_two_tree {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (r : Fin 5 → V) (hr : Function.Injective r)
    (hcore : ∀ i j,G.Adj (r i) (r j) ↔ figureEightAdj i j)
    (hcycle : ∀ u : V,∀ p : G.Walk u u,p.IsCycle →
      ∀ a b,p.toSubgraph.Adj a b → (∃ i,a=r i) ∧ (∃ j,b=r j)) :
    ((G.deleteEdges {s(r 1,r 2)}).deleteEdges {s(r 3,r 4)}).IsTree := by
  classical
  let G1 := G.deleteEdges {s(r 1,r 2)}
  let G2 := G1.deleteEdges {s(r 3,r 4)}
  have spoke1 (i : Fin 5) (hi : i≠0) : G1.Adj (r 0) (r i) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(hcore 0 i).mpr ⟨hi.symm,Or.inl rfl⟩,?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have spoke2 (i : Fin 5) (hi : i≠0) : G2.Adj (r 0) (r i) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨spoke1 i hi,?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have hnb1 : ¬G.IsBridge s(r 1,r 2) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact (spoke1 1 (by decide)).symm.reachable.trans (spoke1 2 (by decide)).reachable
  have hc1 : G1.Connected := hconn.connected_delete_edge_of_not_isBridge hnb1
  have hnb2 : ¬G1.IsBridge s(r 3,r 4) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact (spoke2 3 (by decide)).symm.reachable.trans (spoke2 4 (by decide)).reachable
  refine ⟨hc1.connected_delete_edge_of_not_isBridge hnb2,?_⟩
  intro u p hp
  have hle1 : G1≤G := SimpleGraph.deleteEdges_le _
  have hle2 : G2≤G1 := SimpleGraph.deleteEdges_le _
  have hle := hle2.trans hle1
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h=>h)).mpr hp
  have no12 : ¬G2.Adj (r 1) (r 2) := fun h=>
    (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp h).1).2 (Set.mem_singleton _)
  have no34 : ¬G2.Adj (r 3) (r 4) := fun h=>
    (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have hstar (a b : V) (hab : p.toSubgraph.Adj a b) (ha : a≠r 0) : b=r 0 := by
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ :=
      hcycle u (p.mapLe hle) hp' a b ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr hab)
    have h := p.toSubgraph.adj_sub hab
    obtain ⟨_,H⟩ := (hcore i j).mp (hle h)
    rcases H with h0|h0|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (ha (congrArg r h0))
    · exact congrArg r h0
    · exact False.elim (no12 h)
    · exact False.elim (no12 h.symm)
    · exact False.elim (no34 h)
    · exact False.elim (no34 h.symm)
  have hfirst := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,ha,hsup⟩ : ∃ a : V,a≠r 0 ∧ a∈p.support := by
    by_cases h : u=r 0
    · exact ⟨p.snd,fun e=>hfirst.ne (h.trans e.symm),p.mem_support_of_adj_toSubgraph hfirst.symm⟩
    · exact ⟨u,h,p.mem_support_of_adj_toSubgraph hfirst⟩
  have hsub : p.toSubgraph.neighborSet a⊆({r 0}:Set V) := by
    intro b hb
    exact Set.mem_singleton_iff.mpr (hstar a b hb ha)
  have hc := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hsup,Set.ncard_singleton] at hc
  omega

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph

/-- Canonical orientation of the two opposite complete corners of
one physical shared cell. The common cell is root 0. -/
def sharedCore (a b : ℤ) (k : Fin 3) : Fin 5 → Cell :=
  if k=0 then ![(a,b),(a+1,b),(a,b+1),(a-1,b),(a,b-1)]
  else if k=1 then ![(a,b),(a-1,b),(a-1,b+1),(a+1,b-1),(a+1,b)]
  else ![(a,b),(a,b-1),(a+1,b-1),(a-1,b+1),(a,b+1)]

def sharedLeft (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a,b,true),(a-1,b,true),(a,b-1,true)] k
def sharedRight (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a-1,b-1,false),(a,b-1,false),(a-1,b,false)] k

lemma sharedCore_injective (a b : ℤ) (k : Fin 3) : Function.Injective (sharedCore a b k) := by
  intro i j h
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [sharedCore,Prod.mk.injEq] <;> omega

lemma sharedCore_left (a b : ℤ) (k : Fin 3) :
    cellsOf (sharedLeft a b k)={sharedCore a b k 0,sharedCore a b k 1,sharedCore a b k 2} := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases k <;> simp [sharedLeft,sharedCore,cellsOf,Prod.mk.injEq] <;> omega

lemma sharedCore_right (a b : ℤ) (k : Fin 3) :
    cellsOf (sharedRight a b k)={sharedCore a b k 0,sharedCore a b k 3,sharedCore a b k 4} := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases k <;> simp [sharedRight,sharedCore,cellsOf,Prod.mk.injEq] <;> omega

lemma sharedCore_image (a b : ℤ) (k : Fin 3) :
    Finset.univ.image (sharedCore a b k)=cellsOf (sharedLeft a b k)∪cellsOf (sharedRight a b k) := by
  rw [sharedCore_left,sharedCore_right]
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro ((rfl|rfl|rfl)|(rfl|rfl|rfl))
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

lemma sharedCore_adj (a b : ℤ) (k : Fin 3) (i j : Fin 5) :
    cellGraph.Adj (sharedCore a b k i) (sharedCore a b k j) ↔ figureEightAdj i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [sharedCore,figureEightAdj,grid_neighbors,Prod.mk.injEq] <;> omega

theorem oppositeOnCell_canonical {a b : ℤ} {u v : Vertex} (h : oppositeOnCell a b u v) :
    ∃ k : Fin 3,(u=sharedLeft a b k∧v=sharedRight a b k)∨
      (v=sharedLeft a b k∧u=sharedRight a b k) := by
  rcases h with h|h|h|h|h|h
  · exact ⟨0,Or.inl h⟩
  · exact ⟨1,Or.inl h⟩
  · exact ⟨2,Or.inl h⟩
  · exact ⟨0,Or.inr h⟩
  · exact ⟨1,Or.inr h⟩
  · exact ⟨2,Or.inr h⟩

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

theorem cluster_partition_of_graft (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell)
    (C H : Finset Cell)
    (hroot : ∀ i,core i∈base i)
    (hcover : ∀ c,c∈C↔∃ i,c∈base i)
    (hdisj : ∀ i j,i≠j→Disjoint (base i) (base j))
    (hcross : ∀ i j,i≠j→∀ u∈base i,∀ v∈base j,
      cellGraph.Adj u v→u=core i∧v=core j)
    (h : GraftedCells C H) : Nonempty (ClusterPartition base core H) := by
  classical
  induction h with
  | base => exact ⟨⟨base,fun _=>GraftedCells.base,hroot,hcover,hdisj,hcross⟩⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro j
      exact (inNew j _).mpr (Or.inl (p.root_mem j))
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

def leftA (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).1
def leftB (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).2.1

def sharedIndex (k : Fin 3) : Fin 3 := ![2,0,1] k

def sharedBase (a b : ℤ) (k : Fin 3) (i : Fin 3) : Finset Cell :=
  if i=sharedIndex k then cellsOf (sharedRight a b k)
  else {coreCells (leftA a b k) (leftB a b k) true i}

lemma sharedLeft_coords (a b : ℤ) (k : Fin 3) :
    sharedLeft a b k=(leftA a b k,leftB a b k,true) := by
  fin_cases k <;> rfl

lemma sharedIndex_root (a b : ℤ) (k : Fin 3) :
    coreCells (leftA a b k) (leftB a b k) true (sharedIndex k)=(a,b) := by
  fin_cases k <;> simp [leftA,leftB,sharedLeft,sharedIndex,coreCells]

lemma sharedBase_root (a b : ℤ) (k i : Fin 3) :
    coreCells (leftA a b k) (leftB a b k) true i∈sharedBase a b k i := by
  fin_cases k <;> fin_cases i <;>
    simp [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf]

lemma sharedBase_cover (a b : ℤ) (k : Fin 3) (c : Cell) :
    c∈Finset.univ.image (sharedCore a b k)↔∃ i : Fin 3,c∈sharedBase a b k i := by
  rw [sharedCore_image]
  obtain ⟨x,y⟩ := c
  fin_cases k <;>
    simp [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma sharedBase_disj (a b : ℤ) (k i j : Fin 3) (hij : i≠j) :
    Disjoint (sharedBase a b k i) (sharedBase a b k j) := by
  apply Finset.disjoint_left.mpr
  intro c hc hd
  obtain ⟨x,y⟩ := c
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      Prod.mk.injEq] <;> omega

lemma sharedBase_cross (a b : ℤ) (k i j : Fin 3) (hij : i≠j)
    (u : Cell) (hu : u∈sharedBase a b k i) (v : Cell) (hv : v∈sharedBase a b k j)
    (he : cellGraph.Adj u v) :
    u=coreCells (leftA a b k) (leftB a b k) true i ∧
    v=coreCells (leftA a b k) (leftB a b k) true j := by
  obtain ⟨x,y⟩ := u
  obtain ⟨z,w⟩ := v
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      grid_neighbors,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidTwoAdjacent

open Matrix

/-- Literal four-by-four determinant expansion, used to authenticate the exact
    four-terminal Fourier gap table. -/
theorem det_four_literal (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
    M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
    M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
    M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
    M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring


end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_0 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) := by
  calc
    _ = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + (((d1 * (d2 * (e ^ 2))) * (v*V-1)) + ((((d1 * d3) * ((J ^ 2) * (g ^ 2))) * (y*Y-1)) + (((((((-2) * d1) * (e * (c ^ 2))) + (((V * d1) * (e * (c ^ 2))) + ((d1 * e) * (v * (c ^ 2))))) + ((((-2) * c) * (d1 * (d3 * g))) + ((((-2) * c) * (d1 * (e * g))) + ((2 * a) * (c * (d1 * g)))))) + ((((Y * c) * (d1 * (d3 * g))) + (((c * d1) * (d3 * (g * y))) + (((-1) * (Y * a)) * (c * (d1 * g))))) + ((((-1) * (a * c)) * (d1 * (g * y))) + (((V * (c * d1)) * (e * (g * y))) + ((Y * (c * d1)) * (e * (g * v))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_1 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f)))))))))))) = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) := by
  calc
    _ = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) + ((((((-1) * ((a ^ 2) * (b ^ 2))) + (d3 * (d4 * (b ^ 2)))) + (((V * a) * (e * (b ^ 2))) + (((a * e) * (v * (b ^ 2))) + (((-1) * V) * (v * ((b ^ 2) * (e ^ 2))))))) * (z*Z-1)) + ((((((-1) * ((a ^ 2) * (e ^ 2))) + ((-1) * ((b ^ 2) * (e ^ 2)))) + (((Z * a) * (b * (e ^ 2))) + ((a * b) * (z * (e ^ 2))))) * (v*V-1)) + (((((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (d4 * (c ^ 2)))) + ((((-1) * c) * (f * (a ^ 2))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * f) * (g * (a ^ 2)))))) + (((((-2) * b) * (e * (c ^ 2))) + (((2 * a) * (b * (c ^ 2))) + ((2 * a) * (e * (c ^ 2))))) + (((W * c) * (f * (a ^ 2))) + (((a * b) * (c * f)) + ((a * b) * (c * g)))))) + (((((a * b) * (f * g)) + ((a * c) * (d3 * g))) + (((a * c) * (d4 * f)) + (((a * c) * (e * f)) + ((a * c) * (e * g))))) + ((((a * e) * (f * g)) + (((b * d3) * (z * (c ^ 2))) + ((b * d4) * (z * (c ^ 2))))) + (((c * g) * (y * (a ^ 2))) + ((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * a) * (e * (v * (c ^ 2))))))))) + (((((((-1) * b) * (c * (d3 * g))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + ((((-1) * b) * (c * (e * g))) + (((-1) * b) * (e * (f * g)))))) + (((((-2) * a) * (b * (z * (c ^ 2)))) + (((V * b) * (e * (z * (c ^ 2)))) + ((W * f) * (g * (y * (a ^ 2)))))) + (((b * e) * (v * (z * (c ^ 2)))) + ((((-1) * (W * a)) * (c * (d4 * f))) + (((-1) * (a * c)) * (d3 * (g * y))))))) + (((((W * (b * c)) * (d4 * (f * z))) + ((b * (c * d3)) * (g * (y * z)))) + ((((-1) * (V * W)) * ((a * c) * (e * f))) + ((((-1) * (V * a)) * ((c * e) * (g * y))) + (((-1) * (W * a)) * ((b * c) * (f * z)))))) + (((((-1) * (a * b)) * ((c * g) * (y * z))) + (((V * (W * b)) * ((c * e) * (f * z))) + ((V * (b * c)) * ((e * g) * (y * z))))) + (((((-1) * V) * (W * a)) * ((e * f) * (g * y))) + (((((-1) * W) * (a * b)) * ((f * g) * (y * z))) + (((V * W) * (b * e)) * ((f * g) * (y * z))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_2 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) := by
  calc
    _ = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (f ^ 2))) + ((d2 * d4) * ((J ^ 2) * (f ^ 2)))) + ((((-1) * (Y * c)) * (g * ((J ^ 4) * (f ^ 2)))) + ((((-1) * (Y * y)) * ((J ^ 4) * ((f ^ 2) * (g ^ 2)))) + (((-1) * (c * g)) * (y * ((J ^ 4) * (f ^ 2))))))) * (w*W-1)) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (g ^ 2))) + (((-1) * (J ^ 4)) * ((f ^ 2) * (g ^ 2)))) + ((((-1) * (W * c)) * (f * ((J ^ 4) * (g ^ 2)))) + (((-1) * (c * f)) * (w * ((J ^ 4) * (g ^ 2)))))) * (y*Y-1)) + (((((((((-1) * (f * (c ^ 3))) + ((-1) * (g * (c ^ 3)))) + ((W * (f * (c ^ 3))) + (Y * (g * (c ^ 3))))) + (((a * (b * (c ^ 2))) + (a * (e * (c ^ 2)))) + ((f * ((J ^ 2) * (c ^ 3))) + ((g * ((J ^ 2) * (c ^ 3))) + (((-1) * b) * (d4 * (c ^ 2))))))) + ((((((-1) * b) * (e * (c ^ 2))) + (((-1) * c) * (f * (a ^ 2)))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * d2) * (e * (c ^ 2))))) + (((((-1) * f) * (g * (a ^ 2))) + (((-3) * f) * (g * (c ^ 2)))) + ((((-2) * c) * (f * (g ^ 2))) + ((((-2) * c) * (g * (f ^ 2))) + ((W * c) * (f * (g ^ 2)))))))) + ((((((Y * c) * (g * (a ^ 2))) + ((Y * c) * (g * (f ^ 2)))) + (((Z * b) * (d4 * (c ^ 2))) + ((a * b) * (c * f)))) + ((((a * b) * (c * g)) + ((a * b) * (f * g))) + (((a * c) * (d2 * f)) + (((a * c) * (d4 * f)) + ((a * c) * (e * f)))))) + (((((a * c) * (e * g)) + ((a * e) * (f * g))) + (((c * f) * (w * (a ^ 2))) + ((c * f) * (w * (g ^ 2))))) + ((((c * g) * (y * (f ^ 2))) + ((d2 * e) * (v * (c ^ 2)))) + ((((-1) * W) * (f * ((J ^ 2) * (c ^ 3)))) + ((((-1) * Y) * (g * ((J ^ 2) * (c ^ 3)))) + (((-1) * Z) * (a * (b * (c ^ 2)))))))))) + ((((((((-1) * a) * (e * (v * (c ^ 2)))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + (((-1) * b) * (c * (e * g))))) + (((((-1) * b) * (e * (f * g))) + (((-1) * c) * (d2 * (e * f)))) + ((((-2) * c) * (d2 * (d4 * f))) + (((2 * c) * (f * ((J ^ 2) * (g ^ 2)))) + ((2 * c) * (g * ((J ^ 2) * (f ^ 2)))))))) + (((((3 * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((W * Y) * (f * (g * (c ^ 2))))) + (((W * c) * (d2 * (d4 * f))) + ((W * f) * (g * (y * (c ^ 2)))))) + ((((Y * f) * (g * (w * (a ^ 2)))) + ((Y * f) * (g * (w * (c ^ 2))))) + (((Z * b) * (e * (v * (c ^ 2)))) + (((c * d2) * (d4 * (f * w))) + (((-1) * (W * c)) * (f * ((J ^ 2) * (g ^ 2))))))))) + (((((((-1) * (Y * c)) * (g * ((J ^ 2) * (f ^ 2)))) + (((-1) * (a * c)) * (d2 * (f * w)))) + ((((-1) * (a * c)) * (d4 * (f * w))) + (((-1) * (c * f)) * (w * ((J ^ 2) * (g ^ 2)))))) + (((((-1) * (c * g)) * (y * ((J ^ 2) * (f ^ 2)))) + ((Z * (b * c)) * (d4 * (f * w)))) + (((c * (d2 * e)) * (f * (v * w))) + ((((-1) * (W * Y)) * ((f * g) * ((J ^ 2) * (c ^ 2)))) + (((-1) * (W * f)) * ((g * y) * ((J ^ 2) * (c ^ 2)))))))) + ((((((-1) * (Y * Z)) * ((a * b) * (c * g))) + (((-1) * (Y * a)) * ((c * e) * (g * v)))) + ((((-1) * (Y * f)) * ((g * w) * ((J ^ 2) * (c ^ 2)))) + ((((-1) * (Z * a)) * ((b * c) * (f * w))) + (((-1) * (a * c)) * ((e * f) * (v * w)))))) + ((((Y * (Z * b)) * ((c * e) * (g * v))) + ((Z * (b * c)) * ((e * f) * (v * w)))) + (((((-1) * Y) * (Z * a)) * ((b * f) * (g * w))) + (((((-1) * Y) * (a * e)) * ((f * g) * (v * w))) + (((Y * Z) * (b * e)) * ((f * g) * (v * w)))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_3 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))) = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) := by
  calc
    _ = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) + ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (a * (b * (c ^ 2))))) + (((a * (e * (c ^ 2))) + (f * (g * (c ^ 2)))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3)))))) + ((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (e * (c ^ 2)))) + ((((-1) * d2) * (e * (c ^ 2))) + (((-1) * f) * ((J ^ 2) * (c ^ 3))))) + (((((-1) * g) * ((J ^ 2) * (c ^ 3))) + ((V * d2) * (e * (c ^ 2)))) + (((W * f) * ((J ^ 2) * (c ^ 3))) + ((Y * g) * ((J ^ 2) * (c ^ 3))))))) + (((((Z * b) * (d3 * (c ^ 2))) + (((a * c) * (d2 * f)) + ((a * c) * (d3 * g)))) + (((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * Z) * (a * (b * (c ^ 2))))) + ((((-1) * b) * (c * (d3 * g))) + (((-1) * c) * (d2 * (e * f)))))) + ((((((-1) * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((V * Z) * (b * (e * (c ^ 2))))) + ((((-1) * (W * Y)) * (f * (g * (c ^ 2)))) + (((-1) * (W * a)) * (c * (d2 * f))))) + (((((-1) * (Y * a)) * (c * (d3 * g))) + ((V * (W * c)) * (d2 * (e * f)))) + (((W * (Y * f)) * (g * ((J ^ 2) * (c ^ 2)))) + ((Y * (Z * b)) * (c * (d3 * g)))))))) * (J^2+1)) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix

/-- Join the independently checked four exact pages. -/
theorem four_terminal_fourier (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (!![d1, a - b, -J * (c + f), -J * c;
      a - b, d2, -J * c, -J * (c + g);
      -J * (c + f), -J * c, d3, a - e;
      -J * c, -J * (c + g), a - e, d4] : Matrix (Fin 4) (Fin 4) ℂ).det -
    (!![d1, a - b * z, -J * (c + f * w), -J * c;
      -Z * b + a, d2, -J * c, -J * (c + g * y);
      -J * (W * f + c), -J * c, d3, a - e * v;
      -J * c, -J * (Y * g + c), -V * e + a, d4] : Matrix (Fin 4) (Fin 4) ℂ).det =
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * (2 - y - Y) +
    (f * g * (a ^ 2 + c ^ 2)) * (2 - Y * w - W * y) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * (2 - w - W) +
    (-c * e * g * (a - d1)) * (2 - Y * v - V * y) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * (2 - v - V) +
    (-a * e * f * g) * (2 - Y * v * w - V * W * y) +
    (-c * e * f * (a - d2)) * (2 - v * w - V * W) +
    (b * c * e * f) * (2 - V * W * z - Z * v * w) +
    (b * e * f * g) * (2 - V * W * y * z - Y * Z * v * w) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - V * z - Z * v) +
    (b * c * e * g) * (2 - V * y * z - Y * Z * v) +
    (-b * c * f * (a - d4)) * (2 - W * z - Z * w) +
    (-a * b * f * g) * (2 - W * y * z - Y * Z * w) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * (2 - z - Z) +
    (-b * c * g * (a - d3)) * (2 - y * z - Y * Z) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - v * z - V * Z) := by
  rw [det_four_literal,det_four_literal]
  change ( (d1)*((d2)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))+(-J * (c + g))*((-J * c)*(a - e)-(d3)*(-J * (c + g)))) - (a - b)*((a - b)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(a - e)-(d3)*(-J * c))) + (-J * (c + f))*((a - b)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))-(d2)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c))) - (-J * c)*((a - b)*((-J * c)*(a - e)-(d3)*(-J * (c + g)))-(d2)*((-J * (c + f))*(a - e)-(d3)*(-J * c))+(-J * c)*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c)))) - ( (d1)*((d2)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))+(-J * (c + g * y))*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))) - (a - b * z)*((-Z * b + a)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))) + (-J * (c + f * w))*((-Z * b + a)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c))) - (-J * c)*((-Z * b + a)*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))+(-J * c)*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c)))) = _
  calc
    _ = ((((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) + (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))))))))) + (((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) + ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))))) := by ring
    _ = (((((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z))))))))))) + (((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))))) := by
      rw [fourier_page_0 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_1 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_2 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_3 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ]
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-- Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent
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
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring

noncomputable def coreMatrix (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
    !![(d1 : ℂ), (a : ℂ) - (b : ℂ) * phase (φ), -Complex.I * ((c : ℂ) + (f : ℂ) * phase (η)), -Complex.I * (c : ℂ);
      -phase (-φ) * (b : ℂ) + (a : ℂ), (d2 : ℂ), -Complex.I * (c : ℂ), -Complex.I * ((c : ℂ) + (g : ℂ) * phase (ξ));
      -Complex.I * (phase (-η) * (f : ℂ) + (c : ℂ)), -Complex.I * (c : ℂ), (d3 : ℂ), (a : ℂ) - (e : ℂ) * phase (ψ);
      -Complex.I * (c : ℂ), -Complex.I * (phase (-ξ) * (g : ℂ) + (c : ℂ)), -phase (-ψ) * (e : ℂ) + (a : ℂ), (d4 : ℂ)]

noncomputable def gapTable (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) : ℝ :=
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * rgap (ξ) +
    (f * g * (a ^ 2 + c ^ 2)) * rgap (η - ξ) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * rgap (η) +
    (-c * e * g * (a - d1)) * rgap (-ξ + ψ) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * rgap (ψ) +
    (-a * e * f * g) * rgap (η - ξ + ψ) +
    (-c * e * f * (a - d2)) * rgap (η + ψ) +
    (b * c * e * f) * rgap (-η + φ - ψ) +
    (b * e * f * g) * rgap (-η + ξ + φ - ψ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ - ψ) +
    (b * c * e * g) * rgap (ξ + φ - ψ) +
    (-b * c * f * (a - d4)) * rgap (-η + φ) +
    (-a * b * f * g) * rgap (-η + ξ + φ) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * rgap (φ) +
    (-b * c * g * (a - d3)) * rgap (ξ + φ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ + ψ)

theorem four_terminal_real_gap (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re =
    2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ := by
  have H := four_terminal_fourier (a:ℂ) (b:ℂ) (e:ℂ) (c:ℂ) (f:ℂ) (g:ℂ)
    (d1:ℂ) (d2:ℂ) (d3:ℂ) (d4:ℂ)
    (phase φ) (phase (-φ)) (phase ψ) (phase (-ψ))
    (phase η) (phase (-η)) (phase ξ) (phase (-ξ)) Complex.I
    (phase_unit φ) (phase_unit ψ) (phase_unit η) (phase_unit ξ) Complex.I_sq
  have h0 : (2:ℂ)-phase (ξ)-phase (-ξ) = ((2*rgap (ξ):ℝ):ℂ) := by
    exact phase_gap (ξ)
  have h1 : (2:ℂ)-phase (-ξ) * phase (η)-phase (-η) * phase (ξ) = ((2*rgap (η - ξ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (η)=phase (η - ξ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-η) * phase (ξ)=phase (-(η - ξ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ)
  have h2 : (2:ℂ)-phase (η)-phase (-η) = ((2*rgap (η):ℝ):ℂ) := by
    exact phase_gap (η)
  have h3 : (2:ℂ)-phase (-ξ) * phase (ψ)-phase (-ψ) * phase (ξ) = ((2*rgap (-ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ)=phase (-ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (ξ)=phase (-(-ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-ξ + ψ)
  have h4 : (2:ℂ)-phase (ψ)-phase (-ψ) = ((2*rgap (ψ):ℝ):ℂ) := by
    exact phase_gap (ψ)
  have h5 : (2:ℂ)-phase (-ξ) * phase (ψ) * phase (η)-phase (-ψ) * phase (-η) * phase (ξ) = ((2*rgap (η - ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ) * phase (η)=phase (η - ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η) * phase (ξ)=phase (-(η - ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ + ψ)
  have h6 : (2:ℂ)-phase (ψ) * phase (η)-phase (-ψ) * phase (-η) = ((2*rgap (η + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (η)=phase (η + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η)=phase (-(η + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η + ψ)
  have h7 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (φ)-phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (φ)=phase (-η + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ - ψ)
  have h8 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ - ψ)
  have h9 : (2:ℂ)-phase (-ψ) * phase (φ)-phase (-φ) * phase (ψ) = ((2*rgap (φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (φ)=phase (φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ)=phase (-(φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ - ψ)
  have h10 : (2:ℂ)-phase (-ψ) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) = ((2*rgap (ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (ξ) * phase (φ)=phase (ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ)=phase (-(ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ - ψ)
  have h11 : (2:ℂ)-phase (-η) * phase (φ)-phase (-φ) * phase (η) = ((2*rgap (-η + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (φ)=phase (-η + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (η)=phase (-(-η + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ)
  have h12 : (2:ℂ)-phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (η) = ((2*rgap (-η + ξ + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (η)=phase (-(-η + ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ)
  have h13 : (2:ℂ)-phase (φ)-phase (-φ) = ((2*rgap (φ):ℝ):ℂ) := by
    exact phase_gap (φ)
  have h14 : (2:ℂ)-phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) = ((2*rgap (ξ + φ):ℝ):ℂ) := by
    rw [show phase (ξ) * phase (φ)=phase (ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ)=phase (-(ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ)
  have h15 : (2:ℂ)-phase (ψ) * phase (φ)-phase (-ψ) * phase (-φ) = ((2*rgap (φ + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (φ)=phase (φ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-φ)=phase (-(φ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ + ψ)
  rw [h0] at H
  rw [h1] at H
  rw [h2] at H
  rw [h3] at H
  rw [h4] at H
  rw [h5] at H
  rw [h6] at H
  rw [h7] at H
  rw [h8] at H
  rw [h9] at H
  rw [h10] at H
  rw [h11] at H
  rw [h12] at H
  rw [h13] at H
  rw [h14] at H
  rw [h15] at H
  have HH : (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det =
      ((2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ:ℝ):ℂ) := by
    convert H using 1
    · congr 1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
    · unfold gapTable
      push_cast
      ring
  simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re HH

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

/-- Actual 16-pair Fourier gap is nonnegative, once the two diagonal
incomes of each opposite-colour pair hold.  Every phase remains arbitrary. -/
theorem four_terminal_alignment (x a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ)
    (hx : 0<x) (ha : a=centerA x)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hc : 0≤c) (hf : 0≤f) (hg : 0≤g)
    (hd1 : a≤d1) (hd2 : a≤d2) (hd3 : a≤d3) (hd4 : a≤d4)
    (hcc : a^2+c^2=a*x)
    (hφ : 2*f*g≤a*(d3*d4-e^2-a^2)+c^2*(d3+d4-2*a))
    (hψ : 2*f*g≤a*(d1*d2-b^2-a^2)+c^2*(d1+d2-2*a)) :
    (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re ≤
      (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re := by
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have h1 := sub_nonneg.mpr hd1
  have h2 := sub_nonneg.mpr hd2
  have h3 := sub_nonneg.mpr hd3
  have h4 := sub_nonneg.mpr hd4
  have hξ : 0≤c*g*((d1-a)*(d3-a)+f^2)*rgap ξ :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hη : 0≤c*f*((d2-a)*(d4-a)+g^2)*rgap η :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hψξ : 0≤c*e*g*(d1-a)*rgap (-ξ+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hψη : 0≤c*e*f*(d2-a)*rgap (η+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair1 : 0≤b*c*e*f*rgap (-η+φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair2 : 0≤b*e*(a^2+c^2)*rgap (φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair3 : 0≤b*c*e*g*rgap (ξ+φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφη : 0≤b*c*f*(d4-a)*rgap (-η+φ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφξ : 0≤b*c*g*(d3-a)*rgap (ξ+φ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφψ : 0≤b*e*(a^2+c^2)*rgap (φ+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hPφ := mul_nonneg (sub_nonneg.mpr hφ) (show 0≤b*rgap φ by exact mul_nonneg hb (rgap_nonneg _))
  have hPψ := mul_nonneg (sub_nonneg.mpr hψ) (show 0≤e*rgap ψ by exact mul_nonneg he (rgap_nonneg _))
  have hbudget := adjacent_negative_budget x b e f g φ ψ η ξ hx hb hbb he hee hf hg
  rw [← ha] at hbudget
  have hδ : f*g*(a^2+c^2)*rgap (η-ξ)=a*x*f*g*rgap (η-ξ) := by rw [hcc];ring
  have hE : gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ ≥ 0 := by
    unfold gapTable
    rw [hδ,show η-ξ+ψ=ψ+η-ξ by ring,show -η+ξ+φ=φ-η+ξ by ring,
      show φ-η+ξ-ψ=φ-ψ-η+ξ by ring]
    linarith only [hbudget,hξ,hη,hψξ,hψη,hpair1,hpair2,hpair3,hφη,hφξ,hφψ,hPφ,hPψ]
  have H := four_terminal_real_gap a b e c f g d1 d2 d3 d4 φ ψ η ξ
  linarith only [hE,H]

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent

/-- Scalar polynomial for the same actual aligned block, with p and q the
real same-colour off-diagonals and U,V the two opposite-colour magnitudes. -/
noncomputable def alignedDet (p q U V c d1 d2 d3 d4 : ℝ) : ℝ :=
  (d1*d2-p^2)*(d3*d4-q^2)+d2*d4*U^2+d1*d3*V^2+(d2*d3+d1*d4)*c^2 -
    2*p*c*(d4*U+d3*V)-2*q*c*(d2*U+d1*V)+
    2*p*q*(U*V+c^2)+(U*V-c^2)^2

theorem alignedDet_eq (p q U V c d1 d2 d3 d4 : ℝ) :
    (!![(d1:ℂ),(p:ℂ),-Complex.I*(U:ℂ),-Complex.I*(c:ℂ);
        (p:ℂ),(d2:ℂ),-Complex.I*(c:ℂ),-Complex.I*(V:ℂ);
        -Complex.I*(U:ℂ),-Complex.I*(c:ℂ),(d3:ℂ),(q:ℂ);
        -Complex.I*(c:ℂ),-Complex.I*(V:ℂ),(q:ℂ),(d4:ℂ)] :
      Matrix (Fin 4) (Fin 4) ℂ).det = (alignedDet p q U V c d1 d2 d3 d4:ℂ) := by
  rw [det_four_literal]
  change
    (d1:ℂ)*((d2:ℂ)*((d3:ℂ)*(d4:ℂ)-(q:ℂ)*(q:ℂ))-
      (-Complex.I*(c:ℂ))*((-Complex.I*(c:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(V:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(c:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(V:ℂ)))) -
    (p:ℂ)*((p:ℂ)*((d3:ℂ)*(d4:ℂ)-(q:ℂ)*(q:ℂ))-
      (-Complex.I*(c:ℂ))*((-Complex.I*(U:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(U:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(c:ℂ)))) +
    (-Complex.I*(U:ℂ))*((p:ℂ)*((-Complex.I*(c:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(V:ℂ)))-
      (d2:ℂ)*((-Complex.I*(U:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(U:ℂ))*(-Complex.I*(V:ℂ))-(-Complex.I*(c:ℂ))*(-Complex.I*(c:ℂ)))) -
    (-Complex.I*(c:ℂ))*((p:ℂ)*((-Complex.I*(c:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(V:ℂ)))-
      (d2:ℂ)*((-Complex.I*(U:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(c:ℂ))*((-Complex.I*(U:ℂ))*(-Complex.I*(V:ℂ))-(-Complex.I*(c:ℂ))*(-Complex.I*(c:ℂ)))) = _
  unfold alignedDet
  push_cast
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_four,mul_one]
  ring

theorem core_aligned_eq (a b e c f g d1 d2 d3 d4 : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det =
      (alignedDet (a-b) (a-e) (c+f) (c+g) c d1 d2 d3 d4 : ℂ) := by
  rw [← alignedDet_eq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring

/-- Exact five-term coefficient of the adjacent same-colour rank-two update. -/
theorem aligned_same_update (p q U V c d1 d2 d3 d4 u v b : ℝ) :
    alignedDet (p-b) q U V c (d1+u) (d2+v) d3 d4 =
      alignedDet p q U V c d1 d2 d3 d4 +
      (d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4)*u +
      (d1*(d3*d4-q^2)+U^2*d4-2*U*c*q+c^2*d3)*v +
      (d3*d4-q^2)*(u*v-b^2) +
      2*(p*(d3*d4-q^2)+c*(U*d4+V*d3)-q*(U*V+c^2))*b := by
  unfold alignedDet
  ring

/-- Exact five-term coefficient of the opposite-colour rank-two update. -/
theorem aligned_cross_update (p q U V c d1 d2 d3 d4 u v f : ℝ) :
    alignedDet p q (U+f) V c (d1+u) d2 (d3+v) d4 =
      alignedDet p q U V c d1 d2 d3 d4 +
      (d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4)*u +
      (d4*(d1*d2-p^2)+V^2*d1-2*V*c*p+c^2*d2)*v +
      (d2*d4+V^2)*(u*v+f^2) +
      2*(U*(d2*d4+V^2)-V*c^2+V*p*q-c*d2*q-c*d4*p)*f := by
  unfold alignedDet
  ring

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent

/-- Each positive single-angle coefficient contains enough diagonal income to
 pay the full negative mixed sector interference, without assuming any
 relation between the two opposite-colour phases. -/
theorem singleton_coefficient_bound
    (x a c e u v F G f g : ℝ)
    (hx : 0<x) (ha : 0≤a) (hca : a*(1+a)+c^2=x)
    (hu : 0≤u) (hv : 0≤v) (hF : 0≤F) (hG : 0≤G)
    (he : e^2≤u*v) (hf : f^2≤x*F) (hg : g^2≤x*G) :
    2*f*g≤
      a*((1+a+u+F)*(1+a+v+G)-e^2-a^2)+
        c^2*((1+a+u+F)+(1+a+v+G)-2*a) := by
  have huv := mul_nonneg hu (add_nonneg hv hG)
  have huG := mul_nonneg hu hG
  have hvF := mul_nonneg hv hF
  have hFG := mul_nonneg hF hG
  have hsub : 0≤(u+F)*(v+G)-e^2 := by nlinarith only [he,huG,hvF,hFG]
  have hdiag : (1+a)*(F+G) ≤ (1+a+u+F)*(1+a+v+G)-e^2-a^2 := by
    have H := mul_nonneg (by linarith : 0≤1+a) (add_nonneg hu hv)
    nlinarith only [H,hsub,ha]
  have hlin : F+G≤(1+a+u+F)+(1+a+v+G)-2*a := by linarith only [hu,hv]
  have H := mul_le_mul_of_nonneg_left hdiag ha
  have K := mul_le_mul_of_nonneg_left hlin (sq_nonneg c)
  have Hfg : 2*f*g≤x*(F+G) := by nlinarith only [hf,hg,sq_nonneg (f-g)]
  calc
    2*f*g ≤ x*(F+G) := Hfg
    _ = a*((1+a)*(F+G))+c^2*(F+G) := by rw [← hca]; ring
    _ ≤ _ := add_le_add H K

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

/-- Opposite-colour sectors need both diagonal contraction estimates but
not a same-colour Hermitian determinant bound. -/
def CrossValid (x : ℝ) (s : SectorData) : Prop :=
  0<s.D ∧ 0≤ s.α ∧ 0≤ s.β ∧ 0≤ s.b ∧
  s.b^2≤x*s.α ∧ s.b^2≤x*s.β

def CrossInvLE (s t : SectorData) : Prop :=
  s.D≤ t.D ∧ s.D*s.α≤ t.D*t.α ∧ s.D*s.β≤ t.D*t.β ∧
  s.D*(s.α*s.β+s.b^2)≤ t.D*(t.α*t.β+t.b^2) ∧ s.D*s.b≤ t.D*t.b

noncomputable def adjacentCore (a c : ℝ) (s e f g : SectorData)
    (φ ψ η ξ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  coreMatrix a s.b e.b c f.b g.b
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β) φ ψ η ξ

noncomputable def adjacentScore (a c : ℝ) (s e f g : SectorData)
    (φ ψ η ξ : ℝ) : ℝ :=
  s.D*e.D*f.D*g.D*(adjacentCore a c s e f g φ ψ η ξ).det.re

noncomputable def alignedScore (a c : ℝ) (s e f g : SectorData) : ℝ :=
  s.D*e.D*f.D*g.D*alignedDet (a-s.b) (a-e.b) (c+f.b) (c+g.b) c
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β)

theorem alignedScore_eq (a c : ℝ) (s e f g : SectorData) :
    adjacentScore a c s e f g 0 0 0 0 = alignedScore a c s e f g := by
  unfold adjacentScore adjacentCore alignedScore
  rw [core_aligned_eq,Complex.ofReal_re]

/-- Every effective phase is aligned at once for the true four-sector core. -/
theorem adjacentScore_align (x a c : ℝ) (s e f g : SectorData) (φ ψ η ξ : ℝ)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (he : e.Valid x) (hf : CrossValid x f) (hg : CrossValid x g) :
    adjacentScore a c s e f g φ ψ η ξ ≤ alignedScore a c s e f g := by
  obtain ⟨hDs,hsα,hsβ,hsb,hsh,_,_,hsP⟩ := hs
  obtain ⟨hDe,heα,heβ,heb,heh,_,_,heP⟩ := he
  obtain ⟨hDf,hfα,hfβ,hfb,hfA,hfB⟩ := hf
  obtain ⟨hDg,hgα,hgβ,hgb,hgA,hgB⟩ := hg
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have haq : a*(1+x)=x := by
    rw [ha]; unfold centerA
    field_simp [show 1+x≠0 by linarith]
  have hca : a*(1+a)+c^2=x := by linarith only [haq,hcc]
  have hφ := singleton_coefficient_bound x a c e.b e.α e.β f.β g.β f.b g.b
    hx ha0 hca heα heβ hfβ hgβ heP hfB hgB
  have hψ := singleton_coefficient_bound x a c s.b s.α s.β f.α g.α f.b g.b
    hx ha0 hca hsα hsβ hfα hgα hsP hfA hgA
  rw [← alignedScore_eq]
  unfold adjacentScore adjacentCore
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact four_terminal_alignment x a s.b e.b c f.b g.b
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β) φ ψ η ξ
    hx ha hsb (by linarith) heb (by linarith) hc hfb hgb
    (by linarith) (by linarith) (by linarith) (by linarith) hcc hφ hψ

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Opposite-colour effective two-terminal Schur correction has real
nonnegative diagonal and skew-Hermitian off-diagonal; its determinant is
the plus-sign principal invariant. -/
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

lemma cross_two_det_nonneg (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    0≤S.det := by
  rw [cross_two_det_formula S hdiag hskew]
  exact_mod_cast add_nonneg
    (mul_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 (RCLike.nonneg_iff.mp (hdiag 1)).1)
    (sq_nonneg ‖S 0 1‖)

lemma cross_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det.re=(S 0 0).re*(S 1 1).re+‖S 0 1‖^2 := by
  rw [cross_two_det_formula S hdiag hskew,Complex.ofReal_re]

/-- Each of the four ordinary physical determinant norms and the genuine
    directed arc coefficient norm is exactly its scalar sector invariant.
    Thus their separate bounds give the five comparisons used by gluing. -/
theorem cross_invariant_comparison_from_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' : Matrix ι ι ℂ) (B B' : Matrix ι (Fin 2) ℂ) (C C' : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (hD' : IsUnit D') (hpos : 0≤D.det) (hpos' : 0≤D'.det)
    (hS : ∀ i,0≤(-C*D⁻¹*B) i i) (hS' : ∀ i,0≤(-C'*D'⁻¹*B') i i)
    (hskew : star ((-C*D⁻¹*B) 1 0) = -(-C*D⁻¹*B) 0 1)
    (hskew' : star ((-C'*D'⁻¹*B') 1 0) = -(-C'*D'⁻¹*B') 0 1)
    (h0 : ‖D.det‖≤‖D'.det‖)
    (h1 : ∀ k : Fin 2,
      ‖(Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
        (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' (B'.submatrix id (fun _ : Fin 1=>k))
        (C'.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖)
    (h2 : ‖(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
    (h3 : ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖) :
    CrossInvLE (dataOf D.det.re (-C*D⁻¹*B)) (dataOf D'.det.re (-C'*D'⁻¹*B')) := by
  rw [complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h0
  have h1' (k : Fin 2) := h1 k
  have hone (k : Fin 2) : D.det.re*((-C*D⁻¹*B) k k).re ≤
      D'.det.re*((-C'*D'⁻¹*B') k k).re := by
    have hh := h1' k
    rw [one_terminal_det _ _ _ hD,one_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (hS k),
      complex_norm_eq_re_of_nonneg _ (hS' k)] at hh
    exact hh
  have htwo : D.det.re*(((-C*D⁻¹*B) 0 0).re*((-C*D⁻¹*B) 1 1).re+‖(-C*D⁻¹*B) 0 1‖^2) ≤
      D'.det.re*(((-C'*D'⁻¹*B') 0 0).re*((-C'*D'⁻¹*B') 1 1).re+‖(-C'*D'⁻¹*B') 0 1‖^2) := by
    rw [two_terminal_det _ _ _ hD,two_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (cross_two_det_nonneg _ hS hskew),
      complex_norm_eq_re_of_nonneg _ (cross_two_det_nonneg _ hS' hskew'),cross_two_det_re _ hS hskew,cross_two_det_re _ hS' hskew'] at h2
    exact h2
  rw [interface_det_norm _ _ _ hD,interface_det_norm _ _ _ hD',
    complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h3
  exact ⟨h0,hone 0,hone 1,htwo,h3⟩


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

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Exact opposite-colour effective sector. Every cross modulus has the
two required diagonal contraction bounds; the off-diagonal entries are
skew-Hermitian rather than a positive contraction. -/
theorem effective_cross_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : 0<D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ))
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ)
    (hz : ∀ i,‖z i‖=1)
    (hRdiag : ∀ i, star (D⁻¹ (e i) (e i))=D⁻¹ (e i) (e i))
    (hRcross : star (D⁻¹ (e 1) (e 0))= -D⁻¹ (e 0) (e 1)) :
    (∀ i,0≤effectiveSector e z D t i i) ∧
    star (effectiveSector e z D t 1 0) = -effectiveSector e z D t 0 1 ∧
    CrossValid (t^2) (dataOf D.det.re (effectiveSector e z D t)) := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hD' : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt hD)
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hDiag (i : Fin 2) : 0≤R i i := by
    have H := cross_inverse_entry_bounds D hD' hreal (e i) (e i)
    have Hr : 0≤(R i i).re := (sq_nonneg _).trans H.1
    have Hi := congrArg Complex.im (hRdiag i)
    change (star (R i i)).im=(R i i).im at Hi
    simp only [Complex.star_def,Complex.conj_im] at Hi
    exact RCLike.nonneg_iff.mpr ⟨Hr,by change (R i i).im=0; linarith only [Hi]⟩
  have hdpos : 0<D.det.re := (RCLike.pos_iff.mp hD).1
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hz]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hRcross
    rw [H]
    ring
  obtain ⟨h0,h1⟩ := cross_inverse_entry_bounds D hD' hreal (e 0) (e 1)
  have hA : ‖R 0 1‖^2≤(R 0 0).re := h0
  have hB : ‖R 0 1‖^2≤(R 1 1).re := h1
  rw [hS]
  refine ⟨hSdiag,hSkew,hdpos,(RCLike.nonneg_iff.mp (hSdiag 0)).1,
    (RCLike.nonneg_iff.mp (hSdiag 1)).1,norm_nonneg _,?_,?_⟩
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 0 0).re
    rw [gramSector_norm R z _ (sq_nonneg t) hz,gramSector_diag R z _ hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg (t^2))]
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 1 1).re
    rw [gramSector_norm R z _ (sq_nonneg t) hz,gramSector_diag R z _ hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg (t^2))]

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators

/-- Two distinct edges on the exposed sides of a true diamond can be erased
to leave a spanning tree, when all cycles live in this original diamond. -/
theorem diamond_delete_two_tree {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (x y z w : V)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz : G.Adj y z) (hyw : G.Adj y w) (hzw : z≠w) (hnzw : ¬ G.Adj z w)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle →
      ∀ a b, p.toSubgraph.Adj a b →
        a∈({x,y,z,w}:Set V) ∧ b∈({x,y,z,w}:Set V)) :
    ((G.deleteEdges {s(y,z)}).deleteEdges {s(y,w)}).IsTree := by
  classical
  let G1 := G.deleteEdges {s(y,z)}
  let G2 := G1.deleteEdges {s(y,w)}
  have hxy1 : G1.Adj x y := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hxz1 : G1.Adj x z := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hxw1 : G1.Adj x w := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxw,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hnb1 : ¬ G.IsBridge s(y,z) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact hxy1.symm.reachable.trans hxz1.reachable
  have hconn1 : G1.Connected := hconn.connected_delete_edge_of_not_isBridge hnb1
  have hxy2 : G2.Adj x y := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy1,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxw.ne h.1)
  have hxw2 : G2.Adj x w := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxw1,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxw.ne h.1)
  have hnb2 : ¬ G1.IsBridge s(y,w) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact hxy2.symm.reachable.trans hxw2.reachable
  refine ⟨hconn1.connected_delete_edge_of_not_isBridge hnb2,?_⟩
  intro u p hp
  have hle1 : G1≤G := SimpleGraph.deleteEdges_le _
  have hle2 : G2≤G1 := SimpleGraph.deleteEdges_le _
  have hle := hle2.trans hle1
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h=>h)).mpr hp
  have inCore (a b : V) (hab : p.toSubgraph.Adj a b) :
      a∈({x,y,z,w}:Set V) ∧ b∈({x,y,z,w}:Set V) :=
    hcycle u (p.mapLe hle) hp' a b ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr hab)
  have noYZ : ¬ G2.Adj y z := fun H =>
    (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp H).1).2 (Set.mem_singleton _)
  have noYW : ¬ G2.Adj y w := fun H =>
    (SimpleGraph.deleteEdges_adj.mp H).2 (Set.mem_singleton _)
  have noZW : ¬ G2.Adj z w := fun H => hnzw (hle H)
  have star (a b : V) (hab : p.toSubgraph.Adj a b) (ha : a≠x) : b=x := by
    obtain ⟨H,K⟩ := inCore a b hab
    have H' := p.toSubgraph.adj_sub hab
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H K
    rcases H with rfl|rfl|rfl|rfl
    · exact False.elim (ha rfl)
    all_goals
      rcases K with rfl|rfl|rfl|rfl
      · rfl
      all_goals
        first
        | exact False.elim (H'.ne rfl)
        | exact False.elim (noYZ H')
        | exact False.elim (noYZ H'.symm)
        | exact False.elim (noYW H')
        | exact False.elim (noYW H'.symm)
        | exact False.elim (noZW H')
        | exact False.elim (noZW H'.symm)
  have hfirst := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,ha,hsup⟩ : ∃ a : V, a≠x ∧ a∈p.support := by
    by_cases h : u=x
    · exact ⟨p.snd,fun e=>hfirst.ne (h.trans e.symm),p.mem_support_of_adj_toSubgraph hfirst.symm⟩
    · exact ⟨u,h,p.mem_support_of_adj_toSubgraph hfirst⟩
  have hs : p.toSubgraph.neighborSet a⊆({x}:Set V) := by
    intro b hb
    exact Set.mem_singleton_iff.mpr (star a b hb ha)
  have hc := Set.ncard_le_ncard hs (Set.finite_singleton _)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hsup,Set.ncard_singleton] at hc
  omega

end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite bicyclic graph with a distinguished diamond has
a genuine leaf outside it, unless there is no vertex outside the diamond. -/
theorem diamond_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V+1)
    (x y z w : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxw : G.Adj x w) (hyw : G.Adj y w) (hzw : z≠w)
    (hproper : ∃ v : V, v ∉ ({x,y,z,w} : Finset V)) :
    ∃ v : V, v ∉ ({x,y,z,w} : Finset V) ∧ G.degree v=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  let C : Finset V := {x,y,z,w}
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2≤G.degree u := by
    have H : ({a,b}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> simpa
    simpa [hab,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3≤G.degree u := by
    have H : ({a,b,c}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simpa
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  have four {u a b c d : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
      (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
      4≤G.degree u := by
    have H : ({a,b,c,d}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simpa
    simpa [hab,hac,had,hbc,hbd,hcd,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  by_contra hn
  push_neg at hn
  let base (u : V) : ℕ := 2+if u=x then 1 else if u=y then 1 else 0
  have hbase (u : V) : base u≤G.degree u := by
    by_cases hux : u=x
    · subst u; simpa [base] using three hxy hxz hxw hyz.ne hyw.ne hzw
    by_cases huy : u=y
    · subst u; simpa [base,hxy.ne.symm] using three hxy.symm hyz hyw hxz.ne hxw.ne hzw
    have ht : base u=2 := by simp [base,hux,huy]
    rw [ht]
    by_cases huz : u=z
    · subst u; exact two hxz.symm hyz.symm hxy.ne
    by_cases huw : u=w
    · subst u; exact two hxw.symm hyw.symm hxy.ne
    have hnot : u∉C := by simp [C,hux,huy,huz,huw]
    have H := hconn.preconnected.degree_pos_of_nontrivial u
    have H' := hn u hnot
    omega
  have htotal : (∑ u : V, base u) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    have he (u : V) : base u=2+(if u=x then 1 else 0)+(if u=y then 1 else 0) := by
      by_cases h : u=x
      · subst u; simp [base,hxy.ne]
      · simp [base,h]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp
    omega
  have hdeg (u : V) : G.degree u=base u :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hbase v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈C) : v∈C := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [C,e])
    have hvy : v≠y := fun e => hv (by simp [C,e])
    have hvz : v≠z := fun e => hv (by simp [C,e])
    have hvw : v≠w := fun e => hv (by simp [C,e])
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · have H := four hxy hxz hxw h hyz.ne hyw.ne hvy.symm hzw hvz.symm hvw.symm
      rw [hdeg] at H
      simp [base] at H
    · have H := four hxy.symm hyz hyw h hxz.ne hxw.ne hvx.symm hzw hvz.symm hvw.symm
      rw [hdeg] at H
      simp [base,hxy.ne.symm] at H
    · have H := three hxz.symm hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at H
      simp [base,hxz.ne.symm,hyz.ne.symm] at H
    · have H := three hxw.symm hyw.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at H
      simp [base,hxw.ne.symm,hyw.ne.symm] at H
  obtain ⟨v,hv⟩ := hproper
  let f : V → Prop := fun u => u∈C
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x v
  have hfw : f v := he ▸ (show f x by simp [f,C])
  exact hv hfw

end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two actually adjacent lattice vertices have four distinct incident cells
forming the original diamond: two shared cells, and the two separate tips. -/
theorem adjacent_vertices_diamond {u v : Vertex} (h : lace u v) :
    ∃ x y z w : Cell, cellsOf u={x,y,z} ∧ cellsOf v={x,y,w} ∧
      cellGraph.Adj x y ∧ cellGraph.Adj x z ∧ cellGraph.Adj x w ∧
      cellGraph.Adj y z ∧ cellGraph.Adj y w ∧ z≠w ∧ ¬ cellGraph.Adj z w := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · refine ⟨(a+1,b),(a,b+1),(a+1,b+1),(a,b),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b+1),(a+1,b+1),(a+1,b),(a,b+2),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a+1,b),(a+1,b+1),(a,b+1),(a+2,b),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · refine ⟨(a+1,b),(a,b+1),(a,b),(a+1,b+1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b),(a+1,b),(a,b+1),(a+1,b-1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b),(a,b+1),(a+1,b),(a-1,b+1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)

/-- The actual two-adjacent-interior cell set has an outside dual leaf
unless it consists exactly of the four-cell diamond. -/
theorem two_adjacent_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=u ∨ w=v)
    (hproper : ∃ c∈H,c∉cellsOf u ∪ cellsOf v) :
    ∃ r : ↑(H : Set Cell),r.val∉cellsOf u ∪ cellsOf v ∧
      (cellGraph.induce (H : Set Cell)).degree r=1 := by
  classical
  obtain ⟨x,y,z,w,hex,hew,hxy,hxz,hxw,hyz,hyw,hzw,hnzw⟩ := adjacent_vertices_diamond huv
  let G := cellGraph.induce (H:Set Cell)
  let C := cellsOf u∪cellsOf v
  have HC : C={x,y,z,w} := by
    unfold C
    rw [hex,hew]
    ext c
    simp
  have hCsub : C⊆H := Finset.union_subset hu hv
  let x' : ↑(H:Set Cell) := ⟨x,hCsub (by rw [HC];simp)⟩
  let y' : ↑(H:Set Cell) := ⟨y,hCsub (by rw [HC];simp)⟩
  let z' : ↑(H:Set Cell) := ⟨z,hCsub (by rw [HC];simp)⟩
  let w' : ↑(H:Set Cell) := ⟨w,hCsub (by rw [HC];simp)⟩
  have hxy' : G.Adj x' y' := hxy
  have hxz' : G.Adj x' z' := hxz
  have hxw' : G.Adj x' w' := hxw
  have hyz' : G.Adj y' z' := hyz
  have hyw' : G.Adj y' w' := hyw
  have hzw' : z'≠w' := fun h=>hzw (congrArg Subtype.val h)
  have hnzw' : ¬ G.Adj z' w' := hnzw
  have hcore (r : ↑(H:Set Cell)) : r.val∈C ↔ r∈({x',y',z',w'}:Finset ↑(H:Set Cell)) := by
    rw [HC]
    simp [Subtype.ext_iff,x',y',z',w']
  have hcy (t : ↑(H:Set Cell)) (p : G.Walk t t) (hp : p.IsCycle)
      (a b : ↑(H:Set Cell)) (hab : p.toSubgraph.Adj a b) :
      a∈({x',y',z',w'}:Set ↑(H:Set Cell)) ∧ b∈({x',y',z',w'}:Set ↑(H:Set Cell)) := by
    have H := dual_cycle_edges_in_complete_triangles H C hB (fun r hr=>by
      rcases huniq r hr with rfl|rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right) p hp a b hab
    simpa using And.intro ((hcore a).mp H.1) ((hcore b).mp H.2)
  have tree := diamond_delete_two_tree G hB.2.1 x' y' z' w'
    hxy' hxz' hxw' hyz' hyw' hzw' hnzw' hcy
  let G1 := G.deleteEdges {s(y',z')}
  let G2 := G1.deleteEdges {s(y',w')}
  have hyw1 : G1.Adj y' w' := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hyw',?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hzw' h.2.symm) (fun h=>hyz'.ne h.1)
  have hcd := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  change G2.edgeSet.ncard+1=Nat.card ↑(H:Set Cell) at hcd
  have hcd1 := Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hyz')
  have hcd2 := Set.ncard_sdiff_singleton_add_one (G1.mem_edgeSet.mpr hyw1)
  rw [←SimpleGraph.edgeSet_deleteEdges] at hcd1 hcd2
  change G1.edgeSet.ncard+1=G.edgeSet.ncard at hcd1
  change G2.edgeSet.ncard+1=G1.edgeSet.ncard at hcd2
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H:Set Cell)+1 := by
    rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    omega
  obtain ⟨r,hr,hrC⟩ := hproper
  let r' : ↑(H:Set Cell) := ⟨r,hr⟩
  obtain ⟨t,ht,hd⟩ := diamond_outside_leaf G hB.2.1 hgcard x' y' z' w'
    hxy' hxz' hyz' hxw' hyw' hzw' ⟨r',fun h=>hrC ((hcore r').mpr h)⟩
  exact ⟨t,fun h => ht ((hcore t).mp h),hd⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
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

theorem sector_partition_of_graft_general {ι : Type*} [Fintype ι] (core : ι → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartitionGeneral core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : ι → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : ι) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : ι) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : ι) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : ι) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma sector_core_mem_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i : ι) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell_general p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell_general p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem_general p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem_general p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell_general p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem_general p i⟩⟩

theorem sector_edge_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (u : Vertex) :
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

end ClusterBaseD
