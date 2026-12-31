import BaseDPart1

namespace ClusterBaseD


section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  simp only [IsEdge,lace]
  constructor
  · rintro ⟨h1,h2,⟨d,hd,he⟩⟩
    rw [Finset.mem_singleton.mp he] at hd
    exact ⟨⟨h1,h2⟩,Finset.mem_inter.mp hd⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,h2,⟨c,Finset.mem_inter.mpr ⟨h3,h4⟩,by simp⟩⟩

lemma terminalCellTranslate_injective (a b : ℤ) :
    Function.Injective (terminalCellTranslate a b) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [terminalCellTranslate,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega⟩

def terminalCellTranslateEmbedding (a b : ℤ) : Cell ↪ Cell :=
  ⟨terminalCellTranslate a b,terminalCellTranslate_injective a b⟩

lemma terminalCellsOf_translate (a b : ℤ) (u : Vertex) :
    cellsOf (terminalTranslate a b u)=(cellsOf u).map (terminalCellTranslateEmbedding a b) := by
  rcases u with ⟨x,y,s⟩
  have hx : a+x+1=a+(x+1) := by omega
  have hy : b+y+1=b+(y+1) := by omega
  cases s <;>
    simp [terminalTranslate,cellsOf,Finset.map_insert,Finset.map_singleton,
      terminalCellTranslateEmbedding,terminalCellTranslate,hx,hy]

/-- The actual singleton physical edge relation, including the
intersection cardinality of the two incident-cell triangles, commutes
with integer translation. -/
lemma terminalEdge_translate (a b : ℤ) (c : Cell) (u v : Vertex) :
    IsEdge {terminalCellTranslate a b c} (terminalTranslate a b u) (terminalTranslate a b v) ↔
      IsEdge {c} u v := by
  have heq : terminalTranslate a b u≠terminalTranslate a b v ↔ u≠v :=
    ⟨fun h e=>h (congrArg (terminalTranslate a b) e),
      fun h e=>h (terminalTranslate_injective a b e)⟩
  have hmem (w : Vertex) : terminalCellTranslate a b c∈
      (cellsOf w).map (terminalCellTranslateEmbedding a b) ↔ c∈cellsOf w :=
    Finset.mem_map' (terminalCellTranslateEmbedding a b)
  simp only [edge_singleton_lace_iff,lace,terminalCellsOf_translate,
    ←Finset.map_inter,Finset.card_map,heq,hmem]

def terminalUntranslate (a b : ℤ) (v : Vertex) : Vertex :=
  (v.1-a,v.2.1-b,v.2.2)

lemma terminalTranslate_untranslate (a b : ℤ) (v : Vertex) :
    terminalTranslate a b (terminalUntranslate a b v)=v := by
  rcases v with ⟨x,y,t⟩
  simp [terminalTranslate,terminalUntranslate,Prod.mk.injEq] <;> omega

/-- The actual public corner-incidence equivalence, proved from
the same lattice definitions without importing the spectral graph. -/
lemma exact_corner_iff (c : Cell) (v : Vertex) : v∈corners c ↔ c∈cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

instance decidableSingletonEdge (H : Finset Cell) (u v : Vertex) :
    Decidable (IsEdge H u v) := by
  unfold IsEdge
  infer_instance

abbrev CoreOriginCorner (s : Bool) (i : Fin 3) :=
  {v : Vertex // v∈corners (coreCells 0 0 s i)}

/-- The exact literal six-corner kernel checks at the origin. A
non-corner cannot be a singleton cell edge, so these checks exhaust all
actual candidate neighbors without any arbitrary coordinate bound. -/
lemma origins_center_neighbors_check :
    ∀ (s : Bool) (i : Fin 3) (v : CoreOriginCorner s i),
      IsEdge {coreCells 0 0 s i} (0,0,s) v.val ↔
        ∃ k : Fin 3,i≠k ∧ v.val=terminal 0 0 s k := by
  decide +kernel

lemma origins_terminal_neighbors_check :
    ∀ (s : Bool) (i k : Fin 3),i≠k→∀ v : CoreOriginCorner s i,
      IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v.val ↔
        v.val=(0,0,s) ∨ v.val=terminalNext 0 0 s i k := by
  decide +kernel

lemma origins_next_mem :
    ∀ (s : Bool) (i k : Fin 3),i≠k→terminalNext 0 0 s i k∈corners (coreCells 0 0 s i) := by
  decide +kernel

lemma origins_core_center_neighbors (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (0,0,s) v ↔
      ∃ k : Fin 3,i≠k ∧ v=terminal 0 0 s k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_center_neighbors_check s i ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro ⟨k,hk,hv'⟩
      subst v
      exact False.elim (hv ((origins_core_terminal_mem s i k).mpr hk))

lemma origins_core_terminal_neighbors (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v ↔
      v=(0,0,s) ∨ v=terminalNext 0 0 s i k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_terminal_neighbors_check s i k hik ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro (rfl|rfl)
      · exact False.elim (hv (origins_core_center_mem s i))
      · exact False.elim (hv (origins_next_mem s i k hik))

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3,i≠k ∧ v=terminal a b s k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (0,0,s) w := by
      rw [terminalCoreCells_translate a b s i,←hc,←hv,terminalEdge_translate]
    _ ↔ ∃ k : Fin 3,i≠k ∧ w=terminal 0 0 s k :=
      origins_core_center_neighbors s i w
    _ ↔ _ := by
      constructor
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,?_⟩
        rw [terminal_translate a b s k,←hw,hv]
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,terminalTranslate_injective a b ?_⟩
        rw [hv,hw,terminal_translate a b s k]

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) w := by
      rw [terminalCoreCells_translate a b s i,terminal_translate a b s k,←hv,terminalEdge_translate]
    _ ↔ w=(0,0,s) ∨ w=terminalNext 0 0 s i k :=
      origins_core_terminal_neighbors s i k hik w
    _ ↔ _ := by
      constructor
      · rintro (hw|hw)
        · exact Or.inl (hv.symm.trans ((congrArg (terminalTranslate a b) hw).trans hc))
        · right
          rw [terminalNext_translate a b s i k,←hw,hv]
      · rintro (hw|hw)
        · left
          apply terminalTranslate_injective a b
          rw [hv,hw,hc]
        · right
          apply terminalTranslate_injective a b
          rw [hv,hw,terminalNext_translate a b s i k]

end Astra2.BenzenoidTerminalCoordinates
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Terminal k lies on exactly the two core hexagons other than k. -/
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

/-- The noncentral neighbor of terminal k in the i-th core cell.
    Diagonal entries are immaterial and never used. -/
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_injective a b s

lemma terminal_color (a b : ℤ) (s : Bool) (k : Fin 3) : (terminal a b s k).2.2 = !s := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_color a b s k

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_ne_center a b s k

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  exact Astra2.BenzenoidTerminalCoordinates.core_corners_inter a b s i j k hij hik hjk

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_mem_iff a b s i k

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_mem a b s i

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  exact Astra2.BenzenoidTerminalCoordinates.edge_singleton_lace_iff c u v

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_neighbors a b s i v

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_neighbors a b s i k hik v

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_center a b s i k hik

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_terminal a b s i k l

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_inj_offdiag a b s i k l hik hil hkl


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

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


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma grafted_core_subset {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_branch (r : Cell) (A E : Finset Cell)
    (hg : GraftedCells {r} A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c≠r → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (insert r E) := by
  classical
  induction hg with
  | base => simpa [Finset.singleton_union] using hB
  | add S c hg hc hneighbor ih =>
    have hroot : r∈S := grafted_core_subset hg (by simp)
    have hcr : c≠r := by
      intro e
      exact hc (by simpa [e] using hroot)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c≠r → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma erase_if_conn_and_outside (H : Finset Cell) (hB : IsBenzenoid H)
    (u : Cell) (hConn : (cellGraph.induce (H.erase u : Set Cell)).Connected)
    (houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u c) :
    IsBenzenoid (H.erase u) := by
  classical
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (H.erase u : Set Cell)ᶜ = (H : Set Cell)ᶜ ∪ {u} := by
    ext d
    change d∉H.erase u ↔ d∉H ∨ d=u
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (H.erase u:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  obtain ⟨v⟩ := hConn.nonempty
  exact ⟨⟨v.val,v.property⟩,hConn,hC⟩

/-- A triangle tip with exactly the two other triangle vertices as its cell
    neighbors can be removed, retaining the registered physical benzenoid. -/
theorem benzenoid_erase_triangle_tip (H : Finset Cell) (hB : IsBenzenoid H)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj]
    (u v w : ↑(H : Set Cell))
    (huv : (cellGraph.induce (H : Set Cell)).Adj u v)
    (hvw : (cellGraph.induce (H : Set Cell)).Adj v w)
    (hwu : (cellGraph.induce (H : Set Cell)).Adj w u)
    (honly : ∀ j, (cellGraph.induce (H : Set Cell)).Adj u j → j=v ∨ j=w) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let K := G.deleteEdges {s(u,v)}
  have hle : K≤G := SimpleGraph.deleteEdges_le _
  have huwK : K.Adj u w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hwu.symm,?_⟩
    simp [Sym2.eq_iff,huv.ne,hvw.ne.symm]
  have hwvK : K.Adj w v := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hvw.symm,?_⟩
    simp [Sym2.eq_iff,hwu.ne,hvw.ne.symm]
  have hnbr : ¬ G.IsBridge s(u,v) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact huwK.reachable.trans hwvK.reachable
  have hK : K.Connected := hB.2.1.connected_delete_edge_of_not_isBridge hnbr
  have hdK : K.degree u=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨w,huwK,?_⟩
    intro j hj
    rcases honly j (hle hj) with e|e
    · exfalso
      subst j
      exact (SimpleGraph.deleteEdges_adj.mp hj).2 (Set.mem_singleton _)
    · exact e
  let T := H.erase u.val
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : K.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>hle h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hK.induce_compl_singleton_of_degree_eq_one hdK).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  let p : Cell := (u.val.1,u.val.2+1)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have hp : cellGraph.Adj u.val p := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1,u.val.2+1)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hrl : r≠l := by simp [r,l,Prod.mk.injEq]; omega
  have hrp : r≠p := by simp [r,p,Prod.mk.injEq]
  have hlp : l≠p := by simp [l,p,Prod.mk.injEq]
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · by_cases hP : p∈H
        · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
          let l' : ↑(H:Set Cell) := ⟨l,hL⟩
          let p' : ↑(H:Set Cell) := ⟨p,hP⟩
          have hrl' : r'≠l' := fun e => hrl (congrArg Subtype.val e)
          have hrp' : r'≠p' := fun e => hrp (congrArg Subtype.val e)
          have hlp' : l'≠p' := fun e => hlp (congrArg Subtype.val e)
          have eR := honly r' hr
          have eL := honly l' hl
          have eP := honly p' hp
          grind
        · exact ⟨p,hP,hp⟩
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  exact erase_if_conn_and_outside H hB u.val hConnT houtside


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- An entire physical branch in the three-sector decomposition is a
    connected hole-free benzenoid in its own right. -/
theorem one_sector_benzenoid (A B C : Finset Cell) (r s t : Cell)
    (hr : r∈A) (hs : s∈B) (ht : t∈C)
    (gB : GraftedCells {s} B) (gC : GraftedCells {t} C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cAB : ∀ u∈A, ∀ v∈B, cellGraph.Adj u v → u=r ∧ v=s)
    (cAC : ∀ u∈A, ∀ v∈C, cellGraph.Adj u v → u=r ∧ v=t)
    (cBC : ∀ u∈B, ∀ v∈C, cellGraph.Adj u v → u=s ∧ v=t)
    (hrs : cellGraph.Adj r s) (hst : cellGraph.Adj s t) (htr : cellGraph.Adj t r)
    (hH : IsBenzenoid (A∪B∪C)) :
    IsBenzenoid A := by
  classical
  have hsA : s∉A := fun h => Finset.disjoint_left.mp dAB h hs
  have htA : t∉A := fun h => Finset.disjoint_left.mp dAC h ht
  have hst' : s≠t := hst.ne
  have bdisj : Disjoint B (A∪C) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.disjoint_left.mp dAB h hw
    · exact Finset.disjoint_left.mp dBC hw h
  have bx : ∀ u∈B, u≠s → ∀ e∈A∪C, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_union.mp he with h|h
    · exact hne (cAB e h u hu ha.symm).2
    · exact hne (cBC u hu e h ha).1
  have hH₁ : IsBenzenoid (B∪(A∪C)) := by
    simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hH
  have cutB := peel_graft_branch s B (A∪C) gB bdisj bx hH₁
  have cdisj : Disjoint C (insert s A) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.disjoint_left.mp dBC hs hw
    · exact Finset.disjoint_left.mp dAC h hw
  have cx : ∀ u∈C, u≠t → ∀ e∈insert s A, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_insert.mp he with heq|h
    · rw [heq] at ha
      exact hne (cBC s hs u hu ha.symm).2
    · exact hne (cAC e h u hu ha.symm).2
  have hH₂ : IsBenzenoid (C∪insert s A) := by
    simpa [Finset.union_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cutB
  have cutC := peel_graft_branch t C (insert s A) gC cdisj cx hH₂
  let T := insert t (insert s A)
  let u : ↑(T:Set Cell) := ⟨t,by simp [T]⟩
  let v : ↑(T:Set Cell) := ⟨r,by simp [T,hr]⟩
  let w : ↑(T:Set Cell) := ⟨s,by simp [T]⟩
  have honly : ∀ j, (cellGraph.induce (T:Set Cell)).Adj u j → j=v ∨ j=w := by
    intro j hj
    have hAdj : cellGraph.Adj t j.val := hj
    have hjm : j.val=t ∨ j.val=s ∨ j.val∈A := by simpa [T] using j.property
    rcases hjm with h|h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Or.inr (Subtype.ext h)
    · have he := (cAC j.val h t ht hAdj.symm).1
      exact Or.inl (Subtype.ext he)
  have cutTip := benzenoid_erase_triangle_tip T cutC u v w htr hrs hst honly
  have heq : T.erase u.val=insert s A := by
    ext d
    change d∈(insert t (insert s A)).erase t ↔ d∈insert s A
    by_cases h : d=t
    · subst d; simp [htA,hst'.symm]
    · simp [h]
  rw [heq] at cutTip
  let U := insert s A
  let u' : ↑(U:Set Cell) := ⟨s,by simp [U]⟩
  let v' : ↑(U:Set Cell) := ⟨r,by simp [U,hr]⟩
  have hdegree : (cellGraph.induce (U:Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrs.symm,?_⟩
    intro j hj
    have hAdj : cellGraph.Adj s j.val := hj
    have hjm : j.val=s ∨ j.val∈A := by simpa [U] using j.property
    rcases hjm with h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Subtype.ext (cAB j.val h s hs hAdj.symm).1
  have cutLast := benzenoid_erase_dual_leaf U cutTip u' hdegree
  have heq' : U.erase u'.val=A := by
    ext d
    change d∈(insert s A).erase s ↔ d∈A
    by_cases h : d=s
    · subst d; simp [hsA]
    · simp [h]
  rwa [heq'] at cutLast

/-- The three rooted physical sectors are each benzenoid. -/
theorem partition_sectors_benzenoid (core : Fin 3 → Cell) (H : Finset Cell)
    (p : SectorPartition core H) (hB : IsBenzenoid H)
    (ht : ∀ i j, i≠j → cellGraph.Adj (core i) (core j)) :
    ∀ i, IsBenzenoid (p.part i) := by
  classical
  have hroot (i : Fin 3) : core i∈p.part i :=
    core_subset_of_grafted (p.graft i) (by simp)
  have hU : p.part 0∪p.part 1∪p.part 2=H := by
    ext c
    simp only [Finset.mem_union,p.cover]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  intro i
  fin_cases i
  · exact one_sector_benzenoid _ _ _ _ _ _ (hroot 0) (hroot 1) (hroot 2)
      (p.graft 1) (p.graft 2) (p.disj 0 1 (by decide)) (p.disj 0 2 (by decide))
      (p.disj 1 2 (by decide)) (p.cross 0 1 (by decide)) (p.cross 0 2 (by decide))
      (p.cross 1 2 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide)) (ht 2 0 (by decide)) (by change IsBenzenoid (p.part 0∪p.part 1∪p.part 2); rw [hU]; exact hB)
  · apply one_sector_benzenoid (p.part 1) (p.part 2) (p.part 0) (core 1) (core 2) (core 0)
      (hroot 1) (hroot 2) (hroot 0) (p.graft 2) (p.graft 0)
      (p.disj 1 2 (by decide)) (p.disj 1 0 (by decide)) (p.disj 2 0 (by decide))
      (p.cross 1 2 (by decide)) (p.cross 1 0 (by decide)) (p.cross 2 0 (by decide))
      (ht 1 2 (by decide)) (ht 2 0 (by decide)) (ht 0 1 (by decide))
    rw [show p.part 1∪p.part 2∪p.part 0=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB
  · apply one_sector_benzenoid (p.part 2) (p.part 0) (p.part 1) (core 2) (core 0) (core 1)
      (hroot 2) (hroot 0) (hroot 1) (p.graft 0) (p.graft 1)
      (p.disj 2 0 (by decide)) (p.disj 2 1 (by decide)) (p.disj 0 1 (by decide))
      (p.cross 2 0 (by decide)) (p.cross 2 1 (by decide)) (p.cross 0 1 (by decide))
      (ht 2 0 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide))
    rw [show p.part 2∪p.part 0∪p.part 1=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB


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
theorem no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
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
  have AU (a b : ℤ) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,true))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have AD (a b : ℤ) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,false))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

theorem dual_acyclic (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) :
    (cellGraph.induce (H : Set Cell)).IsAcyclic := by
  classical
  intro u c hc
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
  have allzero := no_even_flags H hB hcata h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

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
lemma cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v) (hd : d∈cellsOf v)
    (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega


lemma corners_card (c : Cell) : (corners c).card=6 := by
  rcases c with ⟨a,b⟩
  unfold corners
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.card_insert_of_notMem,Finset.card_singleton]
  <;> decide


lemma corner_inter_right (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b) = {(a,b,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_up (a b : ℤ) :
    corners (a,b) ∩ corners (a,b+1) = {(a,b,true),(a-1,b,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_diag (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b-1) = {(a,b-1,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma overlap_card (c d : Cell) (h : cellGraph.Adj c d) :
    (corners c ∩ corners d).card=2 := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨i,j⟩
  have H := (grid_neighbors a b i j).mp h
  have right (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b)).card=2 := by
    rw [corner_inter_right,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have up (a b : ℤ) : (corners (a,b) ∩ corners (a,b+1)).card=2 := by
    rw [corner_inter_up,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have diag (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b-1)).card=2 := by
    rw [corner_inter_diag,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  rcases H with h|h|h|h|h|h <;> rw [h]
  · exact right a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using right (a-1) b
  · exact up a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using up a (b-1)
  · exact diag a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel,add_sub_cancel_right] using diag (a-1) (b+1)


end FluxHex

end

section
namespace FluxHex
theorem verts_card_tree_core
    (cellsAdj : ∀ {v : Vertex} {c d : Cell}, c∈cellsOf v → d∈cellsOf v → c≠d → cellGraph.Adj c d)
    (cornersCard : ∀ c : Cell, (corners c).card=6)
    (overlapCard : ∀ c d : Cell, cellGraph.Adj c d → (corners c ∩ corners d).card=2)
    (S : Finset Cell) :
    (cellGraph.induce (S : Set Cell)).IsTree → (verts S).card=4*S.card+2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hT
    have hnon : S.Nonempty := by
      obtain ⟨u⟩ := hT.connected.nonempty
      exact ⟨u.val,u.property⟩
    by_cases h1 : S.card=1
    · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp h1
      simp [verts,cornersCard]
    have htwo : 1<S.card := by have := Finset.card_pos.mpr hnon; omega
    let G := cellGraph.induce (S:Set Cell)
    haveI : Nontrivial ↑(S:Set Cell) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using htwo)
    obtain ⟨u,hu⟩ := hT.exists_vert_degree_one_of_nontrivial
    change (G.neighborFinset u).card=1 at hu
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hu
    have huw : G.Adj u w := by
      rw [←SimpleGraph.mem_neighborFinset,hw]
      simp
    let T := S.erase u.val
    have hwT : w.val∈T := by
      refine Finset.mem_erase.mpr ⟨?_,w.property⟩
      intro e
      exact huw.ne (Subtype.ext e.symm)
    have hTsub : (T : Set Cell)⊆(S:Set Cell) := by
      intro x hx
      exact Finset.mem_of_mem_erase hx
    let f : G.induce ({u}ᶜ : Set ↑(S:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
      ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
        ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
    have hsurj : Function.Surjective f := by
      intro x
      let y : ↑(S:Set Cell) := ⟨x.val,hTsub x.property⟩
      have hy : y∈({u}ᶜ:Set ↑(S:Set Cell)) := by
        intro e
        exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
      refine ⟨⟨y,hy⟩,?_⟩
      exact Subtype.ext rfl
    have hu' : G.degree u=1 := by exact hu
    have connT : (cellGraph.induce (T:Set Cell)).Connected :=
      (hT.connected.induce_compl_singleton_of_degree_eq_one hu').map f hsurj
    have acT : (cellGraph.induce (T:Set Cell)).IsAcyclic :=
      hT.isAcyclic.embedding (cellGraph.induceHomOfLE hTsub)
    have hcard := ih T (Finset.erase_ssubset u.property) ⟨connT,acT⟩
    have eq1 : corners u.val ∩ verts T = corners u.val ∩ corners w.val := by
      ext v
      simp only [Finset.mem_inter,vert_iff]
      constructor
      · rintro ⟨hvu,⟨x,hx,hvx⟩⟩
        have hn : x≠u.val := (Finset.mem_erase.mp hx).1
        have adj := cellsAdj ((corner_iff _ _).mp hvu) hvx hn.symm
        let x' : ↑(S:Set Cell) := ⟨x,hTsub hx⟩
        have ha : G.Adj u x' := adj
        have hm : x'∈G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset]
          exact ha
        rw [hw,Finset.mem_singleton] at hm
        have he : x=w.val := congrArg Subtype.val hm
        exact ⟨hvu,(corner_iff _ _).mpr (he ▸ hvx)⟩
      · rintro ⟨hvu,hvw⟩
        exact ⟨hvu,⟨w.val,hwT,(corner_iff _ _).mp hvw⟩⟩
    have eUnion : verts S=corners u.val ∪ verts T := by
      unfold verts
      rw [← Finset.biUnion_insert,Finset.insert_erase u.property]
    have e := Finset.card_union_add_card_inter (corners u.val) (verts T)
    have ee : (corners u.val ∩ corners w.val).card=2 := overlapCard u.val w.val huw
    rw [←eUnion,eq1,cornersCard,ee,hcard] at e
    have ht : T.card+1=S.card := by
      rw [Finset.card_erase_of_mem u.property]
      omega
    omega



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
open FluxCycle FluxParity
open scoped BigOperators

-- Symmetry of the authentic edge relation, as in @SirMacke's public alternate R1.
lemma isEdge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩

def primalGraph (H : Finset Cell) : SimpleGraph Vertex := SimpleGraph.fromRel (IsEdge H)

lemma primal_adj (H : Finset Cell) (u v : Vertex) :
    (primalGraph H).Adj u v ↔ IsEdge H u v := by
  constructor
  · intro h
    rcases h.2 with e|e
    · exact e
    · exact isEdge_symm e
  · intro h
    exact ⟨h.1,Or.inl h⟩

lemma primal_lace (H : Finset Cell) {u v : Vertex} (h : (primalGraph H).Adj u v) :
    lace u v := ⟨((primal_adj H u v).mp h).1,((primal_adj H u v).mp h).2.1⟩

noncomputable def ph {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b-1,false)
noncomputable def pv {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a-1,b,false)
noncomputable def pd {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b,false)

lemma ph_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : ph p a b≠0) : (a,b)∈H ∨ (a+1,b)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_horizontal] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pv_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pv p a b≠0) : (a,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_vertical] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pd_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pd p a b≠0) : (a+1,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_diag] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]

lemma up_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a b+pv p a b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b-1,false),(a-1,b,false),(a,b,false)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,true) y) : y∈N := by
    rcases (lace_up a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,true) N hN
  change (∑ y ∈ ({(a,b-1,false),(a-1,b,false),(a,b,false)} : Finset Vertex), flag p (a,b,true) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simpa only [add_assoc] using e

lemma down_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a (b+1)+pv p (a+1) b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b+1,true),(a+1,b,true),(a,b,true)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,false) y) : y∈N := by
    rcases (lace_down a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,false) N hN
  change (∑ y ∈ ({(a,b+1,true),(a+1,b,true),(a,b,true)} : Finset Vertex), flag p (a,b,false) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simp only [add_sub_cancel_right]
  rw [flag_symm p (a,b+1,true) (a,b,false),flag_symm p (a+1,b,true) (a,b,false),
    flag_symm p (a,b,true) (a,b,false)]
  simpa only [add_assoc] using e

theorem primal_potential {H : Finset Cell} (hB : IsBenzenoid H)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    ∃ P : ℤ→ℤ→ FluxParity.F₂,
      (∀ a b, (a,b)∉H → P a b=0) ∧
      (∀ a b, P (a+1) b+P a b=ph p a b) ∧
      (∀ a b, P a (b+1)+P a b=pv p a b) ∧
      (∀ a b, P (a+1) b+P a (b+1)=pd p a b) := by
  obtain ⟨L,hL⟩ := (H.image Prod.fst).bddBelow
  have lo (a b:ℤ) (ha:a<L) : (a,b)∉H := by
    intro hm
    exact (not_le_of_gt ha) (hL (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hm)))
  have hz : ∀ a<L-1, ∀ b, ph p a b=0 := by
    intro a ha b
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo (a+1) b (by omega) h
  have vz : ∀ a≤L-1, ∀ b, pv p a b=0 := by
    intro a ha b
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo a (b+1) (by omega) h
  obtain ⟨P,far,eH,eV,eD⟩ := triangle_potential (L-1) (ph p) (pv p) (pd p) hz vz
    (up_flag_even p hp) (down_flag_even p hp)
  have hcH (a b : ℤ) (h1:(a,b)∉H) (h2:(a+1,b)∉H) : P (a+1) b=P a b := by
    apply eq_of_sum_zero
    rw [eH]
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcV (a b : ℤ) (h1:(a,b)∉H) (h2:(a,b+1)∉H) : P a (b+1)=P a b := by
    apply eq_of_sum_zero
    rw [eV]
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcD (a b : ℤ) (h1:(a+1,b)∉H) (h2:(a,b+1)∉H) : P (a+1) b=P a (b+1) := by
    apply eq_of_sum_zero
    rw [eD]
    by_contra hn
    rcases pd_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell))
      (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      P c.1.1 c.1.2=P e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change P a b=P i j
    rcases (grid_neighbors a b i j).mp ha with e|e|e|e|e|e
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcH a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcH (a-1) b he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcV a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcV a (b-1) he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using (hcD a (b-1) he (by simpa only [sub_add_cancel] using hc)).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcD (a-1) b (by simpa only [sub_add_cancel] using hc) he
  refine ⟨P,?_,eH,eV,eD⟩
  intro a b hc
  have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => P c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(L-1,0),lo _ _ (by omega)⟩
  exact e.trans (far (L-1) le_rfl 0)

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

lemma selected_iff (H : Finset Cell) (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0) (c:Cell) :
    c∈selected H P ↔ P c.1 c.2≠0 := by
  classical
  unfold selected
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    have hm : c∈H := by
      by_contra hn
      exact h (Pzero c.1 c.2 (by simpa using hn))
    exact Finset.mem_filter.mpr ⟨hm,h⟩

lemma flag0_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (w x : Vertex) (hn : w∉p.support) : flag p w x=0 := by
  by_contra h
  exact hn (p.mem_support_of_adj_toSubgraph ((flag_nonzero p w x).mp h))

lemma uniform_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (P : ℤ→ℤ→FluxParity.F₂)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (w : Vertex) (hn : w∉p.support) (c d : Cell)
    (hc : c∈cellsOf w) (hd : d∈cellsOf w) : P c.1 c.2=P d.1 d.2 := by
  rcases w with ⟨a,b,t⟩
  cases t
  · have h1 : P (a+1) (b+1)=P a (b+1) := by
      apply eq_of_sum_zero
      rw [eH,ph,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    have h2 : P (a+1) (b+1)=P (a+1) b := by
      apply eq_of_sum_zero
      rw [eV,pv,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [←h1,←h2]
  · have h1 : P (a+1) b=P a b := by
      apply eq_of_sum_zero
      rw [eH,ph]
      exact flag0_outside p _ _ hn
    have h2 : P a (b+1)=P a b := by
      apply eq_of_sum_zero
      rw [eV,pv]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [h1,h2]


lemma up_common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (a b : ℤ) (y : Vertex) (hadj : p.toSubgraph.Adj (a,b,true) y) :
    ∃ c ∈ cellsOf (a,b,true) ∩ cellsOf y, c∈selected H P := by
  have nz := (flag_nonzero p _ _).mpr hadj
  rcases (laceU a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
  · have hn : P (a+1) b+P a (b+1)≠0 := by rw [eD,pd]; exact nz
    rw [inter_diag]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P (a+1) b+P a b≠0 := by rw [eH,ph]; exact nz
    rw [inter_horizontal]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P a (b+1)+P a b≠0 := by rw [eV,pv]; exact nz
    rw [inter_vertical]
    by_cases h : P a (b+1)=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr h⟩

lemma common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (laceD : ∀ a b (w : Vertex), lace (a,b,false) w ↔
      w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (x y : Vertex) (hadj : p.toSubgraph.Adj x y) :
    ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P := by
  rcases x with ⟨a,b,t⟩
  cases t
  · rcases (laceD a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a b _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a (b+1) _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD (a+1) b _ hadj.symm
  · exact up_common_selected p laceU P Pzero eH eV eD a b y hadj

theorem selected_support_core {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (P : ℤ→ℤ→ZMod 2) (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (uniform : ∀ (w:Vertex), w∉p.support → ∀ c d : Cell,
      c∈cellsOf w → d∈cellsOf w → P c.1 c.2=P d.1 d.2)
    (common : ∀ x y : Vertex, p.toSubgraph.Adj x y →
      ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P)
    (w : Vertex) : w∈verts (selected H P) ↔ w∈p.support := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc,hcv⟩ := (vert_iff _ w).mp h
    have hnz := (selected_iff H P Pzero c).mp hc
    apply no_triple H hcata w
    intro d hd
    by_contra hd0
    exact hnz ((uniform w hn c d hcv hd).trans
      (Pzero d.1 d.2 (by simpa using hd0)))
  · intro h
    have hn := hp.ncard_neighborSet_toSubgraph_eq_two h
    have he : 0<(p.toSubgraph.neighborSet w).ncard := by rw [hn]; decide
    obtain ⟨y,hy⟩ := (Set.ncard_pos (p.finite_neighborSet_toSubgraph (w:=w))).mp he
    obtain ⟨c,hc,hs⟩ := common w y hy
    exact (vert_iff _ w).mpr ⟨c,hs,(Finset.mem_inter.mp hc).1⟩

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
theorem connected_colors {V C : Type*} (G : SimpleGraph C) {J : SimpleGraph V} {u : V}
    (p : J.Walk u u) (S : Set C) (incident : V→C→Prop)
    (hsup : ∀ w∈p.support, ∃ c∈S, incident w c)
    (hcover : ∀ c∈S, ∃ w∈p.support, incident w c)
    (hpair : ∀ w c d, incident w c → incident w d → c≠d → G.Adj c d)
    (hcommon : ∀ x y, p.toSubgraph.Adj x y → ∃ c∈S, incident x c ∧ incident y c) :
    (G.induce S).Connected := by
  classical
  let K := G.induce S
  have existsPick (w : p.toSubgraph.verts) : ∃ c∈S,incident w.val c :=
    hsup w.val (p.mem_verts_toSubgraph.mp w.property)
  let pick (w : p.toSubgraph.verts) : S :=
    ⟨Classical.choose (existsPick w),(Classical.choose_spec (existsPick w)).1⟩
  have pick_mem (w : p.toSubgraph.verts) : incident w.val (pick w).val :=
    (Classical.choose_spec (existsPick w)).2
  have reach_at (w : p.toSubgraph.verts) (c : S)
      (hc:incident w.val c.val) : K.Reachable (pick w) c := by
    by_cases h : pick w=c
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      exact hpair w.val (pick w).val c.val (pick_mem w) hc (fun e=>h (Subtype.ext e))
  have picked_edge (x y : p.toSubgraph.verts) (e : p.toSubgraph.coe.Adj x y) :
      K.Reachable (pick x) (pick y) := by
    obtain ⟨c,hs,hcx,hcy⟩ := hcommon x.val y.val e
    let c' : S := ⟨c,hs⟩
    exact (reach_at x c' hcx).trans (reach_at y c' hcy).symm
  have reach_pick (x y : p.toSubgraph.verts) : K.Reachable (pick x) (pick y) := by
    obtain ⟨q⟩ := p.toSubgraph_connected x y
    induction q with
    | nil => rfl
    | cons h q ih => exact (picked_edge _ _ h).trans ih
  rw [SimpleGraph.connected_iff]
  constructor
  · intro c d
    obtain ⟨x,hx,hxc⟩ := hcover c.val c.property
    obtain ⟨y,hy,hyd⟩ := hcover d.val d.property
    let x' : p.toSubgraph.verts := ⟨x,p.mem_verts_toSubgraph.mpr hx⟩
    let y' : p.toSubgraph.verts := ⟨y,p.mem_verts_toSubgraph.mpr hy⟩
    exact (reach_at x' c hxc).symm.trans ((reach_pick x' y').trans (reach_at y' d hyd))
  · exact ⟨pick ⟨u,p.start_mem_verts_toSubgraph⟩⟩
end FluxConnected

end

section

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph
namespace FluxPermCycle

theorem cycleType_mod_of_graph {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcyc : ∀ (u : α) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (σ : Perm α) (hσ : ∀ i, σ i≠i→G.Adj (σ i) i) :
    ∀ n∈σ.cycleType, n%4=2 := by
  classical
  intro n hn
  have hn2 := Equiv.Perm.two_le_of_mem_cycleType hn
  by_cases h2 : n=2
  · simp [h2]
  have h3 : 2<n := by omega
  obtain ⟨c,τ,heq,hd,hc,hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hn
  obtain ⟨x,hx⟩ := hc.nonempty_support
  have hcOn : c.IsCycleOn (c.support:Set α) := by
    have e : (c.support:Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  haveI : NeZero n := ⟨by omega⟩
  let f (i : Fin n) : α := (c^i.val) x
  have hinj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have hh := (hcOn.pow_apply_eq_pow_apply hx).mp e
    rw [hcard, Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hh
    exact hh
  have hmov (i : Fin n) : c (f i)≠ f i :=
    Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr hx)
  have hsame (i : Fin n) : σ (f i)=c (f i) := by
    rw [heq,Equiv.Perm.mul_apply, (hd (f i)).resolve_left (hmov i)]
  have hone : (1:Fin n).val=1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<n by omega)]
  have step (i : Fin n) : f (i+1)=c (f i) := by
    unfold f
    rw [←Equiv.Perm.mul_apply, ←pow_succ']
    apply (hcOn.pow_apply_eq_pow_apply hx).mpr
    rw [hcard, Nat.ModEq, Fin.val_add, hone, Nat.mod_mod]
  have edge_step (i : Fin n) : G.Adj (f (i+1)) (f i) := by
    rw [step, ←hsame]
    exact hσ (f i) (by rw [hsame]; exact hmov i)
  let g : cycleGraph n →g G :=
    ⟨f, fun {a b} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have e : a-b=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : a=b+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact edge_step b
      · have e : b-a=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : b=a+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact (edge_step a).symm⟩
  have contains : cycleGraph n ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff h3).mp contains
  simpa only [hlen] using hcyc y p hp

lemma cycle_support_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) : p.support.toFinset.card=p.length := by
  have E : p.support.toFinset=p.dropLast.support.toFinset := by
    rw [←p.support_dropLast_concat hp.not_nil]
    ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton]
    exact ⟨fun h=>h.elim id (fun e=>e ▸ p.dropLast.start_mem_support),Or.inl⟩
  have hn : p.dropLast.support.Nodup := by
    rw [p.support_dropLast hp.not_nil]
    exact hp.nodup_dropLast_support
  rw [E,List.toFinset_card_of_nodup hn,SimpleGraph.Walk.length_support,p.length_dropLast_add_one hp.not_nil]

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
theorem primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    p.length%4=2 := by
  obtain ⟨P,hzero,eH,eV,eD⟩ := primal_potential hB p hp
  classical
  let S := selected H P
  have hsub : S⊆H := fun x hx => (Finset.mem_filter.mp hx).1
  have hverts : ∀ w : Vertex, w∈verts S ↔ w∈p.support :=
    selected_support_core p hp hcata P hzero (uniform_outside p P eH eV)
      (common_selected p lace_up lace_down P hzero eH eV eD)
  have hconn : (cellGraph.induce (S : Set Cell)).Connected :=
    FluxConnected.connected_colors cellGraph p (S : Set Cell)
      (fun w c => c ∈ cellsOf w)
      (fun w hw => (vert_iff S w).mp ((hverts w).mpr hw))
      (fun c hc => by
        let w : Vertex := (c.1,c.2,true)
        have he : c ∈ cellsOf w := by simp [w,cellsOf]
        exact ⟨w,(hverts w).mp ((vert_iff S w).mpr ⟨c,hc,he⟩),he⟩)
      (fun _ _ _ h1 h2 hn => cells_adj h1 h2 hn)
      (fun x y h => by
        obtain ⟨c,hc,hs⟩ := common_selected p lace_up lace_down P hzero eH eV eD x y h
        exact ⟨c,hs,(Finset.mem_inter.mp hc).1,(Finset.mem_inter.mp hc).2⟩)
  have hsub' : (S : Set Cell) ⊆ (H : Set Cell) := hsub
  have hacyc : (cellGraph.induce (S:Set Cell)).IsAcyclic :=
    (dual_acyclic H hB hcata).embedding (cellGraph.induceHomOfLE hsub')
  have hc := verts_card_tree_core cells_adj corners_card overlap_card S ⟨hconn,hacyc⟩
  have e : verts S=p.support.toFinset := by
    classical
    ext w
    simpa only [List.mem_toFinset] using hverts w
  rw [e, FluxPermCycle.cycle_support_card p hp] at hc
  omega

theorem finite_primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (u : verts H) (p : ((primalGraph H).induce (verts H:Set Vertex)).Walk u u)
    (hp : p.IsCycle) : p.length%4=2 := by
  classical
  let φ : (primalGraph H).induce (verts H:Set Vertex) →g primalGraph H :=
    ⟨Subtype.val, fun {_ _} h=>h⟩
  let q := p.map φ
  have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hp
  simpa only [q,SimpleGraph.Walk.length_map] using primal_cycle_mod H hB hcata q hq

theorem actual_cycleType_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v ∩ H).card≤2)
    (σ : Equiv.Perm (verts H))
    (hσ : ∀ i, σ i≠i → IsEdge H (σ i).val i.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  classical
  let G := (primalGraph H).induce (verts H:Set Vertex)
  exact FluxPermCycle.cycleType_mod_of_graph G (finite_primal_cycle_mod H hB hcata) σ
    (fun i hi => (primal_adj H (σ i).val i.val).mpr (hσ i hi))

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph

/-- A directed nonphysical arc between two distinct terminal vertices may be
    replaced by the two actual spokes through a new central vertex. Therefore
    its augmented cycle has length 2 mod 4, and the original cycle length is
    1 mod 4, without assuming that all other cycles are simple face boundaries. -/
theorem one_artificial_cycle_mod {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (c : Perm α) (hc : c.IsCycle) (hca : c a=b)
    (hedge : ∀ i, c i≠i → i≠a → G.Adj (f (c i)) (f i)) :
    c.support.card % 4=1 := by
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
  haveI : NeZero (n+1) := ⟨by omega⟩
  let e (i : Fin (n+1)) : ℕ := if i.val=0 then 0 else i.val-1
  let F (i : Fin (n+1)) : β := if i.val=1 then o else f ((c^(e i)) a)
  have he (i : Fin (n+1)) : e i<n := by
    unfold e
    split <;> omega
  have hinj : Function.Injective F := by
    intro i j h
    apply Fin.ext
    by_cases hi : i.val=1
    · by_cases hj : j.val=1
      · omega
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h.symm))
    · by_cases hj : j.val=1
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h))
      · have hh : (c^(e i)) a=(c^(e j)) a := f.injective (by simpa [F,hi,hj] using h)
        have hmod := (hcOn.pow_apply_eq_pow_apply ha).mp hh
        change e i % n = e j % n at hmod
        rw [Nat.mod_eq_of_lt (he i),Nat.mod_eq_of_lt (he j)] at hmod
        unfold e at hmod
        split at hmod <;> split at hmod <;> omega
  have h0 : F (0 : Fin (n+1)) = f a := by
    simp [F,e]
  have h1 : F (1 : Fin (n+1)) = o := by
    simp [F,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  have hone : (1:Fin (n+1)).val=1 := by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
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
  have edge_step (i : Fin (n+1)) : G.Adj (F (i+1)) (F i) := by
    by_cases hi0 : i.val=0
    · have h : i=0 := Fin.ext hi0
      subst i
      simpa only [zero_add,h0,h1] using hoa
    by_cases hi1 : i.val=1
    · have hh : i=1 := Fin.ext (hi1.trans hone.symm)
      have hi2 : (i+1).val=2 := by
        rw [Fin.val_add,hi1,hone,Nat.mod_eq_of_lt (show 2<n+1 by omega)]
      have hF2 : F (i+1)=f b := by
        unfold F e
        rw [hi2]
        norm_num
        exact hca
      rw [hF2,hh,h1]
      exact hob
    have hprev : 0 < i.val-1 ∧ i.val-1 < n := by omega
    let x := (c^(i.val-1)) a
    have hmove : c x≠x := Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr ha)
    have hxa : x≠a := hp0 _ hprev.1 hprev.2
    have hFi : F i=f x := by
      unfold F e x
      rw [if_neg hi1,if_neg hi0]
    have hsucc : F (i+1)=f (c x) := by
      by_cases hil : i.val=n
      · have he' : (i+1).val=0 := by rw [Fin.val_add,hil,hone,Nat.mod_self]
        have e0 : i+1=0 := Fin.ext he'
        rw [e0,h0]
        congr 1
        rw [show c x=(c^n) a by
          unfold x
          rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=n by omega],hcycle]
      · have he' : (i+1).val=i.val+1 := by
          rw [Fin.val_add,hone,Nat.mod_eq_of_lt (by omega)]
        simp only [F,he',show i.val+1≠1 by omega,if_false,e,show i.val+1≠0 by omega,
          Nat.add_sub_cancel]
        congr 1
        unfold x
        rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=i.val by omega]
    rw [hsucc,hFi]
    exact hedge x hmove hxa
  let g : cycleGraph (n+1) →g G :=
    ⟨F,fun {i j} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have h' : i-j=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact edge_step j
      · have h' : j-i=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact (edge_step i).symm⟩
  have hcont : cycleGraph (n+1) ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff (show 2<n+1 by omega)).mp hcont
  have hp' := hcyc y p hp
  rw [hlen] at hp'
  change n%4=1
  omega

theorem one_artificial_cycleType {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (σ : Perm α) (hσ : σ a=b)
    (hedge : ∀ i, σ i≠i → i≠a → G.Adj (f (σ i)) (f i)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ l∈rest,l%4=2 := by
  classical
  let c := σ.cycleOf a
  have ha : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [hσ]; exact hab.symm)
  have hc : c∈σ.cycleFactorsFinset := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
  have hcc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hca : c a=b := by rw [show c a=σ a from Equiv.Perm.cycleOf_apply_self _ _,hσ]
  have Lpar := one_artificial_cycle_mod G hcyc f o ho a b hab hoa hob c hcc hca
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

theorem sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 := by
  exact primal_cycle_mod (p.part i)
    (partition_sectors_benzenoid _ H p hB (coreCells_adj a b s) i)
    (actual_sector_no_triple H a b s huniq p i) q hq

/-- All principal induced subgraphs of a physical sector inherit ordinary
    permutation cycle parity. -/
theorem sector_principal_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (U : Finset Vertex) (σ : Perm U)
    (hσ : ∀ x, σ x≠x → IsEdge (p.part i) (σ x).val x.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.induce (U : Set Vertex)
  have hc (u : U) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    let f : J →g G := ⟨Subtype.val,fun {_ _} h=>h⟩
    have hh := sector_all_cycle_parity hB huniq p i (q.map f)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=f) Subtype.val_injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx => (primal_adj (p.part i) (σ x).val x.val).mpr (hσ x hx))

/-- The selected cofactor permutations of the true physical center-deleted
    sector have one length 1 mod 4 cycle and ordinary other cycles. -/
theorem sector_special_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l)
    (σ : Perm (sectorWithoutCenter p i))
    (hσ : σ (terminalInSector p i k hik)=terminalInSector p i l hil)
    (hedge : ∀ x, σ x≠x → x≠terminalInSector p i k hik →
      IsEdge (p.part i) (σ x).val x.val) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  let f : sectorWithoutCenter p i ↪ Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  let u := terminalInSector p i k hik
  let v := terminalInSector p i l hil
  have huv : u≠v := fun h => hkl (terminal_injective a b s (congrArg Subtype.val h))
  have ho : ∀ x, f x≠(a,b,s) := fun x => (Finset.mem_erase.mp x.property).1
  have hua : G.Adj (a,b,s) (f u) := (primal_adj _ _ _).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨k,hik,rfl⟩)
  have hva : G.Adj (f v) (a,b,s) := ((primal_adj (p.part i) (a,b,s) (f v)).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨l,hil,rfl⟩)).symm
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq => sector_all_cycle_parity hB huniq p i q hq)
    f (a,b,s) ho u v huv hua hva σ hσ
    (fun x hx hxu => (primal_adj _ _ _).mpr (hedge x hx hxu))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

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
lemma phase_power (n : ℕ) (hn : n % 4 = 2) :
    (Complex.I : ℂ)^n = -1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  simp [Complex.I_pow_four, Complex.I_sq]

lemma even_sign_power (n : ℕ) (hn : n % 4 = 2) :
    (-1 : ℂ)^n = 1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  norm_num

lemma sign_times_I (s : Multiset ℕ) (hs : ∀ n ∈ s, n%4=2) :
    (-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum=1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn := hs n (by simp)
    have hrest := ih (fun m hm => hs m (by simp [hm]))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rw [show n+s.sum+(s.card+1)=n+1+(s.sum+s.card) by omega,
      pow_add (-1:ℂ) (n+1) (s.sum+s.card),pow_succ (-1:ℂ) n,
      even_sign_power n hn,one_mul,pow_add Complex.I n s.sum,phase_power n hn]
    rw [show (-1:ℂ)*(-1)^(s.sum+s.card)*(-1*Complex.I^s.sum)=
      (-1)^(s.sum+s.card)*Complex.I^s.sum by ring,hrest]

lemma perm_sign_I {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (hs : ∀ n ∈ σ.cycleType, n%4=2) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ)) * Complex.I ^ σ.support.card = 1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  exact sign_times_I _ hs


noncomputable def weightedPhaseMatrix {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) : Matrix ι ι ℂ := by
  classical
  exact fun i j => if i=j then (amp i j : ℂ)
    else if R i j then Complex.I*(amp i j:ℂ)*z i j else 0

noncomputable def signedTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (σ : Perm ι) :=
  (((Equiv.Perm.sign σ : ℤ):ℂ)) * ∏ i, M (σ i) i

theorem weighted_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp z).det‖ ≤
      ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ := by
  classical
  let M := weightedPhaseMatrix R amp z
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ :=
    if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · exact Finset.prod_nonneg fun i _ => ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖ = ‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_prod, Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=i
    · simp [M,N,weightedPhaseMatrix,h]
    by_cases hr : R (σ i) i
    · simp [M,N,weightedPhaseMatrix,h,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,weightedPhaseMatrix,h,hr]
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  rw [show (weightedPhaseMatrix R amp z)=M by rfl,
      show (weightedPhaseMatrix R amp (fun _ _=>1))=N by rfl]
  rw [Matrix.det_apply', Matrix.det_apply']
  change ‖∑ σ, signedTerm M σ‖ ≤ ‖∑ σ, signedTerm N σ‖
  calc
    _ ≤ ∑ σ, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ, w σ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hnorm,hzero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      simp_rw [hzero]
      rw [← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm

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

lemma next_color (a b : ℤ) (s : Bool) (i : Fin 3) (j : Fin 2) :
    (terminalNext a b s i (sectorEnds i j)).2.2=s := by
  fin_cases i <;> fin_cases j <;> cases s <;> rfl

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

noncomputable def zeroSpokePhase (θ : Vertex → Vertex → ℝ) (o : Vertex) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-θ u o+θ v o

lemma zeroSpokePhase_antisymm (θ : Vertex → Vertex → ℝ) (o : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : ∀ u v,zeroSpokePhase θ o v u = -zeroSpokePhase θ o u v := by
  intro u v
  unfold zeroSpokePhase
  rw [hθ u v]
  ring

lemma zeroSpokePhase_spoke (θ : Vertex → Vertex → ℝ) (o v : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : zeroSpokePhase θ o o v=0 := by
  have h0 : θ o o=0 := by linarith only [hθ o o]
  unfold zeroSpokePhase
  rw [hθ o v,h0]
  ring

lemma phaseZ_gauge (θ : Vertex → Vertex → ℝ) (o u v : Vertex) :
    phaseZ (zeroSpokePhase θ o) u v=
      (phaseZ θ u o)⁻¹ * phaseZ θ u v * phaseZ θ v o := by
  unfold phaseZ zeroSpokePhase
  push_cast
  rw [show Complex.I*((θ u v : ℂ)-(θ u o : ℂ)+(θ v o : ℂ)) =
    -(Complex.I*(θ u o : ℂ)) + Complex.I*(θ u v : ℂ) + Complex.I*(θ v o : ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

theorem physicalShift_gauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (physicalShift H (zeroSpokePhase θ o) f t).det=(physicalShift H θ f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : physicalShift H (zeroSpokePhase θ o) f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*physicalShift H θ f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i=j
    · subst j
      simp [physicalShift,physicalAdj,IsEdge,Matrix.one_apply,Matrix.add_apply,
        Matrix.smul_apply,hd]
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,
          Matrix.smul_apply,h,hr,phaseZ_gauge,d]
        ring
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(physicalShift H θ f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(physicalShift H θ f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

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


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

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


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators

lemma special_phase_power (L : ℕ) (hL : L%4=1) :
    (Complex.I : ℂ)^(L-1)=1 := by
  rw [show L-1=4*(L/4) by omega,pow_mul,Complex.I_pow_four,one_pow]

lemma special_sign_power (L : ℕ) (hL : L%4=1) :
    (-1:ℂ)^(L+1)=1 := by
  rw [show L+1=4*(L/4)+2 by omega,pow_add,pow_mul]
  norm_num

/-- All ordinary permutation cycles have length 2 mod 4, while the artificial
    edge closes one terminal path into a cycle of length 1 mod 4. Only that one
    artificial edge contributes no factor I. -/
lemma perm_sign_I_special {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (L : ℕ) (rest : Multiset ℕ)
    (ht : σ.cycleType = L ::ₘ rest) (hL : L%4=1)
    (hrest : ∀ n∈rest,n%4=2) :
    ((Equiv.Perm.sign σ : ℤ):ℂ)*Complex.I^(σ.support.card-1)=1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType,ht]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  simp only [Multiset.sum_cons,Multiset.card_cons]
  rw [show L+rest.sum+(rest.card+1)=L+1+(rest.sum+rest.card) by omega,
    show L+rest.sum-1=(L-1)+rest.sum by omega,pow_add (-1:ℂ) (L+1) (rest.sum+rest.card),
    pow_add Complex.I (L-1) rest.sum,special_phase_power L hL,special_sign_power L hL,one_mul,one_mul]
  exact sign_times_I rest hrest

noncomputable def addArc {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ)
    (a b : ι) : Matrix ι ι ℂ :=
  fun i j => if i=b ∧ j=a then 1 else M i j

/-- The selected permutation sum is exactly the coefficient of a directed
    artificial entry at (b,a), when that original entry is zero. -/
theorem det_arc_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a b : ι) (hzero : M b a=0) :
    (addArc M a b).det-M.det =
      ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b), signedTerm (addArc M a b) σ := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',←Finset.sum_sub_distrib,Finset.sum_filter]
  change ∑ σ : Perm ι, (signedTerm (addArc M a b) σ-signedTerm M σ) =
    ∑ σ : Perm ι, if σ a=b then signedTerm (addArc M a b) σ else 0
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ a=b
  · have hp : (∏ i, M (σ i) i)=0 := Finset.prod_eq_zero (Finset.mem_univ a) (by rw [h,hzero])
    have hh : signedTerm M σ=0 := by rw [signedTerm,hp,mul_zero]
    rw [if_pos h,hh,sub_zero]
  · have he : signedTerm (addArc M a b) σ=signedTerm M σ := by
      unfold signedTerm
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hn : ¬ (σ i=b ∧ i=a) := by
        rintro ⟨h₁,rfl⟩; exact h h₁
      simp only [addArc,if_neg hn]
    rw [if_neg h,he,sub_self]

theorem weighted_interface_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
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
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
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
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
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
      rw [hnorm,hzero σ hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      have he : ∑ σ ∈ S, signedTerm N σ = ∑ σ ∈ S, (w σ:ℂ) :=
        Finset.sum_congr rfl hzero
      rw [he,← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm


end Astra2.BenzenoidOneInterior.WeightedDet
end

section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

/-- At zero phase every contributing artificial-arc permutation term has
    positive sign. The entire actual coefficient is nonnegative real. -/
theorem weighted_interface_zero_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    0 ≤ ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ := by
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
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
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
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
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
  change 0 ≤ ∑ σ ∈ S, signedTerm N σ
  have he : ∑ σ ∈ S, signedTerm N σ = (∑ σ ∈ S,w σ : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun σ hσ=>hzero σ hσ
  rw [he]
  exact_mod_cast Finset.sum_nonneg (fun σ _=>hw σ)


end Astra2.BenzenoidOneInterior.WeightedDet
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv

lemma sector_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := sector_all_cycle_parity hB huniq p i (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

theorem sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ := by
  exact WeightedDet.weighted_determinant_bound _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>sector_cycleType_any_embedding hB huniq p i f σ hσ)

theorem sector_artificial_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (σ : Perm ι) (hσ : σ u=v)
    (hedge : ∀ x,σ x≠x → x≠u → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq=>sector_all_cycle_parity hB huniq p i q hq) f (a,b,s) ho u v huv
    ((primal_adj _ _ _).mpr hu) ((primal_adj _ _ _).mpr hv).symm σ hσ
    (fun x hx hxu=>(primal_adj _ _ _).mpr (hedge x hx hxu))

theorem sector_directed_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    let M := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    ‖(WeightedDet.addArc M u v).det-M.det‖≤‖(WeightedDet.addArc N u v).det-N.det‖ := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v,WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_norm_bound _ _ _ _ _ huv ha
      (fun x y _=>phaseZ_norm θ (f x) (f y))
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]

theorem sector_directed_zero_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) :
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    0≤(WeightedDet.addArc N u v).det-N.det := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ huv ha
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix

/-- The diagonal cofactor invariant is exactly the determinant with its one
    terminal retained but its diagonal set to zero. -/
theorem one_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (k : Fin 2) :
    (Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1 => k))
      (C.submatrix (fun _ : Fin 1 => k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det =
      D.det * (-C*D⁻¹*B) k k := by
  rw [det_sector_schur _ _ _ _ hD,Matrix.det_fin_one]
  congr 1
  simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.neg_apply,Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- The determinant with both terminal diagonals zero is the two-terminal
    Schur minor, multiplied by the physical internal determinant. -/
theorem two_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      D.det * (-C*D⁻¹*B).det := by
  rw [det_sector_schur _ _ _ _ hD,zero_sub,Matrix.neg_mul,Matrix.neg_mul]

/-- A directed unit arc from terminal zero to one modifies precisely entry
    (1,0) of the terminal block, not any physical edge or diagonal. -/
lemma directed_arc_block {ι : Type*} [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) :
    WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1) =
      Matrix.fromBlocks D B C (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · fin_cases i <;> fin_cases j <;> simp [WeightedDet.addArc]

/-- Exact modulus of the interface coefficient, via a genuine directed
    determinant perturbation (not a two-terminal path count surrogate). -/
theorem interface_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ =
      ‖D.det‖*‖(-C*D⁻¹*B) 0 1‖ := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h,norm_mul,norm_neg]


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

/-- Each of the four ordinary physical determinant norms and the genuine
    directed arc coefficient norm is exactly its scalar sector invariant.
    Thus their separate bounds give the five comparisons used by gluing. -/
theorem invariant_comparison_from_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' : Matrix ι ι ℂ) (B B' : Matrix ι (Fin 2) ℂ) (C C' : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (hD' : IsUnit D') (hpos : 0≤D.det) (hpos' : 0≤D'.det)
    (hS : (-C*D⁻¹*B).PosSemidef) (hS' : (-C'*D'⁻¹*B').PosSemidef)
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
    (dataOf D.det.re (-C*D⁻¹*B)).InvariantsLE (dataOf D'.det.re (-C'*D'⁻¹*B')) := by
  rw [complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h0
  have h1' (k : Fin 2) := h1 k
  have hone (k : Fin 2) : D.det.re*((-C*D⁻¹*B) k k).re ≤
      D'.det.re*((-C'*D'⁻¹*B') k k).re := by
    have hh := h1' k
    rw [one_terminal_det _ _ _ hD,one_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (hS.diag_nonneg (i:=k)),
      complex_norm_eq_re_of_nonneg _ (hS'.diag_nonneg (i:=k))] at hh
    exact hh
  have htwo : D.det.re*(((-C*D⁻¹*B) 0 0).re*((-C*D⁻¹*B) 1 1).re-‖(-C*D⁻¹*B) 0 1‖^2) ≤
      D'.det.re*(((-C'*D'⁻¹*B') 0 0).re*((-C'*D'⁻¹*B') 1 1).re-‖(-C'*D'⁻¹*B') 0 1‖^2) := by
    rw [two_terminal_det _ _ _ hD,two_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ hS.det_nonneg,
      complex_norm_eq_re_of_nonneg _ hS'.det_nonneg,psd_two_det_re _ hS,psd_two_det_re _ hS'] at h2
    exact h2
  rw [interface_det_norm _ _ _ hD,interface_det_norm _ _ _ hD',
    complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h3
  exact ⟨h0,hone 0,hone 1,htwo,h3⟩


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

theorem interface_det_signed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -(D.det * (-C*D⁻¹*B) 0 1) := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h]
  ring



end Astra2.BenzenoidOneInterior
end

end ClusterBaseD
