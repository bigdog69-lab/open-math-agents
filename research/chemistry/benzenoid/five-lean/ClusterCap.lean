import OrbitSteps

/- Groups of full vertices of a benzenoid.
   @bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
   Fullness means that all three incident hexagons occur. A step
   keeps two of these hexagons and changes the third. -/

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

namespace FiveCenter

def FullLink (H : Finset Cell) (x y : Vertex) : Prop :=
  cellsOf x ⊆ H ∧ cellsOf y ⊆ H ∧ lace x y

/-- From any full vertex, including the starting vertex itself, at
most five vertices are reachable by steps between full vertices. -/
def SmallGroups (H : Finset Cell) : Prop :=
  ∀ x : Vertex, cellsOf x ⊆ H → ∃ S : Finset Vertex, S.card ≤ 5 ∧
    ∀ y, Relation.ReflTransGen (FullLink H) x y → y ∈ S

set_option maxHeartbeats 1300000 in
theorem closed_of_small {H : Finset Cell} (hc : SmallGroups H) : extensionsClosed H := by
  classical
  intro u v w z p hu hv hw hz hp huw hvz huz uv vw wz hpn hpe
  obtain ⟨S,hS,hmem⟩ := hc u hu
  let R := Relation.ReflTransGen (FullLink H) u
  have ru : R u := .refl
  have rv : R v := Relation.ReflTransGen.tail ru ⟨hu,hv,uv⟩
  have rw' : R w := Relation.ReflTransGen.tail rv ⟨hv,hw,vw⟩
  have rz : R z := Relation.ReflTransGen.tail rw' ⟨hw,hz,wz⟩
  have rp : R p := by
    rcases hpe with h|h|h|h
    · exact Relation.ReflTransGen.tail ru ⟨hu,hp,h⟩
    · exact Relation.ReflTransGen.tail rv ⟨hv,hp,h⟩
    · exact Relation.ReflTransGen.tail rw' ⟨hw,hp,h⟩
    · exact Relation.ReflTransGen.tail rz ⟨hz,hp,h⟩
  let C : Finset Vertex := {u,v,w,z,p}
  have inside : ∀ x ∈ C, cellsOf x ⊆ H ∧ R x := by
    intro x hx
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨hu,ru⟩
    · exact ⟨hv,rv⟩
    · exact ⟨hw,rw'⟩
    · exact ⟨hz,rz⟩
    · exact ⟨hp,rp⟩
  have sub : C ⊆ S := fun x hx => hmem x (inside x hx).2
  have card : C.card = 5 := by
    have hp4 : p ≠ u ∧ p ≠ v ∧ p ≠ w ∧ p ≠ z := by simpa using hpn
    obtain ⟨pu,pv,pw,pz⟩ := hp4
    simp [C,Finset.card_insert_of_notMem,uv.1,vw.1,wz.1,huw,huz,hvz,
      Ne.symm pu,Ne.symm pv,Ne.symm pw,Ne.symm pz]
  have eq : C = S := Finset.eq_of_subset_of_card_le sub (card.symm ▸ hS)
  change closedFullCluster H C
  refine ⟨fun x hx => (inside x hx).1, ?_⟩
  intro x hx y hy hyc
  by_contra hlarge
  have hne : x ≠ y := by rintro rfl; exact hyc hx
  have hle := actual_distinct_cells_inter_le_two x y hne
  have link : FullLink H x y := ⟨(inside x hx).1,hy,hne,by omega⟩
  have mem : y ∈ S := hmem y (Relation.ReflTransGen.tail (inside x hx).2 link)
  exact hyc (eq.symm ▸ mem)

end FiveCenter
#print axioms FiveCenter.closed_of_small
