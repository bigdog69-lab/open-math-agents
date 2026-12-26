import CixProof.Distinct
namespace Conduct
open SimpleGraph Finset
variable {V : Type}

/-- The opposite pairs are x,y and a,b and c,d. -/
structure Oct (G : SimpleGraph V) (x y a b c d : V) : Prop where
  xy : x ≠ y
  ab : a ≠ b
  cd : c ≠ d
  nxy : ¬ G.Adj x y
  nab : ¬ G.Adj a b
  ncd : ¬ G.Adj c d
  xa : G.Adj x a
  xb : G.Adj x b
  xc : G.Adj x c
  xd : G.Adj x d
  ya : G.Adj y a
  yb : G.Adj y b
  yc : G.Adj y c
  yd : G.Adj y d
  ac : G.Adj a c
  ad : G.Adj a d
  bc : G.Adj b c
  bd : G.Adj b d

namespace Oct
variable {G : SimpleGraph V} {x y a b c d z : V}
variable (o : Oct G x y a b c d)
include o

theorem flip : Oct G y x a b c d :=
  ⟨o.xy.symm,o.ab,o.cd,fun h => o.nxy h.symm,o.nab,o.ncd,
    o.ya,o.yb,o.yc,o.yd,o.xa,o.xb,o.xc,o.xd,o.ac,o.ad,o.bc,o.bd⟩

theorem axis : Oct G a b x y c d :=
  ⟨o.ab,o.xy,o.cd,o.nab,o.nxy,o.ncd,o.xa.symm,o.ya.symm,o.ac,o.ad,
    o.xb.symm,o.yb.symm,o.bc,o.bd,o.xc,o.xd,o.yc,o.yd⟩

theorem turn : Oct G x y c d a b :=
  ⟨o.xy,o.cd,o.ab,o.nxy,o.ncd,o.nab,o.xc,o.xd,o.xa,o.xb,o.yc,o.yd,o.ya,o.yb,
    o.ac.symm,o.bc.symm,o.ad.symm,o.bd.symm⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {B : Mat V}
variable (h : LocalPattern G B) (cap : ∀ u, G.degree u ≤ 5)

theorem sub : ({a,b,c,d} : Finset V) ⊆ G.neighborFinset x := by
  intro i hi
  rw [mem_neighborFinset]
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact o.xa
  · exact o.xb
  · exact o.xc
  exact o.xd

include h cap

theorem spare : ∃ z, z ∉ ({a,b,c,d} : Finset V) ∧
    G.neighborFinset x = insert z {a,b,c,d} ∧ z ∉ G.neighborFinset y :=
  h.private_neighbour cap o.xy (by simp [o.ab,o.cd,o.ac.ne,o.ad.ne,o.bc.ne,o.bd.ne])
    o.sub o.flip.sub

theorem no_common_extra (nz : z ∉ ({x,y,c,d} : Finset V))
    (az : G.Adj a z) (bz : G.Adj b z) : False := by
  obtain ⟨u,_,hu,nu⟩ := o.axis.spare h cap
  have hz := (G.mem_neighborFinset _ _).mpr az
  rw [hu] at hz
  have e := (mem_insert.mp hz).resolve_right nz
  exact nu (e ▸ (G.mem_neighborFinset _ _).mpr bz)

/-- A fifth neighbour cannot be adjacent to any of the four in the
octahedron. The two opposite rows have the same contribution from
the four, so their incidences to the extra neighbour must agree. -/
theorem no_extra_edges (nz : z ∉ ({a,b,c,d} : Finset V))
    (hz : G.neighborFinset x = insert z {a,b,c,d}) : ¬ G.Adj a z ∧ ¬ G.Adj b z := by
  have xz : G.Adj x z := (G.mem_neighborFinset _ _).mp (hz.symm ▸ mem_insert_self _ _)
  have zy : z ≠ y := by rintro rfl; exact o.nxy xz
  have sub' : z ∉ ({x,y,c,d} : Finset V) := by
    simp only [mem_insert,mem_singleton,not_or] at nz ⊢
    exact ⟨xz.ne.symm,zy,nz.2.2⟩
  have ha := h.balance o.xa
  have hb := h.balance o.xb
  rw [hz,sum_insert nz] at ha hb
  have nba : ¬ G.Adj b a := fun e => o.nab e.symm
  simp [o.ab,o.cd,o.ac.ne,o.ad.ne,o.bc.ne,o.bd.ne,o.nab,o.ac,o.ad] at ha
  simp [o.ab,o.cd,o.ac.ne,o.ad.ne,o.bc.ne,o.bd.ne,nba,o.bc,o.bd] at hb
  have ne := h.edge _ _ xz.symm
  by_cases az : G.Adj a z
  · by_cases bz : G.Adj b z
    · exact (o.no_common_extra h cap sub' az bz).elim
    rw [if_pos az] at ha
    rw [if_neg bz] at hb
    exact (ne (by linarith)).elim
  by_cases bz : G.Adj b z
  · rw [if_neg az] at ha
    rw [if_pos bz] at hb
    exact (ne (by linarith)).elim
  exact ⟨az,bz⟩

theorem zero : B x x = 0 := by
  obtain ⟨z,nz,hz,_⟩ := o.spare h cap
  obtain ⟨naz,nbz⟩ := o.no_extra_edges h cap nz hz
  have sw : ({a,b,c,d} : Finset V) = {c,d,a,b} := by ext; simp; tauto
  obtain ⟨ncz,ndz⟩ := o.turn.no_extra_edges h cap (sw ▸ nz) (by rw [hz,sw])
  have xz : G.Adj x z := (G.mem_neighborFinset _ _).mp (hz.symm ▸ mem_insert_self _ _)
  have he := h.balance xz
  suffices h0 : ∑ u ∈ G.neighborFinset x, (if G.Adj z u then B u x else 0) = 0 by
    rwa [h0,add_zero] at he
  apply sum_eq_zero
  intro u hu
  rw [hz] at hu
  simp only [mem_insert,mem_singleton] at hu
  apply if_neg
  intro zu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact zu.ne rfl
  · exact naz zu.symm
  · exact nbz zu.symm
  · exact ncz zu.symm
  exact ndz zu.symm
end Oct
end Conduct
