import CixProof.Oct
import CixProof.Square
import CixProof.Span

/-! # Maximum degree five still precludes the CIX pattern -/
namespace Conduct
open SimpleGraph Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B : Mat V} {i a b c d e : V}

theorem LocalPattern.negative (h : LocalPattern G B) (cap : ∀ x, G.degree x ≤ 5)
    (ic : G.Adj i c) (ca : G.Adj c a) (cd : G.Adj c d)
    (ad : a ≠ d) (nad : ¬ G.Adj a d) (neg : B c i < 0)
    (star : ∀ x, G.Adj c x → (G.Adj i x ↔ x=a ∨ x=d)) :
    (∃ z, G.Adj c z ∧ z ≠ i ∧ G.Adj a z ∧ G.Adj d z) ∧
    ∀ z, G.Adj c z → (G.Adj a z ↔ G.Adj d z) := by
  have kernel (x : V) (hx : x ∈ G.neighborFinset c) :
      ∑ y ∈ G.neighborFinset c, (if G.Adj x y then B y c else 0) = -B c c :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm];exact h.balance ((G.mem_neighborFinset _ _).mp hx))
  have sym : B i c = B c i := congrFun (congrFun h.symm.eq c) i
  have r := negative_corner (h.total c) (by rw [card_neighborFinset_eq_degree];exact cap c)
    (fun x hx => h.edge x c ((G.mem_neighborFinset _ _).mp hx).symm) kernel
    ((G.mem_neighborFinset _ _).mpr ic.symm) ((G.mem_neighborFinset _ _).mpr ca)
    ((G.mem_neighborFinset _ _).mpr cd) ad nad (by rwa [sym])
    (fun x hx => star x ((G.mem_neighborFinset _ _).mp hx))
  simpa only [mem_neighborFinset] using r

theorem Square.force (s : Square G (G.neighborFinset i) a b c d e)
    (h : LocalPattern G B) (cap : ∀ x, G.degree x ≤ 5)
    (nc : B c i < 0) (nd : B d i < 0) :
    ∃ z, Oct G i z a d b c := by
  have all (x : V) : G.Adj i x ↔ x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e := by
    rw [← mem_neighborFinset,s.shape]
    simp only [mem_insert,mem_singleton]
  have ia := (all a).mpr (by tauto)
  have ib := (all b).mpr (by tauto)
  have ic := (all c).mpr (by tauto)
  have id := (all d).mpr (by tauto)
  have cs (x : V) (cx : G.Adj c x) : G.Adj i x ↔ x=a ∨ x=d := by
    refine ⟨fun ix => ?_,fun hx => ?_⟩
    · rcases (all x).mp ix with rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact (s.nbc cx.symm).elim
      · exact (cx.ne rfl).elim
      · exact Or.inr rfl
      exact (s.nce cx).elim
    · rcases hx with rfl|rfl <;> assumption
  have ds (x : V) (dx : G.Adj d x) : G.Adj i x ↔ x=b ∨ x=c := by
    refine ⟨fun ix => ?_,fun hx => ?_⟩
    · rcases (all x).mp ix with rfl|rfl|rfl|rfl|rfl
      · exact (s.nad dx.symm).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (dx.ne rfl).elim
      exact (s.nde dx).elim
    · rcases hx with rfl|rfl <;> assumption
  obtain ⟨⟨z,cz,zi,az,dz⟩,_⟩ := h.negative cap ic s.ac.symm s.cd s.ad s.nad nc cs
  have bz := ((h.negative cap id s.bd.symm s.cd.symm s.bc s.nbc nd ds).2 z dz).mpr cz
  have niz : ¬G.Adj i z := by
    intro iz
    rcases (cs z cz).mp iz with rfl|rfl
    · exact az.ne rfl
    exact dz.ne rfl
  exact ⟨z,zi.symm,s.ad,s.bc,niz,s.nad,s.nbc,ia,id,ib,ic,
    az.symm,dz.symm,bz.symm,cz.symm,s.ab,s.ac,s.bd.symm,s.cd.symm⟩

/-- The fourth starred case cannot occur at maximum degree five. -/
theorem no_CIX_of_degree_le_five (cap : ∀ x, G.degree x ≤ 5) : ¬ CIX0 G := by
  intro e
  obtain ⟨B,h,i,j,ij,ii,jj⟩ := e.data
  obtain ⟨y,iy,jy⟩ := h.triangle ij jj
  have mem (x : V) := G.mem_neighborFinset i x
  have ker (x : V) (hx : x ∈ G.neighborFinset i) :
      ∑ y ∈ G.neighborFinset i, (if G.Adj x y then B y i else 0) = 0 := by
    have eq := h.balance ((mem x).mp hx)
    rwa [ii,zero_add] at eq
  obtain ⟨a,b,c,d,t,s,hc,hd⟩ := small_kernel (h.total i)
    (fun x hx => h.edge x i ((mem x).mp hx).symm) ker
    ⟨j,(mem _).mpr ij,y,(mem _).mpr iy,jy⟩ (by rw [card_neighborFinset_eq_degree]; exact cap i)
  obtain ⟨z,o⟩ := s.force h cap hc hd
  have inside (x : V) (ix : G.Adj i x) : x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=t := by
    simpa only [mem_insert,mem_singleton] using (show x ∈ ({a,b,c,d,t} : Finset V)
      from s.shape ▸ (mem x).mpr ix)
  apply jj
  rcases inside j ij with rfl|rfl|rfl|rfl|rfl
  · exact o.axis.zero h cap
  · exact o.turn.axis.zero h cap
  · exact o.turn.axis.flip.zero h cap
  · exact o.axis.flip.zero h cap
  exfalso
  rcases inside y iy with rfl|rfl|rfl|rfl|rfl
  · exact s.nae jy.symm
  · exact s.nbe jy.symm
  · exact s.nce jy.symm
  · exact s.nde jy.symm
  exact jy.ne rfl

theorem CIX0.six (h : CIX0 G) : ∃ v, 6 ≤ G.degree v := by
  by_contra! small
  exact no_CIX_of_degree_le_five (fun v => by have := small v;omega) h

end Conduct
