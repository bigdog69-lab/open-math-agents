import HullTrace

/-!
A separation proof of the Rim rule (Zaid Mohammed, Theorem 1b).
Here I,J,K,L,M,P are the six open convex intersections for the chosen roles.
We use connectedness followed by minimization of a separating functional
on a compact triangle. There are no hypotheses on the ambient dimension.

Reference for the rule and its applications to FiveFac681 and SixFac1562:
https://github.com/NotItsMe/rim-rule-lean/tree/05b1ac271e2b7190f6aa6fdfbd7fddc6b89c6156
-/

noncomputable section
namespace NeuralPoly
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J K L M P T : Set E}

/-- A connected trace cannot meet both disjoint open pieces in its cover. -/
theorem rim_separate (oj : IsOpen J) (ok : IsOpen K)
    (ci : Convex ℝ I) (cm : Convex ℝ M) (cp : Convex ℝ P)
    (h : ∀ u ∈ I, u ∈ M → u ∉ J → u ∈ K)
    (forbid : ∀ u ∈ I, u ∈ J → u ∈ K → u ∈ M → u ∈ P → False)
    {a : E} (ai : a ∈ I) (am : a ∈ M) (ap : a ∈ P) (aj : a ∉ J) :
    Disjoint P (I ∩ J ∩ M) := by
  have cover : I ∩ M ∩ P ⊆ J ∪ K := by
    rintro u ⟨⟨ui,um⟩,_⟩
    exact or_iff_not_imp_left.mpr (h u ui um)
  rw [disjoint_left]
  rintro x xp ⟨⟨xi,xj⟩,xm⟩
  obtain ⟨u,⟨⟨ui,um⟩,up⟩,uj,uk⟩ := ((ci.inter cm).inter cp).isPreconnected _ _
    oj ok cover ⟨x,⟨⟨xi,xm⟩,xp⟩,xj⟩ ⟨a,⟨⟨ai,am⟩,ap⟩,h _ ai am aj⟩
  exact forbid u ui uj uk um up


/-- From a minimizing point in the closure of the overlap, move toward a
witness on the low side. The open segment is forced into the extra region. -/
theorem rim_approach (oi : IsOpen I) (ci : Convex ℝ I)
    (ct : Convex ℝ T) (tm : T ⊆ M)
    (h : ∀ u ∈ I, u ∈ M → u ∉ J → u ∈ K)
    {a r : E} (ai : a ∈ I) (at' : a ∈ T) (ri : r ∈ closure I) (rt : r ∈ T)
    (f : StrongDual ℝ E) (low : f a < f r)
    (minimum : ∀ u ∈ T, u ∈ I → u ∈ J → f r ≤ f u) : r ∈ closure K := by
  have sub : openSegment ℝ r a ⊆ K := by
    intro u hu
    have ui : u ∈ I := interior_subset (ci.openSegment_closure_interior_subset_interior
      ri (show a ∈ interior I by rwa [oi.interior_eq]) hu)
    have ut := ct.openSegment_subset rt at' hu
    refine h u ui (tm ut) fun uj => ?_
    have ge := minimum u ut ui uj
    obtain ⟨s,t,_,ht,hs,rfl⟩ := hu
    simp only [map_add,map_smul,smul_eq_mul] at ge
    nlinarith [mul_lt_mul_of_pos_left low ht,congrArg (· * f r) hs]
  exact closure_mono sub (segment_subset_closure_openSegment (left_mem_segment ..))

/-- Common interior points bring a point in both closures back inside the
two regions, while staying in an open neighborhood M. -/
theorem rim_return (ok : IsOpen K) (ol : IsOpen L) (om : IsOpen M)
    (ck : Convex ℝ K) (cl : Convex ℝ L) (meet : (K ∩ L).Nonempty)
    {r : E} (rk : r ∈ closure K) (rl : r ∈ closure L) (rm : r ∈ M) :
    (K ∩ L ∩ M).Nonempty := by
  obtain ⟨w,wk,wl⟩ := meet
  obtain ⟨t,ht,h1,hm,_⟩ := two_near om om rm rm w w
  have hs : (1-t) • r + t • w ∈ openSegment ℝ r w :=
    ⟨1-t,t,sub_pos.mpr h1,ht,by ring,rfl⟩
  exact ⟨_,⟨interior_subset (ck.openSegment_closure_interior_subset_interior rk
    (show w ∈ interior K by rwa [ok.interior_eq]) hs),
    interior_subset (cl.openSegment_closure_interior_subset_interior rl
    (show w ∈ interior L by rwa [ol.interior_eq]) hs)⟩,hm⟩


/-- The geometric content of Mohammed's Rim rule 1b. We separate P
from the entire overlap, then minimize on a compact portion of its closure.
The two low witnesses force the minimizer into both extra closures. -/
theorem rim_rule (oi : IsOpen I) (oj : IsOpen J) (ok : IsOpen K)
    (ol : IsOpen L) (om : IsOpen M) (op : IsOpen P)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (ck : Convex ℝ K)
    (cl : Convex ℝ L) (cm : Convex ℝ M) (cp : Convex ℝ P)
    (h₁ : ∀ u ∈ I, u ∈ M → u ∉ J → u ∈ K)
    (h₂ : ∀ u ∈ J, u ∈ M → u ∉ I → u ∈ L)
    (meet : (K ∩ L).Nonempty) (miss : Disjoint (K ∩ L) M)
    (left : ∃ a ∈ I, a ∈ M ∧ a ∈ P ∧ a ∉ J)
    (right : (J ∩ M ∩ P).Nonempty) (top : (I ∩ J ∩ M).Nonempty)
    (forbid : ∀ u ∈ I, u ∈ J → u ∈ K → u ∈ M → u ∈ P → False) : False := by
  obtain ⟨a,ai,am,ap,aj⟩ := left
  obtain ⟨b,⟨bj,bm⟩,bp⟩ := right
  obtain ⟨z,⟨zi,zj⟩,zm⟩ := top
  have sep := rim_separate oj ok ci cm cp h₁ forbid ai am ap aj
  obtain ⟨f,s,low,high⟩ := geometric_hahn_banach_open_open cp op
    ((ci.inter cj).inter cm) ((oi.inter oj).inter om) sep
  let T := convexHull ℝ ({a,b,z} : Set E)
  have ct : Convex ℝ T := convex_convexHull _ _
  have ht : IsCompact T :=
    (show ({a,b,z} : Set E).Finite by simp).isCompact_convexHull ℝ
  have tm : T ⊆ M := convexHull_min (s:=({a,b,z} : Set E))
    (insert_subset_iff.mpr ⟨am,insert_subset_iff.mpr ⟨bm,singleton_subset_iff.mpr zm⟩⟩) cm
  have ta : a ∈ T := subset_convexHull ℝ _ (by simp)
  have tb : b ∈ T := subset_convexHull ℝ _ (by simp)
  have tz : z ∈ T := subset_convexHull ℝ _ (by simp)
  let W := I ∩ J ∩ M
  obtain ⟨r,⟨rt,rw⟩,hr⟩ := (ht.inter_right (isClosed_closure (s:=W))).exists_isMinOn
    ⟨z,tz,subset_closure ⟨⟨zi,zj⟩,zm⟩⟩ f.continuous.continuousOn
  have ge : s ≤ f r := closure_minimal (t:={u | s ≤ f u}) (fun u uw => (high u uw).le)
    (isClosed_le continuous_const f.continuous) rw
  have smallest : ∀ u ∈ T, u ∈ I → u ∈ J → f r ≤ f u := fun u ut ui uj =>
    isMinOn_iff.mp hr u ⟨ut,subset_closure ⟨⟨ui,uj⟩,tm ut⟩⟩
  have ri : r ∈ closure I := closure_mono (show W ⊆ I from fun _ h => h.1.1) rw
  have rj : r ∈ closure J := closure_mono (show W ⊆ J from fun _ h => h.1.2) rw
  have rk := rim_approach oi ci ct tm h₁ ai ta ri rt f ((low a ap).trans_le ge) smallest
  have rl := rim_approach oj cj ct tm h₂ bj tb rj rt f ((low b bp).trans_le ge)
    (fun u ut uj ui => smallest u ut ui uj)
  obtain ⟨w,wkl,wm⟩ := rim_return ok ol om ck cl meet rk rl (tm rt)
  exact disjoint_left.mp miss wkl wm

end NeuralPoly
end
