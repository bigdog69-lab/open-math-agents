import Mathlib

/-! A hull preserves coincident traces on an open convex set. -/
open Set Filter Topology
noncomputable section
namespace NeuralPoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Small positive interpolations from w toward x stay in any given open
neighborhood of w. -/
theorem near_line {P : Set E} (op : IsOpen P) {w : E} (hw : w ∈ P) (x : E) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (1-t) • w + t • x ∈ P := by
  let f : ℝ → E := fun t => (1-t) • w + t • x
  have cf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 w) := by
    have h := cf.continuousAt (x:=0)
    simpa [f] using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) h.tendsto)
  exact ht.eventually (op.eventually_mem hw)

theorem two_near {P Q : Set E} (op : IsOpen P) (oq : IsOpen Q)
    {w v : E} (hw : w ∈ P) (hv : v ∈ Q) (x y : E) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t) • w + t • x ∈ P ∧ (1-t) • v + t • y ∈ Q := by
  have hlo : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hhi : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (hlo.and (hhi.and ((near_line op hw x).and (near_line oq hv y)))).exists

/-- A relatively closed trace at potential boundary points of P intersected
with the joint convex hull. -/
theorem hull_point {B C P : Set E} (ob : IsOpen B) (oc : IsOpen C) (op : IsOpen P)
    (cb : Convex ℝ B) (cc : Convex ℝ C) (cp : Convex ℝ P)
    (same : B ∩ P = C ∩ P) (hn : (B ∩ P).Nonempty) {w : E}
    (hw : w ∈ convexHull ℝ (B ∪ C) ∩ P) (hc : w ∈ closure (B ∩ P)) :
    w ∈ B ∩ P := by
  have nb : B.Nonempty := hn.mono inter_subset_left
  have nc : C.Nonempty := (show (C ∩ P).Nonempty by rwa [← same]).mono inter_subset_left
  have wb := closure_mono (inter_subset_left (s:=B) (t:=P)) hc
  rw [same] at hc
  have wc := closure_mono (inter_subset_left (s:=C) (t:=P)) hc
  obtain ⟨wh,wp⟩ := hw
  rw [cb.convexHull_union cc nb nc,mem_convexJoin] at wh
  obtain ⟨x,xb,y,yc,a,b,ha,hb,hs,hw⟩ := wh
  obtain ⟨t,ht,h1,hx,hy⟩ := two_near op op wp wp x y
  have ub : (1-t) • w + t • x ∈ B ∩ P := by
    refine ⟨interior_subset (cb.openSegment_closure_interior_subset_interior (y:=x) wb ?_ ?_),hx⟩
    · rwa [ob.interior_eq]
    exact ⟨1-t,t,sub_pos.mpr h1,ht,by ring,rfl⟩
  have uc : (1-t) • w + t • y ∈ B ∩ P := by
    rw [same]
    refine ⟨interior_subset (cc.openSegment_closure_interior_subset_interior (y:=y) wc ?_ ?_),hy⟩
    · rwa [oc.interior_eq]
    exact ⟨1-t,t,sub_pos.mpr h1,ht,by ring,rfl⟩
  have h := (cb.inter cp) ub uc ha hb hs
  have he : a • ((1-t) • w + t • x) + b • ((1-t) • w + t • y) = w := by
    calc
      _ = (a+b) • ((1-t) • w) + t • (a • x + b • y) := by module
      _ = w := by rw [hs,hw,one_smul]; module
  exact he ▸ h


/-- Taking the convex hull of two open convex sets with the same nonempty
intersection with P does not enlarge their common intersection with P. -/
theorem hull_trace {B C P : Set E} (ob : IsOpen B) (oc : IsOpen C) (op : IsOpen P)
    (cb : Convex ℝ B) (cc : Convex ℝ C) (cp : Convex ℝ P)
    (same : B ∩ P = C ∩ P) (hn : (B ∩ P).Nonempty) :
    convexHull ℝ (B ∪ C) ∩ P = B ∩ P := by
  let A := B ∩ P
  let Y := convexHull ℝ (B ∪ C) ∩ P
  have hca : A ⊆ Y := fun _ h => ⟨subset_convexHull ℝ _ (Or.inl h.1),h.2⟩
  refine le_antisymm ?_ hca
  intro y hy
  by_contra h
  have near : ∀ w ∈ Y, w ∈ closure A → w ∈ A :=
    fun _ hw => hull_point ob oc op cb cc cp same hn hw
  have cover : Y ⊆ A ∪ (closure A)ᶜ := by
    intro w hw
    by_cases nw : w ∈ closure A
    · exact Or.inl (near w hw nw)
    exact Or.inr nw
  have conn : IsPreconnected Y := ((convex_convexHull ℝ _).inter cp).isPreconnected
  obtain ⟨x,hx⟩ := hn
  obtain ⟨p,_,ha,hnc⟩ := conn A (closure A)ᶜ (ob.inter op) isClosed_closure.isOpen_compl
    cover ⟨x,hca hx,hx⟩ ⟨y,hy,fun hyc => h (near y hy hyc)⟩
  exact hnc (subset_closure ha)

end NeuralPoly
end
