import Sunflower
import HullTrace

/-! A closed planar obstruction via two overlapping convex unions. -/
noncomputable section
namespace NeuralPoly
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A B C D G T : Set E}


/-- A convex union with one closed member forces the directions from an
exclusive point of the other member into its own direction space. -/
theorem span_union (ha : IsClosed A) (h : Convex ℝ (A ∪ B)) {b a : E}
    (hb : b ∈ B) (hba : b ∉ A) (xa : a ∈ A) : a - b ∈ vectorSpan ℝ B := by
  obtain ⟨t,ht,h1,hm,_⟩ := two_near ha.isOpen_compl ha.isOpen_compl hba hba a a
  have hu := h (Or.inr hb) (Or.inl xa) (sub_nonneg.mpr h1.le) ht.le (by ring)
  have hp : (1-t) • b + t • a ∈ B := hu.resolve_left hm
  have hv : ((1-t) • b + t • a) - b ∈ vectorSpan ℝ B := vsub_mem_vectorSpan ℝ hp hb
  apply ((vectorSpan ℝ B).smul_mem_iff ht.ne').mp
  rwa [show t • (a-b) = ((1-t) • b + t • a) - b by module]

theorem span_triple {x y g b : E} (hx : x - b ∈ vectorSpan ℝ B)
    (hg : g - b ∈ vectorSpan ℝ B) (hy : y - b ∈ vectorSpan ℝ B) :
    vectorSpan ℝ ({x,g,y} : Set E) ≤ vectorSpan ℝ B := by
  have hh : ∀ u ∈ ({x,g,y} : Set E), u - b ∈ vectorSpan ℝ B := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro u (rfl|rfl|rfl) <;> assumption
  rw [vectorSpan_def,Submodule.span_le]
  rintro _ ⟨u,hu,v,hv,rfl⟩
  change u - v ∈ vectorSpan ℝ B
  rw [← sub_sub_sub_cancel_right u v b]
  exact Submodule.sub_mem _ (hh _ hu) (hh _ hv)


/-- The two extensions supply two independent directions whenever the
transversal misses the core. -/
theorem spine_interior {d : ℕ} {A B C G T : Set (Space d)}
    (hd : d ≤ 2) (ha : IsClosed A) (hc : IsClosed C)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C) (ct : Convex ℝ T)
    (cab : Convex ℝ (A ∪ B)) (ccb : Convex ℝ (C ∪ B))
    (ab : A ∩ B = G) (ac : A ∩ C = G) (bc : B ∩ C = G)
    (miss : Disjoint G T) {b x y g : Space d}
    (hb : b ∈ B) (nb : b ∉ G) (xa : x ∈ A) (xt : x ∈ T) (yc : y ∈ C)
    (yt : y ∈ T) (gg : g ∈ G) : (interior B).Nonempty := by
  have ga : g ∈ A ∩ B := ab.symm ▸ gg
  have gc : g ∈ B ∩ C := bc.symm ▸ gg
  have hx := span_union ha cab hb (fun ba => nb (ab ▸ ⟨ba,hb⟩)) xa
  have hy := span_union hc ccb hb (fun bc' => nb (bc ▸ ⟨hb,bc'⟩)) yc
  have hg : g - b ∈ vectorSpan ℝ B := vsub_mem_vectorSpan ℝ ga.2 hb
  by_contra hn
  rw [cb.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨b,hb⟩] at hn
  have lt := Submodule.finrank_lt hn
  simp only [Space,finrank_euclideanSpace_fin] at lt
  have hl : Collinear ℝ ({x,g,y} : Set (Space d)) := by
    rw [collinear_iff_finrank_le_one]
    exact Nat.lt_succ_iff.mp ((Submodule.finrank_mono (span_triple hx hg hy)).trans_lt
      (lt.trans_le hd))
  rcases hl.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact disjoint_left.mp miss gg (ct.segment_subset xt yt h.mem_segment)
  · have hg' : y ∈ A ∩ C := ⟨ca.segment_subset ga.1 xa h.mem_segment,yc⟩
    exact disjoint_left.mp miss (ac ▸ hg') yt
  · have hg' : x ∈ A ∩ C := ⟨xa,cc.segment_subset yc gc.2 h.mem_segment⟩
    exact disjoint_left.mp miss (ac ▸ hg') xt


theorem from_interior (ca : Convex ℝ A) (na : (interior A).Nonempty) :
    A ⊆ closure (interior A) := by
  rw [ca.closure_interior_eq_closure_of_nonempty_interior na]
  exact subset_closure

/-- If neither closed piece of a full dimensional convex union contains
the other, its interior crosses their intersection. -/
theorem crossing_interior (ha : IsClosed A) (hb : IsClosed B)
    (cab : Convex ℝ (A ∪ B)) (ib : (interior B).Nonempty)
    {x b : E} (xa : x ∈ A) (xb : x ∉ B) (bb : b ∈ B) (ba : b ∉ A) :
    (interior A).Nonempty ∧ ∃ u ∈ A ∩ B, u ∈ interior (A ∪ B) := by
  have hd := from_interior cab (ib.mono (interior_mono subset_union_right))
  obtain ⟨a',nb,a'u⟩ := mem_closure_iff.mp (hd (Or.inl xa)) _ hb.isOpen_compl xb
  obtain ⟨b',na,b'u⟩ := mem_closure_iff.mp (hd (Or.inr bb)) _ ha.isOpen_compl ba
  constructor
  · have sub : interior (A ∪ B) ∩ Bᶜ ⊆ A :=
      fun _ h => (interior_subset h.1).resolve_right h.2
    exact ⟨a',interior_maximal sub (isOpen_interior.inter hb.isOpen_compl) ⟨a'u,nb⟩⟩
  by_contra! bad
  have hcov : interior (A ∪ B) ⊆ Aᶜ ∪ Bᶜ := by
    intro u hu
    by_cases h : u ∈ A
    · exact Or.inr (fun ub => bad u ⟨h,ub⟩ hu)
    exact Or.inl h
  obtain ⟨w,hw,hwa,hwb⟩ := cab.interior.isPreconnected _ _
    ha.isOpen_compl hb.isOpen_compl hcov ⟨b',b'u,na⟩ ⟨a',a'u,nb⟩
  exact hwb ((interior_subset hw).resolve_left hwa)


/-- Overlapping convex unions force the core to have interior. This step
works in arbitrary normed spaces once B has interior. -/
theorem double_crossing (ha : IsClosed A) (hb : IsClosed B) (hc : IsClosed C)
    (ca : Convex ℝ A) (cb : Convex ℝ B)
    (cab : Convex ℝ (A ∪ B)) (ccb : Convex ℝ (C ∪ B)) (ib : (interior B).Nonempty)
    (ab : A ∩ B = G) (ac : A ∩ C = G) (bc : B ∩ C = G)
    {b x y : E} (bb : b ∈ B) (nb : b ∉ G) (xa : x ∈ A) (nx : x ∉ G)
    (yc : y ∈ C) (ny : y ∉ G) : (interior G).Nonempty := by
  obtain ⟨ia,u,hu,iu⟩ := crossing_interior ha hb cab ib xa
    (fun xb => nx (ab ▸ ⟨xa,xb⟩)) bb (fun ba => nb (ab ▸ ⟨ba,bb⟩))
  obtain ⟨_,v,hv,iv⟩ := crossing_interior hc hb ccb ib yc
    (fun yb => ny (bc ▸ ⟨yb,yc⟩)) bb (fun bc' => nb (bc ▸ ⟨bb,bc'⟩))
  have vg : v ∈ G := bc ▸ ⟨hv.2,hv.1⟩
  have vab : v ∈ A ∩ B := ab.symm ▸ vg
  let p := (1/2:ℝ) • u + (1/2:ℝ) • v
  have hp : p ∈ openSegment ℝ u v := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have pab := cab.openSegment_interior_self_subset_interior iu (Or.inr hv.2) hp
  have pcb := ccb.openSegment_self_interior_subset_interior (Or.inr hu.2) iv hp
  have sub : (A ∪ B) ∩ (C ∪ B) ⊆ B := by
    rintro w ⟨wa|wb,wc|wb⟩
    · have wg : w ∈ G := ac ▸ ⟨wa,wc⟩
      exact (show w ∈ A ∩ B from ab.symm ▸ wg).2
    all_goals exact wb
  have pb : p ∈ interior B := interior_mono sub (by rw [interior_inter]; exact ⟨pab,pcb⟩)
  have pa : p ∈ A ∩ B := (ca.inter cb).openSegment_subset hu vab hp
  obtain ⟨w,wb,wa⟩ := mem_closure_iff.mp (from_interior ca ia pa.1) _ isOpen_interior pb
  rw [← ab,interior_inter]
  exact ⟨w,wa,wb⟩


/-- A closed sunflower with a full dimensional core and a disjoint
transversal meeting all three petals cannot live in the plane. -/
theorem closed_sunflower {d : ℕ} {A C D G T : Set (Space d)}
    (ha : IsClosed A) (hc : IsClosed C)
    (ca : Convex ℝ A) (cc : Convex ℝ C) (cd : Convex ℝ D) (ct : Convex ℝ T)
    (ac : A ∩ C = G) (ad : A ∩ D = G) (cdc : C ∩ D = G)
    (ig : (interior G).Nonempty) (miss : Disjoint G T)
    {x y z : Space d} (xa : x ∈ A) (xt : x ∈ T) (yc : y ∈ C)
    (yt : y ∈ T) (zd : z ∈ D) (zt : z ∈ T) : 3 ≤ d := by
  let K := convexHull ℝ ({x,y,z} : Set (Space d))
  have sub : K ⊆ T := convexHull_min (s:=({x,y,z} : Set (Space d)))
    (insert_subset_iff.mpr ⟨xt,insert_subset_iff.mpr ⟨yt,singleton_subset_iff.mpr zt⟩⟩) ct
  have hk : IsCompact K :=
    (show ({x,y,z} : Set (Space d)).Finite by simp).isCompact_convexHull ℝ
  have cg : Convex ℝ G := ac ▸ ca.inter cc
  have hg : IsClosed G := ac ▸ ha.inter hc
  obtain ⟨f,r,s,lo,rs,hi⟩ := geometric_hahn_banach_closed_compact cg hg
    (convex_convexHull ℝ _) hk (miss.mono_right sub)
  have ga : G ⊆ A := ac ▸ (inter_subset_left (s:=A) (t:=C))
  have gc : G ⊆ C := ac ▸ (inter_subset_right (s:=A) (t:=C))
  have gd : G ⊆ D := ad ▸ (inter_subset_right (s:=A) (t:=D))
  refine sunflower_level isOpen_interior isOpen_interior isOpen_interior
    ca.interior cc.interior cd.interior ?_ ?_ ?_ ig f r
    (fun w hw => (lo _ (interior_subset hw)).le)
    ⟨x,from_interior ca (ig.mono (interior_mono ga)) xa,rs.trans (hi x ?_)⟩
    ⟨y,from_interior cc (ig.mono (interior_mono gc)) yc,rs.trans (hi y ?_)⟩
    ⟨z,from_interior cd (ig.mono (interior_mono gd)) zd,rs.trans (hi z ?_)⟩
  · rw [← interior_inter,ac]
  · rw [← interior_inter,ad]
  · rw [← interior_inter,cdc]
  all_goals exact subset_convexHull ℝ _ (by simp)

/-- A closed-set obstruction in the presence of two convex unions. -/
theorem two_unions {d : ℕ} {A B C D G T : Set (Space d)}
    (ha : IsClosed A) (hb : IsClosed B) (hc : IsClosed C)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (cd : Convex ℝ D) (ct : Convex ℝ T)
    (cab : Convex ℝ (A ∪ B)) (ccb : Convex ℝ (C ∪ B))
    (ab : A ∩ B = G) (ac : A ∩ C = G) (bc : B ∩ C = G)
    (ad : A ∩ D = G) (cdc : C ∩ D = G)
    (ng : G.Nonempty) (miss : Disjoint G T) (spine : (B \ G).Nonempty)
    (h1 : (A ∩ T).Nonempty) (h2 : (C ∩ T).Nonempty) (h3 : (D ∩ T).Nonempty) :
    3 ≤ d := by
  by_cases hd : d ≤ 2
  · obtain ⟨g,gg⟩ := ng
    obtain ⟨b,bb,bg⟩ := spine
    obtain ⟨x,xa,xt⟩ := h1
    obtain ⟨y,yc,yt⟩ := h2
    obtain ⟨z,zd,zt⟩ := h3
    have ib := spine_interior hd ha hc ca cb cc ct cab ccb ab ac bc miss bb bg xa xt yc yt gg
    have ig := double_crossing ha hb hc ca cb cab ccb ib ab ac bc bb bg xa
      (fun h => disjoint_left.mp miss h xt) yc (fun h => disjoint_left.mp miss h yt)
    exact closed_sunflower ha hc ca cc cd ct ac ad cdc ig miss xa xt yc yt zd zt
  omega

end NeuralPoly
end
