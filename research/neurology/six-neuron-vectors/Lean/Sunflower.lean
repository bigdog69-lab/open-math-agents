import LowerBase

/-! The planar case of the sunflower theorem. The compact set used to locate a
supporting line is the convex hull of four points. The petals may be unbounded. -/

noncomputable section
open Set
namespace NeuralPoly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- An open petal containing x must overlap the petal extending from p
toward y when x is between p and y. The overlap is on the same convex slice. -/
lemma ray_overlap {A B L : Set E} {p x y : E} (oa : IsOpen A) (ob : IsOpen B)
    (cb : Convex ℝ B) (cl : Convex ℝ L)
    (hp : p ∈ closure B) (lp : p ∈ L) (ly : y ∈ L)
    (hx : x ∈ A) (hy : y ∈ B) (h : Wbtw ℝ p x y) :
    ∃ u ∈ L, u ∈ A ∧ u ∈ B := by
  have h₁ := segment_subset_closure_openSegment h.mem_segment
  obtain ⟨u,ua,hu⟩ := mem_closure_iff.mp h₁ A oa hx
  have he := cb.openSegment_closure_interior_subset_interior hp
    (show y ∈ interior B by rwa [ob.interior_eq]) hu
  exact ⟨u,cl.segment_subset lp ly (openSegment_subset_segment ℝ p y hu),
    ua,interior_subset he⟩

/-- At least two of three points on a line are on a common closed ray from p. -/
lemma line_rays {L : Set E} (hl : Collinear ℝ L) {p x y z : E}
    (lp : p ∈ L) (lx : x ∈ L) (ly : y ∈ L) (lz : z ∈ L) :
    (Wbtw ℝ p x y ∨ Wbtw ℝ p y x) ∨
    (Wbtw ℝ p x z ∨ Wbtw ℝ p z x) ∨
    (Wbtw ℝ p y z ∨ Wbtw ℝ p z y) := by
  obtain ⟨v,h⟩ := (collinear_iff_of_mem lp).mp hl
  obtain ⟨a,rfl⟩ := h x lx
  obtain ⟨b,rfl⟩ := h y ly
  obtain ⟨c,rfl⟩ := h z lz
  rcases le_total 0 a with ha|ha
  · rcases le_total 0 b with hb|hb
    · exact Or.inl (wbtw_or_wbtw_smul_vadd_of_nonneg p v ha hb)
    rcases le_total 0 c with hc|hc
    · exact Or.inr (Or.inl (wbtw_or_wbtw_smul_vadd_of_nonneg p v ha hc))
    exact Or.inr (Or.inr (wbtw_or_wbtw_smul_vadd_of_nonpos p v hb hc))
  rcases le_total b 0 with hb|hb
  · exact Or.inl (wbtw_or_wbtw_smul_vadd_of_nonpos p v ha hb)
  rcases le_total c 0 with hc|hc
  · exact Or.inr (Or.inl (wbtw_or_wbtw_smul_vadd_of_nonpos p v ha hc))
  exact Or.inr (Or.inr (wbtw_or_wbtw_smul_vadd_of_nonneg p v hb hc))

lemma level_collinear {d : ℕ} (hd : d ≤ 2)
    (f : StrongDual ℝ (Space d)) {L : Set (Space d)} {x y : Space d} {u : ℝ}
    (h : f x < f y) (hl : ∀ z ∈ L, f z = u) : Collinear ℝ L := by
  have ker : vectorSpan ℝ L ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change f (a - b) = 0
    rw [map_sub,hl a ha,hl b hb,sub_self]
  have hn : LinearMap.ker f.toLinearMap ≠ ⊤ := by
    intro he
    have zero (v : Space d) : f v = 0 := by
      change v ∈ LinearMap.ker f.toLinearMap
      rw [he]; trivial
    rw [zero,zero] at h
    exact (lt_irrefl _) h
  have hlt := Submodule.finrank_lt hn
  simp only [Space,finrank_euclideanSpace_fin] at hlt
  rw [collinear_iff_finrank_le_one]
  exact Nat.lt_succ_iff.mp ((Submodule.finrank_mono ker).trans_lt (hlt.trans_le hd))


lemma cut_level (f : StrongDual ℝ E) {K A : Set E} {g x : E} {r : ℝ}
    (ck : Convex ℝ K) (ca : Convex ℝ A) (oa : IsOpen A)
    (hg : g ∈ A) (hx : x ∈ closure A) (gk : g ∈ K) (xk : x ∈ K)
    (h₁ : f g < r) (h₂ : r < f x) :
    ∃ u ∈ K ∩ {u | f u = r}, u ∈ A := by
  let a := (f x-r)/(f x-f g)
  let b := (r-f g)/(f x-f g)
  have hd : 0 < f x-f g := sub_pos.mpr (h₁.trans h₂)
  have ha : 0 < a := div_pos (sub_pos.mpr h₂) hd
  have hb : 0 < b := div_pos (sub_pos.mpr h₁) hd
  have hsum : a+b = 1 := by
    unfold a b
    rw [← add_div,show f x - r + (r - f g) = f x - f g by ring,div_self hd.ne']
  refine ⟨a • g + b • x,⟨ck gk xk ha.le hb.le hsum,?_⟩,?_⟩
  · change f _ = r
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold a b
    field_simp
    ring
  · exact interior_subset (ca.openSegment_interior_closure_subset_interior
      (show g ∈ interior A by rwa [oa.interior_eq]) hx ⟨a,b,ha,hb,hsum,rfl⟩)

/-- Every point of the open core in K has value strictly below the maximum.
The maximizer may lie on the boundary of K. -/
lemma below_max (f : StrongDual ℝ E) {K G : Set E} {x p : E}
    (ck : Convex ℝ K) (og : IsOpen G) (hx : x ∈ K) (hpx : f p < f x)
    (hm : ∀ u ∈ K, u ∈ closure G → f u ≤ f p)
    (g : E) (gk : g ∈ K) (gg : g ∈ G) : f g < f p := by
  have h₀ := hm _ gk (subset_closure gg)
  have h : g ∈ closure (openSegment ℝ g x) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨t,ht,hseg⟩ := mem_closure_iff.mp h G og gg
  have hl := hm t (ck.segment_subset gk hx
    (openSegment_subset_segment ℝ g x hseg)) (subset_closure ht)
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := hseg
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hl
  by_contra! hge
  have hh := mul_pos hb (sub_pos.mpr hpx)
  have he := h₀.antisymm hge
  rw [he] at hl
  nlinarith [congrArg (fun z => z * f p) hs]


lemma no_pair {A B L G : Set E} {p x y : E}
    (oa : IsOpen A) (ob : IsOpen B) (ca : Convex ℝ A) (cb : Convex ℝ B) (cl : Convex ℝ L)
    (ig : A ∩ B = G) (miss : ∀ u ∈ L, u ∉ G)
    (pa : p ∈ closure A) (pb : p ∈ closure B)
    (pl : p ∈ L) (xl : x ∈ L) (yl : y ∈ L) (xa : x ∈ A) (yb : y ∈ B) :
    ¬ (Wbtw ℝ p x y ∨ Wbtw ℝ p y x) := by
  rintro (h|h)
  · obtain ⟨u,ul,ua,ub⟩ := ray_overlap oa ob cb cl pb pl yl xa yb h
    exact miss u ul (ig ▸ (show u ∈ A ∩ B from ⟨ua,ub⟩))
  · obtain ⟨u,ul,ub,ua⟩ := ray_overlap ob oa ca cl pa pl xl yb xa h
    exact miss u ul (ig ▸ (show u ∈ A ∩ B from ⟨ua,ub⟩))

/-- Three open convex petals with a common pairwise core cannot all reach
strictly past a supporting level of that core in at most two dimensions. -/
theorem sunflower_level {d : ℕ} {A B D G : Set (Space d)}
    (oa : IsOpen A) (ob : IsOpen B) (od : IsOpen D)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cd : Convex ℝ D)
    (eab : A ∩ B = G) (ead : A ∩ D = G) (ebd : B ∩ D = G)
    (ng : G.Nonempty) (f : StrongDual ℝ (Space d)) (r : ℝ)
    (low : ∀ u ∈ G, f u ≤ r)
    (ha : ∃ x ∈ closure A, r < f x) (hb : ∃ y ∈ closure B, r < f y)
    (hz : ∃ z ∈ closure D, r < f z) : 3 ≤ d := by
  by_contra! lt
  obtain ⟨x,xa,xr⟩ := ha
  obtain ⟨y,yb,yr⟩ := hb
  obtain ⟨z,zd,zr⟩ := hz
  obtain ⟨g,gg⟩ := ng
  have ga : G ⊆ A := eab ▸ (inter_subset_left (s:=A) (t:=B))
  have gb : G ⊆ B := eab ▸ (inter_subset_right (s:=A) (t:=B))
  have gd : G ⊆ D := ead ▸ (inter_subset_right (s:=A) (t:=D))
  have og : IsOpen G := eab ▸ oa.inter ob
  let K := convexHull ℝ ({x,y,z,g} : Set (Space d))
  have ck : Convex ℝ K := convex_convexHull _ _
  have hk : IsCompact K :=
    (show ({x,y,z,g} : Set (Space d)).Finite by simp).isCompact_convexHull ℝ
  have xk : x ∈ K := subset_convexHull ℝ _ (by simp)
  have yk : y ∈ K := subset_convexHull ℝ _ (by simp)
  have zk : z ∈ K := subset_convexHull ℝ _ (by simp)
  have gk : g ∈ K := subset_convexHull ℝ _ (by simp)
  obtain ⟨p,⟨pk,pg⟩,pm⟩ := (hk.inter_right (isClosed_closure (s:=G))).exists_isMaxOn
    ⟨g,gk,subset_closure gg⟩ f.continuous.continuousOn
  have pr : f p ≤ r := closure_minimal (t:={u | f u ≤ r})
    (fun u hu => low u hu) (isClosed_le f.continuous continuous_const) pg
  have strict := below_max f ck og xk (pr.trans_lt xr)
    (fun u uk ug => isMaxOn_iff.mp pm u ⟨uk,ug⟩)
  let L := K ∩ {u | f u = f p}
  have cl : Convex ℝ L := ck.inter (convex_hyperplane f.isLinear _)
  have miss : ∀ u ∈ L, u ∉ G := fun u hu ug => (strict u hu.1 ug).ne hu.2
  have hl : Collinear ℝ L :=
    level_collinear (by omega) f (pr.trans_lt xr) (fun _ hu => hu.2)
  have pl : p ∈ L := ⟨pk,rfl⟩
  have gp := strict g gk gg
  obtain ⟨a,al,aa⟩ := cut_level f ck ca oa (ga gg) xa gk xk gp (pr.trans_lt xr)
  obtain ⟨b,bl,bb⟩ := cut_level f ck cb ob (gb gg) yb gk yk gp (pr.trans_lt yr)
  obtain ⟨c,cl',cc⟩ := cut_level f ck cd od (gd gg) zd gk zk gp (pr.trans_lt zr)
  have pa := closure_mono ga pg
  have pb := closure_mono gb pg
  have pd := closure_mono gd pg
  rcases line_rays hl pl al bl cl' with h|h|h
  · exact no_pair oa ob ca cb cl eab miss pa pb pl al bl aa bb h
  · exact no_pair oa od ca cd cl ead miss pa pd pl al cl' aa cc h
  exact no_pair ob od cb cd cl ebd miss pb pd pl bl cl' bb cc h


/-- Planar sunflower obstruction for open convex sets. -/
theorem open_sunflower {d : ℕ} {A B D G T : Set (Space d)}
    (oa : IsOpen A) (ob : IsOpen B) (od : IsOpen D) (ot : IsOpen T)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cd : Convex ℝ D) (ct : Convex ℝ T)
    (eab : A ∩ B = G) (ead : A ∩ D = G) (ebd : B ∩ D = G)
    (ng : G.Nonempty) (sep : Disjoint G T)
    (hat : (A ∩ T).Nonempty) (hbt : (B ∩ T).Nonempty) (hdt : (D ∩ T).Nonempty) :
    3 ≤ d := by
  obtain ⟨f,r,hg,ht⟩ := geometric_hahn_banach_open_open
    (show Convex ℝ G from eab ▸ ca.inter cb) (show IsOpen G from eab ▸ oa.inter ob)
    ct ot sep
  obtain ⟨x,xa,xt⟩ := hat
  obtain ⟨y,yb,yt⟩ := hbt
  obtain ⟨z,zd,zt⟩ := hdt
  exact sunflower_level oa ob od ca cb cd eab ead ebd ng f r
    (fun u hu => (hg u hu).le) ⟨x,subset_closure xa,ht x xt⟩
    ⟨y,subset_closure yb,ht y yt⟩ ⟨z,subset_closure zd,ht z zt⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pair_same {U : Label → Set E} {C : Code} {a b c e : Word}
    (hr : Realizes U C)
    (h : trunk C a ∩ trunk C b = trunk C c ∩ trunk C e) :
    common U a ∩ common U b = common U c ∩ common U e := by
  ext x
  obtain ⟨w,_,hw⟩ := at_pattern hr x
  simp only [mem_inter_iff,hw,← Finset.mem_inter,h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem triple_avoid {U : Label → Set E} {C : Code} {a b t : Word}
    (hr : Realizes U C) (h : trunk C a ∩ trunk C b ∩ trunk C t = ∅) :
    Disjoint (common U a ∩ common U b) (common U t) := by
  rw [disjoint_left]
  rintro x ⟨xa,xb⟩ xt
  obtain ⟨w,_,hw⟩ := at_pattern hr x
  have hmem := Finset.mem_inter.mpr
    ⟨Finset.mem_inter.mpr ⟨(hw _).mp xa,(hw _).mp xb⟩,(hw _).mp xt⟩
  simp [h] at hmem

def SunTest (C : Code) (t a b c : Word) : Prop :=
  (trunk C a ∩ trunk C b).Nonempty ∧
  trunk C a ∩ trunk C c = trunk C a ∩ trunk C b ∧
  trunk C b ∩ trunk C c = trunk C a ∩ trunk C b ∧
  trunk C a ∩ trunk C b ∩ trunk C t = ∅ ∧
  (trunk C a ∩ trunk C t).Nonempty ∧ (trunk C b ∩ trunk C t).Nonempty ∧
  (trunk C c ∩ trunk C t).Nonempty

instance (C : Code) (t a b c : Word) : Decidable (SunTest C t a b c) := by
  unfold SunTest
  infer_instance

theorem open_lower {C : Code} {t a b c : Word} (h : SunTest C t a b c) :
    ∀ d, OpenAt C d → 3 ≤ d := by
  rintro d ⟨U,hr,hv⟩
  have o := common_op fun i => (hv i).1
  have v := common_cv fun i => (hv i).2
  obtain ⟨hg,ha,hb,he,hat,hbt,hct⟩ := h
  exact open_sunflower (o a) (o b) (o c) (o t) (v a) (v b) (v c) (v t)
    rfl (pair_same hr ha) (pair_same hr hb) (pair_hit hr hg) (triple_avoid hr he)
    (pair_hit hr hat) (pair_hit hr hbt) (pair_hit hr hct)


end NeuralPoly
end
