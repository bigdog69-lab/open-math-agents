import OMAReductions.R_fcc_clusters_have_most_contacts_large_n_R2

-- Credit: @bigdog69-lab
-- The geometric argument extends C. Strachan, arXiv:2609.31331, Theorem 3.

/-!
Three contacts by translation of a whole cluster.

The argument extends the one-ball construction of C. Strachan, Theorem 3
in arXiv:2609.31331. In translation space the other centers are all
pairwise differences. They need not form a packing. In particular an
obstructing cap can have angular radius greater than 60 degrees.
-/
namespace Glue
open Set Metric Module Submodule Real
open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def cap (u : E) := {x : E | ‖x‖ = 1 ∧ ‖u‖^2 ≤ 2*⟪u,x⟫}
def rim (u : E) := {x : E | ‖x‖ = 1 ∧ ‖u‖^2 = 2*⟪u,x⟫}

lemma cap_closed (u : E) : IsClosed (cap u) := by
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (by fun_prop : Continuous (fun x : E => 2*⟪u,x⟫)))

lemma unit_pc : IsPreconnected {x : E | ‖x‖ = 1} := by
  have h : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank
    (by simp [E, finrank_euclideanSpace])
  simpa only [show sphere (0:E) 1 = {x : E | ‖x‖ = 1} from
    Set.ext (fun _ => mem_sphere_zero_iff_norm)] using isPreconnected_sphere h (0:E) 1

lemma cap_pc {u : E} (hu : u ≠ 0) : IsPreconnected (cap u) := by
  let S := closedBall (0:E) 1 ∩ {x : E | ‖u‖^2/2 ≤ ⟪u,x⟫}
  have hs : Convex ℝ S := (convex_closedBall (0:E) 1).inter
    (convex_halfSpace_ge (innerSL ℝ u).toLinearMap.isLinear (‖u‖^2/2))
  let f := fun x : E => ‖x‖⁻¹ • x
  have pos (x : E) (hx : x ∈ S) : 0 < ‖x‖ := by
    have hh : ‖u‖^2/2 ≤ ⟪u,x⟫ := hx.2
    apply norm_pos_iff.mpr
    rintro rfl
    rw [inner_zero_right] at hh
    have := norm_pos_iff.mpr hu
    nlinarith
  have cont : ContinuousOn f S :=
    (continuous_norm.continuousOn.inv₀ (fun x hx => (pos x hx).ne')).smul
      continuous_id.continuousOn
  suffices he : f '' S = cap u by rw [← he]; exact hs.isPreconnected.image _ cont
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hp := pos y hy
    have hn : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy.1
    have h₂ : ‖u‖^2/2 ≤ ⟪u,y⟫ := hy.2
    have hi : 1 ≤ ‖y‖⁻¹ := by simpa using (one_le_inv₀ hp).mpr hn
    constructor
    · change ‖‖y‖⁻¹ • y‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    · change ‖u‖^2 ≤ 2 * ⟪u,‖y‖⁻¹ • y⟫
      rw [real_inner_smul_right]
      nlinarith only [h₂,mul_le_mul_of_nonneg_right hi
        ((div_nonneg (sq_nonneg ‖u‖) (by norm_num : (0:ℝ) ≤ 2)).trans h₂)]
  · rintro ⟨hx,h⟩
    exact ⟨x,⟨by simp [mem_closedBall, hx],show ‖u‖^2/2 ≤ ⟪u,x⟫ from by linarith⟩,
      by simp [f,hx]⟩

lemma rim_pc {u : E} (hu : u ≠ 0) (hne : (rim u).Nonempty) :
    IsPreconnected (rim u) := by
  let V := (ℝ ∙ u)ᗮ
  let a := (1/2:ℝ) • u
  have hrank : 1 < Module.rank ℝ V := by
    apply Module.one_lt_rank_of_one_lt_finrank
    have hd := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu,finrank_euclideanSpace,Fintype.card_fin] at hd
    change 1 < finrank ℝ ↥(ℝ ∙ u)ᗮ
    omega
  have member (x : E) : x - a ∈ V ↔ ‖u‖^2 = 2*⟪u,x⟫ := by
    dsimp only [V,a]
    rw [mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith
  have radial (x : E) (hx : ‖u‖^2 = 2*⟪u,x⟫) : ‖x-a‖^2 = ‖x‖^2 - ‖u‖^2/4 := by
    dsimp [a]
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm u x]
    norm_num
    linarith
  obtain ⟨p,hp,hpu⟩ := hne
  let f := fun y : V => y.val + a
  have he : f '' (sphere (0:V) ‖p-a‖) = rim u := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      have h : ‖f v-a‖ = ‖p-a‖ := by
        simpa only [f,add_sub_cancel_right,Submodule.coe_norm] using
          mem_sphere_zero_iff_norm.mp hv
      have hi : ‖u‖^2 = 2*⟪u,f v⟫ := (member _).mp
        (by simp only [f,add_sub_cancel_right]; exact v.property)
      refine ⟨?_,hi⟩
      have hsq := radial (f v) hi
      rw [h,radial p hpu,hp] at hsq
      nlinarith [norm_nonneg (f v)]
    · rintro ⟨hx,h⟩
      refine ⟨⟨x-a,(member _).mpr h⟩,mem_sphere_zero_iff_norm.mpr ?_, sub_add_cancel x a⟩
      change ‖x-a‖ = ‖p-a‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [radial x h,radial p hpu,hx,hp]
  rw [← he]
  exact (isPreconnected_sphere hrank _ _).image f (by unfold f; fun_prop)

end
end Glue

namespace Glue
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

def safe (I : Finset E) := {x : E | ∀ u ∈ I, 2*⟪u,x⟫ ≤ ‖u‖^2}

def visible (I : Finset E) (u : E) : Prop :=
  u ∈ I ∧ (rim u ∩ safe I).Nonempty

def simple (I : Finset E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ safe I → ∀ ⦃u v : E⦄, u ∈ I → v ∈ I → x ∈ rim u → x ∈ rim v → u = v

lemma safe_closed (I : Finset E) : IsClosed (safe I) := by
  have h : safe I = ⋂ u ∈ I, {x | 2*⟪u,x⟫ ≤ ‖u‖^2} := by ext; simp [safe]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

lemma rim_cap {u x : E} (h : x ∈ rim u) : x ∈ cap u := ⟨h.1,h.2.le⟩
lemma cap_safe {I : Finset E} {u x : E} (hu : u ∈ I) (hx : x ∈ cap u)
    (hs : x ∈ safe I) : x ∈ rim u := ⟨hx.1,hx.2.antisymm (hs _ hu)⟩

variable {I : Finset E}

/-- A visible rim cannot have a blocked subarc unless two obstacles
are active at a feasible point. -/
lemma rim_clear (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    {u v x : E} (hu : visible I u) (hv : v ∈ I)
    (hx : x ∈ rim u) (h : x ∈ cap v) : u = v := by
  classical
  by_contra hne
  let B := ⋃ y ∈ I.erase u, cap y
  have hbc : IsClosed B := isClosed_biUnion_finset (fun y _ => cap_closed y)
  have hpc := rim_pc (nz _ hu.1) ⟨x,hx⟩
  have cover : rim u ⊆ safe I ∪ B := by
    intro p hp
    by_cases hs : p ∈ safe I
    · exact Or.inl hs
    · right
      change ¬∀ y ∈ I, 2*⟪y,p⟫ ≤ ‖y‖^2 at hs
      push Not at hs
      obtain ⟨y,hy,hh⟩ := hs
      have hne' : y ≠ u := by rintro rfl; exact hh.ne hp.2
      exact mem_iUnion₂.mpr ⟨y,Finset.mem_erase.mpr ⟨hne',hy⟩,hp.1,hh.le⟩
  have hb : (rim u ∩ B).Nonempty :=
    ⟨x,hx,mem_iUnion₂.mpr ⟨v,Finset.mem_erase.mpr ⟨Ne.symm hne,hv⟩,h⟩⟩
  obtain ⟨p,hr,hs,hb'⟩ :=
    isPreconnected_closed_iff.mp hpc _ _ (safe_closed I) hbc cover hu.2 hb
  obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp hb'
  obtain ⟨hny,hyi⟩ := Finset.mem_erase.mp hy
  exact hny (simpI hs hyi hu.1 (cap_safe hyi hh hs) hr)

/-- Any obstacle cap meeting a visible cap is contained in it. -/
lemma subordinate (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    {u v x : E} (hu : visible I u) (hv : v ∈ I)
    (hux : x ∈ cap u) (hvx : x ∈ cap v) : cap v ⊆ cap u := by
  intro p hp
  by_cases h : ‖u‖^2 ≤ 2*⟪u,p⟫
  · exact ⟨hp.1,h⟩
  have hc : ContinuousOn (fun z : E => 2*⟪u,z⟫) (cap v) := by fun_prop
  obtain ⟨q,hq,he⟩ := (cap_pc (nz _ hv)).intermediate_value hp hvx hc
    (show ‖u‖^2 ∈ Icc (2*⟪u,p⟫) (2*⟪u,x⟫) from ⟨(not_le.mp h).le,hux.2⟩)
  have huv := rim_clear nz simpI hu hv ⟨hq.1,he.symm⟩ hq
  exact huv.symm ▸ hp

lemma visible_unique (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    {u v x : E} (hu : visible I u) (hv : visible I v)
    (hx : x ∈ cap u) (hy : x ∈ cap v) : u = v := by
  obtain ⟨p,hp,_⟩ := hu.2
  exact rim_clear nz simpI hu hv.1 hp (subordinate nz simpI hv hu.1 hy hx (rim_cap hp))

/-- Any cap lies inside some visible one. Otherwise the union of the
exceptions is both relatively open and closed on the unit sphere. -/
lemma inside (nz : ∀ y ∈ I, y ≠ 0) (simpI : simple I)
    (free : ∃ x : E, ‖x‖ = 1 ∧ ∀ u ∈ I, 2*⟪u,x⟫ < ‖u‖^2)
    {v : E} (hv : v ∈ I) (hne : (cap v).Nonempty) :
    ∃ u, visible I u ∧ cap v ⊆ cap u := by
  classical
  let bad := fun y => ¬∃ u, visible I u ∧ cap y ⊆ cap u
  let J := I.filter bad
  let B := ⋃ y ∈ J, cap y
  have hbc : IsClosed B := isClosed_biUnion_finset (fun y _ => cap_closed y)
  have cover : {x : E | ‖x‖ = 1} ⊆ B ∪ safe J := by
    intro p hp
    by_cases hs : p ∈ safe J
    · exact Or.inr hs
    · left
      change ¬∀ y ∈ J, 2*⟪y,p⟫ ≤ ‖y‖^2 at hs
      push Not at hs
      obtain ⟨y,hy,h⟩ := hs
      exact mem_iUnion₂.mpr ⟨y,hy,hp,h.le⟩
  by_contra hbad
  obtain ⟨a,ha⟩ := hne
  have ha' : a ∈ B := mem_iUnion₂.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hbad⟩,ha⟩
  obtain ⟨z,hz,hf⟩ := free
  obtain ⟨p,hn,hb,hs⟩ := isPreconnected_closed_iff.mp unit_pc _ _ hbc
    (safe_closed J) cover ⟨a,ha.1,ha'⟩
      ⟨z,hz,fun y hy => (hf y (Finset.mem_filter.mp hy).1).le⟩
  obtain ⟨y,hy,hpy⟩ := mem_iUnion₂.mp hb
  obtain ⟨hyi,hby⟩ := Finset.mem_filter.mp hy
  have hsI : p ∈ safe I := by
    intro w hw
    by_contra! h
    have hbw : bad w := by
      rintro ⟨u,hu,hwsub⟩
      exact hby ⟨u,hu,subordinate nz simpI hu hyi (hwsub ⟨hn,h.le⟩) hpy⟩
    exact h.not_ge (hs w (Finset.mem_filter.mpr ⟨hw,hbw⟩))
  exact hby ⟨y,⟨hyi,⟨p,cap_safe hyi hpy hsI,hsI⟩⟩,Set.Subset.rfl⟩

end
end Glue

namespace Glue
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

/-- Two caps of radius 60 degrees intersect for center separation at
most 120 degrees, including equality. -/
lemma meet {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hv' : -1 ≤ 2*⟪u,v⟫) : ∃ x, x ∈ cap u ∧ x ∈ cap v := by
  have hn : ‖u+v‖^2 = 2 + 2*⟪u,v⟫ := by rw [norm_add_sq_real,hu,hv]; ring
  have h1 : 1 ≤ ‖u+v‖ := by nlinarith [norm_nonneg (u+v)]
  have h0 : 0 < ‖u+v‖ := zero_lt_one.trans_le h1
  let x := ‖u+v‖⁻¹ • (u+v)
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖u+v‖⁻¹ • (u+v) from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr h0.le),inv_mul_cancel₀ h0.ne']
  have hm (t : ℝ) (ht : t = 1 + ⟪u,v⟫) : 1^2 ≤ 2*(‖u+v‖⁻¹ * t) := by
    rw [← mul_assoc,mul_comm 2, mul_assoc, le_inv_mul_iff₀ h0]
    nlinarith
  refine ⟨x,⟨hx,?_⟩,⟨hx,?_⟩⟩
  · dsimp only [x]
    rw [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hu]
    apply hm
    ring
  · dsimp only [x]
    rw [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hv,
      real_inner_comm u v]
    apply hm
    ring

/-- Two unit obstacles with relative angle in [60,120] degrees prevent
the whole obstructed region being made up of disjoint visible caps. -/
theorem collision (I : Finset E) (nz : ∀ w ∈ I, w ≠ 0)
    (free : ∃ x : E, ‖x‖ = 1 ∧ ∀ u ∈ I, 2*⟪u,x⟫ < ‖u‖^2)
    {u v : E} (ui : u ∈ I) (vi : v ∈ I)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hl : -1 ≤ 2*⟪u,v⟫) (hr : 2*⟪u,v⟫ ≤ 1) :
    ∃ x : E, ‖x‖ = 1 ∧ x ∈ safe I ∧
      ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ x ∈ rim a ∧ x ∈ rim b := by
  by_contra hh
  have h : simple I := by
    intro x hs a b ha hb hx hy
    by_contra hne
    exact hh ⟨x,hx.1,hs,a,ha,b,hb,hne,hx,hy⟩
  obtain ⟨p,hp,hp'⟩ := meet hu hv hl
  obtain ⟨a,ha,ha'⟩ := inside nz h free ui ⟨p,hp⟩
  obtain ⟨b,hb,hb'⟩ := inside nz h free vi ⟨p,hp'⟩
  have hab := visible_unique nz h ha hb (ha' hp) (hb' hp')
  subst b
  have hvn : ‖-v‖ = 1 := by simpa using hv
  have hln : -1 ≤ 2*⟪u,-v⟫ := by rw [inner_neg_right]; linarith
  obtain ⟨x,hx,hx'⟩ := meet hu hvn hln
  have hxa := (ha' hx).2
  have hxv : -x ∈ cap v := by
    refine ⟨by simpa using hx.1,?_⟩
    simpa only [norm_neg,inner_neg_right,inner_neg_left] using hx'.2
  have hna := (hb' hxv).2
  rw [inner_neg_right] at hna
  have hp := norm_pos_iff.mpr (nz _ ha.1)
  nlinarith

end
end Glue

namespace Glue
open Metric Finset
open scoped RealInnerProductSpace
noncomputable section

def hit (x : E) : ℕ := if ‖x‖^2 = 1 then 1 else 0
@[simp] lemma hit_neg (x : E) : hit (-x) = hit x := by simp [hit]
@[simp] lemma hit_zero : hit 0 = 0 := by simp [hit]
lemma hit_comm (x y : E) : hit (x-y) = hit (y-x) := by rw [← neg_sub,hit_neg]

lemma three_terms {ι : Type} [Fintype ι] (f : ι → ℕ) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f a = 1) (hb : f b = 1) (hc : f c = 1) : 3 ≤ ∑ i, f i := by
  classical
  have h : (∑ i ∈ ({a,b,c} : Finset ι), f i) = 3 := by simp [hab,hac,hbc,ha,hb,hc]
  exact h.ge.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

def wedge {ι : Type} (A : ι → E) (i : ι) : Prop :=
  ∃ j k, ‖A j-A i‖ = 1 ∧ ‖A k-A i‖ = 1 ∧ 1 ≤ ‖A j-A k‖^2 ∧ ‖A j-A k‖^2 ≤ 3

/-- Move a whole finite set by translation. The initial two sets may
overlap. No assumptions on distances in the second set are required. -/
theorem place {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : ι → E) (B : κ → E) (ha : ∀ i, wedge A i) :
    ∃ t : E, (∀ i j, 1 ≤ ‖A i - (B j+t)‖^2) ∧
      3 ≤ ∑ i, ∑ j, hit (A i - (B j+t)) := by
  classical
  let d := fun p : ι × κ => A p.1 - B p.2
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image univ (fun p => ‖d p‖) univ_nonempty
  let s := d p
  let D := fun q => d q - s
  let I := (univ.image D).erase (0:E)
  have nz (y : E) (hy : y ∈ I) : y ≠ 0 := (mem_erase.mp hy).1
  have add (i : ι) (hi : ‖A i-A p.1‖ = 1) : A i-A p.1 ∈ I := by
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(i,p.2),mem_univ _,?_⟩⟩
    · intro he
      rw [he,norm_zero] at hi
      exact zero_ne_one hi
    · dsimp [D,d,s]
      abel
  obtain ⟨i,j,hi,hj,hl,hu⟩ := ha p.1
  have hi' := add i hi
  have hj' := add j hj
  have support (y : E) (hy : y ∈ I) : 2*⟪y,s⟫+‖y‖^2 ≤ 0 := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_erase.mp hy).2
    have hk : ‖D k+s‖ ≤ ‖s‖ := by simpa only [D,sub_add_cancel] using hp k (mem_univ _)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hk 2
    rw [norm_add_sq_real] at hs
    linarith
  have sn : 0 < ‖s‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h := support _ hi'
    rw [he,inner_zero_right,hi] at h
    norm_num at h
  have free : ∃ x : E, ‖x‖ = 1 ∧ ∀ u ∈ I, 2*⟪u,x⟫ < ‖u‖^2 := by
    refine ⟨‖s‖⁻¹ • s,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sn.le),inv_mul_cancel₀ sn.ne']
    intro y hy
    rw [real_inner_smul_right]
    have h : ⟪y,s⟫ ≤ 0 := by linarith [support _ hy,sq_nonneg ‖y‖]
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr sn.le) h))
        (pow_pos (norm_pos_iff.mpr (nz _ hy)) _)
  have diff := norm_sub_sq_real (A i-A p.1) (A j-A p.1)
  rw [sub_sub_sub_cancel_right,hi,hj] at diff
  obtain ⟨x,hx,hs,a,hai,b,hbi,hab,hxa,hxb⟩ :=
    collision I nz free hi' hj' hi hj (by linarith) (by linarith)
  let t := x+s
  have sep (q : ι × κ) :
      ‖A q.1 - (B q.2+t)‖^2 = 1 - 2*⟪D q,x⟫ + ‖D q‖^2 := by
    have h : A q.1 - (B q.2+t) = D q - x := by dsimp [D,d,t]; abel
    rw [h,norm_sub_sq_real,hx]
    ring
  refine ⟨t,?_,?_⟩
  · intro l r
    rw [sep (l,r)]
    by_cases hd : D (l,r) = 0
    · simp [hd]
    · have hm : D (l,r) ∈ I :=
        mem_erase.mpr ⟨hd,mem_image.mpr ⟨(l,r),mem_univ _,rfl⟩⟩
      linarith [hs _ hm]
  · obtain ⟨q,_,hq⟩ := mem_image.mp (mem_erase.mp hai).2
    obtain ⟨r,_,hr⟩ := mem_image.mp (mem_erase.mp hbi).2
    have hp0 : D p = 0 := sub_self _
    rw [← Fintype.sum_prod_type' ]
    refine three_terms (fun z : ι × κ => hit (A z.1 - (B z.2+t)))
      (a:=p) (b:=q) (c:=r) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro rfl
      exact nz _ hai (hq.symm.trans hp0)
    · rintro rfl
      exact nz _ hbi (hr.symm.trans hp0)
    · rintro rfl
      exact hab (hq.symm.trans hr)
    · simp [hit,sep p,hp0]
    · apply if_pos
      rw [sep q,hq]
      linarith [hxa.2]
    · apply if_pos
      rw [sep r,hr]
      linarith [hxb.2]

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
open scoped RealInnerProductSpace
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def legal {α : Type} (a : α → E) := ∀ i j, i ≠ j → 1 ≤ ‖a i-a j‖^2

def count (a : ι → E) : ℕ := ∑ i, ∑ j, hit (a i-a j)

lemma norm_sq (x y : E) : ‖x-y‖^2 = sqDist x.ofLp y.ofLp := by
  simp only [EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,sqDist]

lemma exact_count {n : ℕ} (a : Fin n → E) :
    count a = 2 * contacts (fun i => (a i).ofLp) := by
  simp only [count,hit,norm_sq]
  exact contact_mass _

lemma count_le {n : ℕ} (hn : Fintype.card ι = n) {a : ι → E} (hp : legal a) :
    count a ≤ 2 * c n := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let b := fun i => a (e i)
  have hb : Packing (fun i => (b i).ofLp) := by
    intro i j hij
    rw [← norm_sq]
    exact hp _ _ (e.injective.ne hij)
  have h : count a = count b := by
    symm
    exact Fintype.sum_equiv e _ _ fun i =>
      Fintype.sum_equiv e _ _ fun _ => rfl
  rw [h,exact_count]
  exact Nat.mul_le_mul_left 2 (contact_bound hb)

lemma best (n : ℕ) : ∃ a : Fin n → E, legal a ∧ count a = 2 * c n := by
  obtain ⟨x,hx,he⟩ := attained n
  let a : Fin n → E := fun i => WithLp.toLp 2 (x i)
  refine ⟨a,?_,?_⟩
  · intro i j hij
    rw [norm_sq]
    exact hx _ _ hij
  · rw [exact_count]
    exact congrArg (2 * ·) he

lemma sum_legal {α β : Type} {a : α → E} {b : β → E} (ha : legal a) (hb : legal b)
    (t : E) (ht : ∀ i j, 1 ≤ ‖a i-(b j+t)‖^2) :
    legal (Sum.elim a (fun j => b j+t)) := by
  rintro (i|i) (j|j) hij
  · exact ha i j fun e => hij (congrArg Sum.inl e)
  · exact ht _ _
  · change 1 ≤ ‖b i+t-a j‖^2
    rw [norm_sub_rev]
    exact ht _ _
  · change 1 ≤ ‖b i+t-(b j+t)‖^2
    rw [add_sub_add_right_eq_sub]
    exact hb i j fun e => hij (congrArg Sum.inr e)

lemma count_sum (a : ι → E) (b : κ → E) (t : E) :
    count (Sum.elim a (fun j => b j+t)) =
      count a + count b + 2 * (∑ i, ∑ j, hit (a i-(b j+t))) := by
  simp only [count,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_add_distrib,add_sub_add_right_eq_sub]
  have eq : (∑ j, ∑ i, hit (b j+t-a i)) = ∑ i, ∑ j, hit (a i-(b j+t)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hit_comm _ _
  rw [eq]
  omega

lemma glue_bound {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m)
    {a : Fin n → E} (ha : legal a) (he : count a = 2 * c n) (hw : ∀ i, wedge a i) :
    c n + c m + 3 ≤ c (n+m) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b,hb,hbe⟩ := best m
  obtain ⟨t,ht,hk⟩ := place a b hw
  have h := count_le (n:=n+m) (by simp) (sum_legal ha hb t ht)
  rw [count_sum,he,hbe] at h
  omega

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
open scoped RealInnerProductSpace
noncomputable section

lemma triple_close (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖u-v‖^2 ≤ 3 ∨ ‖u-w‖^2 ≤ 3 ∨ ‖v-w‖^2 ≤ 3 := by
  have h := sq_nonneg ‖u+v+w‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,hu,hv,hw] at h
  simp only [norm_sub_sq_real,hu,hv,hw]
  by_contra! h'
  linarith

lemma high_degree {ι : Type} [Fintype ι] {a : ι → E} (ha : legal a)
    (i : ι) (hi : 3 ≤ ∑ j, hit (a i-a j)) : wedge a i := by
  classical
  unfold hit at hi
  rw [Finset.sum_boole,Nat.cast_id] at hi
  obtain ⟨j,k,l,hj,hk,hl,hjk,hjl,hkl⟩ := Finset.two_lt_card_iff.mp hi
  have hu (p : ι) (hp : ‖a i-a p‖^2 = 1) : ‖a p-a i‖ = 1 := by
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (a i-a p)]
  have h₁ := hu j (mem_filter.mp hj).2
  have h₂ := hu k (mem_filter.mp hk).2
  have h₃ := hu l (mem_filter.mp hl).2
  have h := triple_close _ _ _ h₁ h₂ h₃
  simp only [sub_sub_sub_cancel_right] at h
  rcases h with h|h|h
  · exact ⟨j,k,h₁,h₂,ha _ _ hjk,h⟩
  · exact ⟨j,l,h₁,h₃,ha _ _ hjl,h⟩
  · exact ⟨k,l,h₂,h₃,ha _ _ hkl,h⟩

lemma remove {n : ℕ} (a : Fin (n+1) → E) (i : Fin (n+1)) :
    count a = 2 * (∑ j, hit (a i-a j)) + count (fun j => a (i.succAbove j)) := by
  have h : (∑ j, hit (a i-a j)) = ∑ k, hit (a (i.succAbove k)-a i) := by
    rw [Fin.sum_univ_succAbove _ i,sub_self,hit_zero,zero_add]
    exact sum_congr rfl fun _ _ => hit_comm _ _
  unfold count
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.sum_univ_succAbove (fun j => hit (a (i.succAbove _)-a j)) i,
    Finset.sum_add_distrib]
  rw [h,two_mul,add_assoc]

lemma forced {n : ℕ} (h : c n + 3 ≤ c (n+1))
    {a : Fin (n+1) → E} (ha : legal a) (he : count a = 2*c (n+1)) (i : Fin (n+1)) :
    3 ≤ ∑ j, hit (a i-a j) := by
  have hres : legal (fun j => a (i.succAbove j)) := fun j k hn =>
    ha _ _ (Fin.succAbove_right_injective.ne hn)
  have hbound := count_le (Fintype.card_fin n) hres
  rw [remove a i] at he
  omega

end
end Glue

namespace Glue
open Finset
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.R_fcc_clusters_have_most_contacts_large_n_R2
noncomputable section

lemma triangle : ∃ a : Fin 3 → E, legal a ∧ count a = 2*c 3 ∧ ∀ i, wedge a i := by
  let a : Fin 3 → E := fun i => WithLp.toLp 2 (fun j => if i = j then (Real.sqrt 2)⁻¹ else 0)
  have h (i j : Fin 3) : ‖a i-a j‖^2 = if i = j then 0 else 1 := by
    rw [norm_sq]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.ext_iff,a,sqDist,Fin.sum_univ_three,PiLp.toLp_apply,inv_pow,Real.sq_sqrt]
  have hp : legal a := fun i j hij => by simp [h,hij]
  have hc : count a = 6 := by
    have h02 : (0:Fin 3) ≠ 2 := by decide
    have h12 : (1:Fin 3) ≠ 2 := by decide
    norm_num [count,hit,h,Fin.sum_univ_three,h02,h12,Ne.symm h02,Ne.symm h12]
  have hw (i : Fin 3) : wedge a i := by
    have build (j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (hn : j ≠ k) : wedge a i := by
      have eq (l : Fin 3) (hl : l ≠ i) : ‖a l-a i‖ = 1 := by
        have hh := (h l i).trans (if_neg hl)
        nlinarith [norm_nonneg (a l-a i)]
      exact ⟨j,k,eq _ hj,eq _ hk,hp _ _ hn,by simp [h,hn]⟩
    fin_cases i
    · exact build 1 2 (by decide) (by decide) (by decide)
    · exact build 0 2 (by decide) (by decide) (by decide)
    · exact build 0 1 (by decide) (by decide) (by decide)
  refine ⟨a,hp,le_antisymm (count_le (Fintype.card_fin 3) hp) ?_,hw⟩
  obtain ⟨b,_,hb⟩ := best 3
  have hh (x : E) : hit x ≤ 1 := by unfold hit; split <;> decide
  rw [hc,← hb]
  simp only [count,Fin.sum_univ_three,sub_self,hit_zero]
  exact (show _ ≤ (0+1+1)+(1+0+1)+(1+1+0) from
    Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add le_rfl (hh _)) (hh _))
        (Nat.add_le_add (Nat.add_le_add (hh _) le_rfl) (hh _)))
      (Nat.add_le_add (Nat.add_le_add (hh _) (hh _)) le_rfl))

/-- In the induction step only the single-ball consequence for the
preceding size is used to obtain the required two neighbors. -/
theorem superadd (n : ℕ) (hn : 3 ≤ n) (m : ℕ) (hm : 1 ≤ m) :
    c n + c m + 3 ≤ c (n+m) := by
  induction n, hn using Nat.le_induction generalizing m with
  | base =>
    obtain ⟨a,ha,he,hw⟩ := triangle
    exact glue_bound le_rfl hm ha he hw
  | succ n hn ih =>
    obtain ⟨a,ha,he⟩ := best (n+1)
    have prev : c n + 3 ≤ c (n+1) := by have := ih 1 le_rfl; omega
    exact glue_bound (by omega) hm ha he fun i => high_degree ha i (forced prev ha he i)

theorem min_three {n : ℕ} (hn : 3 ≤ n) {a : Fin (n+1) → E} (h : legal a)
    (hc : count a = 2*c (n+1)) (i : Fin (n+1)) :
    3 ≤ ∑ j, hit (a i-a j) :=
  forced (by have := superadd n hn 1 le_rfl; omega) h hc i

theorem joining : H1 := fun n m hn hm => superadd n hn m hm

end
end Glue

theorem OMA.solution : OMA.R_fcc_clusters_have_most_contacts_large_n_R2.H1 := by
  exact Glue.joining
