import Mathlib

/- Closed convex obstructions for finite neural codes.
   The separation principle used here is the consequence of Lemma 4.21
   in Chan, Johnston, Lent, Ruys de Perez and Shiu, arXiv 2011.04565v4.
   We prove that consequence from scratch by minimizing over a compact triangle.
   Codex (GPT-6) for bigdog69-lab. -/

noncomputable section
open Set Filter Topology Metric
namespace ClosedCode
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- A closest point on the intersection is a limit of the exposed side.
We allow a compact convex restriction K so no boundedness of the original sets is needed. -/
lemma closest_side {A B K L : Set E} {v u p : E}
    (ca : Convex ℝ A) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (hv : v ∈ A) (hvK : v ∈ K) (hu : u ∈ L) (hp : p ∈ A)
    (hpk : p ∈ K) (hpl : p ∈ L) (hpos : 0 < dist v u)
    (hm : ∀ z ∈ K, z ∈ A → z ∈ B → ∀ w ∈ L, dist v u ≤ dist z w) :
    v ∈ closure (A \ B) := by
  let f : ℝ → E := fun t => (1-t) • v + t • p
  have ct : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 v) := by
    have hx := ct.continuousAt (x := 0)
    simpa [f] using (hx.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  apply isClosed_closure.mem_of_tendsto lim
  have hlo : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hhi : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlo,hhi] with t ht ht'
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'.le
  have sum : (1-t)+t = 1 := by ring
  have ha : f t ∈ A := ca hv hp h ht.le sum
  apply subset_closure
  refine ⟨ha,fun hb => ?_⟩
  have hz : f t ∈ K := ck hvK hpk h ht.le sum
  have hu' := cl hu hpl h ht.le sum
  have e := hm (f t) hz ha hb _ hu'
  have distEq : dist (f t) ((1-t) • u + t • p) = (1-t)*dist v u := by
    unfold f
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h, dist_eq_norm]
  rw [distEq] at e
  nlinarith [mul_pos hpos ht]

/-- A common point of two closed convex sets is forced to lie in the closures
of both differences if a convex transversal meets both sets but misses their intersection. -/
theorem boundary_meeting {A B T : Set E}
    (ac : IsClosed A) (bc : IsClosed B)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (ct : Convex ℝ T)
    (hab : (A ∩ B).Nonempty) (hat : (A ∩ T).Nonempty) (hbt : (B ∩ T).Nonempty)
    (empty : ∀ v ∈ A, v ∈ B → v ∉ T) :
    ∃ v ∈ A, v ∈ B ∧ v ∈ closure (A \ B) ∧ v ∈ closure (B \ A) := by
  obtain ⟨x,xa,xt⟩ := hat
  obtain ⟨y,yb,yt⟩ := hbt
  obtain ⟨z,za,zb⟩ := hab
  let K := convexHull ℝ ({x,y,z} : Set E)
  let L := convexHull ℝ ({x,y} : Set E)
  have ck : Convex ℝ K := convex_convexHull _ _
  have cl : Convex ℝ L := convex_convexHull _ _
  have hk : IsCompact K := (show ({x,y,z} : Set E).Finite by simp).isCompact_convexHull ℝ
  have hl : IsCompact L := (show ({x,y} : Set E).Finite by simp).isCompact_convexHull ℝ
  have xk : x ∈ K := subset_convexHull ℝ _ (by simp)
  have yk : y ∈ K := subset_convexHull ℝ _ (by simp)
  have zk : z ∈ K := subset_convexHull ℝ _ (by simp)
  have xl : x ∈ L := subset_convexHull ℝ _ (by simp)
  have yl : y ∈ L := subset_convexHull ℝ _ (by simp)
  have ht : L ⊆ T := convexHull_min (Set.insert_subset_iff.mpr ⟨xt, singleton_subset_iff.mpr yt⟩) ct
  let S := (K ∩ (A ∩ B)) ×ˢ L
  have hc : IsCompact S := (hk.inter_right (ac.inter bc)).prod hl
  have hn : S.Nonempty := ⟨(z,x),⟨zk,za,zb⟩,xl⟩
  obtain ⟨⟨v,u⟩,⟨⟨vk,va,vb⟩,ul⟩,hm⟩ :=
    hc.exists_isMinOn hn ((continuous_fst.dist continuous_snd).continuousOn)
  have hp : 0 < dist v u := dist_pos.mpr fun e => empty v va vb (e.symm ▸ ht ul)
  have hs : ∀ p ∈ K, p ∈ A → p ∈ B → ∀ q ∈ L, dist v u ≤ dist p q :=
    fun p pk pa pb q ql => isMinOn_iff.mp hm (p,q) ⟨⟨pk,pa,pb⟩,ql⟩
  exact ⟨v,va,vb,closest_side ca ck cl va vk ul xa xk xl hp hs,
    closest_side cb ck cl vb vk ul yb yk yl hp (fun p pk pb pa => hs p pk pa pb)⟩

/-- The closed-cover obstruction, after Chan et al., Lemma 4.21.
The covering sets X and Y may themselves be nonconvex. -/
theorem no_transversal {A B X Y T : Set E}
    (ac : IsClosed A) (bc : IsClosed B) (xc : IsClosed X) (yc : IsClosed Y)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (ct : Convex ℝ T)
    (hab : (A ∩ B).Nonempty) (hat : (A ∩ T).Nonempty) (hbt : (B ∩ T).Nonempty)
    (empty : ∀ v ∈ A, v ∈ B → v ∉ T)
    (hX : A \ B ⊆ X) (hY : B \ A ⊆ Y)
    (bad : ∀ v ∈ A, v ∈ B → v ∈ X → v ∉ Y) : False := by
  obtain ⟨v,ha,hb,hx,hy⟩ := boundary_meeting ac bc ca cb ct hab hat hbt empty
  exact bad v ha hb (closure_minimal hX xc hx) (closure_minimal hY yc hy)

/-- A code records exactly the simultaneous memberships at points of the ambient space. -/
def Realizes {ι : Type*} (U : ι → Set E) (C : Finset (Finset ι)) : Prop :=
  ∀ s, s ∈ C ↔ ∃ x, ∀ i, x ∈ U i ↔ i ∈ s

variable {ι : Type*} {U : ι → Set E} {C : Finset (Finset ι)}

/-- Common region for the indicated collection of neurons. -/
def region (U : ι → Set E) (a : Finset ι) : Set E := ⋂ i ∈ (a : Set ι), U i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma in_region {v : E} {s : Finset ι} (h : ∀ i, v ∈ U i ↔ i ∈ s) (a : Finset ι) :
    v ∈ region U a ↔ a ⊆ s := by
  simp only [region, mem_iInter, Finset.mem_coe, h]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma word_at [Fintype ι] (hr : Realizes U C) (v : E) : ∃ w ∈ C, ∀ i, v ∈ U i ↔ i ∈ w := by
  classical
  let w := Finset.univ.filter fun i => v ∈ U i
  have hw : ∀ i, v ∈ U i ↔ i ∈ w := by simp [w]
  exact ⟨w, (hr w).mpr ⟨v,hw⟩, hw⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma meet (hr : Realizes U C) {a b : Finset ι} (h : ∃ s ∈ C, a ⊆ s ∧ b ⊆ s) :
    (region U a ∩ region U b).Nonempty := by
  obtain ⟨s,hs,ha,hb⟩ := h
  obtain ⟨p,hp⟩ := (hr s).mp hs
  exact ⟨p,(in_region hp a).mpr ha,(in_region hp b).mpr hb⟩

/-- Finite checklist. X may be a union of two regions. -/
def Obstruction (C : Finset (Finset ι)) (a b t x₁ x₂ y : Finset ι) : Prop :=
  (∃ s ∈ C, a ⊆ s ∧ b ⊆ s) ∧
  (∃ s ∈ C, a ⊆ s ∧ t ⊆ s) ∧
  (∃ s ∈ C, b ⊆ s ∧ t ⊆ s) ∧
  (∀ s ∈ C, a ⊆ s → b ⊆ s → ¬ t ⊆ s) ∧
  (∀ s ∈ C, a ⊆ s → ¬ b ⊆ s → x₁ ⊆ s ∨ x₂ ⊆ s) ∧
  (∀ s ∈ C, b ⊆ s → ¬ a ⊆ s → y ⊆ s) ∧
  (∀ s ∈ C, a ⊆ s → b ⊆ s → x₁ ⊆ s ∨ x₂ ⊆ s → ¬ y ⊆ s)

set_option synthInstance.maxSize 2048 in
instance decideObstruction [DecidableEq ι] (C : Finset (Finset ι)) (a b t x₁ x₂ y : Finset ι) :
    Decidable (Obstruction C a b t x₁ x₂ y) := by
  unfold Obstruction
  infer_instance

theorem excluded [Fintype ι] {a b t x₁ x₂ y : Finset ι}
    (ho : Obstruction C a b t x₁ x₂ y)
    (hc : ∀ i, IsClosed (U i)) (hv : ∀ i, Convex ℝ (U i)) : ¬ Realizes U C := by
  intro hr
  have cl (s : Finset ι) : IsClosed (region U s) :=
    isClosed_biInter fun i _ => hc i
  have cv (s : Finset ι) : Convex ℝ (region U s) :=
    convex_iInter fun i => convex_iInter fun _ => hv i
  obtain ⟨hab,hat,hbt,tempty,hx,hy,hbad⟩ := ho
  refine no_transversal (cl a) (cl b) ((cl x₁).union (cl x₂)) (cl y)
    (cv a) (cv b) (cv t) (meet hr hab) (meet hr hat) (meet hr hbt) ?_ ?_ ?_ ?_
  · intro v va vb vt
    obtain ⟨s,hs,h⟩ := word_at hr v
    exact tempty s hs ((in_region h a).mp va) ((in_region h b).mp vb) ((in_region h t).mp vt)
  · rintro v ⟨va,vb⟩
    obtain ⟨s,hs,h⟩ := word_at hr v
    rw [mem_union, in_region h, in_region h]
    exact hx s hs ((in_region h a).mp va) (mt (in_region h b).mpr vb)
  · rintro v ⟨vb,va⟩
    obtain ⟨s,hs,h⟩ := word_at hr v
    exact (in_region h y).mpr (hy s hs ((in_region h b).mp vb) (mt (in_region h a).mpr va))
  · intro v va vb vx vy
    obtain ⟨s,hs,h⟩ := word_at hr v
    rw [mem_union, in_region h, in_region h] at vx
    exact hbad s hs ((in_region h a).mp va) ((in_region h b).mp vb) vx ((in_region h y).mp vy)

-- Neuron 1 is index 0 in Fin 6. Appendix labels follow arXiv 2108.04995v2.
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- A.3 (4). Words in the paper's one-based convention: 145 146 245 256 12 13 23 14 25 45 1 2 3 6 ∅. -/
def codeA34 : Finset (Finset (Fin 6)) :=
  {{0,3,4}, {0,3,5}, {1,3,4}, {1,4,5}, {0,1}, {0,2}, {1,2}, {0,3}, {1,4}, {3,4}, {0}, {1}, {2}, {5}, ∅}

theorem noClosedA34 (U : Fin 6 → Set E) (hc : ∀ i, IsClosed (U i))
    (hv : ∀ i, Convex ℝ (U i)) : ¬ Realizes U codeA34 := by
  have h : Obstruction codeA34 {3} {4} {5} {0} {0} {1} := by
    decide +kernel
  exact excluded h hc hv

/-- B.1 (2). Words in the paper's one-based convention: 123 124 135 156 245 246 12 13 15 24 5 6 ∅. -/
def codeB12 : Finset (Finset (Fin 6)) :=
  {{0,1,2}, {0,1,3}, {0,2,4}, {0,4,5}, {1,3,4}, {1,3,5}, {0,1}, {0,2}, {0,4}, {1,3}, {4}, {5}, ∅}

theorem noClosedB12 (U : Fin 6 → Set E) (hc : ∀ i, IsClosed (U i))
    (hv : ∀ i, Convex ℝ (U i)) : ¬ Realizes U codeB12 := by
  have h : Obstruction codeB12 {0} {1} {5} {2} {4} {3} := by
    decide +kernel
  exact excluded h hc hv

/-- B.2 (3). Words in the paper's one-based convention: 1234 1236 1256 1345 2345 123 126 134 234 345 15 25 34 1 2 5 ∅. -/
def codeB23 : Finset (Finset (Fin 6)) :=
  {{0,1,2,3}, {0,1,2,5}, {0,1,4,5}, {0,2,3,4}, {1,2,3,4}, {0,1,2}, {0,1,5}, {0,2,3}, {1,2,3}, {2,3,4}, {0,4}, {1,4}, {2,3}, {0}, {1}, {4}, ∅}

theorem noClosedB23 (U : Fin 6 → Set E) (hc : ∀ i, IsClosed (U i))
    (hv : ∀ i, Convex ℝ (U i)) : ¬ Realizes U codeB23 := by
  have h : Obstruction codeB23 {0,1} {2} {4} {5} {5} {3} := by
    decide +kernel
  exact excluded h hc hv

/-- B.2 (4). Words in the paper's one-based convention: 1234 1236 1256 1345 2346 123 126 134 234 236 15 23 1 ∅. -/
def codeB24 : Finset (Finset (Fin 6)) :=
  {{0,1,2,3}, {0,1,2,5}, {0,1,4,5}, {0,2,3,4}, {1,2,3,5}, {0,1,2}, {0,1,5}, {0,2,3}, {1,2,3}, {1,2,5}, {0,4}, {1,2}, {0}, ∅}

theorem noClosedB24 (U : Fin 6 → Set E) (hc : ∀ i, IsClosed (U i))
    (hv : ∀ i, Convex ℝ (U i)) : ¬ Realizes U codeB24 := by
  have h : Obstruction codeB24 {1} {2} {4} {0,5} {0,5} {3} := by
    decide +kernel
  exact excluded h hc hv

/-- B.2 (7). Words in the paper's one-based convention: 1234 1235 1246 1256 1345 3456 123 124 125 126 134 135 345 12 13 46 56 4 5 6 ∅. -/
def codeB27 : Finset (Finset (Fin 6)) :=
  {{0,1,2,3}, {0,1,2,4}, {0,1,3,5}, {0,1,4,5}, {0,2,3,4}, {2,3,4,5}, {0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3}, {0,2,4}, {2,3,4}, {0,1}, {0,2}, {3,5}, {4,5}, {3}, {4}, {5}, ∅}

theorem noClosedB27 (U : Fin 6 → Set E) (hc : ∀ i, IsClosed (U i))
    (hv : ∀ i, Convex ℝ (U i)) : ¬ Realizes U codeB27 := by
  have h : Obstruction codeB27 {0} {2} {5} {1} {1} {3,4} := by
    decide +kernel
  exact excluded h hc hv

/-- B.2 (9). Words in the paper's one-based convention: 1234 1235 1246 1256 1345 2456 123 124 125 126 134 135 246 256 12 13 26 45 4 5 ∅. -/
def codeB29 : Finset (Finset (Fin 6)) :=
  {{0,1,2,3}, {0,1,2,4}, {0,1,3,5}, {0,1,4,5}, {0,2,3,4}, {1,3,4,5}, {0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3}, {0,2,4}, {1,3,5}, {1,4,5}, {0,1}, {0,2}, {1,5}, {3,4}, {3}, {4}, ∅}

theorem noClosedB29 (U : Fin 6 → Set E) (hc : ∀ i, IsClosed (U i))
    (hv : ∀ i, Convex ℝ (U i)) : ¬ Realizes U codeB29 := by
  have h : Obstruction codeB29 {0} {1} {3,4} {2} {2} {5} := by
    decide +kernel
  exact excluded h hc hv


end ClosedCode
end
