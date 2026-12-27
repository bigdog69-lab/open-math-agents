import PolyGeometry
import ClosedCode

/-! Convexity lower bounds derived from finite word tests. -/

namespace NeuralPoly
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Label → Set E} {C : Code}

abbrev common (U : Label → Set E) (a : Word) := ClosedCode.region U a
def trunk (C : Code) (a : Word) := C.filter fun w => a ⊆ w

theorem trunk_iff {a w : Word} : w ∈ trunk C a ↔ w ∈ C ∧ a ⊆ w := Finset.mem_filter

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem at_pattern (hr : Realizes U C) (x : E) :
    ∃ w ∈ C, ∀ a : Word, x ∈ common U a ↔ w ∈ trunk C a := by
  obtain ⟨w,hw,h⟩ := ClosedCode.word_at hr x
  exact ⟨w,hw,fun a => (ClosedCode.in_region h a).trans
    (trunk_iff.trans (and_iff_right hw)).symm⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem hit {a : Word} (hr : Realizes U C) (hn : (trunk C a).Nonempty) :
    (common U a).Nonempty := by
  obtain ⟨w,hw⟩ := hn
  obtain ⟨h1,h2⟩ := trunk_iff.mp hw
  obtain ⟨x,hx⟩ := (hr w).mp h1
  exact ⟨x,(ClosedCode.in_region hx a).mpr h2⟩

theorem common_cv (hv : ∀ i, Convex ℝ (U i)) (a : Word) : Convex ℝ (common U a) :=
  convex_iInter fun i => convex_iInter fun _ => hv i

omit [NormedSpace ℝ E] in
theorem common_op (ho : ∀ i, IsOpen (U i)) (a : Word) : IsOpen (common U a) :=
  isOpen_biInter_finset fun i _ => ho i

omit [NormedSpace ℝ E] in
theorem common_cl (hc : ∀ i, IsClosed (U i)) (a : Word) : IsClosed (common U a) :=
  isClosed_biInter fun i _ => hc i

/-- A missing face whose proper subfaces all occur in the nerve. -/
def Missing (C : Code) (a : Word) : Prop :=
  (trunk C a) = ∅ ∧ ∀ i ∈ a, (trunk C (a.erase i)).Nonempty

instance (C : Code) (a : Word) : Decidable (Missing C a) := by
  unfold Missing
  infer_instance

theorem missing_bound {d : ℕ} {V : Label → Set (Space d)}
    {a : Word} (hr : Realizes V C) (hv : ∀ i, Convex ℝ (V i)) (hm : Missing C a) :
    a.card ≤ d+1 := by
  by_contra! small
  have hall : (⋂ i ∈ a, V i).Nonempty := by
    refine Convex.helly_theorem' (𝕜:=ℝ) (fun i _ => hv i) ?_
    intro I hI hc
    simp only [Space, finrank_euclideanSpace_fin] at hc
    have hneq : ¬a ⊆ I := fun h => small.not_ge ((Finset.card_le_card h).trans hc)
    obtain ⟨i,ha,hi⟩ := Finset.not_subset.mp hneq
    obtain ⟨x,hx⟩ := hit hr (hm.2 i ha)
    refine ⟨x,?_⟩
    simp only [common,ClosedCode.region,mem_iInter,Finset.mem_coe] at hx ⊢
    exact fun j hj => hx _ (Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hI hj⟩)
  obtain ⟨x,hx⟩ := hall
  obtain ⟨w,_,hw⟩ := at_pattern hr x
  have hf := (hw a).mp hx
  simp [hm.1] at hf


omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pair_hit {a b : Word} (hr : Realizes U C)
    (hn : (trunk C a ∩ trunk C b).Nonempty) :
    (common U a ∩ common U b).Nonempty := by
  obtain ⟨w,hw⟩ := hn
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hw
  obtain ⟨hv,ha⟩ := trunk_iff.mp h1
  obtain ⟨x,hx⟩ := (hr w).mp hv
  exact ⟨x,(ClosedCode.in_region hx a).mpr ha,(ClosedCode.in_region hx b).mpr
    (trunk_iff.mp h2).2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pair_empty {a b : Word} (hr : Realizes U C)
    (hn : trunk C a ∩ trunk C b = ∅) (x : E) (ha : x ∈ common U a) (hb : x ∈ common U b) :
    False := by
  obtain ⟨w,_,hx⟩ := at_pattern hr x
  have hu := Finset.mem_inter.mpr ⟨(hx a).mp ha,(hx b).mp hb⟩
  simp [hn] at hu

theorem small_collinear {d : ℕ} (hd : d ≤ 1) (s : Set (Space d)) : Collinear ℝ s := by
  rw [collinear_iff_finrank_le_one]
  exact (Submodule.finrank_le _).trans (by simpa [Space] using hd)

/-- The middle point of an induced length-two path of the cycle is forced
to lie between its neighbors. -/
theorem cycle_between {A B C' D : Set E} {x y z : E}
    (hc : Collinear ℝ ({x,y,z} : Set E))
    (db : ∀ u ∈ B, u ∈ D → False) (da : ∀ u ∈ A, u ∈ C' → False)
    (cb : Convex ℝ B) (cc : Convex ℝ C')
    (xa : x ∈ A) (xb : x ∈ B) (yb : y ∈ B) (yc : y ∈ C') (zc : z ∈ C') (zd : z ∈ D) :
    Wbtw ℝ x y z := by
  rcases hc.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact h
  · exact (db _ (cb.segment_subset yb xb h.mem_segment) zd).elim
  · exact (da _ xa (cc.segment_subset zc yc h.mem_segment)).elim

def Cycle (C : Code) (a b c e : Word) : Prop :=
  (trunk C a ∩ trunk C b).Nonempty ∧ (trunk C b ∩ trunk C c).Nonempty ∧
  (trunk C c ∩ trunk C e).Nonempty ∧ (trunk C e ∩ trunk C a).Nonempty ∧
  trunk C a ∩ trunk C c = ∅ ∧ trunk C b ∩ trunk C e = ∅

instance (C : Code) (a b c e : Word) : Decidable (Cycle C a b c e) := by
  unfold Cycle
  infer_instance

theorem cycle_bound {d : ℕ} {V : Label → Set (Space d)}
    {a b c e : Word} (hr : Realizes V C) (hv : ∀ i, Convex ℝ (V i))
    (hc : Cycle C a b c e) : 2 ≤ d := by
  by_contra! hs
  have line := small_collinear (d:=d) (by omega)
  obtain ⟨hab,hbc,hce,hea,hac,hbe⟩ := hc
  obtain ⟨x,xa,xb⟩ := pair_hit hr hab
  obtain ⟨y,yb,yc⟩ := pair_hit hr hbc
  obtain ⟨z,zc,ze⟩ := pair_hit hr hce
  obtain ⟨w,we,wa⟩ := pair_hit hr hea
  have h1 := cycle_between (line _) (pair_empty hr hbe) (pair_empty hr hac)
    (common_cv hv b) (common_cv hv c) xa xb yb yc zc ze
  have h2 := cycle_between (line _) (fun p hc ha => pair_empty hr hac p ha hc)
    (pair_empty hr hbe) (common_cv hv c) (common_cv hv e) yb yc zc ze we wa
  have hne : y ≠ z := fun h => pair_empty hr hbe z (h ▸ yb) ze
  exact pair_empty hr hac y ((common_cv hv a).segment_subset xa wa
    (h1.trans_expand_left h2 hne).mem_segment) yc


def ConvexLower (C : Code) (n : ℕ) : Prop :=
  ∀ {d : ℕ} (V : Label → Set (Space d)), Realizes V C → (∀ i, Convex ℝ (V i)) → n ≤ d

theorem helly_lower {n : ℕ} {a : Word} (hm : Missing C a) (hn : a.card = n+1) :
    ConvexLower C n := by
  intro d V hr hv
  have h := missing_bound hr hv hm
  omega

theorem cycle_lower {a b c e : Word} (hc : Cycle C a b c e) :
    ConvexLower C 2 := fun _ hr hv => cycle_bound hr hv hc

theorem ConvexLower.open_bound {n : ℕ} (h : ConvexLower C n) :
    ∀ d, OpenAt C d → n ≤ d :=
  fun _ ⟨V,hr,hv⟩ => h V hr (fun i => (hv i).2)

theorem ConvexLower.closed_bound {n : ℕ} (h : ConvexLower C n) :
    ∀ d, ClosedAt C d → n ≤ d :=
  fun _ ⟨V,hr,hv⟩ => h V hr (fun i => (hv i).2)

open scoped ENat

theorem finite_min {P : ℕ → Prop} {k : ℕ} (hk : P k) (hl : ∀ n, P n → k ≤ n) :
    Minimum P k := by
  refine ⟨fun n h => by exact_mod_cast hl n h, fun n e => ?_⟩
  have he : k = n := by exact_mod_cast e
  exact he ▸ hk

theorem absent_min {P : ℕ → Prop} (hn : ∀ n, ¬ P n) : Minimum P ⊤ :=
  ⟨fun n h => (hn n h).elim,fun n h => by simp at h⟩

theorem vector_finite {o c : ℕ} (hj : JointAt C o) (hc : ClosedAt C c)
    (lo : ∀ n, OpenAt C n → o ≤ n) (lc : ∀ n, ClosedAt C n → c ≤ n) :
    VectorIs C o c o :=
  ⟨finite_min hj.both.1 lo, finite_min hc lc, finite_min hj fun n h => lo n h.both.1⟩

theorem vector_equal {n : ℕ} (h : ConvexLower C n) (hu : JointAt C n) : VectorIs C n n n :=
  vector_finite hu hu.both.2 h.open_bound h.closed_bound

theorem vector_one {n : ℕ} (h : ConvexLower C n) (hu : OpenAt C n)
    (hc : ∀ d, ¬ ClosedAt C d) : VectorIs C n ⊤ ⊤ :=
  ⟨finite_min hu h.open_bound,absent_min hc,absent_min fun d hj => hc d hj.both.2⟩

theorem vector_none (ho : ∀ d, ¬ OpenAt C d) (hc : ∀ d, ¬ ClosedAt C d) :
    VectorIs C ⊤ ⊤ ⊤ :=
  ⟨absent_min ho,absent_min hc,absent_min fun d hj => hc d hj.both.2⟩

theorem cover_lower {a b t x₁ x₂ y : Word} (h : ClosedCode.Obstruction C a b t x₁ x₂ y) :
    ∀ n, ¬ ClosedAt C n := by
  rintro n ⟨V,hr,hv⟩
  exact ClosedCode.excluded (U:=V) h (fun i => (hv i).1) (fun i => (hv i).2) hr

end
end NeuralPoly
