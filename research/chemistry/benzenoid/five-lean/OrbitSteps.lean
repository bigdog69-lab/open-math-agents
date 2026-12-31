import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/- Geometry and cardinality induction for closed paths and forks.
  @bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
  Lattice geometry and the finite Coulson argument adapt @damred and
  earlier contributors as credited with the prerequisite proofs. -/

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix

open Finset
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)

def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

lemma core_terminal_lace (a b : ℤ) (s : Bool) (k : Fin 3) : lace (a,b,s) (terminal a b s k) := by
  cases s <;> fin_cases k <;> simp [terminal,lace_up,lace_down]

lemma physical_edge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩

noncomputable def phaseZ (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ℂ :=
  Complex.exp (Complex.I*(θ u v : ℂ))

lemma phaseZ_norm (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ‖phaseZ θ u v‖=1 := by
  simp [phaseZ,Complex.norm_exp,Complex.mul_re]

lemma phaseZ_star (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (u v : Vertex) : star (phaseZ θ u v)=phaseZ θ v u := by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]

noncomputable def physicalAdj {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ := by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then phaseZ θ (f i) (f j) else 0

lemma physicalAdj_hermitian {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (f : ι → Vertex) :
    (physicalAdj H θ f).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply,physicalAdj]
  by_cases h : IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (physical_edge_symm h),phaseZ_star θ hθ]
  · have hh : ¬ IsEdge H (f j) (f i) := fun he=>h (physical_edge_symm he)
    rw [if_neg h,if_neg hh,star_zero]

noncomputable def physicalShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  1+(Complex.I*(t:ℂ)) • physicalAdj H θ f

noncomputable def weightedShift {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>((r i^2:ℝ):ℂ))+(Complex.I*(t:ℂ)) • A

noncomputable def loadedAdj {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ :=
  fun i j=>(w (f i) (f j):ℂ)*physicalAdj H θ f i j

noncomputable def loadedShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  weightedShift (loadedAdj H θ w f) (r ∘ f) t

def unloadedAt (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (u : Vertex) : Prop :=
  r u=1 ∧ ∀ v,w u v=1 ∧ w v u=1

def coreProtected (H : Finset Cell) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    unloadedAt W r (a,b,s) ∧ ∀ k,unloadedAt W r (terminal a b s k)

def GoodLoadedBody (H : Finset Cell) : Prop :=
  ∀ (θ : Vertex → Vertex → ℝ), (∀ u v,θ v u= -θ u v) →
  ∀ (W W' : Vertex → Vertex → ℝ),
    (∀ u v,W v u=W u v) → (∀ u v,W' v u=W' u v) →
    (∀ u v,0≤W u v) → (∀ u v,W u v≤W' u v) →
  ∀ (r r' : Vertex → ℝ), (∀ u,1≤r u) → (∀ u,r u≤r' u) →
    coreProtected H W r → coreProtected H W' r' →
  ∀ t : ℝ,0<t →
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖

/-- The two coordinate sums identify the three incident cells' original
lattice vertex; no distinct full vertices have the same cell triangle. -/
lemma actual_cell_coordinate_lower (a b : ℤ) (s : Bool) {z : Cell}
    (hz : z∈cellsOf (a,b,s)) : a≤z.1 ∧ b≤z.2 := by
  cases s <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hz
  all_goals rcases hz with rfl|rfl|rfl <;> simp <;> omega

lemma actual_cellsOf_injective : Function.Injective cellsOf := by
  intro u v e
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨c,d,t⟩
  have ha : (a,b+1)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hb : (a+1,b)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hc : (c,d+1)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hd : (c+1,d)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hca := (actual_cell_coordinate_lower c d t (e ▸ ha)).1
  have hdb := (actual_cell_coordinate_lower c d t (e ▸ hb)).2
  have hac := (actual_cell_coordinate_lower a b s (e.symm ▸ hc)).1
  have hbd := (actual_cell_coordinate_lower a b s (e.symm ▸ hd)).2
  have E1 : c=a := by omega
  have E2 : d=b := by omega
  subst c d
  cases s <;> cases t
  · rfl
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [←e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · rfl

lemma actual_distinct_cells_inter_le_two (u v : Vertex) (hne : u≠v) :
    (cellsOf u∩cellsOf v).card≤2 := by
  have hle := Finset.card_le_card (Finset.inter_subset_left :
    cellsOf u∩cellsOf v⊆cellsOf u)
  rw [cells_card] at hle
  by_contra hn
  have he : (cellsOf u∩cellsOf v).card=3 := by omega
  have hu : cellsOf u∩cellsOf v=cellsOf u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [he,cells_card])
  have hv : cellsOf u∩cellsOf v=cellsOf v :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [he,cells_card])
  exact hne (actual_cellsOf_injective (hu.symm.trans hv))

/-- A set of full elementary triangles closed under adjacency across
a dual edge, regardless of component size or internal adjacency graph. -/
def closedFullCluster (H : Finset Cell) (C : Finset Vertex) : Prop :=
  (∀ v ∈ C,cellsOf v ⊆ H) ∧
  ∀ v ∈ C,∀ w : Vertex,cellsOf w ⊆ H → w ∉ C →
    (cellsOf v∩cellsOf w).card ≤ 1

lemma unweighted_loaded_eq_physical (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (t : ℝ) :
    loadedShift H θ (fun _ _=>1) (fun _=>1) (Subtype.val : verts H→Vertex) t=
      physicalShift H θ (Subtype.val : verts H→Vertex) t := by
  classical

  ext i j
  by_cases h : i=j <;>
    simp [loadedShift,weightedShift,loadedAdj,physicalShift,
      Matrix.diagonal_apply,Matrix.one_apply,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
open Real Filter Set MeasureTheory Topology Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)

lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]

lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl
  all_goals first | (funext x; rfl) | (change Real.log (1+(a/t)^2) = Real.log (1+(a/t)^2); rfl) | skip
  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    <;> ring

lemma tendsto_primitive_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx] <;> ring
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh

lemma tendsto_primitive_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn] <;> ring,
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring

theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_zero (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_top (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)

end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry
end

section
open Matrix Polynomial Complex Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring

lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Function.comp_def, Complex.norm_real]

lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp <;> ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht] <;> ring

end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix

lemma hamiltonian_eq_physicalAdj (H : Finset Cell) (θ : Vertex → Vertex → ℝ) :
    hamiltonian H θ=physicalAdj H θ (Subtype.val : verts H→Vertex) := by
  classical
  ext u v
  simp [hamiltonian,physicalAdj,phaseZ]

lemma scaled_eq_physicalShift (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    FluxSpectrum.scaled (hamiltonian H θ) t = physicalShift H θ (Subtype.val : verts H→Vertex) (t⁻¹) := by
  rw [hamiltonian_eq_physicalAdj]
  simp [FluxSpectrum.scaled,physicalShift,div_eq_mul_inv]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/- Genuine original physical lattice automorphisms, with both exact
cell and physical vertex maps. -/
namespace TripleLattice

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
  right_inv c := by rcases c with ⟨a, b⟩; simp <;> omega

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d

def ident : Auto := ⟨Equiv.refl _,Equiv.refl _,by simp,by simp⟩
def swap : Auto := ⟨swapCell,swapVert,cellsOf_swap,cellAdj_swap⟩
def shear : Auto := ⟨shearCell,shearVert,cellsOf_shear,cellAdj_shear⟩
def flip : Auto := ⟨flipCell,flipVert,cellsOf_flip,cellAdj_flip⟩

def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]

lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]

lemma Auto.vert_mem_image_iff (e : Auto) (C : Finset Vertex) (v : Vertex) :
    e.vert v ∈ C.image e.vert ↔ v∈C := by
  simp [Finset.mem_image,e.vert.injective.eq_iff]

lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)

lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]

lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]

lemma Auto.edge_iff (e : Auto) (H : Finset Cell) (u v : Vertex) :
    IsEdge (H.image e.cell) (e.vert u) (e.vert v) ↔ IsEdge H u v := by
  unfold IsEdge
  rw [e.inter_card,e.vert.injective.ne_iff,e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective]
  constructor
  · rintro ⟨hne,hcard,c,hc,hH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨hne,hcard,d,hd,(e.mem_image_iff H d).mp hH⟩
  · rintro ⟨hne,hcard,c,hc,hH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hH⟩

lemma Auto.verts_iff (e : Auto) (H : Finset Cell) (u : Vertex) :
    e.vert u∈verts (H.image e.cell) ↔ u∈verts H := by
  rw [vert_iff,vert_iff,e.cells]
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨d,hd,(e.mem_image_iff (cellsOf u) d).mp hu⟩
  · rintro ⟨c,hc,hu⟩
    exact ⟨e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hu⟩

end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix

def tripleCluster (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true)}

lemma tripleCluster_literal (a b : ℤ) :
    tripleCluster a b = ({(a,b,true),(a,b,false),(a+1,b,true)} : Finset Vertex) := rfl

/-- All three unordered paths with the actual downward center;
reflection and shear exchange the physically equivalent directions. -/
theorem orient_down (a b : ℤ) (u w : Vertex) (hne : u≠w)
    (hu : lace (a,b,false) u) (hw : lace (a,b,false) w) :
    ∃ e : Auto,∃ x y : ℤ,({u,(a,b,false),w}:Finset Vertex).image e.vert=tripleCluster x y := by
  rcases (lace_down a b u).mp hu with rfl|rfl|rfl <;>
    rcases (lace_down a b w).mp hw with rfl|rfl|rfl
  · exact (hne rfl).elim
  · refine ⟨swap,b,a,?_⟩
    ext z
    simp [tripleCluster_literal,swap,swapVert]
  · refine ⟨ident,a,b,?_⟩
    simp [tripleCluster_literal,ident]
  · refine ⟨swap,b,a,?_⟩
    ext z
    simp [tripleCluster_literal,swap,swapVert,or_comm,or_left_comm,or_assoc]
  · exact (hne rfl).elim
  · refine ⟨shear.trans swap,b,-1-a-b,?_⟩
    have e0 : -a-(b+1) = -1-a-b := by omega
    have e1 : -(a+1)-b = -1-a-b := by omega
    have e2 : -1 + -a - b = -1-a-b := by omega
    ext z
    simp [tripleCluster_literal,Auto.trans,shear,swap,shearVert,swapVert,e0,e1,e2,or_comm,or_left_comm,or_assoc]
  · refine ⟨ident,a,b,?_⟩
    ext z
    simp [tripleCluster_literal,ident,or_comm,or_left_comm,or_assoc]
  · refine ⟨shear.trans swap,b,-1-a-b,?_⟩
    have e0 : -a-(b+1) = -1-a-b := by omega
    have e1 : -(a+1)-b = -1-a-b := by omega
    have e2 : -1 + -a - b = -1-a-b := by omega
    ext z
    simp [tripleCluster_literal,Auto.trans,shear,swap,shearVert,swapVert,e0,e1,e2,or_comm,or_left_comm,or_assoc]
  · exact (hne rfl).elim

theorem orient_path (u v w : Vertex) (hne : u≠w) (hu : lace u v) (hw : lace v w) :
    ∃ e : Auto,∃ x y : ℤ,({u,v,w}:Finset Vertex).image e.vert=tripleCluster x y := by
  obtain ⟨a,b,t⟩:=v
  cases t
  · exact orient_down a b u w hne (lace_symm hu) hw
  · have hu' : lace (-a,-b,false) (flip.vert u) :=
      (flip.lace_iff (a,b,true) u).mpr (lace_symm hu)
    have hw' : lace (-a,-b,false) (flip.vert w) :=
      (flip.lace_iff (a,b,true) w).mpr hw
    obtain ⟨e,x,y,h⟩:=orient_down (-a) (-b) (flip.vert u) (flip.vert w)
      (fun he=>hne (flip.vert.injective he)) hu' hw'
    refine ⟨flip.trans e,x,y,?_⟩
    change ({u,(a,b,true),w}:Finset Vertex).image (e.vert ∘ flip.vert)=_
    rw [←Finset.image_image]
    simpa [flip,flipVert] using h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Order the actual three-center path, with its middle vertex downward.
The physical shear exchanges the two possible endpoint directions. -/
theorem orient_path_ordered (u v w : Vertex) (hne : u≠w)
    (huv : lace u v) (hvw : lace v w) :
    ∃ e : Auto,∃ a b : ℤ,
      e.vert u=(a,b,true) ∧ e.vert v=(a,b,false) ∧ e.vert w=(a+1,b,true) := by
  obtain ⟨e,a,b,himg⟩ := orient_path u v w hne huv hvw
  have U : e.vert u∈tripleCluster a b := by
    rw [←himg]
    exact Finset.mem_image_of_mem _ (by simp)
  have V : e.vert v∈tripleCluster a b := by
    rw [←himg]
    exact Finset.mem_image_of_mem _ (by simp)
  have W : e.vert w∈tripleCluster a b := by
    rw [←himg]
    exact Finset.mem_image_of_mem _ (by simp)
  simp only [tripleCluster_literal,Finset.mem_insert,Finset.mem_singleton] at U V W
  have h1 := (e.lace_iff u v).mpr huv
  have h2 := (e.lace_iff v w).mpr hvw
  have h3 : e.vert u≠e.vert w := fun h=>hne (e.vert.injective h)
  have H :
      (e.vert u=(a,b,true) ∧ e.vert v=(a,b,false) ∧ e.vert w=(a+1,b,true)) ∨
      (e.vert u=(a+1,b,true) ∧ e.vert v=(a,b,false) ∧ e.vert w=(a,b,true)) := by
    rcases U with hu|hu|hu <;> rcases V with hv|hv|hv <;> rcases W with hw|hw|hw <;>
      simp_all [lace_up,lace_down,Prod.mk.injEq] <;> omega
  rcases H with H|⟨hu,hv,hw⟩
  · exact ⟨e,a,b,H⟩
  · refine ⟨e.trans shear,-1-a-b,b,?_⟩
    change shear.vert (e.vert u)=(-1-a-b,b,true) ∧
      shear.vert (e.vert v)=(-1-a-b,b,false) ∧
      shear.vert (e.vert w)=(-1-a-b+1,b,true)
    rw [hu,hv,hw]
    simp [shear,shearVert,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix

theorem Auto.connected (e : Auto) (S T : Set Cell)
    (hST : ∀ c,e.cell c∈T ↔ c∈S) (hS : (cellGraph.induce S).Connected) :
    (cellGraph.induce T).Connected := by
  let E : S≃T :=
    { toFun := fun x=>⟨e.cell x.val,(hST x.val).mpr x.property⟩
      invFun := fun y=>⟨e.cell.symm y.val,(hST _).mp (by simpa using y.property)⟩
      left_inv := fun x=>Subtype.ext (by simp)
      right_inv := fun y=>Subtype.ext (by simp) }
  let g : cellGraph.induce S ≃g cellGraph.induce T :=
    { toEquiv := E
      map_rel_iff' := by
        intro x y
        change cellGraph.Adj (e.cell x.val) (e.cell y.val) ↔ cellGraph.Adj x.val y.val
        simp only [cellGraph,SimpleGraph.fromRel_adj,e.cell.injective.ne_iff,e.adjacent] }
  exact hS.map g.toHom g.surjective

theorem Auto.benzenoid (e : Auto) {H : Finset Cell} (hB : IsBenzenoid H) :
    IsBenzenoid (H.image e.cell) := by
  refine ⟨hB.1.image _,?_,?_⟩
  · exact e.connected _ _ (by intro c; exact e.mem_image_iff H c) hB.2.1
  · exact e.connected _ _ (by intro c; simp only [Set.mem_compl_iff,Finset.mem_coe,e.mem_image_iff]) hB.2.2

theorem Auto.closedCluster (e : Auto) (H : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C) :
    closedFullCluster (H.image e.cell) (C.image e.vert) := by
  constructor
  · intro v hv
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    exact (e.full_iff H u).mpr (hC.1 u hu)
  · intro v hv w hw hnot
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z,rfl⟩:=e.vert.surjective w
    rw [e.inter_card]
    exact hC.2 u hu z ((e.full_iff H z).mp hw) (fun hz=>hnot (Finset.mem_image_of_mem _ hz))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix

def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)

def Auto.diag (e : Auto) (r : Vertex→ℝ) : Vertex→ℝ :=
  fun u=>r (e.vert.symm u)

noncomputable def Auto.vertexEquiv (e : Auto) (H : Finset Cell) : (verts H)≃(verts (H.image e.cell)) where
  toFun u:=⟨e.vert u.val,(e.verts_iff H u.val).mpr u.property⟩
  invFun v:=⟨e.vert.symm v.val,(e.verts_iff H _).mp (by simpa using v.property)⟩
  left_inv u:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)

theorem Auto.loadedShift_reindex (e : Auto) (H : Finset Cell)
    (θ : Vertex → Vertex→ℝ) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (t : ℝ) :
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val : verts (H.image e.cell) → Vertex) t).submatrix (e.vertexEquiv H) (e.vertexEquiv H) =
      loadedShift H θ W r (Subtype.val : verts H → Vertex) t := by

  classical
  ext u v
  have he (z : verts H) : (e.vertexEquiv H z).val=e.vert z.val := rfl
  simp [Matrix.submatrix_apply,weightedShift,loadedShift,loadedAdj,physicalAdj,
    Matrix.diagonal_apply,he,(e.vertexEquiv H).injective.eq_iff,Auto.phase,
    Auto.diag,phaseZ,e.edge_iff]

lemma Auto.det_loadedShift (e : Auto) (H : Finset Cell)
    (θ : Vertex → Vertex→ℝ) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (t : ℝ) :
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val : verts (H.image e.cell) → Vertex) t).det =
      (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det := by
  rw [←Matrix.det_submatrix_equiv_self (e.vertexEquiv H),e.loadedShift_reindex]

lemma terminal_index_of_lace (a b : ℤ) (s : Bool) (w : Vertex) (h : lace (a,b,s) w) :
    ∃ k : Fin 3,terminal a b s k = w := by
  cases s
  · rcases (lace_down a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rcases (lace_up a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

lemma Auto.unloaded (e : Auto) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ)
    (u : Vertex) (h : unloadedAt W r u) :
    unloadedAt (e.phase W) (e.diag r) (e.vert u) := by
  exact ⟨by simpa [Auto.diag] using h.1,fun v=>by simpa [Auto.phase] using h.2 (e.vert.symm v)⟩

theorem Auto.protected (e : Auto) {H : Finset Cell}
    (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (h : coreProtected H W r) :
    coreProtected (H.image e.cell) (e.phase W) (e.diag r) := by
  intro a b s hf
  let v : Vertex := (a,b,s)
  let u := e.vert.symm v
  have hu : cellsOf u⊆H := (e.full_iff H u).mp (by simpa [u,v] using hf)
  have he : e.vert u = v := by simp [u]
  generalize hpre : u=w₀ at hu he
  obtain ⟨x,y,t⟩ := w₀
  obtain ⟨h0,h1⟩ := h x y t hu
  constructor
  · change unloadedAt (e.phase W) (e.diag r) v
    rw [←he]
    exact e.unloaded W r _ h0
  · intro j
    let w := terminal a b s j
    have hl : lace (e.vert (x,y,t)) (e.vert (e.vert.symm w)) := by
      rw [he,Equiv.apply_symm_apply]
      exact core_terminal_lace a b s j
    have hl' := (e.lace_iff _ _).mp hl
    obtain ⟨k,hk⟩:=terminal_index_of_lace x y t _ hl'
    have hw : e.vert (terminal x y t k)=w := by rw [hk,Equiv.apply_symm_apply]
    rw [←show e.vert (terminal x y t k)=terminal a b s j from hw]
    exact e.unloaded W r _ (h1 k)

theorem Auto.good_back (e : Auto) (H : Finset Cell)
    (hg : GoodLoadedBody (H.image e.cell)) : GoodLoadedBody H := by
  intro θ hθ W W' hW hW' hn hwle r r' hr hrle hp hp' t ht
  have h := hg (e.phase θ) (fun u v=>hθ _ _) (e.phase W) (e.phase W')
    (fun u v=>hW _ _) (fun u v=>hW' _ _) (fun u v=>hn _ _) (fun u v=>hwle _ _)
    (e.diag r) (e.diag r') (fun u=>hr _) (fun u=>hrle _)
    (e.protected W r hp) (e.protected W' r' hp') t ht
  rw [show (fun _ _ : Vertex=> (0:ℝ))=e.phase (fun _ _=>0) from rfl,
    e.det_loadedShift,e.det_loadedShift] at h
  exact h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def fiveAt (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)}

/-- Normalize the star and the extra vertex on its long arm. The
reflection fixing that arm exchanges the other two short arms. -/
theorem orient_five (u v w z p : Vertex)
    (huw : u ≠ w) (hvz : v ≠ z) (hpu : p ≠ u) (hpw : p ≠ w)
    (huv : lace u v) (hvw : lace v w) (hwz : lace w z) (hvp : lace v p) :
    ∃ e : Auto, ∃ a b : ℤ,
      ({u,v,w,z,p}:Finset Vertex).image e.vert = fiveAt a b := by
  obtain ⟨e,a,b,hu,hv,hw⟩ := orient_path_ordered u v w huw huv hvw
  have hp : e.vert p = (a,b+1,true) := by
    have hd := (e.lace_iff v p).mpr hvp
    rw [hv] at hd
    rcases (lace_down a b _).mp hd with h|h|h
    · exact (hpu (e.vert.injective (h.trans hu.symm))).elim
    · exact h
    · exact (hpw (e.vert.injective (h.trans hw.symm))).elim
  have hz := (e.lace_iff w z).mpr hwz
  rw [hw] at hz
  rcases (lace_up (a+1) b _).mp hz with h|h|h
  · refine ⟨e,a,b,?_⟩
    ext x
    simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,h,hp,fiveAt,
      or_comm,or_left_comm,or_assoc]
  · let d := (swap.trans shear).trans swap
    have dy (x y : ℤ) : d.vert (x,y,true)=(x,-x-y,true) := by
      simp [d,Auto.trans,swap,swapVert,shear,shearVert] <;> omega
    have dn (x y : ℤ) : d.vert (x,y,false)=(x,-1-x-y,false) := by
      simp [d,Auto.trans,swap,swapVert,shear,shearVert] <;> omega
    let c := -1-a-b
    have xu : d.vert (e.vert u)=(a,c+1,true) := by rw [hu,dy]; simp [c] <;> omega
    have xv : d.vert (e.vert v)=(a,c,false) := by rw [hv,dn]
    have xw : d.vert (e.vert w)=(a+1,c,true) := by rw [hw,dy]; simp [c] <;> omega
    have xz : d.vert (e.vert z)=(a+1,c,false) := by rw [h,dn]; simp [c] <;> omega
    have xp : d.vert (e.vert p)=(a,c,true) := by rw [hp,dy]; simp [c] <;> omega
    refine ⟨e.trans d,a,c,?_⟩
    change ({u,v,w,z,p}:Finset Vertex).image (d.vert ∘ e.vert) = _
    rw [←Finset.image_image]
    ext x
    simp [Finset.image_insert,Finset.image_singleton,xu,xv,xw,xz,xp,fiveAt,
      or_comm,or_left_comm,or_assoc]
  · exact (hvz (e.vert.injective (hv.trans (by simpa using h.symm)))).elim

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def allFourClosed (H : Finset Cell) : Prop :=
  ∀ u v w z : Vertex, cellsOf u ⊆ H → cellsOf v ⊆ H → cellsOf w ⊆ H → cellsOf z ⊆ H →
    u ≠ w → v ≠ z → u ≠ z → lace u v → lace v w → lace w z →
    closedFullCluster H {u,v,w,z}

def extensionsClosed (H : Finset Cell) : Prop :=
  ∀ u v w z p : Vertex, cellsOf u ⊆ H → cellsOf v ⊆ H → cellsOf w ⊆ H → cellsOf z ⊆ H →
    cellsOf p ⊆ H → u ≠ w → v ≠ z → u ≠ z → lace u v → lace v w → lace w z →
    p ∉ ({u,v,w,z}:Finset Vertex) → (lace u p ∨ lace v p ∨ lace w p ∨ lace z p) →
    closedFullCluster H {u,v,w,z,p}

def noLongArm (H : Finset Cell) : Prop :=
  ∀ u v w z p : Vertex, cellsOf u ⊆ H → cellsOf v ⊆ H → cellsOf w ⊆ H → cellsOf z ⊆ H →
    cellsOf p ⊆ H → u ≠ w → v ≠ z → w ≠ p → u ≠ p →
    lace u v → lace v w → lace w z → lace z p → False

/-- The closure and the path restriction both pass to any subregion, even
after changing the lattice coordinates. Re-establish fullness in the
smaller region before applying the inherited boundary inequality. -/
theorem Auto.smaller (e : Auto) {H P : Finset Cell} (hP : P ⊆ H.image e.cell)
    (hc : extensionsClosed H) (hn : noLongArm H) :
    extensionsClosed P ∧ noLongArm P := by
  have up (x : Vertex) (hx : cellsOf (e.vert x) ⊆ P) : cellsOf x ⊆ H :=
    (e.full_iff H x).mp (hx.trans hP)
  have lift (x y : Vertex) (hxy : e.vert x ≠ e.vert y) : x ≠ y :=
    fun h => hxy (congrArg e.vert h)
  constructor
  · intro u v w z p
    obtain ⟨u,rfl⟩ := e.vert.surjective u
    obtain ⟨v,rfl⟩ := e.vert.surjective v
    obtain ⟨w,rfl⟩ := e.vert.surjective w
    obtain ⟨z,rfl⟩ := e.vert.surjective z
    obtain ⟨p,rfl⟩ := e.vert.surjective p
    intro hu hv hw hz hp huw hvz huz huv hvw hwz hnot hl
    have hpn : p ∉ ({u,v,w,z}:Finset Vertex) := by
      simpa [e.vert.injective.eq_iff] using hnot
    simp only [e.lace_iff] at hl
    have ht := hc u v w z p (up u hu) (up v hv) (up w hw) (up z hz) (up p hp)
      (lift _ _ huw) (lift _ _ hvz) (lift _ _ huz)
      ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw) ((e.lace_iff _ _).mp hwz) hpn hl
    have he := e.closedCluster H _ ht
    simp only [Finset.image_insert,Finset.image_singleton] at he
    refine ⟨?_,fun x hx y hy hnot => he.2 x hx y (hy.trans hP) hnot⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro u v w z p
    obtain ⟨u,rfl⟩ := e.vert.surjective u
    obtain ⟨v,rfl⟩ := e.vert.surjective v
    obtain ⟨w,rfl⟩ := e.vert.surjective w
    obtain ⟨z,rfl⟩ := e.vert.surjective z
    obtain ⟨p,rfl⟩ := e.vert.surjective p
    intro hu hv hw hz hp huw hvz hwp hup huv hvw hwz hzp
    exact hn u v w z p (up u hu) (up v hv) (up w hw) (up z hz) (up p hp)
      (lift _ _ huw) (lift _ _ hvz) (lift _ _ hwp) (lift _ _ hup)
      ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw) ((e.lace_iff _ _).mp hwz)
      ((e.lace_iff _ _).mp hzp)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- A nonclosed path has a fifth full neighbor. A neighbor of
either endpoint produces a forbidden five-term path. A neighbor
of an internal vertex produces the required closed fork. -/
theorem select_fork {H : Finset Cell} (hc : extensionsClosed H) (hn : noLongArm H)
    (hf : ¬ allFourClosed H) :
    ∃ e : Auto, ∃ a b : ℤ, closedFullCluster (H.image e.cell) (fiveAt a b) := by
  unfold allFourClosed at hf
  push_neg at hf
  obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz,hbad⟩ := hf
  let A : Finset Vertex := {u,v,w,z}
  have hfull (x) (hx : x ∈ A) : cellsOf x ⊆ H := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have hmore : ¬ ∀ x ∈ A, ∀ p : Vertex, cellsOf p ⊆ H → p ∉ A →
      (cellsOf x ∩ cellsOf p).card ≤ 1 := fun h => hbad ⟨hfull,h⟩
  push_neg at hmore
  obtain ⟨x,hx,p,hp,hout,hbig⟩ := hmore
  have hne : x ≠ p := fun h => hout (h ▸ hx)
  have hl : lace x p := by
    have hb := actual_distinct_cells_inter_le_two x p hne
    exact ⟨hne,by omega⟩
  have hout' : p ≠ u ∧ p ≠ v ∧ p ≠ w ∧ p ≠ z := by simpa [A] using hout
  obtain ⟨hpu,hpv,hpw,hpz⟩ := hout'
  have edge : lace u p ∨ lace v p ∨ lace w p ∨ lace z p := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> tauto
  have hclosed := hc u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hout edge
  rcases edge with hl'|hl'|hl'|hl'
  · exact (hn z w v u p hz hw hv hu hp hvz.symm huw.symm hpv.symm hpz.symm
      (lace_symm hwz) (lace_symm hvw) (lace_symm huv) hl').elim
  · obtain ⟨e,a,b,himg⟩ := orient_five u v w z p huw hvz hpu hpw huv hvw hwz hl'
    refine ⟨e,a,b,?_⟩
    rw [←himg]
    exact e.closedCluster H _ hclosed
  · obtain ⟨e,a,b,himg⟩ := orient_five z w v u p hvz.symm huw.symm hpz hpv
      (lace_symm hwz) (lace_symm hvw) (lace_symm huv) hl'
    have he : ({z,w,v,u,p}:Finset Vertex) = {u,v,w,z,p} := by
      ext y
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    refine ⟨e,a,b,?_⟩
    rw [←himg,he]
    exact e.closedCluster H _ hclosed
  · exact (hn u v w z p hu hv hw hz hp huw hvz hpw.symm hpu.symm huv hvw hwz hl').elim

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix

open Astra2.BenzenoidOneInterior.Geometry

/-- A local rule for one orientation and a base comparison extend to
all allowed orientations and any number of disjoint components. -/
theorem weighted_induction
    (hj : ∀ H : Finset Cell, IsBenzenoid H → ∀ a b : ℤ,
      closedFullCluster H (fiveAt a b) →
      (∀ P : Finset Cell, P ⊆ H → P.card < H.card → IsBenzenoid P → GoodLoadedBody P) →
      GoodLoadedBody H)
    (hb : ∀ H : Finset Cell, IsBenzenoid H → allFourClosed H → GoodLoadedBody H)
    (H : Finset Cell) (hB : IsBenzenoid H)
    (hc : extensionsClosed H) (hn : noLongArm H) : GoodLoadedBody H := by
  induction hm : H.card using Nat.strong_induction_on generalizing H with
  | _ m ih =>
    by_cases hf : allFourClosed H
    · exact hb H hB hf
    obtain ⟨e,a,b,hf'⟩ := select_fork hc hn hf
    apply e.good_back H
    apply hj _ (e.benzenoid hB) a b hf'
    intro P hsub hlt hP
    have hs := e.smaller hsub hc hn
    have hcard := Finset.card_image_of_injective H e.cell.injective
    have hlt' : P.card < m := by rw [←hm,←hcard]; exact hlt
    exact ih P.card hlt' P hP hs.1 hs.2 rfl

/-- The unweighted specialization of the loaded determinant comparison,
followed by the finite Coulson integral. -/
theorem energy_of_loaded {H : Finset Cell} (HG : GoodLoadedBody H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  let W : Vertex → Vertex→ℝ := fun _ _=>1
  let r : Vertex→ℝ := fun _=>1
  have hc : coreProtected H W r := by
    intro a b s he
    exact ⟨by simp [unloadedAt,W,r],fun _=>by simp [unloadedAt,W,r]⟩
  have Hgood := HG
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb' : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift,←unweighted_loaded_eq_physical,←unweighted_loaded_eq_physical]
    exact Hgood θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
      (by simp) r r (by simp [r]) (by simp) hc hc _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb']
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb' t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidOneInterior.Geometry

def straightFive (a b : ℤ) : Finset Vertex :=
  {(a,b,false),(a,b+1,true),(a,b+1,false),(a,b+2,true),(a,b+2,false)}

def bentFive (a b : ℤ) : Finset Vertex :=
  {(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b+1,false)}

/-- On the third orbit the two endpoints already force the missing corner.
The obstruction concerns closure, independently of the rest of the cells. -/
lemma missing_corner (K : Finset Cell) (a b : ℤ) :
    ¬ closedFullCluster K
      {(a,b-1,false),(a,b,true),(a,b,false),(a+1,b,true),(a+1,b-1,false)} := by
  intro hc
  have hu := hc.1 (a,b-1,false) (by simp)
  have hp := hc.1 (a+1,b-1,false) (by simp)
  let y : Vertex := (a+1,b-1,true)
  have hy : cellsOf y ⊆ K := by
    intro q hq
    have : q ∈ cellsOf (a,b-1,false) ∪ cellsOf (a+1,b-1,false) := by
      simp only [y,cellsOf,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hq ⊢
      tauto
    exact Finset.union_subset hu hp this
  have hbound := hc.2 (a,b-1,false) (by simp) y hy (by simp [y,Prod.mk.injEq])
  have hlink : lace (a,b-1,false) y := (lace_down a (b-1) y).mpr (.inr (.inr rfl))
  exact (by have h := hlink.2; omega : False)

/-- Normalize the middle three vertices. There are two choices at each
end after backtracking is excluded. Reflection identifies two of the
cases. The fourth case is ruled out by the lemma above. -/
theorem select_five_path {H : Finset Cell} (hc : extensionsClosed H)
    (hn : ¬ noLongArm H) :
    ∃ e : Auto, ∃ a b : ℤ,
      closedFullCluster (H.image e.cell) (straightFive a b) ∨
      closedFullCluster (H.image e.cell) (bentFive a b) := by
  unfold noLongArm at hn
  push Not at hn
  obtain ⟨u,v,w,z,p,hu,hv,hw,hz,hp,huw,hvz,hwp,hup,huv,hvw,hwz,hzp,_⟩ := hn
  obtain ⟨e,a,b,ev,ew,ez⟩ := orient_path_ordered v w z hvz hvw hwz
  have eu : e.vert u = (a,b-1,false) ∨ e.vert u = (a-1,b,false) := by
    have h := (e.lace_iff v u).mpr (lace_symm huv)
    rw [ev] at h
    exact ((lace_up a b _).mp h).resolve_left fun h' => huw (e.vert.injective (h'.trans ew.symm))
  have ep : e.vert p = (a+1,b,false) ∨ e.vert p = (a+1,b-1,false) := by
    have h := (e.lace_iff z p).mpr hzp
    rw [ez] at h
    rcases (lace_up (a+1) b _).mp h with h'|h'|h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact (hwp (e.vert.injective (ew.trans (by simpa using h'.symm)))).elim
  have huz : u ≠ z := by
    intro eq
    rw [eq,ez] at eu
    simp at eu
  have hpv : p ≠ v := by
    intro eq
    rw [eq,ev] at ep
    simp at ep
  have hout : p ∉ ({u,v,w,z}:Finset Vertex) := by
    simp [hup.symm,hpv,hwp.symm,hzp.1.symm]
  have hclosed := hc u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hout (.inr (.inr (.inr hzp)))
  rcases eu with eu|eu <;> rcases ep with ep|ep
  · refine ⟨e,a,b-1,.inr ?_⟩
    have h := e.closedCluster H _ hclosed
    simpa only [Finset.image_insert,Finset.image_singleton,eu,ev,ew,ez,ep,bentFive,sub_add_cancel] using h
  · have h := e.closedCluster H _ hclosed
    simp only [Finset.image_insert,Finset.image_singleton,eu,ev,ew,ez,ep] at h
    exact (missing_corner _ a b h).elim
  · refine ⟨e.trans swap,b,a-1,.inl ?_⟩
    have h := (e.trans swap).closedCluster H _ hclosed
    have h1 : a-1+1=a := by omega
    have h2 : a-1+2=a+1 := by omega
    have eq : ({u,v,w,z,p} : Finset Vertex).image (e.trans swap).vert = straightFive b (a-1) := by
      change ({u,v,w,z,p} : Finset Vertex).image (swap.vert ∘ e.vert) = _
      rw [← Finset.image_image]
      simp only [Finset.image_insert,Finset.image_singleton,eu,ev,ew,ez,ep,straightFive,h1,h2]
      rfl
    rw [eq] at h
    exact h
  · let c := -1-a-b
    refine ⟨e.trans shear,c,b-1,.inr ?_⟩
    have h := (e.trans shear).closedCluster H _ hclosed
    have eq : ({u,v,w,z,p} : Finset Vertex).image (e.trans shear).vert = bentFive c (b-1) := by
      change ({u,v,w,z,p} : Finset Vertex).image (shear.vert ∘ e.vert) = _
      have yu : shear.vert (a-1,b,false)=(c+1,b,false) := by simp [shear,shearVert,c] <;> omega
      have yv : shear.vert (a,b,true)=(c+1,b,true) := by simp [shear,shearVert,c] <;> omega
      have yw : shear.vert (a,b,false)=(c,b,false) := rfl
      have yz : shear.vert (a+1,b,true)=(c,b,true) := by simp [shear,shearVert,c] <;> omega
      have yp : shear.vert (a+1,b-1,false)=(c,b-1,false) := by simp [shear,shearVert,c] <;> omega
      rw [← Finset.image_image]
      ext x
      simp only [Finset.image_insert,Finset.image_singleton,eu,ev,ew,ez,ep,bentFive,
        sub_add_cancel,yu,yv,yw,yz,yp,Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [eq] at h
    exact h

theorem Auto.five_smaller (e : Auto) {H P : Finset Cell} (hP : P ⊆ H.image e.cell)
    (hc : extensionsClosed H) :
    extensionsClosed P := by
  have up (x : Vertex) (hx : cellsOf (e.vert x) ⊆ P) : cellsOf x ⊆ H :=
    (e.full_iff H x).mp (hx.trans hP)
  have lift (x y : Vertex) (hxy : e.vert x ≠ e.vert y) : x ≠ y :=
    fun h => hxy (congrArg e.vert h)
  intro u v w z p
  obtain ⟨u,rfl⟩ := e.vert.surjective u
  obtain ⟨v,rfl⟩ := e.vert.surjective v
  obtain ⟨w,rfl⟩ := e.vert.surjective w
  obtain ⟨z,rfl⟩ := e.vert.surjective z
  obtain ⟨p,rfl⟩ := e.vert.surjective p
  intro hu hv hw hz hp huw hvz huz huv hvw hwz hnot hl
  have hpn : p ∉ ({u,v,w,z}:Finset Vertex) := by
    simpa [e.vert.injective.eq_iff] using hnot
  simp only [e.lace_iff] at hl
  have ht := hc u v w z p (up u hu) (up v hv) (up w hw) (up z hz) (up p hp)
    (lift _ _ huw) (lift _ _ hvz) (lift _ _ huz)
    ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw) ((e.lace_iff _ _).mp hwz) hpn hl
  have he := e.closedCluster H _ ht
  simp only [Finset.image_insert,Finset.image_singleton] at he
  refine ⟨?_,fun x hx y hy hnot => he.2 x hx y (hy.trans hP) hnot⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption

/-- Compare each of the two shapes in one orientation. The hypotheses
for the smaller regions use the weighted conclusion on proper subsets. -/
def pathRule (family : ℤ → ℤ → Finset Vertex) : Prop :=
  ∀ H : Finset Cell, IsBenzenoid H → ∀ a b : ℤ,
    closedFullCluster H (family a b) →
    (∀ P : Finset Cell, P ⊆ H → P.card < H.card → IsBenzenoid P → GoodLoadedBody P) →
    GoodLoadedBody H

theorem paths_weighted (hj : pathRule straightFive) (hk : pathRule bentFive)
    (hb : ∀ H : Finset Cell, IsBenzenoid H → extensionsClosed H → noLongArm H →
      GoodLoadedBody H)
    (H : Finset Cell) (hB : IsBenzenoid H) (hc : extensionsClosed H) : GoodLoadedBody H := by
  induction hm : H.card using Nat.strong_induction_on generalizing H with
  | _ m ih =>
    by_cases hn : noLongArm H
    · exact hb H hB hc hn
    obtain ⟨e,a,b,hor⟩ := select_five_path hc hn
    apply e.good_back H
    have step (P : Finset Cell) (hsub : P ⊆ H.image e.cell)
        (hlt : P.card < (H.image e.cell).card) (hP : IsBenzenoid P) : GoodLoadedBody P := by
      have hcard := Finset.card_image_of_injective H e.cell.injective
      have hlt' : P.card < m := by rw [←hm,←hcard]; exact hlt
      exact ih P.card hlt' P hP (e.five_smaller hsub hc) rfl
    rcases hor with h|h
    · exact hj _ (e.benzenoid hB) a b h step
    · exact hk _ (e.benzenoid hB) a b h step

theorem paths_energy (hj : pathRule straightFive) (hk : pathRule bentFive)
    (hb : ∀ H : Finset Cell, IsBenzenoid H → extensionsClosed H → noLongArm H →
      GoodLoadedBody H)
    (H : Finset Cell) (hB : IsBenzenoid H) (hc : extensionsClosed H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) :=
  energy_of_loaded (paths_weighted hj hk hb H hB hc) θ hθ

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end
