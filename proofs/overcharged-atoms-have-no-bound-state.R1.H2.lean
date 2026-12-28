import OMAReductions.R_overcharged_atoms_have_no_bound_state_R1
import Mathlib

-- Step overcharged-atoms-have-no-bound-state.R1.H2: hypothesis H2 of reduction overcharged-atoms-have-no-bound-state.R1
-- Credit: @bigdog69-lab

/-!
# Weighted virial inequality for a weak atomic eigenfunction

This is the analytic H2 input of R1, following the multiplier argument of
Lenzmann and Lewin (arXiv:1207.6898, Section 4.2). See also Nam
(arXiv:2206.15393, Theorem 6). No claim is made here about H3.

* For each spin component the Hardy bound puts the potential times
  the wave function in L². Mollify all three entries of the tuple
  (value, gradient, potential times value), retaining the exact equation.
* Test a divergence identity with compact support. The second derivatives
  cancel before taking the limit in the resulting quadratic expression.
* Regularize the radial field at both zero and infinity. With
  s = sqrt (|z|² + d²), use v(z) = s z / (1 + d² s²) and w(z) = z / s.
  The strain is nonnegative. A square completion gives nonnegative
  kinetic energy in the limit d → 0.
* With d fixed, remove the support cutoff and the independent regularization
  of the Coulomb potential. Then let d → 0. Two lower-limit arguments
  give both the inequality and integrability of the expression in H2.
  The estimates use an auxiliary Coulomb potential with charge -(Z+1).
-/

/- The Hardy inequality, convolution and approximation lemmas below
are from the H1 proof by @derek1403, PR #392164. They are used here
with the same weak derivative and the same Lebesgue measure. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/591d8329d8ba0ba9c4071f61550686292068747c/proofs/overcharged-atoms-have-no-bound-state.R1.H1.lean (via LTS Wiki)
namespace OverchargedVirial

open BigOperators MeasureTheory Filter Topology
open scoped Pointwise
open OMA.S_overcharged_atoms_have_no_bound_state

/-! ### Section 0: Basic volume, finrank, and L2 utilities -/

private instance config_isNegInvariant (N : ℕ) : (volume : Measure (Fin N → E3)).IsNegInvariant := by
  constructor
  ext s hs
  change (Measure.map Neg.neg volume) s = volume s
  rw [Measure.map_apply measurable_neg hs]
  have hpre : Neg.neg ⁻¹' s = (-1 : ℝ) • s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0),
      inv_neg, inv_one, neg_smul, one_smul]
  rw [hpre, Measure.addHaar_smul]
  simp

private instance config_regular (N : ℕ) : (volume : Measure (Fin N → E3)).Regular := by
  let e1 : (Fin N × Fin 3 → ℝ) ≃ₜ (Fin N → Fin 3 → ℝ) :=
    { toFun := fun f i j => f (i, j)
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi (fun i => continuous_pi (fun j => continuous_apply (i, j)))
      continuous_invFun := continuous_pi (fun p => (continuous_apply p.2).comp (continuous_apply p.1)) }
  let e2 : (Fin N → Fin 3 → ℝ) ≃ₜ (Fin N → E3) :=
    Homeomorph.piCongrRight (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph)
  let e : (Fin N × Fin 3 → ℝ) ≃ₜ (Fin N → E3) := e1.trans e2
  have hmap1 : Measure.map e1.symm volume = volume := by
    symm
    apply Measure.pi_eq
    intro t ht
    rw [Measure.map_apply e1.symm.continuous.measurable (MeasurableSet.univ_pi ht)]
    have hpre : e1.symm ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun i : Fin N => Set.univ.pi (fun j : Fin 3 => t (i, j))) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
      rfl
    rw [hpre, show (volume : Measure (Fin N → Fin 3 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    calc ∏ i : Fin N, volume (Set.univ.pi (fun j : Fin 3 => t (i, j)))
        = ∏ i : Fin N, ∏ j : Fin 3, volume (t (i, j)) := by
            apply Finset.prod_congr rfl; intro i _
            exact Measure.pi_pi (fun _ : Fin 3 => volume) (fun j => t (i, j))
      _ = ∏ p : Fin N × Fin 3, volume (t p) :=
          (Fintype.prod_prod_type (fun p : Fin N × Fin 3 => volume (t p))).symm
  have hmap1' : Measure.map e1 volume = volume := by
    calc Measure.map e1 volume
        = Measure.map e1 (Measure.map e1.symm volume) := by rw [hmap1]
      _ = Measure.map (e1 ∘ e1.symm) volume :=
          Measure.map_map e1.continuous.measurable e1.symm.continuous.measurable
      _ = volume := by simp [Function.comp_def]
  have hmap2 : Measure.map e2 volume = volume := by
    have hmp_l := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin N => (volume : Measure (Fin 3 → ℝ)))
      (f := fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm)
      (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.aemeasurable)
    have h2 : Measure.map ((EuclideanSpace.equiv (Fin 3) ℝ).symm) (volume : Measure (Fin 3 → ℝ)) = volume :=
      hmp_l.map_eq
    change Measure.map (fun x : Fin N → Fin 3 → ℝ => fun i : Fin N =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (x i)) (Measure.pi (fun _ => volume)) =
      Measure.pi (fun _ => volume)
    simpa [h2] using h1
  have hmap : Measure.map e volume = volume := by
    rw [show (e : (Fin N × Fin 3 → ℝ) → (Fin N → E3)) = e2 ∘ e1 from rfl,
      ← Measure.map_map e2.continuous.measurable e1.continuous.measurable, hmap1', hmap2]
  rw [← hmap]
  exact Measure.Regular.map e

lemma finrank_config (N : ℕ) : Module.finrank ℝ (Fin N → E3) = 3 * N := by
  rw [Module.finrank_pi_fintype]
  have h3 : Module.finrank ℝ E3 = 3 := by
    simp [E3, finrank_euclideanSpace]
  simp [h3, mul_comm]

lemma volume_univ_e3 : volume (Set.univ : Set E3) = ⊤ := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 : volume (Set.univ : Set E3) = volume (Set.univ : Set (Fin 3 → ℝ)) :=
    hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [h1, show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => volume) from rfl,
    Measure.pi_univ]
  simp

lemma volume_univ_config {N : ℕ} (hN : 1 ≤ N) :
    volume (Set.univ : Set (Fin N → E3)) = ⊤ := by
  rw [show (volume : Measure (Fin N → E3)) = Measure.pi (fun _ : Fin N => volume) from rfl,
    Measure.pi_univ]
  simp [Finset.prod_const, show N ≠ 0 by omega]

lemma volume_singleton_zero_e3 : volume ({0} : Set E3) = 0 := by
  have hsub : ({0} : Set E3) = ((⊥ : Submodule ℝ E3) : Set E3) := by
    ext x; simp
  rw [hsub]
  apply Measure.addHaar_submodule
  intro htop
  have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ (⊥ : Submodule ℝ E3) :=
    htop.symm ▸ Submodule.mem_top
  simp at hmem

lemma lintegral_comp_smul_config {N : ℕ} {c : ℝ} (hc : 0 < c)
    (f : (Fin N → E3) → ENNReal) (hf : AEMeasurable f volume) :
    ∫⁻ x : Fin N → E3, f (c • x) = ENNReal.ofReal (c ^ (3 * N))⁻¹ * ∫⁻ x : Fin N → E3, f x := by
  have hmap : Measure.map (fun x : Fin N → E3 => c • x) volume =
      ENNReal.ofReal (c ^ (3 * N))⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul c) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : Fin N → E3 => c • x) ⁻¹' s = c⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx; exact ⟨c • x, hx, by simp [smul_smul, hc.ne']⟩
      · rintro ⟨y, hy, rfl⟩; simpa [smul_smul, hc.ne'] using hy
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le), finrank_config,
      inv_pow]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Fin N → E3)) hc.ne'
  have hmap_ae : AEMeasurable f (Measure.map (fun x : Fin N → E3 => c • x) volume) := by
    rw [hmap]
    exact hf.smul_measure _
  calc ∫⁻ x : Fin N → E3, f (c • x)
      = ∫⁻ x : Fin N → E3, f x ∂(Measure.map (fun x : Fin N → E3 => c • x) volume) :=
        (lintegral_map' hmap_ae (measurable_const_smul c).aemeasurable).symm
    _ = ∫⁻ x : Fin N → E3, f x ∂(ENNReal.ofReal (c ^ (3 * N))⁻¹ • volume) := by rw [hmap]
    _ = ENNReal.ofReal (c ^ (3 * N))⁻¹ * ∫⁻ x : Fin N → E3, f x := by
        rw [lintegral_smul_measure, smul_eq_mul]

lemma memLp_two_of_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hmeas : AEStronglyMeasurable f μ)
    (hlt : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ < ⊤) :
    MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨(hmeas.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => sq_nonneg ‖f x‖))]
  exact hlt

lemma lintegral_ofReal_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have h1 := ofReal_integral_norm_eq_lintegral_enorm hint
  have h2 : ∫⁻ x, ‖(‖f x‖ ^ 2)‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  rw [← h2, ← h1]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => Real.norm_of_nonneg (sq_nonneg _))

lemma norm_integral_star_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, star (f x) * g x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate 2 2 := by
    constructor <;> norm_num
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hconj (h2.symm ▸ hf) (h2.symm ▸ hg)
  have hcast : ∀ x, ‖star (f x) * g x‖ = ‖f x‖ * ‖g x‖ := fun x => by
    rw [norm_mul, norm_star]
  have hpow : ∀ h : α → ℂ, (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
      Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := fun h => by
    rw [Real.sqrt_eq_rpow]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by norm_cast)
  calc ‖∫ x, star (f x) * g x ∂μ‖
      ≤ ∫ x, ‖star (f x) * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_congr_ae (Eventually.of_forall hcast)
    _ ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
          (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := hcs
    _ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by rw [hpow, hpow]

lemma integrable_star_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => star (f x) * g x) μ := by
  have hstar : MemLp (fun x => star (f x)) 2 μ := by
    refine ⟨hf.aestronglyMeasurable.star, ?_⟩
    rw [eLpNorm_congr_norm_ae (f := fun x => star (f x)) (g := f)
      (Eventually.of_forall (fun x => norm_star (f x)))]
    exact hf.eLpNorm_lt_top
  exact hstar.integrable_mul hg

lemma sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

lemma sq_add3_le_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma integral_norm_sq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ x, ‖f x - h x‖ ^ 2 ∂μ ≤
      2 * (∫ x, ‖f x - g x‖ ^ 2 ∂μ + ∫ x, ‖g x - h x‖ ^ 2 ∂μ) := by
  have h1 : Integrable (fun x => ‖f x - h x‖ ^ 2) μ := (hf.sub hh).norm.integrable_sq
  have h2 : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have h3 : Integrable (fun x => ‖g x - h x‖ ^ 2) μ := (hg.sub hh).norm.integrable_sq
  rw [← integral_add h2 h3, ← integral_const_mul]
  apply integral_mono h1 ((h2.add h3).const_mul 2)
  intro x
  have htri : ‖f x - h x‖ ≤ ‖f x - g x‖ + ‖g x - h x‖ := by
    calc ‖f x - h x‖ = ‖(f x - g x) + (g x - h x)‖ := by congr 1; ring
      _ ≤ ‖f x - g x‖ + ‖g x - h x‖ := norm_add_le _ _
  have hsq : ‖f x - h x‖ ^ 2 ≤ (‖f x - g x‖ + ‖g x - h x‖) ^ 2 := by
    nlinarith [norm_nonneg (f x - h x)]
  exact hsq.trans (sq_add_le_two _ _)

lemma sqrt_integral_norm_sq_triangle {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hIf : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have hIg : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.norm.integrable_sq
  have hId : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have hIprod : Integrable (fun x => ‖f x - g x‖ * ‖g x‖) μ :=
    (hf.sub hg).norm.integrable_mul hg.norm
  have hle : ∫ x, ‖f x‖ ^ 2 ∂μ ≤
      ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ + ∫ x, ‖g x‖ ^ 2 ∂μ := by
    have hsum_eq : ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ + ∫ x, ‖g x‖ ^ 2 ∂μ =
        ∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖) + ‖g x‖ ^ 2) ∂μ := by
      have h1 : ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ =
          ∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖)) ∂μ := by
        rw [← integral_const_mul 2]
        exact (integral_add hId (hIprod.const_mul 2)).symm
      rw [h1]
      exact (integral_add (hId.add (hIprod.const_mul 2)) hIg).symm
    rw [hsum_eq]
    apply integral_mono hIf ((hId.add (hIprod.const_mul 2)).add hIg)
    intro x
    dsimp only [Pi.add_apply]
    have htri : ‖f x‖ ≤ ‖f x - g x‖ + ‖g x‖ := by
      calc ‖f x‖ = ‖(f x - g x) + g x‖ := by congr 1; ring
        _ ≤ ‖f x - g x‖ + ‖g x‖ := norm_add_le _ _
    nlinarith [norm_nonneg (f x), htri]
  have hcs : ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h0 := integral_mul_norm_le_Lp_mul_Lq hconj (h2.symm ▸ (hf.sub hg)) (h2.symm ▸ hg)
    have hpow : ∀ h : α → ℂ, (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
        Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := fun h => by
      rw [Real.sqrt_eq_rpow]; congr 1; apply integral_congr_ae
      exact Eventually.of_forall (fun x => by norm_cast)
    rwa [hpow, hpow] at h0
  have hnn1 : 0 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hnn2 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hsq : ∫ x, ‖f x‖ ^ 2 ∂μ ≤
      (Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) ^ 2 := by
    nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

lemma tendsto_integral_norm_sq_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn : ℕ → α → ℂ} {f : α → ℂ} (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (ht : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, ‖fn k x‖ ^ 2 ∂μ) atTop (nhds (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
  have hsqrt_fn : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ)) atTop
      (nhds (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ))) := by
    rw [Metric.tendsto_atTop] at hsqrt ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsqrt ε hε
    refine ⟨K, fun k hk => ?_⟩
    have hd : Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) < ε := by
      have := hK k hk
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using this
    have h1 := sqrt_integral_norm_sq_triangle (hfn k) hf
    have h2 := sqrt_integral_norm_sq_triangle hf (hfn k)
    have hsym : ∫ x, ‖f x - fn k x‖ ^ 2 ∂μ = ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp; rw [norm_sub_rev])
    rw [hsym] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hsq := (continuous_pow 2).continuousAt.tendsto.comp hsqrt_fn
  simpa [Function.comp_def, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using hsq

lemma tendsto_integral_star_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn : ℕ → α → ℂ} {f g : α → ℂ} (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (ht : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, star (fn k x) * g x ∂μ) atTop (nhds (∫ x, star (f x) * g x ∂μ)) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
    simpa using h1.mul_const (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hsqrt)
  rw [← integral_sub (integrable_star_mul (hfn k) hg) (integrable_star_mul hf hg)]
  have heq : (fun x => star (fn k x) * g x - star (f x) * g x) =
      (fun x => star ((fn k - f) x) * g x) := by
    ext x; simp [sub_mul]
  rw [heq]
  exact norm_integral_star_mul_le ((hfn k).sub hf) hg

lemma tendsto_integral_star_mul_both {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn gn : ℕ → α → ℂ} {f g : α → ℂ}
    (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (hgn : ∀ k, MemLp (gn k) 2 μ) (hg : MemLp g 2 μ)
    (htf : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0))
    (htg : Tendsto (fun k => ∫ x, ‖gn k x - g x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, star (fn k x) * gn k x ∂μ) atTop
      (nhds (∫ x, star (f x) * g x ∂μ)) := by
  have hfn_norm : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ)) atTop
      (nhds (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_integral_norm_sq_of_l2 hfn hf htf)
  have hbd : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖gn k x - g x‖ ^ 2 ∂μ) +
      Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    have hg_sq : Tendsto (fun k => Real.sqrt (∫ x, ‖gn k x - g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htg
    have hf_sq : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htf
    simpa using (hfn_norm.mul hg_sq).add (hf_sq.mul_const _)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hbd)
  rw [← integral_sub (integrable_star_mul (hfn k) (hgn k)) (integrable_star_mul hf hg)]
  have hsplit : (fun x => star (fn k x) * gn k x - star (f x) * g x) =
      (fun x => star (fn k x) * (gn k - g) x + star ((fn k - f) x) * g x) := by
    ext x; simp [mul_sub, sub_mul]
  have hadd_eq : ∫ x, (star (fn k x) * (gn k - g) x + star ((fn k - f) x) * g x) ∂μ =
      ∫ x, star (fn k x) * (gn k - g) x ∂μ + ∫ x, star ((fn k - f) x) * g x ∂μ :=
    integral_add (integrable_star_mul (hfn k) ((hgn k).sub hg))
      (integrable_star_mul ((hfn k).sub hf) hg)
  rw [hsplit, hadd_eq]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_integral_star_mul_le (hfn k) ((hgn k).sub hg))
      (norm_integral_star_mul_le ((hfn k).sub hf) hg))

lemma integral_norm_sq_pos_of_not_ae_zero {N : ℕ} {f : (Fin N → E3) → ℂ}
    (hmem : MemLp f 2) (hne : ¬ f =ᵐ[volume] 0) :
    0 < ∫ x : Fin N → E3, ‖f x‖ ^ 2 := by
  have hint : Integrable (fun x : Fin N → E3 => ‖f x‖ ^ 2) := hmem.norm.integrable_sq
  have hnn : 0 ≤ᵐ[volume] fun x : Fin N → E3 => ‖f x‖ ^ 2 :=
    Eventually.of_forall (fun _ => sq_nonneg _)
  have hge : 0 ≤ ∫ x : Fin N → E3, ‖f x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    have hae0 : (fun x : Fin N → E3 => ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
    apply hne
    filter_upwards [hae0] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · exact hpos

/-! ### Section 1: 3D Hardy inequality for C_c^1(E3, C) and slices -/

lemma integral_fderiv_single_eq_zero {h : E3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (a : Fin 3) :
    ∫ x : E3, fderiv ℝ h x (EuclideanSpace.single a 1) = 0 := by
  let ea : E3 := EuclideanSpace.single a 1
  have hdf_cont : Continuous (fun x : E3 => fderiv ℝ h x ea) :=
    ((hh.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const
  have hdf_supp : HasCompactSupport (fun x : E3 => fderiv ℝ h x ea) := hsupp.fderiv_apply ℝ ea
  have hdf_int : Integrable (fun x : E3 => fderiv ℝ h x ea) volume :=
    hdf_cont.integrable_of_hasCompactSupport hdf_supp
  let e1 : (Fin 3 → ℝ) ≃ᵐ E3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm e1.symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ E3 := e2.symm.trans e1
  have hmp : MeasurePreserving e volume volume := hmp1.comp (hmp2.symm e2)
  have hpull : ∫ x : E3, fderiv ℝ h x ea =
      ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ h (e p) ea := (hmp.integral_comp' (g := fun x => fderiv ℝ h x ea)).symm
  rw [hpull]
  have hint_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ h (e p) ea) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hdf_int
  change ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ h (e p) ea ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hint_p]
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : E3)
  have hR_pos : 0 < max R 1 := by positivity
  let R' : ℝ := max R 1
  have hzero_out : ∀ x : E3, R' ≤ ‖x‖ → h x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb : dist x 0 < R := Metric.mem_ball.mp (hR hmem)
    rw [dist_zero_right] at hb
    have : R ≤ R' := le_max_left R 1
    linarith
  have hd_zero_out : ∀ x : E3, R' ≤ ‖x‖ → fderiv ℝ h x ea = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ h z ea)
    intro hmem
    have hmem' : x ∈ tsupport h := tsupport_fderiv_apply_subset ℝ ea hmem
    have hb : dist x 0 < R := Metric.mem_ball.mp (hR hmem')
    rw [dist_zero_right] at hb
    have : R ≤ R' := le_max_left R 1
    linarith
  have hinner : ∀ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea = 0 := by
    intro y
    let γ : ℝ → E3 := fun t => e (t, y)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • ea := by
      intro t
      ext b
      change (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) b =
        (a.insertNth (α := fun _ : Fin 3 => ℝ) 0 y) b + t * (EuclideanSpace.single a 1) b
      by_cases hb : b = a
      · subst hb; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ea t := by
      intro t
      have heq : γ = fun s => γ 0 + s • ea := funext hγ_eq
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => s • ea) ((1 : ℝ) • ea) t :=
        (hasDerivAt_id t).smul_const ea
      simpa using h1.const_add (γ 0)
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => h (γ s)) (fderiv ℝ h (γ t) ea) t := by
      intro t
      exact (hh.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖γ t‖ := by
      intro t
      have hcoord : (γ t) a = t := by
        change (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) a = t
        simp [Fin.insertNth_apply_same]
      calc |t| = Real.sqrt (((γ t) a) ^ 2) := by rw [hcoord, Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (∑ b : Fin 3, ((γ t) b) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg ((γ t) b)) (Finset.mem_univ a))
        _ = ‖γ t‖ := by simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    have hsupp_t : ∀ t : ℝ, t ∉ Set.Ioc (-R') R' → fderiv ℝ h (γ t) ea = 0 := by
      intro t ht
      apply hd_zero_out
      have hge : R' ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact hge.trans (hnorm_ge t)
    have hcont_t : Continuous (fun t : ℝ => fderiv ℝ h (γ t) ea) :=
      hdf_cont.comp (by
        have heq : γ = fun s => γ 0 + s • ea := funext hγ_eq
        rw [heq]; fun_prop)
    have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ)) hsupp_t
    rw [← h1, ← intervalIntegral.integral_of_le (by linarith : -R' ≤ R'),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp_deriv t)
        (hcont_t.intervalIntegrable _ _)]
    have hpos_z : h (γ R') = 0 := hzero_out _ (by
      have := hnorm_ge R'; rwa [abs_of_pos hR_pos] at this)
    have hneg_z : h (γ (-R')) = 0 := hzero_out _ (by
      have := hnorm_ge (-R'); rwa [abs_neg, abs_of_pos hR_pos] at this)
    rw [hpos_z, hneg_z, sub_self]
  calc ∫ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea
      = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea := rfl
    _ = ∫ _y : Fin 2 → ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => hinner y)
    _ = 0 := by simp

lemma hardy_3d_eps {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      4 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
  let r2 : E3 → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  have hr2_pos : ∀ x : E3, 0 < r2 x := fun x => by dsimp [r2]; positivity
  have hr2_cd : ContDiff ℝ 1 r2 := by
    have hnorm : r2 = fun x : E3 => (∑ b : Fin 3, (x b) ^ 2) + ε ^ 2 := by
      ext x; simp [r2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact (ContDiff.sum (fun b _ => ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff).pow 2)).add contDiff_const
  let w : Fin 3 → E3 → ℝ := fun a x => x a / r2 x
  have hw_cd : ∀ a : Fin 3, ContDiff ℝ 1 (w a) := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.div hr2_cd (fun x => (hr2_pos x).ne')
  have hw_deriv : ∀ (a : Fin 3) (x : E3),
      fderiv ℝ (w a) x (EuclideanSpace.single a 1) = (r2 x - 2 * (x a) ^ 2) / (r2 x) ^ 2 := by
    intro a x
    let ea : E3 := EuclideanSpace.single a 1
    have hγ : HasDerivAt (fun t : ℝ => x + t • ea) ea 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • ea) ((1 : ℝ) • ea) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const ea
      simpa using h1.const_add x
    have h1 : HasDerivAt (fun t : ℝ => w a (x + t • ea)) (fderiv ℝ (w a) x ea) 0 := by
      have hdf := ((hw_cd a).differentiable (by norm_num) (x + (0 : ℝ) • ea)).hasFDerivAt
      have hcomp := hdf.comp_hasDerivAt 0 hγ
      convert hcomp using 1
      all_goals first | rfl | (rw [zero_smul, add_zero]) | exact Subsingleton.elim _ _
    have heq : (fun t : ℝ => w a (x + t • ea)) =
        (fun t : ℝ => (x a + t) / (r2 x + 2 * x a * t + t ^ 2)) := by
      ext t
      have hxa : (x + t • ea) a = x a + t := by simp [ea]
      have hsum : r2 (x + t • ea) = r2 x + 2 * x a * t + t ^ 2 := by
        have hdiff : ∑ b : Fin 3, ((x + t • ea) b) ^ 2 - ∑ b : Fin 3, (x b) ^ 2 =
            2 * x a * t + t ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ b : Fin 3, (x.ofLp b + t * ea.ofLp b) ^ 2 - (x.ofLp b) ^ 2 =
              if b = a then 2 * x.ofLp a * t + t ^ 2 else 0 := by
            intro b
            by_cases hb : b = a
            · subst hb; simp [ea]; ring
            · simp [ea, hb]
          change ∑ b : Fin 3, ((x.ofLp b + t * ea.ofLp b) ^ 2 - (x.ofLp b) ^ 2) = _
          simp [hterm]
        simp only [r2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hdiff ⊢
        linarith
      simp [w, hxa, hsum]
    have hnum : HasDerivAt (fun t : ℝ => x a + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x a)
    have hden : HasDerivAt (fun t : ℝ => r2 x + 2 * x a * t + t ^ 2) (2 * x a) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * x a * t) (2 * x a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * x a)
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have hd12 := (hd1.const_add (r2 x)).add hd2
      rwa [add_zero] at hd12
    have h2 : HasDerivAt (fun t : ℝ => (x a + t) / (r2 x + 2 * x a * t + t ^ 2))
        ((1 * r2 x - x a * (2 * x a)) / (r2 x) ^ 2) 0 := by
      have hdiv := hnum.div hden (by simpa using (hr2_pos x).ne')
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        one_mul] at hdiv
      convert hdiv using 1
      all_goals first | rfl | ring | exact Subsingleton.elim _ _
    rw [heq] at h1
    have huniq := h1.unique h2
    rw [huniq]
    ring
  let g : E3 → ℝ := fun x => ‖f x‖ ^ 2
  have hg_eq : g = fun x => (f x).re ^ 2 + (f x).im ^ 2 := by
    ext x
    dsimp [g]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hg_cd : ContDiff ℝ 1 g := by
    rw [hg_eq]
    have hre : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
    have him : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
    exact (hre.pow 2).add (him.pow 2)
  have hg_supp : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    intro x hx
    rw [Function.mem_support] at hx
    apply subset_tsupport
    intro h0
    apply hx
    simp [g, h0]
  have hg_deriv_bound : ∀ (a : Fin 3) (x : E3),
      |fderiv ℝ g x (EuclideanSpace.single a 1)| ≤
        2 * ‖f x‖ * ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ := by
    intro a x
    let ea : E3 := EuclideanSpace.single a 1
    let df : ℂ := fderiv ℝ f x ea
    have hre_d : HasFDerivAt (fun z => (f z).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    have him_d : HasFDerivAt (fun z => (f z).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    have hg_d := (hre_d.pow 2).add (him_d.pow 2)
    have hval : fderiv ℝ g x ea = 2 * ((f x).re * df.re + (f x).im * df.im) := by
      have hfd := hg_d.fderiv
      change fderiv ℝ ((fun x => (f x).re ^ 2) + fun x => (f x).im ^ 2) x = _ at hfd
      have hgeq : g = (fun x => (f x).re ^ 2) + fun x => (f x).im ^ 2 := hg_eq
      rw [hgeq, hfd]
      simp [df]
      ring
    rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : ((f x).re * df.re + (f x).im * df.im) ^ 2 ≤ (‖f x‖ * ‖df‖) ^ 2 := by
      simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg ((f x).re * df.im - (f x).im * df.re)]
    have hcs' : |(f x).re * df.re + (f x).im * df.im| ≤ ‖f x‖ * ‖df‖ := by
      nlinarith [abs_nonneg ((f x).re * df.re + (f x).im * df.im), norm_nonneg (f x),
        norm_nonneg df, mul_nonneg (norm_nonneg (f x)) (norm_nonneg df),
        sq_abs ((f x).re * df.re + (f x).im * df.im)]
    linarith
  have hibp : ∀ a : Fin 3,
      ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
        -∫ x : E3, fderiv ℝ g x (EuclideanSpace.single a 1) * w a x := by
    intro a
    let ea : E3 := EuclideanSpace.single a 1
    have hprod_cd : ContDiff ℝ 1 (fun x => g x * w a x) := hg_cd.mul (hw_cd a)
    have hprod_supp : HasCompactSupport (fun x => g x * w a x) := hg_supp.mul_right
    have hz := integral_fderiv_single_eq_zero hprod_cd hprod_supp a
    have hprod_rule : ∀ x : E3, fderiv ℝ (fun z => g z * w a z) x ea =
        g x * fderiv ℝ (w a) x ea + fderiv ℝ g x ea * w a x := by
      intro x
      have hd := (hg_cd.differentiable (by norm_num) x).hasFDerivAt.mul
        ((hw_cd a).differentiable (by norm_num) x).hasFDerivAt
      change fderiv ℝ (g * w a) x ea = _
      rw [hd.fderiv]
      simp [mul_comm, add_comm]
    have hI1 : Integrable (fun x : E3 => g x * fderiv ℝ (w a) x ea) volume :=
      (hg_cd.continuous.mul (((hw_cd a).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
        continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
    have hI2 : Integrable (fun x : E3 => fderiv ℝ g x ea * w a x) volume :=
      ((((hg_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).mul
        (hw_cd a).continuous)).integrable_of_hasCompactSupport (hg_supp.fderiv_apply ℝ ea).mul_right
    have hsum : (∫ x : E3, g x * fderiv ℝ (w a) x ea) + (∫ x : E3, fderiv ℝ g x ea * w a x) = 0 := by
      rw [← integral_add hI1 hI2]
      convert hz using 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => (hprod_rule x).symm)
    linarith
  have hI_int : Integrable (fun x : E3 => g x / r2 x) volume :=
    (hg_cd.continuous.div hr2_cd.continuous (fun x => (hr2_pos x).ne')).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport g (by intro h0; simp [h0] at hx))
  have hJ_int : ∀ a : Fin 3, Integrable (fun x : E3 => ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) volume :=
    fun a => ((((hf.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact (hsupp.fderiv_apply ℝ (EuclideanSpace.single a 1)).isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport _ (by intro h0; simp [h0] at hx))
  have hsum_int1 : ∀ a : Fin 3, Integrable (fun x : E3 => g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1)) volume :=
    fun a => (hg_cd.continuous.mul (((hw_cd a).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
      continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
  have hsum_int2 : ∀ a : Fin 3, Integrable (fun x : E3 => -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x)) volume :=
    fun a => ((((hg_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).mul
      (hw_cd a).continuous)).neg.integrable_of_hasCompactSupport
      ((hg_supp.fderiv_apply ℝ (EuclideanSpace.single a 1)).mul_right).neg
  have hlow : ∫ x : E3, g x / r2 x ≤
      ∑ a : Fin 3, ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hsum_int1 a)]
    apply integral_mono hI_int (integrable_finsetSum Finset.univ (fun a _ => hsum_int1 a))
    intro x
    dsimp only
    have hnorm_eq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hcalc : ∑ a : Fin 3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
        g x * (‖x‖ ^ 2 + 3 * ε ^ 2) / (r2 x) ^ 2 := by
      simp_rw [hw_deriv, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hnorm_eq]
      simp only [r2]
      ring
    rw [hcalc]
    have hrp := hr2_pos x
    rw [div_le_div_iff₀ hrp (pow_pos hrp 2)]
    dsimp [g, r2]
    nlinarith [sq_nonneg ‖f x‖, sq_nonneg ε,
      mul_nonneg (sq_nonneg ‖f x‖) (show 0 ≤ ‖x‖ ^ 2 + ε ^ 2 by positivity),
      mul_nonneg (sq_nonneg ‖f x‖) (sq_nonneg ε)]
  have hup : ∑ a : Fin 3, ∫ x : E3, -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) ≤
      (1 / 2 : ℝ) * (∫ x : E3, g x / r2 x) +
        2 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hsum_int2 a),
      ← integral_finsetSum Finset.univ (fun a _ => hJ_int a),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI_int.const_mul (1 / 2)) ((integrable_finsetSum Finset.univ (fun a _ => hJ_int a)).const_mul 2)]
    apply integral_mono (integrable_finsetSum Finset.univ (fun a _ => hsum_int2 a))
      ((hI_int.const_mul (1 / 2)).add ((integrable_finsetSum Finset.univ (fun a _ => hJ_int a)).const_mul 2))
    intro x
    have hterm : ∀ a : Fin 3,
        -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) ≤
          (1 / 2 : ℝ) * g x * ((x a) ^ 2 / (r2 x) ^ 2) +
            2 * ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
      intro a
      have h1 := neg_le_abs (fderiv ℝ g x (EuclideanSpace.single a 1) * w a x)
      rw [abs_mul] at h1
      have hwabs : |w a x| = |x a| / r2 x := by
        simp [w, abs_div, abs_of_pos (hr2_pos x)]
      have h2 := mul_le_mul_of_nonneg_right (hg_deriv_bound a x) (abs_nonneg (w a x))
      rw [hwabs] at h1 h2
      let A : ℝ := ‖f x‖ * |x a| / r2 x
      let B : ℝ := ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖
      have h3 : 2 * ‖f x‖ * B * (|x a| / r2 x) = 2 * A * B := by dsimp [A]; ring
      have h4 : 2 * A * B ≤ (1 / 2 : ℝ) * A ^ 2 + 2 * B ^ 2 := by
        nlinarith [sq_nonneg (A - 2 * B)]
      have h5 : A ^ 2 = g x * ((x a) ^ 2 / (r2 x) ^ 2) := by
        dsimp [A, g]; rw [div_pow, mul_pow, sq_abs]; ring
      rw [h5, ← mul_assoc] at h4
      linarith
    have hsum_le := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hterm a)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum] at hsum_le
    have hnorm_eq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq] at hsum_le
    have hfrac : ‖x‖ ^ 2 / (r2 x) ^ 2 ≤ 1 / r2 x := by
      have hrp := hr2_pos x
      rw [div_le_div_iff₀ (pow_pos hrp 2) hrp]
      dsimp [r2]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]
    have hg_nn : 0 ≤ (1 / 2 : ℝ) * g x := by dsimp [g]; positivity
    have hmul := mul_le_mul_of_nonneg_left hfrac hg_nn
    have hrew : (1 / 2 : ℝ) * g x * (1 / r2 x) = (1 / 2 : ℝ) * (g x / r2 x) := by ring
    dsimp only [Pi.add_apply]
    linarith
  have heq_ibp : ∑ a : Fin 3, ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
      ∑ a : Fin 3, ∫ x : E3, -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_neg, hibp a]
  change ∫ x : E3, g x / r2 x ≤ _
  linarith

lemma hardy_3d_cc1 {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) := by
  let fn : ℕ → E3 → ENNReal := fun k x =>
    ENNReal.ofReal (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
  have hmeas : ∀ k, Measurable (fn k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    exact ((hf.continuous.norm.pow 2).div
      ((continuous_norm.pow 2).add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos (one_div_pos.mpr (by positivity)) 2)).ne')).measurable
  have hmono : Monotone fn := by
    intro k₁ k₂ hk x
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_left (sq_nonneg _)
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos (one_div_pos.mpr (by positivity)) 2))
    have hle : (1 / ((k₂ : ℝ) + 1)) ^ 2 ≤ (1 / ((k₁ : ℝ) + 1)) ^ 2 := by
      have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
      have h2 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have h3 : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le h1 h2
      exact pow_le_pow_left₀ (by positivity) h3 2
    linarith
  have hae : (fun x : E3 => ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2)) =ᵐ[volume]
      (fun x : E3 => ⨆ k : ℕ, fn k x) := by
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by
      rw [ae_iff]; simpa using volume_singleton_zero_e3
    filter_upwards [hne0] with x hx
    have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hle : ∀ k : ℕ, fn k x ≤ ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) := fun k =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hxpos
        (by linarith [sq_nonneg (1 / ((k : ℝ) + 1))]))
    have htend : Tendsto (fun k : ℕ => fn k x) atTop (nhds (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      have hden : Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) atTop (nhds (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add h0
      exact tendsto_const_nhds.div hden hxpos.ne'
    exact le_antisymm
      (le_of_tendsto' htend (fun k => le_iSup (fun k => fn k x) k))
      (iSup_le hle)
  rw [lintegral_congr_ae hae, lintegral_iSup hmeas hmono]
  apply iSup_le
  intro k
  have hε : 0 < (1 / ((k : ℝ) + 1)) := by positivity
  have hbd := hardy_3d_eps hf hsupp hε
  have hint : Integrable (fun x : E3 => ‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) volume :=
    ((hf.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne')).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport f (by intro h0; simp [h0] at hx))
  have hof : ∫⁻ x : E3, fn k x =
      ENNReal.ofReal (∫ x : E3, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun x => by positivity))]
  rw [hof]
  exact ENNReal.ofReal_le_ofReal hbd

lemma hardy_slice_cc1 {N : ℕ} {φ : (Fin N → E3) → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (i : Fin N) (c : ({k : Fin N // k ≠ i} → E3) → E3)
    (hc_meas : Measurable c) :
    ∫⁻ x : Fin N → E3,
        ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
  let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
  let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
    letI : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
  have hmp_one : MeasurePreserving eqOne volume volume := by
    let : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
      (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
  let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
    (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
  have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
    have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
    have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
      hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
    have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
        @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
      congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
    have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
      refine ⟨eqSub.symm.measurable, ?_⟩
      show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
      rw [hvol_eq]
      exact hmp_sub.map_eq
    exact hmp_sub'.comp hmp_prod
  have hev_i : ∀ z y, ev (z, y) i = z := fun z y => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]
    rfl
  have hev_ne : ∀ z y (k : {k : Fin N // k ≠ i}), ev (z, y) k.val = y k := fun z y k => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]
    rfl
  have hev_add : ∀ z y (v : E3), ev (z + v, y) = ev (z, y) + Pi.single i v := by
    intro z y v
    funext k
    by_cases hk : k = i
    · subst hk; simp [hev_i, Pi.single_eq_same]
    · simp [hev_ne z y ⟨k, hk⟩, hev_ne (z + v) y ⟨k, hk⟩, Pi.single_eq_of_ne hk]
  have hmeas_lhs : Measurable (fun x : Fin N → E3 =>
      ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2)) := by
    apply ENNReal.measurable_ofReal.comp
    refine ((hφ.continuous.norm.pow 2).measurable).div ?_
    exact (((continuous_apply i).measurable.sub
      (hc_meas.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply k.val)))).norm).pow_const 2
  have hpull_l : ∫⁻ x : Fin N → E3,
        ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2) =
      ∫⁻ y : {k : Fin N // k ≠ i} → E3, ∫⁻ z : E3,
        ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) := by
    rw [← hmp_ev.lintegral_comp hmeas_lhs]
    change ∫⁻ p : E3 × ({k : Fin N // k ≠ i} → E3),
        (fun x => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2)) (ev p) ∂(volume.prod volume) = _
    rw [lintegral_prod
      (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
        ENNReal.ofReal (‖φ (ev p)‖ ^ 2 / ‖(ev p) i - c (fun k => (ev p) k.val)‖ ^ 2))
      (hmeas_lhs.comp hmp_ev.measurable).aemeasurable,
      lintegral_lintegral_swap
        (f := fun z y => ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖(ev (z, y)) i - c (fun k => (ev (z, y)) k.val)‖ ^ 2))
        (hmeas_lhs.comp hmp_ev.measurable).aemeasurable]
    apply lintegral_congr; intro y
    apply lintegral_congr; intro z
    simp [hev_i, hev_ne]
  have hslice_bd : ∀ y : {k : Fin N // k ≠ i} → E3,
      ∫⁻ z : E3, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) ≤
        ENNReal.ofReal 4 * ∑ a : Fin 3,
          ∫⁻ z : E3, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
    intro y
    let fy : E3 → ℂ := fun w => φ (ev (w + c y, y))
    have haff : ContDiff ℝ 1 (fun w : E3 => ev (w + c y, y)) := by
      have heq : (fun w : E3 => ev (w + c y, y)) =
          (fun w : E3 => ev (c y, y) + (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) w) := by
        ext w k
        by_cases hk : k = i
        · subst hk; simp [hev_i, add_comm]
        · simp [hev_ne _ _ ⟨k, hk⟩, Pi.single_eq_of_ne hk]
      rw [heq]
      exact contDiff_const.add (ContinuousLinearMap.contDiff _)
    have hfy_cd : ContDiff ℝ 1 fy := hφ.comp haff
    have hfy_supp : HasCompactSupport fy := by
      obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (max R 0 + ‖c y‖))
      intro w hw
      rw [Function.mem_support] at hw
      have hmem : ev (w + c y, y) ∈ tsupport φ := subset_tsupport φ hw
      have hdist : ‖ev (w + c y, y)‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hmem)
      have hnorm : ‖w + c y‖ ≤ ‖ev (w + c y, y)‖ := by
        simpa [hev_i] using norm_le_pi_norm (ev (w + c y, y)) i
      have htri : ‖w‖ ≤ ‖w + c y‖ + ‖c y‖ := by
        calc ‖w‖ = ‖(w + c y) - c y‖ := by congr 1; abel
          _ ≤ ‖w + c y‖ + ‖c y‖ := norm_sub_le _ _
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_left R 0]
    have hfy_deriv : ∀ (a : Fin 3) (w : E3),
        fderiv ℝ fy w (EuclideanSpace.single a 1) =
          fderiv ℝ φ (ev (w + c y, y)) (dir i a) := by
      intro a w
      have hlin : HasFDerivAt (fun u : E3 => ev (u + c y, y))
          (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) w := by
        have heq : (fun u : E3 => ev (u + c y, y)) =
            (fun u : E3 => ev (c y, y) +
              (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) u) := by
          ext u k
          by_cases hk : k = i
          · subst hk; simp [hev_i, add_comm]
          · simp [hev_ne _ _ ⟨k, hk⟩, Pi.single_eq_of_ne hk]
        rw [heq]
        simpa using (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i).hasFDerivAt.const_add (ev (c y, y))
      have hd := (hφ.differentiable (by norm_num) (ev (w + c y, y))).hasFDerivAt.comp w hlin
      change fderiv ℝ (φ ∘ fun u => ev (u + c y, y)) w _ = _
      rw [hd.fderiv]
      simp [dir, ContinuousLinearMap.single_apply]
    have hh3 := hardy_3d_cc1 hfy_cd hfy_supp
    have hshift_l : ∫⁻ z : E3, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) =
        ∫⁻ w : E3, ENNReal.ofReal (‖fy w‖ ^ 2 / ‖w‖ ^ 2) := by
      rw [← lintegral_add_right_eq_self (μ := volume)
        (fun z : E3 => ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2)) (c y)]
      apply lintegral_congr; intro w; simp [fy]
    have hshift_r : ∀ a : Fin 3,
        ∫⁻ w : E3, ENNReal.ofReal (‖fderiv ℝ fy w (EuclideanSpace.single a 1)‖ ^ 2) =
        ∫⁻ z : E3, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
      intro a
      simp_rw [hfy_deriv]
      exact lintegral_add_right_eq_self
        (fun z : E3 => ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2)) (c y)
    rw [hshift_l]
    refine hh3.trans_eq ?_
    have hJ_int : ∀ a : Fin 3,
        Integrable (fun w : E3 => ‖fderiv ℝ fy w (EuclideanSpace.single a 1)‖ ^ 2) volume :=
      fun a => ((((hfy_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hfy_supp.fderiv_apply ℝ _).isCompact
          intro w hw; rw [Function.mem_support] at hw
          exact subset_tsupport (fun x => fderiv ℝ fy x (EuclideanSpace.single a 1))
            (by intro h0; simp [h0] at hw))
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (fun _ => sq_nonneg _))]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    rw [ofReal_integral_eq_lintegral_ofReal (hJ_int a) (Eventually.of_forall (fun _ => sq_nonneg _)),
      hshift_r a]
  rw [hpull_l]
  calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2)
      ≤ ∫⁻ y, ENNReal.ofReal 4 * ∑ a : Fin 3,
          ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) :=
        lintegral_mono hslice_bd
    _ = ENNReal.ofReal 4 * ∑ a : Fin 3, ∫⁻ y, ∫⁻ z,
          ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
        intro a _
        have hma : Measurable (fun x : Fin N → E3 => ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2).measurable)
        exact ((hma.comp hmp_ev.measurable).comp measurable_swap).lintegral_prod_right'
    _ = ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (fun _ => sq_nonneg _))]
        congr 1
        apply Finset.sum_congr rfl; intro a _
        have hma : Measurable (fun x : Fin N → E3 => ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2).measurable)
        have hpull_r : ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) =
            ∫⁻ x : Fin N → E3, ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
          rw [← lintegral_lintegral_swap
            (f := fun z y => ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2))
            (hma.comp hmp_ev.measurable).aemeasurable,
            ← lintegral_prod
              (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => ENNReal.ofReal (‖fderiv ℝ φ (ev p) (dir i a)‖ ^ 2))
              (hma.comp hmp_ev.measurable).aemeasurable,
            hmp_ev.lintegral_comp hma]
        have hia : Integrable (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) volume :=
          ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
            (by
              apply HasCompactSupport.of_support_subset_isCompact (hsupp.fderiv_apply ℝ (dir i a)).isCompact
              intro x hx; rw [Function.mem_support] at hx
              exact subset_tsupport (fun x => fderiv ℝ φ x (dir i a)) (by intro h0; simp [h0] at hx))
        rw [hpull_r, ofReal_integral_eq_lintegral_ofReal hia (Eventually.of_forall (fun _ => sq_nonneg _))]

/-! ### Section 2: Translation continuity, mollification, and C_c^1 density in H^1 -/

lemma tendsto_l2_sub_right {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : MemLp f 2) :
    Tendsto (fun y : Fin N → E3 => ∫ x : Fin N → E3, ‖f (x - y) - f x‖ ^ 2) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη_pos : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr (by positivity)
  have heps_ne : ENNReal.ofReal (Real.sqrt (ε / 12)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨g, hgsupp, hglp, hgcont, hgmem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) heps_ne
  have hfg_sq : ∫ x : Fin N → E3, ‖f x - g x‖ ^ 2 ≤ ε / 12 := by
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := f - g) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    have h1 := hglp
    rw [heq] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    have hof_sq : ENNReal.ofReal (Real.sqrt (ε / 12)) ^ (2 : ℝ) = ENNReal.ofReal (ε / 12) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlhs : ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖f x - g x‖ ^ 2) := by
      change ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(f - g) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq (hf.sub hgmem)]
      apply lintegral_congr; intro x
      simp only [Pi.sub_apply]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hlhs, hof_sq] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  obtain ⟨R, hR⟩ := hgsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
  let K : Set (Fin N → E3) := Metric.closedBall 0 (max R 0 + 1)
  have hK_fin : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let volK : ℝ := (volume K).toReal
  have hguc : UniformContinuous g := hgsupp.uniformContinuous_of_continuous hgcont
  have hδg_pos : 0 < Real.sqrt (ε / (6 * (volK + 1))) := Real.sqrt_pos.mpr (by positivity)
  rw [Metric.uniformContinuous_iff] at hguc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hguc (Real.sqrt (ε / (6 * (volK + 1)))) hδg_pos
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (lt_min hδ₀_pos zero_lt_one)) ?_
  intro y hy
  have hy_lt : ‖y‖ < min δ₀ 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hy
  have hy_δ : ‖y‖ < δ₀ := lt_of_lt_of_le hy_lt (min_le_left _ _)
  have hy_1 : ‖y‖ < 1 := lt_of_lt_of_le hy_lt (min_le_right _ _)
  have hshift_f : MemLp (fun x : Fin N → E3 => f (x - y)) 2 :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hshift_g : MemLp (fun x : Fin N → E3 => g (x - y)) 2 :=
    hgmem.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hIfg : Integrable (fun x => ‖f x - g x‖ ^ 2) volume := (hf.sub hgmem).norm.integrable_sq
  have hIsfg : Integrable (fun x => ‖f (x - y) - g (x - y)‖ ^ 2) volume :=
    (hshift_f.sub hshift_g).norm.integrable_sq
  have hIg : Integrable (fun x => ‖g (x - y) - g x‖ ^ 2) volume :=
    (hshift_g.sub hgmem).norm.integrable_sq
  have hbd_pt : ∀ x, ‖f (x - y) - f x‖ ^ 2 ≤
      3 * (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) := by
    intro x
    have htri : ‖f (x - y) - f x‖ ≤
        ‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖ := by
      calc ‖f (x - y) - f x‖
          = ‖(f (x - y) - g (x - y)) + (g (x - y) - g x) + (g x - f x)‖ := by congr 1; ring
        _ ≤ ‖(f (x - y) - g (x - y)) + (g (x - y) - g x)‖ + ‖g x - f x‖ := norm_add_le _ _
        _ ≤ ‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖ := by
            linarith [norm_add_le (f (x - y) - g (x - y)) (g (x - y) - g x)]
    have hsq : ‖f (x - y) - f x‖ ^ 2 ≤
        (‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖) ^ 2 := by
      nlinarith [norm_nonneg (f (x - y) - f x)]
    exact hsq.trans (sq_add3_le_three _ _ _)
  have hIg_le : ∫ x, ‖g (x - y) - g x‖ ^ 2 ≤ ε / (6 * (volK + 1)) * volK := by
    have hpt : ∀ x, ‖g (x - y) - g x‖ ^ 2 ≤
        K.indicator (fun _ => ε / (6 * (volK + 1))) x := by
      intro x
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        have hd : dist (x - y) x < δ₀ := by simpa [dist_eq_norm] using hy_δ
        have hlt := hδ₀ hd
        rw [dist_eq_norm] at hlt
        nlinarith [norm_nonneg (g (x - y) - g x), Real.sq_sqrt (show 0 ≤ ε / (6 * (volK + 1)) by positivity)]
      · rw [Set.indicator_of_notMem hxK]
        have hxgt : max R 0 + 1 < ‖x‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hxK
        have hg1 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
          have : ‖x‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
          linarith [le_max_left R 0])
        have hg2 : g (x - y) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
          have : ‖x - y‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
              _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          linarith [le_max_left R 0])
        simp [hg1, hg2]
    have hIK : Integrable (K.indicator (fun _ : Fin N → E3 => ε / (6 * (volK + 1)))) volume :=
      (integrableOn_const (hs := hK_fin.ne)).integrable_indicator measurableSet_closedBall
    calc ∫ x, ‖g (x - y) - g x‖ ^ 2
        ≤ ∫ x, K.indicator (fun _ => ε / (6 * (volK + 1))) x := integral_mono hIg hIK hpt
      _ = volK * (ε / (6 * (volK + 1))) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
          simp [K, volK, Measure.real]
      _ = ε / (6 * (volK + 1)) * volK := mul_comm _ _
  have hshift_eq : ∫ x, ‖f (x - y) - g (x - y)‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 :=
    integral_sub_right_eq_self (fun x => ‖f x - g x‖ ^ 2) y
  have hsym_eq : ∫ x, ‖g x - f x‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall (fun x => by dsimp only; rw [norm_sub_rev]))
  have htot : ∫ x, ‖f (x - y) - f x‖ ^ 2 ≤
      3 * ((∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) := by
    have hsum_eq : 3 * ((∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) =
        ∫ x, 3 * (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) := by
      have h1 : (∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) =
          ∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2) :=
        (integral_add hIsfg hIg).symm
      have h2 : (∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2)) + (∫ x, ‖g x - f x‖ ^ 2) =
          ∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) :=
        (integral_add (hIsfg.add hIg) (hgmem.sub hf).norm.integrable_sq).symm
      rw [h1, h2, ← integral_const_mul]
    rw [hsum_eq]
    exact integral_mono ((hshift_f.sub hf).norm.integrable_sq)
      (((hIsfg.add hIg).add (hgmem.sub hf).norm.integrable_sq).const_mul 3) hbd_pt
  rw [hshift_eq, hsym_eq] at htot
  have hfrac_lt : ε / (6 * (volK + 1)) * volK < ε / 6 := by
    have hvk_nn : 0 ≤ volK := ENNReal.toReal_nonneg
    have hpos : 0 < volK + 1 := by linarith
    have heq_f : ε / (6 * (volK + 1)) * volK = (ε / 6) * (volK / (volK + 1)) := by
      field_simp [hpos.ne']
    rw [heq_f]
    have hlt1 : volK / (volK + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  have hnn : 0 ≤ ∫ x, ‖f (x - y) - f x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  change dist (∫ x, ‖f (x - y) - f x‖ ^ 2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

noncomputable def moll {N : ℕ} (δ : ℝ) (hδ : 0 < δ) : (Fin N → E3) → ℝ :=
  (⟨δ / 2, δ, by linarith, by linarith⟩ : ContDiffBump (0 : Fin N → E3)).normed volume

lemma moll_props {N : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (moll (N := N) δ hδ) ∧
    HasCompactSupport (moll (N := N) δ hδ) ∧
    (∀ y, 0 ≤ moll (N := N) δ hδ y) ∧
    (∫ y : Fin N → E3, moll δ hδ y = 1) ∧
    (∀ y, δ ≤ ‖y‖ → moll (N := N) δ hδ y = 0) := by
  let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
  refine ⟨b.contDiff_normed (n := 1), b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, ?_⟩
  intro y hy
  by_contra hne
  have hmem : y ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq] at hmem
  have : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
  linarith

noncomputable def conv {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (u : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℂ :=
  ∫ y : Fin N → E3, (moll δ hδ y : ℂ) * u (x - y)

lemma conv_eq_swap {N : ℕ} (δ : ℝ) (hδ : 0 < δ) (u : (Fin N → E3) → ℂ) (x : Fin N → E3) :
    conv δ hδ u x = ∫ z : Fin N → E3, (moll δ hδ (x - z) : ℂ) * u z := by
  unfold conv
  have := integral_sub_left_eq_self (fun z : Fin N → E3 => (moll δ hδ (x - z) : ℂ) * u z) volume x
  simpa using this

lemma continuous_smulRight_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : (E →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) := by
  have hb : IsBoundedBilinearMap ℝ (fun p : (E →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) :=
    { add_left := fun f g c => by ext v; simp [add_smul]
      smul_left := fun r f c => by ext v; simp; ring
      add_right := fun f c d => by ext v; simp [smul_add]
      smul_right := fun r f c => by ext v; simp; ring
      bound := ⟨1, zero_lt_one, fun f c => by
        rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖f v‖ * ‖c‖ ≤ (‖f‖ * ‖v‖) * ‖c‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm f v) (norm_nonneg c)
          _ = ‖f‖ * ‖c‖ * ‖v‖ := by ring⟩ }
  exact hb.continuous

lemma conv_contDiff_and_fderiv {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    ContDiff ℝ 1 (conv δ hδ u) ∧
    ∀ x v, fderiv ℝ (conv δ hδ u) x v =
      ∫ z : Fin N → E3, (fderiv ℝ (moll δ hδ) (x - z) v : ℂ) * u z := by
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ
  have hfd_cont : Continuous (fderiv ℝ (moll (N := N) δ hδ)) :=
    (hcd.fderiv_right (m := 0) (by norm_num)).continuous
  have hfd_supp : HasCompactSupport (fderiv ℝ (moll (N := N) δ hδ)) := hsupp.fderiv ℝ
  obtain ⟨B, hB⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let mkL : (Fin N → E3) → (Fin N → E3) → (Fin N → E3) →L[ℝ] ℂ := fun x z =>
    (fderiv ℝ (moll δ hδ) (x - z)).smulRight (u z)
  have hmkL_apply : ∀ x z v, mkL x z v = (fderiv ℝ (moll δ hδ) (x - z) v : ℂ) * u z := by
    intro x z v; simp [mkL, Complex.real_smul]
  have hmkL_norm : ∀ x z, ‖mkL x z‖ ≤ ‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖u z‖ := by
    intro x z
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hmkL_apply, norm_mul, Complex.norm_real]
    calc ‖fderiv ℝ (moll δ hδ) (x - z) v‖ * ‖u z‖
        ≤ (‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖v‖) * ‖u z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
      _ = ‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖u z‖ * ‖v‖ := by ring
  have hball_int : ∀ (x₀ : Fin N → E3) (r : ℝ),
      Integrable ((Metric.closedBall x₀ r).indicator (fun z => ‖u z‖)) volume := by
    intro x₀ r
    have hK_meas : MeasurableSet (Metric.closedBall x₀ r) := measurableSet_closedBall
    have hK_fin : volume (Metric.closedBall x₀ r) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    have h1 : MemLp ((Metric.closedBall x₀ r).indicator (fun _ : Fin N → E3 => (1 : ℝ))) 2 volume := by
      haveI : Fact (volume (Metric.closedBall x₀ r) < ⊤) := ⟨hK_fin⟩
      exact memLp_indicator_const 2 hK_meas (1 : ℝ) (Or.inr hK_fin.ne)
    have hmul := h1.integrable_mul hu.norm
    convert hmul using 1
    ext z; by_cases hz : z ∈ Metric.closedBall x₀ r <;> simp [hz]
  have hmkL_aem : ∀ x : Fin N → E3, AEStronglyMeasurable (mkL x) volume := by
    intro x
    have h1 : Continuous (fun z : Fin N → E3 => fderiv ℝ (moll δ hδ) (x - z)) :=
      hfd_cont.comp (continuous_const.sub continuous_id)
    have hsm : StronglyMeasurable (fun z : Fin N → E3 =>
        (fderiv ℝ (moll δ hδ) (x - z)).smulRight (hu.aestronglyMeasurable.mk u z)) :=
      (continuous_smulRight_clm (E := Fin N → E3)).comp_stronglyMeasurable
        (h1.stronglyMeasurable.prodMk hu.aestronglyMeasurable.stronglyMeasurable_mk)
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hu.aestronglyMeasurable.ae_eq_mk.symm] with z hz
    simp [mkL, hz]
  have hhas : ∀ x₀ : Fin N → E3,
      HasFDerivAt (conv δ hδ u) (∫ z : Fin N → E3, mkL x₀ z) x₀ := by
    intro x₀
    have heq : conv δ hδ u = fun x => ∫ z : Fin N → E3, (moll δ hδ (x - z) : ℂ) * u z :=
      funext (conv_eq_swap δ hδ u)
    rw [heq]
    let K : Set (Fin N → E3) := Metric.closedBall x₀ (δ + 1)
    let bound : (Fin N → E3) → ℝ := fun z => max B 0 * K.indicator (fun z => ‖u z‖) z
    have hbound_int : Integrable bound volume := (hball_int x₀ (δ + 1)).const_mul (max B 0)
    have hF_meas : ∀ x : Fin N → E3,
        AEStronglyMeasurable (fun z => (moll δ hδ (x - z) : ℂ) * u z) volume :=
      fun x => ((Complex.continuous_ofReal.comp (hcd.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hu.aestronglyMeasurable
    have hF_int : Integrable (fun z => (moll δ hδ (x₀ - z) : ℂ) * u z) volume := by
      refine ((hball_int x₀ (δ + 1)).const_mul (max C 0)).mono' (hF_meas x₀)
        (Eventually.of_forall (fun z => ?_))
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz, norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _)
      · have hgt : δ < ‖x₀ - z‖ := by
          have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
          rw [norm_sub_rev] at h1; linarith
        simp [hzero _ hgt.le]
        exact mul_nonneg (le_max_right C 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    have hF'_meas : AEStronglyMeasurable (mkL x₀) volume := hmkL_aem x₀
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x₀ 1) (bound := bound)
      (Metric.ball_mem_nhds x₀ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    · refine Eventually.of_forall (fun z x hx => ?_)
      have hxz : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      by_cases hz : z ∈ K
      · dsimp [bound]; rw [Set.indicator_of_mem hz]
        exact (hmkL_norm x z).trans
          (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
      · have hgt : δ < ‖x - z‖ := by
          have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
          have htri : ‖z - x₀‖ ≤ ‖x - z‖ + ‖x - x₀‖ := by
            calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by congr 1; abel
              _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
              _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
          linarith
        have hfd0 : fderiv ℝ (moll δ hδ) (x - z) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hmem' : x - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
          let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
          have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
            rwa [moll, b.tsupport_normed_eq] at hmem'
          have : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
          linarith
        simp [bound, mkL, hfd0]
        exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    · exact hbound_int
    · refine Eventually.of_forall (fun z x _ => ?_)
      have hsub : HasFDerivAt (fun y : Fin N → E3 => y - z) (ContinuousLinearMap.id ℝ (Fin N → E3)) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
      have hd1 : HasFDerivAt (fun y : Fin N → E3 => moll δ hδ (y - z)) (fderiv ℝ (moll δ hδ) (x - z)) x := by
        have h := (hcd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp x hsub
        rwa [ContinuousLinearMap.comp_id] at h
      have hd2 := hd1.smul_const (u z)
      convert hd2 using 1
      ext y; simp [Complex.real_smul]
  have hL_cont : Continuous (fun x => ∫ z : Fin N → E3, mkL x z) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let K : Set (Fin N → E3) := Metric.closedBall x₀ (δ + 1)
    let bound : (Fin N → E3) → ℝ := fun z => max B 0 * K.indicator (fun z => ‖u z‖) z
    have hbound_int : Integrable bound volume := (hball_int x₀ (δ + 1)).const_mul (max B 0)
    have hcont_ball : ContinuousOn (fun x => ∫ z : Fin N → E3, mkL x z) (Metric.ball x₀ 1) := by
      have : Continuous (fun x : Metric.ball x₀ 1 => ∫ z : Fin N → E3, mkL x.val z) := by
        apply continuous_of_dominated (bound := bound)
        · intro x
          exact hmkL_aem x.val
        · intro x
          refine Eventually.of_forall (fun z => ?_)
          have hxz : ‖x.val - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp x.property
          by_cases hz : z ∈ K
          · dsimp [bound]; rw [Set.indicator_of_mem hz]
            exact (hmkL_norm x.val z).trans
              (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
          · have hgt : δ < ‖x.val - z‖ := by
              have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
              have htri : ‖z - x₀‖ ≤ ‖x.val - z‖ + ‖x.val - x₀‖ := by
                calc ‖z - x₀‖ = ‖(z - x.val) + (x.val - x₀)‖ := by congr 1; abel
                  _ ≤ ‖z - x.val‖ + ‖x.val - x₀‖ := norm_add_le _ _
                  _ = ‖x.val - z‖ + ‖x.val - x₀‖ := by rw [norm_sub_rev]
              linarith
            have hfd0 : fderiv ℝ (moll δ hδ) (x.val - z) = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              intro hmem
              have hmem' : x.val - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
              let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
              have : x.val - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
                rwa [moll, b.tsupport_normed_eq] at hmem'
              have : ‖x.val - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
              linarith
            simp [bound, mkL, hfd0]
            exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
        · exact hbound_int
        · refine Eventually.of_forall (fun z => ?_)
          have h1 : Continuous (fun x : Metric.ball x₀ 1 => fderiv ℝ (moll δ hδ) (x.val - z)) :=
            hfd_cont.comp (continuous_subtype_val.sub continuous_const)
          exact continuous_smulRight_clm.comp (h1.prodMk continuous_const)
      exact continuousOn_iff_continuous_domRestrict.mpr this
    exact hcont_ball.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hhas x).differentiableAt, ?_⟩, ?_⟩
  · simpa [funext fun x => (hhas x).fderiv] using hL_cont
  · intro x v
    rw [(hhas x).fderiv]
    have hint_L : Integrable (mkL x) volume := by
      have hm : AEStronglyMeasurable (mkL x) volume := hmkL_aem x
      refine ((hball_int x δ).const_mul (max B 0)).mono' hm (Eventually.of_forall (fun z => ?_))
      by_cases hz : z ∈ Metric.closedBall x δ
      · rw [Set.indicator_of_mem hz]
        exact (hmkL_norm x z).trans
          (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
      · have hgt : δ < ‖x - z‖ := by
          have h1 : δ < ‖z - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          rwa [norm_sub_rev] at h1
        have hfd0 : fderiv ℝ (moll δ hδ) (x - z) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hmem' : x - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
          let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
          have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
            rwa [moll, b.tsupport_normed_eq] at hmem'
          have : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
          linarith
        simp [mkL, hfd0]
        exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    rw [ContinuousLinearMap.integral_apply hint_L v]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => hmkL_apply x z v)

lemma conv_fderiv_eq_conv_weakGrad {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    fderiv ℝ (conv δ hδ u) x (dir i a) = conv δ hδ (h i a) x := by
  obtain ⟨hcd, hsupp, _, _, _⟩ := moll_props (N := N) δ hδ
  rw [(conv_contDiff_and_fderiv δ hδ hu).2 x (dir i a), conv_eq_swap]
  let φ : (Fin N → E3) → ℝ := fun z => moll δ hδ (x - z)
  have hφ_cd : ContDiff ℝ 1 φ := hcd.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := by
    let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ)
    intro z hz
    rw [Function.mem_support] at hz
    have hm : x - z ∈ tsupport (moll δ hδ) := subset_tsupport _ hz
    have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
      rwa [moll, b.tsupport_normed_eq] at hm
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  have hφ_fd : ∀ z, fderiv ℝ φ z (dir i a) = -fderiv ℝ (moll δ hδ) (x - z) (dir i a) := by
    intro z
    have hsub : HasFDerivAt (fun w : Fin N → E3 => x - w) (-ContinuousLinearMap.id ℝ (Fin N → E3)) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
    have hd := (hcd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp z hsub
    change fderiv ℝ (moll δ hδ ∘ fun w => x - w) z (dir i a) = _
    rw [hd.fderiv]
    simp
  have h := hwg φ hφ_cd hφ_supp i a
  have h1 : ∫ z, (fderiv ℝ (moll δ hδ) (x - z) (dir i a) : ℂ) * u z =
      -∫ z, u z * (fderiv ℝ φ z (dir i a) : ℂ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by dsimp only; rw [hφ_fd z]; push_cast; ring)
  rw [h1, h, neg_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by simp [φ, mul_comm])

lemma conv_l2_bound {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    MemLp (conv δ hδ u) 2 ∧ ∫ x : Fin N → E3, ‖conv δ hδ u x‖ ^ 2 ≤ ∫ x : Fin N → E3, ‖u x‖ ^ 2 := by
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let u' := hu.aestronglyMeasurable.mk u
  have hu'_sm : StronglyMeasurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have hu'_ae : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_mem : MemLp u' 2 := hu.ae_eq hu'_ae
  have hconv_eq : ∀ x, conv δ hδ u x = conv δ hδ u' x := by
    intro x
    apply integral_congr_ae
    have hqmp := Measure.measurePreserving_sub_left volume x
    filter_upwards [hqmp.quasiMeasurePreserving.ae_eq_comp hu'_ae] with y hy
    change (moll δ hδ y : ℂ) * u (x - y) = (moll δ hδ y : ℂ) * u' (x - y)
    dsimp only [Function.comp_def] at hy
    rw [hy]
  have hpt : ∀ x, ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) := by
    intro x
    have hsqrt_m : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (hcd.continuous.sqrt.aestronglyMeasurable)]
      have hint_m : Integrable (moll (N := N) δ hδ) volume :=
        hcd.continuous.integrable_of_hasCompactSupport hsupp
      refine hint_m.congr (Eventually.of_forall (fun y => ?_))
      dsimp only
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn y)]
    have hshift_u : MemLp (fun y => u' (x - y)) 2 volume :=
      hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hcs_r : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) 2 volume := by
      have hmr : AEStronglyMeasurable (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) volume :=
        hsqrt_m.aestronglyMeasurable.mul hshift_u.norm.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmr]
      have hsm_le : ∀ y, ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ ^ 2 ≤
          max C 0 * ‖u' (x - y)‖ ^ 2 := by
        intro y
        rw [Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (hnn y)]
        exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)
      exact (hshift_u.norm.integrable_sq.const_mul (max C 0)).mono' (hmr.norm.pow 2)
        (Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsm_le y))
    have hsqrt_m' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y)) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hsqrt_m
    have hcs_r' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hcs_r
    have hcs := integral_mul_norm_le_Lp_mul_Lq hconj hsqrt_m' hcs_r'
    have hsq_le : ‖conv δ hδ u' x‖ ^ 2 ≤ ∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2 := by
      have h1 : ‖conv δ hδ u' x‖ ≤ ∫ y, moll δ hδ y * ‖u' (x - y)‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)])
      have h2' : ∫ y, moll δ hδ y * ‖u' (x - y)‖ =
          ∫ y, ‖Real.sqrt (moll δ hδ y)‖ * ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
          ← mul_assoc, Real.mul_self_sqrt (hnn y)]
      have hl : (∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ y)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
        have heq : ∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ y)‖ ^ (2 : ℝ) = ∫ y : Fin N → E3, moll δ hδ y := by
          apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_cast; exact Real.sq_sqrt (hnn y)
        rw [heq, hint1, Real.one_rpow]
      have hr : (∫ y, ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]; norm_cast
        rw [mul_pow, Real.sq_sqrt (hnn y)]
      rw [h2'] at h1
      rw [hl, one_mul, hr] at hcs
      have hle := h1.trans hcs
      nlinarith [norm_nonneg (conv δ hδ u' x),
        Real.sq_sqrt (integral_nonneg (μ := volume) (fun y : Fin N → E3 => mul_nonneg (hnn y) (sq_nonneg ‖u' (x - y)‖)))]
    have hint_y : Integrable (fun y => moll δ hδ y * ‖u' (x - y)‖ ^ 2) volume :=
      (hshift_u.norm.integrable_sq.const_mul (max C 0)).mono'
        (hcd.continuous.aestronglyMeasurable.mul hshift_u.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall (fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (hnn y) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)))
    calc ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2)
        ≤ ENNReal.ofReal (∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq_le
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall (fun y => mul_nonneg (hnn y) (sq_nonneg _)))
  have hmeas_xy : Measurable (fun p : (Fin N → E3) × (Fin N → E3) =>
      ENNReal.ofReal (moll δ hδ p.2 * ‖u' (p.1 - p.2)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hcd.continuous.measurable.comp measurable_snd).mul
        ((hu'_sm.measurable.comp (measurable_fst.sub measurable_snd)).norm.pow_const 2))
  have hlin_le : ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u x‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u x‖ ^ 2)
        = ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2) := by
          apply lintegral_congr; intro x; rw [hconv_eq]
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) := lintegral_mono hpt
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) :=
          lintegral_lintegral_swap hmeas_xy.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ y) * ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) := by
          apply lintegral_congr; intro y
          simp_rw [ENNReal.ofReal_mul (hnn y)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (‖u' x‖ ^ 2)) y]
      _ = (∫⁻ y, ENNReal.ofReal (moll δ hδ y)) * ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hcd.continuous.measurable)
      _ = ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcd.continuous.integrable_of_hasCompactSupport hsupp) (Eventually.of_forall hnn),
            hint1, ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) := by
          apply lintegral_congr_ae
          filter_upwards [hu'_ae] with x hx; rw [hx]
  have hmem : MemLp (conv δ hδ u) 2 :=
    memLp_two_of_lintegral_sq_lt_top
      (conv_contDiff_and_fderiv δ hδ hu).1.continuous.aestronglyMeasurable
      (lt_of_le_of_lt hlin_le (by rw [lintegral_ofReal_sq_eq hu]; exact ENNReal.ofReal_lt_top))
  refine ⟨hmem, ?_⟩
  rw [lintegral_ofReal_sq_eq hmem, lintegral_ofReal_sq_eq hu] at hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))).mp hlin_le

lemma tendsto_conv_l2 {N : ℕ} {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    Tendsto (fun k : ℕ => ∫ x : Fin N → E3,
      ‖conv (1 / ((k : ℝ) + 1)) (by positivity) u x - u x‖ ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htr := Metric.tendsto_nhds.mp (tendsto_l2_sub_right hu) (ε / 2) (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp htr
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
  refine ⟨K, fun k hk => ?_⟩
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < r := by
    dsimp [δ]
    have h1 : 1 / r < (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : 0 < (k : ℝ) + 1 := by positivity
    exact (div_lt_iff₀ h2).mpr (by
      have := (div_lt_iff₀ hr_pos).mp h1
      linarith)
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ_pos
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let u' := hu.aestronglyMeasurable.mk u
  have hu'_sm : StronglyMeasurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have hu'_ae : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_mem : MemLp u' 2 := hu.ae_eq hu'_ae
  have hdiff_eq : ∀ᵐ x ∂volume, conv δ hδ_pos u x - u x =
      ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x) := by
    filter_upwards [hu'_ae] with x hx
    have hconv_eq : conv δ hδ_pos u x = conv δ hδ_pos u' x := by
      apply integral_congr_ae
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hu'_ae] with y hy
      change (moll δ hδ_pos y : ℂ) * u (x - y) = (moll δ hδ_pos y : ℂ) * u' (x - y)
      dsimp only [Function.comp_def] at hy
      rw [hy]
    rw [hconv_eq, hx]
    have h1 : ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) * u' x = u' x := by
      rw [integral_mul_const]
      have : ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) = ((∫ y : Fin N → E3, moll δ hδ_pos y : ℝ) : ℂ) :=
        integral_ofReal
      rw [this, hint1, Complex.ofReal_one, one_mul]
    have hI1 : Integrable (fun y => (moll δ hδ_pos y : ℂ) * u' (x - y)) volume := by
      have hsh := hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      have hm_mem : MemLp (fun y : Fin N → E3 => (moll δ hδ_pos y : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun y : Fin N → E3 => (moll δ hδ_pos y : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hcd.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hcd.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
            intro y hy; rw [Function.mem_support] at hy
            exact subset_tsupport (moll δ hδ_pos) (by intro h0; simp [h0] at hy))
      exact hm_mem.integrable_mul hsh
    have hI2 : Integrable (fun y => (moll δ hδ_pos y : ℂ) * u' x) volume :=
      (Complex.continuous_ofReal.comp hcd.continuous).integrable_of_hasCompactSupport
        (hsupp.comp_left Complex.ofReal_zero) |>.mul_const (u' x)
    conv_lhs => rw [← h1, conv, ← integral_sub hI1 hI2]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by ring)
  have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) := by
    filter_upwards [hdiff_eq] with x hx
    rw [hx]
    have hsh := hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hsqrt_m : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (hcd.continuous.sqrt.aestronglyMeasurable)]
      have hint_m : Integrable (moll (N := N) δ hδ_pos) volume :=
        hcd.continuous.integrable_of_hasCompactSupport hsupp
      exact hint_m.congr (Eventually.of_forall (fun y => by
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn y)]))
    have hcs_r : MemLp (fun y => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) 2 volume := by
      have hm_r : AEStronglyMeasurable (fun y => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) volume :=
        hsqrt_m.aestronglyMeasurable.mul (hsh.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
      rw [memLp_two_iff_integrable_sq_norm hm_r]
      have hdom : Integrable (fun y => 2 * (moll δ hδ_pos y * ‖u' (x - y)‖ ^ 2 + moll δ hδ_pos y * ‖u' x‖ ^ 2)) volume := by
        refine (Integrable.add ?_ ?_).const_mul 2
        · exact (hsh.norm.integrable_sq.const_mul (max C 0)).mono'
            (hcd.continuous.aestronglyMeasurable.mul hsh.norm.integrable_sq.aestronglyMeasurable)
            (Eventually.of_forall (fun y => by
              rw [Real.norm_of_nonneg (mul_nonneg (hnn y) (sq_nonneg _))]
              exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)))
        · exact (hcd.continuous.integrable_of_hasCompactSupport hsupp).mul_const (‖u' x‖ ^ 2)
      refine hdom.mono' (hm_r.norm.pow 2) (Eventually.of_forall (fun y => ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity),
        mul_pow, Real.sq_sqrt (hnn y)]
      have htri : ‖u' (x - y) - u' x‖ ^ 2 ≤ 2 * (‖u' (x - y)‖ ^ 2 + ‖u' x‖ ^ 2) :=
        (by nlinarith [norm_sub_le (u' (x - y)) (u' x), norm_nonneg (u' (x - y) - u' x)] :
          ‖u' (x - y) - u' x‖ ^ 2 ≤ (‖u' (x - y)‖ + ‖u' x‖) ^ 2).trans (sq_add_le_two _ _)
      nlinarith [hnn y]
    have hint_y : Integrable (fun y => moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) volume := by
      convert hcs_r.norm.integrable_sq using 1
      ext y; rw [Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (hnn y)]
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hsqrt_m' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y)) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hsqrt_m
    have hcs_r' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hcs_r
    have hcs := integral_mul_norm_le_Lp_mul_Lq hconj hsqrt_m' hcs_r'
    have hsq_le : ‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ^ 2 ≤
        ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2 := by
      have h1 : ‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ≤
          ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        apply integral_congr_ae; exact Eventually.of_forall (fun y => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)])
      have h2' : ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ =
          ∫ y, ‖Real.sqrt (moll δ hδ_pos y)‖ * ‖Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖‖ := by
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
          ← mul_assoc, Real.mul_self_sqrt (hnn y)]
      have hl : (∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ_pos y)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
        have heq : ∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ_pos y)‖ ^ (2 : ℝ) = ∫ y : Fin N → E3, moll δ hδ_pos y := by
          apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_cast; exact Real.sq_sqrt (hnn y)
        rw [heq, hint1, Real.one_rpow]
      have hr' : (∫ y, ‖Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]; norm_cast
        rw [mul_pow, Real.sq_sqrt (hnn y)]
      rw [h2'] at h1; rw [hl, one_mul, hr'] at hcs
      have hle := h1.trans hcs
      nlinarith [norm_nonneg (∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)),
        Real.sq_sqrt (integral_nonneg (μ := volume) (fun y : Fin N → E3 => mul_nonneg (hnn y) (sq_nonneg ‖u' (x - y) - u' x‖)))]
    calc ENNReal.ofReal (‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ^ 2)
        ≤ ENNReal.ofReal (∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq_le
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall (fun y => mul_nonneg (hnn y) (sq_nonneg _)))
  have hmeas_xy : Measurable (fun p : (Fin N → E3) × (Fin N → E3) =>
      ENNReal.ofReal (moll δ hδ_pos p.2 * ‖u' (p.1 - p.2) - u' p.1‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hcd.continuous.measurable.comp measurable_snd).mul
        (((hu'_sm.measurable.comp (measurable_fst.sub measurable_snd)).sub
          (hu'_sm.measurable.comp measurable_fst)).norm.pow_const 2))
  have hlin_le : ∫⁻ x, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2) ≤ ENNReal.ofReal (ε / 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2)
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          lintegral_mono_ae hpt
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          lintegral_lintegral_swap hmeas_xy.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y) * ∫⁻ x, ENNReal.ofReal (‖u (x - y) - u x‖ ^ 2) := by
          apply lintegral_congr; intro y
          simp_rw [ENNReal.ofReal_mul (hnn y)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; apply lintegral_congr_ae
          filter_upwards [(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hu'_ae,
            hu'_ae] with x hx1 hx2
          change ENNReal.ofReal (‖u' (x - y) - u' x‖ ^ 2) = ENNReal.ofReal (‖u (x - y) - u x‖ ^ 2)
          rw [show u (x - y) = u' (x - y) from hx1, hx2]
      _ ≤ ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y) * ENNReal.ofReal (ε / 2) := by
          apply lintegral_mono; intro y
          by_cases hy : δ ≤ ‖y‖
          · simp [hzero y hy]
          · apply mul_le_mul_of_nonneg_left _ bot_le
            have hmem_b : y ∈ Metric.ball (0 : Fin N → E3) r := by
              rw [Metric.mem_ball, dist_zero_right]; linarith
            have hd := hr hmem_b
            have hsh := hu.comp_measurePreserving (measurePreserving_sub_right volume y)
            change ∫⁻ x, ENNReal.ofReal (‖((u ∘ fun x => x - y) - u) x‖ ^ 2) ≤ _
            rw [lintegral_ofReal_sq_eq (hsh.sub hu)]
            apply ENNReal.ofReal_le_ofReal
            have : ∫ x, ‖u (x - y) - u x‖ ^ 2 < ε / 2 := by
              have hnn : 0 ≤ ∫ x, ‖u (x - y) - u x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
              change dist (∫ x, ‖u (x - y) - u x‖ ^ 2) 0 < ε / 2 at hd
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
              exact hd
            exact this.le
      _ = (∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y)) * ENNReal.ofReal (ε / 2) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hcd.continuous.measurable)
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcd.continuous.integrable_of_hasCompactSupport hsupp) (Eventually.of_forall hnn),
            hint1, ENNReal.ofReal_one, one_mul]
  have hle : ∫ x, ‖conv δ hδ_pos u x - u x‖ ^ 2 ≤ ε / 2 := by
    change ∫⁻ x, ENNReal.ofReal (‖(conv δ hδ_pos u - u) x‖ ^ 2) ≤ _ at hlin_le
    rw [lintegral_ofReal_sq_eq ((conv_l2_bound δ hδ_pos hu).1.sub hu)] at hlin_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  linarith

lemma conv_hasCompactSupport {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} {R : ℝ} (hzero : ∀ z, R ≤ ‖z‖ → u z = 0) :
    HasCompactSupport (conv δ hδ u) := by
  obtain ⟨_, _, _, _, hmzero⟩ := moll_props (N := N) δ hδ
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) (max R 0 + δ))
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxout
  have hgt : max R 0 + δ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxout
  apply hx
  unfold conv
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall (fun y => ?_)
  by_cases hy : δ ≤ ‖y‖
  · simp [hmzero y hy]
  · have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    have hge : R ≤ ‖x - y‖ := by linarith [le_max_left R 0]
    simp [hzero (x - y) hge]

lemma cc1_approx_h1 {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (Fin N → E3) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < ε ∧
      (∀ i a, (∫ x, ‖fderiv ℝ φ x (dir i a) - h i a x‖ ^ 2) < ε) := by
  let b : ContDiffBump (0 : Fin N → E3) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ 1 (fun x : Fin N → E3 => b x) := b.contDiff (n := 1)
  have hb_supp : HasCompactSupport (fun x : Fin N → E3 => b x) := b.hasCompactSupport
  obtain ⟨Mfd, hMfd⟩ := (hb_supp.fderiv ℝ).exists_bound_of_continuous
    (hb_cd.fderiv_right (m := 0) (by norm_num)).continuous
  let χ : ℕ → (Fin N → E3) → ℝ := fun k x => b (((k : ℝ) + 1)⁻¹ • x)
  have hχ_cd : ∀ k, ContDiff ℝ 1 (χ k) := fun k =>
    hb_cd.comp (contDiff_id.const_smul ((k : ℝ) + 1)⁻¹)
  have hχ_supp : ∀ k, HasCompactSupport (χ k) := fun k => by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) (2 * ((k : ℝ) + 1)))
    intro x hx; rw [Function.mem_support] at hx
    by_contra hout
    have hgt : 2 * ((k : ℝ) + 1) < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hout
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdist : 2 ≤ dist (((k : ℝ) + 1)⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have := (le_div_iff₀ hpos).mpr (by linarith : 2 * ((k : ℝ) + 1) ≤ ‖x‖)
      simpa [div_eq_inv_mul] using this
    exact hx (b.zero_of_le_dist hdist)
  have hχ_zero : ∀ (k : ℕ) (x : Fin N → E3), 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0 := fun k x hx => by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have := (le_div_iff₀ hpos).mpr hx
    simpa [div_eq_inv_mul] using this
  have hχ_one : ∀ (k : ℕ) (x : Fin N → E3), ‖x‖ ≤ (k : ℝ) + 1 → χ k x = 1 := fun k x hx => by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply b.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have := (div_le_one hpos).mpr hx
    simpa [div_eq_inv_mul] using this
  have hχ_fd_bd : ∀ k x i a,
      ‖fderiv ℝ (χ k) x (dir i a)‖ ≤ max Mfd 0 / ((k : ℝ) + 1) := by
    intro k x i a
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfd : fderiv ℝ (χ k) x = ((k : ℝ) + 1)⁻¹ • fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x) :=
      fderiv_comp_smul (f := fun y => b y) ((k : ℝ) + 1)⁻¹
    rw [hfd]
    simp only [smul_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hdn : ‖dir i a‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i
      · subst hj; simp [dir, Pi.single_eq_same]
      · simp [dir, Pi.single_eq_of_ne hj]
    calc ((k : ℝ) + 1)⁻¹ * ‖fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x) (dir i a)‖
        ≤ ((k : ℝ) + 1)⁻¹ * (‖fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x)‖ * ‖dir i a‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((k : ℝ) + 1)⁻¹ * (max Mfd 0 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
          exact mul_le_mul ((hMfd _).trans (le_max_left _ _)) hdn (norm_nonneg _) (le_max_right _ _)
      _ = max Mfd 0 / ((k : ℝ) + 1) := by ring
  let uR : ℕ → (Fin N → E3) → ℂ := fun k x => (χ k x : ℂ) * u x
  let hR : ℕ → Fin N → Fin 3 → (Fin N → E3) → ℂ := fun k i a x =>
    (χ k x : ℂ) * h i a x + (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x
  have hχ_mem_mul : ∀ (k : ℕ) {f : (Fin N → E3) → ℂ}, MemLp f 2 → MemLp (fun x => (χ k x : ℂ) * f x) 2 := by
    intro k f hf
    have hmf : AEStronglyMeasurable (fun x => (χ k x : ℂ) * f x) volume :=
      (Complex.continuous_ofReal.comp (hχ_cd k).continuous).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmf]
    exact hf.norm.integrable_sq.mono' (hmf.norm.pow 2)
      (Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg b.nonneg, mul_pow]
        have hle1 : (b (((k : ℝ) + 1)⁻¹ • x)) ^ 2 ≤ 1 := by
          nlinarith [b.nonneg (x := ((k : ℝ) + 1)⁻¹ • x), b.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]
        nlinarith [sq_nonneg ‖f x‖]))
  have huR_mem : ∀ k, MemLp (uR k) 2 := fun k => hχ_mem_mul k hu
  have hhR_mem : ∀ k i a, MemLp (hR k i a) 2 := fun k i a => by
    apply (hχ_mem_mul k (hh i a)).add
    have hmd : AEStronglyMeasurable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) volume :=
      (Complex.continuous_ofReal.comp (((hχ_cd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
        continuous_const)).aestronglyMeasurable.mul hu.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmd]
    refine (hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)).mono'
      (hmd.norm.pow 2)
      (Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow]
        have h1 := hχ_fd_bd k x i a
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)))
  have huR_wg : ∀ k (φ : (Fin N → E3) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, uR k x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, hR k i a x * (φ x : ℂ) := by
    intro k φ hφ hφs i a
    have hprod_cd : ContDiff ℝ 1 (fun x => χ k x * φ x) := (hχ_cd k).mul hφ
    have hprod_s : HasCompactSupport (fun x => χ k x * φ x) := (hχ_supp k).mul_right
    have h_eq := hwg (fun x => χ k x * φ x) hprod_cd hprod_s i a
    have hpr : ∀ x, fderiv ℝ (fun y => χ k y * φ y) x (dir i a) =
        χ k x * fderiv ℝ φ x (dir i a) + fderiv ℝ (χ k) x (dir i a) * φ x := fun x => by
      have hd := ((hχ_cd k).differentiable (by norm_num) x).hasFDerivAt.mul
        (hφ.differentiable (by norm_num) x).hasFDerivAt
      change fderiv ℝ (χ k * φ) x (dir i a) = _
      rw [hd.fderiv]; simp [mul_comm]
    have hI1 : Integrable (fun x => uR k x * (fderiv ℝ φ x (dir i a) : ℂ)) volume := by
      have hfm : MemLp (fun x => (fderiv ℝ φ x (dir i a) : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (fderiv ℝ φ x (dir i a) : ℂ)) volume :=
          (Complex.continuous_ofReal.comp ((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
            continuous_const)).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        have hcont : Continuous (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) :=
          ((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        have hcs : HasCompactSupport (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
          apply HasCompactSupport.of_support_subset_isCompact (hφs.fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun z : Fin N → E3 => fderiv ℝ φ z (dir i a))
            (fun h0 => by dsimp only at h0; simp [h0] at hx)
        simpa [Complex.norm_real] using hcont.integrable_of_hasCompactSupport hcs
      exact (huR_mem k).integrable_mul hfm
    have hI2 : Integrable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) volume := by
      have hfm : MemLp (fun x => (φ x : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (φ x : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hφ.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hφs.isCompact
            intro x hx; rw [Function.mem_support] at hx
            exact subset_tsupport φ (fun h0 => by simp [h0] at hx))
      have hu2 : MemLp (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) 2 volume := by
        have hmd : AEStronglyMeasurable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) volume :=
          (Complex.continuous_ofReal.comp (((hχ_cd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
            continuous_const)).aestronglyMeasurable.mul hu.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmd]
        exact (hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)).mono' (hmd.norm.pow 2)
          (Eventually.of_forall (fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow]
            have h1 := hχ_fd_bd k x i a
            exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)))
      exact hu2.integrable_mul hfm
    have hI3 : Integrable (fun x => (χ k x : ℂ) * h i a x * (φ x : ℂ)) volume := by
      have hfm : MemLp (fun x => (φ x : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (φ x : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hφ.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hφs.isCompact
            intro x hx; rw [Function.mem_support] at hx
            exact subset_tsupport φ (fun h0 => by simp [h0] at hx))
      exact (hχ_mem_mul k (hh i a)).integrable_mul hfm
    have heq_l : ∫ x, u x * (fderiv ℝ (fun y => χ k y * φ y) x (dir i a) : ℂ) =
        (∫ x, uR k x * (fderiv ℝ φ x (dir i a) : ℂ)) +
        (∫ x, (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) := by
      rw [← integral_add hI1 hI2]
      apply integral_congr_ae; refine Eventually.of_forall (fun x => ?_)
      dsimp only
      rw [hpr]; push_cast; dsimp [uR]; ring
    have heq_r : ∫ x, hR k i a x * (φ x : ℂ) =
        (∫ x, (χ k x : ℂ) * h i a x * (φ x : ℂ)) +
        (∫ x, (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) := by
      rw [← integral_add hI3 hI2]
      apply integral_congr_ae; refine Eventually.of_forall (fun x => ?_)
      dsimp [hR]; ring
    rw [heq_l] at h_eq
    rw [heq_r]
    have h' : ∫ x, h i a x * ((χ k x * φ x : ℝ) : ℂ) =
        ∫ x, (χ k x : ℂ) * h i a x * (φ x : ℂ) := by
      apply integral_congr_ae; refine Eventually.of_forall (fun x => by push_cast; ring)
    rw [h'] at h_eq
    linear_combination h_eq
  have ht_χ : ∀ {f : (Fin N → E3) → ℂ}, MemLp f 2 →
      Tendsto (fun k : ℕ => ∫ x, ‖(χ k x : ℂ) * f x - f x‖ ^ 2) atTop (nhds 0) := by
    intro f hf
    have ht := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
      (fun k => ((hχ_mem_mul k hf).sub hf).norm.integrable_sq.aestronglyMeasurable)
      hf.norm.integrable_sq
      (fun k => Eventually.of_forall (fun x => by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _),
          show (χ k x : ℂ) * f x - f x = ((χ k x - 1 : ℝ) : ℂ) * f x by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : (χ k x - 1) ^ 2 ≤ 1 := by
          nlinarith [b.nonneg (x := ((k : ℝ) + 1)⁻¹ • x), b.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]
        nlinarith [sq_nonneg ‖f x‖]))
      (Eventually.of_forall (fun x => by
        obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := K) (fun k hk => ?_)
        have hle : ‖x‖ ≤ (k : ℝ) + 1 := by
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        change ‖(χ k x : ℂ) * f x - f x‖ ^ 2 = 0
        rw [hχ_one k x hle]; simp))
    simpa using ht
  have ht_uR : Tendsto (fun k => ∫ x, ‖uR k x - u x‖ ^ 2) atTop (nhds 0) := ht_χ hu
  have ht_hR : ∀ i a, Tendsto (fun k => ∫ x, ‖hR k i a x - h i a x‖ ^ 2) atTop (nhds 0) := by
    intro i a
    have hbd_t : Tendsto (fun k : ℕ =>
        2 * ((∫ x, ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ∫ x, ‖u x‖ ^ 2)) atTop (nhds 0) := by
      have h1 := ht_χ (hh i a)
      have h2 : Tendsto (fun k : ℕ => (max Mfd 0 / ((k : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (max Mfd 0)
        simpa [div_eq_mul_inv] using this.pow 2
      simpa using (h1.add (h2.mul_const (∫ x, ‖u x‖ ^ 2))).const_mul 2
    refine squeeze_zero (fun k => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hbd_t
    have hI1 : Integrable (fun x => ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) volume :=
      ((hχ_mem_mul k (hh i a)).sub (hh i a)).norm.integrable_sq
    have hI2 : Integrable (fun x => (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2) volume :=
      hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)
    have hsum_eq : 2 * ((∫ x, ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ∫ x, ‖u x‖ ^ 2) =
        ∫ x, 2 * (‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2 +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2) := by
      have hadd := (integral_add hI1 hI2).symm
      rw [← integral_const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2), hadd, ← integral_const_mul 2]
    rw [hsum_eq]
    apply integral_mono ((hhR_mem k i a).sub (hh i a)).norm.integrable_sq
      ((hI1.add hI2).const_mul 2)
    intro x
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have htri : ‖hR k i a x - h i a x‖ ≤
        ‖(χ k x : ℂ) * h i a x - h i a x‖ + ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ := by
      calc ‖hR k i a x - h i a x‖
          = ‖((χ k x : ℂ) * h i a x - h i a x) + (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ := by
            congr 1; dsimp [hR]; ring
        _ ≤ _ := norm_add_le _ _
    have hsq : ‖hR k i a x - h i a x‖ ^ 2 ≤
        2 * (‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2 +
          ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ ^ 2) :=
      (by nlinarith [norm_nonneg (hR k i a x - h i a x)] : ‖hR k i a x - h i a x‖ ^ 2 ≤ _).trans
        (sq_add_le_two _ _)
    have hfd_sq : ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ ^ 2 ≤
        (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, mul_pow]
      have h1 := hχ_fd_bd k x i a
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)
    linarith
  have hev_u : ∀ᶠ k in atTop, ∫ x, ‖uR k x - u x‖ ^ 2 < ε / 4 :=
    (Metric.tendsto_atTop.mp ht_uR (ε / 4) (by linarith)) |> fun ⟨K, hK⟩ =>
      Filter.eventually_atTop.mpr ⟨K, fun k hk => by
        have hd := hK k hk
        have hnn : 0 ≤ ∫ x, ‖uR k x - u x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  have hev_h : ∀ᶠ k in atTop, ∀ i a, ∫ x, ‖hR k i a x - h i a x‖ ^ 2 < ε / 4 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro a
    exact (Metric.tendsto_atTop.mp (ht_hR i a) (ε / 4) (by linarith)) |> fun ⟨K, hK⟩ =>
      Filter.eventually_atTop.mpr ⟨K, fun k hk => by
        have hd := hK k hk
        have hnn : 0 ≤ ∫ x, ‖hR k i a x - h i a x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  obtain ⟨K, hKu, hKh⟩ := (hev_u.and hev_h).exists
  have hm_u : ∀ᶠ m : ℕ in atTop,
      ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (uR K) x - uR K x‖ ^ 2 < ε / 4 :=
    (Metric.tendsto_atTop.mp (tendsto_conv_l2 (huR_mem K)) (ε / 4) (by linarith)) |> fun ⟨M, hM⟩ =>
      Filter.eventually_atTop.mpr ⟨M, fun m hm => by
        have hd := hM m hm
        have hnn : 0 ≤ ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (uR K) x - uR K x‖ ^ 2 :=
          integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  have hm_h : ∀ᶠ m : ℕ in atTop, ∀ i a,
      ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (hR K i a) x - hR K i a x‖ ^ 2 < ε / 4 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro a
    exact (Metric.tendsto_atTop.mp (tendsto_conv_l2 (hhR_mem K i a)) (ε / 4) (by linarith)) |> fun ⟨M, hM⟩ =>
      Filter.eventually_atTop.mpr ⟨M, fun m hm => by
        have hd := hM m hm
        have hnn : 0 ≤ ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (hR K i a) x - hR K i a x‖ ^ 2 :=
          integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  obtain ⟨M, hMu, hMh⟩ := (hm_u.and hm_h).exists
  let δ : ℝ := 1 / ((M : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let φ : (Fin N → E3) → ℂ := conv δ hδ (uR K)
  refine ⟨φ, (conv_contDiff_and_fderiv δ hδ (huR_mem K)).1,
    conv_hasCompactSupport δ hδ (R := 2 * ((K : ℝ) + 1)) (fun z hz => by simp [uR, hχ_zero K z hz]), ?_, ?_⟩
  · have htri := integral_norm_sq_sub_le (conv_l2_bound δ hδ (huR_mem K)).1 (huR_mem K) hu
    linarith
  · intro i a
    have hfdeq : ∀ x, fderiv ℝ φ x (dir i a) = conv δ hδ (hR K i a) x :=
      fun x => conv_fderiv_eq_conv_weakGrad δ hδ (huR_mem K) (huR_wg K) x i a
    simp_rw [hfdeq]
    have htri := integral_norm_sq_sub_le (conv_l2_bound δ hδ (hhR_mem K i a)).1 (hhR_mem K i a) (hh i a)
    linarith [hKh i a, hMh i a]

/-! ### Section 3: Hardy for H^1, V * psi in L2, and extension of eigenfunction equation -/

lemma hardy_slice_h1 {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    (i : Fin N) (c : (Fin N → E3) → E3) (hc_eq : ∀ x, c x = 0 ∨ ∃ j, j ≠ i ∧ c x = x j)
    (hc_sub : ∃ c' : ({k : Fin N // k ≠ i} → E3) → E3, Measurable c' ∧ ∀ x, c x = c' (fun k => x k.val)) :
    ∫⁻ x : Fin N → E3, ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2) := by
  obtain ⟨c', hc'_meas, hc'_eq⟩ := hc_sub
  have hex : ∀ k : ℕ, ∃ φ : (Fin N → E3) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ i' a, (∫ x, ‖fderiv ℝ φ x (dir i' a) - h i' a x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k => cc1_approx_h1 hu hh hwg (by positivity)
  choose φ hφcd hφsupp hφu hφh using hex
  have hφ_mem : ∀ k, MemLp (φ k) 2 := fun k =>
    (memLp_two_iff_integrable_sq_norm (hφcd k).continuous.aestronglyMeasurable).mpr
      ((hφcd k).continuous.norm.pow 2 |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hφsupp k).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (φ k) (by intro h0; simp [h0] at hx)))
  have hφd_mem : ∀ k a, MemLp (fun x => fderiv ℝ (φ k) x (dir i a)) 2 := fun k a =>
    (memLp_two_iff_integrable_sq_norm
      (((hφcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hφcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact ((hφsupp k).fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun x => fderiv ℝ (φ k) x (dir i a)) (by intro h0; simp [h0] at hx)))
  have ht_eLp : Tendsto (fun k => eLpNorm (φ k - u) 2 volume) atTop (nhds 0) := by
    have ht0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ ((2 : ℝ)⁻¹)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
        (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ => bot_le) (fun k => ?_)
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := φ k - u) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    rw [heq, ← one_div]
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖φ k x - u x‖ ^ 2) := by
      change ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(φ k - u) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq ((hφ_mem k).sub hu)]
      apply lintegral_congr; intro x
      simp only [Pi.sub_apply]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    change ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) ≤ _
    rw [hlhs]
    exact ENNReal.ofReal_le_ofReal (hφu k).le
  have htm : TendstoInMeasure volume φ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      (fun k => (hφ_mem k).aestronglyMeasurable) hu.aestronglyMeasurable ht_eLp
  obtain ⟨ns, hns, hns_ae⟩ := htm.exists_seq_tendsto_ae
  let F : ℕ → (Fin N → E3) → ENNReal := fun k x =>
    ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x i - c' (fun l => x l.val)‖ ^ 2)
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    exact ((hφcd (ns k)).continuous.norm.pow 2).measurable.div
      (((continuous_apply i).measurable.sub
        (hc'_meas.comp (measurable_pi_lambda _ (fun l => measurable_pi_apply l.val)))).norm.pow_const 2)
  have hae_lim : (fun x : Fin N → E3 => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2)) =ᵐ[volume]
      (fun x => liminf (fun k => F k x) atTop) := by
    filter_upwards [hns_ae] with x hx
    have hft : Tendsto (fun k => F k x) atTop
        (nhds (ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2))) := by
      rw [hc'_eq x]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hx.norm.pow 2).div_const _))
    exact hft.liminf_eq.symm
  have ht_grad : ∀ a : Fin 3,
      Tendsto (fun k => ∫ x : Fin N → E3, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2) atTop
        (nhds (∫ x : Fin N → E3, ‖h i a x‖ ^ 2)) := by
    intro a
    refine tendsto_integral_norm_sq_of_l2 (fun k => hφd_mem (ns k) a) (hh i a) ?_
    refine squeeze_zero (fun k => integral_nonneg (fun _ => sq_nonneg _))
      (fun k => (hφh (ns k) i a).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hns.tendsto_atTop
  have ht_rhs : Tendsto (fun k => ENNReal.ofReal (4 * ∑ a : Fin 3,
      ∫ x : Fin N → E3, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2)) atTop
      (nhds (ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply Tendsto.const_mul
    exact tendsto_finsetSum _ (fun a _ => ht_grad a)
  calc ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2)
      = ∫⁻ x, liminf (fun k => F k x) atTop := lintegral_congr_ae hae_lim
    _ ≤ liminf (fun k => ∫⁻ x, F k x) atTop := lintegral_liminf_le hF_meas
    _ ≤ liminf (fun k => ENNReal.ofReal (4 * ∑ a : Fin 3,
          ∫ x, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2)) atTop := by
        apply liminf_le_liminf
        · exact Eventually.of_forall (fun k => hardy_slice_cc1 (hφcd (ns k)) (hφsupp (ns k)) i c' hc'_meas)
        · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
        · exact ht_rhs.isCoboundedUnder_ge
    _ = ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x, ‖h i a x‖ ^ 2) := ht_rhs.liminf_eq

lemma memLp_potential_mul {N : ℕ} (Z : ℝ) {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ)) :
    MemLp (fun x : Fin N → E3 => (potential Z x : ℂ) * u x) 2 := by
  have h1 : ∀ i : Fin N, MemLp (fun x : Fin N → E3 => (-(Z / ‖x i‖) : ℂ) * u x) 2 := by
    intro i
    have hbd := hardy_slice_h1 hu hh hwg i (fun _ => 0)
      (fun _ => Or.inl rfl) ⟨fun _ => 0, measurable_const, fun _ => rfl⟩
    have hm : AEStronglyMeasurable (fun x : Fin N → E3 => (-(Z / ‖x i‖) : ℂ) * u x) volume := by
      have hm1 : Measurable (fun x : Fin N → E3 => ((-(Z / ‖x i‖) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_const.div (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable).neg)
      convert hm1.aestronglyMeasurable.mul hu.aestronglyMeasurable using 1
      ext x; push_cast; rfl
    apply memLp_two_of_lintegral_sq_lt_top hm
    have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖(-(Z / ‖x i‖) : ℂ) * u x‖ ^ 2)) =
        (fun x => ENNReal.ofReal (Z ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - 0‖ ^ 2)) := by
      ext x
      rw [← ENNReal.ofReal_mul (sq_nonneg Z)]
      congr 1
      rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _), mul_pow, div_pow, sq_abs, sub_zero]
      ring
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hbd ENNReal.ofReal_lt_top)
  have h2 : ∀ i j : Fin N, i < j →
      MemLp (fun x : Fin N → E3 => ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x) 2 := by
    intro i j hij
    have hbd := hardy_slice_h1 hu hh hwg i (fun x => x j)
      (fun x => Or.inr ⟨j, hij.ne', rfl⟩)
      ⟨fun y : {k : Fin N // k ≠ i} → E3 => y ⟨j, hij.ne'⟩,
        measurable_pi_apply (⟨j, hij.ne'⟩ : {k : Fin N // k ≠ i}), fun _ => rfl⟩
    have hm : AEStronglyMeasurable (fun x : Fin N → E3 => ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x) volume :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.div ((continuous_apply i).dist (continuous_apply j)).measurable)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable
    apply memLp_two_of_lintegral_sq_lt_top hm
    have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖((1 / dist (x i) (x j) : ℝ) : ℂ) * u x‖ ^ 2)) =
        (fun x => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - x j‖ ^ 2)) := by
      ext x; congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
        abs_of_nonneg dist_nonneg, dist_eq_norm, mul_pow, div_pow, one_pow]
      ring
    rw [hrew]
    exact lt_of_le_of_lt hbd ENNReal.ofReal_lt_top
  have hrew : (fun x : Fin N → E3 => (potential Z x : ℂ) * u x) =
      (fun x => (∑ i : Fin N, (-(Z / ‖x i‖) : ℂ) * u x) +
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x else 0) := by
    ext x
    unfold potential
    push_cast
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [hrew]
  refine (memLp_finsetSum Finset.univ (fun i _ => h1 i)).add ?_
  refine memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum Finset.univ (fun j _ => ?_))
  split_ifs with hij
  · exact h2 i j hij
  · exact MemLp.zero
end OverchargedVirial

open MeasureTheory Filter Topology
open OMA.S_overcharged_atoms_have_no_bound_state
noncomputable section
namespace AtomicVirial
variable {N : ℕ}

/-! ### Coordinates and weak derivatives -/

abbrev X (N : ℕ) := Fin N → E3
abbrev Axis (N : ℕ) := Fin N × Fin 3
abbrev Spin (N : ℕ) := Fin N → Fin 2

def unitVec (a : Axis N) : X N := dir a.1 a.2

def D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Axis N)
    (f : X N → E) (x : X N) := fderiv ℝ f x (unitVec a)

lemma line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X N → E}
    (hf : ContDiff ℝ 1 f) (a : Axis N) (x : X N) :
    HasDerivAt (fun t : ℝ => f (x + t • unitVec a)) (D a f x) 0 :=
  (hf.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt _

lemma D_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X N → E}
    (hf : ContDiff ℝ 1 f) (a : Axis N) (x : X N) {r : E}
    (hd : HasDerivAt (fun t : ℝ => f (x + t • unitVec a)) r 0) : D a f x = r :=
  (line hf a x).unique hd

lemma continuous_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X N → E}
    (hf : ContDiff ℝ 1 f) (a : Axis N) : Continuous (D a f) :=
  ((hf.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const

lemma integral_D {f : X N → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (a : Axis N) :
    ∫ x, D a f x = 0 := by
  have h : Integrable (D a f) := (continuous_D hf a).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ (unitVec a))
  have k := hf.continuous.integrable_of_hasCompactSupport hs (μ := volume)
  have z := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : X N => (1 : ℝ)) (g := f) (v := unitVec a)
    (by simp) (by simp only [one_mul]; exact h) (by simpa using k)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by norm_num) x)
  simpa [D] using z

lemma basis_sum (w : X N) : (∑ a : Axis N, (w a.1 a.2) • unitVec a) = w := by
  funext i
  rw [Fintype.sum_prod_type]
  simp only [unitVec,dir,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
  ext j
  simp [Pi.single_apply]

lemma C2_of_D {f : X N → ℂ} (hf : ContDiff ℝ 1 f)
    (hd : ∀ a, ContDiff ℝ 1 (D a f)) : ContDiff ℝ 2 f := by
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  refine ⟨hf.differentiable (by norm_num),fun e => (by norm_num at e),?_⟩
  rw [contDiff_clm_apply_iff]
  intro w
  have eq : (fun x => fderiv ℝ f x w) =
      fun x => ∑ a : Axis N, w a.1 a.2 • D a f x := by
    funext x
    calc
      _ = fderiv ℝ f x (∑ a : Axis N, w a.1 a.2 • unitVec a) := by rw [basis_sum]
      _ = _ := by simp only [map_sum,map_smul,D]
  rw [eq]
  exact ContDiff.sum fun a _ => (contDiff_const (c := w a.1 a.2)).smul (hd a)

lemma D_comm {f : X N → ℂ} (hf : ContDiff ℝ 1 f)
    (hd : ∀ a, ContDiff ℝ 1 (D a f)) (a b : Axis N) (x : X N) :
    D a (D b f) x = D b (D a f) x := by
  have h := C2_of_D hf hd
  have hf' := (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hc (k : Axis N) : DifferentiableAt ℝ (fun _ : X N => unitVec k) x :=
    differentiableAt_const _
  unfold D
  rw [fderiv_clm_apply hf' (hc b),fderiv_clm_apply hf' (hc a)]
  simpa using (h.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq (unitVec a) (unitVec b)

def WeakEigen (Z E : ℝ) (ψ : Spin N → X N → ℂ)
    (g : Spin N → Fin N → Fin 3 → X N → ℂ) : Prop :=
  ∀ φ : Spin N → X N → ℂ, (∀ s, ContDiff ℝ 1 (φ s) ∧ HasCompactSupport (φ s)) →
    (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φ s) x (dir i a)) * g s i a x) +
      (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x) =
      (E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x

lemma single_test {Z E : ℝ} {ψ : Spin N → X N → ℂ}
    {g : Spin N → Fin N → Fin 3 → X N → ℂ} (he : WeakEigen Z E ψ g)
    (s : Spin N) (f : X N → ℂ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (1 / 2 : ℂ) * (∑ i, ∑ a, ∫ x, star (fderiv ℝ f x (dir i a)) * g s i a x) +
      (∫ x, (potential Z x : ℂ) * star (f x) * ψ s x) =
      (E : ℂ) * ∫ x, star (f x) * ψ s x := by
  classical
  let φ : Spin N → X N → ℂ := fun j => if j = s then f else fun _ => 0
  have hφ (j : Spin N) : ContDiff ℝ 1 (φ j) ∧ HasCompactSupport (φ j) := by
    unfold φ
    split
    · exact ⟨hf,hs⟩
    · exact ⟨contDiff_const,by simp [HasCompactSupport,tsupport]⟩
  have h := he φ hφ
  rw [Finset.sum_eq_single s,Finset.sum_eq_single s,Finset.sum_eq_single s] at h
  · simpa only [φ,if_true] using h
  all_goals first | (intro j _ hj; simp [φ,hj]) | simp

section

open OverchargedVirial

/-- Test a single spin component against a translate of the mollifier. -/
lemma mollified_test {Z E : ℝ} {ψ : Spin N → X N → ℂ}
    {g : Spin N → Fin N → Fin 3 → X N → ℂ} (he : WeakEigen Z E ψ g)
    (s : Spin N) (hg : ∀ i a, MemLp (g s i a) 2) (δ : ℝ) (hδ : 0 < δ) (x : X N) :
    (∑ i, ∑ a, fderiv ℝ (conv δ hδ (g s i a)) x (dir i a)) =
    (2 : ℝ) • (conv δ hδ (fun z => (potential Z z : ℂ) * ψ s z) x -
      E • conv δ hδ (ψ s) x) := by
  obtain ⟨hcd, hsupp, _, _, _⟩ := moll_props (N := N) δ hδ
  -- The translated test and its derivative follow the H1 convolution calculation.
  let φ : (Fin N → E3) → ℝ := fun z => moll δ hδ (x - z)
  have hφ_cd : ContDiff ℝ 1 φ := hcd.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := by
    let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ)
    intro z hz
    rw [Function.mem_support] at hz
    have hm : x - z ∈ tsupport (moll δ hδ) := subset_tsupport _ hz
    have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
      rwa [moll, b.tsupport_normed_eq] at hm
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  have hφ_fd : ∀ (i : Fin N) (a : Fin 3) z, fderiv ℝ φ z (dir i a) = -fderiv ℝ (moll δ hδ) (x - z) (dir i a) := by
    intro i a z
    have hsub : HasFDerivAt (fun w : Fin N → E3 => x - w) (-ContinuousLinearMap.id ℝ (Fin N → E3)) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
    have hd := (hcd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp z hsub
    change fderiv ℝ (moll δ hδ ∘ fun w => x - w) z (dir i a) = _
    rw [hd.fderiv]
    simp
  let F := Complex.ofRealCLM ∘ φ
  have cf : ContDiff ℝ 1 F := Complex.ofRealCLM.contDiff.comp hφ_cd
  have sf : HasCompactSupport F := hφ_supp.comp_left (map_zero Complex.ofRealCLM)
  have hf (z : X N) : star (F z) = (moll δ hδ (x-z) : ℂ) := by simp [F,φ]
  have df (i : Fin N) (a : Fin 3) (z : X N) :
      star (fderiv ℝ F z (dir i a)) = -(fderiv ℝ (moll δ hδ) (x-z) (dir i a) : ℂ) := by
    have d := Complex.ofRealCLM.hasFDerivAt.comp z
      ((hφ_cd.differentiable (by norm_num) z).hasFDerivAt)
    unfold F
    rw [d.fderiv]
    simp [hφ_fd]
  have kt (i : Fin N) (a : Fin 3) :
      (∫ z, star (fderiv ℝ F z (dir i a)) * g s i a z) =
        -fderiv ℝ (conv δ hδ (g s i a)) x (dir i a) := by
    rw [(conv_contDiff_and_fderiv δ hδ (hg i a)).2 x (dir i a), ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [df])
  have eq := single_test he s F cf sf
  simp only [kt,Finset.sum_neg_distrib,hf] at eq
  rw [conv_eq_swap,conv_eq_swap]
  have hP : (∫ z, (potential Z z : ℂ) * (moll δ hδ (x-z) : ℂ) * ψ s z) =
      ∫ z, (moll δ hδ (x-z) : ℂ) * ((potential Z z : ℂ) * ψ s z) := by
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp; ring)
  rw [hP] at eq
  simp only [Complex.real_smul,Complex.ofReal_ofNat]
  linear_combination -2 * eq

end

/-! ### Compact quadratic expressions and mollification -/

section

open scoped ENNReal

/-- From convergence in mean of nonnegative errors, extract a
pointwise convergent subsequence with a common integrable bound. -/
lemma envelope (d : ℕ → X N → ℝ) (hp : ∀ k x, 0 ≤ d k x) (hi : ∀ k, Integrable (d k))
    (hz : Tendsto (fun k => ∫ x, d k x) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (B : X N → ℝ), Integrable B ∧
      ∀ᵐ x, Tendsto (fun n => d (k n) x) atTop (𝓝 0) ∧ ∀ n, d (k n) x ≤ B x := by
  have sel (n : ℕ) : ∃ k, (∫ x, d k x) < (1/2 : ℝ)^n :=
    (hz.eventually (gt_mem_nhds (by positivity))).exists
  choose k hk using sel
  let e (n : ℕ) (x : X N) := ENNReal.ofReal (d (k n) x)
  have hm (n : ℕ) : AEMeasurable (e n) volume := (hi _).aemeasurable.ennreal_ofReal
  let H (x : X N) := ∑' n, e n x
  have hH : AEMeasurable H volume := AEMeasurable.tsum hm
  have hlt : (∫⁻ x, H x) < ∞ := by
    unfold H
    rw [lintegral_tsum hm]
    have hsum : Summable fun n : ℕ => (1/2 : ℝ)^n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine lt_of_le_of_lt (b := ∑' n : ℕ, ENNReal.ofReal ((1/2 : ℝ)^n)) ?_ ?_
    · apply ENNReal.tsum_le_tsum
      intro n
      unfold e
      rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hp _))]
      exact ENNReal.ofReal_le_ofReal (hk n).le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  refine ⟨k,fun x => (H x).toReal,integrable_toReal_of_lintegral_ne_top hH hlt.ne,?_⟩
  filter_upwards [ae_lt_top' hH hlt.ne] with x hx
  have hsum := ENNReal.summable_toReal (show (∑' n, e n x) ≠ ∞ from hx.ne)
  constructor
  · simpa only [e,ENNReal.toReal_ofReal (hp _ _)] using hsum.tendsto_atTop_zero
  intro n
  exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (ENNReal.le_tsum (f := fun n => e n x) n)

end

/-- The value, the coordinate derivatives, and the potential times the value.
The third component will have a separate mollification. -/
abbrev Wave (N : ℕ) := ℂ × (Axis N → ℂ) × ℂ

def sqSum (y : Wave N) : ℝ :=
  ‖y.1‖^2 + (∑ a, ‖y.2.1 a‖^2) + ‖y.2.2‖^2

lemma norm_sq_wave (y : Wave N) : ‖y‖^2 ≤ sqSum y := by
  let v := y.2.1
  let s := ∑ a, ‖v a‖^2
  have h0 : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 (a : Axis N) : ‖v a‖^2 ≤ s :=
    Finset.single_le_sum (f := fun b => ‖v b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : ‖v‖ ≤ Real.sqrt s := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    (fun a => Real.le_sqrt_of_sq_le (h1 a))
  have h3 : ‖v‖^2 ≤ s := by nlinarith [Real.sq_sqrt h0,norm_nonneg v]
  rw [Prod.norm_def,Prod.norm_def]
  change max ‖y.1‖ (max ‖v‖ ‖y.2.2‖) ^ 2 ≤ ‖y.1‖ ^ 2 + s + ‖y.2.2‖ ^ 2
  rcases le_total ‖v‖ ‖y.2.2‖ with l|l <;>
    simp only [max_eq_left l,max_eq_right l] <;>
    rw [max_def] <;> split <;> nlinarith [sq_nonneg ‖y.2.2‖,sq_nonneg ‖y.1‖]

lemma int_sqSum {u r : X N → ℂ} {g : Axis N → X N → ℂ}
    (hu : MemLp u 2) (hg : ∀ a, MemLp (g a) 2) (hr : MemLp r 2) :
    Integrable (fun x => sqSum (u x,(fun a => g a x),r x)) :=
  (hu.norm.integrable_sq.add
    (integrable_finsetSum Finset.univ fun a _ => (hg a).norm.integrable_sq)).add hr.norm.integrable_sq

lemma eval_sqSum {u r : X N → ℂ} {g : Axis N → X N → ℂ}
    (hu : MemLp u 2) (hg : ∀ a, MemLp (g a) 2) (hr : MemLp r 2) :
    (∫ x, sqSum (u x,(fun a => g a x),r x)) =
       (∫ x, ‖u x‖^2) + (∑ a, ∫ x, ‖g a x‖^2) + ∫ x, ‖r x‖^2 := by
  have hi (a : Axis N) (_ : a ∈ Finset.univ) :
      Integrable (fun x => ‖g a x‖^2) := (hg a).norm.integrable_sq
  simp only [sqSum]
  have hsum : Integrable (fun x => ‖u x‖^2 + ∑ a, ‖g a x‖^2) :=
    hu.norm.integrable_sq.add (integrable_finsetSum _ hi)
  rw [integral_add hsum hr.norm.integrable_sq,
    integral_add hu.norm.integrable_sq (integrable_finsetSum _ hi), integral_finsetSum _ hi]

lemma quad_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (q : X N → Y → ℝ) (hq : Continuous (Function.uncurry q))
    (hom : ∀ (x : X N) (r : ℝ) (y : Y), q x (r • y) = r^2 * q x y)
    (K : Set (X N)) (hK : IsCompact K) (supp : ∀ x ∉ K, ∀ y, q x y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖q x y‖ ≤ C * ‖y‖^2 := by
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0 : Y) 1)).exists_bound_of_continuousOn
    hq.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  by_cases hx : x ∈ K
  · by_cases hy : y = 0
    · subst y
      have hh := hom x 0 (0 : Y)
      simp only [zero_smul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul] at hh
      simp [hh]
    let u := ‖y‖⁻¹ • y
    have hu : u ∈ Metric.closedBall (0 : Y) 1 := by
      rw [mem_closedBall_zero_iff]
      exact (norm_smul_inv_norm (𝕜 := ℝ) hy).le
    have hb : ‖q x u‖ ≤ max C 0 := (hC (x,u) ⟨hx,hu⟩).trans (le_max_left _ _)
    have he := hom x ‖y‖ u
    rw [show ‖y‖ • u = y from smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y] at he
    rw [he,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  · rw [supp x hx y, norm_zero]
    exact mul_nonneg h0 (sq_nonneg _)

/-- A compactly supported quadratic identity survives simultaneous
L² approximation of the function, gradient, and potential product. -/
lemma graph_limit (q : X N → Wave N → ℝ) (hq : Continuous (Function.uncurry q))
    (hom : ∀ x (r : ℝ) y, q x (r • y) = r^2 * q x y)
    (K : Set (X N)) (hK : IsCompact K) (supp : ∀ x ∉ K, ∀ y, q x y = 0)
    (u : X N → Wave N) (hu : AEStronglyMeasurable u volume)
    (hui : Integrable (fun x => sqSum (u x)))
    (v : ℕ → X N → Wave N) (hv : ∀ n, Continuous (v n))
    (hi : ∀ n, Integrable (fun x => sqSum (v n x - u x)))
    (hz : Tendsto (fun n => ∫ x, sqSum (v n x - u x)) atTop (𝓝 0))
    (heq : ∀ n, (∫ x, q x (v n x)) = 0) :
    Integrable (fun x => q x (u x)) ∧ (∫ x, q x (u x)) = 0 := by
  obtain ⟨C,hC,hbound⟩ := quad_bound q hq hom K hK supp
  have hqm : AEStronglyMeasurable (fun x => q x (u x)) volume :=
    hq.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hu)
  have int : Integrable (fun x => q x (u x)) :=
    (hui.const_mul C).mono' hqm (ae_of_all _ fun x =>
      (hbound x (u x)).trans (mul_le_mul_of_nonneg_left (norm_sq_wave _) hC))
  let d (n : ℕ) (x : X N) := sqSum (v n x - u x)
  have hp (n : ℕ) (x : X N) : 0 ≤ d n x := (sq_nonneg _).trans (norm_sq_wave _)
  obtain ⟨k,B,hB,hlim⟩ := envelope d hp hi hz
  let H (x : X N) := C * (2 * B x + 2 * sqSum (u x))
  have hH : Integrable H := ((hB.const_mul 2).add (hui.const_mul 2)).const_mul C
  have conv : Tendsto (fun n => ∫ x, q x (v (k n) x)) atTop (𝓝 (∫ x, q x (u x))) := by
    apply tendsto_integral_of_dominated_convergence H _ hH
    · intro n
      filter_upwards [hlim] with x hx
      apply (hbound x (v (k n) x)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      have he : ‖v (k n) x - u x‖^2 ≤ B x := (norm_sq_wave _).trans (hx.2 n)
      have ht := norm_le_norm_sub_add (v (k n) x) (u x)
      have ht' := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [norm_sq_wave (u x), sq_nonneg (‖v (k n) x - u x‖ - ‖u x‖)]
    · filter_upwards [hlim] with x hx
      have hpt : Tendsto (fun n => v (k n) x) atTop (𝓝 (u x)) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [hx.1.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
        rw [dist_eq_norm]
        exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((norm_sq_wave _).trans_lt hn)
      exact hq.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hpt)
    · intro n
      exact (hq.comp (continuous_id.prodMk (hv (k n)))).aestronglyMeasurable
  simp only [heq] at conv
  exact ⟨int,tendsto_nhds_unique conv tendsto_const_nhds⟩

section

open OverchargedVirial

def SmoothSol (E : ℝ) (w : X N → Wave N) : Prop :=
  ContDiff ℝ 1 (fun x => (w x).1) ∧
  (∀ a, ContDiff ℝ 1 (fun x => (w x).2.1 a)) ∧
  (∀ a, D a (fun x => (w x).1) = fun x => (w x).2.1 a) ∧
  ∀ x, ∑ a, D a (fun y => (w y).2.1 a) x = (2 : ℝ) • ((w x).2.2 - E • (w x).1)

def smoothed (k : ℕ) (f : X N → ℂ) :=
  conv (1 / ((k : ℝ)+1)) (by positivity) f

lemma l2_smooth {f : X N → ℂ} (hf : MemLp f 2) (k : ℕ) :
    MemLp (smoothed k f) 2 := (conv_l2_bound _ _ hf).1

lemma cd_smooth {f : X N → ℂ} (hf : MemLp f 2) (k : ℕ) :
    ContDiff ℝ 1 (smoothed k f) := (conv_contDiff_and_fderiv _ _ hf).1

lemma limit_smooth {f : X N → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => ∫ x, ‖smoothed k f x - f x‖^2) atTop (𝓝 0) :=
  tendsto_conv_l2 hf

def triple (u : X N → ℂ) (g : Axis N → X N → ℂ) (r : X N → ℂ) (x : X N) :
    Wave N := (u x, (fun a => g a x), r x)

def regular (k : ℕ) (u : X N → ℂ) (g : Axis N → X N → ℂ) (r : X N → ℂ) :=
  triple (smoothed k u) (fun a => smoothed k (g a)) (smoothed k r)

lemma regular_solution {Z E : ℝ} {ψ : Spin N → X N → ℂ}
    {g : Spin N → Fin N → Fin 3 → X N → ℂ}
    (hψ : ∀ s, MemLp (ψ s) 2) (hg : ∀ s i a, MemLp (g s i a) 2)
    (hw : IsWeakGrad ψ g) (he : WeakEigen Z E ψ g) (s : Spin N) (k : ℕ) :
    SmoothSol E (regular k (ψ s) (fun a => g s a.1 a.2)
      (fun x => (potential Z x : ℂ) * ψ s x)) := by
  refine ⟨cd_smooth (hψ s) k, fun a => cd_smooth (hg s _ _) k, ?_, ?_⟩
  · intro a
    funext x
    exact conv_fderiv_eq_conv_weakGrad _ _ (hψ s)
      (h := g s) (fun φ hφ hs => hw φ hφ hs s) x a.1 a.2
  intro x
  rw [Fintype.sum_prod_type]
  exact mollified_test he s (hg s) _ _ x

lemma regular_cont {u r : X N → ℂ} {g : Axis N → X N → ℂ} (hu : MemLp u 2)
    (hg : ∀ a, MemLp (g a) 2) (hr : MemLp r 2) (k : ℕ) : Continuous (regular k u g r) :=
  (cd_smooth hu k).continuous.prodMk
    ((continuous_pi fun a => (cd_smooth (hg a) k).continuous).prodMk (cd_smooth hr k).continuous)

lemma triple_meas {u r : X N → ℂ} {g : Axis N → X N → ℂ} (hu : MemLp u 2)
    (hg : ∀ a, MemLp (g a) 2) (hr : MemLp r 2) :
    AEStronglyMeasurable (triple u g r) volume := by
  have h : AEMeasurable (fun x a => g a x) volume := aemeasurable_pi_iff.mpr fun a => (hg a).aemeasurable
  exact hu.aestronglyMeasurable.prodMk (h.aestronglyMeasurable.prodMk hr.aestronglyMeasurable)

lemma regular_error {u r : X N → ℂ} {g : Axis N → X N → ℂ} (hu : MemLp u 2)
    (hg : ∀ a, MemLp (g a) 2) (hr : MemLp r 2) (k : ℕ) :
    Integrable (fun x => sqSum (regular k u g r x - triple u g r x)) :=
  int_sqSum ((l2_smooth hu k).sub hu) (fun a => (l2_smooth (hg a) k).sub (hg a))
    ((l2_smooth hr k).sub hr)

lemma regular_limit {u r : X N → ℂ} {g : Axis N → X N → ℂ} (hu : MemLp u 2)
    (hg : ∀ a, MemLp (g a) 2) (hr : MemLp r 2) :
    Tendsto (fun k => ∫ x, sqSum (regular k u g r x - triple u g r x)) atTop (𝓝 0) := by
  have h (k : ℕ) : (∫ x, sqSum (regular k u g r x - triple u g r x)) =
      (∫ x, ‖smoothed k u x - u x‖^2) +
      (∑ a, ∫ x, ‖smoothed k (g a) x - g a x‖^2) + (∫ x, ‖smoothed k r x - r x‖^2) :=
    eval_sqSum ((l2_smooth hu k).sub hu) (fun a => (l2_smooth (hg a) k).sub (hg a))
      ((l2_smooth hr k).sub hr)
  simp only [h]
  have h0 : Tendsto (fun k => ∑ a, ∫ x, ‖smoothed k (g a) x - g a x‖^2) atTop
      (𝓝 (∑ _a : Axis N, (0 : ℝ))) := tendsto_finsetSum _ (fun a _ => limit_smooth (hg a))
  simpa only [Finset.sum_const_zero, add_zero] using ((limit_smooth hu).add h0).add (limit_smooth hr)

end

/-! ### The local divergence identity and passage to weak solutions -/

/-!
Coordinate form of the stationary stress identity. All scalar products
of complex numbers in this argument are real scalar products.
-/

abbrev Field (N : ℕ) := Axis N → X N → ℝ
def values (v : Field N) (x : X N) (a : Axis N) := v a x
def jac (v : Field N) (x : X N) (a j : Axis N) := D a (v j) x
def grad (b : X N → ℝ) (x : X N) (a : Axis N) := D a b x
def divAt (v : Field N) (x : X N) := ∑ a, D a (v a) x

def mult (v : Axis N → ℝ) (b : ℝ) (y : Wave N) :=
  (∑ a, v a • y.2.1 a) + b • y.1

def flux (E : ℝ) (v : Axis N → ℝ) (b : ℝ) (w : Axis N → ℝ) (P : ℝ)
    (y : Wave N) (a : Axis N) : ℝ :=
  inner ℝ (y.2.1 a) (mult v b y) - v a / 2 * (∑ j, ‖y.2.1 j‖^2) +
    (w a - (P-E) * v a) * ‖y.1‖^2

def strain (dv : Axis N → Axis N → ℝ) (g : Axis N → ℂ) :=
  ∑ a, ∑ j, dv a j * inner ℝ (g a) (g j)

def kinetic (dv : Axis N → Axis N → ℝ) (db w : Axis N → ℝ) (dw : ℝ)
    (y : Wave N) :=
  strain dv y.2.1 + (∑ a, (db a + 2 * w a) * inner ℝ y.1 (y.2.1 a)) + dw * ‖y.1‖^2

def report (v w : Field N) (b P : X N → ℝ) (x : X N) (y : Wave N) :=
  kinetic (jac v x) (grad b x) (values w x) (divAt w x) y -
    (∑ a, v a x * D a P x) * ‖y.1‖^2 +
    2 * inner ℝ (y.2.2 - P x • y.1) (mult (values v x) (b x) y)

def packet (E : ℝ) (v w : Field N) (b P α : X N → ℝ) (x : X N) (y : Wave N) :=
  (∑ a, D a α x * flux E (values v x) (b x) (values w x) (P x) y a) +
    α x * report v w b P x y

lemma mult_scale (v : Axis N → ℝ) (b : ℝ) (y : Wave N) (r : ℝ) :
    mult v b (r • y) = r • mult v b y := by
  simp only [mult, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,smul_add,Finset.smul_sum]
  simp only [smul_comm r]

lemma packet_scale (E : ℝ) (v w : Field N) (b P α : X N → ℝ) (x : X N) (r : ℝ)
    (y : Wave N) : packet E v w b P α x (r • y) = r^2 * packet E v w b P α x y := by
  have a (z : ℂ) : ‖r • z‖ ^ 2 = r^2 * ‖z‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h1 : flux E (values v x) (b x) (values w x) (P x) (r • y) =
      fun i => r^2 * flux E (values v x) (b x) (values w x) (P x) y i := by
    funext i
    simp only [flux,mult_scale,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      real_inner_smul_left,real_inner_smul_right,a,← Finset.mul_sum]
    ring
  have h2 : strain (jac v x) (r • y).2.1 = r^2 * strain (jac v x) y.2.1 := by
    simp only [strain,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,
      real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold packet report kinetic
  rw [h1,h2]
  have h3 : (r • y).2.2 - P x • (r • y).1 = r • (y.2.2 - P x • y.1) := by
    simp only [Prod.smul_snd,Prod.smul_fst,smul_sub,smul_comm r]
  rw [h3,mult_scale,real_inner_smul_left,real_inner_smul_right]
  simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,a]
  have hh (p q : ℝ) : p * (r * (r * q)) = r^2 * (p * q) := by ring
  have ht (p q : ℝ) : p * (r^2 * q) = r^2 * (p * q) := by ring
  simp only [hh,ht,← Finset.mul_sum]
  ring

section

def Hess (u : X N → Wave N) (x : X N) (a j : Axis N) := D a (fun z => (u z).2.1 j) x

def currents (E : ℝ) (v w : Field N) (b P : X N → ℝ) (u : X N → Wave N)
    (a : Axis N) (x : X N) :=
  flux E (values v x) (b x) (values w x) (P x) (u x) a

def rate (E : ℝ) (v w : Field N) (b P : X N → ℝ) (u : X N → Wave N)
    (a : Axis N) (x : X N) :=
  let y := u x
  let g := y.2.1
  let dm := (∑ j, (v j x • Hess u x a j + D a (v j) x • g j)) +
       (b x • g a + D a b x • y.1)
  inner ℝ (g a) dm + inner ℝ (Hess u x a a) (mult (values v x) (b x) y) -
    (D a (v a) x / 2 * (∑ j, ‖g j‖^2) +
      v a x / 2 * ∑ j, 2 * inner ℝ (g j) (Hess u x a j)) +
    ((D a (w a) x - (D a P x * v a x + (P x - E) * D a (v a) x)) * ‖y.1‖^2 +
      (w a x - (P x - E) * v a x) * (2 * inner ℝ y.1 (g a)))

variable {E : ℝ} {v w : Field N} {b P : X N → ℝ} {u : X N → Wave N}

lemma cd_currents (hv : ∀ a, ContDiff ℝ 1 (v a)) (hw : ∀ a, ContDiff ℝ 1 (w a))
    (hb : ContDiff ℝ 1 b) (hP : ContDiff ℝ 1 P) (hu : SmoothSol E u) (a : Axis N) :
    ContDiff ℝ 1 (currents E v w b P u a) := by
  have f := hu.1
  have g := hu.2.1
  have hm : ContDiff ℝ 1 (fun x => mult (values v x) (b x) (u x)) :=
    (ContDiff.sum fun j _ => (hv j).fun_smul (g j)).add (hb.fun_smul f)
  have hh : ContDiff ℝ 1 (fun x => ∑ j, ‖(u x).2.1 j‖^2) :=
    ContDiff.sum fun j _ => (g j).norm_sq ℝ
  exact (((g a).inner ℝ hm).sub (((hv a).div_const 2).mul hh)).add
    (((hw a).sub ((hP.sub contDiff_const).mul (hv a))).mul (f.norm_sq ℝ))

lemma D_currents (hv : ∀ a, ContDiff ℝ 1 (v a)) (hw : ∀ a, ContDiff ℝ 1 (w a))
    (hb : ContDiff ℝ 1 b) (hP : ContDiff ℝ 1 P) (hu : SmoothSol E u) (a : Axis N) (x : X N) :
    D a (currents E v w b P u a) x = rate E v w b P u a x := by
  have hf := line hu.1 a x
  rw [hu.2.2.1 a] at hf
  have hg (j : Axis N) := line (hu.2.1 j) a x
  have hm := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (line (hv j) a x).fun_smul (hg j))).fun_add ((line hb a x).fun_smul hf)
  have hn := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hg j).norm_sq
  have hd := ((hg a).inner ℝ hm).fun_sub (((line (hv a) a x).div_const 2).fun_mul hn)
  have hr := (line (hw a) a x).fun_sub
    (((line hP a x).sub_const E).fun_mul (line (hv a) a x))
  apply D_eq (cd_currents hv hw hb hP hu a) a x
  simpa only [zero_smul,add_zero,rate,Hess,currents,flux,mult,values] using
    hd.fun_add (hr.fun_mul hf.norm_sq)

end

section

variable {E : ℝ} {u : X N → Wave N} {v w : Field N} {b P : X N → ℝ}

lemma hess_symm (hu : SmoothSol E u) (x : X N) (a j : Axis N) :
    Hess u x a j = Hess u x j a := by
  have hc (k : Axis N) : ContDiff ℝ 1 (D k (fun z => (u z).1)) := by
    rw [hu.2.2.1 k]
    exact hu.2.1 k
  have h := D_comm hu.1 hc a j x
  rw [hu.2.2.1 j,hu.2.2.1 a] at h
  exact h

lemma transport_cancel (hu : SmoothSol E u) (x : X N) (v : Field N) :
    (∑ a, ∑ j, v j x * inner ℝ ((u x).2.1 a) (Hess u x a j)) =
      ∑ a, v a x * ∑ j, inner ℝ ((u x).2.1 j) (Hess u x a j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hess_symm hu x j a]

lemma rate_eq (E : ℝ) (v w : Field N) (b P : X N → ℝ) (u : X N → Wave N)
    (a : Axis N) (x : X N) :
    let y := u x
    let g := y.2.1
    rate E v w b P u a x =
      inner ℝ (Hess u x a a) (mult (values v x) (b x) y) +
      (∑ j, v j x * inner ℝ (g a) (Hess u x a j)) -
      v a x * (∑ j, inner ℝ (g j) (Hess u x a j)) +
      (∑ j, D a (v j) x * inner ℝ (g a) (g j)) +
      b x * ‖g a‖^2 - D a (v a) x * ((∑ j, ‖g j‖^2) / 2) +
      (D a b x + 2 * w a x) * inner ℝ y.1 (g a) +
      D a (w a) x * ‖y.1‖^2 - (v a x * D a P x) * ‖y.1‖^2 -
      (P x - E) * (D a (v a) x * ‖y.1‖^2 + 2 * (v a x * inner ℝ y.1 (g a))) := by
  dsimp only [rate]
  simp only [inner_add_right,inner_sum,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [real_inner_comm (u x).1 ((u x).2.1 a)]
  ring

set_option maxHeartbeats 700000 in
lemma rate_sum (hu : SmoothSol E u) (hdiv : ∀ x, divAt v x = 2 * b x)
    (w : Field N) (P : X N → ℝ) (x : X N) :
    (∑ a, rate E v w b P u a x) = report v w b P x (u x) := by
  let M := mult (values v x) (b x) (u x)
  have hm : inner ℝ (u x).1 M =
      (∑ a, v a x * inner ℝ (u x).1 ((u x).2.1 a)) + b x * ‖(u x).1‖^2 := by
    simp only [M,mult,inner_add_right,inner_sum,real_inner_smul_right,
      real_inner_self_eq_norm_sq,values]
  have hd : (∑ a, D a (v a) x) = 2 * b x := hdiv x
  have hΔ : ∑ a, Hess u x a a = (2 : ℝ) • ((u x).2.2 - E • (u x).1) := hu.2.2.2 x
  simp only [rate_eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,← sum_inner]
  rw [transport_cancel hu x v,hΔ,hd]
  unfold report kinetic strain jac grad values divAt
  simp only [real_inner_smul_left,inner_sub_left]
  change inner ℝ (u x).1 (mult (fun a => v a x) (b x) (u x)) = _ at hm
  rw [hm]
  ring

end

section

variable {E : ℝ} {v w : Field N} {b P α : X N → ℝ}

lemma packet_smooth (hv : ∀ a, ContDiff ℝ 1 (v a)) (hw : ∀ a, ContDiff ℝ 1 (w a))
    (hb : ContDiff ℝ 1 b) (hP : ContDiff ℝ 1 P) (ha : ContDiff ℝ 1 α)
    (hs : HasCompactSupport α) (hd : ∀ x, divAt v x = 2 * b x)
    {u : X N → Wave N} (hu : SmoothSol E u) :
    (∫ x, packet E v w b P α x (u x)) = 0 := by
  let J := currents E v w b P u
  let F (a : Axis N) := α * J a
  have cf (a : Axis N) : ContDiff ℝ 1 (F a) := ha.mul (cd_currents hv hw hb hP hu a)
  have sf (a : Axis N) : HasCompactSupport (F a) := hs.mul_right
  have deq (a : Axis N) (x : X N) :
      D a (F a) x = D a α x * J a x + α x * rate E v w b P u a x := by
    have h := (line ha a x).fun_mul (line (cd_currents hv hw hb hP hu a) a x)
    apply D_eq (cf a) a x
    simpa only [zero_smul,add_zero,D_currents hv hw hb hP hu, F,J,Pi.mul_def] using h
  have peq (x : X N) : packet E v w b P α x (u x) = ∑ a, D a (F a) x := by
    simp only [deq,Finset.sum_add_distrib,← Finset.mul_sum,rate_sum hu hd]
    rfl
  have hi (a : Axis N) (_ : a ∈ Finset.univ) : Integrable (D a (F a)) :=
    (continuous_D (cf a) a).integrable_of_hasCompactSupport
      ((sf a).fderiv_apply ℝ (unitVec a))
  simp only [peq]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero (fun a _ => integral_D (cf a) (sf a) a)

lemma packet_supp (E : ℝ) (v w : Field N) (b P α : X N → ℝ) (x : X N)
    (hx : x ∉ tsupport α) (y : Wave N) : packet E v w b P α x y = 0 := by
  have dz (a : Axis N) : D a α x = 0 := by
    unfold D
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  simp only [packet,dz,image_eq_zero_of_notMem_tsupport hx,zero_mul,Finset.sum_const_zero,add_zero]

set_option maxHeartbeats 1000000 in
lemma packet_cont (E : ℝ) (hv : ∀ a, ContDiff ℝ 1 (v a)) (hw : ∀ a, ContDiff ℝ 1 (w a))
    (hb : ContDiff ℝ 1 b) (hP : ContDiff ℝ 1 P) (ha : ContDiff ℝ 1 α) :
    Continuous (Function.uncurry (packet E v w b P α)) := by
  have cv (i) := (hv i).continuous
  have cw (i) := (hw i).continuous
  have cv' (i j) := continuous_D (hv j) i
  have cw' (i j) := continuous_D (hw j) i
  have cb := hb.continuous
  have cb' (i) := continuous_D hb i
  have cp := hP.continuous
  have cp' (i) := continuous_D hP i
  have ca := ha.continuous
  have ca' (i) := continuous_D ha i
  change Continuous (fun z : X N × Wave N => packet E v w b P α z.1 z.2)
  simp only [packet,flux,report,kinetic,strain,mult,divAt,jac,grad,values]
  fun_prop

end

section

open OverchargedVirial

/-- The compactly tested divergence identity. The scalar P is arbitrary,
so it may regularize the singular Coulomb potential independently of the
test fields. -/
def Tested (E : ℝ) (Y : X N → Wave N) : Prop :=
  ∀ (v w : Field N) (b P α : X N → ℝ), (∀ a, ContDiff ℝ 1 (v a)) →
    (∀ a, ContDiff ℝ 1 (w a)) → ContDiff ℝ 1 b → ContDiff ℝ 1 P → ContDiff ℝ 1 α →
    HasCompactSupport α → (∀ x, divAt v x = 2 * b x) →
    Integrable (fun x => packet E v w b P α x (Y x)) ∧
    (∫ x, packet E v w b P α x (Y x)) = 0

theorem weak_identity {Z E : ℝ} {ψ : Spin N → X N → ℂ}
    {g : Spin N → Fin N → Fin 3 → X N → ℂ}
    (hψ : ∀ s, MemLp (ψ s) 2) (hg : ∀ s i a, MemLp (g s i a) 2)
    (hw : IsWeakGrad ψ g) (he : WeakEigen Z E ψ g) (s : Spin N) :
    Tested E (triple (ψ s) (fun a => g s a.1 a.2)
      (fun x => (potential Z x : ℂ) * ψ s x)) := by
  have hg' (a : Axis N) := hg s a.1 a.2
  have hp := memLp_potential_mul Z (hψ s) (hg s) (fun f h k => hw f h k s)
  intro v w b P α hv hw' hb hP ha hs hd
  exact graph_limit _ (packet_cont E hv hw' hb hP ha) (packet_scale E v w b P α)
    (tsupport α) hs (packet_supp E v w b P α) _
    (triple_meas (hψ s) hg' hp) (int_sqSum (hψ s) hg' hp)
    _ (regular_cont (hψ s) hg' hp) (regular_error (hψ s) hg' hp)
    (regular_limit (hψ s) hg' hp)
    (fun k => packet_smooth hv hw' hb hP ha hs hd (regular_solution hψ hg hw he s k))

end

/-! ### Lower limits of integrals -/

section

open scoped ENNReal

lemma lower_limit (f : ℕ → X N → ℝ) (g B : X N → ℝ) (hi : ∀ n, Integrable (f n))
    (h : ∀ n, (∫ x, f n x) ≤ 0) (hB : Integrable B) (hB' : ∀ x, 0 ≤ B x)
    (hb : ∀ᵐ x, ∀ n, -B x ≤ f n x) (hg : ∀ᵐ x, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    Integrable g ∧ (∫ x, g x) ≤ 0 := by
  let F (n : ℕ) (x : X N) := ENNReal.ofReal (f n x + B x)
  have hip (n : ℕ) : Integrable (fun x => f n x + B x) := (hi n).add hB
  have hm (n : ℕ) : AEMeasurable (F n) volume := (hip n).aemeasurable.ennreal_ofReal
  have small (n : ℕ) : (∫⁻ x, F n x) ≤ ENNReal.ofReal (∫ x, B x) := by
    have hh : 0 ≤ᵐ[volume] (fun x => f n x + B x) := by
      filter_upwards [hb] with x hx
      exact neg_le_iff_add_nonneg.mp (hx n)
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hip n) hh,integral_add (hi n) hB]
    exact ENNReal.ofReal_le_ofReal (add_le_of_nonpos_left (h n))
  let G (x : X N) := ENNReal.ofReal (g x + B x)
  have me : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) hg
  have mG : AEMeasurable G volume := (me.add hB.1).aemeasurable.ennreal_ofReal
  have bd : (∫⁻ x, G x) ≤ ENNReal.ofReal (∫ x, B x) := by
    have lim : G =ᵐ[volume] fun x => liminf (fun n => F n x) atTop := by
      filter_upwards [hg] with x hx
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hx.add_const (B x))).liminf_eq.symm
    rw [lintegral_congr_ae lim]
    exact (lintegral_liminf_le' hm).trans
      (liminf_le_of_frequently_le (Eventually.of_forall small).frequently)
  have gi := integrable_toReal_of_lintegral_ne_top mG
    (lt_of_le_of_lt bd ENNReal.ofReal_lt_top).ne
  have gp : 0 ≤ᵐ[volume] (fun x => g x + B x) := by
    filter_upwards [hg,hb] with x hx bx
    exact neg_le_iff_add_nonneg.mp (ge_of_tendsto hx (Eventually.of_forall bx))
  have ga : Integrable (fun x => g x + B x) := by
    apply gi.congr
    filter_upwards [gp] with x hx
    exact ENNReal.toReal_ofReal hx
  have ig : Integrable g := by
    have i : Integrable (fun x => g x + B x - B x) := ga.sub hB
    simpa using i
  unfold G at bd
  rw [← ofReal_integral_eq_lintegral_ofReal ga gp,integral_add ig hB,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hB')] at bd
  exact ⟨ig,by linarith⟩

lemma squeeze_integral {g f B : X N → ℝ} (hf : Integrable f) (hb : Integrable B)
    (hg : AEStronglyMeasurable g volume) (lo : ∀ᵐ x, -B x ≤ g x) (hi : g ≤ᵐ[volume] f)
    (hs : (∫ x, f x) ≤ 0) : Integrable g ∧ (∫ x, g x) ≤ 0 := by
  have ha : Integrable (fun x => g x + B x) := by
    apply Integrable.mono_nonneg (hf.add hb) (hg.add hb.1)
    · filter_upwards [lo] with x h
      exact neg_le_iff_add_nonneg.mp h
    filter_upwards [hi] with x h
    exact add_le_add_left h _
  have i : Integrable (fun x => g x + B x - B x) := ha.sub hb
  have ig : Integrable g := by simpa using i
  exact ⟨ig,(integral_mono_ae ig hf hi).trans hs⟩

end

/-! ### Radial fields and their derivatives -/

section

/- A bounded radial approximation of the multiplier |x| x. The parameters
used in the identities are strictly positive. We keep formulas at zero
for the pointwise limits away from the singular set. -/
def rad (d : ℝ) (z : E3) := Real.sqrt (‖z‖^2 + d^2)
def atten (d : ℝ) (z : E3) := (1 + d^2 * rad d z ^ 2)⁻¹
def gain (d : ℝ) (z : E3) := rad d z * atten d z
def slope (d : ℝ) (z : E3) := atten d z * (2 * atten d z - 1) / rad d z
def curve (d : ℝ) (z : E3) :=
  atten d z * (8 * atten d z ^ 2 - 12 * atten d z + 3) / rad d z ^ 3
def vel (d : ℝ) (z : E3) := gain d z • z
def corr (d : ℝ) (z : E3) := (rad d z)⁻¹ • z
def localB (d : ℝ) (z : E3) := (3 * gain d z + slope d z * ‖z‖^2) / 2
def gradB (d : ℝ) (z : E3) := (5 * slope d z + curve d z * ‖z‖^2) / 2
def divW (d : ℝ) (z : E3) := 3 / rad d z - ‖z‖^2 / rad d z^3

variable {d : ℝ}

lemma rad_sq (d : ℝ) (z : E3) : rad d z ^ 2 = ‖z‖^2 + d^2 :=
  Real.sq_sqrt (by positivity)

lemma rad_ge (d : ℝ) (z : E3) : ‖z‖ ≤ rad d z := by
  rw [rad, Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg d)

lemma rad_le (hd : 0 ≤ d) (z : E3) : rad d z ≤ ‖z‖ + d := by
  rw [rad, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [mul_nonneg hd (norm_nonneg z)]⟩

lemma rad_pos (hd : 0 < d) (z : E3) : 0 < rad d z := by unfold rad; positivity
lemma rad_pos' (d : ℝ) {z : E3} (hz : z ≠ 0) : 0 < rad d z :=
  (norm_pos_iff.mpr hz).trans_le (rad_ge d z)

lemma den_pos (d : ℝ) (z : E3) : 0 < 1 + d^2 * rad d z^2 := by positivity
lemma atten_pos (d : ℝ) (z : E3) : 0 < atten d z := inv_pos.mpr (den_pos d z)
lemma atten_le (d : ℝ) (z : E3) : atten d z ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact le_add_of_nonneg_right (by positivity)

lemma atten_eq (d : ℝ) (z : E3) : atten d z * (1 + d^2 * rad d z^2) = 1 :=
  inv_mul_cancel₀ (den_pos d z).ne'

lemma gain_nn (d : ℝ) (z : E3) : 0 ≤ gain d z :=
  mul_nonneg (Real.sqrt_nonneg _) (atten_pos d z).le

lemma gain_rad (d : ℝ) (z : E3) : gain d z ≤ rad d z :=
  mul_le_of_le_one_right (Real.sqrt_nonneg _) (atten_le d z)

@[simp] lemma rad_zero (z : E3) : rad 0 z = ‖z‖ := by simp [rad, Real.sqrt_sq (norm_nonneg z)]
@[simp] lemma atten_zero (z : E3) : atten 0 z = 1 := by simp [atten]
@[simp] lemma gain_zero (z : E3) : gain 0 z = ‖z‖ := by simp [gain]
@[simp] lemma slope_zero (z : E3) : slope 0 z = 1 / ‖z‖ := by simp [slope]; ring
@[simp] lemma curve_zero (z : E3) : curve 0 z = -1 / ‖z‖^3 := by simp [curve]; ring

end

section

variable {d : ℝ}

lemma rad_c1 (hd : 0 < d) : ContDiff ℝ 1 (rad d) :=
  ((contDiff_id.norm_sq ℝ).add (contDiff_const (c := d^2))).sqrt
    (fun x => by change ‖x‖^2 + d^2 ≠ 0; positivity)

lemma atten_c1 (hd : 0 < d) : ContDiff ℝ 1 (atten d) :=
  (contDiff_const.add (contDiff_const.mul ((rad_c1 hd).pow 2))).inv
    (fun x => (den_pos d x).ne')

lemma gain_c1 (hd : 0 < d) : ContDiff ℝ 1 (gain d) :=
  (rad_c1 hd).mul (atten_c1 hd)

lemma slope_c1 (hd : 0 < d) : ContDiff ℝ 1 (slope d) :=
  ((atten_c1 hd).mul ((contDiff_const.mul (atten_c1 hd)).sub contDiff_const)).div
    (rad_c1 hd) (fun z => (rad_pos hd z).ne')

lemma vel_c1 (hd : 0 < d) : ContDiff ℝ 1 (vel d) := (gain_c1 hd).smul contDiff_id

lemma corr_c1 (hd : 0 < d) : ContDiff ℝ 1 (corr d) :=
  ((rad_c1 hd).inv (fun z => (rad_pos hd z).ne')).smul contDiff_id

lemma localB_c1 (hd : 0 < d) : ContDiff ℝ 1 (localB d) :=
  ((contDiff_const.mul (gain_c1 hd)).add
    ((slope_c1 hd).mul (contDiff_id.norm_sq ℝ))).div_const _

lemma along (z e : E3) : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z

lemma rad_deriv (hd : 0 < d) (z e : E3) :
    HasDerivAt (fun t : ℝ => rad d (z + t • e)) (inner ℝ z e / rad d z) 0 := by
  have h := ((along z e).norm_sq.add_const (d^2)).sqrt (by dsimp; positivity)
  simp only [zero_smul,add_zero] at h
  convert h using 1 <;> try rfl
  unfold rad
  ring

lemma atten_deriv (hd : 0 < d) (z e : E3) :
    HasDerivAt (fun t : ℝ => atten d (z + t • e))
      (-2 * atten d z * (1 - atten d z) * inner ℝ z e / rad d z ^ 2) 0 := by
  have h := (((rad_deriv hd z e).pow 2).const_mul (d^2)).const_add 1
  have h' := h.inv (by simpa using (den_pos d z).ne')
  simp only [Pi.pow_apply,zero_smul,add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h'
  convert h' using 1 <;> try rfl
  unfold atten
  have hs := (rad_pos hd z).ne'
  have he := (den_pos d z).ne'
  field_simp
  ring

end

section

variable {d : ℝ}

lemma gain_deriv (hd : 0 < d) (z e : E3) :
    HasDerivAt (fun t : ℝ => gain d (z + t • e)) (slope d z * inner ℝ z e) 0 := by
  have h := (rad_deriv hd z e).fun_mul (atten_deriv hd z e)
  simp only [zero_smul,add_zero] at h
  convert h using 1 <;> try rfl
  unfold slope
  have hs := (rad_pos hd z).ne'
  field_simp
  ring

lemma slope_deriv (hd : 0 < d) (z e : E3) :
    HasDerivAt (fun t : ℝ => slope d (z + t • e)) (curve d z * inner ℝ z e) 0 := by
  have ha := atten_deriv hd z e
  have h := (ha.fun_mul ((ha.const_mul 2).sub_const 1)).fun_div
    (rad_deriv hd z e) (by simpa using (rad_pos hd z).ne')
  simp only [zero_smul,add_zero] at h
  convert h using 1 <;> try rfl
  unfold curve
  have hs := (rad_pos hd z).ne'
  field_simp
  ring

lemma localB_deriv (hd : 0 < d) (z e : E3) :
    HasDerivAt (fun t : ℝ => localB d (z + t • e)) (gradB d z * inner ℝ z e) 0 := by
  have h := (((gain_deriv hd z e).const_mul 3).add
    ((slope_deriv hd z e).fun_mul (along z e).norm_sq)).div_const 2
  simp only [zero_smul,add_zero] at h
  convert h using 1 <;> try rfl
  unfold gradB
  ring

lemma coord_deriv (z e : E3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => (z + t • e) j) (e j) 0 := by
  change HasDerivAt (fun t : ℝ => z j + t * e j) (e j) 0
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (e j)).const_add (z j)

lemma vel_deriv (hd : 0 < d) (z e : E3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => vel d (z + t • e) j)
      (slope d z * inner ℝ z e * z j + gain d z * e j) 0 := by
  have h := (gain_deriv hd z e).fun_mul (coord_deriv z e j)
  simp only [zero_smul,add_zero] at h
  exact h

lemma corr_deriv (hd : 0 < d) (z e : E3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => corr d (z + t • e) j)
      (e j / rad d z - inner ℝ z e * z j / rad d z ^ 3) 0 := by
  have h := ((rad_deriv hd z e).inv (by simpa using (rad_pos hd z).ne')).fun_mul (coord_deriv z e j)
  simp only [Pi.inv_apply,zero_smul,add_zero] at h
  convert h using 1 <;> try rfl
  have hs := (rad_pos hd z).ne'
  field_simp
  ring

end

section

variable {d : ℝ}

lemma gain_le (hd : 0 < d) (z : E3) : gain d z ≤ d⁻¹ := by
  rw [gain, atten, ← div_eq_mul_inv, div_le_iff₀ (den_pos d z), ← div_eq_inv_mul,
    le_div_iff₀ hd]
  nlinarith [sq_nonneg (1 - d * rad d z),mul_nonneg hd.le (rad_pos hd z).le]

lemma gain_times (hd : 0 < d) (z : E3) : gain d z * rad d z ≤ (d^2)⁻¹ := by
  rw [gain, mul_right_comm, atten, ← div_eq_mul_inv, div_le_iff₀ (den_pos d z),
    ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hd)]
  nlinarith

lemma slope_floor (d : ℝ) (z : E3) (hs : 0 < rad d z) :
    0 ≤ gain d z + slope d z * rad d z ^ 2 := by
  have h : gain d z + slope d z * rad d z ^ 2 = 2 * rad d z * atten d z^2 := by
    unfold gain slope
    field_simp
    ring
  rw [h]
  positivity

lemma slope_le (hd : 0 < d) (z : E3) : |slope d z| * rad d z ≤ 1 := by
  have hs := rad_pos hd z
  rw [slope, abs_div, abs_of_pos hs, div_mul_cancel₀ _ hs.ne', abs_mul, abs_of_pos (atten_pos d z)]
  exact mul_le_one₀ (atten_le d z) (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [atten_pos d z], by linarith [atten_le d z]⟩)

lemma curve_le (hd : 0 < d) (z : E3) : |curve d z| * rad d z ^ 3 ≤ 23 := by
  have hs := pow_pos (rad_pos hd z) 3
  rw [curve, abs_div, abs_of_pos hs, div_mul_cancel₀ _ hs.ne', abs_mul, abs_of_pos (atten_pos d z)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (atten_le d z))
  have h := atten_pos d z
  have k := atten_le d z
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (atten d z),mul_le_of_le_one_right h.le k]

lemma divW_nn (d : ℝ) (z : E3) (hs : 0 < rad d z) : 0 ≤ divW d z := by
  unfold divW
  rw [sub_nonneg]
  field_simp
  nlinarith [rad_sq d z,sq_nonneg d,sq_nonneg ‖z‖]

end

section

variable {d : ℝ}

lemma abs_coord (z : E3) (j : Fin 3) : |z j| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le z j

lemma vel_bound (hd : 0 < d) (z : E3) (j : Fin 3) : |vel d z j| ≤ (d ^ 2)⁻¹ := by
  change |gain d z * z j| ≤ _
  rw [abs_mul,abs_of_nonneg (gain_nn _ _)]
  exact le_trans (mul_le_mul_of_nonneg_left ((abs_coord z j).trans (rad_ge d z))
    (gain_nn d z)) (gain_times hd z)

lemma corr_bound (hd : 0 < d) (z : E3) (j : Fin 3) : |corr d z j| ≤ 1 := by
  have hs := rad_pos hd z
  change |(rad d z)⁻¹ * z j| ≤ _
  rw [abs_mul,abs_inv,abs_of_pos hs,← div_eq_inv_mul,div_le_iff₀ hs,one_mul]
  exact (abs_coord z j).trans (rad_ge d z)

lemma localB_bound (hd : 0 < d) (z : E3) : |localB d z| ≤ 2 * d⁻¹ := by
  have hab : |2 * atten d z - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [atten_pos d z], by linarith [atten_le d z]⟩
  have h : |slope d z * ‖z‖ ^ 2| ≤ d⁻¹ := by
    apply le_trans _ (gain_le hd z)
    have hs := rad_pos hd z
    rw [slope,abs_mul, abs_of_nonneg (sq_nonneg ‖z‖),abs_div,abs_of_pos hs,
      abs_mul, abs_of_pos (atten_pos d z),gain]
    calc
      _ ≤ atten d z * 1 / rad d z * rad d z ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hab (atten_pos d z).le) hs.le)
          (pow_le_pow_left₀ (norm_nonneg z) (rad_ge d z) 2) (sq_nonneg _)
          (by have := atten_pos d z; positivity)
      _ = _ := by field_simp
  rw [localB,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply le_trans (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num))
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (gain_nn d z))]
  linarith [gain_le hd z]

lemma gradB_bound (hd : 0 < d) (z : E3) (j : Fin 3) : |gradB d z * z j| ≤ 14 := by
  have hs := rad_pos hd z
  have hc := (abs_coord z j).trans (rad_ge d z)
  have hk : |slope d z| * |z j| ≤ 1 :=
    (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans (slope_le hd z)
  have hl : |curve d z| * ‖z‖^2 * |z j| ≤ 23 := by
    apply le_trans _ (curve_le hd z)
    rw [mul_assoc, pow_succ _ 2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) (rad_ge d z) 2) hc
        (abs_nonneg _) (sq_nonneg _)) (abs_nonneg _)
  rw [gradB, abs_mul, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)) (abs_nonneg _))
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 5 by norm_num),abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]
  linarith

end

section

def vField (d : ℝ) : Field N := fun a x => vel d (x a.1) a.2
def wField (d : ℝ) : Field N := fun a x => corr d (x a.1) a.2
def bField (d : ℝ) (x : X N) := ∑ i, localB d (x i)

lemma coord_sq (z : E3) : ∑ a, z a ^ 2 = ‖z‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

variable {d : ℝ}

lemma vField_c1 (hd : 0 < d) (a : Axis N) : ContDiff ℝ 1 (vField d a) :=
  (EuclideanSpace.proj (𝕜 := ℝ) a.2).contDiff.comp
    ((vel_c1 hd).comp (contDiff_apply ℝ E3 a.1))

lemma wField_c1 (hd : 0 < d) (a : Axis N) : ContDiff ℝ 1 (wField d a) :=
  (EuclideanSpace.proj (𝕜 := ℝ) a.2).contDiff.comp
    ((corr_c1 hd).comp (contDiff_apply ℝ E3 a.1))

lemma bField_c1 (hd : 0 < d) : ContDiff ℝ 1 (bField (N := N) d) :=
  ContDiff.sum (fun i _ => (localB_c1 hd).comp (contDiff_apply ℝ E3 i))

lemma grad_bField (hd : 0 < d) (x : X N) (a : Axis N) :
    grad (bField d) x a = gradB d (x a.1) * (x a.1) a.2 := by
  apply D_eq (bField_c1 hd)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    localB_deriv hd (x i) (unitVec a i)
  convert h using 1 <;> try rfl
  rw [Finset.sum_eq_single a.1]
  · simp [unitVec,dir,EuclideanSpace.inner_single_right]
  · intro i _ hi
    simp [unitVec,dir,hi]
  · simp

lemma jac_vField (hd : 0 < d) (x : X N) (a j : Axis N) :
    jac (vField d) x a j = if j.1 = a.1 then
        slope d (x a.1) * x a.1 a.2 * x a.1 j.2 +
          (if j.2 = a.2 then gain d (x a.1) else 0)
      else 0 := by
  apply D_eq (vField_c1 hd j)
  convert vel_deriv hd (x j.1) (unitVec a j.1) j.2 using 1 <;> try rfl
  by_cases h : j.1 = a.1
  · simp [h,unitVec,dir,EuclideanSpace.inner_single_right,PiLp.single_apply,mul_ite]
  · simp [h,unitVec,dir]

lemma diag_wField (hd : 0 < d) (x : X N) (a : Axis N) :
    D a (wField d a) x = 1 / rad d (x a.1) - x a.1 a.2 ^ 2 / rad d (x a.1)^3 := by
  apply D_eq (wField_c1 hd a)
  convert corr_deriv hd (x a.1) (unitVec a a.1) a.2 using 1 <;> try rfl
  simp [unitVec,dir,EuclideanSpace.inner_single_right,pow_two]

lemma div_wField (hd : 0 < d) (x : X N) :
    divAt (wField d) x = ∑ i, divW d (x i) := by
  rw [divAt,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_wField hd,Finset.sum_sub_distrib,← Finset.sum_div,coord_sq, divW]
  simp

lemma div_vField (hd : 0 < d) (x : X N) : divAt (vField d) x = 2 * bField d x := by
  rw [divAt,Fintype.sum_prod_type,bField,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, jac (vField d) x (i,j) (i,j)) = _
  simp only [jac_vField hd, if_true, mul_assoc,← sq,Finset.sum_add_distrib,
    ← Finset.mul_sum,coord_sq]
  simp [localB]
  ring

end

/-! ### Sign and lower bound of the kinetic expression -/

/- The eigenvalue in the radial direction stays nonnegative, even
though the coefficient of the rank-one part need not be positive. -/
def projection (z : E3) (g : Fin 3 → ℂ) := ∑ j, z j • g j
def blockS (d : ℝ) (z : E3) (g : Fin 3 → ℂ) :=
  gain d z * (∑ j, ‖g j‖^2) + slope d z * ‖projection z g‖^2

def blockK (d : ℝ) (z : E3) (g : Fin 3 → ℂ) (u : ℂ) :=
  blockS d z g +
    (∑ a, (gradB d z * z a + 2 * corr d z a) * inner ℝ u (g a)) +
    divW d z * ‖u‖^2

def kin (d : ℝ) (x : X N) (y : Wave N) :=
  ∑ i, blockK d (x i) (fun j => y.2.1 (i,j)) y.1

lemma sq_projection (z : E3) (g : Fin 3 → ℂ) :
    ‖projection z g‖^2 ≤ ‖z‖^2 * ∑ a, ‖g a‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le Finset.univ (fun a => z a • g a)) 2)
  simp only [norm_smul, Real.norm_eq_abs]
  simpa only [sq_abs, coord_sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |z i|) (fun i => ‖g i‖)

lemma blockS_nn {d : ℝ} (hd : 0 < d) (z : E3) (g : Fin 3 → ℂ) :
    0 ≤ blockS d z g := by
  unfold blockS
  have hg : 0 ≤ ∑ a, ‖g a‖^2 := by positivity
  rcases le_total 0 (slope d z) with hk | hk
  · exact add_nonneg (mul_nonneg (gain_nn d z) hg) (mul_nonneg hk (sq_nonneg _))
  have h := (sq_projection z g).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg z) (rad_ge d z) 2) hg)
  have t := mul_nonneg (slope_floor d z (rad_pos hd z)) hg
  linarith [mul_le_mul_of_nonpos_left h hk]

lemma blockS_formula (d : ℝ) (z : E3) (g : Fin 3 → ℂ) :
    (∑ a, ∑ j, (slope d z * z a * z j + (if j = a then gain d z else 0)) *
      inner ℝ (g a) (g j)) = blockS d z g := by
  unfold blockS projection
  rw [← real_inner_self_eq_norm_sq (∑ j, z j • g j), add_comm _ (slope _ _ * _)]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,real_inner_self_eq_norm_sq,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (g j) (g a)]
  ring

lemma strain_formula {d : ℝ} (hd : 0 < d) (x : X N) (g : Axis N → ℂ) :
    strain (jac (vField d) x) g = ∑ i, blockS d (x i) (fun j => g (i,j)) := by
  rw [strain,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← blockS_formula]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp [jac_vField hd]
  · intro k _ hki
    simp [jac_vField hd,hki]
  · simp

lemma kin_formula {d : ℝ} (hd : 0 < d) (x : X N) (y : Wave N) :
    kinetic (jac (vField d) x) (grad (bField d) x) (values (wField d) x)
      (divAt (wField d) x) y = kin d x y := by
  rw [kinetic,strain_formula hd,div_wField hd,Finset.sum_mul]
  simp only [kin,blockK, Finset.sum_add_distrib, Fintype.sum_prod_type,grad_bField hd,
    values,wField]

/-- The limiting kinetic expression controls a square. -/
lemma blockK_zero {z : E3} (hz : z ≠ 0) (g : Fin 3 → ℂ) (u : ℂ) :
    0 ≤ blockK 0 z g u := by
  have hr := norm_pos_iff.mpr hz
  have hb : gradB 0 z = 2 / ‖z‖ := by
    rw [gradB,slope_zero,curve_zero]
    field_simp
    ring
  have hw : divW 0 z = 2 / ‖z‖ := by
    rw [divW,rad_zero]
    field_simp
    ring
  have hc : (∑ a, (gradB 0 z * z a + 2 * corr 0 z a) * inner ℝ u (g a)) =
      4 / ‖z‖ * inner ℝ u (projection z g) := by
    simp only [projection,inner_sum,real_inner_smul_right,Finset.mul_sum,hb]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (2 / ‖z‖ * z a + 2 * ((rad 0 z)⁻¹ * z a)) * _ = _
    rw [rad_zero]
    ring
  rw [blockK,blockS,hw,hc,gain_zero,slope_zero]
  have hp := mul_le_mul_of_nonneg_left (sq_projection z g)
    (show 0 ≤ 1 / ‖z‖ by positivity)
  rw [← mul_assoc,show 1 / ‖z‖ * ‖z‖ ^ 2 = ‖z‖ by field_simp] at hp
  have hs := mul_nonneg (show 0 ≤ 2 / ‖z‖ by positivity) (sq_nonneg ‖u + projection z g‖)
  rw [norm_add_sq_real] at hs
  linear_combination hs + hp

lemma kin_zero (x : X N) (hx : ∀ i, x i ≠ 0) (y : Wave N) : 0 ≤ kin 0 x y :=
  Finset.sum_nonneg fun i _ => blockK_zero (hx i) _ _

lemma val_le (y : Wave N) : ‖y.1‖ ≤ ‖y‖ := by
  rw [Prod.norm_def]
  exact le_max_left _ _

lemma grad_le (y : Wave N) (a : Axis N) : ‖y.2.1 a‖ ≤ ‖y‖ := by
  apply (norm_le_pi_norm y.2.1 a).trans
  rw [Prod.norm_def,Prod.norm_def]
  exact le_max_of_le_right (le_max_left _ _)

lemma end_le (y : Wave N) : ‖y.2.2‖ ≤ ‖y‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact le_max_of_le_right (le_max_right _ _)

lemma kin_bound {d : ℝ} (hd : 0 < d) (x : X N) (y : Wave N)
    {T : ℝ} (ht : ‖y‖ ≤ T) : -(N * 48 * T^2) ≤ kin d x y := by
  have hp : 0 ≤ T := (norm_nonneg _).trans ht
  have h (i : Fin N) (a : Fin 3) :
      -(16 * T^2) ≤ (gradB d (x i) * x i a + 2 * corr d (x i) a) *
        inner ℝ y.1 (y.2.1 (i,a)) := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
    · apply (abs_add_le _ _).trans
      rw [abs_mul (2:ℝ), abs_of_pos (show (0:ℝ)<2 by norm_num)]
      linarith [gradB_bound hd (x i) a, corr_bound hd (x i) a]
    · rw [sq]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((val_le _).trans ht) ((grad_le _ _).trans ht) (norm_nonneg _) hp)
  have hh (i : Fin N) :
      -(48*T^2) ≤ blockK d (x i) (fun j => y.2.1 (i,j)) y.1 := by
    have k := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h i a)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at k
    unfold blockK
    linarith [blockS_nn hd (x i) (fun j => y.2.1 (i,j)),
      mul_nonneg (divW_nn d (x i) (rad_pos hd (x i))) (sq_nonneg ‖y.1‖)]
  have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simpa [kin, mul_assoc] using k

/-! ### Coulomb potential, collision set and force contraction -/

/- Source for the collision-hyperplane argument:
https://github.com/lefttosolve2/open-math-agents/pull/390279
We apply it both to a projection and to the difference of two projections. -/
def Good (x : X N) := (∀ i, x i ≠ 0) ∧ (∀ i j, i ≠ j → x i ≠ x j)

lemma linear_ae_nonzero (L : X N →ₗ[ℝ] E3) {v : X N} (hv : L v ≠ 0) :
    ∀ᵐ x : X N, L x ≠ 0 := by
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro hk
    have h : v ∈ LinearMap.ker L := hk.symm ▸ Submodule.mem_top
    exact hv (LinearMap.mem_ker.mp h)
  rw [ae_iff]
  convert Measure.addHaar_submodule volume (LinearMap.ker L) hker using 2
  ext x
  simp [LinearMap.mem_ker]

lemma good_ae (N : ℕ) : ∀ᵐ x : X N, Good x := by
  let P := LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3)
  have hv (z : E3) (h : z 0 = 1) : z ≠ 0 := by
    rintro rfl
    norm_num at h
  have hi : ∀ᵐ x : X N, ∀ i, x i ≠ 0 := by
    refine ae_all_iff.mpr fun i => linear_ae_nonzero (P i) (v := dir i 0) ?_
    apply hv
    simp [P,dir]
  have hj : ∀ᵐ x : X N, ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have he : (P i - P j) (dir i 0) ≠ 0 := by
      apply hv
      simp [P,dir,Ne.symm hij]
    filter_upwards [linear_ae_nonzero _ he] with x hx _
    exact sub_ne_zero.mp hx
  exact hi.and hj

lemma vel_mono (d : ℝ) {z w : E3} (h : ‖z‖ ≤ ‖w‖) :
    gain d z * ‖z‖ ≤ gain d w * ‖w‖ := by
  by_cases hz : z = 0
  · rw [hz,norm_zero,mul_zero]
    exact mul_nonneg (gain_nn _ _) (norm_nonneg _)
  have hs := rad_pos' d hz
  have hw := rad_pos' d (norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le h))
  have hsq := pow_le_pow_left₀ (norm_nonneg z) h 2
  have hr : ‖z‖ / rad d z ≤ ‖w‖ / rad d w := by
    rw [div_le_div_iff₀ hs hw]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,rad_sq,rad_sq]
    linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg d)]
  have ht : rad d z^2 / (1 + d^2 * rad d z^2) ≤
      rad d w^2 / (1 + d^2 * rad d w^2) := by
    rw [div_le_div_iff₀ (den_pos d z) (den_pos d w)]
    linarith [rad_sq d z,rad_sq d w]
  have f (u : E3) (hu : 0 < rad d u) :
      gain d u * ‖u‖ = ‖u‖ / rad d u * (rad d u ^ 2 / (1 + d^2 * rad d u ^ 2)) := by
    unfold gain atten
    have := den_pos d u
    field_simp
  rw [f z hs,f w hw]
  exact mul_le_mul hr ht (by positivity) (by positivity)

lemma pair_sign (d : ℝ) (z w : E3) : 0 ≤ inner ℝ (vel d z - vel d w) (z - w) := by
  have h : 0 ≤ (gain d z * ‖z‖ - gain d w * ‖w‖) * (‖z‖ - ‖w‖) := by
    rcases le_total ‖z‖ ‖w‖ with k|k
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (vel_mono d k)) (sub_nonpos.mpr k)
    exact mul_nonneg (sub_nonneg.mpr (vel_mono d k)) (sub_nonneg.mpr k)
  simp only [vel,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm z w) (gain_nn d z),
    mul_le_mul_of_nonneg_left (real_inner_le_norm w z) (gain_nn d w)]

def regP (Z t : ℝ) (x : X N) :=
  (∑ i, -(Z / rad t (x i))) +
  ∑ i, ∑ j, if i < j then 1 / rad t (x i - x j) else 0

def nucl (Z d t : ℝ) (z : E3) := Z * gain d z * ‖z‖^2 / rad t z^3
def rep (d t : ℝ) (z w : E3) :=
  inner ℝ (vel d z - vel d w) (z - w) / rad t (z - w)^3

def force (Z d t : ℝ) (x : X N) :=
  (∑ i, ∑ j, if i < j then rep d t (x i) (x j) else 0) -
  (∑ i, nucl Z d t (x i))

def target (Z : ℝ) (x : X N) :=
  (∑ i, ∑ j, if i < j then
    inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3 else 0) -
    (N : ℝ) * Z

def major (Z : ℝ) (x : X N) := potential (-(Z+1)) x

lemma regP_zero (Z : ℝ) (x : X N) : regP Z 0 x = potential Z x := by
  simp [regP,potential,dist_eq_norm]

lemma force_zero (Z : ℝ) {x : X N} (hx : Good x) : force Z 0 0 x = target Z x := by
  have h (i : Fin N) : nucl Z 0 0 (x i) = Z := by
    simp only [nucl,rad_zero,gain_zero]
    have := norm_pos_iff.mpr (hx.1 i)
    field_simp
  simp [target,force,rep,vel,h]

lemma major_eq (Z : ℝ) (x : X N) :
    major Z x = (∑ i, (Z+1)/‖x i‖) +
      ∑ i, ∑ j, if i < j then 1 / ‖x i - x j‖ else 0 := by
  simp only [major,potential,dist_eq_norm,neg_div,neg_neg]

lemma pair_nonneg (x : X N) :
    0 ≤ ∑ i, ∑ j, if i < j then 1 / ‖x i - x j‖ else 0 := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split <;> positivity

lemma major_nn {Z : ℝ} (hZ : 0 ≤ Z) (x : X N) : 0 ≤ major Z x := by
  rw [major_eq]
  exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (pair_nonneg x)

section

variable {t : ℝ}

lemma regP_c1 (ht : 0 < t) (Z : ℝ) : ContDiff ℝ 1 (regP (N := N) Z t) := by
  apply ContDiff.add
  · refine ContDiff.sum fun i _ => ContDiff.neg ?_
    exact contDiff_const.div ((rad_c1 ht).comp (contDiff_apply ℝ E3 i))
      (fun x => (rad_pos ht (x i)).ne')
  · refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact contDiff_const.div ((rad_c1 ht).comp
        ((contDiff_apply ℝ E3 i).sub (contDiff_apply ℝ E3 j)))
        (fun x => (rad_pos ht (x i - x j)).ne')
    · simp only [if_neg hij]
      exact contDiff_const

lemma kernel_D (ht : 0 < t) (c : ℝ) (z u : E3) :
    HasDerivAt (fun r : ℝ => c / rad t (z + r • u))
      (-(c * inner ℝ u z / rad t z^3)) 0 := by
  have h := (hasDerivAt_const (0:ℝ) c).fun_div
    (rad_deriv ht z u) (by simpa using (rad_pos ht z).ne')
  simp only [zero_smul,add_zero] at h
  convert h using 1 <;> try rfl
  rw [real_inner_comm]
  have hs := rad_pos ht z
  field_simp
  ring

lemma regP_line (ht : 0 < t) (Z d : ℝ) (x : X N) :
    HasDerivAt (fun r : ℝ => regP Z t (x + r • (fun i => vel d (x i))))
      (-force Z d t x) 0 := by
  let v := fun i => vel d (x i)
  have hn (i : Fin N) : HasDerivAt
      (fun r : ℝ => -(Z / rad t ((x + r • v) i))) (nucl Z d t (x i)) 0 := by
    have h := (kernel_D ht Z (x i) (v i)).neg
    simp only [v,vel,real_inner_smul_left,real_inner_self_eq_norm_sq,neg_neg,← mul_assoc] at h
    exact h
  have hp (i j : Fin N) : HasDerivAt
      (fun r : ℝ => if i < j then 1 / rad t ((x + r • v) i - (x + r • v) j) else 0)
      (-(if i < j then rep d t (x i) (x j) else 0)) 0 := by
    by_cases hij : i < j
    · simp only [if_pos hij, Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub]
      simpa only [rep,v,one_mul] using kernel_D ht 1 (x i - x j) (v i - v j)
    · simp only [if_neg hij,neg_zero]
      exact hasDerivAt_const _ _
  have ha := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hn i
  have hb := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hp i j
  convert ha.add hb using 1 <;> try rfl
  simp only [force,Finset.sum_neg_distrib]
  ring

lemma contraction (ht : 0 < t) (Z d : ℝ) (x : X N) :
    (∑ a, vField d a x * D a (regP Z t) x) = -force Z d t x := by
  let v : X N := fun i => vel d (x i)
  have h := ((regP_c1 ht Z).differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v
  have k : fderiv ℝ (regP Z t) x v = -force Z d t x := h.unique (regP_line ht Z d x)
  rw [← k]
  have q := congrArg (fderiv ℝ (regP Z t) x) (basis_sum v)
  simp only [map_sum,map_smul,smul_eq_mul] at q
  exact q

end

section

variable {Z d : ℝ}

lemma abs_regP (hZ : 0 ≤ Z) (t : ℝ) {x : X N} (hx : Good x) :
    |regP Z t x| ≤ major Z x := by
  rw [regP,major_eq]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_neg,abs_of_nonneg (div_nonneg hZ (rad_pos' t (hx.1 i)).le)]
    exact div_le_div₀ (by positivity) (by linarith)
      (norm_pos_iff.mpr (hx.1 i)) (rad_ge _ _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · have hn := sub_ne_zero.mpr (hx.2 i j h.ne)
    rw [if_pos h,if_pos h,abs_of_nonneg (one_div_nonneg.mpr (rad_pos' t hn).le)]
    exact one_div_le_one_div_of_le (norm_pos_iff.mpr hn) (rad_ge t _)
  simp [h]

lemma nucl_bound (hZ : 0 ≤ Z) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (t : ℝ) {z : E3} (hz : z ≠ 0) :
    nucl Z d t z ≤ Z + (Z+1)/‖z‖ := by
  have hr := norm_pos_iff.mpr hz
  have hs := rad_pos' t hz
  have hg := gain_nn d z
  have hf : gain d z ≤ ‖z‖ + 1 := (gain_rad _ _).trans
    ((rad_le hd z).trans (by linarith))
  calc
    _ ≤ Z * (‖z‖ + 1) * ‖z‖^2 / ‖z‖^3 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hZ)
        (sq_nonneg ‖z‖)) (by positivity) (pow_le_pow_left₀ hr.le (rad_ge _ _) 3)
    _ = Z + Z/‖z‖ := by field_simp
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right (by linarith) hr.le) _

lemma force_bound (hZ : 0 ≤ Z) (hd : 0 ≤ d) (hd' : d ≤ 1) (t : ℝ)
    {x : X N} (hx : Good x) : -(N * Z + major Z x) ≤ force Z d t x := by
  have hn := Finset.sum_le_sum (s := Finset.univ) fun i _ => nucl_bound hZ hd hd' t (hx.1 i)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  have hp : 0 ≤ (∑ i, ∑ j, if i < j then rep d t (x i) (x j) else 0) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact div_nonneg (pair_sign _ _ _) (pow_nonneg (Real.sqrt_nonneg _) _)
    exact le_rfl
  rw [force,major_eq]
  linarith [pair_nonneg x]

end

/-! ### Compact cutoffs and pointwise convergence -/

def eps (n : ℕ) := ((n:ℝ)+1)⁻¹
lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 :=
  inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

lemma eps_zero : Tendsto eps atTop (𝓝 0) := by
  unfold eps
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

def bumpBase (N : ℕ) : ContDiffBump (0 : X N) := ⟨1,2,by norm_num,by norm_num⟩
def cut (n : ℕ) (x : X N) := bumpBase N (eps n • x)

lemma bump_base_c1 : ContDiff ℝ 1 (fun x : X N => bumpBase N x) := (bumpBase N).contDiff
lemma cut_c1 (n : ℕ) : ContDiff ℝ 1 (cut (N := N) n) :=
  bump_base_c1.comp (contDiff_id.const_smul (eps n))
lemma cut_compact (n : ℕ) : HasCompactSupport (cut (N := N) n) :=
  (bumpBase N).hasCompactSupport.comp_smul (eps_pos n).ne'
lemma cut_nn (n : ℕ) (x : X N) : 0 ≤ cut n x := (bumpBase N).nonneg
lemma cut_le (n : ℕ) (x : X N) : cut n x ≤ 1 := (bumpBase N).le_one

lemma cut_D (n : ℕ) (x : X N) (a : Axis N) :
    D a (cut n) x = eps n * D a (fun z => bumpBase N z) (eps n • x) := by
  have h : fderiv ℝ (cut n) x =
      eps n • fderiv ℝ (fun z => bumpBase N z) (eps n • x) :=
    fderiv_comp_smul (f := fun z => bumpBase N z) (eps n)
  unfold D
  rw [h]
  rfl

lemma eps_smul (x : X N) : Tendsto (fun n => eps n • x) atTop (𝓝 0) := by
  simpa using eps_zero.smul (tendsto_const_nhds (x := x))

lemma cut_lim (x : X N) : Tendsto (fun n => cut n x) atTop (𝓝 1) := by
  have h : bumpBase N 0 = 1 :=
    (bumpBase N).one_of_mem_closedBall (by simpa using (bumpBase N).rIn_pos.le)
  have k := (bump_base_c1 (N := N)).continuous.continuousAt.tendsto.comp (eps_smul x)
  rw [h] at k
  exact k

lemma cut_D_lim (x : X N) (a : Axis N) :
    Tendsto (fun n => D a (cut n) x) atTop (𝓝 0) := by
  simp only [cut_D]
  have k := (continuous_D bump_base_c1 a).continuousAt.tendsto.comp (eps_smul x)
  simpa [Function.comp_def] using eps_zero.mul k

lemma cut_D_bound (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x : X N) a, |D a (cut n) x| ≤ C := by
  obtain ⟨C,hC⟩ := ((bumpBase N).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (bump_base_c1.fderiv_right (m := 0) (by norm_num)).continuous
  refine ⟨max C 0,le_max_right _ _,fun n x a => ?_⟩
  rw [cut_D, abs_mul,abs_of_pos (eps_pos n)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (eps_le n))
  have hu : ‖unitVec a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases h : j = a.1 <;> simp [unitVec,dir,h]
  rw [← Real.norm_eq_abs,D]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  exact ((mul_le_of_le_one_right (norm_nonneg _) hu).trans (hC _)).trans (le_max_left _ _)

section

variable {ds ts : ℕ → ℝ} {d t : ℝ}

lemma rad_lim (hd : Tendsto ds atTop (𝓝 d)) (z : E3) :
    Tendsto (fun n => rad (ds n) z) atTop (𝓝 (rad d z)) :=
  (tendsto_const_nhds.add (hd.pow 2)).sqrt

lemma atten_lim (hd : Tendsto ds atTop (𝓝 d)) (z : E3) :
    Tendsto (fun n => atten (ds n) z) atTop (𝓝 (atten d z)) :=
  (tendsto_const_nhds.add ((hd.pow 2).mul ((rad_lim hd z).pow 2))).inv₀ (den_pos _ _).ne'

lemma gain_lim (hd : Tendsto ds atTop (𝓝 d)) (z : E3) :
    Tendsto (fun n => gain (ds n) z) atTop (𝓝 (gain d z)) :=
  (rad_lim hd z).mul (atten_lim hd z)

lemma vel_lim (hd : Tendsto ds atTop (𝓝 d)) (z : E3) :
    Tendsto (fun n => vel (ds n) z) atTop (𝓝 (vel d z)) :=
  (gain_lim hd z).smul tendsto_const_nhds

lemma regP_lim (ht : Tendsto ts atTop (𝓝 t)) (Z : ℝ) {x : X N} (hx : Good x) :
    Tendsto (fun n => regP Z (ts n) x) atTop (𝓝 (regP Z t x)) := by
  apply Tendsto.add
  · exact tendsto_finsetSum _ fun i _ =>
      (tendsto_const_nhds.div (rad_lim ht (x i)) (rad_pos' t (hx.1 i)).ne').neg
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h]
    exact tendsto_const_nhds.div (rad_lim ht _) (rad_pos' t (sub_ne_zero.mpr (hx.2 i j h.ne))).ne'
  simp only [if_neg h]
  exact tendsto_const_nhds

lemma force_lim (hd : Tendsto ds atTop (𝓝 d)) (ht : Tendsto ts atTop (𝓝 t))
    (Z : ℝ) {x : X N} (hx : Good x) :
    Tendsto (fun n => force Z (ds n) (ts n) x) atTop (𝓝 (force Z d t x)) := by
  apply Tendsto.sub
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    by_cases h : i < j
    · simp only [if_pos h, rep]
      have hr := rad_pos' t (sub_ne_zero.mpr (hx.2 i j h.ne))
      exact (((vel_lim hd (x i)).sub (vel_lim hd (x j))).inner tendsto_const_nhds).div
        ((rad_lim ht _).pow 3) (pow_ne_zero _ hr.ne')
    simp only [if_neg h]
    exact tendsto_const_nhds
  exact tendsto_finsetSum _ fun i _ =>
    ((tendsto_const_nhds.mul (gain_lim hd (x i))).mul tendsto_const_nhds).div
      ((rad_lim ht _).pow 3) (pow_ne_zero _ (rad_pos' t (hx.1 i)).ne')

end

lemma kin_lim {ds : ℕ → ℝ} {d : ℝ} (hd : Tendsto ds atTop (𝓝 d)) {x : X N}
    (hx : Good x) (y : Wave N) :
    Tendsto (fun n => kin (ds n) x y) atTop (𝓝 (kin d x y)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  let z := x i
  have hr := rad_lim hd z
  have ha := atten_lim hd z
  have hne : rad d z ≠ 0 := (rad_pos' d (hx.1 i)).ne'
  have hk : Tendsto (fun n => slope (ds n) z) atTop (𝓝 (slope d z)) :=
    (ha.mul ((tendsto_const_nhds.mul ha).sub tendsto_const_nhds)).div hr hne
  have hl : Tendsto (fun n => curve (ds n) z) atTop (𝓝 (curve d z)) :=
    (ha.mul (((tendsto_const_nhds.mul (ha.pow 2)).sub
      (tendsto_const_nhds.mul ha)).add tendsto_const_nhds)).div
      (hr.pow 3) (pow_ne_zero _ hne)
  have hb : Tendsto (fun n => gradB (ds n) z) atTop (𝓝 (gradB d z)) :=
    ((tendsto_const_nhds.mul hk).add (hl.mul tendsto_const_nhds)).div_const _
  have hw : Tendsto (fun n => divW (ds n) z) atTop (𝓝 (divW d z)) :=
    (tendsto_const_nhds.div hr hne).sub
      (tendsto_const_nhds.div (hr.pow 3) (pow_ne_zero _ hne))
  have hc (a : Fin 3) : Tendsto (fun n => corr (ds n) z a) atTop (𝓝 (corr d z a)) :=
    (hr.inv₀ hne).mul (tendsto_const_nhds (x := z a))
  refine Tendsto.add (Tendsto.add ?_ ?_) (hw.mul tendsto_const_nhds)
  · exact ((gain_lim hd z).mul tendsto_const_nhds).add (hk.mul tendsto_const_nhds)
  exact tendsto_finsetSum _ fun a _ => ((hb.mul tendsto_const_nhds).add
    (tendsto_const_nhds.mul (hc a))).mul tendsto_const_nhds

/-! ### Integrable bounds and the two limits -/

/- Scale independent of both regularizing parameters. The extra
potential is obtained by changing the charge to -(Z + 1). -/
def scale (Z : ℝ) (x : X N) (y : Wave N) :=
  ‖y‖ + ‖(major Z x : ℂ) * y.1‖

lemma scale_le (Z : ℝ) (x : X N) (y : Wave N) :
    major Z x * ‖y.1‖ ≤ scale Z x y := by
  unfold scale
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_add_of_nonneg_of_le (norm_nonneg _)
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

lemma le_scale (Z : ℝ) (x : X N) (y : Wave N) : ‖y‖ ≤ scale Z x y :=
  le_add_of_nonneg_right (norm_nonneg _)

lemma regP_scale {Z : ℝ} (hZ : 0 ≤ Z) (t : ℝ) {x : X N} (hx : Good x) (y : Wave N) :
    |regP Z t x| * ‖y.1‖ ≤ scale Z x y :=
  (mul_le_mul_of_nonneg_right (abs_regP hZ _ hx) (norm_nonneg _)).trans (scale_le _ _ _)

lemma force_scale {Z d : ℝ} (hZ : 0 ≤ Z) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (t : ℝ) {x : X N} (hx : Good x) (y : Wave N) :
    -(((N:ℝ) * Z + 1) * scale Z x y^2) ≤ force Z d t x * ‖y.1‖^2 := by
  have h := (val_le y).trans (le_scale Z x y)
  have ht := (norm_nonneg y.1).trans h
  apply le_trans _ (mul_le_mul_of_nonneg_right (force_bound hZ hd hd' t hx) (sq_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (show 0 ≤ (N:ℝ)*Z by positivity)
  have h2 := mul_le_mul (scale_le Z x y) h (norm_nonneg _) ht
  linarith

def limiting (Z d : ℝ) (x : X N) (y : Wave N) :=
  kin d x y + force Z d 0 x * ‖y.1‖^2

def lowerC (N : ℕ) (Z : ℝ) := (N:ℝ) * 48 + (N:ℝ) * Z + 1

lemma lowerC_nn {Z : ℝ} (hZ : 0 ≤ Z) : 0 ≤ lowerC N Z := by unfold lowerC; positivity

lemma kin_force_bound {Z d : ℝ} (hZ : 0 ≤ Z) (hd : 0 < d) (hd' : d ≤ 1) (t : ℝ)
    {x : X N} (hx : Good x) (y : Wave N) :
    -(lowerC N Z * scale Z x y^2) ≤ kin d x y + force Z d t x * ‖y.1‖^2 := by
  unfold lowerC
  linarith [kin_bound hd x y (le_scale Z x y), force_scale hZ hd.le hd' t hx y]

section

open OverchargedVirial

lemma scale_square (Z : ℝ) {u r : X N → ℂ} {g : Axis N → X N → ℂ}
    (hu : MemLp u 2) (hg : ∀ a, MemLp (g a) 2) (hr : MemLp r 2)
    (hm : MemLp (fun x => (major Z x : ℂ) * u x) 2) :
    Integrable (fun x => scale Z x (triple u g r x) ^ 2) := by
  have hy : MemLp (triple u g r) 2 := by
    rw [memLp_two_iff_integrable_sq_norm (triple_meas hu hg hr)]
    exact (int_sqSum hu hg hr).mono_nonneg ((triple_meas hu hg hr).norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => norm_sq_wave _)
  exact (hy.norm.add hm.norm).integrable_sq

lemma scale_eigen {Z : ℝ} {ψ : Spin N → X N → ℂ}
    {g : Spin N → Fin N → Fin 3 → X N → ℂ}
    (hψ : ∀ s, MemLp (ψ s) 2) (hg : ∀ s i a, MemLp (g s i a) 2)
    (hw : IsWeakGrad ψ g) (s : Spin N) :
    Integrable (fun x => scale Z x (triple (ψ s) (fun a => g s a.1 a.2)
      (fun z => (potential Z z : ℂ) * ψ s z) x) ^ 2) :=
  scale_square Z (hψ s) (fun a => hg s a.1 a.2)
    (memLp_potential_mul Z (hψ s) (hg s) (fun f h k => hw f h k s))
    (memLp_potential_mul (-(Z+1)) (hψ s) (hg s) (fun f h k => hw f h k s))

lemma meas_target (N : ℕ) (Z : ℝ) : Measurable (target (N := N) Z) := by
  unfold target
  refine Measurable.sub (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_) measurable_const
  by_cases h : i < j <;> simp only [h, if_true, if_false] <;> fun_prop

end

def multC (N : ℕ) (d : ℝ) :=
  (Fintype.card (Axis N) : ℝ) * (d^2)⁻¹ + N * (2 * d⁻¹)

lemma multC_nn {d : ℝ} (hd : 0 < d) : 0 ≤ multC N d := by unfold multC; positivity

lemma v_cap {d : ℝ} (hd : 0 < d) (x : X N) (a : Axis N) :
    |values (vField d) x a| ≤ (d^2)⁻¹ := vel_bound hd _ _

lemma w_cap {d : ℝ} (hd : 0 < d) (x : X N) (a : Axis N) :
    |values (wField d) x a| ≤ 1 := corr_bound hd _ _

lemma b_cap {d : ℝ} (hd : 0 < d) (x : X N) : |bField d x| ≤ N * (2 * d⁻¹) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => localB_bound hd (x i))

lemma mult_cap {d : ℝ} (hd : 0 < d) (x : X N) (y : Wave N) :
    ‖mult (values (vField d) x) (bField d x) y‖ ≤ multC N d * ‖y‖ := by
  unfold mult multC
  rw [add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    have h (a : Axis N) :
        ‖values (vField d) x a • y.2.1 a‖ ≤ (d^2)⁻¹ * ‖y‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (v_cap hd x a) (grad_le y a) (norm_nonneg _) (by positivity)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (b_cap hd x) (val_le y) (norm_nonneg _) (by positivity)

lemma sum_sq_cap (y : Wave N) {T : ℝ} (h : ‖y‖ ≤ T) :
    (∑ a, ‖y.2.1 a‖^2) ≤ Fintype.card (Axis N) * T^2 := by
  have k (a : Axis N) := pow_le_pow_left₀ (norm_nonneg _) ((grad_le y a).trans h) 2
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => k a)

lemma residual_cap {d Z : ℝ} (hd : 0 < d) (hZ : 0 ≤ Z) (t : ℝ) {x : X N}
    (hx : Good x) (y : Wave N) :
    |2 * inner ℝ (y.2.2 - regP Z t x • y.1) (mult (values (vField d) x) (bField d x) y)| ≤
      4 * multC N d * scale Z x y ^ 2 := by
  have ht := le_scale Z x y
  have hn := (norm_nonneg _).trans ht
  have hm := multC_nn (N := N) hd
  have u : ‖y.2.2 - regP Z t x • y.1‖ ≤ 2 * scale Z x y := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    linarith [(end_le y).trans ht,regP_scale hZ t hx y]
  have v := (mult_cap hd x y).trans (mul_le_mul_of_nonneg_left ht hm)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul u v (norm_nonneg _) (by positivity))) (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

def fluxC (N : ℕ) (d E : ℝ) := multC N d + (d^2)⁻¹ / 2 * Fintype.card (Axis N) +
  (1 + (1 + |E|) * (d^2)⁻¹)

lemma fluxC_nn {d : ℝ} (hd : 0 < d) (E : ℝ) : 0 ≤ fluxC N d E := by
  have := multC_nn (N := N) hd
  unfold fluxC
  positivity

lemma flux_last {T P V W L : ℝ} (u : ℂ) (E : ℝ) (hL : 0 ≤ L) (hV : |V| ≤ L)
    (hW : |W| ≤ 1) (hu : ‖u‖ ≤ T) (hp : |P| * ‖u‖ ≤ T) :
    |(W - (P-E)*V) * ‖u‖^2| ≤ (1 + (1 + |E|) * L) * T ^ 2 := by
  have ht := (norm_nonneg _).trans hu
  have hpe : |P - E| * ‖u‖ ≤ (1 + |E|) * T := by
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (norm_nonneg _)).trans
    linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg E)]
  have h : |W - (P-E)*V| * ‖u‖ ≤ (1 + (1 + |E|) * L) * T := by
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (norm_nonneg _)).trans
    rw [abs_mul,add_mul,add_mul (1:ℝ),mul_right_comm |P-E|,mul_right_comm (1+|E|)]
    exact add_le_add (mul_le_mul hW hu (norm_nonneg _) zero_le_one)
      (mul_le_mul hpe hV (abs_nonneg _) (by positivity))
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖),sq,sq,← mul_assoc,← mul_assoc]
  exact mul_le_mul h hu (norm_nonneg _) (by positivity)

lemma flux_bound {Z d : ℝ} (hd : 0 < d) (hZ : 0 ≤ Z) (t E : ℝ)
    {x : X N} (hx : Good x) (y : Wave N) (a : Axis N) :
    |flux E (values (vField d) x) (bField d x) (values (wField d) x) (regP Z t x) y a| ≤
      fluxC N d E * scale Z x y^2 := by
  have ht := le_scale Z x y
  have hn := (norm_nonneg _).trans ht
  have hm := multC_nn (N := N) hd
  rw [flux,fluxC,add_mul,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (flux_last _ _ (by positivity) (v_cap hd x a) (w_cap hd x a)
    ((val_le y).trans ht) (regP_scale hZ t hx y))
  apply (abs_sub _ _).trans
  apply add_le_add
  · have v := (mult_cap hd x y).trans (mul_le_mul_of_nonneg_left ht hm)
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul ((grad_le y a).trans ht) v (norm_nonneg _) hn).trans
    exact le_of_eq (by ring)
  have hq : 0 ≤ ∑ j, ‖y.2.1 j‖^2 := by positivity
  rw [abs_mul, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_nonneg hq,
    mul_assoc ((d^2)⁻¹ / 2)]
  exact mul_le_mul (div_le_div_of_nonneg_right (v_cap hd x a) (by norm_num))
    (sum_sq_cap y ht) hq (by positivity)

def applied (Z E d : ℝ) (n : ℕ) (x : X N) (y : Wave N) :=
  packet E (vField d) (wField d) (bField d) (regP Z (eps n)) (cut n) x y

def packetC (N : ℕ) (Z E d C : ℝ) :=
  (Fintype.card (Axis N) : ℝ) * (C * fluxC N d E) + (lowerC N Z + 4 * multC N d)

lemma packetC_nn {Z d C : ℝ} (hZ : 0 ≤ Z) (hd : 0 < d) (hC : 0 ≤ C) (E : ℝ) :
    0 ≤ packetC N Z E d C := by
  have := lowerC_nn (N := N) hZ
  have := multC_nn (N := N) hd
  have := fluxC_nn (N := N) hd E
  unfold packetC
  positivity

lemma report_eq {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (Z : ℝ) (x : X N) (y : Wave N) :
    report (vField d) (wField d) (bField d) (regP Z t) x y =
      kin d x y + force Z d t x * ‖y.1‖^2 +
        2 * inner ℝ (y.2.2 - regP Z t x • y.1) (mult (values (vField d) x) (bField d x) y) := by
  rw [report,kin_formula hd,contraction ht,neg_mul,sub_neg_eq_add]

lemma applied_bound {Z d C : ℝ} (E : ℝ) (hZ : 0 ≤ Z) (hd : 0 < d) (hd' : d ≤ 1)
    (hC : 0 ≤ C) (hc : ∀ n (x : X N) a, |D a (cut n) x| ≤ C)
    {x : X N} (hx : Good x) (y : Wave N) (n : ℕ) :
    -(packetC N Z E d C * scale Z x y^2) ≤ applied Z E d n x y := by
  have hc' : 0 ≤ lowerC N Z + 4 * multC N d :=
    add_nonneg (lowerC_nn hZ) (mul_nonneg (by norm_num) (multC_nn hd))
  rw [applied,packet,report_eq hd (eps_pos n),packetC,add_mul,neg_add]
  apply add_le_add
  · let f := flux E (values (vField d) x) (bField d x) (values (wField d) x) (regP Z (eps n) x) y
    have h (a : Axis N) :
        -(C * (fluxC N d E * scale Z x y^2)) ≤ D a (cut n) x * f a := by
      apply (abs_le.mp _).1
      rw [abs_mul]
      exact mul_le_mul (hc _ _ _) (flux_bound hd hZ _ E hx y a) (abs_nonneg _) hC
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,mul_assoc] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  have hr := add_le_add (kin_force_bound hZ hd hd' (eps n) hx y)
    (abs_le.mp (residual_cap hd hZ (eps n) hx y)).1
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (cut_nn n x))
  have h := mul_le_of_le_one_left (mul_nonneg hc' (sq_nonneg (scale Z x y))) (cut_le n x)
  linarith

lemma applied_lim {d : ℝ} (hd : 0 < d) (Z E : ℝ) {x : X N} (hx : Good x)
    (y : Wave N) (hy : y.2.2 = potential Z x • y.1) :
    Tendsto (fun n => applied Z E d n x y) atTop (𝓝 (limiting Z d x y)) := by
  have hP : Tendsto (fun n => regP Z (eps n) x) atTop (𝓝 (potential Z x)) := by
    rw [← regP_zero]
    exact regP_lim eps_zero Z hx
  have hq := force_lim (tendsto_const_nhds (x := d)) eps_zero Z hx
  let v := values (vField d) x
  let w := values (wField d) x
  let b := bField d x
  have hf (a : Axis N) : Continuous (fun p : ℝ => flux E v b w p y a) := by
    unfold flux
    fun_prop
  have hz (a : Axis N) :
      Tendsto (fun n => D a (cut n) x * flux E v b w (regP Z (eps n) x) y a)
        atTop (𝓝 0) := by
    have h := (cut_D_lim x a).mul ((hf a).continuousAt.tendsto.comp hP)
    rw [zero_mul] at h
    exact h
  have hs := tendsto_finsetSum Finset.univ (fun a _ => hz a)
  rw [Finset.sum_const_zero] at hs
  let R (p : ℝ) := 2 * inner ℝ (y.2.2 - p • y.1) (mult v b y)
  have hr : Continuous R := by unfold R; fun_prop
  have hr0 : R (potential Z x) = 0 := by simp [R,hy]
  have ht := hr.continuousAt.tendsto.comp hP
  rw [hr0] at ht
  have hlim := hs.add ((cut_lim x).mul
    (((tendsto_const_nhds (x := kin d x y)).add
      (hq.mul (tendsto_const_nhds (x := ‖y.1‖^2)))).add ht))
  rw [zero_add,one_mul,add_zero] at hlim
  simp only [applied,packet,report_eq hd (eps_pos _)]
  exact hlim

lemma second_lim (Z : ℝ) {x : X N} (hx : Good x) (y : Wave N) :
    Tendsto (fun n => limiting Z (eps n) x y) atTop
      (𝓝 (kin 0 x y + target Z x * ‖y.1‖^2)) := by
  rw [← force_zero Z hx]
  exact (kin_lim eps_zero hx y).add ((force_lim eps_zero
    (tendsto_const_nhds (x := 0)) Z hx).mul tendsto_const_nhds)

section

variable {Z E : ℝ} {Y : X N → Wave N}

/-- First increase the size of the support and remove the short-distance
regularization of the Coulomb potential. The multiplier stays bounded. -/
lemma first_limit (hZ : 0 ≤ Z) (ht : Tested E Y)
    (hy : ∀ x, (Y x).2.2 = potential Z x • (Y x).1)
    (hb : Integrable (fun x => scale Z x (Y x) ^ 2))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    Integrable (fun x => limiting Z d x (Y x)) ∧
    (∫ x, limiting Z d x (Y x)) ≤ 0 := by
  have h (n : ℕ) := ht (vField d) (wField d) (bField d) (regP Z (eps n)) (cut n)
    (vField_c1 hd) (wField_c1 hd) (bField_c1 hd) (regP_c1 (eps_pos n) Z)
    (cut_c1 n) (cut_compact n) (div_vField hd)
  obtain ⟨C,hC,hc⟩ := cut_D_bound N
  refine lower_limit (fun n x => applied Z E d n x (Y x)) _
    (fun x => packetC N Z E d C * scale Z x (Y x)^2) (fun n => (h n).1)
    (fun n => (h n).2.le) (hb.const_mul _) (fun _ => mul_nonneg
      (packetC_nn hZ hd hC E) (sq_nonneg _)) ?_ ?_
  · filter_upwards [good_ae N] with x hx
    exact applied_bound E hZ hd hd' hC hc hx (Y x)
  filter_upwards [good_ae N] with x hx
  exact applied_lim hd Z E hx (Y x) (hy x)

/-- Next let the multiplier approach |x| x. The kinetic and repulsive
terms need only lower bounds, so no moment assumptions are required. -/
lemma virial_inequality (hZ : 0 ≤ Z) (ht : Tested E Y)
    (hy : ∀ x, (Y x).2.2 = potential Z x • (Y x).1)
    (hb : Integrable (fun x => scale Z x (Y x) ^ 2))
    (hm : AEStronglyMeasurable (fun x => target Z x * ‖(Y x).1‖^2) volume) :
    Integrable (fun x => target Z x * ‖(Y x).1‖^2) ∧
      (∫ x, target Z x * ‖(Y x).1‖^2) ≤ 0 := by
  have h (n : ℕ) := first_limit hZ ht hy hb (eps_pos n) (eps_le n)
  let B := fun x => lowerC N Z * scale Z x (Y x)^2
  have hi : Integrable B := hb.const_mul _
  have hl : ∀ᵐ x, ∀ n, -B x ≤ limiting Z (eps n) x (Y x) := by
    filter_upwards [good_ae N] with x hx n
    exact kin_force_bound hZ (eps_pos n) (eps_le n) _ hx _
  have hz := lower_limit (fun n x => limiting Z (eps n) x (Y x))
    (fun x => kin 0 x (Y x) + target Z x * ‖(Y x).1‖^2) B (fun n => (h n).1)
    (fun n => (h n).2) hi (fun _ => mul_nonneg (lowerC_nn hZ) (sq_nonneg _)) hl
    ((good_ae N).mono fun x hx => second_lim Z hx (Y x))
  refine squeeze_integral hz.1 hi hm ?_ ?_ hz.2
  · filter_upwards [good_ae N] with x hx
    rw [← force_zero Z hx]
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (show (N:ℝ) * Z + 1 ≤ lowerC N Z by
        unfold lowerC; linarith [Nat.cast_nonneg (α := ℝ) N])
      (sq_nonneg _))) (force_scale hZ le_rfl zero_le_one 0 hx (Y x))
  filter_upwards [good_ae N] with x hx
  exact le_add_of_nonneg_left (kin_zero x hx.1 _)

end

end AtomicVirial
end

open AtomicVirial

theorem OMA.solution : OMA.R_overcharged_atoms_have_no_bound_state_R1.H2 := by
  intro Z N _ _ E ψ _ he
  obtain ⟨_,_,g,hψ,hg,hw,heq⟩ := he
  have h (s : Spin N) :
      Integrable (fun x => target (Z:ℝ) x * ‖ψ s x‖^2) ∧
      (∫ x, target (Z:ℝ) x * ‖ψ s x‖^2) ≤ 0 := by
    have hm := (meas_target N Z).aestronglyMeasurable (μ := volume)
    let Y := triple (ψ s) (fun a : Axis N => g s a.1 a.2)
      (fun x => (potential Z x : ℂ) * ψ s x)
    have ht : Tested E Y := weak_identity (Z := Z) (E := E) hψ hg hw heq s
    have hy (x : X N) : (Y x).2.2 = potential Z x • (Y x).1 := by
      simp only [Y,triple, Complex.real_smul]
    have hb := scale_eigen (Z := (Z : ℝ)) hψ hg hw s
    have hq := hm.mul ((hψ s).aestronglyMeasurable.norm.pow 2)
    exact virial_inequality (Y := Y) (Nat.cast_nonneg Z) ht hy hb hq
  exact ⟨fun s => (h s).1, Finset.sum_nonpos fun s _ => (h s).2⟩
