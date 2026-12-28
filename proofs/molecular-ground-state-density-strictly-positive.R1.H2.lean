import OMAReductions.R_molecular_ground_state_density_strictly_positive_R1
import Mathlib

-- Step molecular-ground-state-density-strictly-positive.R1.H2: hypothesis H2 of reduction molecular-ground-state-density-strictly-positive.R1
-- Credit: @bigdog69-lab

/-!
# Lipschitz increments of molecular ground-state slices

We prove H2 of the reduction by @Katsurado (PR #396697). No strict
positivity assertion or lower response estimate (H3) is used here.

The bounded cusp correction is inspired by S. Fournais and T. Ø. Sørensen,
arXiv:1803.03495, Appendix A, especially (A.3) and Proposition A.2.
Instead of an elliptic bootstrap, we estimate the gradient on cylinders
using a weighted, integrated Bochner inequality.

* Start with the weak first derivatives in Admissible. Derive the equation
  for each spin from first variations, summing permutation translates of
  each compact test. The Hardy bound controls all Coulomb terms in L².
* Subtract regularized nuclear and pair cusps in the exponent. Pass to
  the limit in the weak equation. The new Laplacian is controlled by the
  value and the first derivatives of the transformed wavefunction.
* Mollify all three entries together. Discard the nonnegative Hessian term
  before passing back to the weak equation. Test with 1/s + 1/√s where
  s² = |xᵢ − y|² + d². The Laplacian of the second term absorbs the drift
  uniformly in d and y. This bounds the integrated squared gradient on
  |xᵢ − y| < d by a constant times d³.
* Integrate along segments and take the L² limit for the original wave.
  Then pass from ball averages to every specified slice by continuity
  and Fatou's lemma. No fixed slice is assumed square-integrable.

The Hardy and approximation tools below come from @derek1403. The
quadratic limit and cutoff lemmas adapt our earlier atomic virial proof.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398756 (via LTS Wiki)

/- The Hardy inequality, convolution and approximation lemmas below
are from the H1 proof by @derek1403, PR #392164. They are used here
with the same weak derivative and the same Lebesgue measure.
We drop one unused restriction on the center in hardy_slice_h1. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/591d8329d8ba0ba9c4071f61550686292068747c/proofs/overcharged-atoms-have-no-bound-state.R1.H1.lean (via LTS Wiki)
namespace OverchargedVirial

open BigOperators MeasureTheory Filter Topology
open scoped Pointwise
open OMA.S_molecular_ground_state_density_strictly_positive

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
    (i : Fin N) (c : (Fin N → E3) → E3)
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

end OverchargedVirial

open MeasureTheory Filter Topology
open OMA.S_molecular_ground_state_density_strictly_positive
noncomputable section
namespace Molecular
variable {N : ℕ}

/-! ### Coordinates, quadratic expressions and simultaneous smoothing -/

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

/-- A compactly supported quadratic inequality survives simultaneous
L² approximation of the function, gradient, and Laplacian. -/
lemma graph_limit (q : X N → Wave N → ℝ) (hq : Continuous (Function.uncurry q))
    (hom : ∀ x (r : ℝ) y, q x (r • y) = r^2 * q x y)
    (K : Set (X N)) (hK : IsCompact K) (supp : ∀ x ∉ K, ∀ y, q x y = 0)
    (u : X N → Wave N) (hu : AEStronglyMeasurable u volume)
    (hui : Integrable (fun x => sqSum (u x)))
    (v : ℕ → X N → Wave N) (hv : ∀ n, Continuous (v n))
    (hi : ∀ n, Integrable (fun x => sqSum (v n x - u x)))
    (hz : Tendsto (fun n => ∫ x, sqSum (v n x - u x)) atTop (𝓝 0))
    (heq : ∀ n, 0 ≤ ∫ x, q x (v n x)) :
    Integrable (fun x => q x (u x)) ∧ 0 ≤ ∫ x, q x (u x) := by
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
  exact ⟨int,ge_of_tendsto conv (Eventually.of_forall fun n => heq (k n))⟩

section

open OverchargedVirial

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

/-! ### Weak gradients and the molecular potential -/

section

open OverchargedVirial

def Weak (u : X N → ℂ) (g : Axis N → X N → ℂ) : Prop :=
  ∀ f : X N → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∀ a,
    ∫ x, u x * ((D a f x : ℝ) : ℂ) = - ∫ x, g a x * (f x : ℂ)

structure Mode (N : ℕ) where
  val : X N → ℂ
  grad : Axis N → X N → ℂ
  l2 : MemLp val 2
  dg : ∀ a, MemLp (grad a) 2
  weak : Weak val grad

lemma Weak.grad_smooth {u : X N → ℂ} {g : Axis N → X N → ℂ} (hw : Weak u g)
    (hu : MemLp u 2) (a : Axis N) (k : ℕ) : D a (smoothed k u) = smoothed k (g a) := by
  funext x
  exact conv_fderiv_eq_conv_weakGrad _ _ (h := fun i j => g (i,j)) hu
    (fun f hf hs i j => hw f hf hs (i,j)) x a.1 a.2

lemma Weak.norm_unique {u : X N → ℂ} {g h : Axis N → X N → ℂ} (hu : MemLp u 2)
    (hg : Weak u g) (hh : Weak u h) (a : Axis N) (lg : MemLp (g a) 2)
    (lh : MemLp (h a) 2) :
    (∫ x, ‖g a x‖^2) = ∫ x, ‖h a x‖^2 := by
  have e : (fun k => smoothed k (h a)) = fun k => smoothed k (g a) :=
    funext fun k => (hh.grad_smooth hu a k).symm.trans (hg.grad_smooth hu a k)
  have h1 := tendsto_integral_norm_sq_of_l2 (l2_smooth lg) lg (limit_smooth lg)
  have h2 := tendsto_integral_norm_sq_of_l2 (l2_smooth lh) lh (limit_smooth lh)
  have e' (k) : smoothed k (h a) = smoothed k (g a) := congrFun e k
  simp only [e'] at h2
  exact tendsto_nhds_unique h1 h2

def vals (U : Spin N → Mode N) := fun s => (U s).val

lemma assemble_modes {ψ : Spin N → X N → ℂ} (h : H1 ψ) : ∃ U, vals U = ψ := by
  obtain ⟨hu,g,hg,hw⟩ := h
  exact ⟨fun s => ⟨ψ s,fun a => g s a.1 a.2,hu s,fun a => hg s a.1 a.2,
    fun f hf hs a => hw f hf hs s a.1 a.2⟩,rfl⟩

lemma modes_h1 (U : Spin N → Mode N) : H1 (vals U) :=
  ⟨fun s => (U s).l2,fun s i j => (U s).grad (i,j),fun s i j => (U s).dg (i,j),
    fun f hf hs s i j => (U s).weak f hf hs (i,j)⟩

lemma kinetic_eq (U : Spin N → Mode N) :
    kinetic (vals U) = 1/2 * ∑ s, ∑ a, ∫ x, ‖(U s).grad a x‖^2 := by
  let E : ℝ := 1/2 * ∑ s, ∑ a, ∫ x, ‖(U s).grad a x‖^2
  unfold kinetic
  suffices he : {e | ∃ g, (∀ s i a, MemLp (g s i a) 2) ∧ IsWeakGrad (vals U) g ∧
      e = (1 / 2 : ℝ) * ∑ s, ∑ i, ∑ a, ∫ x, ‖g s i a x‖ ^ 2} = {E} by
    rw [he,csInf_singleton]
  ext e
  constructor
  · rintro ⟨g,hg,hw,rfl⟩
    change _ = E
    unfold E
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h : Weak (U s).val (fun a => g s a.1 a.2) :=
      fun f hf hs a => hw f hf hs s a.1 a.2
    exact Weak.norm_unique (U s).l2 h (U s).weak (i,j) (hg s i j) ((U s).dg _)
  · rintro (rfl : e = E)
    refine ⟨fun s i j => (U s).grad (i,j),fun s i j => (U s).dg (i,j),
      fun f hf hs s i j => (U s).weak f hf hs (i,j),?_⟩
    simp only [E,Fintype.sum_prod_type]

end

lemma l2test {f : X N → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    MemLp (fun x => (f x : ℂ)) 2 := by
  refine (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact hs.isCompact
    (fun x hx => subset_tsupport f (by intro h; exact hx (by simp [h])))

lemma integrable_test {u : X N → ℂ} (hu : MemLp u 2)
    {f : X N → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => u x * (f x : ℂ)) := hu.integrable_mul (l2test hf hs)

lemma supp_D {f : X N → ℝ} (hs : HasCompactSupport f) (a : Axis N) :
    HasCompactSupport (D a f) := hs.fderiv_apply _ _

def Mode.plus (u v : Mode N) : Mode N where
  val := u.val + v.val
  grad := u.grad + v.grad
  l2 := u.l2.add v.l2
  dg a := (u.dg a).add (v.dg a)
  weak f hf hs a := by
    simp only [Pi.add_apply,add_mul]
    rw [integral_add (integrable_test u.l2 (continuous_D hf a) (supp_D hs a))
        (integrable_test v.l2 (continuous_D hf a) (supp_D hs a)),
      integral_add (integrable_test (u.dg a) hf.continuous hs)
        (integrable_test (v.dg a) hf.continuous hs),
      u.weak f hf hs a,v.weak f hf hs a,neg_add]

def Mode.times (c : ℂ) (v : Mode N) : Mode N where
  val := fun x => c * v.val x
  grad := fun a x => c * v.grad a x
  l2 := v.l2.const_mul c
  dg a := (v.dg a).const_mul c
  weak f hf hs a := by
    simp only [mul_assoc,integral_const_mul,v.weak f hf hs a,mul_neg]

lemma weak_cc {f : X N → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Weak (fun x => (f x : ℂ)) (fun a x => (↑(D a f x : ℝ) : ℂ)) := by
  intro φ hφ hφs a
  have h : ∫ x, D a (f * φ) x = 0 := integral_D (hf.mul hφ) (hs.mul_right) a
  have e (x) : D a (f * φ) x = f x * D a φ x + D a f x * φ x := by
    unfold D
    rw [fderiv_mul (hf.differentiable (by norm_num) x) (hφ.differentiable (by norm_num) x)]
    simp [mul_comm,add_comm]
  have h1 : Integrable (fun x => f x * D a φ x) :=
    (hf.continuous.mul (continuous_D hφ a)).integrable_of_hasCompactSupport hs.mul_right
  have h2 : Integrable (fun x => D a f x * φ x) :=
    ((continuous_D hf a).mul hφ.continuous).integrable_of_hasCompactSupport hφs.mul_left
  simp only [e,integral_add h1 h2] at h
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, eq_neg_of_add_eq_zero_left h,
    Complex.ofReal_neg]

def testMode (f : X N → ℝ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : Mode N :=
  ⟨fun x => f x,fun a x => (D a f x : ℝ), l2test hf.continuous hs,
    fun a => l2test (continuous_D hf a) (supp_D hs a),weak_cc hf hs⟩

section

open OverchargedVirial

/-- Displacements of one electron from a nucleus or another electron. -/
inductive Site (N : ℕ) where
  | nucleus (i : Fin N) (y : E3)
  | pair (i j : Fin N) (hne : i ≠ j)

namespace Site

def first : Site N → Fin N
  | .nucleus i _ | .pair i _ _ => i

def center : Site N → X N → E3
  | .nucleus _ y => fun _ => y
  | .pair _ j _ => fun x => x j

def diff (p : Site N) (x : X N) := x p.first - p.center x
def radius (p : Site N) (x : X N) := ‖p.diff x‖

lemma cd (p : Site N) : ContDiff ℝ 2 p.diff := by
  unfold diff
  cases p <;> simp only [first, center] <;> fun_prop

lemma ct (p : Site N) : Continuous p.radius := p.cd.continuous.norm

lemma inv_l2 (p : Site N) (u : Mode N) :
    MemLp (fun x => (↑(1 / p.radius x : ℝ) : ℂ) * u.val x) 2 := by
  have h : ∃ c' : ({k : Fin N // k ≠ p.first} → E3) → E3,
      Measurable c' ∧ ∀ x, p.center x = c' (fun k => x k.val) := by
    cases p with
    | nucleus i y => exact ⟨fun _ => y,measurable_const,fun _ => rfl⟩
    | pair i j h =>
      exact ⟨fun v => v ⟨j,h.symm⟩,measurable_pi_apply _,fun _ => rfl⟩
  have e := hardy_slice_h1 (h := fun i j => u.grad (i,j)) u.l2
    (fun i j => u.dg (i,j)) (fun f hf hs i j => u.weak f hf hs (i,j)) p.first p.center h
  have hm : AEStronglyMeasurable (fun x => (↑(1 / p.radius x : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp (measurable_const.div p.ct.measurable)).aestronglyMeasurable
  refine memLp_two_of_lintegral_sq_lt_top (hm.mul u.l2.aestronglyMeasurable) ?_
  refine lt_of_le_of_lt (le_trans (lintegral_mono fun x => ?_) e) ENNReal.ofReal_lt_top
  apply le_of_eq
  congr 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_one,mul_pow,div_pow,
    one_pow,sq_abs]
  unfold radius diff
  ring

end Site

end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390279 (via LTS Wiki)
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

lemma Site.ae_pos (p : Site N) : ∀ᵐ x, 0 < p.radius x := by
  let P := LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3)
  have hv (z : E3) (h : z 0 = 1) : z ≠ 0 := by
    rintro rfl
    norm_num at h
  cases p with
  | nucleus i y =>
    have h : ∀ᵐ x : X N, P i x ≠ 0 := linear_ae_nonzero _ (v := dir i 0) (by
      apply hv
      simp [P,dir])
    have e := (measurePreserving_sub_right (volume : Measure (X N)) (fun _ => y))
      |>.quasiMeasurePreserving.ae h
    filter_upwards [e] with x hx
    exact norm_pos_iff.mpr hx
  | pair i j hij =>
    have he : (P i - P j) (dir i 0) ≠ 0 := by
      apply hv
      simp [P,dir,Ne.symm hij]
    filter_upwards [linear_ae_nonzero _ he] with x hx
    exact norm_pos_iff.mpr hx

def total (v : E3 → ℝ) (x : X N) :=
  (∑ i, v (x i)) + ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0

def nuclear {M : ℕ} (Z : Fin M → ℕ) (R : Fin M → E3) (x : E3) :=
  -∑ k, (Z k : ℝ) / dist x (R k)

structure System (N : ℕ) where
  J : Type
  finite : Fintype J
  p : J → Site N
  w : J → ℝ

private instance finiteIndex (A : System N) : Fintype A.J := A.finite

def System.potential (A : System N) (x : X N) :=
  ∑ j, A.w j * (1 / (A.p j).radius x)

def system (N : ℕ) {M : ℕ} (Z : Fin M → ℕ) (R : Fin M → E3) : System N where
  J := (Fin N × Fin M) ⊕ (Fin N × Fin N)
  finite := inferInstance
  p := Sum.elim (fun p => .nucleus p.1 (R p.2))
    (fun p => if h : p.1 < p.2 then .pair p.1 p.2 h.ne else .nucleus p.1 0)
  w := Sum.elim (fun p => -(Z p.2 : ℝ)) (fun p => if p.1 < p.2 then 1 else 0)

lemma system_eq {M : ℕ} (Z : Fin M → ℕ) (R : Fin M → E3) :
    (system N Z R).potential = (total (nuclear Z R) : X N → ℝ) := by
  funext x
  unfold System.potential system total nuclear
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Site.radius,Site.diff,Site.first,Site.center,dist_eq_norm,div_eq_mul_inv]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h,Site.radius,Site.diff,Site.first,Site.center,dist_eq_norm]

def acts (U : X N → ℝ) := ∀ u : Mode N, MemLp (fun x => (U x : ℂ) * u.val x) 2

lemma System.acts (A : System N) : acts A.potential := by
  intro u
  have e (x : X N) : (A.potential x : ℂ) * u.val x =
      ∑ j, (A.w j : ℂ) * ((↑(1 / (A.p j).radius x : ℝ) : ℂ) * u.val x) := by
    simp only [potential,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
  simp only [e]
  exact memLp_finsetSum _ fun j _ => ((A.p j).inv_l2 u).const_mul _

def shiftV (U : X N → ℝ) (E : ℝ) (x : X N) := 2 * (U x - E)

lemma acts.shift {U : X N → ℝ} (h : acts U) (E : ℝ) : acts (shiftV U E) := by
  intro u
  simp only [shiftV,Complex.ofReal_mul,Complex.ofReal_sub,mul_assoc,sub_mul]
  exact ((h u).sub (u.l2.const_mul _)).const_mul _

/-! ### First variations and spin permutations -/

section

open OverchargedVirial

def cross (U : X N → ℝ) (v u : Mode N) (x : X N) :=
  (∑ a, star (v.grad a x) * u.grad a x) + star (v.val x) * ((U x : ℂ) * u.val x)

def forms (U : X N → ℝ) (V W : Spin N → Mode N) :=
  ∑ s, ∫ x, cross U (V s) (W s) x

def amplify (c : ℂ) (V : Spin N → Mode N) : Spin N → Mode N := fun s => Mode.times c (V s)
def combine (V W : Spin N → Mode N) : Spin N → Mode N := fun s => (V s).plus (W s)

lemma cross_int {U : X N → ℝ} (hU : acts U) (v u : Mode N) : Integrable (cross U v u) := by
  exact (integrable_finsetSum _ fun a _ => integrable_star_mul (v.dg a) (u.dg a)).add
    (integrable_star_mul v.l2 (hU u))

lemma forms_add {U : X N → ℝ} (hU : acts U) (V W Y : Spin N → Mode N) :
    forms U (combine V W) Y = forms U V Y + forms U W Y := by
  have e (s x) : cross U (combine V W s) (Y s) x =
      cross U (V s) (Y s) x + cross U (W s) (Y s) x := by
    simp only [cross,combine,Mode.plus,Pi.add_apply,star_add,add_mul,Finset.sum_add_distrib]
    abel
  unfold forms
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    simp only [e,integral_add (cross_int hU _ _) (cross_int hU _ _)]

lemma forms_scale (U : X N → ℝ) (c : ℂ) (V W : Spin N → Mode N) :
    forms U (amplify c V) W = star c * forms U V W := by
  have e (s x) : cross U (amplify c V s) (W s) x = star c * cross U (V s) (W s) x := by
    simp only [cross,amplify,Mode.times,star_mul',mul_add,Finset.mul_sum,mul_assoc]
  unfold forms
  simp only [e,integral_const_mul,Finset.mul_sum]

lemma forms_comm (U : X N → ℝ) (V W : Spin N → Mode N) :
    forms U V W = star (forms U W V) := by
  have e (s x) : cross U (V s) (W s) x = star (cross U (W s) (V s) x) := by
    simp only [cross,star_add,star_sum,star_mul,Complex.star_def,starRingEnd_self_apply,
      Complex.conj_ofReal,mul_assoc]
  unfold forms
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [e,Complex.star_def,integral_conj]

lemma forms_scale_right (U : X N → ℝ) (c : ℂ) (V W : Spin N → Mode N) :
    forms U V (amplify c W) = c * forms U V W := by
  rw [forms_comm,forms_scale,star_mul',star_star,← forms_comm]

lemma forms_add_right {U : X N → ℝ} (hU : acts U) (V W Y : Spin N → Mode N) :
    forms U V (combine W Y) = forms U V W + forms U V Y := by
  rw [forms_comm,forms_add hU,star_add,← forms_comm,← forms_comm]

end

section

open OverchargedVirial

def mass (V : Spin N → Mode N) := ∑ s, ∫ x, ‖(V s).val x‖^2

lemma mass_scale (c : ℂ) (V : Spin N → Mode N) :
    mass (amplify c V) = ‖c‖^2 * mass V := by
  simp only [mass,amplify,Mode.times,norm_mul,mul_pow,integral_const_mul,Finset.mul_sum]

lemma cross_diag (U : X N → ℝ) (u : Mode N) (x) :
    cross U u u x = ↑((∑ a, ‖u.grad a x‖^2) + U x * ‖u.val x‖^2 : ℝ) := by
  simp only [cross,Complex.star_def,Complex.conj_mul',Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_pow]
  rw [mul_left_comm ((starRingEnd ℂ) (u.val x)),Complex.conj_mul']

lemma acts.int {U : X N → ℝ} (hU : acts U) (u : Mode N) :
    Integrable (fun x => U x * ‖u.val x‖^2) := by
  have h := integrable_star_mul u.l2 (hU u)
  have e (x) : star (u.val x) * ((U x : ℂ) * u.val x) = ↑(U x * ‖u.val x‖^2 : ℝ) := by
    rw [mul_left_comm,Complex.star_def,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]
  simp only [e] at h
  exact h.re

lemma forms_diag {U : X N → ℝ} (hU : acts U) (V : Spin N → Mode N) :
    forms U V V = ↑((∑ s, ∑ a, ∫ x, ‖(V s).grad a x‖^2) +
      ∑ s, ∫ x, U x * ‖(V s).val x‖^2 : ℝ) := by
  rw [← Finset.sum_add_distrib,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h (a : Axis N) (_ : a ∈ Finset.univ) :
      Integrable (fun x => ‖(V s).grad a x‖^2) := ((V s).dg a).norm.integrable_sq
  simp only [cross_diag,integral_complex_ofReal]
  rw [integral_add (integrable_finsetSum _ h) (hU.int _),integral_finsetSum _ h]

lemma energy_eq {v : E3 → ℝ} (h : acts (total v : X N → ℝ)) (E : ℝ)
    (U : Spin N → Mode N) :
    forms (shiftV (total v) E) U U = ↑(2 * (energy v (vals U) - E * mass U) : ℝ) := by
  rw [forms_diag (h.shift E)]
  have eq (s : Spin N) :
      (∫ x, shiftV (total v) E x * ‖(U s).val x‖^2) =
      2 * ((∫ x, total v x * ‖(U s).val x‖^2) - E * (∫ x, ‖(U s).val x‖^2)) := by
    simp only [shiftV,mul_assoc,sub_mul]
    rw [integral_const_mul,integral_sub (h.int _) ((U s).l2.norm.integrable_sq.const_mul E),
      integral_const_mul]
  simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib,energy,kinetic_eq]
  unfold total vals mass
  congr 1
  ring

end

section

open OverchargedVirial

def Anti (U : Spin N → Mode N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (s : Spin N), ∀ᵐ x,
    (U (s ∘ σ)).val (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * (U s).val x

lemma Anti.amplify {U : Spin N → Mode N} (hu : Anti U) (c : ℂ) :
    Anti (amplify c U) := by
  intro σ s
  filter_upwards [hu σ s] with x hx
  simp only [Molecular.amplify,Mode.times,hx,mul_left_comm]

lemma Anti.combine {U V : Spin N → Mode N} (hu : Anti U) (hv : Anti V) :
    Anti (combine U V) := by
  intro σ s
  filter_upwards [hu σ s,hv σ s] with x hx ex
  simp only [Molecular.combine,Mode.plus,Pi.add_apply,hx,ex,mul_add]

lemma form_at_zero {U : X N → ℝ} (hU : acts U) (W : Spin N → Mode N) (hm : mass W ≤ 0) :
    0 ≤ (forms U W W).re := by
  have he (s : Spin N) : (W s).val =ᵐ[volume] 0 := by
    by_contra h
    have h1 := integral_norm_sq_pos_of_not_ae_zero (W s).l2 h
    exact (not_lt_of_ge hm) (h1.trans_le (Finset.single_le_sum
      (f := fun j => ∫ x, ‖(W j).val x‖^2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ s)))
  have hz (s : Spin N) : (∫ x, U x * ‖(W s).val x‖^2) = 0 := by
    rw [← integral_zero (α := X N) (G := ℝ) (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [he s] with x hx
    simp [hx]
  simp only [forms_diag hU,hz,Finset.sum_const_zero,add_zero,Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _

lemma form_nonneg {v : E3 → ℝ} (h : acts (total v : X N → ℝ))
    {ψ : Spin N → X N → ℂ} (hg : IsGroundState v ψ)
    (W : Spin N → Mode N) (hw : Anti W) :
    0 ≤ (forms (shiftV (total v) (energy v ψ)) W W).re := by
  by_cases hm : 0 < mass W
  case neg => exact form_at_zero (h.shift _) _ (le_of_not_gt hm)
  let a : ℝ := (Real.sqrt (mass W))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hx : mass (amplify (a : ℂ) W) = 1 := by
    rw [mass_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    unfold a
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  have he := hg.2 (vals (amplify (a : ℂ) W)) ⟨modes_h1 _,hx,hw.amplify _⟩
  have hb : 0 ≤ (forms (shiftV (total v) (energy v ψ))
      (amplify a W) (amplify a W)).re := by
    rw [energy_eq h,hx,mul_one,Complex.ofReal_re]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr he)
  rw [forms_scale_right,forms_scale,Complex.star_def,Complex.conj_ofReal,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hb
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hb ha) ha

end

lemma vanish_linear (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ 2 * a * t + b * t^2) : a = 0 := by
  have h' := h (-a / (1+b))
  have hp : 0 < 1+b := by linarith
  field_simp at h'
  nlinarith [sq_nonneg a,mul_nonneg hb (sq_nonneg a)]

lemma variations {U : X N → ℝ} (h : acts U)
    (hn : ∀ W, Anti W → 0 ≤ (forms U W W).re)
    (W : Spin N → Mode N) (hw : Anti W) (hz : forms U W W = 0) :
    ∀ F, Anti F → forms U F W = 0 := by
  have e (F : Spin N → Mode N) (hf : Anti F) : (forms U F W).re = 0 := by
    apply vanish_linear _ _ (hn F hf)
    intro t
    have hp := hn _ (hw.combine (hf.amplify (t : ℂ)))
    rw [forms_add h,forms_add_right h,forms_add_right h,forms_scale_right,
      forms_scale U (↑t) F W,forms_scale_right,forms_scale,hz,forms_comm U W F] at hp
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.add_re,Complex.zero_re,
      Complex.conj_re,Complex.re_ofReal_mul] at hp
    linarith
  intro F hf
  have hi := e _ (hf.amplify Complex.I)
  rw [forms_scale] at hi
  apply Complex.ext
  · exact e F hf
  simpa [Complex.star_def,Complex.mul_re] using hi

lemma first_variation {v : E3 → ℝ} (h : acts (total v : X N → ℝ))
    {W : Spin N → Mode N} (hg : IsGroundState v (vals W)) (F : Spin N → Mode N)
    (hf : Anti F) :
    forms (shiftV (total v) (energy v (vals W))) F W = 0 := by
  apply variations (h.shift _) (form_nonneg h hg) W hg.1.2.2 _ F hf
  have hw : mass W = 1 := hg.1.2.1
  rw [energy_eq h,hw,mul_one,sub_self,mul_zero,Complex.ofReal_zero]

section

open OverchargedVirial

def lap (f : X N → ℝ) (x : X N) := ∑ a, D a (D a f) x

lemma cd_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X N → E} (hf : ContDiff ℝ 2 f) (a : Axis N) :
    ContDiff ℝ 1 (D a f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

structure Trial (N : ℕ) where
  f : X N → ℝ
  cd : ContDiff ℝ 2 f
  supp : HasCompactSupport f

def Trial.mode (f : Trial N) := testMode f.f (f.cd.of_le (by norm_num)) f.supp

def residual (U : X N → ℝ) (f : X N → ℝ) (x : X N) : ℂ :=
  ↑(U x * f x - lap f x)

lemma trial_int {U : X N → ℝ} (hU : acts U) (f : Trial N) (u : Mode N) :
    (∫ x, cross U f.mode u x) = ∫ x, residual U f.f x * u.val x := by
  have ha (a) (_ : a ∈ Finset.univ) :
      Integrable (fun x => star (f.mode.grad a x) * u.grad a x) :=
    integrable_star_mul (f.mode.dg a) (u.dg a)
  have hb (a) (_ : a ∈ Finset.univ) :
      Integrable (fun x => u.val x * ((D a (D a f.f) x : ℝ) : ℂ)) :=
    integrable_test u.l2 (continuous_D (cd_D f.cd a) a) (supp_D (supp_D f.supp a) a)
  have hd (a) :
      (∫ x, star (f.mode.grad a x) * u.grad a x) =
      -∫ x, u.val x * ((D a (D a f.f) x : ℝ) : ℂ) := by
    rw [u.weak _ (cd_D f.cd a) (supp_D f.supp a) a,neg_neg]
    simp [Trial.mode,testMode,mul_comm]
  have e (x) : residual U f.f x * u.val x =
      -(∑ a, u.val x * ((D a (D a f.f) x : ℝ) : ℂ)) +
      star (f.mode.val x) * ((U x : ℂ) * u.val x) := by
    simp only [residual,lap,Trial.mode,testMode,Complex.star_def,Complex.conj_ofReal,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,← Finset.mul_sum]
    ring
  have hc := integrable_star_mul f.mode.l2 (hU u)
  have hi : Integrable (fun x => -(∑ a, u.val x * ((D a (D a f.f) x : ℝ) : ℂ))) :=
    (integrable_finsetSum _ hb).neg
  simp only [cross,e]
  rw [integral_add (integrable_finsetSum _ ha) hc,
    integral_add hi hc,integral_neg,integral_finsetSum _ ha,
    integral_finsetSum _ hb]
  simp only [hd,Finset.sum_neg_distrib]

def Trial.empty (N) : Trial N :=
  ⟨0,contDiff_const,by simp [HasCompactSupport,tsupport]⟩

lemma residual_zero (U : X N → ℝ) (x : X N) :
    residual U (Trial.empty N).f x = 0 := by
  have he (a : Axis N) : D a (0 : X N → ℝ) = 0 := by funext y; simp [D]
  simp [residual,Trial.empty,lap,he]

end

abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

def action (σ : Perm N) (x : X N) : X N := x ∘ σ
def exchange (σ : Perm N) (s : Spin N) : Spin N := s ∘ σ

def symmX (U : X N → ℝ) := ∀ (σ : Perm N) (x : X N), U (x ∘ σ) = U x

lemma pairs (x : X N) : 2 * (∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else (0:ℝ)) =
    ∑ i, ∑ j, 1 / dist (x i) (x j) := by
  rw [two_mul]
  conv => lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h,not_lt_of_ge h.le]
  · simp [h]
  simp [h,not_lt_of_ge h.le,dist_comm]

lemma shift_symm (v : E3 → ℝ) (E : ℝ) : symmX (shiftV (total v) E : X N → ℝ) := by
  intro σ x
  have e : (∑ i, ∑ j, 1 / dist ((x ∘ σ) i) ((x ∘ σ) j)) =
      ∑ i, ∑ j, 1 / dist (x i) (x j) := by
    simpa only [Function.comp_apply] using
      ((Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
        Equiv.sum_comp σ (fun j => 1 / dist (x (σ i)) (x j))).trans
          (Equiv.sum_comp σ fun i => ∑ j, 1 / dist (x i) (x j)))
  rw [← pairs,← pairs] at e
  have ep : (∑ i, v ((x ∘ σ) i)) = ∑ i, v (x i) := Equiv.sum_comp σ (fun i => v (x i))
  unfold shiftV total
  rw [ep,mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num) e]

lemma cd_action (σ : Perm N) : ContDiff ℝ 2 (action σ) := by
  unfold action Function.comp
  fun_prop

def Trial.pull (f : Trial N) (σ : Perm N) : Trial N :=
  ⟨f.f ∘ action σ,f.cd.comp (cd_action σ),
    f.supp.comp_homeomorph (Homeomorph.piCongrLeft (Y := fun _ : Fin N => E3) σ).symm⟩

def permAxis (σ : Perm N) : Equiv.Perm (Axis N) :=
  Equiv.prodCongr σ (Equiv.refl (Fin 3))

lemma action_line (σ : Perm N) (a : Axis N) (x : X N) (r : ℝ) :
    action σ (x + r • unitVec (permAxis σ a)) = action σ x + r • unitVec a := by
  funext i
  simp [action,unitVec,dir,permAxis,Pi.single_apply]

lemma D_pull {f : X N → ℝ} (hf : ContDiff ℝ 1 f) (σ : Perm N) (a) :
    D (permAxis σ a) (f ∘ action σ) = (D a f) ∘ action σ := by
  funext x
  apply D_eq (hf.comp ((cd_action σ).of_le (by norm_num)))
  simp only [Function.comp_apply,action_line]
  exact line hf a (action σ x)

lemma lap_pull (f : Trial N) (σ : Perm N) (x) :
    lap (f.pull σ).f x = lap f.f (action σ x) := by
  unfold lap
  rw [← Equiv.sum_comp (permAxis σ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change D _ (D _ (f.f ∘ action σ)) x = _
  rw [D_pull (f.cd.of_le (by norm_num)),D_pull (cd_D f.cd _)]
  rfl

lemma residual_pull {U : X N → ℝ} (hs : symmX U) (f : Trial N) (σ : Perm N) (x) :
    residual U (f.pull σ).f x = residual U f.f (action σ x) := by
  have he : U (action σ x) = U x := hs σ x
  rw [residual,residual,lap_pull,he]
  rfl

def sgn (σ : Perm N) : ℂ := ↑(Equiv.Perm.sign σ : ℤ)

lemma sgn_prod (σ τ : Perm N) : sgn (σ*τ) = sgn σ * sgn τ := by
  simp [sgn,Equiv.Perm.sign_mul]

lemma sgn_inv (σ : Perm N) : sgn σ * sgn σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [sgn,e]

lemma sgn_star (σ : Perm N) : star (sgn σ) = sgn σ := by
  simp [sgn]

def signed (T : Spin N → Trial N) (σ : Perm N) : Spin N → Mode N :=
  amplify (sgn σ) (fun s => ((T (s ∘ σ)).pull σ).mode)

lemma orbit_forms {U : X N → ℝ} (hU : acts U) (hs : symmX U)
    {W : Spin N → Mode N} (hw : Anti W) (T : Spin N → Trial N) (σ : Perm N) :
    forms U (signed T σ) W = forms U (fun s => (T s).mode) W := by
  rw [signed,forms_scale,sgn_star]
  unfold forms
  rw [Finset.mul_sum]
  let τ := (Equiv.piCongrLeft (fun _ : Fin N => Fin 2) σ).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => E3) σ
  have hm := MeasurePreserving.symm e
    (volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) σ)
  conv => rhs; rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [trial_int hU,trial_int hU,← integral_const_mul]
  conv => rhs; rw [← hm.integral_comp']
  apply integral_congr_ae
  filter_upwards [hw σ s] with x hx
  change sgn σ * (residual U ((T (s ∘ σ)).pull σ).f x * (W s).val x) =
    residual U (T (s ∘ σ)).f (action σ x) * (W (s ∘ σ)).val (x ∘ σ)
  rw [residual_pull hs,hx]
  unfold sgn
  ring

lemma sum_modes {J : Type} (S : Finset J) (F : J → Spin N → Mode N)
    {U : X N → ℝ} (hU : acts U) (W : Spin N → Mode N) :
    ∃ V : Spin N → Mode N, (∀ s x, (V s).val x = ∑ j ∈ S, (F j s).val x) ∧
      forms U V W = ∑ j ∈ S, forms U (F j) W := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨amplify 0 W,fun s x => by simp [amplify,Mode.times],by simp [forms_scale]⟩
  | @insert j S hj ih =>
    obtain ⟨V,hv,h⟩ := ih
    refine ⟨combine (F j) V,fun s x => ?_,?_⟩
    · simp [combine,Mode.plus,hv,Finset.sum_insert hj]
    rw [forms_add hU,h,Finset.sum_insert hj]

lemma orbit_anti (T : Spin N → Trial N) (V : Spin N → Mode N)
    (hv : ∀ s x, (V s).val x = ∑ σ : Perm N, (signed T σ s).val x) : Anti V := by
  intro τ s
  apply ae_of_all
  intro x
  rw [hv,hv,Finset.mul_sum]
  conv => rhs; rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change sgn σ * (↑((T (s ∘ (τ*σ : Perm N))).f (x ∘ (τ*σ : Perm N))) : ℂ) =
    sgn τ * (sgn (τ*σ) * ↑((T (s ∘ (τ*σ : Perm N))).f (x ∘ (τ*σ : Perm N))))
  rw [sgn_prod,← mul_assoc,← mul_assoc,sgn_inv,one_mul]

lemma anti_test {v : E3 → ℝ} (h : acts (total v : X N → ℝ))
    {W : Spin N → Mode N} (hg : IsGroundState v (vals W)) (T : Spin N → Trial N) :
    forms (shiftV (total v) (energy v (vals W))) (fun s => (T s).mode) W = 0 := by
  let E := energy v (vals W)
  let U : X N → ℝ := shiftV (total v) E
  obtain ⟨V,hv,e⟩ := sum_modes Finset.univ (signed T) (h.shift E) W
  have eq : forms U V W = 0 := first_variation h hg V (orbit_anti T V hv)
  rw [e] at eq
  have hw : Anti W := hg.1.2.2
  simp only [orbit_forms (h.shift E) (shift_symm v E) hw T,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma ground_residual {v : E3 → ℝ} (h : acts (total v : X N → ℝ))
    {W : Spin N → Mode N} (hg : IsGroundState v (vals W)) (s : Spin N) (f : Trial N) :
    (∫ x, residual (shiftV (total v) (energy v (vals W))) f.f x * (W s).val x) = 0 := by
  let T (t : Spin N) := if t = s then f else Trial.empty N
  have e := anti_test h hg T
  unfold forms at e
  simp only [trial_int (h.shift _)] at e
  rw [Finset.sum_eq_single s] at e
  · simpa only [T,if_pos rfl] using e
  · intro b _ hne
    simp [T,hne,residual_zero]
  simp

lemma ct_lap (f : Trial N) : Continuous (lap f.f) :=
  continuous_finsetSum _ fun a _ => continuous_D (cd_D f.cd a) a

lemma supp_lap (f : Trial N) : HasCompactSupport (lap f.f) :=
  by
    have hh (S : Finset (Axis N)) :
        HasCompactSupport (fun x => ∑ a ∈ S, D a (D a f.f) x) := by
      induction S using Finset.induction_on with
      | empty => simp [HasCompactSupport,tsupport]
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (supp_D (supp_D f.supp i) i).add ih
    exact hh _

def WeakLap (u r : X N → ℂ) : Prop :=
  ∀ f : Trial N, (∫ x, u x * (↑(lap f.f x) : ℂ)) = ∫ x, r x * (↑(f.f x) : ℂ)

lemma ground_equation {v : E3 → ℝ} (h : acts (total v : X N → ℝ))
    {W : Spin N → Mode N} (hg : IsGroundState v (vals W)) (s : Spin N) :
    WeakLap (W s).val (fun x => (shiftV (total v) (energy v (vals W)) x : ℂ) * (W s).val x) := by
  let U : X N → ℝ := shiftV (total v) (energy v (vals W))
  intro f
  have e (x) : residual U f.f x * (W s).val x =
      (U x : ℂ) * (W s).val x * (f.f x : ℂ) - (W s).val x * (lap f.f x : ℂ) := by
    simp only [residual,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  have hc : (∫ x, residual U f.f x * (W s).val x) = 0 := ground_residual h hg s f
  simp only [e] at hc
  rw [integral_sub (integrable_test (show MemLp (fun x => (U x : ℂ) * (W s).val x) 2 from h.shift _ _) f.cd.continuous f.supp)
      (integrable_test (W s).l2 (ct_lap f) (supp_lap f)),sub_eq_zero] at hc
  exact hc.symm

/-! ### Regularized cusp factors -/

namespace Site

def mult : Site N → ℝ
  | .nucleus _ _ => 1
  | .pair _ _ _ => 2

def coeff : Site N → Fin N → ℝ
  | .nucleus i _ => fun k => if i = k then 1 else 0
  | .pair i j _ => fun k => (if i = k then 1 else 0) - (if j = k then 1 else 0)

def proj (p : Site N) (a : Axis N) (x : X N) := p.coeff a.1 * p.diff x a.2

lemma mult_pos (p : Site N) : 0 < p.mult := by cases p <;> norm_num [mult]

lemma coeff_le (p : Site N) (k) : |p.coeff k| ≤ 1 := by
  cases p <;> simp only [coeff] <;> split_ifs <;> norm_num

lemma coeff_sum (p : Site N) : (∑ i, p.coeff i ^ 2) = p.mult := by
  cases p with
  | nucleus i y => simp [coeff,mult,ite_pow]
  | pair i j h =>
    have he (k : Fin N) : ((if i = k then (1:ℝ) else 0) - (if j = k then 1 else 0)) ^ 2 =
        (if i = k then 1 else 0) + (if j = k then 1 else 0) := by
      by_cases e : i = k
      · subst k
        simp [h.symm]
      simp [e,ite_pow]
    simp [coeff,he,Finset.sum_add_distrib,mult]
    norm_num

lemma coeff_axes (p : Site N) : (∑ a : Axis N, p.coeff a.1 ^ 2) = p.mult * 3 := by
  rw [Fintype.sum_prod_type,← coeff_sum]
  simp [Finset.mul_sum,mul_comm]

lemma proj_le (p : Site N) (a : Axis N) (x : X N) : |p.proj a x| ≤ p.radius x := by
  rw [proj,abs_mul]
  have he : |p.diff x a.2| ≤ ‖p.diff x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.diff x) a.2
  simpa [radius] using mul_le_mul (p.coeff_le a.1) he (abs_nonneg _) zero_le_one

lemma proj_axes (p : Site N) (x) : (∑ a, p.proj a x ^ 2) = p.mult * (p.radius x)^2 := by
  rw [Fintype.sum_prod_type,radius,EuclideanSpace.real_norm_sq_eq,← coeff_sum,
    Finset.sum_mul]
  simp only [proj,mul_pow,Finset.mul_sum]

lemma along (p : Site N) (a : Axis N) (x) (r : ℝ) :
    p.diff (x + r • unitVec a) =
      p.diff x + r • (p.coeff a.1 • EuclideanSpace.single a.2 1) := by
  cases p with
  | nucleus i y =>
    by_cases h : i = a.1 <;>
      simp [diff,center,first,unitVec,dir,coeff,h,add_sub_right_comm]
  | pair i j _ =>
    simp only [diff,center,first,Pi.add_apply,Pi.smul_apply,unitVec,dir,Pi.single_apply,coeff]
    split_ifs <;> simp <;> abel

end Site

section

variable {f g : X N → ℝ} {I : Type} [Fintype I]

lemma D_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (a : Axis N) :
    D a (fun x => f x * g x) = fun x => D a f x * g x + f x * D a g x := by
  funext x
  apply D_eq (hf.mul hg)
  simpa only [zero_smul,add_zero] using (line hf a x).fun_mul (line hg a x)

lemma D_sub (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (a : Axis N) :
    D a (fun x => f x - g x) = fun x => D a f x - D a g x := by
  funext x
  exact D_eq (hf.sub hg) a x ((line hf a x).sub (line hg a x))

lemma D_scale (c : ℝ) (hf : ContDiff ℝ 1 f) (a : Axis N) :
    D a (fun x => c * f x) = fun x => c * D a f x := by
  funext x
  exact D_eq (contDiff_const.mul hf) a x ((line hf a x).const_mul c)

lemma D_sum {F : I → X N → ℝ} (h : ∀ i, ContDiff ℝ 1 (F i)) (a : Axis N) :
    D a (fun x => ∑ i, F i x) = fun x => ∑ i, D a (F i) x := by
  funext x
  apply D_eq (ContDiff.sum (fun i _ => h i))
  exact HasDerivAt.fun_sum fun i _ => line (h i) a x

lemma lap_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x) :
    lap (fun x => f x - g x) x = lap f x - lap g x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D_sub (hf.of_le (by norm_num)) (hg.of_le (by norm_num)),D_sub (cd_D hf _) (cd_D hg _)]

lemma lap_scale (c : ℝ) (hf : ContDiff ℝ 2 f) (x) :
    lap (fun x => c * f x) x = c * lap f x := by
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D_scale _ (hf.of_le (by norm_num)),D_scale _ (cd_D hf _)]

lemma lap_sum {F : I → X N → ℝ} (h : ∀ i, ContDiff ℝ 2 (F i)) (x) :
    lap (fun x => ∑ i, F i x) x = ∑ i, lap (F i) x := by
  unfold lap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D_sum (fun i => (h i).of_le (by norm_num)), D_sum (fun i => cd_D (h i) _)]

lemma lap_mul (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x) :
    lap (fun x => f x * g x) x =
      lap f x * g x + f x * lap g x + 2 * ∑ a, D a f x * D a g x := by
  unfold lap
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have f1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have g1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  rw [D_mul f1 g1]
  have h := (((line (cd_D hf a) a x).fun_mul (line g1 a x)).add
    ((line f1 a x).fun_mul (line (cd_D hg a) a x)))
  rw [D_eq (((cd_D hf a).mul g1).add (f1.mul (cd_D hg a))) a x h]
  simp only [zero_smul,add_zero]
  ring

end

section

namespace Site
variable (p : Site N) {d : ℝ}

def rho (d : ℝ) (x : X N) := Real.sqrt (p.radius x ^ 2 + d^2)

lemma rho_sq (d) (x) : p.rho d x ^ 2 = p.radius x ^ 2 + d ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma rho_smooth (hd : 0 < d) : ContDiff ℝ 2 (p.rho d) :=
  ((p.cd.norm_sq ℝ).add (contDiff_const (c := d^2))).sqrt
    (fun x => by change ‖p.diff x‖^2 + d^2 ≠ 0; positivity)

lemma rho_pos (hd : 0 < d) (x) : 0 < p.rho d x := by unfold rho; positivity

lemma le_rho (d) (x) : p.radius x ≤ p.rho d x := by
  rw [rho, Real.le_sqrt (show 0 ≤ p.radius x from norm_nonneg _) (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg d)

lemma d_le_rho (hd : 0 < d) (x) : d ≤ p.rho d x := by
  rw [rho, Real.le_sqrt hd.le (by positivity)]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma rho_le (hd : 0 < d) (x) : p.rho d x ≤ p.radius x + d := by
  have h : 0 ≤ p.radius x := norm_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [rho_sq]
  nlinarith

lemma proj_deriv (a : Axis N) (x) :
    HasDerivAt (fun r : ℝ => p.proj a (x+r • unitVec a)) (p.coeff a.1 ^ 2) 0 := by
  have he (r : ℝ) : p.proj a (x+r • unitVec a) =
      p.proj a x + r * (p.coeff a.1 ^ 2) := by
    rw [proj,p.along,proj]
    simp [PiLp.add_apply,PiLp.smul_apply]
    ring
  simp only [he]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (p.coeff a.1 ^ 2)).const_add (p.proj a x)

lemma rho_deriv (hd : 0 < d) (a : Axis N) (x) :
    HasDerivAt (fun r : ℝ => p.rho d (x+r • unitVec a)) (p.proj a x / p.rho d x) 0 := by
  let z := p.diff x
  let e : E3 := p.coeff a.1 • EuclideanSpace.single a.2 1
  have hz : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z
  have h := (hz.norm_sq.add_const (d^2)).sqrt (by dsimp; positivity)
  have eq : inner ℝ z e = p.proj a x := by
    simp [z,e,proj,inner_smul_right,EuclideanSpace.inner_single_right]
  simp only [zero_smul,add_zero,eq] at h
  simp only [rho,radius,p.along]
  convert h using 1 <;> try rfl
  unfold z
  ring

lemma D_rho (hd : 0 < d) (a : Axis N) :
    D a (p.rho d) = fun x => p.proj a x / p.rho d x := by
  funext x
  exact D_eq ((p.rho_smooth hd).of_le (by norm_num)) a x (p.rho_deriv hd a x)

lemma DD_rho (hd : 0 < d) (a : Axis N) (x) :
    D a (D a (p.rho d)) x =
      p.coeff a.1 ^ 2 / p.rho d x - p.proj a x ^ 2 / p.rho d x ^ 3 := by
  apply D_eq (cd_D (p.rho_smooth hd) a)
  rw [D_rho p hd]
  have hz := (p.rho_pos hd x).ne'
  have h := (p.proj_deriv a x).fun_div (p.rho_deriv hd a x) (by simpa using hz)
  simp only [zero_smul,add_zero] at h
  convert h using 1 <;> try rfl
  field_simp

end Site

end

section

namespace Site
variable (p : Site N) {d : ℝ}

def curv (d : ℝ) (x : X N) := 2 / p.rho d x + d^2 / p.rho d x ^ 3
def slope (d : ℝ) (a : Axis N) (x : X N) := p.proj a x / p.rho d x

lemma lap_rho (hd : 0 < d) (x) : lap (p.rho d) x = p.mult * p.curv d x := by
  simp only [lap,p.DD_rho hd,Finset.sum_sub_distrib,← Finset.sum_div,
    p.proj_axes,p.coeff_axes,curv]
  have hz := (p.rho_pos hd x).ne'
  have hr : p.radius x ^ 2 = p.rho d x ^ 2 - d ^ 2 := by rw [p.rho_sq,add_sub_cancel_right]
  rw [hr]
  field_simp
  ring

lemma curv_bounds (hd : 0 < d) (x) :
    0 ≤ p.curv d x ∧ p.curv d x ≤ 3 / p.rho d x := by
  have h := p.rho_pos hd x
  unfold curv
  refine ⟨by positivity,?_⟩
  field_simp
  nlinarith [p.d_le_rho hd x]

lemma curv_fixed (x) : |p.curv 1 x| ≤ 3 := by
  have h := p.curv_bounds one_pos x
  rw [abs_of_nonneg h.1]
  exact h.2.trans (div_le_self (by norm_num) (p.d_le_rho one_pos x))

lemma curv_near (hd : 0 < d) {x} (hx : 0 < p.radius x) :
    |p.curv d x| ≤ 3 / p.radius x := by
  have h := p.curv_bounds hd x
  rw [abs_of_nonneg h.1]
  exact h.2.trans (div_le_div_of_nonneg_left (by norm_num) hx (p.le_rho d x))

lemma rho_zero (x) : p.rho 0 x = p.radius x := by
  unfold rho
  rw [zero_pow (by norm_num),add_zero,Real.sqrt_sq (show 0 ≤ p.radius x from norm_nonneg _)]

lemma rho_diff {d} (hd : 0 ≤ d) (hd1 : d ≤ 1) (x) :
    |p.rho d x - p.rho 1 x| ≤ 1 := by
  have he : p.rho d x ≤ p.rho 1 x :=
    Real.sqrt_le_sqrt (add_le_add_right (by nlinarith : d^2 ≤ (1:ℝ)^2) _)
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  linarith [p.le_rho d x,p.rho_le one_pos x]

lemma slope_bd (d) (a) (x) : |p.slope d a x| ≤ 1 := by
  have h : |p.proj a x| ≤ p.rho d x := (p.proj_le a x).trans (p.le_rho d x)
  unfold slope
  rw [abs_div,abs_of_nonneg ((abs_nonneg _).trans h)]
  by_cases he : p.rho d x = 0
  · simp [he]
  exact (div_le_one (lt_of_le_of_ne ((abs_nonneg _).trans h) (Ne.symm he))).mpr h

lemma rho_lim {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (x) :
    Tendsto (fun k => p.rho (r k) x) atTop (𝓝 (p.rho 0 x)) :=
  (tendsto_const_nhds.add (hr.pow 2)).sqrt

lemma slope_lim {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (a) {x}
    (hx : 0 < p.radius x) :
    Tendsto (fun k => p.slope (r k) a x) atTop (𝓝 (p.slope 0 a x)) :=
  tendsto_const_nhds.div (p.rho_lim hr x) (by rw [p.rho_zero]; exact hx.ne')

lemma curv_lim {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {x}
    (hx : 0 < p.radius x) :
    Tendsto (fun k => p.curv (r k) x) atTop (𝓝 (2 / p.radius x)) := by
  have hz : p.rho 0 x ≠ 0 := by rw [p.rho_zero]; exact hx.ne'
  have h := p.rho_lim hr x
  simpa [rho_zero,curv] using ((tendsto_const_nhds (x := (2:ℝ))).div h hz).add
    ((hr.pow 2).div (h.pow 3) (pow_ne_zero _ hz))

end Site

end

section

lemma D_exp_neg {F : X N → ℝ} (hF : ContDiff ℝ 1 F) (a : Axis N) :
    D a (fun x => Real.exp (-F x)) = fun x => Real.exp (-F x) * (-D a F x) := by
  funext x
  apply D_eq (hF.neg.exp)
  simpa only [Pi.neg_apply,zero_smul,add_zero] using (line hF a x).neg.exp

lemma lap_exp_neg {F : X N → ℝ} (hF : ContDiff ℝ 2 F) (x) :
    lap (fun x => Real.exp (-F x)) x =
      Real.exp (-F x) * ((∑ a, (D a F x)^2) - lap F x) := by
  have h : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  simp only [lap,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D_exp_neg h,D_mul h.neg.exp (cd_D hF a).neg,D_exp_neg h]
  dsimp only
  rw [D_eq (cd_D hF a).neg a x (line (cd_D hF a) a x).neg]
  ring

namespace System

variable (A : System N)

/-- Bounded regularization of the Coulomb cusp factor. For a pair
the coefficient is halved because both particles move. -/
def F (d : ℝ) (x : X N) := ∑ j, A.w j / (A.p j).mult *
  ((A.p j).rho d x - (A.p j).rho 1 x)

def T (d : ℝ) (x : X N) := Real.exp (-A.F d x)

def b (d : ℝ) (a : Axis N) (x : X N) := ∑ j, A.w j / (A.p j).mult *
  ((A.p j).slope d a x - (A.p j).slope 1 a x)

def B (d : ℝ) (a : Axis N) (x : X N) := A.T d x * (-A.b d a x)

def S (d : ℝ) (x : X N) := ∑ j, A.w j * (A.p j).curv d x

def H (d : ℝ) (x : X N) := (∑ a, A.b d a x ^ 2) + A.S 1 x

def L (d : ℝ) (x : X N) := A.T d x * (A.H d x - A.S d x)

variable {d : ℝ}

lemma F_cd (hd : 0 < d) : ContDiff ℝ 2 (A.F d) :=
  ContDiff.sum fun j _ => contDiff_const.mul
    (((A.p j).rho_smooth hd).sub ((A.p j).rho_smooth one_pos))

lemma T_cd (hd : 0 < d) : ContDiff ℝ 2 (A.T d) := (A.F_cd hd).neg.exp

lemma D_F (hd : 0 < d) (a : Axis N) : D a (A.F d) = A.b d a := by
  let h (j) : ContDiff ℝ 1 ((A.p j).rho d) := ((A.p j).rho_smooth hd).of_le (by norm_num)
  let h1 (j) : ContDiff ℝ 1 ((A.p j).rho 1) :=
    ((A.p j).rho_smooth one_pos).of_le (by norm_num)
  unfold F b
  rw [D_sum (fun j => contDiff_const.mul ((h j).sub (h1 j)))]
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_scale _ ((h j).sub (h1 j)),D_sub (h j) (h1 j),
    Site.D_rho _ hd,Site.D_rho _ one_pos]
  rfl

lemma lap_F (hd : 0 < d) (x) : lap (A.F d) x = A.S d x - A.S 1 x := by
  have h (j) := ((A.p j).rho_smooth hd).sub ((A.p j).rho_smooth one_pos)
  unfold F S
  rw [lap_sum (fun j => contDiff_const.mul (h j)),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lap_scale _ (h j),lap_sub ((A.p j).rho_smooth hd) ((A.p j).rho_smooth one_pos),
    Site.lap_rho _ hd,Site.lap_rho _ one_pos]
  have hne := (A.p j).mult_pos.ne'
  field_simp

lemma D_T (hd : 0 < d) (a : Axis N) : D a (A.T d) = A.B d a := by
  unfold T
  rw [D_exp_neg ((A.F_cd hd).of_le (by norm_num)),A.D_F hd]
  rfl

lemma lap_T (hd : 0 < d) (x) : lap (A.T d) x = A.L d x := by
  unfold T
  rw [lap_exp_neg (A.F_cd hd), A.lap_F hd]
  simp only [L,T,H,A.D_F hd]
  ring

end System

end

section

namespace System
variable (A : System N)

def safe (x : X N) := ∀ j, 0 < (A.p j).radius x

lemma safe_ae : ∀ᵐ x, A.safe x := ae_all_iff.mpr fun j => (A.p j).ae_pos

def r0 := ∑ j, |A.w j / (A.p j).mult|
def r1 := ∑ j, |A.w j| * 3
def r2 := (∑ _a : Axis N, (2 * A.r0)^2) + A.r1

lemma r0_nn : 0 ≤ A.r0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma r1_nn : 0 ≤ A.r1 := Finset.sum_nonneg fun _ _ => by positivity
lemma r2_nn : 0 ≤ A.r2 :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) A.r1_nn

variable {d : ℝ}

lemma F_bound (h0 : 0 ≤ d) (h1 : d ≤ 1) (x) : |A.F d x| ≤ A.r0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((A.p j).rho_diff h0 h1 x)

lemma T_pos (d) (x) : 0 < A.T d x := Real.exp_pos _

lemma T_bound (h0 : 0 ≤ d) (h1 : d ≤ 1) (x) : |A.T d x| ≤ Real.exp A.r0 := by
  rw [abs_of_pos (A.T_pos d x)]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (A.F_bound h0 h1 x))

lemma T_inv (x) : |(A.T 0 x)⁻¹| ≤ Real.exp A.r0 := by
  rw [abs_of_pos (inv_pos.mpr (A.T_pos 0 x)), T, Real.exp_neg, inv_inv]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (A.F_bound le_rfl zero_le_one x))

lemma b_bound (d a x) : |A.b d a x| ≤ 2 * A.r0 := by
  unfold r0 b
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith [(A.p j).slope_bd d a x,(A.p j).slope_bd 1 a x])

lemma B_bound (h0 : 0 ≤ d) (h1 : d ≤ 1) (a x) :
    |A.B d a x| ≤ Real.exp A.r0 * (2 * A.r0) := by
  rw [B,abs_mul,abs_neg]
  exact mul_le_mul (A.T_bound h0 h1 x) (A.b_bound _ _ _) (abs_nonneg _) (Real.exp_pos _).le

lemma S_fixed (x) : |A.S 1 x| ≤ A.r1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((A.p j).curv_fixed x) (abs_nonneg _)

lemma H_bound (d x) : |A.H d x| ≤ A.r2 := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (A.S_fixed x))
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_le_sum fun a _ => sq_le_sq.mpr
    ((A.b_bound d a x).trans (le_abs_self _))

def major : System N := {A with w := fun j => 3 * |A.w j|}

lemma major_nn (x) : 0 ≤ A.major.potential x := by
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ 3 * |A.w j| * (1 / ‖(A.p j).diff x‖)
  positivity

lemma S_bound (hd : 0 < d) {x} (hx : A.safe x) : |A.S d x| ≤ A.major.potential x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ((A.p j).curv_near hd (hx j)) (abs_nonneg _)).trans ?_
  change |A.w j| * (3 / (A.p j).radius x) ≤ 3 * |A.w j| * (1 / (A.p j).radius x)
  exact le_of_eq (by ring)

lemma L_bound (hd : 0 < d) (h1 : d ≤ 1) {x} (hx : A.safe x) :
    |A.L d x| ≤ Real.exp A.r0 * (A.r2 + A.major.potential x) := by
  rw [L,abs_mul]
  exact mul_le_mul (A.T_bound hd.le h1 x)
    ((abs_sub _ _).trans (add_le_add (A.H_bound _ _) (A.S_bound hd hx)))
    (abs_nonneg _) (Real.exp_pos _).le

end System

end

section

def eps (k : ℕ) : ℝ := 1 / (k+1 : ℝ)
lemma eps_pos (k) : 0 < eps k := by unfold eps; positivity
lemma eps_le (k) : eps k ≤ 1 := by
  exact div_le_self (by norm_num) (by simp)
lemma eps_lim : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

namespace System
variable (A : System N)

lemma S_zero (x) : A.S 0 x = 2 * A.potential x := by
  unfold S potential
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Site.curv, Site.rho_zero,zero_pow (by norm_num : 3 ≠ 0),zero_div,add_zero]
  ring

lemma T_lim (x) : Tendsto (fun k => A.T (eps k) x) atTop (𝓝 (A.T 0 x)) := by
  apply Tendsto.rexp
  apply Tendsto.neg
  exact tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (((A.p j).rho_lim eps_lim x).sub tendsto_const_nhds)

lemma b_lim {x} (hx : A.safe x) (a) :
    Tendsto (fun k => A.b (eps k) a x) atTop (𝓝 (A.b 0 a x)) := by
  exact tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (((A.p j).slope_lim eps_lim a (hx j)).sub tendsto_const_nhds)

lemma B_lim {x} (hx : A.safe x) (a) :
    Tendsto (fun k => A.B (eps k) a x) atTop (𝓝 (A.B 0 a x)) :=
  (A.T_lim x).mul (A.b_lim hx a).neg

lemma S_lim {x} (hx : A.safe x) : Tendsto (fun k => A.S (eps k) x) atTop (𝓝 (A.S 0 x)) := by
  have he (j) : (A.p j).curv 0 x = 2 / (A.p j).radius x := by
    simp [Site.curv,Site.rho_zero]
  unfold S
  refine tendsto_finsetSum _ fun j _ => ?_
  rw [he]
  exact tendsto_const_nhds.mul ((A.p j).curv_lim eps_lim (hx j))

lemma H_lim {x} (hx : A.safe x) : Tendsto (fun k => A.H (eps k) x) atTop (𝓝 (A.H 0 x)) :=
  (tendsto_finsetSum _ fun a _ => (A.b_lim hx a).pow 2).add tendsto_const_nhds

lemma L_lim {x} (hx : A.safe x) : Tendsto (fun k => A.L (eps k) x) atTop (𝓝 (A.L 0 x)) :=
  (A.T_lim x).mul ((A.H_lim hx).sub (A.S_lim hx))

lemma T_meas (d : ℝ) : Measurable (A.T d) := by
  have he (p : Site N) (r) : Continuous (p.rho r) := by
    unfold Site.rho
    have := p.ct
    fun_prop
  unfold T F
  fun_prop

lemma b_meas (d a) : Measurable (A.b d a) := by
  have he (p : Site N) (r) : Measurable (p.slope r a) := by
    unfold Site.slope Site.proj Site.rho
    have h := p.ct
    have h' := p.cd.continuous
    fun_prop
  unfold b
  fun_prop

lemma B_meas (d a) : Measurable (A.B d a) :=
  (A.T_meas d).mul (A.b_meas d a).neg

lemma S_meas (d) : Measurable (A.S d) := by
  have h (j) := (A.p j).ct
  unfold S Site.curv Site.rho
  fun_prop

lemma H_meas (d) : Measurable (A.H d) := by
  have h (a) := A.b_meas d a
  exact Measurable.add (Finset.measurable_fun_sum _ fun a _ => (h a).pow_const 2) (A.S_meas _)

lemma L_meas (d) : Measurable (A.L d) :=
  (A.T_meas d).mul ((A.H_meas d).sub (A.S_meas d))

end System

end

/-! ### The transformed weak equation and its source -/

section

def cv (f : X N → ℝ) (u : X N → ℂ) := fun x => (f x : ℂ) * u x
def test (u : X N → ℂ) (f : X N → ℝ) := ∫ x, u x * (f x : ℂ)

def CC (f : X N → ℝ) := Continuous f ∧ HasCompactSupport f

variable {u v : X N → ℂ} {f g : X N → ℝ}

lemma CC.int (hf : CC f) (hu : MemLp u 2) : Integrable (fun x => u x * (f x : ℂ)) :=
  integrable_test hu hf.1 hf.2

lemma CC.add (hf : CC f) (hg : CC g) : CC (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

lemma CC.mul (hf : CC f) (hg : Continuous g) : CC (fun x => f x * g x) :=
  ⟨hf.1.mul hg,hf.2.mul_right⟩

lemma CC.smul (hf : CC f) (c : ℝ) : CC (fun x => c * f x) :=
  ⟨continuous_const.mul hf.1,hf.2.mul_left⟩

lemma CC.deriv (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (a) : CC (D a f) :=
  ⟨continuous_D hf a,supp_D hs a⟩

lemma CC.sum {I : Type} [Fintype I] {F : I → X N → ℝ} (h : ∀ i, CC (F i)) :
    CC (fun x => ∑ i, F i x) := by
  classical
  have he (S : Finset I) : CC (fun x => ∑ i ∈ S, F i x) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨continuous_const,by simp [HasCompactSupport,tsupport]⟩
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact he _

lemma test_cv (g) (u : X N → ℂ) (f) : test (cv g u) f = test u (fun x => f x * g x) := by
  unfold test cv
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [Complex.ofReal_mul]; ring)

lemma test_add_f (hu : MemLp u 2) (hf : CC f) (hg : CC g) :
    test u (fun x => f x + g x) = test u f + test u g := by
  simp only [test,Complex.ofReal_add,mul_add,integral_add (hf.int hu) (hg.int hu)]

lemma test_scale_f (c : ℝ) (u : X N → ℂ) (f) :
    test u (fun x => c * f x) = c * test u f := by
  unfold test
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [Complex.ofReal_mul]; ring)

lemma test_sum_f {I : Type} [Fintype I] {F : I → X N → ℝ} (hu : MemLp u 2)
    (h : ∀ i, CC (F i)) : test u (fun x => ∑ i, F i x) = ∑ i, test u (F i) := by
  simp only [test,Complex.ofReal_sum,Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ => (h i).int hu)

lemma test_add (hu : MemLp u 2) (hv : MemLp v 2) (hf : CC f) :
    test (u+v) f = test u f + test v f := by
  simp only [test,Pi.add_apply,add_mul,integral_add (hf.int hu) (hf.int hv)]

lemma test_scale (c : ℂ) (u : X N → ℂ) (f) :
    test (fun x => c * u x) f = c * test u f := by
  simp only [test,mul_assoc,integral_const_mul]

lemma test_sum {I : Type} [Fintype I] {V : I → X N → ℂ}
    (h : ∀ i, MemLp (V i) 2) (hf : CC f) :
    test (fun x => ∑ i, V i x) f = ∑ i, test (V i) f := by
  simp only [test,Finset.sum_mul]
  exact integral_finsetSum _ (fun i _ => hf.int (h i))

lemma mem_cv (hu : MemLp u 2) (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    MemLp (cv f u) 2 := by
  apply (hu.const_mul (C : ℂ)).mono
  · exact (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [cv,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((h x).trans (le_abs_self C)) (norm_nonneg _)

end

lemma weak_test_mul (u : Mode N) {f T : X N → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (ht : ContDiff ℝ 1 T) (a) :
    test (cv T u.val) (D a f) =
      -(test (cv T (u.grad a)) f + test (cv (D a T) u.val) f) := by
  have h : test u.val (D a (fun x => f x * T x)) =
      -test (u.grad a) (fun x => f x * T x) :=
    u.weak _ (hf.mul ht) hs.mul_right a
  have hc : CC f := ⟨hf.continuous,hs⟩
  rw [D_mul hf ht,test_add_f u.l2 ((CC.deriv hf hs a).mul ht.continuous)
    (hc.mul (continuous_D ht a))] at h
  rw [test_cv,test_cv,test_cv]
  exact eq_neg_of_add_eq_zero_left (by linear_combination (norm := abel) h)

lemma weak_lap_mul (u : Mode N) {r : X N → ℂ} (hr : WeakLap u.val r)
    (f : Trial N) {T : X N → ℝ} (ht : ContDiff ℝ 2 T) :
    test (cv T u.val) (lap f.f) =
      test (cv T r) f.f + test (cv (lap T) u.val) f.f +
        2 * ∑ a, test (cv (D a T) (u.grad a)) f.f := by
  have hc : CC f.f := ⟨f.cd.continuous,f.supp⟩
  have f1 : ContDiff ℝ 1 f.f := f.cd.of_le (by norm_num)
  have hL : Continuous (lap T) :=
    continuous_finsetSum _ fun a _ => continuous_D (cd_D ht a) a
  have h1 : CC (fun x => lap f.f x * T x) :=
    CC.mul ⟨ct_lap f,supp_lap f⟩ ht.continuous
  have h2 := hc.mul hL
  have h3 (a : Axis N) : CC (fun x => D a f.f x * D a T x) :=
    (CC.deriv f1 f.supp a).mul (cd_D ht a).continuous
  have e : test u.val (lap (fun x => f.f x * T x)) = test r (fun x => f.f x * T x) :=
    hr ⟨_, f.cd.mul ht, f.supp.mul_right⟩
  rw [show lap (fun x => f.f x * T x) = _ from funext (lap_mul f.cd ht),
    test_add_f u.l2 (h1.add h2) ((CC.sum h3).smul 2),test_add_f u.l2 h1 h2,
    test_scale_f,test_sum_f u.l2 h3] at e
  have ha (a : Axis N) := weak_test_mul u f1 f.supp (cd_D ht a) a
  have hb : ∑ a, test u.val (fun x => D a f.f x * D a T x) =
      -((∑ a, test (cv (D a T) (u.grad a)) f.f) + test (cv (lap T) u.val) f.f) := by
    have hh (a : Axis N) := hc.mul (continuous_D (cd_D ht a) a)
    rw [test_cv,show (fun x => f.f x * lap T x) =
        (fun x => ∑ a, f.f x * D a (D a T) x) from funext fun _ => Finset.mul_sum ..,
      test_sum_f u.l2 hh,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simpa only [test_cv] using ha a
  rw [hb,← test_cv,← test_cv,← test_cv] at e
  push_cast at e
  linear_combination e

section

lemma cv_lim {u : X N → ℂ} (hu : MemLp u 2) {f : X N → ℝ} (hf : CC f)
    {T : ℕ → X N → ℝ} {t : X N → ℝ} (hT : ∀ k, Measurable (T k))
    (ht : ∀ᵐ x, Tendsto (fun k => T k x) atTop (𝓝 (t x)))
    {b : X N → ℝ} (hb : MemLp (cv b u) 2)
    (h : ∀ k, ∀ᵐ x, |T k x| ≤ b x) :
    Tendsto (fun k => test (cv (T k) u) f) atTop (𝓝 (test (cv t u) f)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖cv b u x * (f x : ℂ)‖) ?_ (hf.int hb).norm ?_ ?_
  · intro k
    exact ((Complex.continuous_ofReal.measurable.comp (hT k)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp hf.1).aestronglyMeasurable
  · intro k
    filter_upwards [h k] with x hx
    simp only [cv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _)) (abs_nonneg _)
  · filter_upwards [ht] with x hx
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hx).mul
      tendsto_const_nhds).mul tendsto_const_nhds

namespace System
variable (A : System N)

variable {u : X N → ℂ} {f : X N → ℝ}

lemma T_test (hu : MemLp u 2) (hf : CC f) :
    Tendsto (fun k => test (cv (A.T (eps k)) u) f) atTop (𝓝 (test (cv (A.T 0) u) f)) :=
  cv_lim hu hf (fun _ => A.T_meas _) (ae_of_all _ A.T_lim)
    (b := fun _ => Real.exp A.r0) (hu.const_mul _)
    (fun k => ae_of_all _ (A.T_bound (eps_pos k).le (eps_le k)))

lemma B_test (hu : MemLp u 2) (hf : CC f) (a) :
    Tendsto (fun k => test (cv (A.B (eps k) a) u) f) atTop
      (𝓝 (test (cv (A.B 0 a) u) f)) :=
  cv_lim hu hf (fun _ => A.B_meas _ _) (A.safe_ae.mono fun _ hx => A.B_lim hx a)
    (b := fun _ => Real.exp A.r0 * (2 * A.r0)) (hu.const_mul _)
    (fun k => ae_of_all _ (A.B_bound (eps_pos k).le (eps_le k) a))

lemma L_major (v : Mode N) :
    MemLp (cv (fun x => Real.exp A.r0 * (A.r2 + A.major.potential x)) v.val) 2 := by
  have e (x) : cv (fun x => Real.exp A.r0 * (A.r2 + A.major.potential x)) v.val x =
      (Real.exp A.r0 : ℂ) * ((A.r2 : ℂ) * v.val x + (A.major.potential x : ℂ) * v.val x) := by
    simp [cv,add_mul,mul_assoc]
  simp only [show cv (fun x => Real.exp A.r0 * (A.r2 + A.major.potential x)) v.val = _
    from funext e]
  exact ((v.l2.const_mul _).add (A.major.acts v)).const_mul _

lemma L_test (v : Mode N) (hf : CC f) :
    Tendsto (fun k => test (cv (A.L (eps k)) v.val) f) atTop
      (𝓝 (test (cv (A.L 0) v.val) f)) :=
  cv_lim v.l2 hf (fun _ => A.L_meas _) (A.safe_ae.mono fun _ hx => A.L_lim hx)
    (A.L_major v) (fun k => A.safe_ae.mono fun _ => A.L_bound (eps_pos k) (eps_le k))

lemma T_mem (hu : MemLp u 2) : MemLp (cv (A.T 0) u) 2 :=
  mem_cv hu (A.T_meas _) _ (A.T_bound le_rfl zero_le_one)

lemma B_mem (hu : MemLp u 2) (a) : MemLp (cv (A.B 0 a) u) 2 :=
  mem_cv hu (A.B_meas _ _) _ (A.B_bound le_rfl zero_le_one a)

end System

end

section

namespace System
variable (A : System N)

def adjusted (u : Mode N) : Mode N where
  val := cv (A.T 0) u.val
  grad a := cv (A.T 0) (u.grad a) + cv (A.B 0 a) u.val
  l2 := A.T_mem u.l2
  dg a := (A.T_mem (u.dg a)).add (A.B_mem u.l2 a)
  weak f hf hs a := by
    have hc : CC f := ⟨hf.continuous,hs⟩
    change test (cv (A.T 0) u.val) (D a f) =
      -test (cv (A.T 0) (u.grad a) + cv (A.B 0 a) u.val) f
    rw [test_add (A.T_mem (u.dg a)) (A.B_mem u.l2 a) hc]
    apply tendsto_nhds_unique (A.T_test u.l2 (CC.deriv hf hs a))
    apply ((A.T_test (u.dg a) hc).add (A.B_test u.l2 hc a)).neg.congr
    intro k
    have h := weak_test_mul u hf hs ((A.T_cd (eps_pos k)).of_le (by norm_num)) a
    rw [A.D_T (eps_pos k)] at h
    exact h.symm

def source (E : ℝ) (u : Mode N) : X N → ℂ :=
  cv (fun x => A.H 0 x - 2 * E) (A.adjusted u).val +
    fun x => (2:ℂ) * ∑ a, cv (A.B 0 a) (u.grad a) x

lemma first_mem (E : ℝ) (u : Mode N) :
    MemLp (cv (fun x => A.H 0 x - 2 * E) (A.adjusted u).val) 2 := by
  apply mem_cv (A.adjusted u).l2 ((A.H_meas _).sub measurable_const) (A.r2 + |2 * E|)
  exact fun x => (abs_sub _ _).trans (add_le_add_left (A.H_bound 0 x) _)

lemma second_mem (u : Mode N) :
    MemLp (fun x => ∑ a, cv (A.B 0 a) (u.grad a) x) 2 :=
  memLp_finsetSum _ fun a _ => A.B_mem (u.dg a) a

lemma source_mem (E : ℝ) (u : Mode N) : MemLp (A.source E u) 2 :=
  (A.first_mem E u).add ((A.second_mem u).const_mul _)

/-- Cancellation of the original potential against the singular part
of the Laplacian of the cusp factor. -/
lemma cancellation (E : ℝ) (u : Mode N) :
    cv (A.T 0) (cv (shiftV A.potential E) u.val) + cv (A.L 0) u.val =
      cv (fun x => A.H 0 x - 2 * E) (A.adjusted u).val := by
  funext x
  simp only [cv,Pi.add_apply,adjusted,L,A.S_zero,shiftV]
  push_cast
  ring

lemma adjusted_lap (E : ℝ) (u : Mode N)
    (he : WeakLap u.val (cv (shiftV A.potential E) u.val)) :
    WeakLap (A.adjusted u).val (A.source E u) := by
  let r := cv (shiftV A.potential E) u.val
  have hr : MemLp r 2 := A.acts.shift E u
  have hL : MemLp (cv (A.L 0) u.val) 2 := by
    rw [← add_sub_cancel_left (cv (A.T 0) r) (cv (A.L 0) u.val)]
    unfold r
    rw [cancellation]
    exact (A.first_mem E u).sub (A.T_mem hr)
  intro f
  have hc : CC f.f := ⟨f.cd.continuous,f.supp⟩
  change test (cv (A.T 0) u.val) (lap f.f) = test (A.source E u) f.f
  unfold source
  rw [test_add (A.first_mem E u) ((A.second_mem u).const_mul _) hc,← A.cancellation E u,
    test_add (A.T_mem hr) hL hc,test_scale,test_sum (fun a => A.B_mem (u.dg a) a) hc]
  have hb := tendsto_finsetSum (Finset.univ : Finset (Axis N))
    (fun a _ => A.B_test (u.dg a) hc a)
  apply tendsto_nhds_unique (A.T_test u.l2 ⟨ct_lap f,supp_lap f⟩)
  apply (((A.T_test hr hc).add (A.L_test u hc)).add (hb.const_mul 2)).congr
  intro k
  have h := weak_lap_mul u he f (A.T_cd (eps_pos k))
  simp only [show lap (A.T (eps k)) = A.L (eps k) from funext (A.lap_T (eps_pos k)),
    A.D_T (eps_pos k)] at h
  exact h.symm

end System

end

section

def mass1 (u : Mode N) (x : X N) :=
  ‖u.val x‖^2 + ∑ a, ‖u.grad a x‖^2

lemma mass1_nn (u : Mode N) (x) : 0 ≤ mass1 u x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma mass1_int (u : Mode N) : Integrable (mass1 u) :=
  u.l2.norm.integrable_sq.add (integrable_finsetSum _ fun a _ => (u.dg a).norm.integrable_sq)

lemma mass1_val (u : Mode N) (x) : ‖u.val x‖ ≤ Real.sqrt (mass1 u x) := by
  rw [Real.le_sqrt (norm_nonneg _) (mass1_nn _ _)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma mass1_grad (u : Mode N) (a) (x) : ‖u.grad a x‖ ≤ Real.sqrt (mass1 u x) := by
  rw [Real.le_sqrt (norm_nonneg _) (mass1_nn _ _)]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (Finset.single_le_sum (f := fun i =>
    ‖u.grad i x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))

namespace System
variable (A : System N)

def Cg := Real.exp A.r0 * (1 + 2 * A.r0)
def Cr (E : ℝ) := (A.r2 + |2 * E|) + 2 * ∑ _ : Axis N, (Real.exp A.r0 * (2 * A.r0)) * A.Cg

lemma Cg_nn : 0 ≤ A.Cg := by
  have := A.r0_nn
  unfold Cg
  positivity

lemma Cr_nn (E : ℝ) : 0 ≤ A.Cr E := by
  have := A.r0_nn
  have := A.r2_nn
  have := A.Cg_nn
  unfold Cr
  positivity

lemma value_grad (u : Mode N) (a) (x) :
    u.grad a x = ((A.T 0 x : ℂ))⁻¹ *
      ((A.adjusted u).grad a x + (A.b 0 a x : ℂ) * (A.adjusted u).val x) := by
  have ht : (A.T 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A.T_pos _ _).ne'
  simp only [adjusted,cv,Pi.add_apply,B,Complex.ofReal_mul,Complex.ofReal_neg]
  field_simp
  ring

lemma grad_bound (u : Mode N) (a) (x) :
    ‖u.grad a x‖ ≤ A.Cg * Real.sqrt (mass1 (A.adjusted u) x) := by
  rw [A.value_grad u a x,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,← abs_inv,
    Cg,mul_assoc]
  refine mul_le_mul (A.T_inv x) ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add (mass1_grad _ a x) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (A.b_bound _ _ _) (mass1_val _ _) (norm_nonneg _) (by
    have := A.r0_nn
    positivity)

lemma source_bound (E : ℝ) (u : Mode N) (x) :
    ‖A.source E u x‖ ≤ A.Cr E * Real.sqrt (mass1 (A.adjusted u) x) := by
  have h0 := A.r0_nn
  have h2 := A.r2_nn
  rw [source,Pi.add_apply,Cr,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [cv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add_left (A.H_bound 0 x) _))
      (mass1_val _ _) (norm_nonneg _) (by positivity)
  rw [norm_mul,Complex.norm_ofNat,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [cv,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul (A.B_bound le_rfl zero_le_one _ _) (A.grad_bound _ _ _) (norm_nonneg _)
    (by positivity)

end System

end

/-! ### An integrated Bochner inequality -/

section

open OverchargedVirial Convolution

lemma weak_div (u : Mode N) {r : X N → ℂ} (h : WeakLap u.val r) (f : Trial N) :
    ∑ a, test (u.grad a) (D a f.f) = -test r f.f := by
  have h1 : test u.val (lap f.f) = test r f.f := h f
  unfold lap at h1
  have hc (a) := CC.deriv (cd_D f.cd a) (supp_D f.supp a) a
  rw [test_sum_f u.l2 hc] at h1
  rw [← h1,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold test
  rw [u.weak (D a f.f) (cd_D f.cd a) (supp_D f.supp a) a,neg_neg]

lemma smooth_C2 {u : X N → ℂ} (h : MemLp u 2) (k : ℕ) :
    ContDiff ℝ 2 (smoothed k u) := by
  let b : ContDiffBump (0 : X N) :=
    ⟨eps k / 2, eps k, by have := eps_pos k; linarith, by have := eps_pos k; linarith⟩
  let L := ContinuousLinearMap.lsmul ℝ (E := ℂ) ℝ
  have he : smoothed k u = (b.normed volume ⋆[L, volume] u) := by
    funext x
    unfold smoothed conv convolution
    exact integral_congr_ae (ae_of_all _ fun y => Complex.real_smul.symm)
  rw [he]
  exact HasCompactSupport.contDiff_convolution_left L (n := 2)
    b.hasCompactSupport_normed b.contDiff_normed (h.locallyIntegrable (by norm_num))

lemma moll_lap (u : Mode N) {r : X N → ℂ} (h : WeakLap u.val r)
    (k : ℕ) (x : X N) :
    ∑ a, D a (smoothed k (u.grad a)) x = smoothed k r x := by
  let δ := eps k
  have hd : 0 < δ := eps_pos k
  let b : ContDiffBump (0 : X N) := ⟨δ/2,δ,by linarith,by linarith⟩
  let φ : X N → ℝ := fun z => moll δ hd (x-z)
  have hcd : ContDiff ℝ 2 (moll (N := N) δ hd) := b.contDiff_normed
  have hs : HasCompactSupport (moll (N := N) δ hd) := b.hasCompactSupport_normed
  have ht : HasCompactSupport φ := hs.comp_homeomorph (Homeomorph.subLeft x)
  have hφ : ContDiff ℝ 2 φ := hcd.comp (contDiff_const.sub contDiff_id)
  let f : Trial N := ⟨φ,hφ,ht⟩
  have hh (a z) : D a φ z = - D a (moll δ hd) (x-z) := by
    have hsub : HasFDerivAt (fun w : X N => x - w) (-ContinuousLinearMap.id ℝ (X N)) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
    have he := (hcd.differentiable (by norm_num) (x-z)).hasFDerivAt.comp z hsub
    change fderiv ℝ (moll δ hd ∘ fun w => x-w) z (unitVec a) = _
    rw [he.fderiv]
    simp [D]
  have ea (a) :
      test (u.grad a) (D a f.f) = -D a (smoothed k (u.grad a)) x := by
    change (∫ z, u.grad a z * ((D a φ z : ℝ) : ℂ)) =
      -fderiv ℝ (conv δ hd (u.grad a)) x (unitVec a)
    rw [(conv_contDiff_and_fderiv δ hd (u.dg a)).2,← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [hh]; simp [D,mul_comm])
  have er : test r f.f = smoothed k r x := by
    change (∫ z, r z * (moll δ hd (x-z) : ℂ)) = conv δ hd r x
    rw [conv_eq_swap]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have e := weak_div u h f
  simpa only [ea,Finset.sum_neg_distrib,er,neg_inj] using e

end

section

open scoped RealInnerProductSpace

def lapC (u : X N → ℂ) (x : X N) := ∑ a, D a (D a u) x
def divergence (F : Axis N → X N → ℝ) (x) := ∑ a, D a (F a) x

lemma div_zero {F : Axis N → X N → ℝ}
    (hf : ∀ a, ContDiff ℝ 1 (F a) ∧ HasCompactSupport (F a)) :
    Integrable (divergence F) ∧ (∫ x, divergence F x) = 0 := by
  have he (a) (_ : a ∈ Finset.univ) : Integrable (D a (F a)) :=
    (continuous_D (hf a).1 a).integrable_of_hasCompactSupport (supp_D (hf a).2 a)
  refine ⟨integrable_finsetSum _ he,?_⟩
  unfold divergence
  rw [integral_finsetSum _ he]
  exact Finset.sum_eq_zero fun a _ => integral_D (hf a).1 (hf a).2 a

def qScalar (w : X N → ℝ) (u : X N → ℂ) (x : X N) :=
  lap w x * ‖u x‖^2 - 2 * w x * ⟪u x,lapC u x⟫

def flux (w : X N → ℝ) (u : X N → ℂ) (a : Axis N) (x : X N) :=
  D a w x * ‖u x‖^2 - 2 * w x * ⟪u x,D a u x⟫

variable (w : Trial N) {u : X N → ℂ} (hu : ContDiff ℝ 2 u)
include hu

lemma flux_cd (a : Axis N) : ContDiff ℝ 1 (flux w.f u a) ∧
    HasCompactSupport (flux w.f u a) := by
  have h : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have t : ContDiff ℝ 1 w.f := w.cd.of_le (by norm_num)
  refine ⟨((cd_D w.cd a).mul (h.norm_sq ℝ)).sub
    ((contDiff_const.mul t).mul (h.inner ℝ (cd_D hu a))),?_⟩
  exact (supp_D w.supp a).mul_right.sub w.supp.mul_left.mul_right

lemma flux_D (a : Axis N) (x) :
    D a (flux w.f u a) x =
    D a (D a w.f) x * ‖u x‖^2 - 2 * w.f x *
      (‖D a u x‖^2 + ⟪u x,D a (D a u) x⟫) := by
  have t : ContDiff ℝ 1 w.f := w.cd.of_le (by norm_num)
  have h := line (hu.of_le (by norm_num)) a x
  have e := ((line (cd_D w.cd a) a x).fun_mul h.norm_sq).sub
    (((line t a x).const_mul 2).fun_mul (h.inner ℝ (line (cd_D hu a) a x)))
  simp only [zero_smul,add_zero,real_inner_self_eq_norm_sq] at e
  apply D_eq (flux_cd w hu a).1
  convert e using 1 <;> try rfl
  ring

lemma scalar_estimate (hn : ∀ x, 0 ≤ w.f x) :
    Integrable (qScalar w.f u) ∧ 0 ≤ ∫ x, qScalar w.f u x := by
  have h1 : Continuous (lapC u) :=
    continuous_finsetSum _ fun a _ => continuous_D (cd_D hu a) a
  have hh : Continuous (qScalar w.f u) :=
    ((ct_lap w).mul (hu.continuous.norm.pow 2)).sub
      ((continuous_const.mul w.cd.continuous).mul (hu.continuous.inner h1))
  have hs : HasCompactSupport (qScalar w.f u) :=
    (supp_lap w).mul_right.sub w.supp.mul_left.mul_right
  have hi := hh.integrable_of_hasCompactSupport hs (μ := volume)
  obtain ⟨hd,he⟩ := div_zero (flux_cd w hu)
  refine ⟨hi,he ▸ integral_mono hd hi ?_⟩
  intro x
  simp only [divergence,flux_D w hu,qScalar,lap,lapC,inner_sum,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ => by
    nlinarith [mul_nonneg (hn x) (sq_nonneg ‖D a u x‖)]

end

section

open scoped RealInnerProductSpace
structure RegularEq (u : X N → ℂ) (g : Axis N → X N → ℂ) (r : X N → ℂ) : Prop where
  cu : ContDiff ℝ 2 u
  cg : ∀ a, ContDiff ℝ 2 (g a)
  cr : ContDiff ℝ 1 r
  grad : ∀ a, D a u = g a
  eqn : ∀ x, ∑ a, D a (g a) x = r x

lemma regular_eq (u : Mode N) {r : X N → ℂ} (hr : MemLp r 2) (he : WeakLap u.val r)
    (k : ℕ) : RegularEq (smoothed k u.val) (fun a => smoothed k (u.grad a)) (smoothed k r) :=
  ⟨smooth_C2 u.l2 k,fun a => smooth_C2 (u.dg a) k,cd_smooth hr k,
    fun a => u.weak.grad_smooth u.l2 a k,moll_lap u he k⟩

def fluxR (w : X N → ℝ) (g : Axis N → X N → ℂ) (r : X N → ℂ) (a : Axis N) (x : X N) :=
  2 * w x * ⟪r x,g a x⟫

variable (w : Trial N) {u : X N → ℂ} {g : Axis N → X N → ℂ} {r : X N → ℂ}
    (he : RegularEq u g r)
include he

lemma fluxR_cd (a) :
    ContDiff ℝ 1 (fluxR w.f g r a) ∧ HasCompactSupport (fluxR w.f g r a) := by
  have hw : ContDiff ℝ 1 w.f := w.cd.of_le (by norm_num)
  exact ⟨(contDiff_const.mul hw).mul (he.cr.inner ℝ ((he.cg a).of_le (by norm_num))),
    w.supp.mul_left.mul_right⟩

lemma fluxR_D (a) (x) :
    D a (fluxR w.f g r a) x =
    2 * D a w.f x * ⟪r x,g a x⟫ + 2 * w.f x * (⟪r x,D a (g a) x⟫ + ⟪D a r x,g a x⟫) := by
  have hw : ContDiff ℝ 1 w.f := w.cd.of_le (by norm_num)
  apply D_eq (fluxR_cd w he a).1
  simpa only [fluxR,zero_smul,add_zero] using! ((line hw a x).const_mul 2).fun_mul
    ((line he.cr a x).inner ℝ (line ((he.cg a).of_le (by norm_num)) a x))

lemma eqn_lap (x) : lapC u x = r x := by
  simp only [lapC,he.grad,he.eqn x]

lemma eqn_diff (a) (x) : lapC (g a) x = D a r x := by
  have hh (b) : D b (g a) = D a (g b) := by
    rw [← he.grad,← he.grad]
    exact funext fun y => D_comm (he.cu.of_le (by norm_num)) (cd_D he.cu) b a y
  have hb (b) : D b (D b (g a)) x = D a (D b (g b)) x := by
    rw [hh]
    exact D_comm ((he.cg b).of_le (by norm_num)) (cd_D (he.cg b)) b a x
  simp only [lapC,hb]
  symm
  apply D_eq he.cr
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Axis N)))
    (fun b _ => line (cd_D (he.cg b) b) a x)
  simpa only [he.eqn] using h

lemma fluxR_div (x) :
    divergence (fluxR w.f g r) x =
      2 * (∑ a, D a w.f x * ⟪r x,g a x⟫) +
        2 * w.f x * (‖r x‖^2 + ∑ a, ⟪g a x,D a r x⟫) := by
  have h : (∑ a, ⟪r x,D a (g a) x⟫) = ‖r x‖^2 := by
    rw [← inner_sum,he.eqn,real_inner_self_eq_norm_sq]
  simp only [divergence,fluxR_D w he,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [mul_assoc,← Finset.mul_sum,h,real_inner_comm (D _ r x)]

end

section

open scoped RealInnerProductSpace

def square1 (y : Wave N) := ‖y.1‖^2 + ∑ a, ‖y.2.1 a‖^2

def result (w : X N → ℝ) (x : X N) (y : Wave N) :=
  lap w x * square1 y + 2 * (∑ a, D a w x * ⟪y.2.2,y.2.1 a⟫) +
  2 * w x * (‖y.2.2‖^2 - ⟪y.1,y.2.2⟫)

lemma result_decomp (w : Trial N) {u : X N → ℂ} {g : Axis N → X N → ℂ} {r : X N → ℂ}
    (he : RegularEq u g r) (x) :
    result w.f x (triple u g r x) = qScalar w.f u x +
      (∑ a, qScalar w.f (g a) x) + divergence (fluxR w.f g r) x := by
  simp only [result,square1,triple,qScalar,fluxR_div w he,eqn_lap he,eqn_diff he,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

lemma result_smooth (w : Trial N) (hw : ∀ x, 0 ≤ w.f x)
    {u : X N → ℂ} {g : Axis N → X N → ℂ} {r : X N → ℂ}
    (he : RegularEq u g r) :
    0 ≤ ∫ x, result w.f x (triple u g r x) := by
  have h1 := scalar_estimate w he.cu hw
  have h2 (a : Axis N) (_ : a ∈ Finset.univ) := (scalar_estimate w (he.cg a) hw).1
  have h3 := div_zero (fluxR_cd w he)
  have hi : Integrable (fun x => qScalar w.f u x + ∑ a, qScalar w.f (g a) x) :=
    h1.1.add (integrable_finsetSum _ h2)
  simp only [result_decomp w he]
  rw [integral_add hi h3.1,integral_add h1.1 (integrable_finsetSum _ h2),
    integral_finsetSum _ h2,h3.2,add_zero]
  exact add_nonneg h1.2 (Finset.sum_nonneg fun a _ => (scalar_estimate w (he.cg a) hw).2)

lemma result_hom (w : X N → ℝ) (x) (r : ℝ) (y : Wave N) :
    result w x (r • y) = r^2 * result w x y := by
  simp only [result,square1,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]
  have eq (a : Axis N) : D a w x * (r * (r * ⟪y.2.2,y.2.1 a⟫)) =
      r ^ 2 * (D a w x * ⟪y.2.2,y.2.1 a⟫) := by ring
  simp only [eq,← Finset.mul_sum]
  ring

lemma result_cont (w : Trial N) : Continuous (Function.uncurry (result w.f)) := by
  have h1 := ct_lap w
  have h2 := w.cd.continuous
  have h3 (a) := continuous_D (w.cd.of_le (by norm_num)) a
  unfold Function.uncurry result square1
  fun_prop

lemma result_support (w : Trial N) (x) (hx : x ∉ tsupport w.f) (y : Wave N) :
    result w.f x y = 0 := by
  have he := image_eq_zero_of_notMem_tsupport hx
  have hd (a : Axis N) : D a w.f x = 0 := by
    simp [D,fderiv_of_notMem_tsupport ℝ hx]
  have hdd (a : Axis N) : D a (D a w.f) x = 0 := by
    have hs : x ∉ tsupport (D a w.f) := fun hx' =>
      hx (tsupport_fderiv_apply_subset ℝ (unitVec a) hx')
    rw [D, fderiv_of_notMem_tsupport ℝ hs]
    rfl
  have hl : lap w.f x = 0 := Finset.sum_eq_zero fun a _ => hdd a
  simp [result,he,hd,hl]

/-- Weighted integrated Bochner inequality for a weak solution.
Only the values of the function, its gradient and its Laplacian
enter this version. No Hessian is needed in the limit. -/
lemma result_test (u : Mode N) {r : X N → ℂ} (hr : MemLp r 2) (he : WeakLap u.val r)
    (w : Trial N) (hw : ∀ x, 0 ≤ w.f x) :
    Integrable (fun x => result w.f x (triple u.val u.grad r x)) ∧
    0 ≤ ∫ x, result w.f x (triple u.val u.grad r x) :=
  graph_limit _ (result_cont w) (result_hom w.f)
    (tsupport w.f) w.supp (result_support w) _
    (triple_meas u.l2 u.dg hr) (int_sqSum u.l2 u.dg hr)
    _ (regular_cont u.l2 u.dg hr) (regular_error u.l2 u.dg hr)
    (regular_limit u.l2 u.dg hr)
    (fun k => result_smooth w hw (regular_eq u hr he k))

end

/-! ### Noncompact test weights -/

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
  simpa using eps_lim.smul (tendsto_const_nhds (x := x))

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
  simpa [Function.comp_def] using eps_lim.mul k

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

lemma cut_c2 (n : ℕ) : ContDiff ℝ 2 (cut (N := N) n) :=
  (bumpBase N).contDiff.comp (contDiff_id.const_smul (eps n))

def bumpTrial (N) : Trial N :=
  ⟨fun x => bumpBase N x, (bumpBase N).contDiff,(bumpBase N).hasCompactSupport⟩

lemma cut_lap (n : ℕ) (x : X N) :
    lap (cut n) x = eps n ^ 2 * lap (bumpTrial N).f (eps n • x) := by
  have h (a : Axis N) : D a (cut n) = fun y =>
      eps n * D a (bumpTrial N).f (eps n • y) := funext fun y => cut_D _ _ _
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc := cd_D (bumpTrial N).cd a
  have hc' : ContDiff ℝ 1 (fun y : X N => D a (bumpTrial N).f (eps n • y)) :=
    hc.comp (contDiff_id.const_smul (eps n))
  rw [h, D_scale _ hc']
  change eps n * fderiv ℝ (fun y => D a (bumpTrial N).f (eps n • y)) x (unitVec a) = _
  rw [fderiv_comp_smul (f := D a (bumpTrial N).f), smul_apply,smul_eq_mul]
  unfold D
  ring

lemma cut_lap_lim (x : X N) :
    Tendsto (fun n => lap (cut n) x) atTop (𝓝 0) := by
  simp only [cut_lap]
  have k := (ct_lap (bumpTrial N)).continuousAt.tendsto.comp (eps_smul x)
  simpa [Function.comp_def] using (eps_lim.pow 2).mul k

lemma cut_lap_bound (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x : X N), |lap (cut n) x| ≤ C := by
  obtain ⟨C,hC⟩ := (supp_lap (bumpTrial N)).exists_bound_of_continuous (ct_lap (bumpTrial N))
  refine ⟨max C 0,le_max_right _ _,fun n x => ?_⟩
  rw [cut_lap,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (eps_pos n).le (eps_le n)))
  rw [← Real.norm_eq_abs]
  exact (hC _).trans (le_max_left _ _)

section

open scoped RealInnerProductSpace

def price (N : ℕ) (B P Q : ℝ) :=
  2 * (Fintype.card (Axis N) : ℝ) * P * B + 2 * Q * (B^2+B)

lemma abs_sum_bound {f : Axis N → ℝ} {M : ℝ} (h : ∀ a, |f a| ≤ M) :
    |∑ a, f a| ≤ (Fintype.card (Axis N) : ℝ) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_card_nsmul Finset.univ (fun a => |f a|) M (fun a _ => h a))

lemma result_error (u : Mode N) {r : X N → ℂ} {B : ℝ} (b : 0 ≤ B)
    (hr : ∀ x, ‖r x‖ ≤ B * Real.sqrt (mass1 u x))
    (x : X N) (w : X N → ℝ) {P Q : ℝ} (hp : ∀ a, |D a w x| ≤ P) (hq : |w x| ≤ Q) :
    |result w x (triple u.val u.grad r x) - lap w x * mass1 u x| ≤
      price N B P Q * mass1 u x := by
  have hm := mass1_nn u x
  have hx := hr x
  have e1 (v : ℂ) (hv : ‖v‖ ≤ Real.sqrt (mass1 u x)) :
      |⟪r x,v⟫| ≤ B * mass1 u x := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := mul_le_mul hx hv (norm_nonneg _) (by positivity)
    rwa [mul_assoc,← sq,Real.sq_sqrt hm] at h
  have e2 : |‖r x‖^2 - ⟪u.val x,r x⟫| ≤ (B^2+B) * mass1 u x := by
    rw [add_mul, real_inner_comm]
    apply (abs_sub _ _).trans (add_le_add _ (e1 _ (mass1_val u x)))
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [mul_pow,Real.sq_sqrt hm] at h
  have e3 : |∑ a, D a w x * ⟪r x,u.grad a x⟫| ≤
      (Fintype.card (Axis N) : ℝ) * (P * (B * mass1 u x)) := by
    apply abs_sum_bound
    intro a
    rw [abs_mul]
    exact mul_le_mul (hp a) (e1 _ (mass1_grad u a x)) (abs_nonneg _) ((abs_nonneg _).trans (hp a))
  change |lap w x * mass1 u x + 2 * (∑ a, D a w x * ⟪r x,u.grad a x⟫) +
      2 * w x * (‖r x‖ ^ 2 - ⟪u.val x,r x⟫) - lap w x * mass1 u x| ≤ _
  rw [add_assoc,add_sub_cancel_left]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left e3 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2))
      e2 (abs_nonneg _) (by have := (abs_nonneg _).trans hq; positivity))).trans ?_
  unfold price
  exact le_of_eq (by ring)

end

section

structure Bounds (w : X N → ℝ) (Q P L : ℝ) : Prop where
  val : ∀ x, |w x| ≤ Q
  diff : ∀ a x, |D a w x| ≤ P
  lapl : ∀ x, |lap w x| ≤ L

def trunc {w : X N → ℝ} (hc : ContDiff ℝ 2 w) (k : ℕ) : Trial N :=
  ⟨fun x => w x * cut k x, hc.mul (cut_c2 k),(cut_compact k).mul_left⟩

variable {w : X N → ℝ} (hc : ContDiff ℝ 2 w)
include hc

lemma trunc_D (n : ℕ) (a : Axis N) (x) :
    D a (trunc hc n).f x = D a w x * cut n x + w x * D a (cut n) x := by
  exact congrFun (D_mul (hc.of_le (by norm_num)) (cut_c1 n) a) x

lemma trunc_bounds {Q P L : ℝ} (hb : Bounds w Q P L) :
    ∃ Q' P' L', ∀ n, Bounds (trunc hc n).f Q' P' L' := by
  obtain ⟨U,hU,hu⟩ := cut_D_bound N
  obtain ⟨V,hV,hv⟩ := cut_lap_bound N
  have ht (n : ℕ) (x : X N) : |cut n x| ≤ 1 := by
    rw [abs_of_nonneg (cut_nn _ _)]
    exact cut_le _ _
  refine ⟨Q, P + Q * U,L + Q * V + 2 * (Fintype.card (Axis N) * (P * U)),fun n => ⟨?_,?_,?_⟩⟩
  · intro x
    change |w x * cut n x| ≤ Q
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht n x)).trans (hb.val x)
  · intro a x
    rw [trunc_D]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ht n x)).trans (hb.diff a x)
    · rw [abs_mul]
      exact mul_le_mul (hb.val x) (hu n x a) (abs_nonneg _) ((abs_nonneg _).trans (hb.val x))
  · intro x
    change |lap (fun z => w z * cut n z) x| ≤ _
    rw [lap_mul hc (cut_c2 n)]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ht n x)).trans (hb.lapl x)
    · rw [abs_mul]
      exact mul_le_mul (hb.val x) (hv n x) (abs_nonneg _) ((abs_nonneg _).trans (hb.val x))
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply abs_sum_bound
      intro a
      rw [abs_mul]
      exact mul_le_mul (hb.diff a x) (hu n x a) (abs_nonneg _) ((abs_nonneg _).trans (hb.diff a x))

lemma trunc_lim (x) : Tendsto (fun n => (trunc hc n).f x) atTop (𝓝 (w x)) := by
  simpa [trunc] using (cut_lim x).const_mul (w x)

lemma trunc_D_lim (a) (x) :
    Tendsto (fun n => D a (trunc hc n).f x) atTop (𝓝 (D a w x)) := by
  simp only [trunc_D]
  simpa using ((cut_lim x).const_mul (D a w x)).add ((cut_D_lim x a).const_mul (w x))

lemma trunc_lap_lim (x) :
    Tendsto (fun n => lap (trunc hc n).f x) atTop (𝓝 (lap w x)) := by
  change Tendsto (fun n => lap (fun z => w z * cut n z) x) _ _
  simp only [lap_mul hc (cut_c2 _)]
  have h : Tendsto (fun n => ∑ a, D a w x * D a (cut n) x) atTop (𝓝 (∑ _ : Axis N, (0:ℝ))) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    simpa using (cut_D_lim x a).const_mul (D a w x)
  simpa using (((cut_lim x).const_mul (lap w x)).add
    ((cut_lap_lim x).const_mul (w x))).add (h.const_mul 2)

end

section

open scoped RealInnerProductSpace

variable {w : X N → ℝ}

lemma truncated_result (hc : ContDiff ℝ 2 w) (x) (y : Wave N) :
    Tendsto (fun n => result (trunc hc n).f x y) atTop (𝓝 (result w x y)) := by
  unfold result
  refine ((Tendsto.mul (trunc_lap_lim hc x) tendsto_const_nhds).add
    (Tendsto.const_mul _ (tendsto_finsetSum _ ?_))).add
    ((Tendsto.const_mul _ (trunc_lim hc x)).mul tendsto_const_nhds)
  intro a _
  exact (trunc_D_lim hc a x).mul tendsto_const_nhds

lemma result_abs (u : Mode N) {r : X N → ℂ} {B : ℝ} (b : 0 ≤ B)
    (hs : ∀ x, ‖r x‖ ≤ B * Real.sqrt (mass1 u x))
    {Q P L : ℝ} (hb : Bounds w Q P L) (x) :
    ‖result w x (triple u.val u.grad r x)‖ ≤ (price N B P Q + L) * mass1 u x := by
  have h := result_error u b hs x w (fun a => hb.diff a x) (hb.val x)
  rw [add_mul]
  apply (norm_le_norm_sub_add _ (lap w x * mass1 u x)).trans
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mass1_nn u x)]
  exact add_le_add h (mul_le_mul_of_nonneg_right (hb.lapl x) (mass1_nn _ _))

lemma continuous_pair_meas {q : X N → Wave N → ℝ} (ct : Continuous (Function.uncurry q))
    (v : X N → Wave N) (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (fun x => q x (v x)) volume :=
  ct.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hv)

/-- The same integrated estimate permits noncompact weights. -/
lemma result_general (u : Mode N) {r : X N → ℂ} (hr : MemLp r 2) (he : WeakLap u.val r)
    {B : ℝ} (b : 0 ≤ B) (hs : ∀ x, ‖r x‖ ≤ B * Real.sqrt (mass1 u x))
    (hc : ContDiff ℝ 2 w) (hw : ∀ x, 0 ≤ w x) {Q P L : ℝ} (hb : Bounds w Q P L) :
    Integrable (fun x => result w x (triple u.val u.grad r x)) ∧
    0 ≤ ∫ x, result w x (triple u.val u.grad r x) := by
  have ct : Continuous (Function.uncurry (result w)) := by
    have h1 : Continuous (lap w) :=
      continuous_finsetSum _ fun a _ => continuous_D (cd_D hc a) a
    have h2 := hc.continuous
    have h3 (a) := continuous_D (hc.of_le (by norm_num)) a
    unfold Function.uncurry result square1
    fun_prop
  have hqm : AEStronglyMeasurable
      (fun x => result w x (triple u.val u.grad r x)) volume :=
    continuous_pair_meas ct _ (triple_meas u.l2 u.dg hr)
  refine ⟨((mass1_int u).const_mul (price N B P Q + L)).mono' hqm
    (ae_of_all _ (result_abs u b hs hb)),?_⟩
  obtain ⟨A,D,H,hb'⟩ := trunc_bounds hc hb
  have h (n : ℕ) := result_test u hr he (trunc hc n) (fun x => mul_nonneg (hw x) (cut_nn n x))
  have t : Tendsto (fun n => ∫ x, result (trunc hc n).f x (triple u.val u.grad r x)) atTop
      (𝓝 (∫ x, result w x (triple u.val u.grad r x))) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (h n).1.aestronglyMeasurable)
      ((mass1_int u).const_mul (price N B D A + H))
      (fun n => ae_of_all _ (result_abs u b hs (hb' n)))
      (ae_of_all _ fun x => truncated_result hc x _)
  exact ge_of_tendsto t (Eventually.of_forall fun n => (h n).2)

end

/-! ### The radial weight and its Laplacian -/

section

namespace Site
variable (p : Site N) {d : ℝ}

def scale (d : ℝ) (x : X N) := (Real.sqrt (p.rho d x))⁻¹

/-- A regularized Newton potential with a second term to absorb the drift. -/
def weight (d : ℝ) (x : X N) := p.scale d x ^ 2 + p.scale d x

lemma scale_pos (hd : 0 < d) (x) : 0 < p.scale d x :=
  inv_pos.mpr (Real.sqrt_pos.2 (p.rho_pos hd x))

lemma scale_sq (hd : 0 < d) (x) : p.scale d x ^ 2 * p.rho d x = 1 := by
  rw [scale,inv_pow,Real.sq_sqrt (p.rho_pos hd x).le,inv_mul_cancel₀ (p.rho_pos hd x).ne']

lemma scale_four (hd : 0 < d) (x) :
    p.scale d x ^ 4 * (p.radius x ^ 2 + d ^ 2) = 1 := by
  rw [← p.rho_sq, show 4 = 2*2 from rfl, pow_mul, ← mul_pow,p.scale_sq hd,one_pow]

lemma scale_cd (hd : 0 < d) : ContDiff ℝ 2 (p.scale d) :=
  ((p.rho_smooth hd).sqrt (fun x => (p.rho_pos hd x).ne')).inv
    (fun x => (Real.sqrt_pos.mpr (p.rho_pos hd x)).ne')

lemma weight_cd (hd : 0 < d) : ContDiff ℝ 2 (p.weight d) :=
  ((p.scale_cd hd).pow 2).add (p.scale_cd hd)

lemma scale_deriv (hd : 0 < d) (a : Axis N) (x) :
    HasDerivAt (fun t : ℝ => p.scale d (x+t • unitVec a))
      (-(p.scale d x ^ 5) / 2 * p.proj a x) 0 := by
  have hp := p.rho_pos hd x
  have hq := Real.sqrt_pos.mpr hp
  have h := ((p.rho_deriv hd a x).sqrt (by simpa using hp.ne')).fun_inv (by simpa using hq.ne')
  simp only [zero_smul,add_zero] at h
  unfold scale
  convert h using 1 <;> try rfl
  set b := Real.sqrt (p.rho d x)
  have he : b ^ 2 = p.rho d x := Real.sq_sqrt hp.le
  rw [← he]
  field_simp

lemma D_weight (hd : 0 < d) (a : Axis N) :
    D a (p.weight d) = fun x =>
      (-(p.scale d x ^ 6) - p.scale d x ^ 5 / 2) * p.proj a x := by
  funext x
  apply D_eq ((p.weight_cd hd).of_le (by norm_num))
  have h := p.scale_deriv hd a x
  have hh := (h.fun_pow 2).fun_add h
  simp only [zero_smul,add_zero] at hh
  convert hh using 1 <;> try rfl
  norm_num
  ring

lemma DD_weight (hd : 0 < d) (a : Axis N) (x) :
    D a (D a (p.weight d)) x =
    (3 * p.scale d x ^ 10 + 5 * p.scale d x ^ 9 / 4) * p.proj a x ^ 2 +
      (-(p.scale d x ^ 6) - p.scale d x ^ 5 / 2) * p.coeff a.1 ^ 2 := by
  apply D_eq (cd_D (p.weight_cd hd) a)
  rw [p.D_weight hd]
  have h := p.scale_deriv hd a x
  have hh := (((h.fun_pow 6).fun_neg).fun_sub ((h.fun_pow 5).div_const 2)).fun_mul (p.proj_deriv a x)
  simp only [zero_smul,add_zero] at hh
  convert hh using 1 <;> try rfl
  norm_num
  ring

end Site

end

def W0 (a : ℝ) := a^2 + a
def W1 (a : ℝ) := a^4 + a^3/2
def W2 (d a : ℝ) := 3*d^2*a^10 + a^5/4 + 5*d^2*a^9/4

lemma power_four {a : ℝ} (h : 0 ≤ a) (n : ℕ) (hn : n ≤ 4) : a ^ n ≤ 1 + a^4 := by
  rcases le_total a 1 with ha|ha
  · exact (pow_le_one₀ h ha).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ ha hn).trans (le_add_of_nonneg_left zero_le_one)

lemma absorb_fifth {C a : ℝ} (h : 0 ≤ C) (ha : 0 ≤ a) :
    C * a^4 ≤ a^5/4 + C * (4*C)^4 := by
  rcases le_total a (4*C) with l|l
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha l 4) h)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right l (pow_nonneg ha 4)]

def rate (N : ℕ) (B : ℝ) := price N B 2 2
def cost (N : ℕ) (B : ℝ) := rate N B + rate N B * (4 * rate N B)^4

lemma cost_nn (N : ℕ) {B : ℝ} (h : 0 ≤ B) : 0 ≤ cost N B := by
  unfold cost rate price
  positivity

lemma price_absorb {B a : ℝ} (h : 0 ≤ B) (ha : 0 ≤ a) (N : ℕ) (d : ℝ) :
    price N B (W1 a) (W0 a) - W2 d a ≤ cost N B - 3*d^2*a^10 := by
  have g : W1 a ≤ 2 * (1 + a^4) := by
    unfold W1
    linarith only [power_four ha 3 (by norm_num),pow_nonneg ha 4]
  have f : W0 a ≤ 2 * (1 + a^4) := by
    unfold W0
    linarith only [power_four ha 2 (by norm_num),power_four ha 1 (by norm_num)]
  have e : price N B (W1 a) (W0 a) ≤ rate N B * (1+a^4) := by
    unfold rate price
    calc
      _ ≤ 2 * (Fintype.card (Axis N) : ℝ) * (2 * (1 + a^4)) * B +
          2 * (2 * (1 + a^4)) * (B^2+B) := by gcongr
      _ = _ := by ring
  have r : 0 ≤ rate N B := by unfold rate price; positivity
  unfold cost W2
  linarith only [e,absorb_fifth r ha,show 0 ≤ 5*d^2*a^9/4 from by positivity]

section

namespace Site
variable (p : Site N) {d : ℝ}

lemma weight_lap (hd : 0 < d) (x) :
    lap (p.weight d) x = -(p.mult * W2 d (p.scale d x)) := by
  simp only [lap,p.DD_weight hd,Finset.sum_add_distrib,← Finset.mul_sum,p.proj_axes,p.coeff_axes,W2]
  linear_combination p.mult * (3 * p.scale d x ^ 6 + 5 * p.scale d x ^ 5 / 4) * p.scale_four hd x

lemma weight_nn (hd : 0 < d) (x) : 0 ≤ p.weight d x :=
  add_nonneg (sq_nonneg _) (p.scale_pos hd x).le

lemma weight_grad (hd : 0 < d) (a) (x) :
    |D a (p.weight d) x| ≤ W1 (p.scale d x) := by
  have ha := p.scale_pos hd x
  rw [p.D_weight hd,abs_mul,abs_of_nonpos (by
    have : 0 ≤ p.scale d x ^ 5 / 2 := by positivity
    exact sub_nonpos.mpr ((neg_nonpos.mpr (pow_nonneg ha.le 6)).trans this))]
  refine (mul_le_mul_of_nonneg_left ((p.proj_le _ _).trans (p.le_rho d x)) ?_).trans ?_
  · linarith [pow_nonneg ha.le 6,pow_nonneg ha.le 5]
  · unfold W1
    exact le_of_eq (by
      linear_combination (p.scale d x ^ 4 + p.scale d x ^ 3 / 2) * p.scale_sq hd x)

lemma scale_le (hd : 0 < d) (x) : p.scale d x ≤ (Real.sqrt d)⁻¹ :=
  by simpa only [scale,one_div] using
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt (p.d_le_rho hd x))

lemma weight_bounds (hd : 0 < d) :
    Bounds (p.weight d) (W0 (Real.sqrt d)⁻¹) (W1 (Real.sqrt d)⁻¹)
      (p.mult * W2 d (Real.sqrt d)⁻¹) := by
  constructor
  · intro x
    rw [abs_of_nonneg (p.weight_nn hd x),weight,W0]
    have := p.scale_pos hd x
    have := p.scale_le hd x
    gcongr
  · intro a x
    apply (p.weight_grad hd a x).trans
    unfold W1
    have := p.scale_pos hd x
    have := p.scale_le hd x
    gcongr
  · intro x
    have := p.scale_pos hd x
    have := p.mult_pos
    have := p.scale_le hd x
    rw [p.weight_lap hd,abs_neg,abs_of_nonneg (by unfold W2; positivity)]
    unfold W2
    gcongr

end Site

end

/-! ### The cylinder estimate and increments along segments -/

section

def region (i : Fin N) (y : E3) (d : ℝ) := {x : X N | ‖x i - y‖ < d}

lemma region_meas (i : Fin N) (y : E3) (d : ℝ) : MeasurableSet (region i y d) :=
  measurableSet_lt ((continuous_apply i).sub continuous_const).norm.measurable measurable_const

namespace Site
variable (p : Site N) {d : ℝ}

lemma on_ball (hd : 0 < d) {x} (hx : p.radius x < d) :
    1 ≤ 32*d^3 * (3*d^2*p.scale d x^10) := by
  have hr := p.rho_le hd x
  have hh : 1 ≤ p.scale d x^2 * (2*d) := by
    calc
      1 = p.scale d x^2 * p.rho d x := (p.scale_sq hd x).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have ht := pow_le_pow_left₀ zero_le_one hh 5
  linarith only [ht]

lemma corrected_result (h : p.mult = 1) (u : Mode N) {r : X N → ℂ} {B : ℝ}
    (b : 0 ≤ B) (hs : ∀ x, ‖r x‖ ≤ B * Real.sqrt (mass1 u x))
    (hd : 0 < d) (x) :
    result (p.weight d) x (triple u.val u.grad r x) ≤
      (cost N B - 3*d^2*p.scale d x^10) * mass1 u x := by
  have hh := (abs_le.mp (result_error u b hs x (p.weight d) (fun a => p.weight_grad hd a x)
    (show |p.weight d x| ≤ W0 (p.scale d x) by
      rw [abs_of_nonneg (p.weight_nn hd x)]; exact le_rfl))).2
  rw [p.weight_lap hd,h,one_mul] at hh
  have ht := price_absorb b (p.scale_pos hd x).le N d
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (mass1_nn u x))
  linarith only [hh]

end Site

lemma indicator_result (i : Fin N) (y : E3) (u : Mode N) {r : X N → ℂ} {B : ℝ}
    (b : 0 ≤ B) (hs : ∀ x, ‖r x‖ ≤ B * Real.sqrt (mass1 u x))
    {d : ℝ} (hd : 0 < d) (x) :
    (region i y d).indicator (mass1 u) x + (32*d^3) *
      result ((Site.nucleus i y).weight d) x (triple u.val u.grad r x) ≤
    (32*d^3*cost N B) * mass1 u x := by
  let p := Site.nucleus i y
  have hm := mass1_nn u x
  have hi : (region i y d).indicator (mass1 u) x ≤
      (32*d^3 * (3*d^2*p.scale d x^10)) * mass1 u x := by
    by_cases hx : x ∈ region i y d
    · rw [Set.indicator_of_mem hx]
      exact le_mul_of_one_le_left hm (p.on_ball hd hx)
    · rw [Set.indicator_of_notMem hx]
      positivity
  have hh := mul_le_mul_of_nonneg_left (p.corrected_result rfl u b hs hd x)
    (show 0 ≤ 32*d^3 by positivity)
  exact (add_le_add hi hh).trans (le_of_eq (by ring))

end

section

/-- Uniform control of the mass of the transformed solution and its
gradient on cylinders, independent of center and radius. -/
lemma ball_estimate (u : Mode N) {r : X N → ℂ} (hr : MemLp r 2) (he : WeakLap u.val r)
    {B : ℝ} (b : 0 ≤ B) (hs : ∀ x, ‖r x‖ ≤ B * Real.sqrt (mass1 u x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin N) (y : E3) (d : ℝ), 0 < d →
      (∫ x in region i y d, mass1 u x) ≤ C * d^3 := by
  refine ⟨32 * cost N B * ∫ x, mass1 u x,mul_nonneg
    (mul_nonneg (by norm_num) (cost_nn N b)) (integral_nonneg (mass1_nn _)),?_⟩
  intro i y d hd
  let p := Site.nucleus i y
  have h := result_general u hr he b hs (p.weight_cd hd) (p.weight_nn hd) (p.weight_bounds hd)
  have hi := (mass1_int u).indicator (region_meas i y d)
  have hj := h.1.const_mul (32*d^3)
  have hl := (mass1_int u).const_mul (32*d^3*cost N B)
  have hh := integral_mono (hi.add hj) hl (indicator_result i y u b hs hd)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi hj,integral_indicator (region_meas i y d),integral_const_mul,
    integral_const_mul] at hh
  exact (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ 32*d^3 by positivity) h.2)).trans
    (hh.trans (le_of_eq (by ring)))

def LocalL2 (f : X N → ℂ) (C : ℝ) : Prop :=
  ∀ (i : Fin N) (y : E3) (d : ℝ), 0 < d →
    (∫ x in region i y d, ‖f x‖^2) ≤ C * d^3

namespace System
variable (A : System N)

lemma local_gradient (E : ℝ) (u : Mode N)
    (he : WeakLap u.val (cv (shiftV A.potential E) u.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, LocalL2 (u.grad a) C := by
  obtain ⟨C,hC,h⟩ := ball_estimate (A.adjusted u) (A.source_mem E u) (A.adjusted_lap E u he)
    (A.Cr_nn E) (A.source_bound E u)
  refine ⟨A.Cg^2 * C,mul_nonneg (sq_nonneg _) hC,?_⟩
  intro a i y d hd
  have hi := ((u.dg a).norm.integrable_sq).integrableOn (s := region i y d)
  have hj := (mass1_int (A.adjusted u)).integrableOn (s := region i y d)
  calc
    _ ≤ ∫ x in region i y d, A.Cg^2 * mass1 (A.adjusted u) x := by
      refine integral_mono hi (hj.const_mul _) fun x => ?_
      have hx := pow_le_pow_left₀ (norm_nonneg _) (A.grad_bound u a x) 2
      rwa [mul_pow,Real.sq_sqrt (mass1_nn _ _)] at hx
    _ ≤ _ := by
      rw [integral_const_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i y d hd) (sq_nonneg _)

end System

end

section

open OverchargedVirial

lemma translate_l2 {f : X N → ℂ} (hf : MemLp f 2) (v : X N) :
    MemLp (fun x => f (x+v)) 2 :=
  hf.comp_measurePreserving (measurePreserving_add_right volume v)

lemma translate_region (i : Fin N) (y : E3) (d : ℝ) (v : X N) (F : X N → ℝ) :
    (∫ x in region i y d, F (x+v)) = ∫ x in region i (y+v i) d, F x := by
  rw [← integral_indicator (region_meas _ _ _),← integral_indicator (region_meas _ _ _),
    ← integral_add_right_eq_self ((region i (y+v i) d).indicator F) v]
  apply integral_congr_ae
  filter_upwards with x
  have h : x+v ∈ region i (y+v i) d ↔ x ∈ region i y d := by
    simp [region,add_sub_add_right_eq_sub]
  by_cases hx : x ∈ region i y d
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (h.mpr hx)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt h.mp hx)]

def delta (f : X N → ℂ) (v x : X N) := f (x+v) - f x

lemma delta_l2 {f : X N → ℂ} (hf : MemLp f 2) (v : X N) : MemLp (delta f v) 2 :=
  (translate_l2 hf v).sub hf

lemma delta_limit {f : X N → ℂ} (hf : MemLp f 2) (v : X N) (S : Set (X N)) :
    Tendsto (fun k => ∫ x in S, ‖delta (smoothed k f) v x‖^2) atTop
      (𝓝 (∫ x in S, ‖delta f v x‖^2)) := by
  refine tendsto_integral_norm_sq_of_l2 (fun k => (delta_l2 (l2_smooth hf k) v).restrict S)
    ((delta_l2 hf v).restrict S) ?_
  have h0 := ((limit_smooth hf).add (limit_smooth hf)).const_mul 2
  rw [add_zero,mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun k => integral_nonneg fun _ => sq_nonneg _) ?_
  intro k
  let F (x : X N) := smoothed k f x - f x
  have h : MemLp F 2 := (l2_smooth hf k).sub hf
  have hi : Integrable (fun x => ‖delta (smoothed k f) v x - delta f v x‖^2) :=
    ((delta_l2 (l2_smooth hf k) v).sub (delta_l2 hf v)).norm.integrable_sq
  apply (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans
  have eq (x) : delta (smoothed k f) v x - delta f v x = F (x+v) - F x := by
    unfold delta F
    abel
  have h' := integral_norm_sq_sub_le (translate_l2 h v) (show MemLp (0 : X N → ℂ) 2 volume by simp) h
  simp only [Pi.zero_apply,sub_zero,zero_sub,norm_neg] at h'
  rw [integral_add_right_eq_self (fun x => ‖F x‖^2) v] at h'
  simp only [eq]
  exact h'

lemma local_smooth {f : X N → ℂ} (hf : MemLp f 2) {C : ℝ} (h : LocalL2 f C)
    (k : ℕ) (i : Fin N) (y : E3) {d : ℝ} (hd : 0 < d) (v : X N) :
    (∫ x in region i y d, ‖smoothed k f (x+v)‖^2) ≤
    2 * ((∫ x, ‖smoothed k f x - f x‖^2) + C*d^3) := by
  rw [translate_region i y d v (fun x => ‖smoothed k f x‖^2)]
  let μ := volume.restrict (region i (y+v i) d)
  have he := integral_norm_sq_sub_le ((l2_smooth hf k).restrict _)
    (hf.restrict _) (show MemLp (0 : X N → ℂ) 2 μ by simp)
  simp only [Pi.zero_apply,sub_zero] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (h i _ d hd)) (by norm_num))
  exact setIntegral_le_integral ((l2_smooth hf k).sub hf).norm.integrable_sq
    (ae_of_all _ fun x => sq_nonneg _)

end

lemma segment_const (c : ℝ) : (∫ _ in Set.Ioc (0:ℝ) 1, c) = c := by
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  norm_num

lemma segment_jensen {f : ℝ → ℂ} (h : Continuous f) :
    ‖∫ t in Set.Ioc (0:ℝ) 1, f t‖^2 ≤ ∫ t in Set.Ioc (0:ℝ) 1, ‖f t‖^2 := by
  let I := Set.Ioc (0 : ℝ) 1
  let M := ∫ t in I, ‖f t‖
  have hi : IntegrableOn (fun t => ‖f t‖) I := h.norm.integrableOn_Ioc
  have hj : IntegrableOn (fun t => ‖f t‖ ^ 2) I := (h.norm.pow 2).integrableOn_Ioc
  have hk : IntegrableOn (fun _ => M ^ 2) I := continuous_const.integrableOn_Ioc
  have hv : (∫ t in I, 2*M * ‖f t‖) ≤ ∫ t in I, ‖f t‖^2 + M^2 :=
    integral_mono (hi.const_mul _) (hj.add hk) fun t => by
      change 2 * M * ‖f t‖ ≤ ‖f t‖^2 + M^2
      nlinarith only [sq_nonneg (‖f t‖-M)]
  rw [integral_const_mul,integral_add hj hk,segment_const] at hv
  have ha : ‖∫ t in I, f t‖ ≤ M := norm_integral_le_integral_norm _
  apply (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
  change 2*M*M ≤ (∫ t in I, ‖f t‖ ^ 2) + M^2 at hv
  change M^2 ≤ (∫ t in I, ‖f t‖ ^ 2)
  linarith only [hv]

def alongLine (f : X N → ℂ) (x v : X N) (t : ℝ) :=
  fderiv ℝ f (x+t • v) v

lemma line_ct {f : X N → ℂ} (hf : ContDiff ℝ 1 f) (x v) :
    Continuous (alongLine f x v) :=
  (((hf.fderiv_right (m := 0) (by norm_num)).continuous).comp (show
    Continuous (fun t : ℝ => x + t • v) by fun_prop)).clm_apply continuous_const

lemma along_integral {f : X N → ℂ} (hf : ContDiff ℝ 1 f) (x v) :
    (∫ t in Set.Ioc (0:ℝ) 1, alongLine f x v t) = f (x+v) - f x := by
  have hd (t : ℝ) : HasDerivAt (fun a : ℝ => f (x+a • v)) (alongLine f x v t) t := by
    have ht : HasDerivAt (fun a : ℝ => x+a • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((line_ct hf x v).intervalIntegrable 0 1)
  simpa only [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,add_zero] using he

def dirSq (f : X N → ℂ) (z) := ∑ a, ‖D a f z‖^2

lemma line_estimate (f : X N → ℂ) (x v t) :
    ‖alongLine f x v t‖^2 ≤
    ((Fintype.card (Axis N) : ℝ) * ‖v‖^2) * dirSq f (x+t • v) := by
  let z := x+t • v
  have he : alongLine f x v t = ∑ a : Axis N, (v a.1 a.2) • D a f z := by
    have e := congrArg (fderiv ℝ f z) (basis_sum v)
    rw [map_sum] at e
    simpa only [map_smul,D,alongLine,z] using e.symm
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_smul]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans (norm_le_pi_norm v _)) 2

/-- Fubini on the segment times an unbounded configuration cylinder. -/
lemma segment_average (μ : Measure (X N)) [SFinite μ] (F : ℝ → X N → ℝ)
    (hc : Continuous (Function.uncurry F)) (hp : ∀ t x, 0 ≤ F t x)
    (hi : ∀ t, Integrable (F t) μ) {A : ℝ} (ha : ∀ t, (∫ x, F t x ∂μ) ≤ A) :
    Integrable (fun x => ∫ t in Set.Ioc (0:ℝ) 1, F t x) μ ∧
    (∫ x, (∫ t in Set.Ioc (0:ℝ) 1, F t x) ∂μ) ≤ A := by
  let ν := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hA : Integrable (fun _ => A) ν := continuous_const.integrableOn_Ioc
  have hm : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ) := hc.aestronglyMeasurable
  have hj : Integrable (fun t => ∫ x, F t x ∂μ) ν := by
    refine hA.mono' hm.integral_prod_right' (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (hp t))]
    exact ha t
  have hprod : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine (integrable_prod_iff hm).2 ⟨ae_of_all _ hi,?_⟩
    simpa only [Function.uncurry, Real.norm_of_nonneg (hp _ _)] using hj
  refine ⟨hprod.integral_prod_right,?_⟩
  rw [← integral_integral_swap hprod]
  exact (integral_mono hj hA ha).trans_eq (segment_const A)

lemma dirSq_ct {f : X N → ℂ} (hc : ContDiff ℝ 1 f) : Continuous (dirSq f) :=
  continuous_finsetSum _ (fun a _ => (continuous_D hc a).norm.pow 2)

lemma delta_point {f : X N → ℂ} (hc : ContDiff ℝ 1 f) (x v) :
    ‖delta f v x‖^2 ≤ ((Fintype.card (Axis N) : ℝ) * ‖v‖^2) *
      ∫ t in Set.Ioc (0:ℝ) 1, dirSq f (x + t • v) := by
  rw [delta,← along_integral hc x v,← integral_const_mul]
  refine (segment_jensen (line_ct hc x v)).trans ?_
  have ht : Continuous (fun t : ℝ => dirSq f (x + t • v)) :=
    (dirSq_ct hc).comp (show Continuous (fun t : ℝ => x+t • v) by fun_prop)
  exact integral_mono ((line_ct hc x v).norm.pow 2).integrableOn_Ioc
    (ht.integrableOn_Ioc.const_mul _) (line_estimate f x v)

lemma travel {f : X N → ℂ} (hc : ContDiff ℝ 1 f) (hf : MemLp f 2)
    (S : Set (X N)) (v : X N) {A : ℝ} (hi : ∀ z : X N, Integrable (fun x => dirSq f (x+z)))
    (ha : ∀ z : X N, (∫ x in S, dirSq f (x+z)) ≤ A) :
    (∫ x in S, ‖delta f v x‖^2) ≤ ((Fintype.card (Axis N) : ℝ) * ‖v‖^2) * A := by
  let F (t : ℝ) (x : X N) := dirSq f (x+t • v)
  have ht : Continuous (Function.uncurry F) :=
    (dirSq_ct hc).comp (show Continuous (fun q : ℝ × X N => q.2+q.1 • v) by fun_prop)
  obtain ⟨hj,he⟩ := segment_average (volume.restrict S) F ht
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun t => (hi _).integrableOn) (fun t => ha _)
  apply (integral_mono (delta_l2 hf v).norm.integrable_sq.integrableOn
    (hj.const_mul ((Fintype.card (Axis N) : ℝ) * ‖v‖^2)) (fun x => delta_point hc x v)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (by positivity)

def expense (u : Mode N) (C d : ℝ) (k : ℕ) :=
  ∑ a, 2 * ((∫ x, ‖smoothed k (u.grad a) x - u.grad a x‖^2) + C*d^3)

lemma expense_lim (u : Mode N) (C d : ℝ) :
    Tendsto (expense u C d) atTop (𝓝 ((Fintype.card (Axis N) : ℝ) * (2 * (C*d^3)))) := by
  have h : Tendsto (expense u C d) atTop (𝓝 (∑ _ : Axis N, 2 * (0 + C*d^3))) :=
    tendsto_finsetSum _ fun a _ =>
      ((limit_smooth (u.dg a)).add_const (C*d^3)).const_mul 2
  simpa [nsmul_eq_mul] using h

lemma smooth_increment (u : Mode N) {C : ℝ} (h : ∀ a, LocalL2 (u.grad a) C) (k)
    (i : Fin N) (y : E3) {d : ℝ} (hd : 0 < d) (v : X N) :
    (∫ x in region i y d, ‖delta (smoothed k u.val) v x‖^2) ≤
    ((Fintype.card (Axis N) : ℝ) * ‖v‖^2) * expense u C d k := by
  have hi (z : X N) (a : Axis N) :
      Integrable (fun x => ‖smoothed k (u.grad a) (x+z)‖^2) :=
    (translate_l2 (l2_smooth (u.dg a) k) z).norm.integrable_sq
  apply travel (cd_smooth u.l2 k) (l2_smooth u.l2 k)
  · intro z
    simp only [dirSq,u.weak.grad_smooth u.l2]
    exact integrable_finsetSum _ fun a _ => hi z a
  intro z
  simp only [dirSq,u.weak.grad_smooth u.l2]
  rw [integral_finsetSum _ (fun a _ => (hi z a).integrableOn)]
  exact Finset.sum_le_sum fun a _ => local_smooth (u.dg a) (h a) k i y hd z

lemma increment_estimate (u : Mode N) {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, LocalL2 (u.grad a) C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, LocalL2 (delta u.val v) (K * ‖v‖^2) := by
  refine ⟨(Fintype.card (Axis N) : ℝ)^2 * 2 * C,by positivity,?_⟩
  intro v i y d hd
  have h0 := (expense_lim u C d).const_mul ((Fintype.card (Axis N) : ℝ) * ‖v‖^2)
  have ht := delta_limit u.l2 v (region i y d)
  exact (le_of_tendsto_of_tendsto ht h0 (Eventually.of_forall fun k =>
    smooth_increment u h k i y hd v)).trans_eq (by ring)

/-! ### Passage from ball averages to a prescribed slice -/

section

open Metric
open OMA.R_molecular_ground_state_density_strictly_positive_R1
open OverchargedVirial
variable {n : ℕ}

lemma fatou_sq {F : ℕ → X n → ℂ} {f : X n → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf : Continuous f) (hF : ∀ k, Continuous (F k)) (hh : ∀ k, MemLp (F k) 2)
    (ht : ∀ t, Tendsto (fun k => F k t) atTop (𝓝 (f t)))
    (h : ∀ k, (∫ t, ‖F k t‖^2) ≤ C + eps k) :
    MemLp f 2 ∧ (∫ t, ‖f t‖^2) ≤ C := by
  let g (k : ℕ) (t : X n) := ENNReal.ofReal (‖F k t‖^2)
  have hm (k) : Measurable (g k) := ((hF k).norm.pow 2).measurable.ennreal_ofReal
  have ha (t) : liminf (fun k => g k t) atTop = ENNReal.ofReal (‖f t‖^2) :=
    (ENNReal.tendsto_ofReal ((ht t).norm.pow 2)).liminf_eq
  have hl : (∫⁻ t, ENNReal.ofReal (‖f t‖^2)) ≤ ENNReal.ofReal C := by
    have he : (∫⁻ t, ENNReal.ofReal (‖f t‖^2)) =
        ∫⁻ t, liminf (fun k => g k t) atTop := lintegral_congr fun t => (ha t).symm
    rw [he]
    apply (lintegral_liminf_le hm).trans
    have e := tendsto_const_nhds (x := C) (f := (atTop : Filter ℕ))
    have he' := (ENNReal.tendsto_ofReal (e.add eps_lim)).liminf_eq
    rw [add_zero] at he'
    refine le_trans (liminf_le_liminf (f := atTop) ?_) he'.le
    apply Eventually.of_forall
    intro k
    unfold g
    rw [lintegral_ofReal_sq_eq (hh k)]
    exact ENNReal.ofReal_le_ofReal (h k)
  have h2 := memLp_two_of_lintegral_sq_lt_top hf.aestronglyMeasurable
    (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)
  rw [lintegral_ofReal_sq_eq h2] at hl
  exact ⟨h2,(ENNReal.ofReal_le_ofReal_iff hC).mp hl⟩

end

section

open Metric
open OMA.R_molecular_ground_state_density_strictly_positive_R1
open OverchargedVirial
variable {n : ℕ}

def vol3 := volume.real (ball (0:E3) 1)

lemma vol3_pos : 0 < vol3 :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

def sectionAt (f : X (n+1) → ℂ) (y : E3) (t : X n) := f (Fin.cons y t)

lemma section_ct {f : X (n+1) → ℂ} (hc : Continuous f) (y) : Continuous (sectionAt f y) :=
  hc.comp (Continuous.finCons (A := fun _ : Fin (n+1) => E3) continuous_const continuous_id)

lemma split_region {f : X (n+1) → ℂ} (hf : MemLp f 2) (y : E3) (d : ℝ) :
    (∫ x in region 0 y d, ‖f x‖^2) =
      ∫ z in ball y d, ∫ t, ‖sectionAt f z t‖^2 := by
  unfold sectionAt
  rw [← probe_first f hf y d,← integral_indicator (region_meas 0 y d)]
  apply integral_congr_ae
  filter_upwards with x
  have h : x ∈ region 0 y d ↔ x 0 ∈ ball y d := by simp [region,dist_eq_norm]
  by_cases hx : x ∈ region 0 y d
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (h.mp hx),one_mul]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt h.mpr hx),zero_mul]

lemma near_good {f : X (n+1) → ℂ} (hc : Continuous f) (hf : MemLp f 2)
    {C : ℝ} (h : LocalL2 f C) (y : E3) {d : ℝ} (hd : 0 < d) :
    ∃ z ∈ ball y d, MemLp (sectionAt f z) 2 ∧ (∫ t, ‖sectionAt f z t‖^2) ≤ C/vol3 + d := by
  have hm := hf.norm.integrable_sq
  have hi : Integrable (fun p : E3 × X n => ‖sectionAt f p.1 p.2‖^2)
      (volume.prod volume) := (split_config.integrable_comp hm.aestronglyMeasurable).2 hm
  have hj : Integrable (fun z => ∫ t, ‖sectionAt f z t‖^2) := hi.integral_prod_left
  by_contra! hx
  have ha : (∫ _ in ball y d, C/vol3 + d) ≤ ∫ z in ball y d, ∫ t, ‖sectionAt f z t‖^2 := by
    refine integral_mono_ae (integrableOn_const (measure_ball_lt_top.ne)) hj.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hi.prod_right_ae]
      with z hz ht
    have he := (memLp_two_iff_integrable_sq_norm (section_ct hc z).aestronglyMeasurable).mpr ht
    exact (hx z hz he).le
  rw [setIntegral_const,smul_eq_mul,ball_volume y d hd,← split_region hf y d] at ha
  have hb : d^3 * vol3 * (C/vol3 + d) ≤ C * d^3 := ha.trans (h 0 y d hd)
  have hV := vol3_pos
  field_simp at hb
  nlinarith [show 0 < d^4 * vol3 from by positivity]

end

section

open Metric
open OMA.R_molecular_ground_state_density_strictly_positive_R1
open OverchargedVirial
variable {n : ℕ}

/-- Use continuity only at the last step so we keep the prescribed
representative at every point of the first coordinate. -/
lemma slice_bound {f : X (n+1) → ℂ} (hc : Continuous f) (hf : MemLp f 2)
    {C : ℝ} (hC : 0 ≤ C) (h : LocalL2 f C) (y : E3) :
    MemLp (sectionAt f y) 2 ∧ (∫ t, ‖sectionAt f y t‖^2) ≤ C/vol3 := by
  choose z hz hi he using fun k => near_good hc hf h y (eps_pos k)
  have ht : Tendsto z atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds eps_lim
      (fun _ => dist_nonneg) (fun k => (mem_ball.mp (hz k)).le)
  refine fatou_sq (F := fun k => sectionAt f (z k)) (div_nonneg hC vol3_pos.le)
    (section_ct hc y) (fun k => section_ct hc (z k)) hi ?_ he
  intro t
  have ct : Continuous (fun q : E3 => f (Fin.cons q t)) :=
    hc.comp (Continuous.finCons (A := fun _ : Fin (n+1) => E3) continuous_id continuous_const)
  exact (ct.tendsto y).comp ht

lemma section_move (f : X (n+1) → ℂ) (y z : E3) :
    sectionAt (delta f (Pi.single 0 (z-y))) y =
      fun t : X n => f (Fin.cons z t) - f (Fin.cons y t) := by
  funext t
  have h : (Fin.cons y t : X (n+1)) + Pi.single 0 (z-y) = Fin.cons z t := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp
  rw [sectionAt,delta,h]

lemma lipschitz (u : Mode (n+1)) (hc : Continuous u.val)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, LocalL2 (u.grad a) C) (y : E3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : E3,
      let v := fun t : X n => u.val (Fin.cons z t) - u.val (Fin.cons y t)
      MemLp v 2 ∧ (∫ t, ‖v t‖^2) ≤ A * dist z y ^ 2 := by
  obtain ⟨K,hK,h⟩ := increment_estimate u hC h
  refine ⟨K/vol3, div_nonneg hK vol3_pos.le,fun z => ?_⟩
  let v : X (n+1) := Pi.single 0 (z-y)
  have hd : Continuous (delta u.val v) := (hc.comp (continuous_id.add continuous_const)).sub hc
  have hr := slice_bound hd (delta_l2 u.l2 v) (mul_nonneg hK (sq_nonneg _)) (h v) y
  unfold v at hr
  rw [section_move,Pi.norm_single,← dist_eq_norm] at hr
  exact ⟨hr.1,hr.2.trans_eq (by ring)⟩

end

end Molecular
end

open Molecular

theorem OMA.solution : OMA.R_molecular_ground_state_density_strictly_positive_R1.H2 := by
  intro M Z R n _ _ _ _ ψ hg hc y s
  obtain ⟨W, rfl⟩ := assemble_modes hg.1.1
  let A := system (n+1) Z R
  let v := nuclear Z R
  have he : A.potential = total v := system_eq Z R
  have ha : acts (total v : X (n+1) → ℝ) := he ▸ A.acts
  have hl : WeakLap (W s).val (cv (shiftV A.potential (energy v (vals W))) (W s).val) := by
    rw [he]
    exact ground_equation ha hg s
  obtain ⟨C,hC,h⟩ := A.local_gradient _ _ hl
  obtain ⟨K,hK,hk⟩ := lipschitz (W s) (hc s) hC h y
  exact ⟨K,hK,fun z _ => hk z⟩
