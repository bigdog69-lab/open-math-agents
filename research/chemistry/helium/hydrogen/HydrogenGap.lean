import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Hydrogen with complex weak gradients in three dimensions.
By @bigdog69-lab with OpenAI Codex (GPT-6).
For the helium question of @nlhoahiep and reduction by @Katsurado.

At energy −Z²/8 the fixed-energy Coulomb modes with a = Z/2
give one negative direction. We obtain them by eliminating strictly
lower-degree terms in the weak equation for exp(-a r) r^k ⟪x,w⟫^m.
Directional moments and uniqueness of the moment generating
function imply completeness in the weighted space. The normalized
1s function then identifies the negative direction for the unweighted
projection. The proof is for arbitrary positive real charge.

All integrations by parts across the nucleus are proved below.
The estimate on the Coulomb weight for general orbitals is supplied
by the parent in the application to helium.
-/

noncomputable section
namespace HydrogenGap

open Filter Set
open scoped RealInnerProductSpace NNReal ENNReal

section Algebra

/- A triangular family of weak eigen-equations. H stores the shifted
kinetic energy vector and K the Coulomb weighted orbital. We work on
the algebraic span of the trial orbitals and a single unknown test
function. There is no compactness assumption about that test function. -/
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def rate (c : ℝ) (n : ℕ) : ℝ := c * ((n : ℝ) + 1)

def mode (F : Submodule ℝ (H × K)) (d : ℝ) : Submodule ℝ (H × K) where
  carrier := {v | v ∈ F ∧ ∀ y ∈ F, ⟪v.1,y.1⟫ = d * ⟪v.2,y.2⟫}
  zero_mem' := ⟨F.zero_mem, by simp⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨F.add_mem hu hv, fun y hy => by
      rw [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_left, hu' y hy, hv' y hy, mul_add]⟩
  smul_mem' := by
    rintro t v ⟨hv,hv'⟩
    exact ⟨F.smul_mem t hv, fun y hy => by
      rw [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_left, hv' y hy]
      ring⟩

def layers (F : Submodule ℝ (H × K)) (c : ℝ) (e : H × K) :
    ℕ → Submodule ℝ (H × K)
  | 0 => Submodule.span ℝ {e}
  | n+1 => layers F c e n ⊔ mode F (rate c (n+1))

variable {F : Submodule ℝ (H × K)} {c : ℝ} {e : H × K}

lemma rate_strict (hc : 0 < c) {m n : ℕ} (hmn : m < n) : rate c m < rate c n := by
  exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right hmn 1) hc

lemma mode_sub (d : ℝ) : mode F d ≤ F := fun _ h => h.1

lemma layers_increasing (F : Submodule ℝ (H × K)) (c : ℝ) (e : H × K) :
    Monotone (layers F c e) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [layers]
  exact le_sup_left

lemma layers_sub (he : e ∈ mode F (rate c 0)) (n : ℕ) : layers F c e n ≤ F := by
  induction n with
  | zero => exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he.1)
  | succ n ih => exact sup_le ih (mode_sub _)

lemma layers_zero (he : e ∈ mode F (rate c 0)) : layers F c e 0 ≤ mode F (rate c 0) :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)

lemma mode_orth {d b : ℝ} {v w : H × K} (hv : v ∈ mode F d)
    (hw : w ∈ mode F b) (hne : d ≠ b) : ⟪v.1,w.1⟫ = 0 ∧ ⟪v.2,w.2⟫ = 0 := by
  have eq := hv.2 w hw.1
  have eq' := hw.2 v hv.1
  rw [real_inner_comm, real_inner_comm v.2 w.2] at eq'
  have hzero := (mul_eq_zero.mp (show (d-b)*⟪v.2,w.2⟫ = 0 by
    rw [sub_mul, ← eq, ← eq', sub_self])).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by rw [eq, hzero, mul_zero], hzero⟩

set_option maxHeartbeats 800000 in
lemma layers_orth (hc : 0 < c) (he : e ∈ mode F (rate c 0)) {n k : ℕ}
    (hlt : n < k) {v w : H × K} (hv : v ∈ layers F c e n) (hw : w ∈ mode F (rate c k)) :
    ⟪v.1,w.1⟫ = 0 ∧ ⟪v.2,w.2⟫ = 0 := by
  induction n generalizing v with
  | zero => exact mode_orth (layers_zero he hv) hw (rate_strict hc hlt).ne
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨ha1,ha2⟩ := ih (Nat.lt_of_succ_lt hlt) ha
    obtain ⟨hb1,hb2⟩ := mode_orth hb hw (rate_strict hc hlt).ne
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, ha1, ha2, hb1, hb2, add_zero, and_self]

lemma mode_inverse {d b : ℝ} {v : H × K} (hv : v ∈ mode F d) (hne : d ≠ b) :
    ∀ y ∈ F, ⟪((d-b)⁻¹ • v).1,y.1⟫ - b * ⟪((d-b)⁻¹ • v).2,y.2⟫ = ⟪v.2,y.2⟫ := by
  intro y hy
  rw [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_left, hv.2 y hy]
  have hn := sub_ne_zero.mpr hne
  field_simp

set_option maxHeartbeats 800000 in
lemma layers_inverse (hc : 0 < c) (he : e ∈ mode F (rate c 0))
    {n k : ℕ} (hlt : n < k) {v : H × K} (hv : v ∈ layers F c e n) :
    ∃ z ∈ layers F c e n, ∀ y ∈ F, ⟪z.1,y.1⟫ - rate c k * ⟪z.2,y.2⟫ = ⟪v.2,y.2⟫ := by
  induction n generalizing v with
  | zero =>
    exact ⟨_, (layers F c e 0).smul_mem _ hv, mode_inverse (layers_zero he hv) (rate_strict hc hlt).ne⟩
  | succ n ih =>
    rw [layers] at hv ⊢
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨z,hz,heq⟩ := ih (Nat.lt_of_succ_lt hlt) ha
    let t := (rate c (n+1) - rate c k)⁻¹
    refine ⟨z + t • b, Submodule.mem_sup.mpr ⟨z, hz, _, (mode F _).smul_mem t hb, rfl⟩, ?_⟩
    intro y hy
    have hq := mode_inverse hb (rate_strict hc hlt).ne y hy
    dsimp only [t]
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
    linarith only [hq, heq y hy]

set_option maxHeartbeats 800000 in
/-- Terms of smaller total degree can be subtracted by inversion on earlier layers. -/
lemma layers_step (hc : 0 < c) (he : e ∈ mode F (rate c 0)) {n : ℕ}
    {x v : H × K} (hx : x ∈ F) (hv : v ∈ layers F c e n)
    (heq : ∀ y ∈ F, ⟪x.1,y.1⟫ = rate c (n+1) * ⟪x.2,y.2⟫ - ⟪v.2,y.2⟫) :
    x ∈ layers F c e (n+1) := by
  obtain ⟨z,hz,hh⟩ := layers_inverse hc he (Nat.lt_succ_self n) hv
  rw [layers]
  refine Submodule.mem_sup.mpr ⟨-z, (layers F c e n).neg_mem hz, x+z,
    ⟨F.add_mem hx (layers_sub he n hz), ?_⟩, by abel⟩
  intro y hy
  rw [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_left]
  linarith only [heq y hy, hh y hy]

end Algebra

section Dual

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {F : Submodule ℝ (H × K)} {c : ℝ} {e : H × K}

lemma pos_rate (hc : 0 < c) (n : ℕ) : 0 < rate c n := by unfold rate; positivity

lemma rate_gap (hc : 0 < c) (n : ℕ) : 2 * c ≤ rate c (n+1) := by
  unfold rate
  push_cast
  nlinarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]

set_option maxHeartbeats 800000 in
lemma mode_dual (hc : 0 < c) (n : ℕ) {b : H × K} (hb : b ∈ mode F (rate c (n+1))) :
    ∃ w ∈ mode F (rate c (n+1)), 2*c * ‖w.1‖^2 ≤ ‖b.2‖^2 ∧
      ∀ y ∈ F, ⟪w.1,y.1⟫ = ⟪b.2,y.2⟫ := by
  let d := rate c (n+1)
  have hd : 0 < d := pos_rate hc _
  refine ⟨d⁻¹ • b, (mode F _).smul_mem _ hb, ?_, ?_⟩
  · have e : ‖b.1‖^2 = d * ‖b.2‖^2 := by
      simpa only [real_inner_self_eq_norm_sq] using hb.2 b hb.1
    rw [Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow, e]
    calc
      _ = (2*c/d)*‖b.2‖^2 := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hd).mpr (rate_gap hc n))
  · intro y hy
    rw [Prod.smul_fst, real_inner_smul_left, hb.2 y hy]
    exact inv_mul_cancel_left₀ hd.ne' _

set_option maxHeartbeats 800000 in
lemma layers_dual (hc : 0 < c) (he : e ∈ mode F (rate c 0)) (n : ℕ)
    {v : H × K} (hv : v ∈ layers F c e n) :
    ∃ u ∈ layers F c e n, 2*c * ‖u.1‖^2 ≤ ‖v.2‖^2 ∧
      ∀ y ∈ F, ⟪e.2,y.2⟫ = 0 → ⟪u.1,y.1⟫ = ⟪v.2,y.2⟫ := by
  induction n generalizing v with
  | zero =>
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨0, (layers F c e 0).zero_mem, by simp,
      fun y _ hy => by simp [real_inner_smul_left,hy]⟩
  | succ n ih =>
    rw [layers] at hv ⊢
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨u,hu,h1,h2⟩ := ih ha
    obtain ⟨w,hw,h3,h4⟩ := mode_dual hc n hb
    refine ⟨u+w, Submodule.mem_sup.mpr ⟨u,hu,w,hw,rfl⟩, ?_, ?_⟩
    · have hu' := (layers_orth hc he (Nat.lt_succ_self n) hu hw).1
      have ha' := (layers_orth hc he (Nat.lt_succ_self n) ha hb).2
      rw [Prod.fst_add, Prod.snd_add, norm_add_sq_real, norm_add_sq_real, hu', ha']
      linarith only [h1,h3]
    · intro y hy hzero
      rw [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_left, h2 y hy hzero, h4 y hy]

def CompleteModes (F : Submodule ℝ (H × K)) (c : ℝ) (e : H × K) : Prop :=
  ∀ z : K, (∀ n, ∀ v ∈ layers F c e n, ⟪v.2,z⟫ = 0) → z = 0

set_option maxHeartbeats 800000 in
lemma layers_dense [CompleteSpace K] (ht : CompleteModes F c e) :
    Dense (↑((⨆ n, layers F c e n).map (LinearMap.snd ℝ H K)) : Set K) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr ?_
  intro z hz
  rw [Submodule.mem_bot]
  apply ht
  intro n v hv
  exact (Submodule.mem_orthogonal _ _).mp hz v.2
    (Submodule.mem_map.mpr ⟨v, (le_iSup (layers F c e) n) hv, rfl⟩)

set_option maxHeartbeats 800000 in
lemma layers_bound (hc : 0 < c) (he : e ∈ mode F (rate c 0))
    (y : H × K) (hy : y ∈ F) (hzero : ⟪e.2,y.2⟫ = 0) (v : H × K)
    (hv : v ∈ ⨆ n, layers F c e n) :
    2*c * (2*⟪v.2,y.2⟫ - ‖v.2‖^2) ≤ ‖y.1‖^2 := by
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (layers_increasing F c e).directed_le).mp hv
  obtain ⟨u,_,h1,h2⟩ := layers_dual hc he n hn
  have hh := sq_nonneg ‖(2*c) • u.1 - y.1‖
  rw [norm_sub_sq_real, real_inner_smul_left, h2 y hy hzero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*c by positivity)]

set_option maxHeartbeats 800000 in
lemma complement [CompleteSpace K] (hc : 0 < c) (he : e ∈ mode F (rate c 0))
    (ht : CompleteModes F c e) (y : H × K) (hy : y ∈ F) (hzero : ⟪e.2,y.2⟫ = 0) :
    2*c * ‖y.2‖^2 ≤ ‖y.1‖^2 := by
  let S := (⨆ n, layers F c e n).map (LinearMap.snd ℝ H K)
  have hall : ∀ t : K, 2*c*(2*⟪t,y.2⟫ - ‖t‖^2) ≤ ‖y.1‖^2 := by
    intro t
    have hd : t ∈ closure (S : Set K) := layers_dense ht t
    refine closure_minimal (s := (S : Set K))
      (t := {z | 2*c*(2*⟪z,y.2⟫ - ‖z‖^2) ≤ ‖y.1‖^2}) ?_ ?_ hd
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
      exact layers_bound hc he y hy hzero v hv
    · exact isClosed_le (by fun_prop) continuous_const
  have h := hall y.2
  rw [real_inner_self_eq_norm_sq] at h
  linarith only [h]

set_option maxHeartbeats 800000 in
/-- The negative direction may be measured in the ordinary L² norm.
Its overlap with the first weighted mode is automatically nonzero. -/
lemma one_direction [CompleteSpace K] (hc : 0 < c) (he : e ∈ mode F (rate c 0))
    (ht : CompleteModes F c e) (y u : H × K) (hy : y ∈ F) (hu : u ∈ F)
    (s b : ℝ) (hs : 0 < s)
    (huu : ⟪u.1,u.1⟫ = 2*c * ⟪u.2,u.2⟫ - s)
    (huy : ⟪u.1,y.1⟫ = 2*c * ⟪u.2,y.2⟫ - s*b) :
    2*c * ‖y.2‖^2 ≤ ‖y.1‖^2 + s * b^2 := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at huu
  have hn : ⟪e.2,u.2⟫ ≠ 0 := by
    intro h
    linarith only [hs,huu,complement hc he ht u hu h]
  let t := ⟪e.2,y.2⟫ / ⟪e.2,u.2⟫
  have hz : ⟪e.2,(y - t • u).2⟫ = 0 := by
    unfold t
    rw [Prod.snd_sub, Prod.smul_snd, inner_sub_right, real_inner_smul_right,
      div_mul_cancel₀ _ hn, sub_self]
  have hh := complement hc he ht _ (F.sub_mem hy (F.smul_mem t hu)) hz
  rw [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst,
    norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm u.1 y.1, real_inner_comm u.2 y.2, huy, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, huu] at hh
  linarith only [hh, mul_nonneg hs.le (sq_nonneg (t-b))]

end Dual

section Moments

open MeasureTheory ProbabilityTheory
open scoped Topology

set_option maxHeartbeats 800000 in
lemma same_series {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hs : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) : f =ᶠ[𝓝 0] g := by
  have he : analyticOrderAt (fun z => f z - g z) 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro m
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.fun_sub hg)]
    intro n _
    rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, hs, sub_self]
  filter_upwards [analyticOrderAt_eq_top.mp he] with z hz
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 800000 in
lemma characteristic_eq {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} (X : Ω → ℝ)
    (hμ : 0 ∈ interior (integrableExpSet X μ)) (hν : 0 ∈ interior (integrableExpSet X ν))
    (hm : ∀ n : ℕ, (∫ x, X x ^ n ∂μ) = ∫ x, X x ^ n ∂ν) :
    complexMGF X μ Complex.I = complexMGF X ν Complex.I := by
  let S : Set ℂ := {z | z.re ∈ interior (integrableExpSet X μ) ∩ interior (integrableExpSet X ν)}
  have hS : Convex ℝ S := (convex_integrableExpSet.interior.inter
    convex_integrableExpSet.interior).linear_preimage Complex.reLm
  have h₀ : (0 : ℂ) ∈ S := ⟨hμ, hν⟩
  have hi : Complex.I ∈ S := ⟨hμ, hν⟩
  have hf : AnalyticOnNhd ℂ (complexMGF X μ) S :=
    fun z hz => analyticAt_complexMGF hz.1
  have hg : AnalyticOnNhd ℂ (complexMGF X ν) S :=
    fun z hz => analyticAt_complexMGF hz.2
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hS.isPreconnected h₀ _ hi
  apply same_series (hf _ h₀) (hg _ h₀)
  intro n
  rw [iteratedDeriv_complexMGF h₀.1 n, iteratedDeriv_complexMGF h₀.2 n]
  simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow, integral_complex_ofReal,
    hm n]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Moment determination, applied to every direction. -/
lemma all_powers {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ w : E, 0 ∈ interior (integrableExpSet (fun x => ⟪x,w⟫) μ))
    (hν : ∀ w : E, 0 ∈ interior (integrableExpSet (fun x => ⟪x,w⟫) ν))
    (hm : ∀ (w : E) (n : ℕ), (∫ x, ⟪x,w⟫ ^ n ∂μ) = ∫ x, ⟪x,w⟫ ^ n ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFun
  funext w
  have e := characteristic_eq _ (hμ w) (hν w) (hm w)
  simpa only [charFun_apply, complexMGF, mul_comm Complex.I] using e

end Moments

section Signed

open MeasureTheory ProbabilityTheory
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ρ : Measure E} {g : E → ℝ}

set_option maxHeartbeats 800000 in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
lemma clip_bound {q : E → ℝ} (hg : AEMeasurable g ρ) (hq : AEMeasurable q ρ)
    (hi : Integrable (fun x => g x * q x) ρ) :
    Integrable (fun x => (ENNReal.ofReal (g x)).toReal * q x) ρ := by
  refine hi.norm.mono' ((hg.ennreal_ofReal.ennreal_toReal.mul hq).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  simp only [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h : 0 ≤ g x
  · rw [ENNReal.toReal_ofReal h]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), ENNReal.toReal_zero, norm_zero]
    exact norm_nonneg _

set_option maxHeartbeats 800000 in
omit [SecondCountableTopology E] in
lemma tilt_finite (hg : AEMeasurable g ρ) {a : ℝ} (ha : 0 < a)
    (hi : Integrable (fun x => g x * Real.exp (a * ‖x‖)) ρ) (w : E) :
    0 ∈ interior (integrableExpSet (fun x => ⟪x,w⟫)
      (ρ.withDensity (fun x => ENNReal.ofReal (g x)))) := by
  let b := a / (‖w‖ + 1)
  have hb : 0 < b := by unfold b; positivity
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (Ioo_mem_nhds (neg_neg_of_pos hb) hb) ?_
  intro t ht
  have hw : |t| * ‖w‖ ≤ a := by
    have ht' : |t| < b := abs_lt.mpr ht
    have hh := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp ht'
    linarith [abs_nonneg t]
  change Integrable (fun x => Real.exp (t * ⟪x,w⟫)) _
  rw [integrable_withDensity_iff_integrable_smul₀' hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hh := clip_bound hg (q := fun x => Real.exp (a*‖x‖)) (by fun_prop) hi
  refine hh.mono' (hg.ennreal_ofReal.ennreal_toReal.smul (by fun_prop)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    ENNReal.toReal_nonneg (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |t * ⟪x,w⟫| := le_abs_self _
    _ = |t| * ‖⟪x,w⟫‖ := by rw [abs_mul, Real.norm_eq_abs]
    _ ≤ |t| * (‖x‖ * ‖w‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
    _ = (|t| * ‖w‖) * ‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)

set_option maxHeartbeats 800000 in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
lemma split_measure {q : E → ℝ} (hg : AEMeasurable g ρ) (hq : AEMeasurable q ρ)
    (hi : Integrable (fun x => g x * q x) ρ) (he : (∫ x, g x * q x ∂ρ) = 0) :
    (∫ x, q x ∂ρ.withDensity (fun x => ENNReal.ofReal (g x))) =
      ∫ x, q x ∂ρ.withDensity (fun x => ENNReal.ofReal (-g x)) := by
  have hneg : AEMeasurable (fun x => -g x) ρ := hg.neg
  rw [integral_withDensity_eq_integral_toReal_smul₀ hg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hneg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← sub_eq_zero]
  simp only [smul_eq_mul]
  rw [← integral_sub (clip_bound hg hq hi)
    (clip_bound hneg hq (by simp only [neg_mul]; exact hi.neg)), ← he]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rcases le_total 0 (g x) with h|h
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_ofReal (neg_nonneg.mpr h)]
    simp

set_option maxHeartbeats 800000 in
lemma moments_zero [CompleteSpace E] [SigmaFinite ρ] (hg : Integrable g ρ)
    {a : ℝ} (ha : 0 < a) (hi : Integrable (fun x => g x * Real.exp (a * ‖x‖)) ρ)
    (hm : ∀ (w : E) (n : ℕ), Integrable (fun x => g x * ⟪x,w⟫^n) ρ ∧
      (∫ x, g x * ⟪x,w⟫^n ∂ρ) = 0) : g =ᵐ[ρ] 0 := by
  let μ := ρ.withDensity fun x => ENNReal.ofReal (g x)
  let ν := ρ.withDensity fun x => ENNReal.ofReal (-g x)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hg.neg.hasFiniteIntegral
  have eq : μ = ν := by
    apply all_powers (tilt_finite hg.aemeasurable ha hi)
      (tilt_finite hg.neg.aemeasurable ha (by simp only [neg_mul,Pi.neg_apply]; exact hi.neg))
    intro w n
    exact split_measure hg.aemeasurable (by fun_prop) (hm w n).1 (hm w n).2
  have ee := (withDensity_eq_iff_of_sigmaFinite hg.aemeasurable.ennreal_ofReal
    hg.aemeasurable.neg.ennreal_ofReal).mp eq
  filter_upwards [ee] with x hx
  have h := congrArg ENNReal.toReal hx
  change (ENNReal.ofReal (g x)).toReal = (ENNReal.ofReal (-g x)).toReal at h
  change g x = 0
  rcases le_total 0 (g x) with hx|hx
  · rwa [ENNReal.toReal_ofReal hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx),
      ENNReal.toReal_zero] at h
  · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.toReal_ofReal (neg_nonneg.mpr hx),
      ENNReal.toReal_zero] at h
    linarith

end Signed

section Radial

open MeasureTheory

abbrev B := EuclideanSpace ℝ (Fin 3)

def radial (a : ℝ) (k : ℕ) (r : ℝ) := r ^ k * Real.exp (-a * r)
def atom (a : ℝ) (w : B) (k m : ℕ) (x : B) := radial a k ‖x‖ * ⟪x,w⟫ ^ m
def weight (x : B) := Real.sqrt (‖x‖⁻¹)

def Regular (f : B → ℝ) : Prop :=
  MemLp f 2 ∧ MemLp (fun x => f x / ‖x‖) 2

lemma not_zero : ∀ᵐ x : B, x ≠ 0 := by rw [ae_iff]; simp

lemma radial_int {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(2*a) * r)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < (n:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
    (show (0:ℝ) < 1 by norm_num) (show 0 < 2*a by positivity)
  simpa only [Real.rpow_natCast, Real.rpow_one] using h

set_option maxHeartbeats 800000 in
lemma radial_regular {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Regular (fun x => radial a k ‖x‖) := by
  have eq (r) : ‖radial a k r‖^2 = r^(k*2) * Real.exp (-(2*a)*r) := by
    rw [Real.norm_eq_abs, sq_abs, radial, mul_pow, pow_mul, sq (Real.exp _), ← Real.exp_add]
    ring_nf
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (by unfold radial; fun_prop)).mpr
    apply (integrable_fun_norm_addHaar (volume : Measure B)
      (f := fun r => ‖radial a k r‖^2)).mpr
    rw [show Module.finrank ℝ B = 3 from finrank_euclideanSpace_fin]
    simp only [smul_eq_mul, eq, ← mul_assoc, ← pow_add]
    exact radial_int ha _
  · apply (memLp_two_iff_integrable_sq_norm
      (Measurable.aestronglyMeasurable (by unfold radial; fun_prop))).mpr
    apply (integrable_fun_norm_addHaar (volume : Measure B)
      (f := fun r => ‖radial a k r / r‖^2)).mpr
    refine (radial_int ha (k*2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h : (0:ℝ) < r := hr
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, norm_div, div_pow, eq, Nat.reduceSub]
    rw [Real.norm_eq_abs, abs_of_pos h]
    field_simp

set_option maxHeartbeats 800000 in
lemma atom_regular {a : ℝ} (ha : 0 < a) (w : B) (k m : ℕ) : Regular (atom a w k m) := by
  have hs : Measurable (atom a w k m) := by unfold atom radial; fun_prop
  have hb (x : B) : ‖atom a w k m x‖ ≤ ‖‖w‖^m * radial a (k+m) ‖x‖‖ := by
    rw [atom, norm_mul]
    calc
      _ ≤ ‖radial a k ‖x‖‖ * (‖x‖ * ‖w‖)^m := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _)
          (norm_nonneg _)
      _ = _ := by
        simp only [radial, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖x‖^k * Real.exp (-a * ‖x‖)
          by positivity), abs_of_nonneg (show 0 ≤ ‖w‖^m * (‖x‖^(k+m) * Real.exp (-a * ‖x‖))
          by positivity)]
        rw [pow_add, mul_pow]
        ring
  have hg := radial_regular ha (k+m)
  constructor
  · exact (hg.1.const_mul (‖w‖^m)).mono hs.aestronglyMeasurable (Eventually.of_forall hb)
  · refine (hg.2.const_mul (‖w‖^m)).mono
      (hs.div measurable_id.norm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← mul_div_assoc, norm_div, norm_div]
    exact div_le_div_of_nonneg_right (hb x) (norm_nonneg _)

lemma weight_sq (x : B) : weight x ^ 2 = ‖x‖⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg _))

lemma weight_sm : Measurable weight := by unfold weight; fun_prop

lemma Regular.weighted {f : B → ℝ} (hf : Regular f) : MemLp (fun x => weight x * f x) 2 := by
  apply (memLp_two_iff_integrable_sq_norm
    ((weight_sm.aestronglyMeasurable).mul hf.1.aestronglyMeasurable)).mpr
  refine (hf.2.integrable_mul hf.1).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, sq_abs, mul_pow, weight_sq, div_eq_mul_inv]
  ring

set_option maxHeartbeats 800000 in
lemma radial_normalization {a : ℝ} (ha : 0 < a) :
    (∫ x : B, Real.exp (-a * ‖x‖)^2) = Real.pi / a^3 := by
  have he := integral_rpow_mul_exp_neg_mul_rpow (show (0:ℝ) < 1 by norm_num)
    (show (-1:ℝ) < 2 by norm_num) (show 0 < 2*a by positivity)
  have hg : Real.Gamma 3 = 2 := by simp
  rw [show (2+1:ℝ) = 3 by norm_num, div_one, div_one, div_one,
    Real.rpow_neg (by positivity), Real.rpow_ofNat, hg] at he
  simp only [Real.rpow_one, Real.rpow_ofNat] at he
  rw [integral_fun_norm_addHaar (volume : Measure B) (fun r => Real.exp (-a*r)^2)]
  have e (r : ℝ) : Real.exp (-a*r)^2 = Real.exp (-(2*a)*r) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, e, he, nsmul_eq_mul,
    Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  norm_num
  field_simp
  ring

end Radial

section Dense

open MeasureTheory

abbrev L := Lp ℝ 2 (volume : Measure B)

def asL (f : B → ℝ) : L := by
  classical
  exact if h : MemLp f 2 then h.toLp f else 0

lemma asL_ae {f : B → ℝ} (hf : MemLp f 2) : (asL f : B → ℝ) =ᵐ[volume] f := by
  unfold asL
  rw [dif_pos hf]
  exact hf.coeFn_toLp

lemma asL_pair {f : B → ℝ} (hf : MemLp f 2) (z : L) :
    ⟪asL f,z⟫ = ∫ x, f x * z x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [asL_ae hf] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]

lemma asL_inner {f g : B → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪asL f,asL g⟫ = ∫ x, f x * g x := by
  rw [asL_pair hf]
  refine integral_congr_ae ?_
  filter_upwards [asL_ae hg] with x hx
  rw [hx]

def W (f : B → ℝ) : L := asL (fun x => weight x * f x)

lemma strength {f g : B → ℝ} (hf : MemLp (fun x => weight x * f x) 2)
    (hg : MemLp (fun x => weight x * g x) 2) :
    ⟪W f,W g⟫ = ∫ x, (f x / ‖x‖) * g x := by
  rw [W, W, asL_inner hf hg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [div_eq_mul_inv, ← weight_sq]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Only powers of linear forms are needed for completeness.
An exponential moment is available with any smaller exponential rate. -/
lemma weights_total {a : ℝ} (ha : 0 < a) (z : L)
    (hz : ∀ (w : B) (m : ℕ), ⟪W (atom a w 0 m),z⟫ = 0) : z = 0 := by
  let g (x : B) := (weight x * Real.exp (-a * ‖x‖)) * z x
  have h0 (b : ℝ) (hb : 0 < b) :
      Integrable (fun x : B => weight x * Real.exp (-b*‖x‖) * z x) := by
    have hm := (radial_regular hb 0).weighted.integrable_mul (Lp.memLp z)
    simpa only [radial, pow_zero, one_mul, Pi.mul_def] using hm
  have hg : Integrable g := h0 a ha
  have hsmall : Integrable (fun x : B => g x * Real.exp (a/2 * ‖x‖)) := by
    refine (h0 (a/2) (by positivity)).congr (Eventually.of_forall fun x => ?_)
    dsimp only [g]
    rw [show -(a/2) * ‖x‖ = -a * ‖x‖ + a/2 * ‖x‖ by ring, Real.exp_add]
    ring
  have hm (w : B) (n : ℕ) :
      Integrable (fun x => g x * ⟪x,w⟫^n) ∧ (∫ x, g x * ⟪x,w⟫^n) = 0 := by
    have h := (atom_regular ha w 0 n).weighted
    have eq : (fun x => g x * ⟪x,w⟫^n) =
        fun x => weight x * atom a w 0 n x * z x := by
      funext x
      simp only [g, atom, radial, pow_zero, one_mul]
      ring
    rw [eq]
    exact ⟨h.integrable_mul (Lp.memLp z), (asL_pair h z).symm.trans (hz w n)⟩
  have he := moments_zero hg (show 0 < a/2 by positivity) hsmall hm
  apply Lp.ext
  filter_upwards [he,not_zero,Lp.coeFn_zero ℝ 2 (volume : Measure B)] with x hx hx' h0x
  rw [h0x]
  have hpos : 0 < weight x * Real.exp (-a * ‖x‖) := by
    have hn := norm_pos_iff.mpr hx'
    unfold weight
    positivity
  exact (mul_eq_zero.mp hx).resolve_left hpos.ne'

end Dense

section Cut

open MeasureTheory
open scoped Topology

def ballCut : ContDiffBump (0 : B) := ⟨1, 2, by norm_num, by norm_num⟩

def shrink (t : ℝ) : B → ℝ := ballCut ∘ (t • (id : B → B))

def cut (n : ℕ) : B → ℝ := shrink ((n : ℝ) + 1)⁻¹ - shrink ((n : ℝ) + 1)

lemma ball_C1 : ContDiff ℝ 1 ⇑ballCut := ballCut.contDiff (n := 1)

lemma shrink_C1 (t : ℝ) : ContDiff ℝ 1 (shrink t) :=
  ball_C1.comp (contDiff_const.smul contDiff_id)

lemma cut_C1 (n : ℕ) : ContDiff ℝ 1 (cut n) := (shrink_C1 _).sub (shrink_C1 _)

lemma shrink_one {x : B} {t : ℝ} (h : |t| * ‖x‖ < 1) :
    shrink t =ᶠ[𝓝 x] (fun _ => 1) := by
  have hh := (continuous_const.mul continuous_norm).continuousAt.eventually
    (gt_mem_nhds h)
  filter_upwards [hh] with y hy
  apply ballCut.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Pi.smul_apply, id_eq, norm_smul, Real.norm_eq_abs]
  exact le_of_lt hy

lemma shrink_vanish {x : B} {t : ℝ} (h : 2 < |t| * ‖x‖) :
    shrink t =ᶠ[𝓝 x] (fun _ => 0) := by
  have hh := (continuous_const.mul continuous_norm).continuousAt.eventually
    (lt_mem_nhds h)
  filter_upwards [hh] with y hy
  apply ballCut.zero_of_le_dist
  rw [dist_zero_right, Pi.smul_apply, id_eq, norm_smul, Real.norm_eq_abs]
  exact le_of_lt hy

lemma shrink_compact {t : ℝ} (ht : 0 < t) : HasCompactSupport (shrink t) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : B) (2/t))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact (shrink_vanish (x := x) (t := t) (by
    rw [abs_of_pos ht, mul_comm]
    exact (div_lt_iff₀ ht).mp hx)).eq_of_nhds

lemma cut_compact (n : ℕ) : HasCompactSupport (cut n) :=
  (shrink_compact (by positivity : 0 < ((n:ℝ)+1)⁻¹)).sub
    (shrink_compact (by positivity : 0 < (n:ℝ)+1))

lemma cut_zero (n : ℕ) : cut n =ᶠ[𝓝 0] (fun _ => 0) := by
  have e (t : ℝ) : shrink t =ᶠ[𝓝 0] (fun _ => 1) := shrink_one (by simp)
  filter_upwards [e ((n:ℝ)+1)⁻¹, e ((n:ℝ)+1)] with y h k
  simp only [cut, Pi.sub_apply, h, k, sub_self]

set_option maxHeartbeats 800000 in
lemma cut_one {x : B} (hx : x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, cut n =ᶠ[𝓝 x] (fun _ => 1) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_gt_atTop ‖x‖),
    hh.eventually (eventually_gt_atTop (2/‖x‖))] with n hn hm
  have h : 0 < (n:ℝ)+1 := by positivity
  have hi := shrink_one (x := x) (t := ((n:ℝ)+1)⁻¹) (by
    rw [abs_of_pos (inv_pos.mpr h), inv_mul_lt_iff₀ h, mul_one]
    exact hn)
  have ho := shrink_vanish (x := x) (t := (n:ℝ)+1) (by
    rw [abs_of_pos h]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hm)
  filter_upwards [hi,ho] with y hy hy'
  simp only [cut, Pi.sub_apply, hy, hy', sub_zero]

lemma cut_le (n : ℕ) (x : B) : ‖cut n x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  have h (t : ℝ) : 0 ≤ shrink t x ∧ shrink t x ≤ 1 := ⟨ballCut.nonneg, ballCut.le_one⟩
  simp only [cut, Pi.sub_apply]
  constructor <;> linarith [h ((n:ℝ)+1)⁻¹,h ((n:ℝ)+1)]

set_option maxHeartbeats 800000 in
lemma shrink_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (x : B),
      ‖fderiv ℝ (shrink t) x‖ * ‖x‖ ≤ M := by
  have hc : Continuous (fun y : B => ‖fderiv ℝ ⇑ballCut y‖ * ‖y‖) :=
    (ball_C1.continuous_fderiv one_ne_zero).norm.mul continuous_norm
  have hs : HasCompactSupport (fun y : B => ‖fderiv ℝ ⇑ballCut y‖ * ‖y‖) := by
    refine (ballCut.hasCompactSupport.fderiv ℝ).mono ?_
    intro y hy h
    exact hy (by simp [show fderiv ℝ ⇑ballCut y = 0 from h])
  obtain ⟨M,hM⟩ := hc.bounded_above_of_compact_support hs
  refine ⟨M, (norm_nonneg _).trans (hM 0), ?_⟩
  intro t x
  have ht : DifferentiableAt ℝ (t • (id : B → B)) x :=
    (differentiableAt_id.const_smul _)
  rw [shrink, fderiv_comp x (ball_C1.differentiable one_ne_zero _) ht,
    fderiv_const_smul differentiableAt_id, fderiv_id]
  have H := hM (t • x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_smul] at H
  rw [Pi.smul_apply, id_eq]
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, mul_assoc]
  exact H

set_option maxHeartbeats 800000 in
lemma cut_deriv_bound (v : B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : B), x ≠ 0 →
      ‖fderiv ℝ (cut n) x v‖ ≤ C / ‖x‖ := by
  obtain ⟨M,hM,h⟩ := shrink_deriv_bound
  refine ⟨(M+M)*‖v‖, by positivity, ?_⟩
  intro n x hx
  rw [le_div_iff₀ (norm_pos_iff.mpr hx)]
  have hh : ‖fderiv ℝ (cut n) x‖ * ‖x‖ ≤ M+M := by
    rw [cut, fderiv_sub ((shrink_C1 _).differentiable one_ne_zero _)
      ((shrink_C1 _).differentiable one_ne_zero _)]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (h _ _) (h _ _)
  refine (mul_le_mul_of_nonneg_right ((fderiv ℝ (cut n) x).le_opNorm v) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Functions smooth off the origin with one chosen directional derivative. -/
def Trial (u d : B → ℝ) (v : B) : Prop :=
  Regular u ∧ MemLp d 2 ∧ ∀ x, x ≠ 0 →
    ContDiffAt ℝ 1 u x ∧ fderiv ℝ u x v = d x

def Weak (f g : B → ℝ) (v : B) : Prop :=
  ∀ p : B → ℝ, ContDiff ℝ 1 p → HasCompactSupport p →
    (∫ x, f x * fderiv ℝ p x v) = -∫ x, g x * p x

variable {u d f g : B → ℝ} {v : B}

lemma Trial.cut_C1' (hu : Trial u d v) (n : ℕ) : ContDiff ℝ 1 (cut n * u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [cut_zero n] with y hy
    rw [Pi.mul_apply, hy, zero_mul]
  exact (cut_C1 n).contDiffAt.mul (hu.2.2 x hx).1

set_option maxHeartbeats 800000 in
lemma Trial.cut_deriv (hu : Trial u d v) {C : ℝ}
    (hc : ∀ (n : ℕ) (x : B), x ≠ 0 → ‖fderiv ℝ (cut n) x v‖ ≤ C / ‖x‖)
    (n : ℕ) (x : B) (hx : x ≠ 0) :
    ‖fderiv ℝ (cut n * u) x v‖ ≤ ‖d x‖ + C * ‖u x / ‖x‖‖ := by
  obtain ⟨ht, he⟩ := hu.2.2 x hx
  rw [fderiv_mul ((cut_C1 _).differentiable one_ne_zero _) (ht.differentiableAt one_ne_zero),
    add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_le _ _)
  · rw [norm_mul, norm_div, norm_norm]
    refine (mul_le_mul_of_nonneg_left (hc n x hx) (norm_nonneg _)).trans ?_
    exact le_of_eq (by ring)

end Cut

section Extend

open MeasureTheory
open scoped Topology
variable {u d f g : B → ℝ} {v : B}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma Weak.extend (hf : MemLp f 2) (hg : MemLp g 2)
    (h : Weak f g v) (hu : Trial u d v) :
    (∫ x, f x * d x) = -∫ x, g x * u x := by
  obtain ⟨C,_,hc⟩ := cut_deriv_bound v
  have ha (n : ℕ) : Continuous fun x => fderiv ℝ (cut n * u) x v :=
    ((hu.cut_C1' n).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : Tendsto (fun n : ℕ => ∫ x, f x * fderiv ℝ (cut n * u) x v) atTop
      (𝓝 (∫ x, f x * d x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖f x‖ * (‖d x‖ + C * ‖u x / ‖x‖‖))
      (fun n => hf.aestronglyMeasurable.mul (ha n).aestronglyMeasurable) ?_ ?_ ?_
    · exact hf.norm.integrable_mul (hu.2.1.norm.add (hu.1.2.norm.const_mul C))
    · intro n
      filter_upwards [not_zero] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hu.cut_deriv hc n x hx) (norm_nonneg _)
    · filter_upwards [not_zero] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [cut_one hx] with n hn
      have he : cut n * u =ᶠ[𝓝 x] u := by
        filter_upwards [hn] with y hy
        rw [Pi.mul_apply, hy, one_mul]
      rw [he.fderiv_eq, (hu.2.2 x hx).2]
  have hr : Tendsto (fun n : ℕ => ∫ x, g x * (cut n * u) x) atTop
      (𝓝 (∫ x, g x * u x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖u x‖)
      (fun n => hg.aestronglyMeasurable.mul (hu.cut_C1' n).continuous.aestronglyMeasurable)
      (hg.norm.integrable_mul hu.1.1.norm) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Pi.mul_apply, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (cut_le _ _))
        (norm_nonneg _)
    · filter_upwards [not_zero] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [cut_one hx] with n hn
      rw [Pi.mul_apply, hn.eq_of_nhds, one_mul]
  have hlim : (fun n : ℕ => ∫ x, f x * fderiv ℝ (cut n * u) x v) =
      fun n : ℕ => -∫ x, g x * (cut n * u) x := by
    funext n
    exact h _ (hu.cut_C1' n) (cut_compact n).mul_right
  rw [hlim] at hl
  exact tendsto_nhds_unique hl hr.neg

set_option maxHeartbeats 800000 in
lemma smooth_weak {p : B → ℝ} (hp : ContDiff ℝ 1 p) (hpc : HasCompactSupport p) (v : B) :
    MemLp p 2 ∧ MemLp (fun x => fderiv ℝ p x v) 2 ∧ Weak p (fun x => fderiv ℝ p x v) v := by
  have hx {q : B → ℝ} (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) :
      MemLp (fun x => fderiv ℝ q x v) 2 := by
    apply ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
    apply (hc.fderiv ℝ).mono
    intro x h he
    exact h (by simp [show fderiv ℝ q x = 0 from he])
  have h := hp.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hpc
  refine ⟨h, hx hp hpc, ?_⟩
  intro q hq hqc
  have hq' := hq.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hqc
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ((hx hp hpc).integrable_mul hq')
    (h.integrable_mul (hx hq hqc)) (h.integrable_mul hq')
    (fun x _ => hp.differentiable one_ne_zero x) (fun x _ => hq.differentiable one_ne_zero x)

lemma Trial.weak (hu : Trial u d v) : Weak u d v := by
  intro p hp hc
  obtain ⟨hp',hd,h⟩ := smooth_weak hp hc v
  have eq := h.extend hp' hd hu
  simp_rw [mul_comm (p _), mul_comm (fderiv ℝ p _ v)] at eq
  rw [eq, neg_neg]

end Extend

section Axis

open MeasureTheory

def axis (j : Fin 3) : B := EuclideanSpace.single j 1
def ray (x : B) (j : Fin 3) (t : ℝ) : B := x + t • axis j
def component (j : Fin 3) (x : B) := x j / ‖x‖

lemma axis_eval (j : Fin 3) (x : B) : ⟪axis j,x⟫ = x j := by
  simp [axis, EuclideanSpace.inner_single_left]

lemma axis_eval' (j : Fin 3) (x : B) : ⟪x,axis j⟫ = x j := by
  rw [real_inner_comm, axis_eval]

lemma axis_self (j : Fin 3) : axis j j = 1 := by simp [axis]

lemma component_bound (j : Fin 3) (x : B) : ‖component j x‖ ≤ 1 := by
  rw [component, norm_div, norm_norm]
  by_cases h : x = 0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le _ _)

@[simp] lemma ray_zero (x : B) (j : Fin 3) : ray x j 0 = x := by simp [ray]

lemma ray_has (x : B) (j : Fin 3) : HasDerivAt (ray x j) (axis j) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x
  rw [one_smul] at h
  exact h

lemma ray_coord (x : B) (j : Fin 3) (w : B) :
    HasDerivAt (fun t => ⟪ray x j t,w⟫) (w j) 0 := by
  simpa only [inner_zero_right, zero_add, axis_eval] using
    (ray_has x j).inner ℝ (hasDerivAt_const (0:ℝ) w)

lemma ray_fderiv (x : B) (j : Fin 3) {f : B → ℝ}
    (h : ContDiffAt ℝ 1 f x) : HasDerivAt (fun t => f (ray x j t)) (fderiv ℝ f x (axis j)) 0 := by
  have ht : DifferentiableAt ℝ f (ray x j 0) := by
    rw [ray_zero]
    exact h.differentiableAt one_ne_zero
  have ha := ht.hasFDerivAt.comp_hasDerivAt (0:ℝ) (ray_has x j)
  rw [ray_zero] at ha
  exact ha

set_option maxHeartbeats 800000 in
lemma ray_norm {x : B} (hx : x ≠ 0) (j : Fin 3) :
    HasDerivAt (fun t => ‖ray x j t‖) (component j x) 0 := by
  have hd := ray_fderiv x j (f := fun y => ‖y‖) (contDiffAt_norm ℝ hx)
  have he := (hd.pow 2).unique (ray_has x j).norm_sq
  rw [ray_zero, axis_eval'] at he
  norm_num at he
  have hn := norm_pos_iff.mpr hx
  rwa [component, show x j / ‖x‖ = fderiv ℝ (fun y : B => ‖y‖) x (axis j) by
    apply (div_eq_iff hn.ne').mpr
    linarith]

set_option maxHeartbeats 800000 in
lemma ray_component {x : B} (hx : x ≠ 0) (j : Fin 3) :
    HasDerivAt (fun t => component j (ray x j t)) ((1 - component j x ^ 2) / ‖x‖) 0 := by
  have hc : HasDerivAt (fun t => ray x j t j) (1:ℝ) 0 := by
    simpa only [axis_eval', axis_self] using ray_coord x j (axis j)
  have h := hc.div (ray_norm hx j) (by simpa using hx)
  rw [ray_zero] at h
  convert! h using 1
  have hn := norm_pos_iff.mpr hx
  unfold component
  field_simp

lemma sum_coord (x w : B) : ∑ i, x i * w i = ⟪x,w⟫ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

lemma sum_sq (x : B) : ∑ i, x i ^ 2 = ‖x‖^2 := by
  simp_rw [sq (x _)]
  rw [sum_coord, real_inner_self_eq_norm_sq]

lemma sum_component_sq {x : B} (hx : x ≠ 0) : ∑ i, component i x ^ 2 = 1 := by
  simp_rw [component, div_pow]
  rw [← Finset.sum_div, sum_sq, div_self (by positivity)]

lemma sum_component (x w : B) : ∑ i, component i x * w i = ⟪x,w⟫ / ‖x‖ := by
  simp_rw [component, div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_coord]

end Axis

section Diff

open MeasureTheory

def slope (a : ℝ) (w : B) (k m : ℕ) (x : B) :=
  (k:ℝ) * atom a w (k-1) m x - a * atom a w k m x

def grad (a : ℝ) (w : B) (k m : ℕ) (j : Fin 3) (x : B) :=
  component j x * slope a w k m x + (m:ℝ) * w j * atom a w k (m-1) x

def second (a : ℝ) (w : B) (k m : ℕ) (j : Fin 3) (x : B) :=
  (1-component j x ^ 2) * (slope a w k m x / ‖x‖) +
    component j x * ((k:ℝ) * grad a w (k-1) m j x - a * grad a w k m j x) +
    (m:ℝ) * w j * grad a w k (m-1) j x

variable {x : B}

lemma atom_ray (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) (j : Fin 3) :
    HasDerivAt (fun t => atom a w k m (ray x j t)) (grad a w k m j x) 0 := by
  have hr := ray_norm hx j
  have hd := ((hr.pow k).mul ((hr.const_mul (-a)).exp)).mul ((ray_coord x j w).pow m)
  simp only [ray_zero, Pi.pow_apply, Pi.mul_apply] at hd
  convert! hd using 1
  unfold grad slope atom radial
  ring

set_option maxHeartbeats 800000 in
lemma grad_ray (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) (j : Fin 3) :
    HasDerivAt (fun t => grad a w k m j (ray x j t)) (second a w k m j x) 0 := by
  have hs := ((atom_ray hx a w (k-1) m j).const_mul (k:ℝ)).sub
    ((atom_ray hx a w k m j).const_mul a)
  have hd := ((ray_component hx j).mul hs).add
    ((atom_ray hx a w k (m-1) j).const_mul ((m:ℝ)*w j))
  simp only [ray_zero, Pi.sub_apply] at hd
  convert! hd using 1
  unfold second slope
  ring

lemma atom_C1 (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) :
    ContDiffAt ℝ 1 (atom a w k m) x := by
  have hr : ContDiffAt ℝ 1 (fun y : B => ‖y‖) x := contDiffAt_norm ℝ hx
  exact ((hr.pow k).mul ((contDiffAt_const.mul hr).exp)).mul
    ((contDiffAt_id.inner ℝ contDiffAt_const).pow m)

lemma grad_C1 (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) (j : Fin 3) :
    ContDiffAt ℝ 1 (grad a w k m j) x := by
  have hc : ContDiffAt ℝ 1 (component j) x :=
    ((EuclideanSpace.proj j : B →L[ℝ] ℝ).contDiff.contDiffAt).div
      (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx)
  exact (hc.mul ((contDiffAt_const.mul (atom_C1 hx a w (k-1) m)).sub
    (contDiffAt_const.mul (atom_C1 hx a w k m)))).add
    (contDiffAt_const.mul (atom_C1 hx a w k (m-1)))

end Diff

section Reg

open MeasureTheory

variable {u v : B → ℝ}

lemma Regular.mul (h : Regular u) (c : ℝ) : Regular (fun x => c * u x) := by
  refine ⟨h.1.const_mul c, ?_⟩
  simp_rw [mul_div_assoc]
  exact h.2.const_mul c

lemma Regular.plus (h : Regular u) (hv : Regular v) : Regular (fun x => u x + v x) := by
  refine ⟨h.1.add hv.1, ?_⟩
  simp_rw [add_div]
  exact h.2.add hv.2

lemma Regular.minus (h : Regular u) (hv : Regular v) : Regular (fun x => u x - v x) := by
  refine ⟨h.1.sub hv.1, ?_⟩
  simp_rw [sub_div]
  exact h.2.sub hv.2

lemma component_meas (j : Fin 3) : Measurable (component j) :=
  (EuclideanSpace.proj j : B →L[ℝ] ℝ).measurable.div measurable_id.norm

lemma component_L2 (h : MemLp u 2) (j : Fin 3) : MemLp (fun x => component j x * u x) 2 := by
  apply h.mono ((component_meas j).aestronglyMeasurable.mul h.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (component_bound j x)

lemma Regular.component_mul (h : Regular u) (j : Fin 3) :
    Regular (fun x => component j x * u x) := by
  refine ⟨component_L2 h.1 j, ?_⟩
  simp_rw [mul_div_assoc]
  exact component_L2 h.2 j

variable {a : ℝ}

lemma slope_reg (ha : 0 < a) (w : B) (k m : ℕ) : Regular (slope a w k m) :=
  ((atom_regular ha w (k-1) m).mul k).minus ((atom_regular ha w k m).mul a)

lemma grad_reg (ha : 0 < a) (w : B) (k m : ℕ) (j : Fin 3) : Regular (grad a w k m j) :=
  ((slope_reg ha w k m).component_mul j).plus ((atom_regular ha w k (m-1)).mul (m * w j))

lemma second_mem (ha : 0 < a) (w : B) (k m : ℕ) (j : Fin 3) : MemLp (second a w k m j) 2 := by
  have hs := (slope_reg ha w k m).2
  have h1 : MemLp (fun x => (1-component j x ^ 2) * (slope a w k m x / ‖x‖)) 2 := by
    simp_rw [sub_mul, one_mul, sq, mul_assoc]
    exact hs.sub (component_L2 (component_L2 hs j) j)
  have h2 := component_L2 (((grad_reg ha w (k-1) m j).1.const_mul (k:ℝ)).sub
    ((grad_reg ha w k m j).1.const_mul a)) j
  exact (h1.add h2).add ((grad_reg ha w k (m-1) j).1.const_mul ((m:ℝ) * w j))

lemma atom_trial (ha : 0 < a) (w : B) (k m : ℕ) (j : Fin 3) :
    Trial (atom a w k m) (grad a w k m j) (axis j) := by
  refine ⟨atom_regular ha w k m, (grad_reg ha w k m j).1, ?_⟩
  intro x hx
  have hc := atom_C1 hx a w k m
  exact ⟨hc, (ray_fderiv x j hc).unique (atom_ray hx a w k m j)⟩

lemma grad_trial (ha : 0 < a) (w : B) (k m : ℕ) (j : Fin 3) :
    Trial (grad a w k m j) (second a w k m j) (axis j) := by
  refine ⟨grad_reg ha w k m j, second_mem ha w k m j, ?_⟩
  intro x hx
  have hc := grad_C1 hx a w k m j
  exact ⟨hc, (ray_fderiv x j hc).unique (grad_ray hx a w k m j)⟩

end Reg

section Lap

lemma radial_next (a : ℝ) (w : B) (k m : ℕ) (x : B) :
    atom a w (k+1) m x = ‖x‖ * atom a w k m x := by
  unfold atom radial
  rw [pow_succ]
  ring

lemma linear_next (a : ℝ) (w : B) (k m : ℕ) (x : B) :
    atom a w k (m+1) x = ⟪x,w⟫ * atom a w k m x := by
  unfold atom
  rw [pow_succ]
  ring

lemma radial_slope (a : ℝ) (w : B) (k m : ℕ) (x : B) :
    ‖x‖ * slope a w k m x = ((k:ℝ) - a*‖x‖) * atom a w k m x := by
  unfold slope
  cases k with
  | zero => simp; ring
  | succ k => rw [Nat.add_sub_cancel, radial_next]; ring

lemma angular_lower (a : ℝ) (w : B) (k m : ℕ) (x : B) :
    (m:ℝ) * ⟪x,w⟫ * atom a w k (m-1) x = (m:ℝ) * atom a w k m x := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, linear_next]; ring

lemma slope_lower (a : ℝ) (w : B) (k m : ℕ) (x : B) :
    (m:ℝ) * ⟪x,w⟫ * slope a w k (m-1) x = (m:ℝ) * slope a w k m x := by
  unfold slope
  linear_combination (k:ℝ) * angular_lower a w (k-1) m x - a * angular_lower a w k m x

set_option maxHeartbeats 800000 in
lemma grad_axis_sum {x : B} (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) :
    ‖x‖ * (∑ j, component j x * grad a w k m j x) =
      ‖x‖ * slope a w k m x + (m:ℝ) * atom a w k m x := by
  have eq (j : Fin 3) : component j x * grad a w k m j x =
      component j x ^ 2 * slope a w k m x +
        (component j x * w j) * ((m:ℝ) * atom a w k (m-1) x) := by unfold grad; ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_component_sq hx,
    sum_component, one_mul, mul_add]
  congr 1
  rw [← angular_lower a w k m x]
  have hn := norm_pos_iff.mpr hx
  field_simp

set_option maxHeartbeats 800000 in
lemma grad_pole_sum {x : B} (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) :
    ‖x‖ * (∑ j, w j * grad a w k m j x) =
      ⟪x,w⟫ * slope a w k m x + (m:ℝ) * ‖w‖^2 * atom a w (k+1) (m-1) x := by
  have eq (j : Fin 3) : w j * grad a w k m j x =
      (component j x * w j) * slope a w k m x + w j ^ 2 * ((m:ℝ) * atom a w k (m-1) x) := by
    unfold grad; ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_component,
    sum_sq, radial_next, mul_add]
  have hn := norm_pos_iff.mpr hx
  rw [← mul_assoc ‖x‖ (⟪x,w⟫ / ‖x‖), mul_div_cancel₀ _ hn.ne']
  ring

def downA (k m : ℕ) : ℝ := (k:ℝ)*(k+1+2*(m:ℝ))
def downB (w : B) (m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)*‖w‖^2

set_option maxHeartbeats 800000 in
lemma second_sum {x : B} (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) :
    ‖x‖ * (∑ j, second a w k m j x) =
      2 * slope a w k m x +
      (k:ℝ) * (‖x‖ * slope a w (k-1) m x + (m:ℝ) * atom a w (k-1) m x) -
      a * (‖x‖ * slope a w k m x + (m:ℝ) * atom a w k m x) +
      (m:ℝ) * (⟪x,w⟫ * slope a w k (m-1) x + ((m-1:ℕ):ℝ) * ‖w‖^2 * atom a w (k+1) (m-1-1) x) := by
  have e (j : Fin 3) :
      second a w k m j x =
        (1-component j x ^ 2) * (slope a w k m x / ‖x‖) +
        (k:ℝ) * (component j x * grad a w (k-1) m j x) -
        a * (component j x * grad a w k m j x) +
        (m:ℝ) * (w j * grad a w k (m-1) j x) := by unfold second; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_component_sq hx]
  have hsum : (∑ _j : Fin 3, (1:ℝ)) = 3 := by simp
  rw [hsum, ← grad_axis_sum hx a w (k-1) m, ← grad_axis_sum hx a w k m,
    ← grad_pole_sum hx a w k (m-1)]
  have hn := norm_pos_iff.mpr hx
  field_simp
  ring

lemma down_nat (m : ℕ) : (m:ℝ) * ((m-1:ℕ):ℝ) = (m:ℝ)*((m:ℝ)-1) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, Nat.cast_succ, add_sub_cancel_right]

set_option maxHeartbeats 800000 in
lemma trace_identity {x : B} (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) :
    ‖x‖ * (∑ j, second a w k m j x) =
      (a^2*‖x‖-2*a*((k:ℝ)+m+1))*atom a w k m x +
      downA k m * atom a w (k-1) m x +
      downB w m * atom a w (k+1) (m-1-1) x := by
  rw [second_sum hx, radial_slope, radial_slope, mul_add (m:ℝ) (⟪x,w⟫ * _),
    ← mul_assoc (m:ℝ) ⟪x,w⟫, slope_lower]
  have er : (k:ℝ)*‖x‖*atom a w (k-1) m x = (k:ℝ)*atom a w k m x := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, radial_next]; ring
  unfold slope downA downB
  linear_combination
    atom a w (k-1) m x * down_nat k +
    ‖w‖^2 * atom a w (k+1) (m-1-1) x * down_nat m - a * er

/-- A triangular action of the shifted hydrogen Hamiltonian on powers
of radius times powers of a linear form. The last two terms have lower
total degree whenever their coefficients are nonzero. -/
lemma shifted_identity {x : B} (hx : x ≠ 0) (a : ℝ) (w : B) (k m : ℕ) :
    a^2 * atom a w k m x - (∑ j, second a w k m j x) =
      2*a*((k:ℝ)+m+1) * (atom a w k m x / ‖x‖) -
        (downA k m * (atom a w (k-1) m x / ‖x‖) +
         downB w m * (atom a w (k+1) (m-1-1) x / ‖x‖)) := by
  have hn := norm_pos_iff.mpr hx
  field_simp
  linarith only [trace_identity hx a w k m]

end Lap

section Pair

open MeasureTheory

abbrev D := Fin 3 → B → ℝ
abbrev V := PiLp 2 (fun _ : Option (Fin 3) => L)
abbrev VectorPair := V × L

structure Domain (f : B → ℝ) (g : D) : Prop where
  m : MemLp f 2
  d : ∀ j, MemLp (g j) 2
  w : MemLp (fun x => weight x * f x) 2
  weak : ∀ j, Weak f (g j) (axis j)

def pack (a : ℝ) (f : B → ℝ) (g : D) : VectorPair :=
  (WithLp.toLp 2 (fun i => i.elim (a • asL f) (fun j => asL (g j))), W f)

def graph (a : ℝ) : Submodule ℝ VectorPair :=
  Submodule.span ℝ {p | ∃ f g, Domain f g ∧ p = pack a f g}

lemma graph_mem (a : ℝ) {f : B → ℝ} {g : D} (hf : Domain f g) :
    pack a f g ∈ graph a := Submodule.subset_span ⟨f,g,hf,rfl⟩

def node (a b : ℝ) (w : B) (k m : ℕ) : VectorPair :=
  pack a (atom b w k m) (grad b w k m)

lemma atom_domain {b : ℝ} (hb : 0 < b) (w : B) (k m : ℕ) :
    Domain (atom b w k m) (grad b w k m) :=
  ⟨(atom_regular hb w k m).1, fun j => (grad_reg hb w k m j).1,
    (atom_regular hb w k m).weighted, fun j => (atom_trial hb w k m j).weak⟩

lemma node_mem (a : ℝ) {b : ℝ} (hb : 0 < b) (w : B) (k m : ℕ) :
    node a b w k m ∈ graph a := graph_mem a (atom_domain hb w k m)

variable {f u : B → ℝ} {g d : D}

lemma first_inner (a : ℝ) (hu : Domain u d) (hf : Domain f g) :
    ⟪(pack a u d).1,(pack a f g).1⟫ =
      a^2 * (∫ x, u x * f x) + ∑ j, ∫ x, d j x * g j x := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp only [pack, WithLp.ofLp_toLp, Option.elim_none, Option.elim_some,
    real_inner_smul_left, real_inner_smul_right, asL_inner hu.m hf.m,
    fun j => asL_inner (hu.d j) (hf.d j)]
  ring

lemma second_inner (a : ℝ) (hu : Domain u d) (hf : Domain f g) :
    ⟪(pack a u d).2,(pack a f g).2⟫ = ∫ x, u x / ‖x‖ * f x :=
  strength hu.w hf.w

lemma form_norm (a : ℝ) (hf : Domain f g) :
    ‖(pack a f g).1‖^2 = a^2 * (∫ x, (f x)^2) + ∑ j, ∫ x, (g j x)^2 := by
  rw [← real_inner_self_eq_norm_sq, first_inner a hf hf]
  simp only [sq]

lemma w_norm (a : ℝ) (hf : Domain f g) :
    ‖(pack a f g).2‖^2 = ∫ x, (f x)^2 / ‖x‖ := by
  rw [← real_inner_self_eq_norm_sq, second_inner a hf hf]
  simp only [div_mul_eq_mul_div, sq]

lemma grad_parts {b : ℝ} (hb : 0 < b) (w : B) (k m : ℕ) (j : Fin 3)
    (hf : Domain f g) :
    (∫ x, grad b w k m j x * g j x) = -(∫ x, second b w k m j x * f x) := by
  have e := (hf.weak j).extend hf.m (hf.d j) (grad_trial hb w k m j)
  simp_rw [mul_comm (f _), mul_comm (g j _)] at e
  rw [e, neg_neg]

end Pair

section Node

open MeasureTheory

variable {f : B → ℝ} {g : D}

lemma sum_second {b : ℝ} (hb : 0 < b) (w : B) (k m : ℕ)
    (hf : Domain f g) :
    Integrable (fun x => (∑ j, second b w k m j x) * f x) ∧
    ((∑ j, ∫ x, grad b w k m j x * g j x) = - ∫ x, (∑ j, second b w k m j x) * f x) := by
  have h (j : Fin 3) : Integrable (fun x => second b w k m j x * f x) :=
    (second_mem hb w k m j).integrable_mul hf.m
  simp_rw [Finset.sum_mul, fun j => grad_parts hb w k m j hf]
  exact ⟨integrable_finsetSum _ (fun j _ => h j), by
    rw [integral_finsetSum _ (fun j _ => h j), Finset.sum_neg_distrib]⟩

set_option maxHeartbeats 800000 in
lemma node_pair (a : ℝ) {b : ℝ} (hb : 0 < b) (w : B) (k m : ℕ) (hf : Domain f g) :
    ⟪(node a b w k m).1,(pack a f g).1⟫ =
      (a^2 - b^2) * (∫ x, atom b w k m x * f x) +
      rate (2*b) (k+m) * ⟪(node a b w k m).2,(pack a f g).2⟫ -
        (downA k m * ⟪(node a b w (k-1) m).2,(pack a f g).2⟫ +
          downB w m * ⟪(node a b w (k+1) (m-1-1)).2,(pack a f g).2⟫) := by
  have h₀ : Integrable (fun x => atom b w k m x * f x) :=
    (atom_regular hb w k m).1.integrable_mul hf.m
  have h (l s : ℕ) : Integrable (fun x => atom b w l s x / ‖x‖ * f x) :=
    (atom_regular hb w l s).2.integrable_mul hf.m
  obtain ⟨hd,hs⟩ := sum_second hb w k m hf
  unfold node
  rw [first_inner a (atom_domain hb w k m) hf, hs, ← sub_eq_add_neg,
    second_inner a (atom_domain hb w k m) hf, second_inner a (atom_domain hb w (k-1) m) hf,
    second_inner a (atom_domain hb w (k+1) (m-1-1)) hf]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul]
  have h1 := h₀.const_mul (a^2 - b^2)
  have h2 := (h k m).const_mul (rate (2*b) (k+m))
  have h3 := (h (k-1) m).const_mul (downA k m)
  have h4 := (h (k+1) (m-1-1)).const_mul (downB w m)
  rw [← integral_sub (h₀.const_mul (a^2)) hd, ← integral_add h1 h2,
    ← integral_add h3 h4]
  refine Eq.trans ?_ (integral_sub (h1.add h2) (h3.add h4))
  refine integral_congr_ae ?_
  filter_upwards [not_zero] with x hx
  simp only [rate, Nat.cast_add]
  linear_combination f x * shifted_identity hx b w k m

def lowerNode (a : ℝ) (w : B) (k m : ℕ) : VectorPair :=
  downA k m • node a a w (k-1) m + downB w m • node a a w (k+1) (m-1-1)

set_option maxHeartbeats 800000 in
lemma node_relation {a : ℝ} (ha : 0 < a) (w : B) (k m : ℕ) :
    ∀ y ∈ graph a, ⟪(node a a w k m).1,y.1⟫ =
      rate (2*a) (k+m) * ⟪(node a a w k m).2,y.2⟫ - ⟪(lowerNode a w k m).2,y.2⟫ := by
  intro y hy
  unfold graph at hy
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,d,hu,rfl⟩ := hv
    rw [node_pair a ha w k m hu, sub_self, zero_mul, zero_add,
      lowerNode, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hx, hy]
    ring
  | smul r x _ hx =>
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, hx]
    ring

end Node

section Modes

open MeasureTheory

def first (a : ℝ) := node a a 0 0 0

lemma first_mode {a : ℝ} (ha : 0 < a) :
    first a ∈ mode (graph a) (rate (2*a) 0) := by
  refine ⟨node_mem a ha _ _ _, ?_⟩
  intro y hy
  simpa only [first, lowerNode, downA, downB, Nat.cast_zero, Nat.add_zero, zero_mul,
    zero_smul, zero_add, Prod.snd_zero, inner_zero_left, sub_zero] using
    node_relation ha 0 0 0 y hy

lemma first_eq (a : ℝ) (w : B) : node a a w 0 0 = first a := by
  have e (v : B) : atom a v 0 0 = fun x => Real.exp (-a * ‖x‖) := by
    funext x
    simp [atom, radial]
  have h : grad a w 0 0 = grad a 0 0 0 := by
    funext j x
    simp [grad, slope, e]
  rw [first, node, node, h, e w, e 0]

set_option maxHeartbeats 800000 in
lemma node_layer {a : ℝ} (ha : 0 < a) (w : B) (k m : ℕ) :
    node a a w k m ∈ layers (graph a) (2*a) (first a) (k+m) := by
  suffices h : ∀ n k m, k + m = n →
      node a a w k m ∈ layers (graph a) (2*a) (first a) n by exact h _ _ _ rfl
  intro n
  induction n with
  | zero =>
    intro k m hkm
    have hk : k = 0 := by omega
    have hm : m = 0 := by omega
    rw [hk,hm,first_eq,layers]
    exact Submodule.mem_span_singleton_self _
  | succ n ih =>
    intro k m hkm
    let S := layers (graph a) (2*a) (first a) n
    have hd : lowerNode a w k m ∈ S := by
      apply S.add_mem
      · by_cases hk : k = 0
        · simp [hk,downA]
        exact S.smul_mem _ (ih (k-1) m (by omega))
      · by_cases hm : m < 2
        · rcases (show m = 0 ∨ m = 1 by omega) with h|h <;> simp [h,downB]
        exact S.smul_mem _ (ih (k+1) (m-1-1) (by omega))
    apply layers_step (by positivity) (first_mode ha) (node_mem a ha w k m) hd
    rw [← hkm]
    exact node_relation ha w k m

lemma full_system {a : ℝ} (ha : 0 < a) :
    CompleteModes (graph a) (2*a) (first a) := by
  intro z hz
  apply weights_total ha z
  intro w m
  exact hz _ _ (node_layer ha w 0 m)

end Modes

section Ground

open MeasureTheory

def base (c : ℝ) := atom c 0 0 0
def amp (c : ℝ) := Real.sqrt (c^3 / Real.pi)
def ground (c : ℝ) (x : B) := amp c * base c x
def groundPair (a : ℝ) := amp (2*a) • node a (2*a) 0 0 0

lemma base_eq (c : ℝ) : base c = fun x => Real.exp (-c * ‖x‖) := by
  funext x
  simp [base,atom,radial]

lemma ground_eq (c : ℝ) : ground c = fun x => amp c * Real.exp (-c * ‖x‖) := by
  funext x
  rw [ground, base_eq]

lemma base_norm {c : ℝ} (hc : 0 < c) :
    (amp c)^2 * (∫ x, base c x * base c x) = 1 := by
  rw [amp, Real.sq_sqrt (by positivity), base_eq]
  simp_rw [← sq]
  rw [radial_normalization hc]
  field_simp

lemma ground_norm {c : ℝ} (hc : 0 < c) :
    (∫ x, ground c x * ground c x) = 1 := by
  rw [← base_norm hc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ground]
  ring

lemma ground_mem {c : ℝ} (hc : 0 < c) : MemLp (ground c) 2 :=
  (atom_regular hc 0 0 0).1.const_mul (amp c)

lemma base_pair {a : ℝ} (ha : 0 < a) {f : B → ℝ} {g : D} (hf : Domain f g) :
    ⟪(node a (2*a) 0 0 0).1,(pack a f g).1⟫ =
      2*(2*a) * ⟪(node a (2*a) 0 0 0).2,(pack a f g).2⟫ -
        3*a^2 * (∫ x, base (2*a) x * f x) := by
  rw [node_pair a (by positivity) _ _ _ hf]
  simp only [rate,downA,downB,Nat.cast_zero, zero_mul,zero_add,add_zero,
    mul_one,base]
  ring

set_option maxHeartbeats 800000 in
lemma ground_square {a : ℝ} (ha : 0 < a) :
    ⟪(groundPair a).1,(groundPair a).1⟫ =
      2*(2*a)*⟪(groundPair a).2,(groundPair a).2⟫ - 3*a^2 := by
  have hp : 0 < 2*a := by positivity
  have he := base_pair ha (atom_domain hp 0 0 0)
  change ⟪(node a (2*a) 0 0 0).1,(node a (2*a) 0 0 0).1⟫ =
      2*(2*a) * ⟪(node a (2*a) 0 0 0).2,(node a (2*a) 0 0 0).2⟫ -
        3*a^2 * (∫ x, base (2*a) x * base (2*a) x) at he
  simp only [groundPair, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right, he]
  linear_combination -(3*a^2) * base_norm hp

lemma ground_cross {a : ℝ} (ha : 0 < a) {f : B → ℝ} {g : D} (hf : Domain f g) :
    ⟪(groundPair a).1,(pack a f g).1⟫ =
     2*(2*a)*⟪(groundPair a).2,(pack a f g).2⟫ - 3*a^2 * (∫ x, ground (2*a) x * f x) := by
  have e : (∫ x, ground (2*a) x * f x) = amp (2*a) * (∫ x, base (2*a) x * f x) := by
    simp_rw [ground, mul_assoc, integral_const_mul]
  rw [e, groundPair, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_left, base_pair ha hf]
  ring

set_option maxHeartbeats 800000 in
/-- The ordinary hydrogen gap in three dimensions in the real form domain. -/
lemma real_gap {c : ℝ} (hc : 0 < c) {f : B → ℝ} {g : D} (hf : Domain f g) :
    2*c * (∫ x, (f x)^2 / ‖x‖) ≤
      c^2/4 * (∫ x, (f x)^2) + (∑ j, ∫ x, (g j x)^2) +
        3*c^2/4 * (∫ x, ground c x * f x)^2 := by
  let a := c/2
  have ha : 0 < a := by unfold a; positivity
  have hu : groundPair a ∈ graph a :=
    (graph a).smul_mem _ (node_mem a (by positivity) _ _ _)
  have h := one_direction (by positivity) (first_mode ha) (full_system ha)
    _ _ (graph_mem a hf) hu _ _ (show 0 < 3*a^2 by positivity)
    (ground_square ha) (ground_cross ha hf)
  rw [w_norm a hf, form_norm a hf, show 2*a = c by unfold a; ring] at h
  unfold a at h
  linarith only [h]

end Ground

section Project

open MeasureTheory

abbrev DC := Fin 3 → B → ℂ

def weakC (f : B → ℂ) (g : DC) : Prop :=
  ∀ ψ : B → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ j : Fin 3,
    (∫ x, f x * (fderiv ℝ ψ x (axis j) : ℂ)) = -∫ x, g j x * (ψ x : ℂ)

variable {f : B → ℂ} {g : DC}

lemma apply_integral (l : ℂ →L[ℝ] ℝ) (hf : MemLp f 2)
    {u : B → ℝ} (hu : MemLp u 2) :
    l (∫ x, f x * (u x : ℂ)) = ∫ x, l (f x) * u x := by
  have hi : Integrable (fun x => f x * (u x : ℂ)) := hf.integrable_mul hu.ofReal
  rw [← l.integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
lemma project_domain (l : ℂ →L[ℝ] ℝ) (hf : MemLp f 2) (hg : ∀ j, MemLp (g j) 2)
    (hw : Integrable (fun x => ‖f x‖^2 / ‖x‖)) (ag : weakC f g) :
    Domain (fun x => l (f x)) (fun j x => l (g j x)) := by
  refine ⟨l.comp_memLp' hf, fun j => l.comp_memLp' (hg j), ?_, ?_⟩
  · have hz : MemLp (fun x => (weight x : ℂ) * f x) 2 := by
      refine (memLp_two_iff_integrable_sq_norm
        ((Complex.continuous_ofReal.measurable.comp weight_sm).aestronglyMeasurable.mul
          hf.aestronglyMeasurable)).mpr ?_
      refine hw.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, Function.comp_apply, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, weight_sq, div_eq_mul_inv, mul_comm]
    have hh := l.comp_memLp' hz
    simp only [Function.comp_def, ← Complex.real_smul, map_smul, smul_eq_mul] at hh
    exact hh
  · intro j ψ hc hs
    obtain ⟨hψ, hd, _⟩ := smooth_weak hc hs (axis j)
    have hh := congrArg l (ag ψ hc hs j)
    rw [apply_integral l hf hd, map_neg, apply_integral l (hg j) hψ] at hh
    exact hh

lemma split_norm (z : ℂ) : ‖z‖^2 = (Complex.reCLM z)^2 + (Complex.imCLM z)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sq,Complex.reCLM_apply,Complex.imCLM_apply]

lemma split_integral (hf : MemLp f 2) :
    (∫ x, ‖f x‖^2) = (∫ x, (Complex.reCLM (f x))^2) + ∫ x, (Complex.imCLM (f x))^2 := by
  have h (l : ℂ →L[ℝ] ℝ) : Integrable (fun x => (l (f x))^2) := by
    simp_rw [sq]
    exact (l.comp_memLp' hf).integrable_mul (l.comp_memLp' hf)
  simp_rw [split_norm]
  rw [integral_add (h _) (h _)]

set_option maxHeartbeats 800000 in
lemma split_potential (c : ℝ) (hf : MemLp f 2) (hg : ∀ j, MemLp (g j) 2)
    (hw : Integrable (fun x => ‖f x‖^2 / ‖x‖)) (ag : weakC f g) :
    (∫ x, c / ‖x‖ * ‖f x‖^2) =
      c * ((∫ x, (Complex.reCLM (f x))^2 / ‖x‖) + ∫ x, (Complex.imCLM (f x))^2 / ‖x‖) := by
  have h (l : ℂ →L[ℝ] ℝ) : Integrable (fun x => (l (f x))^2 / ‖x‖) := by
    have hp := (project_domain l hf hg hw ag).w
    refine ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp).congr
      (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, mul_pow, weight_sq, div_eq_mul_inv, mul_comm]
  rw [← integral_add (h _) (h _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [split_norm]
  ring

def orbital (c : ℝ) (x : B) : ℂ := ground c x

lemma overlap (c : ℝ) (hc : 0 < c) (hf : MemLp f 2) (l : ℂ →L[ℝ] ℝ) :
    l (∫ x, star (orbital c x) * f x) = ∫ x, ground c x * l (f x) := by
  simp_rw [orbital, show ∀ t : ℝ, star (t : ℂ) = t from fun t => by simp, mul_comm ((ground c _ : ℝ) : ℂ)]
  rw [apply_integral l hf (ground_mem hc)]
  simp only [mul_comm]

end Project

section Hydrogen

open MeasureTheory

lemma orbital_normal (c : ℝ) (hc : 0 < c) :
    MemLp (orbital c) 2 ∧ (∫ x, star (orbital c x) * orbital c x) = 1 := by
  refine ⟨(ground_mem hc).ofReal, ?_⟩
  have hs (x : ℝ) : star (x : ℂ) = x := by simp
  simp_rw [orbital,hs,← Complex.ofReal_mul, integral_complex_ofReal, ground_norm hc, Complex.ofReal_one]

set_option maxHeartbeats 800000 in
/-- Hydrogen spectral gap for a weak complex gradient at arbitrary positive charge.
The Coulomb integrability hypothesis is already available from the parent estimate. -/
lemma hydrogen_gap (c : ℝ) (hc : 0 < c) {f : B → ℂ} {g : DC}
    (hf : MemLp f 2) (hg : ∀ j, MemLp (g j) 2)
    (hw : Integrable (fun x => ‖f x‖^2 / ‖x‖)) (ag : weakC f g) :
    0 ≤ ((1/2:ℝ) * (∑ j, ∫ x, ‖g j x‖^2) - ∫ x, c / ‖x‖ * ‖f x‖^2) +
      c^2/8 * (∫ x, ‖f x‖^2) + 3*c^2/8 * ‖∫ x, star (orbital c x) * f x‖^2 := by
  have hr := real_gap hc (project_domain Complex.reCLM hf hg hw ag)
  have hi := real_gap hc (project_domain Complex.imCLM hf hg hw ag)
  rw [split_potential c hf hg hw ag, split_integral hf, split_norm,
    overlap c hc hf, overlap c hc hf]
  simp_rw [fun j => split_integral (hg j), Finset.sum_add_distrib]
  linarith only [hr,hi]

end Hydrogen

end HydrogenGap
end
