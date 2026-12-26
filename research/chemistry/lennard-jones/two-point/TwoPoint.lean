import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Credit: @bigdog69-lab
/-!
# Two-point bounds for Lennard-Jones clusters by first variation and Gram matrices

LJCertificate.necessary is a necessary inequality for any optimal cluster with
at most M+2 sites. It allows an arbitrary velocity field and any finite family
of features. The Gram sum proof also handles clusters with fewer than M+2 sites.
LJCertificate.stationary, forceScale, closestCost, transverseDot and planeHarmonics
are parts of the reduction to the low-dimensional numerical test.
The choice of field and the verification of the numerical test are separate.

Uses the project definitions in a fresh namespace. The energy follows equations
(1) and (2) of Kiessling and Wales, arXiv 2511.15008. Their question is (12).
Some finite-sum and first-variation proofs are reused from Seven.lean and
Stability.lean by the same contributor.
-/

namespace LJVariationModel

/-- Lennard-Jones pair energy `r⁻¹² - r⁻⁶`, equation (1). -/
noncomputable def pairEnergy (r : ℝ) : ℝ := (r ^ 12)⁻¹ - (r ^ 6)⁻¹

/-- Total energy of a cluster, equation (2): the sum over unordered pairs `i < j`. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairEnergy (dist (x i) (x j))

/-- A global minimiser of the energy among configurations of distinct points. -/
def IsOptimal {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧
    ∀ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y → energy x ≤ energy y
end LJVariationModel

namespace LJVariation
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

/-- Replace each undirected contribution by its two ordered parts. -/
theorem orderedSum {ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]
    (F : ι → ι → ℝ) (hd : ∀ a, F a a = 0) :
    (∑ a, ∑ b ∈ Ioi a, (F a b + F b a)) = ∑ a, ∑ b, F a b := by
  have su (a : ι) : Ioi a = univ.filter (fun b => a < b) := by
    ext b
    simp
  simp_rw [su, sum_add_distrib, sum_filter]
  rw [sum_comm (f := fun a b => if a < b then F b a else 0), ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst b
    simp [hd]
  · simp [h, not_lt_of_ge h.le]

variable {E : Type} [NormedAddCommGroup E]
variable {N : ℕ}

variable [InnerProductSpace ℝ E]

/-- For a cut with velocity field v, each squared distance follows an exact quadratic. -/
theorem sqDerivative (x v : Fin N → E) (a b : Fin N) :
    HasDerivAt (fun t : ℝ => dist (x a + t • v a) (x b + t • v b) ^ 2)
      (2 * ⟪v a - v b, x a - x b⟫_ℝ) 0 := by
  let y := x a - x b
  let u := v a - v b
  have he : (fun t : ℝ => dist (x a + t • v a) (x b + t • v b) ^ 2) =
      (fun t : ℝ => ‖y‖^2 + t*(2*⟪u,y⟫_ℝ) + t^2 * ‖u‖^2) := by
    funext t
    have h : (x a + t • v a) - (x b + t • v b) = t • u + y := by
      dsimp [u,y]
      rw [smul_sub,add_sub_add_comm,add_comm]
    rw [dist_eq_norm,h,norm_add_sq_real,real_inner_smul_left]
    rw [← real_inner_self_eq_norm_sq (t • u),real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  rw [he]
  have ht := hasDerivAt_id' (0:ℝ)
  have hc := hasDerivAt_const (0:ℝ) (‖y‖^2)
  have hlin := ht.mul_const (2*⟪u,y⟫_ℝ)
  have hsq := (ht.fun_pow 2).mul_const (‖u‖^2)
  simpa only [Nat.cast_ofNat, one_mul, zero_add, zero_mul, add_zero,
    show 2-1=1 from rfl,pow_one,mul_zero] using! (hc.add hlin).add hsq

/-- Distinct tuples remain distinct for small variations, by finiteness. -/
theorem stillDistinct (x v : Fin N → E) (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun a => x a + t • v a) := by
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b, a ≠ b →
      dist (x a + t • v a) (x b + t • v b) ^ 2 ≠ 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    have hne : dist (x a + (0:ℝ) • v a) (x b + (0:ℝ) • v b) ^ 2 ≠ 0 := by
      simpa only [zero_smul,add_zero] using pow_ne_zero 2 (dist_pos.mpr (hx.ne h)).ne'
    exact ((sqDerivative x v a b).continuousAt.eventually_ne hne).mono fun _ h' _ => h'
  refine good.mono fun t ht a b he => ?_
  by_contra e
  apply ht a b e
  change x a + t • v a = x b + t • v b at he
  simp [he]

def clusterEnergy (x : Fin N → E) :=
  ∑ a, ∑ b ∈ Ioi a, LJVariationModel.pairEnergy (dist (x a) (x b))

end
end LJVariation


namespace LJCertificate
open Finset
noncomputable section

variable {α : Type} [DecidableEq α]

/-- Every squared feature sum is nonnegative, including on the empty set. -/
def gram {d : ℕ} (y : Fin d → α → ℝ) (a b : α) :=
  ∑ k, y k a * y k b

omit [DecidableEq α] in
theorem gramTotal {d : ℕ} (y : Fin d → α → ℝ) (S : Finset α) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, gram y a b := by
  unfold gram
  simp_rw [sum_comm (s := S) (t := (univ : Finset (Fin d)))]
  refine sum_nonneg fun k _ => ?_
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

/-- Sum the upper bounds over distinct pairs. The diagonal terms are added back exactly. -/
theorem offDiag (S : Finset α) (u : α → ℝ) (B : α → α → ℝ)
    (s t : ℝ) (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a + u b + s * B a b ≤ t) :
    2 * S.card * (∑ a ∈ S, u a) + s * (∑ a ∈ S, ∑ b ∈ S, B a b) ≤
      S.card * (S.card - 1 : ℝ) * t + 2 * (∑ a ∈ S, u a) + s * (∑ a ∈ S, B a a) := by
  have step : (∑ a ∈ S, ∑ b ∈ S, (u a + u b + s * B a b)) ≤
      ∑ a ∈ S, ∑ b ∈ S, (t + if a = b then (2 * u a + s * B a a - t) else 0) := by
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
    by_cases he : a = b
    · subst b
      rw [if_pos rfl]
      linarith
    · rw [if_neg he, add_zero]
      exact h a ha b hb he
  simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_ite_eq] at step
  rw [sum_congr rfl (g := fun a => 2 * u a + s * B a a - t)
      (f := fun a => if a ∈ S then 2 * u a + s * B a a - t else 0)
      (fun _ ha => if_pos ha)] at step
  simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at step
  linarith only [step]

/-- The same certificate covers fewer particles when the one-site estimate holds. -/
theorem countBound {m M : ℕ} (hm : m ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (m:ℝ) * (m-1:ℝ) * t + 2 * (M-m:ℝ) * (m*t) ≤ M * (M-1:ℝ) * t := by
  have hp : 0 ≤ (M-m:ℝ)*(M-m-1:ℝ) := by
    rcases hm.eq_or_lt with rfl | hl
    · simp
    have hh : (m:ℝ) + 1 ≤ M := by exact_mod_cast hl
    exact mul_nonneg (by linarith) (by linarith)
  linarith only [mul_nonneg hp ht]

/-- A two-site upper bound gives a strict total bound for a cluster of at most M other sites. -/
theorem chargeBound {d M : ℕ} (S : Finset α) (e : α → ℝ) (C : α → α → ℝ)
    (y : Fin d → α → ℝ) (t : ℝ) (ht : 0 ≤ t) (hm : S.card ≤ M) (hM : 1 < M)
    (diag : ∀ a, C a a = 0)
    (single : ∀ a ∈ S, e a + gram y a a ≤ t)
    (pair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      e a + gram y a a + (e b + gram y b b) +
      (M-1:ℝ) * (C a b + 2 * gram y a b) ≤ t) :
    2 * (∑ a ∈ S, e a) + (∑ a ∈ S, ∑ b ∈ S, C a b) ≤ M * t := by
  have hu : (∑ a ∈ S, (e a + gram y a a)) ≤ S.card * t := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s := S) (f := fun a => e a + gram y a a)
      (g := fun _ => t) single)
  have hv := offDiag S (fun a => e a + gram y a a) (fun a b => C a b + 2 * gram y a b)
    (M-1:ℝ) t pair
  simp_rw [diag, zero_add, sum_add_distrib, ← mul_sum] at hv
  have hpos : 0 < (M-1:ℝ) := by
    have : (1:ℝ) < M := by exact_mod_cast hM
    linarith
  have hp : 0 ≤ (M-S.card:ℝ) := sub_nonneg.mpr (by exact_mod_cast hm)
  rw [sum_add_distrib] at hu
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hv, mul_le_mul_of_nonneg_left hu hp, countBound hm ht,
    mul_nonneg hpos.le (gramTotal y S)]

end
end LJCertificate

namespace LJCertificate
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def force (r s : ℝ) := (r ^ 6 - 2) * s / r ^ 14

def cost (x v : Fin N → E) (a b : Fin N) : ℝ :=
  force (dist (x a) (x b)) ⟪v a - v b, x a - x b⟫_ℝ

theorem costSymm (x v : Fin N → E) (a b : Fin N) : cost x v b a = cost x v a b := by
  unfold cost
  rw [dist_comm (x b), ← neg_sub (v a), ← neg_sub (x a), inner_neg_left, inner_neg_right, neg_neg]

theorem costSelf (x v : Fin N → E) (a : Fin N) : cost x v a a = 0 := by
  simp [cost,force]

open LJVariationModel
theorem derivativeV (g : ℝ → ℝ) (s : ℝ) (h : 0 < g 0)
    (hg : HasDerivAt (fun t => g t ^ 2) (2 * s) 0) :
    HasDerivAt (fun t => pairEnergy (g t)) (6 * force (g 0) s) 0 := by
  have h6 := (hg.fun_pow 6).fun_inv (by change (g 0 ^ 2) ^ 6 ≠ 0; positivity)
  have h3 := (hg.fun_pow 3).fun_inv (by change (g 0 ^ 2) ^ 3 ≠ 0; positivity)
  have he : (fun t => pairEnergy (g t)) =
      (fun t => ((g t ^ 2)^6)⁻¹ - ((g t ^ 2)^3)⁻¹) := by
    funext t
    simp only [pairEnergy,← pow_mul]
  rw [he]
  convert! h6.sub h3 using 1
  norm_num [force]
  field_simp
  ring

/-- The first variation vanishes for an arbitrary velocity field. -/
theorem stationary (x v : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → LJVariation.clusterEnergy x ≤ LJVariation.clusterEnergy y) :
    (∑ a, ∑ b, cost x v a b) = 0 := by
  let y := fun (t : ℝ) (a : Fin N) => x a + t • v a
  have hy : y 0 = x := by funext a; simp [y]
  have station : IsLocalMin (fun t => LJVariation.clusterEnergy (y t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), LJVariation.clusterEnergy (y 0) ≤ LJVariation.clusterEnergy (y t)
    rw [hy]
    exact (LJVariation.stillDistinct x v hx).mono fun t ht => hmin (y t) ht
  have hd : HasDerivAt (fun t : ℝ => LJVariation.clusterEnergy (y t))
      (∑ a, ∑ b ∈ Ioi a, 3 * (cost x v a b + cost x v b a)) 0 := by
    unfold LJVariation.clusterEnergy
    refine HasDerivAt.fun_sum (A := fun a t => ∑ b ∈ Ioi a, pairEnergy (dist (y t a) (y t b))) ?_
    intro a _
    refine HasDerivAt.fun_sum (A := fun b t => pairEnergy (dist (y t a) (y t b))) ?_
    intro b hb
    have hn : 0 < dist (y 0 a) (y 0 b) := by
      rw [hy]
      exact dist_pos.mpr (hx.ne (mem_Ioi.mp hb).ne)
    have hv := derivativeV (fun t => dist (y t a) (y t b)) _ hn (LJVariation.sqDerivative x v a b)
    rw [hy] at hv
    rw [costSymm x v a b,show 3 * (cost x v a b + cost x v a b) = 6 * cost x v a b by ring]
    exact hv
  have eq := station.hasDerivAt_eq_zero hd
  simp_rw [← mul_sum] at eq
  rw [LJVariation.orderedSum _ (costSelf x v)] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

def outside (i j : Fin N) := (univ.erase i).erase j

theorem split (i j : Fin N) (hne : i ≠ j) (f : Fin N → ℝ) :
    (∑ a, f a) = f i + f j + ∑ a ∈ outside i j, f a := by
  rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)]
  rw [add_assoc]
  rfl

theorem outsideSize (i j : Fin N) (hne : i ≠ j) : (outside i j).card + 2 = N := by
  have h := card_erase_add_one (s := univ) (mem_univ i)
  have t := card_erase_add_one (s := univ.erase i) (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)
  unfold outside
  rw [card_univ,Fintype.card_fin] at h
  omega

theorem splitTotal (i j : Fin N) (hne : i ≠ j) (C : Fin N → Fin N → ℝ)
    (hd : ∀ a, C a a = 0) (hs : ∀ a b, C b a = C a b) :
    (∑ a, ∑ b, C a b) = 2 * C i j +
      2 * (∑ a ∈ outside i j, (C i a + C j a)) +
      ∑ a ∈ outside i j, ∑ b ∈ outside i j, C a b := by
  rw [split i j hne]
  have e (a : Fin N) : (∑ b, C a b) = C i a + C j a + ∑ b ∈ outside i j, C a b := by
    rw [split i j hne, hs i a, hs j a]
  simp_rw [e, hd, hs i j, sum_add_distrib]
  ring

/-- A necessary bound for any optimal cluster and any feature family.
The velocities and the features may depend on the entire configuration. -/
theorem necessary {d M : ℕ} (x v : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hne : i ≠ j) (hM : 1 < M) (hn : N ≤ M + 2)
    (y : Fin d → Fin N → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (single : ∀ a ∈ outside i j, cost x v i a + cost x v j a + gram y a a ≤ t)
    (pair : ∀ a ∈ outside i j, ∀ b ∈ outside i j, a ≠ b →
      cost x v i a + cost x v j a + gram y a a +
      (cost x v i b + cost x v j b + gram y b b) +
      (M - 1 : ℝ) * (cost x v a b + 2 * gram y a b) ≤ t) :
    -2 * cost x v i j ≤ M * t := by
  have hm : (outside i j).card ≤ M := by have := outsideSize i j hne; omega
  have hw := chargeBound (outside i j) (fun a => cost x v i a + cost x v j a)
    (cost x v) y t ht hm hM (costSelf x v) single pair
  have he := stationary x v hx.1 hx.2
  rw [splitTotal i j hne _ (costSelf x v) (costSymm x v)] at he
  linarith only [he,hw]
end
end LJCertificate

namespace LJCertificate
open scoped InnerProductSpace
noncomputable section

/-- Normalize a first variation by the magnitude of an expanding closest edge. -/
def pressure (d : ℝ) := (2 - d^6) / d^12

def parameter (d : ℝ) := d^6 / (2 - d^6)

def f (l z : ℝ) := l / z^4 - (1+l) / z^7

theorem forceScale (d r s : ℝ) (hd : 0 < d) (hr : 0 < r) (hc : d^6 < 2) :
    force r (d^2*s) = pressure d * (f (parameter d) (r^2/d^2) * s) := by
  have h : 0 < 2-d^6 := sub_pos.mpr hc
  unfold force pressure f parameter
  field_simp
  ring

theorem closestCost {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : Fin N → E) (i j : Fin N) (h : v i - v j = x i - x j)
    (hd : 0 < dist (x i) (x j)) :
    cost x v i j = -pressure (dist (x i) (x j)) := by
  rw [cost,h,real_inner_self_eq_norm_sq,← dist_eq_norm]
  unfold force pressure
  field_simp
  ring

/-- Difference of transverse velocities on a pair of rays. -/
theorem transverseDot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w u : E) (b c : ℝ) :
    ⟪b • w - c • u, w - u⟫_ℝ =
      (b+c)/2 * ‖w-u‖^2 + (b-c)/2 * (‖w‖^2-‖u‖^2) := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_comm u w]
  ring

/-- A two-dimensional transverse harmonic can be evaluated without an angle. -/
theorem planeHarmonics (a b c d : ℝ) :
    let q := a*c+b*d
    let p := (a^2+b^2)*(c^2+d^2)
    ((a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d) = 2*q^2-p) ∧
    ((a^3-3*a*b^2)*(c^3-3*c*d^2)+(3*a^2*b-b^3)*(3*c^2*d-d^3) = (4*q^2-3*p)*q) := by
  dsimp
  constructor <;> ring
end
end LJCertificate
