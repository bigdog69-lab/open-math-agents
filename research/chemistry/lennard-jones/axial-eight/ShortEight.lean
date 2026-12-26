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

/-!
Strict separation through eight stationary Lennard-Jones particles.
By @bigdog69-lab with OpenAI Codex (GPT-6), 26 December 2026.
Kiessling and Wales, arXiv 2511.15008, equation (12).
The energy definitions are the Left to Solve definitions.
The finite field and coefficient table are proved in this file.
-/

namespace EightModel

noncomputable def pairEnergy (r : ℝ) : ℝ := (r ^ 12)⁻¹ - (r ^ 6)⁻¹

noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairEnergy (dist (x i) (x j))

def IsOptimal {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧
    ∀ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y → energy x ≤ energy y

end EightModel

namespace LJVariation
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

variable {E : Type} [NormedAddCommGroup E]
variable {N : ℕ}

variable [InnerProductSpace ℝ E]

def clusterEnergy (x : Fin N → E) :=
  ∑ a, ∑ b ∈ Ioi a, EightModel.pairEnergy (dist (x a) (x b))

end
end LJVariation
namespace LJCertificate
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def force (r s : ℝ) := (r ^ 6 - 2) * s / r ^ 14

def cost (x v : Fin N → E) (a b : Fin N) : ℝ :=
  force (dist (x a) (x b)) ⟪v a - v b, x a - x b⟫_ℝ

open EightModel
set_option maxHeartbeats 6000000 in
theorem stationary (x v : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → LJVariation.clusterEnergy x ≤ LJVariation.clusterEnergy y) :
    (∑ a, ∑ b, cost x v a b) = 0 := by
  have orderedSum {ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]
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
  have sqDerivative (x v : Fin N → E) (a b : Fin N) :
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
  have stillDistinct (x v : Fin N → E) (hx : Function.Injective x) :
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
  have costSymm (x v : Fin N → E) (a b : Fin N) : cost x v b a = cost x v a b := by
    unfold cost
    rw [dist_comm (x b), ← neg_sub (v a), ← neg_sub (x a), inner_neg_left, inner_neg_right, neg_neg]
  have costSelf (x v : Fin N → E) (a : Fin N) : cost x v a a = 0 := by
    simp [cost,force]
  have derivativeV (g : ℝ → ℝ) (s : ℝ) (h : 0 < g 0)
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
  let y := fun (t : ℝ) (a : Fin N) => x a + t • v a
  have hy : y 0 = x := by funext a; simp [y]
  have station : IsLocalMin (fun t => LJVariation.clusterEnergy (y t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), LJVariation.clusterEnergy (y 0) ≤ LJVariation.clusterEnergy (y t)
    rw [hy]
    exact (stillDistinct x v hx).mono fun t ht => hmin (y t) ht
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
    have hv := derivativeV (fun t => dist (y t a) (y t b)) _ hn (sqDerivative x v a b)
    rw [hy] at hv
    rw [costSymm x v a b,show 3 * (cost x v a b + cost x v a b) = 6 * cost x v a b by ring]
    exact hv
  have eq := station.hasDerivAt_eq_zero hd
  simp_rw [← mul_sum] at eq
  rw [orderedSum _ (costSelf x v)] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

end
end LJCertificate

-- Credit: @bigdog69-lab
/-!
Four axial ranges and two squares for the closest-pair estimate.
The peak estimate is reused from our proof for seven sites.
The signs of the velocities are chosen from the axial coordinates
of the original configuration and kept fixed during the variation.
-/
namespace AxialEight
open Finset
open scoped InnerProductSpace
noncomputable section

def w (d : ℝ) := (2 - d ^ 6) / d ^ 12
def lam (d : ℝ) := d ^ 6 / (2 - d ^ 6)
def L (l q : ℝ) := (l * (q ^ 6 - 1) - 1) / q ^ 14
def G (t : ℝ) := (t - 2) / t ^ 2

theorem range {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    0 < w d ∧ 0 ≤ lam d ∧ lam d ≤ 1 := by
  have h : d^6 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le hu 6
  have ht : 0 < 2 - d^6 := by linarith
  unfold w lam
  exact ⟨div_pos ht (pow_pos hd 12), div_nonneg (pow_nonneg hd.le 6) ht.le,
    (div_le_iff₀ ht).mpr (by linarith)⟩

set_option maxHeartbeats 6000000 in
theorem coeff {l q : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hq : 1 ≤ q) :
    -1 ≤ L l q ∧ q * L l q ≤ 1 / 10 ∧ L l q ≤ 1 / 10 ∧
    q ^ 2 * L l q ≤ G (q ^ 6) := by
  have tangent (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) :
      13 * q ^ 7 * r ^ 6 ≤ 6 * r ^ 13 + 7 * q ^ 13 := by
    rw [← sub_nonneg]
    have e : 6 * r ^ 13 + 7 * q ^ 13 - 13 * q ^ 7 * r ^ 6 =
        (r-q)^2 * (6*r^11 + 12*q*r^10 + 18*q^2*r^9 + 24*q^3*r^8 +
        30*q^4*r^7 + 36*q^5*r^6 + 42*q^6*r^5 + 35*q^7*r^4 +
        28*q^8*r^3 + 21*q^9*r^2 + 14*q^10*r + 7*q^11) := by ring
    rw [e]
    positivity
  have peak (r : ℝ) (hr : 0 < r) : 10 * (r^6 - 2) ≤ r^13 := by
    have h := tangent r (163/131) hr.le (by norm_num)
    have l : (60 : ℝ) ≤ 13 * (163/131 : ℝ)^7 := by norm_num
    have u : (7 : ℝ) * (163/131 : ℝ)^13 ≤ 120 := by norm_num
    linarith only [h, mul_le_mul_of_nonneg_right l (pow_nonneg hr.le 6), u]
  have hp : 0 < q := by linarith
  have h6 : 1 ≤ q ^ 6 := one_le_pow₀ hq
  have h14 : 1 ≤ q ^ 14 := one_le_pow₀ hq
  have hb : L l q ≤ (q^6-2) / q^14 := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hp.le 14)
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h6)]
  have hqL : q * L l q ≤ 1/10 := by
    apply le_trans (mul_le_mul_of_nonneg_left hb hp.le)
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hp 14)]
    linarith only [mul_le_mul_of_nonneg_left (peak q hp) hp.le]
  refine ⟨?_,hqL,?_,?_⟩
  · rw [L,le_div_iff₀ (pow_pos hp 14)]
    linarith only [h14,mul_nonneg hl (sub_nonneg.mpr h6)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hqL,hq]
  · apply le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg q))
    unfold G
    apply le_of_eq
    field_simp

theorem ceiling {l q z : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hq : 1 ≤ q)
    (hz : 4 ≤ z) (he : z ≤ q^6) : q^2 * L l q ≤ G z := by
  apply le_trans (coeff hl hu hq).2.2.2
  have hp : 0 < q := by linarith
  have ht : 0 < z := by linarith
  rw [G,G,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ z * q^6 - 2 * (z + q^6) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (hz.trans he)), hz, he]
  linarith only [mul_nonneg (sub_nonneg.mpr he) h]

end
end AxialEight

namespace AxialEight
open Finset
noncomputable section

inductive Band where
  | core
  | first
  | second
  | outer

open Band

def lo : Band → ℝ
  | core => 0
  | first => 1/2
  | second => 2/3
  | outer => 4/5

def speed : Band → ℝ
  | core => 0
  | first => 1/10
  | second => 9/40
  | outer => 1/2

def evenFeature : Band → ℝ
  | core => -18/1000
  | first => -72/1000
  | second => 2/1000
  | outer => 102/1000

def oddFeature : Band → ℝ
  | core => 0
  | first => -50/1000
  | second => -98/1000
  | outer => -37/1000

def budget : Band → ℝ
  | core => 1/20
  | first => 1423/15000
  | second => 2143/20000
  | outer => 13/500

def gramAdd (i : Band) : ℝ :=
  budget i + (evenFeature i * evenFeature i + oddFeature i * oddFeature i)

def peakBound : Band → Band → ℝ
  | first, outer => 94/1000
  | outer, first => 94/1000
  | second, second => 86/1000
  | second, outer => 55/1000
  | outer, second => 55/1000
  | outer, outer => 33/1000
  | _, _ => 1/10

def band (x : ℝ) : Band :=
  if x ≤ 1/2 then core else if x ≤ 2/3 then first else if x ≤ 4/5 then second else outer

end
end AxialEight

namespace AxialEight
noncomputable section
open Band

set_option maxHeartbeats 6000000 in
theorem endpointEstimate {l x q r : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hx : 0 ≤ x)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hf : 1+2*x ≤ q^2) :
    L l q * (x+1/2) * (speed (band x)+1/2) +
      L l r * (x-1/2) * (speed (band x)-1/2) ≤ budget (band x) := by
  have farCoeff {l q x z a : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hq : 1 ≤ q)
      (hx : 0 ≤ x) (hd : 1 + 2*x ≤ q^2) (hlo : z ≤ x)
      (hz : 0 ≤ z) (hb : 4 ≤ (1+2*z)^3) (hc : G ((1+2*z)^3) ≤ 2*a)
      (ha : 0 ≤ a) : L l q * (x+1/2) ≤ a := by
    rcases le_total (L l q) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans ha
    have hp := pow_le_pow_left₀ (show 0 ≤ 1+2*z by positivity)
      (show 1+2*z ≤ q^2 by linarith) 3
    rw [← pow_mul] at hp
    have hq2 := ceiling hl hu hq hb hp
    linarith only [hq2, hc, mul_le_mul_of_nonneg_left hd h]
  have hneg := (coeff hl hu hr).1
  by_cases hc : x ≤ 1/2
  · rw [band,if_pos hc]
    simp only [speed,budget]
    have h1 := mul_le_mul_of_nonneg_right (coeff hl hu hq).2.2.1
      (show 0 ≤ x+1/2 by linarith)
    have h2 := mul_le_mul_of_nonneg_right (coeff hl hu hr).2.2.1
      (show 0 ≤ 1/2-x by linarith)
    linarith only [h1,h2]
  have h2 := mul_le_mul_of_nonneg_right hneg (show 0 ≤ x-1/2 by linarith)
  by_cases h1 : x ≤ 2/3
  · have h := farCoeff (z:=1/2) (a:=47/1000) hl hu hq hx hf
      (by linarith) (by norm_num) (by norm_num) (by norm_num [G]) (by norm_num)
    rw [band,if_neg hc,if_pos h1]
    simp only [speed,budget]
    linarith only [h,h1,h2]
  by_cases h3 : x ≤ 4/5
  · have h := farCoeff (z:=2/3) (a:=34/1000) hl hu hq hx hf
      (by linarith) (by norm_num) (by norm_num) (by norm_num [G]) (by norm_num)
    rw [band,if_neg hc,if_neg h1,if_pos h3]
    simp only [speed,budget]
    linarith only [h,h3,h2]
  · have h := farCoeff (z:=4/5) (a:=26/1000) hl hu hq hx hf
      (by linarith) (by norm_num) (by norm_num) (by norm_num [G]) (by norm_num)
    rw [band,if_neg hc,if_neg h1,if_neg h3]
    simp only [speed,budget]
    linarith only [h]

def sign (x : ℝ) := if x < 0 then (-1:ℝ) else 1
def move (x : ℝ) := sign x * speed (band |x|)
def feature (x : ℝ) (k : Fin 2) :=
  if k.val = 0 then evenFeature (band |x|) else sign x * oddFeature (band |x|)
def gr (x y : ℝ) := ∑ k, feature x k * feature y k

theorem grExpand (x y : ℝ) :
    gr x y = evenFeature (band |x|) * evenFeature (band |y|) +
      sign x * sign y * (oddFeature (band |x|) * oddFeature (band |y|)) := by
  rw [gr,Fin.sum_univ_two]
  norm_num [feature]
  ring

set_option maxHeartbeats 6000000 in
theorem orderedPair {l q x y : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hq : 1 ≤ q)
    (h : x ≤ y) (hd : y-x ≤ q) :
    gramAdd (band |x|) + gramAdd (band |y|) + 5 *
      (L l q * (y-x) * (move y - move x) + 2 * gr x y) ≤ 83/250 := by
  have pairGeneric {l q x : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hq : 1 ≤ q)
      (hx : 0 ≤ x) (hd : x ≤ q) : L l q * x ≤ 1/10 := by
    rcases le_total (L l q) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hx).trans (by norm_num)
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right hd h) (coeff hl hu hq).2.1
  have pairCoeff {l q x z a : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hq : 1 ≤ q)
      (hx : 0 ≤ x) (hd : x ≤ q) (hlo : z ≤ x) (hz : 0 < z)
      (hb : 4 ≤ z^6) (hc : G (z^6) ≤ z*a) (ha : 0 ≤ a) : L l q * x ≤ a := by
    rcases le_total (L l q) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hx).trans ha
    have hq2 := ceiling hl hu hq hb (pow_le_pow_left₀ hz.le (hlo.trans hd) 6)
    have hL : q * L l q ≤ a := by
      apply le_of_mul_le_mul_left _ (hz.trans_le (hlo.trans hd))
      linarith only [hq2,hc,mul_le_mul_of_nonneg_right (hlo.trans hd) ha]
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right hd h) hL
  have bandLow (x : ℝ) (hx : 0 ≤ x) : lo (band x) ≤ x := by
    unfold band
    split_ifs <;> norm_num [lo] <;> linarith
  have speedMono {x y : ℝ} (h : x ≤ y) : speed (band x) ≤ speed (band y) := by
    unfold band
    split_ifs <;> norm_num [speed] <;> linarith
  have speedNonneg (i : Band) : 0 ≤ speed i := by cases i <;> norm_num [speed]
  have peakData (i j : Band) :
      peakBound i j = 1/10 ∨
        (0 < lo i + lo j ∧ 4 ≤ (lo i + lo j)^6 ∧
         G ((lo i + lo j)^6) ≤ (lo i + lo j) * peakBound i j ∧ 0 ≤ peakBound i j) := by
    cases i <;> cases j <;> norm_num [peakBound,lo,G]
  have sameData (i j : Band) :
      gramAdd i + gramAdd j + 5 * ((speed j - speed i) / 10 +
        2 * (evenFeature i * evenFeature j + oddFeature i * oddFeature j)) ≤ 83/250 := by
    cases i <;> cases j <;> norm_num [gramAdd,budget,evenFeature,oddFeature,speed]
  have oppositeData (i j : Band) :
      gramAdd i + gramAdd j + 5 * (peakBound i j * (speed i + speed j) +
        2 * (evenFeature i * evenFeature j - oddFeature i * oddFeature j)) ≤ 83/250 := by
    cases i <;> cases j <;> norm_num [gramAdd,budget,evenFeature,oddFeature,speed,peakBound]
  have fromOpposite {l x y q : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hq : 1 ≤ q)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x + y ≤ q) :
      L l q * (x+y) ≤ peakBound (band x) (band y) := by
    rcases peakData (band x) (band y) with h | ⟨hz,hz6,hp,ha⟩
    · rw [h]
      exact pairGeneric hl hu hq (add_nonneg hx hy) hd
    · exact pairCoeff hl hu hq (add_nonneg hx hy) hd (add_le_add (bandLow _ hx) (bandLow _ hy))
        hz hz6 hp ha
  rw [grExpand]
  by_cases hy : y < 0
  · have hx := lt_of_le_of_lt h hy
    have hh := mul_le_mul_of_nonneg_right (pairGeneric hl hu hq (sub_nonneg.mpr h) hd)
      (sub_nonneg.mpr (speedMono (neg_le_neg h)))
    simp only [move, sign,if_pos hx,if_pos hy,abs_of_neg hx,abs_of_neg hy]
    linarith only [hh,sameData (band (-y)) (band (-x))]
  by_cases hx : x < 0
  · have hny : 0 ≤ y := le_of_not_gt hy
    have hnx := neg_nonneg.mpr hx.le
    have hh := mul_le_mul_of_nonneg_right (fromOpposite hl hu hq hnx hny (by linarith))
      (add_nonneg (speedNonneg (band (-x))) (speedNonneg (band y)))
    simp only [move, sign,if_pos hx,if_neg hy,abs_of_neg hx,abs_of_nonneg hny]
    linarith only [hh,oppositeData (band (-x)) (band y)]
  · have hh := mul_le_mul_of_nonneg_right (pairGeneric hl hu hq (sub_nonneg.mpr h) hd)
      (sub_nonneg.mpr (speedMono h))
    simp only [move,sign,if_neg hx,if_neg hy,abs_of_nonneg (le_of_not_gt hx),
      abs_of_nonneg (le_of_not_gt hy)]
    linarith only [hh,sameData (band x) (band y)]

end
end AxialEight

namespace AxialEight
open Finset
open scoped InnerProductSpace
noncomputable section

variable {N : ℕ} {E : Type} [NormedAddCommGroup E]

def ax (x : Fin N → E) (i j a : Fin N) :=
  (dist (x i) (x a)^2 - dist (x j) (x a)^2) / (2 * dist (x i) (x j)^2)

theorem origin (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j)) :
    ax x i j i = -1/2 ∧ ax x i j j = 1/2 := by
  unfold ax
  rw [dist_self,dist_self,dist_comm (x j)]
  constructor <;> field_simp <;> ring

variable [InnerProductSpace ℝ E]

theorem coord (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j)) (a b : Fin N) :
    ⟪x j - x i, x b - x a⟫_ℝ =
      dist (x i) (x j)^2 * (ax x i j b - ax x i j a) := by
  have he : dist (x i) (x j)^2 * (ax x i j b - ax x i j a) =
      ((dist (x i) (x b) ^ 2 - dist (x j) (x b) ^ 2) -
        (dist (x i) (x a) ^ 2 - dist (x j) (x a) ^ 2))/2 := by
    unfold ax
    field_simp
  rw [he]
  simp only [dist_eq_norm,norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

def velocity (x : Fin N → E) (i j : Fin N) (a : Fin N) :=
  if a = i then (-1/2 : ℝ) else if a = j then 1/2 else move (ax x i j a)

def field (x : Fin N → E) (i j a : Fin N) := velocity x i j a • (x j - x i)

def C (x : Fin N → E) (i j a b : Fin N) :=
  ((dist (x a) (x b) ^ 6 - 2) * ⟪field x i j a - field x i j b, x a - x b⟫_ℝ /
    dist (x a) (x b) ^ 14) / w (dist (x i) (x j))

theorem reflectC (x : Fin N → E) (i j a b : Fin N) : C x i j b a = C x i j a b := by
  unfold C
  rw [dist_comm (x b),← neg_sub (field x i j a), ← neg_sub (x a),inner_neg_left,
    inner_neg_right,neg_neg]

set_option maxHeartbeats 6000000 in
theorem scaled (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j))
    (hu : dist (x i) (x j) ≤ 1) (a b : Fin N) (hr : 0 < dist (x a) (x b)) :
    C x i j a b =
    L (lam (dist (x i) (x j))) (dist (x a) (x b) / dist (x i) (x j)) *
      (ax x i j b - ax x i j a) * (velocity x i j b - velocity x i j a) := by
  have scale {d r : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hr : 0 < r) (a b : ℝ) :
      (r ^ 6 - 2) * (a * (d^2 * b)) / r^14 / w d =
        L (lam d) (r/d) * b * a := by
    have h : d^6 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le hu 6
    have ht : 0 < 2 - d^6 := by linarith
    unfold L lam w
    field_simp
    ring
  rw [← scale hd hu hr]
  unfold C field
  rw [← neg_sub (velocity x i j b • (x j - x i)), ← neg_sub (x b), inner_neg_left,
    inner_neg_right,neg_neg, ← sub_smul, real_inner_smul_left,coord x i j hd]

theorem endpoints (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j))
    (hu : dist (x i) (x j) ≤ 1) (hne : i ≠ j) : C x i j i j = -1 := by
  rw [scaled x i j hd hu i j hd,div_self hd.ne',(origin x i j hd).1,(origin x i j hd).2]
  norm_num [velocity, hne.symm, L]

end
end AxialEight

namespace AxialEight
open Finset
open scoped InnerProductSpace
noncomputable section

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 6000000 in
theorem one (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j))
    (hu : dist (x i) (x j) ≤ 1) (hne : i ≠ j)
    (near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (a : Fin N) (ha : a ∈ (univ.erase i).erase j) :
    C x i j i a + C x i j j a + gr (ax x i j a) (ax x i j a) ≤
      gramAdd (band |ax x i j a|) := by
  have grSelf (x : ℝ) :
      budget (band |x|) + gr x x = gramAdd (band |x|) := by
    rw [grExpand,gramAdd]
    unfold sign
    split_ifs <;> ring
  have difference (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j)) (a : Fin N) :
      (dist (x i) (x a) / dist (x i) (x j))^2 - (dist (x j) (x a) / dist (x i) (x j))^2 =
        2 * ax x i j a := by
    unfold ax
    field_simp
  have bothEndpoints {l z a b : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
      (diff : a^2 - b^2 = 2*z) :
      L l a * (z - -1/2) * (move z - -1/2) + L l b * (z - 1/2) * (move z - 1/2) ≤
        budget (band |z|) := by
    by_cases h : z < 0
    · have he := endpointEstimate hl hu (neg_nonneg.mpr h.le) hb ha
        (by nlinarith only [diff,ha])
      simp only [move,sign, if_pos h,abs_of_neg h]
      linarith only [he]
    · have hz := le_of_not_gt h
      have he := endpointEstimate hl hu hz ha hb (by nlinarith only [diff,hb])
      simp only [move,sign,if_neg h,abs_of_nonneg hz]
      linarith only [he]
  obtain ⟨hj,h'⟩ := mem_erase.mp ha
  have hi := (mem_erase.mp h').1
  have hia := near i a hi.symm
  have hja := near j a hj.symm
  have hl := (range hd hu).2
  have h1 := bothEndpoints hl.1 hl.2 ((one_le_div hd).mpr hia) ((one_le_div hd).mpr hja)
    (difference x i j hd a)
  rw [← grSelf, scaled x i j hd hu i a (hd.trans_le hia), scaled x i j hd hu j a (hd.trans_le hja),
    (origin x i j hd).1, (origin x i j hd).2]
  apply add_le_add_left
  simpa only [velocity, if_true, if_pos rfl,if_neg hi,if_neg hj,if_neg hne.symm] using h1

set_option maxHeartbeats 6000000 in
theorem pair (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j))
    (hu : dist (x i) (x j) ≤ 1) (hne : i ≠ j)
    (near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (a : Fin N) (ha : a ∈ (univ.erase i).erase j)
    (b : Fin N) (hb : b ∈ (univ.erase i).erase j) (hab : a ≠ b)
    (h : ax x i j a ≤ ax x i j b) :
    C x i j i a + C x i j j a + gr (ax x i j a) (ax x i j a) +
      (C x i j i b + C x i j j b + gr (ax x i j b) (ax x i j b)) +
      5 * (C x i j a b + 2 * gr (ax x i j a) (ax x i j b)) ≤ 83/250 := by
  have project (x : Fin N → E) (i j : Fin N) (hd : 0 < dist (x i) (x j)) (a b : Fin N) :
      ax x i j b - ax x i j a ≤ dist (x a) (x b) / dist (x i) (x j) := by
    rw [le_div_iff₀ hd]
    apply le_of_mul_le_mul_left _ hd
    have h := real_inner_le_norm (x j - x i) (x b - x a)
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm (x j),dist_comm (x b),coord x i j hd] at h
    linarith only [h]
  have hl := (range hd hu).2
  have he := orderedPair hl.1 hl.2 ((one_le_div hd).mpr (near a b hab)) h (project x i j hd a b)
  apply le_trans (add_le_add_left (add_le_add (one x i j hd hu hne near a ha)
    (one x i j hd hu hne near b hb)) _)
  rw [scaled x i j hd hu a b (hd.trans_le (near a b hab))]
  obtain ⟨aj,aa⟩ := mem_erase.mp ha
  obtain ⟨bj,bb⟩ := mem_erase.mp hb
  simp only [velocity,if_neg aj,if_neg bj,if_neg (mem_erase.mp aa).1,if_neg (mem_erase.mp bb).1]
  exact he

end
end AxialEight

namespace LJThroughEight
open AxialEight
open AxialEight.Band
open EightModel
open Finset
open scoped InnerProductSpace

variable {α : Type}
variable [DecidableEq α]
set_option maxHeartbeats 6000000 in
theorem chargeBound {d M : ℕ} (S : Finset α) (e : α → ℝ) (C : α → α → ℝ)
    (y : Fin d → α → ℝ) (t : ℝ) (ht : 0 ≤ t) (hm : S.card ≤ M) (hM : 1 < M)
    (diag : ∀ a, C a a = 0)
    (single : ∀ a ∈ S, e a + (∑ k, y k a * y k a) ≤ t)
    (pair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      e a + (∑ k, y k a * y k a) + (e b + (∑ k, y k b * y k b)) +
      (M-1:ℝ) * (C a b + 2 * (∑ k, y k a * y k b)) ≤ t) :
    2 * (∑ a ∈ S, e a) + (∑ a ∈ S, ∑ b ∈ S, C a b) ≤ M * t := by
  have gramTotal {d : ℕ} (y : Fin d → α → ℝ) (S : Finset α) :
      0 ≤ ∑ a ∈ S, ∑ b ∈ S, (∑ k, y k a * y k b) := by
    simp_rw [sum_comm (s := S) (t := (univ : Finset (Fin d)))]
    refine sum_nonneg fun k _ => ?_
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  have offDiag (S : Finset α) (u : α → ℝ) (B : α → α → ℝ)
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
  have countBound {m M : ℕ} (hm : m ≤ M) {t : ℝ} (ht : 0 ≤ t) :
      (m:ℝ) * (m-1:ℝ) * t + 2 * (M-m:ℝ) * (m*t) ≤ M * (M-1:ℝ) * t := by
    have hp : 0 ≤ (M-m:ℝ)*(M-m-1:ℝ) := by
      rcases hm.eq_or_lt with rfl | hl
      · simp
      have hh : (m:ℝ) + 1 ≤ M := by exact_mod_cast hl
      exact mul_nonneg (by linarith) (by linarith)
    linarith only [mul_nonneg hp ht]
  have hu : (∑ a ∈ S, (e a + (∑ k, y k a * y k a))) ≤ S.card * t := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s := S) (f := fun a => e a + (∑ k, y k a * y k a))
      (g := fun _ => t) single)
  have hv := offDiag S (fun a => e a + (∑ k, y k a * y k a)) (fun a b => C a b + 2 * (∑ k, y k a * y k b))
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

variable {N : ℕ}
set_option maxHeartbeats 6000000 in
theorem splitTotal (i j : Fin N) (hne : i ≠ j) (C : Fin N → Fin N → ℝ)
    (hd : ∀ a, C a a = 0) (hs : ∀ a b, C b a = C a b) :
    (∑ a, ∑ b, C a b) = 2 * C i j +
      2 * (∑ a ∈ ((univ.erase i).erase j), (C i a + C j a)) +
      ∑ a ∈ ((univ.erase i).erase j), ∑ b ∈ ((univ.erase i).erase j), C a b := by
  have split (i j : Fin N) (hne : i ≠ j) (f : Fin N → ℝ) :
      (∑ a, f a) = f i + f j + ∑ a ∈ ((univ.erase i).erase j), f a := by
    rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)]
    rw [add_assoc]
  rw [split i j hne]
  have e (a : Fin N) : (∑ b, C a b) = C i a + C j a + ∑ b ∈ ((univ.erase i).erase j), C a b := by
    rw [split i j hne, hs i a, hs j a]
  simp_rw [e, hd, hs i j, sum_add_distrib]
  ring

def FiniteCertificate : Prop :=
  ∀ N : ℕ, 2 ≤ N → N ≤ 8 → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
    Function.Injective x → ∀ i j : Fin N, i ≠ j → dist (x i) (x j) ≤ 1 →
    (∀ a b : Fin N, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) →
    ∃ (v : Fin N → EuclideanSpace ℝ (Fin 3)) (d : ℕ) (y : Fin d → Fin N → ℝ) (w t : ℝ),
      let S := (univ.erase i).erase j
      let C := fun a b => ((dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) / w
      let K := fun a b => ∑ k, y k a * y k b
      let u := fun a => C i a + C j a + K a a
      0 < w ∧ 0 ≤ t ∧ 6 * t < 2 ∧ C i j = -1 ∧
      (∀ a ∈ S, u a ≤ t) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a + u b + 5 * (C a b + 2 * K a b) ≤ t

set_option maxHeartbeats 6000000 in
theorem certified : FiniteCertificate := by
  have singleData (i : Band) : gramAdd i ≤ 83/250 := by
    cases i <;> norm_num [gramAdd,budget,evenFeature,oddFeature]
  have grSymm (x y : ℝ) : gr y x = gr x y := by
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _
  intro N _ _ x hx i j ne hu near
  have hd := dist_pos.mpr (hx.ne ne)
  refine ⟨field x i j, 2, fun k a => feature (ax x i j a) k, w (dist (x i) (x j)), 83/250,
    (AxialEight.range hd hu).1, by norm_num, by norm_num, endpoints x i j hd hu ne, ?_, ?_⟩
  · intro a ha
    exact (one x i j hd hu ne near a ha).trans (singleData _)
  · intro a ha b hb hab
    rcases le_total (ax x i j a) (ax x i j b) with h | h
    · exact pair x i j hd hu ne near a ha b hb hab h
    · have h2 := pair x i j hd hu ne near b hb a ha hab.symm h
      rw [add_comm (C x i j i b + C x i j j b + gr (ax x i j b) (ax x i j b)),
        reflectC x i j a b,grSymm (ax x i j a) (ax x i j b)] at h2
      exact h2

set_option maxHeartbeats 6000000 in
theorem stationaryEight (N : ℕ) (hn : 2 ≤ N) (hk : N ≤ 8)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : Function.Injective x)
    (stat : ∀ v : Fin N → EuclideanSpace ℝ (Fin 3),
      (∑ a, ∑ b, (dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ /
        dist (x a) (x b) ^ 14) = 0)
    (a b : Fin N) (hab : a ≠ b) : 1 < dist (x a) (x b) := by
  have outsideSize (i j : Fin N) (hne : i ≠ j) : (((univ.erase i).erase j)).card + 2 = N := by
    have h := card_erase_add_one (s := univ) (mem_univ i)
    have t := card_erase_add_one (s := univ.erase i) (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)
    rw [card_univ,Fintype.card_fin] at h
    omega
  apply lt_of_not_ge
  intro hlt
  let P := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  obtain ⟨⟨i,j⟩,hp,hm⟩ := exists_min_image P (fun p => dist (x p.1) (x p.2))
    ⟨(a,b), by simp [P,hab]⟩
  have ne : i ≠ j := (mem_filter.mp hp).2
  have near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b) :=
    fun a b h => hm (a,b) (by simp [P,h])
  have lt := (near a b hab).trans hlt
  have count := outsideSize i j ne
  obtain ⟨v,d,y,w,t,hw,ht,bound,first,one,two⟩ :=
    certified N hn hk x hx i j ne lt near
  let C := fun a b => ((dist (x a) (x b) ^ 6 - 2) * ⟪v a - v b, x a - x b⟫_ℝ / dist (x a) (x b) ^ 14) / w
  have self : ∀ a, C a a = 0 := by simp [C]
  have symm (a b) : C b a = C a b := by
    unfold C
    rw [dist_comm (x b), ← neg_sub (v a), ← neg_sub (x a), inner_neg_left, inner_neg_right, neg_neg]
  have zero : (∑ a, ∑ b, C a b) = 0 := by
    simp only [C, ← sum_div, stat v, zero_div]
  have upper := chargeBound (M := 6) ((univ.erase i).erase j)
    (fun a => C i a + C j a) C y t ht (by omega) (by decide) self one
    (by intro a ha b hb h; norm_num; exact two a ha b hb h)
  rw [splitTotal i j ne C self symm, show C i j = -1 from first] at zero
  norm_num at upper
  linarith only [zero,upper,bound]

theorem optimalEight (N : ℕ) (hn : 2 ≤ N) (hk : N ≤ 8)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (a b : Fin N) (hab : a ≠ b) : 1 < dist (x a) (x b) :=
  stationaryEight N hn hk x hx.1 (fun v => LJCertificate.stationary x v hx.1 hx.2) a b hab

end LJThroughEight
