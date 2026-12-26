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
# Transverse stability, the weighted trace inequality and short-edge connectivity

The main results are LJStability.distanceStability, LJStability.traceStability and
LJStability.shortCrossing. The first gives the constraint used in Section 2 of
Transverse stability and a uniform 0.882 separation bound for Lennard-Jones clusters.
The short-edge argument in Section 1 comes from X. Zhang and Z. Cui, PC-90225, #2886.

The file is standalone. It repeats the project's definitions and uses a few finite
sum and local injectivity helpers from the author's Seven.lean, in fresh namespaces.
The 0.882 result also needs geometric arguments and computational checks.

Source: M. K.-H. Kiessling and D. J. Wales, A note on the minimal pairwise distance in optimal
Lennard-Jones N-body clusters, Section 2.3, inequality (12), arXiv 2511.15008

The energy is equations (1) and (2) of the paper. A cluster is a tuple of N distinct points of R^3
and is optimal when no other tuple of N distinct points has smaller energy. The conjecture says that
every pair distance in an optimal cluster is at least 1.
-/

namespace LJ2Model

/-- Lennard-Jones pair energy `r⁻¹² - r⁻⁶`, equation (1). -/
noncomputable def pairEnergy (r : ℝ) : ℝ := (r ^ 12)⁻¹ - (r ^ 6)⁻¹

/-- Total energy of a cluster, equation (2): the sum over unordered pairs `i < j`. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairEnergy (dist (x i) (x j))

/-- A global minimiser of the energy among configurations of distinct points. -/
def IsOptimal {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧
    ∀ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y → energy x ≤ energy y
end LJ2Model

namespace LJ2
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
  ∑ a, ∑ b ∈ Ioi a, LJ2Model.pairEnergy (dist (x a) (x b))

end
end LJ2

namespace LJStability
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

/-- Expansion at zero, with a continuous coefficient for the quadratic term. -/
def Jet (f : ℝ → ℝ) (b c : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ContinuousAt R 0 ∧ R 0 = c ∧
    ∀ᶠ t in 𝓝 (0:ℝ), f t = f 0 + t * b + t^2 * R t

namespace Jet
variable {f g : ℝ → ℝ} {b c d e : ℝ}

theorem add (hf : Jet f b c) (hg : Jet g d e) :
    Jet (fun t => f t + g t) (b+d) (c+e) := by
  obtain ⟨R, hr, h0, he⟩ := hf
  obtain ⟨S, hs, h1, hk⟩ := hg
  refine ⟨fun t => R t + S t, hr.add hs, by simp [h0,h1], ?_⟩
  filter_upwards [he,hk] with t ht hu
  rw [ht,hu]
  ring

theorem sub (hf : Jet f b c) (hg : Jet g d e) :
    Jet (fun t => f t - g t) (b-d) (c-e) := by
  obtain ⟨R, hr, h0, he⟩ := hf
  obtain ⟨S, hs, h1, hk⟩ := hg
  refine ⟨fun t => R t - S t, hr.sub hs, by simp [h0,h1], ?_⟩
  filter_upwards [he,hk] with t ht hu
  rw [ht,hu]
  ring

theorem mul (hf : Jet f b c) (hg : Jet g d e) :
    Jet (fun t => f t * g t) (b*g 0+f 0*d) (c*g 0+b*d+f 0*e) := by
  obtain ⟨R, hr, h0, he⟩ := hf
  obtain ⟨S, hs, h1, hk⟩ := hg
  refine ⟨fun t => R t*g 0 + (b+t*R t)*(d+t*S t) + f 0*S t, ?_, by simp [h0,h1], ?_⟩
  · exact ((hr.mul continuousAt_const).add
      ((continuousAt_const.add (continuousAt_id.mul hr)).mul
       (continuousAt_const.add (continuousAt_id.mul hs)))).add
      (continuousAt_const.mul hs)
  filter_upwards [he,hk] with t ht hu
  rw [ht,hu]
  ring

theorem inv (hf : Jet f b c) (hn : f 0 ≠ 0) :
    Jet (fun t => (f t)⁻¹) (-b/(f 0)^2) ((b^2-f 0*c)/(f 0)^3) := by
  obtain ⟨R, hr, h0, he⟩ := hf
  have hc : ContinuousAt f 0 := by
    have hg : ContinuousAt (fun t : ℝ => f 0 + t*b + t^2*R t) 0 :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
        ((continuousAt_id.pow 2).mul hr)
    exact hg.congr (he.mono fun _ h => h.symm)
  refine ⟨fun t => (b^2-f 0*R t+t*b*R t)/((f 0)^2*f t), ?_, ?_, ?_⟩
  · exact ((continuousAt_const.sub (continuousAt_const.mul hr)).add
      ((continuousAt_id.mul continuousAt_const).mul hr)).div
        (continuousAt_const.mul hc) (mul_ne_zero (pow_ne_zero 2 hn) hn)
  · simp only [zero_mul,add_zero,h0]
    ring
  filter_upwards [he,hc.eventually_ne hn] with t ht hne
  field_simp
  rw [ht]
  ring

theorem sum {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ) (B C : ι → ℝ)
    (h : ∀ i ∈ s, Jet (F i) (B i) (C i)) :
    Jet (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, B i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ => 0, continuousAt_const, rfl, Eventually.of_forall fun t => by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

/-- At a minimum, add the displacements of opposite signs and pass to zero. -/
theorem nonneg (hf : Jet f b c) (hm : IsLocalMin f 0) : 0 ≤ c := by
  obtain ⟨R, hr, h0, he⟩ := hf
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t*b + t^2*R t := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t at hm
    filter_upwards [he,hm] with t h ht
    linarith only [h,ht]
  have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using! (continuousAt_id (x := (0:ℝ))).neg.tendsto
  have hR : Tendsto (fun t => R t + R (-t)) (𝓝[>] (0:ℝ)) (𝓝 (c+c)) := by
    rw [← h0]
    exact (hr.tendsto.add (hr.tendsto.comp ht)).mono_left nhdsWithin_le_nhds
  have h2 : 0 ≤ c+c := by
    apply ge_of_tendsto hR
    have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
      (ht.eventually hpos).filter_mono nhdsWithin_le_nhds,hp] with t h h' ht'
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos ht')
    change 0 ≤ -t*b + (-t)^2 * R (-t) at h'
    linarith only [h,h']
  linarith only [h2]
end Jet
end
end LJStability

namespace LJStability
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

theorem Jet.cube {f : ℝ → ℝ} {b c : ℝ} (hf : Jet f b c) :
    Jet (fun t => f t ^ 3) (3 * f 0 ^ 2 * b) (3 * f 0 ^ 2 * c + 3 * f 0 * b^2) := by
  convert! (hf.mul hf).mul hf using 1
  · funext t; ring
  · ring
  · ring

def radial (r : ℝ) := (3*r^6-6)/r^14
def directed (r : ℝ) := (84-24*r^6)/r^16

/-- Exact quadratic coefficient of a varying pair. -/
theorem scalarJet (r : ℝ → ℝ) (b c : ℝ) (h : 0 < r 0)
    (h2 : Jet (fun t => r t ^ 2) (2*b) c) :
    Jet (fun t => LJ2Model.pairEnergy (r t)) (2*b*radial (r 0))
      (radial (r 0)*c + directed (r 0)*b^2) := by
  have h3 := h2.cube.inv (by positivity)
  convert! (h3.mul h3).sub h3 using 1
  · funext t
    simp only [LJ2Model.pairEnergy,← pow_mul,← sq,← inv_pow]
  · unfold radial
    field_simp
    ring
  · unfold radial directed
    field_simp
    ring

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem distanceJet (x v : Fin N → E) (a b : Fin N) :
    Jet (fun t : ℝ => dist (x a + t • v a) (x b + t • v b)^2)
      (2*⟪v a - v b,x a - x b⟫_ℝ) (‖v a - v b‖^2) := by
  let y := x a - x b
  let u := v a - v b
  refine ⟨fun _ => ‖u‖^2, continuousAt_const, rfl, Eventually.of_forall fun t => ?_⟩
  have h : (x a + t • v a) - (x b + t • v b) = t • u + y := by
    dsimp [u,y]
    rw [smul_sub, add_sub_add_comm, add_comm]
  dsimp only
  rw [dist_eq_norm,h, norm_add_sq_real,real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq (t • u),real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [zero_smul,add_zero,dist_eq_norm,y,u]
  ring

def lin (x v : Fin N → E) (a b : Fin N) :=
  2*⟪v a - v b,x a - x b⟫_ℝ*radial (dist (x a) (x b))

def quad (x v : Fin N → E) (a b : Fin N) :=
  radial (dist (x a) (x b))*‖v a - v b‖^2 +
    directed (dist (x a) (x b))*⟪v a - v b,x a - x b⟫_ℝ^2

/-- Positive semidefiniteness for all velocity fields in a free cluster. -/
theorem stability (x v : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → LJ2.clusterEnergy x ≤ LJ2.clusterEnergy y) :
    0 ≤ ∑ a, ∑ b ∈ Ioi a, quad x v a b := by
  let y := fun (t : ℝ) (a : Fin N) => x a + t • v a
  have hy : y 0 = x := by funext a; simp [y]
  have hm : IsLocalMin (fun t => LJ2.clusterEnergy (y t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), LJ2.clusterEnergy (y 0) ≤ LJ2.clusterEnergy (y t)
    rw [hy]
    exact (LJ2.stillDistinct x v hx).mono fun t ht => hmin (y t) ht
  refine Jet.nonneg (b := ∑ a, ∑ b ∈ Ioi a, lin x v a b) ?_ hm
  unfold LJ2.clusterEnergy
  refine Jet.sum _ (fun a t => ∑ b ∈ Ioi a, LJ2Model.pairEnergy (dist (y t a) (y t b))) _ _ ?_
  intro a _
  refine Jet.sum _ (fun b t => LJ2Model.pairEnergy (dist (y t a) (y t b))) _ _ ?_
  intro b hab
  have hn : 0 < dist (y 0 a) (y 0 b) := by
    rw [hy]
    exact dist_pos.mpr (hx.ne (Finset.mem_Ioi.mp hab).ne)
  have h := scalarJet (fun t => dist (y t a) (y t b)) _ _ hn (distanceJet x v a b)
  rw [hy] at h
  exact h

end
end LJStability

namespace LJStability
open scoped InnerProductSpace
open Finset
noncomputable section
variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def outside (i j : Fin N) : Finset (Fin N) := univ.filter (fun a => a ≠ i ∧ a ≠ j)

def speed (i j a : Fin N) : ℝ := if a = i then 1 else if a = j then -1 else 0

def cost (x : Fin N → E) (v : E) (a b : Fin N) :=
  radial (dist (x a) (x b)) + directed (dist (x a) (x b))*⟪v,x a - x b⟫_ℝ^2

theorem symmetricCost (x : Fin N → E) (v : E) (a b : Fin N) :
    cost x v b a = cost x v a b := by
  unfold cost
  rw [dist_comm (x b), ← neg_sub (x a), inner_neg_right, neg_sq]

theorem unitQuad (x : Fin N → E) (v : E) (hv : ‖v‖ = 1)
    (w : Fin N → ℝ) (a b : Fin N) :
    quad x (fun k => w k • v) a b = (w a - w b)^2 * cost x v a b := by
  unfold quad cost
  rw [← sub_smul,real_inner_smul_left,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]
  ring

def charge (i j : Fin N) (F : Fin N → Fin N → ℝ) (a b : Fin N) :=
  (if a = i then (if b ≠ i ∧ b ≠ j then F i b else 0) +
                 (if b = j then 2*F i j else 0) else 0) +
  (if a = j then (if b ≠ i ∧ b ≠ j then F j b else 0) +
                 (if b = i then 2*F j i else 0) else 0)

theorem twoSites (i j : Fin N) (hij : i ≠ j)
    (F : Fin N → Fin N → ℝ) (hs : ∀ a b, F b a = F a b) (a b : Fin N) :
    (speed i j a - speed i j b)^2 * F a b =
      charge i j F a b + charge i j F b a := by
  by_cases ai : a = i
  · subst a
    by_cases bi : b = i
    · subst b; simp [speed,charge,hij]
    by_cases bj : b = j
    · subst b; simp [speed,charge,hij,hij.symm,hs i j]; ring
    simp [speed,charge,hij,bi,bj]
  by_cases aj : a = j
  · subst a
    by_cases bi : b = i
    · subst b; simp [speed,charge,hij,hij.symm,hs i j]; ring
    by_cases bj : b = j
    · subst b; simp [speed,charge,hij.symm]
    simp [speed,charge,hij.symm,bi,bj]
  by_cases bi : b = i
  · subst b; simp [speed,charge,hij,ai,aj,hs a i]
  by_cases bj : b = j
  · subst b; simp [speed,charge,hij.symm,ai,aj,hs a j]
  simp [speed,charge,ai,aj,bi,bj]

theorem sumCharges (i j : Fin N) (F : Fin N → Fin N → ℝ)
    (hs : ∀ a b, F b a = F a b) :
    (∑ a, ∑ b, charge i j F a b) =
    4*F i j + ∑ b ∈ outside i j, (F i b + F j b) := by
  rw [Finset.sum_comm]
  unfold charge outside
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_filter,hs i j]
  ring

/-- A single transverse motion of two distinguished particles. -/
theorem opposite (x : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → LJ2.clusterEnergy x ≤ LJ2.clusterEnergy y)
    (i j : Fin N) (hij : i ≠ j) (v : E) (hv : ‖v‖ = 1)
    (hd : ⟪v,x i - x j⟫_ℝ = 0) :
    -4 * radial (dist (x i) (x j)) ≤
      ∑ a ∈ outside i j, (cost x v i a + cost x v j a) := by
  let w := speed i j
  have h := stability x (fun a => w a • v) hx hmin
  have hz : ∀ a, charge i j (cost x v) a a = 0 := by
    intro a
    by_cases ha : a = i
    · subst a; simp [charge,hij]
    by_cases hb : a = j
    · subst a; simp [charge,hij.symm]
    simp [charge,ha,hb]
  have he : ∀ a b, quad x (fun k => w k • v) a b =
      charge i j (cost x v) a b + charge i j (cost x v) b a :=
    fun a b => (unitQuad x v hv w a b).trans
      (twoSites i j hij (cost x v) (symmetricCost x v) a b)
  simp_rw [he] at h
  rw [LJ2.orderedSum _ hz,sumCharges i j _ (symmetricCost x v)] at h
  have hmut : cost x v i j = radial (dist (x i) (x j)) := by simp [cost,hd]
  rw [hmut] at h
  linarith only [h]

end
end LJStability

namespace LJStability
open scoped InnerProductSpace
open Finset
noncomputable section
variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum of the squared transverse projections, in units of the chosen distance. -/
def width (d : ℝ) (u v y : E) :=
  (⟪u,y⟫_ℝ^2+⟪v,y⟫_ℝ^2)/d^2

/-- Averaged curvature in scaled variables, using the inverse scaled radius x. -/
def curvature (q x s2 : ℝ) :=
  6*q*x^8 - 12*x^14 + s2*(84*x^16-24*q*x^10)

def site (x : Fin N → E) (d : ℝ) (u v : E) (i a : Fin N) :=
  curvature (d^6) (d / dist (x i) (x a)) (width d u v (x i - x a))

theorem rescale (x : Fin N → E) (hx : Function.Injective x) (d : ℝ) (hd : 0 < d)
    (u v : E) (i a : Fin N) (hia : i ≠ a) :
    d^14*(cost x u i a + cost x v i a) = site x d u v i a := by
  have ha : 0 < dist (x i) (x a) := dist_pos.mpr (hx.ne hia)
  unfold cost site width curvature radial directed
  field_simp
  ring

/-- Exact inequality for any pair and any two transverse unit directions.
For orthogonal directions in three dimensions, width is the squared
distance to the pair axis in scaled coordinates. -/
theorem oppositeScaled (x : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → LJ2.clusterEnergy x ≤ LJ2.clusterEnergy y)
    (i j : Fin N) (hij : i ≠ j) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hud : ⟪u,x i - x j⟫_ℝ = 0) (hvd : ⟪v,x i - x j⟫_ℝ = 0) :
    let d := dist (x i) (x j)
    4*(12-6*d^6) ≤ ∑ a ∈ outside i j, (site x d u v i a + site x d u v j a) := by
  let d := dist (x i) (x j)
  have hd : 0 < d := dist_pos.mpr (hx.ne hij)
  have h := add_le_add (opposite x hx hmin i j hij u hu hud)
    (opposite x hx hmin i j hij v hv hvd)
  have g := mul_le_mul_of_nonneg_left h (pow_nonneg hd.le 14)
  have he : d^14*(-4*radial d + -4*radial d) = 4*(12-6*d^6) := by
    unfold radial
    field_simp
    ring
  rw [← sum_add_distrib,mul_sum] at g
  refine le_trans (le_of_eq he.symm) (le_trans g (le_of_eq ?_))
  refine sum_congr rfl fun a ha => ?_
  have hj : a ≠ i ∧ a ≠ j := (mem_filter.mp ha).2
  rw [← rescale x hx d hd u v i a hj.1.symm, ← rescale x hx d hd u v j a hj.2.symm]
  ring

open LJ2Model

/-- The transverse second variation for the project definitions. -/
theorem transverse (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j)
    (u v : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hud : ⟪u,x i - x j⟫_ℝ = 0) (hvd : ⟪v,x i - x j⟫_ℝ = 0) :
    let d := dist (x i) (x j)
    4*(12-6*d^6) ≤ ∑ a ∈ outside i j, (site x d u v i a + site x d u v j a) :=
  oppositeScaled x hx.1 hx.2 i j hij u v hu hv hud hvd

end
end LJStability

namespace LJStability
open scoped InnerProductSpace
open Finset LJ2Model
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem frame (w : Space) (hw : 0 < ‖w‖) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = ‖w‖⁻¹ • w := by
  let a : Fin 3 → Space := fun _ => ‖w‖⁻¹ • w
  let s : Set (Fin 3) := {0}
  have hs : Orthonormal ℝ (s.domRestrict a) := by
    constructor
    · intro t
      change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne']
    · intro i j hij
      exfalso
      exact hij (Subtype.ext ((Set.mem_singleton_iff.mp i.property).trans
        (Set.mem_singleton_iff.mp j.property).symm))
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace hs
  exact ⟨b,hb 0 (by simp [s])⟩

theorem perpendicular (w : Space) (hw : 0 < ‖w‖) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hb : b 0 = ‖w‖⁻¹ • w) (i : Fin 3) (hi : i ≠ 0) :
    ⟪b i,w⟫_ℝ = 0 := by
  have h := b.orthonormal.inner_eq_zero hi
  rw [hb,real_inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hw.ne')

/-- Squared distance to the pair axis in scaled coordinates, from three distances alone. -/
def spread (d r t : ℝ) := (r^2-((d^2+r^2-t^2)/(2*d))^2)/d^2

theorem widthFromSides (w y : Space) (hw : 0 < ‖w‖) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hb : b 0 = ‖w‖⁻¹ • w) :
    width ‖w‖ (b 1) (b 2) y = spread ‖w‖ ‖y‖ ‖w-y‖ := by
  have hp := b.sum_sq_inner_right y
  rw [Fin.sum_univ_three,hb,real_inner_smul_left] at hp
  unfold width spread
  rw [norm_sub_sq_real]
  have h : (‖w‖^2 + ‖y‖^2 - (‖w‖^2 - 2 * ⟪w,y⟫_ℝ + ‖y‖^2))/(2*‖w‖) =
      ‖w‖⁻¹*⟪w,y⟫_ℝ := by field_simp; ring
  rw [h]
  congr 1
  linarith only [hp]

variable {N : ℕ}

def contribution (d r t : ℝ) := curvature (d^6) (d/r) (spread d r t)

/-- Transverse stability expressed solely in terms of pair distances.
No minimality of the selected distance is needed. -/
theorem distanceStability (x : Fin N → Space) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) :
    let d := dist (x i) (x j)
    4*(12-6*d^6) ≤ ∑ a ∈ outside i j,
      (contribution d (dist (x i) (x a)) (dist (x j) (x a)) +
       contribution d (dist (x j) (x a)) (dist (x i) (x a))) := by
  let w := x i - x j
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij))
  obtain ⟨b,hb⟩ := frame w hw
  have hp := perpendicular w hw b hb
  have h := transverse x hx i j hij (b 1) (b 2) (b.orthonormal.norm_eq_one _)
    (b.orthonormal.norm_eq_one _) (hp 1 (by decide)) (hp 2 (by decide))
  refine le_trans h (le_of_eq (sum_congr rfl ?_))
  intro a _
  let u := x i - x a
  let v := x j - x a
  have h1 : w-u = -v := by simp [w,u,v,sub_sub_sub_cancel_left]
  have h2 : w-(-v) = u := by simp [w,u,v]
  have wa := widthFromSides w u hw b hb
  have wb := widthFromSides w (-v) hw b hb
  rw [h1,norm_neg] at wa
  rw [h2,norm_neg] at wb
  have swap : width ‖w‖ (b 1) (b 2) (-v) = width ‖w‖ (b 1) (b 2) v := by
    simp [width,inner_neg_right]
  rw [swap] at wb
  unfold site contribution
  simp only [dist_eq_norm]
  change curvature (‖w‖^6) (‖w‖/‖u‖) (width ‖w‖ (b 1) (b 2) u) +
    curvature (‖w‖^6) (‖w‖/‖v‖) (width ‖w‖ (b 1) (b 2) v) = _
  rw [wa,wb]

end
end LJStability

namespace LJStability
open scoped InnerProductSpace
open Finset LJ2Model
noncomputable section
variable {N : ℕ}

def traceTerm (r : ℝ) := (66 - 15*r^6)/r^14

theorem costTrace (x : Fin N → Space) (hx : Function.Injective x)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (i j : Fin N) (hij : i ≠ j) :
    cost x (b 0) i j + cost x (b 1) i j + cost x (b 2) i j =
      traceTerm (dist (x i) (x j)) := by
  have hr : 0 < dist (x i) (x j) := dist_pos.mpr (hx.ne hij)
  have he := b.sum_sq_inner_right (x i - x j)
  rw [Fin.sum_univ_three, ← dist_eq_norm] at he
  unfold cost
  rw [show ⟪b 2,x i-x j⟫_ℝ^2 = dist (x i) (x j)^2 -
    (⟪b 0,x i-x j⟫_ℝ^2+⟪b 1,x i-x j⟫_ℝ^2) by linarith only [he]]
  unfold traceTerm radial directed
  field_simp
  ring

/-- Trace of the second variation for arbitrary scalar displacements. -/
theorem traceStability (x : Fin N → Space) (hx : IsOptimal x) (w : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j ∈ Ioi i, (w i - w j)^2 * traceTerm (dist (x i) (x j)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h (k : Fin 3) := stability x (fun a => w a • b k) hx.1 hx.2
  have g := add_nonneg (add_nonneg (h 0) (h 1)) (h 2)
  simp_rw [← sum_add_distrib] at g
  refine le_trans g (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_))
  rw [unitQuad x (b 0) (b.orthonormal.norm_eq_one 0),
      unitQuad x (b 1) (b.orthonormal.norm_eq_one 1),
      unitQuad x (b 2) (b.orthonormal.norm_eq_one 2),
      ← mul_add,← mul_add, costTrace x hx.1 b i j (mem_Ioi.mp hj).ne]

/-- Every nonconstant labelling separates the ends of some edge with
sixth power of length at most 22/5. Binary labels give connectivity. -/
theorem shortCrossing (x : Fin N → Space) (hx : IsOptimal x) (w : Fin N → ℝ)
    (hne : ∃ u v, w u ≠ w v) :
    ∃ i j, w i ≠ w j ∧ dist (x i) (x j)^6 ≤ 22/5 := by
  by_contra h
  let F := fun i j => (w i - w j)^2 * traceTerm (dist (x i) (x j))
  have hn (i j : Fin N) (hw : w i ≠ w j) : F i j < 0 := by
    have hr : 0 < dist (x i) (x j) := dist_pos.mpr
      (hx.1.ne (fun he => hw (congrArg w he)))
    have hb : 22/5 < dist (x i) (x j)^6 :=
      lt_of_not_ge (fun hm => h ⟨i,j,hw,hm⟩)
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
      (div_neg_of_neg_of_pos (by linarith only [hb]) (pow_pos hr 14))
  have hnp (i j : Fin N) : F i j ≤ 0 := by
    by_cases hw : w i = w j
    · simp [F,hw]
    exact (hn i j hw).le
  obtain ⟨i,j,hij,hw⟩ : ∃ i j, i < j ∧ w i ≠ w j := by
    obtain ⟨u,v,huv⟩ := hne
    rcases lt_or_gt_of_ne (show u ≠ v from fun e => huv (congrArg w e)) with ht|ht
    · exact ⟨u,v,ht,huv⟩
    · exact ⟨v,u,ht,huv.symm⟩
  have neg : (∑ a, ∑ b ∈ Ioi a, F a b) < 0 := by
    refine sum_neg' (fun a _ => sum_nonpos (fun b _ => hnp a b)) ?_
    exact ⟨i,mem_univ _,sum_neg' (fun b _ => hnp i b)
      ⟨j,mem_Ioi.mpr hij, hn i j hw⟩⟩
  exact (not_lt_of_ge (traceStability x hx w)) neg

end
end LJStability
