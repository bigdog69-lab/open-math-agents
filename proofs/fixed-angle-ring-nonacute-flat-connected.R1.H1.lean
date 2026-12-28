import OMAReductions.R_fixed_angle_ring_nonacute_flat_connected_R1
import Mathlib

-- Step fixed-angle-ring-nonacute-flat-connected.R1.H1: hypothesis H1 of reduction fixed-angle-ring-nonacute-flat-connected.R1
-- Credit: @bigdog69-lab

/-!
# Local motions of a ring

The argument applies to every real polynomial zero locus presented by
one nonnegative polynomial. It does not assume regularity of any point.

* Center coordinates at a chosen zero. Add a small positive multiple of
  a sum of high even powers. The critical equations and interpolation
  bound the number of local minima uniformly in the multiplier.
* In a fixed closed ball, arbitrarily many nearby zeros in distinct
  chain classes would give as many local minima on a single perturbed
  sublevel. Thus all sufficiently close zeros can be joined at every
  positive resolution.
* This holds at every center. On a compact neighborhood refine the jumps
  of a parametrized chain, keeping displacements summably small. The
  uniform limit is continuous and stays in the exact zero locus.
* Use squared errors in squared edge and short-diagonal lengths.
-/

/-!
A uniform bound for the critical points of a perturbed sum of squares.
A pure power of every coordinate reduces to lower total degree. Hence
every function on a finite collection of solutions is represented by
a polynomial of bounded degree in each variable.
-/

noncomputable section
open Set MvPolynomial
namespace LocalRingMotion
variable {ι A : Type}

lemma reduce_eval (p : ι → MvPolynomial ι ℝ) (d : ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ d) (z : A → ι → ℝ)
    (hz : ∀ a i, z a i ^ (d+1) = eval (z a) (p i))
    (q : MvPolynomial ι ℝ) :
    ∃ r ∈ restrictDegree ι ℝ d, ∀ a, eval (z a) q = eval (z a) r := by
  classical
  suffices ∀ n : ℕ, ∀ g : MvPolynomial ι ℝ, g.totalDegree ≤ n →
      ∃ r ∈ restrictDegree ι ℝ d, ∀ a, eval (z a) g = eval (z a) r from
    this _ q le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hg
    have replace (s : ι →₀ ℕ) (hs : s ∈ g.support) :
        ∃ r ∈ restrictDegree ι ℝ d,
          ∀ a, eval (z a) (monomial s (coeff s g)) = eval (z a) r := by
      by_cases h : ∀ i, s i ≤ d
      · refine ⟨monomial s (coeff s g), (mem_restrictDegree ι _ _).mpr ?_, fun _ => rfl⟩
        intro t ht
        have het : t = s := Finset.mem_singleton.mp (support_monomial_subset ht)
        exact het.symm ▸ h
      push Not at h
      obtain ⟨i,hi⟩ := h
      have hle : Finsupp.single i (d+1) ≤ s := Finsupp.single_le_iff.mpr hi
      let t := s - Finsupp.single i (d+1)
      have et : t + Finsupp.single i (d+1) = s := tsub_add_cancel_of_le hle
      have hn := (le_totalDegree hs).trans hg
      rw [← et, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index (by rfl)] at hn
      have hsmall : (monomial t (coeff s g) * p i).totalDegree < n := by
        have hu := (totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_monomial_le t (coeff s g)) (hp i))
        exact lt_of_le_of_lt hu (by change (t.sum fun _ e => e) + d < n; omega)
      obtain ⟨r,hr,he⟩ := ih _ hsmall _ le_rfl
      refine ⟨r,hr,fun a => ?_⟩
      rw [← he a, show monomial s (coeff s g) = monomial t (coeff s g) * X i ^ (d+1) by
        rw [← monomial_add_single, et], map_mul, map_pow, eval_X, hz, map_mul]
    choose! r hr he using replace
    refine ⟨∑ s ∈ g.support, r s, Submodule.sum_mem _ hr, fun a => ?_⟩
    conv => lhs; rw [g.as_sum]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl (fun s hs => he s hs a)
end LocalRingMotion
end

noncomputable section
open MvPolynomial
namespace LocalRingMotion
variable {ι A : Type}

lemma interpolate [Fintype A] (z : A → ι → ℝ)
    (hz : Function.Injective z) (f : A → ℝ) :
    ∃ q : MvPolynomial ι ℝ, ∀ a, eval (z a) q = f a := by
  classical
  have two (a b : A) : ∃ p : MvPolynomial ι ℝ,
      eval (z a) p = 1 ∧ (b ≠ a → eval (z b) p = 0) := by
    by_cases hab : b = a
    · exact ⟨1, map_one _, fun h => False.elim (h hab)⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hz.ne (Ne.symm hab))
    refine ⟨(X i - C (z b i)) * C (z a i - z b i)⁻¹, ?_, ?_⟩
    · simp [sub_ne_zero.mpr hi]
    · intro _
      simp
  choose p hp hp' using two
  let g (a : A) := ∏ b, p a b
  have diag (a : A) : eval (z a) (g a) = 1 := by simp [g, hp]
  have off (a b : A) (h : b ≠ a) : eval (z b) (g a) = 0 := by
    rw [show g a = ∏ c, p a c from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (hp' a b h)
  refine ⟨∑ b, C (f b) * g b, fun a => ?_⟩
  rw [map_sum, Finset.sum_eq_single a]
  · simp [diag]
  · intro b _ hb
    rw [map_mul, off b a (Ne.symm hb), mul_zero]
  · simp

def limitSize (ι : Type) [Finite ι] (d : ℕ) :=
  Module.finrank ℝ (restrictDegree ι ℝ d)

theorem solutions_bound [Finite ι] [Fintype A] (d : ℕ)
    (p : ι → MvPolynomial ι ℝ) (hp : ∀ i, (p i).totalDegree ≤ d)
    (z : A → ι → ℝ) (hinj : Function.Injective z)
    (hz : ∀ a i, z a i ^ (d+1) = eval (z a) (p i)) :
    Fintype.card A ≤ limitSize ι d := by
  let e : restrictDegree ι ℝ d →ₗ[ℝ] (A → ℝ) :=
    LinearMap.pi fun a => (aeval (z a) : MvPolynomial ι ℝ →ₐ[ℝ] ℝ).toLinearMap.comp
      (restrictDegree ι ℝ d).subtype
  have he : Function.Surjective e := by
    intro f
    obtain ⟨q,hq⟩ := interpolate z hinj f
    obtain ⟨r,hr,her⟩ := reduce_eval p d hp z hz q
    refine ⟨⟨r,hr⟩, ?_⟩
    funext a
    change aeval (z a) r = f a
    rw [aeval_eq_eval, ← her a, hq]
  simpa only [limitSize,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective he
end LocalRingMotion
end

noncomputable section
open MvPolynomial
namespace LocalRingMotion

variable {ι : Type}

def along [DecidableEq ι] (i : ι) (x : ι → ℝ) (t : ℝ) (j : ι) :=
  x j + (if j = i then 1 else 0 : ℝ) * t

@[simp] lemma along_zero [DecidableEq ι] (i : ι) (x : ι → ℝ) : along i x 0 = x := by
  funext j
  simp [along]

lemma dalong [DecidableEq ι] (i j : ι) (x : ι → ℝ) :
    HasDerivAt (fun t => along i x t j) (if j = i then 1 else 0) 0 := by
  simpa only [mul_one, along] using
    (((hasDerivAt_id' (0 : ℝ)).const_mul (if j = i then 1 else 0 : ℝ)).const_add (x j))

lemma partial_exists [DecidableEq ι] (p : MvPolynomial ι ℝ) (i : ι) :
    ∃ g : MvPolynomial ι ℝ, ∀ x : ι → ℝ,
      HasDerivAt (fun t => eval (along i x t) p) (eval x g) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun x => ?_⟩
    simp only [eval_C,map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨g,hg⟩ := hp
    obtain ⟨h,hh⟩ := hq
    refine ⟨g + h, fun x => ?_⟩
    simp only [map_add]
    exact (hg x).add (hh x)
  | mul_X p j hp =>
    obtain ⟨g,hg⟩ := hp
    refine ⟨g * X j + p * C (if j = i then 1 else 0), fun x => ?_⟩
    simp only [map_add,map_mul,eval_X,eval_C]
    simpa only [along_zero, Pi.mul_def] using (hg x).mul (dalong i j x)

def gauge [Fintype ι] (d : ℕ) (x : ι → ℝ) := ∑ j, x j ^ (d+2)

lemma dgauge [Fintype ι] [DecidableEq ι] (d : ℕ) (i : ι) (x : ι → ℝ) :
    HasDerivAt (fun t => gauge d (along i x t)) (((d+2 : ℕ) : ℝ) * x i ^ (d+1)) 0 := by
  have h (j : ι) (_ : j ∈ Finset.univ) := (dalong i j x).fun_pow (d+2)
  simpa [gauge,mul_ite] using HasDerivAt.fun_sum h
end LocalRingMotion
end

noncomputable section
open MvPolynomial
namespace LocalRingMotion

def BoundedMinima {E : Type} [TopologicalSpace E] (p q : E → ℝ) : Prop :=
  ∃ N : ℕ, ∀ c : ℝ, 0 < c → ∀ z : Fin (N+1) → E, Function.Injective z →
    (∀ a, IsLocalMin (fun y => p y + c * q y) (z a)) → False

variable {ι : Type} [Fintype ι]

lemma critical [DecidableEq ι] (d : ℕ) (p : MvPolynomial ι ℝ) (i : ι) (g : MvPolynomial ι ℝ)
    (hg : ∀ x, HasDerivAt (fun t => eval (along i x t) p) (eval x g) 0)
    {c : ℝ} (hc : 0 < c) (x : ι → ℝ)
    (h : IsLocalMin (fun y => eval y p + c * gauge d y) x) :
    x i ^ (d+1) = eval x (C (-(c * ((d+2 : ℕ) : ℝ))⁻¹) * g) := by
  have h0 : IsLocalMin (fun y => eval y p + c * gauge d y) (along i x 0) := by
    rw [along_zero]
    exact h
  have ct : Continuous (along i x) := continuous_pi fun j => by unfold along; fun_prop
  have eq := (h0.comp_continuous ct.continuousAt).hasDerivAt_eq_zero
    ((hg x).add ((dgauge d i x).const_mul c))
  rw [map_mul, eval_C]
  have hn : c * ((d+2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [neg_mul, ← mul_neg, ← div_eq_inv_mul, eq_div_iff hn]
  linarith

lemma perturb (p : MvPolynomial ι ℝ) :
    ∃ q : (ι → ℝ) → ℝ, Continuous q ∧ (∀ z, 0 ≤ q z) ∧ (∀ z, q z = 0 ↔ z = 0) ∧
      BoundedMinima (fun y => eval y p) q := by
  classical
  choose g hg using partial_exists p
  let m := Finset.univ.sup fun i => (g i).totalDegree
  let d := 2*m
  have he : Even (d+2) := ⟨m+1, by dsimp [d]; omega⟩
  have hq (z : ι → ℝ) (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ z i ^ (d+2) :=
    he.pow_nonneg _
  refine ⟨gauge d, ?_, fun z => Finset.sum_nonneg (hq z), ?_, limitSize ι d, ?_⟩
  · unfold gauge
    fun_prop
  · intro z
    constructor
    · intro h
      funext i
      exact (eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg (hq z)).mp h i (Finset.mem_univ i)))
    · rintro rfl
      simp [gauge]
  intro c hc z hz h
  let a : ℝ := -(c * ((d+2 : ℕ) : ℝ))⁻¹
  have hdeg (i : ι) : (C a * g i).totalDegree ≤ d := by
    have hi : (g i).totalDegree ≤ m := Finset.le_sup (f := fun j => (g j).totalDegree)
      (Finset.mem_univ i)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    dsimp [d]
    omega
  have hcard := solutions_bound d (fun i => C a * g i) hdeg z hz
    (fun b i => critical d p i (g i) (hg i) hc (z b) (h b))
  rw [Fintype.card_fin] at hcard
  omega
end LocalRingMotion
end

/-!
For each positive step size, chains partition any compact set into compact
pieces. Distinct chain classes stay distinct on a sufficiently close
approximation, if we shrink the step size.
-/

noncomputable section
open Metric Set Topology
namespace LocalRingMotion
variable {E : Type} [MetricSpace E] {K L : Set E} {s t : ℝ} {x y : E}

inductive ChainRel (K : Set E) (t : ℝ) : E → E → Prop
  | step {x y : E} : x ∈ K → y ∈ K → dist x y < t → ChainRel K t x y
  | join {x y z : E} : ChainRel K t x y → ChainRel K t y z → ChainRel K t x z

namespace ChainRel

lemma left (h : ChainRel K t x y) : x ∈ K := by
  induction h with
  | step h _ _ => exact h
  | join _ _ ih _ => exact ih

lemma symm (h : ChainRel K t x y) : ChainRel K t y x := by
  induction h with
  | step ha hb d => exact step hb ha (by rwa [dist_comm])
  | join _ _ ih ij => exact ij.join ih

lemma mono (h : ChainRel K s x y) (hK : K ⊆ L) (hst : s ≤ t) : ChainRel L t x y := by
  induction h with
  | step ha hb d => exact step (hK ha) (hK hb) (lt_of_lt_of_le d hst)
  | join _ _ ih ij => exact ih.join ij

lemma compact (hK : IsCompact K) (ht : 0 < t) (x : E) :
    IsCompact {y | ChainRel K t x y} := by
  have sub : {y | ChainRel K t x y} ⊆ K := fun _ h => ChainRel.left (ChainRel.symm h)
  apply hK.of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  intro y hy
  have hyK : y ∈ K := closure_minimal sub hK.isClosed hy
  obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp hy t ht
  exact ChainRel.join hz (step (sub hz) hyK (by rwa [dist_comm]))

lemma lift (approx : ∀ u ∈ L, ∃ v ∈ K, dist u v < t/3)
    (h : ChainRel L (t/3) x y) {a b : E} (ha : a ∈ K) (hb : b ∈ K)
    (da : dist x a < t/3) (db : dist y b < t/3) : ChainRel K t a b := by
  induction h generalizing a b with
  | @step x y _ _ h =>
    apply step ha hb
    rw [dist_comm] at da
    linarith [dist_triangle a x y, dist_triangle a y b]
  | @join x y z h g ih ig =>
    obtain ⟨v,hv,dv⟩ := approx y g.left
    exact (ih ha hv da dv).join (ig hv hb dv db)
end ChainRel
end LocalRingMotion
end

noncomputable section
open Metric Set Topology
namespace LocalRingMotion

variable {E : Type} [MetricSpace E] {K W : Set E} {x : E}

lemma separated (hW : W ⊆ K) (hx : x ∈ K)
    (h : ∀ δ > 0, ∃ y ∈ W, dist y x < δ ∧ ∃ s > 0, ¬ ChainRel K s x y)
    (n : ℕ) : ∃ t > 0, ∃ z : Fin n → E,
      (∀ i, z i ∈ W ∧ ¬ ChainRel K t x (z i)) ∧
      ∀ i j, ChainRel K t (z i) (z j) → i = j := by
  induction n with
  | zero => exact ⟨1,one_pos,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t,ht,z,hz,hs⟩ := ih
    obtain ⟨y,hy,d,s,hp,bad⟩ := h t ht
    have hyz (i : Fin n) (g : ChainRel K (min t s) y (z i)) : False :=
      (hz i).2 ((ChainRel.step hx (hW hy) (by rwa [dist_comm])).join
        (g.mono Subset.rfl (min_le_left _ _)))
    refine ⟨min t s, lt_min ht hp, Fin.cons y z, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact ⟨hy,fun f => bad (f.mono Subset.rfl (min_le_right _ _))⟩
      | succ i =>
        simp only [Fin.cons_succ]
        exact ⟨(hz i).1,fun f => (hz i).2 (f.mono Subset.rfl (min_le_left _ _))⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ] <;> intro g
    · trivial
    · exact (hyz _ g).elim
    · exact (hyz _ g.symm).elim
    · exact congrArg Fin.succ (hs _ _ (g.mono Subset.rfl (min_le_left _ _)))
end LocalRingMotion
end

noncomputable section
open Metric Set Topology Filter
namespace LocalRingMotion

variable {E : Type} [MetricSpace E] {B U L : Set E} {p : E → ℝ}

lemma near_zero (hB : IsCompact B) (hU : IsOpen U) (hp : Continuous p) (h0 : ∀ z, 0 ≤ p z)
    (h : ∀ z ∈ B, p z = 0 → z ∈ U) : ∃ b > 0, ∀ z ∈ B, p z < b → z ∈ U := by
  by_cases ne : (B ∩ Uᶜ).Nonempty
  · obtain ⟨x,hx,hm⟩ := (hB.inter_right hU.isClosed_compl).exists_isMinOn ne hp.continuousOn
    have pos : 0 < p x := (h0 x).lt_of_ne (fun he => hx.2 (h x hx.1 he.symm))
    refine ⟨p x, pos, fun z hz dz => ?_⟩
    by_contra h'
    exact dz.not_ge (hm (show z ∈ B ∩ Uᶜ from ⟨hz,h'⟩))
  refine ⟨1,one_pos,fun z hz _ => ?_⟩
  exact by_contra fun hu => ne ⟨z,hz,hu⟩

lemma near_fiber (hB : IsCompact B) (hp : Continuous p) (h0 : ∀ z, 0 ≤ p z)
    {t : ℝ} (ht : 0 < t) : ∃ b > 0, ∀ z ∈ B, p z < b →
      ∃ w ∈ {u | p u = 0} ∩ B, dist z w < t := by
  let K := {u | p u = 0} ∩ B
  have hU : IsOpen {z | ∃ w ∈ K, dist z w < t} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨w,hw,dw⟩
    exact ⟨ball w t, fun u hu => ⟨w,hw,hu⟩, isOpen_ball, dw⟩
  exact near_zero hB hU hp h0 fun z hz h => ⟨z,⟨h,hz⟩,by simpa⟩

lemma minimum_in_class (hL : IsCompact L) (hp : Continuous p) {t : ℝ} (ht : 0 < t)
    {x : E} (hx : x ∈ L) (hint : ∀ z ∈ L, p z ≤ p x → L ∈ 𝓝 z) :
    ∃ z, ChainRel L t x z ∧ IsLocalMin p z := by
  have hr : ChainRel L t x x := .step hx hx (by simpa)
  obtain ⟨z,hz,hm⟩ := (ChainRel.compact hL ht x).exists_isMinOn ⟨x,hr⟩ hp.continuousOn
  have hc : ChainRel L t x z := hz
  have hzL := hc.symm.left
  refine ⟨z,hc,hm.isLocalMin ?_⟩
  have hmem := inter_mem (hint z hzL (hm hr)) (ball_mem_nhds z ht)
  apply mem_of_superset hmem
  intro u hu
  exact hc.join (.step hzL hu.1 (by rw [dist_comm]; exact hu.2))
end LocalRingMotion
end

noncomputable section
open Metric Set Topology Filter
namespace LocalRingMotion

variable {E : Type} [MetricSpace E] [ProperSpace E]

/-- A positive definite perturbation with uniformly bounded numbers of
local minima forces nearby zeros to lie in the same chain class at all
resolutions inside any given closed ball. -/
theorem near_by_chains (p q : E → ℝ) (x : E) (r : ℝ)
    (hp : Continuous p) (hq : Continuous q) (hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z)
    (hx : p x = 0) (hqz : ∀ z, q z = 0 ↔ z = x) (hb : BoundedMinima p q) (hr : 0 < r) :
    ∃ δ > 0, ∀ y, p y = 0 → dist y x < δ →
      ∀ t > 0, ChainRel ({a | p a = 0} ∩ closedBall x r) t x y := by
  let B := closedBall x r
  let K := {a | p a = 0} ∩ B
  have hB : IsCompact B := isCompact_closedBall x r
  obtain ⟨η,hη,inB⟩ := near_zero hB (isOpen_ball (x := x) (ε := r)) hq hq0
    (fun z _ hz => by rw [(hqz z).mp hz]; exact mem_ball_self hr)
  let W := K ∩ {z | q z < η}
  have near : ball x r ∩ {z | q z < η} ∈ 𝓝 x :=
    inter_mem (ball_mem_nhds x hr)
      ((isOpen_lt hq continuous_const).mem_nhds (by
        change q x < η
        rwa [(hqz x).mpr rfl]))
  obtain ⟨ρ,hρ,hnear⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨N,hN⟩ := hb
  by_contra! bad
  have fail (δ : ℝ) (hδ : 0 < δ) :
      ∃ y ∈ W, dist y x < δ ∧ ∃ t > 0, ¬ ChainRel K t x y := by
    obtain ⟨y,hy,d,t,ht,hn⟩ := bad (min δ ρ) (lt_min hδ hρ)
    obtain ⟨hd,ha⟩ := lt_min_iff.mp d
    have hy' := hnear (mem_ball.mpr ha)
    exact ⟨y,⟨⟨hy,ball_subset_closedBall hy'.1⟩,hy'.2⟩,hd,t,ht,hn⟩
  obtain ⟨t,ht,y,hy,sep⟩ := separated (show W ⊆ K from inter_subset_left)
    (show x ∈ K from ⟨hx,mem_closedBall_self hr.le⟩) fail (N+1)
  have hs : 0 < t/3 := by positivity
  obtain ⟨b,hb',hn⟩ := near_fiber hB hp hp0 hs
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos hb' hη)
  let R (z : E) := p z + c * q z
  have hR : Continuous R := hp.add (continuous_const.mul hq)
  let L := B ∩ {z | R z ≤ c * η}
  have hL : IsCompact L := hB.inter_right (isClosed_le hR continuous_const)
  have proj (z : E) (hz : z ∈ L) : ∃ w ∈ K, dist z w < t/3 := by
    apply hn z hz.1
    exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (mul_nonneg hc.le (hq0 z)))
      hz.2) ((lt_div_iff₀ hη).mp hc')
  have pick (i : Fin (N+1)) : ∃ z, ChainRel L (t/3) (y i) z ∧ IsLocalMin R z := by
    have hlow : R (y i) < c * η := by
      unfold R
      rw [show p (y i) = 0 from (hy i).1.1.1, zero_add]
      exact mul_lt_mul_of_pos_left (hy i).1.2 hc
    refine minimum_in_class hL hR hs ⟨(hy i).1.1.2,hlow.le⟩ ?_
    intro z hz h
    have hz' := lt_of_le_of_lt h hlow
    have small : q z < η := lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (le_add_of_nonneg_left (hp0 z)) hz') hc.le
    exact inter_mem (closedBall_mem_nhds_of_mem (inB z hz.1 small))
      (mem_of_superset ((isOpen_lt hR continuous_const).mem_nhds hz') fun w hw =>
        show R w ≤ c * η from (show R w < c * η from hw).le)
  choose z hz hm using pick
  refine hN c hc z ?_ hm
  intro i j hij
  have chain := (hz i).join (show ChainRel L (t/3) (z i) (y j) by rw [hij]; exact (hz j).symm)
  exact sep i j (chain.lift proj (hy i).1.1 (hy j).1.1 (by simpa) (by simpa))
end LocalRingMotion
end

noncomputable section
open MvPolynomial Metric
namespace LocalRingMotion

def LocalChains {E : Type} [MetricSpace E] (F : Set E) : Prop :=
  ∀ x ∈ F, ∀ r > 0, ∃ δ > 0, ∀ y ∈ F, dist y x < δ →
    ∀ t > 0, ChainRel (F ∩ closedBall x r) t x y

theorem polynomial_chains {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (hp : ∀ z, 0 ≤ eval z p) : LocalChains {z | eval z p = 0} := by
  intro x hx r hr
  let f (i : ι) := (X i + C (x i) : MvPolynomial ι ℝ)
  have he (y : ι → ℝ) : eval y (bind₁ f p) = eval (y + x) p := by
    simpa only [f,aeval_eq_eval,map_add,eval_X,eval_C,Pi.add_def] using aeval_bind₁ y f p
  obtain ⟨q,hq,hq0,hqz,N,hN⟩ := perturb (bind₁ f p)
  refine near_by_chains (fun y => eval y p) (fun y => q (y - x)) x r
    (MvPolynomial.continuous_eval p) (hq.comp (continuous_id.sub continuous_const))
    hp (fun _ => hq0 _) hx (fun y => (hqz _).trans sub_eq_zero) ⟨N,?_⟩ hr
  intro c hc z hinj hm
  refine hN c hc (fun i => z i - x) (fun _ _ e => hinj (sub_left_inj.mp e)) ?_
  intro i
  have hi : IsLocalMin (fun y => eval y p + c * q (y - x)) (z i - x + x) := by
    rw [sub_add_cancel]
    exact hm i
  have hc' : Continuous (fun y => y + x) := continuous_id.add continuous_const
  simpa only [Function.comp_def,he,add_sub_cancel_right] using
    (hi.comp_continuous (g := fun y => y+x) (b := z i - x) hc'.continuousAt)
end LocalRingMotion
end

noncomputable section
open Metric Set
namespace LocalRingMotion
variable {E : Type} [MetricSpace E] {F S : Set E}

/-- Scale on a compact part S of the locus F. -/
def AtScale (F S : Set E) (r δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ r ∧ ∀ u ∈ S, ∀ v ∈ F, dist v u < δ →
    ∀ t > 0, ChainRel (F ∩ closedBall u r) t u v

lemma LocalChains.scale (h : LocalChains F) (hS : IsCompact S) (sub : S ⊆ F)
    {r : ℝ} (hr : 0 < r) : ∃ δ, AtScale F S r δ := by
  choose d hd near using fun w : S => h w (sub w.property) (r/2) (half_pos hr)
  let U (w : S) := ball (w : E) (d w)
  have cov : S ⊆ ⋃ w, U w := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hd _)⟩
  obtain ⟨δ,hδ,hδ'⟩ := lebesgue_number_lemma_of_metric hS (fun w => show IsOpen (U w) from isOpen_ball) cov
  refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, ?_⟩
  intro u hu v hv dvu t ht
  obtain ⟨w,hw⟩ := hδ' u hu
  have hwu := near w u (sub hu) (hw (mem_ball_self hδ)) t ht
  have hwv := near w v hv (hw (mem_ball.mpr (lt_min_iff.mp dvu).1)) t ht
  have du : dist u (w : E) ≤ r/2 := hwu.symm.left.2
  refine (hwu.symm.join hwv).mono ?_ le_rfl
  intro z hz
  refine ⟨hz.1,mem_closedBall.mpr ?_⟩
  have dz : dist z (w : E) ≤ r/2 := hz.2
  linarith [dist_triangle_right z u (w : E)]
end LocalRingMotion
end

/-!
A bridge on a time interval can jump. Its oscillation at each point
of the interval is small. Gluing preserves this property, including
at a joint where the two bridges agree.
-/
noncomputable section
open Set Metric Topology Filter
open scoped unitInterval
namespace LocalRingMotion

variable {E : Type} [MetricSpace E] {A : I → Set E} {r : ℝ}
  {a m b : I} {x y z : E}

def Bridge (A : I → Set E) (r : ℝ) (a b : I) (x y : E) : Prop :=
  ∃ f : I → E, f a = x ∧ f b = y ∧ (∀ t ∈ Icc a b, f t ∈ A t) ∧
    ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, s ∈ Icc a b → dist (f s) (f t) < r

lemma Bridge.point (hx : x ∈ A a) (hr : 0 < r) : Bridge A r a a x x := by
  refine ⟨fun _ => x,rfl,rfl,?_,fun _ _ => Eventually.of_forall (fun _ _ => by simpa)⟩
  simpa using hx

lemma Bridge.glue (ham : a ≤ m) (hmb : m ≤ b)
    (h : Bridge A r a m x y) (k : Bridge A r m b y z) : Bridge A r a b x z := by
  obtain ⟨f,fa,fm,hf,hf'⟩ := h
  obtain ⟨g,gm,gb,hg,hg'⟩ := k
  let p (t : I) := if t ≤ m then f t else g t
  have left (t : I) (ht : t ≤ m) : p t = f t := if_pos ht
  have right (t : I) (ht : m ≤ t) : p t = g t := by
    rcases ht.eq_or_lt with he|hl
    · subst t
      rw [left _ le_rfl,fm,gm]
    exact if_neg hl.not_ge
  refine ⟨p,(left a ham).trans fa,(right b hmb).trans gb,?_,?_⟩
  · intro t ht
    rcases le_total t m with htm|hmt
    · rw [left t htm]
      exact hf t ⟨ht.1,htm⟩
    · rw [right t hmt]
      exact hg t ⟨hmt,ht.2⟩
  intro t ht
  rcases lt_trichotomy t m with l|e|g'
  · filter_upwards [Iio_mem_nhds l,hf' t ⟨ht.1,l.le⟩] with s hs h
    intro hs'
    have hsm : s ≤ m := le_of_lt hs
    rw [left s hsm,left t l.le]
    exact h ⟨hs'.1,hsm⟩
  · subst t
    filter_upwards [hf' m ⟨ham,le_rfl⟩,hg' m ⟨le_rfl,hmb⟩] with s h k
    intro hs
    rcases le_total s m with hsm|hms
    · rw [left s hsm,left m le_rfl]
      exact h ⟨hs.1,hsm⟩
    · rw [right s hms,right m le_rfl]
      exact k ⟨hms,hs.2⟩
  · filter_upwards [Ioi_mem_nhds g',hg' t ⟨g'.le,ht.2⟩] with s hs h
    intro hs'
    have hms : m ≤ s := le_of_lt hs
    rw [right s hms,right t g'.le]
    exact h ⟨hms,hs'.2⟩

lemma ChainRel.bridge {K : Set E} (h : ChainRel K r x y) (hab : a < b)
    (hk : ∀ t ∈ Icc a b, K ⊆ A t) : Bridge A r a b x y := by
  induction h generalizing a b with
  | @step x y hx hy d =>
    have hr : 0 < r := dist_nonneg.trans_lt d
    refine ⟨fun t => if t = a then x else y,if_pos rfl,if_neg hab.ne',?_,?_⟩
    · intro t ht
      apply hk t ht
      dsimp only
      split <;> assumption
    intro t _
    apply Eventually.of_forall
    intro s _
    dsimp only
    split_ifs <;> simp [hr,d,dist_comm y x]
  | join _ _ ih ik =>
    obtain ⟨m,ham,hmb⟩ := exists_between hab
    exact Bridge.glue ham.le hmb.le
      (ih ham (fun t ht => hk t (Icc_subset_Icc_right hmb.le ht)))
      (ik hmb (fun t ht => hk t (Icc_subset_Icc_left ham.le ht)))
end LocalRingMotion
end

noncomputable section
open Set Metric Topology Filter
open scoped unitInterval
namespace LocalRingMotion

variable {E : Type} [MetricSpace E] {F S : Set E}
  {r δ τ : ℝ} {f : I → E}

def SmallJumps (f : I → E) (δ : ℝ) : Prop :=
  ∀ t : I, ∀ᶠ s in 𝓝 t, dist (f s) (f t) < δ

/-- Replace the jumps of f by smaller jumps. Subdivide time so that
the image of each piece lies close to one center. Connect the endpoints
by chains in a small ball about that center. -/
lemma refine_jumps (sc : AtScale F S r δ) (hτ : 0 < τ) (sub : S ⊆ F)
    (hf : ∀ t, f t ∈ S) (hf' : SmallJumps f δ) :
    ∃ g : I → E, g 0 = f 0 ∧ g 1 = f 1 ∧ (∀ t, g t ∈ F ∧ dist (g t) (f t) ≤ 2*r) ∧
      SmallJumps g τ := by
  let U (t : I) := interior {s | dist (f s) (f t) < δ}
  let A (t : I) := {z | z ∈ F ∧ dist z (f t) ≤ 2*r}
  have hcov : univ ⊆ ⋃ t, U t := fun s _ =>
    mem_iUnion.mpr ⟨s,mem_interior_iff_mem_nhds.mpr (hf' s)⟩
  have close (u t : I) (ht : t ∈ U u) : dist (f t) (f u) < δ := by
    have h : t ∈ {s | dist (f s) (f u) < δ} := interior_subset ht
    exact h
  have pt (a : I) : Bridge A τ a a (f a) (f a) := by
    apply Bridge.point _ hτ
    refine ⟨sub (hf a), ?_⟩
    have hp := sc.1.trans_le sc.2.1
    simpa using (show 0 ≤ 2*r by positivity)
  have piece (a b u : I) (hab : a ≤ b) (h : Icc a b ⊆ U u) :
      Bridge A τ a b (f a) (f b) := by
    rcases hab.eq_or_lt with eq|lt
    · subst b
      exact pt a
    have near (s : I) (hs : s ∈ Icc a b) :=
      sc.2.2 (f u) (hf u) (f s) (sub (hf s)) (close u s (h hs)) τ hτ
    apply ((near a (left_mem_Icc.mpr hab)).symm.join
      (near b (right_mem_Icc.mpr hab))).bridge lt
    intro s hs z hz
    refine ⟨hz.1,?_⟩
    have dz : dist z (f u) ≤ r := hz.2
    have ds := (close u s (h hs)).trans_le sc.2.1
    linarith [dist_triangle_right z (f s) (f u)]
  obtain ⟨t,t0,mt,⟨n,hn⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun u => show IsOpen (U u) from isOpen_interior) hcov
  have initialPart (k : ℕ) : Bridge A τ 0 (t k) (f 0) (f (t k)) := by
    induction k with
    | zero => rw [t0]; exact pt 0
    | succ k ih =>
      obtain ⟨u,hu⟩ := ht k
      have h := mt (Nat.le_succ k)
      exact Bridge.glue (show 0 ≤ t k from bot_le) h ih (piece _ _ u h hu)
  have last := initialPart n
  rw [hn n le_rfl] at last
  obtain ⟨g,g0,g1,hg,hg'⟩ := last
  have hall (s : I) : s ∈ Icc (0 : I) 1 := ⟨bot_le,le_top⟩
  refine ⟨g,g0,g1,fun s => hg s (hall s),fun s => ?_⟩
  filter_upwards [hg' s (hall s)] with u hu
  exact hu (hall u)
end LocalRingMotion
end

noncomputable section
open Metric Set Topology Filter
open scoped unitInterval
namespace LocalRingMotion

variable {E : Type} [MetricSpace E] [CompleteSpace E]

lemma vanish_jumps (r δ : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (half : ∀ n, r (n+1) = r n / 2)
    (zero : Tendsto r atTop (𝓝 0)) (hd : ∀ n, δ n ≤ r n)
    (f : ℕ → I → E) (step : ∀ n t, dist (f (n+1) t) (f n t) ≤ 2*r n)
    (small : ∀ n, SmallJumps (f n) (δ n)) :
    ∃ g : I → E, Continuous g ∧ ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
  have early (t : I) (n m : ℕ) (h : n ≤ m) : dist (f m t) (f n t) ≤ 4*r n - 4*r m := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [half]
      linarith [step k t, dist_triangle (f (k+1) t) (f k t) (f n t)]
  have tailBound (t : I) (n m : ℕ) (h : n ≤ m) : dist (f m t) (f n t) ≤ 4*r n :=
    (early t n m h).trans (sub_le_self _ (by have := hr m; positivity))
  have tiny (ε : ℝ) (hε : 0 < ε) : ∃ n, r n < ε / 10 :=
    (zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/10))).exists
  have conv (t : I) : ∃ z, Tendsto (fun n => f n t) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n,hn⟩ := tiny ε hε
    exact ⟨n,fun m h => (tailBound t n m h).trans_lt (by linarith)⟩
  choose g hg using conv
  have close (t : I) (n : ℕ) : dist (g t) (f n t) ≤ 4*r n := by
    apply le_of_tendsto ((hg t).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact tailBound t n m hm
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,hg⟩
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := tiny ε hε
  filter_upwards [small n t] with s hs
  linarith [dist_triangle4_right (g s) (g t) (f n s) (f n t),close s n,close t n,hd n]
end LocalRingMotion
end

noncomputable section
open Metric Set Topology Filter
open scoped unitInterval
namespace LocalRingMotion
variable {E : Type} [MetricSpace E] [ProperSpace E] {F : Set E}

/-- Local chains in a closed subset of a proper metric space give
actual paths, with control on how far the path can wander. -/
theorem LocalChains.paths (h : LocalChains F) (hF : IsClosed F) (x : E) (hx : x ∈ F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ F, dist y x < ρ → JoinedIn (F ∩ ball x ε) x y := by
  let S := F ∩ closedBall x (ε/2)
  have sub : S ⊆ F := inter_subset_left
  have comp : IsCompact S := (isCompact_closedBall x (ε/2)).inter_left hF
  let r (n : ℕ) := (ε/16)*(1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have half (n : ℕ) : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
  have zero : Tendsto r atTop (𝓝 0) := by
    simpa only [r,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul (ε/16)
  choose δ sc using fun n => h.scale comp sub (hr n)
  refine ⟨δ 0,(sc 0).1,?_⟩
  intro y hy d
  let T (n : ℕ) := {f : I → E // f 0 = x ∧ f 1 = y ∧
    (∀ t, f t ∈ F ∧ dist (f t) x + 4*r n ≤ ε/2) ∧ SmallJumps f (δ n)}
  have mem (n : ℕ) (f : T n) (t : I) : f.val t ∈ S := by
    have p := f.property.2.2.1 t
    exact ⟨p.1,mem_closedBall.mpr (by linarith [p.2,hr n])⟩
  have init : Nonempty (T 0) := by
    have d' : dist y x < ε/16 := by simpa only [r,pow_zero,mul_one] using d.trans_le (sc 0).2.1
    refine ⟨⟨fun t => if t = 1 then y else x,if_neg zero_ne_one,if_pos rfl,?_,?_⟩⟩
    · intro t
      dsimp only [r]
      split
      · exact ⟨hy,by rw [pow_zero]; linarith⟩
      · exact ⟨hx,by rw [dist_self,pow_zero]; linarith⟩
    intro t
    apply Eventually.of_forall
    intro u
    dsimp only
    split_ifs <;> simp [dist_comm x y,d,(sc 0).1]
  have succ (n : ℕ) (f : T n) : ∃ g : T (n+1),
      ∀ t, dist (g.val t) (f.val t) ≤ 2*r n := by
    obtain ⟨g,g0,g1,hg,hg'⟩ := refine_jumps (sc n) (sc (n+1)).1 sub
      (mem n f) f.property.2.2.2
    refine ⟨⟨g,g0.trans f.property.1,g1.trans f.property.2.1,?_,hg'⟩,fun t => (hg t).2⟩
    intro t
    refine ⟨(hg t).1,?_⟩
    rw [half]
    linarith [dist_triangle (g t) (f.val t) x,(hg t).2,(f.property.2.2.1 t).2]
  choose step hstep using succ
  let seq (n : ℕ) : T n := Nat.rec (motive := T) init.some step n
  obtain ⟨g,cg,tg⟩ := vanish_jumps r δ hr half zero (fun n => (sc n).2.1)
    (fun n => (seq n).val) (fun n => hstep n (seq n)) (fun n => (seq n).property.2.2.2)
  have g0 : g 0 = x := tendsto_nhds_unique (tg 0) (by
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (seq n).property.1.symm))
  have g1 : g 1 = y := tendsto_nhds_unique (tg 1) (by
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (seq n).property.2.1.symm))
  refine ⟨⟨⟨g,cg⟩,g0,g1⟩,fun t => ?_⟩
  have gmem : g t ∈ S := comp.isClosed.mem_of_tendsto (tg t)
    (Eventually.of_forall fun n => mem n (seq n) t)
  exact ⟨gmem.1,mem_ball.mpr ((mem_closedBall.mp gmem.2).trans_lt (half_lt_self hε))⟩
end LocalRingMotion
end

noncomputable section
open Metric Set Topology MvPolynomial
namespace LocalRingMotion

theorem paths_in_chart {Z ι : Type} [MetricSpace Z] [Fintype ι] (e : Z ≃ₜ (ι → ℝ))
    (p : MvPolynomial ι ℝ) (hp : ∀ y, 0 ≤ eval (e y) p) {F : Set Z}
    (zero : ∀ y, eval (e y) p = 0 ↔ y ∈ F) (x : Z) (hx : x ∈ F) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ F, dist y x < δ → JoinedIn (F ∩ ball x ε) x y := by
  have hpos (z : ι → ℝ) : 0 ≤ eval z p := by simpa using hp (e.symm z)
  have hc := isClosed_eq (MvPolynomial.continuous_eval p) (continuous_const (y := (0 : ℝ)))
  obtain ⟨r,hr,hsmall⟩ := Metric.continuousAt_iff.mp
    (e.symm.continuous.continuousAt (x := e x)) ε hε
  obtain ⟨s,hs,hjoin⟩ := (polynomial_chains p hpos).paths hc (e x) ((zero x).mpr hx) r hr
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp
    (e.continuous.continuousAt (x := x)) s hs
  refine ⟨δ,hδ,fun y hy d => ?_⟩
  have path := (hjoin (e y) ((zero y).mpr hy) (hnear d)).map e.symm.continuous
  rw [e.symm_apply_apply,e.symm_apply_apply] at path
  apply path.mono
  rintro _ ⟨z,⟨hz,dz⟩,rfl⟩
  exact ⟨(zero _).mp (by rw [e.apply_symm_apply]; exact hz),
    mem_ball.mpr (by simpa only [e.symm_apply_apply] using hsmall (mem_ball.mp dz))⟩

end LocalRingMotion
end

noncomputable section
open OMA.S_fixed_angle_ring_nonacute_flat_connected MvPolynomial
namespace LocalRingMotion

variable {m : ℕ}

def coords (m : ℕ) : (Fin m → E3) ≃ₜ (Fin m × Fin 3 → ℝ) where
  toFun x p := (x p.1).ofLp p.2
  invFun z i := WithLp.toLp 2 (fun j => z (i,j))
  left_inv x := by funext i; exact WithLp.toLp_ofLp 2 (x i)
  right_inv z := by funext p; rfl
  continuous_toFun := continuous_pi fun p =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun i =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun j => continuous_apply (i,j))

def residual (x : Fin m → E3) (i j : Fin m) : MvPolynomial (Fin m × Fin 3) ℝ :=
  ((∑ b, (X (i,b) - X (j,b))^2) - C (dist (x i) (x j)^2))^2

lemma residual_eval (x y : Fin m → E3) (i j : Fin m) :
    eval (coords m y) (residual x i j) =
      (dist (y i) (y j)^2 - dist (x i) (x j)^2)^2 := by
  simp only [residual,map_pow,map_sub,map_sum,eval_X,eval_C,
    EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  rfl

lemma residual_zero (x y : Fin m → E3) (i j : Fin m) :
    eval (coords m y) (residual x i j) = 0 ↔ dist (y i) (y j) = dist (x i) (x j) := by
  rw [residual_eval,sq_eq_zero_iff,sub_eq_zero,sq_eq_sq₀ dist_nonneg dist_nonneg]

end LocalRingMotion
open LocalRingMotion

theorem OMA.solution : OMA.R_fixed_angle_ring_nonacute_flat_connected_R1.H1 := by
  intro m _ x _ r F
  let p (i : Fin m) := residual x i (r i) + residual x (r.symm i) (r i)
  have nn (y : Fin m → E3) (i j : Fin m) : 0 ≤ eval (coords m y) (residual x i j) := by
    rw [residual_eval]
    exact sq_nonneg _
  have nn' (y : Fin m → E3) (i : Fin m) (_ : i ∈ Finset.univ) :
      0 ≤ eval (coords m y) (p i) := by
    unfold p
    rw [map_add]
    exact add_nonneg (nn _ _ _) (nn _ _ _)
  intro ε hε
  refine paths_in_chart (coords m) (∑ i, p i) ?_ (F := F) ?_ x
    (by intro i; exact ⟨rfl,rfl⟩) ε hε
  · intro y
    rw [map_sum]
    exact Finset.sum_nonneg (nn' y)
  · intro y
    rw [map_sum,Finset.sum_eq_zero_iff_of_nonneg (nn' y)]
    simp only [Finset.mem_univ,forall_const,Set.mem_ofPred_eq,p,map_add,
      add_eq_zero_iff_of_nonneg (nn _ _ _) (nn _ _ _),residual_zero,F]
end
