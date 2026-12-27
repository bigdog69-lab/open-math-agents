import Mathlib

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- Source: N. Dolbilin, arXiv 2011.00558, Conjecture 1.
-- https://lefttosolve.com/chemistry/p/delone-set-crystalline-kernel-conjecture
-- Project definitions by @nlhoahiep. The open declaration is omitted.
-- Normalization follows the reduction of @derek1403.

/-!
# Six sites with pentagonal symmetry

Use the packing and covering hypotheses with covering radius one.
If a closed ball of radius 23 contains no site in the crystalline kernel,
then it contains a center and an orbit of five other sites. Every one of
the six sites admits a local rotation of order five, and none admits an
order outside {1,2,3,4,5,6}. See CrystalSites.pentagon with t = 10.
The argument does not assume equivalent clusters.

A local descent inspired by Dolbilin's Theorem 2.1 first eliminates
orders above six at the chosen center. The key step then eliminates
them at the ends of the chosen orbit, including the case when a rotation
at the endpoint fixes the center. The unrestricted conjecture remains open.
-/

namespace OMA.S_delone_set_crystalline_kernel_conjecture

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Every open ball of radius `r` contains at most one point of `X`. -/
def IsPackingRadius (X : Set E3) (r : ℝ) : Prop :=
  0 < r ∧ ∀ a : E3, (X ∩ Metric.ball a r).Subsingleton

/-- Every closed ball of radius `R` contains at least one point of `X`. -/
def IsCoveringRadius (X : Set E3) (R : ℝ) : Prop :=
  ∀ a : E3, (X ∩ Metric.closedBall a R).Nonempty

/-- The cluster `C_x(ρ)`. -/
def cluster (X : Set E3) (x : E3) (ρ : ℝ) : Set E3 :=
  X ∩ Metric.closedBall x ρ

/-- The isometry of `ℝ³` that fixes `x` and has linear part `A`. -/
noncomputable def about (x : E3) (A : E3 ≃ₗᵢ[ℝ] E3) (y : E3) : E3 :=
  x + A (y - x)

/-- The rotations of the local group `S_x`: linear parts of determinant one whose isometry about `x` maps the cluster
`C_x(2R)` onto itself. -/
def localRotations (X : Set E3) (R : ℝ) (x : E3) : Set (E3 ≃ₗᵢ[ℝ] E3) :=
  {A | LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 ∧
    about x A '' cluster X x (2 * R) = cluster X x (2 * R)}

/-- The crystalline kernel: points of `X` whose local rotations all have order `1, 2, 3, 4` or `6`. -/
def kernel (X : Set E3) (R : ℝ) : Set E3 :=
  {x ∈ X | ∀ A ∈ localRotations X R x, orderOf A ∈ ({1, 2, 3, 4, 6} : Set ℕ)}

end OMA.S_delone_set_crystalline_kernel_conjecture

/- Axis -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

abbrev Rot := E3 ≃ₗᵢ[ℝ] E3

variable {A : Rot} {v w : E3}

def direct (A : Rot) := LinearMap.det A.toLinearMap = 1

lemma adjoint_det (f : E3 →ₗ[ℝ] E3) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]

lemma has_axis (h : direct A) : ∃ v : E3, v ≠ 0 ∧ A v = v := by
  let d := A.toLinearMap - LinearMap.id
  have hneg : LinearMap.det (-d) = -LinearMap.det d := by
    rw [← neg_one_smul ℝ d,LinearMap.det_smul,finrank_euclideanSpace_fin]
    ring
  have eq : -d = A.toLinearMap.comp (LinearMap.adjoint d) := by
    simp only [d,map_sub,A.adjoint_toLinearMap_eq_symm,LinearMap.adjoint_id]
    ext v : 1
    change -(A v-v) = A (A.symm v-v)
    rw [map_sub,A.apply_symm_apply,neg_sub]
  have e := congrArg LinearMap.det eq
  unfold direct at h
  rw [hneg,LinearMap.det_comp,adjoint_det,h,one_mul] at e
  have k : LinearMap.det d = 0 := by linarith
  obtain ⟨u,j,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp k)
  exact ⟨u,n,sub_eq_zero.mp (show A u-u = 0 from j)⟩

lemma preserves_ortho (A : Rot) {u v : E3} (e : A u = u) (z : ⟪v,u⟫ = 0) :
    ⟪A v,u⟫ = 0 := by
  rw [← e,A.inner_map_map,z]

lemma shift_ortho (A : Rot) {u : E3} (e : A u = u) (v : E3) :
    ⟪A v-v,u⟫ = 0 := by
  rw [inner_sub_left,← e,A.inner_map_map,e,sub_self]

end
end CrystalSites

/- ThinAxis -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

open Submodule

variable {A : Rot} {u v w z : E3}

lemma perp_span (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u)
    (uw : ⟪w,u⟫ = 0) (vw : ⟪w,v⟫ = 0) (nw : w ≠ 0)
    (uz : ⟪z,u⟫ = 0) (vz : ⟪z,v⟫ = 0) : z ∈ ℝ ∙ w := by
  let W := (ℝ ∙ u) ⊔ (ℝ ∙ v)
  have lt : ℝ ∙ u < W := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro eq
    exact hv (eq.symm ▸ (show v ∈ W from
      (show (ℝ ∙ v) ≤ W from le_sup_right) (mem_span_singleton_self v)))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton hu] at dim
  have sum := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at sum
  have mem (x : E3) (ux : ⟪x,u⟫ = 0) (vx : ⟪x,v⟫ = 0) : x ∈ Wᗮ := by
    unfold W
    rw [← inf_orthogonal]
    exact ⟨mem_orthogonal_singleton_iff_inner_left.mpr ux,mem_orthogonal_singleton_iff_inner_left.mpr vx⟩
  have wz : Wᗮ = ℝ ∙ w := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le
    · exact (span_singleton_le_iff_mem _ _).mpr (mem w uw vw)
    rw [finrank_span_singleton nw]
    omega
  exact wz ▸ mem z uz vz

lemma not_multiple (u v : E3) (z : ⟪v,u⟫ = 0) (n : v ≠ 0) : v ∉ ℝ ∙ u := by
  rintro h
  obtain ⟨a,r⟩ := mem_span_singleton.mp h
  have d : ⟪v,v⟫ = 0 := by
    calc ⟪v,v⟫ = ⟪v,a • u⟫ := by rw [r]
         _ = 0 := by rw [inner_smul_right,z,mul_zero]
  exact n (inner_self_eq_zero.mp d)

lemma perp_last (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u)
    (uw : ⟪w,u⟫ = 0) (vw : ⟪w,v⟫ = 0) (nw : w ≠ 0)
    (uz : ⟪z,u⟫ = 0) (vz : ⟪z,v⟫ = 0) (wz : ⟪z,w⟫ = 0) : z = 0 := by
  by_contra ne
  exact not_multiple w z wz ne (perp_span hu hv uw vw nw uz vz)

lemma sq_of_fixed (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u) (au : A u = u) (av : A v = v) :
    A^2 = 1 := by
  ext x : 1
  change A (A x) = x
  by_cases hx : A x = x
  · rw [hx,hx]
  let w := A x - x
  have hw : w ≠ 0 := sub_ne_zero.mpr hx
  have e := shift_ortho A au x
  have f := shift_ortho A av x
  obtain ⟨c,k⟩ := mem_span_singleton.mp (perp_span hu hv e f hw
    (preserves_ortho A au e) (preserves_ortho A av f))
  change c • w = A w at k
  have abs : |c| = 1 := by
    have h := congrArg norm k
    rw [norm_smul,Real.norm_eq_abs,A.norm_map] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hw) (h.trans (one_mul _).symm)
  have ec' : c = 1 ∨ c = -1 := by
    rcases abs_choice c with r|r <;> [left;right] <;> linarith
  rcases ec' with ec|ec
  · rw [ec,one_smul] at k
    exact (hw (inner_self_eq_zero.mp (shift_ortho A k.symm x))).elim
  rw [ec,neg_one_smul] at k
  unfold w at k
  rw [neg_sub,map_sub] at k
  exact (sub_left_inj.mp k).symm

end
end CrystalSites

/- Parallel -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

open Submodule

variable {A B : Rot} {v w u : E3}

def permitted : Set ℕ := {1,2,3,4,6}
def improperOrder (A : Rot) := orderOf A ∉ permitted

lemma improperOrder.four (h : improperOrder A) : A^4 ≠ 1 := by
  intro e
  apply h
  have d := orderOf_dvd_of_pow_eq_one e
  have s := Nat.le_of_dvd (by decide : 0 < 4) d
  simp only [permitted,Set.mem_insert_iff,Set.mem_singleton_iff]
  have hp := Nat.pos_of_dvd_of_pos d (by decide)
  omega

lemma improperOrder.two (h : improperOrder A) : A^2 ≠ 1 := by
  intro t
  exact h.four (by rw [show 4 = 2*2 from rfl,pow_mul,t,one_pow])

lemma improperOrder.ne (h : improperOrder A) : A ≠ 1 := by
  rintro rfl
  exact h.two (one_pow 2)

lemma pow_point (A : Rot) (t : A v = v) (k : ℕ) : (A^k) v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    change (A^k) (A v) = v
    rw [t,ih]

lemma move_twice (h : direct A) (k : improperOrder A) (e : A v ≠ v) : A (A v) ≠ v := by
  obtain ⟨u,n,u0⟩ := has_axis h
  have a : v ∉ ℝ ∙ u := by
    intro t
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp t
    exact e (by rw [map_smul,u0])
  intro q
  have z := sq_of_fixed n a (pow_point A u0 2) q
  rw [← pow_mul] at z
  exact k.four z

def swing (A : Rot) (v : E3) := A v - A.symm v

lemma swing_ne (h : direct A) (k : improperOrder A) (e : A v ≠ v) : swing A v ≠ 0 := by
  intro z
  have eq := sub_eq_zero.mp z
  exact move_twice h k e (by rw [eq,A.apply_symm_apply])

lemma backward_fixed (A : Rot) (e : A u = u) : A.symm u = u := by
  exact A.symm_apply_eq.mpr e.symm

lemma swing_axis (A : Rot) (v : E3) (e : A u = u) : ⟪swing A v,u⟫ = 0 := by
  have f := shift_ortho A e v
  have g := shift_ortho A.symm (backward_fixed A e) v
  rw [inner_sub_left] at f g
  rw [swing,inner_sub_left]
  linarith

lemma swing_self (A : Rot) (v : E3) : ⟪swing A v,v⟫ = 0 := by
  rw [swing,inner_sub_left,A.inner_map_eq_flip,real_inner_comm v,sub_self]

lemma swing_sum (A : Rot) (v : E3) : ⟪A v + A.symm v,swing A v⟫ = 0 := by
  rw [swing,inner_add_left,inner_sub_right,inner_sub_right,real_inner_comm (A v) (A.symm v),
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,A.norm_map,A.symm.norm_map]
  ring

lemma fixes_swing (A : Rot) {k : ℕ} (e : (A^k) v = v) : (A^k) (swing A v) = swing A v := by
  have aux : (A^k) * A = A * (A^k) := by rw [← pow_succ,← pow_succ']
  have c (x : E3) : (A^k) (A x) = A ((A^k) x) := congrArg (fun f : Rot => f x) aux
  rw [swing,map_sub,c,e]
  have g : (A^k) (A.symm v) = A.symm v := by
    apply A.injective
    rw [← c,A.apply_symm_apply,e]
  rw [g]

lemma no_return (h : direct A) (k : improperOrder A) (e : A v ≠ v)
    {j : ℕ} (q : A^j ≠ 1) : (A^j) v ≠ v := by
  obtain ⟨u,n,u0⟩ := has_axis h
  have a : v ∉ ℝ ∙ u := by
    intro t
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp t
    exact e (by rw [map_smul,u0])
  intro eq
  apply q
  ext x : 1
  exact sub_eq_zero.mp (perp_last n a (swing_axis A v u0)
    (swing_self A v) (swing_ne h k e)
    (shift_ortho _ (pow_point A u0 j) x)
    (shift_ortho _ eq x) (shift_ortho _ (fixes_swing A eq) x))

end
end CrystalSites

/- Chebyshev -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

/-- Chebyshev polynomials, normalized to T(c,0)=1. -/
def cheb (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c
  | n+2 => 2*c*cheb c (n+1) - cheb c n

/- Interval certificates in the Bernstein basis. -/
lemma interval0 {c : ℝ} (lo : (-1) ≤ c) (hi : c ≤ (-901/1000)) :
    623/1000 ≤ cheb c 2 := by
  have p := sub_nonneg.mpr lo
  have q := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  have key : cheb c 2 - 623/1000 =
      (602/9801) * (c-(-1))^2 +
      (358000/9801) * (c-(-1)) * ((-901/1000)-c) +
      (377000/9801) * ((-901/1000)-c)^2 := by
    norm_num [cheb]
    ring
  rw [key]
  positivity

lemma interval1 {c : ℝ} (lo : (-901/1000) ≤ c) (hi : c ≤ (-73/100)) :
    623/1000 ≤ cheb c 5 := by
  have p := sub_nonneg.mpr lo
  have q := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  have key : cheb c 5 - 623/1000 =
      (63475150400000/48737056617) * (c-(-901/1000))^5 +
      (559933962400000/48737056617) * (c-(-901/1000))^4 * ((-73/100)-c) +
      (1425223153760000/48737056617) * (c-(-901/1000))^3 * ((-73/100)-c)^2 +
      (1442039267312000/48737056617) * (c-(-901/1000))^2 * ((-73/100)-c)^3 +
      (514124468567200/48737056617) * (c-(-901/1000)) * ((-73/100)-c)^4 +
      (69750109328/48737056617) * ((-73/100)-c)^5 := by
    norm_num [cheb]
    ring
  rw [key]
  positivity

lemma interval2 {c : ℝ} (lo : (-73/100) ≤ c) (hi : c ≤ (-89/400)) :
    623/1000 ≤ cheb c 3 := by
  have p := sub_nonneg.mpr lo
  have q := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  have key : cheb c 3 - 623/1000 =
      (28124/8365427) * (c-(-73/100))^3 +
      (78228816/8365427) * (c-(-73/100))^2 * ((-89/400)-c) +
      (112362048/8365427) * (c-(-73/100)) * ((-89/400)-c)^2 +
      (699648/8365427) * ((-89/400)-c)^3 := by
    norm_num [cheb]
    ring
  rw [key]
  positivity

lemma interval3 {c : ℝ} (lo : (-89/400) ≤ c) (hi : c ≤ (0)) :
    623/1000 ≤ cheb c 4 := by
  have p := sub_nonneg.mpr lo
  have q := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  have key : cheb c 4 - 623/1000 =
      (9651200000/62742241) * (c-(-89/400))^4 +
      (38604800000/62742241) * (c-(-89/400))^3 * ((0)-c) +
      (47768320000/62742241) * (c-(-89/400))^2 * ((0)-c)^2 +
      (18327040000/62742241) * (c-(-89/400)) * ((0)-c)^3 +
      (14257928/62742241) * ((0)-c)^4 := by
    norm_num [cheb]
    ring
  rw [key]
  positivity

lemma interval4 {c : ℝ} (lo : (0) ≤ c) (hi : c ≤ (89/400)) :
    623/1000 ≤ cheb c 4 := by
  have p := sub_nonneg.mpr lo
  have q := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  have key : cheb c 4 - 623/1000 =
      (14257928/62742241) * (c-(0))^4 +
      (18327040000/62742241) * (c-(0))^3 * ((89/400)-c) +
      (47768320000/62742241) * (c-(0))^2 * ((89/400)-c)^2 +
      (38604800000/62742241) * (c-(0)) * ((89/400)-c)^3 +
      (9651200000/62742241) * ((89/400)-c)^4 := by
    norm_num [cheb]
    ring
  rw [key]
  positivity

lemma interval5 {c : ℝ} (lo : (89/400) ≤ c) (hi : c ≤ (2/5)) :
    623/1000 ≤ cheb c 5 := by
  have p := sub_nonneg.mpr lo
  have q := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  have key : cheb c 5 - 623/1000 =
      (2671001600000/1804229351) * (c-(89/400))^5 +
      (17993523200000/1804229351) * (c-(89/400))^4 * ((2/5)-c) +
      (40824770560000/1804229351) * (c-(89/400))^3 * ((2/5)-c)^2 +
      (40902500224000/1804229351) * (c-(89/400))^2 * ((2/5)-c)^3 +
      (18275043084800/1804229351) * (c-(89/400)) * ((2/5)-c)^4 +
      (2845924151184/1804229351) * ((2/5)-c)^5 := by
    norm_num [cheb]
    ring
  rw [key]
  positivity

lemma interval6 {c : ℝ} (lo : (2/5) ≤ c) (hi : c ≤ (623/1000)) :
    623/1000 ≤ cheb c 6 := by
  have p := sub_nonneg.mpr lo
  have q := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  have key : cheb c 6 - 623/1000 =
      (3423470040662048/122978496247489) * (c-(2/5))^6 +
      (1353855886701542400/122978496247489) * (c-(2/5))^5 * ((623/1000)-c) +
      (5650147583260800000/122978496247489) * (c-(2/5))^4 * ((623/1000)-c)^2 +
      (8740826846720000000/122978496247489) * (c-(2/5))^3 * ((623/1000)-c)^3 +
      (6150818832000000000/122978496247489) * (c-(2/5))^2 * ((623/1000)-c)^4 +
      (1865043840000000000/122978496247489) * (c-(2/5)) * ((623/1000)-c)^5 +
      (159272000000000000/122978496247489) * ((623/1000)-c)^6 := by
    norm_num [cheb]
    ring
  rw [key]
  positivity

theorem six_cosines {c : ℝ} (lo : -1 ≤ c) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 6 ∧ 623/1000 ≤ cheb c i := by
  rcases le_total c (-901/1000) with e|lo
  · exact ⟨2,by decide,by decide,interval0 lo e⟩
  rcases le_total c (-73/100) with e|lo
  · exact ⟨5,by decide,by decide,interval1 lo e⟩
  rcases le_total c (-89/400) with e|lo
  · exact ⟨3,by decide,by decide,interval2 lo e⟩
  rcases le_total c (0) with e|lo
  · exact ⟨4,by decide,by decide,interval3 lo e⟩
  rcases le_total c (89/400) with e|lo
  · exact ⟨4,by decide,by decide,interval4 lo e⟩
  rcases le_total c (2/5) with e|lo
  · exact ⟨5,by decide,by decide,interval5 lo e⟩
  rcases le_total c (623/1000) with e|lo
  · exact ⟨6,by decide,by decide,interval6 lo e⟩
  exact ⟨1,by decide,by decide,lo⟩

end
end CrystalSites

/- Circle -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A : Rot} {u v z : E3}

lemma strip (A : Rot) (hu : u ≠ 0) (e : A u = u) (t : A v ≠ v) :
    ∃ w : E3, w ≠ 0 ∧ ⟪w,u⟫ = 0 ∧ A w ≠ w ∧ ‖w‖^2 ≤ ‖v‖^2 ∧
        ∀ j : ℕ, (A^j) v-v = (A^j) w-w := by
  let c := ⟪v,u⟫ / ‖u‖^2
  let w := v - c • u
  have j (k : ℕ) : (A^k) v-v = (A^k) w-w := by
    rw [show w = v - c • u from rfl, map_sub,map_smul,pow_point A e k,sub_sub_sub_cancel_right]
  have ne : A w ≠ w := by
    intro q
    have r := j 1
    rw [pow_one,q,sub_self] at r
    exact t (sub_eq_zero.mp r)
  have d : ⟪w,u⟫ = 0 := by
    rw [show w = v-c • u from rfl,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,show c = _ / _ from rfl,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)),sub_self]
  refine ⟨w,fun q => ne (by rw [q,map_zero]),d,ne,?_,j⟩
  have z : ⟪w,c • u⟫ = 0 := by rw [inner_smul_right,d,mul_zero]
  have r := norm_add_sq_real w (c • u)
  rw [show w+c • u = v from sub_add_cancel _ _,z] at r
  linarith [sq_nonneg ‖c • u‖]

def cosine (A : Rot) (v : E3) : ℝ := ⟪A v,v⟫ / ‖v‖^2

lemma cosine_eq (A : Rot) (h : v ≠ 0) : cosine A v * ‖v‖^2 = ⟪A v,v⟫ :=
  div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

lemma cosine_lo (A : Rot) (h : v ≠ 0) : -1 ≤ cosine A v := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
  rw [cosine_eq _ h]
  have k := norm_add_sq_real (A v) v
  rw [A.norm_map] at k
  linarith only [k,sq_nonneg ‖A v+v‖]

lemma on_circle (h : direct A) (k : improperOrder A) (hu : u ≠ 0) (e : A u = u)
    (d : ⟪v,u⟫ = 0) (nv : v ≠ 0) (t : A v ≠ v) :
    A v + A.symm v = (2*cosine A v) • v := by
  apply sub_eq_zero.mp
  apply perp_last hu (not_multiple u v d nv) (swing_axis A v e)
    (swing_self A v) (swing_ne h k t)
  · rw [inner_sub_left,inner_add_left,preserves_ortho A e d,
      preserves_ortho A.symm (backward_fixed A e) d,real_inner_smul_left,d]
    ring
  · rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      mul_assoc,cosine_eq A nv,A.inner_map_eq_flip,real_inner_comm v (A.symm v)]
    ring
  rw [inner_sub_left,swing_sum,real_inner_smul_left,real_inner_comm (swing A v),swing_self,mul_zero,sub_zero]

end
end CrystalSites

/- Chord -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A : Rot} {u v z : E3}

lemma add_step (e : A v + A.symm v = (2*cosine A v) • v) (j : ℕ) :
    (A^(j+2)) v + (A^j) v = (2*cosine A v) • (A^(j+1)) v := by
  have h := congrArg (fun x : E3 => (A^(j+1)) x) e
  rw [map_add,map_smul] at h
  have g : (A^(j+1)) (A.symm v) = (A^j) v := by
    rw [pow_succ]
    change (A^j) (A (A.symm v)) = _
    rw [A.apply_symm_apply]
  rw [g] at h
  rw [pow_succ A (j+1)]
  exact h

lemma chord_inner (e : A v + A.symm v = (2*cosine A v) • v) (h : v ≠ 0)
    (j : ℕ) : ⟪(A^j) v,v⟫ = cheb (cosine A v) j * ‖v‖^2 := by
  induction j using Nat.twoStepInduction with
  | zero =>
    change ⟪v,v⟫ = 1 * _
    rw [real_inner_self_eq_norm_sq,one_mul]
  | one =>
    rw [pow_one]
    exact (cosine_eq A h).symm
  | more j x y =>
    have k := congrArg (fun w : E3 => ⟪w,v⟫) (add_step e j)
    rw [inner_add_left,real_inner_smul_left,x,y] at k
    rw [cheb]
    linarith only [k]

lemma chord_sq (e : A v + A.symm v = (2*cosine A v) • v) (h : v ≠ 0)
    (j : ℕ) : ‖(A^j) v-v‖^2 = 2*(1-cheb (cosine A v) j)*‖v‖^2 := by
  rw [norm_sub_sq_real,(A^j).norm_map,chord_inner e h]
  ring

lemma cos_power (t : improperOrder A) (r : orderOf A ≠ 5)
    (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 6) : A^j ≠ 1 := by
  intro e
  apply t
  have z := orderOf_dvd_of_pow_eq_one e
  have lt := Nat.le_of_dvd lo z
  have pos := Nat.pos_of_dvd_of_pos z lo
  simp only [permitted,Set.mem_insert_iff,Set.mem_singleton_iff]
  omega

lemma cos_reach (h : direct A) (k : improperOrder A) (t : A v ≠ v) :
    ∃ w : E3, w ≠ 0 ∧ ‖w‖^2 ≤ ‖v‖^2 ∧
      ∀ j : ℕ, ‖(A^j) v-v‖^2 = 2*(1-cheb (cosine A w) j)*‖w‖^2 := by
  obtain ⟨u,n,b⟩ := has_axis h
  obtain ⟨w,g,d,r,p,q⟩ := strip A n b t
  refine ⟨w,g,p,fun j => ?_⟩
  rw [q j,chord_sq (on_circle h k n b d g r) g]

lemma short_turn (h : direct A) (k : improperOrder A) (r : orderOf A ≠ 5) (t : A v ≠ v) :
    ∃ j : ℕ, (A^j) v ≠ v ∧ ‖(A^j) v-v‖ ≤ 87/100*‖v‖ := by
  obtain ⟨w,b,g,f⟩ := cos_reach h k t
  obtain ⟨j,lo,hi,s⟩ := six_cosines (cosine_lo A b)
  refine ⟨j,no_return h k t (cos_power k r j lo hi),?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [f j,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right s (sq_nonneg ‖w‖),g,sq_nonneg ‖v‖]

end
end CrystalSites

/- Orbit -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

open Submodule

variable {A : Rot} {u v w : E3} {j : ℕ}

lemma tilt_ok (h : direct A) (k : improperOrder A)
    (hu : u ≠ 0) (e : A u = u) (d : ⟪w,u⟫ = 0) (nw : w ≠ 0)
    (p : A^j ≠ 1) (b : 0 ≤ cheb (cosine A w) j) :
    (A^j) w ≠ (A^j).symm w := by
  have mov : A w ≠ w := fun r => k.two (sq_of_fixed hu (not_multiple _ _ d nw) e r)
  have t := chord_inner (on_circle h k hu e d nw mov) nw j
  have nz : (A^j) w + w ≠ 0 := by
    intro z
    have neg : (A^j) w = -w := eq_neg_of_add_eq_zero_left z
    rw [neg,inner_neg_left,real_inner_self_eq_norm_sq] at t
    linarith only [t,mul_nonneg b (sq_nonneg ‖w‖),sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nw)]
  have s : ⟪(A^j) w + w,u⟫ = 0 := by
    rw [inner_add_left,preserves_ortho _ (pow_point A e j) d,d,zero_add]
  have g : A ((A^j) w+w) ≠ (A^j) w+w :=
    fun r => k.two (sq_of_fixed hu (not_multiple _ _ s nz) e r)
  intro eq
  apply no_return h k g p
  rw [map_add,eq,(A^j).apply_symm_apply,add_comm]

lemma distinct_turns (h : direct A) (k : improperOrder A) (t : A v ≠ v)
    (hu : u ≠ 0) (e : A u = u) (d : ⟪w,u⟫ = 0) (nw : w ≠ 0)
    (p : A^j ≠ 1) (b : 0 ≤ cheb (cosine A w) j) :
    (A^j) v ≠ (A^j).symm v := by
  intro eq
  have id : (A^(j+j)) v = v := by
    rw [pow_add]
    change (A^j) ((A^j) v) = v
    rw [eq,(A^j).apply_symm_apply]
  have full : A^(j+j) = 1 := by
    by_contra n
    exact no_return h k t n id
  apply tilt_ok h k hu e d nw p b
  apply (A^j).injective
  rw [(A^j).apply_symm_apply]
  change ((A^j)*(A^j)) w = w
  rw [← pow_add,full]
  rfl

lemma turn_pair (h : direct A) (k : improperOrder A) (t : A v ≠ v)
    {c : ℝ} (hc : 0 ≤ c)
    (find : ∀ w : E3, w ≠ 0 → A w ≠ w →
       (A w + A.symm w = (2*cosine A w) • w) →
       ∃ i : ℕ, A^i ≠ 1 ∧ 0 ≤ cheb (cosine A w) i ∧
          2*(1-cheb (cosine A w) i) ≤ c^2) :
    ∃ i : ℕ, (A^i) v ≠ v ∧ (A^i) v ≠ (A^i).symm v ∧ ‖(A^i) v-v‖ ≤ c*‖v‖ := by
  obtain ⟨u,n,z⟩ := has_axis h
  obtain ⟨w,nw,d,r,g,q⟩ := strip A n z t
  have key := on_circle h k n z d nw r
  obtain ⟨i,ni,b,m⟩ := find w nw r key
  refine ⟨i,no_return h k t ni,distinct_turns h k t n z d nw ni b,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [q i,chord_sq key nw,mul_pow]
  exact (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left g (sq_nonneg _))

theorem two_high (h : direct A) (k : improperOrder A) (r : orderOf A ≠ 5) (t : A v ≠ v) :
    ∃ i : ℕ, (A^i) v ≠ v ∧ (A^i) v ≠ (A^i).symm v ∧ ‖(A^i) v-v‖ ≤ 87/100*‖v‖ := by
  apply turn_pair h k t (by norm_num)
  intro w nw _ _
  obtain ⟨i,lo,hi,b⟩ := six_cosines (cosine_lo A nw)
  exact ⟨i,cos_power k r i lo hi,by linarith,by linarith⟩

end
end CrystalSites

/- Five -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A : Rot} {v : E3}

lemma golden {c : ℝ} (k : cheb c 5 = 1) :
    309/1000 ≤ cheb c 1 ∨ 309/1000 ≤ cheb c 2 := by
  have factor : (c-1)*(4*c^2+2*c-1)^2 = 0 := by
    norm_num [cheb] at k
    linarith only [k]
  rcases mul_eq_zero.mp factor with t|t
  · left
    change 309/1000 ≤ c
    linarith
  have e := sq_eq_zero_iff.mp t
  by_cases r : 309/1000 ≤ c
  · exact Or.inl r
  right
  have lo : c ≤ -809/1000 := by
    by_contra! n
    have bad := mul_pos (sub_pos.mpr n) (sub_pos.mpr (not_le.mp r))
    linarith only [bad,e]
  norm_num [cheb]
  linarith

theorem two_five (h : direct A) (k : improperOrder A) (r : orderOf A = 5) (t : A v ≠ v) :
    ∃ i : ℕ, (A^i) v ≠ v ∧ (A^i) v ≠ (A^i).symm v ∧ ‖(A^i) v-v‖ ≤ 147/125*‖v‖ := by
  apply turn_pair h k t (by norm_num)
  intro w nw _ f
  have z : A^5 = 1 := by rw [← r,pow_orderOf_eq_one]
  have e := chord_inner f nw 5
  rw [z,show (1 : Rot) w = w from rfl,real_inner_self_eq_norm_sq] at e
  have b : cheb (cosine A w) 5 = 1 :=
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nw)) (e.symm.trans (one_mul _).symm)
  rcases golden b with g|g
  · exact ⟨1,by rw [pow_one];exact k.ne,by linarith,by linarith⟩
  exact ⟨2,k.two,by linarith,by linarith⟩

lemma radius_flip (A : Rot) (v : E3) : ‖A.symm v-v‖ = ‖A v-v‖ := by
  rw [← A.norm_map (A.symm v-v),map_sub,A.apply_symm_apply,norm_sub_rev]

lemma chord_not_line (A : Rot) (v : E3) (h : A v ≠ v) (k : A v ≠ A.symm v) :
    A.symm v-v ∉ ℝ ∙ (A v-v) := by
  intro e
  obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp e
  have y : ⟪A v-v,v⟫ = ⟪A.symm v-v,v⟫ := by
    rw [inner_sub_left,inner_sub_left,A.inner_map_eq_flip,real_inner_comm (A.symm v) v]
  have z : ⟪A v-v,v⟫ < 0 := by
    have u := norm_sub_sq_real (A v) v
    rw [A.norm_map] at u
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    linarith only [u,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
  have ec : c = 1 := by
    rw [← r,real_inner_smul_left] at y
    exact mul_right_cancel₀ z.ne (y.symm.trans (one_mul _).symm)
  rw [ec,one_smul] at r
  exact k (sub_left_inj.mp r)

end
end CrystalSites

/- Probe -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r : ℝ} {A : Rot} {v : E3}

lemma finite_part (pack : IsPackingRadius X r) (u : E3) (R : ℝ) :
    (X ∩ Metric.closedBall u R).Finite := by
  obtain ⟨t,_,ft,b⟩ := finite_cover_balls_of_compact (isCompact_closedBall u R) pack.1
  have h : (⋃ w ∈ t, X ∩ Metric.ball w r).Finite := ft.biUnion (fun w _ => (pack.2 w).finite)
  refine h.subset ?_
  rintro y ⟨p,q⟩
  obtain ⟨w,u0,e⟩ := Set.mem_iUnion₂.mp (b q)
  exact Set.mem_iUnion₂.mpr ⟨w,u0,p,e⟩

lemma limit_probe (pack : IsPackingRadius X r) (p : E3) (P : E3 → Prop)
    (find : ∀ ε : ℝ, 0 < ε → ∃ y ∈ X, P y ∧ dist y p ≤ 1+ε) :
    ∃ y ∈ X, P y ∧ dist y p ≤ 1 := by
  let S := {y ∈ X | P y ∧ dist y p ≤ 2}
  have f : S.Finite := (finite_part pack p 2).subset (fun _ h => ⟨h.1,h.2.2⟩)
  obtain ⟨x,hx,px,e⟩ := find 1 zero_lt_one
  have m : S.Nonempty := ⟨x,hx,px,by linarith⟩
  obtain ⟨y,⟨hy,py,k⟩,j⟩ := Set.exists_min_image S (fun z => dist z p) f m
  refine ⟨y,hy,py,?_⟩
  by_contra! w
  obtain ⟨z,mz,pz,dz⟩ := find ((dist y p-1)/2) (by linarith)
  have t : dist y p ≤ dist z p := j z ⟨mz,pz,by linarith⟩
  linarith

lemma normal_test (k : improperOrder A) :
    ∃ u : E3, ‖u‖ = 1 ∧ ∀ z, A z = z → ⟪u,z⟫ = 0 := by
  obtain ⟨v,h⟩ : ∃ v, A v ≠ v := by
    by_contra! b
    exact k.ne (by ext z : 1; exact b z)
  refine ⟨‖A v-v‖⁻¹ • (A v-v),norm_smul_inv_norm (sub_ne_zero.mpr h),fun z e => ?_⟩
  rw [real_inner_smul_left,shift_ortho A e v,mul_zero]

lemma axial_probe (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (k : improperOrder A) (x : E3) (s : ℝ) (hs : 0 ≤ s) :
    ∃ (u y : E3), ‖u‖ = 1 ∧ (∀ z, A z = z → ⟪u,z⟫ = 0) ∧ y ∈ X ∧
      (A (y-x) ≠ y-x ∨ ‖y-x‖^2+s^2 < 1) ∧ dist y (x+s • u) ≤ 1 := by
  obtain ⟨u,hu,p⟩ := normal_test k
  refine ⟨u,?_⟩
  let P (y : E3) := A (y-x) ≠ y-x ∨ ‖y-x‖^2+s^2 < 1
  suffices h : ∃ y ∈ X, P y ∧ dist y (x+s • u) ≤ 1 by
    obtain ⟨y,b,c,d⟩ := h
    exact ⟨y,hu,p,b,c,d⟩
  apply limit_probe pack
  intro ε e
  obtain ⟨y,b,t⟩ := cover (x+(s+ε) • u)
  rw [Metric.mem_closedBall] at t
  refine ⟨y,b,?_,?_⟩
  · by_cases f : A (y-x) = y-x
    · right
      have h := pow_le_pow_left₀ dist_nonneg t 2
      rw [dist_eq_norm,← sub_sub, norm_sub_sq_real,norm_smul,hu,mul_one,
        Real.norm_eq_abs,sq_abs,inner_smul_right,real_inner_comm u,p _ f] at h
      nlinarith only [h,mul_nonneg hs e.le,sq_pos_of_pos e]
    exact Or.inl f
  apply (dist_triangle y (x+(s+ε) • u) (x+s • u)).trans
  apply add_le_add t
  rw [add_smul,← add_assoc,dist_comm,dist_self_add_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos e,hu,mul_one]

end
end CrystalSites

/- Sites -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r : ℝ} {A : Rot} {x y : E3}

def hostile (X : Set E3) (x : E3) (A : Rot) :=
  A ∈ localRotations X 1 x ∧ improperOrder A

def edgePair (X : Set E3) (x y : E3) :=
  x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧ ∃ A, hostile X x A ∧ A (y-x) ≠ y-x

lemma at_bad (b : x ∈ X) (k : x ∉ kernel X 1) : ∃ A, hostile X x A := by
  by_contra! e
  apply k
  refine ⟨b,fun A h => ?_⟩
  by_contra n
  exact e A ⟨h,n⟩

lemma hostile.direct_ok (h : hostile X x A) : direct A := h.1.1

lemma edgePair.pos (e : edgePair X x y) : 0 < dist y x := by
  apply dist_pos.mpr
  rintro rfl
  obtain ⟨A,_,r⟩ := e.2.2.2
  exact r (by simp)

lemma edgePair.start (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (m : x ∈ X) (b : x ∉ kernel X 1) : ∃ y, edgePair X x y := by
  obtain ⟨A,h⟩ := at_bad m b
  obtain ⟨u,y,hu,_,p,d,e⟩ := axial_probe pack cover h.2 x 1 zero_le_one
  have k : dist (x + (1:ℝ) • u) x = 1 := by rw [dist_comm,one_smul,dist_self_add_right,hu]
  refine ⟨y,m,p,?_,A,h,?_⟩
  · linarith only [dist_triangle y (x+(1:ℝ) • u) x,e,k]
  exact d.resolve_right (by linarith [sq_nonneg ‖y-x‖])

lemma local_step (g : A ∈ localRotations X 1 x) (m : y ∈ X) (d : dist y x ≤ 2) :
    about x A y ∈ X ∧ dist (about x A y) x = dist y x := by
  have k : y ∈ cluster X x (2*1) := ⟨m,Metric.mem_closedBall.mpr (by linarith)⟩
  have a : about x A y ∈ cluster X x (2*1) := by
    rw [← g.2]
    exact Set.mem_image_of_mem _ k
  refine ⟨a.1,?_⟩
  rw [about,dist_eq_norm,add_sub_cancel_left,A.norm_map,← dist_eq_norm]

lemma local_power (g : A ∈ localRotations X 1 x) (m : y ∈ X) (d : dist y x ≤ 2)
    (i : ℕ) : about x (A^i) y ∈ X ∧ dist (about x (A^i) y) x = dist y x := by
  induction i with
  | zero =>
    have k : about x (A^0) y = y := by
      change x+(y-x) = y
      exact add_sub_cancel _ _
    rw [k]
    exact ⟨m,rfl⟩
  | succ i ih =>
    have w : about x (A^(i+1)) y = about x A (about x (A^i) y) := by
      rw [pow_succ']
      simp only [about,add_sub_cancel_left]
      rfl
    rw [w]
    obtain ⟨a,b⟩ := local_step g ih.1 (ih.2.trans_le d)
    exact ⟨a,b.trans ih.2⟩

lemma local_back (g : A ∈ localRotations X 1 x) (m : y ∈ X) (d : dist y x ≤ 2) :
    about x A.symm y ∈ X ∧ dist (about x A.symm y) x = dist y x := by
  have k : y ∈ cluster X x (2*1) := ⟨m,Metric.mem_closedBall.mpr (by linarith)⟩
  rw [← g.2] at k
  obtain ⟨z,h,rfl⟩ := k
  have e : about x A.symm (about x A z) = z := by
    rw [about,about,add_sub_cancel_left,A.symm_apply_apply,add_sub_cancel]
  rw [e]
  exact ⟨h.1,(local_step g h.1 (by simpa using Metric.mem_closedBall.mp h.2)).2.symm⟩

lemma local_reverse (g : A ∈ localRotations X 1 x) (m : y ∈ X) (d : dist y x ≤ 2)
    (i : ℕ) : about x (A^i).symm y ∈ X := by
  have a : A.symm ∈ localRotations X 1 x := by
    refine ⟨?_,?_⟩
    · have b := adjoint_det A.toLinearMap
      rw [A.adjoint_toLinearMap_eq_symm] at b
      exact b.trans g.1
    rw [← g.2]
    rw [Set.image_image]
    have e : (fun p => about x A.symm (about x A p)) = id := by
      funext z
      simp [about]
    rw [e,Set.image_id,g.2]
  have w : (A^i).symm = A.symm^i := (inv_pow A i).symm
  rw [w]
  exact (local_power a m d i).1

end
end CrystalSites

/- Contract -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {A B : Rot} {x y p z : E3} {D : ℝ}

lemma split_chord (A : Rot) (v : E3) (h : A v ≠ v) (k : A v ≠ A.symm v)
    (m : improperOrder B) :
    B (A v-v) ≠ A v-v ∨ B (A.symm v-v) ≠ A.symm v-v := by
  by_contra! n
  exact m.two (sq_of_fixed (sub_ne_zero.mpr h) (chord_not_line A v h k) n.1 n.2)

/-- A rotation at x can be measured from any of its fixed points p. -/
lemma offset (m : A (p-x) = p-x) (i : ℕ) (z : E3) :
    about x (A^i) z-z = (A^i) (z-p)-(z-p) := by
  have f := pow_point A m i
  rw [about,show z-x = z-p+(p-x) from (sub_add_sub_cancel _ _ _).symm,map_add,f]
  abel

lemma reverse_offset (m : A (p-x) = p-x) (i : ℕ) (z : E3) :
    about x (A^i).symm z-z = (A^i).symm (z-p)-(z-p) := by
  have f := backward_fixed _ (pow_point A m i)
  rw [about,show z-x = z-p+(p-x) from (sub_add_sub_cancel _ _ _).symm,map_add,f]
  abel

lemma higher_shrinks (g : hostile X x A) (hi : orderOf A ≠ 5) (m : A (p-x) = p-x)
    (e : z ∈ X) (d : dist z x ≤ 2) (n : A (z-x) ≠ z-x) (b : z ∉ kernel X 1)
    (size : 87/100*dist z p ≤ 2) : ∃ w, edgePair X z w ∧ dist w z ≤ 87/100*dist z p := by
  have nv : A (z-p) ≠ z-p := by
    intro k
    apply n
    rw [show z-x = z-p+(p-x) from (sub_add_sub_cancel _ _ _).symm,map_add,k,m]
  obtain ⟨i,f,t,v⟩ := two_high g.direct_ok g.2 hi nv
  rw [←dist_eq_norm] at v
  obtain ⟨B,u⟩ := at_bad e b
  rcases split_chord (A^i) (z-p) f t u.2 with l|r
  · let w := about x (A^i) z
    have h : dist w z ≤ 87/100*dist z p := by
      rw [dist_eq_norm w z,show w-z = _ from offset m i z]
      exact v
    refine ⟨w,⟨e,(local_power g.1 e d i).1,h.trans size,B,u,?_⟩,h⟩
    rwa [show w-z = _ from offset m i z]
  let w := about x (A^i).symm z
  have h : dist w z ≤ 87/100*dist z p := by
    rw [dist_eq_norm w z,show w-z = _ from reverse_offset m i z,radius_flip]
    exact v
  refine ⟨w,⟨e,local_reverse g.1 e d i,h.trans size,B,u,?_⟩,h⟩
  rwa [show w-z = _ from reverse_offset m i z]

end
end CrystalSites

/- Worst -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t : ℝ} {A : Rot} {x y a : E3}

/-- A nearby minimum of the marked lengths, with a linear distance penalty. -/
structure Best (X : Set E3) (x y : E3) (t : ℝ) : Prop where
  pair : edgePair X x y
  clear : ∀ z ∈ X, dist z x ≤ 2 → z ∉ kernel X 1
  sharp : ∀ u v, edgePair X u v → t * dist y x ≤ dist u x + t * dist v u

lemma good_source (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (ht : 10 ≤ t) (absent : ¬ (kernel X 1 ∩ Metric.closedBall a (2*t+3)).Nonempty) :
    ∃ x y, Best X x y t ∧ dist x a ≤ 2*t+1 := by
  have ht' : 0 < t := by linarith
  have clear (z : E3) (d : dist z a ≤ 2*t+3) : z ∉ kernel X 1 :=
    fun k => absent ⟨z,k,Metric.mem_closedBall.mpr d⟩
  obtain ⟨w,hw,dw⟩ := cover a
  rw [Metric.mem_closedBall] at dw
  obtain ⟨z,q⟩ := edgePair.start pack cover hw (clear w (by linarith))
  let J (p : E3 × E3) : ℝ := dist p.1 a + t*dist p.2 p.1
  let S := {p : E3 × E3 | edgePair X p.1 p.2 ∧ J p ≤ 2*t+1}
  have h0 : (w,z) ∈ S := by
    refine ⟨q,?_⟩
    change dist w a + t*dist z w ≤ _
    linarith only [dw,mul_le_mul_of_nonneg_left q.2.2.1 ht'.le]
  have bd (p : E3 × E3) (d : J p ≤ 2*t+1) : dist p.1 a ≤ 2*t+1 :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ht'.le (dist_nonneg (x:=p.2) (y:=p.1)))) d
  have fs : S.Finite := by
    refine ((finite_part pack a (2*t+1)).prod (finite_part pack a (2*t+3))).subset ?_
    rintro ⟨u,v⟩ ⟨e,d⟩
    have h := bd (u,v) d
    refine ⟨⟨e.1,Metric.mem_closedBall.mpr h⟩,e.2.1,Metric.mem_closedBall.mpr ?_⟩
    change dist u a ≤ _ at h
    change dist v a ≤ _
    linarith only [dist_triangle v u a,h,show dist v u ≤ 2 from e.2.2.1]
  obtain ⟨⟨x,y⟩,⟨k,p⟩,minim⟩ := Set.exists_min_image S J fs ⟨_,h0⟩
  have hx : dist x a ≤ 2*t+1 := bd (x,y) p
  refine ⟨x,y,⟨k,?_,?_⟩,hx⟩
  · intro u _ e
    exact clear u (by linarith only [dist_triangle u x a,hx,e])
  intro u v edge
  have h : J (x,y) ≤ J (u,v) := by
    rcases le_total (J (u,v)) (2*t+1) with h|h
    · exact minim (u,v) ⟨edge,h⟩
    exact p.trans h
  change dist x a+t*dist y x ≤ dist u a+t*dist v u at h
  linarith only [h,dist_triangle u x a]

lemma Best.none_nearer (b : Best X x y t) (ht : 10 ≤ t)
    (A : Rot) (ha : hostile X x A) (z : E3) (e : z ∈ X) (d : dist z x < dist y x) :
    A (z-x) = z-x := by
  by_contra n
  have f := b.sharp x z ⟨b.pair.1,e,d.le.trans b.pair.2.2.1,A,ha,n⟩
  rw [dist_self,zero_add] at f
  exact (mul_lt_mul_of_pos_left d (by linarith : 0 < t)).not_ge f

lemma Best.no_drop (b : Best X x y t) (ht : 10 ≤ t) {z w : E3}
    (f : edgePair X z w) (near : dist z x ≤ 6/5*dist y x)
    (drop : dist w z ≤ 87/100*dist y x) : False := by
  have r := b.pair.pos
  linarith only [b.sharp z w f,near,r,mul_le_mul_of_nonneg_left drop (by linarith : 0 ≤ t),
    mul_le_mul_of_nonneg_right ht r.le]

end
end CrystalSites

/- Girdle -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {A B : Rot} {x y z p : E3}

lemma fixed_moves (g : hostile X x A) (n : A (y-x) ≠ y-x)
    (m : y ∈ X) (d : dist y x ≤ 2)
    (f : B (y-x) = y-x) (t : improperOrder B) :
    ∃ z ∈ X, dist z x = dist y x ∧ B (z-x) ≠ z-x := by
  have nz := swing_ne g.direct_ok g.2 n
  have q : A (y-x) ≠ A.symm (y-x) := sub_ne_zero.mp nz
  rcases split_chord A (y-x) n q t with p|p
  · obtain ⟨w,r⟩ := local_step g.1 m d
    refine ⟨_,w,r,fun h => p ?_⟩
    rw [about,add_sub_cancel_left] at h
    rw [map_sub,h,f]
  obtain ⟨w,r⟩ := local_back g.1 m d
  refine ⟨_,w,r,fun h => p ?_⟩
  rw [about,add_sub_cancel_left] at h
  rw [map_sub,h,f]

lemma around_five (g : hostile X x A) (n : A (y-x) ≠ y-x)
    (m : y ∈ X) (d : dist y x ≤ 2) (r : orderOf A = 5) (t : improperOrder B) :
    ∃ z ∈ X, dist z x = dist y x ∧ dist z y ≤ 147/125*dist y x ∧ B (z-y) ≠ z-y := by
  obtain ⟨j,e,l,b⟩ := two_five g.direct_ok g.2 r n
  have f : A (x-x) = x-x := by simp
  rcases split_chord (A^j) (y-x) e l t with p|p
  · obtain ⟨w,k⟩ := local_power g.1 m d j
    refine ⟨_,w,k,?_,?_⟩
    · rw [dist_eq_norm,offset f,dist_eq_norm]
      exact b
    rwa [offset f]
  refine ⟨_,local_reverse g.1 m d j,?_,?_,?_⟩
  · rw [dist_eq_norm,about,add_sub_cancel_left,LinearIsometryEquiv.norm_map,dist_eq_norm]
  · rw [dist_eq_norm,reverse_offset f,radius_flip,dist_eq_norm]
    exact b
  rwa [reverse_offset f]

end
end CrystalSites

/- Lens -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {A B : Rot} {r : ℝ} {x y m z u : E3}

def middle (x y : E3) : E3 := (2:ℝ)⁻¹ • (x+y)
lemma toward (x y : E3) : x-middle x y = (2:ℝ)⁻¹ • (x-y) := by
  unfold middle
  rw [smul_sub,smul_add]
  nth_rw 1 [show x = (2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • x by
    rw [← add_smul,show (2:ℝ)⁻¹+2⁻¹ = 1 by norm_num,one_smul]]
  abel

lemma away (x y : E3) : y-middle x y = (2:ℝ)⁻¹ • (y-x) := by
  rw [show middle x y = middle y x by rw [middle,add_comm];rfl,toward]

lemma center_dist {s : ℝ} (u1 : ‖u‖ = 1) (o : ⟪u,x-m⟫ = 0) :
    dist x (m+s • u)^2 = ‖x-m‖^2 + s^2 := by
  rw [dist_eq_norm,← sub_sub, norm_sub_sq_real,norm_smul,u1,mul_one,
    Real.norm_eq_abs,sq_abs,inner_smul_right,real_inner_comm u,o]
  ring

lemma axial_mate (b : improperOrder B) (f : B (x-y) = x-y) (e : B (z-y) = z-y)
    (g : A (y-x) ≠ y-x) (n : z ≠ x) : A (z-x) ≠ z-x := by
  intro k
  have w : B (z-x) = z-x := by
    rw [show z-x = z-y-(x-y) by abel,map_sub,e,f]
  have h : x-y ∈ ℝ ∙ (z-x) := by
    by_contra r
    exact b.two (sq_of_fixed (sub_ne_zero.mpr n) r w f)
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp h
  apply g
  rw [← neg_sub x y,← eq,map_neg,map_smul,k]

lemma lens (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (b : improperOrder B) (f : B (x-y) = x-y) (g : A (y-x) ≠ y-x)
    (q : ∀ z ∈ X, dist z x < dist y x → A (z-x) = z-x)
    (d : dist y x ≤ 2) (big : 17/10 ≤ dist y x) :
    ∃ z ∈ X, dist z x ≤ 2 ∧ dist z y ≤ 2 ∧ dist z (middle x y) ≤ dist y x ∧
      B (z-y) ≠ z-y := by
  let s := Real.sqrt (1-(dist y x/2)^2)
  have so : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = 1-(dist y x/2)^2 := Real.sq_sqrt (by nlinarith)
  obtain ⟨u,z,hu,r0,k,t,h⟩ := axial_probe pack cover b (middle x y) s so
  have xx : ‖x-middle x y‖ = dist y x/2 := by
    rw [toward,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
      ← dist_eq_norm,dist_comm x]
    ring
  have yy : ‖y-middle x y‖ = dist y x/2 := by
    rw [away,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
      ← dist_eq_norm]
    ring
  let p := middle x y+s • u
  have fx : B (x-middle x y) = x-middle x y := by rw [toward,map_smul,f]
  have fy : B (y-middle x y) = y-middle x y := by
    rw [away,← neg_sub x y,map_smul,map_neg,f]
  have ex : dist x p = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [center_dist hu (r0 _ fx),xx,ss]
    ring
  have ey : dist y p = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [center_dist hu (r0 _ fy),yy,ss]
    ring
  change dist z p ≤ 1 at h
  refine ⟨z,k,?_,?_,?_,?_⟩
  · linarith only [dist_triangle_right z x p,ex,h]
  · linarith only [dist_triangle_right z y p,ey,h]
  · have j : dist (middle x y) p = s := by
      rw [show p = _ + _ from rfl,dist_self_add_right,norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg so,mul_one]
    have a : s ≤ 7/10 := by nlinarith
    linarith only [h,j,big,a,dist_triangle_right z (middle x y) p]
  intro w
  have u0 : B (z-middle x y) = z-middle x y := by
    rw [show z-middle x y = z-y+(y-middle x y) by abel,map_add,w,fy]
  have l := t.resolve_left (not_not.mpr u0)
  have j : dist z (middle x y) < dist y x/2 := by
    rw [dist_eq_norm z]
    apply (sq_lt_sq₀ (norm_nonneg _) (by linarith : 0 ≤ dist y x/2)).mp
    linarith only [l,ss]
  rw [← dist_eq_norm] at xx
  apply axial_mate b f w g (fun r => j.ne (r ▸ xx))
  exact q z k (by linarith only [dist_triangle_right z x (middle x y),j,xx])

end
end CrystalSites

/- Cluster -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t : ℝ} {A B : Rot} {x y p z u : E3}

/-- A site admitting a pentagonal axis and no rotation of order above six. -/
def pentagonal (X : Set E3) (x : E3) :=
  x ∈ X ∧ (∃ A, hostile X x A) ∧ ∀ A, hostile X x A → orderOf A = 5

lemma Best.excludes (b : Best X x y t) (ht : 10 ≤ t) (g : hostile X u B)
    (m : B (p-u) = p-u) (e : z ∈ X) (d : dist z u ≤ 2) (f : B (z-u) ≠ z-u)
    (h : dist z x ≤ 2) (near : dist z x ≤ 6/5*dist y x) (size : dist z p ≤ dist y x) :
    orderOf B = 5 := by
  by_contra hi
  have len := b.pair.2.2.1
  obtain ⟨w,r,l⟩ := higher_shrinks g hi m e d f (b.clear z e h)
    (by linarith only [size,len])
  exact b.no_drop ht r near (by linarith only [l,size])

theorem Best.center (b : Best X x y t) (ht : 10 ≤ t) : pentagonal X x := by
  obtain ⟨hx,hy,l,A,g,n⟩ := b.pair
  refine ⟨hx,⟨A,g⟩,fun B h => ?_⟩
  have base : B (x-x) = x-x := by simp
  have e : ∃ z ∈ X, dist z x = dist y x ∧ B (z-x) ≠ z-x := by
    by_cases m : B (y-x) = y-x
    · exact fixed_moves g n hy l m h.2
    exact ⟨y,hy,rfl,m⟩
  obtain ⟨z,hz,d,f⟩ := e
  exact b.excludes ht h base hz (d.trans_le l) f (d.trans_le l)
    (by linarith only [d,b.pair.pos]) d.le

theorem Best.tip (b : Best X x y t) (ht : 10 ≤ t) (pack : IsPackingRadius X r)
    (cover : IsCoveringRadius X 1) : pentagonal X y := by
  obtain ⟨hx,hy,l,A,g,n⟩ := b.pair
  refine ⟨hy,at_bad hy (b.clear y hy l),fun B h => ?_⟩
  by_cases e : B (x-y) = x-y
  · rcases le_total (dist y x) (17/10) with small|big
    · obtain ⟨z,hz,d,f,m⟩ := around_five g n hy l ((b.center ht).2.2 _ g) h.2
      exact b.excludes ht h e hz (by linarith only [f,small]) m (d.trans_le l)
        (by linarith only [d,b.pair.pos]) d.le
    obtain ⟨z,hz,d,f,m,w⟩ := lens pack cover h.2 e n (b.none_nearer ht A g) l big
    have k : B (middle x y-y) = middle x y-y := by
      rw [← neg_sub y,away,← neg_sub x y,map_neg,map_smul,map_neg,e]
    exact b.excludes ht h k hz f w d (by linarith only [big,d]) m
  have eq : B (y-y) = y-y := by simp
  exact b.excludes ht h eq hx ((dist_comm x y).trans_le l) e
    (by simp) (by rw [dist_self]; positivity) (dist_comm x y).le

lemma Best.move (b : Best X x y t) (g : hostile X x A) (n : A (y-x) ≠ y-x) (i : ℕ) :
    Best X x (about x (A^i) y) t := by
  obtain ⟨hy,l⟩ := local_power g.1 b.pair.2.1 b.pair.2.2.1 i
  refine ⟨⟨b.pair.1,hy,l.trans_le b.pair.2.2.1,A,g,?_⟩,b.clear,?_⟩
  · rw [about,add_sub_cancel_left]
    intro k
    apply n
    apply (A^i).injective
    have c : A^i * A = A * A^i := by rw [← pow_succ,← pow_succ']
    exact (congrArg (fun R : Rot => R (y-x)) c).trans k
  intro u v e
  rw [l]
  exact b.sharp u v e

end
end CrystalSites

/- Flower -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t : ℝ} {A B : Rot} {x y a : E3}

lemma pentagon_index (h : direct A) (k : improperOrder A) (e : orderOf A = 5)
    (n : A (y-x) ≠ y-x) :
    Function.Injective (fun i : Fin 5 => about x (A^i.val) y) := by
  have sep (i j : Fin 5) (u : i < j) : about x (A^i.val) y ≠ about x (A^j.val) y := by
    intro eq
    have q : A^(j.val-i.val) ≠ 1 := by
      intro f
      have b := Nat.le_of_dvd (show 0 < j.val-i.val by omega) (orderOf_dvd_of_pow_eq_one f)
      omega
    have l := add_left_cancel eq
    have b : j.val = i.val+(j.val-i.val) := by omega
    rw [b,pow_add] at l
    apply no_return h k n q
    exact (A^i.val).injective l.symm
  intro i j eq
  rcases lt_trichotomy i j with l|l|l
  · exact (sep i j l eq).elim
  · exact l
  exact (sep j i l eq.symm).elim

/-- Failure of the desired cover forces a five-element orbit whose center
and all members have a fivefold symmetry but no rotation of order above six.
The endpoint orbit has minimum distance to the center among all points
moved by any noncrystallographic rotation at that center. -/
theorem pentagon (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (ht : 10 ≤ t) (absent : ¬ (kernel X 1 ∩ Metric.closedBall a (2*t+3)).Nonempty) :
    ∃ (x y : E3) (A : Rot), Best X x y t ∧ pentagonal X x ∧
      A ∈ localRotations X 1 x ∧ orderOf A = 5 ∧ A (y-x) ≠ y-x ∧
      dist x a ≤ 2*t+1 ∧
      Function.Injective (fun i : Fin 5 => about x (A^i.val) y) ∧
      ∀ i : ℕ, pentagonal X (about x (A^i) y) ∧
        dist (about x (A^i) y) x = dist y x ∧ dist (about x (A^i) y) a ≤ 2*t+3 := by
  obtain ⟨x,y,b,hx⟩ := good_source pack cover ht absent
  obtain ⟨_,hy,e,A,g,n⟩ := b.pair
  have c := b.center ht
  have f := c.2.2 A g
  refine ⟨x,y,A,b,c,g.1,f,n,hx,pentagon_index g.direct_ok g.2 f n,fun i => ?_⟩
  have j := (local_power g.1 hy e i).2
  refine ⟨(b.move g n i).tip ht pack cover,j,?_⟩
  linarith only [dist_triangle (about x (A^i) y) x a,hx,j,e]

end
end CrystalSites

#print axioms CrystalSites.has_axis
#print axioms CrystalSites.sq_of_fixed
#print axioms CrystalSites.no_return
#print axioms CrystalSites.six_cosines
#print axioms CrystalSites.on_circle
#print axioms CrystalSites.short_turn
#print axioms CrystalSites.two_high
#print axioms CrystalSites.two_five
#print axioms CrystalSites.chord_not_line
#print axioms CrystalSites.finite_part
#print axioms CrystalSites.axial_probe
#print axioms CrystalSites.edgePair.start
#print axioms CrystalSites.higher_shrinks
#print axioms CrystalSites.good_source
#print axioms CrystalSites.Best.excludes
#print axioms CrystalSites.lens
#print axioms CrystalSites.Best.center
#print axioms CrystalSites.Best.tip
#print axioms CrystalSites.pentagon_index
#print axioms CrystalSites.pentagon
