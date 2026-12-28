import Mathlib

/-!
# Crystalline kernel of a Delone set, first contact and the centered case

Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 28 December 2026.
This standalone file includes the two earlier files Pentagon and
Icosahedron, our first-contact reduction and the proof of its centered
case H3. The open project theorem is omitted. Its type is stated in
full as the conclusion of a conditional theorem.

The final theorem CrystalSites.Seed.conditional_crystal has three
remaining hypotheses. No claim of unconditional verification is made.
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

namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A : Rot} {u v w : E3} {c : ℝ}

/-- The cosine of a short turn of a regular pentagon. -/
def shortCos (c : ℝ) := 309/1000 ≤ c ∧ 4*c^2+2*c-1 = 0

lemma shortCos.hi (t : shortCos c) : c ≤ 31/100 := by
  nlinarith only [t.1,t.2]

lemma shortCos.eq {b : ℝ} (t : shortCos c) (s : shortCos b) : c = b := by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (show 4*c+4*b+2 ≠ 0 by linarith only [t.1,s.1])
  rw [zero_mul]
  linarith only [t.2,s.2]

lemma turning (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (o : ⟪v,u⟫ = 0) (nv : v ≠ 0) :
    4*(cosine A v)^2+2*cosine A v-1 = 0 := by
  have t : A v ≠ v := fun f => k.two (sq_of_fixed hu (not_multiple _ _ o nv) e f)
  have f := on_circle h k hu e o nv t
  have z : A^5 = 1 := by rw [← r,pow_orderOf_eq_one]
  have a := chord_inner f nv 5
  rw [z,show (1 : Rot) v = v from rfl,real_inner_self_eq_norm_sq] at a
  have b : cheb (cosine A v) 5 = 1 :=
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv)) (a.symm.trans (one_mul _).symm)
  have factor : (cosine A v-1)*(4*(cosine A v)^2+2*cosine A v-1)^2 = 0 := by
    norm_num [cheb] at b
    linarith only [b]
  have ne : cosine A v - 1 ≠ 0 := by
    intro g
    have w := chord_sq f nv 1
    rw [pow_one,cheb,sub_eq_zero.mp g,sub_self,mul_zero,zero_mul] at w
    exact t (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp w)))
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp factor).resolve_left ne)

lemma direct_power (h : direct A) (j : ℕ) : direct (A^j) := by
  induction j with
  | zero =>
    change LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) = 1
    exact LinearMap.det_id
  | succ j ih =>
    rw [pow_succ]
    change LinearMap.det ((A^j).toLinearMap.comp A.toLinearMap) = 1
    rw [LinearMap.det_comp,h,ih,one_mul]

lemma short_generator (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (o : ⟪v,u⟫ = 0) (nv : v ≠ 0) :
    ∃ j : ℕ, direct (A^j) ∧ improperOrder (A^j) ∧ orderOf (A^j) = 5 ∧
      shortCos (cosine (A^j) v) := by
  have c := turning h k r hu e o nv
  by_cases a : 309/1000 ≤ cosine A v
  · exact ⟨1,by rw [pow_one];exact ⟨h,k,r,a,c⟩⟩
  have b : cosine A v ≤ -809/1000 := by
    by_contra! n
    have bad := mul_pos (sub_pos.mpr n) (sub_pos.mpr (not_le.mp a))
    linarith only [bad,c]
  have d : orderOf (A^2) = 5 := by
    rw [orderOf_pow',r] <;> decide
  have m : improperOrder (A^2) := by
    rw [improperOrder,d]
    norm_num [permitted]
  have f := on_circle h k hu e o nv (fun g => k.two (sq_of_fixed hu (not_multiple _ _ o nv) e g))
  have q : cosine (A^2) v = cheb (cosine A v) 2 :=
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
      ((cosine_eq _ nv).trans (chord_inner f nv 2))
  refine ⟨2,direct_power h 2,m,d,?_,turning (direct_power h 2) m d hu (pow_point _ e 2) o nv⟩
  rw [q]
  norm_num [cheb]
  linarith only [b,c]

lemma peak (r : orderOf A = 5) (v w : E3) :
    ∃ j : ℕ, ∀ i : ℕ, ⟪(A^i) v,w⟫ ≤ ⟪(A^j) v,w⟫ := by
  obtain ⟨j,_,p⟩ := Set.exists_max_image (Set.Iio (5:ℕ)) (fun i => ⟪(A^i) v,w⟫)
    (Set.finite_Iio _) ⟨0,by decide⟩
  refine ⟨j,fun i => ?_⟩
  have e : A ^ (i%5) = A^i := by
    rw [← r,pow_mod_orderOf]
  rw [← e]
  exact p _ (Nat.mod_lt _ (by decide))

lemma swing_sq (h : direct A) (k : improperOrder A) (hu : u ≠ 0)
    (e : A u = u) (o : ⟪v,u⟫ = 0) (nv : v ≠ 0) :
    ‖swing A v‖^2 = 4*(1-(cosine A v)^2)*‖v‖^2 := by
  have f := on_circle h k hu e o nv (fun g => k.two (sq_of_fixed hu (not_multiple _ _ o nv) e g))
  rw [swing,← A.norm_map (A v-A.symm v),map_sub,A.apply_symm_apply,
    show A (A v) = (A^2) v from rfl,chord_sq f nv]
  simp only [cheb]
  ring

lemma inverse_four (r : orderOf A = 5) : A.symm = A^4 := by
  have e : A^4 * A = 1 := by
    rw [← pow_succ,show 4+1 = 5 from rfl,← r,pow_orderOf_eq_one]
  exact (eq_inv_of_mul_eq_one_left e).symm

lemma short_generator2 (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (t : A v ≠ v) :
    ∃ (j : ℕ) (c : ℝ), direct (A^j) ∧ improperOrder (A^j) ∧ orderOf (A^j) = 5 ∧
      (A^j) v ≠ v ∧ shortCos c ∧ ‖(A^j) v-v‖^2 ≤ 2*(1-c)*‖v‖^2 ∧
      ‖swing (A^j) v‖^2 = 2*(1+c)*‖(A^j) v-v‖^2 := by
  obtain ⟨u,n,b⟩ := has_axis h
  obtain ⟨w,g,d,_,p,q⟩ := strip A n b t
  obtain ⟨j,hj,kj,rj,m⟩ := short_generator h k r n b d g
  have f := pow_point _ b j
  have a : ‖(A^j) v-v‖^2 = 2*(1-cosine (A^j) w)*‖w‖^2 := by
    rw [q,norm_sub_sq_real,(A^j).norm_map,← cosine_eq _ g]
    ring
  refine ⟨j,_,hj,kj,rj,no_return h k t kj.ne,m,?_,?_⟩
  · rw [a]
    exact mul_le_mul_of_nonneg_left p (by linarith only [m.hi])
  have e : swing (A^j) v = swing (A^j) w := by
    have b := q (j*4)
    rw [pow_mul,← inverse_four rj] at b
    unfold swing
    rw [← sub_sub_sub_cancel_right _ _ v, q j,b,sub_sub_sub_cancel_right]
  rw [e,swing_sq hj kj n f d g,a]
  ring

end
end CrystalSites

/- Azimuth -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A B : Rot} {u v w z : E3} {c : ℝ}

lemma plane_sq (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (ov : ⟪v,u⟫ = 0) (oz : ⟪z,u⟫ = 0) (q : ⟪z,v⟫ = 0)
    (ow : ⟪w,u⟫ = 0) :
    ‖z‖^2 * (‖v‖^2 * ‖w‖^2 - ⟪v,w⟫^2) = ‖v‖^2 * ⟪z,w⟫^2 := by
  let p := ‖z‖^2 • (‖v‖^2 • w - ⟪v,w⟫ • v) - (‖v‖^2 * ⟪z,w⟫) • z
  have hp : p = 0 := by
    apply perp_last hu (not_multiple _ _ ov hv) oz q hz
    · simp only [p,inner_sub_left,real_inner_smul_left,ov,ow,oz]
      ring
    · simp only [p,inner_sub_left,real_inner_smul_left,q,real_inner_self_eq_norm_sq,real_inner_comm w v]
      ring
    simp only [p,inner_sub_left,real_inner_smul_left,show ⟪v,z⟫ = 0 by rw [real_inner_comm,q],real_inner_self_eq_norm_sq,
      real_inner_comm w z]
    ring
  have h : ⟪p,w⟫ = 0 := by rw [hp,inner_zero_left]
  simp only [p,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  linarith only [h]

lemma cosine_peak {P D J : ℝ} (gc : shortCos c)
    (f : 4*(1-c^2)*(P^2-J^2) = D^2)
    (up : D ≤ 2*(1-c)*J) (lo : -D ≤ 2*(1-c)*J) :
    809/1000*P ≤ J := by
  have b : 0 < 1-c := by linarith only [gc.hi]
  have e : 0 ≤ J := by
    by_contra! n
    linarith only [up,lo,mul_neg_of_pos_of_neg b n]
  have u := mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr lo)
  have v : (1+c)*P^2 ≤ 2*J^2 := by
    apply le_of_mul_le_mul_left _ b
    linarith only [u,f]
  by_contra! n
  have z := sq_lt_sq₀ e (e.trans n.le)
  linarith only [mul_le_mul_of_nonneg_right gc.1 (sq_nonneg P),v,z.mpr n,sq_nonneg P]

lemma cone_peak (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (ov : ⟪v,u⟫ = 0) (nv : v ≠ 0) (ow : ⟪w,u⟫ = 0)
    (f : ∀ i : ℕ, ⟪(A^i) v,w⟫ ≤ ⟪v,w⟫) :
    809/1000 * (‖v‖*‖w‖) ≤ ⟪v,w⟫ := by
  obtain ⟨j,hj,kj,rj,t⟩ := short_generator h k r hu e ov nv
  have a := pow_point _ e j
  have b : (A^j) v ≠ v := fun g => kj.two (sq_of_fixed hu (not_multiple _ _ ov nv) a g)
  have p := plane_sq hu nv (swing_ne hj kj b) ov (swing_axis _ _ a) (swing_self _ _) ow
  rw [swing_sq hj kj hu a ov nv] at p
  have d : ⟪(A^j) v,w⟫ + ⟪(A^j).symm v,w⟫ = (2*cosine (A^j) v)*⟪v,w⟫ := by
    rw [← inner_add_left,on_circle hj kj hu a ov nv b,real_inner_smul_left]
  have l := f (j*4)
  rw [pow_mul,← inverse_four rj] at l
  apply cosine_peak (D:=⟪swing (A^j) v,w⟫) t
  · apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
    rw [mul_pow]
    linarith only [p]
  · rw [swing,inner_sub_left]
    linarith only [d,f j]
  rw [swing,inner_sub_left]
  linarith only [d,l]

lemma align (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (ov : ⟪v,u⟫ = 0) (ow : ⟪w,u⟫ = 0) :
    ∃ j : ℕ, 809/1000 * (‖v‖*‖w‖) ≤ ⟪(A^j) v,w⟫ := by
  by_cases nv : v = 0
  · exact ⟨0,by simp [nv]⟩
  obtain ⟨j,f⟩ := peak r v w
  refine ⟨j,?_⟩
  nth_rw 1 [← (A^j).norm_map v]
  apply cone_peak h k r hu e (preserves_ortho _ (pow_point A e j) ov) (by simpa using nv) ow
  intro i
  have g := f (i+j)
  rw [pow_add] at g
  exact g

end
end CrystalSites

/- Latitude -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A B : Rot} {u v w z : E3} {c : ℝ}

def flat (u v : E3) := v - ⟪v,u⟫ • u

lemma flat_orth (e : ‖u‖ = 1) (v : E3) : ⟪flat u v,u⟫ = 0 := by
  rw [flat,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,e]
  ring

lemma flat_sq (e : ‖u‖ = 1) (v : E3) : ‖flat u v‖^2 = ‖v‖^2-⟪v,u⟫^2 := by
  rw [flat,norm_sub_sq_real,norm_smul,e,mul_one,Real.norm_eq_abs,sq_abs,inner_smul_right]
  ring

lemma unit_ne (e : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.mp (by rw [e];norm_num)

lemma fixed_inner (A : Rot) (e : A u = u) (v : E3) : ⟪A v,u⟫ = ⟪v,u⟫ := by
  rw [← e,A.inner_map_map,e]

lemma flat_map (A : Rot) (e : A u = u) (v : E3) : A (flat u v) = flat u (A v) := by
  rw [flat,map_sub,map_smul,e,flat,fixed_inner A e]

lemma flat_ip (e : ‖u‖ = 1) (v w : E3) : ⟪flat u v,flat u w⟫ = ⟪v,w⟫-⟪v,u⟫*⟪w,u⟫ := by
  rw [flat,flat,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq,
    e,real_inner_comm u w]
  ring

lemma flat_diff (A : Rot) (e : A u = u) (v : E3) : A (flat u v)-flat u v = A v-v := by
  rw [flat,map_sub,map_smul,e,sub_sub_sub_cancel_right]

lemma align_bound (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : ‖u‖ = 1) (e : A u = u) (v w : E3) :
    ∃ j : ℕ, ‖(A^j) v-w‖^2 ≤ (⟪v,u⟫-⟪w,u⟫)^2 + (‖flat u v‖-‖flat u w‖)^2 +
      191/500*‖flat u v‖*‖flat u w‖ := by
  obtain ⟨j,b⟩ := align h k r (unit_ne hu) e (flat_orth hu v) (flat_orth hu w)
  rw [flat_map _ (pow_point A e j),flat_ip hu,fixed_inner _ (pow_point A e j)] at b
  refine ⟨j,?_⟩
  rw [norm_sub_sq_real,(A^j).norm_map]
  linarith only [b,flat_sq hu v,flat_sq hu w]

lemma at_unit (hu : ‖u‖ = 1) (d : ℝ) (v : E3) :
    ‖v-d • u‖^2 = ‖v‖^2 + d^2 - 2*d*⟪v,u⟫ := by
  rw [norm_sub_sq_real,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,inner_smul_right]
  ring

end
end CrystalSites

/- Cap -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {a b d p q r : ℝ}

lemma cap_high (hd : 0 < d) (ha : 309/1000*d ≤ a) (ha' : a ≤ 1/2*d)
    (s : 0 ≤ p) (e : p^2 = d^2-a^2) :
    86/100*d ≤ p ∧ p ≤ 96/100*d := by
  have f := pow_le_pow_left₀ (by linarith : 0 ≤ 309/1000*d) ha 2
  have g := pow_le_pow_left₀ (by linarith : 0 ≤ a) ha' 2
  constructor
  · apply (sq_le_sq₀ (by linarith) s).mp
    linarith only [e,g,sq_nonneg d]
  apply (sq_le_sq₀ s (by linarith)).mp
  linarith only [e,f,sq_nonneg d]

lemma cap_low (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ 1177/1000*d)
    (s : 0 ≤ q) (e : q^2 = r^2-b^2) (lo : (9/10*d)^2 ≤ r^2+d^2-2*d*b)
    (hi : r^2+d^2-2*d*b ≤ (1177/1000*d)^2) :
    307/1000*d ≤ b ∧ b ≤ 79/100*d ∧ 80/100*d ≤ q ∧ q ≤ 1177/1000*d := by
  have f := pow_le_pow_left₀ hd.le hr 2
  have g := pow_le_pow_left₀ (hd.le.trans hr) hr' 2
  have h1 : 307/1000*d ≤ b := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hi,f,sq_nonneg d]
  have h2 : b ≤ 79/100*d := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [lo,g,sq_nonneg d]
  refine ⟨h1,h2,?_,?_⟩
  · apply (sq_le_sq₀ (by linarith) s).mp
    rcases le_total b (119/200*d) with t|t
    · linarith only [e,f,pow_le_pow_left₀ (by linarith : 0 ≤ b) t 2,sq_nonneg d]
    have l : d-b ≤ 81/200*d := by linarith only [t]
    linarith only [e,lo,pow_le_pow_left₀ (by linarith : 0 ≤ d-b) l 2,sq_nonneg d]
  apply (sq_le_sq₀ s (by linarith)).mp
  linarith only [e,g,sq_nonneg b]

lemma cap_gap (hd : 0 < d) (ha : 309/1000*d ≤ a) (ha' : a ≤ 1/2*d)
    (sp : 0 ≤ p) (ep : p^2 = d^2-a^2) (hr : d ≤ r) (hr' : r ≤ 1177/1000*d)
    (sq : 0 ≤ q) (eq : q^2 = r^2-b^2) (lo : (9/10*d)^2 ≤ r^2+d^2-2*d*b)
    (hi : r^2+d^2-2*d*b ≤ (1177/1000*d)^2) :
    (b-a)^2+(q-p)^2+191/500*q*p < (9/10*d)^2 := by
  obtain ⟨hp,hp'⟩ := cap_high hd ha ha' sp ep
  obtain ⟨hb,hb',hq,hq'⟩ := cap_low hd hr hr' sq eq lo hi
  have h : (b-a)^2 ≤ (482/1000*d)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by linarith : 0 < 482/1000*d)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have g : (q-p)^2 ≤ (318/1000*d)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by linarith : 0 < 318/1000*d)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [h,g,mul_le_mul hq' hp' sp (sq.trans hq'),sq_pos_of_pos hd]

end
end CrystalSites

/- Axial -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma axial_plus (g : hostile X y B) (f : B (y-x) = y-x)
    (hv : x+v ∈ X) (d : ‖v-(y-x)‖ ≤ 2) (j : ℕ) : x+(B^j) v ∈ X := by
  have e : x+v-y = v-(y-x) := by abel
  have p : dist (x+v) y ≤ 2 := by rw [dist_eq_norm,e];exact d
  have h := (local_power g.1 hv p j).1
  rw [about,e,map_sub,pow_point _ f,show y+((B^j) v-(y-x)) = x+(B^j) v by abel] at h
  exact h

lemma Best.axial_min (b : Best X x y t) (ht : 10 ≤ t) (g : hostile X y B)
    (f : B (y-x) = y-x) (hv : x+v ∈ X) (d : ‖v-(y-x)‖ ≤ 2) (n : B v ≠ v) :
    dist y x ≤ ‖v‖ ∧ 9/10*dist y x ≤ ‖v-(y-x)‖ := by
  obtain ⟨A,h,_⟩ := b.pair.2.2.2
  have nv : v ≠ 0 := by rintro rfl;exact n (map_zero _)
  constructor
  · by_contra! r
    have p (j : ℕ) : A ((B^j) v) = (B^j) v := by
      have c : dist (x+(B^j) v) x < dist y x := by
        rw [dist_comm,dist_self_add_right,(B^j).norm_map]
        exact r
      have a := b.none_nearer ht A h _ (axial_plus g f hv d j) c
      rwa [add_sub_cancel_left] at a
    have s : B v ∉ ℝ ∙ v := by
      intro k
      obtain ⟨c,m⟩ := Submodule.mem_span_singleton.mp k
      have e := congrArg norm m
      rw [norm_smul,Real.norm_eq_abs,B.norm_map] at e
      have u := mul_right_cancel₀ (norm_ne_zero_iff.mpr nv) (e.trans (one_mul _).symm)
      rcases abs_choice c with a|a
      · rw [show c = 1 by linarith,one_smul] at m
        exact n m.symm
      rw [show c = -1 by linarith,neg_one_smul] at m
      exact move_twice g.direct_ok g.2 n (by rw [← m,map_neg,← m,neg_neg])
    exact h.2.two (sq_of_fixed nv s (p 0) (by simpa using p 1))
  have e : x+v-y = v-(y-x) := by abel
  have q : edgePair X y (x+v) := by
    refine ⟨b.pair.2.1,hv,by rw [dist_eq_norm,e];exact d,B,g,?_⟩
    rw [e,map_sub,f]
    exact fun j => n (sub_left_inj.mp j)
  have w := b.sharp y _ q
  rw [dist_eq_norm (x+v) y,e] at w
  apply le_of_mul_le_mul_left _ (by linarith only [ht] : 0 < t)
  linarith only [w,mul_le_mul_of_nonneg_right ht b.pair.pos.le]

lemma Best.radial (b : Best X x y t) (ht : 10 ≤ t) (g : hostile X y B)
    (f : B (y-x) = y-x) (h : hostile X x A) (i : ℕ)
    (hv : x+v ∈ X) (d : ‖v‖ ≤ 2) (lo : dist y x ≤ ‖v‖)
    (near : ‖v-(A^i) (y-x)‖ < 9/10*dist y x) :
    ∃ c : ℝ, 1 ≤ c ∧ c*dist y x = ‖v‖ ∧ v = c • (A^i) (y-x) := by
  let w := (A^i).symm v
  have base : (A^i) w = v := (A^i).apply_symm_apply v
  have a : x+w ∈ X := by
    have e := local_reverse h.1 hv (by rw [dist_comm,dist_self_add_right];exact d) i
    rwa [about,add_sub_cancel_left] at e
  have l : ‖w-(y-x)‖ < 9/10*dist y x := by
    rw [← (A^i).norm_map (w-(y-x)),map_sub,base]
    exact near
  have e : B w = w := by
    by_contra n
    exact l.not_ge (b.axial_min ht g f a
      (by linarith only [l,b.pair.2.2.1]) n).2
  have ne : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  have p : w ∈ ℝ ∙ (y-x) := by
    by_contra n
    exact g.2.two (sq_of_fixed ne n f e)
  obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp p
  have o : 0 < c := by
    rw [← r,show c • (y-x)-(y-x) = (c-1) • (y-x) by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,← dist_eq_norm] at l
    have z : |c-1| < 9/10 := lt_of_mul_lt_mul_right l b.pair.pos.le
    linarith only [(abs_lt.mp z).1]
  have eq : c*dist y x = ‖v‖ := by
    rw [dist_eq_norm,← abs_of_pos o,← Real.norm_eq_abs,← norm_smul,r]
    exact (A^i).symm.norm_map _
  refine ⟨c,?_,eq,?_⟩
  · exact le_of_mul_le_mul_right (by rw [one_mul,eq];exact lo) b.pair.pos
  rw [← base,← r,map_smul]

lemma ray_chord (A : Rot) (u : E3) {c : ℝ} (h : 1 ≤ c) : ‖A u-u‖ ≤ ‖c • A u-u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have e := norm_sub_sq_real (A u) u
  rw [A.norm_map] at e
  rw [norm_sub_sq_real (c • A u),norm_smul,Real.norm_eq_abs,A.norm_map,mul_pow,sq_abs,
    real_inner_smul_left]
  linarith only [e,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg ‖A u-u‖),
    congrArg (fun a : ℝ => (c-1)*a) e,sq_nonneg ((c-1)*‖u‖)]

lemma align_cap (h : direct B) (k : improperOrder B) (r : orderOf B = 5)
    (hu : u ≠ 0) (e : B u = u) (p : ‖u‖ ≤ 2) (q : ‖w‖ = ‖u‖)
    (s : ‖w-u‖^2 ≤ 2*(1-309/1000)*‖u‖^2) (l : 2 < ‖w-u‖)
    (r1 : ‖u‖ ≤ ‖v‖) (r2 : ‖v‖ ≤ 2) (r3 : 9/10*‖u‖ ≤ ‖v-u‖)
    (r4 : ‖v-u‖ ≤ 2) :
    ∃ j : ℕ, ‖(B^j) v - w‖ < 9/10*‖u‖ := by
  let n := ‖u‖⁻¹ • u
  have nn : ‖n‖ = 1 := norm_smul_inv_norm hu
  have unit : ‖u‖ • n = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have ip (z : E3) := at_unit nn ‖u‖ z
  simp only [unit] at ip
  have o : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have lo : 309/1000*‖u‖ ≤ ⟪w,n⟫ := by
    apply le_of_mul_le_mul_left _ o
    linarith only [s,ip w,congrArg (fun a : ℝ => a^2) q]
  have hi : ⟪w,n⟫ ≤ 1/2*‖u‖ := by
    apply le_of_mul_le_mul_left _ o
    linarith only [ip w,congrArg (fun a : ℝ => a^2) q,pow_le_pow_left₀ o.le (p.trans l.le) 2]
  have b : 2 ≤ 1177/1000*‖u‖ := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    linarith only [pow_le_pow_left₀ (by norm_num) l.le 2,s,sq_nonneg ‖u‖]
  obtain ⟨j,m⟩ := align_bound h k r nn (by unfold n;rw [map_smul,e]) v w
  refine ⟨j,(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (m.trans_lt ?_)⟩
  apply cap_gap o lo hi (norm_nonneg _) (by rw [flat_sq nn,q]) r1 (r2.trans b)
    (norm_nonneg _) (flat_sq nn v)
  · rw [← ip v]
    exact pow_le_pow_left₀ (by positivity) r3 2
  rw [← ip v]
  exact pow_le_pow_left₀ (norm_nonneg _) (r4.trans b) 2

end
end CrystalSites

/- Visible -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

theorem Best.axial_visible (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) (i : ℕ)
    (size : ‖(A^i) (y-x)-(y-x)‖^2 ≤ 2*(1-309/1000)*‖y-x‖^2) :
    ‖(A^i) (y-x)-(y-x)‖ ≤ 2 := by
  by_contra! l
  have p := b.pair.2.2.1
  have big : 17/10 ≤ dist y x := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    linarith only [size,pow_le_pow_left₀ (by norm_num) l.le 2]
  have bf : B (x-y) = x-y := by rw [← neg_sub y x,map_neg,f]
  obtain ⟨z,m,r1,r2,_,e⟩ := lens pack cover g.2 bf a (b.none_nearer ht A h) p big
  have d : ‖(z-x)-(y-x)‖ ≤ 2 := by rwa [sub_sub_sub_cancel_right,← dist_eq_norm]
  have v : x+(z-x) ∈ X := by rwa [add_sub_cancel]
  have c : B (z-x) ≠ z-x := by
    intro k
    exact e (by rw [← sub_sub_sub_cancel_right z y x,map_sub,k,f])
  obtain ⟨q1,q2⟩ := b.axial_min ht g f v d c
  have o := (b.tip ht pack cover).2.2 B g
  have nv : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  rw [dist_eq_norm] at p r1 q1 q2
  obtain ⟨j,jb⟩ := align_cap g.direct_ok g.2 o nv f p ((A^i).norm_map _) size l q1 r1 q2 d
  rw [← dist_eq_norm y x] at jb q1
  obtain ⟨c,hc,_,eq⟩ := b.radial ht g f h i (axial_plus g f v d j)
    (by rw [(B^j).norm_map];exact r1) (by rw [(B^j).norm_map];exact q1) jb
  have t := ray_chord (A^i) (y-x) hc
  have u : ‖(B^j) (z-x)-(y-x)‖ = ‖(z-x)-(y-x)‖ := by
    conv => rhs; rw [← (B^j).norm_map ((z-x)-(y-x)),map_sub,pow_point B f j]
  rw [← eq,u] at t
  exact l.not_ge (t.trans d)

lemma same_latitude (h : direct B) (k : improperOrder B) (r : orderOf B = 5)
    (hu : u ≠ 0) (e : B u = u) (q : ‖w‖ = ‖u‖) (p : ‖v‖ = ‖u‖)
    (s : ‖w-u‖ = ‖v-u‖) :
    ∃ j : ℕ, ‖(B^j) v-w‖ < 9/10*‖u‖ := by
  let n := ‖u‖⁻¹ • u
  have nn : ‖n‖ = 1 := norm_smul_inv_norm hu
  have unit : ‖u‖ • n = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have ip (z : E3) := at_unit nn ‖u‖ z
  simp only [unit] at ip
  have o : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have a := ip w
  rw [s,q,ip v,p] at a
  have he : ⟪v,n⟫ = ⟪w,n⟫ := by
    apply mul_left_cancel₀ o.ne'
    linarith only [a]
  have ef : ‖flat n v‖ = ‖flat n w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [flat_sq nn v,flat_sq nn w,he,p,q]
  obtain ⟨j,m⟩ := align_bound h k r nn (by unfold n;rw [map_smul,e]) v w
  refine ⟨j,(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (m.trans_lt ?_)⟩
  rw [he,ef,sub_self,sub_self]
  have ss := flat_sq nn w
  rw [q] at ss
  linarith only [ss,sq_nonneg ⟪w,n⟫,sq_pos_of_pos o]

lemma Best.axial_sphere (b : Best X x y t) (ht : 10 ≤ t)
    (h : hostile X x A) (g : hostile X y B) (o : orderOf B = 5)
    (f : B (y-x) = y-x) (i : ℕ)
    (hv : x+v ∈ X) (d : ‖v‖ = dist y x) (e : ‖v-(y-x)‖ ≤ 2)
    (same : ‖(A^i) (y-x)-(y-x)‖ = ‖v-(y-x)‖) :
    ∃ j : ℕ, (B^j) v = (A^i) (y-x) := by
  have nv : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  obtain ⟨j,p⟩ := same_latitude g.direct_ok g.2 o nv f ((A^i).norm_map _)
    (by rw [d,dist_eq_norm]) same
  rw [← dist_eq_norm y x] at p
  have q : ‖(B^j) v‖ = dist y x := ((B^j).norm_map _).trans d
  obtain ⟨c,_,r,k⟩ := b.radial ht g f h i (axial_plus g f hv e j)
    (q.trans_le b.pair.2.2.1) q.ge p
  have a : c = 1 := mul_right_cancel₀ b.pair.pos.ne' ((r.trans q).trans (one_mul _).symm)
  exact ⟨j,by rw [k,a,one_smul]⟩

end
end CrystalSites

/- Icosa -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma power_five (r : orderOf B = 5) {j : ℕ} (n : B^j ≠ 1) : orderOf (B^j) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by rw [← pow_mul,mul_comm,pow_mul,← r,pow_orderOf_eq_one,one_pow]) n

lemma order_not_allowed (o : orderOf B = 5) : improperOrder B := by
  rw [improperOrder,o]
  norm_num [permitted]

lemma golden_slope {c a p : ℝ} (t : shortCos c) (g : 4*a^2+2*a-1 = 0)
    (pd : 0 < d) (p1 : p < d) (p0 : -d ≤ p)
    (f : 2*(1+c)*(d^2+d^2-2*d*p) = 2*(1-a)*(d^2-p^2)) :
    0 < p ∧ 5*p^2 = d^2 := by
  have s : 2*(1+c)*d = (1-a)*(d+p) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr p1.ne')
    linarith only [f]
  have h : c ≠ a := by
    rintro rfl
    linarith only [s,pd,mul_pos (show 0 < c by linarith only [t.1]) pd,
      mul_nonneg (show 0 ≤ c by linarith only [t.1]) (show 0 ≤ d+p by linarith only [p0]),p1]
  have eq : a = -1/2-c := by
    have b : 4*(a+c)+2 = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h.symm)
      rw [zero_mul]
      linarith only [g,t.2]
    linarith only [b]
  rw [eq] at s
  have rel : (3/2+c)*p = (1/2+c)*d := by linarith only [s]
  have n : 0 < 3/2+c := by linarith only [t.1]
  constructor
  · apply pos_of_mul_pos_right _ n.le
    rw [rel]
    exact mul_pos (by linarith only [t.1]) pd
  apply mul_left_cancel₀ (pow_ne_zero 2 n.ne')
  rw [← mul_assoc, mul_comm ((3/2+c)^2) _,mul_assoc,← mul_pow,rel,mul_pow]
  linarith only [congrArg (fun b : ℝ => b*d^2) t.2]

lemma five_spin (h : direct B) (o : orderOf B = 5)
    (hu : ‖u‖ = 1) (e : B u = u) {j : ℕ} (m : (B^j) v = w) (z : w ≠ v) :
    ∃ a : ℝ, 4*a^2+2*a-1 = 0 ∧
      ‖w-v‖^2 = 2*(1-a)*(‖v‖^2-⟪v,u⟫^2) := by
  have n : B^j ≠ 1 := by
    intro c
    rw [c] at m
    exact z m.symm
  have r := power_five o n
  have f := pow_point _ e j
  have x := flat_diff (B^j) f v
  have t : flat u v ≠ 0 := by
    intro c
    rw [c,map_zero,sub_self,m] at x
    exact z (sub_eq_zero.mp x.symm)
  refine ⟨_,turning (direct_power h j) (order_not_allowed r) r (unit_ne hu) f (flat_orth hu v) t,?_⟩
  rw [m] at x
  rw [← x,norm_sub_sq_real,(B^j).norm_map,← cosine_eq _ t,← flat_sq hu v]
  ring

lemma icosa_slope {c : ℝ} (g : shortCos c)
    (h : direct B) (o : orderOf B = 5) (hu : u ≠ 0) (e : B u = u)
    {j : ℕ} (m : (B^j) v = w) (z : w ≠ v) (l : ‖v‖ = ‖u‖)
    (d : ‖w-v‖^2 = 2*(1+c)*‖v-u‖^2) :
    0 < ⟪v,u⟫ ∧ 5*⟪v,u⟫^2 = (‖u‖^2)^2 := by
  let n := ‖u‖⁻¹ • u
  have nn : ‖n‖ = 1 := norm_smul_inv_norm hu
  have unit : ‖u‖ • n = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have ip := at_unit nn ‖u‖ v
  rw [unit,l] at ip
  obtain ⟨a,g1,f⟩ := five_spin h o nn (by unfold n;rw [map_smul,e]) m z
  rw [l] at f
  have o := norm_pos_iff.mpr hu
  have a0 : -‖u‖ ≤ ⟪v,n⟫ := by
    have s := norm_add_sq_real v u
    have b : ⟪v,u⟫ = ‖u‖*⟪v,n⟫ := by rw [← inner_smul_right,unit]
    rw [l,b] at s
    apply le_of_mul_le_mul_left _ o
    linarith only [s,sq_nonneg ‖v+u‖]
  have a1 : ⟪v,n⟫ < ‖u‖ := by
    have r : 0 < ‖v-u‖^2 := by
      have k := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr z))
      rw [d] at k
      exact pos_of_mul_pos_right k (by linarith only [g.1])
    apply lt_of_mul_lt_mul_left _ o.le
    linarith only [r,ip]
  rw [ip] at d
  have b : ⟪v,u⟫ = ‖u‖*⟪v,n⟫ := by rw [← inner_smul_right,unit]
  obtain ⟨p,q⟩ := golden_slope g g1 o a1 a0 (d.symm.trans f)
  rw [b]
  refine ⟨mul_pos o p,?_⟩
  rw [mul_pow,mul_left_comm,q]
  ring

end
end CrystalSites

/- Crown -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

def goldenAngle (u v : E3) := 0 < ⟪v,u⟫ ∧ 5*⟪v,u⟫^2 = (‖u‖^2)^2

/-- Short-step vectors from a pentagonal axis fixing the chosen center. -/
theorem Best.axial_angle (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) :
    ∃ (i j : ℕ) (c : ℝ), orderOf (A^i) = 5 ∧ shortCos c ∧
      ‖(A^i) (y-x)-(y-x)‖ ≤ 2 ∧
      ‖swing (A^i) (y-x)‖^2 = 2*(1+c)*‖(A^i) (y-x)-(y-x)‖^2 ∧
      (B^j) ((A^i).symm (y-x)) = (A^i) (y-x) ∧
      goldenAngle (y-x) ((A^i) (y-x)) := by
  have z := (b.center ht).2.2 A h
  have o := (b.tip ht pack cover).2.2 B g
  obtain ⟨i,c,hi,ki,oi,n,m,l,p⟩ := short_generator2 h.direct_ok h.2 z a
  have q : ‖(A^i) (y-x)-(y-x)‖ ≤ 2 := b.axial_visible ht pack cover h a g f i
    (by linarith only [l,mul_le_mul_of_nonneg_right m.1 (sq_nonneg ‖y-x‖)])
  have hv := local_reverse h.1 b.pair.2.1 b.pair.2.2.1 i
  have eq := radius_flip (A^i) (y-x)
  obtain ⟨j,e⟩ := b.axial_sphere ht h g o f i hv
    (by rw [(A^i).symm.norm_map,dist_eq_norm]) (eq.trans_le q) eq.symm
  refine ⟨i,j,c,oi,m,q,p,e,?_⟩
  have nv : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  have w := icosa_slope m g.direct_ok o nv f e (sub_ne_zero.mp (swing_ne hi ki n))
    ((A^i).symm.norm_map _) (by rw [eq];exact p)
  unfold goldenAngle
  rw [(A^i).inner_map_eq_flip,real_inner_comm ((A^i).symm (y-x)) (y-x)]
  exact w

end
end CrystalSites

/- Reflection -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma rim_step {c : ℝ} (h : direct A) (k : improperOrder A) (n : A u ≠ u)
    (p : ‖swing A u‖^2 = 2*(1+c)*‖A u-u‖^2) :
    A (A u) = (1+2*c) • (A u-u) + A.symm u := by
  obtain ⟨v,e,f⟩ := has_axis h
  have o := shift_ortho A f u
  have q := sub_ne_zero.mpr n
  have b : A (A u-u) ≠ A u-u :=
    fun g => k.two (sq_of_fixed e (not_multiple _ _ o q) f g)
  have t := on_circle h k e f o q b
  have s : ‖A (A u-u)+(A u-u)‖^2 = ‖swing A u‖^2 := by
    rw [map_sub,sub_add_sub_cancel,swing,← A.norm_map (A u-A.symm u),map_sub,A.apply_symm_apply]
  rw [p,norm_add_sq_real,A.norm_map] at s
  have y : cosine A (A u-u) = c := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr q))
    rw [cosine_eq A q]
    linarith only [s]
  rw [y,map_sub,map_sub,A.symm_apply_apply] at t
  rw [add_smul,one_smul,← t]
  abel

lemma golden_formula {c p : ℝ} (t : shortCos c) (hp : 0 < p) (g : 5*p^2 = 1) :
    (3+2*c)*p = 1+2*c := by
  apply (sq_eq_sq₀ (by have := t.1; positivity) (by linarith only [t.1])).mp
  rw [mul_pow]
  linarith only [t.2,congrArg (fun b : ℝ => (3+2*c)^2*b) g]

lemma tilt_factor {c p a : ℝ} (t : shortCos c) (hp : 0 < p) (g : 5*p^2 = 1)
    (j : (1-a)*(1-p^2) = 2*(1+c)*(1-p)) :
    2*a = -(1+2*c) ∧ (2-2*a)*p = 1+2*c := by
  have f := golden_formula t hp g
  have s : (1-a)*(1+p) = 2*(1+c) := by
    apply mul_right_cancel₀ (show 1-p ≠ 0 by intro e; rw [← sub_eq_zero.mp e] at g; norm_num at g)
    linarith only [j]
  have r : 2*a = -(1+2*c) := by
    apply mul_right_cancel₀ (show 1+p ≠ 0 by linarith only [hp])
    linarith only [s,f]
  exact ⟨r,by rw [r];linarith only [f]⟩

lemma split_golden (g : goldenAngle u v) (h : ‖v‖ = ‖u‖) :
    ∃ p : ℝ, 0 < p ∧ 5*p^2 = 1 ∧ ⟪v,u⟫ = p*‖u‖^2 ∧ ⟪v - p • u,u⟫ = 0 ∧
    ‖v-p • u‖^2 = (1-p^2)*‖u‖^2 ∧ ‖v-u‖^2 = 2*(1-p)*‖u‖^2 := by
  have nu : u ≠ 0 := by
    intro e
    have j := g.1
    rw [e,inner_zero_right] at j
    exact lt_irrefl _ j
  let p := ⟪v,u⟫ / ‖u‖^2
  have s := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nu)
  have eq : ⟪v,u⟫ = p*‖u‖^2 := (div_mul_cancel₀ _ s.ne').symm
  refine ⟨p,div_pos g.1 s,?_,eq,?_,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 s.ne')
    rw [mul_assoc,← mul_pow,← eq,one_mul,g.2]
  · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,eq,sub_self]
  · rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_right,h,eq]
    ring
  rw [norm_sub_sq_real,h,eq]
  ring

lemma rim_back {c : ℝ} (h : direct B) (k : improperOrder B) (e : B u = u)
    (t : shortCos c) (g : goldenAngle u v) (l : ‖v‖ = ‖u‖) (n : v ≠ B.symm v)
    (s : ‖v-B.symm v‖^2 = 2*(1+c)*‖v-u‖^2) :
    B v + B.symm v = -((1+2*c) • (v-u)) := by
  obtain ⟨p,hp,gp,_,o,ep,eq⟩ := split_golden g l
  have nv : u ≠ 0 := by
    intro f
    have z := g.1
    rw [f,inner_zero_right] at z
    exact lt_irrefl _ z
  have r : B (v-p • u) ≠ v-p • u := by
    rw [map_sub,map_smul,e]
    exact fun f => n (B.eq_symm_apply.mpr (sub_left_inj.mp f))
  have z : v-p • u ≠ 0 := by intro f;exact r (by rw [f,map_zero])
  have a := on_circle h k nv e o z r
  let b := cosine B (v-p • u)
  have f : (1-b)*(1-p^2) = 2*(1+c)*(1-p) := by
    have y : ‖B (v-p • u)-(v-p • u)‖^2 = ‖v-B.symm v‖^2 := by
      rw [map_sub,map_smul,e,sub_sub_sub_cancel_right,← B.norm_map (v-B.symm v),map_sub,
        B.apply_symm_apply]
    rw [s,eq,norm_sub_sq_real,B.norm_map,← cosine_eq _ z,ep] at y
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
    unfold b
    linarith only [y]
  obtain ⟨x,y⟩ := tilt_factor t hp gp f
  change B (v-p • u) + B.symm (v-p • u) = (2*b) • (v-p • u) at a
  rw [map_sub,map_smul,e,map_sub,map_smul,backward_fixed _ e] at a
  have d : B v + B.symm v = (2*b) • v + ((2-2*b)*p) • u := by
    rw [mul_smul (2-2*b) p,sub_smul,(show (2:ℝ) • (p • u) = p • u+p • u from two_smul _ _)]
    rw [smul_sub] at a
    rw [← sub_add_cancel ((2*b) • v) ((2*b) • (p • u)),← a]
    abel
  rw [d,y,x,neg_smul,smul_sub]
  abel

lemma second_is_negative {c : ℝ}
    (h : direct A) (k : improperOrder A) (n : A u ≠ u)
    (p : ‖swing A u‖^2 = 2*(1+c)*‖A u-u‖^2)
    (hb : direct B) (kb : improperOrder B) (e : B u = u)
    (t : shortCos c) (g : goldenAngle u (A u)) (q : B (A.symm u) = A u) :
    B (A u) = -(A (A u)) := by
  have i : B.symm (A u) = A.symm u := B.symm_apply_eq.mpr q.symm
  have v : A u ≠ B.symm (A u) := by rw [i]; exact sub_ne_zero.mp (swing_ne h k n)
  have s := rim_back hb kb e t g (A.norm_map _) v (by rw [i];exact p)
  rw [i] at s
  rw [rim_step h k n p,neg_add,← s]
  abel

end
end CrystalSites

/- Opposite -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

def opposite (x y : E3) := x + -(y-x)

lemma opposite_sub (x y : E3) : opposite x y - x = -(y-x) := add_sub_cancel_left _ _

lemma opposite_dist (x y : E3) : dist (opposite x y) x = dist y x := by
  rw [dist_eq_norm,opposite_sub,norm_neg,dist_eq_norm]

lemma Best.again (b : Best X x y t) (h : hostile X x A) (m : z ∈ X)
    (d : dist z x = dist y x) (n : A (z-x) ≠ z-x) : Best X x z t := by
  refine ⟨⟨b.pair.1,m,d.trans_le b.pair.2.2.1,A,h,n⟩,b.clear,fun u v e => ?_⟩
  rw [d]
  exact b.sharp _ _ e

lemma negate_to_origin (g : A ∈ localRotations X 1 x)
    (d : dist y x ≤ 2) {i : ℕ} (a : x + -((A^i) (y-x)) ∈ X) :
    opposite x y ∈ X := by
  have k : dist (x + -((A^i) (y-x))) x ≤ 2 := by
    rw [dist_comm,dist_self_add_right,norm_neg,(A^i).norm_map,← dist_eq_norm]
    exact d
  have b := local_reverse g a k i
  rw [about,add_sub_cancel_left,map_neg,(A^i).symm_apply_apply] at b
  exact b

theorem Best.antipode (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) : Best X x (opposite x y) t := by
  obtain ⟨i,j,c,oi,t1,l,p,q,m⟩ := b.axial_angle ht pack cover h a g f
  have n := no_return h.direct_ok h.2 a (order_not_allowed oi).ne
  have e : B^j ≠ 1 := by
    intro eq
    rw [eq] at q
    exact sub_ne_zero.mp (swing_ne (direct_power h.direct_ok i) (order_not_allowed oi) n) q.symm
  have o := power_five ((b.tip ht pack cover).2.2 B g) e
  have w := second_is_negative (direct_power h.direct_ok i) (order_not_allowed oi) n p
    (direct_power g.direct_ok j) (order_not_allowed o) (pow_point _ f j) t1 m q
  have d := b.pair.2.2.1
  have v := axial_plus g f (v:=(A^i) (y-x)) (local_power h.1 b.pair.2.1 d i).1 l j
  rw [w] at v
  have v' : x + -((A^(i+i)) (y-x)) ∈ X := by rw [pow_add];exact v
  apply b.again h (negate_to_origin h.1 d v') (opposite_dist x y)
  rw [opposite_sub,map_neg]
  exact fun k => a (neg_injective k)

end
end CrystalSites

/- FiveAxis -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma swing_parallel (h : direct A) (k : improperOrder A) (hu : u ≠ 0)
    (e : A u = u) (g : B u = u) (ov : ⟪v,u⟫ = 0) (nv : v ≠ 0)
    (hb : direct B) (kb : improperOrder B) (a : cosine A v = cosine B v) :
    A v = B v ∨ A v = B.symm v := by
  have n : A v ≠ v := fun f => k.two (sq_of_fixed hu (not_multiple _ _ ov nv) e f)
  have m : B v ≠ v := fun f => kb.two (sq_of_fixed hu (not_multiple _ _ ov nv) g f)
  have f := on_circle h k hu e ov nv n
  have z := on_circle hb kb hu g ov nv m
  rw [a,← z] at f
  have p := swing_ne hb kb m
  obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp (perp_span hu (not_multiple _ _ ov nv)
    (swing_axis _ _ g) (swing_self _ _) p (swing_axis _ _ e) (swing_self _ _))
  have j : ‖swing A v‖ = ‖swing B v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [swing_sq h k hu e ov nv,swing_sq hb kb hu g ov nv,a]
  rw [← r,norm_smul,Real.norm_eq_abs] at j
  have l := mul_right_cancel₀ (norm_ne_zero_iff.mpr p) (j.trans (one_mul _).symm)
  unfold swing at r
  rcases abs_choice c with a|a
  · rw [show c = 1 by linarith,one_smul] at r
    left
    apply (smul_right_injective E3 (by norm_num : (2:ℝ) ≠ 0))
    simp only [two_smul]
    calc A v + A v = (A v + A.symm v) + (A v-A.symm v) := by abel
         _ = _ := by rw [f,← r];abel
  rw [show c = -1 by linarith,neg_one_smul] at r
  right
  apply (smul_right_injective E3 (by norm_num : (2:ℝ) ≠ 0))
  simp only [two_smul]
  calc A v + A v = (A v + A.symm v) + (A v-A.symm v) := by abel
       _ = _ := by rw [f,← r];abel

lemma same_fifth_flat (h : direct A) (r : orderOf A = 5) (hu : u ≠ 0)
    (e : A u = u) (g : B u = u) (ov : ⟪v,u⟫ = 0) (nv : v ≠ 0)
    (hb : direct B) (o : orderOf B = 5) :
    ∃ i : ℕ, A v = (B^i) v := by
  have k := order_not_allowed r
  have kb := order_not_allowed o
  obtain ⟨i,d,t,b,z⟩ : ∃ i : ℕ, direct (B^i) ∧ improperOrder (B^i) ∧ orderOf (B^i) = 5 ∧
      cosine A v = cosine (B^i) v := by
    by_cases a : cosine A v = cosine B v
    · exact ⟨1,by rw [pow_one];exact ⟨hb,kb,o,a⟩⟩
    have f := on_circle hb kb hu g ov nv (fun c => kb.two (sq_of_fixed hu (not_multiple _ _ ov nv) g c))
    have s := power_five o kb.two
    refine ⟨2,direct_power hb 2,order_not_allowed s,s,?_⟩
    have p := turning hb kb o hu g ov nv
    have q := turning h k r hu e ov nv
    have rel : 4*(cosine A v + cosine B v)+2 = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr a)
      rw [zero_mul]
      linarith only [p,q]
    have q : cosine (B^2) v = cheb (cosine B v) 2 :=
      mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
        ((cosine_eq _ nv).trans (chord_inner f nv 2))
    rw [q]
    norm_num [cheb]
    linarith only [p,rel]
  rcases swing_parallel h k hu e (pow_point _ g i) ov nv d t z with j|j
  · exact ⟨i,j⟩
  exact ⟨i*4,by rw [pow_mul,← inverse_four b,j]⟩

lemma same_fifth (h : direct A) (r : orderOf A = 5) (hu : u ≠ 0)
    (e : A u = u) (g : B u = u) (hb : direct B) (o : orderOf B = 5)
    (j : ℕ) (v : E3) : ∃ i : ℕ, (A^j) v = (B^i) v := by
  by_cases n : (A^j) v = v
  · exact ⟨0,n⟩
  have ne : A^j ≠ 1 := fun c => n (by rw [c];rfl)
  let b := ‖u‖⁻¹ • u
  have p : ‖b‖ = 1 := norm_smul_inv_norm hu
  have k : (A^j) b = b := by unfold b;rw [map_smul,pow_point A e j]
  have l : B b = b := by unfold b;rw [map_smul,g]
  have t : flat b v ≠ 0 := by
    intro f
    have a := flat_diff _ k v
    rw [f,map_zero,sub_self] at a
    exact n (sub_eq_zero.mp a.symm)
  obtain ⟨i,z⟩ := same_fifth_flat (direct_power h j) (power_five r ne) (unit_ne p)
    k l (flat_orth p v) t hb o
  refine ⟨i,sub_left_inj.mp (show (A^j) v-v = (B^i) v-v from ?_)⟩
  rw [← flat_diff _ k v,z,flat_diff _ (pow_point _ l i)]

end
end CrystalSites

/- Shell -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

/-- A regular icosahedron centered at x, in pole-and-latitude coordinates.
The two poles are x ± u. The other ten vertices are x ± (B^i) v. -/
structure Icosahedron (X : Set E3) (x u v : E3) (B : Rot) : Prop where
  proper : direct B
  order : orderOf B = 5
  axis : B u = u
  radius : ‖v‖ = ‖u‖
  angle : goldenAngle u v
  poles : x+u ∈ X ∧ x+ -u ∈ X
  rings : ∀ i : ℕ, x+(B^i) v ∈ X ∧ x+ -((B^i) v) ∈ X

def twoWay (X : Set E3) (x y : E3) (t : ℝ) := Best X x y t ∧ edgePair X y x

lemma axial_negative (h : hostile X (opposite x y) A) (o : orderOf A = 5)
    (g : hostile X y B) (k : orderOf B = 5) (nv : y-x ≠ 0)
    (f : A (y-x) = y-x) (e : B (y-x) = y-x)
    (p : x+ -v ∈ X) (q : ‖v-(y-x)‖ ≤ 2) (i : ℕ) :
    x+ -((B^i) v) ∈ X := by
  obtain ⟨j,l⟩ := same_fifth g.direct_ok k nv e f h.direct_ok o i v
  have m : A (opposite x y-x) = opposite x y-x := by rw [opposite_sub,map_neg,f]
  have n : ‖-v-(opposite x y-x)‖ ≤ 2 := by
    rw [opposite_sub,show -v - -(y-x) = -(v-(y-x)) by abel,norm_neg]
    exact q
  have t := axial_plus h m p n j
  rwa [l,← map_neg]

lemma Best.axial_shell (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) (ne : ¬ edgePair X (opposite x y) x) :
    ∃ v : E3, Icosahedron X x (y-x) v B := by
  have m := b.antipode ht pack cover h a g f
  have s := m.tip ht pack cover
  obtain ⟨C,p⟩ := s.2.1
  have e : C (y-x) = y-x := by
    by_contra n
    apply ne
    refine ⟨m.pair.2.1,b.pair.1,?_,C,p,?_⟩
    · rw [dist_comm]
      exact m.pair.2.2.1
    rw [← neg_sub (opposite x y),opposite_sub,neg_neg]
    exact n
  have en := b.axial_angle ht pack cover h a g f
  obtain ⟨i,_,_,_,_,l,_,_,q⟩ := en
  have o := (b.tip ht pack cover).2.2 B g
  have r := local_power h.1 b.pair.2.1 b.pair.2.2.1 i
  have n := (local_power h.1 m.pair.2.1 m.pair.2.2.1 i).1
  rw [about,opposite_sub,map_neg] at n
  refine ⟨(A^i) (y-x),g.direct_ok,o,f,(A^i).norm_map _,q,
    ⟨by rw [add_sub_cancel];exact b.pair.2.1,m.pair.2.1⟩,fun j => ?_⟩
  exact ⟨axial_plus g f r.1 l j,axial_negative p (s.2.2 C p) g o
    (sub_ne_zero.mpr (dist_pos.mp b.pair.pos)) e f n l j⟩

/-- The obstruction reduces further to mutual motions or an icosahedral shell. -/
theorem Best.alternatives (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1) :
    twoWay X x y t ∨ twoWay X x (opposite x y) t ∨
    ∃ (v : E3) (B : Rot), Icosahedron X x (y-x) v B := by
  obtain ⟨A,h,a⟩ := b.pair.2.2.2
  obtain ⟨B,g⟩ := (b.tip ht pack cover).2.1
  by_cases n : B (x-y) = x-y
  · have f : B (y-x) = y-x := by rw [← neg_sub x y,map_neg,n]
    by_cases ne : edgePair X (opposite x y) x
    · exact Or.inr (Or.inl ⟨b.antipode ht pack cover h a g f,ne⟩)
    obtain ⟨v,t⟩ := b.axial_shell ht pack cover h a g f ne
    exact Or.inr (Or.inr ⟨v,B,t⟩)
  exact Or.inl ⟨b,b.pair.2.1,b.pair.1,(dist_comm _ _).trans_le b.pair.2.2.1,B,g,n⟩

theorem shell_or_pair (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (ht : 10 ≤ t) (a : E3) (absent : ¬ (kernel X 1 ∩ Metric.closedBall a (2*t+3)).Nonempty) :
    ∃ x y, dist x a ≤ 2*t+1 ∧ Best X x y t ∧ pentagonal X x ∧ pentagonal X y ∧
      (edgePair X y x ∨ ∃ (v : E3) (B : Rot), Icosahedron X x (y-x) v B) := by
  obtain ⟨x,y,b,l⟩ := good_source pack cover ht absent
  rcases b.alternatives ht pack cover with h|h|h
  · exact ⟨x,y,l,b,b.center ht,b.tip ht pack cover,Or.inl h.2⟩
  · exact ⟨x,_,l,h.1,b.center ht,h.1.tip ht pack cover,Or.inl h.2⟩
  exact ⟨x,y,l,b,b.center ht,b.tip ht pack cover,Or.inr h⟩

end
end CrystalSites

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- Source: N. Dolbilin, Local Groups in Delone Sets, arXiv 2011.00558.
-- The scaling lemmas are adapted from the first reduction in this repository.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373964
-- The exterior visibility issue was also raised in project desk note 3277770.

/-!
# First contact with the crystalline kernel

A marked pair consists of a site and a neighbor moved by an exceptional
rotation of its local cluster. Minimize a distance with a large penalty
on the length of the marked pair. In a proposed hole of radius
(2 * 10^9 + 30) R this gives a sharp local inequality at a bad site.

The first three questions concern the initial shell. A mutual pair
should have a unit chord, a unit chord should propagate to a shell,
and in the absence of any mutual pair of the same length from the
chosen site one should also obtain a shell.

The reduction proves the subsequent passage from this shell to a
finite configuration. Move the face probes simultaneously and take
the first contact away from the six vertex lines. The two radial
roots bound every site outside these lines. The inner contacts force a
new shell whose exceptional axes are radial, even if there are sites
at smaller positive radii. The last question is a finite obstruction
after scaling the distance of the probes from the center to one.

Companion geometric arguments and a proposed interval calculation are
in the crystalline-kernel directory of the public research notes at
https://github.com/bigdog69-lab/open-math-agents/tree/786ac57b2fc1ca53b83bb91d9eeeb345d2a82256/research/chemistry/crystalline-kernel
The four hypotheses below remain separate Lean proof obligations.
-/

namespace OMA.R_delone_set_crystalline_kernel_conjecture_R3

open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace

/-- In the two-way case an order-five turn at x takes y through
a chord exactly as long as the marked edge. -/
def H1 : Prop :=
  ∀ (X : Set E3) (r : ℝ), IsPackingRadius X r → IsCoveringRadius X 1 →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∀ x y, mark x y → (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) →
    (∀ u v, mark u v → 10^9*dist y x ≤ dist u x + 10^9*dist v u) →
    mark y x → ∃ A ∈ localRotations X 1 x, orderOf A = 5 ∧ dist (about x A y) y = dist y x

/-- A two-way pair with the unit chord forces a regular shell.
The six vertex lines have an initial gap to the other sites.
A point on a line at a radius at most 5/3 propagates at that radius. -/
def H2 : Prop :=
  ∀ (X : Set E3) (r : ℝ), IsPackingRadius X r → IsCoveringRadius X 1 →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∀ x y, mark x y → (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) →
    (∀ u v, mark u v → 10^9*dist y x ≤ dist u x + 10^9*dist v u) →
    mark y x → (∃ A ∈ localRotations X 1 x, orderOf A = 5 ∧ dist (about x A y) y = dist y x) →
    ∃ (o : E3) (V : Set E3) (s k a : ℝ),
      0 < k ∧ 5*k^2 = 1 ∧ 0 < a ∧ 3*a^2 = 1+2*k ∧
      V.Finite ∧ V.ncard = 12 ∧ (∀ v ∈ V, -v ∈ V) ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) ∧
      dist o x ≤ 2 ∧ 0 < s ∧ (∀ v ∈ V, o+s • v ∈ X) ∧
      (∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o) ∧
      (∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) → ∀ v ∈ V, o+b • v ∈ X)

/-- If no equally distant marked tip at x gives a two-way pair,
obtain a regular shell with the same geometric properties. -/
def H3 : Prop :=
  ∀ (X : Set E3) (r : ℝ), IsPackingRadius X r → IsCoveringRadius X 1 →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∀ x y, mark x y → (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) →
    (∀ u v, mark u v → 10^9*dist y x ≤ dist u x + 10^9*dist v u) →
    (∀ z, dist z x = dist y x → mark x z → ¬ mark z x) →
    ∃ (o : E3) (V : Set E3) (s k a : ℝ),
      0 < k ∧ 5*k^2 = 1 ∧ 0 < a ∧ 3*a^2 = 1+2*k ∧
      V.Finite ∧ V.ncard = 12 ∧ (∀ v ∈ V, -v ∈ V) ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) ∧
      dist o x ≤ 2 ∧ 0 < s ∧ (∀ v ∈ V, o+s • v ∈ X) ∧
      (∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o) ∧
      (∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) → ∀ v ∈ V, o+b • v ∈ X)

/-- Finite obstruction at a first contact. Here the center is the origin
and the probes are at unit distance. No covering, packing, or global
symmetry is assumed. Only points at distance at most 2h need to move.
A noncentral contact is preferred if one is available. -/
def H4 : Prop :=
  ∀ (V : Set E3) (k a : ℝ), 0 < k → 5*k^2 = 1 → 0 < a → 3*a^2 = 1+2*k →
    V.Finite → V.ncard = 12 → (∀ v ∈ V, -v ∈ V) → (∀ v ∈ V, ‖v‖ = 1) →
    (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) →
  let F : Set E3 := {u | ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)}
  let line (y : E3) := ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = b • v
  ∀ (p h : ℝ), 0 < p → 0 ≤ h → h < 1 → h^2 = p^2+1-2*p*a →
  ∀ z : E3, ¬ line z → p < ‖z‖ → 2*a-p < ‖z‖ →
    (∀ u ∈ F, h ≤ dist z u) → (∃ u ∈ F, dist z u = h) →
  ∀ S : Set E3, S.Finite → z ∈ S → (∀ y ∈ S, ‖y‖ = ‖z‖) →
    (∀ v ∈ V, ∃ B : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det B.toLinearMap = 1 ∧
      B v = v ∧ orderOf B = 5 ∧
      (∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V) ∧
      (∀ y ∈ S, dist y (p • v) ≤ 2*h → ∀ j : ℕ, (B^j) y ∈ S)) →
  ∀ A : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det A.toLinearMap = 1 → 0 < orderOf A →
    orderOf A ∉ ({1,2,3,4,6} : Set ℕ) →
    (∀ y : E3, y ∈ S ∨ (∃ v ∈ V, y = p • v) → dist y z ≤ 2*h →
      ∀ j : ℕ,
        let w := about z (A^j) y
        (∀ u ∈ F, h ≤ dist w u) ∧
        (¬ line w → p < ‖w‖ ∧ 2*a-p < ‖w‖ ∧
          (‖z‖ = 1+h → ∀ u ∈ F, dist w u = h → ‖w‖ = 1+h))) → False

section

/-- The set of times at which a witness in the indicated class attains
the minimum of a finite family of continuous functions is closed. -/
lemma closed_wins {ι : Type} {S : Set ι} (fs : S.Finite)
    (f : ι → ℝ → ℝ) (cf : ∀ i ∈ S, Continuous (f i)) (P : ι → Prop) :
    IsClosed {t : ℝ | ∃ i ∈ S, P i ∧ ∀ j ∈ S, f i t ≤ f j t} := by
  have h :
      {t : ℝ | ∃ i ∈ S, P i ∧ ∀ j ∈ S, f i t ≤ f j t} =
      ⋃ i ∈ {i ∈ S | P i}, ⋂ j ∈ S, {t : ℝ | f i t ≤ f j t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun ⟨i,hi,hp,h⟩ => ⟨i,⟨hi,hp⟩,h⟩,fun ⟨i,⟨hi,hp⟩,h⟩ => ⟨i,hi,hp,h⟩⟩
  rw [h]
  apply (fs.subset (fun _ h => h.1)).isClosed_biUnion
  intro i hi
  exact isClosed_iInter fun j => isClosed_iInter fun hj => isClosed_le (cf i hi.1) (cf j hj)

/-- The first parameter at which any witness outside P minimizes. Ties
are essential. All earlier witnesses are in P, and one survives at q. -/
lemma first_tie {ι : Type} {S : Set ι} (fs : S.Finite) (ns : S.Nonempty)
    (f : ι → ℝ → ℝ) (cf : ∀ i ∈ S, Continuous (f i)) (P : ι → Prop)
    (start : ∀ i ∈ S, (∀ j ∈ S, f i 0 ≤ f j 0) → P i)
    (finish : ∀ i ∈ S, (∀ j ∈ S, f i 2 ≤ f j 2) → ¬ P i) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 2 ∧
      (∃ i ∈ S, ¬ P i ∧ ∀ j ∈ S, f i q ≤ f j q) ∧
      (∃ i ∈ S, P i ∧ ∀ j ∈ S, f i q ≤ f j q) ∧
      ∀ t : ℝ, 0 ≤ t → t < q → ∀ i ∈ S, (∀ j ∈ S, f i t ≤ f j t) → P i := by
  let W (Q : ι → Prop) := {t : ℝ | ∃ i ∈ S, Q i ∧ ∀ j ∈ S, f i t ≤ f j t}
  let T := Set.Icc (0:ℝ) 2 ∩ W (fun i => ¬ P i)
  have ht : IsCompact T :=
    isCompact_Icc.inter_right (closed_wins fs f cf (fun i => ¬ P i))
  have ne : T.Nonempty := by
    obtain ⟨i,hi,mi⟩ := Set.exists_min_image S (fun j => f j 2) fs ns
    exact ⟨2,⟨by norm_num,le_rfl⟩,i,hi,finish i hi mi,mi⟩
  obtain ⟨q,⟨⟨hq,h2⟩,hwin⟩,least⟩ := ht.exists_isLeast ne
  have pos : 0 < q := by
    rcases hq.eq_or_lt with h|h
    · obtain ⟨i,hi,hn,mi⟩ := hwin
      subst q
      exact (hn (start i hi mi)).elim
    exact h
  have before (t : ℝ) (a : 0 ≤ t) (b : t < q) (i : ι) (hi : i ∈ S)
      (mi : ∀ j ∈ S, f i t ≤ f j t) : P i := by
    by_contra h
    exact b.not_ge (least (show t ∈ T from ⟨⟨a,b.le.trans h2⟩,i,hi,h,mi⟩))
  have early : Set.Ico (0:ℝ) q ⊆ W P := by
    intro t h
    obtain ⟨i,hi,mi⟩ := Set.exists_min_image S (fun j => f j t) fs ns
    exact ⟨i,hi,before t h.1 h.2 i hi mi,mi⟩
  have last := closure_minimal early (closed_wins fs f cf P)
  rw [closure_Ico pos.ne] at last
  exact ⟨q,pos,h2,hwin,last ⟨pos.le,le_rfl⟩,before⟩

end

section

variable {X V F : Set E3} {r : ℝ} {o : E3}

lemma finite_part (pack : IsPackingRadius X r) (u : E3) (R : ℝ) :
    (X ∩ Metric.closedBall u R).Finite := by
  obtain ⟨t,_,ft,b⟩ := finite_cover_balls_of_compact (isCompact_closedBall u R) pack.1
  have h : (⋃ w ∈ t, X ∩ Metric.ball w r).Finite := ft.biUnion (fun w _ => (pack.2 w).finite)
  refine h.subset ?_
  rintro y ⟨p,q⟩
  obtain ⟨w,u0,e⟩ := Set.mem_iUnion₂.mp (b q)
  exact Set.mem_iUnion₂.mpr ⟨w,u0,p,e⟩

lemma probe_norm {u : E3} (o : E3) (nu : ‖u‖ = 1) {q : ℝ} (pq : 0 ≤ q) :
    dist (o+q • u) o = q := by
  rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg pq,nu,mul_one]

/-- Only the finite patch at radius three is needed to compare all
winners for parameters in [0,2], even for an infinite Delone set. -/
lemma probe_tie (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (o : E3) (ff : F.Finite) (nf : F.Nonempty) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (P : E3 → Prop)
    (start : ∀ z ∈ X, (∀ y ∈ X, dist z o ≤ dist y o) → P z)
    (finish : ∀ z ∈ X, ∀ u ∈ F, dist z (o+(2:ℝ) • u) ≤ 1 → ¬ P z) :
    ∃ q h : ℝ, 0 < q ∧ q ≤ 2 ∧ 0 ≤ h ∧ h ≤ 1 ∧
      (∀ y ∈ X, ∀ u ∈ F, h ≤ dist y (o+q • u)) ∧
      (∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h) ∧
      (∃ z ∈ X, ∃ u ∈ F, P z ∧ dist z (o+q • u) = h) ∧
      ∀ t : ℝ, 0 ≤ t → t < q →
        ∃ x ∈ X, ∃ u ∈ F, P x ∧ ∀ y ∈ X, ∀ w ∈ F, dist x (o+t • u) ≤ dist y (o+t • w) := by
  let S := (X ∩ Metric.closedBall o 3) ×ˢ F
  let f (i : E3 × E3) (t : ℝ) := dist i.1 (o+t • i.2)
  have fs : S.Finite := (finite_part pack o 3).prod ff
  obtain ⟨v,hv⟩ := nf
  obtain ⟨a,ha,da⟩ := cover o
  rw [Metric.mem_closedBall] at da
  have ne : S.Nonempty := ⟨(a,v),⟨ha,Metric.mem_closedBall.mpr (show dist a o ≤ 3 by linarith)⟩,hv⟩
  have cf (i : E3 × E3) (_ : i ∈ S) : Continuous (f i) :=
    continuous_const.dist (continuous_const.add (continuous_id.smul continuous_const))
  have bound (q : ℝ) (pq : 0 ≤ q) (eq : q ≤ 2) (i : E3 × E3)
      (mi : ∀ j ∈ S, f i q ≤ f j q) :
      f i q ≤ 1 ∧ ∀ y ∈ X, ∀ u ∈ F, f i q ≤ dist y (o+q • u) := by
    obtain ⟨x,hx,dx⟩ := cover (o+q • v)
    rw [Metric.mem_closedBall] at dx
    have small : dist x o ≤ 3 := by
      linarith only [dist_triangle x (o+q • v) o,probe_norm o (unitF v hv) pq,eq,dx]
    have one := (mi (x,v) ⟨⟨hx,Metric.mem_closedBall.mpr small⟩,hv⟩).trans dx
    refine ⟨one,?_⟩
    intro y hy u hu
    by_cases h : dist y o ≤ 3
    · exact mi (y,u) ⟨⟨hy,Metric.mem_closedBall.mpr h⟩,hu⟩
    linarith only [h,one,eq,dist_triangle y (o+q • u) o,probe_norm o (unitF u hu) pq]
  have left (i : E3 × E3) (hi : i ∈ S) (mi : ∀ j ∈ S, f i 0 ≤ f j 0) : P i.1 := by
    apply start i.1 hi.1.1
    intro y hy
    simpa only [f,zero_smul,add_zero] using
      (bound 0 le_rfl (by norm_num) i mi).2 y hy v hv
  have right (i : E3 × E3) (hi : i ∈ S) (mi : ∀ j ∈ S, f i 2 ≤ f j 2) : ¬ P i.1 :=
    finish i.1 hi.1.1 i.2 hi.2 (bound 2 (by norm_num) le_rfl i mi).1
  obtain ⟨q,pos,two,⟨i,hi,pi,mi⟩,⟨j,hj,pj,mj⟩,prior⟩ :=
    first_tie fs ne f cf (fun i => P i.1) left right
  obtain ⟨one,all⟩ := bound q pos.le two i mi
  refine ⟨q,f i q,pos,two,dist_nonneg,one,all,⟨i.1,hi.1.1,i.2,hi.2,pi,rfl⟩,
    ⟨j.1,hj.1.1,j.2,hj.2,pj,le_antisymm (mj i hi) (mi j hj)⟩,?_⟩
  intro t a b
  obtain ⟨k,hk,mk⟩ := Set.exists_min_image S (fun i => f i t) fs ne
  exact ⟨k.1,hk.1.1,k.2,hk.2,prior t a b k hk mk,(bound t a (b.le.trans two) k mk).2⟩

end

section

variable {X V F : Set E3} {o v u z : E3} {p q h a s r : ℝ}

lemma point_formula (o z : E3) (nu : ‖u‖ = 1) (q : ℝ) :
    dist z (o + q • u)^2 =
      dist z o ^ 2 + q^2 - 2*q*⟪z-o,u⟫ := by
  rw [dist_eq_norm,dist_eq_norm,← sub_sub,norm_sub_sq_real,inner_smul_right,
    norm_smul,nu,mul_one,Real.norm_eq_abs,sq_abs]
  ring

lemma radial_formula (o : E3) (nv : ‖v‖ = 1) (nu : ‖u‖ = 1) (p q : ℝ) :
    dist (o + p • v) (o + q • u)^2 =
      p^2 + q^2 - 2*q*p*⟪v,u⟫ := by
  rw [point_formula _ _ nu,dist_comm,dist_self_add_right,norm_smul,nv,
    mul_one,Real.norm_eq_abs,sq_abs,add_sub_cancel_left,real_inner_smul_left]
  ring

lemma radial_bound (o : E3) (nv : ‖v‖ = 1) (nu : ‖u‖ = 1) (pp : 0 ≤ p)
    (pq : 0 ≤ q) (angle : ⟪v,u⟫ ≤ a) :
    p^2+q^2-2*q*p*a ≤ dist (o+p • v) (o+q • u)^2 := by
  rw [radial_formula _ nv nu]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left angle (by positivity)) _

lemma closer_than_line (o z : E3) (nu : ‖u‖ = 1) (pq : 0 < q)
    (near : a*dist z o < ⟪z-o,u⟫) :
    dist z (o+q • u)^2 < dist z o ^ 2+q^2-2*q*dist z o*a := by
  rw [point_formula _ _ nu]
  linarith only [mul_lt_mul_of_pos_left near (show 0 < 2*q by positivity)]

lemma ray_cost_floor (p : ℝ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (_lo : 0 < a) (hi : a ≤ 4/5) :
    9/25*q^2 ≤ p^2+q^2-2*q*p*a := by
  nlinarith only [sq_nonneg (p-4/5*q), mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2*q*p by positivity)]

lemma ray_cost_bound (pp : 0 ≤ p) (pq : 0 ≤ q) (lo : 0 < a) (hi : a ≤ 4/5)
    (e : h^2 = p^2+q^2-2*q*p*a) (ph : 0 ≤ h) (h1 : h ≤ 1) :
    p ≤ 5/3 ∧ q ≤ 5/3 := by
  constructor
  · nlinarith only [ray_cost_floor q pq pp lo hi,e,h1,ph]
  · nlinarith only [ray_cost_floor p pp pq lo hi,e,h1,ph]

lemma strict_shell (sa : 0 < a) (hi : a ≤ 4/5) (ps : 0 < s)
    (pq : 0 ≤ q) (hs : h^2 ≤ s^2+q^2-2*q*s*a) (away : s < a*(h+q)) : h < q := by
  by_contra! bad
  have f := mul_neg_of_neg_of_pos (sub_neg.mpr away)
    (show 0 < s+a*(h-q) by nlinarith only [ps,mul_nonneg sa.le (sub_nonneg.mpr bad)])
  have g := mul_nonneg (show 0 ≤ 1-a^2 by nlinarith only [hi,sa])
    (show 0 ≤ h^2-q^2 by nlinarith only [bad,pq])
  linarith only [f,g,hs]

lemma above_roots (big : a*q < r)
    (diff : p^2+q^2-2*q*p*a < r^2+q^2-2*q*r*a) :
    p < r ∧ 2*a*q-p < r := by
  constructor
  · by_contra! le
    have prod := mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ p+r-2*a*q by linarith)
    linarith only [diff,prod]
  by_contra! le
  have prod := mul_nonneg (show 0 ≤ r-p by linarith)
    (show 0 ≤ 2*a*q-p-r by linarith)
  linarith only [diff,prod]

end

section

variable {t d k b c : ℝ}

/-- If a strict interior image lies on a vertex ray, its radius must
be in a short interval. -/
lemma small_root (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (tp : 0 ≤ t) (tl : t < 1)
    (dot : c = 1 ∨ c = -1 ∨ c = k ∨ c = -k)
    (e : t^2 + 1 - 2*t*c = 2 - 2*k) :
    1/20 < t ∧ t ≤ 1-2*k := by
  have lo : -1 ≤ c := by rcases dot with a|a|a|a <;> linarith
  have hi : c ≤ -k ∨ k ≤ c := by
    rcases dot with a|a|a|a <;> [right;left;right;left] <;> linarith
  constructor
  · by_contra! bad
    nlinarith only [k1,e,mul_le_mul_of_nonneg_left lo tp,
      mul_self_le_mul_self tp bad,bad]
  rcases hi with a|a
  · by_contra! bad
    have g := mul_pos (sub_pos.mpr bad) (add_pos_of_nonneg_of_pos tp zero_lt_one)
    linarith only [e,g,mul_le_mul_of_nonneg_left a tp]
  have g := mul_pos (sub_pos.mpr tl) (show 0 < t+1-2*k by linarith)
  linarith only [e,g,mul_le_mul_of_nonneg_left a tp]

/-- A second image cannot be on any ray. The two numerical margins
are 0.78 for radius and 0.95 for distance to the pivot. -/
lemma no_second (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (tp : 1/20 < t) (tl : t ≤ 1-2*k)
    (lb : 78/100 ≤ b) (ub : b ≤ 1)
    (dot : c = 1 ∨ c = -1 ∨ c = k ∨ c = -k)
    (e : b^2 + 1 - 2*b*c = (1-t)^2) : False := by
  rcases dot with rfl|c1
  · have f := mul_pos (show 0 < b-t by linarith) (show 0 < 2-b-t by linarith)
    linarith only [e,f]
  have g : c ≤ 448/1000 := by rcases c1 with h|h|h <;> linarith
  have f := mul_nonneg (sub_nonneg.mpr lb) (show 0 ≤ b+78/100-2*(448/1000) by linarith)
  have l := mul_le_mul_of_nonneg_left g (show 0 ≤ b by linarith)
  have m := mul_pos (show 0 < t-1/20 by linarith) (show 0 < 2-t-1/20 by linarith)
  linarith only [e,f,l,m]

end

section

variable {V Y : Set E3} {v w y : E3} {A : E3 ≃ₗᵢ[ℝ] E3} {k t : ℝ}

lemma image_dist (v w : E3) (A : E3 ≃ₗᵢ[ℝ] E3) :
    dist (v+A (w-v)) v = dist w v := by
  rw [dist_eq_norm,add_sub_cancel_left,A.norm_map,dist_eq_norm]

lemma image_norm (nv : ‖v‖ = 1) (nw : ‖w‖ = 1)
    (A : E3 ≃ₗᵢ[ℝ] E3) :
    ‖v + A (w-v)‖^2 = 1 + 2 * ⟪A.symm v - v,w-v⟫ := by
  have e : ⟪v,A (w-v)⟫ = ⟪A.symm v,w-v⟫ := by
    rw [A.symm.inner_map_eq_flip]
    rfl
  rw [norm_add_sq_real,e,A.norm_map,inner_sub_left,inner_sub_right v,
    norm_sub_sq_real,real_inner_self_eq_norm_sq,nv,nw,real_inner_comm w v]
  ring

lemma carrier_distance (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (t : ℝ) :
    dist (t • w) v ^ 2 = t^2+1-2*t*⟪v,w⟫ := by
  rw [dist_comm,dist_eq_norm,norm_sub_sq_real,norm_smul,nv,nw,
    mul_one,Real.norm_eq_abs,sq_abs,inner_smul_right]
  ring

lemma radial_repeat (nv : ‖v‖ = 1) (vw : ⟪v,w⟫ = k) (nw : ‖w‖ = 1)
    (k0 : 447/1000 ≤ k)
    (small : ‖v + A (w-v)‖ = t) (tp : 1/20 < t) (tl : t ≤ 1-2*k) :
    78/100 ≤ ‖v+A (t • v-v)‖ ∧ ‖v+A (t • v-v)‖ ≤ 1 := by
  let y := v + A (w-v)
  have yy : ‖y‖ = t := small
  have n2 := norm_sub_le y (v-A v)
  rw [show y-(v-A v) = A w by unfold y; rw [map_sub]; abel,yy,A.norm_map,nw] at n2
  have ex : v+A (t • v-v) = v-A v + t • A v := by rw [map_sub,map_smul]; abel
  have t0 : 0 < t := by linarith
  have t1 : t ≤ 1 := by linarith
  constructor
  · have f := norm_sub_le (v+A (t • v-v)) (t • A v)
    rw [ex,add_sub_cancel_right,norm_smul,A.norm_map,nv,mul_one,
      Real.norm_of_nonneg t0.le] at f
    rw [ex]
    linarith only [k0,tl,n2,f]
  have c : 1-k-t ≤ ⟪v,A v⟫ := by
    have g := real_inner_le_norm (-A v) y
    rw [norm_neg,A.norm_map,nv,yy,inner_neg_left] at g
    unfold y at g
    rw [inner_add_right, A.inner_map_map,inner_sub_right,real_inner_self_eq_norm_sq,
      nv,vw,real_inner_comm] at g
    linarith
  have g := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr t1)
  have ed : v + A (t • v-v) = v-(1-t) • A v := by
    rw [map_sub,map_smul,sub_smul,one_smul]
    abel
  rw [ed]
  have m : ‖v-(1-t) • A v‖^2 ≤ 1 := by
    rw [norm_sub_sq_real,norm_smul,A.norm_map,nv,mul_one,Real.norm_eq_abs,sq_abs,
      inner_smul_right]
    linarith only [g,mul_le_mul_of_nonneg_right tl (sub_nonneg.mpr t1)]
  nlinarith only [m,sq_nonneg (‖v-(1-t) • A v‖-1)]

end

section

variable {V Y : Set E3} {v w y : E3} {A : E3 ≃ₗᵢ[ℝ] E3} {k t : ℝ}

lemma expressed_on_ray (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (rays : ∀ z ∈ Y, ‖z‖ ≤ 1 → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = b • v)
    (hy : y ∈ Y) (ly : ‖y‖ ≤ 1) :
    ∃ v ∈ V, y = ‖y‖ • v := by
  obtain ⟨v,hv,b,pb,rfl⟩ := rays y hy ly
  exact ⟨v,hv,by rw [norm_smul,unitV _ hv,mul_one,Real.norm_of_nonneg pb]⟩

set_option maxHeartbeats 600000 in
/-- A local move about v cannot send an adjacent w strictly inside
the unit shell if all interior sites lie on full vertex shells. -/
lemma neighbor_stays_out (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (rays : ∀ z ∈ Y, ‖z‖ ≤ 1 → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = b • v)
    (full : ∀ z ∈ Y, 0 < ‖z‖ → ‖z‖ ≤ 1 → ∀ v ∈ V, ‖z‖ • v ∈ Y)
    (seen : ∀ u ∈ Y, dist u v ≤ 6/5 → v+A (u-v) ∈ Y)
    (hv : v ∈ V) (hw : w ∈ V) (hy : w ∈ Y) (vw : ⟪v,w⟫ = k) :
    1 ≤ ‖v+A (w-v)‖ := by
  by_contra! inside
  have nv := unitV _ hv
  have nw := unitV _ hw
  let y := v+A (w-v)
  have d : dist w v ^ 2 = 2-2*k := by
    rw [dist_comm,dist_eq_norm,norm_sub_sq_real,nv,nw,vw]; ring
  have sy : y ∈ Y := seen _ hy (by nlinarith only [d,k0,sq_nonneg (dist w v-6/5)])
  obtain ⟨u,hu,eq⟩ := expressed_on_ray unitV rays sy inside.le
  have distY : ‖y‖^2+1-2*‖y‖*⟪v,u⟫ = 2-2*k := by
    rw [← carrier_distance nv (unitV _ hu),← eq]
    exact (congrArg (fun t : ℝ => t^2) (image_dist v w A)).trans d
  obtain ⟨tp,tl⟩ := small_root k0 k1 (norm_nonneg _) inside (angles v hv u hu) distY
  have tpos : 0 < ‖y‖ := by linarith only [tp]
  have m : dist (‖y‖ • v) v = 1-‖y‖ := by
    rw [dist_comm,dist_eq_norm]
    rw [show v-‖y‖ • v = (1-‖y‖) • v by rw [sub_smul,one_smul],
      norm_smul,nv,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr (show ‖y‖ ≤ 1 from inside.le))]
  let z := v+A (‖y‖ • v-v)
  have hz : z ∈ Y := seen _ (full y sy tpos inside.le v hv) (by rw [m]; linarith only [tp])
  obtain ⟨lb,ub⟩ := radial_repeat nv vw nw k0 (show ‖v+A (w-v)‖ = ‖y‖ from rfl) tp tl
  obtain ⟨b,hb,e⟩ := expressed_on_ray unitV rays hz ub
  have dZ : ‖z‖^2+1-2*‖z‖*⟪v,b⟫ = (1-‖y‖)^2 := by
    rw [← carrier_distance nv (unitV _ hb),← e]
    exact congrArg (fun t : ℝ => t^2) ((image_dist v (‖y‖ • v) A).trans m)
  exact no_second k0 k1 tp tl lb ub (angles v hv b hb) dZ

end

section

open Submodule

variable {A : E3 ≃ₗᵢ[ℝ] E3} {u v w z : E3}

lemma adjoint_det (f : E3 →ₗ[ℝ] E3) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]

lemma has_axis (h : LinearMap.det A.toLinearMap = 1) : ∃ v : E3, v ≠ 0 ∧ A v = v := by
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
  rw [hneg,LinearMap.det_comp,adjoint_det,h,one_mul] at e
  have k : LinearMap.det d = 0 := by linarith
  obtain ⟨u,j,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp k)
  exact ⟨u,n,sub_eq_zero.mp (show A u-u = 0 from j)⟩

lemma preserves_ortho (A : E3 ≃ₗᵢ[ℝ] E3) {u v : E3} (e : A u = u) (z : ⟪v,u⟫ = 0) :
    ⟪A v,u⟫ = 0 := by
  rw [← e,A.inner_map_map,z]

lemma shift_ortho (A : E3 ≃ₗᵢ[ℝ] E3) {u : E3} (e : A u = u) (v : E3) :
    ⟪A v-v,u⟫ = 0 := by
  rw [inner_sub_left,← e,A.inner_map_map,e,sub_self]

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

lemma bad_four (h : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) : A^4 ≠ 1 := by
  intro e
  apply h
  have d := orderOf_dvd_of_pow_eq_one e
  have s := Nat.le_of_dvd (by decide : 0 < 4) d
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  have hp := Nat.pos_of_dvd_of_pos d (by decide)
  omega

lemma pow_point (A : E3 ≃ₗᵢ[ℝ] E3) (t : A v = v) (k : ℕ) : (A^k) v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    change (A^k) (A v) = v
    rw [t,ih]

lemma move_twice (h : LinearMap.det A.toLinearMap = 1) (k : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (e : A v ≠ v) : A (A v) ≠ v := by
  obtain ⟨u,n,u0⟩ := has_axis h
  have a : v ∉ ℝ ∙ u := by
    intro t
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp t
    exact e (by rw [map_smul,u0])
  intro q
  have z := sq_of_fixed n a (pow_point A u0 2) q
  rw [← pow_mul] at z
  exact bad_four k z

lemma swing_ne (h : LinearMap.det A.toLinearMap = 1) (k : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (e : A v ≠ v) : (A v - A.symm v) ≠ 0 := by
  intro z
  have eq := sub_eq_zero.mp z
  exact move_twice h k e (by rw [eq,A.apply_symm_apply])

lemma backward_fixed (A : E3 ≃ₗᵢ[ℝ] E3) (e : A u = u) : A.symm u = u := by
  exact A.symm_apply_eq.mpr e.symm

lemma swing_axis (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) (e : A u = u) : ⟪(A v - A.symm v),u⟫ = 0 := by
  have f := shift_ortho A e v
  have g := shift_ortho A.symm (backward_fixed A e) v
  rw [inner_sub_left] at f g
  rw [inner_sub_left]
  linarith

lemma swing_self (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : ⟪(A v - A.symm v),v⟫ = 0 := by
  rw [inner_sub_left,A.inner_map_eq_flip,real_inner_comm v,sub_self]

lemma fixes_swing (A : E3 ≃ₗᵢ[ℝ] E3) {k : ℕ} (e : (A^k) v = v) : (A^k) ((A v - A.symm v)) = (A v - A.symm v) := by
  have aux : (A^k) * A = A * (A^k) := by rw [← pow_succ,← pow_succ']
  have c (x : E3) : (A^k) (A x) = A ((A^k) x) := congrArg (fun f : E3 ≃ₗᵢ[ℝ] E3 => f x) aux
  rw [map_sub,c,e]
  have g : (A^k) (A.symm v) = A.symm v := by
    apply A.injective
    rw [← c,A.apply_symm_apply,e]
  rw [g]

lemma no_return (h : LinearMap.det A.toLinearMap = 1) (k : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (e : A v ≠ v)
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

section

variable {A : E3 ≃ₗᵢ[ℝ] E3} {v : E3}

/-- Four consecutive powers suffice. Nonnegativity of the squared norm
of five iterates forces one of the four scalar products to be at least
-1/4. We do not need to select a generator or compute its angle. -/
lemma four_iterates (A : E3 ≃ₗᵢ[ℝ] E3) (hv : ‖v‖ = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ -(1/4 : ℝ) ≤ ⟪v,(A^j) v⟫ := by
  by_contra d
  have bad (j : ℕ) (a : 1 ≤ j) (b : j ≤ 4) : ⟪v,(A^j) v⟫ < -(1/4 : ℝ) :=
    lt_of_not_ge (fun h => d ⟨j,a,b,h⟩)
  have e1 : ⟪v,A v⟫ < -(1/4 : ℝ) := bad 1 le_rfl (by decide)
  have e2 : ⟪v,A (A v)⟫ < -(1/4 : ℝ) := bad 2 (by decide) (by decide)
  have e3 : ⟪v,A (A (A v))⟫ < -(1/4 : ℝ) := bad 3 (by decide) (by decide)
  have e4 : ⟪v,A (A (A (A v)))⟫ < -(1/4 : ℝ) := bad 4 (by decide) le_rfl
  have sum := sq_nonneg ‖v+A v+A (A v)+A (A (A v))+A (A (A (A v)))‖
  simp only [norm_add_sq_real,inner_add_left,A.inner_map_map,A.norm_map,hv] at sum
  linarith only [sum,e1,e2,e3,e4]

lemma positive_power (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    {j : ℕ} (js : 1 ≤ j) (jb : j ≤ 4) : A^j ≠ 1 := by
  intro e
  have d := orderOf_dvd_of_pow_eq_one e
  have s := Nat.le_of_dvd js d
  have l := Nat.pos_of_dvd_of_pos d js
  apply bad
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  omega

lemma inward_normal (proper : LinearMap.det A.toLinearMap = 1)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (hv : ‖v‖ = 1) (move : A v ≠ v) :
    ∃ j : ℕ, ⟪v-(A^j).symm v,v⟫ < (794/1000)*‖v-(A^j).symm v‖ := by
  obtain ⟨j,pos,bd,hi⟩ := four_iterates A hv
  have ne := no_return proper bad move (positive_power bad pos bd)
  let B := A^j
  let w := v-B.symm v
  have nr : 0 < ‖w‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact ne (B.eq_symm_apply.mp (sub_eq_zero.mp h))
  have e : ⟪v,B.symm v⟫ = ⟪v,(A^j) v⟫ := by
    rw [← B.inner_map_eq_flip,real_inner_comm]
  have e1 : ‖w‖^2 = 2-2*⟪v,(A^j) v⟫ := by
    unfold w
    rw [norm_sub_sq_real,e,B.symm.norm_map,hv]
    ring
  have e2 : 2*⟪w,v⟫ = ‖w‖^2 := by
    rw [e1]
    unfold w
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hv,real_inner_comm,e]
    ring
  have bound : ‖w‖ < 2*(794/1000:ℝ) := by nlinarith only [hi,e1,sq_nonneg (‖w‖-2*(794/1000))]
  refine ⟨j,?_⟩
  change ⟪w,v⟫ < _
  change ⟪w,v⟫ < (794/1000) * ‖w‖
  linarith only [e2,mul_lt_mul_of_pos_right bound nr]

end

section

variable {X V Y : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v y o : E3} {k p r : ℝ}

lemma steps (h : A ∈ localRotations X 1 x) (hy : y ∈ X) (d : dist y x ≤ 2) (i : ℕ) :
    about x (A^i) y ∈ cluster X x 2 := by
  induction i with
  | zero =>
    change x+(y-x) ∈ cluster X x 2
    rw [add_sub_cancel]
    exact ⟨hy,Metric.mem_closedBall.mpr d⟩
  | succ i ih =>
    have eq : about x A '' cluster X x 2 = cluster X x 2 := by
      simpa only [mul_one] using h.2
    have f := Set.mem_image_of_mem (about x A) ih
    rw [eq] at f
    unfold about at f ⊢
    rw [add_sub_cancel_left] at f
    rw [pow_succ']
    exact f

lemma dilated_dist (o v w : E3) (hp : 0 < p) :
    dist (o+p • w) (o+p • v) = p * dist w v := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,Real.norm_of_nonneg hp.le]

lemma in_unit_ball (hp : 0 < p)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) :
    ∀ y ∈ {w : E3 | o+p • w ∈ X}, ‖y‖ ≤ 1 → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = b • v := by
  intro y hy ny
  have d : dist (o+p • y) o ≤ p := by
    rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le ny
  obtain ⟨v,hv,b,pb,eq⟩ := rays _ hy d
  have e : p • y = b • v := add_left_cancel eq
  refine ⟨v,hv,p⁻¹*b,by positivity,?_⟩
  rw [mul_smul,← e,inv_smul_smul₀ hp.ne']

lemma shell_radii (hp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X) :
    let Y := {w : E3 | o+p • w ∈ X}
    ∀ y ∈ Y, 0 < ‖y‖ → ‖y‖ ≤ 1 → ∀ v ∈ V, ‖y‖ • v ∈ Y := by
  intro Y y hy py ny v hv
  obtain ⟨u,hu,m⟩ := expressed_on_ray unitV (in_unit_ball hp rays) hy ny
  have b := (mul_le_of_le_one_right hp.le ny).trans bp
  have e : o+(p*‖y‖) • u ∈ X := by
    rw [mul_smul,← m]
    exact hy
  have d := expand _ (mul_pos hp py) b ⟨u,hu,e⟩ v hv
  rw [mul_smul] at d
  exact d

lemma pull_move (hp : 0 < p) (bp : p ≤ 5/3)
    (h : A ∈ localRotations X 1 (o+p • v)) (i : ℕ) :
    let Y := {w : E3 | o+p • w ∈ X}
    ∀ y ∈ Y, dist y v ≤ 6/5 → v+(A^i) (y-v) ∈ Y := by
  intro Y y hy d
  have small : dist (o+p • y) (o+p • v) ≤ 2 := by
    rw [dilated_dist _ _ _ hp]
    linarith only [mul_le_mul_of_nonneg_left d hp.le,bp]
  have g := (steps h hy small i).1
  unfold about at g
  rw [add_sub_add_left_eq_sub,← smul_sub,map_smul,add_assoc,← smul_add] at g
  exact g

end

section

variable {X V : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v y o : E3} {k p r : ℝ}

/- Radiality at the new shell. The elementary support condition is on
a single vertex star. An arbitrary forbidden-order local rotation fixes v. -/
set_option maxHeartbeats 500000 in
theorem lock_axis (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (star : ∀ v ∈ V, ∀ q : E3, ⟪q,v⟫ < 794/1000 * ‖q‖ →
      ∃ w ∈ V, ⟪v,w⟫ = k ∧ ⟪q,v⟫ < ⟪q,w⟫)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X)
    (shell : ∀ w ∈ V, o+p • w ∈ X) (hv : v ∈ V)
    (h : A ∈ localRotations X 1 (o+p • v)) (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) :
    A v = v := by
  by_contra mov
  obtain ⟨j,tilt⟩ := inward_normal h.1 bad (unitV _ hv) mov
  obtain ⟨w,hw,vw,closer⟩ := star v hv _ tilt
  have g := neighbor_stays_out k0 k1 unitV angles (in_unit_ball pp rays)
    (shell_radii pp bp rays unitV expand) (pull_move pp bp h j) hv hw (shell w hw) vw
  have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) g 2
  rw [image_norm (unitV _ hv) (unitV _ hw)] at z
  rw [show (A^j).symm v-v = -(v-(A^j).symm v) by rw [neg_sub],inner_neg_left,
    inner_sub_right] at z
  linarith only [closer,z]

lemma common_sphere (a b c : E3) {h : ℝ} (ha : dist a c = h)
    (hb : dist b c = h) : dist a b ≤ 2*h := by
  linarith only [dist_triangle a c b,dist_comm b c,ha,hb]

lemma face_near {a q h : ℝ} (ha : 0 ≤ h) (unitV : ‖v‖ = 1) (unitU : ‖y‖ = 1)
    (vu : ⟪v,y⟫ = a) (eq : h^2 = p^2+q^2-2*q*p*a) (hz : dist x (o+q • y) = h) :
    dist x (o+p • v) ≤ 2*h := by
  apply common_sphere _ _ _ hz
  have m := radial_formula o unitV unitU p q
  rw [vu,← eq] at m
  exact (sq_eq_sq₀ dist_nonneg ha).mp m

end

section

variable {X V S : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v y w o : E3} {k p r : ℝ}

/-- A moved vector in a finite invariant set bounds the order of the turn. -/
lemma bounded_order (proper : LinearMap.det A.toLinearMap = 1)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (m : A w ≠ w) (fs : S.Finite) (all : ∀ i : ℕ, (A^i) w ∈ S) :
    0 < orderOf A ∧ orderOf A ≤ S.ncard := by
  let n := S.ncard+1
  let f : Fin n → E3 := fun i => (A^i.val) w
  have collision : ¬ Function.Injective f := by
    intro one
    have sub : Set.range f ⊆ S := by
      rintro y ⟨i,rfl⟩
      exact all i.val
    have hi := Set.ncard_le_ncard sub fs
    rw [Set.ncard_range_of_injective one,Nat.card_fin] at hi
    exact Nat.not_succ_le_self _ hi
  have step (i j : Fin n) (lt : i < j) (eq : f i = f j) :
      0 < orderOf A ∧ orderOf A ≤ S.ncard := by
    have fix : (A^(j.val-i.val)) w = w := by
      apply (A^i.val).injective
      change ((A^i.val)*(A^(j.val-i.val))) w = (A^i.val) w
      rw [← pow_add,Nat.add_sub_of_le lt.le]
      exact eq.symm
    have e : A^(j.val-i.val) = 1 := by
      by_contra e
      exact no_return proper bad m e fix
    have d := orderOf_dvd_of_pow_eq_one e
    have l : 0 < j.val-i.val := Nat.sub_pos_of_lt lt
    exact ⟨Nat.pos_of_dvd_of_pos d l,(Nat.le_of_dvd l d).trans
      ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.isLt))⟩
  unfold Function.Injective at collision
  push Not at collision
  obtain ⟨i,j,e,d⟩ := collision
  rcases d.lt_or_gt with lt|lt
  · exact step i j lt e
  exact step j i lt e.symm

lemma finite_order (pack : IsPackingRadius X r) (h : A ∈ localRotations X 1 x)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (hy : y ∈ X)
    (d : dist y x ≤ 2) (move : A (y-x) ≠ y-x) :
    0 < orderOf A := by
  let S := (fun u : E3 => u-x) '' cluster X x 2
  have fs : S.Finite := (finite_part pack x 2).image _
  refine (bounded_order h.1 bad move fs ?_).1
  intro i
  refine ⟨_,steps h hy d i,?_⟩
  exact add_sub_cancel_left x _

end

section

open Submodule

variable {X V : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {v w o : E3} {k p : ℝ}

lemma five_slots (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (hv : v ∈ V) (nv : ‖v‖ = 1) (pk : 0 < k) (lk : k < 1) :
    {w ∈ V | ⟪v,w⟫ = k}.ncard ≤ 5 := by
  let T := {w ∈ V | ⟪v,w⟫ = k}
  let U := (fun w : E3 => -w) '' T
  have f : T.Finite := fv.subset fun _ h => h.1
  have g : U.Finite := f.image _
  have e : U.ncard = T.ncard := Set.ncard_image_of_injective T neg_injective
  have un (w : E3) (hw : w ∈ U) : ⟪v,w⟫ = -k := by
    obtain ⟨t,ht,rfl⟩ := hw
    rw [inner_neg_right,ht.2]
  have dd : Disjoint T U := Set.disjoint_left.mpr (fun w t u => by
    linarith only [un w u,show ⟪v,w⟫ = k from t.2,pk])
  have ne : v ∉ T ∪ U := by
    intro h
    have a : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,nv]; norm_num
    rcases h with h|h
    · exact lk.ne (h.2.symm.trans a)
    linarith only [a,un v h,pk]
  have sub : insert v (T ∪ U) ⊆ V := by
    rintro y (rfl|t|⟨z,hz,rfl⟩)
    · exact hv
    · exact t.1
    exact neg z hz.1
  have le := Set.ncard_le_ncard sub fv
  rw [Set.ncard_insert_of_notMem ne (f.union g),Set.ncard_union_eq dd f g,e,count] at le
  change T.ncard ≤ 5
  omega

lemma moves_adjacent (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (axis : A v = v)
    (vw : ⟪v,w⟫ = k) (pk : 0 < k) (lk : k < 1) : A w ≠ w := by
  have n : v ≠ 0 := norm_ne_zero_iff.mp (by rw [nv]; norm_num)
  have nd : w ∉ ℝ ∙ v := by
    intro h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    rw [norm_smul,nv,mul_one,Real.norm_eq_abs] at nw
    rw [inner_smul_right,real_inner_self_eq_norm_sq,nv] at vw
    rcases abs_choice c with h|h <;> linarith
  intro f
  have two := sq_of_fixed n nd axis f
  exact positive_power bad (by decide : 1 ≤ 2) (by decide) two

lemma radial_turn_five (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (shell : ∀ u ∈ V, o+p • u ∈ X) (hv : v ∈ V)
    (hw : w ∈ V) (vw : ⟪v,w⟫ = k) (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (h : A ∈ localRotations X 1 (o+p • v)) (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (axis : A v = v) : orderOf A = 5 := by
  have pk : 0 < k := by linarith
  have lk : k < 1 := by linarith
  have nv := unitV _ hv
  have nw := unitV _ hw
  have d : dist w v ≤ 6/5 := by
    have m : dist w v ^ 2 = 2-2*k := by
      rw [dist_comm,dist_eq_norm,norm_sub_sq_real,nv,nw,vw]; ring
    nlinarith only [m,k0,sq_nonneg (dist w v-6/5)]
  let S := {w ∈ V | ⟪v,w⟫ = k}
  have all (i : ℕ) : (A^i) w ∈ S := by
    have fix := pow_point A axis i
    have site := pull_move pp bp h i w (shell _ hw) d
    rw [map_sub,fix,add_sub_cancel] at site
    have n : ‖(A^i) w‖ = 1 := by rw [(A^i).norm_map,nw]
    obtain ⟨y,hy,eq⟩ := expressed_on_ray unitV (in_unit_ball pp rays) site n.le
    rw [n,one_smul] at eq
    refine ⟨eq.symm ▸ hy,?_⟩
    rw [← fix,(A^i).inner_map_map,vw]
  have b := five_slots fv count neg hv nv pk lk
  have fs : S.Finite := fv.subset fun _ e => e.1
  obtain ⟨pos,le⟩ := bounded_order h.1 bad (moves_adjacent bad nv nw axis vw pk lk) fs all
  have bd := le.trans b
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at bad
  omega

end

section

open Submodule

variable {V : Set E3} {v w x y b : E3} {k s t : ℝ}

lemma unit_pair (hv : ‖v‖ = 1) : ⟪v,v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,hv,one_pow]

lemma parallel_unit (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (vw : ⟪v,w⟫ = 1) :
    w = v := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have a := norm_sub_sq_real v w
  rw [hv,hw,vw] at a
  nlinarith only [a]

lemma independent_unit (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (vw : ⟪v,w⟫ = k)
    (pk : 0 < k) (lk : k < 1) : w ∉ ℝ ∙ v := by
  intro h
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs] at hw
  rw [inner_smul_right,unit_pair hv] at vw
  rcases abs_choice r with e|e <;> linarith

/-- Two distinct points in a section of the sphere with two independent
fixed inner products lie opposite one another around the plane projection. -/
lemma cut_midpoint (nv : v ≠ 0) (ind : w ∉ ℝ ∙ v)
    (pb : b ∈ ℝ ∙ v ⊔ ℝ ∙ w) (bv : ⟪v,b⟫ = s) (bw : ⟪w,b⟫ = t)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ne : x ≠ y)
    (vx : ⟪v,x⟫ = s) (wx : ⟪w,x⟫ = t) (vy : ⟪v,y⟫ = s) (wy : ⟪w,y⟫ = t) :
    x + y = (2 : ℝ) • b := by
  have dv : ⟪x-y,v⟫ = 0 := by rw [real_inner_comm,inner_sub_right,vx,vy,sub_self]
  have dw : ⟪x-y,w⟫ = 0 := by rw [real_inner_comm,inner_sub_right,wx,wy,sub_self]
  have db : ⟪b,x-y⟫ = 0 := by
    have h : x-y ∈ (ℝ ∙ v ⊔ ℝ ∙ w)ᗮ := by
      rw [← inf_orthogonal]
      exact ⟨mem_orthogonal_singleton_iff_inner_left.mpr dv,
        mem_orthogonal_singleton_iff_inner_left.mpr dw⟩
    exact h b pb
  apply sub_eq_zero.mp
  apply perp_last nv ind dv dw (sub_ne_zero.mpr ne)
  · rw [real_inner_comm,inner_sub_right,inner_add_right,inner_smul_right,vx,vy,bv]
    ring
  · rw [real_inner_comm,inner_sub_right,inner_add_right,inner_smul_right,wx,wy,bw]
    ring
  rw [inner_sub_left,real_inner_smul_left,db,inner_add_left,inner_sub_right,
    inner_sub_right,unit_pair nx,unit_pair ny,real_inner_comm x y]
  ring

lemma small_section (nv : v ≠ 0) (ind : w ∉ ℝ ∙ v)
    (pb : b ∈ ℝ ∙ v ⊔ ℝ ∙ w) (bv : ⟪v,b⟫ = s) (bw : ⟪w,b⟫ = t)
    (fv : V.Finite) (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (vx : ∀ z ∈ V, ⟪v,z⟫ = s) (wx : ∀ z ∈ V, ⟪w,z⟫ = t) :
    V.ncard ≤ 2 := by
  by_cases thin : V.ncard ≤ 1
  · omega
  obtain ⟨u,l,hu,hl,ne⟩ := (Set.one_lt_ncard_iff fv).mp (lt_of_not_ge thin)
  have uniq (z : E3) (hz : z ∈ V) (nz : u ≠ z) : u + z = (2:ℝ) • b :=
    cut_midpoint nv ind pb bv bw (unitV _ hu) (unitV _ hz) nz (vx _ hu)
      (wx _ hu) (vx _ hz) (wx _ hz)
  have sub : V ⊆ insert u {l} := by
    intro z hz
    by_cases h : u = z
    · exact Or.inl h.symm
    exact Or.inr (add_left_cancel ((uniq z hz h).trans (uniq l hl ne).symm))
  have le := Set.ncard_le_ncard sub (Set.finite_singleton l |>.insert u)
  have bd := Set.ncard_insert_le u {l}
  rw [Set.ncard_singleton] at bd
  omega

end

section

open Submodule

variable {V : Set E3} {v w : E3} {k : ℝ}

lemma five_neighbors (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (hv : v ∈ V) : 5 ≤ {w ∈ V | ⟪v,w⟫ = k}.ncard := by
  let T := {w ∈ V | ⟪v,w⟫ = k}
  let U := (fun w : E3 => -w) '' T
  have f : T.Finite := fv.subset fun _ h => h.1
  have g : U.Finite := f.image _
  have e : U.ncard = T.ncard := Set.ncard_image_of_injective T neg_injective
  have sub : V ⊆ insert v (insert (-v) (T ∪ U)) := by
    intro z hz
    rcases angles _ hv _ hz with a|a|a|a
    · exact Or.inl (parallel_unit (unitV _ hv) (unitV _ hz) a)
    · have r := parallel_unit (unitV _ hv) (show ‖-z‖ = 1 by rw [norm_neg,unitV _ hz])
        (by rw [inner_neg_right,a,neg_neg])
      exact Or.inr (Or.inl (by rw [← r,neg_neg]))
    · exact Or.inr (Or.inr (Or.inl ⟨hz,a⟩))
    exact Or.inr (Or.inr (Or.inr ⟨-z,⟨neg _ hz,by rw [inner_neg_right,a,neg_neg]⟩,neg_neg z⟩))
  have le := Set.ncard_le_ncard sub (((f.union g).insert (-v)).insert v)
  have i := Set.ncard_insert_le v (insert (-v) (T ∪ U))
  have j := Set.ncard_insert_le (-v) (T ∪ U)
  have l := Set.ncard_union_le T U
  change 5 ≤ T.ncard
  omega

/-- Each edge belongs to at least two triangular faces. Within the five
neighbors of v the cut on the opposite side from w has size at most two. -/
lemma edge_pair (fv : V.Finite) (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (hv : v ∈ V) (hw : w ∈ V) (vw : ⟪v,w⟫ = k) (pk : 0 < k) (lk : k < 1)
    (cnt : 5 ≤ {z ∈ V | ⟪v,z⟫ = k}.ncard) :
    ∃ x y : E3, (x ∈ V ∧ ⟪v,x⟫ = k) ∧ ⟪w,x⟫ = k ∧
      (y ∈ V ∧ ⟪v,y⟫ = k) ∧ ⟪w,y⟫ = k ∧ x ≠ y := by
  let N := {z ∈ V | ⟪v,z⟫ = k}
  let T := {z ∈ N | ⟪w,z⟫ = k}
  let U := {z ∈ N | ⟪w,z⟫ = -k}
  have n : N.Finite := fv.subset fun _ h => h.1
  have f : T.Finite := n.subset fun _ h => h.1
  have g : U.Finite := n.subset fun _ h => h.1
  have nv := unitV _ hv
  have nw := unitV _ hw
  have sd : V ⊇ N := fun _ h => h.1
  let b := (k/(1-k)) • (v-w)
  have pb : b ∈ ℝ ∙ v ⊔ ℝ ∙ w :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _
      ((show (ℝ ∙ v) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_left) (mem_span_singleton_self v))
      ((show (ℝ ∙ w) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_right) (mem_span_singleton_self w)))
  have d : 1-k ≠ 0 := sub_ne_zero.mpr lk.ne'
  have bv : ⟪v,b⟫ = k := by
    unfold b
    rw [inner_smul_right,inner_sub_right,unit_pair nv,vw,div_mul_cancel₀ _ d]
  have bw : ⟪w,b⟫ = -k := by
    unfold b
    rw [inner_smul_right,inner_sub_right,unit_pair nw,real_inner_comm v w,vw,
      ← neg_sub 1 k,mul_neg,div_mul_cancel₀ _ d]
  have bnd := small_section (norm_ne_zero_iff.mp (by rw [nv]; norm_num))
    (independent_unit nv nw vw pk lk) pb bv bw g (fun z hz => unitV _ (sd hz.1))
    (fun _ h => h.1.2) (fun _ h => h.2)
  have sub : N ⊆ insert w (T ∪ U) := by
    intro z hz
    rcases angles _ hw _ hz.1 with a|a|a|a
    · exact Or.inl (parallel_unit nw (unitV _ hz.1) a)
    · have r := parallel_unit nw (show ‖-z‖ = 1 by rw [norm_neg,unitV _ hz.1])
        (by rw [inner_neg_right,a,neg_neg])
      rw [← r,inner_neg_right,hz.2] at vw
      linarith
    · exact Or.inr (Or.inl ⟨hz,a⟩)
    exact Or.inr (Or.inr ⟨hz,a⟩)
  have m := Set.ncard_le_ncard sub ((f.union g).insert w)
  have t := Set.ncard_union_le T U
  have i := Set.ncard_insert_le w (T ∪ U)
  change 5 ≤ N.ncard at cnt
  obtain ⟨x,y,xh,yh,ne⟩ := (Set.one_lt_ncard_iff f).mp (by omega)
  exact ⟨x,y,xh.1,xh.2,yh.1,yh.2,ne⟩

end

section

open Submodule

variable {v w z x y : E3} {k c : ℝ}

/-- Resolve an arbitrary vector along three orthogonal directions. -/
lemma orthogonal_identity (nv : ⟪v,v⟫ = 1) (nw : 0 < ⟪w,w⟫) (nz : 0 < ⟪z,z⟫)
    (wv : ⟪w,v⟫ = 0) (zv : ⟪z,v⟫ = 0) (zw : ⟪z,w⟫ = 0) (q : E3) :
    ‖q‖^2 = ⟪q,v⟫^2 + ⟪q,w⟫^2 / ⟪w,w⟫ + ⟪q,z⟫^2 / ⟪z,z⟫ := by
  have hv : v ≠ 0 := fun h => by rw [h,inner_zero_left] at nv; norm_num at nv
  have hw : w ≠ 0 := fun h => by rw [h,inner_zero_left] at nw; exact lt_irrefl _ nw
  have hz : z ≠ 0 := fun h => by rw [h,inner_zero_left] at nz; exact lt_irrefl _ nz
  let d := q - ⟪q,v⟫ • v - (⟪q,w⟫ / ⟪w,w⟫) • w - (⟪q,z⟫ / ⟪z,z⟫) • z
  have vw : ⟪v,w⟫ = 0 := (real_inner_comm w v).trans wv
  have vz : ⟪v,z⟫ = 0 := (real_inner_comm z v).trans zv
  have wz : ⟪w,z⟫ = 0 := (real_inner_comm z w).trans zw
  have zero : d = 0 := by
    apply perp_last hv (not_multiple v w wv hw) zv zw hz
    all_goals
      simp only [d,inner_sub_left,real_inner_smul_left,nv,wv,zv,zw,vw,vz,wz,mul_zero,
        mul_one,sub_zero,div_mul_cancel₀ _ nw.ne',div_mul_cancel₀ _ nz.ne',sub_self]
  have e : ⟪q,d⟫ = 0 := by rw [zero,inner_zero_right]
  simp only [d,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq q] at e
  linear_combination e

lemma edge_reflection (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (vw : ⟪v,w⟫ = k)
    (pk : 0 < k) (lk : k < 1) (ck : c*(1+k) = k)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ne : x ≠ y)
    (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k) (vy : ⟪v,y⟫ = k) (wy : ⟪w,y⟫ = k) :
    x+y = (2:ℝ) • (c • (v+w)) := by
  apply cut_midpoint (norm_ne_zero_iff.mp (by rw [nv]; norm_num))
    (independent_unit nv nw vw pk lk) _ _ _ nx ny ne vx wx vy wy
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _
      ((show (ℝ ∙ v) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_left) (mem_span_singleton_self v))
      ((show (ℝ ∙ w) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_right) (mem_span_singleton_self w)))
  · rw [inner_smul_right,inner_add_right,unit_pair nv,vw,ck]
  · rw [inner_smul_right,inner_add_right,unit_pair nw,real_inner_comm v w,vw,add_comm k,ck]

lemma face_frame (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nx : ‖x‖ = 1)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k)
    (d : 0 < 1-k^2) (e : 0 < 1-2*k*c) (ck : c*(1+k) = k) (q : E3) :
    ‖q‖^2 = ⟪q,v⟫^2 + (⟪q,w⟫-k*⟪q,v⟫)^2/(1-k^2) +
      (⟪q,x⟫-c*(⟪q,v⟫+⟪q,w⟫))^2/(1-2*k*c) := by
  let m := w-k • v
  let n := x-c • (v+w)
  have mv : ⟪m,v⟫ = 0 := by
    rw [show m = w-k • v from rfl,inner_sub_left,real_inner_smul_left,
      real_inner_comm v w,unit_pair nv,vw]; ring
  have mm : ⟪m,m⟫ = 1-k^2 := by
    calc
      _ = ⟪m,w⟫ - k*⟪m,v⟫ := by
        change ⟪m,w-k • v⟫ = _
        rw [inner_sub_right,inner_smul_right]
      _ = _ := by
        rw [mv,mul_zero,sub_zero]; unfold m
        rw [inner_sub_left,real_inner_smul_left,unit_pair nw,vw]; ring
  have nv' : ⟪n,v⟫ = 0 := by
    unfold n
    rw [real_inner_comm,inner_sub_right,inner_smul_right,inner_add_right,
      unit_pair nv,vw,vx,ck,sub_self]
  have nw' : ⟪n,w⟫ = 0 := by
    unfold n
    rw [real_inner_comm,inner_sub_right,inner_smul_right,inner_add_right,
      unit_pair nw,real_inner_comm v w,vw,wx,add_comm k,ck,sub_self]
  have nm : ⟪n,m⟫ = 0 := by unfold m; rw [inner_sub_right,inner_smul_right,nv',nw']; ring
  have nn : ⟪n,n⟫ = 1-2*k*c := by
    calc
      _ = ⟪n,x⟫-c*(⟪n,v⟫+⟪n,w⟫) := by
        change ⟪n,x-c • (v+w)⟫ = _
        rw [inner_sub_right,inner_smul_right,inner_add_right]
      _ = _ := by
        rw [nv',nw']
        unfold n
        rw [inner_sub_left,real_inner_smul_left,inner_add_left,unit_pair nx,vx,wx]
        ring
  have r := orthogonal_identity (unit_pair nv) (show 0 < ⟪m,m⟫ by rw [mm]; exact d)
    (show 0 < ⟪n,n⟫ by rw [nn]; exact e) mv nv' nm q
  rw [mm,nn] at r
  simpa only [m,n,inner_sub_right,inner_smul_right,inner_add_right] using r

end

section

variable {k c : ℝ}

lemma face_coefficients (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) : 308/1000 ≤ c ∧ c ≤ 31/100 ∧ 72/100 ≤ 1-2*k*c := by
  have l : 308/1000 ≤ c := by
    by_contra! bad
    nlinarith only [ck,k0,mul_lt_mul_of_pos_right bad (show 0 < 1+k by linarith)]
  have h : c ≤ 31/100 := by
    by_contra! bad
    nlinarith only [ck,k1,mul_lt_mul_of_pos_right bad (show 0 < 1+k by linarith)]
  have u := mul_le_mul k1 h (by linarith : 0 ≤ c) (by norm_num : (0:ℝ) ≤ 448/1000)
  exact ⟨l,h,by linarith only [u]⟩

lemma face_slack (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) {P Q T : ℝ}
    (upper : Q ≤ P) (low : 0 ≤ T) (high : T ≤ Q-c*(P+Q)) :
    0 ≤ P ∧ 0 ≤ Q-k*P ∧ Q-k*P ≤ 553/1000*P ∧ T ≤ 692/1000*(Q-k*P) := by
  obtain ⟨a,b,_⟩ := face_coefficients k0 k1 ck
  have m : Q-c*(P+Q) = (1-c)*(Q-k*P) := by linear_combination -P * ck
  rw [m] at high
  have d : 0 ≤ Q-k*P := nonneg_of_mul_nonneg_right (low.trans high) (by linarith : 0 < 1-c)
  have r : 0 ≤ P := nonneg_of_mul_nonneg_right
    (show 0 ≤ (1-k)*P by linarith only [upper,d]) (by linarith : 0 < 1-k)
  refine ⟨r,d,?_,high.trans ?_⟩
  · nlinarith only [upper,mul_le_mul_of_nonneg_right k0 r]
  exact mul_le_mul_of_nonneg_right (by linarith) d

lemma frame_estimate (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) (sq : 5*k^2 = 1) {P D T L : ℝ}
    (tp : 0 ≤ T) (ht : T ≤ 692/1000*D)
    (frame : L^2 = P^2+D^2/(1-k^2)+T^2/(1-2*k*c)) :
    L^2 ≤ P^2+23/12*D^2 := by
  have u := (face_coefficients k0 k1 ck).2.2
  have z : T^2/(1-2*k*c) ≤ 2/3*D^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-2*k*c)).mpr
    nlinarith only [pow_le_pow_left₀ tp ht 2,sq_nonneg D,
      mul_le_mul_of_nonneg_left u (sq_nonneg D)]
  rw [show 1-k^2 = 4/5 by linarith only [sq]] at frame
  linarith only [frame,z]

lemma frame_consequences {P D L : ℝ} (pp : 0 ≤ P)
    (dp : 0 ≤ D) (db : D ≤ 553/1000*P) (est : L^2 ≤ P^2+23/12*D^2) :
    794/1000 * L ≤ P ∧ (0 < D → L < P+2/3*D) := by
  constructor
  · by_contra! h
    nlinarith only [est,pow_le_pow_left₀ dp db 2,sq_nonneg P,pow_lt_pow_left₀ h pp
      (by decide : (2:ℕ) ≠ 0)]
  intro pos
  have inc : 0 < P := by linarith only [pos,db]
  by_contra! bad
  nlinarith only [est,pow_le_pow_left₀ (by positivity : 0 ≤ P+2/3*D) bad 2,
    mul_le_mul_of_nonneg_right db dp,mul_pos inc pos]

end

section

variable {V : Set E3} {v w x y q : E3} {k c a : ℝ}

lemma radial_eq (nv : ‖v‖ = 1) (pp : 0 ≤ ⟪q,v⟫)
    (h : ‖q‖^2 ≤ ⟪q,v⟫^2) : q = ⟪q,v⟫ • v := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have r := norm_sub_sq_real q (⟪q,v⟫ • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pp,nv,inner_smul_right] at r
  nlinarith only [h,r]

lemma face_strict {P Q L Z : ℝ} (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) (eq : 3*a^2 = 1+2*k) (larger : c*(P+Q) ≤ Z)
    (dp : 0 < Q-k*P) (bound : L < P+2/3*(Q-k*P)) :
    3*a*(a*L) < P+Q+Z := by
  have g : 0 < 1+c-2/3*(1+2*k) := by linarith only [k1,(face_coefficients k0 k1 ck).1]
  have id : P+Q+c*(P+Q) = (1+2*k)*P + (1+c)*(Q-k*P) := by
    linear_combination P * ck
  have u := mul_lt_mul_of_pos_left bound (show 0 < 1+2*k by linarith)
  have ed : (3*a^2)*L = (1+2*k)*L := by rw [eq]
  linarith only [u,mul_pos g dp,id,larger,ed]

set_option maxHeartbeats 500000 in
lemma selected_face (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (sq : 5*k^2 = 1) (eq : 3*a^2 = 1+2*k)
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ne : x ≠ y)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k)
    (vy : ⟪v,y⟫ = k) (wy : ⟪w,y⟫ = k)
    (h₁ : ⟪q,w⟫ ≤ ⟪q,v⟫) (h₂ : ⟪q,x⟫ ≤ ⟪q,w⟫) (h₃ : ⟪q,y⟫ ≤ ⟪q,x⟫) :
    794/1000*‖q‖ ≤ ⟪q,v⟫ ∧
      ((∃ b : ℝ, 0 ≤ b ∧ q = b • v) ∨ 3*a*(a*‖q‖) < ⟪q,v⟫+⟪q,w⟫+⟪q,x⟫) := by
  let c := k/(1+k)
  have ck : c*(1+k) = k := div_mul_cancel₀ _ (by linarith)
  have pair := edge_reflection nv nw vw (by linarith) (by linarith) ck nx ny ne vx wx vy wy
  have combine := congrArg (fun l => ⟪q,l⟫) pair
  simp only [inner_smul_right,inner_add_right] at combine
  have lo : 0 ≤ ⟪q,x⟫-c*(⟪q,v⟫+⟪q,w⟫) := by linarith only [h₃,combine]
  obtain ⟨pp,dp,db,s⟩ := face_slack k0 k1 ck h₁ lo (by linarith only [h₂])
  have frame := face_frame nv nw nx vw vx wx (by linarith only [sq])
    (by linarith only [(face_coefficients k0 k1 ck).2.2]) ck q
  have est := frame_estimate k0 k1 ck sq lo s frame
  obtain ⟨weak,strong⟩ := frame_consequences pp dp db est
  refine ⟨weak,?_⟩
  rcases dp.eq_or_lt with zero|pos
  · rw [← zero] at est
    exact Or.inl ⟨_,pp,radial_eq nv pp (by linarith only [est])⟩
  exact Or.inr (face_strict k0 k1 ck eq (sub_nonneg.mp lo) pos (strong pos))

end

section

variable {V : Set E3} {v : E3} {k a : ℝ}

/-- A neighbor maximizing the functional, and the better of the two
adjacent faces, give simultaneous supports at a local maximum. -/
lemma select_wedge (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000) (sq : 5*k^2 = 1)
    (eq : 3*a^2 = 1+2*k) (hv : v ∈ V) (q : E3) :
    ∃ w ∈ V, ∃ x ∈ V, ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧
      (⟪q,w⟫ ≤ ⟪q,v⟫ → 794/1000*‖q‖ ≤ ⟪q,v⟫ ∧
      ((∃ b : ℝ, 0 ≤ b ∧ q = b • v) ∨ 3*a*(a*‖q‖) < ⟪q,v⟫+⟪q,w⟫+⟪q,x⟫)) := by
  let N := {w ∈ V | ⟪v,w⟫ = k}
  have cnt := five_neighbors fv count neg unitV angles hv
  have f : N.Finite := fv.subset fun _ h => h.1
  have ne : N.Nonempty := (Set.ncard_pos f).mp (lt_of_lt_of_le (by decide : 0 < 5) cnt)
  obtain ⟨w,hw,top⟩ := Set.exists_max_image N (fun t => ⟪q,t⟫) f ne
  obtain ⟨x,y,hx,wx,hy,wy,xy⟩ := edge_pair fv unitV angles hv hw.1 hw.2
    (by linarith) (by linarith) cnt
  rcases le_total ⟪q,y⟫ ⟪q,x⟫ with h|h
  · exact ⟨w,hw.1,x,hx.1,hw.2,hx.2,wx,fun le =>
      selected_face k0 k1 sq eq (unitV _ hv) (unitV _ hw.1) (unitV _ hx.1) (unitV _ hy.1)
        xy hw.2 hx.2 wx hy.2 wy le (top _ hx) h⟩
  exact ⟨w,hw.1,y,hy.1,hw.2,hy.2,wy,fun le =>
      selected_face k0 k1 sq eq (unitV _ hv) (unitV _ hw.1) (unitV _ hy.1) (unitV _ hx.1)
        xy.symm hw.2 hy.2 wy hx.2 wx le (top _ hy) h⟩

end

section

variable {V F : Set E3} {v w x z : E3} {k a : ℝ}

lemma normal_finite (fv : V.Finite) (defF : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)) :
    F.Finite := by
  refine ((fv.prod (fv.prod fv)).image
    (fun t : E3 × E3 × E3 => (3*a)⁻¹ • (t.1+t.2.1+t.2.2))).subset ?_
  intro u hu
  obtain ⟨v,hv,w,hw,x,hx,_,_,_,rfl⟩ := (defF u).mp hu
  exact ⟨(v,w,x),⟨hv,hw,hx⟩,rfl⟩

lemma normal_value (z : E3) (pa : 0 < a) (v w x : E3) :
    3*a*⟪z,(3*a)⁻¹ • (v+w+x)⟫ = ⟪z,v⟫+⟪z,w⟫+⟪z,x⟫ := by
  rw [inner_smul_right,inner_add_right,inner_add_right,← mul_assoc,
    mul_inv_cancel₀ (by positivity : 3*a ≠ 0),one_mul]

lemma normal_hits (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (nv : ‖v‖ = 1) (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) :
    ⟪v,(3*a)⁻¹ • (v+w+x)⟫ = a := by
  apply mul_left_cancel₀ (show 3*a ≠ 0 by positivity)
  rw [normal_value _ pa,unit_pair nv,vw,vx]
  linarith only [eq]

lemma normal_unit (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nx : ‖x‖ = 1)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k) :
    ‖(3*a)⁻¹ • (v+w+x)‖ = 1 := by
  have m : ‖v+w+x‖ = 3*a := by
    have h := norm_add_sq_real (v+w) x
    rw [norm_add_sq_real v w,inner_add_left,nv,nw,nx,vw,vx,wx] at h
    nlinarith only [h,eq,norm_nonneg (v+w+x),pa]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (3*a)⁻¹),m,
    inv_mul_cancel₀ (by positivity : 3*a ≠ 0)]

lemma vertex_upper (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (hz : z ∈ V) (hv : v ∈ V) (ne : v ≠ z) : ⟪z,v⟫ ≤ k := by
  rcases angles _ hz _ hv with h|h|h|h
  · exact (ne (parallel_unit (unitV _ hz) (unitV _ hv) h)).elim
  all_goals linarith

lemma normal_upper (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (lk : k < 1) (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (hz : z ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hx : x ∈ V)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k) :
    ⟪z,(3*a)⁻¹ • (v+w+x)⟫ ≤ a := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 3*a)).mp
  rw [normal_value _ pa]
  by_cases h : v = z
  · subst z
    rw [unit_pair (unitV _ hv),vw,vx]; linarith only [eq]
  by_cases i : w = z
  · subst z
    rw [unit_pair (unitV _ hw),real_inner_comm v w,vw,wx]; linarith only [eq]
  by_cases j : x = z
  · subst z
    rw [unit_pair (unitV _ hx),real_inner_comm v x,real_inner_comm w x,vx,wx]
    linarith only [eq]
  linarith only [vertex_upper unitV angles pk hz hv h,vertex_upper unitV angles pk hz hw i,
    vertex_upper unitV angles pk hz hx j,eq,lk]

end

section

variable {X V F : Set E3} {o z : E3} {a q h p s r : ℝ}

/-- A strict face support at any point off the six lines gives a
strict radial exclusion, even when the inner contact is the smaller root. -/
lemma free_radii (P : E3 → Prop)
    (pa : 0 < a) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (strong : ∀ w, ¬ P w → ∃ u ∈ F, a*dist w o < ⟪w-o,u⟫)
    (pq : 0 < q)
    (minq : ∀ y ∈ X, ∀ u ∈ F, h ≤ dist y (o+q • u))
    (ph : 0 ≤ h) (eq : h^2 = p^2+q^2-2*q*p*a)
    (early : ∀ t : ℝ, 0 < t → t < q → ∃ b : ℝ, ∀ y ∈ X, ∀ u ∈ F,
      b^2+t^2-2*t*b*a ≤ dist y (o+t • u)^2)
    (hz : z ∈ X) (off : ¬ P z) (pos : 0 < dist z o) :
    p < dist z o ∧ 2*a*q-p < dist z o := by
  obtain ⟨u,hu,du⟩ := strong z off
  have big := closer_than_line o z (unitF u hu) pq du
  have d := pow_le_pow_left₀ ph (minq z hz u hu) 2
  rw [eq] at d
  apply above_roots _ (d.trans_lt big)
  by_contra! n
  let t := dist z o / a
  have small : t ≤ q := (div_le_iff₀ pa).mpr (by rwa [mul_comm])
  have atq : t*a = dist z o := div_mul_cancel₀ _ pa.ne'
  have win : ∃ b : ℝ, b^2+t^2-2*t*b*a ≤ dist z (o+t • u)^2 := by
    rcases small.eq_or_lt with h|h
    · rw [h]
      exact ⟨p,d⟩
    obtain ⟨b,hb⟩ := early t (div_pos pos pa) h
    exact ⟨b,hb z hz u hu⟩
  obtain ⟨b,m⟩ := win
  have closer := m.trans_lt (closer_than_line o z (unitF u hu) (div_pos pos pa) du)
  rw [← atq] at closer
  linarith only [closer,sq_nonneg (b-t*a)]

lemma contact_begins (P : E3 → Prop) (o : E3) (a s : ℝ)
    (v : E3) (hv : ‖v‖ = 1) (init : o+s • v ∈ X) (ps : 0 < s)
    (pa : 0 < a) (ca : a ≤ 4/5) (gap : ∀ w ∈ X, ¬ P w → s < a*dist w o)
    (hz : z ∈ X) (best : ∀ y ∈ X, dist z o ≤ dist y o) : P z := by
  by_contra off
  have d := best _ init
  rw [probe_norm _ hv ps.le] at d
  nlinarith only [gap z hz off, mul_le_mul_of_nonneg_left d pa.le,
    mul_le_mul_of_nonneg_right ca ps.le,ps]

lemma contact_ends (P : E3 → Prop) (o : E3)
    (rays : ∀ z, P z → ∃ v ∈ V, ∃ p : ℝ, 0 ≤ p ∧ z = o+p • v)
    (unitV : ∀ v ∈ V, ‖v‖ = 1) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (dual : ∀ v ∈ V, ∀ u ∈ F, ⟪v,u⟫ ≤ a)
    (pa : 0 < a) (ca : a ≤ 4/5) (z : E3) (u : E3) (hu : u ∈ F)
    (near : dist z (o+(2:ℝ) • u) ≤ 1) : ¬ P z := by
  intro onray
  obtain ⟨v,hv,p,hp,rfl⟩ := rays z onray
  have lo := radial_bound o (unitV v hv) (unitF u hu) hp (by norm_num : (0:ℝ) ≤ 2) (dual v hv u hu)
  have b := (ray_cost_floor p hp (by norm_num : (0:ℝ) ≤ 2) pa ca).trans lo
  linarith only [b,pow_le_pow_left₀ dist_nonneg near 2]

end

section

variable {X V F : Set E3} {r a s : ℝ}

set_option maxHeartbeats 800000 in
/-- First exterior contact. The scale q is chosen simultaneously over
all probes. The resulting empty balls have a common radius at most one,
with a contact on a ray at a positive, bounded radius p. Every site
outside the rays is strictly beyond both radial roots. -/
theorem first_contact (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (o : E3) (P : E3 → Prop)
    (rays : ∀ z, P z → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = o+b • v)
    (unitV : ∀ v ∈ V, ‖v‖ = 1) (ff : F.Finite) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (pa : 0 < a) (ca : a ≤ 4/5)
    (dual : ∀ v ∈ V, ∀ u ∈ F, ⟪v,u⟫ ≤ a)
    (touch : ∀ v ∈ V, ∃ u ∈ F, ⟪v,u⟫ = a)
    (strong : ∀ w, ¬ P w → ∃ u ∈ F, a*dist w o < ⟪w-o,u⟫)
    (ps : 0 < s) (init : ∃ v ∈ V, o+s • v ∈ X)
    (gap : ∀ w ∈ X, ¬ P w → s < a*dist w o) :
    ∃ p q h : ℝ, 0 < p ∧ p ≤ 5/3 ∧ 0 < q ∧ q ≤ 5/3 ∧ 0 ≤ h ∧ h ≤ 1 ∧ h < q ∧
      h^2 = p^2+q^2-2*q*p*a ∧ (∃ v ∈ V, o+p • v ∈ X) ∧
      (∀ y ∈ X, ∀ u ∈ F, h ≤ dist y (o+q • u)) ∧
      (∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h) ∧
      ∀ y ∈ X, ¬ P y → p < dist y o ∧ 2*a*q-p < dist y o := by
  obtain ⟨v,hv,sv⟩ := init
  obtain ⟨u,hu,vu⟩ := touch v hv
  obtain ⟨q,h,pq,_,ph,h1,empty,off,⟨w,hw,f,hf,onW,dw⟩,before⟩ :=
    probe_tie pack cover o ff ⟨u,hu⟩ unitF P
      (fun _ hx => contact_begins P o a s v (unitV _ hv) sv ps pa ca gap hx)
      (fun z _ => contact_ends P o rays unitV unitF dual pa ca z)
  have cost (b : ℝ) (v : E3) (hv : v ∈ V) (hb : o+b • v ∈ X) :
      h^2 ≤ b^2+q^2-2*q*b*a := by
    obtain ⟨l,hl,e⟩ := touch v hv
    have m := pow_le_pow_left₀ ph (empty _ hb l hl) 2
    rw [radial_formula o (unitV _ hv) (unitF _ hl),e] at m
    exact m
  have short : h < q := by
    obtain ⟨z,hz,t,ht,n,d⟩ := off
    have bd : dist z o ≤ h+q := by
      simpa only [d,probe_norm o (unitF t ht) pq.le] using dist_triangle z (o+q • t) o
    exact strict_shell pa ca ps pq.le (cost s v hv sv)
      ((gap _ hz n).trans_le (mul_le_mul_of_nonneg_left bd pa.le))
  obtain ⟨k,hk,p,pp,rfl⟩ := rays w onW
  have eq : h^2 = p^2+q^2-2*q*p*a := by
    apply le_antisymm (cost p k hk hw)
    have d := radial_bound o (unitV k hk) (unitF f hf) pp pq.le (dual k hk f hf)
    rwa [dw] at d
  have pos : 0 < p := by
    rcases pp.eq_or_lt with e|e
    · rw [← e] at eq
      nlinarith only [eq,short,ph]
    exact e
  obtain ⟨small,small'⟩ := ray_cost_bound pp pq.le pa ca eq ph h1
  refine ⟨p,q,h,pos,small,pq,small',ph,h1,short,eq,⟨k,hk,hw⟩,empty,off,?_⟩
  intro y hy ny
  have py := pos_of_mul_pos_right (ps.trans (gap y hy ny)) pa.le
  refine free_radii P pa unitF strong pq empty ph eq ?_ hy ny py
  intro t pt lt
  obtain ⟨z,hz,m,hm,hp,mn⟩ := before t pt.le lt
  obtain ⟨w,hw,b,pb,rfl⟩ := rays z hp
  refine ⟨b,?_⟩
  intro l hl i hi
  exact (radial_bound o (unitV w hw) (unitF m hm) pb pt.le
    (dual w hw m hm)).trans (pow_le_pow_left₀ dist_nonneg (mn l hl i hi) 2)

end

section

variable {V F : Set E3} {k a : ℝ}

theorem dual_geometry (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000) (sq : 5*k^2 = 1)
    (pa : 0 < a) (eq : 3*a^2 = 1+2*k) (defF : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)) (o : E3) :
    (∀ v ∈ V, ∀ q : E3, ⟪q,v⟫ < 794/1000 * ‖q‖ →
      ∃ w ∈ V, ⟪v,w⟫ = k ∧ ⟪q,v⟫ < ⟪q,w⟫) ∧
    (∀ v ∈ V, ∃ w ∈ V, ⟪v,w⟫ = k) ∧
    (∀ u ∈ F, ‖u‖ = 1) ∧
    (∀ v ∈ V, ∀ u ∈ F, ⟪v,u⟫ ≤ a) ∧
    (∀ v ∈ V, ∃ u ∈ F, ⟪v,u⟫ = a) ∧
    (∀ z, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = o+b • v) →
      ∃ u ∈ F, a*dist z o < ⟪z-o,u⟫) := by
  have wedge := fun v hv => select_wedge fv count neg unitV angles k0 k1 sq eq (v := v) hv
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v hv q small
    obtain ⟨w,hw,_,_,vw,_,_,b⟩ := wedge v hv q
    exact ⟨w,hw,vw,lt_of_not_ge fun h => small.not_ge (b h).1⟩
  · intro v hv
    obtain ⟨w,hw,_,_,vw,_⟩ := wedge v hv v
    exact ⟨w,hw,vw⟩
  · intro u hu
    obtain ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩ := (defF u).mp hu
    exact normal_unit pa eq (unitV _ hv) (unitV _ hw) (unitV _ hx) vw vx wx
  · intro z hz u hu
    obtain ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩ := (defF u).mp hu
    exact normal_upper unitV angles (by linarith) (by linarith) pa eq hz hv hw hx vw vx wx
  · intro v hv
    obtain ⟨w,hw,x,hx,vw,vx,wx,_⟩ := wedge v hv v
    exact ⟨_,(defF _).mpr ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩,
      normal_hits pa eq (unitV _ hv) vw vx⟩
  intro z off
  have n := (Set.ncard_pos fv).mp (by omega)
  obtain ⟨v,hv,maxv⟩ := Set.exists_max_image V (fun t => ⟪z-o,t⟫) fv n
  obtain ⟨w,hw,x,hx,vw,vx,wx,res⟩ := wedge v hv (z-o)
  rcases (res (maxv _ hw)).2 with ⟨b,pb,d⟩|d
  · exact (off ⟨v,hv,b,pb,by rw [← d,add_comm,sub_add_cancel]⟩).elim
  refine ⟨_,(defF _).mpr ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩,?_⟩
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 3*a)).mp
  rw [dist_eq_norm,normal_value _ pa]
  exact d

end

section

variable {X : Set E3} {r : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} {v x y a : E3}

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

lemma first_partner (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (m : x ∈ X) (b : x ∉ kernel X 1) :
    ∃ y, x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
      ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x := by
  obtain ⟨A,h,k⟩ : ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) := by
    by_contra! e
    exact b ⟨m,e⟩
  obtain ⟨v,d⟩ : ∃ v, A v ≠ v := by
    by_contra! e
    have q : A = 1 := by ext z : 1; exact e z
    apply k
    rw [q,orderOf_one]
    simp
  let u := ‖A v-v‖⁻¹ • (A v-v)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr d)
  have hu' (w : E3) (e : A w = w) : ⟪u,w⟫ = 0 := by
    unfold u
    rw [real_inner_smul_left,inner_sub_left,← e,A.inner_map_map,e,sub_self,mul_zero]
  have j : ∃ y ∈ X, A (y-x) ≠ y-x ∧ dist y (x+u) ≤ 1 := by
    apply limit_probe pack
    intro ε p
    obtain ⟨y,hy,n⟩ := cover (x+u+ε • u)
    rw [Metric.mem_closedBall] at n
    refine ⟨y,hy,?_,?_⟩
    · intro e
      have z := pow_le_pow_left₀ dist_nonneg n 2
      rw [add_assoc x,show u+ε • u = (1+ε) • u by rw [add_smul,one_smul],dist_eq_norm,← sub_sub,
        norm_sub_sq_real,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,
        inner_smul_right,real_inner_comm u,hu' (y-x) e] at z
      nlinarith [sq_nonneg ‖y-x‖]
    apply (dist_triangle y (x+u+ε • u) (x+u)).trans
    apply add_le_add n
    rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_eq_abs,abs_of_pos p,hu,mul_one]
  obtain ⟨y,hy,e,p⟩ := j
  refine ⟨y,m,hy,?_,A,h,k,e⟩
  have f : dist (x+u) x = 1 := by rw [dist_comm,dist_self_add_right,hu]
  linarith only [dist_triangle y (x+u) x,p,f]


/-- Penalized selection from a putative hole, on the scale R = 1.
The sublevel used for minimization is finite even if X is unbounded. -/
lemma marked_minimum (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    {t : ℝ} (ht' : 0 < t) (absent : ¬ (kernel X 1 ∩ Metric.closedBall a (2*t+30)).Nonempty) :
    let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∃ x y, mark x y ∧ (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) ∧
    (∀ u v, mark u v → t*dist y x ≤ dist u x + t*dist v u) := by
  have clear (z : E3) (d : dist z a ≤ 2*t+30) : z ∉ kernel X 1 :=
    fun k => absent ⟨z,k,Metric.mem_closedBall.mpr d⟩
  obtain ⟨w,hw,dw⟩ := cover a
  rw [Metric.mem_closedBall] at dw
  obtain ⟨z,q⟩ := first_partner pack cover hw (clear w (by linarith))
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  let J (p : E3 × E3) : ℝ := dist p.1 a + t*dist p.2 p.1
  let S := {p : E3 × E3 | mark p.1 p.2 ∧ J p ≤ 2*t+1}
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
  have free (z : E3) (_hz : z ∈ X) (d : dist z x ≤ 20) : z ∉ kernel X 1 :=
    clear z (by linarith only [dist_triangle z x a,hx,d])
  have sharp (u v : E3) (edge : mark u v) : t*dist y x ≤ dist u x+t*dist v u := by
    have h : J (x,y) ≤ J (u,v) := by
      rcases le_total (J (u,v)) (2*t+1) with h|h
      · exact minim (u,v) ⟨edge,h⟩
      exact p.trans h
    change dist x a+t*dist y x ≤ dist u a+t*dist v u at h
    linarith only [h,dist_triangle u x a]
  exact ⟨x,y,k,free,sharp⟩

end

section

/- Scaling is adapted from delone-set-crystalline-kernel-conjecture.R1
   (open-math-agents). We only need positivity and scaling, since we do
   not restrict the packing radius or require minimality after rescaling. -/
private lemma covering_radius_pos {X : Set E3} {r R : ℝ}
    (hpack : IsPackingRadius X r) (hcov : IsCoveringRadius X R) : 0 < R := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · obtain ⟨y, _, hy⟩ := hcov 0
    rw [Metric.mem_closedBall] at hy
    linarith [dist_nonneg (x := y) (y := 0)]
  · have hmem : ∀ a : E3, a ∈ X := fun a => by
      obtain ⟨y, hyX, hy⟩ := hcov a
      rw [Metric.mem_closedBall, dist_le_zero] at hy
      rwa [← hy]
    let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (r / 2)
    have hnorm : ‖e0‖ = r / 2 := by
      simp [e0]; exact hpack.1.le
    have h0 : (0 : E3) ∈ X ∩ Metric.ball 0 r := ⟨hmem 0, by simp [hpack.1]⟩
    have he : e0 ∈ X ∩ Metric.ball 0 r := ⟨hmem e0, by
      rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith [hpack.1]⟩
    have heq : e0 = 0 := hpack.2 0 he h0
    have : r / 2 = 0 := by rw [← hnorm, heq, norm_zero]
    linarith [hpack.1]

private lemma scale_packing {X : Set E3} {r c : ℝ} (hc : 0 < c)
    (hpack : IsPackingRadius X r) :
    IsPackingRadius ((fun y => c • y) '' X) (c * r) := by
  refine ⟨mul_pos hc hpack.1, fun a => ?_⟩
  rintro _ ⟨⟨x, hxX, rfl⟩, hxball⟩ _ ⟨⟨y, hyX, rfl⟩, hyball⟩
  rw [Metric.mem_ball] at hxball hyball
  have hx' : x ∈ X ∩ Metric.ball (c⁻¹ • a) r := by
    refine ⟨hxX, ?_⟩
    rw [Metric.mem_ball]
    have : dist x (c⁻¹ • a) = c⁻¹ * dist (c • x) a := by
      rw [dist_eq_norm, dist_eq_norm, show c • x - a = c • (x - c⁻¹ • a) by
        rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    rw [this]
    have := mul_lt_mul_of_pos_left hxball (inv_pos.mpr hc)
    rwa [inv_mul_cancel_left₀ hc.ne'] at this
  have hy' : y ∈ X ∩ Metric.ball (c⁻¹ • a) r := by
    refine ⟨hyX, ?_⟩
    rw [Metric.mem_ball]
    have : dist y (c⁻¹ • a) = c⁻¹ * dist (c • y) a := by
      rw [dist_eq_norm, dist_eq_norm, show c • y - a = c • (y - c⁻¹ • a) by
        rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    rw [this]
    have := mul_lt_mul_of_pos_left hyball (inv_pos.mpr hc)
    rwa [inv_mul_cancel_left₀ hc.ne'] at this
  rw [hpack.2 (c⁻¹ • a) hx' hy']

private lemma scale_covering {X : Set E3} {R c : ℝ} (hc : 0 < c)
    (hcov : IsCoveringRadius X R) :
    IsCoveringRadius ((fun y => c • y) '' X) (c * R) := by
  intro a
  obtain ⟨x, hxX, hxb⟩ := hcov (c⁻¹ • a)
  rw [Metric.mem_closedBall] at hxb
  refine ⟨c • x, ⟨x, hxX, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall]
  have : dist (c • x) a = c * dist x (c⁻¹ • a) := by
    rw [dist_eq_norm, dist_eq_norm, show c • x - a = c • (x - c⁻¹ • a) by
      rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
  rw [this]
  exact mul_le_mul_of_nonneg_left hxb hc.le

private lemma scale_kernel {X : Set E3} {R c : ℝ} (hc : 0 < c) {x : E3}
    (hx : c • x ∈ kernel ((fun y => c • y) '' X) (c * R)) : x ∈ kernel X R := by
  have hxX : x ∈ X := by
    obtain ⟨y, hyX, hy⟩ := hx.1
    have : y = x := smul_right_injective E3 hc.ne' hy
    rwa [← this]
  refine ⟨hxX, fun A ⟨hdet, hstab⟩ => ?_⟩
  refine hx.2 A ⟨hdet, ?_⟩
  ext z
  constructor
  · rintro ⟨w, ⟨⟨u, huX, rfl⟩, hwball⟩, rfl⟩
    rw [Metric.mem_closedBall] at hwball
    have huball : u ∈ cluster X x (2 * R) := by
      refine ⟨huX, ?_⟩
      rw [Metric.mem_closedBall]
      have : dist (c • u) (c • x) = c * dist u x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this] at hwball
      nlinarith
    have hAu : about x A u ∈ cluster X x (2 * R) := by
      rw [← hstab]; exact ⟨u, huball, rfl⟩
    have heq : about (c • x) A (c • u) = c • about x A u := by
      unfold about
      rw [← smul_sub, map_smul, smul_add]
    rw [heq]
    refine ⟨⟨about x A u, hAu.1, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have : dist (c • about x A u) (c • x) = c * dist (about x A u) x := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    rw [this]
    have := Metric.mem_closedBall.mp hAu.2
    nlinarith
  · rintro ⟨⟨v, hvX, rfl⟩, hvball⟩
    rw [Metric.mem_closedBall] at hvball
    have hvd : v ∈ cluster X x (2 * R) := by
      refine ⟨hvX, ?_⟩
      rw [Metric.mem_closedBall]
      have : dist (c • v) (c • x) = c * dist v x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this] at hvball
      nlinarith
    rw [← hstab] at hvd
    obtain ⟨u, hucl, rfl⟩ := hvd
    refine ⟨c • u, ⟨⟨u, hucl.1, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall]
      have : dist (c • u) (c • x) = c * dist u x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this]
      have := Metric.mem_closedBall.mp hucl.2
      nlinarith
    · unfold about
      dsimp only
      rw [← smul_sub, map_smul, smul_add]


lemma unscale {C : ℝ}
    (uniform : ∀ (Y : Set E3) (s : ℝ), IsPackingRadius Y s → IsCoveringRadius Y 1 →
      ∀ a : E3, (kernel Y 1 ∩ Metric.closedBall a C).Nonempty)
    (X : Set E3) (r R : ℝ) (hpack : IsPackingRadius X r) (hcov : IsCoveringRadius X R)
    (a : E3) : (kernel X R ∩ Metric.closedBall a (C * R)).Nonempty := by
  have hRpos : 0 < R := covering_radius_pos hpack hcov
  let Y : Set E3 := (fun y => R⁻¹ • y) '' X
  have hYpack : IsPackingRadius Y (r / R) := by
    have := scale_packing (inv_pos.mpr hRpos) hpack
    simpa [Y, div_eq_inv_mul] using this
  have hYcov : IsCoveringRadius Y 1 := by
    have := scale_covering (inv_pos.mpr hRpos) hcov
    simpa [Y, inv_mul_cancel₀ hRpos.ne'] using this
  obtain ⟨y, hyK, hyB⟩ := uniform Y (r / R) hYpack hYcov (R⁻¹ • a)
  have hxK : R • y ∈ kernel X R := by
    have := scale_kernel (X := X) (R := R) (inv_pos.mpr hRpos) (x := R • y)
    have h1eq : R⁻¹ • (R • y) = y := inv_smul_smul₀ hRpos.ne' y
    have h2eq : R⁻¹ * R = 1 := inv_mul_cancel₀ hRpos.ne'
    exact this (by simpa [Y, h1eq, h2eq] using hyK)
  refine ⟨R • y, hxK, ?_⟩
  rw [Metric.mem_closedBall]
  have hdist : dist (R • y) a = R * dist y (R⁻¹ • a) := by
    rw [dist_eq_norm, dist_eq_norm, show R • y - a = R • (y - R⁻¹ • a) by
      rw [smul_sub, smul_inv_smul₀ hRpos.ne'], norm_smul, Real.norm_of_nonneg hRpos.le]
  rw [hdist]
  exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hyB) hRpos.le |>.trans_eq (mul_comm _ _)

end

section

variable {X V : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v w o : E3} {k p r : ℝ}

/-- An inner turn permutes the directions because it preserves adjacent
vertices and commutes with negation. -/
lemma rotates_vertices (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (shell : ∀ u ∈ V, o+p • u ∈ X) (hv : v ∈ V) (k0 : 447/1000 ≤ k)
    (h : A ∈ localRotations X 1 (o+p • v)) (axis : A v = v)
    (j : ℕ) (w : E3) (hw : w ∈ V) : (A^j) w ∈ V := by
  have near (u : E3) (hu : u ∈ V) (d : k ≤ ⟪v,u⟫) : (A^j) u ∈ V := by
    have du : dist u v ≤ 6/5 := by
      have m : dist u v ^ 2 = 2-2*⟪v,u⟫ := by
        rw [dist_comm,dist_eq_norm,norm_sub_sq_real,unitV _ hv,unitV _ hu]; ring
      nlinarith only [m,k0,d,sq_nonneg (dist u v-6/5)]
    have site := pull_move pp bp h j u (shell _ hu) du
    rw [map_sub,pow_point A axis j,add_sub_cancel] at site
    have n : ‖(A^j) u‖ = 1 := by rw [(A^j).norm_map,unitV _ hu]
    obtain ⟨y,hy,eq⟩ := expressed_on_ray unitV (in_unit_ball pp rays) site n.le
    rw [n,one_smul] at eq
    exact eq.symm ▸ hy
  have handle (u : E3) (hu : u ∈ V) (d : ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = k) : (A^j) u ∈ V := by
    rcases d with d|d
    · rw [parallel_unit (unitV _ hv) (unitV _ hu) d,pow_point A axis j]
      exact hv
    exact near _ hu d.ge
  rcases angles _ hv _ hw with m|m|m|m
  · exact handle _ hw (Or.inl m)
  · have t := neg _ (handle (-w) (neg _ hw) (Or.inl (by rw [inner_neg_right,m,neg_neg])))
    rwa [map_neg,neg_neg] at t
  · exact handle _ hw (Or.inr m)
  have t := neg _ (handle (-w) (neg _ hw) (Or.inr (by rw [inner_neg_right,m,neg_neg])))
  rwa [map_neg,neg_neg] at t

lemma inner_guards (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (star : ∀ v ∈ V, ∀ q : E3, ⟪q,v⟫ < 794/1000 * ‖q‖ →
      ∃ w ∈ V, ⟪v,w⟫ = k ∧ ⟪q,v⟫ < ⟪q,w⟫)
    (adj : ∀ v ∈ V, ∃ w ∈ V, ⟪v,w⟫ = k)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X)
    (shell : ∀ w ∈ V, o+p • w ∈ X) (ox : dist o x ≤ 2)
    (clear : ∀ y ∈ X, dist y x ≤ 20 → y ∉ kernel X 1) (v : E3) (hv : v ∈ V) :
    ∃ B ∈ localRotations X 1 (o+p • v), B v = v ∧ orderOf B = 5 ∧
      ∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V := by
  have d : dist (o+p • v) o = p := by
    rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg pp.le,unitV _ hv,mul_one]
  have no := clear _ (shell _ hv)
    (by linarith only [dist_triangle (o+p • v) o x,ox,bp,d])
  obtain ⟨B,h,bad⟩ : ∃ B ∈ localRotations X 1 (o+p • v),
      orderOf B ∉ ({1,2,3,4,6} : Set ℕ) := by
    by_contra! good
    exact no ⟨shell _ hv,good⟩
  have axis := lock_axis k0 k1 unitV angles star pp bp rays expand shell hv h bad
  obtain ⟨w,hw,vw⟩ := adj v hv
  exact ⟨B,h,axis,radial_turn_five fv count neg unitV pp bp rays shell hv hw vw k0 k1 h bad axis,
    rotates_vertices neg unitV angles pp bp rays shell hv k0 h axis⟩

end

section

variable {V F X : Set E3} {q : ℝ} {o x : E3}

lemma normalized_site (o : E3) (pq : 0 < q) (w : E3) : ∃ y : E3, w = o+q • y :=
  ⟨q⁻¹ • (w-o),by rw [smul_inv_smul₀ pq.ne',add_sub_cancel]⟩

lemma normalized_norm (o : E3) (pq : 0 < q) (w : E3) : dist (o+q • w) o = q*‖w‖ := by
  rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg pq.le]

lemma normalized_off (o : E3) (pq : 0 < q) (w : E3) :
    (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ o+q • w = o+b • v) ↔
    (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ w = b • v) := by
  constructor
  · rintro ⟨v,hv,b,pb,e⟩
    have d : q • w = b • v := add_left_cancel e
    exact ⟨v,hv,q⁻¹*b,by positivity,by rw [mul_smul,← d,inv_smul_smul₀ pq.ne']⟩
  rintro ⟨v,hv,b,pb,rfl⟩
  exact ⟨v,hv,q*b,by positivity,by rw [mul_smul]⟩

lemma normalized_about (o z y : E3) (q : ℝ) (A : E3 ≃ₗᵢ[ℝ] E3) :
    about (o+q • z) A (o+q • y) = o+q • about z A y := by
  unfold about
  rw [add_sub_add_left_eq_sub,← smul_sub,map_smul,add_assoc,← smul_add]

lemma normalized_finite (pack : IsPackingRadius X q) (o : E3) {s : ℝ} (ps : 0 < s) (z : E3) :
    {y : E3 | o+s • y ∈ X ∧ ‖y‖ = ‖z‖}.Finite := by
  refine ((finite_part pack o (s*‖z‖)).image (fun w => s⁻¹ • (w-o))).subset ?_
  rintro y ⟨hy,e⟩
  refine ⟨o+s • y,⟨hy,Metric.mem_closedBall.mpr ?_⟩,?_⟩
  · rw [normalized_norm o ps,e]
  change s⁻¹ • ((o+s • y)-o) = y
  rw [add_sub_cancel_left,inv_smul_smul₀ ps.ne']

end

section

variable {X V F : Set E3} {q a p h k r : ℝ} {o x z : E3}

lemma radius_transport (pq : 0 < q) (h1 : q*h ≤ 1)
    (guards : ∀ v ∈ V, ∃ B ∈ localRotations X 1 (o+(q*p) • v), B v = v ∧ orderOf B = 5 ∧
      ∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V) (z : E3) :
    let S := {y : E3 | o+q • y ∈ X ∧ ‖y‖ = ‖z‖}
    (∀ v ∈ V, ∃ B : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det B.toLinearMap = 1 ∧
      B v = v ∧ orderOf B = 5 ∧
      (∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V) ∧
      (∀ y ∈ S, dist y (p • v) ≤ 2*h → ∀ j : ℕ, (B^j) y ∈ S)) := by
  intro S v hv
  obtain ⟨B,hB,bv,ord,perm⟩ := guards v hv
  refine ⟨B,hB.1,bv,ord,perm,?_⟩
  rw [mul_smul] at hB
  intro y hy d j
  have l : dist (o+q • y) (o+q • p • v) ≤ 2 := by
    rw [dilated_dist _ _ _ pq]
    linarith only [mul_le_mul_of_nonneg_left d pq.le,h1]
  have m := (steps hB hy.1 l j).1
  rw [normalized_about] at m
  have e : about (p • v) (B^j) y = (B^j) y := by
    unfold about
    rw [map_sub,map_smul,pow_point B bv j,add_sub_cancel]
  rw [e] at m
  exact ⟨m,by rw [(B^j).norm_map,hy.2]⟩

/-- Select a noncentral tie whenever possible. This is needed only
for the boundary configuration where a central tie creates another tie. -/
lemma prefer_noncentral (X : Set E3) (P : E3 → Prop) (o : E3) (q h : ℝ)
    (tie : ∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h) :
    ∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h ∧
      (dist z o = q+h → ∀ y ∈ X, ¬ P y → ∀ f ∈ F, dist y (o+q • f) = h → dist y o = q+h) := by
  by_cases has : ∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h ∧ dist z o ≠ q+h
  · obtain ⟨z,hz,u,hu,off,hit,ne⟩ := has
    exact ⟨z,hz,u,hu,off,hit,fun e => (ne e).elim⟩
  obtain ⟨z,hz,u,hu,off,hit⟩ := tie
  exact ⟨z,hz,u,hu,off,hit,fun _ y hy dy f hf m => by
    by_contra ne; exact has ⟨y,hy,f,hf,dy,m,ne⟩⟩

lemma outer_turn (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (ox : dist o x ≤ 2) (clear : ∀ y ∈ X, dist y x ≤ 20 → y ∉ kernel X 1)
    (pq : 0 < q) (bq : q ≤ 5/3) (bh : h ≤ 1) (hz : z ∈ X)
    {u : E3} (nu : ‖u‖ = 1) (hit : dist z (o+q • u) = h) :
    ∃ A ∈ localRotations X 1 z, 0 < orderOf A ∧ orderOf A ∉ ({1,2,3,4,6} : Set ℕ) := by
  have e := normalized_norm o pq u
  rw [nu,mul_one] at e
  have b : dist z x ≤ 20 := by
    linarith only [ox,dist_triangle z o x,dist_triangle z (o+q • u) o,e,bq,bh,hit]
  obtain ⟨y,_,hy,d,A,g,bad,m⟩ := first_partner pack cover hz (clear _ hz b)
  exact ⟨A,g,finite_order pack g bad hy d m,bad⟩

end

section

variable {X V F : Set E3} {q a p h k r : ℝ} {o z : E3} {A : E3 ≃ₗᵢ[ℝ] E3}

set_option maxHeartbeats 600000 in
lemma finite_obstruction (obstruct : H4) (pack : IsPackingRadius X r)
    (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (sq : 5*k^2 = 1) (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (defF : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x))
    (pq : 0 < q) (pp : 0 < q*p) (ph : 0 ≤ q*h) (h1 : q*h ≤ 1) (short : q*h < q)
    (cost : (q*h)^2 = (q*p)^2 + q^2 - 2*q*(q*p)*a)
    (shell : ∀ v ∈ V, o+(q*p) • v ∈ X)
    (guards : ∀ v ∈ V, ∃ B ∈ localRotations X 1 (o+(q*p) • v), B v = v ∧ orderOf B = 5 ∧
      ∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V)
    (empty : ∀ y ∈ X, ∀ u ∈ F, q*h ≤ dist y (o+q • u))
    (root : ∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) →
      q*p < dist y o ∧ 2*a*q-q*p < dist y o)
    (hz : o+q • z ∈ X)
    (off : ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ o+q • z = o+b • v))
    (hit : ∃ u ∈ F, dist (o+q • z) (o+q • u) = q*h)
    (central : dist (o+q • z) o = q+q*h → ∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) →
      ∀ u ∈ F, dist y (o+q • u) = q*h → dist y o = q+q*h)
    (hA : A ∈ localRotations X 1 (o+q • z)) (pos : 0 < orderOf A)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) : False := by
  let S := {y : E3 | o+q • y ∈ X ∧ ‖y‖ = ‖z‖}
  let line (y : E3) := ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = b • v
  have p0 : 0 < p := pos_of_mul_pos_right pp pq.le
  have h0 : 0 ≤ h := nonneg_of_mul_nonneg_right ph pq
  have sh : h < 1 := (mul_lt_mul_iff_right₀ pq).mp (by rwa [mul_one])
  have co : h^2 = p^2+1-2*p*a := by
    apply mul_left_cancel₀ (pow_ne_zero 2 pq.ne')
    linear_combination cost
  have balls (y : E3) (hy : o+q • y ∈ X) (u : E3) (hu : u ∈ F) : h ≤ dist y u := by
    have m := empty _ hy _ hu
    rw [dilated_dist _ _ _ pq] at m
    exact (mul_le_mul_iff_right₀ pq).mp m
  have roots (y : E3) (hy : o+q • y ∈ X) (dy : ¬ line y) :
      p < ‖y‖ ∧ 2*a-p < ‖y‖ := by
    obtain ⟨l,s⟩ := root _ hy (fun e => dy ((normalized_off o pq y).mp e))
    rw [normalized_norm o pq] at l s
    exact ⟨(mul_lt_mul_iff_right₀ pq).mp l,
      (mul_lt_mul_iff_right₀ pq).mp (by linarith only [s])⟩
  have dz : ¬ line z := fun g => off ((normalized_off o pq z).mpr g)
  have step := obstruct V k a pk sq pa eq fv count neg unitV angles
  have Fsame : F = {u | ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)} := Set.ext defF
  obtain ⟨u,hu,hit⟩ := hit
  rw [dilated_dist _ _ _ pq] at hit
  have tie : dist z u = h := mul_left_cancel₀ pq.ne' hit
  subst F
  refine step p h p0 h0 sh co z dz (roots z hz dz).1 (roots z hz dz).2
    (balls z hz) ⟨u,hu,tie⟩ S (normalized_finite pack o pq z) ⟨hz,rfl⟩
    (fun _ hy => hy.2) (radius_transport pq h1 guards z) A hA.1 pos bad ?_
  intro y m d j w
  have hy : o+q • y ∈ X := by
    rcases m with m|⟨v,hv,rfl⟩
    · exact m.1
    rw [← mul_smul]
    exact shell _ hv
  have db : dist (o+q • y) (o+q • z) ≤ 2 := by
    rw [dilated_dist _ _ _ pq]
    linarith only [mul_le_mul_of_nonneg_left d pq.le,h1]
  have hw : o+q • w ∈ X := by
    have c := (steps hA hy db j).1
    rw [normalized_about] at c
    exact c
  refine ⟨balls w hw,fun nw => ⟨(roots w hw nw).1,(roots w hw nw).2,?_⟩⟩
  intro cen f hf tied
  have ce : dist (o+q • z) o = q+q*h := by rw [normalized_norm o pq,cen]; ring
  have df : dist (o+q • w) (o+q • f) = q*h := by rw [dilated_dist _ _ _ pq,tied]
  have res := central ce _ hw (fun g => nw ((normalized_off o pq w).mp g)) f hf df
  rw [normalized_norm o pq] at res
  exact mul_left_cancel₀ pq.ne' (by linarith only [res])

end

section

variable {X V : Set E3} {s a k r : ℝ} {o x : E3}

lemma kappa_bounds (pk : 0 < k) (sq : 5*k^2 = 1) :
    447/1000 ≤ k ∧ k ≤ 448/1000 := by
  constructor
  · by_contra! h
    nlinarith only [sq,pow_lt_pow_left₀ h pk.le (by decide : (2:ℕ) ≠ 0)]
  by_contra! h
  nlinarith only [sq,pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]

set_option maxHeartbeats 600000 in
theorem after_shell (obstruct : H4)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (clear : ∀ y ∈ X, dist y x ≤ 20 → y ∉ kernel X 1)
    (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (sq : 5*k^2 = 1) (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (ox : dist o x ≤ 2) (ps : 0 < s) (init : ∀ v ∈ V, o+s • v ∈ X)
    (gap : ∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X) : False := by
  let F : Set E3 := {u | ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)}
  let P (y : E3) := (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
  have df : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x) := fun _ => Iff.rfl
  obtain ⟨k0,k1⟩ := kappa_bounds pk sq
  have ca : a ≤ 4/5 := by
    by_contra! h
    nlinarith only [eq,k1,pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨star,adj,unitF,dual,touch,strong⟩ :=
    dual_geometry fv count neg unitV angles k0 k1 sq pa eq df o
  obtain ⟨v,hv⟩ := (Set.ncard_pos fv).mp (by omega)
  obtain ⟨p,q,h,pp,bp,pq,bq,ph,h1,short,cost,hp,empty,tie,root⟩ :=
    first_contact pack cover o P (fun _ h => h) unitV (normal_finite fv df) unitF pa ca
      dual touch strong ps ⟨v,hv,init v hv⟩ gap
  have shell := expand p pp bp hp
  have rays : ∀ y ∈ X, dist y o ≤ p → P y := by
    intro y hy d
    by_contra no
    exact d.not_gt (root _ hy no).1
  have guards := inner_guards fv count neg unitV angles k0 k1 star adj pp bp rays expand
    shell ox clear
  obtain ⟨z,hz,u,hu,off,hit,central⟩ := prefer_noncentral X P o q h tie
  obtain ⟨A,hA,pos,bad⟩ := outer_turn pack cover ox clear pq bq h1 hz (unitF _ hu) hit
  obtain ⟨p',rfl⟩ : ∃ b : ℝ, p = q*b := ⟨p/q,(mul_div_cancel₀ _ pq.ne').symm⟩
  obtain ⟨h',rfl⟩ : ∃ b : ℝ, h = q*b := ⟨h/q,(mul_div_cancel₀ _ pq.ne').symm⟩
  obtain ⟨z',rfl⟩ := normalized_site o pq z
  exact finite_obstruction obstruct pack fv count neg unitV angles pk sq pa eq df pq pp ph h1
    short cost shell guards empty root hz off ⟨u,hu,hit⟩ central hA pos bad

end

section

lemma normalized_result (two_way : H1) (rings : H2) (single : H3) (exterior : H4)
    (X : Set E3) (r : ℝ) (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (u : E3) : (kernel X 1 ∩ Metric.closedBall u (2*10^9+30)).Nonempty := by
  by_contra missing
  let t : ℝ := 10^9
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  obtain ⟨x,y,xy,clear,sharp⟩ := marked_minimum pack cover (t := t) (by norm_num [t]) missing
  have seed : ∃ (o : E3) (V : Set E3) (s k a : ℝ),
      0 < k ∧ 5*k^2 = 1 ∧ 0 < a ∧ 3*a^2 = 1+2*k ∧
      V.Finite ∧ V.ncard = 12 ∧ (∀ v ∈ V, -v ∈ V) ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) ∧
      dist o x ≤ 2 ∧ 0 < s ∧ (∀ v ∈ V, o+s • v ∈ X) ∧
      (∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o) ∧
      (∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) → ∀ v ∈ V, o+b • v ∈ X) := by
    by_cases reverse : ∃ z, dist z x = dist y x ∧ mark x z ∧ mark z x
    · obtain ⟨z,d,m,n⟩ := reverse
      have sharp' (v w : E3) (g : mark v w) : t*dist z x ≤ dist v x + t*dist w v := by
        rw [d]
        exact sharp v w g
      exact rings X r pack cover x z m clear sharp' n (two_way X r pack cover x z m clear sharp' n)
    exact single X r pack cover x y xy clear sharp (fun z dz a b => reverse ⟨z,dz,a,b⟩)
  obtain ⟨o,V,s,k,a,pk,sq,pa,eq,fv,count,neg,unitV,angles,ox,ps,init,gap,expand⟩ := seed
  exact after_shell exterior pack cover clear fv count neg unitV angles pk sq pa eq ox ps init gap expand

end

theorem main : H1 → H2 → H3 → H4 → (∃ k : ℝ, ∀ (X : Set E3) (r R : ℝ), IsPackingRadius X r → IsCoveringRadius X R →
    (∀ R', IsCoveringRadius X R' → R ≤ R') →
    ∀ a : E3, (kernel X R ∩ Metric.closedBall a (k * R)).Nonempty) := by
  intro two_way rings single exterior
  exact ⟨2*10^9+30,fun X r R pack cover _ a =>
    unscale (normalized_result two_way rings single exterior) X r R pack cover a⟩

end OMA.R_delone_set_crystalline_kernel_conjecture_R3

namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

namespace Seed

section

variable {A B : Rot} {u v w : E3} {k : ℝ}

lemma five_range (dir : direct A) (ord : orderOf A = 5) (m : A w ≠ w) :
    (Set.range (fun i : Fin 5 => (A^i.val) w)).ncard = 5 := by
  have one := pentagon_index (x := (0 : E3)) (y := w) dir (order_not_allowed ord) ord
    (by simpa only [sub_zero] using m)
  simp only [about,zero_add,sub_zero] at one
  rw [Set.ncard_range_of_injective one,Nat.card_fin]

lemma slot_pair {t c : ℝ} (sq : 5*k^2 = 1) (ct : 4*c^2+2*c-1 = 0)
    (expr : c*(1-k^2) = t-k*k) : t = k ∨ t = -k := by
  have h : 4*c = 5*t-1 := by
    linear_combination 5 * expr + (c-1)*sq
  have z : (t-k)*(t+k) = 0 := by
    linear_combination 4/25 * ct - 1/25 * (4*c + 5*t + 1) * h - 1/5 * sq
  rcases mul_eq_zero.mp z with z|z
  · exact Or.inl (sub_eq_zero.mp z)
  exact Or.inr (eq_neg_of_add_eq_zero_left z)

lemma five_angle (dir : direct B) (ord : orderOf B = 5)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (axis : B u = u) (dot : ⟪v,u⟫ = k)
    (sq : 5*k^2 = 1) : ⟪B v,v⟫ = k ∨ ⟪B v,v⟫ = -k := by
  have norm := flat_sq nu v
  rw [dot,nv,one_pow] at norm
  have nf : flat u v ≠ 0 := by
    intro e
    rw [e,norm_zero] at norm
    linarith only [norm,sq]
  have t := turning dir (order_not_allowed ord) ord (unit_ne nu) axis (flat_orth nu v) nf
  have h := cosine_eq B nf
  rw [norm,flat_map B axis,flat_ip nu,fixed_inner B axis,dot] at h
  exact slot_pair sq t h

lemma orbit_angle (dir : direct B) (ord : orderOf B = 5)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (axis : B u = u) (dot : ⟪v,u⟫ = k)
    (sq : 5*k^2 = 1) (i j : ℕ) :
    ⟪(B^i) v,(B^j) v⟫ = 1 ∨ ⟪(B^i) v,(B^j) v⟫ = k ∨ ⟪(B^i) v,(B^j) v⟫ = -k := by
  have step (i j : ℕ) (h : i ≤ j) :
      ⟪(B^j) v,(B^i) v⟫ = 1 ∨ ⟪(B^j) v,(B^i) v⟫ = k ∨ ⟪(B^j) v,(B^i) v⟫ = -k := by
    have e : ⟪(B^j) v,(B^i) v⟫ = ⟪(B^(j-i)) v,v⟫ := by
      rw [← (B^i).inner_map_map ((B^(j-i)) v) v]
      change _ = ⟪((B^i)*(B^(j-i))) v,_⟫
      rw [← pow_add,Nat.add_sub_of_le h]
    rw [e]
    by_cases n : B^(j-i) = 1
    · left
      rw [n]; exact OMA.R_delone_set_crystalline_kernel_conjecture_R3.unit_pair nv
    exact Or.inr (five_angle (direct_power dir _) (power_five ord n) nu nv
      (pow_point B axis _) dot sq)
  rcases le_total j i with h|h
  · exact step j i h
  rw [real_inner_comm ((B^j) v) ((B^i) v)]
  exact step i j h

end

section

/-- Six equiangular lines, with both unit representatives of each line. -/
structure Frame (V : Set E3) (k : ℝ) : Prop where
  pos : 0 < k
  sq : 5*k^2 = 1
  fin : V.Finite
  count : V.ncard = 12
  neg : ∀ z ∈ V, -z ∈ V
  unit : ∀ z ∈ V, ‖z‖ = 1
  angles : ∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k

variable {A B : Rot} {u v w x : E3} {V T X : Set E3} {k d : ℝ}

lemma full_frame (pk : 0 < k) (sq : 5*k^2 = 1)
    (ft : T.Finite) (cnt : T.ncard = 6) (nt : ∀ z ∈ T, ‖z‖ = 1)
    (above : ∀ z ∈ T, 0 < ⟪z,u⟫)
    (angles : ∀ z ∈ T, ∀ w ∈ T, ⟪z,w⟫ = 1 ∨ ⟪z,w⟫ = k ∨ ⟪z,w⟫ = -k) :
    Frame (T ∪ (fun z : E3 => -z) '' T) k := by
  have f := ft.image (fun z : E3 => -z)
  have dis : Disjoint T ((fun z : E3 => -z) '' T) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨y,hy,rfl⟩
    have b := above _ h
    rw [inner_neg_left] at b
    linarith only [b,above _ hy]
  refine ⟨pk,sq,ft.union f,?_,?_,?_,?_⟩
  · rw [Set.ncard_union_eq dis ft f,Set.ncard_image_of_injective T neg_injective,cnt]
  · rintro y (hy|⟨z,hz,rfl⟩)
    · exact Or.inr ⟨y,hy,rfl⟩
    rw [neg_neg]; exact Or.inl hz
  · rintro y (hy|⟨z,hz,rfl⟩)
    · exact nt _ hy
    rw [norm_neg,nt _ hz]
  rintro z (hz|⟨z,hz,rfl⟩) w (hw|⟨w,hw,rfl⟩)
  all_goals
    rcases angles _ hz _ hw with e|e|e <;> simp only [inner_neg_left,inner_neg_right,e,neg_neg]
    all_goals tauto

def top (u v : E3) (B : Rot) : Set E3 := insert u (Set.range (fun i : Fin 5 => (B^i.val) v))

lemma top_frame (dir : direct B) (ord : orderOf B = 5)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (axis : B u = u) (dot : ⟪v,u⟫ = k)
    (pk : 0 < k) (sq : 5*k^2 = 1) :
    Frame (top u v B ∪ (fun z : E3 => -z) '' top u v B) k := by
  let f := fun i : Fin 5 => (B^i.val) v
  have lat (i : Fin 5) : ⟪f i,u⟫ = k := (fixed_inner _ (pow_point B axis i.val) _).trans dot
  have lk : k < 1 := by linarith only [(OMA.R_delone_set_crystalline_kernel_conjecture_R3.kappa_bounds pk sq).2]
  have n : u ∉ Set.range f := by
    rintro ⟨i,e⟩
    have t := lat i
    rw [e,OMA.R_delone_set_crystalline_kernel_conjecture_R3.unit_pair nu] at t
    exact lk.ne t.symm
  have move := OMA.R_delone_set_crystalline_kernel_conjecture_R3.moves_adjacent (order_not_allowed ord) nu nv axis
    ((real_inner_comm _ _).trans dot) pk lk
  apply full_frame (u := u) pk sq ((Set.finite_range f).insert u)
  · rw [Set.ncard_insert_of_notMem n (Set.finite_range f)]
    exact congrArg (fun a : ℕ => a+1) (five_range dir ord move)
  · rintro z (rfl|⟨i,rfl⟩)
    · exact nu
    exact ((B^i.val).norm_map _).trans nv
  · rintro z (rfl|⟨i,rfl⟩)
    · rw [OMA.R_delone_set_crystalline_kernel_conjecture_R3.unit_pair nu]; norm_num
    exact lt_of_lt_of_eq pk (lat i).symm
  rintro z (rfl|⟨i,rfl⟩) w (rfl|⟨j,rfl⟩)
  · exact Or.inl (OMA.R_delone_set_crystalline_kernel_conjecture_R3.unit_pair nu)
  · exact Or.inr (Or.inl ((real_inner_comm _ _).trans (lat j)))
  · exact Or.inr (Or.inl (lat i))
  exact orbit_angle dir ord nu nv axis dot sq _ _

end

section

variable {A B : Rot} {u v w x y : E3} {V X : Set E3} {k r d : ℝ}

lemma from_poles (ico : Icosahedron X x u v B) (pd : 0 < d) (du : ‖u‖ = d) :
    ∃ (V : Set E3) (k : ℝ), Frame V k ∧ ∀ z ∈ V, x+d • z ∈ X := by
  let U := d⁻¹ • u
  let W := d⁻¹ • v
  have nu : ‖U‖ = 1 := by
    unfold U
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pd).le,du,inv_mul_cancel₀ pd.ne']
  have nw : ‖W‖ = 1 := by
    unfold W
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pd).le,ico.radius,du,inv_mul_cancel₀ pd.ne']
  have ax : B U = U := by unfold U;rw [map_smul,ico.axis]
  let k := ⟪W,U⟫
  have kp : 0 < k := by
    unfold k W U
    rw [real_inner_smul_left,inner_smul_right]
    exact mul_pos (inv_pos.mpr pd) (mul_pos (inv_pos.mpr pd) ico.angle.1)
  have sq : 5*k^2 = 1 := by
    have e := ico.angle.2
    rw [du] at e
    unfold k W U
    rw [real_inner_smul_left,inner_smul_right]
    field_simp
    linarith only [e]
  have pos : d • U = u := smul_inv_smul₀ pd.ne' _
  have eq (j : ℕ) : d • (B^j) W = (B^j) v := by
    rw [← map_smul,show d • W = v from smul_inv_smul₀ pd.ne' _]
  refine ⟨_,k,top_frame ico.proper ico.order nu nw ax rfl kp sq,?_⟩
  have half (z : E3) (hz : z ∈ top U W B) : x+d • z ∈ X ∧ x+ -(d • z) ∈ X := by
    rcases hz with h|⟨i,rfl⟩
    · rw [h,pos]; exact ico.poles
    change x+d • (B^i.val) W ∈ X ∧ x+ -(d • (B^i.val) W) ∈ X
    rw [eq];exact ico.rings i.val
  rintro z (hz|⟨a,ha,rfl⟩)
  · exact (half z hz).1
  rw [smul_neg]
  exact (half a ha).2

lemma centered (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (chosen : Best X x y (10^9))
    (single : ∀ z, dist z x = dist y x → edgePair X x z → ¬ edgePair X z x) :
    ∃ (V : Set E3) (k : ℝ), Frame V k ∧ ∀ z ∈ V, x+dist y x • z ∈ X := by
  rcases chosen.alternatives (by norm_num) pack cover with h|h|⟨v,B,ico⟩
  · exact (single y rfl chosen.pair h.2).elim
  · exact (single _ (opposite_dist x y) h.1.pair h.2).elim
  exact from_poles ico chosen.pair.pos (dist_eq_norm _ _).symm

lemma Frame.limits (f : Frame V k) : 447/1000 ≤ k ∧ k ≤ 448/1000 :=
  OMA.R_delone_set_crystalline_kernel_conjecture_R3.kappa_bounds f.pos f.sq

lemma Frame.lt_one (f : Frame V k) : k < 1 := by linarith only [f.limits.2]

lemma Frame.exists_point (f : Frame V k) : V.Nonempty :=
  (Set.ncard_pos f.fin).mp (by rw [f.count];decide)

lemma Frame.adjacent (f : Frame V k) (hu : u ∈ V) : ∃ w ∈ V, ⟪u,w⟫ = k := by
  have m := OMA.R_delone_set_crystalline_kernel_conjecture_R3.five_neighbors f.fin f.count f.neg f.unit f.angles hu
  have b : {w ∈ V | ⟪u,w⟫ = k}.Finite := f.fin.subset (fun _ h => h.1)
  exact (Set.ncard_pos b).mp (by omega)

end

section

variable {V : Set E3} {u v f : E3} {k a : ℝ}

lemma Frame.height (g : Frame V k) :
    ∃ a : ℝ, 0 < a ∧ 3*a^2 = 1+2*k ∧ 79/100 ≤ a ∧ a ≤ 4/5 := by
  let b := (1+2*k)/3
  have pb : 0 < b := by unfold b; linarith only [g.pos]
  have t := Real.sq_sqrt pb.le
  have p := Real.sqrt_pos.mpr pb
  have eq : 3*(Real.sqrt b)^2 = 1+2*k := by rw [t]; unfold b; ring
  refine ⟨Real.sqrt b,p,eq,?_,?_⟩
  · by_contra! h
    linarith only [eq,g.limits.1,pow_lt_pow_left₀ h p.le (by decide : (2:ℕ) ≠ 0)]
  by_contra! h
  linarith only [eq,g.limits.2,pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]

lemma Frame.star (g : Frame V k) (v : E3) (hv : v ∈ V) (q : E3)
    (ineq : ⟪q,v⟫ < 794/1000*‖q‖) : ∃ w ∈ V, ⟪v,w⟫ = k ∧ ⟪q,v⟫ < ⟪q,w⟫ := by
  obtain ⟨a,_,eq,_⟩ := g.height
  obtain ⟨w,hw,_,_,vw,_,_,b⟩ := OMA.R_delone_set_crystalline_kernel_conjecture_R3.select_wedge g.fin g.count g.neg g.unit g.angles
    g.limits.1 g.limits.2 g.sq eq hv q
  exact ⟨w,hw,vw,lt_of_not_ge fun h => ineq.not_ge (b h).1⟩

lemma Frame.support (g : Frame V k) (q : E3) :
    ∃ v ∈ V, 794/1000*‖q‖ ≤ ⟪q,v⟫ := by
  obtain ⟨v,hv,b⟩ := Set.exists_max_image V (fun z => ⟪q,z⟫) g.fin g.exists_point
  refine ⟨v,hv,?_⟩
  by_contra! e
  obtain ⟨w,hw,_,lt⟩ := g.star v hv q e
  exact lt.not_ge (b w hw)

/-- A direction perpendicular to any vertex has support at most 0.9. -/
lemma Frame.perpendicular (g : Frame V k) (hu : u ∈ V) (nf : ‖f‖ = 1)
    (e : ⟪f,u⟫ = 0) (v : E3) (hv : v ∈ V) : ⟪f,v⟫ ≤ 9/10 := by
  have sq : 1/5 ≤ ⟪v,u⟫^2 := by
    rcases g.angles _ hv _ hu with h|h|h|h <;> rw [h] <;> linarith only [g.sq]
  have bd : ‖flat u v‖ ≤ 9/10 := by
    have l := flat_sq (g.unit _ hu) v
    rw [g.unit _ hv] at l
    by_contra! h
    linarith only [sq,l,pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  have t := real_inner_le_norm f (flat u v)
  rw [nf,one_mul] at t
  have m := t.trans bd
  rw [flat,inner_sub_right,inner_smul_right,e,mul_zero,sub_zero] at m
  exact m

lemma Frame.cross_vector (g : Frame V k) (hu : u ∈ V) :
    ∃ f : E3, ‖f‖ = 1 ∧ ⟪f,u⟫ = 0 ∧ ∀ v ∈ V, ⟪f,v⟫ ≤ 9/10 := by
  obtain ⟨v,hv,e⟩ := g.adjacent hu
  have m := flat_sq (g.unit _ hu) v
  rw [g.unit _ hv,real_inner_comm u v,e] at m
  have n : flat u v ≠ 0 := by
    intro h
    rw [h,norm_zero] at m
    linarith only [m,g.sq]
  have nz : ‖‖flat u v‖⁻¹ • flat u v‖ = 1 := norm_smul_inv_norm n
  have per : ⟪‖flat u v‖⁻¹ • flat u v,u⟫ = 0 := by
    rw [real_inner_smul_left,flat_orth (g.unit _ hu),mul_zero]
  exact ⟨_,nz,per,g.perpendicular hu nz per⟩

end

section

open Submodule
variable {A B : Rot} {X V : Set E3} {x y z v u w : E3} {k d : ℝ}

/-- A forbidden-order linear part fixes at most one line. -/
lemma pin (b : improperOrder A) (n : v ≠ 0) (hv : A v = v) (hu : A u = u) :
    ∃ c : ℝ, c • v = u := by
  apply mem_span_singleton.mp
  by_contra h
  exact b.two (sq_of_fixed n h hv hu)

lemma pin_transport (b : improperOrder A) (n : v ≠ 0) (hv : A v = v)
    (hu : A u = u) (e : B v = v) : B u = u := by
  obtain ⟨c,rfl⟩ := pin b n hv hu
  rw [map_smul,e]

lemma pinned_ray (b : improperOrder A) (nv : ‖v‖ = 1)
    (hv : A v = v) (hu : A u = u) (l : 0 ≤ ⟪u,v⟫) : u = ‖u‖ • v := by
  obtain ⟨c,rfl⟩ := pin b (unit_ne nv) hv hu
  rw [real_inner_smul_left,OMA.R_delone_set_crystalline_kernel_conjecture_R3.unit_pair nv,mul_one] at l
  rw [norm_smul,Real.norm_of_nonneg l,nv,mul_one]

lemma no_fixed_orbit (b : improperOrder A) (n : u ≠ 0) (hu : A u = u)
    (bu : A (B u) = B u) (d : direct B) (o : improperOrder B) : B u = u := by
  obtain ⟨c,eq⟩ := pin b n hu bu
  have h := congrArg norm eq
  rw [norm_smul,Real.norm_eq_abs,B.norm_map] at h
  have e := mul_right_cancel₀ (norm_ne_zero_iff.mpr n) (h.trans (one_mul _).symm)
  rcases (show c = 1 ∨ c = -1 by
    rcases abs_choice c with r|r <;> [left;right] <;> linarith only [e,r]) with p|p
  · rw [p,one_smul] at eq; exact eq.symm
  rw [p,neg_one_smul] at eq
  by_contra m
  exact move_twice d o m (by rw [← eq,map_neg,← eq,neg_neg])

lemma around_pole (x v : E3) (d : ℝ) (B : Rot) (e : B v = v) (z : E3) :
    about (x+d • v) B z = x+B (z-x) := by
  unfold about
  rw [← sub_sub,map_sub,map_smul,e,add_assoc,add_sub_cancel]

/-- A site strictly inside a centered shell is fixed at the center.
If an off-axis vertex also sees it, the radial turn at that vertex
would produce an orbit of fixed points. -/
lemma exclude_interior (best : Best X x y (10^9)) (g : hostile X x A)
    (mv : A v ≠ v) (h : hostile X (x+d • v) B) (ax : B v = v)
    (hz : z ∈ X) (inside : dist z x < dist y x) (near : dist z (x+d • v) ≤ 2) :
    z = x := by
  by_contra ne
  have n := sub_ne_zero.mpr ne
  have fixed := best.none_nearer (by norm_num) _ g _ hz inside
  have image := (local_step h.1 hz near).1
  rw [around_pole _ _ _ _ ax] at image
  have ds : dist (x+B (z-x)) x = dist z x := by
    rw [dist_comm,dist_self_add_right,B.norm_map,dist_eq_norm]
  have other := best.none_nearer (by norm_num) _ g _ image (ds.trans_lt inside)
  rw [add_sub_cancel_left] at other
  have bu := no_fixed_orbit g.2 n fixed other h.direct_ok h.2
  exact mv (pin_transport h.2 n bu ax fixed)

end

section

structure Center (X V : Set E3) (x y : E3) (A : Rot) (k d : ℝ) : Prop where
  best : Best X x y (10^9)
  noReverse : ∀ z, dist z x = dist y x → edgePair X x z → ¬ edgePair X z x
  g : hostile X x A
  frame : Frame V k
  sites : ∀ v ∈ V, x+d • v ∈ X
  length : dist y x = d

variable {X V : Set E3} {x y z u v : E3} {A B : Rot} {k d : ℝ}

lemma Center.pos (c : Center X V x y A k d) : 0 < d := c.length ▸ c.best.pair.pos
lemma Center.short (c : Center X V x y A k d) : d ≤ 2 := c.length ▸ c.best.pair.2.2.1

lemma Center.radius (c : Center X V x y A k d) (hv : v ∈ V) : dist (x+d • v) x = d := by
  rw [OMA.R_delone_set_crystalline_kernel_conjecture_R3.normalized_norm x c.pos,c.frame.unit _ hv,mul_one]

lemma Center.has_turn (c : Center X V x y A k d) (hv : v ∈ V) :
    ∃ B, hostile X (x+d • v) B :=
  at_bad (c.sites _ hv) (c.best.clear _ (c.sites _ hv) ((c.radius hv).trans_le c.short))

lemma Center.nonpolar (c : Center X V x y A k d) (hv : v ∈ V) (mv : A v ≠ v)
    (h : hostile X (x+d • v) B) : B v = v := by
  have near := (c.radius hv).trans_le c.short
  have hA : edgePair X x (x+d • v) := by
    refine ⟨c.best.pair.1,c.sites _ hv,near,A,c.g,?_⟩
    rw [add_sub_cancel_left,map_smul]
    exact fun m => mv (smul_right_injective E3 c.pos.ne' m)
  have b : B (x-(x+d • v)) = x-(x+d • v) := by
    by_contra m
    exact c.noReverse _ ((c.radius hv).trans c.length.symm) hA
      ⟨c.sites _ hv,c.best.pair.1,(dist_comm _ _).trans_le near,B,h,m⟩
  rw [← neg_sub,add_sub_cancel_left,map_neg,map_smul,neg_inj] at b
  exact smul_right_injective E3 c.pos.ne' b

lemma Center.visible_inside (c : Center X V x y A k d) (hv : v ∈ V) (mv : A v ≠ v)
    (hz : z ∈ X) (inside : dist z x < d) (near : dist z (x+d • v) ≤ 2) :
    z = x := by
  obtain ⟨B,h⟩ := c.has_turn hv
  exact exclude_interior c.best c.g mv h (c.nonpolar hv mv h) hz
    (inside.trans_eq c.length.symm) near

lemma Center.pin_near (c : Center X V x y A k d) (hv : v ∈ V)
    (h : hostile X (x+d • v) B) (axis : B v = v) (hz : z ∈ X)
    (short : dist z (x+d • v) ≤ 99/100*d) : B (z-x) = z-x := by
  have b : B (z-(x+d • v)) = z-(x+d • v) := by
    by_contra m
    have near : dist z (x+d • v) ≤ 2 := by linarith only [c.short,short]
    have t := c.best.sharp (x+d • v) z ⟨c.sites _ hv,hz,near,B,h,m⟩
    rw [c.length,c.radius hv] at t
    linarith only [t,short,c.pos]
  rw [← sub_sub,map_sub,map_smul,axis,sub_left_inj] at b
  exact b

end

section

variable {d r k : ℝ} {v z x f : E3}

lemma site_formula (z x : E3) (nv : ‖v‖ = 1) (d : ℝ) :
    dist z (x+d • v)^2 = ‖z-x‖^2+d^2-2*d*⟪z-x,v⟫ := by
  rw [dist_eq_norm,← sub_sub,norm_sub_sq_real,inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,nv]
  ring

lemma interior_close (pd : 0 < d) (nv : ‖v‖ = 1) (small : dist z x < d)
    (s : 794/1000*‖z-x‖ ≤ ⟪z-x,v⟫) : dist z (x+d • v) ≤ d := by
  rw [dist_eq_norm] at small
  by_contra! h
  nlinarith only [pow_lt_pow_left₀ h pd.le (by decide : (2:ℕ) ≠ 0),
    site_formula z x nv d,mul_le_mul_of_nonneg_left s pd.le,
    mul_le_mul_of_nonneg_left small.le (norm_nonneg (z-x)),mul_nonneg pd.le (norm_nonneg (z-x))]

lemma close_outside (pd : 0 < d) (nv : ‖v‖ = 1) (lo : d ≤ ‖z-x‖)
    (hi : ‖z-x‖ ≤ 127/100*d) (s : 794/1000*‖z-x‖ ≤ ⟪z-x,v⟫) :
    dist z (x+d • v) ≤ 99/100*d := by
  by_contra! h
  have e := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
  nlinarith only [e,site_formula z x nv d,mul_le_mul_of_nonneg_left s pd.le,
    mul_le_mul_of_nonneg_left hi (norm_nonneg (z-x)),mul_le_mul_of_nonneg_left lo pd.le,
    sq_nonneg d]

lemma normal_probe (nf : ‖f‖ = 1) (nv : ‖v‖ = 1) (e : ⟪f,v⟫ = 0)
    (p : 0 < ‖z‖) (s : 794/1000*‖z‖ ≤ ⟪z,v⟫)
    (m : 95/100*‖z‖ ≤ ⟪z,f⟫) : False := by
  have l := real_inner_le_norm z (f+v)
  have b : ‖f+v‖ ≤ 3/2 := by
    have t := norm_add_sq_real f v
    rw [nf,nv,e] at t
    by_contra! h
    linarith only [t,pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  rw [inner_add_right] at l
  linarith only [l,m,s,p,mul_le_mul_of_nonneg_left b p.le]

lemma probe_site {X : Set E3} (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (x : E3) (nf : ‖f‖ = 1) :
    ∃ z ∈ X, z ≠ x ∧ dist z x ≤ 2 ∧ ‖z-x‖^2 ≤ 2*⟪z-x,f⟫ := by
  have ex : ∃ z ∈ X, z ≠ x ∧ dist z (x+f) ≤ 1 := by
    apply limit_probe pack
    intro ε p
    obtain ⟨z,hz,m⟩ := cover (x+(1+ε) • f)
    rw [Metric.mem_closedBall] at m
    refine ⟨z,hz,?_,?_⟩
    · intro h
      rw [h,dist_self_add_right,norm_smul,Real.norm_of_nonneg (by positivity),nf] at m
      linarith
    apply (dist_triangle z (x+(1+ε) • f) (x+f)).trans
    apply add_le_add m
    rw [add_smul,one_smul,← add_assoc,dist_comm,dist_self_add_right,norm_smul,
      Real.norm_of_nonneg p.le,nf,mul_one]
  obtain ⟨z,hz,ne,dz⟩ := ex
  refine ⟨z,hz,ne,?_,?_⟩
  · have h : dist (x+f) x = 1 := by rw [dist_comm,dist_self_add_right,nf]
    linarith only [h,dz,dist_triangle z (x+f) x]
  have t := pow_le_pow_left₀ dist_nonneg dz 2
  rw [dist_eq_norm,← sub_sub,norm_sub_sq_real,nf] at t
  linarith only [t]

end

section

variable {X V : Set E3} {x y z f v : E3} {A : Rot} {k d r : ℝ}

lemma Center.test_axis (c : Center X V x y A k d) :
    ∃ f : E3, ‖f‖ = 1 ∧ (∀ v ∈ V, ⟪f,v⟫ ≤ 9/10) ∧
      ∀ v ∈ V, A v = v → ∀ w : E3, A w = w → ⟪f,w⟫ = 0 := by
  by_cases h : ∃ u ∈ V, A u = u
  · obtain ⟨u,hu,fix⟩ := h
    obtain ⟨b,nb,per,bd⟩ := c.frame.cross_vector hu
    refine ⟨b,nb,bd,fun _ _ _ w e => ?_⟩
    obtain ⟨t,rfl⟩ := pin c.g.2 (unit_ne (c.frame.unit _ hu)) fix e
    rw [inner_smul_right,per,mul_zero]
  obtain ⟨u,hu⟩ := c.frame.exists_point
  obtain ⟨b,nb,_,bd⟩ := c.frame.cross_vector hu
  exact ⟨b,nb,bd,fun v hv e => (h ⟨v,hv,e⟩).elim⟩

lemma Center.outside_test (c : Center X V x y A k d)
    (per : ∀ v ∈ V, A v = v → ∀ w : E3, A w = w → ⟪f,w⟫ = 0)
    (hz : z ∈ X) (ne : z ≠ x) (hit : ‖z-x‖^2 ≤ 2*⟪z-x,f⟫) : d ≤ ‖z-x‖ := by
  by_contra! b
  have dz : dist z x < d := by rw [dist_eq_norm]; exact b
  obtain ⟨v,hv,s⟩ := c.frame.support (z-x)
  have l := interior_close c.pos (c.frame.unit _ hv) dz s
  by_cases m : A v = v
  · have w := c.best.none_nearer (by norm_num) _ c.g _ hz (dz.trans_eq c.length.symm)
    rw [real_inner_comm f,per _ hv m _ w] at hit
    linarith only [hit,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]
  exact ne (c.visible_inside hv m hz dz (l.trans c.short))

lemma Center.width (c : Center X V x y A k d) (pack : IsPackingRadius X r)
    (cover : IsCoveringRadius X 1) : 1052/1000*d ≤ 2 := by
  by_contra! narrow
  obtain ⟨f,nf,bd,per⟩ := c.test_axis
  obtain ⟨z,hz,ne,l,hit⟩ := probe_site pack cover x nf
  have start := c.outside_test per hz ne hit
  rw [dist_eq_norm] at l
  have large : 95/100 * ‖z-x‖ ≤ ⟪z-x,f⟫ := by
    have eq : 19/10 ≤ ‖z-x‖ := by linarith only [narrow,start]
    nlinarith only [hit,mul_le_mul_of_nonneg_right eq (norm_nonneg (z-x))]
  have small : ‖z-x‖ ≤ 127/100*d := by linarith only [narrow,l]
  obtain ⟨v,hv,s⟩ := c.frame.support (z-x)
  have nv := c.frame.unit _ hv
  have pos := c.pos.trans_le start
  have m : A v ≠ v := fun e => normal_probe nf nv (per _ hv e _ e) pos s large
  obtain ⟨B,h⟩ := c.has_turn hv
  have axis := c.nonpolar hv m h
  have fixed := c.pin_near hv h axis hz (close_outside c.pos nv start small s)
  have on := pinned_ray h.2 nv axis fixed (by linarith only [s,pos])
  have eq : ⟪z-x,f⟫ = ‖z-x‖*⟪f,v⟫ := by
    calc
      _ = ⟪f,‖z-x‖ • v⟫ := by rw [← on,real_inner_comm]
      _ = _ := by rw [inner_smul_right]
  linarith only [large,eq,pos,mul_le_mul_of_nonneg_left (bd v hv) pos.le]

end

section

variable {X V : Set E3} {x y z v u w : E3} {A : Rot} {k d r : ℝ}

lemma wedge_bound {b s : ℝ} (pb : 0 ≤ b) (le : b ≤ s) :
    b^2+s^2 - 2*(447/1000)*b*s ≤ (1052/1000*s)^2 := by
  nlinarith only [pow_le_pow_left₀ pb le 2,
    mul_le_mul_of_nonneg_left le pb,sq_nonneg s]

lemma wedge_range {b s : ℝ} (pb : 0 ≤ b) (ps : 0 ≤ s)
    (lb : 1052/1000*b ≤ 2) (ls : 1052/1000*s ≤ 2) :
    b^2+s^2 - 2*(447/1000)*b*s ≤ 2^2 := by
  rcases le_total b s with e|e
  · exact (wedge_bound pb e).trans (pow_le_pow_left₀ (by positivity) ls 2)
  linarith only [wedge_bound ps e,pow_le_pow_left₀ (by positivity) lb 2]

lemma wedge_dist (g : Frame V k) (x : E3) (hv : v ∈ V) (hw : w ∈ V)
    (angle : ⟪v,w⟫ = k) {b s : ℝ} (pb : 0 ≤ b) (ps : 0 ≤ s)
    (lb : 1052/1000*b ≤ 2) (ls : 1052/1000*s ≤ 2) :
    dist (x+b • v) (x+s • w) ≤ 2 := by
  by_contra! h
  have q := pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have eq := site_formula (x+b • v) x (g.unit _ hw) s
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pb,g.unit _ hv,mul_one,
    real_inner_smul_left,angle] at eq
  linarith only [q,eq,wedge_range pb ps lb ls,
    mul_le_mul_of_nonneg_right g.limits.1 (mul_nonneg pb ps)]

lemma Center.interior (c : Center X V x y A k d) (width : 1052/1000*d ≤ 2)
    (hz : z ∈ X) (lt : dist z x < d) : z = x := by
  obtain ⟨v,hv,s⟩ := c.frame.support (z-x)
  have f := c.frame
  by_cases e : A v = v
  · have fix := c.best.none_nearer (by norm_num) _ c.g _ hz (lt.trans_eq c.length.symm)
    have ray := pinned_ray c.g.2 (f.unit _ hv) e fix
      (by linarith only [s,norm_nonneg (z-x)])
    obtain ⟨w,hw,vw⟩ := f.adjacent hv
    have moved : A w ≠ w := by
      apply OMA.R_delone_set_crystalline_kernel_conjecture_R3.moves_adjacent c.g.2 (f.unit _ hv) (f.unit _ hw) e vw f.pos f.lt_one
    apply c.visible_inside hw moved hz lt
    have b : 1052/1000*‖z-x‖ ≤ 2 := by
      rw [dist_eq_norm] at lt
      linarith only [lt,width]
    have q := wedge_dist f x hv hw vw (norm_nonneg (z-x)) c.pos.le b width
    rwa [← ray,add_sub_cancel] at q
  exact c.visible_inside hv e hz lt ((interior_close c.pos (f.unit _ hv) lt s).trans c.short)

end

section

variable {X V : Set E3} {x y z v u w : E3} {A B : Rot} {k d r b a : ℝ}

lemma Center.radial (c : Center X V x y A k d) (width : 1052/1000*d ≤ 2)
    (hv : v ∈ V) (h : hostile X (x+d • v) B) : B v = v := by
  by_contra moved
  have f := c.frame
  have nv := f.unit _ hv
  obtain ⟨j,tilt⟩ := OMA.R_delone_set_crystalline_kernel_conjecture_R3.inward_normal h.direct_ok h.2 nv moved
  obtain ⟨w,hw,vw,closer⟩ := f.star v hv _ tilt
  have nw := f.unit _ hw
  have wv : ⟪w,v⟫ = k := (real_inner_comm _ _).trans vw
  have db := wedge_dist f x hw hv wv c.pos.le c.pos.le width width
  have site := (OMA.R_delone_set_crystalline_kernel_conjecture_R3.steps h.1 (c.sites _ hw) db j).1
  rw [OMA.R_delone_set_crystalline_kernel_conjecture_R3.normalized_about,about] at site
  let q := v+(B^j) (w-v)
  have l : ‖q‖^2 < 1 := by
    unfold q
    rw [OMA.R_delone_set_crystalline_kernel_conjecture_R3.image_norm nv nw,show (B^j).symm v-v = -(v-(B^j).symm v) by rw [neg_sub],
      inner_neg_left,inner_sub_right]
    linarith only [closer]
  have lt : dist (x+d • q) x < d := by
    rw [OMA.R_delone_set_crystalline_kernel_conjecture_R3.normalized_norm x c.pos]
    exact mul_lt_of_lt_one_right c.pos (by nlinarith only [l,sq_nonneg (‖q‖-1)])
  have eq := c.interior width site lt
  have dz := OMA.R_delone_set_crystalline_kernel_conjecture_R3.normalized_norm x c.pos q
  change x+d • q = x at eq
  rw [eq,dist_self] at dz
  have zq : q = 0 := norm_eq_zero.mp ((mul_eq_zero.mp dz.symm).resolve_left c.pos.ne')
  have dist : dist q v = dist w v := OMA.R_delone_set_crystalline_kernel_conjecture_R3.image_dist _ _ _
  rw [zq,dist_zero_left,nv] at dist
  have e := norm_sub_sq_real w v
  rw [← dist_eq_norm,← dist,nw,nv,wv] at e
  linarith only [e,f.limits.2]

lemma Center.outer_ray (c : Center X V x y A k d) (width : 1052/1000*d ≤ 2)
    (hz : z ∈ X) (hi : dist z x ≤ 127/100*d) :
    ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = x+b • v := by
  by_cases small : dist z x < d
  · obtain ⟨u,hu⟩ := c.frame.exists_point
    exact ⟨u,hu,0,le_rfl,by rw [zero_smul,add_zero];exact c.interior width hz small⟩
  rw [dist_eq_norm] at small hi
  have lo := le_of_not_gt small
  obtain ⟨v,hv,s⟩ := c.frame.support (z-x)
  obtain ⟨B,h⟩ := c.has_turn hv
  have ax := c.radial width hv h
  have nv := c.frame.unit _ hv
  have fixed := c.pin_near hv h ax hz (close_outside c.pos nv lo hi s)
  have eq := pinned_ray h.2 nv ax fixed (by linarith only [s,norm_nonneg (z-x)])
  exact ⟨v,hv,‖z-x‖,norm_nonneg _,by rw [← eq,add_sub_cancel]⟩

lemma Center.gap (c : Center X V x y A k d) (width : 1052/1000*d ≤ 2)
    (lo : 79/100 ≤ a) (z : E3) (hz : z ∈ X)
    (off : ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = x+b • v)) : d < a * dist z x := by
  by_contra! h
  apply off
  apply c.outer_ray width hz
  linarith only [h,mul_le_mul_of_nonneg_right lo (dist_nonneg (x:=z) (y:=x)),c.pos]

end

section

variable {V : Set E3} {u v w x y : E3} {k : ℝ}

lemma Frame.third (g : Frame V k) (hv : v ∈ V) (hw : w ∈ V) (vw : ⟪v,w⟫ = k) :
    ∃ u ∈ V, ⟪v,u⟫ = k ∧ ⟪w,u⟫ = k := by
  obtain ⟨u,_,hu,wu,_⟩ := OMA.R_delone_set_crystalline_kernel_conjecture_R3.edge_pair g.fin g.unit g.angles hv hw vw g.pos
    g.lt_one (OMA.R_delone_set_crystalline_kernel_conjecture_R3.five_neighbors g.fin g.count g.neg g.unit g.angles hv)
  exact ⟨u,hu.1,hu.2,wu⟩

lemma Frame.cross_edge (g : Frame V k) (hv : v ∈ V) (hw : w ∈ V) (vw : ⟪v,w⟫ = k)
    (hx : x ∈ V) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k)
    (hy : y ∈ V) (vy : ⟪v,y⟫ = k) (wy : ⟪w,y⟫ = k) (ne : x ≠ y) :
    ⟪x,y⟫ = -k := by
  let c := k/(1+k)
  have ck : c*(1+k) = k := div_mul_cancel₀ _ (by linarith only [g.pos])
  have m := OMA.R_delone_set_crystalline_kernel_conjecture_R3.edge_reflection (g.unit _ hv) (g.unit _ hw) vw g.pos g.lt_one ck
    (g.unit _ hx) (g.unit _ hy) ne vx wx vy wy
  have d := congrArg (fun b : E3 => ⟪b,y⟫) m
  simp only [inner_add_left,real_inner_smul_left,OMA.R_delone_set_crystalline_kernel_conjecture_R3.unit_pair (g.unit _ hy),vy,wy] at d
  have u := mul_le_mul (OMA.R_delone_set_crystalline_kernel_conjecture_R3.face_coefficients g.limits.1 g.limits.2 ck).2.1
    g.limits.2 g.pos.le (by norm_num)
  have t : ⟪x,y⟫ < 0 := by linarith only [u,d]
  rcases g.angles _ hx _ hy with h|h|h|h
  · linarith only [h,t]
  · have neg := OMA.R_delone_set_crystalline_kernel_conjecture_R3.parallel_unit (g.unit _ hx) (show ‖-y‖ = 1 by rw [norm_neg,g.unit _ hy])
      (by rw [inner_neg_right,h,neg_neg])
    rw [← neg,inner_neg_right,vy] at vx
    linarith only [vx,g.pos]
  · linarith only [h,t,g.pos]
  exact h

lemma Frame.beside (g : Frame V k) (hv : v ∈ V) (hw : w ∈ V) (vw : ⟪v,w⟫ = k) :
    ∃ y ∈ V, ⟪v,y⟫ = k ∧ ⟪w,y⟫ = -k := by
  obtain ⟨u,hu,vu,wu⟩ := g.third hv hw vw
  have uw : ⟪u,w⟫ = k := (real_inner_comm _ _).trans wu
  obtain ⟨x,y,hx,ux,hy,uy,ne⟩ := OMA.R_delone_set_crystalline_kernel_conjecture_R3.edge_pair g.fin g.unit g.angles hv hu vu g.pos
    g.lt_one (OMA.R_delone_set_crystalline_kernel_conjecture_R3.five_neighbors g.fin g.count g.neg g.unit g.angles hv)
  by_cases m : w = x
  · exact ⟨y,hy.1,hy.2,g.cross_edge hv hu vu hw vw uw hy.1 hy.2 uy (m.symm ▸ ne)⟩
  exact ⟨x,hx.1,hx.2,g.cross_edge hv hu vu hw vw uw hx.1 hx.2 ux m⟩

lemma Frame.connected (g : Frame V k) (P : E3 → Prop) (hv : v ∈ V) (pv : P v)
    (step : ∀ u ∈ V, P u → ∀ w ∈ V, ⟪u,w⟫ = k → P w) : ∀ w ∈ V, P w := by
  have far (l : E3) (hl : l ∈ V) (vl : ⟪v,l⟫ = k) : P (-l) := by
    obtain ⟨y,hy,vy,ly⟩ := g.beside hv hl vl
    exact step _ hy (step _ hv pv _ hy vy) _ (g.neg _ hl)
      (by rw [inner_neg_right,real_inner_comm l y,ly,neg_neg])
  intro w hw
  rcases g.angles _ hv _ hw with h|h|h|h
  · rw [OMA.R_delone_set_crystalline_kernel_conjecture_R3.parallel_unit (g.unit _ hv) (g.unit _ hw) h];exact pv
  · have eq := OMA.R_delone_set_crystalline_kernel_conjecture_R3.parallel_unit (g.unit _ hv)
      (show ‖-w‖ = 1 by rw [norm_neg,g.unit _ hw]) (by rw [inner_neg_right,h,neg_neg])
    obtain ⟨u,hu,vu⟩ := g.adjacent hv
    apply step _ (g.neg _ hu) (far _ hu vu) _ hw
    rw [real_inner_comm w (-u),inner_neg_right,← inner_neg_left,eq,vu]
  · exact step _ hv pv _ hw h
  have r := far _ (g.neg _ hw) (by rw [inner_neg_right,h,neg_neg])
  rwa [neg_neg] at r

end

section

variable {X V : Set E3} {x y z v u w : E3} {A B : Rot} {k d b : ℝ}

lemma Frame.sweep (f : Frame V k) (dir : direct B) (bad : improperOrder B)
    (hu : u ∈ V) (fix : B u = u) (hv : v ∈ V) (uv : ⟪u,v⟫ = k)
    (stay : ∀ i : ℕ, (B^i) v ∈ V)
    (hw : w ∈ V) (uw : ⟪u,w⟫ = k) : ∃ j : ℕ, (B^j) v = w := by
  let S := {z ∈ V | ⟪u,z⟫ = k}
  have fs : S.Finite := f.fin.subset fun _ h => h.1
  have moved := OMA.R_delone_set_crystalline_kernel_conjecture_R3.moves_adjacent bad (f.unit _ hu) (f.unit _ hv) fix uv f.pos f.lt_one
  have all (j : ℕ) : (B^j) v ∈ S := by
    refine ⟨stay j,?_⟩
    rw [← pow_point B fix j,(B^j).inner_map_map,uv]
  obtain ⟨pos,le⟩ := OMA.R_delone_set_crystalline_kernel_conjecture_R3.bounded_order dir bad moved fs all
  have l : S.ncard ≤ 5 := OMA.R_delone_set_crystalline_kernel_conjecture_R3.five_slots f.fin f.count f.neg hu (f.unit _ hu) f.pos f.lt_one
  have ord : orderOf B = 5 := by
    have t : orderOf B ∉ ({1,2,3,4,6} : Set ℕ) := bad
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
    omega
  have sub : Set.range (fun i : Fin 5 => (B^i.val) v) ⊆ S := by
    rintro _ ⟨i,rfl⟩;exact all i.val
  have eq := Set.eq_of_subset_of_ncard_le sub (l.trans_eq (five_range dir ord moved).symm) fs
  have mem : w ∈ S := ⟨hw,uw⟩
  rw [← eq] at mem
  obtain ⟨i,e⟩ := mem
  exact ⟨i.val,e⟩

lemma Frame.spread (f : Frame V k) (P : E3 → Prop)
    (rotate : ∀ u ∈ V, ∃ B : Rot, direct B ∧ improperOrder B ∧ B u = u ∧
      ∀ v ∈ V, ⟪u,v⟫ = k → ∀ j : ℕ, (B^j) v ∈ V ∧ (P v → P ((B^j) v)))
    (start : ∃ v ∈ V, P v) : ∀ w ∈ V, P w := by
  obtain ⟨t,ht,pt⟩ := start
  apply f.connected P ht pt
  intro l hl pl z hz lz
  obtain ⟨u,hu,lu,zu⟩ := f.third hl hz lz
  have ul : ⟪u,l⟫ = k := (real_inner_comm _ _).trans lu
  have uz : ⟪u,z⟫ = k := (real_inner_comm _ _).trans zu
  obtain ⟨B,dir,bad,fix,spin⟩ := rotate _ hu
  obtain ⟨j,e⟩ := f.sweep dir bad hu fix hl ul (fun i => (spin l hl ul i).1) hz uz
  rw [← e]
  exact (spin l hl ul j).2 pl

lemma orbit_site (f : Frame V k) (hu : u ∈ V) (hv : v ∈ V) (uv : ⟪u,v⟫ = k)
    (wide : 1052/1000*d ≤ 2) (pd : 0 < d) (h : hostile X (x+d • u) B) (fix : B u = u)
    (pb : 0 < b) (small : 1052/1000*b ≤ 2) (site : x+b • v ∈ X) (i : ℕ) :
    x+b • (B^i) v ∈ X := by
  have vu : ⟪v,u⟫ = k := (real_inner_comm _ _).trans uv
  have db := wedge_dist f x hv hu vu pb.le pd.le small wide
  have m := (OMA.R_delone_set_crystalline_kernel_conjecture_R3.steps h.1 site db i).1
  rw [around_pole _ _ _ _ (pow_point _ fix i),add_sub_cancel_left,map_smul] at m
  exact m

lemma frame_dir (f : Frame V k) (pd : 0 < d)
    (ray : ∀ z ∈ X, dist z x = d → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = x+b • v)
    (nw : ‖w‖ = 1) (site : x+d • w ∈ X) : w ∈ V := by
  have e : dist (x+d • w) x = d := by rw [OMA.R_delone_set_crystalline_kernel_conjecture_R3.normalized_norm x pd,nw,mul_one]
  obtain ⟨v,hv,t,pt,eq⟩ := ray _ site e
  have same := add_left_cancel eq
  have m := congrArg norm same
  rw [norm_smul,norm_smul,nw,f.unit _ hv,Real.norm_of_nonneg pd.le,Real.norm_of_nonneg pt,
    mul_one,mul_one] at m
  rw [← m] at same
  rw [smul_right_injective E3 pd.ne' same]
  exact hv

lemma radial_spread (f : Frame V k) (pd : 0 < d) (wide : 1052/1000*d ≤ 2)
    (sites : ∀ v ∈ V, x+d • v ∈ X)
    (ray : ∀ z ∈ X, dist z x = d → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = x+b • v)
    (turns : ∀ u ∈ V, ∃ B : Rot, hostile X (x+d • u) B ∧ B u = u)
    (b : ℝ) (pb : 0 < b) (small : b ≤ 5/3) (start : ∃ v ∈ V, x+b • v ∈ X) :
    ∀ w ∈ V, x+b • w ∈ X := by
  apply f.spread (fun w => x+b • w ∈ X) _ start
  intro u hu
  obtain ⟨B,h,fix⟩ := turns u hu
  refine ⟨B,h.direct_ok,h.2,fix,?_⟩
  intro v hv uv j
  have spun := orbit_site f hu hv uv wide pd h fix pd wide (sites v hv) j
  exact ⟨frame_dir f pd ray (((B^j).norm_map v).trans (f.unit _ hv)) spun,
    fun site => orbit_site f hu hv uv wide pd h fix pb (by linarith) site j⟩

end

section

/-- The same-length case without a mutual tip. -/
theorem centered_seed : OMA.R_delone_set_crystalline_kernel_conjecture_R3.H3 := by
  intro X r pack cover mark x y xy clear sharp single
  have edges (u v : E3) : mark u v ↔ edgePair X u v := by
    constructor
    · rintro ⟨p,q,s,A,g,k,n⟩
      exact ⟨p,q,s,A,⟨g,k⟩,n⟩
    rintro ⟨p,q,s,A,⟨g,k⟩,n⟩
    exact ⟨p,q,s,A,g,k,n⟩
  have best : Best X x y (10^9) :=
    ⟨(edges _ _).mp xy,fun z hz d => clear z hz (by linarith),
      fun u v e => sharp u v ((edges u v).mpr e)⟩
  have rev (z : E3) (e : dist z x = dist y x) (m : edgePair X x z) : ¬ edgePair X z x :=
    fun n => single z e ((edges x z).mpr m) ((edges z x).mpr n)
  obtain ⟨V,k,f,sites⟩ := centered pack cover best rev
  obtain ⟨A,hA,_⟩ := best.pair.2.2.2
  have c : Center X V x y A k (dist y x) := ⟨best,rev,hA,f,sites,rfl⟩
  have width := c.width pack cover
  obtain ⟨a,pa,eq,lo,_⟩ := f.height
  refine ⟨x,V,dist y x,k,a,f.pos,f.sq,pa,eq,f.fin,f.count,f.neg,f.unit,f.angles,
    by rw [dist_self]; norm_num,c.pos,sites,c.gap width lo,?_⟩
  apply radial_spread f c.pos width sites
  · exact fun z hz e => c.outer_ray width hz (by rw [e];linarith only [c.pos])
  intro u hu
  obtain ⟨B,h⟩ := c.has_turn hu
  exact ⟨B,h,c.radial width hu h⟩

end

open OMA.R_delone_set_crystalline_kernel_conjecture_R3 in
theorem conditional_crystal : H1 → H2 → H4 → (∃ k : ℝ, ∀ (X : Set E3) (r R : ℝ), IsPackingRadius X r → IsCoveringRadius X R →
    (∀ R', IsCoveringRadius X R' → R ≤ R') →
    ∀ a : E3, (kernel X R ∩ Metric.closedBall a (k * R)).Nonempty) := by
  intro h1 h2 h4
  exact OMA.R_delone_set_crystalline_kernel_conjecture_R3.main h1 h2 centered_seed h4

end Seed
end
end CrystalSites

#print axioms OMA.R_delone_set_crystalline_kernel_conjecture_R3.main
#print axioms CrystalSites.Seed.centered_seed
#print axioms CrystalSites.Seed.conditional_crystal
