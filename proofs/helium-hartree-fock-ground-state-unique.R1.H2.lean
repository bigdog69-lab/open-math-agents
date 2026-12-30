import OMAReductions.R_helium_hartree_fock_ground_state_unique_R1
import Mathlib

/-
A direct proof of the gap in the two-electron comparison of @Katsurado.
Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
Original statement by @nlhoahiep. The proof of weak derivative
algebra also draws on @longvvy's work in PR 398738.

For every integer nuclear charge from 2 through 34 we obtain a gap
of Z^2/1000. The comparison uses the Euler equation, factorization of
the Coulomb pairing, and a positive semidefinite Gram inequality.
Three estimates supply the input.

* The hydrogen gap follows from the fixed-energy modes, with completeness
  proved by uniqueness of the moment generating function.
* Positivity on density differences and a rank-one penalty give the energy
  and overlap bounds for any restricted minimizer.
* A residual bound locates this minimizer near a trial. Two subtractions
  control the radial and angular exchange kernels. The spectral estimate
  at a second energy controls both parts.

This file combines our comparison in PR 412798 and all three completed
proofs. The companion mathematical notes and a modular Lean replay are
at bigdog69-lab/open-math-agents, commit
264bf0afd948de8457f960e492c69c5acdcc28c8, research/chemistry/helium.
The only project import here is the original reduction on main.
All numerical comparisons use Lean kernel computation.
-/

namespace ClosedShellGap

open BigOperators MeasureTheory Filter
open OMA.S_helium_hartree_fock_ground_state_unique
open OMA.R_helium_hartree_fock_ground_state_unique_R1
open Matrix
open scoped ComplexOrder MatrixOrder

/-! Finite Gram matrices. Inner products are conjugate linear in the first slot. -/
section
variable {ι : Type} [Fintype ι]

lemma he_eval_add (u : ι → ℂ) (A B : Matrix ι ι ℂ) :
    (star u ⬝ᵥ (A+B) *ᵥ u).re =
    (star u ⬝ᵥ A *ᵥ u).re + (star u ⬝ᵥ B *ᵥ u).re := by
  rw [add_mulVec, dotProduct_add, Complex.add_re]

lemma he_eval_sub (u : ι → ℂ) (A B : Matrix ι ι ℂ) :
    (star u ⬝ᵥ (A-B) *ᵥ u).re =
    (star u ⬝ᵥ A *ᵥ u).re - (star u ⬝ᵥ B *ᵥ u).re := by
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma he_eval_scale (u : ι → ℂ) (A : Matrix ι ι ℂ) (s : ℝ) :
    (star u ⬝ᵥ ((s : ℂ) • A) *ᵥ u).re =
    s * (star u ⬝ᵥ A *ᵥ u).re := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma he_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) :
    0 ≤ (star u ⬝ᵥ A *ᵥ u).re :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg u)).1

lemma he_dot_rank (u e : ι → ℂ) (i : ι) :
    (vecMulVec (star e) e *ᵥ u) i = star (e i) * (e ⬝ᵥ u) := by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum, mul_assoc]

lemma he_eval_rank (u e : ι → ℂ) :
    (star u ⬝ᵥ vecMulVec (star e) e *ᵥ u).re = ‖e ⬝ᵥ u‖ ^ 2 := by
  have eq : star u ⬝ᵥ vecMulVec (star e) e *ᵥ u =
      star (e ⬝ᵥ u) * (e ⬝ᵥ u) := by
    simp only [dotProduct, he_dot_rank, Pi.star_apply, star_sum, star_mul, Finset.sum_mul,
      mul_assoc]
  rw [eq, ← square_as_product, Complex.ofReal_re]

lemma he_eval_contract (u s : ι → ℂ) (A : Matrix ι ι ℂ) :
    star u ⬝ᵥ (A ⊙ vecMulVec (star s) s) *ᵥ u =
      star (u * s) ⬝ᵥ A *ᵥ (u * s) := by
  simp only [mulVec, dotProduct, hadamard_apply, vecMulVec_apply, Pi.star_apply,
    Pi.mul_apply, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype ι] in
lemma he_schur_rank (e f : ι → ℂ) :
    vecMulVec (star e) e ⊙ vecMulVec (star f) f = vecMulVec (star (e*f)) (e*f) := by
  ext i j
  simp only [hadamard_apply, vecMulVec_apply, Pi.star_apply, Pi.mul_apply, star_mul]
  ring

omit [Fintype ι] in
lemma he_sub_right (A B C : Matrix ι ι ℂ) :
    A ⊙ (B-C) = A ⊙ B - A ⊙ C := by
  ext i j
  exact mul_sub _ _ _

omit [Fintype ι] in
lemma he_sub_left (A B C : Matrix ι ι ℂ) :
    (A-B) ⊙ C = A ⊙ C - B ⊙ C := by
  ext i j
  exact sub_mul _ _ _

set_option maxHeartbeats 800000 in
lemma he_cs {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v w : ι → ℂ) :
    ‖star v ⬝ᵥ A *ᵥ w‖ ^ 2 ≤
    (star v ⬝ᵥ A *ᵥ v).re * (star w ⬝ᵥ A *ᵥ w).re := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have aux (x y : ι → ℂ) :
      star x ⬝ᵥ (star B * B) *ᵥ y =
      inner ℂ (WithLp.toLp 2 (B *ᵥ x)) (WithLp.toLp 2 (B *ᵥ y)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec _ _ (B *ᵥ y),
      star_eq_conjTranspose, vecMul_conjTranspose, star_star,
      EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [aux, aux, aux]
  have H (x : EuclideanSpace ℂ ι) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((↑‖x‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [H,H, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

lemma he_cs_at {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) (i : ι) :
    ‖(A *ᵥ u) i‖ ^ 2 ≤ (A i i).re * (star u ⬝ᵥ A *ᵥ u).re := by
  classical
  have z (x : ι → ℂ) : star (Pi.single i (1 : ℂ) : ι → ℂ) ⬝ᵥ x = x i := by
    simp [dotProduct, Pi.single_apply]
  have h := he_cs hA (Pi.single i 1) u
  rw [z,z] at h
  simpa [mulVec, dotProduct, Pi.single_apply] using h
end


section
variable {ι : Type} [Fintype ι]

/-- Joint spectral cost of two commuting rank-one projections. -/
lemma he_two_projections (M N X Y : Matrix ι ι ℂ) (u : ι → ℂ)
    (hx : (M-X).PosSemidef) (hy : (N-Y).PosSemidef) :
    (star u ⬝ᵥ (X ⊙ N) *ᵥ u).re + (star u ⬝ᵥ (M ⊙ Y) *ᵥ u).re ≤
    (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re + (star u ⬝ᵥ (X ⊙ Y) *ᵥ u).re := by
  have h := he_nonneg (hx.hadamard hy) u
  simp only [he_sub_right, he_sub_left, he_eval_sub] at h
  linarith

lemma he_rank_positive (v : ι → ℂ) :
    (vecMulVec (star v) v).PosSemidef :=
  posSemidef_vecMulVec_star_self v

lemma he_missing (M N : Matrix ι ι ℂ) (e f : ι → ℂ)
    (hx : (M - vecMulVec (star e) e).PosSemidef)
    (hy : (N - vecMulVec (star f) f).PosSemidef) :
    (M ⊙ N - vecMulVec (star (e*f)) (e*f)).PosSemidef := by
  have hn := hy.add (he_rank_positive f)
  rw [sub_add_cancel] at hn
  have h := (hx.hadamard hn).add ((he_rank_positive e).hadamard hy)
  rw [he_sub_left, he_sub_right, he_schur_rank, sub_add_sub_cancel] at h
  exact h

set_option maxHeartbeats 800000 in
/-- If u is orthogonal to a distinguished unit vector, its component
on a second unit vector has squared norm at most the missing overlap.
We only require that the residual Gram matrix is positive. -/
lemma he_loss (K : Matrix ι ι ℂ) (u w : ι → ℂ) (i : ι)
    (hK : K.PosSemidef) (h : (K - vecMulVec (star w) w).PosSemidef)
    (hone : K i i = 1) (hz : (K *ᵥ u) i = 0)
    (ho : (982/1000 : ℝ)^4 ≤ ‖w i‖^2) :
    ‖w ⬝ᵥ u‖^2 ≤ (1 - (982/1000:ℝ)^4) * (star u ⬝ᵥ K *ᵥ u).re := by
  have hcs := he_cs_at h u i
  rw [he_eval_sub, he_eval_rank, sub_mulVec, Pi.sub_apply, hz, he_dot_rank, zero_sub, norm_neg, norm_mul,
    norm_star, mul_pow, Matrix.sub_apply, hone, vecMulVec_apply, Pi.star_apply,
    ← square_as_product, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hcs
  linarith only [hcs, mul_le_mul_of_nonneg_right ho (he_nonneg hK u)]

set_option maxHeartbeats 800000 in
lemma he_spectral_cost (M N : Matrix ι ι ℂ) (e f u : ι → ℂ) (i : ι)
    (hx : (M - vecMulVec (star e) e).PosSemidef)
    (hy : (N - vecMulVec (star f) f).PosSemidef)
    (hone : (M ⊙ N) i i = 1) (hz : ((M ⊙ N) *ᵥ u) i = 0)
    (ho : (982/1000 : ℝ)^4 ≤ ‖e i * f i‖^2) :
    (star u ⬝ᵥ (vecMulVec (star e) e ⊙ N) *ᵥ u).re +
    (star u ⬝ᵥ (M ⊙ vecMulVec (star f) f) *ᵥ u).re ≤
    (2 - (982/1000:ℝ)^4) * (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re := by
  have hm := hx.add (he_rank_positive e)
  have hn := hy.add (he_rank_positive f)
  rw [sub_add_cancel] at hm hn
  have h1 := he_loss _ u (e*f) i (hm.hadamard hn) (he_missing M N e f hx hy) hone hz ho
  have h2 := he_two_projections M N _ _ u hx hy
  rw [he_schur_rank, he_eval_rank] at h2
  linarith

set_option maxHeartbeats 800000 in
/-- The two contractions target orthogonal subspaces on the complement
of the reference product. -/
lemma he_mass_cost (M N : Matrix ι ι ℂ) (p q u : ι → ℂ)
    (hx : (M - vecMulVec (star p) p).PosSemidef)
    (hy : (N - vecMulVec (star q) q).PosSemidef)
    (hz : (p*q) ⬝ᵥ u = 0) :
    (star (u*p) ⬝ᵥ N *ᵥ (u*p)).re + (star (u*q) ⬝ᵥ M *ᵥ (u*q)).re ≤
    (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re := by
  have h := he_two_projections M N _ _ u hx hy
  rw [he_schur_rank, he_eval_rank, hz, norm_zero, sq, mul_zero, add_zero,
    hadamard_comm (vecMulVec (star p) p) N, he_eval_contract, he_eval_contract] at h
  exact h

/-- The numerical comparison in physical units. Here d=(E+r)/2+Z²/8
and a=Z². The constants require only the indicated one-body estimates. -/
lemma he_scalar (a d mass xm ym low high l r t s : ℝ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a) (hm : 0 ≤ mass)
    (hcost : xm + ym ≤ mass)
    (hproj : low + high ≤ (2-(982/1000)^4)*mass)
    (hl : t ≤ l + d*mass + 3*a/8*low + a/16*xm)
    (hr : s ≤ r + d*mass + 3*a/8*high + a/16*ym) :
    t + s ≤ l + r := by
  linarith only [hl,hr, mul_le_mul_of_nonneg_left hcost ha, mul_le_mul_of_nonneg_left hproj ha,
    mul_le_mul_of_nonneg_right hd hm, mul_nonneg ha hm]

end


section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
/-- A one-body lower bound continues to hold for linear combinations of
products. Keep the cost on the contracted part and discard the orthogonal
remainder via the Schur product theorem. -/
lemma he_charge (M N A X : Matrix ι ι ℂ) (q u : ι → ℂ) (a d : ℝ)
    (hA : (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • X).PosSemidef)
    (hn : (N - vecMulVec (star q) q).PosSemidef) :
    (star (u*q) ⬝ᵥ (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • X) *ᵥ (u*q)).re ≤
    (star u ⬝ᵥ (A ⊙ N) *ᵥ u).re + d * (star u ⬝ᵥ (M ⊙ N) *ᵥ u).re +
        (3*a/8) * (star u ⬝ᵥ (X ⊙ N) *ᵥ u).re := by
  have h := he_nonneg (hA.hadamard hn) u
  rw [he_sub_right, he_eval_sub, he_eval_contract, add_hadamard,
    add_hadamard, smul_hadamard, smul_hadamard, he_eval_add, he_eval_add,
    he_eval_scale, he_eval_scale] at h
  exact sub_nonneg.mp h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Tensorize the two one-body inequalities on the complement of p ⊗ p.
The distinguished column i has x i = y i = p. We retain only the scalar
hypotheses actually used here. -/
lemma he_tensorize (M N A B : Matrix ι ι ℂ) (p q e f u : ι → ℂ) (i : ι)
    (a d k l : ℝ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : (M - vecMulVec (star p) p).PosSemidef)
    (hq : (N - vecMulVec (star q) q).PosSemidef)
    (he : (M - vecMulVec (star e) e).PosSemidef)
    (hf : (N - vecMulVec (star f) f).PosSemidef)
    (hA : (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star e) e).PosSemidef)
    (hB : (B + (d : ℂ) • N + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star f) f).PosSemidef)
    (hone : (M ⊙ N) i i = 1)
    (hz : (p*q) ⬝ᵥ u = 0)
    (hrow : ((M ⊙ N) *ᵥ u) i = 0)
    (hov : (982/1000 : ℝ)^4 ≤ ‖e i * f i‖^2)
    (hk : k ≤ (star (u*q) ⬝ᵥ
      (A + (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star e) e) *ᵥ (u*q)).re +
      a/16 * (star (u*q) ⬝ᵥ M *ᵥ (u*q)).re)
    (hl : l ≤ (star (u*p) ⬝ᵥ
      (B + (d : ℂ) • N + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star f) f) *ᵥ (u*p)).re +
      a/16 * (star (u*p) ⬝ᵥ N *ᵥ (u*p)).re) :
    k + l ≤ (star u ⬝ᵥ (A ⊙ N) *ᵥ u).re + (star u ⬝ᵥ (M ⊙ B) *ᵥ u).re := by
  have h1 := he_charge M N A _ q u a d hA hq
  have h2 := he_charge N M B _ p u a d hB hp
  rw [hadamard_comm B M, hadamard_comm N M, hadamard_comm (vecMulVec (star f) f) M] at h2
  have hmass := he_mass_cost M N p q u hp hq hz
  rw [add_comm] at hmass
  have hs := he_spectral_cost M N e f u i he hf hone hrow hov
  have hm := hp.add (he_rank_positive p)
  have hn := hq.add (he_rank_positive q)
  rw [sub_add_cancel] at hm hn
  exact he_scalar _ _ _ _ _ _ _ _ _ _ _ ha hd (he_nonneg (hm.hadamard hn) u) hmass hs
    (hk.trans (add_le_add h1 le_rfl)) (hl.trans (add_le_add h2 le_rfl))
end


/-- The ordinary one-electron hydrogen gap. The right side of the form
bound amounts to retaining only the 1s projection and the n=2 energy. -/
def H1 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
      Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    MemLp u 2 ∧ inner2 u u = 1 ∧
    ∀ f, V f →
      0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ)^2 / 8 * (inner2 f f).re +
        3 * (Z : ℝ)^2 / 8 * ‖inner2 u f‖ ^ 2

/-- Two numbers at the restricted minimum. Both follow from a small
residual for a trial orbital by positivity on the density difference. -/
def H2 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  let ε := fun (Z : ℕ) (f : E3 → ℂ) =>
    (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
  let E := fun (Z : ℕ) (p : E3 → ℂ) =>
    2 * ε Z p + ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
      Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    ∀ p, V p → inner2 p p = 1 →
      (∀ f, V f → inner2 f f = 1 → E Z p ≤ E Z f) →
      E Z p ≤ -(143/200) * (Z : ℝ)^2 ∧ 982/1000 ≤ ‖inner2 u p‖

/-- One-electron exchange on the orthogonal complement of p.
The kinetic energy in this estimate retains the extra spectral gap
above the second hydrogen shell. -/
def H3 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  let ε := fun (Z : ℕ) (f : E3 → ℂ) =>
    (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
  let E := fun (Z : ℕ) (p : E3 → ℂ) =>
    2 * ε Z p + ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
      Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    ∀ p, V p → inner2 p p = 1 →
      (∀ f, V f → inner2 f f = 1 → E Z p ≤ E Z f) →
      ∀ f, V f → inner2 p f = 0 →
        (∫ x, ∫ y, star (f x * p y) * (p x * f y) / (dist x y : ℂ)).re ≤
          ε Z f + (Z : ℝ)^2 / 8 * (inner2 f f).re +
            3 * (Z : ℝ)^2 / 8 * ‖inner2 u f‖ ^ 2 +
            (Z : ℝ)^2 / 16 * (inner2 f f).re


/-! The one-body form on the exact weak-derivative domain. The elementary
test-function argument for addition follows the approach of @longvvy in
PR 398738. For uniqueness use the fundamental lemma for smooth tests. -/

set_option maxHeartbeats 800000 in
lemma he_grad_unique {f : (E3 → ℂ)} {g h : (Fin 3 → E3 → ℂ)}
    (hg : ∀ i, MemLp (g i) 2) (hh : ∀ i, MemLp (h i) 2)
    (ag : IsWeakGrad f g) (ah : IsWeakGrad f h) (i : Fin 3) :
    g i =ᵐ[volume] h i := by
  apply ae_eq_of_integral_contDiff_smul_eq ((hg i).locallyIntegrable (by norm_num))
    ((hh i).locallyIntegrable (by norm_num))
  intro φ hφ hs
  have t : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have e := neg_injective ((ag φ t hs i).symm.trans (ah φ t hs i))
  simpa only [Complex.real_smul, mul_comm] using e

set_option maxHeartbeats 800000 in
lemma he_dir {f : (E3 → ℂ)} {g : (Fin 3 → E3 → ℂ)}
    (_hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2) (ag : IsWeakGrad f g) :
    dirichlet f = ∑ i, (inner2 (g i) (g i)).re := by
  simp_rw [inner_self_mass, Complex.ofReal_re]
  unfold dirichlet
  let v : ℝ := ∑ i, ∫ x, ‖g i x‖ ^ 2
  have h : {e | ∃ w : (Fin 3 → E3 → ℂ), (∀ i, MemLp (w i) 2) ∧ IsWeakGrad f w ∧
      e = ∑ i, ∫ x, ‖w i x‖ ^ 2} = {v} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, hu, rfl⟩
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [he_grad_unique hw hg hu ag i] with x hx
      rw [hx]
    · rintro rfl
      exact ⟨g, hg, ag, rfl⟩
  rw [h, csInf_singleton]

set_option maxHeartbeats 800000 in
lemma he_grad_linear {f h : (E3 → ℂ)} {g k : (Fin 3 → E3 → ℂ)}
    (hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2) (ag : IsWeakGrad f g)
    (hh : MemLp h 2) (hk : ∀ i, MemLp (k i) 2) (ak : IsWeakGrad h k)
    (c : ℂ) : IsWeakGrad (f + c • h) (g + c • k) := by
  intro φ hp hs i
  let d : (E3 → ℂ) := fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)
  let a : (E3 → ℂ) := fun x => (φ x : ℂ)
  have ha : MemLp a 2 :=
    (Complex.continuous_ofReal.comp hp.continuous).memLp_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)
  have hd : MemLp d 2 := by
    have hc : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hu : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      HasCompactSupport.of_support_subset_isCompact (hs.fderiv ℝ) fun x hx =>
        subset_tsupport (fderiv ℝ φ) fun h0 => hx (by simp [h0])
    exact (Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport
      (hu.comp_left Complex.ofReal_zero)
  have lin {u v w : (E3 → ℂ)} (hu : MemLp u 2) (hv : MemLp v 2) (hw : MemLp w 2) :
      (∫ x, (u x + c * v x) * w x) = (∫ x, u x * w x) + c * ∫ x, v x * w x := by
    simp_rw [add_mul, mul_assoc]
    rw [← integral_const_mul]
    exact integral_add (hu.integrable_mul hw) ((hv.integrable_mul hw).const_mul c)
  change (∫ x, (f x + c * h x) * d x) = -(∫ x, (g i x + c * k i x) * a x)
  rw [lin hf hh hd, lin (hg i) (hk i) ha]
  have af : (∫ x, f x * d x) = -(∫ x, g i x * a x) := ag φ hp hs i
  have ah : (∫ x, h x * d x) = -(∫ x, k i x * a x) := ak φ hp hs i
  rw [af,ah]
  ring

lemma he_zero : OMA.S_helium_hartree_fock_ground_state_unique.H1 0 := by
  refine ⟨MemLp.zero, 0, fun _ => MemLp.zero, ?_⟩
  intro φ _ _ i
  simp

lemma he_combine {f h : (E3 → ℂ)} (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (c : ℂ) :
    OMA.S_helium_hartree_fock_ground_state_unique.H1 (f + c • h) := by
  obtain ⟨uf, g, hg, ag⟩ := hf
  obtain ⟨uh, k, hk, ak⟩ := hh
  exact ⟨uf.add (uh.const_mul c), g + c • k, fun i => (hg i).add ((hk i).const_mul c),
    he_grad_linear uf hg ag uh hk ak c⟩

lemma he_scale {f : (E3 → ℂ)} (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (c : ℂ) :
    OMA.S_helium_hartree_fock_ground_state_unique.H1 (c • f) := by
  simpa only [zero_add] using he_combine he_zero hf c

set_option maxHeartbeats 800000 in
lemma he_inner_lin {f h k : (E3 → ℂ)} (hf : MemLp f 2) (hh : MemLp h 2)
    (hk : MemLp k 2) (c : ℂ) :
    inner2 f (h + c • k) = inner2 f h + c * inner2 f k := by
  unfold inner2
  have h : (fun x => star (f x) * ((h + c • k) x)) =
      fun x => star (f x) * h x + c * (star (f x) * k x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, ← integral_const_mul]
  exact integral_add (hf.star.integrable_mul hh) ((hf.star.integrable_mul hk).const_mul c)

lemma he_inner_ae {f h k : (E3 → ℂ)} (e : h =ᵐ[volume] k) :
    inner2 f h = inner2 f k := by
  apply integral_congr_ae
  filter_upwards [e] with x hx
  rw [hx]

lemma he_select :
    ∃ g : (E3 → ℂ) → (Fin 3 → E3 → ℂ), ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f →
      (∀ i, MemLp (g f i) 2) ∧ IsWeakGrad f (g f) := by
  classical
  let g (f : (E3 → ℂ)) := if hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f then hf.2.choose else 0
  refine ⟨g, fun f hf => ?_⟩
  simp only [g, dif_pos hf]
  exact hf.2.choose_spec

lemma he_root_integrable {α : Type} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {f : α → ℂ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => w x * ‖f x‖^2) μ) :
    MemLp (fun x => (Real.sqrt (w x) : ℂ) * f x) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (((Complex.continuous_ofReal.measurable.comp hw.sqrt).aestronglyMeasurable).mul hf)).mpr
  change Integrable (fun x => ‖(Real.sqrt (w x) : ℂ) * f x‖ ^ 2) μ
  simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hn _)] using hi


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Polarize the actual one-electron form. Uniqueness is used only
for the weak gradient. The nuclear term is a weighted L² pairing. -/
lemma he_atomic (Z : ℕ)
    (hn : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → Integrable (fun x => (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2)) :
    ∃ K : (E3 → ℂ) → (E3 → ℂ) → ℂ,
    (∀ f g, K g f = star (K f g)) ∧
    (∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ c : ℂ,
        K f (g+c • h) = K f g + c*K f h) ∧
    ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f →
      K f f = (((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨D, hD⟩ := he_select
  let w := fun x : E3 => (Z : ℝ) / ‖x‖
  let W (f : (E3 → ℂ)) := fun x => (Real.sqrt (w x) : ℂ) * f x
  have hw (x) : 0 ≤ w x := div_nonneg (Nat.cast_nonneg Z) (norm_nonneg x)
  have hm (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) : MemLp (W f) 2 :=
    he_root_integrable (measurable_const.div measurable_norm) hw hf.1.aestronglyMeasurable (hn f hf)
  refine ⟨fun f g => (1/2 : ℂ) * (∑ i, inner2 (D f i) (D g i)) - inner2 (W f) (W g),
      ?_, ?_, ?_⟩
  · intro f g
    simp only [star_sub, star_mul, star_sum, ← inner_flip, star_div₀, star_one, star_ofNat]
    ring
  · intro f g h hf hg hh c
    have hgm := hD g hg
    have hhm := hD h hh
    have hsm := hD _ (he_combine hg hh c)
    have he (i : Fin 3) :
        D (g+c • h) i =ᵐ[volume] D g i + c • D h i :=
      he_grad_unique hsm.1 (fun j => (hgm.1 j).add ((hhm.1 j).const_mul c)) hsm.2
        (he_grad_linear hg.1 hgm.1 hgm.2 hh.1 hhm.1 hhm.2 c) i
    have hwc : W (g+c • h) = W g + c • W h := by
      funext x
      simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hd (i : Fin 3) :
        inner2 (D f i) (D (g+c • h) i) =
          inner2 (D f i) (D g i) + c * inner2 (D f i) (D h i) := by
      rw [he_inner_ae (he i), he_inner_lin ((hD f hf).1 i) (hgm.1 i) (hhm.1 i)]
    simp only [hd, hwc, he_inner_lin (hm f hf) (hm g hg) (hm h hh), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  · intro f hf
    have hw2 : inner2 (W f) (W f) =
        ((∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_mass]
      simp only [W, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hw _), w]
    dsimp only
    rw [hw2, he_dir hf.1 (hD f hf).1 (hD f hf).2]
    simp only [inner_self_mass, Complex.ofReal_re, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]


section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
lemma he_sum_v (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    OMA.S_helium_hartree_fock_ground_state_unique.H1 (∑ i, c i • x i) := by
  classical
  suffices ∀ s : Finset ι, OMA.S_helium_hartree_fock_ground_state_unique.H1 (∑ i ∈ s, c i • x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using he_zero
  | @insert i s h hs =>
    rw [Finset.sum_insert h, add_comm]
    exact he_combine hs (hx i) (c i)

set_option maxHeartbeats 800000 in
lemma he_sum_fun (b : (E3 → ℂ) → ℂ)
    (hb : ∀ g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ t : ℂ, b (g + t • h) = b g + t * b h)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    b (∑ i, c i • x i) = (fun i => b (x i)) ⬝ᵥ c := by
  classical
  have hz := hb 0 0 he_zero he_zero 1
  simp only [one_smul, add_zero, one_mul] at hz
  have hb0 : b 0 = 0 := add_left_cancel (show b 0 + b 0 = b 0 + 0 by rw [← hz, add_zero])
  have step (s : Finset ι) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (∑ i ∈ s, c i • x i) ∧
      b (∑ i ∈ s, c i • x i) = ∑ i ∈ s, b (x i) * c i := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, he_zero, hb0, and_self]
    | @insert i s hi hs =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (c i • x i)]
      exact ⟨he_combine hs.1 (hx i) _, by rw [hb _ _ hs.1 (hx i), hs.2]; ring⟩
  exact (step _).2

lemma he_sum_ip {p : (E3 → ℂ)} (hp : MemLp p 2) (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i))
    (c : ι → ℂ) :
    inner2 p (∑ i, c i • x i) = (fun i => inner2 p (x i)) ⬝ᵥ c :=
  he_sum_fun (inner2 p) (fun _ _ hg hh => he_inner_lin hp hg.1 hh.1) x hx c

set_option maxHeartbeats 800000 in
/-- A diagonal quadratic form on a finite linear combination is a
quadratic form for a finite matrix, without a linear independence assumption. -/
lemma he_dm (B : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hb : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → B g f = star (B f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, B f (g+z • h) = B f g + z * B f h)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    star c ⬝ᵥ (Matrix.of fun i j => B (x i) (x j)) *ᵥ c =
      B (∑ i, c i • x i) (∑ i, c i • x i) := by
  let y := ∑ i, c i • x i
  have hy : OMA.S_helium_hartree_fock_ground_state_unique.H1 y := he_sum_v x hx c
  have hfun (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      B f y = (fun i => B f (x i)) ⬝ᵥ c :=
    he_sum_fun _ (fun g h => hl f g h hf) x hx c
  change _ = B y y
  conv_rhs => rw [hb y y hy hy, hfun y hy]
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hri : ((Matrix.of fun i j => B (x i) (x j)) *ᵥ c) i =
      B (x i) y := (hfun _ (hx i)).symm
  rw [hri, hb y (x i) hy (hx i)]

lemma he_dm_ip (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    star c ⬝ᵥ (Matrix.of fun i j => inner2 (x i) (x j)) *ᵥ c =
      inner2 (∑ i, c i • x i) (∑ i, c i • x i) :=
  he_dm inner2 (fun f g _ _ => inner_flip f g)
    (fun _ _ _ hf hg hh => he_inner_lin hf.1 hg.1 hh.1) x hx c

set_option maxHeartbeats 800000 in
lemma he_matrix_real {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (c : ι → ℂ) : (star c ⬝ᵥ M *ᵥ c).im = 0 := by
  have h : star (star c ⬝ᵥ M *ᵥ c) = star c ⬝ᵥ M *ᵥ c := by
    simp only [mulVec, dotProduct, star_sum, star_mul, star_star, Finset.mul_sum,
      Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [IsHermitian.ext_iff.mp hM i j]
    ring
  have t := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at t
  linarith

lemma he_real_psd {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (h : ∀ c : ι → ℂ, 0 ≤ (star c ⬝ᵥ M *ᵥ c).re) : M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hM fun c =>
    Complex.nonneg_iff.mpr ⟨h c, (he_matrix_real hM c).symm⟩

omit [Fintype ι] in
lemma he_ip_matrix (x : ι → (E3 → ℂ)) :
    (Matrix.of fun i j => inner2 (x i) (x j)).IsHermitian :=
  IsHermitian.ext fun i j => (inner_flip (x j) (x i)).symm

set_option maxHeartbeats 800000 in
lemma he_defect_psd (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i))
    (p : (E3 → ℂ)) (hp : MemLp p 2) (hu : inner2 p p = 1) :
    let v := fun i => inner2 p (x i)
    (Matrix.of (fun i j => inner2 (x i) (x j)) - vecMulVec (star v) v).PosSemidef := by
  intro v
  apply he_real_psd ((he_ip_matrix x).sub (he_rank_positive v).isHermitian)
  intro c
  rw [he_eval_sub, he_eval_rank, he_dm_ip x hx, sub_nonneg]
  have hb := (projection_test hp hu (he_sum_v x hx c).1).1
  rw [he_sum_ip hp x hx] at hb
  exact hb

end


lemma he_real_star (s : ℝ) : star (s : ℂ) = s := by simp

section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
/-- Convert the one-body assumptions to the two finite matrices used by
the tensor bound, including the exact diagonal on every combination. -/
lemma he_form (A : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (hlin : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (u : (E3 → ℂ)) (hu : MemLp u 2)
    (d a : ℝ)
    (ha : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 u f‖^2) :
    let M := Matrix.of (fun i j => inner2 (x i) (x j))
    let e := fun i => inner2 u (x i)
    let C := Matrix.of (fun i j => A (x i) (x j)) +
      (d : ℂ) • M + ((3*a/8 : ℝ) : ℂ) • vecMulVec (star e) e
    C.PosSemidef ∧ ∀ c : ι → ℂ,
      let f := ∑ i, c i • x i
      (star c ⬝ᵥ C *ᵥ c).re =
        (A f f).re + d*(inner2 f f).re + 3*a/8*‖inner2 u f‖^2 := by
  intro M e C
  have diag (c : ι → ℂ) :
      let f := ∑ i, c i • x i
      (star c ⬝ᵥ C *ᵥ c).re =
        (A f f).re + d*(inner2 f f).re + 3*a/8*‖inner2 u f‖^2 := by
    dsimp only [C, M, e]
    rw [he_eval_add, he_eval_add, he_eval_scale, he_eval_scale, he_dm A hA hlin x hx,
      he_dm_ip x hx, he_eval_rank, he_sum_ip hu x hx]
  refine ⟨he_real_psd ?_ (fun c => (diag c).symm ▸ ha _ (he_sum_v x hx c)), diag⟩
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [C, M, e, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, star_add, star_mul, he_real_star,
    ← hA _ _ (hx j) (hx i), ← inner_flip]
  ring

/-- The contraction by p in one factor produces a single orbital in the
orthogonal complement of p in the other factor. -/
lemma he_take (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i))
    (p : (E3 → ℂ)) (hp : MemLp p 2) (y c : ι → ℂ)
    (hz : ((fun i => inner2 p (x i)) * y) ⬝ᵥ c = 0) :
    inner2 p (∑ i, (c*y) i • x i) = 0 := by
  rw [he_sum_ip hp x hx]
  refine Eq.trans ?_ hz
  simp only [dotProduct, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- In the normalization of the project the chosen gap is Z²/1000. -/
lemma he_shift {E a : ℝ} (h : E ≤ -(143/200)*a) :
    (E+a/1000)/2 + a/8 ≤ -(29/125)*a := by
  linarith

set_option maxHeartbeats 800000 in
lemma he_shift_form (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (d : ℝ)
    (hk : ∀ f g, K g f = star (K f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ,
        K f (g+z • h) = K f g + z * K f h) :
    let A := fun f g => K f g - (d : ℂ) * inner2 f g
    (∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g)) ∧
    (∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ,
        A f (g+z • h) = A f g + z * A f h) ∧
    ∀ f, (A f f).re = (K f f).re - d * (inner2 f f).re := by
  dsimp only
  refine ⟨?_, ?_, fun f => by rw [Complex.sub_re, Complex.re_ofReal_mul]⟩
  · intro f g _ _
    rw [hk f g, inner_flip f g, star_sub, star_mul, he_real_star]
    ring
  · intro f g h hf hg hh z
    rw [hl _ _ _ hf hg hh, he_inner_lin hf.1 hg.1 hh.1]
    ring

end

/-! The repulsion form is the ordinary Gram form of weighted products
on six-dimensional space. This also handles its singular kernel on the
diagonal, where the integral conventions give a value of zero. -/

lemma he_root_mul (a b : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    star ((Real.sqrt d : ℂ) * a) * ((Real.sqrt d : ℂ) * b) = (d : ℂ) * (star a * b) := by
  rw [star_mul, he_real_star]
  calc
    _ = ((Real.sqrt d : ℂ)^2) * (star a * b) := by ring
    _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hd]

lemma he_root_sq (a : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    ‖(Real.sqrt d : ℂ) * a‖^2 = d*‖a‖^2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hd]

set_option maxHeartbeats 800000 in
lemma he_weight (f g : (E3 → ℂ)) (hf : MemLp f 2) (hg : MemLp g 2)
    (hi : Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
      (volume.prod volume)) :
    MemLp (fun z : E3 × E3 =>
      (Real.sqrt ((dist z.1 z.2)⁻¹) : ℂ) * (f z.1 * g z.2)) 2 (volume.prod volume) := by
  refine he_root_integrable (w := fun z : E3 × E3 => (dist z.1 z.2)⁻¹)
    (f := fun z => f z.1 * g z.2) (measurable_fst.dist measurable_snd).inv
    (fun _ => inv_nonneg.mpr dist_nonneg) ?_ ?_
  · exact hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  · simpa only [norm_mul, mul_pow, div_eq_mul_inv, mul_comm (dist _ _)⁻¹] using hi

lemma he_L_real {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℂ) :
    ((∫ z, star (f z) * f z ∂μ) : ℂ).re = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  simp_rw [← square_as_product, integral_complex_ofReal, Complex.ofReal_re]

lemma he_L_cross {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f g : Ω → ℂ) :
    (∫ z, star (g z) * f z ∂μ) = star (∫ z, star (f z) * g z ∂μ) := by
  rw [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [starRingEnd_apply, star_mul, star_star]

set_option maxHeartbeats 800000 in
lemma he_L_add {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (c : ℂ) :
    (∫ z, star (f z) * ((g+c • h) z) ∂μ) = (∫ z, star (f z) * g z ∂μ) +
      c * ∫ z, star (f z) * h z ∂μ := by
  have hw : (fun z => star (f z) * ((g+c • h) z)) =
      fun z => star (f z) * g z + c * (star (f z) * h z) := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hw, ← integral_const_mul]
  exact integral_add (hf.star.integrable_mul hg) ((hf.star.integrable_mul hh).const_mul c)

set_option maxHeartbeats 800000 in
lemma he_young {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p f : Ω → ℂ} (hp : MemLp p 2 μ) (hf : MemLp f 2 μ) (c : ℂ) :
    2 * (star c * ∫ z, star (p z) * f z ∂μ).re -
      ‖c‖^2 * (∫ z, star (p z) * p z ∂μ).re ≤ ∫ z, ‖f z‖^2 ∂μ := by
  have hc : Integrable (fun z => star c * (star (p z) * f z)) μ :=
    (hp.star.integrable_mul hf).const_mul _
  have hr : Integrable (fun z => (star c * (star (p z) * f z)).re) μ := hc.re
  have hre : (∫ z, (star c * (star (p z) * f z)).re ∂μ) =
      (∫ z, star c * (star (p z) * f z) ∂μ).re := integral_re hc
  have hps : Integrable (fun z => ‖p z‖^2) μ := hp.norm.integrable_sq
  rw [he_L_real, ← integral_const_mul, ← hre, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hr.const_mul (2:ℝ)) (hps.const_mul _)]
  refine integral_mono (Integrable.sub (hr.const_mul (2:ℝ))
    (hps.const_mul _)) hf.norm.integrable_sq (fun z => ?_)
  change 2 * (star c * (star (p z) * f z)).re - ‖c‖^2 * ‖p z‖^2 ≤ ‖f z‖^2
  have h := Complex.re_le_norm (star c * (star (p z) * f z))
  rw [norm_mul, norm_mul, norm_star, norm_star] at h
  nlinarith only [h, sq_nonneg (‖c‖ * ‖p z‖ - ‖f z‖)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_pair (hn : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
    Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
      (volume.prod volume)) :
    ∃ C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ,
    (∀ f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k →
      C f g h k = ∫ x, ∫ y, star (f x * g y) * (h x * k y) / (dist x y : ℂ)) ∧
    (∀ f g h k, C h k f g = star (C f g h k)) ∧
    (∀ f g h k, C g f k h = C f g h k) ∧
    (∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l) ∧
    (∀ p, OMA.S_helium_hartree_fock_ground_state_unique.H1 p →
      (C p p p p).re = ∫ x, ∫ y, ‖p x‖^2 * ‖p y‖^2 / dist x y) ∧
    (∀ p f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 p → OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → ∀ z : ℂ,
      2 * (star z * (C p p f g - C p p h k)).re - ‖z‖^2 * (C p p p p).re ≤
        ∫ x, ∫ y, ‖f x * g y - h x * k y‖ ^ 2 / dist x y) := by
  let μ : Measure (E3 × E3) := volume.prod volume
  let w := fun z : E3 × E3 => (dist z.1 z.2)⁻¹
  let U (f g : (E3 → ℂ)) (z : E3 × E3) :=
    (Real.sqrt (w z) : ℂ) * (f z.1 * g z.2)
  let C (f g h k : (E3 → ℂ)) := ∫ z, star (U f g z) * U h k z ∂μ
  have hw (z) : 0 ≤ w z := inv_nonneg.mpr dist_nonneg
  have hm (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) : MemLp (U f g) 2 μ :=
    he_weight f g hf.1 hg.1 (hn f g hf hg)
  have hd (f g h k) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (hk : OMA.S_helium_hartree_fock_ground_state_unique.H1 k) :
      C f g h k = ∫ x, ∫ y, star (f x * g y) * (h x * k y) / (dist x y : ℂ) := by
    have hi : Integrable (fun z => star (U f g z) * U h k z) (volume.prod volume) :=
      (hm f g hf hg).star.integrable_mul (hm h k hh hk)
    unfold C μ
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => integral_congr_ae ?_
    refine Eventually.of_forall fun y => ?_
    dsimp only [U]
    rw [he_root_mul _ _ _ (hw _)]
    dsimp only [w]
    rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  refine ⟨C, hd, fun _ _ _ _ => he_L_cross _ _, ?_, ?_, ?_, ?_⟩
  · intro f g h k
    unfold C μ
    rw [← integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
      (fun z => star (U f g z) * U h k z)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only [U, w, Prod.fst_swap, Prod.snd_swap]
    rw [dist_comm z.2 z.1, mul_comm (f z.2), mul_comm (h z.2)]
  · intro f g h k l hf hg hh hk hl t
    have hu : U (h+t • k) l = U h l + t • U k l := by
      funext z
      dsimp only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    unfold C
    rw [hu]
    exact he_L_add (hm f g hf hg) (hm h l hh hl) (hm k l hk hl) t
  · intro p hp
    unfold C
    rw [he_L_real]
    have hi : Integrable (fun z => ‖U p p z‖^2) (volume.prod volume) :=
      (hm p p hp hp).norm.integrable_sq
    unfold μ
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => integral_congr_ae ?_
    refine Eventually.of_forall fun y => ?_
    dsimp only [U]
    rw [he_root_sq _ _ (hw _), norm_mul, mul_pow]
    dsimp only [w]
    rw [div_eq_mul_inv, mul_comm]
  · intro p f g h k hp hf hg hh hk z
    have hf1 := hm f g hf hg
    have hf2 := hm h k hh hk
    have hpp := hm p p hp hp
    have ht := he_young hpp (hf1.sub hf2) z
    have sub : (∫ y, star (U p p y) * ((U f g - U h k) y) ∂μ) =
        C p p f g - C p p h k := by
      simp only [Pi.sub_apply, mul_sub, C]
      exact integral_sub (hpp.star.integrable_mul hf1) (hpp.star.integrable_mul hf2)
    rw [sub] at ht
    refine ht.trans_eq ?_
    have hi : Integrable (fun a => ‖(U f g - U h k) a‖^2) (volume.prod volume) :=
      (hf1.sub hf2).norm.integrable_sq
    unfold μ
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => integral_congr_ae ?_
    refine Eventually.of_forall fun y => ?_
    dsimp only [U, Pi.sub_apply]
    rw [← mul_sub, he_root_sq _ _ (hw _)]
    dsimp only [w]
    rw [div_eq_mul_inv, mul_comm]

/-- The same relation in the second ket slot. -/
lemma he_lin2 (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l) :
    ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g l (h+t • k) = C f g l h + t * C f g l k := by
  intro f g h k l hf hg hh hk hu t
  rw [hs g f, hl _ _ _ _ _ hg hf hh hk hu, hs f g l h, hs f g l k]

/-! Constrained variation. First homogenize the restricted problem.
We multiply by the square of the squared norm before differentiating. -/

lemma he_line_smul (b : (E3 → ℂ) → ℂ)
    (h : ∀ g k, OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → ∀ t : ℂ, b (g+t • k) = b g + t*b k)
    (g) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (t : ℂ) : b (t • g) = t * b g := by
  have x := h 0 0 he_zero he_zero 1
  simp only [one_smul, add_zero, one_mul] at x
  have hb : b 0 = 0 := add_left_cancel (show b 0 + b 0 = b 0 + 0 by rw [← x, add_zero])
  simpa only [zero_add, hb] using h 0 g he_zero hg t

set_option maxHeartbeats 800000 in
lemma he_smul_pair (A : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : ∀ f g, A g f = star (A f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (c : ℝ) :
    A ((c : ℂ) • f) ((c : ℂ) • f) = ((c^2 : ℝ) : ℂ) * A f f := by
  have h1 (g) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (a : ℂ) : A g (a • f) = a * A g f :=
    he_line_smul (A g) (fun k l => hl g k l hg) f hf a
  rw [h1 _ (he_scale hf _), ha f, h1 _ hf, star_mul, he_real_star,
    ← ha f f, Complex.ofReal_pow]
  ring

set_option maxHeartbeats 800000 in
lemma he_smul_four (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (c : ℝ) :
    let v := (c : ℂ) • f
    C v v v v = ((c^4 : ℝ) : ℂ) * C f f f f := by
  intro v
  have hv : OMA.S_helium_hartree_fock_ground_state_unique.H1 v := he_scale hf _
  have h1 (x y) (hx : OMA.S_helium_hartree_fock_ground_state_unique.H1 x) (hy : OMA.S_helium_hartree_fock_ground_state_unique.H1 y) :
      C x y v v = (c : ℂ)^2 * C x y f f := by
    have k1 : C x y v v = (c : ℂ) * C x y f v :=
      he_line_smul (fun w => C x y w v)
        (fun g h hg hh => hl x y g h v hx hy hg hh hv) f hf _
    have k2 : C x y f v = (c : ℂ) * C x y f f :=
      he_line_smul (C x y f)
        (fun g h hg hh => he_lin2 C hs hl x y g h f hx hy hg hh hf) f hf _
    rw [k1,k2,sq,mul_assoc]
  rw [h1 v v hv hv, hc f f, h1 f f hf hf, star_mul, star_pow, he_real_star,
    ← hc f f f f, Complex.ofReal_pow]
  ring

set_option maxHeartbeats 800000 in
lemma he_homogeneous (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hk : ∀ f g, K g f = star (K f g))
    (hkl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, K f (g+z • h) = K f g + z * K f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (E : ℝ)
    (he : ∀ u, OMA.S_helium_hartree_fock_ground_state_unique.H1 u → inner2 u u = 1 → E ≤ 2 * (K u u).re + (C u u u u).re)
    (w) (hw : OMA.S_helium_hartree_fock_ground_state_unique.H1 w) (hm : 0 < (inner2 w w).re) :
    E * (inner2 w w).re^2 ≤ 2 * (K w w).re * (inner2 w w).re + (C w w w w).re := by
  let m := (inner2 w w).re
  let c := (Real.sqrt m)⁻¹
  have mpos : 0 < m := hm
  have e2 : c^2 = m⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt mpos.le]
  have e4 : c^4 = (m^2)⁻¹ := by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, e2, inv_pow]
  have hn : inner2 ((c:ℂ) • w) ((c:ℂ) • w) = 1 := by
    rw [he_smul_pair inner2 inner_flip (fun _ _ _ hf hg hh =>
      he_inner_lin hf.1 hg.1 hh.1) w hw c, e2]
    have hh : inner2 w w = (m:ℂ) := by
      dsimp only [m]
      rw [inner_self_mass, Complex.ofReal_re]
    rw [hh, ← Complex.ofReal_mul, inv_mul_cancel₀ mpos.ne', Complex.ofReal_one]
  have h := he _ (he_scale hw _) hn
  have sc := he_smul_four C hc hs hl w hw c
  dsimp only at sc
  rw [he_smul_pair K hk hkl w hw c, sc, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    e2, e4] at h
  change E * m^2 ≤ 2 * _ * m + _
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg m)).trans_eq ?_
  field_simp

set_option maxHeartbeats 800000 in
lemma he_diff_exists (a b c d e : ℝ) :
    HasDerivAt (fun t : ℝ => a+t*(b+t*(c+t*(d+t*e)))) b 0 := by
  have ha := hasDerivAt_const (0 : ℝ) a
  have hb := hasDerivAt_const (0 : ℝ) b
  have hc := hasDerivAt_const (0 : ℝ) c
  have hd := hasDerivAt_const (0 : ℝ) d
  have he := hasDerivAt_const (0 : ℝ) e
  have ht := hasDerivAt_id' (0 : ℝ)
  have hu := ha.add (ht.mul (hb.add (ht.mul (hc.add (ht.mul (hd.add (ht.mul he)))))))
  simp only [Pi.add_apply, Pi.mul_apply, zero_mul, mul_zero, one_mul, zero_add, add_zero] at hu
  exact hu

lemma he_diff_two (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a+t*(b+t*c)) b 0 := by
  simpa using he_diff_exists a b c 0 0

set_option maxHeartbeats 800000 in
lemma he_stationary (m k d : ℝ → ℝ) (m' k' d' : ℝ)
    (hm : HasDerivAt m (2*m') 0) (hk : HasDerivAt k (2*k') 0)
    (hd : HasDerivAt d (4*d') 0)
    (h1 : m 0 = 1)
    (he : ∀ t, 0 < m t → (2 * k 0 + d 0) * m t ^ 2 ≤ 2 * k t * m t + d t) :
    k' + d' = (k 0 + d 0) * m' := by
  have hw : IsLocalMin (fun t => 2*k t*m t + d t - (2*k 0+d 0)*(m t)^2) 0 := by
    have ht := hm.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < m 0 by rw [h1]; norm_num))
    filter_upwards [ht] with t ht
    rw [h1]
    linarith only [he t ht]
  have hdif := (((hk.const_mul 2).mul hm).add hd).sub ((hm.pow 2).const_mul (2*k 0+d 0))
  have h := hw.hasDerivAt_eq_zero hdif
  norm_num [h1] at h
  linarith

lemma he_star_real (z : ℂ) : (star z).re = z.re := by simp

set_option maxHeartbeats 800000 in
lemma he_pair_derivative (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (p f : (E3 → ℂ))
    (hk : ∀ f g, K g f = star (K f g))
    (hl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, K f (g+z • h) = K f g + z * K f h)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
    let w := fun t : ℝ => p + (t:ℂ) • f
    HasDerivAt (fun t => (K (w t) (w t)).re) (2 * (K p f).re) 0 := by
  intro w
  have ex (t : ℝ) : (K (w t) (w t)).re =
      (K p p).re + t * (2 * (K p f).re + t * (K f f).re) := by
    have hw := he_combine hp hf (t:ℂ)
    have left (x) (hx : OMA.S_helium_hartree_fock_ground_state_unique.H1 x) :
        (K (w t) x).re = (K p x).re + t * (K f x).re := by
      rw [hk x (w t)]
      unfold w
      rw [hl _ _ _ hx hp hf, he_star_real, Complex.add_re, Complex.re_ofReal_mul,
        hk x p, hk x f, he_star_real, he_star_real]
    have right : K (w t) (w t) = K (w t) p + (t:ℂ) * K (w t) f :=
      hl _ _ _ hw hp hf _
    rw [right, Complex.add_re, Complex.re_ofReal_mul, left p hp, left f hf, hk p f,
      he_star_real]
    ring
  simp_rw [ex]
  exact he_diff_two _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_direct_derivative (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ) (p f : (E3 → ℂ))
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
    let w := fun t : ℝ => p + (t:ℂ) • f
    HasDerivAt (fun t => (C (w t) (w t) (w t) (w t)).re) (4*(C p p f p).re) 0 := by
  intro w
  have hl' := he_lin2 C hs hl
  have rev (a b c d) : (C a b c d).re = (C c d a b).re := by
    rw [hc c d, he_star_real]
  let b2 := 2*((C p p f f).re + (C p f p f).re + (C p f f p).re)
  have ex (t : ℝ) : (C (w t) (w t) (w t) (w t)).re =
      (C p p p p).re + t * (4 * (C p p f p).re + t *
        (b2 + t * (4 * (C f f f p).re + t * (C f f f f).re))) := by
    have hw : OMA.S_helium_hartree_fock_ground_state_unique.H1 (w t) := he_combine hp hf _
    have bet (a b) (ha : OMA.S_helium_hartree_fock_ground_state_unique.H1 a) (hb : OMA.S_helium_hartree_fock_ground_state_unique.H1 b) :
        (C a b (w t) (w t)).re =
        (C a b p p).re + t*(C a b p f).re + t*((C a b f p).re + t*(C a b f f).re) := by
      have heq : C a b (w t) (w t) = C a b p (w t) + (t:ℂ) * C a b f (w t) :=
        hl _ _ _ _ _ ha hb hp hf hw _
      rw [heq]
      unfold w
      rw [hl' _ _ _ _ _ ha hb hp hf hp, hl' _ _ _ _ _ ha hb hp hf hf]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
    have bra (a b) (ha : OMA.S_helium_hartree_fock_ground_state_unique.H1 a) (hb : OMA.S_helium_hartree_fock_ground_state_unique.H1 b) :
        (C (w t) (w t) a b).re =
        (C p p a b).re + t*(C p f a b).re + t*((C f p a b).re + t*(C f f a b).re) := by
      rw [rev, bet a b ha hb, rev a b p p, rev a b p f, rev a b f p, rev a b f f]
    rw [bet _ _ hw hw, bra p p hp hp, bra p f hp hf, bra f p hf hp, bra f f hf hf]
    rw [rev f p p p, rev p f p p, rev f f p p, rev f p f f, rev p f f f]
    rw [hs p p f p, hs f f f p, hs p f p f, hs p f f p]
    dsimp only [b2]
    ring
  simp_rw [ex]
  exact he_diff_exists _ _ _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Euler equation, obtained by testing both a real and an
imaginary variation. This uses only the constrained minimum. -/
lemma he_euler (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hk : ∀ f g, K g f = star (K f g))
    (hkl : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, K f (g+z • h) = K f g + z * K f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (p) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hu : inner2 p p = 1)
    (he : ∀ u, OMA.S_helium_hartree_fock_ground_state_unique.H1 u → inner2 u u = 1 →
      2 * (K p p).re + (C p p p p).re ≤ 2 * (K u u).re + (C u u u u).re) :
    ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f →
      K p f + C p p f p = (((K p p).re + (C p p p p).re : ℝ) : ℂ) * inner2 p f := by
  have hm := he_homogeneous K C hk hkl hc hs hl _ he
  have realPart (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      (K p f).re + (C p p f p).re = ((K p p).re + (C p p p p).re) * (inner2 p f).re := by
    let w := fun t : ℝ => p+(t:ℂ) • f
    have h0 : w 0 = p := by simp [w]
    have hw (t) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (w t) := he_combine hp hf _
    have hd1 := he_pair_derivative inner2 p f inner_flip
      (fun _ _ _ hx hy hz => he_inner_lin hx.1 hy.1 hz.1) hp hf
    have hd2 := he_pair_derivative K p f hk hkl hp hf
    have hd3 := he_direct_derivative C p f hc hs hl hp hf
    have resid := he_stationary
      (fun t => (inner2 (w t) (w t)).re)
      (fun t => (K (w t) (w t)).re)
      (fun t => (C (w t) (w t) (w t) (w t)).re)
      _ _ _ hd1 hd2 hd3 (by rw [h0, hu, Complex.one_re])
      (fun t => by rw [h0]; exact hm (w t) (hw t))
    rw [h0] at resid
    exact resid
  intro f hf
  have ik := he_line_smul (K p) (fun g h => hkl p g h hp) f hf Complex.I
  have idr := he_line_smul (fun x => C p p x p) (fun g h hg hh => hl p p g h p hp hp hg hh hp)
    f hf Complex.I
  have im := he_line_smul (inner2 p) (fun _ _ hg hh => he_inner_lin hp.1 hg.1 hh.1)
    f hf Complex.I
  apply Complex.ext
  · rw [Complex.add_re, Complex.re_ofReal_mul]
    exact realPart f hf
  · have h := realPart _ (he_scale hf Complex.I)
    rw [ik, idr, im] at h
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
    rw [Complex.add_im, Complex.im_ofReal_mul]
    linarith

section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
lemma he_image_gram (x : ι → (E3 → ℂ)) (hx : ∀ i, MemLp (x i) 2) (c : ι → ℂ) :
    inner2 (∑ i, c i • x i) (∑ i, c i • x i) =
      star c ⬝ᵥ (Matrix.of fun i j => inner2 (x i) (x j)) *ᵥ c := by
  let y := ∑ i, c i • x i
  have hy : MemLp y 2 := by
    have hy' : y = fun z => ∑ i, c i * x i z := by
      funext z
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy']
    exact memLp_finsetSum _ fun i _ => (hx i).const_mul (c i)
  have rhs (f : (E3 → ℂ)) (hf : MemLp f 2) :
      inner2 f y = (fun i => inner2 f (x i)) ⬝ᵥ c := by
    unfold inner2 y dotProduct
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hi (i) : Integrable (fun z => star (f z) * (c i * x i z)) :=
      hf.star.integrable_mul ((hx i).const_mul (c i))
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp; ring)
  change inner2 y y = _
  rw [inner_flip y y, rhs y hy]
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_flip y (x i), rhs _ (hx i)]
  rfl

set_option maxHeartbeats 800000 in
/-- The squared norm of a combination of the Coulomb images can be
computed on the original orbitals. No representative choices for S are
required beyond its two pairings. -/
lemma he_image (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ) (p : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (x : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (c : ι → ℂ) :
    let f := ∑ i, c i • x i
    (∫ z, ‖(∑ i, c i • S (x i)) z‖^2) = (C f p p f).re := by
  intro f
  have hb (g h : (E3 → ℂ)) (_ : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (_ : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) : C h p p g = star (C g p p h) := by
    rw [← hc g p p h, hs h p p g]
  have heq : (Matrix.of fun i j => inner2 (S (x i)) (S (x j))) =
      Matrix.of (fun i j => C (x i) p p (x j)) := by
    ext i j
    exact hS _ _ (hx i) (hx j)
  have eq := he_image_gram (fun i => S (x i)) (fun i => hm _ (hx i)) c
  rw [heq, he_dm (fun f g => C f p p g) hb
    (fun f g h hf hg hh => he_lin2 C hs hl f p g h p hf hp hg hh hp) x hx] at eq
  rw [inner_self_mass] at eq
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re eq)

end

section
variable {ι : Type} [Fintype ι]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- A bound on every finite sum of spatial product functions orthogonal
to the reference. The operators M and K below occur through finite matrices.
They do not require any finite-dimensional approximation of the orbitals. -/
lemma he_all (a d : ℝ) (p e : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hpu : inner2 p p = 1)
    (he : MemLp e 2) (heu : inner2 e e = 1) (hov : 982/1000 ≤ ‖inner2 e p‖)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (haL : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (h_pos : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2)
    (h_ex : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → inner2 p f = 0 →
      (C f p p f).re ≤ (A f f).re + d*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re)
    (x y : ι → (E3 → ℂ)) (hx : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i)) (hy : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (y i))
    (j : ι) (hjx : x j = p) (hjy : y j = p) (c : ι → ℂ)
    (hz : ((fun i => inner2 p (x i)) * (fun i => inner2 p (y i))) ⬝ᵥ c = 0) :
    let M := fun v : ι → (E3 → ℂ) => Matrix.of (fun i j => inner2 (v i) (v j))
    let K := fun v : ι → (E3 → ℂ) => Matrix.of (fun i j => A (v i) (v j))
    let b := fun v : ι → (E3 → ℂ) => fun i => inner2 p (v i)
    (∫ z, ‖(∑ i, (c * b y) i • S (x i)) z‖^2) +
      (∫ z, ‖(∑ i, (c * b x) i • S (y i)) z‖^2) ≤
    (star c ⬝ᵥ (K x ⊙ M y) *ᵥ c).re + (star c ⬝ᵥ (M x ⊙ K y) *ᵥ c).re := by
  intro M K b
  let u := fun v : ι → (E3 → ℂ) => fun i => inner2 e (v i)
  have hU (v : ι → (E3 → ℂ)) (hv : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (v i)) :=
    he_form A hA haL v hv e he d a h_pos
  have contract (v : ι → (E3 → ℂ)) (hv : ∀ i, OMA.S_helium_hartree_fock_ground_state_unique.H1 (v i)) (w : ι → ℂ)
      (hw : (b v * w) ⬝ᵥ c = 0) :
      (∫ z, ‖(∑ i, (c * w) i • S (v i)) z‖^2) ≤
      (star (c*w) ⬝ᵥ
        (K v + (d:ℂ) • M v + ((3*a/8:ℝ):ℂ) • vecMulVec (star (u v)) (u v)) *ᵥ (c*w)).re +
      a/16 * (star (c*w) ⬝ᵥ (M v) *ᵥ (c*w)).re := by
    have h1 := he_take v hv p hp.1 w c hw
    have h2 := h_ex _ (he_sum_v v hv (c*w)) h1
    have hh := he_image C p S hp hc hs hl hm hS v hv (c*w)
    have hvd := (hU v hv).2 (c*w)
    exact hh.trans_le (h2.trans_eq (congrArg₂ (· + ·) hvd.symm
      (congrArg (fun t : ℂ => a/16*t.re) (he_dm_ip v hv (c*w)).symm)))
  have one : (M x ⊙ M y) j j = 1 := by
    simp only [M, hadamard_apply, Matrix.of_apply, hjx, hjy, hpu, mul_one]
  have zero : ((M x ⊙ M y) *ᵥ c) j = 0 := by
    simpa only [M, mulVec, dotProduct, hadamard_apply, Matrix.of_apply, hjx, hjy,
      Pi.mul_apply] using hz
  have ho : (982/1000 : ℝ)^4 ≤ ‖u x j * u y j‖^2 := by
    rw [show u x j = inner2 e p by simp [u,hjx], show u y j = inner2 e p by simp [u,hjy],
      norm_mul, ← sq, ← pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hov 4
  have hz' : (b y * b x) ⬝ᵥ c = 0 := by rw [mul_comm]; exact hz
  exact he_tensorize (M x) (M y) (K x) (K y) (b x) (b y) (u x) (u y) c j a d _ _
    ha hd (he_defect_psd x hx p hp.1 hpu) (he_defect_psd y hy p hp.1 hpu)
    (he_defect_psd x hx e he heu) (he_defect_psd y hy e he heu)
    (hU x hx).1 (hU y hy).1 one hz zero ho (contract x hx (b y) hz)
    (contract y hy (b x) hz')

end

set_option maxHeartbeats 800000 in
/-! Specialization to a difference of products with the reference removed. -/
lemma he_triple (A : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ)
    (h10 : A 1 0 = star (A 0 1))
    (h02 : A 0 2 = star (A 2 0))
    (h12 : A 1 2 = star (A 2 1)) :
    let c := ![(1:ℂ), -1, -z]
    (star c ⬝ᵥ A *ᵥ c).re =
      (A 0 0).re + (A 1 1).re - 2*(A 0 1).re -
        2*(star z * (A 2 0 - A 2 1)).re + ‖z‖^2*(A 2 2).re := by
  intro c
  have aux : star c ⬝ᵥ A *ᵥ c = A 0 0 + A 1 1 - A 0 1 - star (A 0 1) -
      star z * (A 2 0 - A 2 1) - star (star z * (A 2 0 - A 2 1)) +
      ((‖z‖^2:ℝ):ℂ) * A 2 2 := by
    rw [square_as_product]
    simp [c, mulVec, dotProduct, Fin.sum_univ_three, h10, h02, h12, star_mul]
    ring
  rw [aux]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, he_star_real]
  ring

lemma he_scaled_mass (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (f g : (E3 → ℂ)) :
    (A f f * inner2 g g + inner2 f f * A g g).re =
      (A f f).re * (inner2 g g).re + (inner2 f f).re * (A g g).re := by
  rw [inner_self_mass, inner_self_mass]
  simp [Complex.mul_re]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_tripcost (A : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (p f g h k : (E3 → ℂ))
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (hk : OMA.S_helium_hartree_fock_ground_state_unique.H1 k)
    (hpu : inner2 p p = 1) (z : ℂ) :
    let M := fun v : Fin 3 → (E3 → ℂ) => Matrix.of (fun i j => inner2 (v i) (v j))
    let K := fun v : Fin 3 → (E3 → ℂ) => Matrix.of (fun i j => A (v i) (v j))
    let x := ![f,h,p]
    let y := ![g,k,p]
    let c := ![(1:ℂ), -1, -z]
    let s := inner2 p
    let q := fun u v => A p u * s v + s u * A p v
    let m := fun t => (inner2 t t).re
    (star c ⬝ᵥ (K x ⊙ M y) *ᵥ c).re + (star c ⬝ᵥ (M x ⊙ K y) *ᵥ c).re =
      (A f f).re*m g + m f*(A g g).re + (A h h).re*m k + m h*(A k k).re -
        2*(A f h * inner2 g k + inner2 f h * A g k).re -
        2*(star z * (q f g - q h k)).re + ‖z‖^2 * (2*(A p p).re) := by
  intro M K x y c s q m
  let J := (K x ⊙ M y) + (M x ⊙ K y)
  have hx (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i) := by fin_cases i <;> first | exact hf | exact hh | exact hp
  have hy (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (y i) := by fin_cases i <;> first | exact hg | exact hk | exact hp
  have herm (i j : Fin 3) : J j i = star (J i j) := by
    simp only [J, M, K, Matrix.add_apply, hadamard_apply, Matrix.of_apply,
      star_add, star_mul]
    rw [hA _ _ (hx i) (hx j), hA _ _ (hy i) (hy j), inner_flip (y i) (y j),
        inner_flip (x i) (x j)]
    ring
  have pp : (J 2 2).re = 2 * (A p p).re := by
    change (A p p * inner2 p p + inner2 p p * A p p).re = _
    rw [hpu, mul_one, one_mul, Complex.add_re, two_mul]
  rw [← he_eval_add, show (star c ⬝ᵥ J *ᵥ c).re = _ from
    he_triple J z (herm 0 1) (herm 2 0) (herm 2 1), pp]
  rw [show (J 0 0).re = _ from he_scaled_mass A f g,
      show (J 1 1).re = _ from he_scaled_mass A h k, ← add_assoc]
  rfl

set_option maxHeartbeats 800000 in
lemma he_apply_three (p f g h k : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ)) (hpu : inner2 p p = 1) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    let z := s f * s g - s h * s k
    let x := ![f,h,p]
    let y := ![g,k,p]
    let c := ![(1:ℂ), -1, -z]
    let b := fun v : Fin 3 → (E3 → ℂ) => fun i => inner2 p (v i)
    (b x * b y) ⬝ᵥ c = 0 ∧
      (∑ i, (c * b y) i • S (x i)) = s g • T f - s k • T h ∧
      (∑ i, (c * b x) i • S (y i)) = -(s h • T k - s f • T g) := by
  intro s T z x y c b
  constructor
  · simp [b,x,y,c,s,z,dotProduct,Fin.sum_univ_three,hpu]
    ring
  constructor <;> funext w <;>
    simp [b,x,y,c,s,z,T,Fin.sum_univ_three,hpu,smul_eq_mul] <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_contract (a d : ℝ) (p e : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hpu : inner2 p p = 1)
    (he : MemLp e 2) (heu : inner2 e e = 1) (hov : 982/1000 ≤ ‖inner2 e p‖)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (haL : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (h_pos : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2)
    (h_ex : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → inner2 p f = 0 →
      (C f p p f).re ≤ (A f f).re + d*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re)
    (f g h k : (E3 → ℂ)) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) (hh : OMA.S_helium_hartree_fock_ground_state_unique.H1 h) (hk : OMA.S_helium_hartree_fock_ground_state_unique.H1 k) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    let z := s f * s g - s h * s k
    let q := fun u v => A p u * s v + s u * A p v
    let m := fun t => (inner2 t t).re
    let B := fun u : (E3 → ℂ) => ∫ x, ‖u x‖^2
    B (s g • T f - s k • T h) + B (s h • T k - s f • T g) ≤
      (A f f).re*m g + m f*(A g g).re + (A h h).re*m k + m h*(A k k).re -
        2*(A f h * inner2 g k + inner2 f h * A g k).re -
        2*(star z * (q f g - q h k)).re + ‖z‖^2 * (2*(A p p).re) := by
  intro s T z q m B
  let x := ![f,h,p]
  let y := ![g,k,p]
  have hx (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (x i) := by fin_cases i <;> first | exact hf | exact hh | exact hp
  have hy (i : Fin 3) : OMA.S_helium_hartree_fock_ground_state_unique.H1 (y i) := by fin_cases i <;> first | exact hg | exact hk | exact hp
  obtain ⟨hz, h1, h2⟩ := he_apply_three p f g h k S hpu
  have cost := he_all a d p e S A C ha hd hp hpu he heu hov hA haL hc hs hl hm hS h_pos h_ex
    x y hx hy 2 rfl rfl ![(1:ℂ), -1, -z] hz
  have hf0 := cost.trans_eq (he_tripcost A p f g h k hA hp hf hg hh hk hpu z)
  rw [h1, h2] at hf0
  simpa only [Pi.neg_apply, norm_neg] using hf0

lemma he_bilin_sub (f g p : (E3 → ℂ)) (hf : MemLp f 2) (hg : MemLp g 2) (hp : MemLp p 2)
    (a : ℂ) :
    (∫ x, f x * (g - a • p) x) = (∫ x, f x * g x) - a * (∫ x, f x * p x) := by
  have h : (fun x => f x * (g - a • p) x) = fun x => f x * g x - a * (f x * p x) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, ← integral_const_mul]
  exact integral_sub (hf.integrable_mul hg) ((hf.integrable_mul hp).const_mul a)

lemma he_refl (z : ℂ) (hz : z = star z) : z = ↑z.re := by
  have hi := congrArg Complex.im hz
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    linarith

set_option maxHeartbeats 800000 in
lemma he_project (p : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ)) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hs : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → (∫ x, S f x * S g x) = C p p f g)
    (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    (∫ x, T f x * T g x) =
      C p p f g - s g * C p p f p - s f * C p p g p +
        s f * s g * ((C p p p p).re:ℂ) := by
  intro s T
  have ht : MemLp (T g) 2 := (hm g hg).sub ((hm p hp).const_mul (s g))
  have swap (a b : (E3 → ℂ)) : (∫ x, a x * b x) = (∫ x, b x * a x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  rw [swap, he_bilin_sub _ _ _ ht (hm f hf) (hm p hp), swap (T g) (S f), swap (T g) (S p),
      he_bilin_sub _ _ _ (hm f hf) (hm g hg) (hm p hp),
      he_bilin_sub _ _ _ (hm p hp) (hm g hg) (hm p hp), swap (S p) (S g),
      hs _ _ hf hg, hs _ _ hf hp, hs _ _ hg hp, hs _ _ hp hp, ← he_refl _ (hc p p p p)]
  ring

set_option maxHeartbeats 800000 in
lemma he_mixed (p : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ)) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (r : ℝ) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hs : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → (∫ x, S f x * S g x) = C p p f g)
    (he : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → A p f + C p p f p =
      ((((C p p p p).re - r)/2:ℝ):ℂ) * inner2 p f)
    (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
    let s := inner2 p
    let T := fun u => S u - s u • S p
    A p f * s g + s f * A p g + C p p f g =
      (∫ x, T f x * T g x) - r * (s f * s g) := by
  intro s T
  rw [he_project p S C hp hc hm hs _ _ hf hg, eq_sub_of_add_eq (he f hf),
      eq_sub_of_add_eq (he g hg)]
  dsimp only [s]
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma he_collect (r D P U V F R : ℝ) (z L J W : ℂ)
    (hcost : U + V ≤ D - 2 * (star z * J).re + ‖z‖^2 * P)
    (hrep : 2 * (star z * W).re - ‖z‖^2 * F ≤ R)
    (hmix : J + W = L - r*z) (hp : P + F = -r) :
    2 * (star z * L).re + U + V - r * ‖z‖^2 ≤ D + R := by
  have aux : star z * J + star z * W =
      star z * L - (r:ℂ)*((‖z‖^2:ℝ):ℂ) := by
    rw [← mul_add, hmix, square_as_product]
    ring
  have ht := congrArg Complex.re aux
  rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at ht
  linarith only [ht, hcost, hrep, congrArg (fun v => ‖z‖^2*v) hp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Together the two contraction costs give precisely the conclusion
in the parent's test, including its interaction with the reference. -/
lemma he_bounds (a d : ℝ) (p e : (E3 → ℂ)) (S : (E3 → ℂ) → (E3 → ℂ))
    (A : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (ha : 0 ≤ a) (hd : d ≤ -(29/125)*a)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hpu : inner2 p p = 1)
    (he : MemLp e 2) (heu : inner2 e e = 1) (hov : 982/1000 ≤ ‖inner2 e p‖)
    (hA : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → A g f = star (A f g))
    (haL : ∀ f g h, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → ∀ z : ℂ, A f (g+z • h) = A f g + z * A f h)
    (hc : ∀ f g h k, C h k f g = star (C f g h k))
    (hs : ∀ f g h k, C g f k h = C f g h k)
    (hl : ∀ f g h k l, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → OMA.S_helium_hartree_fock_ground_state_unique.H1 l → ∀ t : ℂ,
      C f g (h+t • k) l = C f g h l + t * C f g k l)
    (hm : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2)
    (hS : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → inner2 (S f) (S g) = C f p p g)
    (h_pos : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → 0 ≤ (A f f).re + d*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2)
    (h_ex : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → inner2 p f = 0 →
      (C f p p f).re ≤ (A f f).re + d*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re)
    (r : ℝ)
    (hB : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → (∫ x, S f x * S g x) = C p p f g)
    (heq : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → A p f + C p p f p =
      ((((C p p p p).re - r)/2:ℝ):ℂ) * inner2 p f)
    (hdiag : 2*(A p p).re + (C p p p p).re = -r)
    (hrep : ∀ p f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 p → OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k → ∀ z : ℂ,
      2 * (star z * (C p p f g - C p p h k)).re - ‖z‖^2 * (C p p p p).re ≤
        ∫ x, ∫ y, ‖f x * g y - h x * k y‖ ^ 2 / dist x y) :
    let m := fun f => (inner2 f f).re
    let s := inner2 p
    let T := fun u => S u - s u • S p
    let L := fun f g => ∫ x, T f x * T g x
    let B := fun u : (E3 → ℂ) => ∫ x, ‖u x‖^2
    ∀ f g h k, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g → OMA.S_helium_hartree_fock_ground_state_unique.H1 h → OMA.S_helium_hartree_fock_ground_state_unique.H1 k →
      let z := s f * s g - s h * s k
      2 * (star z * (L f g - L h k)).re + B (s g • T f - s k • T h) +
        B (s h • T k - s f • T g) - r * ‖z‖ ^ 2 ≤
        (A f f).re*m g + m f*(A g g).re + (A h h).re*m k + m h*(A k k).re -
          2*(A f h * inner2 g k + inner2 f h * A g k).re +
          ∫ x, ∫ y, ‖f x * g y - h x * k y‖ ^ 2 / dist x y := by
  intro m s T L B f g h k hf hg hh hk z
  have hu := he_contract a d p e S A C ha hd hp hpu he heu hov hA haL hc hs hl hm hS
    h_pos h_ex f g h k hf hg hh hk
  refine he_collect _ _ _ _ _ _ _ z _ _ _ hu (hrep _ _ _ _ _ hp hf hg hh hk z) ?_ hdiag
  have mix (u v) (hu : OMA.S_helium_hartree_fock_ground_state_unique.H1 u) (hv : OMA.S_helium_hartree_fock_ground_state_unique.H1 v) :
      A p u * s v + s u * A p v + C p p u v = L u v - r * (s u * s v) :=
    he_mixed p S C A r hp hc hm hB heq _ _ hu hv
  rw [sub_add_sub_comm, mix _ _ hf hg, mix _ _ hh hk]
  dsimp only [z]
  ring

set_option maxHeartbeats 800000 in
lemma he_shift_euler (K : (E3 → ℂ) → (E3 → ℂ) → ℂ) (C : (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (p : (E3 → ℂ)) (r E : ℝ) (hE : E = 2*(K p p).re + (C p p p p).re)
    (he : ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → K p f + C p p f p =
        (((K p p).re + (C p p p p).re : ℝ) : ℂ) * inner2 p f) :
    let A := fun f g => K f g - (((E+r)/2:ℝ):ℂ) * inner2 f g
    ∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → A p f + C p p f p =
      ((((C p p p p).re - r)/2:ℝ):ℂ) * inner2 p f := by
  intro A f hf
  dsimp only [A]
  rw [sub_add_eq_add_sub, he _ hf, hE]
  push_cast
  ring

set_option maxRecDepth 4096 in
/-! Square root of the Coulomb pairing on transition densities. -/

set_option maxHeartbeats 800000 in
/-- An integrable majorant which costs only the Cauchy integral in radial variables. -/
lemma he_reference (x : E3) :
    Integrable (fun z : E3 => 1 / (dist z x ^ 2 * (1 + dist z x ^ 2))) := by
  let g := fun r : ℝ => 1 / (r ^ 2 * (1 + r ^ 2))
  have hg : Integrable (fun z : E3 => g ‖z‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure E3) (f := g)).mpr
    refine integrable_inv_one_add_sq.integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : (0:ℝ) < r := hr
    rw [finrank_euclideanSpace_fin, smul_eq_mul]
    change (1 + r ^ 2)⁻¹ = r ^ 2 * (1 / (r ^ 2 * (1 + r ^ 2)))
    field_simp
  simpa only [g, dist_eq_norm] using hg.comp_sub_right x

lemma he_inv_two (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (ht : 1 ≤ r+s) :
    1 / (r^2 * s^2) ≤ 5 * (1 / (r^2 * (1+r^2))) := by
  have : 0 < s := hr.trans_le hrs
  have le : 1+r^2 ≤ 5*s^2 := by
    nlinarith [sq_le_sq₀ hr.le this.le |>.mpr hrs, mul_nonneg (show 0 ≤ 2*s-1 by linarith)
      (show 0 ≤ 2*s+1 by linarith)]
  field_simp
  linarith

lemma he_diff_ae (x : E3) : ∀ᵐ z : E3, z ≠ x := by
  rw [ae_iff]
  simp

set_option maxHeartbeats 800000 in
lemma he_inv_integrable (x y : E3) (hd : dist x y = 1) :
    Integrable (fun z : E3 => 1 / (dist z x ^ 2 * dist z y ^ 2)) := by
  refine (((he_reference x).add (he_reference y)).const_mul 5).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [he_diff_ae x, he_diff_ae y] with z hzx hzy
  have hx := dist_pos.mpr hzx
  have hy := dist_pos.mpr hzy
  have ht := dist_triangle x z y
  rw [hd, dist_comm x z] at ht
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rcases le_total (dist z x) (dist z y) with h|h
  · exact (he_inv_two _ _ hx h ht).trans (by apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))
  · rw [mul_comm (dist z x ^ 2), add_comm (1 / _) (1 / _)]
    exact (he_inv_two _ _ hy h (by linarith)).trans
      (by apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

set_option maxHeartbeats 800000 in
lemma he_reference_pos (x y : E3) (hd : dist x y = 1) :
    0 < ∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2) := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun _ => by
    dsimp only [Pi.zero_apply]; positivity)) (he_inv_integrable x y hd)]
  have h : Function.support (fun z => 1 / (dist z x ^ 2 * dist z y ^ 2)) =ᵐ[volume]
      (Set.univ : Set E3) := by
    filter_upwards [he_diff_ae x, he_diff_ae y] with z hzx hzy
    have hx := dist_pos.mpr hzx
    have hy := dist_pos.mpr hzy
    exact propext (iff_of_true (show (1:ℝ) / (dist z x ^ 2 * dist z y ^ 2) ≠ 0 by positivity)
      (Set.mem_univ z))
  rw [measure_congr h]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne _))

open scoped InnerProductSpace

/-- Reference integral at unit distance, transported by reflection. -/
lemma he_rotate (e v : E3) (hv : ‖e‖ = ‖v‖) :
    (∫ z, 1 / (dist z 0 ^ 2 * dist z v ^ 2)) =
      ∫ z, 1 / (dist z 0 ^ 2 * dist z e ^ 2) := by
  let R := Submodule.reflection (Submodule.span ℝ ({e - v} : Set E3))ᗮ
  have he : R e = v := Submodule.reflection_sub hv
  rw [← R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding
    (fun z => 1 / (dist z 0 ^ 2 * dist z v ^ 2))]
  simp only [dist_zero_right, R.norm_map, ← he, R.dist_map]

set_option maxHeartbeats 800000 in
lemma he_dilate (v : E3) (r : ℝ) (hr : 0 < r) :
    (∫ z, 1 / (dist z 0 ^ 2 * dist z (r • v) ^ 2)) =
      (∫ z, 1 / (dist z 0 ^ 2 * dist z v ^ 2)) / r := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E3)
    (fun z => 1 / (dist z 0 ^ 2 * dist z (r • v) ^ 2)) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have he : (r ^ 3)⁻¹ * (∫ z, 1 / (dist z 0 ^ 2 * dist z (r • v) ^ 2)) =
      (r^4)⁻¹ * (∫ z, 1 / (dist z 0 ^ 2 * dist z v ^ 2)) := by
    rw [← h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [dist_smul₀, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [show (r * ‖z‖) ^ 2 * (r * dist z v) ^ 2 =
      r^4 * (‖z‖ ^ 2 * dist z v ^ 2) by ring]
    rw [one_div, _root_.mul_inv_rev, one_div, mul_comm]
  field_simp at he ⊢
  linarith

set_option maxHeartbeats 800000 in
lemma he_transport (e x y : E3) (he : ‖e‖ = 1) (hxy : x ≠ y) :
    (∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2)) =
      (∫ z, 1 / (dist z 0 ^ 2 * dist z e ^ 2)) / dist x y := by
  let r := dist x y
  let v := r⁻¹ • (y-x)
  have hr : 0 < r := dist_pos.mpr hxy
  have hu : ‖e‖ = ‖v‖ := by
    unfold v
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [← dist_eq_norm, dist_comm y x]
    exact (inv_mul_cancel₀ hr.ne').symm
  have hy : r • v = y-x := smul_inv_smul₀ hr.ne' _
  rw [← he_rotate e v hu]
  change _ = _ / r
  rw [← he_dilate v r hr, hy, ← integral_add_right_eq_self
    (fun z => 1 / (dist z x ^ 2 * dist z y ^ 2)) x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [show z + x - y = z - (y-x) by abel]

set_option maxHeartbeats 800000 in
lemma he_knorm (d : ℝ) (hd : 0 < d) (ht : ∀ x y : E3, x ≠ y →
    (∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2)) = d / dist x y) :
    ∃ K : E3 → E3 → ℝ, Measurable (fun u : E3 × E3 => K u.1 u.2) ∧
    (∀ z x, 0 ≤ K z x) ∧ ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹ := by
  let b := (Real.sqrt d)⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg d)
  have hb2 : b ^ 2 = d⁻¹ := by simp only [b, inv_pow, Real.sq_sqrt hd.le]
  refine ⟨fun z x => b / dist z x ^ 2, ?_, fun _ _ => div_nonneg hb (sq_nonneg _), ?_⟩
  · exact measurable_const.div ((measurable_fst.dist measurable_snd).pow_const _)
  intro x y hxy
  calc
    _ = b^2 * (∫ z, 1 / (dist z x ^ 2 * dist z y ^ 2)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [div_mul_div_comm, mul_one_div, sq b]
    _ = _ := by
      rw [hb2, ht x y hxy, ← mul_div_assoc, inv_mul_cancel₀ hd.ne', one_div]

/-- Normalize the Riesz kernel by its integral at unit displacement.
Translation, reflection and dilation determine every off-diagonal value. -/
lemma he_riesz :
    ∃ K : E3 → E3 → ℝ, Measurable (fun u : E3 × E3 => K u.1 u.2) ∧
    (∀ z x, 0 ≤ K z x) ∧ ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹ := by
  let e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := (PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) 0 1).trans norm_one
  exact he_knorm _ (he_reference_pos 0 e ((dist_comm _ _).trans ((dist_zero_right _).trans he)))
    (fun x y => he_transport e x y he)

lemma he_diag : ∀ᵐ w : E3 × E3 ∂(volume.prod volume), w.1 ≠ w.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  refine Eventually.of_forall (fun x => ?_)
  filter_upwards [he_diff_ae x] with y hy
  exact Ne.symm hy

lemma he_Ksymm (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (a : (E3 → ℂ)) (ha : AEStronglyMeasurable a) :
    AEStronglyMeasurable (fun z => ∫ x, (K z x : ℂ) * a x) := by
  have hm : AEStronglyMeasurable (fun w : E3 × E3 => (K w.1 w.2 : ℂ) * a w.2)
      (volume.prod volume) :=
    (Complex.continuous_ofReal.measurable.comp hK).aestronglyMeasurable.mul ha.comp_snd
  exact hm.integral_prod_right'

lemma he_Kstar (K : E3 → E3 → ℝ) (a : (E3 → ℂ)) (z : E3) :
    (∫ x, (K z x : ℂ) * star (a x)) = star (∫ x, (K z x : ℂ) * a x) := by
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  change (K z x : ℂ) * star (a x) = star ((K z x : ℂ) * a x)
  rw [star_mul, show star (K z x : ℂ) = K z x by simp, mul_comm]

set_option maxHeartbeats 800000 in
lemma he_Kidentity (K : E3 → E3 → ℝ) (a b : (E3 → ℂ))
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (x y : E3) (hxy : x ≠ y) :
    (∫ z, ((K z x : ℂ) * a x) * ((K z y : ℂ) * b y)) =
      a x * b y / (dist x y : ℂ) := by
  calc
    _ = ∫ z, ((K z x * K z y : ℝ) : ℂ) * (a x * b y) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [integral_mul_const, integral_complex_ofReal, h x y hxy, Complex.ofReal_inv,
        mul_comm, div_eq_mul_inv]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Integrate in the kernel variable first, using the off-diagonal identity
for the absolute value as well as for the complex integrand. -/
lemma he_Kint (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (hn : ∀ z x, 0 ≤ K z x)
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (a b : (E3 → ℂ)) (ha : AEStronglyMeasurable a) (hb : AEStronglyMeasurable b)
    (hi : Integrable (fun w : E3 × E3 => a w.1 * b w.2 / (dist w.1 w.2 : ℂ))
      (volume.prod volume)) :
    Integrable (fun u : (E3 × E3) × E3 =>
      ((K u.2 u.1.1 : ℂ) * a u.1.1) * ((K u.2 u.1.2 : ℂ) * b u.1.2))
      ((volume.prod volume).prod volume) := by
  have hmk := Complex.continuous_ofReal.measurable.comp hK
  have hm : AEStronglyMeasurable (fun u : (E3 × E3) × E3 =>
      ((K u.2 u.1.1 : ℂ) * a u.1.1) * ((K u.2 u.1.2 : ℂ) * b u.1.2))
      ((volume.prod volume).prod volume) :=
    ((hmk.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).aestronglyMeasurable.mul
      ha.comp_fst.comp_fst).mul
    ((hmk.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).aestronglyMeasurable.mul
      hb.comp_snd.comp_fst)
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [he_diag] with w hw
    have hi' : Integrable (fun z => K z w.1 * K z w.2) := by
      by_contra hh
      have e := h w.1 w.2 hw
      rw [integral_undef hh] at e
      exact (inv_ne_zero (dist_ne_zero.mpr hw)) e.symm
    refine (hi'.ofReal.mul_const (a w.1 * b w.2)).congr ?_
    refine Eventually.of_forall fun z => ?_
    change ((K z w.1 * K z w.2 : ℝ) : ℂ) * (a w.1 * b w.2) = _
    rw [Complex.ofReal_mul]
    ring
  · apply hi.norm.congr
    filter_upwards [he_diag] with w hw
    have e (z : E3) :
        ‖((K z w.1 : ℂ) * a w.1) * ((K z w.2 : ℂ) * b w.2)‖ =
          (K z w.1 * K z w.2) * ‖a w.1 * b w.2‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
      ring
    simp_rw [e, integral_mul_const, h _ _ hw, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg dist_nonneg, div_eq_mul_inv]
    ring

set_option maxHeartbeats 800000 in
lemma he_Kfold (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (hn : ∀ z x, 0 ≤ K z x)
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (a b : (E3 → ℂ)) (ha : AEStronglyMeasurable a) (hb : AEStronglyMeasurable b)
    (hi : Integrable (fun w : E3 × E3 => a w.1 * b w.2 / (dist w.1 w.2 : ℂ))
      (volume.prod volume)) :
    let T := fun (u : (E3 → ℂ)) z => ∫ x, (K z x : ℂ) * u x
    Integrable (fun z => T a z * T b z) ∧
    (∫ z, T a z * T b z) = ∫ x, ∫ y, a x * b y / (dist x y : ℂ) := by
  intro T
  let F := fun (u : (E3 × E3) × E3) =>
    ((K u.2 u.1.1 : ℂ) * a u.1.1) * ((K u.2 u.1.2 : ℂ) * b u.1.2)
  have hF : Integrable F ((volume.prod volume).prod volume) := he_Kint K hK hn h a b ha hb hi
  have eq (z : E3) : (∫ w, F (w,z) ∂(volume.prod volume)) = T a z * T b z :=
    integral_prod_mul (fun x => (K z x : ℂ) * a x) (fun y => (K z y : ℂ) * b y)
  constructor
  · exact hF.integral_prod_right.congr (Eventually.of_forall eq)
  · rw [← integral_prod _ hi]
    calc
      _ = ∫ z, ∫ w, F (w,z) ∂(volume.prod volume) := integral_congr_ae
        (Eventually.of_forall fun z => (eq z).symm)
      _ = ∫ u, F u ∂((volume.prod volume).prod volume) := (integral_prod_symm F hF).symm
      _ = _ := by
        rw [integral_prod F hF]
        refine integral_congr_ae ?_
        filter_upwards [he_diag] with w hw
        exact he_Kidentity K a b h _ _ hw

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma he_Kpair
    (hi : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
      Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
        (volume.prod volume))
    (K : E3 → E3 → ℝ) (hK : Measurable (fun u : E3 × E3 => K u.1 u.2))
    (hn : ∀ z x, 0 ≤ K z x)
    (h : ∀ x y, x ≠ y → (∫ z, K z x * K z y) = (dist x y)⁻¹)
    (p q f g : (E3 → ℂ)) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hq : OMA.S_helium_hartree_fock_ground_state_unique.H1 q) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
    let T := fun (u v : (E3 → ℂ)) z => ∫ x, (K z x : ℂ) * (star (u x) * v x)
    Integrable (fun z => T p f z * T q g z) ∧
    (∫ z, T p f z * T q g z) = ∫ x, ∫ y, star (p x * q y) * (f x * g y) / (dist x y : ℂ) := by
  intro T
  let a (x : E3) := star (p x) * f x
  let b (x : E3) := star (q x) * g x
  have ha : AEStronglyMeasurable a := hp.1.aestronglyMeasurable.star.mul hf.1.aestronglyMeasurable
  have hb : AEStronglyMeasurable b := hq.1.aestronglyMeasurable.star.mul hg.1.aestronglyMeasurable
  have he (x y : E3) : a x * b y = star (p x * q y) * (f x * g y) := by
    unfold a b
    rw [star_mul]
    ring
  have hw : Integrable (fun w : E3 × E3 => a w.1 * b w.2 / (dist w.1 w.2 : ℂ))
      (volume.prod volume) := by
    have hu := he_weight p q hp.1 hq.1 (hi p q hp hq)
    have hv := he_weight f g hf.1 hg.1 (hi f g hf hg)
    refine (hu.star.integrable_mul hv).congr (Eventually.of_forall fun w => ?_)
    change star ((Real.sqrt ((dist w.1 w.2)⁻¹) : ℂ) * (p w.1 * q w.2)) *
      ((Real.sqrt ((dist w.1 w.2)⁻¹) : ℂ) * (f w.1 * g w.2)) = a w.1 * b w.2 / (dist w.1 w.2 : ℂ)
    rw [he_root_mul _ _ _ (inv_nonneg.mpr dist_nonneg), Complex.ofReal_inv, he, div_eq_mul_inv, mul_comm]
  obtain ⟨hu, hv⟩ := he_Kfold K hK hn h a b ha hb hw
  refine ⟨hu, ?_⟩
  simp_rw [he] at hv
  exact hv

lemma he_Kadj (K : E3 → E3 → ℝ) (p f : (E3 → ℂ)) (z : E3) :
    (∫ x, (K z x : ℂ) * (star (f x) * p x)) =
      star (∫ x, (K z x : ℂ) * (star (p x) * f x)) := by
  rw [← he_Kstar K (fun x => star (p x) * f x)]
  simp only [star_mul, star_star]

set_option maxHeartbeats 800000 in
/-- Square root of the Coulomb pairing, for complex transition densities.
The same real kernel supplies the bilinear and Hermitian identities. -/
lemma he_coulomb_root
    (hi : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
      Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
        (volume.prod volume))
    (p : (E3 → ℂ)) (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) :
    ∃ S : (E3 → ℂ) → E3 → ℂ,
      (∀ f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → MemLp (S f) 2) ∧
      ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
        (∫ x, S f x * S g x) =
          (∫ x, ∫ y, star (p x * p y) * (f x * g y) / (dist x y : ℂ)) ∧
        inner2 (S f) (S g) =
          (∫ x, ∫ y, star (f x * p y) * (p x * g y) / (dist x y : ℂ)) := by
  obtain ⟨K, hK, hn, h⟩ := he_riesz
  let T := fun (u v : (E3 → ℂ)) z => ∫ x, (K z x : ℂ) * (star (u x) * v x)
  have he (f : (E3 → ℂ)) (z : E3) : T f p z = star (T p f z) := he_Kadj K p f z
  refine ⟨T p, ?_, ?_⟩
  · intro f hf
    have hm : AEStronglyMeasurable (T p f) :=
      he_Ksymm K hK (fun x => star (p x) * f x)
        (hp.1.aestronglyMeasurable.star.mul hf.1.aestronglyMeasurable)
    have hh : Integrable (fun z => T f p z * T p f z) :=
      (he_Kpair hi K hK hn h f p p f hf hp hp hf).1
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simpa only [he, norm_mul, norm_star, sq] using hh.norm
  · intro f g hf hg
    refine ⟨(he_Kpair hi K hK hn h p p f g hp hp hf hg).2, ?_⟩
    have hh : (∫ z, T f p z * T p g z) =
        ∫ x, ∫ y, star (f x * p y) * (p x * g y) / (dist x y : ℂ) :=
      (he_Kpair hi K hK hn h f p p g hf hp hp hg).2
    simp_rw [he] at hh
    exact hh

set_option maxHeartbeats 800000 in
/-- Assemble the test using only the stated one-orbital hypotheses.
The two integrability inputs are already proved in the parent file. -/
lemma he_finish
    (hn : ∀ (Z : ℕ) f, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → Integrable (fun x => (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2))
    (hi : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f → OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
      Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
        (volume.prod volume))
    (h1 : ClosedShellGap.H1)
    (h2 : ClosedShellGap.H2)
    (h3 : H3) :
    OMA.R_helium_hartree_fock_ground_state_unique_R1.H2 := by
  unfold OMA.R_helium_hartree_fock_ground_state_unique_R1.H2
  intro V ε E Z hZ hmax p hp hpu hmin
  let a := (Z:ℝ)^2
  let r := a/1000
  let e := fun x : E3 => ((Real.sqrt ((Z : ℝ)^3 / Real.pi) *
    Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
  let d := (E Z p + r)/2
  have hp' : OMA.S_helium_hartree_fock_ground_state_unique.H1 p := hp
  have ha : 0 < a := by
    have hpz : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
    exact sq_pos_of_pos hpz
  obtain ⟨he, heu, hbase⟩ := h1 Z hZ hmax
  obtain ⟨hE, hov⟩ := h2 Z hZ hmax p hp' hpu hmin
  obtain ⟨S, hm, htr⟩ := he_coulomb_root hi p hp'
  have hex := h3 Z hZ hmax p hp' hpu hmin
  obtain ⟨K, hk, hkl, hk0⟩ := he_atomic Z (hn Z)
  obtain ⟨C, hC0, hc, hs, hl, hc0, hrep⟩ := he_pair hi
  have hkε (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) : (K f f).re = ε Z f := by
    rw [hk0 _ hf, Complex.ofReal_re]
  have hKE (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) : E Z f = 2*(K f f).re + (C f f f f).re := by
    rw [hkε _ hf, hc0 _ hf]
  have hleast (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hu : inner2 f f = 1) :
      2*(K p p).re + (C p p p p).re ≤ 2*(K f f).re + (C f f f f).re := by
    rw [← hKE _ hp', ← hKE _ hf]
    exact hmin _ hf hu
  have hstat := he_euler K C hk hkl hc hs hl p hp' hpu hleast
  let A := fun f g => K f g - (d : ℂ) * inner2 f g
  obtain ⟨hA, hAl, ha0⟩ := he_shift_form K d hk hkl
  have hae (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      (A f f).re = ε Z f - d * (inner2 f f).re := by
    rw [ha0, hkε _ hf]
  have heq := he_shift_euler K C p r (E Z p) (hKE _ hp') hstat
  have hdiag : 2*(A p p).re + (C p p p p).re = -r := by
    rw [ha0, hpu, Complex.one_re]
    dsimp only [d]
    rw [hKE _ hp']
    ring
  have hB (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
      (∫ x, S f x * S g x) = C p p f g := by
    rw [hC0 _ _ _ _ hp' hp' hf hg]
    exact (htr _ _ hf hg).1
  have hS (f g) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (hg : OMA.S_helium_hartree_fock_ground_state_unique.H1 g) :
      inner2 (S f) (S g) = C f p p g := by
    rw [hC0 _ _ _ _ hf hp' hp' hg]
    exact (htr _ _ hf hg).2
  have normal (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      (A f f).re + (d+a/8)*(inner2 f f).re =
        ε Z f + a/8*(inner2 f f).re := by
    rw [hae _ hf]
    ring
  have pos (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) :
      0 ≤ (A f f).re + (d+a/8)*(inner2 f f).re + 3*a/8 * ‖inner2 e f‖^2 := by
    rw [normal _ hf]
    exact hbase _ hf
  have ex (f) (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) (ho : inner2 p f = 0) :
      (C f p p f).re ≤ (A f f).re + (d+a/8)*(inner2 f f).re +
        3*a/8 * ‖inner2 e f‖^2 + a/16 * (inner2 f f).re := by
    rw [normal _ hf, hC0 _ _ _ _ hf hp' hp' hf]
    exact hex _ hf ho
  have bound := he_bounds a (d+a/8) p e S A C ha.le (he_shift hE) hp' hpu he heu hov
    hA hAl hc hs hl hm hS pos ex r hB heq hdiag hrep
  let T := fun f => S f - inner2 p f • S p
  refine ⟨r, div_pos ha (by norm_num), A, T, fun f hf =>
    (hm _ hf).sub ((hm _ hp').const_mul (inner2 p f)), ?_⟩
  intro m s D L B f g h k hf hg hh hk z
  have hu := bound f g h k hf hg hh hk
  rw [hae f hf, hae g hg, hae h hh, hae k hk] at hu
  exact hu

theorem main : H1 → H2 → H3 → OMA.R_helium_hartree_fock_ground_state_unique_R1.H2 := by
  refine he_finish ?_ ?_
  · intro Z f hf
    obtain ⟨hf, g, hg, hfg⟩ := hf
    have hh := (coulomb_grad_bound (f := f) (g := g) ⟨hf, hg, hfg⟩ 0).1
    simpa only [sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hh.const_mul (Z : ℝ)
  · intro f g hf hg
    obtain ⟨hg, k, hk, hgk⟩ := hg
    exact coulomb_prod_integrable_sq (gv := k) hf.1 ⟨hg, hk, hgk⟩

end ClosedShellGap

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

noncomputable section
namespace MinLocalization

open MeasureTheory Filter Set HydrogenGap
open scoped RealInnerProductSpace NNReal ENNReal Topology

section Axis

abbrev P2 := EuclideanSpace ℝ (Fin 2)

def split3 : B ≃ᵐ ℝ × P2 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

lemma split3_preserves : MeasurePreserving split3 volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 2))
  exact h3.comp (h2.comp h1)

lemma split3_fst (y : B) : (split3 y).1 = y 0 := rfl

lemma split3_snd (y : B) (i : Fin 2) : (split3 y).2 i = y i.succ := by
  change y ((0 : Fin 3).succAbove i) = _
  rw [Fin.succAbove_zero]

def center (d : ℝ) : B := EuclideanSpace.single 0 d

lemma norm_center {d : ℝ} (hd : 0 ≤ d) : ‖center d‖ = d := by
  simp [center, Real.norm_eq_abs, abs_of_nonneg hd]

lemma split3_norm (y : B) :
    ‖y‖ = Real.sqrt ((split3 y).1^2 + ‖(split3 y).2‖^2) := by
  rw [EuclideanSpace.norm_eq y, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp only [split3_snd, split3_fst, Real.norm_eq_abs, sq_abs]

lemma split3_dist (y : B) (d : ℝ) :
    dist y (center d) = Real.sqrt (((split3 y).1 - d)^2 + ‖(split3 y).2‖^2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp [split3_fst, split3_snd, center, Real.norm_eq_abs,
    sq_abs, Fin.succ_ne_zero]

lemma plane (f : ℝ → ℝ) :
    (∫ y : P2, f ‖y‖) = 2 * Real.pi * ∫ u in Ioi 0, u * f u := by
  rw [integral_fun_norm_addHaar (volume : Measure P2) f]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul,
    Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num
  ring

def slice (a d t u : ℝ) :=
  Real.exp (-a * Real.sqrt (t^2 + u^2)) / Real.sqrt ((t-d)^2 + u^2)

set_option maxHeartbeats 800000 in
lemma rotate_shell (a : ℝ) (x : B) :
    (∫ y : B, Real.exp (-a * ‖y‖) / dist y x) =
    ∫ y : B, Real.exp (-a * ‖y‖) / dist y (center ‖x‖) := by
  let e := center ‖x‖
  let R := Submodule.reflection (Submodule.span ℝ ({e - x} : Set B))ᗮ
  have he : R e = x := Submodule.reflection_sub (norm_center (norm_nonneg x))
  rw [← R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding
    (fun y => Real.exp (-a * ‖y‖) / dist y x)]
  change (∫ y, Real.exp (-a * ‖R y‖) / dist (R y) x) = ∫ y, Real.exp (-a * ‖y‖) / dist y e
  simp only [R.norm_map, ← he, R.dist_map]

lemma exp_over_r {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : B => Real.exp (-a * ‖y‖) / ‖y‖) := by
  have h := radial_regular (half_pos ha) 0
  refine (h.1.integrable_mul h.2).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.mul_def, radial, pow_zero, one_mul, ← mul_div_assoc, ← Real.exp_add]
  ring_nf

lemma exp_over_dist {a : ℝ} (ha : 0 < a) (x : B) :
    Integrable (fun y : B => Real.exp (-a * ‖y‖) / dist y x) := by
  have h := ((exp_over_r ha).comp_sub_right x).const_mul (Real.exp (a*‖x‖))
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (norm_nonneg _)),
    dist_eq_norm, ← mul_div_assoc, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left (norm_sub_le y x) ha.le]

set_option maxHeartbeats 800000 in
lemma cylinders {a : ℝ} (ha : 0 < a) (d : ℝ) :
    (∫ y : B, Real.exp (-a * ‖y‖) / dist y (center d)) =
      2 * Real.pi * ∫ t, ∫ u in Ioi 0, u * slice a d t u := by
  let g := fun z : ℝ × P2 => slice a d z.1 ‖z.2‖
  have hg : (fun y : B => Real.exp (-a * ‖y‖) / dist y (center d)) = g ∘ split3 := by
    funext y
    exact congrArg₂ (· / ·) (congrArg (fun v => Real.exp (-a * v)) (split3_norm y))
      (split3_dist y d)
  have hi : Integrable g (volume.prod volume) := by
    have hi := exp_over_dist ha (center d)
    rw [hg] at hi
    have hi' := split3_preserves.symm.integrable_comp_of_integrable hi
    simpa only [Function.comp_def, MeasurableEquiv.apply_symm_apply] using! hi'
  rw [hg, Function.comp_def, split3_preserves.integral_comp' g, show
      (volume : Measure (ℝ × P2)) = volume.prod volume from rfl, integral_prod g hi,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => plane (slice a d t))

end Axis

section Annulus

def shell (a d t r : ℝ) := r * Real.exp (-a*r) / Real.sqrt (r^2 + d^2 - 2*d*t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma annulus (a d t : ℝ) :
    (∫ u in Ioi 0, u * slice a d t u) = ∫ r in Ioi |t|, shell a d t r := by
  let f := fun u : ℝ => Real.sqrt (t^2+u^2)
  have df (u : ℝ) (hu : 0 < u) : HasDerivAt f (u / f u) u := by
    have h : 0 < t^2+u^2 := by positivity
    convert ((hasDerivAt_id' u).pow 2 |>.const_add (t^2)).sqrt h.ne' using 1
    simp [f]
    ring_nf
    rfl
  have him : f '' Ioi 0 = Ioi |t| := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h : 0 < u := hu
      exact (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)
    · intro h
      have h' : t^2 < r^2 := by
        rw [← sq_abs t]
        exact pow_lt_pow_left₀ (show |t| < r from h) (abs_nonneg _) (by decide)
      refine ⟨Real.sqrt (r^2-t^2),Real.sqrt_pos.mpr (sub_pos.mpr h'),?_⟩
      unfold f
      rw [Real.sq_sqrt (sub_nonneg.mpr h'.le), add_sub_cancel, Real.sqrt_sq
          (le_trans (abs_nonneg _) (le_of_lt (show |t| < r from h)))]
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv h
    have eu := congrArg (· ^ 2) h
    simp only [f, Real.sq_sqrt (by positivity : 0 ≤ t^2+u^2),
      Real.sq_sqrt (by positivity : 0 ≤ t^2+v^2)] at eu
    nlinarith [show 0 < u from hu,show 0 < v from hv]
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx => (df x hx).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  have hf : 0 < f u := by unfold f; positivity
  have e : f u ^ 2 + d^2 - 2*d*t = (t-d)^2+u^2 := by
    unfold f
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [abs_of_pos (div_pos hu' hf), smul_eq_mul, shell, e]
  change u * (Real.exp (-a * f u) / Real.sqrt ((t-d)^2+u^2)) = _
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hf.ne']

end Annulus

section Angle

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Distance to the pole, used as a variable on a shell. The change of
variables also covers shells of radius d, omitting the two endpoints. -/
lemma shell_eval {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun t => shell a d t r) (Ioo (-r) r) ∧
    (∫ t in Ioo (-r) r, shell a d t r) = (2/d) * (r * min r d * Real.exp (-a*r)) := by
  let S := Ioo |r-d| (r+d)
  let f := fun u : ℝ => (r^2+d^2-u^2)/(2*d)
  have hs (u : ℝ) (hu : u ∈ S) : 0 < u := lt_of_le_of_lt (abs_nonneg _) hu.1
  have df (u : ℝ) (_hu : u ∈ S) : HasDerivWithinAt f (-u/d) S u := by
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_id' u).pow 2).const_sub (r^2+d^2)).div_const (2*d) using 1
    all_goals first | rfl | (simp; ring)
  have him : f '' S = Ioo (-r) r := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hl := pow_lt_pow_left₀ hu.1 (abs_nonneg _) (show (2 : ℕ) ≠ 0 by decide)
      rw [sq_abs] at hl
      have hh := pow_lt_pow_left₀ hu.2 (hs u hu).le (show (2 : ℕ) ≠ 0 by decide)
      exact ⟨(lt_div_iff₀ (by positivity : 0 < 2*d)).mpr (by nlinarith),
        (div_lt_iff₀ (by positivity : 0 < 2*d)).mpr (by nlinarith)⟩
    · rintro ⟨hl,hh⟩
      have hn : 0 < r^2+d^2-2*d*t := by
        nlinarith only [mul_lt_mul_of_pos_left hh hd, sq_nonneg (r-d)]
      refine ⟨Real.sqrt (r^2+d^2-2*d*t), ⟨?_,?_⟩,?_⟩
      · rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
        nlinarith only [mul_lt_mul_of_pos_left hh hd]
      · rw [Real.sqrt_lt hn.le (by positivity)]
        nlinarith only [mul_lt_mul_of_pos_left hl hd]
      · unfold f
        rw [Real.sq_sqrt hn.le]
        field_simp
        ring
  have hinj : InjOn f S := by
    intro u hu v hv h
    have h' := (div_left_inj' (show 2*d ≠ 0 by positivity)).mp h
    nlinarith [hs u hu,hs v hv]
  have hc : (fun u => |(-u)/d| • shell a d (f u) r) =ᵐ[volume.restrict S]
      fun _ => r * Real.exp (-a*r)/d := by
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Ioo)] with u hu
    have hp := hs u hu
    have he : r^2+d^2-2*d*f u = u^2 := by unfold f; field_simp; ring
    rw [shell, he, Real.sqrt_sq hp.le, smul_eq_mul, abs_div, abs_neg, abs_of_pos hp,
      abs_of_pos hd]
    field_simp
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo df hinj,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo df hinj,
    integral_congr_ae hc]
  constructor
  · exact (integrableOn_const (μ := volume) (s := S) measure_Ioo_lt_top.ne (C := r * Real.exp (-a*r)/d)).congr hc.symm
  · unfold S
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by
      rw [abs_le]
      constructor <;> linarith),smul_eq_mul]
    rcases le_total r d with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring

end Angle

section Moment

lemma moment_int {a : ℝ} (ha : 0 < a) (j : ℕ) :
    IntegrableOn (fun r : ℝ => r^j * Real.exp (-a*r)) (Ioi 0) := by
  simpa only [two_mul, add_halves] using radial_int (half_pos ha) j

lemma moment_value {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ r in Ioi (0 : ℝ), r^j * Real.exp (-a*r)) = (j.factorial : ℝ) / a^(j+1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (show (0:ℝ) < 1 by norm_num)
    (show (-1:ℝ) < (j : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j]) ha
  rw [div_one, div_one, div_one, Real.rpow_neg ha.le, ← Nat.cast_add_one,
    Real.rpow_natCast, Nat.cast_add_one, Real.Gamma_nat_eq_factorial] at h
  simpa only [Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, mul_one, one_mul, mul_comm] using h

set_option maxHeartbeats 800000 in
lemma tail_value {a : ℝ} (ha : 0 < a) (d : ℝ) :
    (∫ r in Ioi d, r * (r-d) * Real.exp (-a*r)) =
    Real.exp (-a*d) * (2/a^3+d/a^2) := by
  have hf : (fun u : ℝ => u+d) '' Ioi 0 = Ioi d := by
    ext r
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa only [mem_Ioi, lt_add_iff_pos_left] using hu
    · intro h
      exact ⟨r-d,mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp h)),sub_add_cancel r d⟩
  have h1 (u : ℝ) (_ : u ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun v => v+d) 1 (Ioi 0) u :=
    ((hasDerivAt_id' u).add_const d).hasDerivWithinAt
  have h2 : InjOn (fun u : ℝ => u+d) (Ioi 0) := fun _ _ _ _ h => add_right_cancel h
  rw [← hf, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h1 h2]
  have eq (u : ℝ) : |(1 : ℝ)| • ((u+d) * (u+d-d) * Real.exp (-a*(u+d))) =
      Real.exp (-a*d) * (u^2 * Real.exp (-a*u) + d * (u^1 * Real.exp (-a*u))) := by
    rw [abs_one,one_smul,mul_add (-a),Real.exp_add]
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_add (moment_int ha 2) ((moment_int ha 1).const_mul d),
    integral_const_mul, moment_value ha 2, moment_value ha 1]
  norm_num [Nat.factorial]
  ring

lemma moment_shell_int {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    IntegrableOn (fun r : ℝ => r * min r d * Real.exp (-a*r)) (Ioi 0) := by
  refine (moment_int ha 2).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  gcongr
  exact min_le_left _ _

set_option maxHeartbeats 800000 in
lemma moment_shell {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫ r in Ioi 0, r * min r d * Real.exp (-a*r)) =
      2/a^3 - Real.exp (-a*d) * (2/a^3+d/a^2) := by
  let g := fun r : ℝ => r*(r-d)*Real.exp (-a*r)
  have eq (r : ℝ) : r * min r d * Real.exp (-a*r) =
      r^2 * Real.exp (-a*r) - (Ioi d).indicator g r := by
    rcases le_or_gt r d with h|h
    · rw [min_eq_left h,indicator_of_notMem (show r ∉ Ioi d from not_lt.mpr h)]
      ring
    · rw [min_eq_right h.le,indicator_of_mem (show r ∈ Ioi d from h)]
      unfold g
      ring
  have hi : IntegrableOn ((Ioi d).indicator g) (Ioi 0) := by
    have hi := (moment_int ha 2).sub (moment_shell_int ha hd)
    refine hi.congr (Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply, eq r, sub_sub_cancel]
  simp_rw [eq]
  rw [integral_sub (moment_int ha 2) hi, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hd.le), moment_value ha 2]
  unfold g
  rw [tail_value ha]
  norm_num [Nat.factorial]

end Moment

section Fubini

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma swap_slices {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫ t, ∫ r in Ioi |t|, shell a d t r) =
      (2/d) * (2/a^3 - Real.exp (-a*d) * (2/a^3+d/a^2)) := by
  let F := fun t r : ℝ => (Ioo (-r) r).indicator (fun u => shell a d u r) t
  have fe (t r : ℝ) : F t r = (Ioi |t|).indicator (shell a d t) r := by
    simp [F, indicator, abs_lt]
  have hm : Measurable (Function.uncurry F) := by
    let S := {z : ℝ × ℝ | |z.1| < z.2}
    have hs : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
    have e : Function.uncurry F = S.indicator (fun z => shell a d z.1 z.2) := by
      ext z
      simp [Function.uncurry, fe, S, indicator]
    rw [e]
    exact (show Measurable (fun z : ℝ × ℝ => shell a d z.1 z.2) by unfold shell; fun_prop).indicator hs
  have val (r : ℝ) (hr : 0 < r) :
      (∫ t, F t r) = (2/d) * (r * min r d * Real.exp (-a*r)) := by
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo]
    exact (shell_eval hd hr a).2
  have hi : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (shell_eval hd hr a).1.integrable_indicator measurableSet_Ioo
    · refine ((moment_shell_int ha hd).const_mul (2/d)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [← val r hr]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Function.uncurry, Real.norm_eq_abs]
      symm
      apply abs_of_nonneg
      rw [fe]
      exact indicator_nonneg (fun y hy => by
        have h : 0 < y := lt_of_le_of_lt (abs_nonneg t) hy
        unfold shell
        positivity) _
  have eq (t : ℝ) : (∫ r in Ioi 0, F t r) = ∫ r in Ioi |t|, shell a d t r := by
    simp_rw [fe]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (abs_nonneg _))]
  simp_rw [← eq]
  rw [integral_integral_swap hi, ← moment_shell ha hd, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => val r hr

/-- Newton's potential of a three-dimensional exponential, in ordinary
Lebesgue measure. The value at the pole itself is unnecessary. -/
lemma newton {a : ℝ} (ha : 0 < a) {x : B} (hx : x ≠ 0) :
    (∫ y : B, Real.exp (-a * ‖y‖) / dist y x) =
      4*Real.pi/‖x‖ * (2/a^3 - Real.exp (-a*‖x‖) * (2/a^3+‖x‖/a^2)) := by
  rw [rotate_shell, cylinders ha]
  simp_rw [annulus]
  rw [swap_slices ha (norm_pos_iff.mpr hx)]
  ring

end Fubini

section Wave

/-- A real orbital with a specified weak gradient. -/
structure Wave where
  u : B → ℝ
  d : D
  ok : Domain u d

def dot (f g : B → ℝ) : ℝ := ∫ x, f x * g x

def mass (f : Wave) := dot f.u f.u

lemma dot_comm (f g : B → ℝ) : dot f g = dot g f := by
  unfold dot
  simp_rw [mul_comm (f _)]

lemma dot_sq (f : B → ℝ) : dot f f = ∫ x, (f x)^2 := by simp [dot,sq]

lemma dot_nonneg (f : B → ℝ) : 0 ≤ dot f f := by
  rw [dot_sq]
  exact integral_nonneg fun _ => sq_nonneg _

lemma dot_cs {f g : B → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    dot f g ^ 2 ≤ dot f f * dot g g := by
  unfold dot
  rw [← asL_inner hf hg, ← asL_inner hf hf, ← asL_inner hg hg,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2 |>.trans_eq' (sq_abs _)

lemma dot_lin {f g h : B → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (hh : MemLp h 2)
    (r : ℝ) :
    dot (fun x => f x + r*g x) h = dot f h + r*dot g h := by
  simp only [dot, add_mul, mul_assoc]
  rw [integral_add, integral_const_mul]
  · exact hf.integrable_mul hh
  · exact (hg.integrable_mul hh).const_mul r

lemma dot_scale (f g : B → ℝ) (r : ℝ) :
    dot (fun x => r*f x) g = r * dot f g := by
  simp only [dot, mul_assoc, integral_const_mul]

lemma dot_lin_right {f g h : B → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (hh : MemLp h 2)
    (r : ℝ) :
    dot h (fun x => f x + r*g x) = dot h f + r*dot h g := by
  rw [dot_comm, dot_lin hf hg hh, dot_comm f, dot_comm g]

lemma dot_split {f g : B → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (r : ℝ) :
    dot (fun x => f x + r*g x) (fun x => f x + r*g x) =
      dot f f + 2*r*dot g f + r^2*dot g g := by
  have ht : MemLp (fun x => f x + r*g x) 2 := hf.add (hg.const_mul r)
  rw [dot_lin hf hg ht, dot_lin_right hf hg hf, dot_lin_right hf hg hg, dot_comm f g]
  ring

def combine (f g : Wave) (r : ℝ) : Wave where
  u x := f.u x + r*g.u x
  d j x := f.d j x + r*g.d j x
  ok := by
    refine ⟨f.ok.m.add (g.ok.m.const_mul r),fun j => (f.ok.d j).add ((g.ok.d j).const_mul r),
      ?_,?_⟩
    · have h : MemLp (fun x => weight x * f.u x + r*(weight x * g.u x)) 2 :=
        f.ok.w.add (g.ok.w.const_mul r)
      simpa only [mul_add, mul_left_comm (weight _) r] using h
    · intro j p hp hc
      obtain ⟨hm,hd,_⟩ := smooth_weak hp hc (axis j)
      rw [show (∫ x, (f.u x + r*g.u x) * fderiv ℝ p x (axis j)) =
           dot f.u (fun x => fderiv ℝ p x (axis j)) +
           r * dot g.u (fun x => fderiv ℝ p x (axis j)) from dot_lin f.ok.m g.ok.m hd r,
         show (∫ x, (f.d j x + r*g.d j x) * p x) =
           dot (f.d j) p + r * dot (g.d j) p from dot_lin (f.ok.d j) (g.ok.d j) hm r]
      unfold dot
      rw [f.ok.weak j p hp hc, g.ok.weak j p hp hc]
      ring

lemma combine_u (f g : Wave) (r : ℝ) : (combine f g r).u = fun x => f.u x + r*g.u x := rfl

def pureExp (a : ℝ) (ha : 0 < a) : Wave := ⟨base a, grad a 0 0 0, atom_domain ha 0 0 0⟩

lemma pureExp_u (a : ℝ) (ha : 0 < a) (x : B) :
    (pureExp a ha).u x = Real.exp (-a*‖x‖) := congrFun (base_eq a) x

end Wave

section Cost

def nuc (f g : Wave) := ⟪W f.u, W g.u⟫

def hform (c : ℝ) (f g : Wave) :=
  ((1/2 : ℝ) * (∑ j, dot (f.d j) (g.d j)) - c*nuc f g) / c^2

lemma nuc_comm (f g : Wave) : nuc f g = nuc g f := real_inner_comm _ _

lemma nuc_eq (f g : Wave) : nuc f g = ∫ x, (f.u x / ‖x‖) * g.u x :=
  strength f.ok.w g.ok.w

lemma nuc_self (f : Wave) : nuc f f = ∫ x, (f.u x)^2 / ‖x‖ := by
  simp_rw [nuc_eq, div_mul_eq_mul_div, sq]

lemma nuc_lin (f g h : Wave) (r : ℝ) : nuc (combine f g r) h = nuc f h + r*nuc g h := by
  have e (w : Wave) : nuc w h =
      dot (fun x => weight x * w.u x) (fun x => weight x * h.u x) := asL_inner w.ok.w h.ok.w
  simp_rw [e, combine_u]
  simp only [mul_add, mul_left_comm (weight _) r]
  exact dot_lin f.ok.w g.ok.w h.ok.w r

lemma hform_comm (c : ℝ) (f g : Wave) : hform c f g = hform c g f := by
  simp_rw [hform, fun j => dot_comm (f.d j) (g.d j), nuc_comm f]

lemma hform_lin (c : ℝ) (f g h : Wave) (r : ℝ) :
    hform c (combine f g r) h = hform c f h + r*hform c g h := by
  have e (j) : dot ((combine f g r).d j) (h.d j) =
      dot (f.d j) (h.d j) + r*dot (g.d j) (h.d j) :=
    dot_lin (f.ok.d j) (g.ok.d j) (h.ok.d j) r
  simp_rw [hform,e,Finset.sum_add_distrib,← Finset.mul_sum,nuc_lin]
  ring

lemma hform_lower {c : ℝ} (hc : 0 < c) (f : Wave) :
    -(1/8:ℝ)*mass f - (3/8)*dot (ground c) f.u ^ 2 ≤ hform c f f := by
  have h := real_gap hc f.ok
  unfold mass hform
  simp_rw [dot_sq,nuc_self]
  unfold dot
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

set_option maxHeartbeats 800000 in
lemma hform_exp (c : ℝ) {a : ℝ} (ha : 0 < a) (y : Wave) :
    hform c (pureExp a ha) y =
      ((a-c)*nuc (pureExp a ha) y - a^2/2 * dot (base a) y.u)/c^2 := by
  have h := node_pair 0 ha 0 0 0 y.ok
  simp only [downA,downB,Nat.cast_zero,rate,zero_mul,mul_zero,add_zero,zero_add,mul_one,zero_pow
    (by decide : (2:ℕ) ≠ 0),zero_sub,sub_zero,node,first_inner 0 (atom_domain ha 0 0 0) y.ok] at h
  change (∑ j, dot ((pureExp a ha).d j) (y.d j)) =
    -(a^2) * dot (base a) y.u + 2*a*nuc (pureExp a ha) y at h
  unfold hform
  rw [h]
  ring

def scaleWave (r : ℝ) (f : Wave) := combine f f (r-1)

lemma scaleWave_u (r : ℝ) (f : Wave) : (scaleWave r f).u = fun x => r*f.u x := by
  rw [scaleWave,combine_u]
  funext
  ring

lemma hform_scale (c r : ℝ) (f g : Wave) :
    hform c (scaleWave r f) g = r * hform c f g := by
  rw [scaleWave,hform_lin]
  ring

lemma hform_scaled (c r : ℝ) (f : Wave) :
    hform c (scaleWave r f) (scaleWave r f) = r^2 * hform c f f := by
  rw [hform_scale, hform_comm, hform_scale]
  ring

end Cost

section Form

structure Potential where
  v : B → ℝ
  nonneg : ∀ x, 0 ≤ v x
  finite : ∀ f : Wave, MemLp (fun x => v x * f.u x) 2

def pform (s : Potential) (f g : Wave) := dot (fun x => s.v x * f.u x) g.u

lemma pform_comm (s : Potential) (f g : Wave) : pform s f g = pform s g f := by
  unfold pform dot
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only;ring)

lemma pform_nonneg (s : Potential) (f : Wave) : 0 ≤ pform s f f := by
  unfold pform dot
  refine integral_nonneg fun x => ?_
  rw [mul_assoc, ← sq]
  exact mul_nonneg (s.nonneg _) (sq_nonneg _)

lemma pform_lin (s : Potential) (f g h : Wave) (r : ℝ) :
    pform s (combine f g r) h = pform s f h + r*pform s g h := by
  simp only [pform,combine_u,mul_add,mul_left_comm (s.v _) r]
  exact dot_lin (s.finite f) (s.finite g) h.ok.m _

lemma pform_self (s : Potential) (f : Wave) : pform s f f = ∫ x, s.v x * (f.u x)^2 := by
  simp only [pform,dot,mul_assoc,sq]

lemma pform_scaled (s : Potential) (r : ℝ) (f : Wave) :
    pform s (scaleWave r f) (scaleWave r f) = r^2 * pform s f f := by
  rw [scaleWave,pform_lin,pform_comm s f (combine f f _), pform_lin]
  ring

/-- The additional projection penalizes overlap with the hydrogen ground state.
A lower bound on this form will therefore give a lower bound on that overlap. -/
def aug (c ν : ℝ) (s : Potential) (f g : Wave) :=
  hform c f g + pform s f g + ν * dot (ground c) f.u * dot (ground c) g.u

lemma aug_comm (c ν : ℝ) (s : Potential) (f g : Wave) :
    aug c ν s f g = aug c ν s g f := by
  unfold aug
  rw [hform_comm c f, pform_comm s f]
  ring

lemma aug_lin {c : ℝ} (hc : 0 < c) (ν : ℝ) (s : Potential) (f g h : Wave) (r : ℝ) :
    aug c ν s (combine f g r) h = aug c ν s f h + r*aug c ν s g h := by
  unfold aug
  rw [hform_lin, pform_lin, combine_u, dot_lin_right f.ok.m g.ok.m (ground_mem hc)]
  ring

lemma aug_sq {c : ℝ} (hc : 0 < c) (ν : ℝ) (s : Potential) (f g : Wave) (r : ℝ) :
    aug c ν s (combine f g r) (combine f g r) =
      aug c ν s f f + 2*r*aug c ν s g f + r^2*aug c ν s g g := by
  rw [aug_lin hc, aug_comm c ν s f, aug_comm c ν s g (combine f g _), aug_lin hc, aug_lin hc,
    aug_comm c ν s f g]
  ring

lemma aug_lower {c ν : ℝ} (hc : 0 < c) (hv : 0 < ν) (s : Potential) (f : Wave) :
    -(1/8:ℝ)*mass f - (3/8)*dot (ground c) f.u ^ 2 ≤ aug c ν s f f := by
  have h : 0 ≤ ν * dot (ground c) f.u * dot (ground c) f.u := by
    rw [mul_assoc, ← sq]
    positivity
  unfold aug
  linarith only [hform_lower hc f, pform_nonneg s f, h]

end Form

section Compare

set_option maxHeartbeats 800000 in
lemma perpendicular {c : ℝ} (hc : 0 < c) (q y : Wave)
    {N o : ℝ} (hN : 0 < N) (hq : mass q = N)
    (ho : dot (ground c) q.u ^ 2 = o*N) (hy : dot q.u y.u = 0) :
    dot (ground c) y.u ^ 2 ≤ (1-o)*mass y := by
  let t := -(dot (ground c) q.u)/N
  let e := fun x => ground c x + t*q.u x
  have hn : MemLp e 2 := (ground_mem hc).add (q.ok.m.const_mul t)
  have he : dot e e = 1-o := by
    rw [dot_split (ground_mem hc) q.ok.m, dot_comm q.u (ground c),
      show dot (ground c) (ground c) = 1 from ground_norm hc,
      show dot q.u q.u = N from hq]
    unfold t
    field_simp
    nlinarith only [ho]
  have hp := dot_cs hn y.ok.m
  rw [he, dot_lin (ground_mem hc) q.ok.m y.ok.m, hy, mul_zero, add_zero] at hp
  exact hp

set_option maxHeartbeats 800000 in
lemma projection_mass (q f : Wave) {N b : ℝ} (hN : mass q = N) (hb : dot q.u f.u = b*N) :
    dot q.u (combine f q (-b)).u = 0 ∧
    mass (combine f q (-b)) = mass f - b^2*N := by
  have hq : dot q.u q.u = N := hN
  constructor
  · rw [combine_u, dot_lin_right f.ok.m q.ok.m q.ok.m, hq, hb]
    ring
  · unfold mass
    rw [combine_u, dot_split f.ok.m q.ok.m, hq, hb]
    ring

set_option maxHeartbeats 800000 in
lemma residual_square {δ g N : ℝ} (hg : 0 < g) (b : ℝ) (y : Wave)
    {R : B → ℝ} (hr : MemLp R 2) (hm : dot R R ≤ N*δ*g) :
    0 ≤ g*mass y + 2*b*dot R y.u + b^2*N*δ := by
  have h := dot_nonneg (fun x => y.u x + b/g*R x)
  rw [dot_split y.ok.m hr] at h
  have h' := mul_nonneg (sq_nonneg g) h
  field_simp at h'
  unfold mass
  apply nonneg_of_mul_nonneg_right _ hg
  nlinarith only [h', mul_le_mul_of_nonneg_left hm (sq_nonneg b)]

def targetOverlap : ℝ := (491/500 : ℝ)^2

set_option maxHeartbeats 800000 in
/-- The extra penalty converts a residual estimate into an overlap
bound without first estimating a distance between normalized orbitals. -/
lemma localized {c ν N ℓ o : ℝ} (hc : 0 < c) (hv : 0 < ν) (hN : 0 < N)
    (s : Potential) (q : Wave) (hq : mass q = N)
    (ho : dot (ground c) q.u ^ 2 = o*N) (ho' : targetOverlap ≤ o)
    (hQ : aug c ν s q q = ℓ*N)
    {R : B → ℝ} (hr : MemLp R 2)
    (hR : ∀ f : Wave, dot R f.u = aug c ν s q f - ℓ*dot q.u f.u)
    (hg : 0 < -(1/8:ℝ) - 3/8*(1-o) - ℓ)
    (hm : dot R R ≤ N*(ν*(o-targetOverlap))*(-(1/8:ℝ) - 3/8*(1-o) - ℓ))
    (f : Wave) :
    (ℓ-ν*(o-targetOverlap))*mass f ≤ aug c ν s f f := by
  let b := dot q.u f.u / N
  have hb : dot q.u f.u = b*N := (div_mul_cancel₀ _ hN.ne').symm
  let y := combine f q (-b)
  obtain ⟨hy,hy'⟩ := projection_mass q f hq hb
  have hp := perpendicular hc q y hN hq ho hy
  have hl := aug_lower hc hv s y
  have hs := residual_square hg b y hr hm
  have hz := mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr ho')) (dot_nonneg y.u)
  change 0 ≤ _ * mass y at hz
  have hr' : dot R y.u = aug c ν s q f - ℓ*b*N := by
    rw [hR, hy, aug_comm c ν s q, aug_lin hc, hQ, aug_comm c ν s f q]
    ring
  rw [hr'] at hs
  rw [show mass y = _ from hy'] at hs hz hl hp
  rw [show aug c ν s y y = _ from aug_sq hc ν s f q (-b), hQ] at hl
  linarith only [hs,hz,hl,hp]

end Compare

section Rational

/-- Each primitive contributes d exp(-s r) in the scaled radial variable. -/
structure Primitive where
  s : ℚ
  d : ℚ

/-- A term (a/r + b) exp(-s r). The full function has the common factor
sqrt(Z^3/pi). Products of two such terms have rational radial integrals. -/
structure Term where
  s : ℚ
  a : ℚ
  b : ℚ

abbrev TrialData := List Primitive
abbrev Profile := List Term

def plain (x : Primitive) : Term := ⟨x.s,0,x.d⟩

def acting (x : Primitive) : Term :=
  ⟨x.s,(x.s-1)*x.d,-x.s^2*x.d/2⟩

def triple (x y z : Primitive) : Profile :=
  let w := y.s+z.s
  let k := 8*x.d*y.d*z.d / w^3
  [⟨x.s,k,0⟩, ⟨x.s+w,-k,-k*w/2⟩]

def screen (X Y Z : TrialData) : Profile :=
  X.flatMap fun x => Y.flatMap fun y => Z.flatMap (triple x y)

def shrink (d : ℚ) (A : Profile) : Profile := A.map (fun x => ⟨x.s,d*x.a,d*x.b⟩)

def moment2 (x y : Term) : ℚ :=
  let u := x.s+y.s
  4 * (x.a*y.a/u + (x.a*y.b+x.b*y.a)/u^2 + 2*x.b*y.b/u^3)

def row (x : Term) (A : Profile) : ℚ := (A.map (moment2 x)).sum

def pairVal (A D : Profile) : ℚ := (A.map (fun x => row x D)).sum

def firstLevel : Profile := [⟨1,0,1⟩]

structure Summary where
  N : ℚ
  C : ℚ
  bare : ℚ
  lam : ℚ
  R : Profile

def values (X : TrialData) (t ν : ℚ) : Summary :=
  let Q := X.map plain
  let H := X.map acting
  let N := pairVal Q Q
  let C := pairVal Q firstLevel
  let V := shrink (t/N) (screen X X X)
  let F := H ++ V
  let E := pairVal F Q / N
  let ℓ := E + ν*(C^2/N)
  ⟨N,C,pairVal H Q/N,E,F ++ shrink (ν*C) firstLevel ++ shrink (-ℓ) Q⟩

def okTests (p : Summary) (ν : ℚ) : Prop :=
  let o := p.C^2/p.N
  let g := -1/8-3/8*(1-o)-(p.lam+ν*o)
  0 < p.N ∧ 0 < ν ∧ p.bare + p.lam ≤ -143/200 ∧ (491/500)^2 ≤ o ∧ 0 < g ∧
    pairVal p.R p.R ≤ p.N * (ν*(o-(491/500)^2))*g

instance (p : Summary) (ν : ℚ) : Decidable (okTests p ν) := by
  unfold okTests
  dsimp only
  infer_instance

def seed1 : TrialData := [⟨1,1⟩]
def seed2 : TrialData := [⟨4/5,1⟩,⟨7/5,1/2⟩]
def seed3 : TrialData := [⟨8/11,1⟩,⟨37/25,59/100⟩,⟨6,-1/500⟩]

def input (Z : ℕ) : TrialData :=
  if Z = 2 then seed3 else if Z ≤ 6 then seed2 else seed1

def penalty (Z : ℕ) : ℚ :=
  if Z = 2 then 1/100 else if Z ≤ 6 then 1/12 else 1/7

def tests (Z : ℕ) := okTests (values (input Z) (1/Z) (penalty Z)) (penalty Z)

instance (Z : ℕ) : Decidable (tests Z) := by unfold tests; infer_instance

end Rational

section Term

def onRay (c : ℝ) (a : Term) (r : ℝ) : ℝ :=
  amp c * ((a.a : ℝ)/(c*r) + a.b) * Real.exp (-(a.s : ℝ)*c*r)

def radialTerm (c : ℝ) (a : Term) (x : B) : ℝ := onRay c a ‖x‖

def value (c : ℝ) (A : Profile) (x : B) := (A.map fun a => radialTerm c a x).sum

def Good (A : Profile) : Prop := ∀ a ∈ A, 0 < a.s
def Ready (X : TrialData) : Prop := ∀ x ∈ X, 0 < x.s

set_option maxHeartbeats 800000 in
lemma radialTerm_mem {c : ℝ} (hc : 0 < c) {a : Term} (ha : 0 < a.s) :
    MemLp (radialTerm c a) 2 := by
  have h := radial_regular (show 0 < (a.s : ℝ)*c by positivity) 0
  have he : radialTerm c a = fun x => (amp c*a.a/c)*(radial ((a.s : ℝ)*c) 0 ‖x‖ / ‖x‖) +
      (amp c*a.b)*radial ((a.s : ℝ)*c) 0 ‖x‖ := by
    funext x
    simp only [radialTerm,onRay,radial,pow_zero,one_mul,neg_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  exact (h.2.const_mul _).add (h.1.const_mul _)

set_option maxHeartbeats 800000 in
lemma product_ray {c : ℝ} (hc : 0 < c) (a b : Term) (r : ℝ) (hr : 0 < r) :
    r^2 * (onRay c a r * onRay c b r) =
    (amp c)^2 * (((a.a : ℝ)*b.a/c^2) *
        (r^0 * Real.exp (-(((a.s : ℝ)+b.s)*c)*r)) +
      (((a.a : ℝ)*b.b+(a.b : ℝ)*b.a)/c) *
        (r^1 * Real.exp (-(((a.s : ℝ)+b.s)*c)*r)) +
      ((a.b : ℝ)*b.b) * (r^2 * Real.exp (-(((a.s : ℝ)+b.s)*c)*r))) := by
  have he : Real.exp (-(((a.s : ℝ)+b.s)*c)*r) =
      Real.exp (-(a.s : ℝ)*c*r) * Real.exp (-(b.s : ℝ)*c*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  simp only [onRay, div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma ray_integral {c : ℝ} (hc : 0 < c) {a b : Term} (ha : 0 < a.s) (hb : 0 < b.s) :
    (∫ r in Ioi 0, r^2 * (onRay c a r * onRay c b r)) =
    let u := ((a.s : ℝ)+b.s)*c
    (amp c)^2 * (((a.a : ℝ)*b.a/c^2) * (1/u) +
      (((a.a : ℝ)*b.b+(a.b : ℝ)*b.a)/c) * (1/u^2) +
      ((a.b : ℝ)*b.b) * (2/u^3)) := by
  have hp : 0 < ((a.s : ℝ)+b.s)*c := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => product_ray hc a b r hr)]
  rw [integral_const_mul, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul, moment_value hp 0, moment_value hp 1, moment_value hp 2]
  · norm_num [Nat.factorial]
  · exact (moment_int hp 0).const_mul _
  · exact (moment_int hp 1).const_mul _
  · exact ((moment_int hp 0).const_mul _).add ((moment_int hp 1).const_mul _)
  · exact (moment_int hp 2).const_mul _

set_option maxHeartbeats 800000 in
lemma radial_dot {c : ℝ} (hc : 0 < c) {a b : Term} (ha : 0 < a.s) (hb : 0 < b.s) :
    dot (radialTerm c a) (radialTerm c b) = (moment2 a b : ℝ) := by
  unfold dot radialTerm
  rw [integral_fun_norm_addHaar (volume : Measure B) (fun r => onRay c a r * onRay c b r)]
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,ray_integral hc ha hb,nsmul_eq_mul,
    Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  rw [amp, Real.sq_sqrt (by positivity)]
  unfold moment2
  push_cast
  have hu : 0 < (a.s : ℝ)+b.s := by positivity
  norm_num
  field_simp

end Term

section Profile

lemma value_nil (c : ℝ) : value c [] = fun _ => 0 := by funext; simp [value]

lemma value_cons (c : ℝ) (a : Term) (A : Profile) :
    value c (a::A) = fun x => radialTerm c a x + value c A x := by
  funext
  simp [value]

lemma value_append (c : ℝ) (A D : Profile) :
    value c (A++D) = fun x => value c A x + value c D x := by
  funext
  simp [value]

set_option maxHeartbeats 800000 in
lemma value_shrink (c : ℝ) (d : ℚ) (A : Profile) :
    value c (shrink d A) = fun x => (d : ℝ) * value c A x := by
  funext x
  induction A with
  | nil => simp [shrink,value]
  | cons a l ih =>
    rw [show shrink d (a::l) = ⟨a.s,d*a.a,d*a.b⟩ :: shrink d l from rfl]
    simp only [value_cons, ih, radialTerm, onRay]
    push_cast
    ring

lemma first_ground (c : ℝ) : value c firstLevel = ground c := by
  funext x
  simp [value,firstLevel,radialTerm,onRay,ground_eq]

lemma good_cons {a : Term} {A : Profile} (ha : Good (a::A)) : 0 < a.s ∧ Good A :=
  ⟨ha a List.mem_cons_self, fun b hb => ha b (List.mem_cons_of_mem _ hb)⟩

lemma ready_cons {a : Primitive} {A : TrialData} (ha : Ready (a::A)) : 0 < a.s ∧ Ready A :=
  ⟨ha a List.mem_cons_self, fun b hb => ha b (List.mem_cons_of_mem _ hb)⟩

lemma good_append {A D : Profile} (h : Good A) (k : Good D) : Good (A++D) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (k a)

lemma good_shrink {A : Profile} (h : Good A) (x : ℚ) : Good (shrink x A) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact h a ha

lemma good_plain {X : TrialData} (hx : Ready X) : Good (X.map plain) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact hx a ha

lemma good_h {X : TrialData} (hx : Ready X) : Good (X.map acting) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact hx a ha

set_option maxHeartbeats 800000 in
lemma good_screen {X Y Z : TrialData} (hx : Ready X) (hy : Ready Y) (hz : Ready Z) :
    Good (screen X Y Z) := by
  intro b hb
  obtain ⟨x,h1,h2⟩ := List.mem_flatMap.mp hb
  obtain ⟨y,h3,h4⟩ := List.mem_flatMap.mp h2
  obtain ⟨z,h5,h6⟩ := List.mem_flatMap.mp h4
  have h7 := hx x h1
  have h8 := hy y h3
  have h9 := hz z h5
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at h6
  rcases h6 with rfl|rfl
  · exact h7
  · exact add_pos h7 (add_pos h8 h9)

lemma value_mem {c : ℝ} (hc : 0 < c) {A : Profile} (ha : Good A) :
    MemLp (value c A) 2 := by
  induction A with
  | nil => rw [value_nil]; exact MemLp.zero
  | cons x A ih =>
    rw [value_cons]
    obtain ⟨h1,h2⟩ := good_cons ha
    exact (radialTerm_mem hc h1).add (ih h2)

set_option maxHeartbeats 800000 in
lemma row_eq {c : ℝ} (hc : 0 < c) {a : Term} (ha : 0 < a.s) {A : Profile} (hA : Good A) :
    dot (radialTerm c a) (value c A) = (row a A : ℝ) := by
  induction A with
  | nil => simp [dot,row,value_nil]
  | cons b A ih =>
    obtain ⟨h1,h2⟩ := good_cons hA
    have h := dot_lin_right (radialTerm_mem hc h1) (value_mem hc h2) (radialTerm_mem hc ha) 1
    simp only [one_mul, radial_dot hc ha h1, ih h2] at h
    rw [value_cons, h]
    simp [row]

set_option maxHeartbeats 800000 in
lemma pair_eq {c : ℝ} (hc : 0 < c) {A D : Profile} (hA : Good A) (hD : Good D) :
    dot (value c A) (value c D) = (pairVal A D : ℝ) := by
  induction A with
  | nil => simp [dot,pairVal,value_nil]
  | cons b A ih =>
    obtain ⟨h1,h2⟩ := good_cons hA
    have h := dot_lin (radialTerm_mem hc h1) (value_mem hc h2) (value_mem hc hD) 1
    simp only [one_mul, row_eq hc h1 hD, ih h2] at h
    rw [value_cons, h]
    simp [pairVal]

end Profile

section Action

lemma plain_eq (c : ℝ) (x : Primitive) (y : B) :
    radialTerm c (plain x) y =
      amp c * x.d * Real.exp (-(x.s : ℝ)*c*‖y‖) := by
  simp [plain,radialTerm,onRay]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma acting_eq {c : ℝ} (hc : 0 < c) {x : Primitive} (hx : 0 < x.s) (f : Wave) :
    dot (radialTerm c (acting x)) f.u =
      hform c (scaleWave (amp c*x.d)
        (pureExp ((x.s:ℝ)*c) (mul_pos (by exact_mod_cast hx) hc))) f := by
  let a := (x.s:ℝ)*c
  have ha : 0 < a := by unfold a; positivity
  let w := pureExp a ha
  let p := amp c * (x.d : ℝ)
  have e : radialTerm c (acting x) =
      fun y => (p*((a-c)/c^2))*(base a y/‖y‖) +
        (p*(-a^2/2/c^2))*base a y := by
    funext y
    unfold radialTerm onRay acting
    dsimp
    rw [base_eq]
    dsimp [a,p]
    push_cast
    simp only [neg_mul,div_eq_mul_inv,mul_inv_rev]
    field_simp
  have hb : MemLp (fun x => base a x / ‖x‖) 2 := (atom_regular ha 0 0 0).2
  have hbo : MemLp (base a) 2 := (atom_regular ha 0 0 0).1
  rw [e,hform_scale,hform_exp]
  change _ = p * (((a-c)*nuc w f - a^2/2 * dot (base a) f.u)/c^2)
  have h := dot_lin (hb.const_mul (p*((a-c)/c^2))) hbo f.ok.m (p*(-a^2/2/c^2))
  change dot (fun y => p*((a-c)/c^2)*(base a y/‖y‖) +
      p*(-a^2/2/c^2)*base a y) f.u =
    dot (fun y => p*((a-c)/c^2)*(base a y/‖y‖)) f.u +
      p*(-a^2/2/c^2)*dot (base a) f.u at h
  rw [h,dot_scale]
  change p*((a-c)/c^2) * dot (fun y => base a y/‖y‖) f.u + _ = _
  rw [show dot (fun y => base a y/‖y‖) f.u = nuc w f from (nuc_eq w f).symm]
  ring

set_option maxHeartbeats 800000 in
/-- A rational Slater expansion and the exact weak action of the atomic
Hamiltonian, in units of the squared charge. -/
lemma build_wave {c : ℝ} (hc : 0 < c) {X : TrialData} (hx : Ready X) :
    ∃ q : Wave, q.u = value c (X.map plain) ∧
      ∀ f : Wave, dot (value c (X.map acting)) f.u = hform c q f := by
  induction X with
  | nil =>
    refine ⟨scaleWave 0 (pureExp 1 one_pos), ?_, ?_⟩
    · simp [scaleWave_u,value_nil]
    · intro f
      simp [value_nil,hform_scale,dot]
  | cons x X ih =>
    obtain ⟨hp,hX⟩ := ready_cons hx
    obtain ⟨q,hq,h⟩ := ih hX
    let w := pureExp ((x.s:ℝ)*c) (mul_pos (by exact_mod_cast hp) hc)
    let p := scaleWave (amp c*x.d) w
    refine ⟨combine p q 1,?_,?_⟩
    · have he : p.u = radialTerm c (plain x) := by
        funext y
        simp only [p,w,scaleWave_u,pureExp_u,plain_eq,neg_mul]
      rw [combine_u, he, hq, List.map_cons, value_cons]
      simp
    · intro f
      have hi := dot_lin (radialTerm_mem hc (show 0 < (acting x).s from hp))
        (value_mem hc (good_h hX)) f.ok.m 1
      simp only [one_mul] at hi
      rw [List.map_cons, value_cons, hi, hform_lin,one_mul,h,acting_eq hc hp]

end Action

section Single

def crossPot (v w : B → ℝ) (x : B) := ∫ y, v y * w y / dist y x

def one (c : ℝ) (x : Primitive) : B → ℝ := radialTerm c (plain x)

def orbitalSum (c : ℝ) (X : TrialData) : B → ℝ := value c (X.map plain)

lemma prod_normal (c : ℝ) (u v : Primitive) (x y : B) :
    one c u y * one c v y / dist y x =
      (amp c)^2 * u.d * v.d *
        (Real.exp (-(((u.s : ℝ)+v.s)*c)*‖y‖) / dist y x) := by
  simp only [one,plain_eq]
  rw [show -(((u.s : ℝ)+v.s)*c)*‖y‖ =
     -(u.s : ℝ)*c*‖y‖ + -(v.s : ℝ)*c*‖y‖ by ring,Real.exp_add]
  ring

set_option maxHeartbeats 800000 in
lemma one_potential {c : ℝ} (hc : 0 < c) {u v : Primitive} (hu : 0 < u.s) (hv : 0 < v.s)
    {x : B} (hx : x ≠ 0) :
    crossPot (one c u) (one c v) x =
      let w := (u.s : ℝ)+v.s
      u.d * (v.d : ℝ) * (8/(w^3*‖x‖) -
        (8/(w^3*‖x‖) + 4*c/w^2)*Real.exp (-(w*c)*‖x‖)) := by
  unfold crossPot
  simp_rw [prod_normal c u v x]
  have hs : 0 < (u.s : ℝ)+v.s := by positivity
  rw [integral_const_mul, newton (mul_pos hs hc) hx, amp, Real.sq_sqrt (by positivity)]
  have hm := norm_pos_iff.mpr hx
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma triple_value {c : ℝ} (hc : 0 < c) (u : Primitive) {v w : Primitive}
    (hv : 0 < v.s) (hw : 0 < w.s) {x : B} (hx : x ≠ 0) :
    value c (triple u v w) x = one c u x * crossPot (one c v) (one c w) x / c := by
  rw [one_potential hc hv hw hx]
  conv_rhs => rw [one,plain_eq]
  simp only [triple,value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    radialTerm,onRay]
  push_cast
  rw [show -((u.s : ℝ)+(v.s+w.s))*c*‖x‖ =
     -(u.s:ℝ)*c*‖x‖ + -(((v.s:ℝ)+w.s)*c)*‖x‖ by ring,Real.exp_add]
  have hs : 0 < (v.s : ℝ)+w.s := by positivity
  have hm := norm_pos_iff.mpr hx
  field_simp
  ring

lemma one_integrable {c : ℝ} (hc : 0 < c) {u v : Primitive} (hu : 0 < u.s) (hv : 0 < v.s)
    (x : B) : Integrable (fun y => one c u y * one c v y / dist y x) := by
  simp_rw [prod_normal c u v x]
  exact (exp_over_dist (by positivity) x).const_mul _

end Single

section Cross

lemma orbital_cons (c : ℝ) (u : Primitive) (X : TrialData) :
    orbitalSum c (u::X) = fun x => one c u x + orbitalSum c X x := by
  simp only [orbitalSum,one,List.map_cons,value_cons]

lemma orbital_nil (c : ℝ) : orbitalSum c [] = fun _ => 0 := value_nil _

set_option maxHeartbeats 800000 in
lemma screen_right {c : ℝ} (hc : 0 < c) (u : Primitive) {v : Primitive} (hv : 0 < v.s)
    {Z : TrialData} (hz : Ready Z) {x : B} (hx : x ≠ 0) :
    Integrable (fun y => one c v y * orbitalSum c Z y / dist y x) ∧
    value c (Z.flatMap (triple u v)) x =
      one c u x * crossPot (one c v) (orbitalSum c Z) x / c := by
  induction Z with
  | nil => simp [orbital_nil,crossPot,value_nil]
  | cons z Z ih =>
    obtain ⟨h1,h2⟩ := ready_cons hz
    obtain ⟨hi,h⟩ := ih h2
    have hj := one_integrable hc hv h1 x
    rw [orbital_cons,List.flatMap_cons,value_append]
    simp only [mul_add,add_div]
    constructor
    · exact hj.add hi
    · rw [h,triple_value hc u hv h1 hx]
      unfold crossPot
      simp only [mul_add,add_div]
      rw [integral_add hj hi]
      ring

set_option maxHeartbeats 800000 in
lemma screen_middle {c : ℝ} (hc : 0 < c) (u : Primitive)
    {Y Z : TrialData} (hy : Ready Y) (hz : Ready Z) {x : B} (hx : x ≠ 0) :
    Integrable (fun y => orbitalSum c Y y * orbitalSum c Z y / dist y x) ∧
    value c (Y.flatMap fun v => Z.flatMap (triple u v)) x =
      one c u x * crossPot (orbitalSum c Y) (orbitalSum c Z) x / c := by
  induction Y with
  | nil => simp [orbital_nil,crossPot,value_nil]
  | cons y Y ih =>
    obtain ⟨h1,h2⟩ := ready_cons hy
    obtain ⟨hi,h⟩ := ih h2
    obtain ⟨hj,h'⟩ := screen_right hc u h1 hz hx
    rw [orbital_cons,List.flatMap_cons,value_append]
    simp only [add_mul,add_div]
    constructor
    · exact hj.add hi
    · rw [h,h']
      unfold crossPot
      simp only [add_mul,add_div]
      rw [integral_add hj hi]
      ring

set_option maxHeartbeats 800000 in
lemma screen_value {c : ℝ} (hc : 0 < c) (X : TrialData) {Y Z : TrialData}
    (hy : Ready Y) (hz : Ready Z) {x : B} (hx : x ≠ 0) :
    value c (screen X Y Z) x =
      orbitalSum c X x * crossPot (orbitalSum c Y) (orbitalSum c Z) x / c := by
  unfold screen
  induction X with
  | nil => simp [orbital_nil,value_nil]
  | cons u X ih =>
    simp only [orbital_cons,List.flatMap_cons,value_append,ih,(screen_middle hc u hy hz hx).2]
    ring

end Cross

section Dec

set_option maxHeartbeats 10000000 in
lemma tests_two : tests 2 := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma all_charges (Z : ℕ) (h : 2 ≤ Z) (h' : Z ≤ 34) : tests Z := by
  by_cases he : Z = 2
  · exact he ▸ tests_two
  have hv : 3 ≤ Z := by omega
  clear he h
  interval_cases Z <;> decide +kernel

lemma data_ready (Z : ℕ) : Ready (input Z) := by
  simp only [input]
  split
  · norm_num [Ready,seed3]
  · split
    · norm_num [Ready,seed2]
    · norm_num [Ready,seed1]

end Dec

section Bridge

lemma good_first : Good firstLevel := by simp [Good,firstLevel]

lemma dot_append {c : ℝ} (hc : 0 < c) {A D : Profile} (hA : Good A) (hD : Good D)
    (f : Wave) :
    dot (value c (A++D)) f.u = dot (value c A) f.u + dot (value c D) f.u := by
  have h := dot_lin (value_mem hc hA) (value_mem hc hD) f.ok.m 1
  rw [value_append]
  simpa only [one_mul] using h

lemma dot_shrink (c : ℝ) (A : Profile) (r : ℚ) (f : Wave) :
    dot (value c (shrink r A)) f.u = (r:ℝ)*dot (value c A) f.u := by
  rw [value_shrink, dot_scale]

set_option maxHeartbeats 800000 in
lemma screen_form {c : ℝ} (hc : 0 < c) {t : ℚ} (ht : (t:ℝ) = 1/c) (N : ℚ)
    (s : Potential) (q : Wave)
    (hs : ∀ x, s.v x = crossPot q.u q.u x / ((N:ℝ)*c^2))
    {X : TrialData} (hx : Ready X) (hq : q.u = value c (X.map plain)) (f : Wave) :
    dot (value c (shrink (t/N) (screen X X X))) f.u = pform s q f := by
  unfold dot pform
  refine integral_congr_ae ?_
  filter_upwards [not_zero] with x hn
  simp only [value_shrink,screen_value hc X hx hx hn, Rat.cast_div, ht, hs, hq,
    orbitalSum]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma core_action {c : ℝ} (hc : 0 < c) {t : ℚ} (ht : (t:ℝ) = 1/c) (N : ℚ)
    (s : Potential) (q : Wave)
    (hs : ∀ x, s.v x = crossPot q.u q.u x / ((N:ℝ)*c^2))
    {X : TrialData} (hx : Ready X) (hq : q.u = value c (X.map plain))
    (hh : ∀ f : Wave, dot (value c (X.map acting)) f.u = hform c q f) (f : Wave) :
    dot (value c (X.map acting ++ shrink (t/N) (screen X X X))) f.u =
      hform c q f + pform s q f := by
  rw [dot_append hc (good_h hx) (good_shrink (good_screen hx hx hx) _),
    hh, screen_form hc ht N s q hs hx hq]

set_option maxHeartbeats 800000 in
lemma residual_action {c : ℝ} (hc : 0 < c) {ν ℓ C : ℚ}
    (s : Potential) (q : Wave) (hC : dot (ground c) q.u = (C : ℝ))
    {Q F : Profile} (hQ : Good Q) (hF : Good F) (hq : q.u = value c Q)
    (hh : ∀ f : Wave, dot (value c F) f.u = hform c q f + pform s q f) (f : Wave) :
    dot (value c (F ++ shrink (ν*C) firstLevel ++ shrink (-ℓ) Q)) f.u =
      aug c ν s q f - (ℓ : ℝ)*dot q.u f.u := by
  rw [dot_append hc (good_append hF (good_shrink good_first _)) (good_shrink hQ _),
    dot_append hc hF (good_shrink good_first _), hh, dot_shrink, dot_shrink,
    first_ground, ← hq, aug, hC]
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma tests_real (p : Summary) (ν : ℚ) (h : okTests p ν) :
    let o := (p.C : ℝ)^2/p.N
    let g := -(1/8:ℝ)-3/8*(1-o)-(p.lam+ν*o)
    0 < (p.N : ℝ) ∧ 0 < (ν : ℝ) ∧ (p.bare : ℝ)+p.lam ≤ -(143/200) ∧
    targetOverlap ≤ o ∧ 0 < g ∧
    (pairVal p.R p.R : ℝ) ≤ (p.N:ℝ)*((ν:ℝ)*(o-targetOverlap))*g := by
  unfold okTests at h
  dsimp only [targetOverlap] at *
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2
  · have hh := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at hh
    simpa only [neg_div] using hh
  · have hh := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at hh
    simpa only [neg_div] using hh
  · have hh := (Rat.cast_lt (K := ℝ)).mpr h5
    push_cast at hh
    simpa only [neg_div] using hh
  · have hh := (Rat.cast_le (K := ℝ)).mpr h6
    push_cast at hh
    simpa only [neg_div] using hh

end Bridge

section Normal

def TrialBound (c : ℝ) : Prop :=
  ∃ (w : Wave) (s : Potential) (ν μ : ℝ),
    0 < ν ∧ mass w = 1 ∧
    (∀ x, s.v x = crossPot w.u w.u x / c^2) ∧
    hform c w w + pform s w w = μ ∧ hform c w w + μ ≤ -(143/200) ∧
    ∀ f : Wave, (μ + ν*targetOverlap)*mass f ≤ aug c ν s f f

def SuppliesPotential (c : ℝ) : Prop :=
  ∀ (q : Wave) (N : ℝ), 0 < N →
    ∃ s : Potential, ∀ x, s.v x = crossPot q.u q.u x / (N*c^2)

lemma mass_scale (r : ℝ) (f : Wave) : mass (scaleWave r f) = r^2 * mass f := by
  unfold mass
  rw [scaleWave_u,dot_scale,dot_comm f.u,dot_scale]
  ring

lemma crossPot_scale (r : ℝ) (q : Wave) (x : B) :
    crossPot (scaleWave r q).u (scaleWave r q).u x = r^2 * crossPot q.u q.u x := by
  unfold crossPot
  rw [scaleWave_u,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only;ring)

set_option maxHeartbeats 800000 in
lemma normalize_bound {c N μ ν o : ℝ} (hN : 0 < N) (hv : 0 < ν)
    (q : Wave) (s : Potential) (hm : mass q = N)
    (hs : ∀ x, s.v x = crossPot q.u q.u x / (N*c^2))
    (hμ : (hform c q q + pform s q q)/N = μ)
    (he : hform c q q / N + μ ≤ -(143/200))
    (h : ∀ f, (μ + ν*o - ν*(o-targetOverlap))*mass f ≤ aug c ν s f f) :
    TrialBound c := by
  let r := (Real.sqrt N)⁻¹
  have hr : r^2 = N⁻¹ := by unfold r; rw [inv_pow, Real.sq_sqrt hN.le]
  refine ⟨scaleWave r q,s,ν,μ,hv,?_,?_,?_,?_,?_⟩
  · rw [mass_scale,hr,hm,inv_mul_cancel₀ hN.ne']
  · intro x
    rw [hs,crossPot_scale,hr]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [hform_scaled,pform_scaled,hr,← mul_add,mul_comm, ← div_eq_mul_inv]
    exact hμ
  · rw [hform_scaled, hr, mul_comm, ← div_eq_mul_inv]
    exact he
  · intro f
    rw [show μ + ν*targetOverlap = μ+ν*o - ν*(o-targetOverlap) by ring]
    exact h f

end Normal

section Apply

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma from_tests {c : ℝ} (hc : 0 < c) {t ν : ℚ} (ht : (t:ℝ) = 1/c)
    (hp : SuppliesPotential c) {X : TrialData} (hx : Ready X)
    (h : okTests (values X t ν) ν) : TrialBound c := by
  let p := values X t ν
  let N := p.N
  let Q := X.map plain
  let H := X.map acting
  let V := shrink (t/N) (screen X X X)
  let F := H ++ V
  let o := (p.C:ℝ)^2/(N:ℝ)
  let ℓ := p.lam + ν*(p.C^2/N)
  have hQ : Good Q := good_plain hx
  have hH : Good H := good_h hx
  have hV : Good V := good_shrink (good_screen hx hx hx) _
  have hF : Good F := good_append hH hV
  have hR : Good p.R :=
    good_append (good_append hF (good_shrink good_first _)) (good_shrink hQ _)
  obtain ⟨hN,hν,hE,ho,hg,hm⟩ := tests_real p ν h
  have hn : 0 < (N:ℝ) := hN
  obtain ⟨q,hq,hh⟩ := build_wave hc hx
  obtain ⟨s,hs⟩ := hp q N hn
  have mq : mass q = (N:ℝ) := by
    rw [mass,hq]
    exact pair_eq hc hQ hQ
  have hC : dot (ground c) q.u = (p.C:ℝ) := by
    rw [dot_comm, hq, ← first_ground]
    exact pair_eq hc hQ good_first
  have hO : dot (ground c) q.u ^ 2 = o*(N:ℝ) := by
    rw [hC]
    exact (div_mul_cancel₀ _ hn.ne').symm
  have hbare : hform c q q / N = (p.bare:ℝ) := by
    rw [← hh q,hq, pair_eq hc hH hQ]
    exact (Rat.cast_div (pairVal H Q) N).symm
  have hact : ∀ f : Wave, dot (value c F) f.u = hform c q f + pform s q f :=
    core_action hc ht N s q hs hx hq hh
  have hμ : (hform c q q + pform s q q)/N = (p.lam : ℝ) := by
    rw [← hact q,hq,pair_eq hc hF hQ]
    exact (Rat.cast_div (pairVal F Q) N).symm
  have hℓ : (ℓ:ℝ) = (p.lam : ℝ) + (ν:ℝ)*o := by
    unfold ℓ o
    push_cast
    rfl
  have hqq : aug c ν s q q = ((p.lam : ℝ) + ν*o)*N := by
    rw [aug, (div_eq_iff hn.ne').mp hμ, add_mul, mul_assoc (ν:ℝ), ← sq, hO]
    ring
  have hres (f : Wave) : dot (value c p.R) f.u =
      aug c ν s q f - ((p.lam : ℝ)+(ν:ℝ)*o)*dot q.u f.u := by
    rw [← hℓ]
    exact residual_action hc (ν := ν) (ℓ := ℓ) s q hC hQ hF hq hact f
  refine normalize_bound (o := o) hn hν q s mq hs hμ (by rw [hbare]; exact hE) ?_
  refine localized hc hν hn s q mq hO ho hqq (value_mem hc hR) hres hg ?_
  rw [pair_eq hc hR hR]
  exact hm

lemma certificate (Z : ℕ) (hl : 2 ≤ Z) (hu : Z ≤ 34) (hp : SuppliesPotential Z) :
    TrialBound Z := by
  have hc : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  exact from_tests hc (t := 1/Z) (ν := penalty Z) (by push_cast;rfl) hp
    (data_ready Z) (all_charges Z hl hu)

end Apply

section Potential

set_option maxHeartbeats 800000 in
lemma supplies (c : ℝ) (hb : ∀ q : Wave, ∃ M : ℝ, ∀ x, crossPot q.u q.u x ≤ M) :
    SuppliesPotential c := by
  intro q N hN
  obtain ⟨M,hM⟩ := hb q
  let v := fun x => crossPot q.u q.u x / (N*c^2)
  have hv : ∀ x, 0 ≤ v x := by
    intro x
    exact div_nonneg (integral_nonneg fun y =>
      div_nonneg (mul_self_nonneg (q.u y)) dist_nonneg) (by positivity)
  have hm : AEStronglyMeasurable v := by
    have ht : AEStronglyMeasurable (fun z : B × B => q.u z.2 * q.u z.2 / dist z.2 z.1)
        (volume.prod volume) := by
      have h := q.ok.m.aestronglyMeasurable
      simp only [div_eq_mul_inv]
      exact (h.comp_snd.mul h.comp_snd).mul
        (show Measurable (fun z : B × B => (dist z.2 z.1)⁻¹) by fun_prop).aestronglyMeasurable
    unfold v
    simp only [div_eq_mul_inv]
    exact ht.integral_prod_right'.mul aestronglyMeasurable_const
  refine ⟨⟨v,hv,?_⟩,fun _ => rfl⟩
  intro f
  refine (f.ok.m.const_mul (M/(N*c^2))).mono (hm.mul f.ok.m.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hv x)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (hM x) (by positivity : 0 ≤ N*c^2)).trans (le_abs_self _))
    (abs_nonneg _)

def complexify (q : Wave) (x : B) : ℂ := q.u x

def derivativeC (q : Wave) (j : Fin 3) (x : B) : ℂ := q.d j x

lemma real_weak (q : Wave) : weakC (complexify q) (derivativeC q) := by
  intro ψ hp ht j
  simp only [complexify,derivativeC,← Complex.ofReal_mul, integral_complex_ofReal,
    q.ok.weak j ψ hp ht,Complex.ofReal_neg]

lemma real_normal (q : Wave) (hm : mass q = 1) :
    (∫ x, star (complexify q x) * complexify q x) = 1 := by
  have h : (∫ x, q.u x * q.u x) = 1 := hm
  simp only [complexify,show ∀ t : ℝ, star (t:ℂ) = t from fun t => by simp,
    ← Complex.ofReal_mul, integral_complex_ofReal,h,Complex.ofReal_one]

def oneBody (c : ℝ) (f : B → ℂ) (g : DC) :=
  ((1/2:ℝ) * (∑ j, ∫ x, ‖g j x‖^2) - ∫ x, c/‖x‖*‖f x‖^2)/c^2

def direct (p q : B → ℂ) := ∫ x, ∫ y, ‖p x‖^2*‖q y‖^2 / dist x y

lemma real_cost (c : ℝ) (q : Wave) :
    oneBody c (complexify q) (derivativeC q) = hform c q q := by
  simp only [oneBody,complexify,derivativeC,Complex.norm_real,Real.norm_eq_abs,sq_abs,hform,
    dot_sq,nuc_self]
  suffices h : (∫ x, c / ‖x‖ * q.u x ^ 2) = c * (∫ x, q.u x ^ 2 / ‖x‖) by rw [h]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only;ring)

set_option maxHeartbeats 800000 in
lemma direct_eq (c : ℝ) (w : Wave) (s : Potential)
    (hs : ∀ x, s.v x = crossPot w.u w.u x / c^2) (p : B → ℂ) :
    direct p (complexify w) / c^2 = ∫ x, s.v x * ‖p x‖^2 := by
  unfold direct
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hs,crossPot]
  simp only [complexify,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have e (y : B) : ‖p x‖^2 * w.u y^2 / dist x y =
      ‖p x‖^2 * (w.u y * w.u y / dist y x) := by rw [dist_comm];ring
  simp_rw [e,integral_const_mul]
  ring

lemma direct_self (c : ℝ) (w : Wave) (s : Potential)
    (hs : ∀ x, s.v x = crossPot w.u w.u x / c^2) :
    direct (complexify w) (complexify w) / c^2 = pform s w w := by
  rw [direct_eq c w s hs,pform_self]
  simp only [complexify,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Potential

section Complex

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma compare_complex {c ν μ : ℝ} (hc : 0 < c) (s : Potential)
    (h : ∀ f : Wave, (μ + ν*targetOverlap)*mass f ≤ aug c ν s f f)
    {p : B → ℂ} {g : DC} (hp : MemLp p 2) (hg : ∀ j, MemLp (g j) 2)
    (hw : Integrable (fun x => ‖p x‖^2 / ‖x‖)) (ag : weakC p g) :
    (μ + ν*targetOverlap) * (∫ x, ‖p x‖^2) ≤
      oneBody c p g + (∫ x, s.v x * ‖p x‖^2) + ν * ‖∫ x, star (orbital c x) * p x‖^2 := by
  let f (l : ℂ →L[ℝ] ℝ) : Wave := ⟨fun x => l (p x),fun j x => l (g j x),
    project_domain l hp hg hw ag⟩
  have pv : (∫ x, s.v x * ‖p x‖^2) =
      pform s (f Complex.reCLM) (f Complex.reCLM) +
        pform s (f Complex.imCLM) (f Complex.imCLM) := by
    have hi (l : ℂ →L[ℝ] ℝ) : Integrable (fun x => s.v x * (l (p x))^2) := by
      simp only [sq, ← mul_assoc]
      exact (s.finite (f l)).integrable_mul (f l).ok.m
    simp_rw [pform_self, split_norm, mul_add]
    exact integral_add (hi _) (hi _)
  have cost : oneBody c p g =
      hform c (f Complex.reCLM) (f Complex.reCLM) +
        hform c (f Complex.imCLM) (f Complex.imCLM) := by
    rw [oneBody,split_potential c hp hg hw ag]
    simp_rw [fun j => split_integral (hg j), Finset.sum_add_distrib,hform,
      nuc_self,dot_sq]
    dsimp only [f]
    ring
  have norm : (∫ x, ‖p x‖^2) = mass (f Complex.reCLM) + mass (f Complex.imCLM) := by
    simp only [mass,dot_sq,f]
    exact split_integral hp
  rw [cost, pv, norm, split_norm, overlap c hc hp, overlap c hc hp]
  have hr := h (f Complex.reCLM)
  have hi := h (f Complex.imCLM)
  unfold aug at hr hi
  change _ ≤ _ + _ + ν*(dot (ground c) (f Complex.reCLM).u ^ 2 +
    dot (ground c) (f Complex.imCLM).u ^ 2)
  linarith only [hr,hi]

set_option maxHeartbeats 800000 in
lemma compare_numbers (E H D W J K mu ν r : ℝ) (hv : 0 < ν)
    (hp : E = 2*H+D) (hmin : E ≤ 2*W+J)
    (htrial : W+J = mu) (hE : W+mu ≤ -(143/200))
    (hd : 2*K ≤ D+J) (hr : mu + ν*targetOverlap ≤ H+K+ν*r^2) (hn : 0 ≤ r) :
    E ≤ -(143/200) ∧ 982/1000 ≤ r := by
  have he : H+K ≤ mu := by linarith only [hp,hmin,htrial,hd]
  have hr' : targetOverlap ≤ r^2 := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [he,hr]
  unfold targetOverlap at hr'
  exact ⟨by linarith only [hmin,htrial,hE],by nlinarith only [hr',hn]⟩

end Complex

section Square

def chargeRoot (K : B → B → ℝ) (p : B → ℂ) (z : B) :=
  ∫ x, K z x * ‖p x‖^2

def squareLaw (K : B → B → ℝ) (p q : B → ℂ) : Prop :=
  Integrable (fun z => chargeRoot K p z * chargeRoot K q z) ∧
    (∫ z, chargeRoot K p z * chargeRoot K q z) = direct p q

set_option maxHeartbeats 800000 in
lemma cast_square (K : B → B → ℝ) (p q : B → ℂ)
    (h : let T := fun (u v : B → ℂ) z => ∫ x, (K z x : ℂ) * (star (u x) * v x)
         Integrable (fun z => T p p z * T q q z) ∧
           (∫ z, T p p z * T q q z) =
             ∫ x, ∫ y, star (p x * q y) * (p x * q y) / (dist x y : ℂ)) :
    squareLaw K p q := by
  have e (z : ℂ) : star z * z = (↑(‖z‖ ^ 2) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  dsimp only at h
  simp_rw [e, norm_mul, mul_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    integral_complex_ofReal, ← Complex.ofReal_mul,integral_complex_ofReal] at h
  refine ⟨?_, Complex.ofReal_injective h.2⟩
  exact h.1.re

lemma direct_positive (K : B → B → ℝ) (p q : B → ℂ)
    (hp : squareLaw K p p) (hq : squareLaw K q q) (hpq : squareLaw K p q) :
    2*direct p q ≤ direct p p + direct q q := by
  rw [← hp.2, ← hq.2, ← hpq.2, ← integral_const_mul, ← integral_add hp.1 hq.1]
  refine integral_mono (hpq.1.const_mul _) (hp.1.add hq.1) fun z => ?_
  dsimp only
  nlinarith only [sq_nonneg (chargeRoot K p z - chargeRoot K q z)]

end Square

section Conclude

set_option maxHeartbeats 800000 in
lemma variational_bound {c : ℝ} (hc : 0 < c) (h : TrialBound c)
    {p : B → ℂ} {g : DC} (hp : MemLp p 2) (hg : ∀ j, MemLp (g j) 2)
    (hw : Integrable (fun x => ‖p x‖^2 / ‖x‖)) (ag : weakC p g)
    (hn : (∫ x, ‖p x‖^2) = 1)
    (hmin : ∀ w : Wave, mass w = 1 →
      2 * oneBody c p g + direct p p / c^2 ≤
        2 * oneBody c (complexify w) (derivativeC w) +
        direct (complexify w) (complexify w) / c^2)
    (hd : ∀ w : Wave, 2 * direct p (complexify w) ≤
       direct p p + direct (complexify w) (complexify w)) :
    2 * oneBody c p g + direct p p / c^2 ≤ -(143/200) ∧
      982/1000 ≤ ‖∫ x, star (orbital c x) * p x‖ := by
  obtain ⟨w,s,ν,μ,hν,hm,hs,hμ,he,h⟩ := h
  have h1 := hmin w hm
  rw [real_cost,direct_self c w s hs] at h1
  have h2 := div_le_div_of_nonneg_right (hd w) (sq_nonneg c)
  rw [add_div, mul_div_assoc, direct_self c w s hs] at h2
  have h3 := compare_complex hc s h hp hg hw ag
  rw [hn, mul_one, ← direct_eq c w s hs] at h3
  exact compare_numbers _ _ _ _ _ _ μ ν _ hν rfl h1 hμ he h2 h3 (norm_nonneg _)

lemma unscale {c a b t : ℝ} (hc : 0 < c) :
    (2 * (a/c^2) + b/c^2 ≤ t) ↔ 2*a+b ≤ t*c^2 := by
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)]

lemma minimizing {c a b x y : ℝ} (h : 2*a+b ≤ 2*x+y) :
    2 * (a/c^2) + b/c^2 ≤ 2*(x/c^2)+y/c^2 := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h (sq_nonneg c)

end Conclude

end MinLocalization
end

noncomputable section
namespace HeliumExchange

open MeasureTheory Filter Set HydrogenGap MinLocalization
open scoped RealInnerProductSpace NNReal ENNReal Topology

section XLaplace

open ProbabilityTheory

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- It suffices to know real Laplace transforms in a neighbourhood of zero. -/
lemma map_equal {μ ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 ∈ interior (integrableExpSet (fun x : B => ‖x‖) μ))
    (hν : 0 ∈ interior (integrableExpSet (fun x : B => ‖x‖) ν))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), mgf (fun x : B => ‖x‖) μ t = mgf (fun x : B => ‖x‖) ν t) :
    μ.map (fun x => ‖x‖) = ν.map (fun x => ‖x‖) := by
  let X := fun x : B => ‖x‖
  let S := {z : ℂ | z.re ∈ interior (integrableExpSet X μ) ∩ interior (integrableExpSet X ν)}
  have hS : Convex ℝ S := (convex_integrableExpSet.interior.inter
    convex_integrableExpSet.interior).linear_preimage Complex.reLm
  have h₀ : (0 : ℂ) ∈ S := ⟨hμ,hν⟩
  have hf : AnalyticOnNhd ℂ (complexMGF X μ) S := fun _ hz => analyticAt_complexMGF hz.1
  have hg : AnalyticOnNhd ℂ (complexMGF X ν) S := fun _ hz => analyticAt_complexMGF hz.2
  have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF X μ x = complexMGF X ν x := by
    apply Eventually.frequently
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
    rw [complexMGF_ofReal,complexMGF_ofReal,ht]
  have h_c : ∃ᶠ (z : ℂ) in 𝓝[≠] 0, complexMGF X μ z = complexMGF X ν z := by
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n => xs n, ?_, fun n => hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hx_tendsto.1
    · simpa using hx_tendsto.2
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg hS.isPreconnected h₀ h_c
  apply Measure.ext_of_charFun
  funext w
  have hi : (w : ℂ) * Complex.I ∈ S := by simpa [S] using And.intro hμ hν
  have ht := heq hi
  simp only [charFun_apply]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [X,complexMGF] at ht
  simpa [RCLike.inner_apply,Complex.ofReal_mul,mul_comm,mul_left_comm,mul_assoc] using ht

lemma radial_volume (f : ℝ → ℝ) :
    (∫ y : B, f ‖y‖) = 4*Real.pi * ∫ u in Ioi 0, u^2 * f u := by
  rw [integral_fun_norm_addHaar (volume : Measure B) f]
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  norm_num
  ring

set_option maxHeartbeats 800000 in
lemma max_exp {a : ℝ} (ha : 0 < a) {x : B} (hx : x ≠ 0) :
    (∫ y : B, Real.exp (-a * ‖y‖) / max ‖x‖ ‖y‖) =
      ∫ y : B, Real.exp (-a * ‖y‖) / dist y x := by
  have hd := norm_pos_iff.mpr hx
  rw [newton ha hx, radial_volume (fun u => Real.exp (-a*u) / max ‖x‖ u)]
  have eq : (∫ u in Ioi (0:ℝ), u^2 * (Real.exp (-a*u) / max ‖x‖ u)) =
      (∫ u in Ioi (0:ℝ), u * min u ‖x‖ * Real.exp (-a*u)) / ‖x‖ := by
    rw [← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hp : 0 < u := hu
    dsimp only
    rcases le_total ‖x‖ u with h|h
    · rw [max_eq_right h,min_eq_right h]
      field_simp
    · rw [max_eq_left h,min_eq_left h]
      ring
  rw [eq,moment_shell ha hd]
  ring

end XLaplace

section XShell

open ProbabilityTheory

def tilt (d : B → ℝ) := volume.withDensity fun y => ENNReal.ofReal (Real.exp (-‖y‖)/d y)

structure Den (d : B → ℝ) : Prop where
  m : Measurable d
  n : ∀ y, 0 ≤ d y
  i : ∀ a : ℝ, 0 < a → Integrable fun y => Real.exp (-a*‖y‖)/d y

variable {d : B → ℝ}

lemma Den.finite (h : Den d) : IsFiniteMeasure (tilt d) := by
  apply isFiniteMeasure_withDensity_ofReal
  simpa using (h.i 1 one_pos).hasFiniteIntegral

lemma Den.eval (h : Den d) (f : ℝ → ℝ) :
    (∫ y, f ‖y‖ ∂tilt d) = ∫ y : B, (Real.exp (-‖y‖) * f ‖y‖)/d y := by
  have hm := (show Measurable (fun y => Real.exp (-‖y‖) / d y) from
    Measurable.div (by fun_prop) h.m).ennreal_ofReal
  rw [tilt, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal
      (div_nonneg (Real.exp_pos _).le (h.n y)),div_mul_eq_mul_div])

lemma Den.exp (h : Den d) (t : ℝ) :
    mgf (fun y : B => ‖y‖) (tilt d) t = ∫ y : B, Real.exp (-(1-t)*‖y‖) /d y := by
  rw [mgf, h.eval (fun r => Real.exp (t*r))]
  simp only [← Real.exp_add,show ∀ r, -r+t*r = -(1-t)*r from fun _ => by ring]

set_option maxHeartbeats 800000 in
lemma Den.interior (h : Den d) :
    0 ∈ interior (integrableExpSet (fun x : B => ‖x‖) (tilt d)) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)) ?_
  intro t ht
  have hm := (show Measurable (fun y => Real.exp (-‖y‖) / d y) from
    Measurable.div (by fun_prop) h.m).ennreal_ofReal
  change Integrable (fun x : B => Real.exp (t*‖x‖)) (tilt d)
  rw [tilt, integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (h.i (1-t) (sub_pos.mpr ht)).congr (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (h.n y)),
    smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]
  ring_nf

set_option maxHeartbeats 800000 in
/-- Newton's shell identity, with any measurable radial multiplier.
This also holds with totalized integrals. -/
lemma radial_newton {x : B} (hx : x ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y : B, f ‖y‖ / dist y x) = ∫ y : B, f ‖y‖ / max ‖x‖ ‖y‖ := by
  let d := fun y => dist y x
  let e := fun y : B => max ‖x‖ ‖y‖
  have hd : Den d := ⟨by unfold d; fun_prop,fun _ => dist_nonneg,fun _ ha => exp_over_dist ha x⟩
  have he : Den e := by
    refine ⟨by unfold e; fun_prop,fun y => le_max_of_le_right (norm_nonneg y),?_⟩
    intro a ha
    refine (exp_over_r ha).mono' (Measurable.aestronglyMeasurable (by unfold e; fun_prop)) ?_
    filter_upwards [not_zero] with y hy
    have hy' := norm_pos_iff.mpr hy
    have hle : ‖y‖ ≤ e y := le_max_right _ _
    simp only [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.exp_pos _).le
      ((norm_nonneg y).trans hle))]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hy' hle
  have := hd.finite
  have := he.finite
  let X := fun y : B => ‖y‖
  have eq : (tilt d).map X = (tilt e).map X := by
    apply map_equal hd.interior he.interior
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [hd.exp,he.exp]
    exact (max_exp (sub_pos.mpr ht) hx).symm
  let g := fun r => Real.exp r * f r
  have hg : Measurable g := by unfold g; fun_prop
  have hh := congrArg (fun μ => ∫ r, g r ∂μ) eq
  change (∫ r, g r ∂(tilt d).map X) = (∫ r, g r ∂(tilt e).map X) at hh
  rw [integral_map (by unfold X; fun_prop) hg.aestronglyMeasurable,
    integral_map (by unfold X; fun_prop) hg.aestronglyMeasurable,hd.eval g,he.eval g] at hh
  simpa only [g, ← mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] using hh

end XShell

section XProj

def RoundFn (f : B → ℝ) : Prop := ∃ u : ℝ → ℝ, Measurable u ∧ ∀ x, f x = u ‖x‖

def Angular (g : B → ℝ) : Prop :=
  ∀ h, MemLp h 2 → RoundFn h → dot h g = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Split off the radial subspace. The lift from the image measure is
isometric even though neither measure has been normalized. -/
lemma split_radial {f : B → ℝ} (hf : MemLp f 2) :
    ∃ r g : B → ℝ, RoundFn r ∧ Angular g ∧ MemLp r 2 ∧ MemLp g 2 ∧
      (∀ x, f x = r x + g x) ∧ dot f f = dot r r + dot g g := by
  let X : B → ℝ := fun x => ‖x‖
  have mp : MeasurePreserving X volume (volume.map X) := ⟨by unfold X; fun_prop,rfl⟩
  let A : Lp ℝ 2 (volume.map X) →ₗᵢ[ℝ] L := Lp.compMeasurePreservingₗᵢ ℝ _ mp
  let U := LinearMap.range A.toLinearMap
  have hc : IsClosed (U : Set L) := A.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace U := hc.completeSpace_coe
  let p := U.orthogonalProjectionOnto (asL f)
  have hp : p.val ∈ U := p.property
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp hp
  let r := (v : ℝ → ℝ) ∘ X
  have he : (p.val : B → ℝ) =ᵐ[volume] r := by
    rw [← hv]
    exact Lp.coeFn_compMeasurePreserving v mp
  have hr : MemLp r 2 := (Lp.memLp p.val).ae_eq he
  have hR : RoundFn r := ⟨v,(Lp.stronglyMeasurable v).measurable,fun _ => rfl⟩
  let g := fun y => f y - r y
  have hg : MemLp g 2 := hf.sub hr
  have hzero : Angular g := by
    intro h hh hH
    obtain ⟨u,hu,hu'⟩ := hH
    have mu : MemLp u 2 (volume.map X) := by
      rw [memLp_map_measure_iff hu.aestronglyMeasurable mp.measurable.aemeasurable]
      exact hh.ae_eq (Eventually.of_forall hu')
    have hm : asL h ∈ U := by
      refine LinearMap.mem_range.mpr ⟨mu.toLp u, Lp.ext ?_⟩
      have ha : (A (mu.toLp u) : B → ℝ) =ᵐ[volume] (mu.toLp u : ℝ → ℝ) ∘ X :=
        Lp.coeFn_compMeasurePreserving _ mp
      exact ha.trans (((mp.quasiMeasurePreserving.ae_eq_comp mu.coeFn_toLp).trans
        (Eventually.of_forall fun x => (hu' x).symm)).trans (asL_ae hh).symm)
    have hsub : asL f - U.starProjection (asL f) = asL g := by
      refine Lp.ext ((Lp.coeFn_sub (asL f) p.val).trans ?_)
      exact ((asL_ae hf).sub he).trans (asL_ae hg).symm
    have hz := (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal
      (K := U) (asL f)) _ hm
    rwa [hsub, asL_inner hh hg] at hz
  have hfg (x : B) : f x = r x + g x := by unfold g; ring
  refine ⟨r,g,hR,hzero,hr,hg,hfg,?_⟩
  have heq : f = fun x => g x + 1*r x := by funext x; rw [hfg,one_mul,add_comm]
  have hz := hzero r hr hR
  conv_lhs => rw [heq,dot_split hg hr, hz]
  ring

end XProj

section XSchur

abbrev Kernel := B → B → ℝ
abbrev dv : Measure (B × B) := volume.prod volume

def mulRoot (q : B → ℝ) (x : B) := Real.sqrt ‖x‖ * q x

def product (K : Kernel) (q f g : B → ℝ) (z : B × B) :=
  (mulRoot q z.1 * f z.1) * (mulRoot q z.2 * g z.2) * K z.1 z.2

def pairing (K : Kernel) (q f g : B → ℝ) := ∫ z, product K q f g z ∂dv

def major (K : Kernel) (q f : B → ℝ) (z : B × B) :=
  (f z.1)^2 * ‖z.1‖ * ((q z.2)^2 * K z.1 z.2)

structure Schur (K : Kernel) (q : B → ℝ) (m : ℝ) : Prop where
  qm : Measurable q
  km : Measurable (fun z : B × B => K z.1 z.2)
  symm : ∀ x y, K x y = K y x
  nonneg : ∀ᵐ z : B × B ∂dv, 0 ≤ K z.1 z.2
  row : ∀ x : B, x ≠ 0 → Integrable (fun y => (q y)^2 * K x y) ∧
    ‖x‖ * (∫ y, (q y)^2 * K x y) ≤ m

variable {K : Kernel} {q f g : B → ℝ} {m : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma Schur.major_bound (h : Schur K q m) (hf : MemLp f 2) :
    Integrable (major K q f) dv ∧ (∫ z, major K q f z ∂dv) ≤ m * dot f f := by
  have hm : AEStronglyMeasurable (major K q f) dv := by
    have hk := h.km
    have hq := h.qm
    unfold major dv
    exact ((hf.aestronglyMeasurable.comp_fst.pow 2).mul (by fun_prop)).mul
      (Measurable.aestronglyMeasurable ((hq.comp measurable_snd |>.pow_const 2).mul hk))
  have hpos : ∀ᵐ z ∂dv, 0 ≤ major K q f z := by
    filter_upwards [h.nonneg] with z hz
    unfold major
    positivity
  have hrow : ∀ᵐ x : B, Integrable (fun y => major K q f (x,y)) ∧
      (∫ y, major K q f (x,y)) ≤ m * (f x)^2 := by
    filter_upwards [not_zero] with x hx
    have hp := h.row x hx
    refine ⟨hp.1.const_mul ((f x)^2 * ‖x‖),?_⟩
    simp only [major,integral_const_mul]
    rw [mul_assoc,mul_comm m]
    exact mul_le_mul_of_nonneg_left hp.2 (sq_nonneg _)
  have hi : Integrable (major K q f) dv := by
    rw [integrable_prod_iff hm]
    refine ⟨hrow.mono fun _ h => h.1, (hf.integrable_sq.const_mul m).mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [hrow,Measure.ae_ae_of_ae_prod hpos] with x h1 h2
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h1.2
    filter_upwards [h2] with y hy
    exact Real.norm_of_nonneg hy
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,dot_sq,← integral_const_mul]
  exact integral_mono_ae hi.integral_prod_left (hf.integrable_sq.const_mul m)
    (hrow.mono fun _ h => h.2)

set_option maxHeartbeats 800000 in
lemma Schur.control (h : Schur K q m) (f g : B → ℝ) :
    ∀ᵐ z : B × B ∂dv, ‖product K q f g z‖ ≤
      (major K q f z + major K q g z.swap)/2 := by
  filter_upwards [h.nonneg] with z hz
  obtain ⟨x,y⟩ := z
  change 0 ≤ K x y at hz
  simp only [product,major,Prod.fst_swap,Prod.snd_swap,h.symm y x,mulRoot,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg hz,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs := mul_nonneg (sq_nonneg (Real.sqrt ‖x‖ * |f x| * |q y| -
      Real.sqrt ‖y‖ * |g y| * |q x|)) hz
  rw [sub_sq] at hs
  simp only [mul_pow,sq_abs,Real.sq_sqrt (norm_nonneg _)] at hs
  linarith only [hs]

lemma Schur.integrable (h : Schur K q m) (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (product K q f g) dv := by
  have hm : Measurable (mulRoot q) := by have := h.qm;unfold mulRoot;fun_prop
  refine (((h.major_bound hf).1.add (h.major_bound hg).1.swap).div_const 2).mono'
    ?_ (h.control f g)
  exact (((hm.aestronglyMeasurable.mul hf.aestronglyMeasurable).comp_fst).mul
    (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable).comp_snd).mul h.km.aestronglyMeasurable

lemma Schur.bound (h : Schur K q m) (hf : MemLp f 2) :
    pairing K q f f ≤ m * dot f f := by
  obtain ⟨hi,he⟩ := h.major_bound hf
  refine le_trans (integral_mono_ae (h.integrable hf hf) ((hi.add hi.swap).div_const 2)
    ((h.control f f).mono fun z hz => (le_abs_self _).trans hz)) ?_
  change (∫ z, (major K q f z + major K q f z.swap) / 2 ∂dv) ≤ _
  have hs : Integrable (fun z => major K q f z.swap) dv := hi.swap
  rw [integral_div,integral_add hi hs,integral_prod_swap]
  linarith

end XSchur

section XSplit

def coul : Kernel := fun x y => (dist x y)⁻¹
def shellK : Kernel := fun x y => (max ‖x‖ ‖y‖)⁻¹
def low : Kernel := fun x y => (‖x‖+‖y‖)⁻¹
def rest : Kernel := fun x y => coul x y - low x y

variable {q f g : B → ℝ} {K : Kernel} {m : ℝ}

lemma RoundFn.meas (hr : RoundFn f) : Measurable f := by
  obtain ⟨u,hu,he⟩ := hr
  rw [show f = u ∘ (fun x => ‖x‖) from funext he]
  exact hu.comp (by fun_prop)

lemma RoundFn.mulRoot (h : RoundFn q) : RoundFn (mulRoot q) := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨fun t => Real.sqrt t * v t, by fun_prop, fun x => by rw [HeliumExchange.mulRoot,e]⟩

lemma RoundFn.mul (hf : RoundFn f) (hg : RoundFn g) : RoundFn (fun x => f x * g x) := by
  obtain ⟨u,hu,e⟩ := hf
  obtain ⟨v,hv,h⟩ := hg
  exact ⟨fun t => u t * v t, by fun_prop, fun x => by simp only [e,h]⟩

lemma Schur.symmetry (h : Schur K q m) (f g : B → ℝ) : pairing K q f g = pairing K q g f := by
  unfold pairing
  rw [← integral_prod_swap (product K q f g)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [product,Prod.fst_swap,Prod.snd_swap,h.symm z.2 z.1]
  ring

lemma pairing_iterate (h : Integrable (product K q f g) dv) :
    pairing K q f g =
      ∫ x, (mulRoot q x * f x) * ∫ y, (mulRoot q y * g y) * K x y := by
  rw [pairing,integral_prod _ h]
  exact integral_congr_ae (Eventually.of_forall fun _ => by
    simp only [product, mul_assoc, integral_const_mul])

lemma radial_pair (hq : RoundFn q) (hg : RoundFn g)
    (hc : Integrable (product coul q f g) dv) (hs : Integrable (product shellK q f g) dv) :
    pairing coul q f g = pairing shellK q f g := by
  obtain ⟨u,hu,he⟩ := hq.mulRoot.mul hg
  rw [pairing_iterate hc, pairing_iterate hs]
  apply integral_congr_ae
  filter_upwards [not_zero] with x hx
  simp only [coul, shellK, he, dist_comm x,← div_eq_mul_inv,radial_newton hx hu]

set_option maxHeartbeats 800000 in
/-- Both radial comparison kernels annihilate the angular part. -/
lemma angular_inner (hq : RoundFn q) (hp : MemLp (mulRoot q) 2) (hg : Angular g)
    (x : B) (hx : x ≠ 0) {v : ℝ → ℝ} (hv : Measurable v)
    (hb : ∀ s : ℝ, 0 ≤ s → ‖x‖ ≤ v s) :
    (∫ y, (mulRoot q y * g y) * (v ‖y‖)⁻¹) = 0 := by
  let k := fun y : B => (v ‖y‖)⁻¹
  have hr : RoundFn k := ⟨fun t => (v t)⁻¹,by fun_prop,fun _ => rfl⟩
  have hm : MemLp (fun y => mulRoot q y * k y) 2 := by
    apply (hp.const_mul ‖x‖⁻¹).mono (hq.mulRoot.mul hr).meas.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    have hv := hb _ (norm_nonneg y)
    have hx := norm_pos_iff.mpr hx
    simp only [k,norm_mul,norm_inv, Real.norm_of_nonneg (norm_nonneg x),
      Real.norm_of_nonneg (hx.le.trans hv),mul_comm ‖(mulRoot q) y‖]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hx hv) (norm_nonneg _)
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans
    (hg _ hm (hq.mulRoot.mul hr))
  dsimp only [k]
  ring

set_option maxHeartbeats 800000 in
lemma angular_pair (hq : RoundFn q) (hp : MemLp (mulRoot q) 2) (hg : Angular g)
    (hi : Integrable (product K q f g) dv) (hk : K = shellK ∨ K = low) :
    pairing K q f g = 0 := by
  rw [pairing_iterate hi]
  apply integral_eq_zero_of_ae
  filter_upwards [not_zero] with x hx
  rcases hk with rfl|rfl
  · rw [show (∫ y, mulRoot q y*g y * shellK x y) = 0 from
      angular_inner hq hp hg x hx (v := fun r => max ‖x‖ r) (by fun_prop)
        (fun _ _ => le_max_left _ _),mul_zero]
    rfl
  · rw [show (∫ y, mulRoot q y*g y * low x y) = 0 from
      angular_inner hq hp hg x hx (v := fun r => ‖x‖+r) (by fun_prop)
        (fun _ hr => le_add_of_nonneg_right hr),mul_zero]
    rfl

end XSplit

section XTangent

set_option maxHeartbeats 800000 in
lemma exp_tangent (x : ℝ) (n : ℕ) (h : x ≤ (n : ℝ)+1) :
    ((4/11:ℝ)^n)*((n : ℝ)+1-x) ≤ Real.exp (-x) := by
  have ht : (4/11:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith only [Real.exp_one_lt_d9]
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/11) ht n
  rw [← Real.exp_nat_mul] at hu
  have he : (n : ℝ)+1-x ≤ Real.exp ((n : ℝ)-x) := by
    linarith only [Real.add_one_le_exp ((n : ℝ)-x)]
  apply le_trans (mul_le_mul hu he (sub_nonneg.mpr h) (Real.exp_pos _).le)
  rw [← Real.exp_add]
  ring_nf
  exact le_rfl

def poly (n : ℕ) (x : ℝ) :=
  5*((4/11:ℝ)^n)*(x+2)*(x+3)*(n+1-x) + 4*x-18

set_option maxHeartbeats 800000 in
lemma poly_chord (n : ℕ) (hn : n ≤ 4) (l x u : ℝ)
    (hl : 0 ≤ l) (h1 : l ≤ x) (h2 : x ≤ u) (h3 : l < u)
    (ha : 0 ≤ poly n l) (hb : 0 ≤ poly n u) : 0 ≤ poly n x := by
  have ht : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have e : (u-l)*poly n x =
      (u-x)*poly n l + (x-l)*poly n u +
        5*(4/11:ℝ)^n*(u-l)*(x-l)*(u-x)*(l+x+u+4-n) := by unfold poly;ring
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h3)
  rw [e]
  have h4 : 0 ≤ l+x+u+4-n := by linarith
  have ha' := sub_nonneg.mpr h1
  have hb' := sub_nonneg.mpr h2
  have hu := sub_nonneg.mpr h3.le
  positivity

set_option maxHeartbeats 800000 in
lemma primitive_bound (x : ℝ) (hx : 0 ≤ x) :
    1 - (1+x/2) * Real.exp (-x) - x/(x+3) ≤ 2/5 := by
  have hk : 0 < x+3 := by positivity
  by_cases hh : 9/2 ≤ x
  · have hp : 3/5 ≤ x/(x+3) := (le_div_iff₀ hk).mpr (by linarith)
    linarith only [hp, show 0 ≤ (1+x/2)*Real.exp (-x) by positivity]
  have hex : ∃ n : ℕ, x ≤ (n:ℝ)+1 ∧ 0 ≤ poly n x := by
    by_cases h1 : x ≤ 3/2
    · exact ⟨1,by norm_num;linarith,poly_chord 1 (by decide) 0 _ (3/2) le_rfl hx h1
        (by norm_num) (by norm_num [poly]) (by norm_num [poly])⟩
    by_cases h2 : x ≤ 5/2
    · exact ⟨2,by norm_num;linarith,poly_chord 2 (by decide) (3/2) _ (5/2) (by norm_num)
        (by linarith) h2 (by norm_num) (by norm_num [poly]) (by norm_num [poly])⟩
    by_cases h3 : x ≤ 7/2
    · exact ⟨3,by norm_num;linarith,poly_chord 3 (by decide) (5/2) _ (7/2) (by norm_num)
        (by linarith) h3 (by norm_num) (by norm_num [poly]) (by norm_num [poly])⟩
    exact ⟨4,by norm_num;linarith,poly_chord 4 (by decide) (7/2) _ (9/2) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [poly]) (by norm_num [poly])⟩
  obtain ⟨n,he,hp⟩ := hex
  have h := mul_le_mul_of_nonneg_left (exp_tangent x n he)
    (by positivity : 0 ≤ (x+2)*(x+3))
  unfold poly at hp
  field_simp
  linarith only [hp,h]

end XTangent

section XNumbers

def decay : ℚ := 61/100

def insertTerm (u : Term) : Profile → Profile
  | [] => [u]
  | v::T => if u.s = v.s then ⟨u.s,u.a+v.a,u.b+v.b⟩::T else v::insertTerm u T

def compress : Profile → Profile
  | [] => []
  | u::T => insertTerm u (compress T)

structure Trial where
  data : TrialData
  p : ℚ
  m : ℚ
  k : ℚ

def chosen (Z : ℕ) : Trial :=
  let t := (1:ℚ)/Z
  if Z = 2 then
    ⟨[⟨7/10,1⟩,⟨83/80,1153/2000⟩,⟨137/80,4443/10000⟩,⟨319/80,-8/625⟩],9/25,-7/100,7/25⟩
  else
    ⟨[⟨1-t*(59/100-t/10),1⟩,⟨39/25-t/5,t*(53/50+t/4)⟩],2/5,-9/100,3/4-9*t/10⟩

def radius (Z : ℕ) : ℚ := if Z = 2 then 1/1000 else 1/50

def gap (v : Summary) := -1/8-3/8*(1-v.C^2/v.N)-v.lam

def nearTest (v : Summary) (b : ℚ) : Prop :=
  let r := compress v.R
  0 < v.N ∧ 0 < gap v ∧ 4 * pairVal r r ≤ b^2 * v.N * gap v ^ 2

instance (v : Summary) (b : ℚ) : Decidable (nearTest v b) := by
  unfold nearTest;dsimp only;infer_instance

def nearAt (Z : ℕ) := nearTest (values (chosen Z).data (1/Z) 0) (radius Z)
instance (Z : ℕ) : Decidable (nearAt Z) := by unfold nearAt;infer_instance

def mom (n : ℕ) (u : ℚ) := (n.factorial : ℚ)/u^(n+1)

/-- Integrate over the triangle r<s by replacing s with r+d. -/
def tri (i j : ℕ) (u v : ℚ) : ℚ :=
  ((List.range (j+1)).map fun k => j.choose k * mom (i+k) (u+v) * mom (j-k) v).sum

def squarePart (p m u v : ℚ) : ℚ :=
  tri 3 1 u v - 4*p*tri 3 2 u v - 2*m*(tri 4 2 u v + tri 3 3 u v) +
    4*p^2*tri 3 3 u v + 4*p*m*(tri 4 3 u v + tri 3 4 u v) +
    m^2 * (tri 5 3 u v + 2*tri 4 4 u v + tri 3 5 u v)

def expandSq (X : TrialData) :=
  X.flatMap fun x => X.map fun y => (⟨x.s+y.s,x.d*y.d⟩ : Primitive)

def quad (Y : TrialData) (f : ℚ → ℚ) : ℚ :=
  (Y.map fun u => u.d*f u.s).sum

def sumSq (Y : TrialData) (p m : ℚ) : ℚ :=
  quad Y (fun u => quad Y (fun v => squarePart p m u v))

def absMass (Y : TrialData) : ℚ :=
  (Y.map fun u => |u.d| * mom 2 u.s).sum

def second (p m u : ℚ) :=
  p^2*mom 3 u + 2*p*m*mom 4 u + m^2*mom 5 u

def size (X : TrialData) : ℚ := pairVal (X.map plain) (X.map plain)

def checkHS (T : Trial) : Prop :=
  32 * sumSq (expandSq T.data) T.p T.m ≤ (19/100)^2 * size T.data^2

def linearTests (T : Trial) : Prop :=
  let Y := expandSq T.data
  let N := size T.data
  4 * quad Y (second T.p T.m) ≤ N/10 ∧
  (2/5)*(4 * absMass Y) ≤ (81/200)*N ∧
  1 - 8*decay*T.k * quad T.data (fun s => mom 2 (decay+s)) +
    4*T.k^2 * quad Y (mom 3) ≤ 1/6 ∧ T.k^2*N ≤ 2/3

instance (T : Trial) : Decidable (checkHS T) := by unfold checkHS;infer_instance

instance (T : Trial) : Decidable (linearTests T) := by
  unfold linearTests;dsimp only;infer_instance

end XNumbers

section XRN

set_option maxHeartbeats 12000000 in
lemma near_2 : nearAt 2 := by decide +kernel

end XRN

section XRH

set_option maxHeartbeats 12000000 in
lemma hs_2 : checkHS (chosen 2) := by decide +kernel

end XRH

section XCheck

def goodAt (z : ℕ) : Prop :=
  (∀ a ∈ (chosen z).data, 0 < a.s) ∧ nearAt z ∧ checkHS (chosen z) ∧ linearTests (chosen z)

instance (z : ℕ) : Decidable (goodAt z) := by unfold goodAt;infer_instance

set_option maxHeartbeats 15000000 in
lemma check_small (z : ℕ) (hl : 3 ≤ z) (hu : z ≤ 10) : goodAt z := by
  interval_cases z <;> decide +kernel

set_option maxHeartbeats 20000000 in
lemma check_medium (z : ℕ) (hl : 11 ≤ z) (hu : z ≤ 22) : goodAt z := by
  interval_cases z <;> decide +kernel

set_option maxHeartbeats 20000000 in
lemma check_large (z : ℕ) (hl : 23 ≤ z) (hu : z ≤ 34) : goodAt z := by
  interval_cases z <;> decide +kernel

lemma good_all (z : ℕ) (hl : 2 ≤ z) (hu : z ≤ 34) : goodAt z := by
  by_cases he : z = 2
  · subst z
    exact ⟨by decide +kernel, near_2, hs_2, by decide +kernel⟩
  by_cases hm : z ≤ 10
  · exact check_small z (by omega) hm
  by_cases hm' : z ≤ 22
  · exact check_medium z (by omega) hm'
  exact check_large z (by omega) hu

end XCheck

section XBlock

variable {K : Kernel} {q f g v : B → ℝ} {m : ℝ}

lemma Schur.linear (h : Schur K q m) (hf : MemLp f 2) (hg : MemLp g 2) (hv : MemLp v 2) :
    pairing K q (f+g) v = pairing K q f v + pairing K q g v := by
  unfold pairing
  rw [← integral_add (h.integrable hf hv) (h.integrable hg hv)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [product,Pi.add_apply]
  ring

structure SplitBound (q : B → ℝ) : Prop where
  radial : RoundFn q
  root : MemLp (mulRoot q) 2
  c : Schur coul q 1
  s : Schur shellK q 1
  r : Schur rest q (81/200)

lemma SplitBound.cross (h : SplitBound q) (hf : MemLp f 2) (hg : MemLp g 2)
    (hr : RoundFn f) (ha : Angular g) : pairing coul q f g = 0 := by
  rw [h.c.symmetry,radial_pair h.radial hr (h.c.integrable hg hf) (h.s.integrable hg hf),
    h.s.symmetry]
  exact angular_pair h.radial h.root ha (h.s.integrable hf hg) (.inl rfl)

set_option maxHeartbeats 800000 in
lemma SplitBound.angular (h : SplitBound q) (hg : MemLp g 2) (ha : Angular g) :
    pairing coul q g g ≤ 81/200 * dot g g := by
  have hc := h.c.integrable hg hg
  have hr := h.r.integrable hg hg
  have he : product low q g g = product coul q g g - product rest q g g := by
    funext z
    simp only [product,rest,Pi.sub_apply]
    ring
  have hl : Integrable (product low q g g) dv := he ▸ hc.sub hr
  have hu := angular_pair h.radial h.root ha hl (.inr rfl)
  simp only [pairing, he, Pi.sub_apply,integral_sub hc hr] at hu
  exact le_trans (le_of_eq (sub_eq_zero.mp hu)) (h.r.bound hg)

lemma SplitBound.split (h : SplitBound q) (hf : MemLp f 2) (hg : MemLp g 2)
    (hr : RoundFn f) (ha : Angular g) :
    pairing coul q (f+g) (f+g) ≤ pairing shellK q f f + 81/200 * dot g g := by
  rw [h.c.linear hf hg (hf.add hg),h.c.symmetry f (f+g),h.c.symmetry g (f+g),
    h.c.linear hf hg hf,h.c.linear hf hg hg,h.c.symmetry g f,h.cross hf hg hr ha,
    radial_pair h.radial hr (h.c.integrable hf hf) (h.s.integrable hf hf),
    zero_add,add_zero]
  exact add_le_add le_rfl (h.angular hg ha)

end XBlock

section XRow

set_option maxHeartbeats 800000 in
lemma full_moment {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun y : B => ‖y‖^k * Real.exp (-a*‖y‖)) ∧
    (∫ y : B, ‖y‖^k * Real.exp (-a*‖y‖)) =
      4*Real.pi * (((2+k).factorial : ℝ)/a^(2+k+1)) := by
  constructor
  · have h1 := (radial_regular (half_pos ha) k).1
    have h2 := (radial_regular (half_pos ha) 0).1
    refine (h1.integrable_mul h2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.mul_def,radial,pow_zero,one_mul,mul_assoc,← Real.exp_add]
    ring_nf
  · rw [radial_volume (fun r => r^k * Real.exp (-a*r))]
    simp_rw [← mul_assoc,← pow_add]
    rw [moment_value ha]

lemma gamma_mass {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : B => Real.exp (-a * ‖y‖)) ∧
    (∫ y : B, Real.exp (-a*‖y‖)) = 8*Real.pi/a^3 := by
  have ht := full_moment ha 0
  norm_num [Nat.factorial] at ht ⊢
  exact ⟨ht.1,ht.2.trans (by ring)⟩

lemma gamma_first {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : B => ‖y‖ * Real.exp (-a * ‖y‖)) ∧
    (∫ y : B, ‖y‖ * Real.exp (-a*‖y‖)) = (3/a)*(8*Real.pi/a^3) := by
  have ht := full_moment ha 1
  norm_num [Nat.factorial] at ht ⊢
  exact ⟨ht.1,ht.2.trans (by ring)⟩

set_option maxHeartbeats 800000 in
lemma gamma_low {a : ℝ} (ha : 0 < a) {x : B} (hx : x ≠ 0) :
    Integrable (fun y : B => Real.exp (-a * ‖y‖) * low x y) ∧
    (8*Real.pi/a^3) / (‖x‖+3/a) ≤ ∫ y : B, Real.exp (-a*‖y‖) * low x y := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨hi,he⟩ := gamma_mass ha
  obtain ⟨hj,hf⟩ := gamma_first ha
  have hn : Integrable (fun y : B => Real.exp (-a * ‖y‖) * low x y) := by
    refine (hi.mul_const ‖x‖⁻¹).mono' (Measurable.aestronglyMeasurable (by unfold low;fun_prop))
      (Eventually.of_forall fun y => ?_)
    simp only [low,Real.norm_eq_abs,abs_of_pos (by positivity :
      0 < Real.exp (-a * ‖y‖) * (‖x‖+‖y‖)⁻¹)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hp (le_add_of_nonneg_right (norm_nonneg _)))
      (Real.exp_pos _).le
  refine ⟨hn,?_⟩
  let b := ‖x‖+3/a
  have hb : 0 < b := by unfold b; positivity
  have hu := ((hi.const_mul (‖x‖+2*(3/a))).sub hj).div_const (b^2)
  have h := integral_mono hu hn (fun y => by
    simp only [Pi.sub_apply,low]
    rw [div_le_iff₀ (by positivity : 0 < b^2), mul_right_comm _ _ (b^2),← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < ‖x‖+‖y‖)]
    unfold b
    linarith only [mul_nonneg (sq_nonneg (‖y‖-3/a)) (Real.exp_pos (-a*‖y‖)).le])
  refine le_trans (le_of_eq ?_) h
  simp only [Pi.sub_apply,integral_div,integral_sub (hi.const_mul _) hj,integral_const_mul,he,hf]
  change _ / b = _
  field_simp
  unfold b
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma gamma_row {a : ℝ} (ha : 0 < a) {x : B} (hx : x ≠ 0) :
    Integrable (fun y : B => Real.exp (-a * ‖y‖) * rest x y) ∧
    ‖x‖ * (∫ y : B, Real.exp (-a*‖y‖) * rest x y) ≤ (2/5)*(8*Real.pi/a^3) := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨hi,he⟩ := gamma_low ha hx
  have hj := exp_over_dist ha x
  have eq (y : B) : Real.exp (-a*‖y‖)*rest x y =
      Real.exp (-a*‖y‖)/dist y x - Real.exp (-a*‖y‖)*low x y := by
    rw [rest,coul,mul_sub,dist_comm,div_eq_mul_inv]
  simp_rw [eq]
  refine ⟨hj.sub hi,?_⟩
  rw [integral_sub hj hi,newton ha hx]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) hp.le) ?_
  have h := mul_le_mul_of_nonneg_right (primitive_bound (a*‖x‖) (by positivity))
    (show 0 ≤ 8*Real.pi/a^3 by positivity)
  refine le_trans (le_of_eq ?_) h
  rw [neg_mul]
  field_simp
  ring

end XRow

section XMix

def damp (c : ℝ) (s : ℚ) (x : B) :=
  amp c ^ 2 * Real.exp (-((s : ℝ)*c)*‖x‖)

def mix (c : ℝ) (Y : TrialData) (x : B) :=
  (Y.map fun u => (u.d:ℝ)*damp c u.s x).sum

lemma mix_cons (c : ℝ) (u : Primitive) (Y : TrialData) (x : B) :
    mix c (u::Y) x = u.d * damp c u.s x + mix c Y x := by
  simp only [mix,List.map_cons,List.sum_cons]

lemma mix_append (c : ℝ) (Y Z : TrialData) (x : B) :
    mix c (Y++Z) x = mix c Y x + mix c Z x := by
  simp only [mix,List.map_append,List.sum_append]

lemma ready_expand {X : TrialData} (h : Ready X) : Ready (expandSq X) := by
  intro u hu
  obtain ⟨x,hx,hxy⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxy
  exact add_pos (show 0 < x.s from ‹Ready X› x hx) (‹Ready X› y hy)

set_option maxHeartbeats 800000 in
lemma mix_row (c : ℝ) (u : Primitive) (Y : TrialData) (x : B) :
    mix c (Y.map fun v => ⟨u.s+v.s,u.d*v.d⟩) x = one c u x * orbitalSum c Y x := by
  induction Y with
  | nil => simp [mix,orbital_nil]
  | cons v Y ih =>
    simp only [List.map_cons,mix_cons,ih,orbital_cons,one,plain_eq,damp]
    rw [Rat.cast_mul,Rat.cast_add,
      show -(((u.s:ℝ)+(v.s:ℝ))*c)*‖x‖ = -(u.s:ℝ)*c*‖x‖ + -(v.s:ℝ)*c*‖x‖ by ring,
      Real.exp_add]
    ring

lemma mix_product (c : ℝ) (X Y : TrialData) (x : B) :
    mix c (X.flatMap fun u => Y.map fun v => ⟨u.s+v.s,u.d*v.d⟩) x =
      orbitalSum c X x * orbitalSum c Y x := by
  induction X with
  | nil => simp [mix,orbital_nil]
  | cons u X ih =>
    simp only [List.flatMap_cons,mix_append,mix_row,ih,orbital_cons,add_mul]

lemma mix_square (c : ℝ) (X : TrialData) (x : B) :
    mix c (expandSq X) x = (orbitalSum c X x)^2 := by
  rw [expandSq,mix_product,sq]

lemma round_trial (c : ℝ) (X : TrialData) : RoundFn (orbitalSum c X) := by
  induction X with
  | nil => exact ⟨fun _ => 0,measurable_const, fun _ => by rw [orbital_nil]⟩
  | cons u X ih =>
    obtain ⟨v,hv,e⟩ := ih
    refine ⟨fun r => amp c*u.d*Real.exp (-(u.s:ℝ)*c*r) + v r,by fun_prop,?_⟩
    intro x
    simp only [orbital_cons,one,plain_eq,e]

set_option maxHeartbeats 800000 in
lemma damp_moment {c : ℝ} (hc : 0 < c) {s : ℚ} (hs : 0 < s) (k : ℕ) :
    Integrable (fun x => damp c s x * (c*‖x‖)^k) ∧
    (∫ x, damp c s x * (c*‖x‖)^k) = 4*(mom (2+k) s:ℝ) := by
  have hp : 0 < (s:ℝ)*c := by positivity
  obtain ⟨hi,he⟩ := full_moment hp k
  have h (x : B) : damp c s x * (c*‖x‖)^k =
      (amp c^2*c^k) * (‖x‖^k * Real.exp (-((s:ℝ)*c)*‖x‖)) := by
    unfold damp
    rw [mul_pow]
    ring
  simp_rw [h]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,amp,Real.sq_sqrt (by positivity)]
  unfold mom
  push_cast
  rw [mul_pow, pow_add c,pow_add c]
  field_simp

lemma quad_cons (u : Primitive) (Y : TrialData) (J : ℚ → ℚ) :
    quad (u::Y) J = u.d * J u.s + quad Y J := by
  simp only [quad,List.map_cons,List.sum_cons]

set_option maxHeartbeats 800000 in
lemma mix_lin {c : ℝ} (J : ℚ → ℚ) (f : B → ℝ)
    (h : ∀ s : ℚ, 0 < s → Integrable (fun x => damp c s x * f x) ∧
      (∫ x, damp c s x * f x) = 4*(J s:ℝ)) {Y : TrialData} (hy : Ready Y) :
    Integrable (fun x => mix c Y x * f x) ∧ (∫ x, mix c Y x * f x) = 4*(quad Y J:ℝ) := by
  induction Y with
  | nil => simp [mix,quad]
  | cons u Y ih =>
    obtain ⟨hu,hr⟩ := ready_cons hy
    obtain ⟨hi,he⟩ := h u.s hu
    obtain ⟨hj,hf⟩ := ih hr
    simp only [mix_cons,add_mul,mul_assoc,quad_cons]
    refine ⟨(hi.const_mul _).add hj,?_⟩
    rw [integral_add (hi.const_mul _) hj,integral_const_mul,he,hf]
    push_cast
    ring

lemma mix_moment {c : ℝ} (hc : 0 < c) (k : ℕ) {Y : TrialData} (hy : Ready Y) :
    Integrable (fun x => mix c Y x * (c*‖x‖)^k) ∧
    (∫ x, mix c Y x * (c*‖x‖)^k) = 4*(quad Y (mom (2+k)):ℝ) :=
  mix_lin (mom (2+k)) _ (fun _ hs => damp_moment hc hs k) hy

end XMix

section XAverage

lemma rest_pos {x y : B} (h : x ≠ y) : 0 ≤ rest x y := by
  have he := dist_pos.mpr h
  have hle : dist x y ≤ ‖x‖+‖y‖ := by rw [dist_eq_norm];exact norm_sub_le _ _
  exact sub_nonneg.mpr (inv_anti₀ he hle)

lemma rest_ae : ∀ᵐ z : B × B ∂dv, 0 ≤ rest z.1 z.2 := by
  have hd : ∀ᵐ z : B × B ∂dv, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall fun x => by rw [ae_iff];simp
  exact hd.mono fun _ h => rest_pos h

set_option maxHeartbeats 800000 in
lemma damp_row {c : ℝ} (hc : 0 < c) {s : ℚ} (hs : 0 < s) {x : B} (hx : x ≠ 0) :
    Integrable (fun y => damp c s y * rest x y) ∧
    0 ≤ ‖x‖ * (∫ y, damp c s y * rest x y) ∧
    ‖x‖ * (∫ y, damp c s y * rest x y) ≤ 2/5 * (4*(mom 2 s : ℝ)) := by
  have hp : 0 < (s:ℝ)*c := by positivity
  obtain ⟨hi,he⟩ := gamma_row hp hx
  refine ⟨?_,?_,?_⟩
  · simp only [damp,mul_assoc]
    exact hi.const_mul _
  · apply mul_nonneg (norm_nonneg _)
    apply integral_nonneg_of_ae
    have h : ∀ᵐ y : B, y ≠ x := by rw [ae_iff];simp
    filter_upwards [h] with y hy
    exact mul_nonneg (by unfold damp;positivity) (rest_pos hy.symm)
  · simp only [damp,mul_assoc,integral_const_mul]
    rw [mul_left_comm]
    refine le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg (amp c))) (le_of_eq ?_)
    rw [amp,Real.sq_sqrt (by positivity),mom]
    norm_num [Nat.factorial]
    field_simp
    norm_num

set_option maxHeartbeats 800000 in
lemma mix_row_bound {c : ℝ} (hc : 0 < c) {Y : TrialData} (hy : Ready Y)
    {x : B} (hx : x ≠ 0) :
    Integrable (fun y => mix c Y y * rest x y) ∧
    ‖x‖ * (∫ y, mix c Y y * rest x y) ≤ 2/5 * (4*(absMass Y : ℝ)) := by
  induction Y with
  | nil => simp [mix,absMass]
  | cons u Y ih =>
    obtain ⟨hu,hy⟩ := ready_cons hy
    obtain ⟨hi,hp,he⟩ := damp_row hc hu hx
    obtain ⟨hj,hj'⟩ := ih hy
    simp only [mix_cons,add_mul,mul_assoc]
    refine ⟨(hi.const_mul _).add hj,?_⟩
    rw [integral_add (hi.const_mul _) hj,integral_const_mul,mul_add,mul_left_comm]
    have hm := mul_le_mul (le_abs_self (u.d:ℝ)) he hp (abs_nonneg _)
    have ea : absMass (u::Y) = |u.d| * mom 2 u.s + absMass Y := by
      simp only [absMass,List.map_cons,List.sum_cons]
    rw [ea]
    push_cast
    linarith only [hm,hj']

set_option maxHeartbeats 800000 in
lemma average_bounds {q : B → ℝ} (hq : RoundFn q) (h2 : MemLp q 2) (hn : dot q q = 1)
    (hi : ∀ x, x ≠ 0 → Integrable (fun y => (q y)^2 / dist y x)) :
    Schur coul q 1 ∧ Schur shellK q 1 := by
  have hm := hq.meas
  have hs (x : B) (hx : x ≠ 0) : Integrable (fun y => (q y)^2 * shellK x y) ∧
      ‖x‖ * (∫ y, (q y)^2 * shellK x y) ≤ 1 := by
    have hp := norm_pos_iff.mpr hx
    have hd : ∀ y, (q y)^2 * shellK x y ≤ (q y)^2 * ‖x‖⁻¹ :=
      fun y => mul_le_mul_of_nonneg_left (inv_anti₀ hp (le_max_left _ _)) (sq_nonneg _)
    have h := h2.integrable_sq.mul_const ‖x‖⁻¹
    have he : Integrable (fun y => (q y)^2 * shellK x y) := by
      refine h.mono' (Measurable.aestronglyMeasurable (by unfold shellK;fun_prop)) ?_
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (by unfold shellK;positivity : 0 ≤ (q y)^2 * shellK x y)]
      exact hd y
    refine ⟨he,le_trans (mul_le_mul_of_nonneg_left (integral_mono he h hd) hp.le) ?_⟩
    rw [integral_mul_const,← dot_sq,hn,one_mul,mul_inv_cancel₀ hp.ne']
  refine ⟨⟨hm,by unfold coul;fun_prop,fun x y => by rw [coul,coul,dist_comm],
    Eventually.of_forall fun _ => inv_nonneg.mpr dist_nonneg,?_⟩,
    ⟨hm,by unfold shellK;fun_prop,fun x y => by rw [shellK,shellK,max_comm],
    Eventually.of_forall fun _ => inv_nonneg.mpr (le_max_of_le_left (norm_nonneg _)),hs⟩⟩
  intro x hx
  have ht := (hs x hx).2
  simp only [coul,dist_comm x,← div_eq_mul_inv]
  refine ⟨hi x hx,?_⟩
  obtain ⟨v,hv,he⟩ := hq
  simp only [shellK,he,← div_eq_mul_inv] at ht ⊢
  rw [radial_newton hx (f := fun r => (v r)^2) (by fun_prop)]
  exact ht

end XAverage

section XTrial

structure Placed (c : ℝ) (T : Trial) (q : B → ℝ) (w : ℝ) : Prop where
  hc : 0 < c
  ready : Ready T.data
  norm : w^2 * (size T.data : ℝ) = 1
  eq : ∀ x, q x = w * orbitalSum c T.data x

namespace Placed
variable {c w : ℝ} {T : Trial} {q : B → ℝ}

lemma sq_eq (h : Placed c T q w) (x : B) :
    (q x)^2 = w^2 * mix c (expandSq T.data) x := by
  rw [h.eq,mul_pow,mix_square]

lemma clean (h : Placed c T q w) : RoundFn q := by
  obtain ⟨v,hv,e⟩ := round_trial c T.data
  exact ⟨fun r => w*v r,by fun_prop,fun x => by rw [h.eq,e]⟩

lemma mem (h : Placed c T q w) : MemLp q 2 := by
  rw [show q = fun x => w*orbitalSum c T.data x from funext h.eq]
  exact (value_mem h.hc (good_plain h.ready)).const_mul w

lemma mass_one (h : Placed c T q w) : dot q q = 1 := by
  rw [dot_sq]
  simp_rw [h.eq,mul_pow]
  rw [integral_const_mul,← dot_sq,orbitalSum,pair_eq h.hc (good_plain h.ready) (good_plain h.ready)]
  exact h.norm

lemma root_mem (h : Placed c T q w) : MemLp (mulRoot q) 2 := by
  have hi := (mix_moment h.hc 1 (ready_expand h.ready)).1
  rw [memLp_two_iff_integrable_sq h.clean.mulRoot.meas.aestronglyMeasurable]
  refine (hi.const_mul (w^2/c)).congr (Eventually.of_forall fun y => ?_)
  have hc := h.hc
  simp only [mulRoot,mul_pow,Real.sq_sqrt (norm_nonneg _),h.sq_eq,pow_one]
  field_simp

lemma avg (h : Placed c T q w) : Schur coul q 1 ∧ Schur shellK q 1 := by
  apply average_bounds h.clean h.mem h.mass_one
  intro x hx
  have hi := (screen_middle h.hc ⟨1,1⟩ h.ready h.ready hx).1
  refine (hi.const_mul (w^2)).congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [h.eq]
  ring

set_option maxHeartbeats 800000 in
lemma split_bound (h : Placed c T q w) (hh : linearTests T) : SplitBound q := by
  refine ⟨h.clean,h.root_mem,h.avg.1,h.avg.2,h.clean.meas,by unfold rest coul low;fun_prop,
    fun x y => by simp [rest,coul,low,dist_comm x y,add_comm ‖x‖ ‖y‖],rest_ae,?_⟩
  intro x hx
  have ht : (2/5:ℝ)*(4*(absMass (expandSq T.data):ℝ)) ≤
      (81/200)*(size T.data:ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hh.2.1
    push_cast at h'
    exact h'
  obtain ⟨hi,he⟩ := mix_row_bound h.hc (ready_expand h.ready) hx
  simp only [h.sq_eq,mul_assoc]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (he.trans ht) (sq_nonneg w)) ?_
  rw [mul_left_comm,h.norm,mul_one]

end Placed

end XTrial

section XRay

/-- The power comes from the radial measure. k=1 is allowed even though
the density then has a harmless singularity at the nucleus. -/
def shape (i : ℕ) (r : ℝ) := r^i/r^2

def ray (s : ℚ) (i : ℕ) (r : ℝ) := r^i * Real.exp (-(s:ℝ)*r)

def factor (c : ℝ) (s : ℚ) (i : ℕ) (x : B) := damp c s x * shape i (c*‖x‖)

set_option maxHeartbeats 800000 in
lemma factor_int {c : ℝ} (hc : 0 < c) {s : ℚ} (hs : 0 < s) (i : ℕ) :
    Integrable (factor c s i) := by
  have hp : 0 < (s:ℝ)*c/2 := by positivity
  have hu := (radial_regular hp i).2
  have hv := (radial_regular hp 0).2
  refine ((hu.integrable_mul hv).const_mul (amp c^2*c^i/c^2)).congr ?_
  filter_upwards [not_zero] with x hx
  have hp' := norm_pos_iff.mpr hx
  simp only [Pi.mul_def,radial,pow_zero,one_mul,factor,damp,shape,mul_pow]
  have eq : Real.exp (-((s:ℝ)*c)*‖x‖) =
      Real.exp (-((s:ℝ)*c/2)*‖x‖) * Real.exp (-((s:ℝ)*c/2)*‖x‖) := by
    rw [← Real.exp_add]
    ring_nf
  rw [eq]
  field_simp

lemma ray_int {s : ℚ} (hs : 0 < s) (i : ℕ) :
    IntegrableOn (ray s i) (Ioi 0) := moment_int (by exact_mod_cast hs : 0 < (s:ℝ)) i

lemma ray_value {s : ℚ} (hs : 0 < s) (i : ℕ) :
    (∫ r in Ioi 0, ray s i r) = (mom i s:ℝ) := by
  unfold ray mom
  rw [moment_value (by exact_mod_cast hs : 0 < (s:ℝ))]
  push_cast
  rfl

set_option maxHeartbeats 800000 in
lemma factor_integral {c : ℝ} (hc : 0 < c) (s : ℚ) (i : ℕ) (f : ℝ → ℝ) :
    (∫ x, factor c s i x * f (c*‖x‖)) = 4 * ∫ r in Ioi 0, ray s i r * f r := by
  unfold factor damp
  rw [radial_volume (fun r =>
    amp c^2 * Real.exp (-((s:ℝ)*c)*r) * shape i (c*r) * f (c*r))]
  let F := fun t => ray s i t * f t
  have he : (fun r => r^2 * (amp c^2 * Real.exp (-((s:ℝ)*c)*r) *
      shape i (c*r) * f (c*r))) =ᵐ[volume.restrict (Ioi 0)]
      fun r => (amp c^2/c^2) * F (c*r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hr
    simp only [F,shape,ray,neg_mul, mul_assoc]
    field_simp
  rw [integral_congr_ae he,integral_const_mul,integral_comp_mul_left_Ioi F 0 hc,
    mul_zero, smul_eq_mul,amp,Real.sq_sqrt (by positivity)]
  unfold F
  field_simp

set_option maxHeartbeats 800000 in
lemma shift_integral (g : ℝ → ℝ) (r : ℝ) :
    (∫ s in Ioi r, g s) = ∫ t in Ioi 0, g (t+r) := by
  have hf : (fun u : ℝ => u+r) '' Ioi 0 = Ioi r := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [mem_Ioi, lt_add_iff_pos_left] using hu
    · intro h
      exact ⟨y-r,mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp h)),sub_add_cancel y r⟩
  have h1 (u : ℝ) (_ : u ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun v => v+r) 1 (Ioi 0) u :=
    ((hasDerivAt_id' u).add_const r).hasDerivWithinAt
  have h2 : InjOn (fun u : ℝ => u+r) (Ioi 0) := fun _ _ _ _ h => add_right_cancel h
  rw [← hf, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h1 h2]
  simp only [abs_one,one_smul]

end XRay

section XTriangle

def smaller (r s : ℝ) := if r < s then (1:ℝ) else 0

set_option maxHeartbeats 800000 in
lemma product_shift (u v : ℚ) (i j : ℕ) (r t : ℝ) :
    ray u i r * ray v j (t+r) =
      ∑ k ∈ Finset.range (j+1), (j.choose k:ℝ)*ray (u+v) (i+k) r * ray v (j-k) t := by
  have he : Real.exp (-((↑(u+v:ℚ)):ℝ)*r) =
      Real.exp (-(u:ℝ)*r) * Real.exp (-(v:ℝ)*r) := by
    rw [← Real.exp_add,Rat.cast_add]
    ring_nf
  unfold ray
  rw [mul_add (-(v:ℝ)),Real.exp_add,add_comm t r,add_pow,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add,he]
  ring

set_option maxHeartbeats 800000 in
lemma inner_ray (u v : ℚ) (hv : 0 < v) (i j : ℕ) {r : ℝ} (hr : 0 < r) :
    ray u i r * (∫ s in Ioi 0, ray v j s * smaller r s) =
      ∑ k ∈ Finset.range (j+1),
        (j.choose k:ℝ)*ray (u+v) (i+k) r * (mom (j-k) v:ℝ) := by
  have h (s : ℝ) : ray v j s * smaller r s = (Ioi r).indicator (ray v j) s := by
    by_cases h : r < s <;> simp [smaller,indicator,h]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hr.le),
    shift_integral,← integral_const_mul]
  simp_rw [product_shift u v i j r]
  rw [integral_finsetSum _ (fun k _ => (ray_int hv (j-k)).const_mul _)]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul,ray_value hv]

set_option maxHeartbeats 800000 in
lemma double_ray {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (i j : ℕ) :
    (∫ r in Ioi 0, ray u i r * ∫ s in Ioi 0, ray v j s * smaller r s) =
      (tri i j u v:ℝ) := by
  have eq := setIntegral_congr_fun (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
    (fun r hr => inner_ray u v hv i j (show 0 < r from hr))
  rw [eq,integral_finsetSum _ (fun k _ =>
    ((ray_int (add_pos hu hv) (i+k)).const_mul _).mul_const _)]
  unfold tri
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range,Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const,integral_const_mul,ray_value (add_pos hu hv)]
  push_cast
  rfl

def side (c : ℝ) (i j : ℕ) (z : B × B) :=
  shape i (c*‖z.1‖) * shape j (c*‖z.2‖) * smaller (c*‖z.1‖) (c*‖z.2‖)

set_option maxHeartbeats 800000 in
lemma scaled_triangle {c : ℝ} (hc : 0 < c) {u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (i j : ℕ) :
    Integrable (fun z => damp c u z.1 * damp c v z.2 * side c i j z) dv ∧
    (∫ z, damp c u z.1 * damp c v z.2 * side c i j z ∂dv) = 16 * (tri i j u v:ℝ) := by
  let S := {z : B × B | c*‖z.1‖ < c*‖z.2‖}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  let g := fun z : B × B => factor c u i z.1 * factor c v j z.2 *
    smaller (c*‖z.1‖) (c*‖z.2‖)
  have hi : Integrable g dv := by
    refine (((factor_int hc hu i).mul_prod (factor_int hc hv j)).indicator hS).congr ?_
    exact Eventually.of_forall fun z => by simp [S,indicator,smaller,g]
  have eq : (fun z => damp c u z.1 * damp c v z.2 * side c i j z) = g := by
    funext z
    unfold g side factor
    ring
  rw [eq]
  refine ⟨hi,?_⟩
  rw [integral_prod g hi]
  have h (x : B) : (∫ y, g (x,y)) =
      factor c u i x * (4*∫ s in Ioi 0, ray v j s * smaller (c*‖x‖) s) := by
    simp only [g,mul_assoc,integral_const_mul]
    rw [factor_integral hc v j (smaller (c*‖x‖))]
  simp_rw [h]
  rw [factor_integral hc u i (fun r => 4*∫ s in Ioi 0, ray v j s * smaller r s)]
  simp_rw [mul_left_comm (ray u i _) (4:ℝ)]
  rw [integral_const_mul,double_ray hu hv]
  ring

end XTriangle

section XEval

structure Counts (f : B × B → ℝ) (r : ℚ) : Prop where
  int : Integrable f dv
  exact : (∫ z, f z ∂dv) = 16*(r:ℝ)

namespace Counts
variable {f g : B × B → ℝ} {r s : ℚ}

lemma congr (h : Counts f r) (he : f =ᵐ[dv] g) : Counts g r :=
  ⟨h.int.congr he,(integral_congr_ae he.symm).trans h.exact⟩

lemma add (h : Counts f r) (j : Counts g s) : Counts (fun z => f z + g z) (r+s) := by
  refine ⟨h.int.add j.int,?_⟩
  rw [integral_add h.int j.int,h.exact,j.exact,Rat.cast_add,mul_add]

lemma sub (h : Counts f r) (j : Counts g s) : Counts (fun z => f z - g z) (r-s) := by
  refine ⟨h.int.sub j.int,?_⟩
  rw [integral_sub h.int j.int,h.exact,j.exact,Rat.cast_sub,mul_sub]

lemma times (h : Counts f r) (a : ℚ) : Counts (fun z => (a:ℝ)* f z) (a*r) := by
  refine ⟨h.int.const_mul _,?_⟩
  rw [integral_const_mul,h.exact,Rat.cast_mul]
  ring

end Counts

set_option maxHeartbeats 800000 in
lemma no_ties : ∀ᵐ z : B × B ∂dv, ‖z.1‖ ≠ ‖z.2‖ := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl).mpr
  refine Eventually.of_forall fun x => ?_
  rw [ae_iff]
  have he : {y : B | ¬ ‖x‖ ≠ ‖y‖} = Metric.sphere 0 ‖x‖ := by
    ext y
    simp [eq_comm]
  change volume {y : B | ¬ ‖x‖ ≠ ‖y‖} = 0
  rw [he,Measure.addHaar_sphere]

lemma nonzero_pair : ∀ᵐ z : B × B ∂dv, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  have h : MeasurableSet {z : B × B | z.1 ≠ 0 ∧ z.2 ≠ 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae h).mpr
  filter_upwards [not_zero] with x hx
  exact not_zero.mono fun y hy => ⟨hx,hy⟩

def adjust (c : ℝ) (p m : ℚ) (x : B) := (p:ℝ) + m * (c*‖x‖)

def centered (c : ℝ) (p m : ℚ) (z : B × B) :=
  shellK z.1 z.2 - c * (adjust c p m z.1 + adjust c p m z.2)

def halfSq (c : ℝ) (p m : ℚ) (z : B × B) :=
  ‖z.1‖ * ‖z.2‖ * centered c p m z ^ 2 * smaller (c*‖z.1‖) (c*‖z.2‖)

set_option maxHeartbeats 800000 in
lemma half_formula {c : ℝ} (hc : 0 < c) (p m : ℚ) (z : B × B) :
    halfSq c p m z = ((c*‖z.1‖)*(c*‖z.2‖)) *
      ((c*‖z.2‖)⁻¹ - 2*p - m*(c*‖z.1‖ + c*‖z.2‖))^2 * smaller (c*‖z.1‖) (c*‖z.2‖) := by
  by_cases h : c*‖z.1‖ < c*‖z.2‖
  · have he := (mul_lt_mul_iff_right₀ hc).mp h
    have hy := lt_of_le_of_lt (norm_nonneg z.1) he
    unfold halfSq centered shellK adjust
    rw [max_eq_right he.le]
    field_simp
    ring
  · simp [smaller, halfSq,h]

end XEval

section XHalf

set_option maxHeartbeats 800000 in
lemma single_square {c : ℝ} (hc : 0 < c) {u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (p m : ℚ) : Counts (fun z => damp c u z.1 * damp c v z.2 * halfSq c p m z)
      (squarePart p m u v) := by
  have h (i j : ℕ) : Counts (fun z => damp c u z.1 * damp c v z.2 * side c i j z)
      (tri i j u v) := by
    obtain ⟨hi,he⟩ := scaled_triangle hc hu hv i j
    exact ⟨hi,he⟩
  have x := (h 3 1).sub ((h 3 2).times (4*p))
  have y := x.sub (((h 4 2).add (h 3 3)).times (2*m))
  have z := y.add ((h 3 3).times (4*p^2))
  have a := z.add (((h 4 3).add (h 3 4)).times (4*p*m))
  have b := a.add ((((h 5 3).add ((h 4 4).times 2)).add (h 3 5)).times (m^2))
  refine b.congr ?_
  filter_upwards [nonzero_pair] with w hw
  rw [half_formula hc]
  simp only [side,shape]
  push_cast
  have hx := norm_pos_iff.mpr hw.1
  have hy := norm_pos_iff.mpr hw.2
  have h1 : 0 < c*‖w.1‖ := by positivity
  have h2 : 0 < c*‖w.2‖ := by positivity
  generalize c*‖w.1‖ = r at *
  generalize c*‖w.2‖ = s at *
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma square_single_row {c : ℝ} (hc : 0 < c) {u : ℚ} (hu : 0 < u)
    {Y : TrialData} (hy : Ready Y) (p m : ℚ) :
    Counts (fun z => damp c u z.1 * mix c Y z.2 * halfSq c p m z)
      (quad Y (fun v => squarePart p m u v)) := by
  induction Y with
  | nil => constructor <;> simp [mix,quad]
  | cons v Y ih =>
    obtain ⟨hv,hy⟩ := ready_cons hy
    rw [quad_cons]
    refine (((single_square hc hu hv p m).times v.d).add (ih hy)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [mix_cons]
    ring

set_option maxHeartbeats 800000 in
lemma square_rows {c : ℝ} (hc : 0 < c) {X Y : TrialData} (hx : Ready X)
    (hy : Ready Y) (p m : ℚ) :
    Counts (fun z => mix c X z.1 * mix c Y z.2 * halfSq c p m z)
      (quad X (fun u => quad Y (fun v => squarePart p m u v))) := by
  induction X with
  | nil => constructor <;> simp [mix,quad]
  | cons u X ih =>
    obtain ⟨hu,hx⟩ := ready_cons hx
    rw [quad_cons]
    refine (((square_single_row hc hu hy p m).times u.d).add (ih hx)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [mix_cons]
    ring

lemma swap_half {c : ℝ} (hc : 0 < c) (p m : ℚ) (z : B × B) (hne : ‖z.1‖ ≠ ‖z.2‖) :
    halfSq c p m z + halfSq c p m z.swap =
      ‖z.1‖ * ‖z.2‖ * centered c p m z ^ 2 := by
  have e : centered c p m z.swap = centered c p m z := by
    simp only [centered,Prod.fst_swap,Prod.snd_swap,shellK,max_comm ‖z.2‖ ‖z.1‖,
      add_comm (adjust c p m z.2)]
  have hh : c*‖z.1‖ ≠ c*‖z.2‖ := fun he => hne (mul_left_cancel₀ hc.ne' he)
  simp only [halfSq,e,Prod.fst_swap,Prod.snd_swap,smaller,mul_comm ‖z.2‖ ‖z.1‖]
  rcases lt_or_gt_of_ne hh with h|h <;> simp [h,not_lt.mpr h.le]

end XHalf

section XTensor

lemma product_inner {f g : B × B → ℝ} (hf : MemLp f 2 dv) (hg : MemLp g 2 dv) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ z, f z * g z ∂dv := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx,hy,RCLike.inner_apply,conj_trivial,mul_comm]

lemma product_cs {f g : B × B → ℝ} (hf : MemLp f 2 dv) (hg : MemLp g 2 dv) :
    (∫ z, f z * g z ∂dv)^2 ≤ (∫ z, f z ^2 ∂dv) * (∫ z, g z ^2 ∂dv) := by
  simp only [sq (f _),sq (g _)]
  rw [← product_inner hf hg,← product_inner hf hf,← product_inner hg hg,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2 |>.trans_eq' (sq_abs _)

set_option maxHeartbeats 800000 in
lemma tensor {f : B → ℝ} (hf : MemLp f 2) :
    MemLp (fun z : B × B => f z.1*f z.2) 2 dv ∧
    (∫ z, (f z.1*f z.2)^2 ∂dv) = dot f f ^ 2 := by
  simp only [mul_pow]
  constructor
  · have h : AEStronglyMeasurable (fun z : B × B => f z.1*f z.2) dv :=
      hf.aestronglyMeasurable.comp_fst.mul hf.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq h]
    simp only [mul_pow]
    exact hf.integrable_sq.mul_prod hf.integrable_sq
  · rw [dot_sq,sq]
    exact integral_prod_mul (fun x => f x ^2) (fun x => f x ^2)

end XTensor

section XKernel

def centerKernel (c : ℝ) (T : Trial) (q : B → ℝ) (z : B × B) :=
    (mulRoot q z.1*mulRoot q z.2) * centered c T.p T.m z

namespace Placed
variable {c w : ℝ} {T : Trial} {q : B → ℝ}

set_option maxHeartbeats 800000 in
lemma half_count (h : Placed c T q w) :
    Integrable (fun z => (q z.1)^2*(q z.2)^2 * halfSq c T.p T.m z) dv ∧
    (∫ z, (q z.1)^2*(q z.2)^2 * halfSq c T.p T.m z ∂dv) =
      w^4 * (16*(sumSq (expandSq T.data) T.p T.m : ℝ)) := by
  have hY := ready_expand h.ready
  obtain ⟨hi,he⟩ := square_rows h.hc hY hY T.p T.m
  let Y := expandSq T.data
  have eq (z : B × B) : (q z.1)^2*(q z.2)^2 * halfSq c T.p T.m z =
      w^4 * (mix c Y z.1 * mix c Y z.2 * halfSq c T.p T.m z) := by
    rw [h.sq_eq,h.sq_eq]
    unfold Y
    ring
  simp_rw [eq]
  exact ⟨hi.const_mul _,(integral_const_mul _ _).trans (congrArg (w^4*·) he)⟩

set_option maxHeartbeats 800000 in
lemma center_bound (h : Placed c T q w) (hh : checkHS T) :
    MemLp (centerKernel c T q) 2 dv ∧
    (∫ z, centerKernel c T q z ^2 ∂dv) ≤ (19/100:ℝ)^2 := by
  let F := fun z : B × B => (q z.1)^2 * (q z.2)^2 * halfSq c T.p T.m z
  obtain ⟨hi,he⟩ := h.half_count
  have hs : Integrable (fun z => F z.swap) dv := hi.swap
  have eq : (fun z => centerKernel c T q z ^2) =ᵐ[dv] (fun z => F z + F z.swap) := by
    filter_upwards [no_ties] with z hz
    have h1 := swap_half h.hc T.p T.m z hz
    simp only [centerKernel,F,mulRoot,mul_pow,Real.sq_sqrt (norm_nonneg _),
      Prod.fst_swap,Prod.snd_swap]
    rw [show q z.2 ^2 * q z.1 ^2 = q z.1 ^2 * q z.2 ^2 by ring, ← mul_add,h1]
    ring
  have hm : Measurable (centerKernel c T q) := by
    have hp := h.clean.mulRoot.meas
    unfold centerKernel centered shellK adjust
    fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hi.add hs).congr eq.symm,?_⟩
  have hi' : Integrable F dv := hi
  rw [integral_congr_ae eq,integral_add hi' hs,integral_prod_swap]
  change (∫ z, F z ∂dv) = _ at he
  rw [he]
  have ht := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at ht
  have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ w^4 by positivity)
  have hz : w^4 * (size T.data:ℝ)^2 = 1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,← mul_pow,h.norm,one_pow]
  linarith only [h2,hz]

end Placed

end XKernel

section XCorrection

set_option maxHeartbeats 800000 in
lemma second_int {c : ℝ} (hc : 0 < c) (p m : ℚ) {Y : TrialData} (hy : Ready Y) :
    Integrable (fun x => mix c Y x * ((c*‖x‖) * (adjust c p m x)^2)) ∧
    (∫ x, mix c Y x * ((c*‖x‖) * (adjust c p m x)^2)) = 4*(quad Y (second p m):ℝ) := by
  refine mix_lin _ _ ?_ hy
  intro s hs
  obtain ⟨hi,he⟩ := damp_moment hc hs 1
  obtain ⟨hj,hf⟩ := damp_moment hc hs 2
  obtain ⟨hk,hg⟩ := damp_moment hc hs 3
  let a := (p:ℝ)^2
  let b := 2*(p:ℝ)*m
  let d := (m:ℝ)^2
  have eq (x : B) : damp c s x * (c*‖x‖ * (adjust c p m x)^2) =
      a*(damp c s x * (c*‖x‖)^1) + b*(damp c s x * (c*‖x‖)^2) +
        d*(damp c s x * (c*‖x‖)^3) := by
    unfold adjust a b d
    ring
  simp_rw [eq]
  refine ⟨((hi.const_mul a).add (hj.const_mul b)).add (hk.const_mul d),?_⟩
  have hab : Integrable (fun x => a*(damp c s x * (c*‖x‖)^1) + b*(damp c s x * (c*‖x‖)^2)) :=
    (hi.const_mul a).add (hj.const_mul b)
  rw [integral_add hab (hk.const_mul d),
    integral_add (hi.const_mul a) (hj.const_mul b),integral_const_mul,integral_const_mul,
    integral_const_mul,he,hf,hg]
  unfold second a b d
  push_cast
  ring

def delta (c : ℝ) (T : Trial) (q : B → ℝ) (x : B) := adjust c T.p T.m x * mulRoot q x

namespace Placed
variable {c w : ℝ} {T : Trial} {q f : B → ℝ}

set_option maxHeartbeats 800000 in
lemma delta_norm (h : Placed c T q w) (hh : linearTests T) :
    MemLp (delta c T q) 2 ∧ dot (delta c T q) (delta c T q) ≤ 1/(10*c) := by
  have hc := h.hc
  have hY := ready_expand h.ready
  obtain ⟨hi,he⟩ := second_int hc T.p T.m hY
  have hd : Measurable (delta c T q) := by
    have hm := h.clean.mulRoot.meas
    unfold delta adjust
    fun_prop
  have hs (x : B) : (delta c T q x)^2 =
      w^2/c * (mix c (expandSq T.data) x * ((c*‖x‖)*(adjust c T.p T.m x)^2)) := by
    simp only [delta,mulRoot,mul_pow, Real.sq_sqrt (norm_nonneg _),h.sq_eq]
    field_simp
  rw [memLp_two_iff_integrable_sq hd.aestronglyMeasurable,dot_sq]
  simp_rw [hs]
  refine ⟨hi.const_mul _,?_⟩
  have ht := (Rat.cast_le (K := ℝ)).mpr hh.1
  push_cast at ht
  rw [integral_const_mul,he]
  refine le_trans (mul_le_mul_of_nonneg_left ht (show 0 ≤ w^2/c by positivity)) ?_
  rw [div_mul_div_comm,h.norm,mul_comm c]

set_option maxHeartbeats 800000 in
lemma center_pair (h : Placed c T q w) (hh : checkHS T) (hf : MemLp f 2) :
    Integrable (fun z => centerKernel c T q z * (f z.1*f z.2)) dv ∧
    (∫ z, centerKernel c T q z * (f z.1*f z.2) ∂dv) ≤ 19/100 * dot f f := by
  obtain ⟨hk,he⟩ := h.center_bound hh
  obtain ⟨hv,hs⟩ := tensor hf
  refine ⟨hk.integrable_mul hv,?_⟩
  have ht := product_cs hk hv
  rw [hs] at ht
  have hp := ht.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  rw [← mul_pow] at hp
  exact le_of_sq_le_sq hp (mul_nonneg (by norm_num) (dot_nonneg _))

end Placed

end XCorrection

section XRadial

namespace Placed
variable {c w : ℝ} {T : Trial} {q f : B → ℝ}

set_option maxHeartbeats 800000 in
lemma repair (h : Placed c T q w) (hm : linearTests T) (hf : MemLp f 2) :
    2*c*dot (delta c T q) f * dot (mulRoot q) f ≤
      1/100 * dot f f + 10*c*(dot (mulRoot q) f)^2 := by
  obtain ⟨hu,hl⟩ := h.delta_norm hm
  have hc := h.hc
  have hh := (dot_cs hu hf).trans (mul_le_mul_of_nonneg_right hl (dot_nonneg f))
  have hn := (le_div_iff₀ (show 0 < 10*c by positivity)).mp
    (show (dot (delta c T q) f)^2 ≤ dot f f / (10*c) by
      refine hh.trans_eq ?_
      ring)
  linarith only [hn,mul_nonneg hc.le
    (sq_nonneg (dot (delta c T q) f - 10 * dot (mulRoot q) f))]

set_option maxHeartbeats 800000 in
lemma radial_estimate (h : Placed c T q w) (hm : linearTests T) (hh : checkHS T)
    (hf : MemLp f 2) :
    pairing shellK q f f ≤ 1/5 * dot f f + 10*c*(dot (mulRoot q) f)^2 := by
  let U := fun z : B × B => centerKernel c T q z * (f z.1 * f z.2)
  let a := fun x => delta c T q x * f x
  let b := fun x => mulRoot q x * f x
  let V := fun z : B × B => a z.1 * b z.2
  have ha : Integrable a := (h.delta_norm hm).1.integrable_mul hf
  have hb : Integrable b := h.root_mem.integrable_mul hf
  have hv : Integrable V dv := ha.mul_prod hb
  have hs : Integrable (fun z => V z.swap) dv := hv.swap
  have hadd : Integrable (fun z => V z + V z.swap) dv := hv.add hs
  have hx : Integrable U dv := (h.center_pair hh hf).1
  have eq : product shellK q f f = fun z => U z + c*(V z + V z.swap) := by
    funext z
    simp only [product,U,V,a,b,Prod.fst_swap,Prod.snd_swap,centerKernel,centered,delta]
    ring
  have ep : (∫ z, V z ∂dv) = dot (delta c T q) f * dot (mulRoot q) f :=
    integral_prod_mul a b
  rw [pairing,eq,integral_add hx (hadd.const_mul c),integral_const_mul,
    integral_add hv hs,integral_prod_swap,ep]
  have hu : (∫ z, U z ∂dv) ≤ 19/100 * dot f f := (h.center_pair hh hf).2
  linarith only [hu,h.repair hm hf]

set_option maxHeartbeats 800000 in
lemma one_split (h : Placed c T q w) (hm : linearTests T) (hh : checkHS T)
    (hf : MemLp f 2) {g : B → ℝ} (hg : MemLp g 2) (hr : RoundFn f) (ha : Angular g) :
    pairing coul q (f+g) (f+g) ≤
      1/5 * dot f f + 81/200 * dot g g + 10*c*(dot (mulRoot q) (f+g))^2 := by
  have he : dot (mulRoot q) (f+g) = dot (mulRoot q) f := by
    have eq := dot_lin_right hf hg h.root_mem 1
    rw [ha _ h.root_mem h.clean.mulRoot] at eq
    simp only [one_mul,add_zero] at eq
    exact eq
  rw [he]
  linarith only [(h.split_bound hm).split hf hg hr ha,h.radial_estimate hm hh hf]

end Placed

end XRadial

section XFirst

def weigh (f : B → ℝ) (x : B) := weight x * f x

def firstState (c : ℝ) (x : B) :=
  ((decay:ℝ)*amp c) * base (decay*c) x

lemma decay_val : (decay:ℝ) = 61/100 := by norm_num [decay]

lemma decay_pos : 0 < decay := by norm_num [decay]

lemma decay_real : 0 < (decay:ℝ) := by rw [decay_val];norm_num

lemma root_weights (c : ℝ) : RoundFn (weigh (firstState c)) := by
  refine ⟨fun t => Real.sqrt t⁻¹ * ((decay*amp c) * Real.exp (-(decay:ℝ)*c*t)),
    by fun_prop,?_⟩
  intro x
  simp only [weigh,firstState,weight,base_eq,neg_mul]

lemma weighted_mem {c : ℝ} (hc : 0 < c) : MemLp (weigh (firstState c)) 2 := by
  have hp := atom_domain (mul_pos decay_real hc) 0 0 0
  refine (hp.w.const_mul ((decay:ℝ)*amp c)).ae_eq (Eventually.of_forall fun x => ?_)
  simp only [weigh,firstState,base,mul_left_comm (weight x)]

lemma weighted_dot (q : B → ℝ) (f : B → ℝ) :
    dot (mulRoot q) (weigh f) = dot q f := by
  unfold dot
  apply integral_congr_ae
  filter_upwards [not_zero] with x hx
  have hp := Real.sqrt_pos.mpr (norm_pos_iff.mpr hx)
  simp only [mulRoot,weigh,weight,Real.sqrt_inv]
  field_simp

set_option maxHeartbeats 800000 in
lemma weighted_square {c : ℝ} (hc : 0 < c) :
    dot (weigh (firstState c)) (weigh (firstState c)) = c := by
  let s := 2*decay
  have hs : 0 < s := by unfold s;exact mul_pos (by norm_num) decay_pos
  have hi : (∫ x, factor c s 1 x) = 4 * (mom 1 s:ℝ) := by
    simpa only [mul_one] using (factor_integral hc s 1 (fun _ => 1)).trans
      (congrArg (4*·) (show (∫ r in Ioi 0, ray s 1 r * 1) = (mom 1 s:ℝ) by
        simp only [mul_one,ray_value hs]))
  rw [dot_sq]
  have eq : (fun x => (weigh (firstState c) x)^2) =ᵐ[volume]
      fun x => ((decay:ℝ)^2*c)*factor c s 1 x := by
    filter_upwards [not_zero] with x hx
    have hp := norm_pos_iff.mpr hx
    simp only [weigh,weight,firstState,base_eq,mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg x)),factor,damp,shape,pow_one,
      sq (Real.exp _),← Real.exp_add,s]
    push_cast
    rw [show -((decay:ℝ)*c)*‖x‖ + -((decay:ℝ)*c)*‖x‖ = -(2*(decay:ℝ)*c)*‖x‖ by ring]
    field_simp
  rw [integral_congr_ae eq,integral_const_mul,hi]
  norm_num [s,mom,decay]
  ring

lemma first_vector {c : ℝ} (hc : 0 < c) :
    ((decay:ℝ)*amp c) • (first (decay*c)).2 = asL (weigh (firstState c)) := by
  have hp : MemLp (weigh (base (decay*c))) 2 := (atom_domain (mul_pos decay_real hc) 0 0 0).w
  change ((decay:ℝ)*amp c) • asL (weigh (base (decay*c))) = _
  apply Lp.ext
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [asL_ae hp,asL_ae (weighted_mem hc)] with x hx hy
  rw [hy,Pi.smul_apply,hx,smul_eq_mul]
  simp only [weigh,firstState,mul_left_comm (weight x)]

end XFirst

section XLow

def formB (c : ℝ) (f : Wave) :=
  hform c f f + (3/16:ℝ)*mass f + (3/8:ℝ)*dot (ground c) f.u ^ 2

lemma formB_floor {c : ℝ} (hc : 0 < c) (f : Wave) : mass f ≤ 16*formB c f := by
  unfold formB
  linarith only [hform_lower hc f]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weighted_spectral {c : ℝ} (hc : 0 < c) (f : Wave) :
    22/100 * (dot (weigh f.u) (weigh f.u)/c) ≤ formB c f +
      61/100 * (dot (weigh (firstState c)) (weigh f.u)/c)^2 := by
  let a : ℝ := (decay:ℝ)*c
  let y := pack a f.u f.d
  let u := ((decay:ℝ)*amp c) • first a
  have ha : 0 < a := mul_pos decay_real hc
  have hy : y ∈ graph a := graph_mem a f.ok
  have hu : u ∈ mode (graph a) (rate (2*a) 0) :=
    (mode (graph a) (rate (2*a) 0)).smul_mem _ (first_mode ha)
  have hm : u.2 = asL (weigh (firstState c)) := first_vector hc
  have hn : ⟪u.2,u.2⟫ = c := by
    rw [hm,asL_inner (weighted_mem hc) (weighted_mem hc)]
    exact weighted_square hc
  let b := dot (weigh (firstState c)) (weigh f.u)
  have ht : ⟪u.2,y.2⟫ = b := by
    rw [hm]
    exact asL_inner (weighted_mem hc) f.ok.w
  have hs : 0 < 2*a*c := by positivity
  have eq : ⟪u.1,u.1⟫ = 2*(2*a)*⟪u.2,u.2⟫ - 2*a*c := by
    rw [hu.2 _ hu.1,hn]
    simp [rate]
    ring
  have ex : ⟪u.1,y.1⟫ = 2*(2*a)*⟪u.2,y.2⟫ - 2*a*c*(b/c) := by
    rw [hu.2 _ hy, ht,rate,Nat.cast_zero,zero_add,mul_one]
    field_simp
    ring
  have hv := one_direction (by positivity) (first_mode ha) (full_system ha)
    y u hy hu.1 _ _ hs eq ex
  have hy' : ‖y.2‖^2 = nuc f f := (real_inner_self_eq_norm_sq _).symm
  have hd : dot (weigh f.u) (weigh f.u) = nuc f f := (asL_inner f.ok.w f.ok.w).symm
  rw [hy'] at hv
  unfold y at hv
  rw [form_norm a f.ok] at hv
  change 22/100*(dot (weigh f.u) (weigh f.u)/c) ≤ formB c f + 61/100*(b/c)^2
  rw [hd,formB,hform,mass]
  simp_rw [dot_sq]
  unfold a at hv
  rw [decay_val] at hv
  field_simp at hv ⊢
  linarith only [hv,mul_nonneg (sq_nonneg c) (integral_nonneg (μ := volume)
    (fun x => sq_nonneg (f.u x))), mul_nonneg (sq_nonneg c) (sq_nonneg (dot (ground c) f.u))]

end XLow

section XOffset

def centerSeed : Primitive := ⟨decay,decay⟩

lemma first_as_sum (c : ℝ) : firstState c = orbitalSum c [centerSeed] := by
  funext x
  simp only [orbital_cons,orbital_nil,one,plain_eq,firstState,base_eq,centerSeed,neg_mul]
  ring

set_option maxHeartbeats 800000 in
lemma trial_inner {c : ℝ} (hc : 0 < c) {X : TrialData} (hx : Ready X) :
    dot (mulRoot (orbitalSum c X)) (weigh (firstState c)) =
      4*(decay:ℝ)*(quad X (fun s => mom 2 (decay+s)):ℝ) := by
  have hs : Ready [centerSeed] := by
    simp [Ready,centerSeed,decay]
  rw [weighted_dot,first_as_sum,orbitalSum,orbitalSum,pair_eq hc (good_plain hx) (good_plain hs)]
  have eq : pairVal (X.map plain) ([centerSeed].map plain) =
      4*decay*quad X (fun s => mom 2 (decay+s)) := by
    clear hx
    induction X with
    | nil => simp [pairVal,quad]
    | cons u X ih =>
      rw [quad_cons, List.map_cons]
      change row (plain u) ([centerSeed].map plain) + pairVal (X.map plain)
        ([centerSeed].map plain) = _
      rw [ih]
      simp only [row,moment2,plain,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        centerSeed,mom,add_comm u.s decay]
      norm_num [Nat.factorial]
      ring
  rw [eq]
  push_cast
  rfl

set_option maxHeartbeats 800000 in
lemma trial_length {c : ℝ} (hc : 0 < c) {X : TrialData} (hx : Ready X) :
    MemLp (mulRoot (orbitalSum c X)) 2 ∧
    dot (mulRoot (orbitalSum c X)) (mulRoot (orbitalSum c X)) =
      4*(quad (expandSq X) (mom 3):ℝ) / c := by
  obtain ⟨hi,he⟩ := mix_moment hc 1 (ready_expand hx)
  rw [memLp_two_iff_integrable_sq (round_trial c X).mulRoot.meas.aestronglyMeasurable,dot_sq]
  have eq (x : B) : (mulRoot (orbitalSum c X) x)^2 =
      (mix c (expandSq X) x * (c*‖x‖)^1)/c := by
    rw [mulRoot,mul_pow,Real.sq_sqrt (norm_nonneg _),mix_square,pow_one]
    field_simp
  simp_rw [eq]
  exact ⟨hi.div_const _,by rw [integral_div,he]⟩

def offset (c : ℝ) (T : Trial) (y : B) :=
  weigh (firstState c) y + (-c*T.k)*mulRoot (orbitalSum c T.data) y

set_option maxHeartbeats 800000 in
lemma offset_estimate {c : ℝ} (hc : 0 < c) {T : Trial} (hx : Ready T.data)
    (ht : linearTests T) :
    MemLp (offset c T) 2 ∧ dot (offset c T) (offset c T) ≤ c/6 := by
  obtain ⟨hu,he⟩ := trial_length hc hx
  have hv := weighted_mem hc
  refine ⟨hv.add (hu.const_mul (-c*T.k)),?_⟩
  unfold offset
  rw [dot_split hv hu,he,trial_inner hc hx,weighted_square hc]
  have hl := (Rat.cast_le (K := ℝ)).mpr ht.2.2.1
  push_cast at hl
  have hh := mul_le_mul_of_nonneg_left hl hc.le
  field_simp at hh ⊢
  linarith only [hh]

lemma offset_round (c : ℝ) (T : Trial) : RoundFn (offset c T) := by
  obtain ⟨v,hv,he⟩ := root_weights c
  obtain ⟨u,hu,hf⟩ := (round_trial c T.data).mulRoot
  exact ⟨fun r => v r + (-c*T.k)*u r,by fun_prop,
    fun y => by simp only [offset,he,hf]⟩

end XOffset

section XStrength

namespace Placed
variable {c w : ℝ} {T : Trial} {q f : B → ℝ}

set_option maxHeartbeats 800000 in
lemma coefficient (h : Placed c T q w) (ht : linearTests T) (f : B → ℝ) :
    ((T.k:ℝ) * dot (orbitalSum c T.data) f)^2 ≤ 2/3 * (dot q f)^2 := by
  have hv := (Rat.cast_le (K := ℝ)).mpr ht.2.2.2
  push_cast at hv
  have he : dot q f = w * dot (orbitalSum c T.data) f := by
    rw [show q = fun x => w*orbitalSum c T.data x from funext h.eq,dot_scale]
  have hw : (T.k:ℝ)^2 ≤ (2/3)*w^2 := by
    linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg w),
      congrArg ((T.k:ℝ)^2*·) h.norm]
  rw [he,mul_pow,mul_pow w,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weight_penalty (h : Placed c T q w) (ht : linearTests T) (f : Wave)
    {r g : B → ℝ} (hr : MemLp r 2) (hg : MemLp g 2) (ha : Angular g)
    (he : weigh f.u = r + g) :
    61/100 * (dot (weigh (firstState c)) (weigh f.u)/c)^2 ≤
      107/1000 * (dot r r / c) + 9*(dot q f.u)^2 := by
  have hc := h.hc
  obtain ⟨hv,hs⟩ := offset_estimate hc h.ready ht
  have hu := (trial_length hc h.ready).1
  let x := dot (offset c T) r/c
  let y := (T.k:ℝ)*dot (orbitalSum c T.data) f.u
  have hy : y^2 ≤ 2/3*(dot q f.u)^2 := h.coefficient ht f.u
  have hx : x^2 ≤ (dot r r/c)/6 := by
    unfold x
    have hh := (dot_cs hv hr).trans (mul_le_mul_of_nonneg_right hs (dot_nonneg r))
    rw [div_pow,div_le_iff₀ (by positivity)]
    refine hh.trans_eq ?_
    field_simp
  have hz : dot (offset c T) (weigh f.u) = dot (offset c T) r := by
    rw [he]
    have eq := dot_lin_right hr hg hv 1
    rw [ha _ hv (offset_round c T)] at eq
    simp only [one_mul,add_zero] at eq
    exact eq
  unfold offset at hz
  rw [dot_lin (weighted_mem hc) hu (show MemLp (weigh f.u) 2 volume from f.ok.w),weighted_dot] at hz
  have he' : dot (weigh (firstState c)) (weigh f.u)/c = x+y := by
    unfold x y offset
    field_simp
    simp only [neg_mul] at hz
    linarith only [hz]
  rw [he']
  linarith only [sq_nonneg (x-20*y), hx,hy, div_nonneg (dot_nonneg r) hc.le,sq_nonneg (dot q f.u)]

set_option maxHeartbeats 800000 in
lemma simultaneous (h : Placed c T q w) (ht : linearTests T) (hh : checkHS T) (f : Wave) :
    ∃ R A : ℝ, 0 ≤ R ∧ 0 ≤ A ∧
      22/100 * (R+A) ≤ formB c f + 107/1000 * R + 9 * (dot q f.u)^2 ∧
      pairing coul q (weigh f.u) (weigh f.u) / c ≤
        1/5*R + 81/200*A + 10*(dot q f.u)^2 := by
  have hc := h.hc
  obtain ⟨r,g,hs,ha,hr,hg,he,hp⟩ := split_radial (show MemLp (weigh f.u) 2 volume from f.ok.w)
  have eq : weigh f.u = r+g := funext he
  refine ⟨dot r r / c,dot g g / c,div_nonneg (dot_nonneg _) hc.le,
    div_nonneg (dot_nonneg _) hc.le,?_,?_⟩
  · have hv := weighted_spectral hc f
    rw [hp,add_div] at hv
    linarith only [hv,h.weight_penalty ht f hr hg ha eq]
  · have hk := h.one_split ht hh hr hg hs ha
    rw [← eq,weighted_dot] at hk
    rw [div_le_iff₀ hc]
    refine hk.trans_eq ?_
    field_simp

end Placed

end XStrength

section XCompress

set_option maxHeartbeats 800000 in
lemma insert_term_eq (c : ℝ) (u : Term) (X : Profile) (x : B) :
    value c (insertTerm u X) x = radialTerm c u x + value c X x := by
  induction X with
  | nil => simp only [insertTerm,value_cons]
  | cons v X ih =>
    by_cases h : u.s = v.s
    · rw [insertTerm,if_pos h]
      simp only [value_cons,radialTerm,onRay,h,Rat.cast_add]
      ring
    · simp only [insertTerm,if_neg h,value_cons,ih]
      ring

set_option maxHeartbeats 800000 in
lemma insert_term_good (u : Term) (hu : 0 < u.s) {X : Profile} (hx : Good X) :
    Good (insertTerm u X) := by
  induction X with
  | nil => simp [Good,insertTerm,hu]
  | cons v X ih =>
    obtain ⟨hv,hx⟩ := good_cons hx
    by_cases h : u.s = v.s
    · simp only [insertTerm,if_pos h]
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hu
      exact hx _ ht
    · simp only [insertTerm,if_neg h]
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hv
      exact ih hx _ ht

lemma compress_eq (c : ℝ) (X : Profile) : value c (compress X) = value c X := by
  funext x
  induction X with
  | nil => rfl
  | cons u X ih => rw [compress,insert_term_eq,ih,value_cons]

lemma compress_good {X : Profile} (hx : Good X) : Good (compress X) := by
  induction X with
  | nil => exact hx
  | cons u X ih =>
    obtain ⟨hu,hx⟩ := good_cons hx
    exact insert_term_good _ hu (ih hx)

lemma compress_pair {c : ℝ} (hc : 0 < c) {X : Profile} (hx : Good X) :
    dot (value c X) (value c X) = (pairVal (compress X) (compress X):ℝ) := by
  rw [← compress_eq c X]
  exact pair_eq hc (compress_good hx) (compress_good hx)

set_option maxHeartbeats 800000 in
lemma finite_near (v : Summary) (b : ℚ) (h : nearTest v b) :
    0 < (v.N:ℝ) ∧ 0 < -(1/8:ℝ)-3/8*(1-(v.C:ℝ)^2/v.N)-v.lam ∧
    4*(pairVal (compress v.R) (compress v.R):ℝ) ≤
      (b:ℝ)^2*v.N*(-(1/8:ℝ)-3/8*(1-(v.C:ℝ)^2/v.N)-v.lam)^2 := by
  obtain ⟨hn,hg,hm⟩ := h
  have h1 := (Rat.cast_lt (K := ℝ)).mpr hn
  have h2 := (Rat.cast_lt (K := ℝ)).mpr hg
  have h3 := (Rat.cast_le (K := ℝ)).mpr hm
  unfold gap at h2 h3
  push_cast at h1 h2 h3
  simp only [neg_div] at h2 h3
  exact ⟨h1,h2,h3⟩

end XCompress

section XNear

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- A residual estimate on the original restricted functional controls the
squared projection onto the normalized trial orbital. -/
lemma near_lower {c N μ o g b w : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hw : w^2*N = 1) (s : Potential) (q : Wave) (hq : mass q = N)
    (ho : dot (ground c) q.u ^ 2 = o*N)
    (hQ : aug c 0 s q q = μ*N)
    {R : B → ℝ} (hr : MemLp R 2)
    (hR : ∀ f : Wave, dot R f.u = aug c 0 s q f - μ*dot q.u f.u)
    (hg : 0 < g) (hge : g = -(1/8:ℝ) - 3/8*(1-o) - μ)
    (hm : 4*dot R R ≤ b^2*N*g^2) (f : Wave) :
    μ*mass f + g/2*((1-b^2)*mass f - dot (scaleWave w q).u f.u ^2) ≤
      hform c f f + pform s f f := by
  let d := dot q.u f.u/N
  have hd : dot q.u f.u = d*N := (div_mul_cancel₀ _ hN.ne').symm
  let y := combine f q (-d)
  obtain ⟨hy,hy'⟩ := projection_mass q f hq hd
  have hp := perpendicular hc q y hN hq ho hy
  have hl : -(1/8:ℝ)*mass y - (3/8)*dot (ground c) y.u ^ 2 ≤ aug c 0 s y y := by
    simp only [aug,zero_mul,add_zero]
    linarith only [hform_lower hc y,pform_nonneg s y]
  have hv := mul_nonneg (mul_nonneg hg.le (sq_nonneg b)) (dot_nonneg y.u)
  change 0 ≤ _*mass y at hv
  have hs := residual_square (half_pos hg) d y hr
    (δ := g/2*b^2) (N := N) (by linarith only [hm])
  have yr : dot R y.u = aug c 0 s q f - μ*d*N := by
    rw [hR,hy,aug_comm c 0 s q,aug_lin hc,hQ,aug_comm c 0 s f q]
    ring
  rw [yr] at hs
  rw [show mass y = _ from hy'] at hs hp hv hl
  rw [show aug c 0 s y y = _ from aug_sq hc 0 s f q (-d),hQ] at hl
  have hn : dot (scaleWave w q).u f.u ^2 = d^2*N := by
    rw [scaleWave_u,dot_scale,hd]
    linear_combination d^2*N*hw
  rw [hn,show hform c f f + pform s f f = aug c 0 s f f by simp [aug]]
  linarith only [hs, hp, hl, hv, congrArg (· * (mass f - d^2*N)) hge]

end XNear

section XWitness

def Located (c b : ℝ) (T : Trial) : Prop :=
  ∃ (q : Wave) (s : Potential) (w μ g : ℝ), Placed c T q.u w ∧ 0 < g ∧
    (∀ x, s.v x = crossPot q.u q.u x / c^2) ∧
    hform c q q + pform s q q = μ ∧
    ∀ f : Wave, μ*mass f + g/2*((1-b^2)*mass f - dot q.u f.u ^2) ≤
      hform c f f + pform s f f

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma near_witness {c : ℝ} (hc : 0 < c) {t b : ℚ} (ht : (t:ℝ) = 1/c)
    (hp : SuppliesPotential c) {T : Trial} (hx : Ready T.data)
    (h : nearTest (values T.data t 0) b) : Located c b T := by
  let X := T.data
  let ν : ℚ := 0
  let p := values X t ν
  let N := p.N
  let Q := X.map plain
  let H := X.map acting
  let V := shrink (t/N) (screen X X X)
  let F := H ++ V
  let o := (p.C:ℝ)^2/(N:ℝ)
  let ℓ := p.lam + ν*(p.C^2/N)
  have hQ : Good Q := good_plain hx
  have hH : Good H := good_h hx
  have hV : Good V := good_shrink (good_screen hx hx hx) _
  have hF : Good F := good_append hH hV
  have hR : Good p.R :=
    good_append (good_append hF (good_shrink good_first _)) (good_shrink hQ _)
  obtain ⟨hN,hg,hm⟩ := finite_near p b h
  have hn : 0 < (N:ℝ) := hN
  obtain ⟨q,hq,hh⟩ := build_wave hc hx
  obtain ⟨s,hs⟩ := hp q N hn
  have mq : mass q = (N:ℝ) := by
    rw [mass,hq]
    exact pair_eq hc hQ hQ
  have hC : dot (ground c) q.u = (p.C:ℝ) := by
    rw [dot_comm, hq, ← first_ground]
    exact pair_eq hc hQ good_first
  have hO : dot (ground c) q.u ^ 2 = o*(N:ℝ) := by
    rw [hC]
    exact (div_mul_cancel₀ _ hn.ne').symm
  have hact : ∀ f : Wave, dot (value c F) f.u = hform c q f + pform s q f :=
    core_action hc ht N s q hs hx hq hh
  have hμ : (hform c q q + pform s q q)/N = (p.lam : ℝ) := by
    rw [← hact q,hq,pair_eq hc hF hQ]
    exact (Rat.cast_div (pairVal F Q) N).symm
  have hℓ : (ℓ:ℝ) = (p.lam : ℝ) + (ν:ℝ)*o := by
    unfold ℓ o
    push_cast
    rfl
  have hqq : aug c ν s q q = ((p.lam : ℝ) + ν*o)*N := by
    rw [aug, (div_eq_iff hn.ne').mp hμ, add_mul, mul_assoc (ν:ℝ), ← sq, hO]
    ring
  have hres (f : Wave) : dot (value c p.R) f.u =
      aug c ν s q f - ((p.lam : ℝ)+(ν:ℝ)*o)*dot q.u f.u := by
    rw [← hℓ]
    exact residual_action hc (ν := ν) (ℓ := ℓ) s q hC hQ hF hq hact f
  let w := (Real.sqrt (N:ℝ))⁻¹
  have hw : w^2 = (N:ℝ)⁻¹ := by unfold w;rw [inv_pow,Real.sq_sqrt hn.le]
  have hwn : w^2 * (N:ℝ) = 1 := by rw [hw,inv_mul_cancel₀ hn.ne']
  have hp' : Placed c T (scaleWave w q).u w := by
    refine ⟨hc,hx,hwn,fun x => ?_⟩
    rw [scaleWave_u,hq]
    rfl
  refine ⟨scaleWave w q,s,w,p.lam,_,hp',hg,?_,?_,?_⟩
  · intro x
    rw [hs,crossPot_scale,hw]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [hform_scaled,pform_scaled,hw,← mul_add,mul_comm,← div_eq_mul_inv]
    exact hμ
  · simp only [ν,Rat.cast_zero,zero_mul,add_zero] at hres hqq
    apply near_lower (o := o) hc hn hwn s q mq hO hqq (value_mem hc hR) hres hg rfl
    rw [compress_pair hc hR]
    exact hm

lemma locate (Z : ℕ) (hl : 2 ≤ Z) (hu : Z ≤ 34) (hp : SuppliesPotential Z) :
    Located Z (radius Z) (chosen Z) := by
  have hc : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have h := good_all Z hl hu
  exact near_witness hc (t := 1/Z) (by push_cast;rfl) hp h.1 h.2.1

end XWitness

section XSpin

def ip (u f : B → ℂ) := ∫ x, star (u x) * f x

def M (p : B → ℂ) := ∫ x, ‖p x‖^2

def bigB (c : ℝ) (f : B → ℂ) (g : DC) :=
  oneBody c f g + 3/16 * M f + 3/8 * ‖ip (orbital c) f‖^2

structure Spin (p : B → ℂ) (g : DC) : Prop where
  m : MemLp p 2
  d : ∀ j, MemLp (g j) 2
  w : Integrable (fun x => ‖p x‖^2 / ‖x‖)
  eq : weakC p g

abbrev realL := Complex.reCLM
abbrev imagL := Complex.imCLM

namespace Spin
variable {p : B → ℂ} {g : DC}

def part (h : Spin p g) (l : ℂ →L[ℝ] ℝ) : Wave :=
  ⟨fun x => l (p x),fun j x => l (g j x),project_domain l h.m h.d h.w h.eq⟩

lemma mass_eq (h : Spin p g) :
    M p = mass (h.part realL) + mass (h.part imagL) := by
  simp only [mass,dot_sq,part]
  exact split_integral h.m

lemma pot_eq (h : Spin p g) (s : Potential) : (∫ x, s.v x * ‖p x‖^2) =
    pform s (h.part realL) (h.part realL) + pform s (h.part imagL) (h.part imagL) := by
  have hi (l : ℂ →L[ℝ] ℝ) : Integrable (fun x => s.v x * (l (p x))^2) := by
    simp only [sq, ← mul_assoc]
    exact (s.finite (h.part l)).integrable_mul (h.part l).ok.m
  simp_rw [pform_self,split_norm,mul_add]
  exact integral_add (hi _) (hi _)

lemma cost_eq (h : Spin p g) (c : ℝ) :
    oneBody c p g = hform c (h.part realL) (h.part realL) +
      hform c (h.part imagL) (h.part imagL) := by
  rw [oneBody,split_potential c h.m h.d h.w h.eq]
  simp_rw [fun j => split_integral (h.d j), Finset.sum_add_distrib,hform,nuc_self,dot_sq]
  dsimp only [part,realL,imagL]
  ring

set_option maxHeartbeats 800000 in
lemma prod_eq (h : Spin p g) (q : Wave) :
    ‖ip (complexify q) p‖^2 =
      dot q.u (h.part realL).u ^2 + dot q.u (h.part imagL).u ^2 := by
  have he (l : ℂ →L[ℝ] ℝ) : l (ip (complexify q) p) = dot q.u (h.part l).u := by
    unfold ip
    simp_rw [complexify, show ∀ t : ℝ, star (t : ℂ) = t from fun t => by simp,
      mul_comm ((q.u _ : ℝ) : ℂ)]
    rw [apply_integral l h.m q.ok.m]
    simp only [dot,part,mul_comm]
  rw [split_norm,he,he]

lemma big_eq (h : Spin p g) {c : ℝ} (hc : 0 < c) :
    bigB c p g = formB c (h.part realL) + formB c (h.part imagL) := by
  rw [bigB,h.mass_eq,h.cost_eq,ip,split_norm,overlap c hc h.m,overlap c hc h.m]
  unfold formB
  change _ + _ + 3/8*(dot (ground c) (h.part realL).u ^ 2 +
    dot (ground c) (h.part imagL).u ^ 2) = _
  ring

lemma floor (h : Spin p g) {c : ℝ} (hc : 0 < c) : M p ≤ 16*bigB c p g := by
  rw [h.big_eq hc,h.mass_eq]
  linarith only [formB_floor hc (h.part realL),formB_floor hc (h.part imagL)]

set_option maxHeartbeats 800000 in
lemma proximity (h : Spin p g) {c μ γ b : ℝ} (s : Potential) (q : Wave)
    (hg : 0 < γ) (hn : M p = 1) (hu : oneBody c p g + (∫ x, s.v x * ‖p x‖^2) ≤ μ)
    (hl : ∀ f : Wave, μ*mass f + γ/2*((1-b^2)*mass f - dot q.u f.u ^2) ≤
      hform c f f + pform s f f) : 1 - ‖ip (complexify q) p‖^2 ≤ b^2 := by
  rw [h.cost_eq,h.pot_eq] at hu
  rw [h.mass_eq] at hn
  rw [h.prod_eq]
  apply le_of_mul_le_mul_left _ hg
  linarith only [hu,hl (h.part realL),hl (h.part imagL),
    congrArg ((μ+γ/2*(1-b^2))*·) hn]

end Spin

end XSpin

section XExc

def elem (p f : B → ℂ) (z : B × B) :=
  star (f z.1 * p z.2) * (p z.1 * f z.2) / (dist z.1 z.2:ℂ)

def realElem (p f : B → ℂ) (z : B × B) := (elem p f z).re

def exchange (p f : B → ℂ) := ∫ z, realElem p f z ∂dv

lemma root_cancel (q f : B → ℝ) {x : B} (hx : x ≠ 0) :
    mulRoot q x * weigh f x = q x * f x := by
  have hp := Real.sqrt_pos.mpr (norm_pos_iff.mpr hx)
  rw [mulRoot,weigh,weight,Real.sqrt_inv]
  field_simp

set_option maxHeartbeats 800000 in
lemma real_kernel (q : Wave) {p : B → ℂ} {g : DC} (h : Spin p g) :
    realElem (complexify q) p =ᵐ[dv] fun z =>
      product coul q.u (weigh (h.part realL).u) (weigh (h.part realL).u) z +
        product coul q.u (weigh (h.part imagL).u) (weigh (h.part imagL).u) z := by
  filter_upwards [nonzero_pair] with z hz
  simp only [product,root_cancel q.u _ hz.1,root_cancel q.u _ hz.2,coul,realElem,elem,
    div_eq_mul_inv,← Complex.ofReal_inv,Complex.star_def,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,complexify,Complex.ofReal_re,Complex.ofReal_im,
    Spin.part,realL,imagL,Complex.reCLM_apply,Complex.imCLM_apply]
  ring

lemma real_split (q : Wave) (hq : Schur coul q.u 1) {p : B → ℂ} {g : DC} (h : Spin p g) :
    exchange (complexify q) p =
      pairing coul q.u (weigh (h.part realL).u) (weigh (h.part realL).u) +
        pairing coul q.u (weigh (h.part imagL).u) (weigh (h.part imagL).u) := by
  rw [exchange,integral_congr_ae (real_kernel q h)]
  exact integral_add (hq.integrable (h.part realL).ok.w (h.part realL).ok.w)
    (hq.integrable (h.part imagL).ok.w (h.part imagL).ok.w)

set_option maxHeartbeats 800000 in
lemma complex_estimate {c w : ℝ} {T : Trial} (q : Wave) (hq : Placed c T q.u w)
    (ht : linearTests T) (hh : checkHS T) {p : B → ℂ} {g : DC} (h : Spin p g) :
    ∃ R A : ℝ, 0 ≤ R ∧ 0 ≤ A ∧
      22/100 * (R+A) ≤ bigB c p g + 107/1000 * R + 9 * ‖ip (complexify q) p‖^2 ∧
      exchange (complexify q) p / c ≤ 1/5*R + 81/200*A + 10*‖ip (complexify q) p‖^2 := by
  obtain ⟨r,a,hr,ha,h1,h2⟩ := hq.simultaneous ht hh (h.part realL)
  obtain ⟨s,b,hs,hb,h3,h4⟩ := hq.simultaneous ht hh (h.part imagL)
  rw [h.big_eq hq.hc,real_split q hq.avg.1 h,h.prod_eq,add_div]
  exact ⟨r+s,a+b,add_nonneg hr hs,add_nonneg ha hb,by linarith only [h1,h3],
    by linarith only [h2,h4]⟩

end XExc

section XProducts

def directElem (u f : B → ℂ) (z : B × B) :=
  ‖u z.1‖^2 * ‖f z.2‖^2 / dist z.1 z.2

lemma elem_major (u f : B → ℂ) (z : B × B) :
    ‖elem u f z‖ ≤ (directElem u f z + directElem u f z.swap)/2 := by
  simp only [elem,directElem,norm_div,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg dist_nonneg,Prod.fst_swap,Prod.snd_swap,dist_comm z.2 z.1]
  rw [← add_div,div_right_comm]
  apply div_le_div_of_nonneg_right _ dist_nonneg
  linarith only [sq_nonneg (‖u z.1‖ * ‖f z.2‖ - ‖u z.2‖ * ‖f z.1‖)]

variable {u f : B → ℂ}

lemma elem_int (hu : MemLp u 2) (hf : MemLp f 2) (hd : Integrable (directElem u f) dv) :
    Integrable (elem u f) dv := by
  refine ((hd.add hd.swap).div_const 2).mono' ?_ (Eventually.of_forall (elem_major u f))
  have hm := hu.aestronglyMeasurable
  have hn := hf.aestronglyMeasurable
  unfold elem
  simp only [div_eq_mul_inv]
  exact (((hn.comp_fst.mul hm.comp_snd).star).mul (hm.comp_fst.mul hn.comp_snd)).mul
    (Measurable.aestronglyMeasurable (by fun_prop))

lemma exchange_eq (hu : MemLp u 2) (hf : MemLp f 2) (hd : Integrable (directElem u f) dv) :
    exchange u f = (∫ x, ∫ y, star (f x*u y)*(u x*f y)/(dist x y:ℂ)).re := by
  have hi := elem_int hu hf hd
  have he : exchange u f = (∫ z, elem u f z ∂dv).re := integral_re hi
  rw [he,integral_prod _ hi]
  rfl

set_option maxHeartbeats 800000 in
lemma exchange_le (hu : MemLp u 2) (hf : MemLp f 2) (hd : Integrable (directElem u f) dv) :
    exchange u f ≤ direct u f := by
  have hi : Integrable (realElem u f) dv := (elem_int hu hf hd).re
  have hs : Integrable (fun z => directElem u f z.swap) dv := hd.swap
  refine le_trans (integral_mono hi ((hd.add hs).div_const 2)
    (fun z => (Complex.re_le_norm (elem u f z)).trans (elem_major u f z))) ?_
  change (∫ z, (directElem u f z + directElem u f z.swap)/2 ∂dv) ≤ _
  rw [integral_div,integral_add hd hs,integral_prod_swap,integral_prod _ hd]
  change (direct u f + direct u f)/2 ≤ direct u f
  linarith

lemma direct_le (hu : MemLp u 2) (hd : Integrable (directElem u f) dv)
    {r : ℝ} (hb : ∀ x : B, (∫ y, ‖f y‖^2 / ‖y-x‖) ≤ r) :
    direct u f ≤ M u * r := by
  rw [M,← integral_mul_const]
  refine integral_mono hd.integral_prod_left (hu.norm.integrable_sq.mul_const _) ?_
  intro x
  change (∫ y, ‖u x‖^2 * ‖f y‖^2 / dist x y) ≤ ‖u x‖^2 * r
  simp_rw [dist_comm x,dist_eq_norm,mul_div_assoc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _)

def Translated (c : ℝ) (f : B → ℂ) (k : DC) : Prop :=
  ∀ x : B, (∫ y, ‖f y‖^2 / ‖y-x‖) ≤
    (2*c / 2) * M f + (1/(2*(2*c))) * (∑ j, ∫ y, ‖k j y‖^2)

set_option maxHeartbeats 800000 in
lemma translated_bound {c : ℝ} (hc : 0 < c) {k : DC} (hf : Spin f k)
    (h : Translated c f k) (x : B) : (∫ y, ‖f y‖^2 / ‖y-x‖) ≤ 30*c*bigB c f k := by
  have h₀ := h 0
  simp only [sub_zero] at h₀
  have hh : (∫ y, c/‖y‖ * ‖f y‖^2) = c*(∫ y, ‖f y‖^2 / ‖y‖) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hz : (∫ y, ‖f y‖^2 / ‖y-x‖) ≤ c*(bigB c f k + 29/16*M f) := by
    have hx := h x
    rw [bigB,oneBody,hh]
    field_simp at h₀ hx ⊢
    linarith only [h₀,hx,mul_nonneg (sq_nonneg c) (sq_nonneg ‖ip (orbital c) f‖)]
  linarith only [hz,mul_le_mul_of_nonneg_left (hf.floor hc) hc.le]

end XProducts

section XProjection

open scoped ComplexInnerProductSpace

variable {p q f : B → ℂ}

lemma ip_L2 (hp : MemLp p 2) (hf : MemLp f 2) :
    inner ℂ (hp.toLp p) (hf.toLp f) = ip p f := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hp.coeFn_toLp,hf.coeFn_toLp] with x hx hy
  simp only [hx,hy,RCLike.inner_apply,starRingEnd_apply,mul_comm]

lemma ip_conj (p q : B → ℂ) : ip p q = star (ip q p) := by
  rw [ip,ip,Complex.star_def,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [starRingEnd_apply,star_mul,star_star]

lemma self_mass (p : B → ℂ) : (ip p p).re = M p := by
  have he (z : ℂ) : star z*z = ((‖z‖^2:ℝ):ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  simp_rw [ip,he,integral_complex_ofReal,Complex.ofReal_re,M]

lemma ip_cs (hp : MemLp p 2) (hf : MemLp f 2) :
    ‖ip p f‖^2 ≤ M p * M f := by
  have hm {z : B → ℂ} (hz : MemLp z 2) : M z = ‖hz.toLp z‖^2 := by
    rw [← self_mass,← ip_L2 hz hz,inner_self_eq_norm_sq_to_K]
    change ((‖hz.toLp z‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [← ip_L2 hp hf,hm hp,hm hf,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

lemma ip_lin (hp : MemLp p 2) (hq : MemLp q 2) (hf : MemLp f 2) (c : ℂ) :
    ip (p+c • q) f = ip p f + star c * ip q f := by
  have he (x : B) : star ((p+c • q) x)*f x = star (p x)*f x + star c * (star (q x)*f x) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul]
    ring
  simp_rw [ip,he]
  rw [← integral_const_mul]
  exact integral_add (hp.star.integrable_mul hf) ((hq.star.integrable_mul hf).const_mul _)

def remnant (p q : B → ℂ) := p + (-ip q p) • q

lemma remnant_mem (hp : MemLp p 2) (hq : MemLp q 2) : MemLp (remnant p q) 2 :=
  hp.add (hq.const_mul _)

set_option maxHeartbeats 800000 in
lemma remnant_mass (hp : MemLp p 2) (hq : MemLp q 2) (hn : ip q q = 1) :
    M (remnant p q) = M p - ‖ip q p‖^2 := by
  have hz := remnant_mem hp hq
  unfold remnant at hz
  rw [← self_mass,← self_mass,remnant,ip_lin hp hq hz]
  rw [ip_conj p (p+_),ip_conj q (p+_),ip_lin hp hq hp,ip_lin hp hq hq,
    ip_conj p q,hn]
  simp only [Complex.star_def,Complex.add_re,Complex.conj_re,Complex.conj_im,Complex.mul_re,
    Complex.add_im,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,
    Complex.sq_norm,Complex.normSq_apply]
  ring

lemma leakage (hp : MemLp p 2) (hq : MemLp q 2) (hf : MemLp f 2)
    (hn : ip p p = 1) (hm : M q = 1) (ho : ip p f = 0) {b : ℝ}
    (hc : 1 - ‖ip q p‖^2 ≤ b^2) : ‖ip q f‖^2 ≤ b^2*M f := by
  have he : ip (remnant q p) f = ip q f := by
    rw [remnant,ip_lin hq hp hf,ho,mul_zero,add_zero]
  have hs := ip_cs (remnant_mem hq hp) hf
  rw [he,remnant_mass hq hp hn,hm,ip_conj p q,norm_star] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hc (integral_nonneg fun _ => sq_nonneg _))

end XProjection

section XYoung

def shifted (d : ℝ) (p q : B → ℂ) :=
  p + (-((1+d:ℝ):ℂ)*ip q p) • q

set_option maxHeartbeats 800000 in
lemma exchange_redistribute (d : ℝ) (p q f : B → ℂ) (z : B × B) :
    d*realElem p f z + realElem (shifted d p q) f z =
      (d*(1+d)*‖ip q p‖^2)*realElem q f z + (1+d)*realElem (remnant p q) f z := by
  have eq : (d:ℂ)*elem p f z + elem (shifted d p q) f z =
      ((d*(1+d)*‖ip q p‖^2:ℝ):ℂ)*elem q f z +
        ((1+d:ℝ):ℂ)*elem (remnant p q) f z := by
    rw [Complex.sq_norm,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    simp only [elem,shifted,remnant,div_eq_mul_inv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      star_mul,star_add,star_neg,Complex.star_def,Complex.conj_ofReal,map_one,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  have h := congrArg Complex.re eq
  simp only [Complex.add_re,Complex.re_ofReal_mul] at h
  exact h

set_option maxHeartbeats 800000 in
lemma transfer {p q f : B → ℂ} {d : ℝ} (hd : 0 < d)
    (ha : ‖ip q p‖^2 ≤ 1) (hq : 0 ≤ exchange q f)
    (hs : 0 ≤ exchange (shifted d p q) f)
    (hp : Integrable (realElem p f) dv) (hg : Integrable (realElem q f) dv)
    (hu : Integrable (realElem (remnant p q) f) dv)
    (hv : Integrable (realElem (shifted d p q) f) dv) :
    exchange p f ≤ (1+d)*exchange q f + (1+1/d)*exchange (remnant p q) f := by
  have eq : d * exchange p f + exchange (shifted d p q) f =
      (d*(1+d)*‖ip q p‖^2)*exchange q f + (1+d)*exchange (remnant p q) f := by
    unfold exchange
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hp.const_mul _) hv, ← integral_add (hg.const_mul _) (hu.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall (exchange_redistribute d p q f))
  have hu' := mul_le_mul_of_nonneg_left ha
    (mul_nonneg (by positivity : 0 ≤ d*(1+d)) hq)
  field_simp
  linarith only [eq,hu',hs]

end XYoung

section XArithmetic

def extra (Z : ℕ) : ℝ := if Z = 2 then 1/25 else 1/5

lemma extra_pos (Z : ℕ) : 0 < extra Z := by unfold extra;split <;> norm_num

set_option maxHeartbeats 800000 in
lemma expense (Z : ℕ) (hz : 2 ≤ Z) (b m r a t u v y : ℝ) (hb : 0 ≤ b)
    (hm : m ≤ 16*b) (hr : 0 ≤ r)
    (hs : 22/100 * (r+a) ≤ b + 107/1000 * r + 9*t)
    (he : u ≤ 1/5*r + 81/200*a + 10*t)
    (ht : t ≤ (radius Z:ℝ)^2*m)
    (hv : v ≤ (radius Z:ℝ)^2*(30*b))
    (hy : y ≤ (1+extra Z)*u + (1+1/extra Z)*v) :
    y ≤ Z*b := by
  by_cases h : Z = 2
  · subst Z
    norm_num [radius,extra] at ht hv hy ⊢
    linarith only [hb,hm,hr,hs,he,ht,hv,hy]
  have hz' : (3:ℝ) ≤ Z := by exact_mod_cast (show 3 ≤ Z by omega)
  norm_num [radius,extra,h] at ht hv hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz' hb)
  linarith only [hb,hm,hr,hs,he,ht,hv,hy]

end XArithmetic

section XArgument

/-- The three routine properties of a Coulomb exchange form on a pair
of admissible orbitals, supplied by the parent reduction. -/
def ExchangeDomain (u f : B → ℂ) :=
  MemLp u 2 ∧ Integrable (directElem u f) dv ∧ 0 ≤ exchange u f

set_option maxHeartbeats 800000 in
lemma exchange_error {c b : ℝ} (hc : 0 < c) {u f : B → ℂ} {k : DC} (hf : Spin f k)
    (h : Translated c f k) (hu : ExchangeDomain u f) (hb : M u ≤ b^2) :
    exchange u f / c ≤ b^2*(30*bigB c f k) := by
  have hh := hf.floor hc
  have hn : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
  have hp : 0 ≤ bigB c f k := by linarith only [hh,hn]
  have he := (exchange_le hu.1 hf.m hu.2.1).trans
    (direct_le hu.1 hu.2.1 (translated_bound hc hf h))
  rw [div_le_iff₀ hc]
  refine he.trans (le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) (le_of_eq ?_))
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma passed (Z : ℕ) (hl : 2 ≤ Z) (hu : Z ≤ 34) {w : ℝ} {p f : B → ℂ} {k : DC}
    (q : Wave) (hq : Placed Z (chosen Z) q.u w) (hf : Spin f k) (hc : Translated Z f k)
    (hn : ip p p = 1) (ho : ip p f = 0)
    (hclose : 1 - ‖ip (complexify q) p‖^2 ≤ (radius Z:ℝ)^2)
    (hp : ExchangeDomain p f) (hqf : ExchangeDomain (complexify q) f)
    (hh : ∀ r : ℂ, ExchangeDomain (p+r • complexify q) f) :
    exchange p f ≤ (Z:ℝ)^2 * bigB Z f k := by
  have hz := hq.hc
  have hv := good_all Z hl hu
  obtain ⟨r,a,hr,_,hs,he⟩ := complex_estimate q hq hv.2.2.2 hv.2.2.1 hf
  have hnq : ip (complexify q) (complexify q) = 1 := real_normal q hq.mass_one
  have hm : M (complexify q) = 1 := by rw [← self_mass,hnq,Complex.one_re]
  have hmp : M p = 1 := by rw [← self_mass,hn,Complex.one_re]
  have ht := leakage hp.1 hqf.1 hf.m hn hm ho hclose
  have hab := ip_cs hqf.1 hp.1
  rw [hm,hmp,one_mul] at hab
  have hsmall : M (remnant p (complexify q)) ≤ (radius Z:ℝ)^2 := by
    rw [remnant_mass hp.1 hqf.1 hnq,hmp]
    exact hclose
  have hu' : ExchangeDomain (remnant p (complexify q)) f := hh _
  have hd : ExchangeDomain (shifted (extra Z) p (complexify q)) f := hh _
  have hv' := exchange_error hz hf hc hu' hsmall
  have ht' := transfer (extra_pos Z) hab hqf.2.2 hd.2.2 (elem_int hp.1 hf.m hp.2.1).re
    (elem_int hqf.1 hf.m hqf.2.1).re (elem_int hu'.1 hf.m hu'.2.1).re
    (elem_int hd.1 hf.m hd.2.1).re
  have ht'' := div_le_div_of_nonneg_right ht' hz.le
  rw [add_div,mul_div_assoc,mul_div_assoc (1+1/extra Z)] at ht''
  have hfloor := hf.floor hz
  have hm' : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ bigB Z f k := by linarith only [hfloor,hm']
  have hx := expense Z hl _ _ _ _ _ _ _ _ hb hfloor hr hs he ht hv' ht''
  rw [div_le_iff₀ hz] at hx
  exact hx.trans_eq (by ring)

set_option maxHeartbeats 800000 in
lemma main_estimate (Z : ℕ) (hl : 2 ≤ Z) (hu : Z ≤ 34) (hp : SuppliesPotential Z)
    {p f : B → ℂ} {g k : DC} (hs : Spin p g) (hf : Spin f k) (hc : Translated Z f k)
    (hn : ip p p = 1) (ho : ip p f = 0)
    (hmin : ∀ q : Wave, mass q = 1 → 2*oneBody Z p g + direct p p / (Z:ℝ)^2 ≤
      2*oneBody Z (complexify q) (derivativeC q) + direct (complexify q) (complexify q)/(Z:ℝ)^2)
    (hpos : ∀ q : Wave, 2*direct p (complexify q) ≤ direct p p + direct (complexify q) (complexify q))
    (he : ExchangeDomain p f) (heq : ∀ q, ExchangeDomain (complexify q) f)
    (hcomb : ∀ q (r : ℂ), ExchangeDomain (p+r • complexify q) f) :
    exchange p f ≤ (Z:ℝ)^2 * bigB Z f k := by
  obtain ⟨q,s,w,μ,γ,hq,hg,ht,hu',hh⟩ := locate Z hl hu hp
  have hd := div_le_div_of_nonneg_right (hpos q) (sq_nonneg (Z:ℝ))
  have he' := hmin q hq.mass_one
  rw [real_cost,direct_self Z q s ht] at he'
  rw [add_div,mul_div_assoc,direct_self Z q s ht,direct_eq Z q s ht] at hd
  have hb : oneBody Z p g + (∫ x, s.v x * ‖p x‖^2) ≤ μ := by
    linarith only [hd,he',hu']
  have hm : M p = 1 := by rw [← self_mass,hn,Complex.one_re]
  exact passed Z hl hu q hq hf hc hn ho (hs.proximity s q hg hm hb hh) he (heq q) (hcomb q)

end XArgument

end HeliumExchange
end

section ApplyGap

open MeasureTheory HydrogenGap
open OMA.S_helium_hartree_fock_ground_state_unique
open OMA.R_helium_hartree_fock_ground_state_unique_R1
open ClosedShellGap

theorem helium_spectral : ClosedShellGap.H1 := by
  unfold ClosedShellGap.H1
  intro V Z hZ _ u
  have hc : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hu : u = orbital Z := by
    funext x
    rw [orbital, ground_eq]
    rfl
  rw [hu]
  obtain ⟨hm, hn⟩ := orbital_normal Z hc
  refine ⟨hm, hn, ?_⟩
  intro f hf
  obtain ⟨hf, g, hg, ag⟩ := hf
  have hw := (coulomb_grad_bound (f := f) (g := g) ⟨hf, hg, ag⟩ 0).1
  simp only [sub_zero] at hw
  rw [he_dir hf hg ag]
  simp_rw [inner2, he_L_real]
  exact hydrogen_gap Z hc hf hg hw ag

end ApplyGap

open MeasureTheory HydrogenGap MinLocalization
open OMA.S_helium_hartree_fock_ground_state_unique
open OMA.R_helium_hartree_fock_ground_state_unique_R1
open ClosedShellGap

namespace MinLocalization

lemma complex_domain (w : Wave) :
    OMA.S_helium_hartree_fock_ground_state_unique.H1 (complexify w) :=
  ⟨w.ok.m.ofReal,derivativeC w,fun j => (w.ok.d j).ofReal,real_weak w⟩

set_option maxHeartbeats 800000 in
lemma supply_all (c : ℝ) : SuppliesPotential c := by
  apply supplies
  intro w
  let f := complexify w
  let g := derivativeC w
  have hm : MemLp f 2 := w.ok.m.ofReal
  have hg : ∀ j, MemLp (g j) 2 := fun j => (w.ok.d j).ofReal
  refine ⟨Real.sqrt (∑ j, ∫ x, ‖g j x‖^2) * Real.sqrt (∫ x, ‖f x‖^2),?_⟩
  intro x
  have h := (coulomb_grad_bound (f := f) (g := g) ⟨hm,hg,real_weak w⟩ x).2
  apply le_trans (le_of_eq ?_) h
  simp only [f,complexify,Complex.norm_real,Real.norm_eq_abs,sq_abs,crossPot,dist_eq_norm]
  simp only [sq]

set_option maxHeartbeats 800000 in
lemma density_comparison (p q : E3 → ℂ)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hq : OMA.S_helium_hartree_fock_ground_state_unique.H1 q) :
    2 * direct p q ≤ direct p p + direct q q := by
  have hi : ∀ f g, OMA.S_helium_hartree_fock_ground_state_unique.H1 f →
      OMA.S_helium_hartree_fock_ground_state_unique.H1 g →
      Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2)
        (volume.prod volume) := by
    intro f g hf hg
    obtain ⟨hg, k, hk, hgk⟩ := hg
    exact coulomb_prod_integrable_sq (gv := k) hf.1 ⟨hg,hk,hgk⟩
  obtain ⟨K,hK,hn,h⟩ := he_riesz
  exact direct_positive K p q
    (cast_square K p p (he_Kpair hi K hK hn h p p p p hp hp hp hp))
    (cast_square K q q (he_Kpair hi K hK hn h q q q q hq hq hq hq))
    (cast_square K p q (he_Kpair hi K hK hn h p q p q hp hq hp hq))

lemma weak_cost (c : ℝ) {p : E3 → ℂ} {g : DC}
    (hp : MemLp p 2) (hg : ∀ j, MemLp (g j) 2) (ag : IsWeakGrad p g) :
    oneBody c p g =
      ((1/2:ℝ) * dirichlet p - ∫ x, c / ‖x‖ * ‖p x‖^2)/c^2 := by
  rw [he_dir hp hg ag]
  simp_rw [inner2,he_L_real]
  rfl

end MinLocalization

set_option maxHeartbeats 800000 in
theorem helium_localization : ClosedShellGap.H2 := by
  unfold ClosedShellGap.H2
  intro V ε E Z hl hu u p hp hn hmin
  have hc : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have he : u = orbital Z := by
    funext x
    rw [orbital,ground_eq]
    rfl
  have hd (w : Wave) := density_comparison p (complexify w) hp (complex_domain w)
  obtain ⟨hp,g,hg,ag⟩ := hp
  have hw := (coulomb_grad_bound (f := p) (g := g) ⟨hp,hg,ag⟩ 0).1
  simp only [sub_zero] at hw
  have hm : (∫ x, ‖p x‖^2) = 1 := by
    rw [← he_L_real]
    change (inner2 p p).re = 1
    rw [hn,Complex.one_re]
  have h := certificate Z hl hu (supply_all Z)
  have hh := variational_bound hc h hp hg hw ag hm (by
    intro w hw
    rw [weak_cost _ hp hg ag, weak_cost (p := complexify w) (g := derivativeC w) _ w.ok.m.ofReal (fun j => (w.ok.d j).ofReal)
      (real_weak w)]
    exact minimizing (hmin (complexify w) (complex_domain w) (real_normal w hw))) hd
  rw [weak_cost _ hp hg ag,unscale hc] at hh
  rw [he]
  exact hh

open HeliumExchange

namespace HeliumExchange

set_option maxHeartbeats 800000 in
lemma exchange_domain (p f : E3 → ℂ)
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p)
    (hf : OMA.S_helium_hartree_fock_ground_state_unique.H1 f) : ExchangeDomain p f := by
  have hi : ∀ u v, OMA.S_helium_hartree_fock_ground_state_unique.H1 u →
      OMA.S_helium_hartree_fock_ground_state_unique.H1 v →
      Integrable (fun z : E3 × E3 => ‖u z.1‖^2 * ‖v z.2‖^2 / dist z.1 z.2)
        (volume.prod volume) := by
    intro u v hu hv
    obtain ⟨hv,k,hk,hvk⟩ := hv
    exact coulomb_prod_integrable_sq (gv := k) hu.1 ⟨hv,hk,hvk⟩
  refine ⟨hp.1,hi _ _ hp hf,?_⟩
  obtain ⟨S,_,hS⟩ := he_coulomb_root hi p hp
  rw [exchange_eq hp.1 hf.1 (hi _ _ hp hf),← (hS f f hf hf).2]
  rw [inner2,he_L_real]
  exact integral_nonneg fun _ => sq_nonneg _

end HeliumExchange

set_option maxHeartbeats 800000 in
theorem helium_exchange : ClosedShellGap.H3 := by
  unfold ClosedShellGap.H3
  intro V ε E Z hl hu u p hp hn hmin f hf ho
  have hc : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have he : u = orbital Z := by
    funext x
    rw [orbital,ground_eq]
    rfl
  have hd (w : Wave) := density_comparison p (complexify w) hp (complex_domain w)
  have hex := exchange_domain p f hp hf
  have heq (w : Wave) := exchange_domain (complexify w) f (complex_domain w) hf
  have hcomb (w : Wave) (r : ℂ) := exchange_domain (p+r • complexify w) f
    (he_combine hp (complex_domain w) r) hf
  obtain ⟨hp,g,hg,ag⟩ := hp
  obtain ⟨hf,k,hk,ak⟩ := hf
  have hw := (coulomb_grad_bound (f := p) (g := g) ⟨hp,hg,ag⟩ 0).1
  have hwf := (coulomb_grad_bound (f := f) (g := k) ⟨hf,hk,ak⟩ 0).1
  simp only [sub_zero] at hw hwf
  have hs : Spin p g := ⟨hp,hg,hw,ag⟩
  have hs' : Spin f k := ⟨hf,hk,hwf,ak⟩
  have ht : Translated Z f k := fun x =>
    (coulomb_grad_bound_param (f := f) (g := k) ⟨hf,hk,ak⟩ x
      (show 0 < 2*(Z:ℝ) by positivity)).2
  have hh := main_estimate Z hl hu (supply_all Z) hs hs' ht hn ho (by
    intro w h
    rw [weak_cost _ hp hg ag,weak_cost (p := complexify w) (g := derivativeC w)
      _ w.ok.m.ofReal (fun j => (w.ok.d j).ofReal) (real_weak w)]
    exact minimizing (hmin (complexify w) (complex_domain w) (real_normal w h))) hd hex heq hcomb
  rw [exchange_eq hp hf hex.2.1,bigB,weak_cost _ hf hk ak] at hh
  rw [he]
  refine hh.trans_eq ?_
  change _ = ε Z f + (Z:ℝ)^2 / 8 * (inner2 f f).re +
    3*(Z:ℝ)^2/8*‖ip (orbital Z) f‖^2 + (Z:ℝ)^2/16 * (inner2 f f).re
  rw [inner2,he_L_real]
  unfold M ε
  field_simp
  ring

theorem OMA.solution : OMA.R_helium_hartree_fock_ground_state_unique_R1.H2 := by
  exact ClosedShellGap.main helium_spectral helium_localization helium_exchange
