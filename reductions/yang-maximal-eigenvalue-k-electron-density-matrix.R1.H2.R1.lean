import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1

-- Reduction yang-maximal-eigenvalue-k-electron-density-matrix.R1.H2.R1 of step yang-maximal-eigenvalue-k-electron-density-matrix.R1.H2
-- Credit: @bigdog69-lab with Codex (GPT-6)
-- Source: https://openquantumproblems.com/p/B26
-- Parent reduction: @remuonageru, lefttosolve2/open-math-agents #390963.
-- The one-particle operator notation and the Pauli calculation follow
-- that reduction. We reuse its contraction and permutation lemmas.
-- The critical equations and the additive identity for one-particle
-- densities are motivated by D. Gallardo Loya, equations (5.1)-(5.2),
-- github.com/DGallardoL/yang-conjecture, paper/yang.pdf.
-- The contraction of an odd input with the other input vanishes as
-- in the exterior-algebra argument there. We work with coefficient
-- arrays throughout and prove the identities for arbitrary odd cuts.

/-!
# Critical triples for the odd alternating-product bound

Maximize the norm of the signed product over two coefficient balls.
At a nonzero maximum the normalized output, written in conjugate
coordinates as z, contracts in the two directions to s times the
conjugates of the unit inputs. Here s is the norm of the signed
product divided by the factorial of the total degree. Both input
arrays are automatically alternating.

The projection equation can be tested against every one-body
variation of z. This gives exact addition of one-particle matrices
and a joint exclusion constraint on the inputs. Exchanging two
blocks of odd size also forces the full contraction to vanish.

It remains to bound a scalar on three classes of normalized critical
triples. H1 is the three-particle side, H2 the balanced cut of degree
at least five, and H3 the strictly unbalanced cut of degree at least
five. The hypotheses do not require a global optimality test.
-/

namespace OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H2_R1

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
open OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1 hiding H1 H2
open scoped ComplexOrder

section Compactness

/-- Compactness for the coefficient norm rather than the supremum norm. -/
lemma coefficient_ball (ι : Type) [Fintype ι] :
    IsCompact {x : ι → ℂ | ∑ i, ‖x i‖ ^ 2 ≤ 1} := by
  classical
  refine (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) ?_
  intro x hx
  change (∑ i, ‖x i‖ ^ 2) ≤ 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  have h : ‖x i‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hx
  nlinarith

lemma scale_ball {ι : Type} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) :
    ∃ (r : ℝ) (y : ι → ℂ), 0 < r ∧ r ^ 2 = (∑ i, ‖x i‖ ^ 2) ∧
      (∑ i, ‖y i‖ ^ 2) = 1 ∧ ∀ i, x i = (r : ℂ) * y i := by
  have h := length_positive hx
  let r := Real.sqrt (∑ i, ‖x i‖ ^ 2)
  have hp : 0 < r := Real.sqrt_pos.2 h
  have hs : r ^ 2 = ∑ i, ‖x i‖ ^ 2 := Real.sq_sqrt h.le
  refine ⟨r, fun i => x i / r, hp, hs, ?_, fun i => ?_⟩
  · simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.sum_div]
    rw [hs, div_self h.ne']
  · exact (mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (r : ℂ) ≠ 0)).symm

lemma critical_alignment {ι : Type} [Fintype ι] (u x : ι → ℂ) (s : ℝ) (hp : 0 < s)
    (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) (hu : ∑ i, ‖u i‖ ^ 2 ≤ s ^ 2)
    (he : ∑ i, star (x i) * u i = (s : ℂ)) :
    (∑ i, ‖x i‖ ^ 2) = 1 ∧ ∀ i, u i = (s : ℂ) * x i := by
  have h : ∑ i, (star (x i) * u i).re = s := by
    rw [← Complex.re_sum, he, Complex.ofReal_re]
  have hsub (i : ι) :
      ‖u i - (s : ℂ) * x i‖ ^ 2 =
        ‖u i‖ ^ 2 - 2 * s * (star (x i) * u i).re + s ^ 2 * ‖x i‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have heq : ∑ i, ‖u i - (s : ℂ) * x i‖ ^ 2 =
      (∑ i, ‖u i‖ ^ 2) - 2 * s * s + s ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h]
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ‖u i - (s : ℂ) * x i‖)
  have hs : (∑ i, ‖x i‖ ^ 2) = 1 := by
    apply hx.antisymm
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    nlinarith
  have hz : ∑ i, ‖u i - (s : ℂ) * x i‖ ^ 2 = 0 := by
    rw [hs] at heq
    nlinarith
  refine ⟨hs, fun i => ?_⟩
  have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
    ‖u j - (s : ℂ) * x j‖)).mp hz i (Finset.mem_univ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))

end Compactness

section Attainment

/-- A largest quotient exists, including when the bilinear map vanishes. -/
lemma attain_quotient {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : (ι → ℂ) → (κ → ℂ) → ν → ℂ)
    (hc : ∀ i, Continuous (fun z : (ι → ℂ) × (κ → ℂ) => A z.1 z.2 i))
    (hs : ∀ x y (a b : ℂ) i, A (fun k => a * x k) (fun l => b * y l) i = a * b * A x y i) :
    ∃ (x : ι → ℂ) (y : κ → ℂ), (∑ i, ‖x i‖ ^ 2) ≤ 1 ∧ (∑ j, ‖y j‖ ^ 2) ≤ 1 ∧
      ∀ u v, (∑ i, ‖A u v i‖ ^ 2) ≤
        (∑ i, ‖A x y i‖ ^ 2) * (∑ k, ‖u k‖ ^ 2) * ∑ l, ‖v l‖ ^ 2 := by
  have h := (coefficient_ball ι).prod (coefficient_ball κ)
  have ht : Continuous (fun z : (ι → ℂ) × (κ → ℂ) => ∑ i, ‖A z.1 z.2 i‖ ^ 2) :=
    continuous_finsetSum _ (fun i _ => (hc i).norm.pow 2)
  obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hxy⟩ := h.exists_isMaxOn
    ⟨(0,0), by simp⟩ ht.continuousOn
  refine ⟨x,y,hx,hy, fun u v => ?_⟩
  by_cases hu : u = 0
  · subst u
    have hz (i : ν) : A 0 v i = 0 := by
      simpa [Pi.zero_def] using hs 0 v 0 1 i
    simp [hz]
  by_cases hv : v = 0
  · subst v
    have hz (i : ν) : A u 0 i = 0 := by
      simpa [Pi.zero_def] using hs u 0 1 0 i
    simp [hz]
  obtain ⟨r,x',_,hr,hx',he⟩ := scale_ball hu
  obtain ⟨s,y',_,hs',hy',hf⟩ := scale_ball hv
  have hle : ∑ i, ‖A x' y' i‖ ^ 2 ≤ ∑ i, ‖A x y i‖ ^ 2 :=
    hxy (a := (x', y')) ⟨hx'.le,hy'.le⟩
  have had (i : ν) : A u v i = (r : ℂ) * (s : ℂ) * A x' y' i := by
    rw [funext he, funext hf, hs]
  simp_rw [had, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum, ← hr, ← hs']
  exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ r ^ 2 * s ^ 2)).trans_eq
    (by ring)

lemma sum_anti {N M : ℕ} (v : (Fin N → Fin M) → ℂ) :
    Antisymmetric (fun f : Fin N → Fin M => ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)) := by
  intro τ f
  dsimp only
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  change _ = _ * (((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) * v (f ∘ (τ * σ : Equiv.Perm (Fin N))))
  have hi : (f ∘ τ) ∘ σ = f ∘ (τ * σ : Equiv.Perm (Fin N)) := rfl
  rw [hi, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

lemma anti_star {N M : ℕ} {z : (Fin N → Fin M) → ℂ} (h : Antisymmetric z) :
    Antisymmetric (fun i => star (z i)) := by
  intro σ f
  dsimp only
  rw [h σ f, star_mul]
  simp [mul_comm]

lemma diagonal_star {ι : Type} [Fintype ι] (u : ι → ℂ) :
    ∑ i, star (u i) * u i = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := complex_length u

end Attainment

section SingularVectors

lemma functional_norm {ι : Type} [Fintype ι] (w : ι → ℂ) (s : ℝ)
    (hw : ∀ u : ι → ℂ, ‖∑ i, u i * w i‖ ^ 2 ≤ s ^ 2 * ∑ i, ‖u i‖ ^ 2) :
    ∑ i, ‖w i‖ ^ 2 ≤ s ^ 2 := by
  by_cases h : w = 0
  · subst w
    simp [sq_nonneg]
  have b := hw (fun i => star (w i))
  simp only [diagonal_star, norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs] at b
  rw [pow_two (∑ i, ‖w i‖ ^ 2)] at b
  exact le_of_mul_le_mul_right b (length_positive h)

/-- Simultaneous equality of the two dual tests gives two pointwise
singular vector equations, even if a singular value is repeated. -/
lemma singular_vectors {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : ι → κ → ℂ) (x : ι → ℂ) (y : κ → ℂ) (s : ℝ)
    (hs : 0 < s) (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) (hy : ∑ j, ‖y j‖ ^ 2 ≤ 1)
    (he : ∑ j, ∑ i, x i * P i j * y j = (s : ℂ))
    (hb : ∀ (u : ι → ℂ) (v : κ → ℂ), ‖∑ j, ∑ i, u i * P i j * v j‖ ^ 2 ≤
      s ^ 2 * (∑ i, ‖u i‖ ^ 2) * ∑ j, ‖v j‖ ^ 2) :
    (∑ i, ‖x i‖ ^ 2) = 1 ∧ (∑ j, ‖y j‖ ^ 2) = 1 ∧
      (∀ i, ∑ j, P i j * y j = (s : ℂ) * star (x i)) ∧
      (∀ j, ∑ i, x i * P i j = (s : ℂ) * star (y j)) := by
  have hl : ∑ i, ‖∑ j, P i j * y j‖ ^ 2 ≤ s ^ 2 := by
    apply functional_norm (fun i => ∑ j, P i j * y j)
    intro u
    conv_lhs => simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact (hb u y).trans (mul_le_of_le_one_right
      (by positivity : 0 ≤ s ^ 2 * ∑ i, ‖u i‖ ^ 2) hy)
  have hr : ∑ j, ‖∑ i, x i * P i j‖ ^ 2 ≤ s ^ 2 := by
    apply functional_norm (fun j => ∑ i, x i * P i j)
    intro v
    simp_rw [mul_comm (v _) (∑ _, _), Finset.sum_mul]
    exact (hb x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) hx) (by positivity))
  have l := critical_alignment _ (fun i => star (x i)) s hs
    (by simpa only [norm_star] using hx) hl (by
      simp only [star_star, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact he)
  have r := critical_alignment _ (fun j => star (y j)) s hs
    (by simpa only [norm_star] using hy) hr (by
      simp only [star_star]
      simp_rw [mul_comm (y _) (∑ _, _), Finset.sum_mul]
      exact he)
  simp only [norm_star] at l r
  exact ⟨l.1, r.1, l.2, r.2⟩

end SingularVectors

section Projection

/-- Normalize the nonzero alternating projection. Using the conjugate
coefficient array gives a bilinear pairing with no stars on the inputs. -/
lemma normalize_projection {N M : ℕ} (v a : (Fin N → Fin M) → ℂ)
    (ha : ∀ f, a f = ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)) (hn : a ≠ 0) :
    ∃ (z : (Fin N → Fin M) → ℂ) (s : ℝ),
      0 < s ∧ Antisymmetric z ∧ (∑ f, ‖z f‖ ^ 2) = 1 ∧
      (∑ f, ‖a f‖ ^ 2) = (N.factorial : ℝ) ^ 2 * s ^ 2 ∧
      (∀ w : (Fin N → Fin M) → ℂ, Antisymmetric w →
        ∑ f, w f * v f = (s : ℂ) * ∑ f, w f * star (z f)) ∧
      (∑ f, z f * v f) = (s : ℂ) := by
  obtain ⟨r,u,hr,hq,hu,he⟩ := scale_ball hn
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have ha' : Antisymmetric a := by rw [funext ha]; exact sum_anti v
  have hu' : Antisymmetric u := by
    intro σ f
    apply mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)
    rw [← he, ha' σ, he f, mul_left_comm]
  let z := fun f => star (u f)
  let s := r / (N.factorial : ℝ)
  have hz : Antisymmetric z := anti_star hu'
  have h1 : (∑ f, ‖z f‖ ^ 2) = 1 := by simp only [z, norm_star, hu]
  have h : r = (N.factorial : ℝ) * s := (mul_div_cancel₀ r hf.ne').symm
  have h2 : ∀ w : (Fin N → Fin M) → ℂ, Antisymmetric w →
      ∑ f, w f * v f = (s : ℂ) * ∑ f, w f * star (z f) := by
    intro w hw
    apply mul_left_cancel₀ (by exact_mod_cast hf.ne' : (N.factorial : ℂ) ≠ 0)
    rw [← alternating_pairing hw, ← mul_assoc,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← ha, he, mul_left_comm]
    simp only [z, star_star]
  refine ⟨z,s,div_pos hr hf,hz,h1,?_,h2,?_⟩
  · rw [← hq, ← mul_pow, ← h]
  · rw [h2 z hz, show (∑ f, z f * star (z f)) = 1 from ?_, mul_one]
    simp_rw [mul_comm (z _) (star _)]
    rw [diagonal_star, h1, Complex.ofReal_one]

lemma solve_anti {N M : ℕ} {x : (Fin N → Fin M) → ℂ} {s : ℝ}
    (hs : 0 < s) (h : Antisymmetric (fun f => (s : ℂ) * star (x f))) :
    Antisymmetric x := by
  have hc : Antisymmetric (fun f => star (x f)) := by
    intro σ f
    apply mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s : ℂ) ≠ 0)
    rw [mul_left_comm]
    exact h σ f
  simpa only [star_star] using anti_star hc

end Projection

section ExtremalReduction

/-- A critical triple suffices.  Neither input has to be assumed
alternating in the maximization. The two contractions force both. -/
lemma critical_suffices {K R M : ℕ} (c b : ℝ) (hb : 0 ≤ b)
    (step : ∀ (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ)
      (z : (Fin (K+R) → Fin M) → ℂ) (s : ℝ),
      0 < s → Antisymmetric x → Antisymmetric y → Antisymmetric z →
      (∑ I, ‖x I‖ ^ 2) = 1 → (∑ L, ‖y L‖ ^ 2) = 1 → (∑ f, ‖z f‖ ^ 2) = 1 →
      (∀ I, ∑ L, z (Fin.append I L) * y L = (s : ℂ) * star (x I)) →
      (∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L)) →
      (∀ w : (Fin (K+R) → Fin M) → ℂ, Antisymmetric w →
        ∑ f, w f * (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)) =
          (s : ℂ) * ∑ f, w f * star (z f)) →
      c * s ^ 2 ≤ b)
    (u : (Fin K → Fin M) → ℂ) (v : (Fin R → Fin M) → ℂ) (hc : 0 ≤ c) :
    let p := fun f : Fin (K + R) → Fin M => u (f ∘ Fin.castAdd R) * v (f ∘ Fin.natAdd K)
    c * (∑ f, ‖∑ σ : Equiv.Perm (Fin (K + R)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * p (f ∘ σ)‖ ^ 2) ≤
      ((K + R).factorial : ℝ) ^ 2 * (b * (∑ I, ‖u I‖ ^ 2) * ∑ L, ‖v L‖ ^ 2) := by
  let V := fun (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ)
    (f : Fin (K + R) → Fin M) => x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)
  let A := fun (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ)
    (f : Fin (K + R) → Fin M) => ∑ σ : Equiv.Perm (Fin (K+R)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * V x y (f ∘ σ)
  have hscl (x y) (a b : ℂ) (f) :
      A (fun i => a * x i) (fun j => b * y j) f = a * b * A x y f := by
    dsimp only [A,V]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨x,y,hx,hy,hm⟩ := attain_quotient A
    (by intro i; dsimp only [A,V]; fun_prop) hscl
  have bound : c * (∑ f, ‖A x y f‖ ^ 2) ≤ ((K+R).factorial : ℝ) ^ 2 * b := by
    by_cases h : A x y = 0
    · simp only [h,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow, Finset.sum_const_zero,mul_zero]
      exact mul_nonneg (sq_nonneg _) hb
    obtain ⟨z,s,hs,hz,h1,h2,h3,h4⟩ := normalize_projection (V x y) (A x y)
      (fun _ => rfl) h
    have he : ∑ L, ∑ I, x I * z (Fin.append I L) * y L = (s : ℂ) := by
      rw [pairing_as_sum]
      exact h4
    have hdual (a : (Fin K → Fin M) → ℂ) (d : (Fin R → Fin M) → ℂ) :
        ‖∑ L, ∑ I, a I * z (Fin.append I L) * d L‖ ^ 2 ≤
          s ^ 2 * (∑ I, ‖a I‖ ^ 2) * ∑ L, ‖d L‖ ^ 2 := by
      rw [pairing_as_sum]
      apply (one_mul _).symm.le.trans
      apply from_alternating hz h1 (V a d) 1 _ zero_le_one
      rw [one_mul]
      refine (hm a d).trans_eq ?_
      rw [h2]; ring
    obtain ⟨hx',hy',el,er⟩ := singular_vectors (fun I L => z (Fin.append I L))
      x y s hs hx hy he hdual
    have hax : Antisymmetric x := by
      apply solve_anti hs
      rw [← funext el]
      exact left_contraction hz y
    have hay : Antisymmetric y := by
      apply solve_anti hs
      rw [← funext er]
      exact right_contraction hz x
    rw [h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (step x y z s hs hax hay hz hx' hy' h1 el er h3) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (hm u v) hc).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (by positivity))
    (by positivity)

end ExtremalReduction

section Replacement

open Function

/-- The infinitesimal action of any one-body matrix preserves the
alternating subspace. -/
lemma one_body_action {N M : ℕ} {z : (Fin N → Fin M) → ℂ} (hz : Antisymmetric z)
    (D : Fin M → Fin M → ℂ) :
    Antisymmetric (fun f : Fin N → Fin M =>
      ∑ i, ∑ a, D (f i) a * z (update f i a)) := by
  intro σ f
  dsimp only
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← update_comp_eq_of_injective f σ.injective, hz]
  simp only [comp_apply]
  ring

lemma append_update_left {K R M : ℕ} (I : Fin K → Fin M) (L : Fin R → Fin M)
    (i : Fin K) (a : Fin M) :
    update (Fin.append I L) (Fin.castAdd R i) a = Fin.append (update I i a) L := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · by_cases h : k = i
    · subst k; simp
    · simp [update_of_ne, h]
  · have h : Fin.natAdd K k ≠ Fin.castAdd R i := by
      intro e
      have hv := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    rw [update_of_ne h, Fin.append_right, Fin.append_right]

lemma append_update_right {K R M : ℕ} (I : Fin K → Fin M) (L : Fin R → Fin M)
    (i : Fin R) (a : Fin M) :
    update (Fin.append I L) (Fin.natAdd K i) a = Fin.append I (update L i a) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have h : Fin.castAdd R k ≠ Fin.natAdd K i := by
      intro e
      have hv := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    rw [update_of_ne h, Fin.append_left, Fin.append_left]
  · by_cases h : k = i
    · subst k; simp
    · simp [update_of_ne, h]

end Replacement

section Conservation

open Function

/-- The one-particle matrix of the normalized wedge is the sum of those
of its two factors at a nonzero critical point. We test the matrix by an
arbitrary coefficient array D. Here z is conjugated as in normalize_projection.
This is the identity used in Gallardo Loya, equation (5.2). -/
lemma occupation_add {K R M : ℕ}
    {x : (Fin K → Fin M) → ℂ} {y : (Fin R → Fin M) → ℂ}
    {z : (Fin (K+R) → Fin M) → ℂ} {s : ℝ}
    (hs : 0 < s) (hz : Antisymmetric z)
    (el : ∀ I, ∑ L, z (Fin.append I L) * y L = (s : ℂ) * star (x I))
    (er : ∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L))
    (ew : ∀ w : (Fin (K+R) → Fin M) → ℂ, Antisymmetric w →
      ∑ f, w f * (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)) =
        (s : ℂ) * ∑ f, w f * star (z f))
    (D : Fin M → Fin M → ℂ) :
    (∑ f, (∑ i, ∑ a, D (f i) a * z (update f i a)) * star (z f)) =
      (∑ I, (∑ i, ∑ a, D (I i) a * star (x (update I i a))) * x I) +
      (∑ L, (∑ i, ∑ a, D (L i) a * star (y (update L i a))) * y L) := by
  let U := fun f : Fin (K+R) → Fin M => ∑ i, ∑ a, D (f i) a * z (update f i a)
  let A := fun (I : Fin K → Fin M) (L : Fin R → Fin M) =>
    ∑ i, ∑ a, D (I i) a * z (Fin.append (update I i a) L)
  let B := fun (I : Fin K → Fin M) (L : Fin R → Fin M) =>
    ∑ i, ∑ a, D (L i) a * z (Fin.append I (update L i a))
  have h (I L) : U (Fin.append I L) = A I L + B I L := by
    dsimp only [U,A,B]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, append_update_left, append_update_right]
  have ha (I) : ∑ L, x I * A I L * y L =
      (s : ℂ) * ((∑ i, ∑ a, D (I i) a * star (x (update I i a))) * x I) := by
    dsimp only [A]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, el]
    ring
  have hb (L) : ∑ I, x I * B I L * y L =
      (s : ℂ) * ((∑ i, ∑ a, D (L i) a * star (y (update L i a))) * y L) := by
    dsimp only [B]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [mul_left_comm (x _) (D _ _), ← Finset.sum_mul, ← Finset.mul_sum, er]
    ring
  apply mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s : ℂ) ≠ 0)
  rw [← ew U (one_body_action hz D), ← pairing_as_sum]
  simp_rw [h, mul_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun L I => x I * A I L * y L)]
  simp_rw [ha,hb]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

end Conservation

section Exchange

open Equiv

lemma two_block_swap {K J M : ℕ} {z : (Fin (K + (K + J)) → Fin M) → ℂ}
    (hz : Antisymmetric z) (ho : K % 2 = 1)
    (u v : Fin K → Fin M) (t : Fin J → Fin M) :
    z (Fin.append v (Fin.append u t)) = -z (Fin.append u (Fin.append v t)) := by
  let F := fun s : Finset (Fin K) =>
    Fin.append (fun j => if j ∈ s then v j else u j)
      (Fin.append (fun j => if j ∈ s then u j else v j) t)
  let l := fun i : Fin K => Fin.castAdd (K+J) i
  let r := fun i : Fin K => Fin.natAdd K (Fin.castAdd J i)
  have lr (i j : Fin K) : l i ≠ r j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [l,r,Fin.val_castAdd,Fin.val_natAdd] at hv
    omega
  have hl (i j : Fin K) (h : i ≠ j) : l i ≠ l j :=
    fun e => h (Fin.ext (congrArg (fun k : Fin (K + (K+J)) => k.val) e))
  have hr (i j : Fin K) (h : i ≠ j) : r i ≠ r j := by
    intro e
    have hv := congrArg Fin.val e
    simp only [r,Fin.val_castAdd,Fin.val_natAdd] at hv
    exact h (Fin.ext (Nat.add_left_cancel hv))
  have ex (s : Finset (Fin K)) (i : Fin K) (hi : i ∉ s) :
      F (insert i s) = F s ∘ swap (l i) (r i) := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · change F _ (l a) = F s (swap (l i) (r i) (l a))
      by_cases h : a = i
      · subst a; rw [swap_apply_left]; simp [F,l,r,hi]
      · rw [swap_apply_of_ne_of_ne (hl a i h) (lr a i)]
        simp [F,l,h]
    · refine Fin.addCases (fun a => ?_) (fun k => ?_) b
      · change F _ (r a) = F s (swap (l i) (r i) (r a))
        by_cases h : a = i
        · subst a; rw [swap_apply_right]; simp [F,l,r,hi]
        · rw [swap_apply_of_ne_of_ne (lr i a).symm (hr a i h)]
          simp [F,r,h]
      · let j' := Fin.natAdd K (Fin.natAdd K k)
        have hm : j' ≠ l i := by
          intro e
          have hv := congrArg Fin.val e
          simp only [j',l,Fin.val_castAdd,Fin.val_natAdd] at hv
          omega
        have hn : j' ≠ r i := by
          intro e
          have hv := congrArg Fin.val e
          simp only [j',r,Fin.val_castAdd,Fin.val_natAdd] at hv
          omega
        change F _ j' = F s (swap (l i) (r i) j')
        rw [swap_apply_of_ne_of_ne hm hn]
        simp [F,j']
  have hand (s : Finset (Fin K)) : z (F s) = (-1 : ℂ) ^ s.card * z (F ∅) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [ex s i hi, swap_sign hz (lr i i), ih, Finset.card_insert_of_notMem hi, pow_succ]
      ring
  have hp : (-1 : ℂ) ^ K = -1 := by
    rw [show K = 2 * (K / 2) + 1 by omega, pow_succ, pow_mul]
    norm_num
  simpa [F,hp] using hand Finset.univ

end Exchange

section ExchangeContraction

/-- An odd input annihilates the other by full contraction. This also
gives orthogonality for the balanced cut. -/
lemma odd_contract {K J M : ℕ} {z : (Fin (K + (K + J)) → Fin M) → ℂ}
    {x : (Fin K → Fin M) → ℂ} {y : (Fin (K+J) → Fin M) → ℂ} {s : ℝ}
    (hz : Antisymmetric z) (ho : K % 2 = 1) (hs : 0 < s)
    (er : ∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L))
    (t : Fin J → Fin M) :
    ∑ I, x I * star (y (Fin.append I t)) = 0 := by
  let C := fun (I A : Fin K → Fin M) =>
    x I * (x A * z (Fin.append A (Fin.append I t)))
  have h (I A) : C A I = -C I A := by
    dsimp only [C]
    rw [two_block_swap hz ho A I t]
    ring
  have he : ∑ I, ∑ A, C I A = -(∑ I, ∑ A, C I A) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun A _ => h I A
  have h0 : ∑ I, ∑ A, C I A = 0 := by linear_combination he / 2
  apply mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s : ℂ) ≠ 0)
  rw [mul_zero, Finset.mul_sum]
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_left_comm, ← er, Finset.mul_sum]

lemma odd_orthogonal {K M : ℕ} {z : (Fin (K+K) → Fin M) → ℂ}
    {x y : (Fin K → Fin M) → ℂ} {s : ℝ}
    (hz : Antisymmetric z) (ho : K % 2 = 1) (hs : 0 < s)
    (er : ∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L)) :
    ∑ I, x I * star (y I) = 0 := by
  let t : Fin 0 → Fin M := Fin.elim0
  have he (I : Fin K → Fin M) : Fin.append I t = I := by
    funext i
    exact Fin.append_left (u := I) (v := t) i
  simpa only [he] using odd_contract (J := 0) hz ho hs er t

end ExchangeContraction

section Exclusion

open Function

/-- Quadratic form version of the Pauli bound for a unit orbital.
The entire number operator is idempotent on alternating tensors. -/
lemma occupation_bound {M N : ℕ} (d : Fin M → ℂ) (hd : ∑ a, ‖d a‖ ^ 2 = 1)
    {z : (Fin N → Fin M) → ℂ} (hz : Antisymmetric z) (hu : ∑ f, ‖z f‖ ^ 2 = 1) :
    (∑ f, (∑ i, ∑ a, star (d (f i)) * d a * z (update f i a)) * star (z f)).re ≤ 1 := by
  let P := fun (i : Fin N) (u : (Fin N → Fin M) → ℂ) (f : Fin N → Fin M) =>
    star (d (f i)) * ∑ a, d a * u (update f i a)
  let W := fun f => ∑ i, P i z f
  have hsum (f) :
      (∑ i, ∑ a, star (d (f i)) * d a * z (update f i a)) = W f := by
    simp only [P,W,Finset.mul_sum,mul_assoc]
  have hp (i : Fin N) (f) : P i W f = P i z f := by
    have es : P i W f = ∑ j, P i (P j z) f := by
      dsimp only [W,P]
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [es]
    have ej (j : Fin N) : P i (P j z) f = if i = j then P i z f else 0 := by
      have e := coordinate_twice d hz i j f
      simpa only [hd,Complex.ofReal_one,one_mul] using e
    simp_rw [ej]
    simp
  have hw : ∑ f, W f * star (z f) = ((∑ f, ‖W f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← diagonal_star]
    calc
      _ = ∑ i, ∑ f, star (z f) * P i z f := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, W]
        apply Finset.sum_congr rfl
        intro f _
        rw [mul_comm]
      _ = ∑ i, ∑ f, star (P i z f) * W f := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (∑ f, star (P i z f) * W f) = ∑ f, star (z f) * P i W f from
          coordinate_adjoint d i z W]
        simp_rw [hp]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, ← star_sum,W]
  have h := cauchy_sum W (fun f => star (z f))
  simp only [hw, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_star, hu, mul_one] at h
  simp_rw [hsum]
  rw [hw, Complex.ofReal_re]
  nlinarith

end Exclusion

/-- The sum of the two input occupation matrices lies below the identity.
In this form the condition involves only x and y. -/
lemma joint_exclusion {K R M : ℕ}
    {x : (Fin K → Fin M) → ℂ} {y : (Fin R → Fin M) → ℂ}
    {z : (Fin (K+R) → Fin M) → ℂ} {s : ℝ}
    (hs : 0 < s) (hz : Antisymmetric z) (hu : ∑ f, ‖z f‖ ^ 2 = 1)
    (el : ∀ I, ∑ L, z (Fin.append I L) * y L = (s : ℂ) * star (x I))
    (er : ∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L))
    (ew : ∀ w : (Fin (K+R) → Fin M) → ℂ, Antisymmetric w →
      ∑ f, w f * (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)) =
        (s : ℂ) * ∑ f, w f * star (z f))
    (d : Fin M → ℂ) (hd : ∑ a, ‖d a‖ ^ 2 = 1) :
    ((∑ I, (∑ i, ∑ a, star (d (I i)) * d a * star (x (Function.update I i a))) * x I) +
     (∑ L, (∑ i, ∑ a, star (d (L i)) * d a * star (y (Function.update L i a))) * y L)).re ≤ 1 := by
  rw [← occupation_add hs hz el er ew (fun i a => star (d i) * d a)]
  exact occupation_bound d hd hz hu

/-- Three-particle side. The corresponding exterior-space result is
Theorem 1.2 of Gallardo Loya. -/
def H1 : Prop :=
  ∀ m n J : ℕ, 1 ≤ n → n < m → 3 + (3+J) = 2*n →
    let K := 3
    let R := 3+J
    ∀ (x : (Fin K → Fin (2*m)) → ℂ) (y : (Fin R → Fin (2*m)) → ℂ)
        (z : (Fin (K+R) → Fin (2*m)) → ℂ) (s : ℝ),
      0 < s → Antisymmetric x → Antisymmetric y → Antisymmetric z →
      (∑ I, ‖x I‖ ^ 2) = 1 → (∑ L, ‖y L‖ ^ 2) = 1 → (∑ f, ‖z f‖ ^ 2) = 1 →
      (∀ I, ∑ L, z (Fin.append I L) * y L = (s : ℂ) * star (x I)) →
      (∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L)) →
      (∀ w : (Fin (K+R) → Fin (2*m)) → ℂ, Antisymmetric w →
        ∑ f, w f * (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)) =
          (s : ℂ) * ∑ f, w f * star (z f)) →
      (∀ D : Fin (2*m) → Fin (2*m) → ℂ,
        (∑ f, (∑ i, ∑ a, D (f i) a * z (Function.update f i a)) * star (z f)) =
          (∑ I, (∑ i, ∑ a, D (I i) a * star (x (Function.update I i a))) * x I) +
          (∑ L, (∑ i, ∑ a, D (L i) a * star (y (Function.update L i a))) * y L)) →
      (∀ d : Fin (2*m) → ℂ, (∑ a, ‖d a‖ ^ 2) = 1 →
        ((∑ I, (∑ i, ∑ a, star (d (I i)) * d a * star (x (Function.update I i a))) * x I) +
         (∑ L, (∑ i, ∑ a, star (d (L i)) * d a * star (y (Function.update L i a))) * y L)).re ≤ 1) →
      (∀ t : Fin J → Fin (2*m), ∑ I, x I * star (y (Fin.append I t)) = 0) →
      ((2*n).choose K : ℝ) * s ^ 2 ≤ yangBound m n (K/2) false

/-- Equal odd degrees, with an orthonormal pair of input tensors. -/
def H2 : Prop :=
  ∀ m n K : ℕ, 1 ≤ n → n < m → K + K = 2*n → 5 ≤ K → K % 2 = 1 →
    let R := K
    ∀ (x : (Fin K → Fin (2*m)) → ℂ) (y : (Fin R → Fin (2*m)) → ℂ)
        (z : (Fin (K+R) → Fin (2*m)) → ℂ) (s : ℝ),
      0 < s → Antisymmetric x → Antisymmetric y → Antisymmetric z →
      (∑ I, ‖x I‖ ^ 2) = 1 → (∑ L, ‖y L‖ ^ 2) = 1 → (∑ f, ‖z f‖ ^ 2) = 1 →
      (∀ I, ∑ L, z (Fin.append I L) * y L = (s : ℂ) * star (x I)) →
      (∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L)) →
      (∀ w : (Fin (K+R) → Fin (2*m)) → ℂ, Antisymmetric w →
        ∑ f, w f * (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)) =
          (s : ℂ) * ∑ f, w f * star (z f)) →
      (∀ D : Fin (2*m) → Fin (2*m) → ℂ,
        (∑ f, (∑ i, ∑ a, D (f i) a * z (Function.update f i a)) * star (z f)) =
          (∑ I, (∑ i, ∑ a, D (I i) a * star (x (Function.update I i a))) * x I) +
          (∑ L, (∑ i, ∑ a, D (L i) a * star (y (Function.update L i a))) * y L)) →
      (∀ d : Fin (2*m) → ℂ, (∑ a, ‖d a‖ ^ 2) = 1 →
        ((∑ I, (∑ i, ∑ a, star (d (I i)) * d a * star (x (Function.update I i a))) * x I) +
         (∑ L, (∑ i, ∑ a, star (d (L i)) * d a * star (y (Function.update L i a))) * y L)).re ≤ 1) →
      (∑ I, x I * star (y I) = 0) →
      ((2*n).choose K : ℝ) * s ^ 2 ≤ yangBound m n (K/2) false

/-- Unequal odd degrees with smaller side at least five. Full contraction
of the larger input against the smaller input vanishes in every component. -/
def H3 : Prop :=
  ∀ m n K J : ℕ, 1 ≤ n → n < m → K + (K+J) = 2*n → 5 ≤ K → 2 ≤ J → K % 2 = 1 →
    let R := K+J
    ∀ (x : (Fin K → Fin (2*m)) → ℂ) (y : (Fin R → Fin (2*m)) → ℂ)
        (z : (Fin (K+R) → Fin (2*m)) → ℂ) (s : ℝ),
      0 < s → Antisymmetric x → Antisymmetric y → Antisymmetric z →
      (∑ I, ‖x I‖ ^ 2) = 1 → (∑ L, ‖y L‖ ^ 2) = 1 → (∑ f, ‖z f‖ ^ 2) = 1 →
      (∀ I, ∑ L, z (Fin.append I L) * y L = (s : ℂ) * star (x I)) →
      (∀ L, ∑ I, x I * z (Fin.append I L) = (s : ℂ) * star (y L)) →
      (∀ w : (Fin (K+R) → Fin (2*m)) → ℂ, Antisymmetric w →
        ∑ f, w f * (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)) =
          (s : ℂ) * ∑ f, w f * star (z f)) →
      (∀ D : Fin (2*m) → Fin (2*m) → ℂ,
        (∑ f, (∑ i, ∑ a, D (f i) a * z (Function.update f i a)) * star (z f)) =
          (∑ I, (∑ i, ∑ a, D (I i) a * star (x (Function.update I i a))) * x I) +
          (∑ L, (∑ i, ∑ a, D (L i) a * star (y (Function.update L i a))) * y L)) →
      (∀ d : Fin (2*m) → ℂ, (∑ a, ‖d a‖ ^ 2) = 1 →
        ((∑ I, (∑ i, ∑ a, star (d (I i)) * d a * star (x (Function.update I i a))) * x I) +
         (∑ L, (∑ i, ∑ a, star (d (L i)) * d a * star (y (Function.update L i a))) * y L)).re ≤ 1) →
      (∀ t : Fin J → Fin (2*m), ∑ I, x I * star (y (Fin.append I t)) = 0) →
      ((2*n).choose K : ℝ) * s ^ 2 ≤ yangBound m n (K/2) false

theorem main : H1 → H2 → H3 → OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1.H2 := by
  intro hthree hbal hunbal m n K R hn hm he hk hr ho u v _ _
  have hp : 0 ≤ yangBound m n (K / 2) false := by
    simp only [yangBound, Bool.false_eq_true, ↓reduceIte]
    positivity
  refine critical_suffices _ _ hp ?_ u v (by positivity)
  intro x y z s hs hx hy hz hu hv hw el er ew
  have hadd := occupation_add hs hz el er ew
  have hcap := joint_exclusion hs hz hw el er ew
  by_cases h3 : K = 3
  · subst K
    obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact hthree m n J hn hm he x y z s hs hx hy hz hu hv hw el er ew hadd hcap
      (odd_contract hz ho hs er)
  have h5 : 5 ≤ K := by omega
  rcases hr.eq_or_lt with eq | lt
  · subst R
    exact hbal m n K hn hm he h5 ho x y z s hs hx hy hz hu hv hw el er ew hadd hcap
      (odd_orthogonal hz ho hs er)
  · obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact hunbal m n K J hn hm he h5 (by omega) ho x y z s hs hx hy hz hu hv hw el er ew
      hadd hcap (odd_contract hz ho hs er)

end OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H2_R1
