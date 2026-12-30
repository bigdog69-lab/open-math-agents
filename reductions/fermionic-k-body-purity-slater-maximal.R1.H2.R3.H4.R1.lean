import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3

/-!
# Balanced fermionic purity at a first failing dimension
@bigdog69-lab with OpenAI Codex (GPT-6), December 2026.

For a normalized maximizing state, expand the quartic functional
along real and imaginary perturbations. Swapping the two equal
blocks turns the transition term into a second density overlap.
This gives the spectral constraint in H4. A separate first variation
against the part containing one fixed orbital gives an exact loss
identity. Deleting that orbital in the first failing dimension gives
the other constraint in H4. Neither calculation assumes uniqueness.

H1 to H3 use the signed row test of the parent R1.H2.R3 and the
conventions of R1 by @mrjohnson27. The certificates and recurrence
are available with independent arithmetic checks at
https://github.com/bigdog69-lab/open-math-agents/tree/0307459f2365cc59b442b51f40c016601084e3c0/research/chemistry/purity/middle145
-/

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

lemma astate_smul {n : ℕ} {u : (Fin n → Fin d) → ℂ}
    (ha : Antisymmetric u) (t : ℝ) :
    Antisymmetric (fun i => (t:ℂ) * u i) := by
  intro σ f
  dsimp only
  rw [ha]
  ring

lemma mass_smul {α : Type*} [Fintype α] (u : α → ℂ) (t : ℝ) :
    (∑ i, ‖(t:ℂ)*u i‖^2) = t^2 * ∑ i, ‖u i‖^2 := by
  simp [mul_pow,Finset.mul_sum,Complex.norm_real,Real.norm_eq_abs]

lemma scale_state (u : (Fin (k+R) → Fin d) → ℂ) (t : ℝ) :
    purity (k:=k) (R:=R) (fun i => (t:ℂ)*u i) = (t^2)^2 * purity u := by
  have gram (i j : Fin k → Fin d) :
      rdm (k:=k) (R:=R) (fun i => (t:ℂ)*u i) i j = ((t^2:ℝ):ℂ) * rdm u i j := by
    simp only [rdm,Finset.mul_sum,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
    apply Finset.sum_congr rfl
    intro z _
    ring
  unfold purity
  simp_rw [gram]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mass_smul (fun j => rdm u i j) (t^2)

lemma dominate (u : (Fin (k+R) → Fin d) → ℂ)
    (h : ∀ w : (Fin (k+R) → Fin d) → ℂ, Antisymmetric w →
      (∑ i, ‖w i‖^2) = 1 → purity w ≤ purity u)
    (v : (Fin (k+R) → Fin d) → ℂ) (hv : Antisymmetric v) :
    purity v ≤ purity u * (∑ i, ‖v i‖^2)^2 := by
  classical
  let m := ∑ i, ‖v i‖^2
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _=>sq_nonneg _
  rcases hm.eq_or_lt with hz|hp
  · have he : v=0 := by
      ext i
      have hle : ‖v i‖^2 ≤ m := Finset.single_le_sum (f:=fun j=>‖v j‖^2)
        (fun j _ => sq_nonneg _) (mem_univ i)
      have hvi : ‖v i‖^2=0 := le_antisymm (hz ▸ hle) (sq_nonneg _)
      simpa using hvi
    rw [he]
    simp [purity,rdm]
  let t := (Real.sqrt m)⁻¹
  have ht : t^2 = m⁻¹ := by rw [show t=(Real.sqrt m)⁻¹ from rfl,inv_pow,Real.sq_sqrt hm]
  have hnorm : (∑ i, ‖(t:ℂ)*v i‖^2)=1 := by
    rw [mass_smul,ht]
    exact inv_mul_cancel₀ hp.ne'
  have hh := h _ (astate_smul hv t) hnorm
  rw [scale_state,ht,inv_pow,←div_eq_inv_mul] at hh
  exact (div_le_iff₀ (sq_pos_of_pos hp)).mp hh

theorem maximum (v : (Fin (k+R) → Fin d) → ℂ) (hv : Antisymmetric v)
    (hvn : (∑ i, ‖v i‖^2)=1) :
    ∃ u : (Fin (k+R) → Fin d) → ℂ, Antisymmetric u ∧ (∑ i, ‖u i‖^2)=1 ∧
      purity v ≤ purity u ∧ ∀ w : (Fin (k+R) → Fin d) → ℂ, Antisymmetric w →
        purity w ≤ purity u * (∑ i, ‖w i‖^2)^2 := by
  classical
  let V := (Fin (k+R) → Fin d) → ℂ
  let C : Set V := {u | Antisymmetric u ∧ (∑ i, ‖u i‖^2)=1}
  have ha : IsClosed {u : V | Antisymmetric u} := by
    simp only [Antisymmetric,Set.ofPred_forall]
    exact isClosed_iInter fun σ => isClosed_iInter fun i =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have hn : IsClosed {u : V | (∑ i, ‖u i‖^2)=1} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have hc : IsClosed C := ha.inter hn
  have hb : C ⊆ Metric.closedBall (0:V) 1 := by
    intro u hu
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖u i‖^2 ≤ ∑ j, ‖u j‖^2 :=
      Finset.single_le_sum (f:=fun j=>‖u j‖^2) (fun j _=>sq_nonneg _) (mem_univ i)
    rw [hu.2] at hle
    nlinarith
  have hcmp : IsCompact C := (isCompact_closedBall (0:V) 1).of_isClosed_subset hc hb
  have cp : Continuous (fun u : V => purity (k:=k) (R:=R) u) := by
    unfold purity rdm
    fun_prop
  have hvC : v ∈ C := ⟨hv,hvn⟩
  obtain ⟨u,hu,hm⟩ := hcmp.exists_isMaxOn ⟨v,hvC⟩ cp.continuousOn
  refine ⟨u,hu.1,hu.2,hm hvC,?_⟩
  exact dominate u (fun w hw hn=>hm ⟨hw,hn⟩)

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

lemma real_square (a b : ℂ) (t : ℝ) :
    ‖a + (t:ℂ)*b‖ ^ 2 =
      ‖a‖^2 + t * (2*(a * star b).re) + t^2 * ‖b‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

lemma mass_add {α : Type*} [Fintype α] (u v : α → ℂ) (t : ℝ) :
    (∑ i, ‖u i + (t:ℂ)*v i‖ ^ 2) = (∑ i, ‖u i‖^2) +
      t * (∑ i, 2*(u i * star (v i)).re) + t^2*(∑ i, ‖v i‖^2) := by
  simp only [real_square,Finset.sum_add_distrib,Finset.mul_sum]

lemma even_pair (A B C : ℂ) (t : ℝ) :
    ‖A + (t:ℂ) * B + (t:ℂ)^2 * C‖^2 +
    ‖A + ((-t:ℝ):ℂ) * B + ((-t:ℝ):ℂ)^2 * C‖^2 =
    2*‖A‖^2 + 2*t^2*(2*(A * star C).re + ‖B‖^2) + 2*t^4*‖C‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,← Complex.ofReal_pow]
  ring

lemma rdm_add (u v : (Fin (k+R) → Fin d) → ℂ) (t : ℝ)
    (i j : Fin k → Fin d) :
    rdm (k:=k) (R:=R) (fun f => u f + (t:ℂ) * v f) i j =
      rdm u i j + (t:ℂ)*(∑ l : Fin R → Fin d,
        (v (Fin.append i l) * star (u (Fin.append j l)) +
        u (Fin.append i l) * star (v (Fin.append j l)))) +
        (t:ℂ)^2 * rdm v i j := by
  simp only [rdm,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

lemma purity_even (u v : (Fin (k+R) → Fin d) → ℂ) (t : ℝ) :
    purity (k:=k) (R:=R) (fun f => u f + (t:ℂ)*v f) +
    purity (k:=k) (R:=R) (fun f => u f + ((-t:ℝ):ℂ)*v f) =
      2*purity (k:=k) (R:=R) u + 2*t^2 * (∑ i, ∑ j, (2*(rdm (k:=k) (R:=R) u i j * star (rdm v i j)).re +
        ‖∑ l : Fin R → Fin d, (v (Fin.append i l)*star (u (Fin.append j l)) +
          u (Fin.append i l)*star (v (Fin.append j l)))‖^2)) + 2*t^4*purity (k:=k) (R:=R) v := by
  simp only [purity,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rdm_add,rdm_add]
  exact even_pair _ _ _ t

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

lemma astate_add {n : ℕ} {u v : (Fin n → Fin d) → ℂ} (hu : Antisymmetric u)
    (hv : Antisymmetric v) (t : ℝ) :
    Antisymmetric (fun i => u i + (t:ℂ) * v i) := by
  intro σ f
  dsimp only
  rw [hu,hv]
  ring

lemma scalar_second (a b d q z : ℝ)
    (h : ∀ t : ℝ, 2*a + 2*t^2*q + 2*t^4*z ≤
      a*(1+t*d+t^2*b)^2 + a*(1+(-t)*d+(-t)^2*b)^2) :
    q ≤ a*(2*b+d^2) := by
  by_contra! hc
  let x := q-a*(2*b+d^2)
  let y := |a*b^2-z|+1
  have hx : 0 < x := sub_pos.mpr hc
  have hy : 0 < y := by unfold y; positivity
  let t := Real.sqrt (x/y)
  have ht : 0 < t^2 := by rw [Real.sq_sqrt (div_pos hx hy).le]; exact div_pos hx hy
  have hle : x ≤ t^2*(a*b^2-z) := by
    apply (mul_le_mul_iff_right₀ ht).mp
    unfold x
    linarith only [h t]
  have hlt : a*b^2-z < y := (le_abs_self _).trans_lt (lt_add_one _)
  have hh := hle.trans_lt (mul_lt_mul_of_pos_left hlt ht)
  rw [Real.sq_sqrt (div_pos hx hy).le,div_mul_cancel₀ _ hy.ne'] at hh
  exact lt_irrefl x hh

theorem second {u : (Fin (k+R) → Fin d) → ℂ} (hu : Antisymmetric u)
    (hn : (∑ i, ‖u i‖^2)=1)
    (h : ∀ w : (Fin (k+R) → Fin d) → ℂ, Antisymmetric w →
        purity w ≤ purity u * (∑ i, ‖w i‖^2)^2)
    (v : (Fin (k+R) → Fin d) → ℂ) (hv : Antisymmetric v) :
    (∑ i, ∑ j, (2*(rdm (k:=k) (R:=R) u i j * star (rdm v i j)).re +
        ‖∑ l : Fin R → Fin d, (v (Fin.append i l)*star (u (Fin.append j l)) +
          u (Fin.append i l)*star (v (Fin.append j l)))‖^2)) ≤
      purity u * (2*(∑ i, ‖v i‖^2)+(∑ i, 2*(u i * star (v i)).re)^2) := by
  apply scalar_second _ _ _ _ (purity (k:=k) (R:=R) v)
  intro t
  rw [←purity_even]
  have ht (s : ℝ) := h _ (astate_add hu hv s)
  simp only [mass_add,hn] at ht
  exact add_le_add (ht t) (ht (-t))

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

lemma flip_both {u : (Fin (k+k) → Fin d) → ℂ} (hu : Antisymmetric u)
    (i x y : Fin k → Fin d) :
    u (Fin.append i x) * star (u (Fin.append i y)) =
      u (Fin.append x i) * star (u (Fin.append y i)) := by
  exact FermionFirstContraction.before_pair u hu i x y

lemma blocks {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    ∑ i, ∑ j, ∑ l, ∑ m, F i j l m = ∑ l, ∑ m, ∑ i, ∑ j, F i j l m := by
  have e := Finset.sum_comm (s:=@Finset.univ (α × α) _) (t:=@Finset.univ (α × α) _)
    (f:=fun i j=>F i.1 i.2 j.1 j.2)
  simpa only [Fintype.sum_prod_type] using e

lemma square_re (z : ℂ) : ‖z‖^2 = (z * star z).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

lemma transition {u v : (Fin (k+k) → Fin d) → ℂ} (hu : Antisymmetric u)
    (hv : Antisymmetric v) :
    (∑ i : Fin k → Fin d, ∑ j : Fin k → Fin d,
      ‖∑ l : Fin k → Fin d, u (Fin.append i l)*star (v (Fin.append j l))‖^2) =
    ∑ i, ∑ j, (rdm u i j * star (rdm v i j)).re := by
  simp only [square_re,rdm,star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,Complex.re_sum]
  rw [blocks]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← flip_both hu i l m, ← flip_both hv j l m]
  simp only [star_mul,star_star]
  congr 1
  ring

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

lemma phase_state {n : ℕ} {v : (Fin n → Fin d) → ℂ} (hv : Antisymmetric v) :
    Antisymmetric (fun i => Complex.I * v i) := by
  intro σ f
  dsimp only
  rw [hv]
  ring

lemma phase_mass {α : Type*} [Fintype α] (v : α → ℂ) :
    (∑ i, ‖Complex.I * v i‖^2) = ∑ i, ‖v i‖^2 := by
  simp

lemma phase_rdm (v : (Fin (k+R) → Fin d) → ℂ) (i j : Fin k → Fin d) :
    rdm (k:=k) (R:=R) (fun z => Complex.I * v z) i j = rdm v i j := by
  simp only [rdm]
  apply sum_congr rfl
  intro l _
  simp only [star_mul,Complex.star_def,Complex.conj_I]
  linear_combination -v (Fin.append i l) * conj (v (Fin.append j l)) * Complex.I_sq

lemma phase_overlap {α : Type*} [Fintype α] (u v : α → ℂ) :
    (∑ i, 2*(u i * star (v i)).re)^2 +
      (∑ i, 2*(u i * star (Complex.I * v i)).re)^2 =
      4*‖∑ i, u i * star (v i)‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    star_mul,Complex.star_def,Complex.conj_I,←mul_assoc,mul_neg,Complex.neg_re,
    Complex.mul_I_re,neg_neg,←Finset.mul_sum]
  ring

lemma phase_sq (x y : ℂ) :
    ‖x + y‖^2 + ‖Complex.I*x - Complex.I*y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.I_mul_re,Complex.I_mul_im]
  ring

lemma phase_sums {α : Type*} [Fintype α] (a b c d : α → ℂ) :
    ‖∑ l, (a l * star (b l) + c l * star (d l))‖^2 +
    ‖∑ l, (Complex.I*a l * star (b l) + c l * star (Complex.I*d l))‖^2 =
    2*‖∑ l, a l * star (b l)‖^2 + 2*‖∑ l, c l * star (d l)‖^2 := by
  rw [sum_add_distrib,sum_add_distrib,←phase_sq,Finset.mul_sum,Finset.mul_sum]
  have e : (∑ l, Complex.I*a l * star (b l)) = ∑ l, Complex.I * (a l * star (b l)) :=
    sum_congr rfl (fun _ _=>mul_assoc _ _ _)
  rw [e,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 4
  apply sum_congr rfl
  intro i _
  simp only [star_mul,Complex.star_def,Complex.conj_I]
  ring

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

lemma pair_symm (u v : (Fin (k+k) → Fin d) → ℂ) :
    (∑ i, ∑ j, (rdm v i j * star (rdm u i j)).re) = (∑ i, ∑ j, (rdm (k:=k) (R:=k) u i j * star (rdm v i j)).re) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

lemma quad_phase {u v : (Fin (k+k) → Fin d) → ℂ} (hu : Antisymmetric u) (hv : Antisymmetric v) :
    (∑ i, ∑ j, (2*(rdm (k:=k) (R:=k) u i j * star (rdm v i j)).re +
        ‖∑ l : Fin k → Fin d, (v (Fin.append i l)*star (u (Fin.append j l)) +
          u (Fin.append i l)*star (v (Fin.append j l)))‖^2)) + (∑ i, ∑ j, (2*(rdm (k:=k) (R:=k) u i j * star (rdm (fun f=>Complex.I * v f) i j)).re +
        ‖∑ l : Fin k → Fin d, ((Complex.I * v (Fin.append i l))*star (u (Fin.append j l)) +
          u (Fin.append i l)*star ((Complex.I * v (Fin.append j l))))‖^2)) =
    8*(∑ i, ∑ j, (rdm (k:=k) (R:=k) u i j * star (rdm v i j)).re) := by
  simp only [phase_rdm,←Finset.sum_add_distrib]
  have per (i j : Fin k → Fin d) :=
    phase_sums (fun l => v (Fin.append i l)) (fun l => u (Fin.append j l))
      (fun l => u (Fin.append i l)) (fun l => v (Fin.append j l))
  have separate (r a b : ℝ) : 2*r+a+(2*r+b) = 4*r+(a+b) := by ring
  simp_rw [separate,per]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [transition hv hu,transition hu hv,pair_symm v u]
  ring

theorem spectral {u : (Fin (k+k) → Fin d) → ℂ} (hu : Antisymmetric u)
    (hn : (∑ i, ‖u i‖^2)=1)
    (h : ∀ w : (Fin (k+k) → Fin d) → ℂ, Antisymmetric w →
        purity w ≤ purity u * (∑ i, ‖w i‖^2)^2)
    (v : (Fin (k+k) → Fin d) → ℂ) (hv : Antisymmetric v) :
    2*(∑ i, ∑ j, (rdm (k:=k) (R:=k) u i j * star (rdm v i j)).re) ≤
      purity u * ((∑ i, ‖v i‖^2) + ‖∑ i, u i * star (v i)‖^2) := by
  have hc := add_le_add (second hu hn h v hv) (second hu hn h _ (phase_state hv))
  rw [quad_phase hu hv,phase_mass,←mul_add,add_add_add_comm,phase_overlap] at hc
  linarith only [hc]

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

lemma scalar_balance (A a b x y z : ℝ) (hx : x ≤ A*a^2) (hy : y ≤ A*b^2)
    (he : 2*x + 2*z + 2*y=2*A*(a+b)^2)
    (h : ∀ t : ℝ, 2*x+2*t^2*z+2*t^4*y ≤ 2*A*(a+t^2*b)^2) :
    A*a^2-x=A*b^2-y := by
  let X := A*a^2-x
  let Y := A*b^2-y
  have hX : 0 ≤ X := sub_nonneg.mpr hx
  have hY : 0 ≤ Y := sub_nonneg.mpr hy
  have h0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ (s-1) * (s*Y-X) := by
    have ht := h (Real.sqrt s)
    rw [show Real.sqrt s ^ 4 = ((Real.sqrt s)^2)^2 by ring,Real.sq_sqrt hs] at ht
    unfold X Y
    have eq : s*(2*x + 2*z + 2*y)=s*(2*A*(a+b)^2) := congrArg (s*·) he
    linarith only [eq,ht]
  have hy1 : 0 < Y+1 := by positivity
  have h1 := h0 ((X+1)/(Y+1)) (by positivity)
  field_simp at h1
  have hz : (X-Y)^2 ≤ 0 := by linarith only [h1]
  change X=Y
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

lemma balanced_loss {v w : (Fin (k+R) → Fin d) → ℂ} (hv : Antisymmetric v)
    (hw : Antisymmetric w) (hs : ∀ i, v i=0 ∨ w i=0) (A : ℝ)
    (h : ∀ z : (Fin (k+R) → Fin d) → ℂ, Antisymmetric z →
        purity z ≤ A * (∑ i, ‖z i‖^2)^2)
    (he : ∀ t : ℝ, t^2=1 →
        purity (k:=k) (R:=R) (fun f => v f + (t:ℂ)*w f) =
          A * ((∑ i, ‖v i‖^2) + (∑ i, ‖w i‖^2))^2) :
    A*(∑ i, ‖v i‖^2)^2-purity v = A*(∑ i, ‖w i‖^2)^2-purity w := by
  have hz : (∑ i, 2*(v i * star (w i)).re)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases hs i with hi|hi <;> simp [hi]
  let Z := (∑ i, ∑ j, (2*(rdm (k:=k) (R:=R) v i j * star (rdm w i j)).re +
        ‖∑ l : Fin R → Fin d, (w (Fin.append i l)*star (v (Fin.append j l)) +
          v (Fin.append i l)*star (w (Fin.append j l)))‖^2))
  apply scalar_balance _ _ _ _ _ Z (h v hv) (h w hw)
  · have hm := purity_even v w 1
    rw [he 1 (by norm_num),he (-1) (by norm_num)] at hm
    simp only [one_pow,mul_one] at hm
    unfold Z
    linarith only [hm]
  · intro t
    unfold Z
    rw [← purity_even]
    have hh (s : ℝ) := h _ (astate_add hv hw s)
    simp only [mass_add,hz,mul_zero,add_zero] at hh
    have h2 := add_le_add (hh t) (hh (-t))
    rw [neg_sq] at h2
    linarith only [h2]

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

open scoped Classical
variable {n : ℕ}

lemma range_append (i : Fin k → Fin d) (l : Fin R → Fin d) :
    Set.range (Fin.append i l) = Set.range i ∪ Set.range l := by
  ext e
  constructor
  · rintro ⟨x,rfl⟩
    refine Fin.addCases (fun j=>?_) (fun j=>?_) x
    · rw [Fin.append_left]
      exact Or.inl (Set.mem_range_self _)
    · rw [Fin.append_right]
      exact Or.inr (Set.mem_range_self _)
  · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact ⟨Fin.castAdd R x,Fin.append_left _ _ _⟩
    · exact ⟨Fin.natAdd k x,Fin.append_right _ _ _⟩

lemma sign_factor {u : (Fin (k+R) → Fin d) → ℂ} (hu : Antisymmetric u)
    (e : Fin d) (i : Fin k → Fin d) (l : Fin R → Fin d) (t : ℝ) :
    (if e ∈ Set.range (Fin.append i l) then (t:ℂ) * u (Fin.append i l)
      else u (Fin.append i l)) =
    ((if e ∈ Set.range i then (t:ℂ) else 1) * (if e ∈ Set.range l then (t:ℂ) else 1)) *
      u (Fin.append i l) := by
  simp only [range_append,Set.mem_union]
  by_cases hi : e ∈ Set.range i
  · by_cases hl : e ∈ Set.range l
    · have h0 : u (Fin.append i l)=0 := by
        obtain ⟨x,hx⟩ := hi
        obtain ⟨y,hy⟩ := hl
        apply FermionReduction.zero_of_repeat hu _ (i:=Fin.castAdd R x) (j:=Fin.natAdd k y)
        · intro he
          have h := congrArg Fin.val he
          simp only [Fin.val_castAdd,Fin.val_natAdd] at h
          omega
        · rw [Fin.append_left,Fin.append_right,hx,hy]
      simp [h0]
    · simp only [hi,hl,or_false,mul_one,↓reduceIte]
  · simp only [hi,false_or,↓reduceIte, one_mul]
    split <;> simp

lemma sign_purity {u : (Fin (k+R) → Fin d) → ℂ} (hu : Antisymmetric u)
    (e : Fin d) (t : ℝ) (ht : t^2=1) :
    purity (k:=k) (R:=R) (fun f=> if e ∈ Set.range f then (t:ℂ)*u f else u f) =
      purity u := by
  have hct : (t:ℂ)^2=1 := by exact_mod_cast ht
  let m {a : ℕ} (i : Fin a → Fin d) := if e ∈ Set.range i then (t:ℂ) else 1
  have hnorm {a : ℕ} (i : Fin a → Fin d) : ‖m i‖^2=1 := by
    unfold m
    split <;> simp [ht]
  have hstar {a : ℕ} (i : Fin a → Fin d) : star (m i) = m i := by
    unfold m
    split <;> simp
  have hsq {a : ℕ} (i : Fin a → Fin d) : m i ^2 = 1 := by
    unfold m
    split <;> simp [hct]
  have eq (i j : Fin k → Fin d) :
      rdm (k:=k) (R:=R) (fun f=> if e ∈ Set.range f then (t:ℂ)*u f else u f) i j =
      m i * m j * rdm u i j := by
    simp only [rdm,Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    rw [sign_factor hu,sign_factor hu]
    change m i*m l*u (Fin.append i l)*star (m j*m l*u (Fin.append j l)) = _
    rw [star_mul,star_mul,hstar,hstar]
    linear_combination m i*m j*u (Fin.append i l)*star (u (Fin.append j l)) * hsq l
  simp only [purity,eq,norm_mul,mul_pow,hnorm,one_mul]

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

open scoped Classical
variable {n : ℕ}

lemma keep_state {u : (Fin n → Fin d) → ℂ} (hu : Antisymmetric u) (e : Fin d)
    (p q : ℂ) :
    Antisymmetric (fun f=> if e ∈ Set.range f then p*u f else q*u f) := by
  intro σ f
  dsimp only
  have h : Set.range (f ∘ σ)=Set.range f := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i,by simp⟩
  simp only [h,hu σ f]
  split <;> ring

lemma split_state {u : (Fin n → Fin d) → ℂ} (hu : Antisymmetric u) (e : Fin d) :
    Antisymmetric (fun f=> if e ∈ Set.range f then 0 else u f) ∧
    Antisymmetric (fun f=> if e ∈ Set.range f then u f else 0) := by
  exact ⟨by simpa only [zero_mul,one_mul] using keep_state hu e 0 1,
    by simpa only [zero_mul,one_mul] using keep_state hu e 1 0⟩

lemma split_mass (u : (Fin n → Fin d) → ℂ) (e : Fin d) :
    (∑ i, ‖if e ∈ Set.range i then (0:ℂ) else u i‖^2) +
      (∑ i, ‖if e ∈ Set.range i then u i else (0:ℂ)‖^2) = ∑ i, ‖u i‖^2 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem orbital {u : (Fin (k+R) → Fin d) → ℂ} (hu : Antisymmetric u)
    (hn : (∑ i, ‖u i‖^2)=1)
    (h : ∀ w : (Fin (k+R) → Fin d) → ℂ, Antisymmetric w →
        purity w ≤ purity u * (∑ i, ‖w i‖^2)^2)
    (e : Fin d) :
    purity u * (∑ i, ‖if e ∈ Set.range i then (0:ℂ) else u i‖^2)^2 -
      purity (k:=k) (R:=R) (fun f=> if e ∈ Set.range f then (0:ℂ) else u f) =
    purity u * (∑ i, ‖if e ∈ Set.range i then u i else (0:ℂ)‖^2)^2 -
      purity (k:=k) (R:=R) (fun f=> if e ∈ Set.range f then u f else (0:ℂ)) := by
  have hm := split_state hu e
  apply balanced_loss hm.1 hm.2 _ _ h
  · intro t ht
    have eq : (fun f=> (if e ∈ Set.range f then 0 else u f) +
        (t:ℂ)*(if e ∈ Set.range f then u f else 0)) =
        (fun f=> if e ∈ Set.range f then (t:ℂ)*u f else u f) := by
      funext i
      split <;> simp
    rw [eq,sign_purity hu e t ht,split_mass,hn]
    ring
  · intro i
    split <;> simp

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

open scoped Classical
variable {n : ℕ}

lemma thin_sum {M : Type*} [AddCommMonoid M] (e : Fin (d+1)) (g : (Fin n → Fin (d+1)) → M)
    (hg : ∀ f, e ∈ Set.range f → g f=0) :
    ∑ f : Fin n → Fin d, g (e.succAbove ∘ f) = ∑ f, g f := by
  apply Fintype.sum_of_injective (fun f => e.succAbove ∘ f) _ _ _ _ (fun _=>rfl)
  · intro x y he
    funext i
    exact Fin.succAbove_right_injective (congrFun he i)
  · intro f hf
    apply hg
    by_contra hr
    have hx (i : Fin n) : f i ≠ e := fun hh => hr ⟨i,hh⟩
    choose j hj using fun i=>Fin.exists_succAbove_eq (hx i)
    exact hf ⟨j, funext hj⟩

lemma thin_purity (e : Fin (d+1)) (v : (Fin (k+R) → Fin (d+1)) → ℂ)
    (hv : ∀ f, e ∈ Set.range f → v f=0) :
    purity (k:=k) (R:=R) (fun f : Fin (k+R) → Fin d=> v (e.succAbove ∘ f)) =
      purity v := by
  have he (i : Fin k → Fin d) (l : Fin R → Fin d) :
      e.succAbove ∘ Fin.append i l =
        Fin.append (e.succAbove ∘ i) (e.succAbove ∘ l) := by
    funext a
    refine Fin.addCases (fun _=>?_) (fun _=>?_) a <;>
      simp [Function.comp_apply,Fin.append_left,Fin.append_right]
  have hh (i j : Fin k → Fin d) :
      rdm (k:=k) (R:=R) (fun f : Fin (k+R) → Fin d=>v (e.succAbove ∘ f)) i j =
      rdm v (e.succAbove ∘ i) (e.succAbove ∘ j) := by
    simp only [rdm,he]
    apply thin_sum e (fun l => v (Fin.append (e.succAbove ∘ i) l) *
      star (v (Fin.append (e.succAbove ∘ j) l)))
    intro l hl
    rw [hv _ (by rw [range_append]; exact Or.inr hl),zero_mul]
  have row (i : Fin k → Fin (d+1)) :
      ∑ j : Fin k → Fin d, ‖rdm v i (e.succAbove ∘ j)‖^2 = ∑ j, ‖rdm v i j‖^2 := by
    apply thin_sum e (fun j => ‖rdm v i j‖^2)
    intro j hj
    have h0 : rdm v i j = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [hv (Fin.append j l) (by rw [range_append];exact Or.inl hj),star_zero,mul_zero]
    simp [h0]
  simp only [purity,hh,row]
  apply thin_sum e (fun i => ∑ j, ‖rdm (k:=k) (R:=R) v i j‖^2)
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  have h0 : rdm v i j=0 := by
    apply Finset.sum_eq_zero
    intro l _
    rw [hv (Fin.append i l) (by rw [range_append]; exact Or.inl hi),zero_mul]
  simp [h0]

lemma thin_bound (e : Fin (d+1)) (v : (Fin (k+R) → Fin (d+1)) → ℂ)
    (ha : Antisymmetric v) (hv : ∀ f, e ∈ Set.range f → v f=0)
    (A : ℝ) (h : ∀ w : (Fin (k+R) → Fin d) → ℂ, Antisymmetric w →
      purity w ≤ A * (∑ i, ‖w i‖^2)^2) :
    purity v ≤ A * (∑ i, ‖v i‖^2)^2 := by
  have h0 : Antisymmetric (fun f : Fin (k+R) → Fin d=>v (e.succAbove ∘ f)) := by
    intro σ f
    exact ha σ (e.succAbove ∘ f)
  have H := h _ h0
  have hm := thin_sum e (fun i => ‖v i‖^2) (by intro f hf; simp [hv f hf])
  rw [thin_purity e v hv,hm] at H
  exact H

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

open scoped Classical

lemma normalized (v : (Fin (k+R) → Fin d) → ℂ) (ha : Antisymmetric v)
    (hpos : 0 < ∑ i, ‖v i‖^2) :
    ∃ w : (Fin (k+R) → Fin d) → ℂ, Antisymmetric w ∧ (∑ i, ‖w i‖^2)=1 ∧
      purity v / (∑ i, ‖v i‖^2)^2 = purity w := by
  let m := ∑ i, ‖v i‖^2
  let t := (Real.sqrt m)⁻¹
  have ht : t^2=m⁻¹ := by unfold t;rw [inv_pow,Real.sq_sqrt hpos.le]
  refine ⟨_,astate_smul ha t,?_,?_⟩
  · rw [mass_smul,ht]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [scale_state,ht,inv_pow,← div_eq_inv_mul]

end PurityVariation
end

section
namespace PurityVariation
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate
variable {k R d : ℕ}

open scoped Classical

lemma least_orbital {u : (Fin (k+k) → Fin (d+1)) → ℂ} (ha : Antisymmetric u)
    (hn : (∑ i, ‖u i‖^2)=1)
    (h : ∀ w : (Fin (k+k) → Fin (d+1)) → ℂ, Antisymmetric w →
        purity w ≤ purity u * (∑ i, ‖w i‖^2)^2)
    (c : ℝ) (hc : ∀ w : (Fin (k+k) → Fin d) → ℂ, Antisymmetric w →
      (∑ i, ‖w i‖^2)=1 → purity w ≤ c) :
    (∀ e : Fin (d+1), purity u * (1-2*(∑ i, ‖if e ∈ Set.range i then u i else (0:ℂ)‖^2)) +
        purity (k:=k) (R:=k) (fun f=> if e ∈ Set.range f then u f else (0:ℂ)) ≤
        c * (∑ i, ‖if e ∈ Set.range i then (0:ℂ) else u i‖^2)^2) := by
  intro e
  let v := fun f=> if e ∈ Set.range f then 0 else u f
  have hm : (∑ i, ‖v i‖^2) = 1-(∑ i, ‖if e ∈ Set.range i then u i else (0:ℂ)‖^2) := by
    rw [eq_sub_iff_add_eq]
    exact (split_mass u e).trans hn
  have upper : purity v ≤ c * (∑ i, ‖v i‖^2)^2 := by
    apply thin_bound e v (split_state ha e).1 (fun _ h0 => if_pos h0) c
    intro w hw
    rcases (sum_nonneg (fun f (_ : f ∈ univ) => sq_nonneg ‖w f‖)).eq_or_lt with hz|hp
    · have he : w = 0 := by
        ext f
        have ht := single_le_sum (f:=fun i=>‖w i‖^2) (fun _ _=>sq_nonneg _) (mem_univ f)
        rw [←hz] at ht
        simpa using le_antisymm ht (sq_nonneg _)
      rw [he]
      simp [purity,rdm]
    obtain ⟨y,hy,hy1,hy2⟩ := normalized w hw hp
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mp (hy2.trans_le (hc y hy hy1))
  have h0 := orbital ha hn h e
  rw [hm] at upper h0 ⊢
  linarith only [upper,h0]

theorem least {k : ℕ} (hk : 1 ≤ k) (c : ℝ)
    (D : ℕ) (x : (Fin (k+k) → Fin D) → ℂ) (hx : Antisymmetric x)
    (hn : (∑ f, ‖x f‖^2)=1) (hbad : c < purity x) :
    ∃ d : ℕ, d ≤ D ∧ k+k ≤ d ∧ ∃ u : (Fin (k+k) → Fin d) → ℂ,
      Antisymmetric u ∧ (∑ i, ‖u i‖^2)=1 ∧ (∀ w : (Fin (k+k) → Fin d) → ℂ, Antisymmetric w →
        purity w ≤ purity u * (∑ i, ‖w i‖^2)^2) ∧ c < purity u ∧
      (∀ v : (Fin (k+k) → Fin d) → ℂ, Antisymmetric v →
        2*(∑ i, ∑ j, (rdm (k:=k) (R:=k) u i j * star (rdm v i j)).re) ≤
          purity u * ((∑ i, ‖v i‖^2) + ‖∑ i, u i * star (v i)‖^2)) ∧
      (∀ e : Fin d, purity u * (1-2*(∑ i, ‖if e ∈ Set.range i then u i else (0:ℂ)‖^2)) +
        purity (k:=k) (R:=k) (fun f=> if e ∈ Set.range f then u f else (0:ℂ)) ≤
        c * (∑ i, ‖if e ∈ Set.range i then (0:ℂ) else u i‖^2)^2) := by
  classical
  let fails := fun t : ℕ => ∃ v : (Fin (k+k) → Fin t) → ℂ,
    Antisymmetric v ∧ (∑ i, ‖v i‖^2)=1 ∧ c < purity v
  have hf : ∃ t : ℕ, fails t := ⟨D,x,hx,hn,hbad⟩
  have hd : Nat.find hf ≤ D := Nat.find_min' hf (show fails D from ⟨x,hx,hn,hbad⟩)
  have hs : fails (Nat.find hf) := Nat.find_spec hf
  have hm : ∀ d < Nat.find hf, ¬fails d := fun _ h0=>Nat.find_min hf h0
  generalize Nat.find hf = m at hd hs hm
  obtain ⟨v,hv,hv1,hv2⟩ := hs
  have hlo := FermionReduction.impossible_dimension hv hv1
  obtain ⟨u,hu,hu1,hvu,h⟩ := maximum v hv hv1
  refine ⟨m,hd,hlo,u,hu,hu1,h,hv2.trans_le hvu,spectral hu hu1 h,?_⟩
  cases m with
  | zero => omega
  | succ d =>
    apply least_orbital hu hu1 h c
    intro w hw hw1
    by_contra! h0
    exact hm d (Nat.lt_succ_self d) ⟨w,hw,hw1,h0⟩

end PurityVariation
end

section
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1

/- Three finite signed Johnson problems. The intervals reflect the
   size of their integer witnesses. We have verified these three
   intervals separately with the Lean kernel. -/
def H1 : Prop := ∀ k : ℕ, 56 ≤ k → k ≤ 62 →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (((∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val:ℤ) * ((k-x.val+i.val).choose r.val:ℤ) *
            ((k-i.val).choose (b.val-r.val):ℤ)
          else 0) : ℤ) : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ)

def H2 : Prop := ∀ k : ℕ, 63 ≤ k → k ≤ 67 →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (((∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val:ℤ) * ((k-x.val+i.val).choose r.val:ℤ) *
            ((k-i.val).choose (b.val-r.val):ℤ)
          else 0) : ℤ) : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ)

def H3 : Prop := ∀ k : ℕ, 68 ≤ k → k ≤ 72 →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (((∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val:ℤ) * ((k-x.val+i.val).choose r.val:ℤ) *
            ((k-i.val).choose (b.val-r.val):ℤ)
          else 0) : ℤ) : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ)

/-- In the remaining ranges it suffices to bound a maximizing state
    subject to a second variation test against all antisymmetric
    perturbations and a loss inequality for each coordinate orbital.
    The last inequality uses the first failing dimension. -/
def H4 : Prop :=
  ∀ d k : ℕ, (34 ≤ k ∧ k ≤ 39 ∨ 47 ≤ k ∧ k ≤ 55 ∨ 73 ≤ k) → k+k ≤ d →
    ∀ u : (Fin (k+k) → Fin d) → ℂ, Antisymmetric u →
      (∑ i, ‖u i‖^2)=1 →
      (∀ w : (Fin (k+k) → Fin d) → ℂ, Antisymmetric w →
        purity w ≤ purity u * (∑ i, ‖w i‖^2)^2) →
      (∀ v : (Fin (k+k) → Fin d) → ℂ, Antisymmetric v →
        2*(∑ i, ∑ j, (rdm (k:=k) (R:=k) u i j * star (rdm v i j)).re) ≤
          purity u * ((∑ i, ‖v i‖^2) + ‖∑ i, u i * star (v i)‖^2)) →
      (∀ e : Fin d, purity u * (1-2*(∑ i, ‖if e ∈ Set.range i then u i else (0:ℂ)‖^2)) +
        purity (k:=k) (R:=k) (fun f=> if e ∈ Set.range f then u f else (0:ℂ)) ≤
        (1 / ((k+k).choose k:ℝ)) * (∑ i, ‖if e ∈ Set.range i then (0:ℂ) else u i‖^2)^2) →
      purity u ≤ 1 / ((k+k).choose k:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3.H4 := by
  intro h1 h2 h3 h4 d k hk hd Ψ ha hn
  by_cases a : 56 ≤ k ∧ k ≤ 62
  · exact FermionJoint.single (h1 k a.1 a.2) Ψ ha hn
  by_cases b : 63 ≤ k ∧ k ≤ 67
  · exact FermionJoint.single (h2 k b.1 b.2) Ψ ha hn
  by_cases g : 68 ≤ k ∧ k ≤ 72
  · exact FermionJoint.single (h3 k g.1 g.2) Ψ ha hn
  by_contra! he
  obtain ⟨m,_,hm,u,hu,hu1,hmax,hbad,hs,ho⟩ :=
    PurityVariation.least (by omega : 1 ≤ k) _ d Ψ ha hn he
  exact (not_lt_of_ge (h4 m k (by omega) hm u hu hu1 hmax hs ho)) hbad

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1
end
