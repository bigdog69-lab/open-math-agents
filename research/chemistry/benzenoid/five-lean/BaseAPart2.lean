import BaseAPart1

namespace ClusterBaseA


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Rooted original cell sectors, but without the old GraftedCells
(tree-like sector) assertion. When other complete triangles lie
inside the sectors that stronger old assertion would be false. -/
structure RootedSectorPartitionAny {ι : Type*} (root : ι→Cell) (H : Finset Cell) where
  part : ι→Finset Cell
  root_mem : ∀ i,root i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,
    cellGraph.Adj u v → u=root i∧v=root j


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- The diagonal colour signature turns the Hermitian adjoint of a
bipartite imaginary shift back into itself. Its inverse is therefore
Hermitian within a colour, and skew-Hermitian across the two colours. -/
theorem inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) (i j : ι) :
    let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
    star (D⁻¹ j i) = if color i=color j then D⁻¹ i j else -D⁻¹ i j := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let eps (i : ι) : ℂ := if color i then 1 else -1
  let J := Matrix.diagonal eps
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (bipartite_det_positive A color false hA hz t))
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hJJ : J*J=1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [J,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      cases he : color i <;> simp [eps,he]
    · simp [J,Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have hform : Dᴴ=J*D*J := by
    ext i j
    simp only [D,J,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hA.eq,Matrix.add_apply,Matrix.smul_apply,
      Matrix.diagonal_mul,Matrix.mul_diagonal]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI]
    by_cases h : color i=color j
    · rw [hz i j h]
      by_cases hij : i=j
      · subst j; cases he : color i <;> simp [eps,he,Matrix.one_apply]
      · simp [Matrix.one_apply,hij]
    · have hne : i≠j := fun e=>h (congrArg color e)
      rw [Matrix.one_apply_ne hne]
      cases hi : color i <;> cases hj : color j <;> simp_all [eps]
      all_goals ring
  have hDinv := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hDinv,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  have H := congrArg (fun M : Matrix ι ι ℂ => M i j) hInv
  rw [← Matrix.conjTranspose_nonsing_inv] at H
  simp only [Matrix.conjTranspose_apply,J,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
  change star (D⁻¹ j i)=_
  rw [H]
  cases hi : color i <;> cases hj : color j <;> simp [eps,hi,hj] <;> ring

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

lemma weighted_inverse_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    (weightedShift A r t)⁻¹ i j =
      ((r i)⁻¹:ℝ)*((1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹ i j)*((r j)⁻¹:ℝ) := by
  rw [weightedShift_inverse A r hr color s hA hz t]
  simp [fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]

lemma weighted_inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    star ((weightedShift A r t)⁻¹ j i)=
      if color i=color j then (weightedShift A r t)⁻¹ i j else -((weightedShift A r t)⁻¹ i j) := by
  have H := inverse_colour_parity (fluxNormalize A r) color
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t i j
  dsimp only at H
  rw [weighted_inverse_entry A r hr color s hA hz t j i,
    weighted_inverse_entry A r hr color s hA hz t i j]
  have hi : star (((r i)⁻¹:ℝ):ℂ)=(((r i)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  have hj : star (((r j)⁻¹:ℝ):ℂ)=(((r j)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  simp only [star_mul,hi,hj,H]
  split_ifs <;> ring

lemma weighted_inverse_diagonal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i : ι) :
    0≤(weightedShift A r t)⁻¹ i i := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  have H := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i i
  have Hr : 0≤(N⁻¹ i i).re := (sq_nonneg _).trans H.1
  have H' := inverse_colour_parity M color hM hM0 t i i
  change star (N⁻¹ i i)=if color i=color i then N⁻¹ i i else -(N⁻¹ i i) at H'
  rw [if_pos rfl] at H'
  have Hi := congrArg Complex.im H'
  simp only [Complex.star_def,Complex.conj_im] at Hi
  have hnon : 0≤N⁻¹ i i := RCLike.nonneg_iff.mpr ⟨Hr,by change (N⁻¹ i i).im=0; linarith only [Hi]⟩
  have hrinv : 0≤(((r i)⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr (hr i).le
  rw [weighted_inverse_entry A r hr color s hA hz t i i]
  exact mul_nonneg (mul_nonneg hrinv hnon) hrinv


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- An added real diagonal load of at least one preserves both
opposite-colour resolvent entry contraction inequalities. This follows
by normalization to the unit diagonal and contraction at both physical
coordinates, not by assuming the weighted inverse is unit-diagonal. -/
theorem weighted_cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ i i).re ∧
      ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ j j).re := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  obtain ⟨h0,h1⟩ := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i j
  have hinv (u : ι) : 0≤(r u)⁻¹ ∧ (r u)⁻¹≤1 :=
    ⟨inv_nonneg.mpr (hrp u).le,(inv_le_one₀ (hrp u)).mpr (hr u)⟩
  have H (u v : ι) : (weightedShift A r t)⁻¹ u v=
      (((r u)⁻¹:ℝ):ℂ)*N⁻¹ u v*(((r v)⁻¹:ℝ):ℂ) :=
    weighted_inverse_entry A r hrp color s hA hz t u v
  have Hnorm : ‖(weightedShift A r t)⁻¹ i j‖^2=
      (r i)⁻¹^2*(r j)⁻¹^2*‖N⁻¹ i j‖^2 := by
    rw [H,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hinv i).1,abs_of_nonneg (hinv j).1]
    ring
  have Hdiag (u : ι) : ((weightedShift A r t)⁻¹ u u).re=(r u)⁻¹^2*(N⁻¹ u u).re := by
    rw [H]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
      sub_zero,zero_add,add_zero]
    ring
  have hsqle (u : ι) : (r u)⁻¹^2≤1 := by
    have H := pow_le_pow_left₀ (hinv u).1 (hinv u).2 2
    simpa using H
  rw [Hnorm,Hdiag,Hdiag]
  constructor
  · have H := mul_le_mul_of_nonneg_right (hsqle j) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r i)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h0 (sq_nonneg (r i)⁻¹)
    calc
      _=(r i)⁻¹^2*((r j)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r i)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''
  · have H := mul_le_mul_of_nonneg_right (hsqle i) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r j)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h1 (sq_nonneg (r j)⁻¹)
    calc
      _=(r j)⁻¹^2*((r i)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r j)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''

/-- The actual weighted opposite-colour effective sector retains the
same quantitative cone as the original unweighted diamond sector,
provided its physical interface edges remain unit-weighted. -/
theorem weighted_cross_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1)
    (hc : color (e 0)≠color (e 1)) :
    let D := weightedShift A r t
    let S := effectiveSector e z D t
    (∀ i,0≤S i i) ∧ star (S 1 0)= -S 0 1 ∧ CrossValid (t^2) (dataOf D.det.re S) := by
  classical
  dsimp only
  let D := weightedShift A r t
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hD : 0<D.det := weightedShift_det_positive A r hrp color s hA hz t
  have he : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  have hDiag (i : Fin 2) : 0≤R i i :=
    weighted_inverse_diagonal_nonneg A r hrp color s hA hz t _
  have hx : star (R 1 0)= -R 0 1 := by
    have H := weighted_inverse_colour_parity A r hrp color s hA hz t (e 0) (e 1)
    simpa [R,D,hc] using H
  have hdpos : 0<D.det.re := (RCLike.pos_iff.mp hD).1
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hm]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hx
    rw [H]
    ring
  obtain ⟨hA,hB⟩ := weighted_cross_inverse_entry_bounds A r hr color s hA hz t (e 0) (e 1)
  rw [he]
  refine ⟨hSdiag,hSkew,hdpos,(RCLike.nonneg_iff.mp (hSdiag 0)).1,
    (RCLike.nonneg_iff.mp (hSdiag 1)).1,norm_nonneg _,?_,?_⟩
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 0 0).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 0 0).re := hA
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 1 1).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 1 1).re := hB
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]

end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def centerPairMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,Complex.I*(t:ℂ);Complex.I*(t:ℂ),1]

noncomputable def centerPairInverse (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/((1+t^2:ℝ):ℂ)) • (!![1,-Complex.I*(t:ℂ);-Complex.I*(t:ℂ),1] :
    Matrix (Fin 2) (Fin 2) ℂ)

theorem centerPair_det (t : ℝ) : (centerPairMatrix t).det = ((1+t^2:ℝ):ℂ) := by
  simp [centerPairMatrix,Matrix.det_fin_two]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem centerPair_inv (t : ℝ) : (centerPairMatrix t)⁻¹=centerPairInverse t := by
  have H : (centerPairMatrix t)*(centerPairInverse t)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centerPairMatrix,centerPairInverse,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  calc
    _ = (centerPairMatrix t)⁻¹*1 := by simp
    _ = (centerPairMatrix t)⁻¹*((centerPairMatrix t)*(centerPairInverse t)) := by rw [H]
    _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loadedShift_pairGauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (pairGauge θ g) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (pairGauge θ g) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      calc
        _ = ((d i)⁻¹*d i)*((r (f i))^2:ℝ) := by rw [inv_mul_cancel₀ (hd i),one_mul]
        _ = _ := by ring
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,pairGauge_phase,d]
        ring
      · simp [WeightedDet.weightedPhaseMatrix,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(loadedShift H θ w r f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(loadedShift H θ w r f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

def SameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=-(d.b:ℂ)*phase φ ∧ S 1 0=-(d.b:ℂ)*phase (-φ)

def CrossShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1= -Complex.I*(d.b:ℂ)*phase φ ∧ S 1 0= -Complex.I*(d.b:ℂ)*phase (-φ)

lemma same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ, SameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0= -(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _ = star (-(‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _ = _ := by
      rw [star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_ofReal]
      ring


lemma same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hzero : S 0 1≤0) : SameShape S (dataOf D S) 0 := by
  have H := neg_nonneg.mpr hzero
  have H0 : -S 0 1=(‖S 0 1‖:ℂ) := by
    rw [real_of_complex_nonneg _ H,←complex_norm_eq_re_of_nonneg _ H,norm_neg]
  have hφ : S 0 1= -(‖S 0 1‖:ℂ) := by linear_combination -H0
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using hφ
  · rw [← hS.isHermitian.apply 1 0,hφ,star_neg]
    simp [dataOf,phase_zero,Complex.star_def,Complex.conj_ofReal]

lemma cross_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    ∃ φ, CrossShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := cross_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),hφ,?_⟩
  change S 1 0= -Complex.I*(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (star (S 1 0)) := by simp
    _ = star (-S 0 1) := congrArg star hskew
    _ = star (-(-Complex.I*(‖S 0 1‖:ℂ)*phase φ)) := congrArg (fun q : ℂ=> star (-q)) hφ
    _ = _ := by
      rw [star_neg,star_mul,star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
      ring


lemma cross_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1)
    (hzero : ∃ f : ℝ,0≤f ∧ S 0 1= -Complex.I*(f:ℂ)) :
    CrossShape S (dataOf D S) 0 := by
  obtain ⟨f,hf,he⟩ := hzero
  have hn : ‖S 0 1‖=f := by
    rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hf]
  refine ⟨real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),?_,?_⟩
  · simpa [dataOf,phase_zero,hn] using he
  · change S 1 0 = -Complex.I*(‖S 0 1‖:ℂ)*phase (-0)
    calc
      _ = star (star (S 1 0)) := by simp
      _ = star (-S 0 1) := congrArg star hskew
      _ = star (-(-Complex.I*(f:ℂ))) := congrArg (fun q : ℂ=>star (-q)) he
      _ = _ := by
        rw [hn,neg_zero,phase_zero,star_neg,star_mul,star_neg]
        simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
        ring


end Astra2.BenzenoidTwoAdjacent
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma rootAny_sector_core_mem_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i : ι) : core i∈p.part i :=
  p.root_mem i


theorem rootAny_sector_vertex_shared_cell_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1


theorem rootAny_sector_vertices_inter_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := rootAny_sector_vertex_shared_cell_general p i j hne u hj c hc hcu
    have e2 := rootAny_sector_vertex_shared_cell_general p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,rootAny_sector_core_mem_general p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,rootAny_sector_core_mem_general p j,hj⟩⟩


theorem rootAny_sector_shared_vertex_edge_iff_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := rootAny_sector_vertex_shared_cell_general p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,rootAny_sector_core_mem_general p i⟩⟩


theorem rootAny_sector_edge_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩


theorem rootAny_sector_vertex_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


end


section

/- Exact source component BenzenoidSafeFiniteVertexLoadV1 ce8251a0bdf81adb49f0023fa682142612593f06 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Independently replace the weights or phase of edges whose two
endpoints are in the specified finite protected-safe vertex set. -/
noncomputable def replaceSafePair (U : Finset Vertex) (A B : Vertex→Vertex→ℝ) :
    Vertex→Vertex→ℝ := fun u v=>if u∈U∧v∈U then B u v else A u v

noncomputable def replaceSafeDiagonal (U : Finset Vertex) (r s : Vertex→ℝ) :
    Vertex→ℝ := fun u=>if u∈U then s u else r u

lemma replaceSafePair_symm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u=A u v) (hB : ∀ u v,B v u=B u v) :
    ∀ u v,replaceSafePair U A B v u=replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_antisymm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u= -A u v) (hB : ∀ u v,B v u= -B u v) :
    ∀ u v,replaceSafePair U A B v u= -replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_nonneg (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,0 ≤ A u v) (hB : ∀ u v,0 ≤ B u v) :
    ∀ u v,0 ≤ replaceSafePair U A B u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafePair_mono (U : Finset Vertex) (A A' B B' : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A u v ≤ A' u v) (hB : ∀ u v,B u v ≤ B' u v) :
    ∀ u v,replaceSafePair U A B u v ≤ replaceSafePair U A' B' u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafeDiagonal_mono (U : Finset Vertex) (r r' s s' : Vertex→ℝ)
    (hr : ∀ u,r u ≤ r' u) (hs : ∀ u,s u ≤ s' u) :
    ∀ u,replaceSafeDiagonal U r s u ≤ replaceSafeDiagonal U r' s' u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

lemma replaceSafeDiagonal_ge_one (U : Finset Vertex) (r s : Vertex→ℝ)
    (hr : ∀ u,1 ≤ r u) (hs : ∀ u,1 ≤ s u) :
    ∀ u,1 ≤ replaceSafeDiagonal U r s u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

/-- All protected rows outside the selected safe set are unchanged.
This is the actual strong weighted-body hypothesis, not a merely
formal assertion of diagonal safety. -/
theorem replaceSafe_coreProtected {H : Finset Cell}
    (U : Finset Vertex) (hU : ∀ u∈U,awayFromCores H u)
    (W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (hp : coreProtected H W r) :
    coreProtected H (replaceSafePair U W W') (replaceSafeDiagonal U r r') := by
  intro a b s h
  obtain ⟨hc,hm⟩ := hp a b s h
  have ha : (a,b,s)∉U := fun hmem=>(hU _ hmem a b s h).1 rfl
  have hb (j : Fin 3) : terminal a b s j∉U := fun hmem=>(hU _ hmem a b s h).2 j rfl
  refine ⟨?_,fun j=>?_⟩
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,ha] using hc
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,hb j] using hm j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSafeLoadedShiftEntriesV1 aff28f78236a0820dd8c9ff684e1678c4f2e9725 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- A safe finite vertex modification never alters any physical
matrix entry having at least one endpoint outside the modified set.
This includes the diagonal exactly when that physical vertex is
outside the set. -/
theorem loadedShift_safe_replace_outside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (h : f i∉U∨f j∉U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H θ W r f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j
  · subst j
    have hu : f i∉U := h.elim id id
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,hu]
  · have hh : ¬(f i∈U∧f j∈U) := by
      intro q
      rcases h with h|h
      · exact h q.1
      · exact h q.2
    simp [WeightedDet.weightedPhaseMatrix,replaceSafePair,phaseZ,hh,e]

/-- On the selected finite physical block both entries instead
use the specified external weights, phases and diagonal loads. -/
theorem loadedShift_safe_replace_inside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (hi : f i∈U) (hj : f j∈U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H φ W' r' f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j <;>
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,replaceSafePair,phaseZ,hi,hj,e]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior

/-- All complex physical off-diagonal entries can be represented by
positive real amplitudes and a phase of an imaginary adjacency. -/
lemma positive_imaginary_phase_exists (z : ℂ) :
    ∃ φ : ℝ,z=Complex.I*(‖z‖:ℂ)*Complex.exp (Complex.I*(φ:ℂ)) := by
  let w := -Complex.I*z
  refine ⟨Complex.arg w,?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I w
  have hn : ‖w‖=‖z‖ := by simp [w,norm_mul]
  rw [hn,mul_comm (Complex.arg w : ℂ) Complex.I] at H
  calc
    z = Complex.I*w := by
      change z=Complex.I*(-Complex.I*z)
      rw [show Complex.I*(-Complex.I*z)= -(Complex.I^2)*z by ring,Complex.I_sq] <;> ring
    _ = Complex.I*((‖z‖:ℂ)*Complex.exp (Complex.I*(Complex.arg w:ℂ))) :=
      congrArg (fun q : ℂ=>Complex.I*q) H.symm
    _ = _ := by ring

/-- The diagonal-independent antisymmetric phase choice for every
off-diagonal entry of a skew-Hermitian physical matrix. Assigning
each unordered pair only once bypasses any fixed lattice orientation
or separate treatment of the three possible core-pair coordinates. -/
theorem skew_physical_matrix_phase_fields {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j)) :
    ∃ θ : ι→ι→ℝ, (∀ i j,θ j i= -θ i j) ∧
      ∀ i j,i≠j→M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(θ i j:ℂ)) := by
  classical
  let α : ι→ι→ℝ := fun i j=>Classical.choose (positive_imaginary_phase_exists (M i j))
  have hα (i j : ι) : M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(α i j:ℂ)) :=
    Classical.choose_spec (positive_imaginary_phase_exists (M i j))
  let e := Fintype.equivFin ι
  let θ : ι→ι→ℝ := fun i j=>if e i<e j then α i j else if e j<e i then -α j i else 0
  refine ⟨θ,?_,?_⟩
  · intro i j
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [θ,h,not_lt_of_ge h.le]
    · have he : i=j := e.injective h
      subst j
      simp [θ]
    · simp [θ,h,not_lt_of_ge h.le]
  · intro i j hne
    rcases lt_or_gt_of_ne (show e i≠e j from fun h=>hne (e.injective h)) with h|h
    · simpa [θ,h] using hα i j
    · have hnorm : ‖M i j‖=‖M j i‖ := by
        rw [hskew j i hne.symm]
        simp
      have hstar : star (Complex.exp (Complex.I*(α j i:ℂ))) =
          Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
        rw [Complex.star_def,←Complex.exp_conj]
        congr 1
        simp [Complex.conj_I] <;> ring
      calc
        M i j = -star (M j i) := hskew j i hne.symm
        _ = -star (Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*(α j i:ℂ))) :=
          congrArg (fun z : ℂ=> -star z) (hα j i)
        _ = Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
          simp only [star_mul,hstar,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
          ring
        _ = _ := by rw [←hnorm,show θ i j= -α j i by simp [θ,h,not_lt_of_ge h.le]]

end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix


noncomputable def phaseFreeRetainedMatrix {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j=>if i=j then M i j else Complex.I*(‖M i j‖:ℂ)

noncomputable def imaginaryAmplitudeMatrix {ι κ : Type*}
    (B : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j=>Complex.I*(‖B i j‖:ℂ)

theorem phaseFreeRetained_submatrix_equiv {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (e : ι≃κ) (M : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (M.submatrix e e)=(phaseFreeRetainedMatrix M).submatrix e e := by
  ext i j
  simp [phaseFreeRetainedMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

theorem phaseFreeRetained_fromBlocks {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (Matrix.fromBlocks A B C D)=
      Matrix.fromBlocks (phaseFreeRetainedMatrix A) (imaginaryAmplitudeMatrix B)
        (imaginaryAmplitudeMatrix C) (phaseFreeRetainedMatrix D) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [phaseFreeRetainedMatrix,imaginaryAmplitudeMatrix]

theorem phaseFreeRetained_diagonal {ι : Type*} [DecidableEq ι] (d : ι→ℂ) :
    phaseFreeRetainedMatrix (Matrix.diagonal d)=Matrix.diagonal d := by
  ext i j
  by_cases h : i=j <;> simp [phaseFreeRetainedMatrix,Matrix.diagonal_apply,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- An arbitrary finite physical retained matrix with real positive
diagonal, skew-Hermitian off-diagonal entries and actual lattice edge
support can be encoded in one set of nonnegative symmetric real edge
weights, positive diagonal masses, and an antisymmetric real phase.
The zero-phase matrix with the same weights and masses is exactly
the positive-imaginary-amplitude matrix. Thus realizations of the
two- and three-spoke comparison loads use a single generic operator,
not separately guessed lattice orientations. -/
theorem physical_retained_matrix_realization {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Finset Cell) (f : ι→Vertex) (hf : Function.Injective f)
    (M : Matrix ι ι ℂ) (hdiag : ∀ i,1≤(M i i).re ∧ (M i i).im=0)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j))
    (hzero : ∀ i j,i≠j→¬IsEdge H (f i) (f j)→M i j=0)
    (t : ℝ) (ht : 0<t) :
    ∃ θ W r, (∀ u v,θ v u= -θ u v) ∧ (∀ u v,W v u=W u v) ∧
      (∀ u v,0≤W u v) ∧ (∀ u,1≤r u) ∧
      loadedShift H θ W r f t=M ∧
      loadedShift H (fun _ _=>0) W r f t=phaseFreeRetainedMatrix M := by
  classical
  obtain ⟨φ,hφ,hrepr⟩ := skew_physical_matrix_phase_fields M hskew
  let g : Vertex→ι := Function.invFun f
  have hg (i : ι) : g (f i)=i := Function.leftInverse_invFun hf i
  let θ : Vertex→Vertex→ℝ := fun u v=>φ (g u) (g v)
  let W : Vertex→Vertex→ℝ := fun u v=>‖M (g u) (g v)‖/t
  let r : Vertex→ℝ := fun u=>Real.sqrt (M (g u) (g u)).re
  have hnorm (i j : ι) : ‖M j i‖=‖M i j‖ := by
    by_cases h : i=j
    · subst j; rfl
    · rw [hskew i j h]
      simp
  have hd (i : ι) : ((r (f i))^2:ℝ)=(M i i).re := by
    simp only [r,hg]
    exact Real.sq_sqrt (zero_le_one.trans (hdiag i).1)
  have hc (i : ι) : (((r (f i))^2:ℝ):ℂ)=M i i := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hd i
    · exact (Complex.ofReal_im ((r (f i))^2)).trans (hdiag i).2.symm
  have hw (i j : ι) : t*W (f i) (f j)=‖M i j‖ := by
    simp only [W,hg]
    field_simp [ht.ne']
  have hp (i j : ι) :
      phaseZ θ (f i) (f j)=Complex.exp (Complex.I*(φ i j:ℂ)) := by
    simp [phaseZ,θ,hg]
  refine ⟨θ,W,r,fun u v=>hφ (g u) (g v),fun u v=>?_,
    fun u v=>div_nonneg (norm_nonneg _) ht.le,
    fun u=>Real.one_le_sqrt.mpr (hdiag (g u)).1,?_,?_⟩
  · dsimp [W]
    rw [hnorm (g u) (g v)]
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_pos he]
        rw [hw,hp]
        exact (hrepr i j h).symm
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_neg he]
        exact (hzero i j h he).symm
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_neg h,if_pos he]
        rw [hw,phaseZ_zero,mul_one]
      · simp [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,h,he,hzero i j h he]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- The selected physical center and the two same-colour ports.
The real weights already incorporate the common positive t. -/
noncomputable def pairStarRetainedMatrix (a b d φ : ℝ) :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (spokePortD d) (spokeCol a b φ) (spokeRow a b φ) 1

theorem pairStarRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (a b d φ : ℝ) :
    (pairStarRetainedMatrix a b d φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
        (0 : Matrix Unit (Fin 2) ℂ) 0).det =
      (1+S+spokeCorrection a b d φ).det := by
  rw [pairStarRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  calc
    spokePortD d+S-spokeCol a b φ*spokeRow a b φ =
      (spokePortD d-spokeCol a b φ*spokeRow a b φ)+S := by abel
    _ = _ := by rw [spokePortD_sub_product]; abel

theorem pairStarRetained_phaseFree (a b d φ : ℝ) (ha : 0≤a) (hb : 0≤b) :
    phaseFreeRetainedMatrix (pairStarRetainedMatrix a b d φ) =
      pairStarRetainedMatrix a b d 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (1:Matrix Unit Unit ℂ)=1 := by
    ext i j
    cases i
    cases j
    simp [phaseFreeRetainedMatrix]
  have hB : imaginaryAmplitudeMatrix (spokeCol a b φ)=spokeCol a b 0 := by
    ext i j
    fin_cases i <;>
      simp [imaginaryAmplitudeMatrix,spokeCol,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (spokeRow a b φ)=spokeRow a b 0 := by
    ext i j
    fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,spokeRow,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  simp only [pairStarRetainedMatrix,phaseFreeRetained_fromBlocks,
    spokePortD,phaseFreeRetained_diagonal,hB,hC,hD]

/-- Every diagonal mass and every off-diagonal coupling in the
star template has exactly the sign required by the original physical
loaded matrix realization. -/
theorem pairStarRetained_valid (a b d φ : ℝ) (hd : 0≤d) :
    (∀ i,1≤(pairStarRetainedMatrix a b d φ i i).re ∧
        (pairStarRetainedMatrix a b d φ i i).im=0) ∧
    (∀ i j,i≠j→pairStarRetainedMatrix a b d φ j i =
        -star (pairStarRetainedMatrix a b d φ i j)) ∧
    (∀ i j : Fin 2,i≠j→pairStarRetainedMatrix a b d φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply, hd]
    · cases j
      simp [pairStarRetainedMatrix,Matrix.one_apply]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;>
        simp_all [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply]
    · fin_cases i <;>
        simp [pairStarRetainedMatrix,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · fin_cases j <;>
        simp [pairStarRetainedMatrix,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · cases i
      cases j
      exact (h rfl).elim
  · intro i j h
    simp [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder


noncomputable def pairChainCoupling (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun _=>Complex.I*(x:ℂ))

noncomputable def pairChainOutside (q x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainCoupling x * (centerPairMatrix q)⁻¹ * pairChainCoupling x)


theorem pairChainOutside_eq (q x : ℝ) :
    pairChainOutside q x =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ);
         -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ),((x^2/(1+q^2):ℝ):ℂ)] := by
  unfold pairChainOutside
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairChainCoupling,centerPairInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,Matrix.neg_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(q:ℂ)^2)≠0 by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior

noncomputable def pairChainPhaseB (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase φ,Complex.I*(x:ℂ)]
noncomputable def pairChainPhaseC (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase (-φ),Complex.I*(x:ℂ)]

noncomputable def pairChainPhaseOutside (q x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ)

theorem pairChainPhaseOutside_eq (q x φ : ℝ) :
    pairChainPhaseOutside q x φ =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase φ;
          -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase (-φ),((x^2/(1+q^2):ℝ):ℂ)] := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![phase φ,1]
  have hQ : Qᴴ=Matrix.diagonal ![phase (-φ),1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply,phase_star]
  have hb : pairChainPhaseB x φ=Q*pairChainCoupling x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseB,Q,pairChainCoupling,Matrix.diagonal_mul,Matrix.diagonal_apply] <;> ring
  have hc : pairChainPhaseC x φ=pairChainCoupling x*Qᴴ := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseC,pairChainCoupling,Matrix.mul_diagonal,Matrix.diagonal_apply] <;> ring
  have he : pairChainPhaseOutside q x φ=Q*pairChainOutside q x*Qᴴ := by
    simp only [pairChainPhaseOutside,pairChainOutside,hb,hc,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  rw [he,pairChainOutside_eq,hQ]
  have hunit : phase φ*phase (-φ)=1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  unfold Q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal] <;> try ring
  calc
    _=((x:ℂ)^2*(1+(q:ℂ)^2)⁻¹)*(phase φ*phase (-φ)) := by ring
    _=_ := by rw [hunit,mul_one]


theorem arbitrary_opposite_load_phase_realization (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ q x a b φ : ℝ,0<q ∧ 0 ≤ x ∧ 0 ≤ a ∧ 0 ≤ b ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ=
        T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x 0=
        !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]+
          (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := real_of_complex_nonneg _ (hdiag 0)
  have h11 := real_of_complex_nonneg _ (hdiag 1)
  have h10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hskew
  obtain ⟨φ,hφ⟩ := cross_phase_exists (T 0 1)
  by_cases hz : c=0
  · have hzero : T 0 1=0 := norm_eq_zero.mp hz
    refine ⟨1,0,(T 0 0).re+ε,(T 1 1).re+ε,0,by norm_num,le_rfl,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 hε.le,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 1)).1 hε.le,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,hzero,h10,←h00,←h11,Complex.ofReal_add] <;> ring
  · let q := c/ε
    have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
    have hq : 0<q := div_pos hc' hε
    let x := Real.sqrt (c*(1+q^2)/q)
    have hxx : x^2=c*(1+q^2)/q := Real.sq_sqrt (div_nonneg (mul_nonneg hc (by positivity)) hq.le)
    have hden : 1+q^2≠0 := by positivity
    have hA : x^2/(1+q^2)=ε := by
      rw [hxx]
      dsimp [q]
      field_simp [hz,hε.ne'] <;> ring
    have hB : q*x^2/(1+q^2)=c := by
      rw [hxx];field_simp [hq.ne',hden] <;> ring
    have h10' : T 1 0= -Complex.I*(c:ℂ)*phase (-φ) := by
      rw [h10,hφ,star_mul,star_mul,star_neg,phase_star,
        show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
        show star ((c:ℝ):ℂ)=(c:ℂ) by simp [Complex.star_def]]
      ring
    refine ⟨q,x,(T 0 0).re,(T 1 1).re,φ,hq,Real.sqrt_nonneg _,
      (RCLike.nonneg_iff.mp (hdiag 0)).1,(RCLike.nonneg_iff.mp (hdiag 1)).1,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq,hA,hB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
          ←h00,←h11,←hφ,←h10',phase_zero] <;> ring
    all_goals
      first
      | exact (show -(Complex.I*(c:ℂ)*phase φ)=T 0 1 from
          calc
            _=-Complex.I*(c:ℂ)*phase φ := by ring
            _=_ := hφ.symm)
      | exact (show -(Complex.I*(c:ℂ)*phase (-φ))=T 1 0 from
          calc
            _=-Complex.I*(c:ℂ)*phase (-φ) := by ring
            _=_ := h10'.symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Filter
open scoped Matrix ComplexOrder Topology


theorem determinant_comparison_zero_diagonal_limit (A A' : Matrix (Fin 2) (Fin 2) ℂ)
    (D D' : ℝ)
    (h : ∀ ε : ℝ,0<ε →
      D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re ≤
      D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    D*A.det.re ≤ D'*A'.det.re := by
  let f : ℝ→ℝ := fun ε=>D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  let g : ℝ→ℝ := fun ε=>D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  letI : NeBot (𝓝[Set.Ioi (0:ℝ)] 0) := nhdsWithin_Ioi_neBot (le_rfl : (0:ℝ) ≤ 0)
  have he : ∀ᶠ ε in 𝓝[Set.Ioi (0:ℝ)] 0,f ε ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h ε hε
  have H := le_of_tendsto_of_tendsto hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt he
  simpa [f,g] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder


noncomputable def pairPathRetainedMatrix (q x a b φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal ![(1:ℂ)+a,1+b])
    (pairChainPhaseB x φ) (pairChainPhaseC x φ) (centerPairMatrix q)

theorem pairPathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x a b φ : ℝ) :
    (pairPathRetainedMatrix q x a b φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det =
      ((1+q^2:ℝ):ℂ) *
        (1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ).det := by
  have hd : IsUnit (centerPairMatrix q).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [pairPathRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det]
  have hD : Matrix.diagonal ![(1:ℂ)+a,1+b] =
      (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply]
  rw [hD]
  unfold pairChainPhaseOutside
  rw [show (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+S-
      pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ=
      1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+
      -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ) by abel]

theorem pairPathRetained_phaseFree (q x a b φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    phaseFreeRetainedMatrix (pairPathRetainedMatrix q x a b φ) =
      pairPathRetainedMatrix q x a b 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (centerPairMatrix q)=centerPairMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseFreeRetainedMatrix,centerPairMatrix,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hq]
  have hB : imaginaryAmplitudeMatrix (pairChainPhaseB x φ)=pairChainPhaseB x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseB,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (pairChainPhaseC x φ)=pairChainPhaseC x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseC,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  simp only [pairPathRetainedMatrix,phaseFreeRetained_fromBlocks,
    phaseFreeRetained_diagonal,hB,hC,hD]

theorem pairPathRetained_valid (q x a b φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ i,1 ≤ (pairPathRetainedMatrix q x a b φ i i).re ∧
        (pairPathRetainedMatrix q x a b φ i i).im=0) ∧
    (∀ i j,i≠j→pairPathRetainedMatrix q x a b φ j i =
        -star (pairPathRetainedMatrix q x a b φ i j)) ∧
    (∀ i j : Fin 2,i≠j→pairPathRetainedMatrix q x a b φ (.inl i) (.inl j)=0) ∧
    (∀ i j : Fin 2,i≠j→
        pairPathRetainedMatrix q x a b φ (.inl i) (.inr j)=0 ∧
        pairPathRetainedMatrix q x a b φ (.inr j) (.inl i)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [pairPathRetainedMatrix,Matrix.diagonal_apply,ha,hb]
    · fin_cases j <;> simp [pairPathRetainedMatrix,centerPairMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [pairPathRetainedMatrix,centerPairMatrix,pairChainPhaseB,pairChainPhaseC,
        Matrix.diagonal_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  constructor
  · intro i j h
    simp [pairPathRetainedMatrix,Matrix.diagonal_apply,h]
  · intro i j h
    simp [pairPathRetainedMatrix,pairChainPhaseB,pairChainPhaseC,Matrix.diagonal_apply,h,Ne.symm h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder


theorem arbitrary_opposite_load_of_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x a b φ : ℝ,0<q→0 ≤ x→0 ≤ a→0 ≤ b→
      D*(pairPathRetainedMatrix q x a b φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re ≤
      D'*(pairPathRetainedMatrix q x a b 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1) :
    D*(1+S+T).det.re ≤ D'*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply determinant_comparison_zero_diagonal_limit
  intro ε hε
  obtain ⟨q,x,a,b,φ,hq,hx,ha,hb,hT,hT0⟩ :=
    arbitrary_opposite_load_phase_realization T hdiag hskew ε hε
  have H := h q x a b φ hq hx ha hb
  rw [pairPathRetained_det,pairPathRetained_det,add_assoc (1+S),
    add_assoc (1+S'),hT,hT0,←add_assoc,←add_assoc] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0<1+q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+q^2)*(1+S+T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := by ring
    _ ≤ D'*((1+q^2)*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)+
        (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := H
    _ = _ := by ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Genuine star tests suffice for comparison against every admissible
same-colour two-port exterior. Both its diagonal and its magnitude are
encoded by actual nonnegative physical weights. -/
theorem arbitrary_same_load_of_star_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ a b d φ : ℝ,0 ≤ a→0 ≤ b→0 ≤ d→
      D*(pairStarRetainedMatrix a b d φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
          (0 : Matrix Unit (Fin 2) ℂ) 0).det.re ≤
      D'*(pairStarRetainedMatrix a b d 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) Unit ℂ)
          (0 : Matrix Unit (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedSamePort T).det.re := by
  have hb : ‖T 0 1‖^2 ≤ (T 0 0).re*(T 1 1).re := by
    have H := (RCLike.nonneg_iff.mp hT.det_nonneg).1
    change 0 ≤ T.det.re at H
    rw [psd_two_det_re _ hT] at H
    linarith
  obtain ⟨a,b,d,φ,ha,hb,hd,h0,h1,h01,h10⟩ :=
    two_port_psd_spoke_representation T (fun i=>hT.diag_nonneg)
      (hT.isHermitian.apply 0 1) hb
  have hn : ‖phase φ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hnorm : ‖T 0 1‖=a*b := by
    rw [h01,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg ha hb),hn,mul_one]
  have hTrep : spokeCorrection a b d φ=T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spokeCorrection,h0,h1,h01,h10]
  have hTzero : spokeCorrection a b d 0=alignedSamePort T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spokeCorrection,alignedSamePort,h0,h1,hnorm,phase_zero,Complex.star_def,Complex.conj_ofReal]
  have H := h a b d φ ha hb hd
  rw [pairStarRetained_det,pairStarRetained_det,hTrep,hTzero] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior

/-- A same-colour Schur correction must have the zero-phase negative
real cross entry if even the rank-one load cancelling its cross entry
cannot improve the determinant over the positive real rank-one load.
This is the sign extraction needed from a strong zero-flux sector
comparison, independent of the number of interior cores in that sector. -/
theorem same_port_sign_from_cancelling_load (z : ℂ)
    (h : Complex.normSq (z+(‖z‖:ℂ))≤0) :
    z=-(‖z‖:ℂ) := by
  have h0 : Complex.normSq (z+(‖z‖:ℂ))=0 :=
    le_antisymm h (Complex.normSq_nonneg _)
  have he : z+(‖z‖:ℂ)=0 := Complex.normSq_eq_zero.mp h0
  calc
    z = (z+(‖z‖:ℂ))-(‖z‖:ℂ) := by ring
    _ = _ := by rw [he,zero_sub]

/-- For opposite colours, a three-edge chain has negative imaginary
cross load at zero phase. If alignment with the actual complex entry
cannot improve the determinant, the entry is already negative
imaginary. No assumptions on its argument are needed. -/
theorem opposite_port_sign_from_aligned_load (z : ℂ)
    (h : Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(‖z‖:ℂ))) :
    z= -Complex.I*(‖z‖:ℂ) := by
  let c := ‖z‖
  have hc : c^2=z.re*z.re+z.im*z.im := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq]
  change Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(c:ℂ)) at h
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,mul_zero,
    sub_zero,zero_add,add_zero] at h
  have hs : z.re^2+(z.im+c)^2≤0 := by nlinarith only [hc,h]
  have hx : z.re^2=0 := le_antisymm (by linarith only [hs,sq_nonneg (z.im+c)]) (sq_nonneg _)
  have hy : (z.im+c)^2=0 := le_antisymm (by linarith only [hs,sq_nonneg z.re]) (sq_nonneg _)
  have hx' : z.re=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hx)
  have hy' : z.im+c=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hy)
  apply Complex.ext
  · simp [hx']
  · simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,zero_add]
    change z.im= -0 * 0 + -1 * c
    linarith only [hy']

end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Detected by the actual cancelled cross coupling, a zero-phase
same-colour physical sector must have its negative real cross sign.
This uses the comparison with the same weights on both sides. -/
theorem same_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hcomp : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      D*(1+S+T).det.re ≤ D*(1+S+alignedSamePort T).det.re) :
    SameShape S (dataOf D S) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,-1]
  let T := Jᴴ*S*J
  have hT : T.PosSemidef := hS.conjTranspose_mul_mul_same J
  have hT' : T=!![S 0 0,-S 0 1;-S 1 0,S 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T,J,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.diagonal_apply]
  obtain ⟨Q,h1,h2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT.isHermitian
  have hA : (alignedSamePort T).PosSemidef := by
    rw [hTQ]
    simpa using hT.conjTranspose_mul_mul_same Qᴴ
  have H := le_of_mul_le_mul_left (hcomp T hT) hD
  rw [psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hT),
    psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hA)] at H
  have Hn : ‖S 0 1+(‖S 0 1‖:ℂ)‖^2 ≤ 0 := by
    simp [hT',alignedSamePort,Matrix.one_apply,Matrix.add_apply] at H
    simp [H]
  have hz : S 0 1= -(‖S 0 1‖:ℂ) :=
    same_port_sign_from_cancelling_load _ (by rwa [Complex.normSq_eq_norm_sq])
  apply same_shape_zero D S hS
  rw [hz]
  exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg (S 0 1))

/-- The opposite-colour comparison is tested with the background
sector itself as the outside load. The maximal cross magnitude
forces the actual zero-phase imaginary direction. -/
theorem cross_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : ∀ i,0 ≤ S i i) (hskew : star (S 1 0)= -S 0 1)
    (hcomp :
      D*(1+S+S).det.re ≤ D*(1+S+
        (!![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
          -Complex.I*(‖S 0 1‖:ℂ),S 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    CrossShape S (dataOf D S) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
      -Complex.I*(‖S 0 1‖:ℂ),S 1 1]
  have hdiag (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ i,0 ≤ T i i) :
      ∀ i,0 ≤ (1+S+T) i i := by
    intro i
    simp only [Matrix.add_apply,Matrix.one_apply_eq]
    exact add_nonneg (add_nonneg zero_le_one (hs i)) (hT i)
  have hcross (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : star (T 1 0)= -T 0 1) :
      star ((1+S+T) 1 0)= -(1+S+T) 0 1 := by
    simp [Matrix.add_apply,hskew,hT,star_add,Matrix.one_apply] <;> ring
  have hAd : ∀ i,0 ≤ A i i := by
    intro i
    fin_cases i
    · simpa [A] using hs 0
    · simpa [A] using hs 1
  have hAk : star (A 1 0)= -A 0 1 := by
    simp [A,star_mul,star_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
  have H := le_of_mul_le_mul_left hcomp hD
  change (1+S+S).det.re ≤ (1+S+A).det.re at H
  rw [cross_two_det_re _ (hdiag S hs) (hcross S hskew),
    cross_two_det_re _ (hdiag A hAd) (hcross A hAk)] at H
  have Hn : Complex.normSq (S 0 1+S 0 1) ≤
      Complex.normSq (S 0 1-Complex.I*(‖S 0 1‖:ℂ)) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    simpa [A,Matrix.add_apply,Matrix.one_apply,sub_eq_add_neg,neg_mul] using H
  have hz := opposite_port_sign_from_aligned_load (S 0 1) Hn
  exact cross_shape_zero D S hs hskew ⟨‖S 0 1‖,norm_nonneg _,hz⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

/- Exact source component BenzenoidAnySchurColourParityV1 d82222cd09b48d02e736ef04f17ec76162601ec3 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

noncomputable def colourSignature {ι : Type*} [DecidableEq ι] (c : ι→Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>if c i then 1 else -1)

lemma colourSignature_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι→Bool) :
    colourSignature c*colourSignature c=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    cases hc : c i <;> simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,hc]
  · simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,h]

lemma colour_signature_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (i : m) (j : n) :
    (colourSignature cm*B*colourSignature cn) i j =
      if cm i=cn j then B i j else -B i j := by
  simp only [colourSignature,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases hi : cm i <;> cases hj : cn j <;> simp [hi,hj] <;> ring

lemma colour_signature_adjoint_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (hp : ∀ i j,star (C j i)=if cm i=cn j then B i j else -B i j) :
    Cᴴ=colourSignature cm*B*colourSignature cn := by
  ext i j
  exact (hp i j).trans (colour_signature_rect cm cn B i j).symm

lemma colour_signature_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (c : ι→Bool) (hD : IsUnit D.det)
    (hform : Dᴴ=colourSignature c*D*colourSignature c) :
    (D⁻¹)ᴴ=colourSignature c*D⁻¹*colourSignature c := by
  let J := colourSignature c
  have hJJ : J*J=1 := colourSignature_sq c
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hd := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      change Dᴴ=J*D*J at hform
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hd,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  rw [Matrix.conjTranspose_nonsing_inv,hInv]

/-- Elimination of arbitrary accumulated physical outside Schur loads
preserves the two-colour adjoint parity at the retained ports. -/
theorem schur_colour_signature {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (cm : m→Bool) (cn : n→Bool) (hD : IsUnit D.det)
    (ha : Aᴴ=colourSignature cm*A*colourSignature cm)
    (hb : Bᴴ=colourSignature cn*C*colourSignature cm)
    (hc : Cᴴ=colourSignature cm*B*colourSignature cn)
    (hd : Dᴴ=colourSignature cn*D*colourSignature cn) :
    let T := A-B*D⁻¹*C
    Tᴴ=colourSignature cm*T*colourSignature cm := by
  dsimp only
  let J := colourSignature cm
  let K := colourSignature cn
  have hk : K*K=1 := colourSignature_sq cn
  have hi := colour_signature_inverse D cn hD hd
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha,hb,hc,hi]
  change J*A*J-(J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(A-B*D⁻¹*C)*J
  have H : (J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(B*(D⁻¹*C))*J := by
    calc
      _ = J*(B*((K*K)*D⁻¹*(K*K)*C))*J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk];simp [Matrix.mul_assoc]
  rw [H,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAnySchurAccretiveEliminationV1 6438b0e33f4ea18224868074ffaf91d9ada6dde5 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- Elimination preserves the positive semidefinite Hermitian part of
a block matrix, even with general non-Hermitian cross blocks. This is
the outside-load estimate when several genuinely adjacent physical
core sectors have already been Schur-eliminated. -/
theorem accretive_schur_hermitianPart {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (hD : IsUnit D.det)
    (hpos : (Matrix.fromBlocks A B C D+(Matrix.fromBlocks A B C D)ᴴ).PosSemidef) :
    let T := A-B*D⁻¹*C
    (T+Tᴴ).PosSemidef := by
  classical
  let M := Matrix.fromBlocks A B C D
  let T := A-B*D⁻¹*C
  let F : Matrix (m⊕n) (m⊕Fin 0) ℂ :=
    Matrix.fromBlocks (1:Matrix m m ℂ) 0 (-(D⁻¹*C)) 0
  let N : Matrix (m⊕Fin 0) (m⊕Fin 0) ℂ := Matrix.fromBlocks T 0 0 0
  have hInv : D*D⁻¹=1 := Matrix.mul_nonsing_inv D hD
  have hcan : D*(-(D⁻¹*C))= -C := by
    rw [Matrix.mul_neg,←Matrix.mul_assoc,hInv,Matrix.one_mul]
  have hMF : M*F=Matrix.fromBlocks T (0:Matrix m (Fin 0) ℂ)
        (0:Matrix n m ℂ) (0:Matrix n (Fin 0) ℂ) := by
    unfold M F T
    rw [Matrix.fromBlocks_multiply,hcan]
    simp [Matrix.mul_neg,Matrix.mul_assoc,sub_eq_add_neg]
  have hF : Fᴴ*M*F=N := by
    rw [Matrix.mul_assoc,hMF]
    unfold F N
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp
  have hF' : Fᴴ*Mᴴ*F=Nᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hF
  have H := hpos.conjTranspose_mul_mul_same F
  change (Fᴴ*(M+Mᴴ)*F).PosSemidef at H
  rw [Matrix.mul_add,Matrix.add_mul,hF,hF'] at H
  have H' := H.submatrix (Sum.inl : m→m⊕Fin 0)
  have he : (N+Nᴴ).submatrix (Sum.inl : m→m⊕Fin 0) Sum.inl=T+Tᴴ := by
    ext i j
    rfl
  change (T+Tᴴ).PosSemidef
  rwa [he] at H'

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAdjacentImaginaryBlockPositiveV1 460155f4b53697a69b3e9d2b68e1b3e02717e892 -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Fresh standalone proof of the positive determinant of the
imaginary-coupled positive definite colour blocks. This rederives a
needed dependency rather than claiming restoration of the unavailable
old source BenzenoidTwoAdjacentBlockPositiveV2. -/
theorem imaginary_block_det_positive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (K : Matrix m n ℂ)
    (hP : P.PosDef) (hQ : Q.PosDef) :
    0<(Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q).det := by
  rw [Astra2.BenzenoidOneInterior.det_sector_schur _ _ _ _ hP.isUnit]
  have hs : Q-(-Complex.I • Kᴴ)*P⁻¹*(-Complex.I • K)=Q+Kᴴ*P⁻¹*K := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have h : (-Complex.I)*(-Complex.I)=(-1:ℂ) := by
      calc
        _=Complex.I^2 := by ring
        _=_ := Complex.I_sq
    rw [h,neg_one_smul,sub_neg_eq_add,Matrix.mul_assoc]
  rw [hs]
  exact mul_pos hP.det_pos (hQ.add_posSemidef (hP.inv.posSemidef.conjTranspose_mul_mul_same K)).det_pos

end Astra2.BenzenoidTwoAdjacent

/- Exact source component BenzenoidAnyAccretiveColourDetPositiveV1 8e4565626c5753d6e12bece5e7c5059b4d09cbea -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

lemma accretive_half_posDef {κ : Type*} [Fintype κ]
    (R : Matrix κ κ ℂ) (hR : (R+R).PosDef) : R.PosDef := by
  have H := hR.smul (show 0<(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (R+R)=R := by
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul] <;> ring
  rwa [he] at H

/-- A matrix with strictly positive Hermitian part and the actual
same-colour Hermitian / opposite-colour skew-Hermitian parity has
strictly positive real determinant. Unlike the basic bipartite
resolvent, its same-colour blocks can contain arbitrary genuine
previous Schur loads. -/
theorem accretive_colour_det_positive {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (color : ι→Bool)
    (hacc : (M+Mᴴ).PosDef)
    (hp : ∀ i j,star (M j i)=if color i=color j then M i j else -M i j) :
    0<M.det := by
  classical
  let X := {i : ι // color i≠false}
  let Y := {i : ι // ¬color i≠false}
  let P : Matrix X X ℂ := M.submatrix Subtype.val Subtype.val
  let Q : Matrix Y Y ℂ := M.submatrix Subtype.val Subtype.val
  let K : Matrix X Y ℂ := fun i j=>Complex.I*M i.val j.val
  have hx (i : X) : color i.val=true := by
    have H := i.property
    cases he : color i.val <;> simp_all
  have hy (i : Y) : color i.val=false := not_not.mp i.property
  have hP : P.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hx i).trans (hx j).symm))
  have hQ : Q.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hy i).trans (hy j).symm))
  have hP2 : (P+P).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : X→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : X→ι) Subtype.val=P+Pᴴ := by ext i j;rfl
    rwa [he,hP.eq] at H
  have hQ2 : (Q+Q).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : Y→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : Y→ι) Subtype.val=Q+Qᴴ := by ext i j;rfl
    rwa [he,hQ.eq] at H
  have he : M.submatrix (splitColor color false) (splitColor color false)=
      Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · change M i.val j.val= -Complex.I*(Complex.I*M i.val j.val)
      calc
        _ = -((Complex.I)^2)*M i.val j.val := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · have hne : color j.val≠color i.val := by rw [hx,hy];decide
      have hh := hp j.val i.val
      rw [if_neg hne] at hh
      have hs := congrArg star hh
      have hm : M i.val j.val= -star (M j.val i.val) := by simpa only [star_star,star_neg] using hs
      change M i.val j.val= -Complex.I*star (Complex.I*M j.val i.val)
      rw [hm,star_mul,show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I]]
      calc
        _ = (Complex.I)^2*star (M j.val i.val) := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · rfl
  rw [←Matrix.det_submatrix_equiv_self (splitColor color false) M,he]
  exact Astra2.BenzenoidTwoAdjacent.imaginary_block_det_positive P Q K (accretive_half_posDef P hP2) (accretive_half_posDef Q hQ2)

end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedOppositePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]


theorem align_opposite_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : star (T 1 0)= -T 0 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedOppositePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        ((∀ i,0 ≤ S i i) ∧ star (S 1 0)= -S 0 1)→
        (∀ i,0 ≤ (Qᴴ*S*Q) i i) ∧ star ((Qᴴ*S*Q) 1 0)= -(Qᴴ*S*Q) 0 1) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedOppositePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := cross_phase_exists (T 0 1)
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hT
  have hTalign : alignedOppositePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedOppositePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one];ring
        _=T 0 1*star q := by rw [←mul_assoc];exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0= -Complex.I*(‖T 0 1‖:ℂ) := by
        calc
          _=q*(-star (T 0 1)) := by rw [hT10]
          _=q*(-star ((-Complex.I*(‖T 0 1‖:ℂ))*q)) :=
            congrArg (fun z : ℂ=>q*(-star z)) hz
          _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_mul,star_neg,
              show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
              show star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) by simp [Complex.star_def]]
            ring
          _=_ := by rw [hq,mul_one]
      rw [h]
      ring
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  have Hdiag (S : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
    rw [hQ]
    unfold Q
    fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
    change star q*S 1 1*q=S 1 1
    rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
  have Hnorm (S : Matrix (Fin 2) (Fin 2) ℂ) : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
  refine ⟨Q,h₁,h₂,hTalign,?_,?_,?_⟩
  · intro d S
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S hS
    refine ⟨fun i=>by rw [Hdiag];exact hS.1 i,?_⟩
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,star_mul,hS.2]
  · intro S
    have heq : Qᴴ*(1+S+alignedOppositePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedOppositePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedOppositePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedOppositePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


end


section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph BigOperators

/-- The actual left three-sector layout: the central sector is an
original one-interior body, the other two are original catacondensed
bodies, all with genuine original inter-sector incidence. -/
structure SharedClusterLayout (H : Finset Cell) (a b : ℤ) (k : Fin 3) where
  p : SharedCase.SectorPartition (coreCells (leftA a b k) (leftB a b k) true) H
  rightInside : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k)
  hBpart : ∀ i,IsBenzenoid (p.part i)
  hRightUnique : ∀ w : Vertex,cellsOf w⊆p.part (sharedIndex k)→w=sharedRight a b k
  hOuterCata : ∀ i,i≠sharedIndex k→∀ w∈verts (p.part i),(cellsOf w∩p.part i).card≤2


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/- Genuine original physical lattice automorphisms, with both exact
cell and physical vertex maps. -/
namespace TripleLattice


structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d


def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]

lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]


lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)

lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]

lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]


end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)

def Auto.diag (e : Auto) (r : Vertex→ℝ) : Vertex→ℝ :=
  fun u=>r (e.vert.symm u)


lemma terminal_index_of_lace (a b : ℤ) (s : Bool) (w : Vertex) (h : lace (a,b,s) w) :
    ∃ k : Fin 3,terminal a b s k = w := by
  cases s
  · rcases (lace_down a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rcases (lace_up a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

lemma Auto.unloaded (e : Auto) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ)
    (u : Vertex) (h : unloadedAt W r u) :
    unloadedAt (e.phase W) (e.diag r) (e.vert u) := by
  exact ⟨by simpa [Auto.diag] using h.1,fun v=>by simpa [Auto.phase] using h.2 (e.vert.symm v)⟩

theorem Auto.protected (e : Auto) {H : Finset Cell}
    (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (h : coreProtected H W r) :
    coreProtected (H.image e.cell) (e.phase W) (e.diag r) := by
  intro a b s hf
  let v : Vertex := (a,b,s)
  let u := e.vert.symm v
  have hu : cellsOf u⊆H := (e.full_iff H u).mp (by simpa [u,v] using hf)
  have he : e.vert u = v := by simp [u]
  generalize hpre : u=w₀ at hu he
  obtain ⟨x,y,t⟩ := w₀
  obtain ⟨h0,h1⟩ := h x y t hu
  constructor
  · change unloadedAt (e.phase W) (e.diag r) v
    rw [←he]
    exact e.unloaded W r _ h0
  · intro j
    let w := terminal a b s j
    have hl : lace (e.vert (x,y,t)) (e.vert (e.vert.symm w)) := by
      rw [he,Equiv.apply_symm_apply]
      exact core_terminal_lace a b s j
    have hl' := (e.lace_iff _ _).mp hl
    obtain ⟨k,hk⟩:=terminal_index_of_lace x y t _ hl'
    have hw : e.vert (terminal x y t k)=w := by rw [hk,Equiv.apply_symm_apply]
    rw [←show e.vert (terminal x y t k)=terminal a b s j from hw]
    exact e.unloaded W r _ (h1 k)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- A set of full elementary triangles closed under adjacency across
a dual edge, regardless of component size or internal adjacency graph. -/
def closedFullCluster (H : Finset Cell) (C : Finset Vertex) : Prop :=
  (∀ v ∈ C,cellsOf v ⊆ H) ∧
  ∀ v ∈ C,∀ w : Vertex,cellsOf w ⊆ H → w ∉ C →
    (cellsOf v∩cellsOf w).card ≤ 1

/-- Every protected original star of a selected closed cluster is
disjoint from the protected star of an exterior full triangle.
A common terminal would be full itself, forcing an impossible
edge from the selected cluster to its complement. -/
theorem closed_cluster_one_star_disjoint (H : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C)
    (a b c d : ℤ) (s t : Bool)
    (ha : (a,b,s) ∈ C) (hb : cellsOf (c,d,t) ⊆ H) (hbc : (c,d,t) ∉ C) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧ ∀ j,terminal a b s i≠terminal c d t j := by
  have hna : (a,b,s)≠(c,d,t) := fun h=>hbc (h ▸ ha)
  have hbnd := hC.2 (a,b,s) ha (c,d,t) hb hbc
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro eq
    exact hno (eq ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro eq
    have h := core_terminal_lace c d t j
    rw [←eq] at h
    exact hno (lace_symm h)
  refine ⟨⟨hna,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
  intro j eq
  let w := terminal a b s i
  have hla : lace (a,b,s) w := core_terminal_lace a b s i
  have hlb : lace (c,d,t) w := by
    rw [show w=terminal c d t j from eq]
    exact core_terminal_lace c d t j
  let A := cellsOf (a,b,s)∩cellsOf w
  let B := cellsOf (c,d,t)∩cellsOf w
  have hA : A.card=2 := lace_shared_card_two hla
  have hB : B.card=2 := lace_shared_card_two hlb
  have hw : cellsOf w⊆H :=
    Astra2.BenzenoidCoreCombinatorics.common_terminal_forces_full
      H (cellsOf (a,b,s)) (cellsOf (c,d,t)) (cellsOf w)
      (hC.1 (a,b,s) ha) hb hA hB hbnd (cells_card w)
  by_cases hm : w ∈ C
  · have H := hC.2 w hm (c,d,t) hb hbc
    rw [Finset.inter_comm] at H
    change B.card≤1 at H
    omega
  · have H := hC.2 (a,b,s) ha w hw hm
    change A.card≤1 at H
    omega

/-- Any smaller physical region which contains no selected cluster
center as a full triangle makes every selected center and its actual
terminal vertices safe for arbitrary outside load realization.
No internal degree or cardinality bound on the selected cluster. -/
theorem closed_cluster_stars_away (H S : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C) (hsub : S⊆H)
    (hno : ∀ v∈C, ¬cellsOf v⊆S) :
    ∀ a b s,(a,b,s)∈C →
      awayFromCores S (a,b,s) ∧ ∀ j,awayFromCores S (terminal a b s j) := by
  intro a b s ha
  have H (c d : ℤ) (t : Bool) (hw : cellsOf (c,d,t)⊆S) :=
    closed_cluster_one_star_disjoint H C hC a b c d s t ha (hw.trans hsub)
      (fun h => hno (c,d,t) h hw)
  exact ⟨fun c d t hw=>(H c d t hw).1,fun j c d t hw=>(H c d t hw).2 j⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidThreeAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder


noncomputable def centerTripleMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,Complex.I*(t:ℂ),0;
    Complex.I*(t:ℂ),1,Complex.I*(t:ℂ);
    0,Complex.I*(t:ℂ),1]

noncomputable def centerTripleInverse (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1+2*(t:ℂ)^2)⁻¹ •
    !![1+(t:ℂ)^2,-Complex.I*(t:ℂ),-(t:ℂ)^2;
      -Complex.I*(t:ℂ),1,-Complex.I*(t:ℂ);
      -(t:ℂ)^2,-Complex.I*(t:ℂ),1+(t:ℂ)^2]

lemma centerTriple_denom_ne (t : ℝ) : (1+2*(t:ℂ)^2) ≠ 0 := by
  exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity)

theorem centerTriple_det (t : ℝ) :
    (centerTripleMatrix t).det = ((1+2*t^2:ℝ):ℂ) := by
  rw [centerTripleMatrix,Matrix.det_fin_three]
  simp
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem centerTriple_mul_inverse (t : ℝ) :
    centerTripleMatrix t*centerTripleInverse t=1 := by
  have hd' : (1+(t:ℂ)^2*2) ≠ 0 := by
    rw [mul_comm ((t:ℂ)^2) 2]
    exact centerTriple_denom_ne t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTripleMatrix,centerTripleInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [centerTriple_denom_ne t] <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;>
    field_simp [centerTriple_denom_ne t,hd'] <;> ring

theorem centerTriple_inv (t : ℝ) :
    (centerTripleMatrix t)⁻¹=centerTripleInverse t := by
  have H := centerTriple_mul_inverse t
  have hd : IsUnit (centerTripleMatrix t).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  calc
    _=(centerTripleMatrix t)⁻¹*1 := by simp
    _=(centerTripleMatrix t)⁻¹*(centerTripleMatrix t*centerTripleInverse t) := by rw [H]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd


end Astra2.BenzenoidThreeAdjacent

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators


def straightNativePathCluster (a b : ℤ) : Finset Vertex :=
  {(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def straightPhysicalRoot (a b : ℤ) : Fin 6 → Cell := ![(a,b),(a,b+1),(a,b+2),(a+1,b),(a+1,b+1),(a+1,b+2)]
def straightPhysicalCenter (a b : ℤ) : Fin 4 → Vertex := ![(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)]
def straightPhysicalPort (a b : ℤ) : Fin 6 → Vertex := ![(a-1,b,false),(a-1,b+1,false),(a,b-1,false),(a,b+2,true),(a+1,b,true),(a+1,b+1,true)]
def straightPhysicalEnds (i : Fin 6) : Fin 2 → Fin 6 := ![![0,2],![0,1],![1,3],![2,4],![4,5],![3,5]] i
def straightPhysicalPortCenter : Fin 6 → Fin 4 := ![1,3,1,2,0,2]
def straightPhysicalVertex (a b : ℤ) : Fin 6 ⊕ Fin 4 → Vertex :=
  Sum.elim (straightPhysicalPort a b) (straightPhysicalCenter a b)
def straightPhysicalCluster (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (straightPhysicalCenter a b)

lemma straightPhysicalCluster_native (a b : ℤ) :
    straightPhysicalCluster a b=TripleLattice.straightNativePathCluster a b := by
  ext v
  simp [straightPhysicalCluster,straightPhysicalCenter,TripleLattice.straightNativePathCluster,
    Fin.exists_fin_succ]
  constructor <;> intro h <;> rcases h with h|h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

lemma straightPhysicalRoot_image (a b : ℤ) :
    Finset.univ.image (straightPhysicalRoot a b) =
      cellsOf (a,b,false)∪cellsOf (a,b,true)∪cellsOf (a,b+1,false)∪cellsOf (a,b+1,true) := by
  ext z
  obtain ⟨i,j⟩ := z
  simp [straightPhysicalRoot,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysicalRoot_injective (a b : ℤ) : Function.Injective (straightPhysicalRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [straightPhysicalRoot,Prod.mk.injEq] <;> omega

lemma straightPhysicalEnds_injective (i : Fin 6) : Function.Injective (straightPhysicalEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [straightPhysicalEnds]

lemma straightPhysicalVertex_injective (a b : ℤ) : Function.Injective (straightPhysicalVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalVertex,straightPhysicalPort,straightPhysicalCenter,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalPort_root_iff (a b : ℤ) (i j : Fin 6) :
    straightPhysicalRoot a b i ∈ cellsOf (straightPhysicalPort a b j) ↔
      j ∈ Finset.univ.image (straightPhysicalEnds i) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalRoot,straightPhysicalPort,straightPhysicalEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysical_center_root_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    straightPhysicalRoot a b i ∈ cellsOf (straightPhysicalCenter a b j) ↔
      i ∈ ![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] j := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalRoot,straightPhysicalCenter,cellsOf,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalCenter_lace_iff (a b : ℤ) (i j : Fin 4) :
    lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      (i=0∧j=1)∨(i=1∧j=0)∨(i=0∧j=3)∨(i=3∧j=0)∨(i=2∧j=3)∨(i=3∧j=2) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalPort_center_lace_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    lace (straightPhysicalCenter a b j) (straightPhysicalPort a b i) ↔
      straightPhysicalPortCenter i=j := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalCenter,straightPhysicalPort,straightPhysicalPortCenter,
      lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalPort_is_center_terminal (a b : ℤ) (i : Fin 6) :
    ∃ j : Fin 3,straightPhysicalPort a b i=
      terminal (straightPhysicalCenter a b (straightPhysicalPortCenter i)).1
        (straightPhysicalCenter a b (straightPhysicalPortCenter i)).2.1
        (straightPhysicalCenter a b (straightPhysicalPortCenter i)).2.2 j := by
  fin_cases i <;>
    simp [straightPhysicalPort,straightPhysicalCenter,straightPhysicalPortCenter,terminal,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_port_other_sector (i j : Fin 6) :
    ∃ k : Fin 6,k≠i ∧ j∈Finset.univ.image (straightPhysicalEnds k) := by
  fin_cases i <;> fin_cases j <;> decide

lemma straightPhysical_center_other_sector (i : Fin 6) (j : Fin 4) :
    ∃ k : Fin 6,k≠i ∧ k∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] j := by
  fin_cases i <;> fin_cases j <;> decide

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open FluxCycle Finset
lemma straightPhysical_center_full {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (j : Fin 4) :
    cellsOf (straightPhysicalCenter a b j)⊆H :=
  hC.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma straightPhysical_no_full_port {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (j : Fin 6) :
    ¬cellsOf (straightPhysicalPort a b j)⊆H := by
  intro hf
  let k := straightPhysicalPortCenter j
  have hno : straightPhysicalPort a b j ∉ straightPhysicalCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := straightPhysicalVertex_injective a b
      (show straightPhysicalVertex a b (Sum.inr i)=straightPhysicalVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : straightPhysicalCenter a b k∈straightPhysicalCluster a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (straightPhysicalPort_center_lace_iff a b j k).mpr rfl
  have hcard := lace_shared_card_two hl
  have H := hC.2 _ hCk _ hf hno
  omega

lemma straightPhysical_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    straightPhysicalRoot a b i∈H := by
  have hm := Finset.mem_image_of_mem (straightPhysicalRoot a b) (Finset.mem_univ i)
  rw [straightPhysicalRoot_image] at hm
  have h0 := straightPhysical_center_full hC 0
  have h1 := straightPhysical_center_full hC 1
  have h2 := straightPhysical_center_full hC 2
  have h3 := straightPhysical_center_full hC 3
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3 hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

def straightPhysicalPathOrder : Fin 6 → Fin 6 := ![0,1,2,5,4,3]
def straightPhysicalPathInv : Fin 6 → Fin 6 := ![0,1,2,5,4,3]
lemma straightPhysicalPathOrder_inv (i : Fin 6) :
    straightPhysicalPathOrder (straightPhysicalPathInv i)=i := by fin_cases i <;> rfl
lemma straightPhysicalPathInv_order (i : Fin 6) :
    straightPhysicalPathInv (straightPhysicalPathOrder i)=i := by fin_cases i <;> rfl
def straightPhysicalCycleRoot (a b : ℤ) (i : Fin 6) : Cell :=
  straightPhysicalRoot a b (straightPhysicalPathOrder i)
lemma straightPhysicalCycleRoot_injective (a b : ℤ) :
    Function.Injective (straightPhysicalCycleRoot a b) := by
  intro i j h
  have H := straightPhysicalRoot_injective a b h
  simpa only [straightPhysicalPathInv_order] using congrArg straightPhysicalPathInv H
lemma straightPhysicalCycleRoot_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    straightPhysicalCycleRoot a b i∈H :=
  straightPhysical_root_mem hC _
lemma straightPhysical_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (straightPhysicalRoot a b i) d := by
  let j := straightPhysicalEnds i 0
  have hj : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b j) :=
    (straightPhysicalPort_root_iff a b i j).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp (straightPhysical_no_full_port hC j)
  exact ⟨d,hout,sector_cells_adj hj hd (fun e=>hout (e ▸ straightPhysical_root_mem hC i))⟩
lemma straightPhysical_cycle_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (straightPhysicalCycleRoot a b i) d :=
  straightPhysical_root_outside_neighbor H a b hC _
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset
open scoped SimpleGraph BigOperators
theorem straight_physical_outer_cycle_zero (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H)
    (h05 : flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 5)=0)
    (h14 : flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 4)=0)
    (h15 : flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 5)=0)
    (h24 : flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 4)=0)
    : ∀ i : Fin 5,flag p (straightPhysicalCycleRoot a b i.castSucc) (straightPhysicalCycleRoot a b i.succ)=0 := by
  classical
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hport0 : D (a-1) b=0 := Dout _ _ (straightPhysical_no_full_port hC 0)
  have hport1 : D (a-1) (b+1)=0 := Dout _ _ (straightPhysical_no_full_port hC 1)
  have hport2 : D a (b-1)=0 := Dout _ _ (straightPhysical_no_full_port hC 2)
  have hport3 : U a (b+2)=0 := Uout _ _ (straightPhysical_no_full_port hC 3)
  have hport4 : U (a+1) b=0 := Uout _ _ (straightPhysical_no_full_port hC 4)
  have hport5 : U (a+1) (b+1)=0 := Uout _ _ (straightPhysical_no_full_port hC 5)
  have hf05 : U a b+D a (b-1)=flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 5) := by
    change U a b+D a (b-1)=flag p (a,b) ((a+1),b)
    simpa only [h,show a+1=(a+1) by omega,show b-1=(b-1) by omega] using eH a b
  have hsum05 : U a b+D a (b-1)=0 := hf05.trans h05
  have hf14 : U a (b+1)+D a b=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 4) := by
    change U a (b+1)+D a b=flag p (a,(b+1)) ((a+1),(b+1))
    simpa only [h,show a+1=(a+1) by omega,show (b+1)-1=b by omega] using eH a (b+1)
  have hsum14 : U a (b+1)+D a b=0 := hf14.trans h14
  have hf15 : U a b+D a b=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 5) := by
    change U a b+D a b=flag p (a,(b+1)) ((a+1),b)
    rw [flag_symm p (a,(b+1)) ((a+1),b)]
    simpa only [d,show a+1=(a+1) by omega,show b+1=(b+1) by omega] using eD a b
  have hsum15 : U a b+D a b=0 := hf15.trans h15
  have hf24 : U a (b+1)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 4) := by
    change U a (b+1)+D a (b+1)=flag p (a,(b+2)) ((a+1),(b+1))
    rw [flag_symm p (a,(b+2)) ((a+1),(b+1))]
    simpa only [d,show a+1=(a+1) by omega,show (b+1)+1=(b+2) by omega] using eD a (b+1)
  have hsum24 : U a (b+1)+D a (b+1)=0 := hf24.trans h24
  have hf01 : U a b+D (a-1) b=flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 1) := by
    change U a b+D (a-1) b=flag p (a,b) (a,(b+1))
    simpa only [v,show b+1=(b+1) by omega,show a-1=(a-1) by omega] using eV a b
  have hf12 : U a (b+1)+D (a-1) (b+1)=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 2) := by
    change U a (b+1)+D (a-1) (b+1)=flag p (a,(b+1)) (a,(b+2))
    simpa only [v,show (b+1)+1=(b+2) by omega,show a-1=(a-1) by omega] using eV a (b+1)
  have hf23 : U a (b+2)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 3) := by
    change U a (b+2)+D a (b+1)=flag p (a,(b+2)) ((a+1),(b+2))
    simpa only [h,show a+1=(a+1) by omega,show (b+2)-1=(b+1) by omega] using eH a (b+2)
  have hf34 : U (a+1) (b+1)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 3) (straightPhysicalCycleRoot a b 4) := by
    change U (a+1) (b+1)+D a (b+1)=flag p ((a+1),(b+2)) ((a+1),(b+1))
    rw [flag_symm p ((a+1),(b+2)) ((a+1),(b+1))]
    simpa only [v,show (b+1)+1=(b+2) by omega,show (a+1)-1=a by omega] using eV (a+1) (b+1)
  have hf45 : U (a+1) b+D a b=flag p (straightPhysicalCycleRoot a b 4) (straightPhysicalCycleRoot a b 5) := by
    change U (a+1) b+D a b=flag p ((a+1),(b+1)) ((a+1),b)
    rw [flag_symm p ((a+1),(b+1)) ((a+1),b)]
    simpa only [v,show b+1=(b+1) by omega,show (a+1)-1=a by omega] using eV (a+1) b
  have hcore1 : U a b=0 := by
    simpa only [hport2,zero_add,add_zero] using hsum05
  have hcore0 : D a b=0 := by
    simpa only [hcore1,zero_add,add_zero] using hsum15
  have hcore3 : U a (b+1)=0 := by
    simpa only [hcore0,zero_add,add_zero] using hsum14
  have hcore2 : D a (b+1)=0 := by
    simpa only [hcore3,zero_add,add_zero] using hsum24
  intro i
  fin_cases i
  · change flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 1)=0
    simpa only [hcore1,hport0,zero_add,add_zero] using hf01.symm
  · change flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 2)=0
    simpa only [hcore3,hport1,zero_add,add_zero] using hf12.symm
  · change flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 3)=0
    simpa only [hcore2,hport3,zero_add,add_zero] using hf23.symm
  · change flag p (straightPhysicalCycleRoot a b 3) (straightPhysicalCycleRoot a b 4)=0
    simpa only [hcore2,hport5,zero_add,add_zero] using hf34.symm
  · change flag p (straightPhysicalCycleRoot a b 4) (straightPhysicalCycleRoot a b 5)=0
    simpa only [hcore0,hport4,zero_add,add_zero] using hf45.symm
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- Root-supported deletion preserves connectedness whenever the
retained genuine root edges connect all roots, regardless of shape. -/
theorem connected_delete_root_edges_of_reachable {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j)
    (hroot : ∀ i : Fin n,(G.deleteEdges E).Reachable (r i) (r k)) :
    (G.deleteEdges E).Connected := by
  classical
  let T := G.deleteEdges E
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈E
    · obtain ⟨i,j,rfl,rfl⟩ := hcut x y hc
      exact (hroot i).trans (hroot j).symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hG.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hG x y
  exact lift p

/-- Cutting a path of five genuine bridges separates all six distinct
roots, without an acyclicity assumption on the ambient graph. -/
theorem bridge_path_six_cut_separates {V : Type*} (T : SimpleGraph V)
    (r : Fin 6 → V) (hr : Function.Injective r) (E : Set (Sym2 V))
    (hpath : ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ))
    (hbridge : ∀ i : Fin 5,T.IsBridge s(r i.castSucc,r i.succ))
    (hcut : ∀ i : Fin 5,s(r i.castSucc,r i.succ)∈E) :
    ∀ i j : Fin 6,i≠j→¬(T.deleteEdges E).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges E
  let e (i : Fin 5) : Sym2 V := s(r i.castSucc,r i.succ)
  have he (i j : Fin 5) (h : i≠j) : e i≠e j := by
    intro eq
    change s(r i.castSucc,r i.succ)=s(r j.castSucc,r j.succ) at eq
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨eq,_⟩|⟨eq,eq'⟩
    · have h' := congrArg Fin.val (hr eq)
      exact h (Fin.ext h')
    · have h' := congrArg Fin.val (hr eq)
      have h'' := congrArg Fin.val (hr eq')
      simp only [Fin.val_castSucc,Fin.val_succ] at h' h''
      omega
  have hother (i j : Fin 5) (h : i≠j) :
      (T.deleteEdges {e i}).Reachable (r j.castSucc) (r j.succ) := by
    apply SimpleGraph.Adj.reachable
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hpath j,by simpa [e] using (he j i h.symm)⟩
  have hle (i : Fin 5) : F≤T.deleteEdges {e i} :=
    T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i))
  have h01 : ¬F.Reachable (r 0) (r 1) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (hp.mono (hle 0))
  have h02 : ¬F.Reachable (r 0) (r 2) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) ((hp.mono (hle 0)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h03 : ¬F.Reachable (r 0) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (((hp.mono (hle 0)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h04 : ¬F.Reachable (r 0) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) ((((hp.mono (hle 0)).trans ((hother 0 3 (by decide : (0:Fin 5)≠3)).symm)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h05 : ¬F.Reachable (r 0) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (((((hp.mono (hle 0)).trans ((hother 0 4 (by decide : (0:Fin 5)≠4)).symm)).trans ((hother 0 3 (by decide : (0:Fin 5)≠3)).symm)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h12 : ¬F.Reachable (r 1) (r 2) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) (hp.mono (hle 1))
  have h13 : ¬F.Reachable (r 1) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) ((hp.mono (hle 1)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h14 : ¬F.Reachable (r 1) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) (((hp.mono (hle 1)).trans ((hother 1 3 (by decide : (1:Fin 5)≠3)).symm)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h15 : ¬F.Reachable (r 1) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) ((((hp.mono (hle 1)).trans ((hother 1 4 (by decide : (1:Fin 5)≠4)).symm)).trans ((hother 1 3 (by decide : (1:Fin 5)≠3)).symm)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h23 : ¬F.Reachable (r 2) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) (hp.mono (hle 2))
  have h24 : ¬F.Reachable (r 2) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) ((hp.mono (hle 2)).trans ((hother 2 3 (by decide : (2:Fin 5)≠3)).symm))
  have h25 : ¬F.Reachable (r 2) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) (((hp.mono (hle 2)).trans ((hother 2 4 (by decide : (2:Fin 5)≠4)).symm)).trans ((hother 2 3 (by decide : (2:Fin 5)≠3)).symm))
  have h34 : ¬F.Reachable (r 3) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 3)) (hp.mono (hle 3))
  have h35 : ¬F.Reachable (r 3) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 3)) ((hp.mono (hle 3)).trans ((hother 3 4 (by decide : (3:Fin 5)≠4)).symm))
  have h45 : ¬F.Reachable (r 4) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 4)) (hp.mono (hle 4))
  intro i j hij hp
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact h01 hp
  · exact h02 hp
  · exact h03 hp
  · exact h04 hp
  · exact h05 hp
  · exact h01 hp.symm
  · exact hij rfl
  · exact h12 hp
  · exact h13 hp
  · exact h14 hp
  · exact h15 hp
  · exact h02 hp.symm
  · exact h12 hp.symm
  · exact hij rfl
  · exact h23 hp
  · exact h24 hp
  · exact h25 hp
  · exact h03 hp.symm
  · exact h13 hp.symm
  · exact h23 hp.symm
  · exact hij rfl
  · exact h34 hp
  · exact h35 hp
  · exact h04 hp.symm
  · exact h14 hp.symm
  · exact h24 hp.symm
  · exact h34 hp.symm
  · exact hij rfl
  · exact h45 hp
  · exact h05 hp.symm
  · exact h15 hp.symm
  · exact h25 hp.symm
  · exact h35 hp.symm
  · exact h45 hp.symm
  · exact hij rfl

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

def selectedStraightPhysicalCycleRoot (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) : ↑(H : Set Cell) :=
  ⟨straightPhysicalCycleRoot a b i,straightPhysicalCycleRoot_mem hC i⟩

def straightPhysicalChordCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {s(r 0,r 5),s(r 1,r 4),s(r 1,r 5),s(r 2,r 4)}

def straightPhysicalPathCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {e | ∃ i : Fin 5,e=s(r i.castSucc,r i.succ)}

lemma straightPhysicalChordCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈straightPhysicalChordCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  have H' : s(x,y)=s(r 0,r 5)∨s(x,y)=s(r 1,r 4)∨s(x,y)=s(r 1,r 5)∨s(x,y)=s(r 2,r 4) := by
    simpa [straightPhysicalChordCut] using h
  rcases H' with H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
    rcases H' with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨0,5,ex,ey⟩
  · exact ⟨5,0,ex,ey⟩
  · exact ⟨1,4,ex,ey⟩
  · exact ⟨4,1,ex,ey⟩
  · exact ⟨1,5,ex,ey⟩
  · exact ⟨5,1,ex,ey⟩
  · exact ⟨2,4,ex,ey⟩
  · exact ⟨4,2,ex,ey⟩
lemma straightPhysicalPathCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈straightPhysicalPathCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  obtain ⟨i,e⟩ := h
  rw [Sym2.eq_iff] at e
  rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨i.castSucc,i.succ,ex,ey⟩
  · exact ⟨i.succ,i.castSucc,ex,ey⟩

lemma straightPhysical_root_path_adj (a b : ℤ) (i : Fin 5) :
    cellGraph.Adj (straightPhysicalCycleRoot a b i.castSucc) (straightPhysicalCycleRoot a b i.succ) := by
  fin_cases i <;> simp [straightPhysicalCycleRoot,straightPhysicalPathOrder,straightPhysicalRoot,grid_neighbors,Prod.mk.injEq] <;> omega

/-- Deleting the four actual chord edges leaves a connected graph
with all five boundary path edges genuine bridges. -/
theorem straightPhysical_chord_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    let r := selectedStraightPhysicalCycleRoot H a b hC
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges (straightPhysicalChordCut r)
    T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStraightPhysicalCycleRoot H a b hC
  let E := straightPhysicalChordCut r
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>straightPhysicalCycleRoot_injective a b (congrArg Subtype.val e)
  have heSupport := straightPhysicalChordCut_support r
  have hpath (i : Fin 5) : T.Adj (r i.castSucc) (r i.succ) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨straightPhysical_root_path_adj a b i,?_⟩
    intro h
    have H' : s(r i.castSucc,r i.succ)=s(r 0,r 5)∨s(r i.castSucc,r i.succ)=s(r 1,r 4)∨s(r i.castSucc,r i.succ)=s(r 1,r 5)∨s(r i.castSucc,r i.succ)=s(r 2,r 4) := by
      simpa [E,straightPhysicalChordCut] using h
    rcases H' with H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
      rcases H' with ⟨e,e'⟩|⟨e,e'⟩ <;>
      have h := congrArg Fin.val (hr e) <;> have h' := congrArg Fin.val (hr e') <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at h h' <;> omega
  have hroot (i : Fin 6) : T.Reachable (r i) (r 0) := by
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact ((hpath 0).reachable.symm)
    · exact (((hpath 1).reachable.symm).trans ((hpath 0).reachable.symm))
    · exact ((((hpath 2).reachable.symm).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
    · exact (((((hpath 3).reachable.symm).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
    · exact ((((((hpath 4).reachable.symm).trans ((hpath 3).reachable.symm)).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
  have hconn : T.Connected := connected_delete_root_edges_of_reachable G hB.2.1 r 0 E heSupport hroot
  refine ⟨hconn,fun i=>⟨hpath i,?_⟩⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr (hpath i))).mpr
  intro u c hc he
  let φ : T →g cellGraph := ⟨Subtype.val, fun {_ _} h=>(SimpleGraph.deleteEdges_adj.mp h).1⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w∈(c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have hmap (i j : Fin 6) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (straightPhysicalCycleRoot a b i) (straightPhysicalCycleRoot a b j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hzero (i j : Fin 6) (hh : s(r i,r j)∈E) :
      flag p (straightPhysicalCycleRoot a b i) (straightPhysicalCycleRoot a b j)=0 := by
    by_contra hn
    have hc' := (hmap i j).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 hh
  have hn05 := hzero 0 5 (by simp [E,straightPhysicalChordCut])
  have hn14 := hzero 1 4 (by simp [E,straightPhysicalChordCut])
  have hn15 := hzero 1 5 (by simp [E,straightPhysicalChordCut])
  have hn24 := hzero 2 4 (by simp [E,straightPhysicalChordCut])
  have hflags := straight_physical_outer_cycle_zero H hB a b hC p hp hsup hn05 hn14 hn15 hn24 i
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  exact ((flag_nonzero p _ _).mpr ((hmap i.castSucc i.succ).mp ha)) hflags

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Removing the nine actual dual edges of a selected closed
four-center path separates the six physical roots into disjoint
nonempty connected, hole-free and strictly smaller original
benzenoids. Other full clusters may be arbitrarily large. -/
theorem straightPhysical_actual_cycle_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    ∃ p : RootedSectorPartitionAny (straightPhysicalCycleRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStraightPhysicalCycleRoot H a b hC
  have hr : Function.Injective r := fun _ _ e=>straightPhysicalCycleRoot_injective a b (congrArg Subtype.val e)
  let E := straightPhysicalChordCut r
  let T := G.deleteEdges E
  let E' := straightPhysicalPathCut r
  let F := T.deleteEdges E'
  have hdata := straightPhysical_chord_deleted_bridges H hB a b hC
  change T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) at hdata
  obtain ⟨hconnT,hpath⟩ := hdata
  have hsSupp := straightPhysicalPathCut_support r
  have hE := straightPhysicalChordCut_support r
  have hsep := bridge_path_six_cut_separates T r hr E'
    (fun i=>(hpath i).1) (fun i=>(hpath i).2) (fun i=>⟨i,rfl⟩)
  have hcover := root_supported_cut_cover T hconnT r 0 E' hsSupp
  let part : Fin 6 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 6) : straightPhysicalCycleRoot a b i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 6) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 6) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 6,c=straightPhysicalCycleRoot a b l) : c=straightPhysicalCycleRoot a b k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 6) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=straightPhysicalCycleRoot a b i ∧ v=straightPhysicalCycleRoot a b j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 6,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : RootedSectorPartitionAny (straightPhysicalCycleRoot a b) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F ≤ G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 6) : (cellGraph.induce (part i : Set Cell)).Connected :=
    componentCells_connected hle (r i)
  have hout (i : Fin 6) := straightPhysical_cycle_root_outside_neighbor H a b hC i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨rooted_partition_hole_free_general H hB part (straightPhysicalCycleRoot a b) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : straightPhysicalCycleRoot a b j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm


/-- Reindex the resolved actual boundary path back to the exact original
physical sparse-matrix sector order. No sector or adjacency is dropped. -/
theorem straightPhysical_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    ∃ p : RootedSectorPartitionAny (straightPhysicalRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  obtain ⟨p,hp⟩ := straightPhysical_actual_cycle_partition H hB a b hC
  have invinj : Function.Injective straightPhysicalPathInv := by
    intro i j h
    simpa only [straightPhysicalPathOrder_inv] using congrArg straightPhysicalPathOrder h
  let q : RootedSectorPartitionAny (straightPhysicalRoot a b) H :=
    { part := p.part ∘ straightPhysicalPathInv
      root_mem := by
         intro i
         simpa [straightPhysicalCycleRoot,straightPhysicalPathOrder_inv] using p.root_mem (straightPhysicalPathInv i)
      cover := by
         intro c
         constructor
         · intro h
           obtain ⟨i,hi⟩ := (p.cover c).mp h
           refine ⟨straightPhysicalPathOrder i,?_⟩
           change c∈p.part (straightPhysicalPathInv (straightPhysicalPathOrder i))
           rwa [straightPhysicalPathInv_order]
         · rintro ⟨i,hi⟩
           exact (p.cover c).mpr ⟨straightPhysicalPathInv i,hi⟩
      disj := by
         intro i j hij
         exact p.disj _ _ (fun h=>hij (invinj h))
      cross := by
         intro i j hij u hu v hv had
         have H := p.cross (straightPhysicalPathInv i) (straightPhysicalPathInv j)
           (fun h=>hij (invinj h)) u hu v hv had
         simpa [straightPhysicalCycleRoot,straightPhysicalPathOrder_inv] using H }
  exact ⟨q,fun i=>hp (straightPhysicalPathInv i)⟩
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators


def TripleLoadValid (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  if i=0∨i=1∨i=2 then S.PosSemidef else
    (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1

theorem triple_load_hermitianPart_psd (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : TripleLoadValid i S) : (S+Sᴴ).PosSemidef := by
  classical
  by_cases hi : i=0∨i=1∨i=2
  · have H : S.PosSemidef := by simpa [TripleLoadValid,hi] using hS
    rw [H.isHermitian.eq]
    exact H.add H
  · have H : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by
      simpa [TripleLoadValid,hi] using hS
    have h01 : star (S 0 1)= -S 1 0 := by
      have hh := congrArg star H.2
      have hh' : S 1 0= -star (S 0 1) := by simpa only [star_star,star_neg] using hh
      rw [hh',neg_neg]
    have hdiag (j : Fin 2) : star (S j j)=S j j := by
      rw [real_of_complex_nonneg _ (H.1 j)]
      simp [Complex.star_def]
    have he : S+Sᴴ=Matrix.diagonal (fun j=>S j j+S j j) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [Matrix.add_apply,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,hdiag,H.2,h01]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun j=>add_nonneg (H.1 j) (H.1 j))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable def straightPhysicalExtendB {ι : Type*} (i : Fin 6) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 6 ⊕ Fin 4) ℂ := fun u v=>match v with
    | .inl k=>if k=straightPhysicalEnds i 0 then B u 0 else if k=straightPhysicalEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def straightPhysicalExtendC {ι : Type*} (i : Fin 6) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) ι ℂ := fun u v=>match u with
    | .inl k=>if k=straightPhysicalEnds i 0 then C 0 v else if k=straightPhysicalEnds i 1 then C 1 v else 0
    | .inr _=>0

def straightPhysicalTerminalLift (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun u v=>
      if u=straightPhysicalEnds i 0 then
        if v=straightPhysicalEnds i 0 then S 0 0 else if v=straightPhysicalEnds i 1 then S 0 1 else 0
      else if u=straightPhysicalEnds i 1 then
        if v=straightPhysicalEnds i 0 then S 1 0 else if v=straightPhysicalEnds i 1 then S 1 1 else 0
      else 0

def straightPhysicalLiftSector (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ :=
  Matrix.fromBlocks (straightPhysicalTerminalLift i S) (0 : Matrix (Fin 6) (Fin 4) ℂ)
    (0 : Matrix (Fin 4) (Fin 6) ℂ) (0 : Matrix (Fin 4) (Fin 4) ℂ)

theorem straightPhysicalExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 6)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    straightPhysicalExtendC i C*P*straightPhysicalExtendB i B=straightPhysicalLiftSector i (C*P*B) := by
  have hne : straightPhysicalEnds i 1 ≠ straightPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (straightPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=straightPhysicalEnds i 0 <;> by_cases hu1 : u=straightPhysicalEnds i 1 <;>
      by_cases hv0 : v=straightPhysicalEnds i 0 <;> by_cases hv1 : v=straightPhysicalEnds i 1 <;>
      simp [straightPhysicalExtendC,straightPhysicalExtendB,straightPhysicalLiftSector,straightPhysicalTerminalLift,Matrix.mul_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [straightPhysicalExtendB,Matrix.mul_apply,straightPhysicalLiftSector]
  · simp [straightPhysicalExtendC,Matrix.mul_apply,straightPhysicalLiftSector]
  · simp [straightPhysicalExtendC,Matrix.mul_apply,straightPhysicalLiftSector]

lemma straightPhysicalLiftSector_neg (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    straightPhysicalLiftSector i (-S) = -straightPhysicalLiftSector i S := by
  have hne : straightPhysicalEnds i 1 ≠ straightPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (straightPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=straightPhysicalEnds i 0 <;> by_cases hu1 : u=straightPhysicalEnds i 1 <;>
      by_cases hv0 : v=straightPhysicalEnds i 0 <;> by_cases hv1 : v=straightPhysicalEnds i 1 <;>
      simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,Matrix.neg_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def tripleListedCorner (c : Cell) (k : Fin 6) : Vertex :=
  ![(c.1,c.2,true),(c.1-1,c.2,true),(c.1,c.2-1,true),
    (c.1-1,c.2-1,false),(c.1-1,c.2,false),(c.1,c.2-1,false)] k

def tripleShiftVertex (a b : ℤ) (w : Vertex) : Vertex :=
  (a+w.1,b+w.2.1,w.2.2)

lemma tripleListedCorner_cover (c : Cell) (w : Vertex) (hw : c∈cellsOf w) :
    ∃ k : Fin 6,w=tripleListedCorner c k := by
  obtain ⟨x,y,s⟩:=w
  obtain ⟨i,j⟩:=c
  cases s <;> simp [cellsOf,Prod.mk.injEq] at hw
  · rcases hw with h|h|h
    · exact ⟨4,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨5,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨3,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
  · rcases hw with h|h|h
    · exact ⟨0,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨1,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨2,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩

lemma tripleShiftVertex_injective (a b : ℤ) : Function.Injective (tripleShiftVertex a b) := by
  intro u v h
  obtain ⟨x,y,s⟩:=u
  obtain ⟨i,j,t⟩:=v
  simp [tripleShiftVertex,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalListedCorner_translate (a b : ℤ) (i : Fin 6) (k : Fin 6) :
    tripleListedCorner (straightPhysicalRoot a b i) k =
      tripleShiftVertex a b (tripleListedCorner (straightPhysicalRoot 0 0 i) k) := by
  fin_cases i <;> fin_cases k <;> simp [tripleListedCorner,straightPhysicalRoot,tripleShiftVertex,Prod.mk.injEq] <;> omega

lemma straightPhysicalVertex_translate (a b : ℤ) (k : Fin 6⊕Fin 4) :
    straightPhysicalVertex a b k = tripleShiftVertex a b (straightPhysicalVertex 0 0 k) := by
  rcases k with k|k <;> fin_cases k <;>
    simp [straightPhysicalVertex,straightPhysicalPort,straightPhysicalCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega


theorem straightPhysical_literal_corner_shared :
    ∀ (i j : Fin 6) (k l : Fin 6),i≠j →
      tripleListedCorner (straightPhysicalRoot 0 0 i) k = tripleListedCorner (straightPhysicalRoot 0 0 j) l →
      ∃ z : Fin 6⊕Fin 4,tripleListedCorner (straightPhysicalRoot 0 0 i) k=straightPhysicalVertex 0 0 z := by
  decide +kernel


theorem straightPhysical_root_shared_vertex (a b : ℤ) (i j : Fin 6) (hij : i≠j)
    (w : Vertex) (hi : straightPhysicalRoot a b i∈cellsOf w)
    (hj : straightPhysicalRoot a b j∈cellsOf w) :
    ∃ k : Fin 6⊕Fin 4,w=straightPhysicalVertex a b k := by
  obtain ⟨k,hk⟩:=tripleListedCorner_cover (straightPhysicalRoot a b i) w hi
  obtain ⟨l,hl⟩:=tripleListedCorner_cover (straightPhysicalRoot a b j) w hj
  rw [straightPhysicalListedCorner_translate] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=straightPhysical_literal_corner_shared i j k l hij H
  use z
  rw [hk,hz,←straightPhysicalVertex_translate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_global_other_root (a b : ℤ) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    ∃ j : Fin 6,j≠i ∧ straightPhysicalRoot a b j∈cellsOf (straightPhysicalVertex a b k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := straightPhysical_port_other_sector i k
    exact ⟨j,hji,(straightPhysicalPort_root_iff a b j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := straightPhysical_center_other_sector i k
    exact ⟨j,hji,(straightPhysical_center_root_iff a b j k).mpr hj⟩

theorem rootAny_straightPhysical_global_vertex_sector_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    straightPhysicalVertex a b k∈verts (p.part i) ↔
      straightPhysicalRoot a b i∈cellsOf (straightPhysicalVertex a b k) := by
  obtain ⟨j,hji,hj⟩ := straightPhysical_global_other_root a b i k
  have H' : straightPhysicalVertex a b k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,p.root_mem j,hj⟩
  constructor
  · intro h
    have e : straightPhysicalVertex a b k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H'⟩
    rw [rootAny_sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,p.root_mem i,h⟩

theorem rootAny_straightPhysical_sector_interior_unique {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (w : Vertex)
    (hw : ∀ k,w≠straightPhysicalVertex a b k) (i j : Fin 6)
    (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H' : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [rootAny_sector_vertices_inter_general p i j hn] at H'
  obtain ⟨k,hk⟩ := straightPhysical_root_shared_vertex a b i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H').1) ((corner_iff _ _).mp (Finset.mem_inter.mp H').2)
  exact hw k hk

/-- No selected full cluster triangle can lie wholly in one rooted
smaller sector. This invokes only the actual root membership and the
literal center incidence, not the desired energy theorem. -/
theorem straightPhysical_sector_selected_center_not_full {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (k : Fin 4) :
    ¬cellsOf (straightPhysicalCenter a b k)⊆p.part i := by
  intro hfull
  obtain ⟨j,hji,hj⟩ := straightPhysical_center_other_sector i k
  have hr := (straightPhysical_center_root_iff a b j k).mpr hj
  exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (hfull hr)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def straightPhysicalSectorKind : Fin 6 → Fin 4 := ![1,3,2,2,3,1]
def straightPhysicalActive (i : Fin 6) : Prop := straightPhysicalSectorKind i≠0
def straightPhysicalNext (a b : ℤ) : Fin 6 → Fin 2 → Vertex := ![![(a-1,b,true),(a,b-1,true)],![(a-1,b+1,true),(a-1,b+1,true)],![(a-1,b+2,true),(a-1,b+2,false)],![(a+1,b-1,true),(a+1,b-1,false)],![(a+1,b,false),(a+1,b,false)],![(a,b+2,false),(a+1,b+1,false)]]
def straightPhysicalGlobalSet (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (straightPhysicalVertex a b)

lemma straightPhysicalNext_root_mem (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) :
    straightPhysicalRoot a b i∈cellsOf (straightPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalRoot,cellsOf,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_injective (a b : ℤ) (i : Fin 6)
    (hi : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=2) :
    Function.Injective (straightPhysicalNext a b i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [straightPhysicalSectorKind,straightPhysicalNext,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_coincident (a b : ℤ) (i : Fin 6) (hi : straightPhysicalSectorKind i=3) :
    straightPhysicalNext a b i 0=straightPhysicalNext a b i 1 := by
  fin_cases i <;> simp_all [straightPhysicalSectorKind,straightPhysicalNext]

lemma straightPhysicalNext_color (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) :
    ((straightPhysicalNext a b i 0).2.2=(straightPhysicalNext a b i 1).2.2) ↔
      straightPhysicalSectorKind i≠2 := by
  fin_cases i <;> simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext]

lemma straightPhysicalNext_lace (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) :
    lace (straightPhysicalPort a b (straightPhysicalEnds i j)) (straightPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalPort,
      straightPhysicalEnds,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_not_global (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i)
    (j : Fin 2) (k : Fin 6⊕Fin 4) :
    straightPhysicalNext a b i j ≠ straightPhysicalVertex a b k := by
  rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalVertex,
      straightPhysicalCenter,straightPhysicalPort,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- This covers the actual inactive bent sector too: an exterior lace
would force the sector to be active, with the exact native next vertex. -/
lemma straightPhysicalNext_lace_unique (a b : ℤ) (i : Fin 6) (j : Fin 2) (w : Vertex)
    (hw : straightPhysicalRoot a b i∈cellsOf w)
    (hnot : ∀ k : Fin 6⊕Fin 4,w≠straightPhysicalVertex a b k)
    (hl : lace (straightPhysicalPort a b (straightPhysicalEnds i j)) w) :
    straightPhysicalActive i ∧ w=straightPhysicalNext a b i j := by
  obtain ⟨x,y,s⟩ := w
  have hn0 := hnot (.inr 0)
  have hn1 := hnot (.inr 1)
  have hn2 := hnot (.inr 2)
  have hn3 := hnot (.inr 3)
  have hp0 := hnot (.inl 0)
  have hp1 := hnot (.inl 1)
  have hp2 := hnot (.inl 2)
  have hp3 := hnot (.inl 3)
  have hp4 := hnot (.inl 4)
  have hp5 := hnot (.inl 5)
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalRoot,
      straightPhysicalPort,straightPhysicalVertex,straightPhysicalCenter,straightPhysicalEnds,cellsOf,
      lace_up,lace_down,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end ClusterBaseA
