import BaseCPart4

namespace ClusterBaseC

section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
theorem pair_root_shared_vertex_page1 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 1 i∈cellsOf w)
    (hj : pairRoot a b 1 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 1 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
theorem pair_root_shared_vertex_page2 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 2 i∈cellsOf w)
    (hj : pairRoot a b 2 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 2 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
theorem Zz170 (a b : ℤ) (o : Fin 3) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b o i∈cellsOf w)
    (hj : pairRoot a b o j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b o k := by
  fin_cases o
  · exact pair_root_shared_vertex_page0 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page1 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page2 a b i j hij w hi hj
lemma pair_port_other_sector (i j : Fin 4) :
    ∃ k : Fin 4, k≠i ∧ j∈Finset.univ.image (pairEnds k) := by
  fin_cases i <;> fin_cases j <;> decide
lemma pair_center_other_sector (i : Fin 4) (j : Fin 2) :
    ∃ k : Fin 4, k≠i ∧ ((k=0 ∧ j=0) ∨ (k=1 ∧ j=1) ∨ k=2 ∨ k=3) := by
  fin_cases i <;> fin_cases j <;> decide
lemma Zz159 (a b : ℤ) (o : Fin 3) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    ∃ j : Fin 4, j≠i ∧ pairRoot a b o j∈cellsOf (pairGlobalVertex a b o k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := pair_port_other_sector i k
    exact ⟨j,hji,(pairPort_root_iff a b o j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := pair_center_other_sector i k
    exact ⟨j,hji,(pairCenter_root_iff a b o j k).mpr hj⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
def pairGlobalSet (a b : ℤ) (o : Fin 3) : Finset Vertex :=
  Finset.univ.image (pairGlobalVertex a b o)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
lemma pairNext_colour (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    (pairNext a b o i j).2.2 =
      if i=0 then true else if i=1 then false else decide (j=0) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;> rfl
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz004
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
theorem Zz097 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) (i j : ι) :
    let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
    star (D⁻¹ j i) = if color i=color j then D⁻¹ i j else -D⁻¹ i j := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let eps (i : ι) : ℂ := if color i then 1 else -1
  let J := Matrix.diagonal eps
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (Zz034 A color false hA hz t))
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
end Astra2.Zz004
end
section
namespace Astra2.Zz001
open Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
lemma Zz400 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    (weightedShift A r t)⁻¹ i j =
      ((r i)⁻¹:ℝ)*((1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹ i j)*((r j)⁻¹:ℝ) := by
  rw [Zz388 A r hr color s hA hz t]
  simp [fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
lemma weighted_inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    star ((weightedShift A r t)⁻¹ j i)=
      if color i=color j then (weightedShift A r t)⁻¹ i j else -((weightedShift A r t)⁻¹ i j) := by
  have H := Zz097 (fluxNormalize A r) color
    (Zz080 A r hA) (Zz081 A r color hz) t i j
  dsimp only at H
  rw [Zz400 A r hr color s hA hz t j i,
    Zz400 A r hr color s hA hz t i j]
  have hi : star (((r i)⁻¹:ℝ):ℂ)=(((r i)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  have hj : star (((r j)⁻¹:ℝ):ℂ)=(((r j)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  simp only [star_mul,hi,hj,H]
  split_ifs <;> ring
lemma Zz399 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i : ι) :
    0≤(weightedShift A r t)⁻¹ i i := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hM : M.IsHermitian := Zz080 A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := Zz081 A r color hz
  have hN : 0<N.det := Zz034 M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  have H := Zz064 N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i i
  have Hr : 0≤(N⁻¹ i i).re := (sq_nonneg _).trans H.1
  have H' := Zz097 M color hM hM0 t i i
  change star (N⁻¹ i i)=if color i=color i then N⁻¹ i i else -(N⁻¹ i i) at H'
  rw [if_pos rfl] at H'
  have Hi := congrArg Complex.im H'
  simp only [Complex.star_def,Complex.conj_im] at Hi
  have hnon : 0≤N⁻¹ i i := RCLike.nonneg_iff.mpr ⟨Hr,by change (N⁻¹ i i).im=0; linarith only [Hi]⟩
  have hrinv : 0≤(((r i)⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr (hr i).le
  rw [Zz400 A r hr color s hA hz t i i]
  exact mul_nonneg (mul_nonneg hrinv hnon) hrinv
end Astra2.Zz001
end
section
namespace Astra2.Zz001
open Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
theorem Zz393 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ i i).re ∧
      ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ j j).re := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hM : M.IsHermitian := Zz080 A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := Zz081 A r color hz
  have hN : 0<N.det := Zz034 M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  obtain ⟨h0,h1⟩ := Zz064 N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i j
  have hinv (u : ι) : 0≤(r u)⁻¹ ∧ (r u)⁻¹≤1 :=
    ⟨inv_nonneg.mpr (hrp u).le,(inv_le_one₀ (hrp u)).mpr (hr u)⟩
  have H (u v : ι) : (weightedShift A r t)⁻¹ u v=
      (((r u)⁻¹:ℝ):ℂ)*N⁻¹ u v*(((r v)⁻¹:ℝ):ℂ) :=
    Zz400 A r hrp color s hA hz t u v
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
theorem Zz394 {ι : Type*} [Fintype ι] [DecidableEq ι]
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
  have hD : 0<D.det := Zz387 A r hrp color s hA hz t
  have he : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [Zz078];rfl
  have hDiag (i : Fin 2) : 0≤R i i :=
    Zz399 A r hrp color s hA hz t _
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
  obtain ⟨hA,hB⟩ := Zz393 A r hr color s hA hz t (e 0) (e 1)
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
end Astra2.Zz001
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz004
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
theorem pair_root_port_edges (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (w : Vertex) :
    IsEdge {pairRoot a b o i} (pairPort a b o (pairEnds i j)) w ↔
      w=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ w=pairNext a b o i j := by
  obtain ⟨x,y,t⟩ := w
  fin_cases o <;> fin_cases i <;> fin_cases j <;> cases t <;>
    simp [edge_singleton_lace_iff,lace_up,lace_down,pairRoot,pairPort,pairEnds,pairCenter,
      pairLower,pairNext,pairPortCenterIndex,cellsOf,Prod.mk.injEq] <;> omega
theorem pair_ports_no_lace (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    ¬ lace (pairPort a b o i) (pairPort a b o j) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairPort,lace_up,lace_down,Prod.mk.injEq] <;> omega
theorem pair_center_lace (a b : ℤ) (o : Fin 3) (j : Fin 2) (w : Vertex) :
    lace (pairCenter a b o j) w ↔
      w=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ w=pairPort a b o k := by
  obtain ⟨x,y,t⟩ := w
  fin_cases o <;> fin_cases j <;> cases t <;>
    simp [pairCenter,pairLower,pairPort,pairPortCenterIndex,lace_up,lace_down,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
lemma pair_lace_centers (a b : ℤ) (o : Fin 3) :
    lace (pairCenter a b o 0) (pairCenter a b o 1) := by
  fin_cases o <;> simp [pairCenter,pairLower,lace_up]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz004 Matrix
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
noncomputable def centerTerminalB (t : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j=>if pairPortCenterIndex i=j then Complex.I*(t:ℂ) else 0
noncomputable def centerTerminalC (t : ℝ) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex j=i then Complex.I*(t:ℂ) else 0
noncomputable def centralContribution (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex i=pairPortCenterIndex j then (centerA (t^2):ℂ)
    else -Complex.I*((t*centerA (t^2):ℝ):ℂ)
theorem centerPair_schur (t : ℝ) :
    -(centerTerminalB t*(centerPairMatrix t)⁻¹*centerTerminalC t)=centralContribution t := by
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTerminalB,centerTerminalC,centerPairInverse,centralContribution,pairPortCenterIndex,
      centerA,Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,Fin.sum_univ_two] <;>
    push_cast <;>
    field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
    ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring
noncomputable def pairCentralBlock (t : ℝ) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 4) (Fin 4) ℂ) (centerTerminalB t)
    (centerTerminalC t) (centerPairMatrix t)
theorem centerPair_eliminate (t : ℝ) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.fromBlocks P (centerTerminalB t) (centerTerminalC t) (centerPairMatrix t)).det =
      ((1+t^2:ℝ):ℂ)*(P+centralContribution t).det := by
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix t) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det,←sub_neg_eq_add,←centerPair_schur]
  ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
noncomputable def pairExtendB {ι : Type*} (i : Fin 4) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 4 ⊕ Fin 2) ℂ := fun u v=>match v with
    | .inl k=>if k=pairEnds i 0 then B u 0 else if k=pairEnds i 1 then B u 1 else 0
    | .inr _=>0
noncomputable def pairExtendC {ι : Type*} (i : Fin 4) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 4 ⊕ Fin 2) ι ℂ := fun u v=>match u with
    | .inl k=>if k=pairEnds i 0 then C 0 v else if k=pairEnds i 1 then C 1 v else 0
    | .inr _=>0
def pairTerminalLift (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := fun u v=>
      if u=pairEnds i 0 then
        if v=pairEnds i 0 then S 0 0 else if v=pairEnds i 1 then S 0 1 else 0
      else if u=pairEnds i 1 then
        if v=pairEnds i 0 then S 1 0 else if v=pairEnds i 1 then S 1 1 else 0
      else 0
def pairLiftSector (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (pairTerminalLift i S) (0 : Matrix (Fin 4) (Fin 2) ℂ)
    (0 : Matrix (Fin 2) (Fin 4) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ)
theorem Zz136 {ι : Type*} [Fintype ι] (i : Fin 4)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    pairExtendC i C*P*pairExtendB i B=pairLiftSector i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [pairExtendC,pairExtendB,pairLiftSector,pairTerminalLift,pairEnds,Matrix.mul_apply]
  · simp [pairExtendB,Matrix.mul_apply,pairLiftSector]
  · simp [pairExtendC,Matrix.mul_apply,pairLiftSector]
  · simp [pairExtendC,Matrix.mul_apply,pairLiftSector]
lemma pairLiftSector_neg (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairLiftSector i (-S) = -pairLiftSector i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [pairLiftSector,pairTerminalLift,pairEnds,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable def pairTerminalSum (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := 1+∑ i,pairTerminalLift i (S i)
lemma pairCentralBlock_add_lifts (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    pairCentralBlock t+((∑ i : Fin 4,pairLiftSector i (S i)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) =
    Matrix.fromBlocks (pairTerminalSum S) (centerTerminalB t) (centerTerminalC t) (centerPairMatrix t) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [pairCentralBlock,pairLiftSector,pairTerminalSum,Matrix.add_apply,Matrix.sum_apply]
lemma Zz132 (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (pairCentralBlock t+((∑ i : Fin 4,pairLiftSector i (S i)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ)).det =
      ((1+t^2:ℝ):ℂ)*(pairTerminalSum S+centralContribution t).det := by
  rw [pairCentralBlock_add_lifts,centerPair_eliminate]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators
end Astra2.Zz001.WeightedDet
end
section
namespace Astra2.Zz001.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder
end Astra2.Zz001.WeightedDet
end
section
namespace Astra2.Zz001.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder
end Astra2.Zz001.WeightedDet
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.FluxPermCycle
open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph
end Astra2.Zz001.Geometry.FluxPermCycle
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix ComplexOrder
open Finset Equiv Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Equiv
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Equiv
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz004
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem Zz107 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (pairGauge θ g) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (pairGauge θ g) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Zz105,Zz105]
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz004
open Astra2.Zz001 Matrix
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
  refine ⟨φ,Zz191 _ (hS.diag_nonneg (i:=0)),
    Zz191 _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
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
    rw [Zz191 _ H,←Zz057 _ H,norm_neg]
  have hφ : S 0 1= -(‖S 0 1‖:ℂ) := by linear_combination -H0
  refine ⟨Zz191 _ (hS.diag_nonneg (i:=0)),
    Zz191 _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using hφ
  · rw [← hS.isHermitian.apply 1 0,hφ,star_neg]
    simp [dataOf,phase_zero,Complex.star_def,Complex.conj_ofReal]
lemma cross_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    ∃ φ, CrossShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := cross_phase_exists (S 0 1)
  refine ⟨φ,Zz191 _ (hdiag 0),
    Zz191 _ (hdiag 1),hφ,?_⟩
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
  refine ⟨Zz191 _ (hdiag 0),
    Zz191 _ (hdiag 1),?_,?_⟩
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
end Astra2.Zz004
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
theorem Zz157 (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (s e f g : SectorData) (φ ψ η ξ : ℝ)
    (hs : SameShape (S 0) s φ) (he : SameShape (S 1) e ψ)
    (hf : CrossShape (S 2) f η) (hg : CrossShape (S 3) g ξ) :
    pairTerminalSum S+centralContribution t =
      adjacentCore (centerA (t^2)) (t*centerA (t^2)) s e f g φ ψ η ξ := by
  obtain ⟨hs0,hs1,hs01,hs10⟩ := hs
  obtain ⟨he0,he1,he01,he10⟩ := he
  obtain ⟨hf0,hf1,hf01,hf10⟩ := hf
  obtain ⟨hg0,hg1,hg01,hg10⟩ := hg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTerminalSum,pairTerminalLift,pairEnds,centralContribution,pairPortCenterIndex,
      adjacentCore,coreMatrix,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_four,Matrix.one_apply,
      hs0,hs1,hs01,hs10,he0,he1,he01,he10,hf0,hf1,hf01,hf10,hg0,hg1,hg01,hg10] <;> push_cast <;> ring
lemma Zz156 (t : ℝ) :
    centerA (t^2)^2+(t*centerA (t^2))^2=centerA (t^2)*t^2 := by
  unfold centerA
  field_simp [show 1+t^2≠0 by positivity]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz004
end Astra2.Zz004
end
section
namespace Astra2.Zz004
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001
end Astra2.Zz004
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz004
open scoped Matrix ComplexOrder BigOperators
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
lemma Zz149 (a b : ℤ) (o : Fin 3) (k : Fin 4) :
    ∃ j : Fin 3,pairPort a b o k=
      terminal (pairCenter a b o (pairPortCenterIndex k)).1
        (pairCenter a b o (pairPortCenterIndex k)).2.1
        (pairCenter a b o (pairPortCenterIndex k)).2.2 j := by
  fin_cases o <;> fin_cases k
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma locallyIsolatedPair_symm {H : Finset Cell} {u v : Vertex}
    (h : locallyIsolatedPair H u v) : locallyIsolatedPair H v u :=
  fun w hw huv hwu=>(h w hw hwu huv).symm
theorem selected_pair_one_star_disjoint (H : Finset Cell) (a b c d : ℤ)
    (s t : Bool) (v : Vertex) (hisol : locallyIsolatedPair H (a,b,s) v)
    (ha : cellsOf (a,b,s)⊆H) (hb : cellsOf (c,d,t)⊆H)
    (hna : (a,b,s)≠(c,d,t)) (hnb : v≠(c,d,t)) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧
        ∀ j,terminal a b s i≠terminal c d t j := by
  have hbnd := hisol (c,d,t) hb hna.symm hnb.symm
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro e
    exact hno (e ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro e
    have h := core_terminal_lace c d t j
    rw [←e] at h
    exact hno (lace_symm h)
  refine ⟨⟨hna,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
  intro j e
  let w := terminal a b s i
  have hla : lace (a,b,s) w := core_terminal_lace a b s i
  have hlb : lace (c,d,t) w := by rw [show w=terminal c d t j from e];exact core_terminal_lace c d t j
  let A := cellsOf (a,b,s)∩cellsOf w
  let B := cellsOf (c,d,t)∩cellsOf w
  have hA : A.card=2 := lace_shared_card_two hla
  have hB : B.card=2 := lace_shared_card_two hlb
  have hw : cellsOf w⊆H :=
    Astra2.Zz000.Zz056
      H (cellsOf (a,b,s)) (cellsOf (c,d,t)) (cellsOf w) ha hb hA hB
      hbnd.1 (cells_card w)
  have hne : w≠v := by
    intro he
    have hh := lace_shared_card_two hlb
    rw [he,Finset.inter_comm] at hh
    omega
  have hbound := (hisol w hw hla.1.symm hne).1
  change A.card≤1 at hbound
  omega
theorem selected_pair_partition_core_away {H : Finset Cell}
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o))
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) :
    (∀ k,awayFromCores (p.part i) (pairCenter a b o k)) ∧
      (∀ k,awayFromCores (p.part i) (pairPort a b o k)) := by
  classical
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hne (w : Vertex) (hw : cellsOf w⊆p.part i) (k : Fin 2) :
      pairCenter a b o k≠w := by
    intro e
    let j : Fin 4 := if i=2 then 3 else 2
    have hji : j≠i := by
      dsimp [j]
      split_ifs with hi
      · subst i; decide
      · exact Ne.symm hi
    have hj : j=2∨j=3 := by dsimp [j];split_ifs <;> simp
    have Hroot : pairRoot a b o j∈cellsOf (pairCenter a b o k) :=
      (pairCenter_root_iff a b o j k).mpr (Or.inr (Or.inr hj))
    rw [e] at Hroot
    exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (hw Hroot)
  have starSafe (k : Fin 2) : awayFromCores (p.part i) (pairCenter a b o k) ∧
      ∀ j, awayFromCores (p.part i) (terminal (pairCenter a b o k).1
        (pairCenter a b o k).2.1 (pairCenter a b o k).2.2 j) := by
    have hfull (k : Fin 2) : cellsOf (pairCenter a b o k)⊆H := by
      fin_cases k
      · exact hu
      · exact hv
    have hiso' (k : Fin 2) : locallyIsolatedPair H (pairCenter a b o k)
        (pairCenter a b o (1-k)) := by
      fin_cases k
      · exact hiso
      · exact locallyIsolatedPair_symm hiso
    have hkfull := hfull k
    have hkiso := hiso' k
    have hnk (w : Vertex) (hw : cellsOf w⊆p.part i) := hne w hw k
    generalize he : pairCenter a b o k=z at hkfull hkiso hnk ⊢
    obtain ⟨x,y,s⟩ := z
    have hstar (c d : ℤ) (t : Bool) (hw : cellsOf (c,d,t)⊆p.part i) :=
      selected_pair_one_star_disjoint H x y c d s t (pairCenter a b o (1-k))
        (by exact hkiso) (by exact hkfull)
        (hw.trans hsub) (hnk (c,d,t) hw)
        (hne (c,d,t) hw (1-k))
    exact ⟨fun c d t hw=>(hstar c d t hw).1,fun j c d t hw=>(hstar c d t hw).2 j⟩
  refine ⟨fun k=>(starSafe k).1,fun k=>?_⟩
  obtain ⟨j,hj⟩ := Zz149 a b o k
  rw [hj]
  exact (starSafe (pairPortCenterIndex k)).2 j
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
def closedFullCluster (H : Finset Cell) (C : Finset Vertex) : Prop :=
  (∀ v ∈ C,cellsOf v ⊆ H) ∧
  ∀ v ∈ C,∀ w : Vertex,cellsOf w ⊆ H → w ∉ C →
    (cellsOf v∩cellsOf w).card ≤ 1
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
    Astra2.Zz000.Zz056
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz003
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
lemma Zz053 (t : ℝ) : (1+2*(t:ℂ)^2) ≠ 0 := by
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
    exact Zz053 t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTripleMatrix,centerTripleInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [Zz053 t] <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;>
    field_simp [Zz053 t,hd'] <;> ring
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
def Zz359 (j : Fin 5) : Fin 3 := ![0,0,2,2,1] j
noncomputable def Zz050 (t : ℝ) : Matrix (Fin 5) (Fin 3) ℂ :=
  fun i j => if Zz359 i=j then Complex.I*(t:ℂ) else 0
noncomputable def Zz051 (t : ℝ) : Matrix (Fin 3) (Fin 5) ℂ :=
  fun i j => if Zz359 j=i then Complex.I*(t:ℂ) else 0
noncomputable def Zz049 (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => (t:ℂ)^2*centerTripleInverse t (Zz359 i) (Zz359 j)
theorem centerTriple_schur (t : ℝ) :
    -(Zz050 t*(centerTripleMatrix t)⁻¹*Zz051 t) =
      Zz049 t := by
  rw [centerTriple_inv]
  ext i j
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_three,
    Zz050,Zz051,Zz049]
  fin_cases i <;> fin_cases j <;>
    simp [Zz359] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
noncomputable def tripleEndpointMass (t : ℝ) : ℝ :=
  t^2*(1+t^2)/(1+2*t^2)
noncomputable def tripleMiddleMass (t : ℝ) : ℝ :=
  t^2/(1+2*t^2)
noncomputable def tripleCrossEndpoints (t : ℝ) : ℝ :=
  t^4/(1+2*t^2)
noncomputable def tripleCrossMiddle (t : ℝ) : ℝ :=
  t^3/(1+2*t^2)
theorem Zz052 (t : ℝ) (i j : Fin 5) :
    Zz049 t i j =
      if Zz359 i=Zz359 j then
        if Zz359 i=1 then (tripleMiddleMass t:ℂ) else (tripleEndpointMass t:ℂ)
      else if Zz359 i=1 ∨ Zz359 j=1 then
        -Complex.I*(tripleCrossMiddle t:ℂ)
      else -(tripleCrossEndpoints t:ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [Zz049,Zz359,centerTripleInverse,
      tripleEndpointMass,tripleMiddleMass,tripleCrossEndpoints,tripleCrossMiddle,
      Matrix.smul_apply] <;> push_cast <;> ring
theorem centerTriple_eliminate (t : ℝ) (P : Matrix (Fin 5) (Fin 5) ℂ) :
    (Matrix.fromBlocks P (Zz050 t) (Zz051 t)
      (centerTripleMatrix t)).det =
      ((1+2*t^2:ℝ):ℂ)*(P+Zz049 t).det := by
  have hd : IsUnit (centerTripleMatrix t).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  letI : Invertible (centerTripleMatrix t) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerTriple_det,
    ←sub_neg_eq_add,←centerTriple_schur]
  ring
end Astra2.Zz003
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.Zz003
def tripleRoot (a b : ℤ) : Fin 5 → Cell :=
  ![(a,b),(a+1,b),(a+2,b),(a+1,b+1),(a,b+1)]
def triplePhysicalCenter (a b : ℤ) : Fin 3 → Vertex :=
  ![(a,b,true),(a,b,false),(a+1,b,true)]
def triplePhysicalPort (a b : ℤ) : Fin 5 → Vertex :=
  ![(a,b-1,false),(a-1,b,false),(a+1,b-1,false),(a+1,b,false),(a,b+1,true)]
def tripleEnds (i : Fin 5) : Fin 2 → Fin 5 :=
  ![![0,1],![0,2],![2,3],![3,4],![1,4]] i
def triplePhysicalVertex (a b : ℤ) : Fin 5 ⊕ Fin 3 → Vertex :=
  Sum.elim (triplePhysicalPort a b) (triplePhysicalCenter a b)
lemma tripleRoot_image (a b : ℤ) :
    Finset.univ.image (tripleRoot a b) =
      cellsOf (a,b,true)∪cellsOf (a,b,false)∪cellsOf (a+1,b,true) := by
  ext z
  obtain ⟨i,j⟩ := z
  simp [tripleRoot,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma tripleRoot_injective (a b : ℤ) : Function.Injective (tripleRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [tripleRoot,Prod.mk.injEq] <;> omega
lemma Zz358 (a b : ℤ) :
    Function.Injective (triplePhysicalVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [triplePhysicalVertex,triplePhysicalPort,triplePhysicalCenter,Prod.mk.injEq] <;> omega
lemma tripleEnds_injective (i : Fin 5) : Function.Injective (tripleEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [tripleEnds]
lemma triplePort_root_iff (a b : ℤ) (i j : Fin 5) :
    tripleRoot a b i ∈ cellsOf (triplePhysicalPort a b j) ↔
      j ∈ Finset.univ.image (tripleEnds i) := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleRoot,triplePhysicalPort,tripleEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma Zz347 (a b : ℤ) (i j : Fin 3) :
    lace (triplePhysicalCenter a b i) (triplePhysicalCenter a b j) ↔
      (i=0∧j=1)∨(i=1∧j=0)∨(i=1∧j=2)∨(i=2∧j=1) := by
  fin_cases i <;> fin_cases j <;>
    simp [triplePhysicalCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega
lemma Zz360 (a b : ℤ) (i : Fin 5) (j : Fin 3) :
    lace (triplePhysicalCenter a b j) (triplePhysicalPort a b i) ↔
      Zz359 i=j := by
  fin_cases i <;> fin_cases j <;>
    simp [triplePhysicalCenter,triplePhysicalPort,Zz359,
      lace_up,lace_down,Prod.mk.injEq] <;> omega
lemma Zz361 (a b : ℤ) (i : Fin 5) :
    ∃ j : Fin 3, triplePhysicalPort a b i=
      terminal (triplePhysicalCenter a b (Zz359 i)).1
        (triplePhysicalCenter a b (Zz359 i)).2.1
        (triplePhysicalCenter a b (Zz359 i)).2.2 j := by
  fin_cases i <;>
    simp [triplePhysicalPort,triplePhysicalCenter,Zz359,terminal,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset
open scoped SimpleGraph BigOperators
def tripleCluster (a b : ℤ) : Finset Vertex := Finset.univ.image (triplePhysicalCenter a b)
lemma triple_center_full {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (tripleCluster a b)) (j : Fin 3) :
    cellsOf (triplePhysicalCenter a b j)⊆H :=
  hC.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
lemma triple_no_full_port {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (tripleCluster a b)) (j : Fin 5) :
    ¬cellsOf (triplePhysicalPort a b j)⊆H := by
  intro hf
  let k := Astra2.Zz003.Zz359 j
  have hno : triplePhysicalPort a b j ∉ tripleCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := Zz358 a b
      (show triplePhysicalVertex a b (Sum.inr i)=triplePhysicalVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : triplePhysicalCenter a b k∈tripleCluster a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (Zz360 a b j k).mpr rfl
  have hcard := lace_shared_card_two hl
  have H := hC.2 _ hCk _ hf hno
  omega
lemma triple_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (tripleCluster a b)) (i : Fin 5) :
    tripleRoot a b i∈H := by
  have hm := Finset.mem_image_of_mem (tripleRoot a b) (Finset.mem_univ i)
  rw [tripleRoot_image] at hm
  have h0 := triple_center_full hC 0
  have h1 := triple_center_full hC 1
  have h2 := triple_center_full hC 2
  exact Finset.union_subset (Finset.union_subset h0 h1) h2 hm
theorem triple_physical_cycle_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (tripleCluster a b))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H) :
    let r := tripleRoot a b
    flag p (r 0) (r 1)=flag p (r 0) (r 4) ∧
    flag p (r 2) (r 1)=flag p (r 2) (r 3) ∧
    flag p (r 3) (r 1)=flag p (r 2) (r 3)+flag p (r 3) (r 4) ∧
    flag p (r 4) (r 1)=flag p (r 0) (r 4)+flag p (r 3) (r 4) := by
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
    have e := Zz068 p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    Zz079 H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hd0 : D a (b-1)=0 := Dout _ _ (triple_no_full_port hC 0)
  have hd1 : D (a-1) b=0 := Dout _ _ (triple_no_full_port hC 1)
  have hd2 : D (a+1) (b-1)=0 := Dout _ _ (triple_no_full_port hC 2)
  have hd3 : D (a+1) b=0 := Dout _ _ (triple_no_full_port hC 3)
  have hu4 : U a (b+1)=0 := Uout _ _ (triple_no_full_port hC 4)
  have e01 : h a b=U a b := by rw [←eH,hd0,add_zero]
  have e04 : v a b=U a b := by rw [←eV,hd1,add_zero]
  have e12 : h (a+1) b=U (a+1) b := by rw [←eH,hd2,add_zero]
  have e13 : v (a+1) b=U (a+1) b+D a b := by
    rw [←eV];congr 1 <;> ring
  have e14 : d a b=U a b+D a b := by exact (eD a b).symm
  have e23 : d (a+1) b=U (a+1) b := by rw [←eD,hd3,add_zero]
  have e43 : h a (b+1)=D a b := by rw [←eH,hu4,zero_add,show b+1-1=b by omega]
  change flag p (a,b) (a+1,b)=flag p (a,b) (a,b+1) ∧
    flag p (a+2,b) (a+1,b)=flag p (a+2,b) (a+1,b+1) ∧
    flag p (a+1,b+1) (a+1,b)=flag p (a+2,b) (a+1,b+1)+flag p (a+1,b+1) (a,b+1) ∧
    flag p (a,b+1) (a+1,b)=flag p (a,b) (a,b+1)+flag p (a+1,b+1) (a,b+1)
  rw [flag_symm p (a+2,b) (a+1,b),flag_symm p (a+1,b+1) (a+1,b),
    flag_symm p (a+1,b+1) (a,b+1),flag_symm p (a,b+1) (a+1,b)]
  have he12 : flag p (a+1,b) (a+2,b)=h (a+1) b := by
    congr 2 <;> ring
  have he23 : flag p (a+2,b) (a+1,b+1)=d (a+1) b := by
    congr 2 <;> ring
  change h a b=v a b ∧ flag p (a+1,b) (a+2,b)=flag p (a+2,b) (a+1,b+1) ∧
    v (a+1) b=flag p (a+2,b) (a+1,b+1)+h a (b+1) ∧ d a b=v a b+h a (b+1)
  rw [e01,e04,he12,he23,e12,e13,e14,e23,e43]
  simp
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.Zz002
open scoped SimpleGraph BigOperators
def selectedTripleRoot (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (tripleCluster a b)) (i : Fin 5) : ↑(H : Set Cell) :=
  ⟨tripleRoot a b i,triple_root_mem hC i⟩
lemma triple_root_star_adj (a b : ℤ) (i : Fin 5) (hi : i≠1) :
    cellGraph.Adj (tripleRoot a b i) (tripleRoot a b 1) := by
  fin_cases i
  all_goals first | exact False.elim (hi rfl) |
    simp [tripleRoot,grid_neighbors,Prod.mk.injEq] <;> omega
theorem triple_boundary_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (tripleCluster a b)) :
    let r := selectedTripleRoot H a b hC
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges {s(r 0,r 4),s(r 2,r 3),s(r 3,r 4)}
    T.Connected ∧ ∀ i : Fin 5,i≠1 → T.Adj (r i) (r 1) ∧ T.IsBridge s(r i,r 1) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedTripleRoot H a b hC
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 4),s(r 2,r 3),s(r 3,r 4)}
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>tripleRoot_injective a b (congrArg Subtype.val e)
  have heSupport (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 5,x=r i∧y=r j := by
    have H' : s(x,y)=s(r 0,r 4)∨s(x,y)=s(r 2,r 3)∨s(x,y)=s(r 3,r 4) := by simpa [E] using h
    rcases H' with H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
      rcases H' with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,4,ex,ey⟩
    · exact ⟨4,0,ex,ey⟩
    · exact ⟨2,3,ex,ey⟩
    · exact ⟨3,2,ex,ey⟩
    · exact ⟨3,4,ex,ey⟩
    · exact ⟨4,3,ex,ey⟩
  have hstar (i : Fin 5) (hi : i≠1) : T.Adj (r i) (r 1) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨triple_root_star_adj a b i hi,?_⟩
    intro h
    have H' : s(r i,r 1)=s(r 0,r 4)∨s(r i,r 1)=s(r 2,r 3)∨s(r i,r 1)=s(r 3,r 4) := by simpa [E] using h
    rcases H' with H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
      rcases H' with ⟨_,e⟩|⟨_,e⟩ <;> have ee := hr e <;> omega
  have hconn : T.Connected := Zz059 G hB.2.1 r 1 E heSupport hstar
  refine ⟨hconn,fun i hi=>⟨hstar i hi,?_⟩⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr (hstar i hi))).mpr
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
  have hflags := triple_physical_cycle_flags H hB a b hC p hp hsup
  have hmap (i j : Fin 5) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (tripleRoot a b i) (tripleRoot a b j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hzero (i j : Fin 5) (hh : s(r i,r j)∈E) :
      flag p (tripleRoot a b i) (tripleRoot a b j)=0 := by
    by_contra hn
    have hc' := (hmap i j).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 hh
  have hn04 := hzero 0 4 (by simp [E])
  have hn23 := hzero 2 3 (by simp [E])
  have hn34 := hzero 3 4 (by simp [E])
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  fin_cases i
  · have H := (flag_nonzero p _ _).mpr ((hmap 0 1).mp ha)
    exact H (hflags.1.trans hn04)
  · exact hi rfl
  · have H := (flag_nonzero p _ _).mpr ((hmap 2 1).mp ha)
    exact H (hflags.2.1.trans hn23)
  · have H := (flag_nonzero p _ _).mpr ((hmap 3 1).mp ha)
    exact H (by rw [hflags.2.2.1,hn23,hn34,add_zero])
  · have H := (flag_nonzero p _ _).mpr ((hmap 4 1).mp ha)
    exact H (by rw [hflags.2.2.2,hn04,hn34,add_zero])
lemma triple_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (tripleCluster a b)) (i : Fin 5) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (tripleRoot a b i) d := by
  let j := tripleEnds i 0
  have hj : tripleRoot a b i∈cellsOf (triplePhysicalPort a b j) :=
    (triplePort_root_iff a b i j).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp (triple_no_full_port hC j)
  exact ⟨d,hout,sector_cells_adj hj hd (fun e=>hout (e ▸ triple_root_mem hC i))⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.Zz002
theorem triple_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (tripleCluster a b)) :
    ∃ p : Zz009 (tripleRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedTripleRoot H a b hC
  have hr : Function.Injective r := fun _ _ e=>tripleRoot_injective a b (congrArg Subtype.val e)
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 4),s(r 2,r 3),s(r 3,r 4)}
  let T := G.deleteEdges E
  let E' : Set (Sym2 ↑(H : Set Cell)) := {e | ∃ i : Fin 5,i≠1∧e=s(r i,r 1)}
  let F := T.deleteEdges E'
  have hdata := triple_boundary_deleted_bridges H hB a b hC
  change T.Connected ∧ ∀ i : Fin 5,i≠1 → T.Adj (r i) (r 1) ∧ T.IsBridge s(r i,r 1) at hdata
  obtain ⟨hconnT,hstar⟩ := hdata
  have hsSupp (x y : ↑(H : Set Cell)) (h : s(x,y)∈E') :
      ∃ i j : Fin 5,x=r i∧y=r j := by
    obtain ⟨i,hi,e⟩ := h
    rw [Sym2.eq_iff] at e
    rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨i,1,ex,ey⟩
    · exact ⟨1,i,ex,ey⟩
  have hE (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 5,x=r i∧y=r j := by
    have e : s(x,y)=s(r 0,r 4)∨s(x,y)=s(r 2,r 3)∨s(x,y)=s(r 3,r 4) := by simpa [E] using h
    rcases e with e|e|e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,4,ex,ey⟩
    · exact ⟨4,0,ex,ey⟩
    · exact ⟨2,3,ex,ey⟩
    · exact ⟨3,2,ex,ey⟩
    · exact ⟨3,4,ex,ey⟩
    · exact ⟨4,3,ex,ey⟩
  have hsep := Zz042 T r 1 hr E'
    (fun i hi=>(hstar i hi).1) (fun i hi=>(hstar i hi).2) (fun i hi=>⟨i,hi,rfl⟩)
  have hcover := Zz272 T hconnT r 1 E' hsSupp
  let part : Fin 5 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 5) : tripleRoot a b i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 5) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 5) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 5,c=tripleRoot a b l) : c=tripleRoot a b k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 5) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=tripleRoot a b i ∧ v=tripleRoot a b j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 5,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : Zz009 (tripleRoot a b) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F ≤ G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 5) : (cellGraph.induce (part i : Set Cell)).Connected :=
    Zz058 hle (r i)
  have hout (i : Fin 5) := triple_root_outside_neighbor H a b hC i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨Zz273 H hB part (tripleRoot a b) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : tripleRoot a b j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma Zz348 (a b : ℤ) (i : Fin 5) (j : Fin 3) :
    tripleRoot a b i∈cellsOf (triplePhysicalCenter a b j) ↔
      i∈![({0,1,4}:Finset (Fin 5)),{1,3,4},{1,2,3}] j := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleRoot,triplePhysicalCenter,cellsOf,Prod.mk.injEq] <;> omega
def tripleListedCorner (c : Cell) (k : Fin 6) : Vertex :=
  ![(c.1,c.2,true),(c.1-1,c.2,true),(c.1,c.2-1,true),
    (c.1-1,c.2-1,false),(c.1-1,c.2,false),(c.1,c.2-1,false)] k
def tripleShiftVertex (a b : ℤ) (w : Vertex) : Vertex :=
  (a+w.1,b+w.2.1,w.2.2)
lemma Zz354 (c : Cell) (w : Vertex) (hw : c∈cellsOf w) :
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
lemma tripleListedCorner_translate (a b : ℤ) (i : Fin 5) (k : Fin 6) :
    tripleListedCorner (tripleRoot a b i) k =
      tripleShiftVertex a b (tripleListedCorner (tripleRoot 0 0 i) k) := by
  fin_cases i <;> fin_cases k <;> simp [tripleListedCorner,tripleRoot,tripleShiftVertex,Prod.mk.injEq] <;> omega
lemma triplePhysicalVertex_translate (a b : ℤ) (k : Fin 5⊕Fin 3) :
    triplePhysicalVertex a b k = tripleShiftVertex a b (triplePhysicalVertex 0 0 k) := by
  rcases k with k|k <;> fin_cases k <;>
    simp [triplePhysicalVertex,triplePhysicalPort,triplePhysicalCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega
lemma tripleShiftVertex_injective (a b : ℤ) : Function.Injective (tripleShiftVertex a b) := by
  intro u v h
  obtain ⟨x,y,s⟩:=u
  obtain ⟨i,j,t⟩:=v
  simp [tripleShiftVertex,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩
theorem triple_literal_corner_shared :
    ∀ (i j : Fin 5) (k l : Fin 6),i≠j →
      tripleListedCorner (tripleRoot 0 0 i) k = tripleListedCorner (tripleRoot 0 0 j) l →
      ∃ z : Fin 5⊕Fin 3,tripleListedCorner (tripleRoot 0 0 i) k=triplePhysicalVertex 0 0 z := by
  decide +kernel
theorem triple_root_shared_vertex (a b : ℤ) (i j : Fin 5) (hij : i≠j)
    (w : Vertex) (hi : tripleRoot a b i∈cellsOf w)
    (hj : tripleRoot a b j∈cellsOf w) :
    ∃ k : Fin 5⊕Fin 3,w=triplePhysicalVertex a b k := by
  obtain ⟨k,hk⟩:=Zz354 (tripleRoot a b i) w hi
  obtain ⟨l,hl⟩:=Zz354 (tripleRoot a b j) w hj
  rw [tripleListedCorner_translate] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=triple_literal_corner_shared i j k l hij H
  use z
  rw [hk,hz,←triplePhysicalVertex_translate]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
def tripleNext (a b : ℤ) : Fin 5 → Fin 2 → Vertex :=
  ![![(a,b-1,true),(a-1,b,true)],
    ![(a+1,b-1,true),(a+1,b-1,true)],
    ![(a+2,b-1,true),(a+2,b,true)],
    ![(a+1,b+1,true),(a,b+1,false)],
    ![(a-1,b+1,true),(a-1,b+1,false)]]
def tripleGlobalSet (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (triplePhysicalVertex a b)
lemma tripleNext_root_mem (a b : ℤ) (i : Fin 5) (j : Fin 2) :
    tripleRoot a b i∈cellsOf (tripleNext a b i j) := by
  fin_cases i <;> fin_cases j <;> simp [tripleNext,tripleRoot,cellsOf,Prod.mk.injEq] <;> omega
lemma tripleNext_injective (a b : ℤ) (i : Fin 5) (hi : i≠1) :
    Function.Injective (tripleNext a b i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [tripleNext,Prod.mk.injEq] <;> omega
lemma tripleNext_coincident (a b : ℤ) : tripleNext a b 1 0=tripleNext a b 1 1 := rfl
lemma tripleNext_not_global (a b : ℤ) (i : Fin 5) (j : Fin 2) (k : Fin 5 ⊕ Fin 3) :
    tripleNext a b i j ≠ triplePhysicalVertex a b k := by
  rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [tripleNext,triplePhysicalVertex,triplePhysicalCenter,triplePhysicalPort,Prod.mk.injEq] <;> omega
lemma tripleNext_color_opposite (a b : ℤ) (i : Fin 5) (hi : i=3∨i=4) :
    (tripleNext a b i 0).2.2≠(tripleNext a b i 1).2.2 := by
  fin_cases i <;> simp_all [tripleNext]
lemma tripleNext_lace (a b : ℤ) (i : Fin 5) (j : Fin 2) :
    lace (triplePhysicalPort a b (tripleEnds i j)) (tripleNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleNext,triplePhysicalPort,tripleEnds,lace_up,lace_down,Prod.mk.injEq] <;> omega
lemma tripleNext_lace_unique (a b : ℤ) (i : Fin 5) (j : Fin 2) (w : Vertex)
    (hw : tripleRoot a b i∈cellsOf w)
    (hnot : ∀ k : Fin 5 ⊕ Fin 3,w≠triplePhysicalVertex a b k)
    (hl : lace (triplePhysicalPort a b (tripleEnds i j)) w) :
    w=tripleNext a b i j := by
  obtain ⟨x,y,s⟩ := w
  have hn0 := hnot (.inr 0)
  have hn1 := hnot (.inr 1)
  have hn2 := hnot (.inr 2)
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp_all [tripleNext,tripleRoot,triplePhysicalPort,triplePhysicalVertex,
      triplePhysicalCenter,tripleEnds,cellsOf,lace_up,lace_down,Prod.mk.injEq] <;> omega
def Zz257 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) : Finset Vertex :=
  verts (p.part i) \ tripleGlobalSet a b
lemma Zz258 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (w : Vertex) :
    w∈Zz257 p i ↔ w∈verts (p.part i) ∧
      ∀ k,w≠triplePhysicalVertex a b k := by
  simp only [Zz257,tripleGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩
def Zz261 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (j : Fin 2) :
    Zz257 p i :=
  ⟨tripleNext a b i j, (Zz258 p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,p.root_mem i,tripleNext_root_mem a b i j⟩,
      tripleNext_not_global a b i j⟩⟩
lemma rootAny_tripleNextInside_injective {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (hi : i≠1) :
    Function.Injective (Zz261 p i) := by
  intro j k h
  exact tripleNext_injective a b i hi (congrArg Subtype.val h)
lemma rootAny_tripleNextInside_coincident {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) :
    Zz261 p 1 0=Zz261 p 1 1 :=
  Subtype.ext (tripleNext_coincident a b)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
lemma Zz243 {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : Zz009 core H) (i : ι) : core i∈p.part i :=
  p.root_mem i
theorem Zz247 {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : Zz009 core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1
theorem Zz248 {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : Zz009 core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := Zz247 p i j hne u hj c hc hcu
    have e2 := Zz247 p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,Zz243 p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,Zz243 p j,hj⟩⟩
theorem Zz245 {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : Zz009 core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := Zz247 p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,Zz243 p i⟩⟩
theorem Zz244 {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : Zz009 core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩
theorem Zz246 {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : Zz009 core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
theorem Zz236 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    pairGlobalVertex a b o k∈verts (p.part i) ↔
      pairRoot a b o i∈cellsOf (pairGlobalVertex a b o k) := by
  obtain ⟨j,hji,hj⟩ := Zz159 a b o i k
  have H : pairGlobalVertex a b o k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,Zz243 p j,hj⟩
  constructor
  · intro h
    have e : pairGlobalVertex a b o k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H⟩
    rw [Zz248 p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,Zz243 p i,h⟩
theorem Zz242 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (w : Vertex)
    (hw : ∀ k, w≠pairGlobalVertex a b o k)
    (i j : Fin 4) (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [Zz248 p i j hn] at H
  obtain ⟨k,hk⟩ := Zz170 a b o i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H).1) ((corner_iff _ _).mp (Finset.mem_inter.mp H).2)
  exact hw k hk
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
def rootAny_pairInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) : Finset Vertex :=
  verts (p.part i) \ pairGlobalSet a b o
lemma Zz222 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (w : Vertex) :
    w∈rootAny_pairInterior p i ↔ w∈verts (p.part i) ∧ ∀ k, w≠pairGlobalVertex a b o k := by
  simp only [rootAny_pairInterior,pairGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩
def Zz230 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) : rootAny_pairInterior p i :=
  ⟨pairNext a b o i j, (Zz222 p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,Zz243 p i,pairNext_root_mem a b o i j⟩,
      pairNext_not_global a b o i j⟩⟩
lemma rootAny_pairNextInside_injective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) :
    Function.Injective (Zz230 p i) := by
  intro j k h
  exact pairNext_injective a b o i (congrArg Subtype.val h)
def Zz226 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) :
    (rootAny_pairInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>pairPort a b o (pairEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((Zz222 p i x.val).mp x.property).2 (.inl (pairEnds i y)) h)
    · exact False.elim (((Zz222 p i y.val).mp y.property).2 (.inl (pairEnds i x)) h.symm)
    · exact congrArg Sum.inr ((pairEnds_injective i) (Sum.inl.inj ((Zz141 a b o)
        (show pairGlobalVertex a b o (.inl (pairEnds i x)) =
          pairGlobalVertex a b o (.inl (pairEnds i y)) from h))))
lemma Zz229 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (u : rootAny_pairInterior p i ⊕ Fin 2) (j : Fin 2) :
    Zz226 p i u≠pairCenter a b o j := by
  cases u with
  | inl u => exact ((Zz222 p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := Zz141 a b o (show pairGlobalVertex a b o (.inl (pairEnds i k)) =
      pairGlobalVertex a b o (.inr j) from h)
    contradiction
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
theorem Zz234 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (v : Vertex) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) v ↔
      v=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ v=pairNext a b o i j := by
  obtain ⟨k,hki,hk⟩ := Zz159 a b o i (.inl (pairEnds i j))
  have H : pairPort a b o (pairEnds i j)∈verts (p.part k) :=
    (Zz236 p k (.inl (pairEnds i j))).mpr hk
  rw [Zz245 p i k hki.symm _ _ H]
  exact pair_root_port_edges a b o i j v
theorem Zz241 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (u : rootAny_pairInterior p i) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val ↔ u=Zz230 p i j := by
  rw [Zz234 p i j]
  have H := ((Zz222 p i u.val).mp u.property).2 (.inr (pairPortCenterIndex (pairEnds i j)))
  simp only [pairGlobalVertex,Sum.elim_inr] at H
  simp only [H,false_or]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
lemma Zz235 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3) :
    IsEdge (p.part i) (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H0 : pairRoot a b o i∈cellsOf (pairCenter a b o 0) :=
    (pairCenter_root_iff a b o i 0).mpr (by tauto)
  have H1 : pairRoot a b o i∈cellsOf (pairCenter a b o 1) :=
    (pairCenter_root_iff a b o i 1).mpr (by tauto)
  exact ⟨(pair_lace_centers a b o).1,(pair_lace_centers a b o).2,
    ⟨_,Finset.mem_inter.mpr ⟨H0,H1⟩,Zz243 p i⟩⟩
lemma rootAny_pair_root_sub_H {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) :
    Finset.univ.image (pairRoot a b o)⊆H := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact (p.cover _).mpr ⟨i,Zz243 p i⟩
theorem Zz233 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (j : Fin 2) (v : Vertex) :
    IsEdge H (pairCenter a b o j) v ↔
      v=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ v=pairPort a b o k := by
  have hs : cellsOf (pairCenter a b o j)⊆H := by
    have H := rootAny_pair_root_sub_H p
    rw [pairRoot_image] at H
    fin_cases j
    · exact Finset.subset_union_left.trans H
    · exact Finset.subset_union_right.trans H
  rw [←pair_center_lace a b o j v]
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro h
    obtain ⟨c,hc⟩ : (cellsOf (pairCenter a b o j)∩cellsOf v).Nonempty :=
      Finset.card_pos.mp (by rw [h.2];decide)
    exact ⟨h.1,h.2,⟨c,hc,hs (Finset.mem_inter.mp hc).1⟩⟩
theorem Zz239 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i)
    (v : Vertex) : IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (Zz244 p _ _).mp h
    obtain ⟨hi,hnot⟩ := (Zz222 p i u.val).mp u.property
    have e := Zz242 p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (Zz244 p _ _).mpr ⟨i,h⟩
lemma Zz240 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i k : Fin 4)
    (hk : k∉Finset.univ.image (pairEnds i)) (u : rootAny_pairInterior p i) :
    ¬ IsEdge H (pairPort a b o k) u.val := by
  intro h
  have he := (Zz239 p i u _).mp (physical_edge_symm h)
  have hv := (Zz236 p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((pairPort_root_iff a b o i k).mp hv)
lemma Zz237 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i)
    (j : Fin 2) : ¬ IsEdge H (pairCenter a b o j) u.val := by
  intro h
  have hnot := ((Zz222 p i u.val).mp u.property).2
  rcases (Zz233 p j _).mp h with he|⟨k,hk,hv⟩
  · exact hnot (.inr (1-j)) he
  · exact hnot (.inl k) hv
lemma Zz238 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) (i j : Fin 4)
    (hij : i≠j) (u : rootAny_pairInterior p i) (v : rootAny_pairInterior p j) : ¬ IsEdge H u.val v.val := by
  intro h
  have he := (Zz239 p i u _).mp h
  obtain ⟨hj,hnot⟩ := (Zz222 p j v.val).mp v.property
  exact hij ((Zz242 p v.val hnot j i hj (edge_right_vertex he)).symm)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma triple_port_other_sector (i j : Fin 5) :
    ∃ k : Fin 5,k≠i ∧ j∈Finset.univ.image (tripleEnds k) := by
  fin_cases i <;> fin_cases j <;> decide
lemma Zz363 (i : Fin 5) (j : Fin 3) :
    ∃ k : Fin 5,k≠i ∧ k∈![({0,1,4}:Finset (Fin 5)),{1,3,4},{1,2,3}] j := by
  fin_cases i <;> fin_cases j <;> decide
lemma Zz370 (a b : ℤ) (i : Fin 5) (k : Fin 5 ⊕ Fin 3) :
    ∃ j : Fin 5,j≠i ∧ tripleRoot a b j∈cellsOf (triplePhysicalVertex a b k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := triple_port_other_sector i k
    exact ⟨j,hji,(triplePort_root_iff a b j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := Zz363 i k
    exact ⟨j,hji,(Zz348 a b j k).mpr hj⟩
theorem Zz265 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (k : Fin 5 ⊕ Fin 3) :
    triplePhysicalVertex a b k∈verts (p.part i) ↔
      tripleRoot a b i∈cellsOf (triplePhysicalVertex a b k) := by
  obtain ⟨j,hji,hj⟩ := Zz370 a b i k
  have H' : triplePhysicalVertex a b k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,p.root_mem j,hj⟩
  constructor
  · intro h
    have e : triplePhysicalVertex a b k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H'⟩
    rw [Zz248 p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,p.root_mem i,h⟩
theorem Zz271 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (w : Vertex)
    (hw : ∀ k,w≠triplePhysicalVertex a b k) (i j : Fin 5)
    (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H' : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [Zz248 p i j hn] at H'
  obtain ⟨k,hk⟩ := triple_root_shared_vertex a b i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H').1) ((corner_iff _ _).mp (Finset.mem_inter.mp H').2)
  exact hw k hk
theorem triple_sector_selected_center_not_full {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (k : Fin 3) :
    ¬cellsOf (triplePhysicalCenter a b k)⊆p.part i := by
  intro hfull
  obtain ⟨j,hji,hj⟩ := Zz363 i k
  have hr := (Zz348 a b j k).mpr hj
  exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (hfull hr)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
theorem triple_sector_protected_safe {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (tripleCluster a b))
    (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (k : Fin 5 ⊕ Fin 3) :
    awayFromCores (p.part i) (triplePhysicalVertex a b k) := by
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hnot (v : Vertex) (hv : v∈tripleCluster a b) : ¬cellsOf v⊆p.part i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact triple_sector_selected_center_not_full p i j
  have H := closed_cluster_stars_away H (p.part i) (tripleCluster a b) hC hsub hnot
  have center_safe (j : Fin 3) :
      awayFromCores (p.part i) (triplePhysicalCenter a b j) ∧
        ∀ l,awayFromCores (p.part i) (terminal (triplePhysicalCenter a b j).1
          (triplePhysicalCenter a b j).2.1 (triplePhysicalCenter a b j).2.2 l) := by
    have hj : triplePhysicalCenter a b j∈tripleCluster a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    generalize he : triplePhysicalCenter a b j=v at hj ⊢
    obtain ⟨x,y,s⟩ := v
    exact H x y s hj
  rcases k with k|k
  · obtain ⟨j,hj⟩ := Zz361 a b k
    change awayFromCores (p.part i) (triplePhysicalPort a b k)
    rw [hj]
    exact (center_safe _).2 j
  · exact (center_safe k).1
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma triple_center_lace_global (a b : ℤ) (j : Fin 3) (v : Vertex)
    (h : lace (triplePhysicalCenter a b j) v) :
    ∃ k : Fin 5 ⊕ Fin 3,v=triplePhysicalVertex a b k := by
  obtain ⟨x,y,t⟩ := v
  rw [Sum.exists]
  fin_cases j <;> cases t <;>
    simp_all [triplePhysicalVertex,triplePhysicalCenter,triplePhysicalPort,
      lace_up,lace_down,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma triple_ports_no_lace (a b : ℤ) (i j : Fin 5) :
    ¬lace (triplePhysicalPort a b i) (triplePhysicalPort a b j) := by
  fin_cases i <;> fin_cases j <;>
    simp [triplePhysicalPort,lace_up,lace_down,Prod.mk.injEq] <;> omega
theorem Zz270 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (j : Fin 2) (u : Zz257 p i) :
    IsEdge (p.part i) (triplePhysicalPort a b (tripleEnds i j)) u.val ↔
      u=Zz261 p i j := by
  obtain ⟨k,hki,hk⟩ := Zz370 a b i (.inl (tripleEnds i j))
  have H' : triplePhysicalPort a b (tripleEnds i j)∈verts (p.part k) :=
    (Zz265 p k (.inl (tripleEnds i j))).mpr hk
  rw [Zz245 p i k hki.symm _ _ H']
  constructor
  · intro h
    obtain ⟨c,hc,hmem⟩ := h.2.2
    rw [Finset.mem_singleton.mp hmem] at hc
    exact Subtype.ext (tripleNext_lace_unique a b i j u.val (Finset.mem_inter.mp hc).2
      ((Zz258 p i u.val).mp u.property).2 ⟨h.1,h.2.1⟩)
  · intro h
    subst u
    have hl := tripleNext_lace a b i j
    have hport : tripleRoot a b i∈cellsOf (triplePhysicalPort a b (tripleEnds i j)) :=
      (triplePort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hport,tripleNext_root_mem a b i j⟩,
      Finset.mem_singleton_self _⟩⟩
theorem Zz268 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : Zz257 p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (Zz244 p _ _).mp h
    obtain ⟨hi,hnot⟩ := (Zz258 p i u.val).mp u.property
    have e := Zz271 p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (Zz244 p _ _).mpr ⟨i,h⟩
lemma Zz269 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i k : Fin 5)
    (hk : k∉Finset.univ.image (tripleEnds i)) (u : Zz257 p i) :
    ¬IsEdge H (triplePhysicalPort a b k) u.val := by
  intro h
  have he := (Zz268 p i u _).mp (physical_edge_symm h)
  have hv := (Zz265 p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((triplePort_root_iff a b i k).mp hv)
lemma Zz266 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : Zz257 p i) (j : Fin 3) :
    ¬IsEdge H (triplePhysicalCenter a b j) u.val := by
  intro h
  obtain ⟨k,hk⟩ := triple_center_lace_global a b j u.val ⟨h.1,h.2.1⟩
  exact ((Zz258 p i u.val).mp u.property).2 k hk
lemma Zz267 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i j : Fin 5)
    (hij : i≠j) (u : Zz257 p i) (v : Zz257 p j) :
    ¬IsEdge H u.val v.val := by
  intro h
  have he := (Zz268 p i u _).mp h
  obtain ⟨hj,hnot⟩ := (Zz258 p j v.val).mp v.property
  exact hij ((Zz271 p v.val hnot j i hj (edge_right_vertex he)).symm)
theorem Zz369 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (tripleCluster a b)) (i j : Fin 5 ⊕ Fin 3) :
    IsEdge H (triplePhysicalVertex a b i) (triplePhysicalVertex a b j) ↔
      lace (triplePhysicalVertex a b i) (triplePhysicalVertex a b j) := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro hl
    have main (k : Fin 3) (v : Vertex) (h : lace (triplePhysicalCenter a b k) v) :
      IsEdge H (triplePhysicalCenter a b k) v := by
      obtain ⟨c,hc⟩ : (cellsOf (triplePhysicalCenter a b k)∩cellsOf v).Nonempty :=
        Finset.card_pos.mp (by rw [h.2];decide)
      exact ⟨h.1,h.2,⟨c,hc,triple_center_full hC k (Finset.mem_inter.mp hc).1⟩⟩
    rcases i with i|i <;> rcases j with j|j
    · exact False.elim (triple_ports_no_lace a b i j hl)
    · exact physical_edge_symm (main j _ (lace_symm hl))
    · exact main i _ hl
    · exact main i _ hl
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
def Zz259 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) :
    (Zz257 p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>triplePhysicalPort a b (tripleEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((Zz258 p i x.val).mp x.property).2 (.inl (tripleEnds i y)) h)
    · exact False.elim (((Zz258 p i y.val).mp y.property).2 (.inl (tripleEnds i x)) h.symm)
    · exact congrArg Sum.inr ((tripleEnds_injective i) (Sum.inl.inj ((Zz358 a b)
        (show triplePhysicalVertex a b (.inl (tripleEnds i x)) =
          triplePhysicalVertex a b (.inl (tripleEnds i y)) from h))))
lemma Zz260 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : Zz257 p i ⊕ Fin 2) (j : Fin 3) :
    Zz259 p i u≠triplePhysicalCenter a b j := by
  cases u with
  | inl u => exact ((Zz258 p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := Zz358 a b (show triplePhysicalVertex a b (.inl (tripleEnds i k)) =
      triplePhysicalVertex a b (.inr j) from h)
    contradiction
abbrev Zz012 (i : Fin 5) :=
  {k : Fin 3 // i∈![({0,1,4}:Finset (Fin 5)),{1,3,4},{1,2,3}] k}
def Zz317 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : (Zz257 p i⊕Fin 2)⊕Zz012 i) : Vertex :=
  Sum.elim (Zz259 p i) (fun k=>triplePhysicalCenter a b k.val) u
lemma selectedTripleWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : (Zz257 p i⊕Fin 2)⊕Zz012 i) :
    Zz317 p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((Zz258 p i u.val).mp u.property).1
  · apply (Zz265 p i (.inl (tripleEnds i u))).mpr
    exact (triplePort_root_iff a b i _).mpr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  · apply (Zz265 p i (.inr u.val)).mpr
    exact (Zz348 a b i u.val).mpr u.property
def selectedTripleWholeSectorMap {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : (Zz257 p i⊕Fin 2)⊕Zz012 i) : verts (p.part i) :=
  ⟨Zz317 p i u,selectedTripleWholeSectorVertex_mem p i u⟩
theorem selectedTripleWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) :
    Function.Bijective (selectedTripleWholeSectorMap p i) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((Zz259 p i).injective e)
    · exact False.elim (Zz260 p i j k.val e)
    · exact False.elim (Zz260 p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 5⊕Fin 3)=Sum.inr k.val :=
        Zz358 a b e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 5⊕Fin 3,w.val=triplePhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      have hw : triplePhysicalVertex a b k∈verts (p.part i) := hk ▸ w.property
      have hr := (Zz265 p i k).mp hw
      rcases k with k|k
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((triplePort_root_iff a b i k).mp hr)
        refine ⟨.inl (.inr j),Subtype.ext ?_⟩
        change triplePhysicalPort a b (tripleEnds i j)=w.val
        rw [hj,hk]
        rfl
      · have hk' := (Zz348 a b i k).mp hr
        exact ⟨.inr ⟨k,hk'⟩,Subtype.ext hk.symm⟩
    · have hn : ∀ k : Fin 5⊕Fin 3,w.val≠triplePhysicalVertex a b k := fun k e=>h ⟨k,e⟩
      have hmem : w.val∈Zz257 p i :=
        (Zz258 p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩
noncomputable def selectedTripleWholeSectorEquiv {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) :
    ((Zz257 p i⊕Fin 2)⊕Zz012 i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedTripleWholeSectorMap_bijective p i)
abbrev Zz198 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) :=
  Σ i : Fin 5, Zz257 p i
def Zz255 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H)
    (u : Zz198 p ⊕ (Fin 5 ⊕ Fin 3)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (triplePhysicalVertex a b) u
lemma rootAny_tripleGlobalPhysicalVertex_mem {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H)
    (u : Zz198 p ⊕ (Fin 5 ⊕ Fin 3)) :
    Zz255 p u∈verts H := by
  rcases u with u|u
  · exact (Zz246 p _).mpr
      ⟨u.1,((Zz258 p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := Zz370 a b 0 u
    exact (Zz246 p _).mpr
      ⟨j,(Zz265 p j u).mpr hroot⟩
def Zz254 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H)
    (u : Zz198 p ⊕ (Fin 5 ⊕ Fin 3)) : verts H :=
  ⟨Zz255 p u,rootAny_tripleGlobalPhysicalVertex_mem p u⟩
theorem rootAny_tripleGlobalMap_bijective {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) : Function.Bijective (Zz254 p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change Zz255 p u=Zz255 p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (Zz258 p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (Zz258 p j v.val).mp v.property
      have e : i=j := Zz271 p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((Zz258 p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((Zz258 p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((Zz358 a b) H)
  · intro w
    by_cases h : ∃ k : Fin 5 ⊕ Fin 3,w.val=triplePhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (Zz246 p w.val).mp w.property
      have hn (k : Fin 5 ⊕ Fin 3) : w.val≠triplePhysicalVertex a b k := fun he=>h ⟨k,he⟩
      let wi : Zz257 p i := ⟨w.val,(Zz258 p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩
noncomputable def Zz253 {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (tripleRoot a b) H) :
    Zz198 p ⊕ (Fin 5 ⊕ Fin 3) ≃ verts H :=
  Equiv.ofBijective (Zz254 p) (rootAny_tripleGlobalMap_bijective p)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
noncomputable def rootAny_pairD {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (rootAny_pairInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t
noncomputable def rootAny_pairZ {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (Zz230 p i j).val (pairPort a b o (pairEnds i j))
noncomputable def rootAny_pairB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (Zz230 p i) (rootAny_pairZ p i θ) t
noncomputable def rootAny_pairC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (rootAny_pairInterior p i) ℂ :=
  terminalCouplingC (Zz230 p i) (rootAny_pairZ p i θ) t
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
noncomputable def Zz231 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (j : Fin 2) :
    {u : rootAny_pairInterior p i // ¬u.val.2.2≠decide (i=0)} :=
  ⟨Zz230 p i j,not_not.mpr (by
    change (pairNext a b o i j).2.2 = decide (i=0)
    rcases hi with rfl|rfl <;> simp [pairNext_colour])⟩
lemma Zz232 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) :
    Function.Injective (Zz231 p i hi) :=
  fun _ _ h=>rootAny_pairNextInside_injective p i (congrArg Subtype.val h)
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
lemma rootAny_pair_B_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_pairInterior p i) (j : Fin 2) (t : ℝ) :
    rootAny_pairB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (pairPort a b o (pairEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) ↔
      u=Zz230 p i j :=
    ⟨fun h=>(Zz241 p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((Zz241 p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=Zz230 p i j
  · subst u; simp [rootAny_pairB,terminalCouplingB,rootAny_pairZ]
  · simp [rootAny_pairB,terminalCouplingB,h]
lemma rootAny_pair_C_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_pairInterior p i) (j : Fin 2) (t : ℝ) :
    rootAny_pairC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (pairPort a b o (pairEnds i j)) u.val else 0) := by
  classical
  rw [Zz241 p i j u]
  by_cases h : u=Zz230 p i j
  · subst u; simp [rootAny_pairC,terminalCouplingC,rootAny_pairZ,phaseZ_star θ hθ]
  · simp [rootAny_pairC,terminalCouplingC,h]
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
abbrev Zz197 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) :=
  Σ i : Fin 4, rootAny_pairInterior p i
def Zz219 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H)
    (u : Zz197 p ⊕ (Fin 4 ⊕ Fin 2)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (pairGlobalVertex a b o) u
lemma rootAny_pairGlobalPhysicalVertex_mem {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H)
    (u : Zz197 p ⊕ (Fin 4 ⊕ Fin 2)) :
    Zz219 p u∈verts H := by
  rcases u with u|u
  · exact (Zz246 p _).mpr
      ⟨u.1,((Zz222 p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := Zz159 a b o 0 u
    exact (Zz246 p _).mpr
      ⟨j,(Zz236 p j u).mpr hroot⟩
def Zz218 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H)
    (u : Zz197 p ⊕ (Fin 4 ⊕ Fin 2)) : verts H :=
  ⟨Zz219 p u,rootAny_pairGlobalPhysicalVertex_mem p u⟩
theorem rootAny_pairGlobalMap_bijective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) : Function.Bijective (Zz218 p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change Zz219 p u=Zz219 p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (Zz222 p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (Zz222 p j v.val).mp v.property
      have e : i=j := Zz242 p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((Zz222 p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((Zz222 p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((Zz141 a b o) H)
  · intro w
    by_cases h : ∃ k : Fin 4 ⊕ Fin 2,w.val=pairGlobalVertex a b o k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (Zz246 p w.val).mp w.property
      have hn (k : Fin 4 ⊕ Fin 2) : w.val≠pairGlobalVertex a b o k := fun he=>h ⟨k,he⟩
      let wi : rootAny_pairInterior p i := ⟨w.val,(Zz222 p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩
noncomputable def Zz217 {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : Zz009 (pairRoot a b o) H) :
    Zz197 p ⊕ (Fin 4 ⊕ Fin 2) ≃ verts H :=
  Equiv.ofBijective (Zz218 p) (rootAny_pairGlobalMap_bijective p)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
noncomputable def Zz220 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((Zz197 p ⊕ (Fin 4 ⊕ Fin 2))) ((Zz197 p ⊕ (Fin 4 ⊕ Fin 2))) ℂ :=
  physicalShift H θ (Zz219 p) t
noncomputable def rootAny_pairGlobalB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 4,rootAny_pairInterior p i) (Fin 4 ⊕ Fin 2) ℂ := fun u v=>
      Zz220 p θ t (.inl u) (.inr v)
noncomputable def rootAny_pairGlobalC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 4 ⊕ Fin 2) (Σ i : Fin 4,rootAny_pairInterior p i) ℂ := fun u v=>
      Zz220 p θ t (.inr u) (.inl v)
theorem Zz221 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0) (t : ℝ) :
    Zz220 p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>rootAny_pairD p i θ t))
      (rootAny_pairGlobalB p θ t) (rootAny_pairGlobalC p θ t) (pairCentralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold Zz220 rootAny_pairD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,Zz219,Zz239 p i u]
      by_cases he : u=v
      · subst v; simp [IsEdge]
      · have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
        by_cases h : IsEdge (p.part i) u.val v.val
        · have hh := (Zz239 p i u v.val).mpr h
          simp [h,hh]
        · have hh : ¬IsEdge H u.val v.val := fun H=>(h ((Zz239 p i u v.val).mp H))
          simp [h,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 4=>rootAny_pairD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := Zz238 p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [Zz220,physicalShift,physicalAdj,Zz219,he,hh]
  · rfl
  · rfl
  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬ IsEdge H (pairPort a b o u) (pairPort a b o v) :=
        fun h=>pair_ports_no_lace a b o u v ⟨h.1,h.2.1⟩
      simp [Zz220,physicalShift,physicalAdj,Zz219,pairGlobalVertex,
        pairCentralBlock,hno,Matrix.one_apply]
    · have he : IsEdge H (pairPort a b o u) (pairCenter a b o v) ↔ pairPortCenterIndex u=v := by
        constructor
        · intro h
          rcases (Zz233 p v _).mp (physical_edge_symm h) with h|⟨k,hk,h⟩
          · have H := Zz141 a b o (show pairGlobalVertex a b o (.inl u)=
                pairGlobalVertex a b o (.inr (1-v)) from h)
            contradiction
          · have H := Sum.inl.inj ((Zz141 a b o)
                (show pairGlobalVertex a b o (.inl u)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact physical_edge_symm ((Zz233 p v _).mpr (Or.inr ⟨u,h,rfl⟩))
      by_cases h : pairPortCenterIndex u=v
      · have hz : θ (pairPort a b o u) (pairCenter a b o v)=0 := by
          rw [hθ,←h,hgP,neg_zero]
        simp [Zz220,physicalShift,physicalAdj,Zz219,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h,phaseZ,hz]
      · simp [Zz220,physicalShift,physicalAdj,Zz219,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h]
    · have he : IsEdge H (pairCenter a b o u) (pairPort a b o v) ↔ pairPortCenterIndex v=u := by
        constructor
        · intro h
          rcases (Zz233 p u _).mp h with h|⟨k,hk,h⟩
          · have H := Zz141 a b o (show pairGlobalVertex a b o (.inl v)=
                pairGlobalVertex a b o (.inr (1-u)) from h)
            contradiction
          · have H := Sum.inl.inj ((Zz141 a b o)
                (show pairGlobalVertex a b o (.inl v)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact (Zz233 p u _).mpr (Or.inr ⟨v,h,rfl⟩)
      by_cases h : pairPortCenterIndex v=u
      · have hz : θ (pairCenter a b o u) (pairPort a b o v)=0 := by rw [←h,hgP]
        simp [Zz220,physicalShift,physicalAdj,Zz219,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h,phaseZ,hz]
      · simp [Zz220,physicalShift,physicalAdj,Zz219,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h]
    · have h01 : IsEdge H (pairCenter a b o 0) (pairCenter a b o 1) :=
        (Zz233 p 0 _).mpr (Or.inl rfl)
      have h10 := physical_edge_symm h01
      have hz10 : θ (pairCenter a b o 1) (pairCenter a b o 0)=0 := by rw [hθ,hgC,neg_zero]
      fin_cases u <;> fin_cases v <;>
        simp [Zz220,physicalShift,physicalAdj,Zz219,pairGlobalVertex,
          pairCentralBlock,centerPairMatrix,h01,h10,phaseZ,hgC,hz10] <;> simp [IsEdge]
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
lemma Zz214 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_pairInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i k))=rootAny_pairB p i θ t u k := by
  classical
  rw [rootAny_pair_B_entry]
  simp [rootAny_pairGlobalB,Zz220,physicalShift,physicalAdj,Zz219,
    pairGlobalVertex,Zz239 p i u]
lemma Zz216 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_pairInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_pairGlobalC p θ t (.inl (pairEnds i k)) ⟨i,u⟩=rootAny_pairC p i θ t k u := by
  classical
  rw [rootAny_pair_C_entry _ _ _ hθ]
  have h : IsEdge H (pairPort a b o (pairEnds i k)) u.val ↔
      IsEdge (p.part i) (pairPort a b o (pairEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((Zz239 p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((Zz239 p i u _).mpr (physical_edge_symm he))⟩
  simp [rootAny_pairGlobalC,Zz220,physicalShift,physicalAdj,Zz219,pairGlobalVertex,h]
theorem Zz213 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (rootAny_pairGlobalB p θ t) i=pairExtendB i (rootAny_pairB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change rootAny_pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 0))=_
      rw [Zz214]
      simp [pairExtendB]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change rootAny_pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 1))=_
        rw [Zz214]
        simp [pairExtendB,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (pairPort a b o k) :=
          fun h=>Zz240 p i k hk u (physical_edge_symm h)
        simp [rowBlock,pairExtendB,rootAny_pairGlobalB,Zz220,physicalShift,physicalAdj,
          Zz219,pairGlobalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (pairCenter a b o k) :=
      fun h=>Zz237 p i u k (physical_edge_symm h)
    simp [rowBlock,pairExtendB,rootAny_pairGlobalB,Zz220,physicalShift,physicalAdj,
      Zz219,pairGlobalVertex,hno]
theorem Zz215 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (rootAny_pairGlobalC p θ t) i=pairExtendC i (rootAny_pairC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change rootAny_pairGlobalC p θ t (.inl (pairEnds i 0)) ⟨i,u⟩=_
      rw [Zz216 _ _ _ hθ]
      simp [pairExtendC]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change rootAny_pairGlobalC p θ t (.inl (pairEnds i 1)) ⟨i,u⟩=_
        rw [Zz216 _ _ _ hθ]
        simp [pairExtendC,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := Zz240 p i k hk u
        simp [colBlock,pairExtendC,rootAny_pairGlobalC,Zz220,physicalShift,physicalAdj,
          Zz219,pairGlobalVertex,hno,h0,h1]
  · have hno := Zz237 p i u k
    simp [colBlock,pairExtendC,rootAny_pairGlobalC,Zz220,physicalShift,physicalAdj,
      Zz219,pairGlobalVertex,hno]
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz004
open scoped Matrix ComplexOrder
open Matrix
noncomputable def rootAny_loadedPairD {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (rootAny_pairInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t
noncomputable def rootAny_loadedPairS {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (Zz230 p i) (rootAny_pairZ p i θ) (rootAny_loadedPairD p i θ W r t) t
lemma Zz202 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedPairS p i θ W r t= -rootAny_pairC p i θ t*(rootAny_loadedPairD p i θ W r t)⁻¹*rootAny_pairB p i θ t := by
  simp [rootAny_loadedPairS,effectiveSector,rootAny_pairC,rootAny_pairB,Matrix.neg_mul]
theorem Zz200 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    0<(rootAny_loadedPairD p i θ W r t).det :=
  Zz387 (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : rootAny_pairInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
theorem Zz203 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (hi : i=0∨i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    (rootAny_loadedPairS p i θ W r t).PosSemidef ∧
      (dataOf (rootAny_loadedPairD p i θ W r t).det.re (rootAny_loadedPairS p i θ W r t)).Valid (t^2) :=
  Zz401 (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_pairInterior p i=>u.val.2.2) (decide (i=0))
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (Zz231 p i hi) (Zz232 p i hi) (rootAny_pairZ p i θ)
    (fun j=>phaseZ_norm θ _ _)
theorem Zz199 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) (hi : i=2∨i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    (∀ j,0≤rootAny_loadedPairS p i θ W r t j j) ∧
    star (rootAny_loadedPairS p i θ W r t 1 0)= -rootAny_loadedPairS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (rootAny_loadedPairD p i θ W r t).det.re (rootAny_loadedPairS p i θ W r t)) := by
  have hc : (Zz230 p i 0).val.2.2≠(Zz230 p i 1).val.2.2 := by
    change (pairNext a b o i 0).2.2≠(pairNext a b o i 1).2.2
    rcases hi with rfl|rfl <;> simp [pairNext_colour]
  exact Zz394 (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_pairInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (Zz230 p i) (rootAny_pairZ p i θ) (fun j=>phaseZ_norm θ _ _) hc
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem rootAny_loadedPairGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (pairCenter a b o k))
    (hport : ∀ k,unloadedAt W r (pairPort a b o k)) (t : ℝ) :
    loadedShift H θ W r (Zz219 p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>rootAny_loadedPairD p i θ W r t))
        (rootAny_pairGlobalB p θ t) (rootAny_pairGlobalC p θ t) (pairCentralBlock t) := by
  classical
  have hcore (k : Fin 4 ⊕ Fin 2) : unloadedAt W r (Zz219 p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,rootAny_loadedPairD,
        Zz105,Zz105]
      simp only [WeightedDet.weightedPhaseMatrix,Zz219]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,Zz239 p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 4=>rootAny_loadedPairD p k θ W r t) u v h,Zz105]
      have he : ¬IsEdge H u.val v.val := Zz238 p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,Zz219,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    exact congrFun (congrFun (Zz221 p θ hθ hgC hgP t) (.inr u)) (.inr v)
theorem rootAny_loadedPairGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    rootAny_pairGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_loadedPairD p i θ W r t))⁻¹*rootAny_pairGlobalB p θ t =
      -((∑ i : Fin 4,pairLiftSector i (rootAny_loadedPairS p i θ W r t)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) := by
  classical
  have hD (i : Fin 4) : IsUnit (rootAny_loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (Zz200 p i θ hθ W hW r hr t)))
  rw [Zz279 _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Zz215 p i θ hθ t,Zz213 p i θ t,Zz136]
  rw [←pairLiftSector_neg,Zz202]
  congr 1
  simp [Matrix.neg_mul]
theorem Zz211 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u)
    (hc : ∀ k,unloadedAt W r (pairCenter a b o k))
    (hport : ∀ k,unloadedAt W r (pairPort a b o k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 4,(rootAny_loadedPairD p i θ W r t).det)*((1+t^2:ℝ):ℂ)*
        (pairTerminalSum (fun i=>rootAny_loadedPairS p i θ W r t)+centralContribution t).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H→Vertex) t).submatrix
      (Zz217 p) (Zz217 p)=loadedShift H θ W r (Zz219 p) t := by
    rw [Zz105,Zz105]
    ext u v
    have hh : (Zz217 p u).val=Zz219 p u := rfl
    have hh' : (Zz217 p v).val=Zz219 p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(Zz217 p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (Zz217 p),hg',
    rootAny_loadedPairGlobal_fromBlocks p θ hθ hgC hgP W r hc hport t]
  have hD (i : Fin 4) : IsUnit (rootAny_loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (Zz200 p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (Zz037 _ hD),Zz069,
    rootAny_loadedPairGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,Zz132]
  ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004
end Astra2.Zz003
end
section
namespace Astra2.Zz003
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004
end Astra2.Zz003
end
section
namespace Astra2.Zz003
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open scoped BigOperators
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004
open scoped BigOperators
structure TripleFiveData where
  t : ℝ
  X : ℝ
  B : ℝ
  K : ℝ
  C : ℝ
  t_nonneg : 0 ≤ t
  X_eq : X = t^2
  B_nonneg : 0 ≤ B
  K_nonneg : 0 ≤ K
  C_nonneg : 0 ≤ C
  X_split : X = B+2*K
  BK : B*X = K
  CK : C^2 = B*K
  KC : K = t*C
  KX : K*(1+2*X) = X^2
  a : Fin 5 → ℝ
  b : Fin 5 → ℝ
  a_nonneg : ∀ i,0 ≤ a i
  b_nonneg : ∀ i,0 ≤ b i
  s : ℝ
  m : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  s_nonneg : 0 ≤ s
  m_nonneg : 0 ≤ m
  e_nonneg : 0 ≤ e
  f_nonneg : 0 ≤ f
  g_nonneg : 0 ≤ g
  s_half : 2*s ≤ X
  e_half : 2*e ≤ X
  m_bound : m ≤ X
  f_bound : f ≤ X
  g_bound : g ≤ X
  s_psd : s^2 ≤ a 0*b 0
  m_psd : m^2 ≤ a 1*b 1
  e_psd : e^2 ≤ a 2*b 2
  s_a : s^2 ≤ X*a 0
  s_b : s^2 ≤ X*b 0
  m_a : m^2 ≤ X*a 1
  m_b : m^2 ≤ X*b 1
  e_a : e^2 ≤ X*a 2
  e_b : e^2 ≤ X*b 2
  f_b : f^2 ≤ X*b 3
  g_b : g^2 ≤ X*b 4
namespace TripleFiveData
end TripleFiveData
end Astra2.Zz003
end
section
namespace Astra2.Zz001
open Astra2.Zz004 Astra2.Zz003 Matrix
open scoped Matrix ComplexOrder
theorem weighted_inverse_all_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖ ≤ 1 := by
  let R := (weightedShift A r t)⁻¹
  have H := (Zz393 A r hr color s hA hz t i i).1
  change ‖R i i‖^2 ≤ (R i i).re at H
  have Hre : (R i i).re ≤ ‖R i i‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have Hd : ‖R i i‖ ≤ 1 := by
    by_contra hn
    have Hlt := lt_of_not_ge hn
    have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i i‖ by linarith only [Hlt])
    nlinarith only [H,Hre,hpos]
  have Hij := (Zz393 A r hr color s hA hz t i j).1
  change ‖R i j‖^2 ≤ (R i i).re at Hij
  have HH := Hij.trans (Hre.trans Hd)
  change ‖R i j‖ ≤ 1
  by_contra hn
  have Hlt := lt_of_not_ge hn
  have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i j‖+1 by positivity)
  nlinarith only [HH,hpos]
theorem Zz396 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1) :
    (dataOf (weightedShift A r t).det.re
      (effectiveSector e z (weightedShift A r t) t)).b ≤ t^2 := by
  let D := weightedShift A r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [Zz078];rfl
  change ‖effectiveSector e z D t 0 1‖ ≤ t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) hm]
  have H := weighted_inverse_all_entry_norm_le_one A r hr color s hA hz t (e 0) (e 1)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one] using H'
end Astra2.Zz001
end
section
namespace Astra2.Zz001
open Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
theorem weighted_same_color_submatrix_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := Zz093 C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  let J := fluxScale (fun j=>(r (e j).val)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      J*(G.submatrix e e)*J := by
    ext j k
    rw [Zz388 A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,J,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [Zz035 (fluxNormalize A r) color s
      (Zz080 A r hA) (Zz081 A r color hz) t (e j) (e k)]
  rw [heq]
  have H := hP.conjTranspose_mul_mul_same J
  simpa only [hj] using H
theorem Zz390 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (z : Fin 2 → ℂ) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_submatrix_psd A r hr color s hA hz t e
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j;rw [Zz078];rfl
  rw [heq]
  exact Zz092 _ _ _ (sq_nonneg t) hP
lemma weighted_coincident_port_zero_cross_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (he : e 0=e 1) :
    0 ≤ effectiveSector e (fun _=>1) (weightedShift A r t) t 0 1 := by
  rw [Zz078]
  have H := Zz399 A r (fun i=>by linarith [hr i])
    color s hA hz t (e 0)
  rw [←he]
  simp only [star_one,mul_one,one_mul]
  exact mul_nonneg (by exact_mod_cast sq_nonneg t) H
end Astra2.Zz001
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004
open scoped Matrix ComplexOrder
def MiddleSectorValid (X : ℝ) (s : SectorData) : Prop :=
  0 < s.D ∧ 0≤ s.α ∧ 0≤ s.β ∧ 0≤ s.b ∧
  s.b≤ X ∧ s.b^2≤ X*s.α ∧ s.b^2≤ X*s.β ∧ s.b^2≤ s.α*s.β
theorem weighted_coincident_middle_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0)
    (t : ℝ) (e : Fin 2 → {i // ¬color i≠s}) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1) :
    let D := weightedShift A r t
    let S : Matrix (Fin 2) (Fin 2) ℂ := effectiveSector (fun i=>(e i).val) z D t
    MiddleSectorValid (t^2) (dataOf D.det.re S) := by
  dsimp only
  let D := weightedShift A r t
  let P : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have he : effectiveSector (fun j=>(e j).val) z D t=gramSector P z (t^2) := by
    ext i j;rw [Zz078];rfl
  have hpsd := Zz390 A r hr color s hA hz t e z
  have hD := Zz387 A r (fun i=>by linarith [hr i]) color s hA hz t
  let S : Matrix (Fin 2) (Fin 2) ℂ := effectiveSector (fun i=>(e i).val) z D t
  have heS : S=gramSector P z (t^2) := he
  have hS : S.PosSemidef := hpsd
  have hbound := Zz396 A r hr color s hA hz t (fun j=>(e j).val) z hm
  obtain ⟨h0,h1⟩ := Zz393 A r hr color s hA hz t (e 0).val (e 1).val
  have hmod : ‖S 0 1‖ = t^2*‖P 0 1‖ := by rw [heS,gramSector_norm P z _ (sq_nonneg t) hm 0 1]
  have hDiag (j : Fin 2) : (S j j).re=t^2*(P j j).re := by
    rw [heS,gramSector_diag P z _ hm j]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hP0 : ‖P 0 1‖^2≤ (P 0 0).re := h0
  have hP1 : ‖P 0 1‖^2≤ (P 1 1).re := h1
  refine ⟨(RCLike.pos_iff.mp hD).1,(RCLike.nonneg_iff.mp (hS.diag_nonneg (i:=0))).1,
    (RCLike.nonneg_iff.mp (hS.diag_nonneg (i:=1))).1,norm_nonneg _,hbound,?_,?_,?_⟩
  · change ‖S 0 1‖^2 ≤ t^2*(S 0 0).re
    rw [hmod,hDiag 0]
    nlinarith only [mul_le_mul_of_nonneg_left hP0 (sq_nonneg (t^2))]
  · change ‖S 0 1‖^2 ≤ t^2*(S 1 1).re
    rw [hmod,hDiag 1]
    nlinarith only [mul_le_mul_of_nonneg_left hP1 (sq_nonneg (t^2))]
  · change ‖S 0 1‖^2 ≤ (S 0 0).re*(S 1 1).re
    have H := (RCLike.nonneg_iff.mp hS.det_nonneg).1
    change 0 ≤ S.det.re at H
    rw [psd_two_det_re _ hS] at H
    exact sub_nonneg.mp H
noncomputable def tripleOfSectors (t : ℝ) (ht : 0 ≤ t) (s m e f g : SectorData)
    (hs : s.Valid (t^2)) (hm : MiddleSectorValid (t^2) m)
    (he : e.Valid (t^2)) (hf : CrossValid (t^2) f) (hg : CrossValid (t^2) g)
    (hfb : f.b ≤ t^2) (hgb : g.b ≤ t^2) : TripleFiveData := by
  let X := t^2
  let B := tripleMiddleMass t
  let K := tripleCrossEndpoints t
  let C := tripleCrossMiddle t
  have hden : 0 < 1+2*t^2 := by positivity
  have hB : 0 ≤ B := by unfold B tripleMiddleMass;positivity
  have hK : 0 ≤ K := by unfold K tripleCrossEndpoints;positivity
  have hC : 0 ≤ C := by unfold C tripleCrossMiddle;positivity
  have hBK : B*X=K := by unfold B X K tripleMiddleMass tripleCrossEndpoints;field_simp <;> ring
  have hCK : C^2=B*K := by
    unfold B K C tripleMiddleMass tripleCrossEndpoints tripleCrossMiddle
    field_simp <;> ring
  have hKC : K=t*C := by unfold K C tripleCrossEndpoints tripleCrossMiddle;field_simp <;> ring
  have hKX : K*(1+2*X)=X^2 := by unfold X K tripleCrossEndpoints;field_simp <;> ring
  have hsplit : X=B+2*K := by unfold X B K tripleMiddleMass tripleCrossEndpoints;field_simp <;> ring
  exact {
    t:=t,X:=X,B:=B,K:=K,C:=C,t_nonneg:=ht,X_eq:=rfl,
    B_nonneg:=hB,K_nonneg:=hK,C_nonneg:=hC,X_split:=hsplit,BK:=hBK,CK:=hCK,KC:=hKC,KX:=hKX,
    a:=![s.α,m.α,e.α,f.α,g.α],b:=![s.β,m.β,e.β,f.β,g.β],
    a_nonneg:=by
      intro i;fin_cases i
      · exact hs.2.1
      · exact hm.2.1
      · exact he.2.1
      · exact hf.2.1
      · exact hg.2.1,
    b_nonneg:=by
      intro i;fin_cases i
      · exact hs.2.2.1
      · exact hm.2.2.1
      · exact he.2.2.1
      · exact hf.2.2.1
      · exact hg.2.2.1,
    s:=s.b,m:=m.b,e:=e.b,f:=f.b,g:=g.b,
    s_nonneg:=hs.2.2.2.1,m_nonneg:=hm.2.2.2.1,e_nonneg:=he.2.2.2.1,
    f_nonneg:=hf.2.2.2.1,g_nonneg:=hg.2.2.2.1,
    s_half:=hs.2.2.2.2.1,e_half:=he.2.2.2.2.1,m_bound:=hm.2.2.2.2.1,
    f_bound:=hfb,g_bound:=hgb,
    s_psd:=hs.2.2.2.2.2.2.2,m_psd:=hm.2.2.2.2.2.2.2,e_psd:=he.2.2.2.2.2.2.2,
    s_a:=hs.2.2.2.2.2.1,s_b:=hs.2.2.2.2.2.2.1,m_a:=hm.2.2.2.2.2.1,m_b:=hm.2.2.2.2.2.2.1,
    e_a:=he.2.2.2.2.2.1,e_b:=he.2.2.2.2.2.2.1,f_b:=hf.2.2.2.2.2,g_b:=hg.2.2.2.2.2 }
end Astra2.Zz003
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.Zz001 Astra2.Zz004 Astra2.Zz003
noncomputable def rootAny_tripleZ {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (Zz261 p i j).val (triplePhysicalPort a b (tripleEnds i j))
noncomputable def rootAny_tripleB {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Zz257 p i) (Fin 2) ℂ :=
  terminalCouplingB (Zz261 p i) (rootAny_tripleZ p i θ) t
noncomputable def rootAny_tripleC {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Zz257 p i) ℂ :=
  terminalCouplingC (Zz261 p i) (rootAny_tripleZ p i θ) t
noncomputable def Zz205 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Zz257 p i) (Zz257 p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t
noncomputable def Zz209 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (Zz261 p i) (rootAny_tripleZ p i θ) (Zz205 p i θ W r t) t
lemma Zz210 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Zz209 p i θ W r t= -rootAny_tripleC p i θ t*(Zz205 p i θ W r t)⁻¹*rootAny_tripleB p i θ t := by
  simp [Zz209,effectiveSector,rootAny_tripleC,rootAny_tripleB,Matrix.neg_mul]
theorem Zz206 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    0<(Zz205 p i θ W r t).det :=
  Zz387 (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : Zz257 p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
lemma Zz263 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ)
    (u : Zz257 p i) (j : Fin 2) (t : ℝ) :
    rootAny_tripleB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (triplePhysicalPort a b (tripleEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (triplePhysicalPort a b (tripleEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (triplePhysicalPort a b (tripleEnds i j)) ↔
      u=Zz261 p i j :=
    ⟨fun h=>(Zz270 p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((Zz270 p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=Zz261 p i j
  · subst u; simp [rootAny_tripleB,terminalCouplingB,rootAny_tripleZ]
  · simp [rootAny_tripleB,terminalCouplingB,h]
lemma Zz264 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : Zz257 p i) (j : Fin 2) (t : ℝ) :
    rootAny_tripleC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (triplePhysicalPort a b (tripleEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (triplePhysicalPort a b (tripleEnds i j)) u.val else 0) := by
  classical
  rw [Zz270 p i j u]
  by_cases h : u=Zz261 p i j
  · subst u; simp [rootAny_tripleC,terminalCouplingC,rootAny_tripleZ,phaseZ_star θ hθ]
  · simp [rootAny_tripleC,terminalCouplingC,h]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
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
lemma Zz194 (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u= -A u v) (hB : ∀ u v,B v u= -B u v) :
    ∀ u v,replaceSafePair U A B v u= -replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v
lemma Zz195 (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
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
lemma Zz193 (U : Finset Vertex) (r r' s s' : Vertex→ℝ)
    (hr : ∀ u,r u ≤ r' u) (hs : ∀ u,s u ≤ s' u) :
    ∀ u,replaceSafeDiagonal U r s u ≤ replaceSafeDiagonal U r' s' u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u
lemma Zz192 (U : Finset Vertex) (r s : Vertex→ℝ)
    (hr : ∀ u,1 ≤ r u) (hs : ∀ u,1 ≤ s u) :
    ∀ u,1 ≤ replaceSafeDiagonal U r s u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u
theorem Zz196 {H : Finset Cell}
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
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
theorem Zz109 {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (h : f i∉U∨f j∉U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H θ W r f t i j := by
  rw [Zz105,Zz105]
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
theorem Zz108 {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (hi : f i∈U) (hj : f j∈U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H φ W' r' f t i j := by
  rw [Zz105,Zz105]
  by_cases e : i=j <;>
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,replaceSafePair,phaseZ,hi,hj,e]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.Zz001
def Zz313 (a b : ℤ) (i : Fin 5) :
    Fin 2⊕Zz012 i → Vertex :=
  Sum.elim (fun j=>triplePhysicalPort a b (tripleEnds i j)) (fun k=>triplePhysicalCenter a b k.val)
def Zz307 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) :
    Zz257 p i⊕(Fin 2⊕Zz012 i) → Vertex :=
  Sum.elim Subtype.val (Zz313 a b i)
noncomputable def Zz305 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) :
    (Zz257 p i⊕(Fin 2⊕Zz012 i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (Zz257 p i) (Fin 2) (Zz012 i)).symm.trans
    (selectedTripleWholeSectorEquiv p i)
lemma Zz306 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : Zz257 p i⊕(Fin 2⊕Zz012 i)) :
    (Zz305 p i u).val=Zz307 p i u := by
  rcases u with u|(u|u) <;> rfl
noncomputable def Zz311 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Zz257 p i) (Fin 2⊕Zz012 i) ℂ :=
  fun u=>Sum.elim (rootAny_tripleB p i θ t u) (fun _=>0)
noncomputable def Zz312 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕Zz012 i) (Zz257 p i) ℂ :=
  Sum.elim (rootAny_tripleC p i θ t) (fun _ _=>0)
lemma Zz314 (a b : ℤ) (i : Fin 5)
    (j : Fin 2⊕Zz012 i) :
    Zz313 a b i j∈tripleGlobalSet a b := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (tripleEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩
lemma Zz309 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (u : Zz257 p i) : u.val∉tripleGlobalSet a b := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((Zz258 p i _).mp u.property).2 k he.symm
theorem selectedTripleWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (triplePhysicalPort a b j)) (t : ℝ) :
    let U := tripleGlobalSet a b
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Zz307 p i) t =
    Matrix.fromBlocks (Zz205 p i θ W r t)
      (Zz311 p i θ t) (Zz312 p i θ t)
      (loadedShift (p.part i) φ W' r' (Zz313 a b i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [Zz109 (p.part i) (tripleGlobalSet a b) (Zz307 p i)
        (.inl u) (.inl v) (Or.inl (Zz309 p i u)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₁₁,Zz205,Zz105]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,Zz307,h]
  · rw [Zz109 (p.part i) (tripleGlobalSet a b) (Zz307 p i)
        (.inl u) (.inr v) (Or.inl (Zz309 p i u)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show Zz311 p i θ t u (.inl v)=rootAny_tripleB p i θ t u v from rfl,
        Zz263]
      simp [WeightedDet.weightedPhaseMatrix,Zz307,Zz313,
        ((hport (tripleEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (triplePhysicalCenter a b v.val) :=
        fun h=>(Zz266 p i u v.val) (physical_edge_symm ((Zz244 p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,Zz307,Zz313,
        Zz311,hno]
  · rw [Zz109 (p.part i) (tripleGlobalSet a b) (Zz307 p i)
        (.inr u) (.inl v) (Or.inr (Zz309 p i v)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show Zz312 p i θ t (.inl u) v=rootAny_tripleC p i θ t u v from rfl,
        Zz264 _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,Zz307,Zz313,
        ((hport (tripleEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (triplePhysicalCenter a b u.val) v.val :=
        fun h=>(Zz266 p i v u.val) ((Zz244 p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,Zz307,Zz313,
        Zz312,hno] <;> rfl
  · rw [Zz108 (p.part i) (tripleGlobalSet a b) (Zz307 p i)
        (.inr u) (.inr v)
        (Zz314 a b i u) (Zz314 a b i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,Zz105,Zz105]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,Zz307,h]
end Astra2.Zz001.Geometry.Zz007
end

end ClusterBaseC
