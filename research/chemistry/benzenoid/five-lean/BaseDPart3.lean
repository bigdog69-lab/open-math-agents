import BaseDPart2

namespace ClusterBaseD


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def oneTerminalEmbedding {ι : Type*} (k : Fin 2) : (ι ⊕ Fin 1) ↪ (ι ⊕ Fin 2) where
  toFun := fun u=>match u with | .inl v=>.inl v | .inr _=>.inr k
  inj' := by
    intro u v h
    rcases u with u|u <;> rcases v with v|v
    · have he : u=v := Sum.inl.inj (show (Sum.inl u : ι ⊕ Fin 2)=Sum.inl v from h)
      subst v; rfl
    · contradiction
    · contradiction
    · have he : u=v := Subsingleton.elim _ _
      subst v; rfl

lemma fromBlocks_one_terminal_submatrix {ι : Type*}
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (k : Fin 2) :
    Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
      (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ) =
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
      (oneTerminalEmbedding k) (oneTerminalEmbedding k) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;> rfl

lemma weightedPhase_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) :
    (WeightedDet.weightedPhaseMatrix R amp z).submatrix e e =
    WeightedDet.weightedPhaseMatrix (fun u v=>R (e u) (e v)) (fun u v=>amp (e u) (e v))
      (fun u v=>z (e u) (e v)) := by
  classical
  ext u v
  simp [WeightedDet.weightedPhaseMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

theorem sector_invariants_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).InvariantsLE
    (dataOf (sectorD p i (fun _ _=>0) t).det.re (sectorS p i (fun _ _=>0) t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := sectorD p i θ t
  let D' := sectorD p i θ₀ t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hdpos' : 0<D'.det := sectorD_pos p i θ₀ hθ₀ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ hθ t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(sectorD p i θ₀ t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  change (dataOf D.det.re (sectorS p i θ t)).InvariantsLE
    (dataOf D'.det.re (sectorS p i θ₀ t))
  rw [sectorS_eq,sectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(sectorD p i θ t).det‖≤‖(sectorD p i θ₀ t).det‖
    unfold sectorD
    rw [physicalShift_weighted,physicalShift_weighted]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split <;> positivity) θ
  · intro k
    change ‖(Matrix.fromBlocks (sectorD p i θ t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>localAmp_nonneg t ht _ _) θ
  · change ‖(Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i (localPhysicalEmbedding p i) _
      (localAmp_nonneg t ht) θ
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht) θ

theorem sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (t : ℝ) (ht : 0≤t) :
    sectorS p i (fun _ _=>0) t 0 1 ≤ 0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u = -θ u v := by simp [θ]
  let D := sectorD p i θ t
  let B := sectorB p i θ t
  let C := sectorC p i θ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
    (Finset.mem_erase.mp (localSectorVertex p i u).property).1
  have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
      (localPhysicalEmbedding p i (.inr j)) :=
    (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
  have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
    intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
  have hh : 0≤(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.inr 0) (Sum.inr 1)).det-(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [local_sector_matrix_eq _ _ _ hθ]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : sectorS p i θ t= -C*D⁻¹*B := sectorS_eq p i θ t
  rw [←hs,real_of_complex_nonneg D.det hdpos.le] at hh
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  let z := sectorS p i θ t 0 1
  have hr := (RCLike.nonneg_iff.mp hh).1
  have hi := (RCLike.nonneg_iff.mp hh).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hi
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hi
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0 ≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- Physical matrix with arbitrary internal edge amplitudes and positive
diagonal loads, as produced by Schur elimination of another region. -/
noncomputable def loadedAdj {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ :=
  fun i j=>(w (f i) (f j):ℂ)*physicalAdj H θ f i j

lemma loadedAdj_hermitian {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (f : ι → Vertex) : (loadedAdj H θ w f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,loadedAdj,star_mul,Complex.star_def,Complex.conj_ofReal,hw]
  rw [←Complex.star_def,(physicalAdj_hermitian H θ hθ f).apply i j]
  ring

lemma loadedAdj_same_color {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : loadedAdj H θ w f i j=0 := by
  simp [loadedAdj,physicalAdj_same_color H θ f i j hc]

noncomputable def loadedShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  weightedShift (loadedAdj H θ w f) (r ∘ f) t

lemma loadedShift_as_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) :
    loadedShift H θ w r f t =
      WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
        (fun i j=>if i=j then (r (f i))^2 else t*w (f i) (f j))
        (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]

theorem loadedShift_gauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (zeroSpokePhase θ o) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (zeroSpokePhase θ o) w r f t =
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
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,phaseZ_gauge,d]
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
namespace Astra2.BenzenoidOneInterior.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

lemma zero_term_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) (σ : Perm ι) :
    signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ =
      ((by classical exact if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0 : ℝ):ℂ) := by
  classical
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  exact hzero σ

/-- The actual zero-phase determinant of a 2-mod-4 cycle sector is
nondecreasing in every nonnegative amplitude, including its diagonal. -/
theorem weighted_zero_det_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j) (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    (weightedPhaseMatrix R amp (fun _ _=>1)).det ≤
      (weightedPhaseMatrix R amp' (fun _ _=>1)).det := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply']
  change ∑ σ,signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ ≤
    ∑ σ,signedTerm (weightedPhaseMatrix R amp' (fun _ _=>1)) σ
  simp_rw [zero_term_weight R _ hcyc,←Complex.ofReal_sum]
  exact_mod_cast (Finset.sum_le_sum (fun σ (_ : σ∈(Finset.univ : Finset (Perm ι)))=> by
    split_ifs with h
    · exact Finset.prod_le_prod (fun i _=>ha _ _) (fun i _=>hle _ _)
    · exact le_rfl))

lemma zero_arc_term_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) (σ : Perm ι) (hs : σ a=b) :
    signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ =
      ((by classical exact if ∀ i, σ i≠i→i≠a→R (σ i) i then
        ∏ i,if i=a then 1 else amp (σ i) i else 0 : ℝ):ℂ) := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  exact hzero σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)

theorem weighted_zero_arc_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (a b : ι) (hne : a≠b) (ha : ∀ i j,0≤amp i j)
    (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ ≤
    ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp' (fun _ _=>1)) a b) σ := by
  classical
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (f : ι → ι → ℝ) (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else f (σ i) i else 0
  have hw (f : ι → ι → ℝ) : ∑ σ∈S,signedTerm (addArc (weightedPhaseMatrix R f (fun _ _=>1)) a b) σ =
      ((∑ σ∈S,w f σ : ℝ):ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro σ hs
    exact zero_arc_term_weight R f a b hne hcyc σ (Finset.mem_filter.mp hs).2
  change _ ≤ _
  rw [hw amp,hw amp']
  exact_mod_cast (Finset.sum_le_sum (fun σ (_ : σ∈S)=> by
    dsimp only [w]
    split_ifs with h
    · apply Finset.prod_le_prod
      · intro i _; split <;> simp [ha]
      · intro i _; split <;> simp [hle]
    · exact le_rfl))

end Astra2.BenzenoidOneInterior.WeightedDet
end

section

namespace Astra2.BenzenoidOneInterior.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

lemma weighted_zero_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    0≤(weightedPhaseMatrix R amp (fun _ _=>1)).det := by
  classical
  rw [Matrix.det_apply']
  change 0≤∑ σ,signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ
  simp_rw [zero_term_weight R amp hcyc,←Complex.ofReal_sum]
  exact_mod_cast (Finset.sum_nonneg (fun σ (_ : σ∈(Finset.univ : Finset (Perm ι)))=> by
    split_ifs with h
    · exact Finset.prod_nonneg (fun i _=>ha _ _)
    · exact le_rfl))

theorem weighted_zero_norm_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j) (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ ≤
      ‖(weightedPhaseMatrix R amp' (fun _ _=>1)).det‖ := by
  have ha' (i j : ι) := (ha i j).trans (hle i j)
  rw [complex_norm_eq_re_of_nonneg _ (weighted_zero_nonneg R amp ha hcyc),
    complex_norm_eq_re_of_nonneg _ (weighted_zero_nonneg R amp' ha' hcyc)]
  exact (RCLike.le_iff_re_im.mp (weighted_zero_det_monotone R amp amp' ha hle hcyc)).1

theorem weighted_zero_arc_norm_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (a b : ι) (hne : a≠b) (ha : ∀ i j,0≤amp i j)
    (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι=>σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι=>σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp' (fun _ _=>1)) a b) σ‖ := by
  have ha' (i j : ι) := (ha i j).trans (hle i j)
  rw [complex_norm_eq_re_of_nonneg _ (weighted_interface_zero_nonneg R amp a b hne ha hcyc),
    complex_norm_eq_re_of_nonneg _ (weighted_interface_zero_nonneg R amp' a b hne ha' hcyc)]
  exact (RCLike.le_iff_re_im.mp (weighted_zero_arc_monotone R amp amp' a b hne ha hle hcyc)).1

end Astra2.BenzenoidOneInterior.WeightedDet
end

section

/- Actual component BenzenoidWeightedCataBodyV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv

lemma cata_cycleType_embedding (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge H (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph H
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := primal_cycle_mod H hB hcata (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

/-- The actual weighted catacondensed body with arbitrary positive
diagonal loads is dominated by zero phase and all larger physical edge
weights and diagonal loads. No restrictions on port positions or size. -/
theorem loaded_cata_body_compare (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2)
    (θ : Vertex → Vertex → ℝ)
    (w w' : Vertex → Vertex → ℝ) (hw : ∀ u v,0≤w u v)
    (hwle : ∀ u v,w u v≤w' u v)
    (r r' : Vertex → ℝ) (hr : ∀ v,0≤r v) (hrle : ∀ v,r v≤r' v)
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) w' r' (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let f : verts H ↪ Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  let R (u v : verts H) := IsEdge H (f u) (f v)
  let amp (u v : verts H) := if u=v then (r (f u))^2 else t*w (f u) (f v)
  let amp' (u v : verts H) := if u=v then (r' (f u))^2 else t*w' (f u) (f v)
  have hnon (u v : verts H) : 0≤amp u v := by
    unfold amp
    split_ifs
    · positivity
    · exact mul_nonneg ht (hw _ _)
  have hle (u v : verts H) : amp u v≤amp' u v := by
    unfold amp amp'
    split_ifs
    · exact pow_le_pow_left₀ (hr _) (hrle _) 2
    · exact mul_le_mul_of_nonneg_left (hwle _ _) ht
  have hcyc (σ : Perm (verts H)) (hσ : ∀ i,σ i≠i→R (σ i) i) :
      ∀ n∈σ.cycleType,n%4=2 := cata_cycleType_embedding H hB hcata f σ hσ
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  change ‖(WeightedDet.weightedPhaseMatrix R amp (fun x y=>phaseZ θ (f x) (f y))).det‖≤
    ‖(WeightedDet.weightedPhaseMatrix R amp' (fun x y=>phaseZ (fun _ _=>0) (f x) (f y))).det‖
  simp only [show ∀ x y, phaseZ (fun _ _=>0) (f x) (f y)=1 by simp [phaseZ]]
  exact (WeightedDet.weighted_determinant_bound R amp _ hnon
    (fun x y _=>phaseZ_norm θ (f x) (f y)) hcyc).trans
    (WeightedDet.weighted_zero_norm_monotone R amp amp' hnon hle hcyc)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def loadedSectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  loadedShift (p.part i) θ w r Subtype.val t

noncomputable def loadedSectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (loadedSectorD p i θ w r t) t

lemma loadedSectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    loadedSectorS p i θ w r t= -sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t := by
  simp [loadedSectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

theorem loadedSectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    0<(loadedSectorD p i θ w r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ w Subtype.val) _
    (fun u=>by dsimp; linarith [hr u.val]) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t

theorem loadedSector_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    (loadedSectorS p i θ w r t).PosSemidef ∧
      (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).Valid (t^2) :=
  weighted_sector_valid (loadedAdj (p.part i) θ w Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
    (nextSameColor p i) (nextSameColor_inj p i) (sectorZ p i θ) (fun j=>phaseZ_norm θ _ _)

noncomputable def loadedLocalAmp {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ)
    (u v : sectorInterior p i ⊕ Fin 2) : ℝ :=
  if u=v then (match u with | .inl z=>(r z.val)^2 | .inr _=>0)
  else t*w (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)

lemma loadedLocalAmp_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,0≤w u v) (r : Vertex → ℝ) (t : ℝ) (ht : 0≤t)
    (u v : sectorInterior p i ⊕ Fin 2) : 0≤loadedLocalAmp p i w r t u v := by
  unfold loadedLocalAmp
  split
  · cases u <;> positivity
  · exact mul_nonneg ht (hw _ _)

theorem loaded_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (t : ℝ) :
    Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (loadedLocalAmp p i w r t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [loadedSectorD,loadedLocalAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (loadedShift_as_weighted (p.part i) θ w r
        (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i v)) ↔ u=nextInInterior p i v :=
      ⟨fun h=>(sector_terminal_edge_local p i v u).mp (physical_edge_symm h),
        fun h=>physical_edge_symm ((sector_terminal_edge_local p i v u).mpr h)⟩
    rw [WeightedDet.weightedPhaseMatrix]
    simp only [Sum.inl_ne_inr,if_false,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr,he,loadedLocalAmp]
    by_cases h : u=nextInInterior p i v
    · subst u; simp [hterm]
    · simp [h]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    rw [WeightedDet.weightedPhaseMatrix]
    simp only [Sum.inr_ne_inl,if_false,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr,
      sector_terminal_edge_local,loadedLocalAmp]
    by_cases h : v=nextInInterior p i u
    · subst v; simp [hw _ _,hterm]
    · simp [h]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,loadedLocalAmp,localPhysicalEmbedding_inr,hno,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior

open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {S : ι → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

def sigmaFiberEquiv (i : ι) : {v : Σ j,S j // v.1=i} ≃ S i where
  toFun v := cast (congrArg S v.property) v.val.2
  invFun v := ⟨⟨i,v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,v⟩,h⟩
    change j=i at h
    subst j
    rfl
  right_inv := fun _=>rfl

theorem det_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ) :
    (Matrix.blockDiagonal' D).det = ∏ i,(D i).det := by
  classical
  have ht : (Matrix.blockDiagonal' D).BlockTriangular (fun v => v.1) := by
    intro u v h
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    exact Matrix.blockDiagonal'_apply_ne D u v (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Matrix.det_reindex_self (sigmaFiberEquiv (S:=S) i)]
  congr 1
  ext u v
  change Matrix.blockDiagonal' D ⟨i,u⟩ ⟨i,v⟩=D i u v
  exact Matrix.blockDiagonal'_apply_eq D i u v

lemma block_diagonal_isUnit (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) : IsUnit (Matrix.blockDiagonal' D) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det,det_dependent_block_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => (Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i)

theorem inverse_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    (Matrix.blockDiagonal' D)⁻¹=Matrix.blockDiagonal' (fun i=>(D i)⁻¹) := by
  classical
  let M := Matrix.blockDiagonal' D
  let N := Matrix.blockDiagonal' (fun i=>(D i)⁻¹)
  have he : M*N=1 := by
    rw [show M*N=Matrix.blockDiagonal' (fun i=>D i*(D i)⁻¹) from
      (Matrix.blockDiagonal'_mul _ _).symm]
    have h : (fun i=>D i*(D i)⁻¹)=(1 : ∀ i,Matrix (S i) (S i) ℂ) := by
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i))
    rw [h,Matrix.blockDiagonal'_one]
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (block_diagonal_isUnit D hD)
  calc
    M⁻¹=M⁻¹*1 := by simp
    _=M⁻¹*(M*N) := by rw [he]
    _=N := Matrix.nonsing_inv_mul_cancel_left _ _ hM

variable {γ : Type*} [Fintype γ]

def rowBlock (B : Matrix (Σ i,S i) γ ℂ) (i : ι) : Matrix (S i) γ ℂ :=
  fun u k=>B ⟨i,u⟩ k

def colBlock (C : Matrix γ (Σ i,S i) ℂ) (i : ι) : Matrix γ (S i) ℂ :=
  fun j u=>C j ⟨i,u⟩

lemma col_mul_dependent_diagonal (C : Matrix γ (Σ i,S i) ℂ)
    (D : ∀ i,Matrix (S i) (S i) ℂ) (j : γ) (i : ι) (v : S i) :
    (C*Matrix.blockDiagonal' D) j ⟨i,v⟩=(colBlock C i*D i) j v := by
  classical
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro j' _ hne
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne D u v hne,mul_zero]
  · simp

theorem schur_dependent_block_sum (D : ∀ i,Matrix (S i) (S i) ℂ)
    (C : Matrix γ (Σ i,S i) ℂ) (B : Matrix (Σ i,S i) γ ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    C*(Matrix.blockDiagonal' D)⁻¹*B=
      ∑ i, colBlock C i*(D i)⁻¹*rowBlock B i := by
  classical
  rw [inverse_dependent_block_diagonal D hD]
  ext j k
  simp only [Matrix.mul_apply,Matrix.sum_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  have hh := col_mul_dependent_diagonal C (fun i=>(D i)⁻¹) j i v
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma] at hh
  rw [hh]
  rfl


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def globalPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ↪ Vertex :=
  ⟨fun u=>(globalSectorVertex p u).val,fun _ _ h=>(globalSectorVertex_bijective p).1 (Subtype.ext h)⟩

lemma globalPhysicalEmbedding_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    globalPhysicalEmbedding p (.inl ⟨i,u⟩)=u.val := rfl

lemma globalPhysicalEmbedding_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (k : Fin 3) :
    globalPhysicalEmbedding p (.inr (.inl k))=terminal a b s k := rfl

lemma globalPhysicalEmbedding_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (u : Unit) :
    globalPhysicalEmbedding p (.inr (.inr u))=(a,b,s) := rfl

noncomputable def globalShift {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (ThreeSectorIndex p) (ThreeSectorIndex p) ℂ :=
  physicalShift H θ (globalPhysicalEmbedding p) t

noncomputable def globalB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 3,sectorInterior p i) (Fin 3 ⊕ Unit) ℂ := fun u v=>
      globalShift p θ t (.inl u) (.inr v)

noncomputable def globalC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 3 ⊕ Unit) (Σ i : Fin 3,sectorInterior p i) ℂ := fun u v=>
      globalShift p θ t (.inr u) (.inl v)

noncomputable def centralBlock (t : ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ)
    (fun _ _=>Complex.I*(t:ℂ)) (fun _ _=>Complex.I*(t:ℂ)) (1 : Matrix Unit Unit ℂ)

theorem globalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    globalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>sectorD p i θ t))
      (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold globalShift sectorD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,globalPhysicalEmbedding_internal,internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 3=>sectorD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,he,hh]
  · rfl
  · rfl
  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬IsEdge H (terminal a b s u) (terminal a b s v) := by
        intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,centralBlock,hno,Matrix.one_apply]
      change (if u=v then (1:ℂ) else 0)=(1:Matrix (Fin 3) (Fin 3) ℂ) u v
      rw [Matrix.one_apply]
    · have he : IsEdge H (terminal a b s u) (a,b,s) :=
        physical_edge_symm ((actual_center_neighbors p _).mpr ⟨u,rfl⟩)
      have hz : θ (terminal a b s u) (a,b,s)=0 := by rw [hθ,hg,neg_zero]
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hz]
      rfl
    · have he : IsEdge H (a,b,s) (terminal a b s v) :=
        (actual_center_neighbors p _).mpr ⟨v,rfl⟩
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hg]
      rfl
    · cases u; cases v
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_center,centralBlock,IsEdge]
      change (1:ℂ)=(1:Matrix Unit Unit ℂ) () ()
      simp

noncomputable def extendB {ι : Type*} (i : Fin 3) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 3 ⊕ Unit) ℂ := fun u v=>match v with
    | .inl k=>if k=i+1 then B u 0 else if k=i+2 then B u 1 else 0
    | .inr _=>0

noncomputable def extendC {ι : Type*} (i : Fin 3) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 3 ⊕ Unit) ι ℂ := fun u v=>match u with
    | .inl k=>if k=i+1 then C 0 v else if k=i+2 then C 1 v else 0
    | .inr _=>0

lemma globalB_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i k))=sectorB p i θ t u k := by
  classical
  rw [sector_B_entry]
  simp [globalB,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,
    globalPhysicalEmbedding_terminal,internal_edge_iff_sector p i u]

lemma globalC_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalC p θ t (.inl (sectorEnds i k)) ⟨i,u⟩=sectorC p i θ t k u := by
  classical
  rw [sector_C_entry _ _ _ hθ]
  have h : IsEdge H (terminal a b s (sectorEnds i k)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mpr (physical_edge_symm he))⟩
  simp [globalC,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,h]

theorem globalB_rowBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (globalB p θ t) i=extendB i (sectorB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno : ¬IsEdge H u.val (terminal a b s i) :=
        fun h=>sector_internal_missing_terminal_noedge p i u (physical_edge_symm h)
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i j))=_
      rw [globalB_terminal_entry]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendB,sectorEnds,hneq]
  · have hno : ¬IsEdge H u.val (a,b,s) := fun h=>sector_internal_not_center_edge p i u (physical_edge_symm h)
    simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]

theorem globalC_colBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (globalC p θ t) i=extendC i (sectorC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno := sector_internal_missing_terminal_noedge p i u
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalC p θ t (.inl (sectorEnds i j)) ⟨i,u⟩=_
      rw [globalC_terminal_entry _ _ _ hθ]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendC,sectorEnds,hneq]
  · have hno := sector_internal_not_center_edge p i u
    simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior

/-- An explicitly phased complex effective off-diagonal. -/
noncomputable def coreQ (x b φ : ℝ) : ℂ :=
  ⟨x-b*Real.cos φ, -(b*Real.sin φ)⟩

lemma coreQ_sq (x b φ : ℝ) :
    (coreQ x b φ).re^2 + (coreQ x b φ).im^2 =
    x^2+b^2-2*x*b*Real.cos φ := by
  calc
    _ = x^2-2*x*b*Real.cos φ + b^2 * (Real.sin φ^2+Real.cos φ^2) := by
      simp only [coreQ]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

lemma coreQ_triple (x b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (coreQ x b₁ φ₁ * coreQ x b₂ φ₂ * coreQ x b₃ φ₃).re =
    x^3 - x^2*(b₁*Real.cos φ₁+b₂*Real.cos φ₂+b₃*Real.cos φ₃) +
    x*(b₁*b₂*Real.cos (φ₁+φ₂)+b₂*b₃*Real.cos (φ₂+φ₃)+
      b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)) := by
  simp only [coreQ, Complex.mul_re, Complex.mul_im, Real.cos_add, Real.sin_add]
  ring

lemma hermitian_three_det_re (d₁ d₂ d₃ : ℝ) (z₁ z₂ z₃ : ℂ) :
    (Matrix.det
      (!![(d₁ : ℂ),z₁,star z₃; star z₁,(d₂ : ℂ),z₂;
          z₃,star z₂,(d₃ : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ)).re =
    d₁*d₂*d₃ - d₃*(z₁.re^2+z₁.im^2) -
    d₁*(z₂.re^2+z₂.im^2) - d₂*(z₃.re^2+z₃.im^2) +
      2*(z₁*z₂*z₃).re := by
  simp [Matrix.det_fin_three, Complex.star_def, Complex.mul_re, Complex.mul_im]
  ring

noncomputable def coreMat (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![(d₁ : ℂ),coreQ x b₁ φ₁,star (coreQ x b₃ φ₃);
     star (coreQ x b₁ φ₁),(d₂ : ℂ),coreQ x b₂ φ₂;
     coreQ x b₃ φ₃,star (coreQ x b₂ φ₂),(d₃ : ℂ)]

lemma coreMat_det_re (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re =
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  unfold coreMat coreDet
  rw [hermitian_three_det_re, coreQ_sq, coreQ_sq, coreQ_sq, coreQ_triple]

theorem actual_three_sector_alignment
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁+x*b₂*(d₁-x)*rgap φ₂+x*b₃*(d₂-x)*rgap φ₃) ≤
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0)).re -
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re := by
  rw [coreMat_det_re,coreMat_det_re]
  exact core_align_quantitative x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃
    hx hb₁ hb₂ hb₃ hd₁ hd₂ hd₃ hhalf hcomp


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- The two terminal positions of sector i are i+1,i+2 modulo three. -/
def terminalBlockLift (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l => if k=i+1 then (if l=i+1 then S 0 0 else if l=i+2 then S 0 1 else 0)
     else if k=i+2 then (if l=i+1 then S 1 0 else if l=i+2 then S 1 1 else 0)
     else 0

noncomputable def gluedCore (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l=>(if k=l then 1 else 0)+(x:ℂ)+∑ i : Fin 3,terminalBlockLift i (S i) k l

lemma coreQ_arg (x : ℝ) (z : ℂ) : coreQ x ‖z‖ (-z).arg=(x:ℂ)+z := by
  have hr := Complex.norm_mul_cos_arg (-z)
  have hi := Complex.norm_mul_sin_arg (-z)
  rw [norm_neg,Complex.neg_re] at hr
  rw [norm_neg,Complex.neg_im] at hi
  apply Complex.ext
  · simp [coreQ,hr]
  · simp [coreQ,hi]

lemma coreQ_nonpos (x : ℝ) (z : ℂ) (hz : z≤0) :
    coreQ x ‖z‖ 0=(x:ℂ)+z := by
  have hn : 0≤-z := neg_nonneg.mpr hz
  have he := complex_norm_eq_re_of_nonneg (-z) hn
  rw [norm_neg,Complex.neg_re] at he
  have hi : z.im=0 := by
    have hh := (RCLike.nonneg_iff.mp hn).2
    simpa using hh
  apply Complex.ext <;> simp [coreQ,he,hi]

lemma gluedCore_eq_explicit (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    gluedCore x S =
      !![1+(x:ℂ)+S 2 0 0+S 1 1 1, (x:ℂ)+S 2 0 1, (x:ℂ)+S 1 1 0;
        (x:ℂ)+S 2 1 0,1+(x:ℂ)+S 2 1 1+S 0 0 0,(x:ℂ)+S 0 0 1;
        (x:ℂ)+S 1 0 1,(x:ℂ)+S 0 1 0,1+(x:ℂ)+S 0 1 1+S 1 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gluedCore,terminalBlockLift,Fin.sum_univ_three,Matrix.sum_apply,Matrix.add_apply] <;> ring

lemma gluedCore_phased (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖
        (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_arg,hdiag,hs] <;> ring

lemma gluedCore_aligned (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) (hsign : ∀ i,S i 0 1≤0) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖ 0 0 0 := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_nonpos,hsign,hdiag,hs] <;> ring

theorem glued_core_comparison (x : ℝ) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hx : 0≤x)
    (hS : ∀ i,(S i).PosSemidef) (hS' : ∀ i,(S' i).PosSemidef)
    (hs : ∀ i,(dataOf (d i) (S i)).Valid x) (hs' : ∀ i,(dataOf (d' i) (S' i)).Valid x)
    (hsign : ∀ i,S' i 0 1≤0)
    (hle : ∀ i,(dataOf (d i) (S i)).InvariantsLE (dataOf (d' i) (S' i))) :
    (∏ i,d i)*(gluedCore x S).det.re≤(∏ i,d' i)*(gluedCore x S').det.re := by
  rw [gluedCore_phased x S hS,gluedCore_aligned x S' hS' hsign,
    coreMat_det_re,coreMat_det_re]
  simp only [Fin.prod_univ_three]
  have he := three_sector_invariant_comparison x
    (dataOf (d 2) (S 2)) (dataOf (d' 2) (S' 2))
    (dataOf (d 0) (S 0)) (dataOf (d' 0) (S' 0))
    (dataOf (d 1) (S 1)) (dataOf (d' 1) (S' 1))
    (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg hx
    (hs 2) (hs 0) (hs 1) (hs' 2) (hs' 0) (hs' 1) (hle 2) (hle 0) (hle 1)
  unfold gluedScore dataOf at he
  convert he using 1 <;> ring


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

def liftSector4 (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (terminalBlockLift i S) (0 : Matrix (Fin 3) Unit ℂ)
    (0 : Matrix Unit (Fin 3) ℂ) (0 : Matrix Unit Unit ℂ)

theorem extend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 3)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    extendC i C*P*extendB i B=liftSector4 i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [extendC,extendB,liftSector4,terminalBlockLift,Matrix.mul_apply]
  · simp [extendB,Matrix.mul_apply,liftSector4]
  · simp [extendC,Matrix.mul_apply,liftSector4]
  · simp [extendC,extendB,Matrix.mul_apply,liftSector4]

lemma liftSector4_neg (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSector4 i (-S) = -liftSector4 i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;> simp [liftSector4,terminalBlockLift,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]

theorem globalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>sectorD p i θ t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (sectorS p i θ t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,sectorS_eq]
  congr 1
  simp [Matrix.neg_mul]

noncomputable def sectorTerminalSum (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun u v=>(if u=v then 1 else 0)+∑ i : Fin 3,terminalBlockLift i (S i) u v

lemma centralBlock_add_lifts (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) =
    Matrix.fromBlocks (sectorTerminalSum S)
      (Matrix.of (fun (_ : Fin 3) (_ : Unit)=>Complex.I*(t:ℂ)))
      (Matrix.of (fun (_ : Unit) (_ : Fin 3)=>Complex.I*(t:ℂ))) (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [centralBlock,liftSector4,Matrix.add_apply,Matrix.sum_apply]
  · change (1:Matrix (Fin 3) (Fin 3) ℂ) u v+∑ i : Fin 3,terminalBlockLift i (S i) u v =
      (sectorTerminalSum S) u v
    simp [sectorTerminalSum,Matrix.one_apply]
  all_goals rfl

lemma centralBlock_det_eliminate (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ)).det=(gluedCore (t^2) S).det := by
  rw [centralBlock_add_lifts]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext u v
  simp [sectorTerminalSum,gluedCore,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Genuine full physical determinant, indexed by all original vertices,
    decomposed into the three internal determinants and the three-terminal
    Hermitian Schur core. -/
theorem full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(sectorD p i θ t).det)*(gluedCore (t^2) (fun i=>sectorS p i θ t)).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=globalShift p θ t := by
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,globalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    globalShift_fromBlocks p θ hθ hg t]
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,globalSchur_sum p θ hθ t,sub_neg_eq_add,centralBlock_det_eliminate]

/-- Every physical benzenoid with exactly one triply incident lattice vertex
    satisfies the shifted determinant comparison for all nonnegative shifts. -/
theorem actual_one_interior_det_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hpos (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      0<(physicalShift H φ (Subtype.val : verts H→Vertex) t).det :=
    bipartite_det_positive (physicalAdj H φ Subtype.val) (fun u : verts H=>u.val.2.2) s
      (physicalAdj_hermitian H φ hφ Subtype.val) (physicalAdj_same_color H φ Subtype.val) t
  rw [←physicalShift_gauge_det H θ (a,b,s) Subtype.val t]
  change ‖(physicalShift H ψ Subtype.val t).det‖≤‖(physicalShift H θ₀ Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    full_physical_det_factorization p ψ hψ hψg t,
    full_physical_det_factorization p θ₀ hθ₀ hθ₀g t]
  have hprod (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      ∏ i : Fin 3,(sectorD p i φ t).det = ((∏ i : Fin 3,(sectorD p i φ t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (sectorD_pos p i φ hφ t).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).1
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).2
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).2
  · intro i; exact sector_zero_sign hB huniq p i t ht
  · intro i; exact sector_invariants_compare hB huniq p i ψ hψ t ht


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def unloadedAt (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (u : Vertex) : Prop :=
  r u=1 ∧ ∀ v,w u v=1 ∧ w v u=1

theorem loaded_unloaded_row {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f i)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f j)).1]

theorem loaded_unloaded_col {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f j)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f i)).2]

theorem loadedGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    loadedShift H θ w r (globalPhysicalEmbedding p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))
        (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  have hcore (k : Fin 3 ⊕ Unit) : unloadedAt w r (globalPhysicalEmbedding p (.inr k)) := by
    rcases k with k|k
    · exact htm k
    · exact hc
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,loadedSectorD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,
        internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 3=>loadedSectorD p k θ w r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,he,hh]
  · rw [loaded_unloaded_col H θ w r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    have he := congrFun (congrFun (globalShift_fromBlocks p θ hθ hg t) (.inr u)) (.inr v)
    exact he

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- Keep the rows of each complete interior vertex and each of its three
genuine terminal vertices physically unweighted. All other amplitudes and
positive diagonal masses may already have absorbed several bridge bodies. -/
def coreProtected (H : Finset Cell) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    unloadedAt W r (a,b,s) ∧ ∀ k,unloadedAt W r (terminal a b s k)

def awayFromCores (H : Finset Cell) (u : Vertex) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k

/-- Strong physical determinant property, stable under successive
opposite-color Schur loads at edges away from every original core. -/
def GoodLoadedBody (H : Finset Cell) : Prop :=
  ∀ (θ : Vertex → Vertex → ℝ), (∀ u v,θ v u= -θ u v) →
  ∀ (W W' : Vertex → Vertex → ℝ),
    (∀ u v,W v u=W u v) → (∀ u v,W' v u=W' u v) →
    (∀ u v,0≤W u v) → (∀ u v,W u v≤W' u v) →
  ∀ (r r' : Vertex → ℝ), (∀ u,1≤r u) → (∀ u,r u≤r' u) →
    coreProtected H W r → coreProtected H W' r' →
  ∀ t : ℝ,0<t →
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖

theorem good_cata_body (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2) : GoodLoadedBody H := by
  intro θ hθ W W' hW hW' hnon hle r r' hr hrle hp hp' t ht
  exact loaded_cata_body_compare H hB hcata θ W W' hnon hle r r'
    (fun u=>(by linarith only [hr u])) hrle t ht.le

lemma protected_restrict {H K : Finset Cell} (hle : K⊆H)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (hp : coreProtected H W r) :
    coreProtected K W r := by
  intro a b s h
  exact hp a b s (h.trans hle)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
open Real Filter Set MeasureTheory Topology Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)

lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]

lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl
  all_goals first | (funext x; rfl) | (change Real.log (1+(a/t)^2) = Real.log (1+(a/t)^2); rfl) | skip
  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    <;> ring

lemma tendsto_primitive_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx] <;> ring
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh

lemma tendsto_primitive_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn] <;> ring,
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring

theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_zero (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_top (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)

end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry
end

section
open Matrix Polynomial Complex Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring

lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Function.comp_def, Complex.norm_real]

lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp <;> ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht] <;> ring

end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
open Matrix

lemma hamiltonian_eq_physicalAdj (H : Finset Cell) (θ : Vertex → Vertex → ℝ) :
    hamiltonian H θ=physicalAdj H θ (Subtype.val : verts H→Vertex) := by
  classical
  ext u v
  simp [hamiltonian,physicalAdj,phaseZ]

lemma scaled_eq_physicalShift (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    FluxSpectrum.scaled (hamiltonian H θ) t = physicalShift H θ (Subtype.val : verts H→Vertex) (t⁻¹) := by
  rw [hamiltonian_eq_physicalAdj]
  simp [FluxSpectrum.scaled,physicalShift,div_eq_mul_inv]

/-- Every unweighted physical benzenoid with exactly one triple lattice vertex,
    with arbitrary finite size and arbitrary antisymmetric phases, has its
    maximum Hückel energy at zero flux. -/
theorem one_interior_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  classical
  obtain ⟨p⟩ := actual_one_interior_partition H hB a b s htri huniq
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift]
    exact actual_one_interior_det_compare hB huniq p θ hθ _ (inv_nonneg.mpr ht.le)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidCoreCombinatorics
open scoped SimpleGraph

/-- An induced complete triple cannot straddle a unique cross edge. -/
theorem three_clique_one_bridge_side {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H L R T : Finset V) (hunion : L∪R=H)
    (hdisj : Disjoint L R) (hT : T⊆H) (hcard : T.card=3)
    (hadj : ∀ c∈T,∀ d∈T,c≠d→G.Adj c d)
    (x y : V) (hx : x∈L) (hy : y∈R)
    (hcross : ∀ c∈L,∀ d∈R,G.Adj c d→c=x∧d=y) :
    T⊆L∨T⊆R := by
  classical
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  obtain ⟨c,hcT,hcn⟩ := Finset.not_subset.mp hr
  obtain ⟨d,hdT,hdn⟩ := Finset.not_subset.mp hl
  have HC := hT hcT
  have HD := hT hdT
  rw [←hunion] at HC HD
  have hc : c∈L := (Finset.mem_union.mp HC).resolve_right hcn
  have hd : d∈R := (Finset.mem_union.mp HD).resolve_left hdn
  have hsub : T⊆({x,y}:Finset V) := by
    intro z hz
    have HZ := hT hz
    rw [←hunion] at HZ
    rcases Finset.mem_union.mp HZ with HZ|HZ
    · have hzd : z≠d := fun e=>Finset.disjoint_left.mp hdisj HZ (e.symm ▸ hd)
      have hz0 := (hcross z HZ d hd (hadj z hz d hdT hzd)).1
      simp [hz0]
    · have hcz : c≠z := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ HZ)
      have hz0 := (hcross c hc z HZ (hadj c hcT z hz hcz)).2
      simp [hz0]
  have hle := Finset.card_le_card hsub
  have hxy : x≠y := fun e=>Finset.disjoint_left.mp hdisj hx (e.symm ▸ hy)
  rw [hcard,Finset.card_pair hxy] at hle
  omega

/-- The two two-cell intersections of a possible common physical
terminal cover its three cells whenever their original cores intersect
in at most one cell. This uses only finite set cardinalities. -/
theorem common_terminal_forces_full {V : Type*} [DecidableEq V]
    (H A B C : Finset V) (ha : A⊆H) (hb : B⊆H)
    (hA : (A∩C).card=2) (hB : (B∩C).card=2)
    (hAB : (A∩B).card≤1) (hC : C.card=3) : C⊆H := by
  have hi : (A∩C)∩(B∩C)⊆A∩B := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hile := Finset.card_le_card hi
  have hsub : (A∩C)∪(B∩C)⊆C := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h=>(Finset.mem_inter.mp h).2)
      (fun h=>(Finset.mem_inter.mp h).2)
  have hc := Finset.card_union_add_card_inter (A∩C) (B∩C)
  have hEq : (A∩C)∪(B∩C)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←hEq]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h=>ha (Finset.mem_inter.mp h).1)
    (fun h=>hb (Finset.mem_inter.mp h).1)

/-- If every point of the original set has an edge to its connected
outside, removing arbitrary additional points from the set cannot
disconnect the complement. This is the actual hole-free inheritance
used by edge-disjoint dual core subsets. -/
theorem complement_connected_of_external_neighbor {V : Type*}
    (G : SimpleGraph V) (H S : Set V) (hs : S⊆H)
    (hc : (G.induce Hᶜ).Connected)
    (hout : ∀ c∈H, ∃ d, d∉H ∧ G.Adj c d) :
    (G.induce Sᶜ).Connected := by
  classical
  let L := G.induce Sᶜ
  let K := G.induce Hᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑Sᶜ) : ∃ v : ↑Hᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨d,hd,had⟩ := hout u.val hu
      let v : ↑Hᶜ := ⟨d,hd⟩
      have h : L.Adj u (f v) := had
      exact ⟨v,h.reachable⟩
    · let v : ↑Hᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hc.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hc x y).map f).trans hy.symm)

end Astra2.BenzenoidCoreCombinatorics
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- The complete elementary triangles do not share an original dual edge.
They may share one physical cell. -/
def edgeDisjointCores (H : Finset Cell) : Prop :=
  ∀ u v : Vertex, cellsOf u⊆H → cellsOf v⊆H → u≠v →
    (cellsOf u∩cellsOf v).card≤1

lemma edgeDisjointCores_restrict {S H : Finset Cell} (hs : S⊆H)
    (h : edgeDisjointCores H) : edgeDisjointCores S := by
  intro u v hu hv hne
  exact h u v (hu.trans hs) (hv.trans hs) hne

/-- No occupied cell is surrounded when no two complete elementary
triangles share a dual edge. In fact one of three specified neighbors
must be outside the original set. -/
theorem edgeDisjoint_cell_outside_neighbor (H : Finset Cell)
    (hp : edgeDisjointCores H) (c : Cell) (hc : c∈H) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj c d := by
  rcases c with ⟨a,b⟩
  let x : Cell := (a+1,b)
  let y : Cell := (a,b+1)
  let z : Cell := (a+1,b-1)
  have hxadj : cellGraph.Adj (a,b) x := (grid_neighbors ..).mpr (Or.inl rfl)
  have hyadj : cellGraph.Adj (a,b) y := (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hzadj : cellGraph.Adj (a,b) z := (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  by_cases hx : x∈H
  · by_cases hy : y∈H
    · by_cases hz : z∈H
      · have hu : cellsOf (a,b,true)⊆H := by
          simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hc,x,y,hx,hy]
        have hv : cellsOf (a,b-1,false)⊆H := by
          simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hc,x,z,hx,hz]
        have hn : (a,b,true)≠(a,b-1,false) := by simp
        have hs : ({(a,b),x} : Finset Cell)⊆cellsOf (a,b,true)∩cellsOf (a,b-1,false) := by
          simp [x,cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff]
        have hc2 : ({(a,b),x} : Finset Cell).card=2 := by
          apply Finset.card_pair
          simp [x,Prod.mk.injEq]
        have hle := Finset.card_le_card hs
        have Hle := hp (a,b,true) (a,b-1,false) hu hv hn
        omega
      · exact ⟨z,hz,hzadj⟩
    · exact ⟨y,hy,hyadj⟩
  · exact ⟨x,hx,hxadj⟩

/-- Every nonempty connected physical subset of an edge-disjoint-core
benzenoid is itself a benzenoid. Any newly removed cell is adjacent to
the original connected empty-cell region; this prevents all holes. -/
theorem edgeDisjoint_connected_subset_benzenoid (H S : Finset Cell)
    (hB : IsBenzenoid H) (hp : edgeDisjointCores H) (hs : S⊆H)
    (hn : S.Nonempty) (hconn : (cellGraph.induce (S:Set Cell)).Connected) : IsBenzenoid S := by
  refine ⟨hn,hconn,?_⟩
  exact Astra2.BenzenoidCoreCombinatorics.complement_connected_of_external_neighbor
    cellGraph (H:Set Cell) (S:Set Cell) (fun _ h=>hs h) hB.2.2
    (fun c hc=>edgeDisjoint_cell_outside_neighbor H hp c hc)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

/-- The finite F₂ fill of every even edge flag vanishes on all elementary
triangles not actually contained in a hole-free physical cell set. -/
theorem finite_triangle_fill_support (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the union of complete triangular faces. -/
theorem dual_cycle_edges_in_complete_triangles (H C : Finset Cell) (hB : IsBenzenoid H)
    (hcore : ∀ w : Vertex, cellsOf w⊆H → cellsOf w⊆C)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    x.val∈C ∧ y.val∈C := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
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
  have HC (a b : ℤ) (hn : h a b≠0) : (a,b)∈C ∧ (a+1,b)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have VC (a b : ℤ) (hn : v a b≠0) : (a,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have DC (a b : ℤ) (hn : d a b≠0) : (a+1,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- In a physical hole-free set whose complete triangles share no dual
edge, every dual cycle must contain the diagonal edge of a full original
triangle. This uses the genuine finite F₂ triangle fill, not a planarity
or graph-Euler assumption. -/
theorem edgeDisjoint_cycle_has_full_diagonal (H : Finset Cell) (hB : IsBenzenoid H)
    (hpair : edgeDisjointCores H)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    ∃ a b : ℤ,(cellsOf (a,b,true)⊆H ∨ cellsOf (a,b,false)⊆H) ∧
      ∃ x y : ↑(H:Set Cell),x.val=(a+1,b) ∧ y.val=(a,b+1) ∧ c.toSubgraph.Adj x y := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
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
  by_contra hn
  have hnoDouble (a b : ℤ) : ¬ (cellsOf (a,b,true)⊆H ∧ cellsOf (a,b,false)⊆H) := by
    rintro ⟨hu,hv⟩
    have hp2 := hpair (a,b,true) (a,b,false) hu hv (by simp)
    have hs : ({(a+1,b),(a,b+1)} : Finset Cell)⊆cellsOf (a,b,true)∩cellsOf (a,b,false) := by
      simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    have hcard : ({(a+1,b),(a,b+1)} : Finset Cell).card=2 := by
      apply Finset.card_pair
      simp [Prod.mk.injEq]
    have hle := Finset.card_le_card hs
    omega
  have hd0full (a b : ℤ) (hfull : cellsOf (a,b,true)⊆H ∨ cellsOf (a,b,false)⊆H) : d a b=0 := by
    by_contra hd
    have H := (flag_nonzero p (a+1,b) (a,b+1)).mp hd
    change (c.map φ).toSubgraph.Adj (a+1,b) (a,b+1) at H
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj] at H
    obtain ⟨x,y,hxy,hx,hy⟩ := H
    exact hn ⟨a,b,hfull,x,y,hx,hy,hxy⟩
  have hzU (a b : ℤ) : U a b=0 := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · have hD : ¬cellsOf (a,b,false)⊆H := fun hd=>hnoDouble a b ⟨hU,hd⟩
      have e := eD a b
      rw [Dout a b hD,add_zero,hd0full a b (Or.inl hU)] at e
      exact e
    · exact Uout a b hU
  have hzD (a b : ℤ) : D a b=0 := by
    by_cases hD : cellsOf (a,b,false)⊆H
    · have e := eD a b
      rw [hzU a b,zero_add,hd0full a b (Or.inr hD)] at e
      exact e
    · exact Dout a b hD
  have hh0 (a b : ℤ) : h a b=0 := by rw [←eH,hzU,hzD,add_zero]
  have hv0 (a b : ℤ) : v a b=0 := by rw [←eV,hzU,hzD,add_zero]
  have hd0 (a b : ℤ) : d a b=0 := by rw [←eD,hzU,hzD,add_zero]
  have hnoAdj (x y : Cell) : ¬p.toSubgraph.Adj x y := by
    intro H
    rcases x with ⟨a,b⟩;rcases y with ⟨i,j⟩
    have h0 := (flag_nonzero p (a,b) (i,j)).mpr H
    rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub H) with E|E|E|E|E|E
    · rw [E] at h0
      exact h0 (hh0 a b)
    · rw [E,flag_symm] at h0
      exact h0 (by simpa only [h,sub_add_cancel] using hh0 (a-1) b)
    · rw [E] at h0
      exact h0 (hv0 a b)
    · rw [E,flag_symm] at h0
      exact h0 (by simpa only [v,sub_add_cancel] using hv0 a (b-1))
    · rw [E,flag_symm] at h0
      exact h0 (by simpa only [d,sub_add_cancel] using hd0 a (b-1))
    · rw [E] at h0
      exact h0 (by simpa only [d,sub_add_cancel] using hd0 (a-1) b)
  have hmem : u.val∈p.support := p.start_mem_support
  have hCard := hp.ncard_neighborSet_toSubgraph_eq_two hmem
  have hEmpty : p.toSubgraph.neighborSet u.val=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hnoAdj _ _ hy
  rw [hEmpty,Set.ncard_empty] at hCard
  omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Remove exactly the diagonal side of every full elementary triangle.
Under edge-disjointness there is at most one full face at any such side. -/
def fullDiagonalCut (H : Finset Cell) : Set (Sym2 ↑(H:Set Cell)) :=
  {e | ∃ a b : ℤ,(cellsOf (a,b,true)⊆H ∨ cellsOf (a,b,false)⊆H) ∧
    ∃ x y : ↑(H:Set Cell),x.val=(a+1,b) ∧ y.val=(a,b+1) ∧ e=s(x,y)}

def diagonalTreeGraph (H : Finset Cell) : SimpleGraph ↑(H:Set Cell) :=
  (cellGraph.induce (H:Set Cell)).deleteEdges (fullDiagonalCut H)

lemma axis_edge_not_fullDiagonalCut (H : Finset Cell) (x y : ↑(H:Set Cell))
    (haxis : x.val.1=y.val.1 ∨ x.val.2=y.val.2) : s(x,y)∉fullDiagonalCut H := by
  rintro ⟨a,b,hfull,p,q,hp,hq,he⟩
  rw [Sym2.eq_iff] at he
  rcases he with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hxv := congrArg Subtype.val hx
    have hyv := congrArg Subtype.val hy
    rw [hxv,hyv,hp,hq] at haxis
    rcases haxis with h|h <;> simp at h
  · have hxv := congrArg Subtype.val hx
    have hyv := congrArg Subtype.val hy
    rw [hxv,hyv,hp,hq] at haxis
    rcases haxis with h|h <;> simp at h

lemma diagonalTree_axis_adj (H : Finset Cell) (x y : ↑(H:Set Cell))
    (h : cellGraph.Adj x.val y.val) (haxis : x.val.1=y.val.1∨x.val.2=y.val.2) :
    (diagonalTreeGraph H).Adj x y :=
  SimpleGraph.deleteEdges_adj.mpr ⟨h,axis_edge_not_fullDiagonalCut H x y haxis⟩

/-- Each removed diagonal is bypassed by its actual full triangle's two
axis sides, so deleting all such diagonals never disconnects the region. -/
theorem diagonalTreeGraph_connected (H : Finset Cell) (hB : IsBenzenoid H) :
    (diagonalTreeGraph H).Connected := by
  classical
  let G := cellGraph.induce (H:Set Cell)
  let T := diagonalTreeGraph H
  have step (x y : ↑(H:Set Cell)) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈fullDiagonalCut H
    · obtain ⟨a,b,hfull,p,q,hp,hq,he⟩ := hc
      have hh : T.Reachable p q := by
        rcases hfull with hU|hD
        · let z : ↑(H:Set Cell) := ⟨(a,b),hU (by simp [cellsOf])⟩
          have hz : z.val=(a,b) := rfl
          have hpz : cellGraph.Adj p.val z.val := by
            rw [hp,hz]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
          have hzq : cellGraph.Adj z.val q.val := by
            rw [hz,hq]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
          have hax1 : p.val.1=z.val.1∨p.val.2=z.val.2 := by rw [hp,hz];exact Or.inr rfl
          have hax2 : z.val.1=q.val.1∨z.val.2=q.val.2 := by rw [hz,hq];exact Or.inl rfl
          exact (diagonalTree_axis_adj H p z hpz hax1).reachable.trans
            (diagonalTree_axis_adj H z q hzq hax2).reachable
        · let z : ↑(H:Set Cell) := ⟨(a+1,b+1),hD (by simp [cellsOf])⟩
          have hz : z.val=(a+1,b+1) := rfl
          have hpz : cellGraph.Adj p.val z.val := by
            rw [hp,hz]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
          have hzq : cellGraph.Adj z.val q.val := by
            rw [hz,hq]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
          have hax1 : p.val.1=z.val.1∨p.val.2=z.val.2 := by rw [hp,hz];exact Or.inl rfl
          have hax2 : z.val.1=q.val.1∨z.val.2=q.val.2 := by rw [hz,hq];exact Or.inr rfl
          exact (diagonalTree_axis_adj H p z hpz hax1).reachable.trans
            (diagonalTree_axis_adj H z q hzq hax2).reachable
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · exact hh.symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : ↑(H:Set Cell)} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hB.2.1.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hB.2.1 x y
  exact lift p

/-- The diagonal-deleted physical graph is a genuine spanning tree.
The finite triangle-fill obstruction rules out every remaining cycle. -/
theorem edgeDisjoint_diagonalTreeGraph_isTree (H : Finset Cell)
    (hB : IsBenzenoid H) (hp : edgeDisjointCores H) : (diagonalTreeGraph H).IsTree := by
  classical
  let G := cellGraph.induce (H:Set Cell)
  let T := diagonalTreeGraph H
  refine ⟨diagonalTreeGraph_connected H hB,?_⟩
  intro u c hc
  have hle : T≤G := G.deleteEdges_le _
  let p := c.mapLe hle
  have hpc : p.IsCycle := (SimpleGraph.Walk.isCycle_mapLe hle).mpr hc
  obtain ⟨a,b,hfull,x,y,hx,hy,hadj⟩ := edgeDisjoint_cycle_has_full_diagonal H hB hp p hpc
  have hTadj : T.Adj x y := by
    exact c.toSubgraph.adj_sub ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp hadj)
  have hnot := (SimpleGraph.deleteEdges_adj.mp hTadj).2
  exact hnot ⟨a,b,hfull,x,y,hx,hy,rfl⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- The two genuine axis sides of a rooted three-cell triangle. -/
def threeRootCut {V : Type*} (r : Fin 3 → V) : Set (Sym2 V) :=
  {s(r 0,r 2),s(r 1,r 2)}

/-- Every vertex remains connected to at least one of the three roots
when the two root-bearing edges of a connected graph are removed. -/
theorem threeRootCut_cover {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (r : Fin 3 → V) : ∀ x : V,∃ i : Fin 3,(G.deleteEdges (threeRootCut r)).Reachable (r i) x := by
  classical
  let F := G.deleteEdges (threeRootCut r)
  have lift {x y : V} (p : G.Walk x y) :
      (∃ i : Fin 3,F.Reachable (r i) x) → (∃ i : Fin 3,F.Reachable (r i) y) := by
    induction p with
    | nil => exact id
    | @cons x y z h p ih =>
      rintro ⟨i,hi⟩
      by_cases hcut : s(x,y)∈threeRootCut r
      · have he : s(x,y)=s(r 0,r 2)∨s(x,y)=s(r 1,r 2) := by simpa [threeRootCut] using hcut
        rcases he with he|he
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨_,hy⟩|⟨_,hy⟩
          · apply ih; exact ⟨2,by rw [hy]⟩
          · apply ih; exact ⟨0,by rw [hy]⟩
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨_,hy⟩|⟨_,hy⟩
          · apply ih; exact ⟨2,by rw [hy]⟩
          · apply ih; exact ⟨1,by rw [hy]⟩
      · exact ih ⟨i,hi.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h,hcut⟩ : F.Adj x y).reachable⟩
  intro x
  obtain ⟨p⟩ := hG (r 2) x
  exact lift p ⟨2,SimpleGraph.Reachable.rfl⟩

/-- The three roots belong to distinct components after their two edges
are cut in a tree. This uses actual bridges, not a component-count
assumption. -/
theorem threeRootCut_separated {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r : Fin 3 → V) (hr : Function.Injective r)
    (h02 : T.Adj (r 0) (r 2)) (h12 : T.Adj (r 1) (r 2)) :
    ∀ i j : Fin 3,i≠j→¬(T.deleteEdges (threeRootCut r)).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges (threeRootCut r)
  have hb02 : T.IsBridge s(r 0,r 2) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) h02
  have hb12 : T.IsBridge s(r 1,r 2) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) h12
  have hnr02 := SimpleGraph.isBridge_iff.mp hb02
  have hnr12 := SimpleGraph.isBridge_iff.mp hb12
  have hle02 : F≤T.deleteEdges {s(r 0,r 2)} := T.deleteEdges_anti (by simp [threeRootCut])
  have hle12 : F≤T.deleteEdges {s(r 1,r 2)} := T.deleteEdges_anti (by simp [threeRootCut])
  have hn02 : ¬F.Reachable (r 0) (r 2) := fun h=>hnr02 (h.mono hle02)
  have hn12 : ¬F.Reachable (r 1) (r 2) := fun h=>hnr12 (h.mono hle12)
  have hne : s(r 1,r 2)≠s(r 0,r 2) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h,_⟩|⟨h,_⟩
    · exact (hr.ne (by decide : (1:Fin 3)≠0)) h
    · exact (hr.ne (by decide : (1:Fin 3)≠2)) h
  have hother : (T.deleteEdges {s(r 0,r 2)}).Adj (r 1) (r 2) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨h12,by simpa using hne⟩
  have hn01 : ¬F.Reachable (r 0) (r 1) := fun h=>hnr02 ((h.mono hle02).trans hother.reachable)
  intro i j hij h
  fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | exact hn01 h
    | exact hn01 h.symm
    | exact hn02 h
    | exact hn02 h.symm
    | exact hn12 h
    | exact hn12 h.symm

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- A genuine walk from a set to its outside crosses an actual edge. -/
theorem crossing_edge {V : Type*} (G : SimpleGraph V) (A : Set V)
    {a b : V} (p : G.Walk a b) (ha : a∈A) (hb : b∉A) :
    ∃ x y,x∈A ∧ y∉A ∧ G.Adj x y ∧ s(x,y)∈p.edges := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b hac q ih =>
    by_cases hc : c∈A
    · obtain ⟨x,y,hx,hy,hxy,he⟩ := ih hc hb
      exact ⟨x,y,hx,hy,hxy,by simp [SimpleGraph.Walk.edges_cons,he]⟩
    · exact ⟨a,c,ha,hc,hac,by simp [SimpleGraph.Walk.edges_cons]⟩

/-- Even when a connected graph is cut at a bridge, every vertex can
still reach at least one of the endpoints in the graph with that edge
deleted. No cardinality assumption. -/
theorem two_sides_after_delete {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (x y z : V) :
    (G.deleteEdges {s(x,y)}).Reachable x z ∨ (G.deleteEdges {s(x,y)}).Reachable y z := by
  let G' := G.deleteEdges {s(x,y)}
  have along {a b : V} (p : G.Walk a b) :
      G'.Reachable x a ∨ G'.Reachable y a →
      G'.Reachable x b ∨ G'.Reachable y b := by
    induction p with
    | nil => exact id
    | @cons a c b hac q ih =>
      intro h
      apply ih
      by_cases he : s(a,c)=s(x,y)
      · rcases (Sym2.eq_iff.mp he) with h|h
        · exact Or.inr (h.2.symm ▸ SimpleGraph.Reachable.rfl)
        · exact Or.inl (h.2.symm ▸ SimpleGraph.Reachable.rfl)
      · have h' : G'.Adj a c := SimpleGraph.deleteEdges_adj.mpr ⟨hac,by simpa using he⟩
        exact h.imp (fun g=>g.trans h'.reachable) (fun g=>g.trans h'.reachable)
  obtain ⟨p⟩ := hG.preconnected x z
  exact along p (Or.inl SimpleGraph.Reachable.rfl)

/-- When every simple cycle edge lies in one of two disjoint complete
cores, a genuine bridge separates those cores. The proof uses a simple
path, not edge-count estimates or numerical geometry. -/
theorem bridge_separates_complete_cores {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (A B : Set V) (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAc : ∀ x y,x∈A → y∈A → x≠y → G.Adj x y)
    (hBc : ∀ x y,x∈B → y∈B → x≠y → G.Adj x y)
    (hcycle : ∀ u : V,∀ p : G.Walk u u,p.IsCycle →
      ∀ x y,p.toSubgraph.Adj x y → (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B)) :
    ∃ x y,x∈A ∧ y∉A ∧ G.Adj x y ∧ G.IsBridge s(x,y) ∧
      (∀ a∈A,(G.deleteEdges {s(x,y)}).Reachable x a) ∧
      (∀ b∈B,(G.deleteEdges {s(x,y)}).Reachable y b) := by
  classical
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have hb' : b∉A := fun h=>Set.disjoint_left.mp hAB h hb
  obtain ⟨p,hp⟩ := hG.exists_isPath a b
  obtain ⟨x,y,hx,hy,hxy,he⟩ := crossing_edge G A p ha hb'
  have hxB : x∉B := fun h=>Set.disjoint_left.mp hAB hx h
  have hbridge : G.IsBridge s(x,y) := by
    apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hxy)).mpr
    intro u c hc he'
    have h := hcycle u c hc x y (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he')
    exact h.elim (fun h=>hy h.2) (fun h=>hxB h.1)
  let G' := G.deleteEdges {s(x,y)}
  have hAc' (u : V) (hu : u∈A) : G'.Reachable x u := by
    by_cases h : x=u
    · subst u; exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hAc x u hx hu h,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun he=>he.elim (fun h=>hy (h.2 ▸ hu)) (fun h=>hy (h.1 ▸ hx))
  have hBc' (u : V) (hu : u∈B) : G'.Reachable b u := by
    by_cases h : b=u
    · subst u; exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hBc b u hb hu h,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun he=>he.elim (fun h=>hxB (h.1 ▸ hb)) (fun h=>hxB (h.2 ▸ hu))
  have habridge : ¬ G'.Reachable x y := SimpleGraph.isBridge_iff.mp hbridge
  have hnay : ¬G'.Reachable a y := fun h=>habridge ((hAc' a ha).trans h)
  have hxb : ¬G'.Reachable x b := by
    intro hxb
    have hnby : ¬G'.Reachable b y := fun h=>habridge (hxb.trans h)
    exact (hp.isTrail.not_mem_edges_of_not_reachable (x:=x) hnay hnby) he
  have hyb : G'.Reachable y b := (two_sides_after_delete G hG x y b).resolve_left hxb
  exact ⟨x,y,hx,hy,hxy,hbridge,hAc',fun u hu=>hyb.trans (hBc' u hu)⟩

end Astra2.BenzenoidSeparated
end

section

/- Source component BenzenoidSeparatedCycleEdgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the same complete triangular face; this is the exact bridge criterion. -/
theorem dual_cycle_edge_has_full_triangle (H : Finset Cell) (hB : IsBenzenoid H)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    ∃ z : Vertex,cellsOf z⊆H ∧ x.val∈cellsOf z ∧ y.val∈cellsOf z := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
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
  have HC (a b : ℤ) (hn : h a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a+1,b)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b-1,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have VC (a b : ℤ) (hn : v a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a-1,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have DC (a b : ℤ) (hn : d a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a+1,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalBridgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Two disjoint complete elementary triangles are separated by an actual
cell-adjacency bridge when they are the only complete triangles of the
hole-free benzenoid. This uses the genuine finite F₂ fill, not a
heuristic enumeration or a statement about a surrogate graph. -/
theorem separated_two_triple_bridge (H : Finset Cell) (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hdisj : Disjoint (cellsOf u) (cellsOf v))
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=u ∨ w=v) :
    ∃ x y : ↑(H : Set Cell),x.val∈cellsOf u ∧ y.val∉cellsOf u ∧
      (cellGraph.induce (H : Set Cell)).Adj x y ∧
      (cellGraph.induce (H : Set Cell)).IsBridge s(x,y) ∧
      (∀ a : ↑(H : Set Cell),a.val∈cellsOf u →
        ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).Reachable x a) ∧
      (∀ b : ↑(H : Set Cell),b.val∈cellsOf v →
        ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).Reachable y b) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let A : Set ↑(H : Set Cell) := {x | x.val∈cellsOf u}
  let B : Set ↑(H : Set Cell) := {x | x.val∈cellsOf v}
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp hdisj (show z.val∈cellsOf u from hz) (show z.val∈cellsOf v from hz')
  have hA : A.Nonempty := by
    obtain ⟨c,hc⟩ : (cellsOf u).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact ⟨⟨c,hu hc⟩,hc⟩
  have hBc : B.Nonempty := by
    obtain ⟨c,hc⟩ : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact ⟨⟨c,hv hc⟩,hc⟩
  have hAc (x y : ↑(H : Set Cell)) (hx : x∈A) (hy : y∈A) (hne : x≠y) : G.Adj x y :=
    sector_cells_adj hx hy (fun h=>hne (Subtype.ext h))
  have hBc' (x y : ↑(H : Set Cell)) (hx : x∈B) (hy : y∈B) (hne : x≠y) : G.Adj x y :=
    sector_cells_adj hx hy (fun h=>hne (Subtype.ext h))
  have hcy (z : ↑(H : Set Cell)) (p : G.Walk z z) (hp : p.IsCycle)
      (x y : ↑(H : Set Cell)) (had : p.toSubgraph.Adj x y) :
      (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B) := by
    obtain ⟨w,hw,hx,hy⟩ := dual_cycle_edge_has_full_triangle H hB p hp x y had
    rcases huniq w hw with rfl|rfl
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
  exact Astra2.BenzenoidSeparated.bridge_separates_complete_cores G hB.2.1 A B hAB hA hBc hAc hBc' hcy

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedComponentCellsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

noncomputable def componentCells (H : Finset Cell) (G : SimpleGraph ↑(H : Set Cell))
    (x : ↑(H : Set Cell)) : Finset Cell := by
  classical
  exact H.filter (fun c=>∃ h : c∈H,G.Reachable x ⟨c,h⟩)

lemma mem_componentCells {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    {x : ↑(H : Set Cell)} {c : Cell} :
    c∈componentCells H G x ↔ ∃ h : c∈H,G.Reachable x ⟨c,h⟩ := by
  classical
  simp only [componentCells,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h; exact ⟨h.choose,h⟩

lemma componentCells_connected {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    (hle : G≤cellGraph.induce (H : Set Cell)) (x : ↑(H : Set Cell)) :
    (cellGraph.induce (componentCells H G x : Set Cell)).Connected := by
  classical
  let C := G.connectedComponentMk x
  let f : C.toSimpleGraph →g cellGraph.induce (componentCells H G x : Set Cell) :=
    ⟨fun z=>⟨z.val.val,mem_componentCells.mpr ⟨z.val.property,
        (SimpleGraph.ConnectedComponent.exact z.property).symm⟩⟩,
      fun {_ _} h=>hle h⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨h,hh⟩ := mem_componentCells.mp z.property
    let a : C := ⟨⟨z.val,h⟩,SimpleGraph.ConnectedComponent.sound hh.symm⟩
    exact ⟨a,Subtype.ext rfl⟩
  exact SimpleGraph.Connected.map f hf C.connected_toSimpleGraph

/-- Two genuine reachability components after cutting a bridge partition
the actual finite cell set, with only the original bridge crossing. -/
theorem bridge_cells_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (x y : ↑(H : Set Cell)) (hxy : (cellGraph.induce (H : Set Cell)).Adj x y)
    (hbr : (cellGraph.induce (H : Set Cell)).IsBridge s(x,y)) :
    let G := (cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}
    let L := componentCells H G x
    let R := componentCells H G y
    L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L∪R=H ∧
    (cellGraph.induce (L : Set Cell)).Connected ∧
    (cellGraph.induce (R : Set Cell)).Connected ∧
    (∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=x.val ∧ d=y.val) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let G' := G.deleteEdges {s(x,y)}
  let L := componentCells H G' x
  let R := componentCells H G' y
  have hnr : ¬ G'.Reachable x y := SimpleGraph.isBridge_iff.mp hbr
  have hx : x.val∈L := mem_componentCells.mpr ⟨x.property,SimpleGraph.Reachable.rfl⟩
  have hy : y.val∈R := mem_componentCells.mpr ⟨y.property,SimpleGraph.Reachable.rfl⟩
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro c hl hr
    obtain ⟨hc,hl⟩ := mem_componentCells.mp hl
    obtain ⟨hc',hr⟩ := mem_componentCells.mp hr
    exact hnr (hl.trans hr.symm)
  have he : L∪R=H := by
    ext z
    simp only [Finset.mem_union]
    change (z∈componentCells H G' x ∨ z∈componentCells H G' y) ↔ z∈H
    simp only [mem_componentCells]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hz
      rcases Astra2.BenzenoidSeparated.two_sides_after_delete G hB.2.1 x y ⟨z,hz⟩ with hl|hr
      · exact Or.inl ⟨hz,hl⟩
      · exact Or.inr ⟨hz,hr⟩
  refine ⟨⟨x.val,hx⟩,⟨y.val,hy⟩,hd,he,
    componentCells_connected (SimpleGraph.deleteEdges_le _) x,
    componentCells_connected (SimpleGraph.deleteEdges_le _) y,?_⟩
  intro c hc d hd' had
  obtain ⟨h1,hc'⟩ := mem_componentCells.mp hc
  obtain ⟨h2,hd''⟩ := mem_componentCells.mp hd'
  have heq : s((⟨c,h1⟩ : ↑(H : Set Cell)),⟨d,h2⟩)=s(x,y) := by
    by_contra hn
    have hh : G'.Adj ⟨c,h1⟩ ⟨d,h2⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨had,by simpa using hn⟩
    exact hnr (hc'.trans (hh.reachable.trans hd''.symm))
  rcases Sym2.eq_iff.mp heq with heq|heq
  · exact ⟨congrArg Subtype.val heq.1,congrArg Subtype.val heq.2⟩
  · have hc_eq : c=y.val := congrArg Subtype.val heq.1
    exact False.elim (Finset.disjoint_left.mp hd (hc_eq ▸ hc) hy)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedHoleFreeV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- At least one of the two forward lattice neighbors of a cell maximal
in its first coordinate lies outside the original union when at most
one physical adjacency crosses the partition. -/
theorem partition_has_outside_neighbor (H L R : Finset Cell) (hunion : L∪R=H)
    (hR : R.Nonempty) (a b : Cell)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    ∃ c∈R,∃ d, d∉H ∧ cellGraph.Adj c d := by
  classical
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image R Prod.fst hR
  obtain ⟨i,j⟩ := c
  let d1 : Cell := (i+1,j)
  let d2 : Cell := (i+1,j-1)
  have he1 : cellGraph.Adj (i,j) d1 := by simp [d1,grid_neighbors]
  have he2 : cellGraph.Adj (i,j) d2 := by simp [d2,grid_neighbors]
  have hn1 : d1∉R := fun h=>by have hh:=hmax d1 h;dsimp [d1] at hh;omega
  have hn2 : d2∉R := fun h=>by have hh:=hmax d2 h;dsimp [d2] at hh;omega
  by_cases h1 : d1∈H
  · by_cases h2 : d2∈H
    · have hL1 : d1∈L := (Finset.mem_union.mp (hunion.symm ▸ h1)).resolve_right hn1
      have hL2 : d2∈L := (Finset.mem_union.mp (hunion.symm ▸ h2)).resolve_right hn2
      have hh1 := (hcross d1 hL1 (i,j) hc he1.symm).1
      have hh2 := (hcross d2 hL2 (i,j) hc he2.symm).1
      have hh := congrArg Prod.snd (hh1.trans hh2.symm)
      dsimp [d1,d2] at hh
      omega
    · exact ⟨(i,j),hc,d2,h2,he2⟩
  · exact ⟨(i,j),hc,d1,h1,he1⟩

/-- Both sides of a single-bridge partition of a hole-free finite
benzenoid are themselves hole-free. The complement connectivity uses
an actual outward lattice edge, not a planar picture assumption. -/
theorem bridge_partition_hole_free (H L R : Finset Cell) (hB : IsBenzenoid H)
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (hL : L.Nonempty) (hR : R.Nonempty)
    (hLc : (cellGraph.induce (L : Set Cell)).Connected)
    (hRc : (cellGraph.induce (R : Set Cell)).Connected)
    (a b : Cell) (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d→c=a∧d=b) :
    IsBenzenoid L ∧ IsBenzenoid R := by
  classical
  have hrev : ∀ c∈R,∀ d∈L,cellGraph.Adj c d→c=b∧d=a := by
    intro c hc d hd he
    exact (hcross d hd c hc he.symm).symm
  obtain ⟨c,hc,d,hd,he⟩ := partition_has_outside_neighbor H L R hunion hR a b hcross
  obtain ⟨c',hc',d',hd',he'⟩ := partition_has_outside_neighbor H R L
    (by rwa [Finset.union_comm]) hL b a hrev
  have hCL : (L : Set Cell)ᶜ=(R : Set Cell)∪(H : Set Cell)ᶜ := by
    ext z
    have hu : z∈H ↔ z∈L∨z∈R := by rw [←hunion,Finset.mem_union]
    have hn : ¬(z∈L ∧ z∈R) := fun h=>Finset.disjoint_left.mp hdisj h.1 h.2
    change z∉L ↔ z∈R ∨ z∉H
    tauto
  have hCR : (R : Set Cell)ᶜ=(L : Set Cell)∪(H : Set Cell)ᶜ := by
    ext z
    have hu : z∈H ↔ z∈L∨z∈R := by rw [←hunion,Finset.mem_union]
    have hn : ¬(z∈L ∧ z∈R) := fun h=>Finset.disjoint_left.mp hdisj h.1 h.2
    change z∉R ↔ z∈L ∨ z∉H
    tauto
  refine ⟨⟨hL,hLc,?_⟩,⟨hR,hRc,?_⟩⟩
  · rw [hCL]
    exact SimpleGraph.connected_induce_union hRc.preconnected hB.2.2.preconnected hc hd he
  · rw [hCR]
    exact SimpleGraph.connected_induce_union hLc.preconnected hB.2.2.preconnected hc' hd' he'

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalPortsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

theorem bridge_vertices_inter (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L) (hb : b∈R)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    verts L∩verts R=corners a∩corners b := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hl,hr⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hl
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hr
    have hne : c≠d := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ hd)
    obtain ⟨rfl,rfl⟩ := hcross c hc d hd (sector_cells_adj hcu hdu hne)
    exact ⟨hcu,hdu⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(vert_iff _ _).mpr ⟨a,ha,h1⟩,(vert_iff _ _).mpr ⟨b,hb,h2⟩⟩

lemma neighboring_corners_lace {a b : Cell} (he : cellGraph.Adj a b)
    {u v : Vertex} (hu : u∈corners a∩corners b) (hv : v∈corners a∩corners b)
    (hne : u≠v) : lace u v := by
  have R (i j : ℤ) (hu : u∈corners (i,j)∩corners (i+1,j))
      (hv : v∈corners (i,j)∩corners (i+1,j)) : lace u v := by
    rw [corner_inter_right] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i j _).mpr (Or.inr (Or.inl rfl))
    · exact lace_symm ((lace_up i j _).mpr (Or.inr (Or.inl rfl)))
    · exact False.elim (hne rfl)
  have U (i j : ℤ) (hu : u∈corners (i,j)∩corners (i,j+1))
      (hv : v∈corners (i,j)∩corners (i,j+1)) : lace u v := by
    rw [corner_inter_up] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i j _).mpr (Or.inr (Or.inr rfl))
    · exact lace_symm ((lace_up i j _).mpr (Or.inr (Or.inr rfl)))
    · exact False.elim (hne rfl)
  have D (i j : ℤ) (hu : u∈corners (i,j)∩corners (i+1,j-1))
      (hv : v∈corners (i,j)∩corners (i+1,j-1)) : lace u v := by
    rw [corner_inter_diag] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i (j-1) _).mpr (Or.inl rfl)
    · exact lace_symm ((lace_up i (j-1) _).mpr (Or.inl rfl))
    · exact False.elim (hne rfl)
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  rcases (grid_neighbors i j k l).mp he with H|H|H|H|H|H <;> rw [H] at hu hv
  · exact R i j hu hv
  · exact R (i-1) j (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)
  · exact U i j hu hv
  · exact U i (j-1) (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)
  · exact D i j hu hv
  · exact D (i-1) (j+1) (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)

/-- The only overlap consists of the two vertices of one actual physical
edge, present on both sides. -/
theorem bridge_two_physical_ports (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L) (hb : b∈R) (he : cellGraph.Adj a b)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    ∃ u v : Vertex,u≠v ∧ verts L∩verts R={u,v} ∧ IsEdge L u v ∧ IsEdge R u v := by
  classical
  have hc := overlap_card a b he
  obtain ⟨u,v,hne,hset⟩ := Finset.card_eq_two.mp hc
  have hu : u∈corners a∩corners b := by rw [hset];simp
  have hv : v∈corners a∩corners b := by rw [hset];simp
  have hl := neighboring_corners_lace he hu hv hne
  have hua := (corner_iff _ _).mp (Finset.mem_inter.mp hu).1
  have hva := (corner_iff _ _).mp (Finset.mem_inter.mp hv).1
  have hub := (corner_iff _ _).mp (Finset.mem_inter.mp hu).2
  have hvb := (corner_iff _ _).mp (Finset.mem_inter.mp hv).2
  exact ⟨u,v,hne,(bridge_vertices_inter L R hdisj a b ha hb hcross).trans hset,
    ⟨hl.1,hl.2,⟨a,Finset.mem_inter.mpr ⟨hua,hva⟩,ha⟩⟩,
    ⟨hl.1,hl.2,⟨b,Finset.mem_inter.mpr ⟨hub,hvb⟩,hb⟩⟩⟩

/-- An edge in the original union can only connect vertices in a single
side. There is no hidden cross-edge bypassing the two physical ports. -/
theorem bridge_original_edge_cover (H L R : Finset Cell) (hunion : L∪R=H) (u v : Vertex) :
    IsEdge H u v ↔ IsEdge L u v ∨ IsEdge R u v := by
  rw [←hunion]
  constructor
  · rintro ⟨h1,h2,c,hc,hunion'⟩
    rcases Finset.mem_union.mp hunion' with hl|hr
    · exact Or.inl ⟨h1,h2,⟨c,hc,hl⟩⟩
    · exact Or.inr ⟨h1,h2,⟨c,hc,hr⟩⟩
  · rintro (⟨h1,h2,c,hc,hl⟩|⟨h1,h2,c,hc,hr⟩)
    · exact ⟨h1,h2,⟨c,hc,Finset.mem_union.mpr (Or.inl hl)⟩⟩
    · exact ⟨h1,h2,⟨c,hc,Finset.mem_union.mpr (Or.inr hr)⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortNeighborsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- At each corner of an original cell exactly two of the three lattice
neighbors belong to that single hexagon. -/
theorem singleton_corner_neighbors (c : Cell) (u : Vertex) (hu : c∈cellsOf u) :
    ∃ v w : Vertex,v≠w ∧ (∀ z,IsEdge {c} u z ↔ z=v∨z=w) := by
  rcases u with ⟨a,b,t⟩
  cases t
  · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · refine ⟨(a,b,true),(a+1,b,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,true),(a,b+1,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b+1,true),(a+1,b,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
  · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · refine ⟨(a,b-1,false),(a-1,b,false),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,false),(a,b-1,false),by simp <;> omega,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,false),(a-1,b,false),by simp <;> omega,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega

/-- The actual incidence of a shared corner on one side derives
exclusively from its original distinguished bridge cell. -/
theorem bridge_shared_vertex_edge_iff (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (hu : u∈verts R) :
    IsEdge L u v ↔ IsEdge {a} u v := by
  constructor
  · rintro ⟨h1,h2,c,hc,hcl⟩
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
    have hne : c≠d := fun e=>Finset.disjoint_left.mp hdisj hcl (e.symm ▸ hd)
    have h := (hcross c hcl d hd (sector_cells_adj (Finset.mem_inter.mp hc).1 hdu hne)).1
    exact ⟨h1,h2,⟨c,hc,Finset.mem_singleton.mpr h⟩⟩
  · rintro ⟨h1,h2,c,hc,hcl⟩
    exact ⟨h1,h2,⟨c,hc,(Finset.mem_singleton.mp hcl).symm ▸ ha⟩⟩

/-- At each shared physical port there is exactly one internal edge
coupling to the region after the common edge is removed. -/
theorem bridge_port_unique_internal_neighbor (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (hu : u∈verts R)
    (he : IsEdge L u v) (hports : verts L∩verts R={u,v}) :
    ∃ w : Vertex,w∈verts L ∧ w∉verts R ∧
      (∀ z,IsEdge L u z ↔ z=v∨z=w) := by
  have H := bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u v hu
  have he' := H.mp he
  obtain ⟨x,y,hne,hN⟩ := singleton_corner_neighbors a u
    ((edge_singleton_lace_iff a u v).mp he').2.1
  have hh := (hN v).mp he'
  have H' : ∃ w : Vertex,w≠v ∧ ∀ z,IsEdge {a} u z↔z=v∨z=w := by
    rcases hh with rfl|rfl
    · exact ⟨y,hne.symm,hN⟩
    · exact ⟨x,hne,fun z=>by rw [hN z,or_comm]⟩
  obtain ⟨w,hw,hW⟩ := H'
  have hew : IsEdge L u w := (bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u w hu).mpr
    ((hW w).mpr (Or.inr rfl))
  have hwL : w∈verts L := by
    obtain ⟨c,hc,hcl⟩ := hew.2.2
    exact (vert_iff _ _).mpr ⟨c,hcl,(Finset.mem_inter.mp hc).2⟩
  have hwR : w∉verts R := by
    intro h
    have hm : w∈verts L∩verts R := Finset.mem_inter.mpr ⟨hwL,h⟩
    rw [hports,Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim (fun h=>hew.1 h.symm) hw
  exact ⟨w,hwL,hwR,fun z=>(bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u z hu).trans (hW z)⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortAwayCoreV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- A shared vertex cannot be a complete elementary triangle in either
side, because it is incident to a cell of the other side. -/
theorem shared_not_side_triple (L R : Finset Cell) (hdisj : Disjoint L R)
    (u : Vertex) (hu : u∈verts R) :
    ¬cellsOf u⊆L := by
  obtain ⟨c,hc,hcu⟩ := (vert_iff R u).mp hu
  exact fun h=>Finset.disjoint_left.mp hdisj (h hcu) hc

/-- If a port shared across two disjoint physical regions neighbored an
interior center of one side, then all three cells of the port would be in
the original union. -/
theorem shared_neighbor_of_triple_is_original_triple (H L R : Finset Cell)
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (o u : Vertex) (ho : cellsOf o⊆L) (hu : u∈verts R) (he : IsEdge L o u) :
    cellsOf u⊆H := by
  classical
  obtain ⟨c,hc,hcu⟩ := (vert_iff R u).mp hu
  let M := cellsOf o∩cellsOf u
  have hcM : c∉M := fun h=>Finset.disjoint_left.mp hdisj (ho ((Finset.mem_inter.mp h).1)) hc
  have hcard : (insert c M).card=3 := by
    rw [Finset.card_insert_of_notMem hcM]
    change M.card+1=3
    rw [show M.card=2 from he.2.1]
  have hsub : insert c M⊆cellsOf u := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hcu
    · exact (Finset.mem_inter.mp hw).2
  have heq : insert c M=cellsOf u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard,cells_card])
  rw [←heq,←hunion]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact Finset.mem_union.mpr (Or.inr hc)
  · exact Finset.mem_union.mpr (Or.inl (ho (Finset.mem_inter.mp hz).1))

/-- The actual bridge port is neither a center nor a spoke terminal of
either one-interior body when the two original interior triples are
both strictly on their own sides. -/
theorem shared_port_away_from_left_core {H L R : Finset Cell} {a b : ℤ} {s : Bool}
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (p : SectorPartition (coreCells a b s) L)
    (ho : cellsOf (a,b,s)⊆L) (o' : Vertex) (ho' : cellsOf o'⊆R)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s)∨w=o')
    (u : Vertex) (huL : u∈verts L) (huR : u∈verts R) :
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k := by
  have hnotleft := shared_not_side_triple L R hdisj u huR
  have hnotright := shared_not_side_triple R L hdisj.symm u huL
  have hn1 : u≠(a,b,s) := fun h=>hnotleft (h.symm ▸ ho)
  have hn2 : u≠o' := fun h=>hnotright (h.symm ▸ ho')
  refine ⟨hn1,?_⟩
  intro k hk
  have he : IsEdge L (a,b,s) u := (actual_center_neighbors p _).mpr ⟨k,hk⟩
  exact (huniq u (shared_neighbor_of_triple_is_original_triple H L R hunion hdisj _ u ho huR he)).elim hn1 hn2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeGlobalEquivV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def bridgeInterior (R : Finset Cell) (u v : Vertex) :=
  {z : verts R // z.val≠u ∧ z.val≠v}

noncomputable instance bridgeInterior_fintype (R : Finset Cell) (u v : Vertex) :
    Fintype (bridgeInterior R u v) := by
  classical
  unfold bridgeInterior
  infer_instance

instance bridgeInterior_decEq (R : Finset Cell) (u v : Vertex) :
    DecidableEq (bridgeInterior R u v) := by
  unfold bridgeInterior
  infer_instance

lemma bridge_verts_cover (H L R : Finset Cell) (hunion : L∪R=H) (z : Vertex) :
    z∈verts H ↔ z∈verts L∨z∈verts R := by
  constructor
  · intro hz
    obtain ⟨c,hc,hcz⟩ := (vert_iff H z).mp hz
    rw [←hunion,Finset.mem_union] at hc
    exact hc.imp (fun h=>(vert_iff L z).mpr ⟨c,h,hcz⟩) (fun h=>(vert_iff R z).mpr ⟨c,h,hcz⟩)
  · rintro (hz|hz)
    · obtain ⟨c,hc,hcz⟩ := (vert_iff L z).mp hz
      exact (vert_iff H z).mpr ⟨c,hunion ▸ Finset.mem_union.mpr (Or.inl hc),hcz⟩
    · obtain ⟨c,hc,hcz⟩ := (vert_iff R z).mp hz
      exact (vert_iff H z).mpr ⟨c,hunion ▸ Finset.mem_union.mpr (Or.inr hc),hcz⟩

lemma bridgeInternal_not_left {L R : Finset Cell} {u v : Vertex}
    (hports : verts L∩verts R={u,v}) (z : bridgeInterior R u v) : z.val.val∉verts L := by
  intro h
  have hh : z.val.val∈verts L∩verts R := Finset.mem_inter.mpr ⟨h,z.val.property⟩
  rw [hports,Finset.mem_insert,Finset.mem_singleton] at hh
  exact hh.elim z.property.1 z.property.2

noncomputable def bridgeGlobalVertex (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) : (verts L ⊕ bridgeInterior R u v) → verts H :=
  fun i=>match i with
  | .inl z=>⟨z.val,(bridge_verts_cover H L R hunion _).mpr (Or.inl z.property)⟩
  | .inr z=>⟨z.val.val,(bridge_verts_cover H L R hunion _).mpr (Or.inr z.val.property)⟩

lemma bridgeGlobalVertex_bijective (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) :
    Function.Bijective (bridgeGlobalVertex H L R hunion u v) := by
  classical
  constructor
  · intro x y he
    have hh := congrArg Subtype.val he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext hh)
    · exact False.elim (bridgeInternal_not_left hports y (hh ▸ x.property))
    · exact False.elim (bridgeInternal_not_left hports x (hh.symm ▸ y.property))
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext hh))
  · intro z
    by_cases hz : z.val∈verts L
    · exact ⟨.inl ⟨z.val,hz⟩,Subtype.ext rfl⟩
    · have hR := ((bridge_verts_cover H L R hunion _).mp z.property).resolve_left hz
      have hn (w : Vertex) (hw : w∈({u,v}:Finset Vertex)) : z.val≠w := by
        intro h
        have hmem : w∈verts L := (Finset.mem_inter.mp (hports.symm ▸ hw)).1
        exact hz (h.symm ▸ hmem)
      exact ⟨.inr ⟨⟨z.val,hR⟩,hn u (by simp),hn v (by simp)⟩,Subtype.ext rfl⟩

noncomputable def bridgeGlobalEquiv (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) :
    (verts L ⊕ bridgeInterior R u v) ≃ verts H :=
  Equiv.ofBijective _ (bridgeGlobalVertex_bijective H L R hunion u v hports)

lemma edge_vertices_mem {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u∈verts H ∧ v∈verts H := by
  obtain ⟨_,_,c,hc,hh⟩ := h
  exact ⟨(vert_iff _ _).mpr ⟨c,hh,(Finset.mem_inter.mp hc).1⟩,
    (vert_iff _ _).mpr ⟨c,hh,(Finset.mem_inter.mp hc).2⟩⟩

/-- Edges wholly on the left side are exactly its original physical
edges; an edge from the other side would have both port endpoints. -/
theorem bridge_left_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) (he : IsEdge L u v)
    (a b : Vertex) (ha : a∈verts L) (hb : b∈verts L) :
    IsEdge H a b ↔ IsEdge L a b := by
  classical
  rw [bridge_original_edge_cover H L R hunion a b]
  constructor
  · rintro (h|h)
    · exact h
    · obtain ⟨ha',hb'⟩ := edge_vertices_mem h
      have hA := Finset.mem_inter.mpr ⟨ha,ha'⟩
      have hB := Finset.mem_inter.mpr ⟨hb,hb'⟩
      rw [hports,Finset.mem_insert,Finset.mem_singleton] at hA hB
      rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
      · exact False.elim (h.1 rfl)
      · exact he
      · exact physical_edge_symm he
      · exact False.elim (h.1 rfl)
  · exact Or.inl

theorem bridge_right_internal_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v})
    (a b : bridgeInterior R u v) :
    IsEdge H a.val.val b.val.val ↔ IsEdge R a.val.val b.val.val := by
  rw [bridge_original_edge_cover H L R hunion]
  constructor
  · rintro (h|h)
    · exact False.elim (bridgeInternal_not_left hports a (edge_vertices_mem h).1)
    · exact h
  · exact Or.inr

theorem bridge_cross_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v})
    (a : verts L) (b : bridgeInterior R u v) :
    IsEdge H a.val b.val.val ↔ IsEdge R a.val b.val.val := by
  rw [bridge_original_edge_cover H L R hunion]
  constructor
  · rintro (h|h)
    · exact False.elim (bridgeInternal_not_left hports b (edge_vertices_mem h).2)
    · exact h
  · exact Or.inr

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
def bridgePortVertex (u v : Vertex) : Fin 2 → Vertex := ![u,v]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeActualNeighborsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Actual distinct-colour internal neighbor certificate at the two
shared ports of the original bridge component. -/
theorem bridge_two_port_neighbor_data (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (huR : u∈verts R) (hvR : v∈verts R)
    (he : IsEdge L u v) (hports : verts L∩verts R={u,v}) :
    ∃ e : Fin 2 → bridgeInterior L u v,
      (∀ j z,IsEdge L z.val.val (bridgePortVertex u v j) ↔ z=e j) ∧
      (e 0).val.val.2.2≠(e 1).val.val.2.2 := by
  classical
  obtain ⟨x,hxL,hxR,hx⟩ := bridge_port_unique_internal_neighbor L R hdisj a b ha hcross
    u v huR he hports
  obtain ⟨y,hyL,hyR,hy⟩ := bridge_port_unique_internal_neighbor L R hdisj a b ha hcross
    v u hvR (physical_edge_symm he) (by rw [hports];ext z;simp [or_comm])
  have ex : IsEdge L u x := (hx x).mpr (Or.inr rfl)
  have ey : IsEdge L v y := (hy y).mpr (Or.inr rfl)
  let x' : bridgeInterior L u v := ⟨⟨x,hxL⟩,
    fun h=>ex.1 h.symm,fun h=>hxR (by change x=v at h;rw [h];exact hvR)⟩
  let y' : bridgeInterior L u v := ⟨⟨y,hyL⟩,
    fun h=>hyR (by change y=u at h;rw [h];exact huR),fun h=>ey.1 h.symm⟩
  let e : Fin 2 → bridgeInterior L u v := ![x',y']
  have h0 (z : bridgeInterior L u v) : IsEdge L z.val.val u ↔ z=x' := by
    constructor
    · intro h
      rcases (hx z.val.val).mp (physical_edge_symm h) with h|h
      · exact False.elim (z.property.2 h)
      · exact Subtype.ext (Subtype.ext h)
    · rintro rfl; exact physical_edge_symm ex
  have h1 (z : bridgeInterior L u v) : IsEdge L z.val.val v ↔ z=y' := by
    constructor
    · intro h
      rcases (hy z.val.val).mp (physical_edge_symm h) with h|h
      · exact False.elim (z.property.1 h)
      · exact Subtype.ext (Subtype.ext h)
    · rintro rfl; exact physical_edge_symm ey
  refine ⟨e,?_,?_⟩
  · intro j z
    fin_cases j
    · exact h0 z
    · exact h1 z
  · change x.2.2≠y.2.2
    have hu := physical_edge_opposite ex
    have hv := physical_edge_opposite ey
    have huv := physical_edge_opposite he
    cases Hx : x.2.2 <;> cases Hy : y.2.2 <;> cases Hu : u.2.2 <;> cases Hv : v.2.2 <;> simp_all

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end ClusterBaseD
