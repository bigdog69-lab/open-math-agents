import BaseCPart5

namespace ClusterBaseC

section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.Zz001
theorem selectedTripleRetainedCoupling_product {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex→ℝ) (t : ℝ)
    (X : Matrix (Zz257 p i) (Zz257 p i) ℂ) :
    Zz312 p i θ t*X*Zz311 p i θ t =
      Matrix.fromBlocks (rootAny_tripleC p i θ t*X*rootAny_tripleB p i θ t)
        (0 : Matrix (Fin 2) (Zz012 i) ℂ)
        (0 : Matrix (Zz012 i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : Zz257 p i) :
      (Zz312 p i θ t*X) (.inl j) k=(rootAny_tripleC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : Zz012 i) (k : Zz257 p i) :
      (Zz312 p i θ t*X) (.inr j) k=0 := by
    rw [Matrix.mul_apply]
    change (∑ u, (0:ℂ)*X u k)=0
    simp
  ext j k
  rcases j with j|j <;> rcases k with k|k
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₁₁,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hC]
    rfl
  · simp [Matrix.mul_apply,Zz311]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,Zz311]
theorem Zz318 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (triplePhysicalPort a b j)) (t : ℝ) :
    let U := tripleGlobalSet a b
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t).det =
      (Zz205 p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (Zz313 a b i) t+
        Matrix.fromBlocks (Zz209 p i θ W r t)
          (0 : Matrix (Fin 2) (Zz012 i) ℂ)
          (0 : Matrix (Zz012 i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := tripleGlobalSet a b
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t
  change M.det=_
  have hM : M.submatrix (Zz305 p i) (Zz305 p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (Zz307 p i) t := by
    unfold M
    rw [Zz105,Zz105]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,Zz306,
      (Zz305 p i).injective.eq_iff]
  have hD : IsUnit (Zz205 p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (Zz206 p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (Zz305 p i),hM,
    selectedTripleWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedTripleRetainedCoupling_product]
  have hs : - (rootAny_tripleC p i θ t*(Zz205 p i θ W r t)⁻¹*
      rootAny_tripleB p i θ t)=Zz209 p i θ W r t := by
    rw [Zz210]
    simp [Matrix.neg_mul]
  congr 2
  rw [sub_eq_add_neg]
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [Matrix.sub_apply,Matrix.add_apply,←hs,Matrix.neg_apply]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001
lemma Zz188 (z : ℂ) :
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
theorem skew_physical_matrix_phase_fields {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j)) :
    ∃ θ : ι→ι→ℝ, (∀ i j,θ j i= -θ i j) ∧
      ∀ i j,i≠j→M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(θ i j:ℂ)) := by
  classical
  let α : ι→ι→ℝ := fun i j=>Classical.choose (Zz188 (M i j))
  have hα (i j : ι) : M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(α i j:ℂ)) :=
    Classical.choose_spec (Zz188 (M i j))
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
end Astra2.Zz001
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix
open scoped Matrix
noncomputable def Zz177 {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j=>if i=j then M i j else Complex.I*(‖M i j‖:ℂ)
noncomputable def Zz095 {ι κ : Type*}
    (B : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j=>Complex.I*(‖B i j‖:ℂ)
theorem Zz180 {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (e : ι≃κ) (M : Matrix κ κ ℂ) :
    Zz177 (M.submatrix e e)=(Zz177 M).submatrix e e := by
  ext i j
  simp [Zz177,Matrix.submatrix_apply,e.injective.eq_iff]
theorem Zz179 {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    Zz177 (Matrix.fromBlocks A B C D)=
      Matrix.fromBlocks (Zz177 A) (Zz095 B)
        (Zz095 C) (Zz177 D) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Zz177,Zz095]
theorem Zz178 {ι : Type*} [DecidableEq ι] (d : ι→ℂ) :
    Zz177 (Matrix.diagonal d)=Matrix.diagonal d := by
  ext i j
  by_cases h : i=j <;> simp [Zz177,Matrix.diagonal_apply,h]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
theorem Zz186 {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Finset Cell) (f : ι→Vertex) (hf : Function.Injective f)
    (M : Matrix ι ι ℂ) (hdiag : ∀ i,1≤(M i i).re ∧ (M i i).im=0)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j))
    (hzero : ∀ i j,i≠j→¬IsEdge H (f i) (f j)→M i j=0)
    (t : ℝ) (ht : 0<t) :
    ∃ θ W r, (∀ u v,θ v u= -θ u v) ∧ (∀ u v,W v u=W u v) ∧
      (∀ u v,0≤W u v) ∧ (∀ u,1≤r u) ∧
      loadedShift H θ W r f t=M ∧
      loadedShift H (fun _ _=>0) W r f t=Zz177 M := by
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
  · rw [Zz105]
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
  · rw [Zz105]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,Zz177,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,Zz177,if_neg h,if_pos he]
        rw [hw,phaseZ_zero,mul_one]
      · simp [WeightedDet.weightedPhaseMatrix,Zz177,h,he,hzero i j h he]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
theorem selected_triple_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈tripleGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (triplePhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (triplePhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕Zz012 i) (Fin 2⊕Zz012 i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (Zz313 a b i j) (Zz313 a b i k) → M j k=0) :
    ((Zz205 p i θ W r t).det*
      (M+Matrix.fromBlocks (Zz209 p i θ W r t)
        (0 : Matrix (Fin 2) (Zz012 i) ℂ)
        (0 : Matrix (Zz012 i) (Fin 2) ℂ) 0).det).re ≤
    ((Zz205 p i (fun _ _=>0) W' r' t).det*
      (Zz177 M+Matrix.fromBlocks
        (Zz209 p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (Zz012 i) ℂ)
        (0 : Matrix (Zz012 i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := Zz313 a b i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : Zz257 p i⊕(Fin 2⊕Zz012 i))=Sum.inr k := by
      apply (Zz305 p i).injective
      apply Subtype.ext
      simpa only [Zz306,Zz307,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    Zz186 (p.part i) f hf M hdiag hskew hzero t ht
  let U := tripleGlobalSet a b
  let F := replaceSafePair U θ φ
  let A := replaceSafePair U W X
  let A' := replaceSafePair U W' X
  let R := replaceSafeDiagonal U r ρ
  let R' := replaceSafeDiagonal U r' ρ
  have hF := Zz194 U θ φ hθ hφ
  have hA := replaceSafePair_symm U W X hW hX
  have hA' := replaceSafePair_symm U W' X hW' hX
  have hAn := Zz195 U W X hn hnX
  have hAle := replaceSafePair_mono U W W' X X hwle (fun _ _=>le_rfl)
  have hR := Zz192 U r ρ hr hρ
  have hRle := Zz193 U r r' ρ ρ hrle (fun _=>le_rfl)
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hR' (u : Vertex) : 1 ≤ R' u := (hR u).trans (hRle u)
  have H := hg F hF A A' hA hA' hAn hAle R R' hR hRle
    (Zz196 U hsafe W X r ρ hp)
    (Zz196 U hsafe W' X r' ρ hp') t ht
  have hpos (ϕ : Vertex → Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (B : Vertex → Vertex→ℝ) (hB : ∀ u v,B v u=B u v)
      (P : Vertex→ℝ) (hP : ∀ u,1 ≤ P u) :
      0<(loadedShift (p.part i) ϕ B P (Subtype.val : verts (p.part i) → Vertex) t).det :=
    Zz387 (loadedAdj (p.part i) ϕ B Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts (p.part i)=>z.val.2.2) false
      (loadedAdj_hermitian (p.part i) ϕ hϕ B hB Subtype.val)
      (loadedAdj_same_color (p.part i) ϕ B Subtype.val) t
  rw [Zz057 _ (hpos F hF A hA R hR).le,
    Zz057 _ (hpos (fun _ _=>0) (by simp) A' hA' R' hR').le] at H
  have hL := Zz318 p i θ φ W X hθ hW r ρ hr hport t
  have hQ := Zz318 p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (Zz313 a b i) t=
      Zz177 M := hM'
  change loadedShift (p.part i) φ X ρ (Zz313 a b i) t=M at hM
  rw [hM] at hL
  rw [hM0,hθ0] at hQ
  change (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W X)
    (replaceSafeDiagonal U r ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re ≤
    (loadedShift (p.part i) (fun _ _=>0) (replaceSafePair U W' X)
      (replaceSafeDiagonal U r' ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re at H
  rw [hL,hQ] at H
  exact H
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem Zz327 {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈tripleGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (triplePhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (triplePhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Zz012 i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (Zz313 a b i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (Zz313 a b i ((Equiv.sumCongr (Equiv.refl _) e).symm k)) → M j k=0) :
    ((Zz205 p i θ W r t).det*
      (M+Matrix.fromBlocks (Zz209 p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((Zz205 p i (fun _ _=>0) W' r' t).det*
      (Zz177 M+Matrix.fromBlocks
        (Zz209 p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕Zz012 i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕Zz012 i) := hdiag (E j)
  have hs (j k : Fin 2⊕Zz012 i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕Zz012 i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (Zz313 a b i j)
        (Zz313 a b i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (Zz313 a b i (E.symm (E j)))
          (Zz313 a b i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_triple_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Zz012 i) ℂ)
          (0 : Matrix (Zz012 i) (Fin 2) ℂ) 0 := by
    ext j k
    rcases j with j|j <;> rcases k with k|k <;> simp [E,Matrix.submatrix_apply]
  have hadd (A B : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ) :
      A.submatrix E E+B.submatrix E E=(A+B).submatrix E E := rfl
  rw [Zz180,←hblock,←hblock,hadd,hadd,
      Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] at H
  exact H
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.Zz003
def Zz315 (i : Fin 5) (hi : i=0∨i=2) :
    Zz012 i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨if i=0 then 0 else 2,by rcases hi with rfl|rfl <;> decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    change (if i=0 then 0 else 2)=k
    rcases hi with rfl|rfl <;> fin_cases k <;> simp_all
  right_inv := by intro k;cases k;rfl
lemma Zz316 (i : Fin 5) (hi : i=0∨i=2) (j : Fin 2) :
    ((Zz315 i hi).symm ()).val = Zz359 (tripleEnds i j) := by
  rcases hi with rfl|rfl <;> fin_cases j <;> rfl
def Zz308 (i : Fin 5) (hi : i=3∨i=4) :
    Zz012 i ≃ Fin 2 where
  toFun := fun k=>if k.val=Zz359 (tripleEnds i 0) then 0 else 1
  invFun := fun k=>⟨Zz359 (tripleEnds i k),by
    rcases hi with rfl|rfl <;> fin_cases k <;> decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    change Zz359
      (tripleEnds i (if k=Zz359 (tripleEnds i 0) then 0 else 1))=k
    rcases hi with rfl|rfl <;> fin_cases k <;> simp_all [Zz359,tripleEnds]
  right_inv := by
    intro k
    rcases hi with rfl|rfl <;> fin_cases k <;> rfl
def Zz310 : Zz012 1 ≃ Fin 3 where
  toFun := Subtype.val
  invFun := fun k=>⟨k,by fin_cases k <;> decide⟩
  left_inv := by intro k;rfl
  right_inv := by intro k;rfl
lemma triple_port_center_root_mem (a b : ℤ) (i : Fin 5) (j : Fin 2) :
    tripleRoot a b i∈cellsOf (triplePhysicalCenter a b (Zz359 (tripleEnds i j))) := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleRoot,triplePhysicalCenter,Zz359,tripleEnds,cellsOf,Prod.mk.injEq] <;> omega
lemma Zz378 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (j : Fin 2) :
    IsEdge (p.part i) (triplePhysicalPort a b (tripleEnds i j))
      (triplePhysicalCenter a b (Zz359 (tripleEnds i j))) := by
  have hl := lace_symm ((Zz360 a b (tripleEnds i j) _).mpr rfl)
  have hc : tripleRoot a b i∈cellsOf (triplePhysicalPort a b (tripleEnds i j)) :=
    (triplePort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hc,triple_port_center_root_mem a b i j⟩,p.root_mem i⟩⟩
lemma Zz377 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (j k : Zz012 i)
    (hl : lace (triplePhysicalCenter a b j.val) (triplePhysicalCenter a b k.val)) :
    IsEdge (p.part i) (triplePhysicalCenter a b j.val) (triplePhysicalCenter a b k.val) := by
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr
    ⟨(Zz348 a b i j.val).mpr j.property,(Zz348 a b i k.val).mpr k.property⟩,
    p.root_mem i⟩⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz002 Astra2.Zz004
open scoped Matrix ComplexOrder
noncomputable def Zz150 (a b d φ : ℝ) :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (spokePortD d) (spokeCol a b φ) (spokeRow a b φ) 1
theorem pairStarRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (a b d φ : ℝ) :
    (Zz150 a b d φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
        (0 : Matrix Unit (Fin 2) ℂ) 0).det =
      (1+S+spokeCorrection a b d φ).det := by
  rw [Zz150,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  calc
    spokePortD d+S-spokeCol a b φ*spokeRow a b φ =
      (spokePortD d-spokeCol a b φ*spokeRow a b φ)+S := by abel
    _ = _ := by rw [Zz333]; abel
theorem Zz151 (a b d φ : ℝ) (ha : 0≤a) (hb : 0≤b) :
    Zz177 (Zz150 a b d φ) =
      Zz150 a b d 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : Zz177 (1:Matrix Unit Unit ℂ)=1 := by
    ext i j
    cases i
    cases j
    simp [Zz177]
  have hB : Zz095 (spokeCol a b φ)=spokeCol a b 0 := by
    ext i j
    fin_cases i <;>
      simp [Zz095,spokeCol,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  have hC : Zz095 (spokeRow a b φ)=spokeRow a b 0 := by
    ext i j
    fin_cases j <;>
      simp [Zz095,spokeRow,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  simp only [Zz150,Zz179,
    spokePortD,Zz178,hB,hC,hD]
theorem Zz152 (a b d φ : ℝ) (hd : 0≤d) :
    (∀ i,1≤(Zz150 a b d φ i i).re ∧
        (Zz150 a b d φ i i).im=0) ∧
    (∀ i j,i≠j→Zz150 a b d φ j i =
        -star (Zz150 a b d φ i j)) ∧
    (∀ i j : Fin 2,i≠j→Zz150 a b d φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [Zz150,spokePortD,Matrix.diagonal_apply, hd]
    · cases j
      simp [Zz150,Matrix.one_apply]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;>
        simp_all [Zz150,spokePortD,Matrix.diagonal_apply]
    · fin_cases i <;>
        simp [Zz150,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · fin_cases j <;>
        simp [Zz150,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · cases i
      cases j
      exact (h rfl).elim
  · intro i j h
    simp [Zz150,spokePortD,Matrix.diagonal_apply,h]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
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
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Matrix
open scoped Matrix ComplexOrder
open Astra2.Zz004 Astra2.Zz001
noncomputable def pairChainPhaseB (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase φ,Complex.I*(x:ℂ)]
noncomputable def pairChainPhaseC (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase (-φ),Complex.I*(x:ℂ)]
noncomputable def Zz133 (q x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ)
theorem Zz134 (q x φ : ℝ) :
    Zz133 q x φ =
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
  have he : Zz133 q x φ=Q*pairChainOutside q x*Qᴴ := by
    simp only [Zz133,pairChainOutside,hb,hc,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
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
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+Zz133 q x φ=
        T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+Zz133 q x 0=
        !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]+
          (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := Zz191 _ (hdiag 0)
  have h11 := Zz191 _ (hdiag 1)
  have h10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hskew
  obtain ⟨φ,hφ⟩ := cross_phase_exists (T 0 1)
  by_cases hz : c=0
  · have hzero : T 0 1=0 := norm_eq_zero.mp hz
    refine ⟨1,0,(T 0 0).re+ε,(T 1 1).re+ε,0,by norm_num,le_rfl,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 hε.le,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 1)).1 hε.le,?_,?_⟩
    all_goals
      rw [Zz134]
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
      rw [Zz134,hA,hB]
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Filter
open scoped Matrix ComplexOrder Topology
theorem Zz071 (A A' : Matrix (Fin 2) (Fin 2) ℂ)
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
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz004
open scoped Matrix ComplexOrder
noncomputable def Zz146 (q x a b φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal ![(1:ℂ)+a,1+b])
    (pairChainPhaseB x φ) (pairChainPhaseC x φ) (centerPairMatrix q)
theorem pairPathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x a b φ : ℝ) :
    (Zz146 q x a b φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det =
      ((1+q^2:ℝ):ℂ) *
        (1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+Zz133 q x φ).det := by
  have hd : IsUnit (centerPairMatrix q).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Zz146,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det]
  have hD : Matrix.diagonal ![(1:ℂ)+a,1+b] =
      (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply]
  rw [hD]
  unfold Zz133
  rw [show (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+S-
      pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ=
      1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+
      -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ) by abel]
theorem Zz147 (q x a b φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    Zz177 (Zz146 q x a b φ) =
      Zz146 q x a b 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : Zz177 (centerPairMatrix q)=centerPairMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Zz177,centerPairMatrix,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hq]
  have hB : Zz095 (pairChainPhaseB x φ)=pairChainPhaseB x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Zz095,pairChainPhaseB,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  have hC : Zz095 (pairChainPhaseC x φ)=pairChainPhaseC x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Zz095,pairChainPhaseC,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  simp only [Zz146,Zz179,
    Zz178,hB,hC,hD]
theorem Zz148 (q x a b φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ i,1 ≤ (Zz146 q x a b φ i i).re ∧
        (Zz146 q x a b φ i i).im=0) ∧
    (∀ i j,i≠j→Zz146 q x a b φ j i =
        -star (Zz146 q x a b φ i j)) ∧
    (∀ i j : Fin 2,i≠j→Zz146 q x a b φ (.inl i) (.inl j)=0) ∧
    (∀ i j : Fin 2,i≠j→
        Zz146 q x a b φ (.inl i) (.inr j)=0 ∧
        Zz146 q x a b φ (.inr j) (.inl i)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [Zz146,Matrix.diagonal_apply,ha,hb]
    · fin_cases j <;> simp [Zz146,centerPairMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [Zz146,centerPairMatrix,pairChainPhaseB,pairChainPhaseC,
        Matrix.diagonal_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  constructor
  · intro i j h
    simp [Zz146,Matrix.diagonal_apply,h]
  · intro i j h
    simp [Zz146,pairChainPhaseB,pairChainPhaseC,Matrix.diagonal_apply,h,Ne.symm h]
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Matrix
open scoped Matrix ComplexOrder
theorem Zz029 (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x a b φ : ℝ,0<q→0 ≤ x→0 ≤ a→0 ≤ b→
      D*(Zz146 q x a b φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re ≤
      D'*(Zz146 q x a b 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1) :
    D*(1+S+T).det.re ≤ D'*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply Zz071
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz003
open Matrix Astra2.Zz004
open scoped Matrix ComplexOrder
noncomputable def tripleChainB (x y φ : ℝ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![Complex.I*(x:ℂ)*phase φ,0,0;0,0,Complex.I*(y:ℂ)]
noncomputable def tripleChainC (x y φ : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![Complex.I*(x:ℂ)*phase (-φ),0;0,0;0,Complex.I*(y:ℂ)]
noncomputable def tripleChainOutside (q x y φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(tripleChainB x y φ*(centerTripleMatrix q)⁻¹*tripleChainC x y φ)
noncomputable def chainDiag (q : ℝ) : ℝ := (1+q^2)/(1+2*q^2)
noncomputable def chainCross (q : ℝ) : ℝ := q^2/(1+2*q^2)
theorem Zz349 (q x y φ : ℝ) :
    tripleChainOutside q x y φ =
      !![((chainDiag q*x^2:ℝ):ℂ),-((chainCross q*x*y:ℝ):ℂ)*phase φ;
          -((chainCross q*x*y:ℝ):ℂ)*phase (-φ),((chainDiag q*y^2:ℝ):ℂ)] := by
  unfold tripleChainOutside
  rw [centerTriple_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripleChainB,tripleChainC,centerTripleInverse,chainDiag,chainCross,
      Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,Fin.sum_univ_two,Fin.sum_univ_three] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> try ring
  calc
    _=(((x:ℂ)^2*(q:ℂ)^2*(1+(q:ℂ)^2*2)⁻¹)+
        (x:ℂ)^2*(1+(q:ℂ)^2*2)⁻¹)*(phase φ*phase (-φ)) := by ring
    _=_ := by rw [phase_unit,mul_one]
theorem tripleChain_realize_magnitudes (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hdet : c^2 < a*b) :
    ∃ q x y : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      chainDiag q*x^2=a ∧ chainDiag q*y^2=b ∧ chainCross q*x*y=c := by
  let R := Real.sqrt a*Real.sqrt b
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have hR2 : R^2=a*b := by
    unfold R
    rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  have hcR : c<R := by nlinarith only [hdet,hR2,hc,hR]
  let r := c/R
  have hr0 : 0 ≤ r := div_nonneg hc hR.le
  have hr1 : r<1 := (div_lt_one hR).mpr hcR
  let q := Real.sqrt (r/(1-r))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2=r/(1-r) := Real.sq_sqrt (div_nonneg hr0 (by linarith))
  have hqr : q^2=r*(1+q^2) := by
    rw [hq2]
    field_simp [show 1-r ≠ 0 by linarith] <;> ring
  have hd : 0 < chainDiag q := by unfold chainDiag;positivity
  have hk : chainCross q=r*chainDiag q := by
    unfold chainCross chainDiag
    calc
      _=r*(1+q^2)/(1+2*q^2) := congrArg (fun z : ℝ=>z/(1+2*q^2)) hqr
      _=_ := by ring
  let x := Real.sqrt (a/chainDiag q)
  let y := Real.sqrt (b/chainDiag q)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x^2=a/chainDiag q := Real.sq_sqrt (div_nonneg ha.le hd.le)
  have hy2 : y^2=b/chainDiag q := Real.sq_sqrt (div_nonneg hb.le hd.le)
  have hxa : chainDiag q*x^2=a := by rw [hx2];field_simp [hd.ne'] <;> ring
  have hyb : chainDiag q*y^2=b := by rw [hy2];field_simp [hd.ne'] <;> ring
  have hprod2 : (chainDiag q*x*y)^2=R^2 := by
    calc
      _=(chainDiag q*x^2)*(chainDiag q*y^2) := by ring
      _=_ := by rw [hxa,hyb,hR2]
  have hprod : chainDiag q*x*y=R := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hprod2) with H|H
    · exact H
    · have hpos : 0 ≤ chainDiag q*x*y := by positivity
      linarith
  refine ⟨q,x,y,hq,hx,hy,hxa,hyb,?_⟩
  rw [hk]
  calc
    _=r*(chainDiag q*x*y) := by ring
    _=c := by rw [hprod];unfold r;field_simp [hR.ne']
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Matrix Astra2.Zz004 Astra2.Zz001.Geometry.Zz007
open scoped Matrix ComplexOrder
noncomputable def Zz355 (q x y φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 2) (Fin 2) ℂ)
    (tripleChainB x y φ) (tripleChainC x y φ) (centerTripleMatrix q)
theorem Zz356 (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x y φ : ℝ) :
    (Zz355 q x y φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
        (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det =
      ((1+2*q^2:ℝ):ℂ)*(1+S+tripleChainOutside q x y φ).det := by
  have hd : IsUnit (centerTripleMatrix q).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerTripleMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Zz355,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerTriple_det]
  unfold tripleChainOutside
  rw [sub_eq_add_neg]
theorem triplePathRetained_phaseFree (q x y φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Zz177 (Zz355 q x y φ) =
      Zz355 q x y 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : Zz177 (centerTripleMatrix q)=centerTripleMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Zz177,centerTripleMatrix,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq]
  have hB : Zz095 (tripleChainB x y φ)=tripleChainB x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Zz095,tripleChainB,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hC : Zz095 (tripleChainC x y φ)=tripleChainC x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Zz095,tripleChainC,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hI : Zz177 (1:Matrix (Fin 2) (Fin 2) ℂ)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Zz177,Matrix.one_apply]
  simp only [Zz355,Zz179,hI,hB,hC,hD]
theorem Zz357 (q x y φ : ℝ) :
    (∀ i,1 ≤ (Zz355 q x y φ i i).re ∧
        (Zz355 q x y φ i i).im=0) ∧
    (∀ i j,i≠j → Zz355 q x y φ j i =
        -star (Zz355 q x y φ i j)) ∧
    (∀ i j : Fin 2,i≠j → Zz355 q x y φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [Zz355,Matrix.one_apply]
    · fin_cases j <;> simp [Zz355,centerTripleMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [Zz355,centerTripleMatrix,tripleChainB,tripleChainC,
        Matrix.one_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  · intro i j h
    simp [Zz355,Matrix.one_apply,h]
end Astra2.Zz003
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz003
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem selected_triple_star_physical_support {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (hi : i=0∨i=2)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (Zz315 i hi)
    let f := (Zz313 a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      Zz150 x y d φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (Zz152 x y d φ hd).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · cases k
    apply False.elim
    apply hn
    change IsEdge (p.part i) (triplePhysicalPort a b (tripleEnds i j))
      (triplePhysicalCenter a b (((Zz315 i hi).symm ()).val))
    rw [Zz316 i hi j]
    exact Zz378 p i j
  · cases j
    apply False.elim
    apply hn
    change IsEdge (p.part i) (triplePhysicalCenter a b (((Zz315 i hi).symm ()).val))
      (triplePhysicalPort a b (tripleEnds i k))
    rw [Zz316 i hi k]
    exact physical_edge_symm (Zz378 p i k)
  · cases j;cases k;exact (hjk rfl).elim
theorem selected_triple_cross_physical_support {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (hi : i=3∨i=4)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (Zz308 i hi)
    let f := (Zz313 a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      Zz146 q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (Zz148 q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (Zz378 p i j))
    · exact ((Zz148 q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (physical_edge_symm (Zz378 p i j)))
    · exact ((Zz148 q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i)
      (triplePhysicalCenter a b ((Zz308 i hi).symm j).val)
      (triplePhysicalCenter a b ((Zz308 i hi).symm k).val)
    apply Zz377 p i
    apply (Zz347 a b _ _).mpr
    rcases hi with rfl|rfl <;> fin_cases j <;> fin_cases k <;>
      simp_all [Zz308,Zz359,tripleEnds]
theorem selected_triple_middle_physical_support {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (q x y φ : ℝ) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) Zz310
    let f := (Zz313 a b 1) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part 1) (f j) (f k)→
      Zz355 q x y φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (Zz357 q x y φ).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (Zz378 p 1 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (Zz378 p 1 1))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (physical_edge_symm (Zz378 p 1 0)))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (physical_edge_symm (Zz378 p 1 1)))
  · fin_cases j <;> fin_cases k
    all_goals first
      | exact (hjk rfl).elim
      | rfl
      | apply False.elim
        apply hn
        apply Zz377 p 1
        apply (Zz347 a b _ _).mpr
        decide
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz002 Astra2.Zz004 Astra2.Zz001
open scoped Matrix ComplexOrder
theorem Zz030 (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ a b d φ : ℝ,0 ≤ a→0 ≤ b→0 ≤ d→
      D*(Zz150 a b d φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
          (0 : Matrix Unit (Fin 2) ℂ) 0).det.re ≤
      D'*(Zz150 a b d 0+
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
    Zz383 T (fun i=>hT.diag_nonneg)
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz001 Astra2.Zz002 Astra2.Zz003
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem Zz328 {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (hi : i=0∨i=2) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈tripleGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (triplePhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (triplePhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (Zz205 p i θ W r t).det.re*(1+Zz209 p i θ W r t+T).det.re ≤
      (Zz205 p i (fun _ _=>0) W' r' t).det.re*
        (1+Zz209 p i (fun _ _=>0) W' r' t+alignedSamePort T).det.re := by
  apply Zz030 _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := Zz206 p i θ hθ W hW r hr t
  have hp1 := Zz206 p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := Zz327 p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (Zz315 i hi)
    (Zz150 x y d φ) (Zz152 x y d φ hd).1
    (Zz152 x y d φ hd).2.1
    (selected_triple_star_physical_support p i hi x y d φ hd)
  rw [Zz151 x y d φ hx hy] at H
  have hi0 : (Zz205 p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (Zz205 p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H
theorem Zz326 {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (i : Fin 5) (hi : i=3∨i=4) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈tripleGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (triplePhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (triplePhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0 ≤ T i i)
    (hskew : star (T 1 0)= -T 0 1) :
    (Zz205 p i θ W r t).det.re*(1+Zz209 p i θ W r t+T).det.re ≤
      (Zz205 p i (fun _ _=>0) W' r' t).det.re*
        (1+Zz209 p i (fun _ _=>0) W' r' t+
          (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
            -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply Zz029 _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := Zz206 p i θ hθ W hW r hr t
  have hp1 := Zz206 p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := Zz327 p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (Zz308 i hi)
    (Zz146 q x d e φ) (Zz148 q x d e φ hd he).1
    (Zz148 q x d e φ hd he).2.1
    (selected_triple_cross_physical_support p i hi q x d e φ hd he)
  rw [Zz147 q x d e φ hq.le hx] at H
  have hi0 : (Zz205 p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (Zz205 p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz003
open Matrix Astra2.Zz004 Astra2.Zz001
open scoped Matrix ComplexOrder
noncomputable def alignedNegativePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-(‖T 0 1‖:ℂ);-(‖T 0 1‖:ℂ),T 1 1]
theorem arbitrary_negative_same_load_magnitude
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q x y : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      chainDiag q*x^2=(T 0 0).re+ε ∧
      chainDiag q*y^2=(T 1 1).re+ε ∧
      chainCross q*x*y=‖T 0 1‖ := by
  let a := (T 0 0).re+ε
  let b := (T 1 1).re+ε
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := Zz191 _ (hT.diag_nonneg (i:=0))
  have h11 := Zz191 _ (hT.diag_nonneg (i:=1))
  have h0 : 0 ≤ (T 0 0).re := (RCLike.nonneg_iff.mp (hT.diag_nonneg (i:=0))).1
  have h1 : 0 ≤ (T 1 1).re := (RCLike.nonneg_iff.mp (hT.diag_nonneg (i:=1))).1
  have ha : 0 < a := by unfold a;linarith
  have hb : 0 < b := by unfold b;linarith
  have hdet : c^2 ≤ (T 0 0).re*(T 1 1).re := by
    have H := (RCLike.nonneg_iff.mp hT.det_nonneg).1
    change 0 ≤ T.det.re at H
    rw [psd_two_det_re _ hT] at H
    exact sub_nonneg.mp H
  have hstrict : c^2 < a*b := by
    unfold a b
    nlinarith only [hdet,mul_nonneg h0 hε.le,mul_nonneg h1 hε.le,mul_pos hε hε]
  exact tripleChain_realize_magnitudes a b c ha hb hc hstrict
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Matrix Astra2.Zz004 Astra2.Zz001
open scoped Matrix ComplexOrder
theorem arbitrary_negative_same_load_phase_realization
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q x y φ : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      tripleChainOutside q x y φ=T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      tripleChainOutside q x y 0=alignedNegativePort T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let a := (T 0 0).re+ε
  let b := (T 1 1).re+ε
  let c := ‖T 0 1‖
  have h00 := Zz191 _ (hT.diag_nonneg (i:=0))
  have h11 := Zz191 _ (hT.diag_nonneg (i:=1))
  obtain ⟨q,x,y,hq,hx,hy,hxa,hyb,hxy⟩ :=
    arbitrary_negative_same_load_magnitude T hT ε hε
  obtain ⟨φ,hφ⟩ := same_phase_exists (T 0 1)
  have hφ' : T 0 1= -(c:ℂ)*phase φ := hφ
  have h10 : T 1 0=star (T 0 1) := (hT.isHermitian.apply 1 0).symm
  have h10' : T 1 0= -(c:ℂ)*phase (-φ) := by
    calc
      _=star (T 0 1) := h10
      _=star (-(c:ℂ)*phase φ) := congrArg star hφ'
      _=_ := by rw [star_mul,star_neg,phase_star];simp only [Complex.star_def,Complex.conj_ofReal];ring
  have ha : ((T 0 0).re+ε:ℝ) = a := rfl
  have hb : ((T 1 1).re+ε:ℝ) = b := rfl
  have ha' : (a:ℂ)=T 0 0+(ε:ℂ) := by
    change (((T 0 0).re+ε:ℝ):ℂ)=T 0 0+(ε:ℂ)
    rw [Complex.ofReal_add,←h00]
  have hb' : (b:ℂ)=T 1 1+(ε:ℂ) := by
    change (((T 1 1).re+ε:ℝ):ℂ)=T 1 1+(ε:ℂ)
    rw [Complex.ofReal_add,←h11]
  refine ⟨q,x,y,φ,hq,hx,hy,?_,?_⟩
  · rw [Zz349,hxa,hyb,hxy,ha,hb]
    ext i j
    fin_cases i <;> fin_cases j
    · change (a:ℂ)=T 0 0+(ε:ℂ)*1
      rw [mul_one,ha']
    · change -(c:ℂ)*phase φ=T 0 1+(ε:ℂ)*0
      rw [mul_zero,add_zero,←hφ']
    · change -(c:ℂ)*phase (-φ)=T 1 0+(ε:ℂ)*0
      rw [mul_zero,add_zero,←h10']
    · change (b:ℂ)=T 1 1+(ε:ℂ)*1
      rw [mul_one,hb']
  · rw [Zz349,hxa,hyb,hxy,ha,hb,neg_zero,phase_zero]
    ext i j
    fin_cases i <;> fin_cases j
    · change (a:ℂ)=T 0 0+(ε:ℂ)*1
      rw [mul_one,ha']
    · change -(c:ℂ)*1= -(c:ℂ)+(ε:ℂ)*0
      ring
    · change -(c:ℂ)*1= -(c:ℂ)+(ε:ℂ)*0
      ring
    · change (b:ℂ)=T 1 1+(ε:ℂ)*1
      rw [mul_one,hb']
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
def PositiveSameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=(d.b:ℂ)*phase φ ∧ S 1 0=(d.b:ℂ)*phase (-φ)
lemma positive_phase_exists (z : ℂ) : ∃ φ : ℝ,z=(‖z‖:ℂ)*phase φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (-z)
  rw [norm_neg] at hφ
  exact ⟨φ,by linear_combination -hφ⟩
lemma positive_same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ,PositiveSameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := positive_phase_exists (S 0 1)
  refine ⟨φ,Zz191 _ (hS.diag_nonneg (i:=0)),
    Zz191 _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0=(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _=star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _=star ((‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _=_ := by rw [star_mul,phase_star];simp only [Complex.star_def,Complex.conj_ofReal];ring
lemma positive_same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) (hzero : 0 ≤ S 0 1) :
    PositiveSameShape S (dataOf D S) 0 := by
  have H := Zz191 _ hzero
  rw [←Zz057 _ hzero] at H
  refine ⟨Zz191 _ (hS.diag_nonneg (i:=0)),
    Zz191 _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using H
  · rw [←hS.isHermitian.apply 1 0,H]
    simp [dataOf,phase_zero,Complex.star_def]
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Matrix Astra2.Zz001 Astra2.Zz004
open scoped Matrix ComplexOrder
theorem arbitrary_negative_load_of_schur_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(1+S+tripleChainOutside q x y φ).det.re ≤
      D'*(1+S'+tripleChainOutside q x y 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply Astra2.Zz001.Geometry.Zz007.Zz071
  intro ε hε
  obtain ⟨q,x,y,φ,hq,hx,hy,hreal,hzero⟩ :=
    arbitrary_negative_same_load_phase_realization T hT ε hε
  have H := h q x y φ hq hx hy
  rw [hreal,hzero,←add_assoc,←add_assoc] at H
  exact H
end Astra2.Zz003
end
section
namespace Astra2.Zz003
open Matrix
open scoped Matrix ComplexOrder
theorem arbitrary_negative_load_of_retained_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(Zz355 q x y φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re ≤
      D'*(Zz355 q x y 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_schur_path_comparison D D' S S' _ T hT
  intro q x y φ hq hx hy
  have H := h q x y φ hq hx hy
  rw [Zz356,Zz356] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0 < 1+2*q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+2*q^2)*(1+S+tripleChainOutside q x y φ).det.re) := by ring
    _ ≤ D'*((1+2*q^2)*(1+S'+tripleChainOutside q x y 0).det.re) := H
    _ = _ := by ring
end Astra2.Zz003
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz001 Astra2.Zz002 Astra2.Zz003
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem selected_triple_middle_load_compare {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (tripleRoot a b) H)
    (hg : GoodLoadedBody (p.part 1))
    (hsafe : ∀ u∈tripleGlobalSet a b,awayFromCores (p.part 1) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part 1) W r) (hp' : coreProtected (p.part 1) W' r')
    (hport : ∀ j,unloadedAt W r (triplePhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (triplePhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (Zz205 p 1 θ W r t).det.re*(1+Zz209 p 1 θ W r t+T).det.re ≤
      (Zz205 p 1 (fun _ _=>0) W' r' t).det.re*
        (1+Zz209 p 1 (fun _ _=>0) W' r' t+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_retained_path_comparison _ _ _ _ _ T hT
  intro q x y φ hq hx hy
  have hp0 := Zz206 p 1 θ hθ W hW r hr t
  have hp1 := Zz206 p 1 (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := Zz327 p 1 hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht Zz310
    (Zz355 q x y φ) (Zz357 q x y φ).1
    (Zz357 q x y φ).2.1
    (selected_triple_middle_physical_support p q x y φ)
  rw [triplePathRetained_phaseFree q x y φ hq hx hy] at H
  have hi0 : (Zz205 p 1 θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (Zz205 p 1 (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.Zz003
noncomputable def tripleExtendB {ι : Type*} (i : Fin 5) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 5 ⊕ Fin 3) ℂ := fun u v=>match v with
    | .inl k=>if k=tripleEnds i 0 then B u 0 else if k=tripleEnds i 1 then B u 1 else 0
    | .inr _=>0
noncomputable def tripleExtendC {ι : Type*} (i : Fin 5) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 5 ⊕ Fin 3) ι ℂ := fun u v=>match u with
    | .inl k=>if k=tripleEnds i 0 then C 0 v else if k=tripleEnds i 1 then C 1 v else 0
    | .inr _=>0
def tripleTerminalLift (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ := fun u v=>
      if u=tripleEnds i 0 then
        if v=tripleEnds i 0 then S 0 0 else if v=tripleEnds i 1 then S 0 1 else 0
      else if u=tripleEnds i 1 then
        if v=tripleEnds i 0 then S 1 0 else if v=tripleEnds i 1 then S 1 1 else 0
      else 0
def tripleLiftSector (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (tripleTerminalLift i S) (0 : Matrix (Fin 5) (Fin 3) ℂ)
    (0 : Matrix (Fin 3) (Fin 5) ℂ) (0 : Matrix (Fin 3) (Fin 3) ℂ)
theorem tripleExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 5)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    tripleExtendC i C*P*tripleExtendB i B=tripleLiftSector i (C*P*B) := by
  have hne : tripleEnds i 1 ≠ tripleEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (tripleEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=tripleEnds i 0 <;> by_cases hu1 : u=tripleEnds i 1 <;>
      by_cases hv0 : v=tripleEnds i 0 <;> by_cases hv1 : v=tripleEnds i 1 <;>
      simp [tripleExtendC,tripleExtendB,tripleLiftSector,tripleTerminalLift,Matrix.mul_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [tripleExtendB,Matrix.mul_apply,tripleLiftSector]
  · simp [tripleExtendC,Matrix.mul_apply,tripleLiftSector]
  · simp [tripleExtendC,Matrix.mul_apply,tripleLiftSector]
lemma tripleLiftSector_neg (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleLiftSector i (-S) = -tripleLiftSector i S := by
  have hne : tripleEnds i 1 ≠ tripleEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (tripleEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=tripleEnds i 0 <;> by_cases hu1 : u=tripleEnds i 1 <;>
      by_cases hv0 : v=tripleEnds i 0 <;> by_cases hv1 : v=tripleEnds i 1 <;>
      simp [tripleLiftSector,tripleTerminalLift,Matrix.neg_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [tripleLiftSector,Matrix.neg_apply]
  · simp [tripleLiftSector,Matrix.neg_apply]
  · simp [tripleLiftSector,Matrix.neg_apply]
noncomputable def tripleTerminalSum (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ := 1+∑ i,tripleTerminalLift i (S i)
noncomputable def tripleCentralBlock (t : ℝ) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 5) (Fin 5) ℂ)
    (Zz050 t) (Zz051 t) (centerTripleMatrix t)
lemma tripleCentralBlock_add_lifts (t : ℝ) (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    tripleCentralBlock t+((∑ i : Fin 5,tripleLiftSector i (S i)) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ) =
    Matrix.fromBlocks (tripleTerminalSum S) (Zz050 t) (Zz051 t) (centerTripleMatrix t) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [tripleCentralBlock,tripleLiftSector,tripleTerminalSum,Matrix.add_apply,Matrix.sum_apply]
lemma tripleCentralBlock_eliminate (t : ℝ) (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    (tripleCentralBlock t+((∑ i : Fin 5,tripleLiftSector i (S i)) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ)).det =
      ((1+2*t^2:ℝ):ℂ)*(tripleTerminalSum S+Zz049 t).det := by
  rw [tripleCentralBlock_add_lifts,centerTriple_eliminate]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable def Zz256 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((Zz198 p ⊕ (Fin 5 ⊕ Fin 3))) ((Zz198 p ⊕ (Fin 5 ⊕ Fin 3))) ℂ :=
  physicalShift H θ (Zz255 p) t
noncomputable def Zz249 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 5,Zz257 p i) (Fin 5 ⊕ Fin 3) ℂ := fun u v=>
      Zz256 p θ t (.inl u) (.inr v)
noncomputable def Zz251 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 5 ⊕ Fin 3) (Σ i : Fin 5,Zz257 p i) ℂ := fun u v=>
      Zz256 p θ t (.inr u) (.inl v)
lemma Zz250 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ)
    (u : Zz257 p i) (k : Fin 2) (t : ℝ) :
    Zz249 p θ t ⟨i,u⟩ (.inl (tripleEnds i k))=rootAny_tripleB p i θ t u k := by
  classical
  rw [Zz263]
  simp [Zz249,Zz256,physicalShift,physicalAdj,Zz255,
    triplePhysicalVertex,Zz268 p i u]
lemma Zz252 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : Zz257 p i) (k : Fin 2) (t : ℝ) :
    Zz251 p θ t (.inl (tripleEnds i k)) ⟨i,u⟩=rootAny_tripleC p i θ t k u := by
  classical
  rw [Zz264 _ _ _ hθ]
  have h : IsEdge H (triplePhysicalPort a b (tripleEnds i k)) u.val ↔
      IsEdge (p.part i) (triplePhysicalPort a b (tripleEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((Zz268 p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((Zz268 p i u _).mpr (physical_edge_symm he))⟩
  simp [Zz251,Zz256,physicalShift,physicalAdj,Zz255,triplePhysicalVertex,h]
theorem rootAny_tripleGlobalB_rowBlock {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (Zz249 p θ t) i=tripleExtendB i (rootAny_tripleB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=tripleEnds i 0
    · subst k
      change Zz249 p θ t ⟨i,u⟩ (.inl (tripleEnds i 0))=_
      rw [Zz250]
      simp [tripleExtendB]
    · by_cases h1 : k=tripleEnds i 1
      · subst k
        change Zz249 p θ t ⟨i,u⟩ (.inl (tripleEnds i 1))=_
        rw [Zz250]
        simp [tripleExtendB,h0]
      · have hk : k∉Finset.univ.image (tripleEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (triplePhysicalPort a b k) :=
          fun h=>Zz269 p i k hk u (physical_edge_symm h)
        simp [rowBlock,tripleExtendB,Zz249,Zz256,physicalShift,physicalAdj,
          Zz255,triplePhysicalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (triplePhysicalCenter a b k) :=
      fun h=>Zz266 p i u k (physical_edge_symm h)
    simp [rowBlock,tripleExtendB,Zz249,Zz256,physicalShift,physicalAdj,
      Zz255,triplePhysicalVertex,hno]
theorem rootAny_tripleGlobalC_colBlock {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (Zz251 p θ t) i=tripleExtendC i (rootAny_tripleC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=tripleEnds i 0
    · subst k
      change Zz251 p θ t (.inl (tripleEnds i 0)) ⟨i,u⟩=_
      rw [Zz252 _ _ _ hθ]
      simp [tripleExtendC]
    · by_cases h1 : k=tripleEnds i 1
      · subst k
        change Zz251 p θ t (.inl (tripleEnds i 1)) ⟨i,u⟩=_
        rw [Zz252 _ _ _ hθ]
        simp [tripleExtendC,h0]
      · have hk : k∉Finset.univ.image (tripleEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := Zz269 p i k hk u
        simp [colBlock,tripleExtendC,Zz251,Zz256,physicalShift,physicalAdj,
          Zz255,triplePhysicalVertex,hno,h0,h1]
  · have hno := Zz266 p i u k
    simp [colBlock,tripleExtendC,Zz251,Zz256,physicalShift,physicalAdj,
      Zz255,triplePhysicalVertex,hno]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Astra2.Zz003
noncomputable def tripleTreePotential (a b : ℤ) (θ : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  if w∈({triplePhysicalCenter a b 2,triplePhysicalPort a b 2,triplePhysicalPort a b 3}:Finset Vertex)
  then -θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)
      -θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 2)
      -θ (triplePhysicalCenter a b 2) w
  else if w∈({triplePhysicalCenter a b 1,triplePhysicalPort a b 4}:Finset Vertex)
  then -θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)
      -θ (triplePhysicalCenter a b 1) w
  else -θ (triplePhysicalCenter a b 0) w
noncomputable def tripleTreePhase (a b : ℤ) (θ : Vertex → Vertex→ℝ) :=
  pairGauge θ (tripleTreePotential a b θ)
lemma tripleTreePotential_centers (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    tripleTreePotential a b θ (triplePhysicalCenter a b 0)=0 ∧
    tripleTreePotential a b θ (triplePhysicalCenter a b 1)=
      -θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1) ∧
    tripleTreePotential a b θ (triplePhysicalCenter a b 2)=
      -θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)
      -θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 2) := by
  have H (j : Fin 3) : θ (triplePhysicalCenter a b j) (triplePhysicalCenter a b j)=0 := by
    linarith only [hθ (triplePhysicalCenter a b j) (triplePhysicalCenter a b j)]
  have he (k l : Fin 3) : triplePhysicalCenter a b k=triplePhysicalCenter a b l ↔ k=l :=
    ⟨fun h=>Sum.inr.inj (Zz358 a b h),fun h=>h ▸ rfl⟩
  have hn (k : Fin 3) (l : Fin 5) : triplePhysicalCenter a b k≠triplePhysicalPort a b l := by
    intro h
    have H := Zz358 a b
      (show triplePhysicalVertex a b (.inr k)=triplePhysicalVertex a b (.inl l) from h)
    contradiction
  simp [tripleTreePotential,he,hn,H]
lemma tripleTreePotential_ports (a b : ℤ) (θ : Vertex → Vertex→ℝ) (k : Fin 5) :
    tripleTreePotential a b θ (triplePhysicalPort a b k)=
      tripleTreePotential a b θ (triplePhysicalCenter a b (Zz359 k))
      -θ (triplePhysicalCenter a b (Zz359 k)) (triplePhysicalPort a b k)
      + θ (triplePhysicalCenter a b (Zz359 k))
        (triplePhysicalCenter a b (Zz359 k)) := by
  have hc (i : Fin 5) (j : Fin 3) : triplePhysicalPort a b i≠triplePhysicalCenter a b j := by
    intro h
    have H := Zz358 a b
      (show triplePhysicalVertex a b (.inl i)=triplePhysicalVertex a b (.inr j) from h)
    contradiction
  have hp (i j : Fin 5) : triplePhysicalPort a b i=triplePhysicalPort a b j ↔ i=j := by
    constructor
    · intro h
      exact Sum.inl.inj (Zz358 a b h)
    · rintro rfl;rfl
  have he (i j : Fin 3) : triplePhysicalCenter a b i=triplePhysicalCenter a b j ↔ i=j := by
    constructor
    · intro h
      exact Sum.inr.inj (Zz358 a b h)
    · rintro rfl;rfl
  have hn (i : Fin 3) (j : Fin 5) : triplePhysicalCenter a b i≠triplePhysicalPort a b j := (hc j i).symm
  fin_cases k <;> simp [tripleTreePotential,Zz359,hc,hp,he,hn] <;> ring
theorem tripleTreePhase_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    tripleTreePhase a b θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)=0 ∧
    tripleTreePhase a b θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 2)=0 ∧
    ∀ k : Fin 5,tripleTreePhase a b θ (triplePhysicalCenter a b (Zz359 k))
      (triplePhysicalPort a b k)=0 := by
  obtain ⟨h0,h1,h2⟩ := tripleTreePotential_centers a b θ hθ
  refine ⟨?_,?_,?_⟩
  · simp [tripleTreePhase,pairGauge,h0,h1]
  · simp [tripleTreePhase,pairGauge,h1,h2] <;> ring
  · intro j
    rw [tripleTreePhase,pairGauge,tripleTreePotential_ports]
    have H := hθ (triplePhysicalCenter a b (Zz359 j))
      (triplePhysicalCenter a b (Zz359 j))
    linarith only [H]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.Zz003
theorem triple_physical_central_block_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (tripleCluster a b)) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hg01 : θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)=0)
    (hg12 : θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 2)=0)
    (hgP : ∀ k,θ (triplePhysicalCenter a b (Zz359 k)) (triplePhysicalPort a b k)=0)
    (t : ℝ) :
    physicalShift H θ (triplePhysicalVertex a b) t=tripleCentralBlock t := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · have hno : ¬IsEdge H (triplePhysicalPort a b u) (triplePhysicalPort a b v) :=
      fun h=>triple_ports_no_lace a b u v ⟨h.1,h.2.1⟩
    simp [physicalShift,physicalAdj,triplePhysicalVertex,tripleCentralBlock,hno,Matrix.one_apply]
  · have he : IsEdge H (triplePhysicalPort a b u) (triplePhysicalCenter a b v) ↔ Zz359 u=v := by
      exact (Zz369 hC (.inl u) (.inr v)).trans
        ⟨fun h=>(Zz360 a b u v).mp (lace_symm h),
         fun h=>lace_symm ((Zz360 a b u v).mpr h)⟩
    by_cases h : Zz359 u=v
    · have hz : θ (triplePhysicalPort a b u) (triplePhysicalCenter a b v)=0 := by
        rw [hθ,←h,hgP,neg_zero]
      simp [physicalShift,physicalAdj,triplePhysicalVertex,tripleCentralBlock,
        Zz050,he,h,phaseZ,hz]
    · simp [physicalShift,physicalAdj,triplePhysicalVertex,tripleCentralBlock,
        Zz050,he,h]
  · have he : IsEdge H (triplePhysicalCenter a b u) (triplePhysicalPort a b v) ↔ Zz359 v=u :=
      (Zz369 hC (.inr u) (.inl v)).trans (Zz360 a b v u)
    by_cases h : Zz359 v=u
    · have hz : θ (triplePhysicalCenter a b u) (triplePhysicalPort a b v)=0 := by rw [←h,hgP]
      simp [physicalShift,physicalAdj,triplePhysicalVertex,tripleCentralBlock,
        Zz051,he,h,phaseZ,hz]
    · simp [physicalShift,physicalAdj,triplePhysicalVertex,tripleCentralBlock,
        Zz051,he,h]
  · have he (u v : Fin 3) : IsEdge H (triplePhysicalCenter a b u) (triplePhysicalCenter a b v) ↔
      (u=0∧v=1)∨(u=1∧v=0)∨(u=1∧v=2)∨(u=2∧v=1) :=
      (Zz369 hC (.inr u) (.inr v)).trans (Zz347 a b u v)
    have hz10 : θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 0)=0 := by rw [hθ,hg01,neg_zero]
    have hz21 : θ (triplePhysicalCenter a b 2) (triplePhysicalCenter a b 1)=0 := by rw [hθ,hg12,neg_zero]
    fin_cases u <;> fin_cases v <;>
      simp [physicalShift,physicalAdj,triplePhysicalVertex,tripleCentralBlock,
        centerTripleMatrix,he,phaseZ,hg01,hg12,hz10,hz21,Matrix.one_apply]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.Zz003
noncomputable def rootAny_tripleD {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Zz257 p i) (Zz257 p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t
theorem rootAny_tripleGlobalShift_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (hC : closedFullCluster H (tripleCluster a b))
    (hg01 : θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)=0)
    (hg12 : θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 2)=0)
    (hgP : ∀ k,θ (triplePhysicalCenter a b (Zz359 k)) (triplePhysicalPort a b k)=0) (t : ℝ) :
    Zz256 p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>rootAny_tripleD p i θ t))
      (Zz249 p θ t) (Zz251 p θ t) (tripleCentralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold Zz256 rootAny_tripleD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,Zz255,Zz268 p i u]
      by_cases he : u=v
      · subst v; simp [IsEdge]
      · have hh : (Sigma.mk i u : Σ j : Fin 5,Zz257 p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
        by_cases h : IsEdge (p.part i) u.val v.val
        · have hh := (Zz268 p i u v.val).mpr h
          simp [h,hh]
        · have hh : ¬IsEdge H u.val v.val := fun H=>(h ((Zz268 p i u v.val).mp H))
          simp [h,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 5=>rootAny_tripleD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := Zz267 p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 5,Zz257 p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [Zz256,physicalShift,physicalAdj,Zz255,he,hh]
  · rfl
  · rfl
  · have H' := congrFun (congrFun (triple_physical_central_block_eq hC θ hθ hg01 hg12 hgP t) u) v
    by_cases he : IsEdge H (triplePhysicalVertex a b u) (triplePhysicalVertex a b v) <;>
      simpa [Zz256,physicalShift,physicalAdj,Zz255,
        Matrix.fromBlocks_apply₂₂,Matrix.one_apply,he] using H'
theorem rootAny_loadedTripleGlobal_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hC : closedFullCluster H (tripleCluster a b))
    (hg01 : θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)=0)
    (hg12 : θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 2)=0)
    (hgP : ∀ k,θ (triplePhysicalCenter a b (Zz359 k)) (triplePhysicalPort a b k)=0)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (triplePhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (triplePhysicalPort a b k)) (t : ℝ) :
    loadedShift H θ W r (Zz255 p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>Zz205 p i θ W r t))
        (Zz249 p θ t) (Zz251 p θ t) (tripleCentralBlock t) := by
  classical
  have hcore (k : Fin 5 ⊕ Fin 3) : unloadedAt W r (Zz255 p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,Zz205,
        Zz105,Zz105]
      simp only [WeightedDet.weightedPhaseMatrix,Zz255]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 5,Zz257 p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,Zz268 p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 5=>Zz205 p k θ W r t) u v h,Zz105]
      have he : ¬IsEdge H u.val v.val := Zz267 p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 5,Zz257 p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,Zz255,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    exact congrFun (congrFun (rootAny_tripleGlobalShift_fromBlocks p θ hθ hC hg01 hg12 hgP t) (.inr u)) (.inr v)
theorem rootAny_loadedTripleGlobalSchur_sum {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    Zz251 p θ t*(Matrix.blockDiagonal' (fun i=>Zz205 p i θ W r t))⁻¹*Zz249 p θ t =
      -((∑ i : Fin 5,tripleLiftSector i (Zz209 p i θ W r t)) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ) := by
  classical
  have hD (i : Fin 5) : IsUnit (Zz205 p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (Zz206 p i θ hθ W hW r hr t)))
  rw [Zz279 _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_tripleGlobalC_colBlock p i θ hθ t,rootAny_tripleGlobalB_rowBlock p i θ t,tripleExtend_sector_mul]
  rw [←tripleLiftSector_neg,Zz210]
  congr 1
  simp [Matrix.neg_mul]
theorem Zz212 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hC : closedFullCluster H (tripleCluster a b))
    (hg01 : θ (triplePhysicalCenter a b 0) (triplePhysicalCenter a b 1)=0)
    (hg12 : θ (triplePhysicalCenter a b 1) (triplePhysicalCenter a b 2)=0)
    (hgP : ∀ k,θ (triplePhysicalCenter a b (Zz359 k)) (triplePhysicalPort a b k)=0)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u)
    (hc : ∀ k,unloadedAt W r (triplePhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (triplePhysicalPort a b k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det =
      (∏ i : Fin 5,(Zz205 p i θ W r t).det)*((1+2*t^2:ℝ):ℂ)*
        (tripleTerminalSum (fun i=>Zz209 p i θ W r t)+Zz049 t).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).submatrix
      (Zz253 p) (Zz253 p)=loadedShift H θ W r (Zz255 p) t := by
    rw [Zz105,Zz105]
    ext u v
    have hh : (Zz253 p u).val=Zz255 p u := rfl
    have hh' : (Zz253 p v).val=Zz255 p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(Zz253 p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (Zz253 p),hg',
    rootAny_loadedTripleGlobal_fromBlocks p θ hθ hC hg01 hg12 hgP W r hc hport t]
  have hD (i : Fin 5) : IsUnit (Zz205 p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (Zz206 p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (Zz037 _ hD),Zz069,
    rootAny_loadedTripleGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,tripleCentralBlock_eliminate]
  ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.Zz001 Astra2.Zz004 Astra2.Zz003
def Zz262 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (hi : i=0∨i=1∨i=2)
    (j : Fin 2) : {u : Zz257 p i // ¬u.val.2.2≠true} :=
  ⟨Zz261 p i j,by
    change ¬(tripleNext a b i j).2.2≠true
    fin_cases i <;> fin_cases j <;> simp_all [tripleNext]⟩
lemma rootAny_tripleNextSameColor_inj {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5)
    (hi : i=0∨i=1∨i=2) (hne : i≠1) :
    Function.Injective (Zz262 p i hi) := by
  intro j k h
  exact rootAny_tripleNextInside_injective p i hne (congrArg Subtype.val h)
theorem Zz207 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (hi : i=0∨i=2)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (Zz209 p i θ W r t).PosSemidef ∧
      (dataOf (Zz205 p i θ W r t).det.re (Zz209 p i θ W r t)).Valid (t^2) := by
  have hh : i=0∨i=1∨i=2 := by tauto
  have hne : i≠1 := by rcases hi with rfl|rfl <;> decide
  exact Zz401 (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : Zz257 p i=>u.val.2.2) true
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (Zz262 p i hh) (rootAny_tripleNextSameColor_inj p i hh hne)
    (rootAny_tripleZ p i θ) (fun j=>phaseZ_norm θ _ _)
theorem Zz208 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (Zz209 p 1 θ W r t).PosSemidef ∧
      MiddleSectorValid (t^2) (dataOf (Zz205 p 1 θ W r t).det.re (Zz209 p 1 θ W r t)) := by
  let e := Zz262 p 1 (Or.inr (Or.inl rfl))
  refine ⟨?_,?_⟩
  · exact Zz390 (loadedAdj (p.part 1) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : Zz257 p 1=>u.val.2.2) true
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t e (rootAny_tripleZ p 1 θ)
  · exact weighted_coincident_middle_valid (loadedAdj (p.part 1) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : Zz257 p 1=>u.val.2.2) true
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t e (rootAny_tripleZ p 1 θ)
      (fun j=>phaseZ_norm θ _ _)
theorem rootAny_loadedTripleMiddle_zero_shape {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    PositiveSameShape (Zz209 p 1 (fun _ _=>0) W r t)
      (dataOf (Zz205 p 1 (fun _ _=>0) W r t).det.re
        (Zz209 p 1 (fun _ _=>0) W r t)) 0 := by
  have hp := (Zz208 p (fun _ _=>0) (by simp) W hW r hr t).1
  apply positive_same_shape_zero _ _ hp
  convert weighted_coincident_port_zero_cross_nonneg
    (loadedAdj (p.part 1) (fun _ _=>0) W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : Zz257 p 1=>u.val.2.2) true
    (loadedAdj_hermitian _ _ (by simp) W hW _) (loadedAdj_same_color _ _ W _) t
    (Zz261 p 1) (rootAny_tripleNextInside_coincident p) using 1
  unfold Zz209 Zz205 rootAny_tripleZ
  simp [phaseZ,loadedShift]
theorem Zz204 {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (tripleRoot a b) H) (i : Fin 5) (hi : i=3∨i=4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (∀ j,0 ≤ Zz209 p i θ W r t j j) ∧
    star (Zz209 p i θ W r t 1 0)= -Zz209 p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (Zz205 p i θ W r t).det.re (Zz209 p i θ W r t)) ∧
    (dataOf (Zz205 p i θ W r t).det.re (Zz209 p i θ W r t)).b≤ t^2 := by
  have hc : (Zz261 p i 0).val.2.2≠(Zz261 p i 1).val.2.2 :=
    tripleNext_color_opposite a b i hi
  obtain ⟨h0,h1,h2⟩ := Zz394 (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : Zz257 p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (Zz261 p i) (rootAny_tripleZ p i θ) (fun j=>phaseZ_norm θ _ _) hc
  refine ⟨h0,h1,h2,?_⟩
  exact Zz396 (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : Zz257 p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (Zz261 p i) (rootAny_tripleZ p i θ) (fun j=>phaseZ_norm θ _ _)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001
theorem same_port_sign_from_cancelling_load (z : ℂ)
    (h : Complex.normSq (z+(‖z‖:ℂ))≤0) :
    z=-(‖z‖:ℂ) := by
  have h0 : Complex.normSq (z+(‖z‖:ℂ))=0 :=
    le_antisymm h (Complex.normSq_nonneg _)
  have he : z+(‖z‖:ℂ)=0 := Complex.normSq_eq_zero.mp h0
  calc
    z = (z+(‖z‖:ℂ))-(‖z‖:ℂ) := by ring
    _ = _ := by rw [he,zero_sub]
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
end Astra2.Zz001
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz002 Astra2.Zz004 Astra2.Zz001
open scoped Matrix ComplexOrder
theorem Zz276 (D : ℝ) (hD : 0<D)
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
  obtain ⟨Q,h1,h2,hTQ,hdata,hdet⟩ := Zz023 T hT.isHermitian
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
theorem Zz065 (D : ℝ) (hD : 0<D)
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003 Matrix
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
      rw [Zz191 _ (H.1 j)]
      simp [Complex.star_def]
    have he : S+Sᴴ=Matrix.diagonal (fun j=>S j j+S j j) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [Matrix.add_apply,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,hdiag,H.2,h01]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun j=>add_nonneg (H.1 j) (H.1 j))
lemma triple_load_zero (i : Fin 5) : TripleLoadValid i 0 := by
  unfold TripleLoadValid
  split_ifs
  · exact Matrix.PosSemidef.zero
  · simp
def Zz362 (i : Fin 5) : Matrix (Fin 2) (Fin 5) ℂ :=
  fun j k => if k=tripleEnds i j then 1 else 0
lemma Zz379 (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTerminalLift i T=(Zz362 i)ᴴ*T*(Zz362 i) := by
  have hF (j : Fin 5) (k : Fin 2) :
      (Zz362 i)ᴴ j k=(if j=tripleEnds i k then 1 else 0) := by
    change star (if j=tripleEnds i k then (1:ℂ) else 0)=(if j=tripleEnds i k then 1 else 0)
    split_ifs <;> simp
  have hne : tripleEnds i 0 ≠ tripleEnds i 1 :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (tripleEnds_injective i h)
  ext j k
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hF]
  by_cases hj0 : j=tripleEnds i 0
  · have hj1 : j≠tripleEnds i 1 := fun h=>hne (hj0.symm.trans h)
    by_cases hk0 : k=tripleEnds i 0
    · have hk1 : k≠tripleEnds i 1 := fun h=>hne (hk0.symm.trans h)
      simp [Zz362,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · by_cases hk1 : k=tripleEnds i 1 <;>
        simp [Zz362,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
  · by_cases hj1 : j=tripleEnds i 1
    · by_cases hk0 : k=tripleEnds i 0
      · have hk1 : k≠tripleEnds i 1 := fun h=>hne (hk0.symm.trans h)
        simp [Zz362,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
      · by_cases hk1 : k=tripleEnds i 1 <;>
          simp [Zz362,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · simp [Zz362,tripleTerminalLift,hj0,hj1]
lemma triple_lift_hermitianPart (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTerminalLift i T+(tripleTerminalLift i T)ᴴ=tripleTerminalLift i (T+Tᴴ) := by
  rw [Zz379 i T,Zz379 i (T+Tᴴ)]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
lemma triple_lift_psd (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (tripleTerminalLift i T).PosSemidef := by
  rw [Zz379]
  exact hT.conjTranspose_mul_mul_same (Zz362 i)
lemma triple_center_hermitianPart_psd (t : ℝ) :
    (Zz049 t+(Zz049 t)ᴴ).PosSemidef := by
  let D := centerTripleMatrix t
  let R := D⁻¹
  have hD : IsUnit D.det := by
    unfold D
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  have hre : D+Dᴴ=(1:Matrix (Fin 3) (Fin 3) ℂ)+1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,centerTripleMatrix,Matrix.add_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
  have he := (inverse_gram_both D hD hre).1
  change R+Rᴴ = R*Rᴴ+R*Rᴴ at he
  have hP : (R+Rᴴ).PosSemidef := by
    rw [he]
    exact (Matrix.posSemidef_self_mul_conjTranspose R).add (Matrix.posSemidef_self_mul_conjTranspose R)
  have heq : Zz049 t+(Zz049 t)ᴴ =
      t^2 • (R+Rᴴ).submatrix Zz359 Zz359 := by
    ext i j
    change (t:ℂ)^2*centerTripleInverse t (Zz359 i) (Zz359 j) +
      star ((t:ℂ)^2*centerTripleInverse t (Zz359 j) (Zz359 i)) =
      (t^2:ℝ) • (R (Zz359 i) (Zz359 j) +
      star (R (Zz359 j) (Zz359 i)))
    change (t:ℂ)^2*centerTripleInverse t _ _ +
      star ((t:ℂ)^2*centerTripleInverse t _ _) =
      (t^2:ℝ) • ((centerTripleMatrix t)⁻¹ _ _ + star ((centerTripleMatrix t)⁻¹ _ _))
    rw [centerTriple_inv,star_mul,star_pow]
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.real_smul,Complex.ofReal_pow]
    ring
  rw [heq]
  exact (hP.submatrix Zz359).smul (sq_nonneg t)
theorem triple_core_hermitianLoad_psd (t : ℝ)
    (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,TripleLoadValid i (S i)) :
    let O := tripleTerminalSum S+Zz049 t
    (O+Oᴴ-(1+1)).PosSemidef := by
  dsimp only
  have H (i : Fin 5) : (tripleTerminalLift i (S i+(S i)ᴴ)).PosSemidef :=
    triple_lift_psd i _ (triple_load_hermitianPart_psd i _ (hS i))
  have hsum : (∑ i,tripleTerminalLift i (S i+(S i)ᴴ)).PosSemidef :=
    by
      rw [Fin.sum_univ_five]
      first
      | exact ((((H 0).add (H 1)).add (H 2)).add (H 3)).add (H 4)
      | exact (H 0).add ((H 1).add ((H 2).add ((H 3).add (H 4))))
  have he : tripleTerminalSum S+Zz049 t+
      (tripleTerminalSum S+Zz049 t)ᴴ-(1+1) =
      (∑ i,tripleTerminalLift i (S i+(S i)ᴴ))+
        (Zz049 t+(Zz049 t)ᴴ) := by
    simp only [tripleTerminalSum,Fin.sum_univ_five,Matrix.conjTranspose_add,
      Matrix.conjTranspose_one,←triple_lift_hermitianPart]
    abel
  rw [he]
  exact hsum.add (triple_center_hermitianPart_psd t)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz003 Matrix
open scoped Matrix ComplexOrder BigOperators
def triplePortColour (i : Fin 5) : Bool := decide (i=4)
lemma Zz371 (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : TripleLoadValid i S) (j k : Fin 2) :
    star (S k j)=
    if triplePortColour (tripleEnds i j)=triplePortColour (tripleEnds i k)
      then S j k else -S j k := by
  by_cases hi : i=0∨i=1∨i=2
  · have H : S.PosSemidef := by simpa [TripleLoadValid,hi] using hS
    have hc : triplePortColour (tripleEnds i j)=triplePortColour (tripleEnds i k) := by
      rcases hi with rfl|rfl|rfl <;> fin_cases j <;> fin_cases k <;> decide
    rw [if_pos hc]
    exact H.isHermitian.apply j k
  · have H : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by
      simpa [TripleLoadValid,hi] using hS
    have h01 : star (S 0 1)= -S 1 0 := by
      have hh := congrArg star H.2
      have hh' : S 1 0= -star (S 0 1) := by simpa only [star_star,star_neg] using hh
      rw [hh',neg_neg]
    have hdiag (j : Fin 2) : star (S j j)=S j j := by
      rw [Zz191 _ (H.1 j)]
      simp [Complex.star_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [tripleEnds,triplePortColour,hdiag,H.2,h01]
lemma triple_lift_colour_parity (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : TripleLoadValid i S) (j k : Fin 5) :
    star (tripleTerminalLift i S k j)=
      if triplePortColour j=triplePortColour k
        then tripleTerminalLift i S j k else -tripleTerminalLift i S j k := by
  have hne : tripleEnds i 0 ≠ tripleEnds i 1 :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (tripleEnds_injective i h)
  by_cases hj0 : j=tripleEnds i 0
  · have hj1 : j≠tripleEnds i 1 := fun h=>hne (hj0.symm.trans h)
    by_cases hk0 : k=tripleEnds i 0
    · have hk1 : k≠tripleEnds i 1 := fun h=>hne (hk0.symm.trans h)
      simpa [tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
        Zz371 i S hS 0 0
    · by_cases hk1 : k=tripleEnds i 1
      · simpa [tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
          Zz371 i S hS 0 1
      · simp [tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
  · by_cases hj1 : j=tripleEnds i 1
    · by_cases hk0 : k=tripleEnds i 0
      · have hk1 : k≠tripleEnds i 1 := fun h=>hne (hk0.symm.trans h)
        simpa [tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
          Zz371 i S hS 1 0
      · by_cases hk1 : k=tripleEnds i 1
        · simpa [tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
            Zz371 i S hS 1 1
        · simp [tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · by_cases hk0 : k=tripleEnds i 0 <;> by_cases hk1 : k=tripleEnds i 1 <;>
        simp [tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
lemma triple_center_colour_parity (t : ℝ) (j k : Fin 5) :
    star (Zz049 t k j)=
      if triplePortColour j=triplePortColour k
        then Zz049 t j k else -Zz049 t j k := by
  fin_cases j <;> fin_cases k <;>
    simp [Zz052,Zz359,triplePortColour,Complex.star_def,
      Complex.conj_I,Complex.conj_ofReal] <;> ring
theorem adjacent_triple_core_colour_parity (t : ℝ)
    (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,TripleLoadValid i (S i))
    (j k : Fin 5) :
    let O := tripleTerminalSum S+Zz049 t
    star (O k j)=if triplePortColour j=triplePortColour k then O j k else -O j k := by
  dsimp only
  have h1 : star ((1:Matrix (Fin 5) (Fin 5) ℂ) k j)=
      if triplePortColour j=triplePortColour k
        then (1:Matrix (Fin 5) (Fin 5) ℂ) j k else -(1:Matrix (Fin 5) (Fin 5) ℂ) j k := by
    fin_cases j <;> fin_cases k <;> simp [Matrix.one_apply,triplePortColour]
  have hL (i : Fin 5) := triple_lift_colour_parity i (S i) (hS i) j k
  have hc := triple_center_colour_parity t j k
  simp only [tripleTerminalSum,Matrix.add_apply,Matrix.sum_apply,star_add,star_sum,h1,hc,hL]
  split_ifs
  · rfl
  · rw [Finset.sum_neg_distrib]
    ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001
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
lemma Zz055 {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (i : m) (j : n) :
    (colourSignature cm*B*colourSignature cn) i j =
      if cm i=cn j then B i j else -B i j := by
  simp only [colourSignature,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases hi : cm i <;> cases hj : cn j <;> simp [hi,hj] <;> ring
lemma Zz054 {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (hp : ∀ i j,star (C j i)=if cm i=cn j then B i j else -B i j) :
    Cᴴ=colourSignature cm*B*colourSignature cn := by
  ext i j
  exact (hp i j).trans (Zz055 cm cn B i j).symm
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
theorem Zz278 {m n : Type*}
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
end Astra2.Zz001
namespace Astra2.Zz001
open Matrix
open scoped Matrix ComplexOrder
theorem Zz015 {m n : Type*}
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
end Astra2.Zz001
namespace Astra2.Zz004
open Matrix
open scoped Matrix ComplexOrder
theorem imaginary_block_det_positive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (K : Matrix m n ℂ)
    (hP : P.PosDef) (hQ : Q.PosDef) :
    0<(Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q).det := by
  rw [Astra2.Zz001.det_sector_schur _ _ _ _ hP.isUnit]
  have hs : Q-(-Complex.I • Kᴴ)*P⁻¹*(-Complex.I • K)=Q+Kᴴ*P⁻¹*K := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have h : (-Complex.I)*(-Complex.I)=(-1:ℂ) := by
      calc
        _=Complex.I^2 := by ring
        _=_ := Complex.I_sq
    rw [h,neg_one_smul,sub_neg_eq_add,Matrix.mul_assoc]
  rw [hs]
  exact mul_pos hP.det_pos (hQ.add_posSemidef (hP.inv.posSemidef.conjTranspose_mul_mul_same K)).det_pos
end Astra2.Zz004
namespace Astra2.Zz001
open Matrix
open scoped Matrix ComplexOrder
lemma Zz014 {κ : Type*} [Fintype κ]
    (R : Matrix κ κ ℂ) (hR : (R+R).PosDef) : R.PosDef := by
  have H := hR.smul (show 0<(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (R+R)=R := by
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul] <;> ring
  rwa [he] at H
theorem Zz013 {ι : Type*}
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
  exact Astra2.Zz004.imaginary_block_det_positive P Q K (Zz014 P hP2) (Zz014 Q hQ2)
end Astra2.Zz001
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators
def tripleComplement (i : Fin 5) : Fin 3 → Fin 5 :=
  ![![2,3,4],![1,3,4],![0,1,4],![0,1,2],![0,2,3]] i
lemma tripleComplement_injective (i : Fin 5) : Function.Injective (tripleComplement i) := by
  fin_cases i <;> decide
def tripleOutsideIndex (i : Fin 5) : Fin 2⊕Fin 3 → Fin 5 :=
  Sum.elim (tripleEnds i) (tripleComplement i)
lemma tripleOutsideIndex_bijective (i : Fin 5) : Function.Bijective (tripleOutsideIndex i) := by
  fin_cases i <;> decide
noncomputable def tripleOutsideEquiv (i : Fin 5) : (Fin 2⊕Fin 3)≃Fin 5 :=
  Equiv.ofBijective _ (tripleOutsideIndex_bijective i)
def tripleOutsideA (O : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :=
  O.submatrix (tripleEnds i) (tripleEnds i)
def tripleOutsideB (O : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :=
  O.submatrix (tripleEnds i) (tripleComplement i)
def tripleOutsideC (O : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :=
  O.submatrix (tripleComplement i) (tripleEnds i)
def tripleOutsideD (O : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :=
  O.submatrix (tripleComplement i) (tripleComplement i)
noncomputable def tripleOutsideLoad (O : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :=
  tripleOutsideA O i-1-tripleOutsideB O i*(tripleOutsideD O i)⁻¹*tripleOutsideC O i
lemma triple_lift_reindex (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (tripleTerminalLift i T).submatrix (tripleOutsideEquiv i) (tripleOutsideEquiv i)=
      Matrix.fromBlocks T (0 : Matrix (Fin 2) (Fin 3) ℂ) 0 0 := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
lemma Zz375 (O : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :
    O.submatrix (tripleOutsideEquiv i) (tripleOutsideEquiv i)=
    Matrix.fromBlocks (tripleOutsideA O i) (tripleOutsideB O i) (tripleOutsideC O i) (tripleOutsideD O i) := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> rfl
theorem Zz374 (O : Matrix (Fin 5) (Fin 5) ℂ)
    (i : Fin 5) (hd : IsUnit (tripleOutsideD O i).det)
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+tripleTerminalLift i T).det=
      (tripleOutsideD O i).det*(1+T+tripleOutsideLoad O i).det := by
  letI : Invertible (tripleOutsideD O i) := Matrix.invertibleOfIsUnitDet _ hd
  rw [←Matrix.det_submatrix_equiv_self (tripleOutsideEquiv i)]
  have he : (O+tripleTerminalLift i T).submatrix (tripleOutsideEquiv i) (tripleOutsideEquiv i)=
      O.submatrix (tripleOutsideEquiv i) (tripleOutsideEquiv i)+
        (tripleTerminalLift i T).submatrix (tripleOutsideEquiv i) (tripleOutsideEquiv i) := by rfl
  rw [he,Zz375,triple_lift_reindex,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  congr 2
  unfold tripleOutsideLoad
  abel
theorem Zz373 (O : Matrix (Fin 5) (Fin 5) ℂ)
    (i : Fin 5) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if triplePortColour j=triplePortColour k
      then O j k else -O j k) : 0<(tripleOutsideD O i).det := by
  let e := tripleComplement i
  let D := O.submatrix e e
  have H := ((Matrix.PosDef.one : (1:Matrix (Fin 5) (Fin 5) ℂ).PosDef).add_posSemidef
    Matrix.PosSemidef.one).add_posSemidef hacc
  rw [add_comm (1+1) _,sub_add_cancel] at H
  have H' := H.submatrix (e:=e) (tripleComplement_injective _)
  have he : (O+Oᴴ).submatrix e e=D+Dᴴ := by ext j k;rfl
  rw [he] at H'
  exact Zz013 D (triplePortColour ∘ e) H'
    (fun j k=>hcol (e j) (e k))
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
theorem triple_outside_load_valid (O : Matrix (Fin 5) (Fin 5) ℂ)
    (i : Fin 5) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if triplePortColour j=triplePortColour k
      then O j k else -O j k) : TripleLoadValid i (tripleOutsideLoad O i) := by
  classical
  let A := tripleOutsideA O i
  let B := tripleOutsideB O i
  let C := tripleOutsideC O i
  let D := tripleOutsideD O i
  let M := Matrix.fromBlocks A B C D
  let N := Matrix.fromBlocks (A-1) B C D
  let F : Matrix (Fin 2⊕Fin 3) (Fin 2⊕Fin 3) ℂ := Matrix.fromBlocks
      (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1
  let E := tripleOutsideEquiv i
  have he : (O+Oᴴ-(1+1)).submatrix E E=M+Mᴴ-(1+1) := by
    have H := Zz375 O i
    change O.submatrix E E=M at H
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,E.injective.eq_iff]
    rw [←show M j k=O (E j) (E k) from congrFun (congrFun H.symm j) k,
      ←show M k j=O (E k) (E j) from congrFun (congrFun H.symm k) j]
  have hM : (M+Mᴴ-(1+1)).PosSemidef := by
    have H := hacc.submatrix E
    rwa [he] at H
  have hF : F.PosSemidef := by
    let L : (Fin 2⊕Fin 3)→ℂ := Sum.elim (fun _=>0) (fun _=>1)
    have hL : F=Matrix.diagonal L := by
      ext j k
      rcases j with j|j <;> rcases k with k|k <;> simp [F,L,Matrix.diagonal_apply,Matrix.one_apply]
    rw [hL]
    exact Matrix.PosSemidef.diagonal (fun j=>by rcases j with j|j <;> simp [L])
  have hN : (N+Nᴴ).PosSemidef := by
    have H := hM.add (hF.add hF)
    have heN : M+Mᴴ-(1+1)+(F+F)=N+Nᴴ := by
      ext j k
      rcases j with j|j <;> rcases k with k|k
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
    rwa [heN] at H
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt (Zz373 O i hacc hcol))
  let T := tripleOutsideLoad O i
  have hT : (T+Tᴴ).PosSemidef :=
    Zz015 (A-1) B C D hD hN
  let cm := triplePortColour ∘ tripleEnds i
  let cn := triplePortColour ∘ tripleComplement i
  have ha (j k : Fin 2) :
      star ((A-1) k j)=if cm j=cm k then (A-1) j k else -(A-1) j k := by
    have H := hcol (tripleEnds i j) (tripleEnds i k)
    change star (A k j)=if cm j=cm k then A j k else -A j k at H
    by_cases h : j=k
    · subst k
      simp only [if_pos rfl] at H ⊢
      simp [Matrix.sub_apply,Matrix.one_apply,H,star_sub]
    · have h' : k≠j := Ne.symm h
      simp only [Matrix.sub_apply,Matrix.one_apply_ne h,Matrix.one_apply_ne h',sub_zero]
      exact H
  have hb (j : Fin 3) (k : Fin 2) :
      star (B k j)=if cn j=cm k then C j k else -C j k :=
    hcol (tripleComplement i j) (tripleEnds i k)
  have hc (j : Fin 2) (k : Fin 3) :
      star (C k j)=if cm j=cn k then B j k else -B j k :=
    hcol (tripleEnds i j) (tripleComplement i k)
  have hd (j k : Fin 3) :
      star (D k j)=if cn j=cn k then D j k else -D j k :=
    hcol (tripleComplement i j) (tripleComplement i k)
  have hform : Tᴴ=colourSignature cm*T*colourSignature cm :=
    Zz278 (A-1) B C D cm cn hD
      (Zz054 cm cm _ _ ha)
      (Zz054 cn cm C B hb)
      (Zz054 cm cn B C hc)
      (Zz054 cn cn D D hd)
  have hpar (j k : Fin 2) : star (T k j)=if cm j=cm k then T j k else -T j k := by
    change Tᴴ j k=_
    rw [hform,Zz055]
  have hdiag (j : Fin 2) : 0 ≤ T j j := by
    have H := hT.diag_nonneg (i:=j)
    have hh := hpar j j
    rw [if_pos rfl] at hh
    change 0 ≤ T j j+star (T j j) at H
    rw [hh] at H
    have Hre := (RCLike.nonneg_iff.mp H).1
    have Him := (RCLike.nonneg_iff.mp H).2
    change 0 ≤ (T j j+T j j).re at Hre
    change (T j j+T j j).im=0 at Him
    rw [Complex.add_re] at Hre
    rw [Complex.add_im] at Him
    apply RCLike.nonneg_iff.mpr
    constructor
    · change 0 ≤ (T j j).re
      linarith only [Hre]
    · change (T j j).im=0
      linarith only [Him]
  change TripleLoadValid i T
  unfold TripleLoadValid
  by_cases hi : i=0∨i=1∨i=2
  · rw [if_pos hi]
    have hHerm : T.IsHermitian := by
      ext j k
      have hh : cm j=cm k := by
        rcases hi with rfl|rfl|rfl <;> fin_cases j <;> fin_cases k <;> decide
      exact (hpar j k).trans (if_pos hh)
    rw [hHerm.eq] at hT
    have HH := hT.smul (show 0 ≤ (1/2:ℝ) by norm_num)
    have he : (1/2:ℝ) • (T+T)=T := by
      ext j k
      simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
      ring
    rwa [he] at HH
  · rw [if_neg hi]
    have hh : cm 0≠cm 1 := by fin_cases i <;> simp_all [cm,triplePortColour,tripleEnds]
    exact ⟨hdiag,(hpar 0 1).trans (if_neg hh)⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
theorem align_negative_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedNegativePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedNegativePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := same_phase_exists (T 0 1)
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
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedNegativePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedNegativePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(-(‖T 0 1‖:ℂ)) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((-(‖T 0 1‖:ℂ))*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(-(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_neg]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedNegativePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedNegativePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedNegativePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedNegativePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]
end Astra2.Zz003
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder BigOperators
def PairLoadValid (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  if i=0∨i=1 then S.PosSemidef else
    (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1
theorem pair_load_hermitianPart_psd (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : PairLoadValid i S) : (S+Sᴴ).PosSemidef := by
  classical
  by_cases hi : i=0∨i=1
  · have H : S.PosSemidef := by simpa [PairLoadValid,hi] using hS
    rw [H.isHermitian.eq]
    exact H.add H
  · have H : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by
      simpa [PairLoadValid,hi] using hS
    have h01 : star (S 0 1)= -S 1 0 := by
      have hh := congrArg star H.2
      have hh' : S 1 0= -star (S 0 1) := by simpa only [star_star,star_neg] using hh
      rw [hh',neg_neg]
    have hdiag (j : Fin 2) : star (S j j)=S j j := by
      rw [Zz191 _ (H.1 j)]
      simp [Complex.star_def]
    have he : S+Sᴴ=Matrix.diagonal (fun j=>S j j+S j j) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [Matrix.add_apply,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,hdiag,H.2,h01]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun j=>add_nonneg (H.1 j) (H.1 j))
lemma pair_load_zero (i : Fin 4) : PairLoadValid i 0 := by
  unfold PairLoadValid
  split_ifs
  · exact Matrix.PosSemidef.zero
  · simp
def pairTerminalSelector (i : Fin 4) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun j k => if k=pairEnds i j then 1 else 0
lemma Zz174 (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    pairTerminalLift i T=(pairTerminalSelector i)ᴴ*T*(pairTerminalSelector i) := by
  have hF (j : Fin 4) (k : Fin 2) :
      (pairTerminalSelector i)ᴴ j k=(if j=pairEnds i k then 1 else 0) := by
    change star (if j=pairEnds i k then (1:ℂ) else 0)=(if j=pairEnds i k then 1 else 0)
    split_ifs <;> simp
  have hne : pairEnds i 0 ≠ pairEnds i 1 :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (pairEnds_injective i h)
  ext j k
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hF]
  by_cases hj0 : j=pairEnds i 0
  · have hj1 : j≠pairEnds i 1 := fun h=>hne (hj0.symm.trans h)
    by_cases hk0 : k=pairEnds i 0
    · have hk1 : k≠pairEnds i 1 := fun h=>hne (hk0.symm.trans h)
      simp [pairTerminalSelector,pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · by_cases hk1 : k=pairEnds i 1 <;>
        simp [pairTerminalSelector,pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
  · by_cases hj1 : j=pairEnds i 1
    · by_cases hk0 : k=pairEnds i 0
      · have hk1 : k≠pairEnds i 1 := fun h=>hne (hk0.symm.trans h)
        simp [pairTerminalSelector,pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
      · by_cases hk1 : k=pairEnds i 1 <;>
          simp [pairTerminalSelector,pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · simp [pairTerminalSelector,pairTerminalLift,hj0,hj1]
lemma pair_lift_hermitianPart (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    pairTerminalLift i T+(pairTerminalLift i T)ᴴ=pairTerminalLift i (T+Tᴴ) := by
  rw [Zz174 i T,Zz174 i (T+Tᴴ)]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
lemma pair_lift_psd (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (pairTerminalLift i T).PosSemidef := by
  rw [Zz174]
  exact hT.conjTranspose_mul_mul_same (pairTerminalSelector i)
lemma pair_center_hermitianPart_psd (t : ℝ) :
    (centralContribution t+(centralContribution t)ᴴ).PosSemidef := by
  let F : Matrix (Fin 2) (Fin 4) ℂ := fun j k=>if pairPortCenterIndex k=j then 1 else 0
  have hF (j : Fin 4) (k : Fin 2) : Fᴴ j k=(if pairPortCenterIndex j=k then 1 else 0) := by
    change star (if pairPortCenterIndex j=k then (1:ℂ) else 0)=(if pairPortCenterIndex j=k then 1 else 0)
    split_ifs <;> simp
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _=>((2*centerA (t^2):ℝ):ℂ))
  have hL : L.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    change 0 ≤ (((2*centerA (t^2)):ℝ):ℂ)
    exact_mod_cast (show 0 ≤ 2*centerA (t^2) by unfold centerA; positivity)
  have he : centralContribution t+(centralContribution t)ᴴ=Fᴴ*L*F := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,hF]
    fin_cases i <;> fin_cases j <;>
      simp [centralContribution,pairPortCenterIndex,F,L,Matrix.diagonal_apply,
        Matrix.add_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.star_def,Complex.conj_I] <;> push_cast <;> ring
  rw [he]
  exact hL.conjTranspose_mul_mul_same F
theorem pair_core_hermitianLoad_psd (t : ℝ)
    (S : Fin 4→Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,PairLoadValid i (S i)) :
    let O := pairTerminalSum S+centralContribution t
    (O+Oᴴ-(1+1)).PosSemidef := by
  dsimp only
  have H (i : Fin 4) : (pairTerminalLift i (S i+(S i)ᴴ)).PosSemidef :=
    pair_lift_psd i _ (pair_load_hermitianPart_psd i _ (hS i))
  have hsum : (∑ i,pairTerminalLift i (S i+(S i)ᴴ)).PosSemidef :=
    by
      rw [Fin.sum_univ_four]
      first
      | exact (((H 0).add (H 1)).add (H 2)).add (H 3)
      | exact (H 0).add ((H 1).add ((H 2).add (H 3)))
  have he : pairTerminalSum S+centralContribution t+
      (pairTerminalSum S+centralContribution t)ᴴ-(1+1) =
      (∑ i,pairTerminalLift i (S i+(S i)ᴴ))+
        (centralContribution t+(centralContribution t)ᴴ) := by
    simp only [pairTerminalSum,Fin.sum_univ_four,Matrix.conjTranspose_add,
      Matrix.conjTranspose_one,←pair_lift_hermitianPart]
    abel
  rw [he]
  exact hsum.add (pair_center_hermitianPart_psd t)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators
def Zz021 (i : Fin 4) : Bool := decide (2 ≤ i.val)
lemma Zz165 (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : PairLoadValid i S) (j k : Fin 2) :
    star (S k j)=
    if Zz021 (pairEnds i j)=Zz021 (pairEnds i k)
      then S j k else -S j k := by
  by_cases hi : i=0∨i=1
  · have H : S.PosSemidef := by simpa [PairLoadValid,hi] using hS
    have hc : Zz021 (pairEnds i j)=Zz021 (pairEnds i k) := by
      rcases hi with rfl|rfl <;> fin_cases j <;> fin_cases k <;> decide
    rw [if_pos hc]
    exact H.isHermitian.apply j k
  · have H : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by
      simpa [PairLoadValid,hi] using hS
    have h01 : star (S 0 1)= -S 1 0 := by
      have hh := congrArg star H.2
      have hh' : S 1 0= -star (S 0 1) := by simpa only [star_star,star_neg] using hh
      rw [hh',neg_neg]
    have hdiag (j : Fin 2) : star (S j j)=S j j := by
      rw [Zz191 _ (H.1 j)]
      simp [Complex.star_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [pairEnds,Zz021,hdiag,H.2,h01]
lemma pair_lift_colour_parity (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : PairLoadValid i S) (j k : Fin 4) :
    star (pairTerminalLift i S k j)=
      if Zz021 j=Zz021 k
        then pairTerminalLift i S j k else -pairTerminalLift i S j k := by
  have hne : pairEnds i 0 ≠ pairEnds i 1 :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (pairEnds_injective i h)
  by_cases hj0 : j=pairEnds i 0
  · have hj1 : j≠pairEnds i 1 := fun h=>hne (hj0.symm.trans h)
    by_cases hk0 : k=pairEnds i 0
    · have hk1 : k≠pairEnds i 1 := fun h=>hne (hk0.symm.trans h)
      simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
        Zz165 i S hS 0 0
    · by_cases hk1 : k=pairEnds i 1
      · simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
          Zz165 i S hS 0 1
      · simp [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
  · by_cases hj1 : j=pairEnds i 1
    · by_cases hk0 : k=pairEnds i 0
      · have hk1 : k≠pairEnds i 1 := fun h=>hne (hk0.symm.trans h)
        simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
          Zz165 i S hS 1 0
      · by_cases hk1 : k=pairEnds i 1
        · simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
            Zz165 i S hS 1 1
        · simp [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · by_cases hk0 : k=pairEnds i 0 <;> by_cases hk1 : k=pairEnds i 1 <;>
        simp [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
lemma pair_center_colour_parity (t : ℝ) (j k : Fin 4) :
    star (centralContribution t k j)=
      if Zz021 j=Zz021 k
        then centralContribution t j k else -centralContribution t j k := by
  fin_cases j <;> fin_cases k <;>
    simp [centralContribution,pairPortCenterIndex,Zz021,Complex.star_def,Complex.conj_I] <;> ring
theorem adjacent_pair_core_colour_parity (t : ℝ)
    (S : Fin 4→Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,PairLoadValid i (S i))
    (j k : Fin 4) :
    let O := pairTerminalSum S+centralContribution t
    star (O k j)=if Zz021 j=Zz021 k then O j k else -O j k := by
  dsimp only
  have h1 : star ((1:Matrix (Fin 4) (Fin 4) ℂ) k j)=
      if Zz021 j=Zz021 k
        then (1:Matrix (Fin 4) (Fin 4) ℂ) j k else -(1:Matrix (Fin 4) (Fin 4) ℂ) j k := by
    fin_cases j <;> fin_cases k <;> simp [Matrix.one_apply,Zz021]
  have hL (i : Fin 4) := pair_lift_colour_parity i (S i) (hS i) j k
  have hc := pair_center_colour_parity t j k
  simp only [pairTerminalSum,Matrix.add_apply,Matrix.sum_apply,star_add,star_sum,h1,hc,hL]
  split_ifs
  · rfl
  · rw [Finset.sum_neg_distrib]
    ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators
def complementaryPair (i : Fin 4) : Fin 4 := ![1,0,3,2] i
def pairOutsideIndex (i : Fin 4) : Fin 2⊕Fin 2→Fin 4 :=
  Sum.elim (pairEnds i) (pairEnds (complementaryPair i))
lemma pairOutsideIndex_bijective (i : Fin 4) : Function.Bijective (pairOutsideIndex i) := by
  fin_cases i <;> decide
noncomputable def pairOutsideEquiv (i : Fin 4) : (Fin 2⊕Fin 2)≃Fin 4 :=
  Equiv.ofBijective _ (pairOutsideIndex_bijective i)
def pairOutsideA (O : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :=
  O.submatrix (pairEnds i) (pairEnds i)
def pairOutsideB (O : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :=
  O.submatrix (pairEnds i) (pairEnds (complementaryPair i))
def pairOutsideC (O : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :=
  O.submatrix (pairEnds (complementaryPair i)) (pairEnds i)
def pairOutsideD (O : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :=
  O.submatrix (pairEnds (complementaryPair i)) (pairEnds (complementaryPair i))
noncomputable def pairOutsideLoad (O : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :=
  pairOutsideA O i-1-pairOutsideB O i*(pairOutsideD O i)⁻¹*pairOutsideC O i
lemma pair_lift_reindex (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (pairTerminalLift i T).submatrix (pairOutsideEquiv i) (pairOutsideEquiv i)=
      Matrix.fromBlocks T (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
lemma pair_outside_reindex (O : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    O.submatrix (pairOutsideEquiv i) (pairOutsideEquiv i)=
    Matrix.fromBlocks (pairOutsideA O i) (pairOutsideB O i) (pairOutsideC O i) (pairOutsideD O i) := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> rfl
theorem Zz169 (O : Matrix (Fin 4) (Fin 4) ℂ)
    (i : Fin 4) (hd : IsUnit (pairOutsideD O i).det)
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+pairTerminalLift i T).det=
      (pairOutsideD O i).det*(1+T+pairOutsideLoad O i).det := by
  letI : Invertible (pairOutsideD O i) := Matrix.invertibleOfIsUnitDet _ hd
  rw [←Matrix.det_submatrix_equiv_self (pairOutsideEquiv i)]
  have he : (O+pairTerminalLift i T).submatrix (pairOutsideEquiv i) (pairOutsideEquiv i)=
      O.submatrix (pairOutsideEquiv i) (pairOutsideEquiv i)+
        (pairTerminalLift i T).submatrix (pairOutsideEquiv i) (pairOutsideEquiv i) := by rfl
  rw [he,pair_outside_reindex,pair_lift_reindex,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  congr 2
  unfold pairOutsideLoad
  abel
theorem Zz168 (O : Matrix (Fin 4) (Fin 4) ℂ)
    (i : Fin 4) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if Zz021 j=Zz021 k
      then O j k else -O j k) : 0<(pairOutsideD O i).det := by
  let e := pairEnds (complementaryPair i)
  let D := O.submatrix e e
  have H := ((Matrix.PosDef.one : (1:Matrix (Fin 4) (Fin 4) ℂ).PosDef).add_posSemidef
    Matrix.PosSemidef.one).add_posSemidef hacc
  rw [add_comm (1+1) _,sub_add_cancel] at H
  have H' := H.submatrix (e:=e) (pairEnds_injective _)
  have he : (O+Oᴴ).submatrix e e=D+Dᴴ := by ext j k;rfl
  rw [he] at H'
  exact Zz013 D (Zz021 ∘ e) H'
    (fun j k=>hcol (e j) (e k))
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
theorem pair_outside_load_valid (O : Matrix (Fin 4) (Fin 4) ℂ)
    (i : Fin 4) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if Zz021 j=Zz021 k
      then O j k else -O j k) : PairLoadValid i (pairOutsideLoad O i) := by
  classical
  let A := pairOutsideA O i
  let B := pairOutsideB O i
  let C := pairOutsideC O i
  let D := pairOutsideD O i
  let M := Matrix.fromBlocks A B C D
  let N := Matrix.fromBlocks (A-1) B C D
  let F : Matrix (Fin 2⊕Fin 2) (Fin 2⊕Fin 2) ℂ := Matrix.fromBlocks
      (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1
  let E := pairOutsideEquiv i
  have he : (O+Oᴴ-(1+1)).submatrix E E=M+Mᴴ-(1+1) := by
    have H := pair_outside_reindex O i
    change O.submatrix E E=M at H
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,E.injective.eq_iff]
    rw [←show M j k=O (E j) (E k) from congrFun (congrFun H.symm j) k,
      ←show M k j=O (E k) (E j) from congrFun (congrFun H.symm k) j]
  have hM : (M+Mᴴ-(1+1)).PosSemidef := by
    have H := hacc.submatrix E
    rwa [he] at H
  have hF : F.PosSemidef := by
    let L : (Fin 2⊕Fin 2)→ℂ := Sum.elim (fun _=>0) (fun _=>1)
    have hL : F=Matrix.diagonal L := by
      ext j k
      rcases j with j|j <;> rcases k with k|k <;> simp [F,L,Matrix.diagonal_apply,Matrix.one_apply]
    rw [hL]
    exact Matrix.PosSemidef.diagonal (fun j=>by rcases j with j|j <;> simp [L])
  have hN : (N+Nᴴ).PosSemidef := by
    have H := hM.add (hF.add hF)
    have heN : M+Mᴴ-(1+1)+(F+F)=N+Nᴴ := by
      ext j k
      rcases j with j|j <;> rcases k with k|k <;> by_cases heq : j=k <;>
        simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
    rwa [heN] at H
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt (Zz168 O i hacc hcol))
  let T := pairOutsideLoad O i
  have hT : (T+Tᴴ).PosSemidef :=
    Zz015 (A-1) B C D hD hN
  let cm := Zz021 ∘ pairEnds i
  let cn := Zz021 ∘ pairEnds (complementaryPair i)
  have ha (j k : Fin 2) :
      star ((A-1) k j)=if cm j=cm k then (A-1) j k else -(A-1) j k := by
    have H := hcol (pairEnds i j) (pairEnds i k)
    change star (A k j)=if cm j=cm k then A j k else -A j k at H
    by_cases h : j=k
    · subst k
      simp only [if_pos rfl] at H ⊢
      simp [Matrix.sub_apply,Matrix.one_apply,H,star_sub]
    · have h' : k≠j := Ne.symm h
      simp only [Matrix.sub_apply,Matrix.one_apply_ne h,Matrix.one_apply_ne h',sub_zero]
      exact H
  have hb (j k : Fin 2) :
      star (B k j)=if cn j=cm k then C j k else -C j k :=
    hcol (pairEnds (complementaryPair i) j) (pairEnds i k)
  have hc (j k : Fin 2) :
      star (C k j)=if cm j=cn k then B j k else -B j k :=
    hcol (pairEnds i j) (pairEnds (complementaryPair i) k)
  have hd (j k : Fin 2) :
      star (D k j)=if cn j=cn k then D j k else -D j k :=
    hcol (pairEnds (complementaryPair i) j) (pairEnds (complementaryPair i) k)
  have hform : Tᴴ=colourSignature cm*T*colourSignature cm :=
    Zz278 (A-1) B C D cm cn hD
      (Zz054 cm cm _ _ ha)
      (Zz054 cn cm C B hb)
      (Zz054 cm cn B C hc)
      (Zz054 cn cn D D hd)
  have hpar (j k : Fin 2) : star (T k j)=if cm j=cm k then T j k else -T j k := by
    change Tᴴ j k=_
    rw [hform,Zz055]
  have hdiag (j : Fin 2) : 0 ≤ T j j := by
    have H := hT.diag_nonneg (i:=j)
    have hh := hpar j j
    rw [if_pos rfl] at hh
    change 0 ≤ T j j+star (T j j) at H
    rw [hh] at H
    have Hre := (RCLike.nonneg_iff.mp H).1
    have Him := (RCLike.nonneg_iff.mp H).2
    change 0 ≤ (T j j+T j j).re at Hre
    change (T j j+T j j).im=0 at Him
    rw [Complex.add_re] at Hre
    rw [Complex.add_im] at Him
    apply RCLike.nonneg_iff.mpr
    constructor
    · change 0 ≤ (T j j).re
      linarith only [Hre]
    · change (T j j).im=0
      linarith only [Him]
  change PairLoadValid i T
  unfold PairLoadValid
  by_cases hi : i=0∨i=1
  · rw [if_pos hi]
    have hHerm : T.IsHermitian := by
      ext j k
      have hh : cm j=cm k := by
        rcases hi with rfl|rfl <;> fin_cases j <;> fin_cases k <;> decide
      exact (hpar j k).trans (if_pos hh)
    rw [hHerm.eq] at hT
    have HH := hT.smul (show 0 ≤ (1/2:ℝ) by norm_num)
    have he : (1/2:ℝ) • (T+T)=T := by
      ext j k
      simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
      ring
    rwa [he] at HH
  · rw [if_neg hi]
    have hh : cm 0≠cm 1 := by fin_cases i <;> simp_all [cm,Zz021,pairEnds]
    exact ⟨hdiag,(hpar 0 1).trans (if_neg hh)⟩
end Astra2.Zz001.Geometry.Zz007
end

end ClusterBaseC
