import BaseDPart8

namespace ClusterBaseD


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex Astra2.BenzenoidOneInterior
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- All internal weights remain ordered after an arbitrary positive
semidefinite outside two-terminal load is represented by the actual
degree-two center's two spokes, its phase, and one diagonal increment. -/
theorem good_loaded_sector_outside_compare {H : Finset Cell}
    {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hg : GoodLoadedBody (p.part i))
    (hawayC : awayFromCores (p.part i) (a,b,s))
    (hawayT : ∀ j,awayFromCores (p.part i) (terminal a b s j))
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0≤W u v)
    (hWle : ∀ u v,W u v≤W' u v)
    (R R' : Vertex → ℝ) (hR : ∀ u,1≤R u) (hRle : ∀ u,R u≤R' u)
    (hp : coreProtected (p.part i) W R)
    (hp' : coreProtected (p.part i) W' R')
    (hc0 : unloadedAt W R (a,b,s)) (ht0 : ∀ k,unloadedAt W R (terminal a b s k))
    (hc0' : unloadedAt W' R' (a,b,s)) (ht0' : ∀ k,unloadedAt W' R' (terminal a b s k))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    ((loadedSectorD p i θ W R t).det*(1+loadedSectorS p i θ W R t+T).det).re≤
    ((loadedSectorD p i (fun _ _=>0) W' R' t).det*
      (1+loadedSectorS p i (fun _ _=>0) W' R' t+alignedSamePort T).det).re := by
  classical
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  have hcU : c≠u := (terminal_ne_center a b s _).symm
  have hcV : c≠v := (terminal_ne_center a b s _).symm
  obtain ⟨α,β,d,φ,hα,hβ,hd,h00,h11,h01,h10⟩ :=
    two_port_psd_spoke_representation T (fun _=>hT.diag_nonneg)
      (hT.isHermitian.apply 0 1) (psd_two_offdiag_bound T hT)
  have hrep : spokeCorrection α β d φ=T := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [spokeCorrection,h00,h11,h01,h10]
  have hrep' : spokeCorrection α β d 0=alignedSamePort T := by
    have hab : ‖T 0 1‖=α*β := by
      rw [h01,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα hβ)]
      simp [phase,Complex.norm_exp,Complex.mul_re]
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [spokeCorrection,alignedSamePort,phase_zero,h00,h11,hab,Complex.star_def,Complex.conj_ofReal]
  let wF := centerSpokeWeight c u v α β t
  let rF := portLoadR u v 0 d
  let w := fun x y=>wF x y*W x y
  let w' := fun x y=>wF x y*W' x y
  let r := fun z=>rF z*R z
  let r' := fun z=>rF z*R' z
  let ψ := centerSpokePhase c u v φ θ
  have hws := centerSpokeWeight_symm c u v α β t
  have hwFn := centerSpokeWeight_nonneg c u v α β t hα hβ ht
  have hrF := portLoadR_ge_one u v 0 d le_rfl hd
  have hw (x y : Vertex) : w y x=w x y := by simp [w,wF,hws,hW]
  have hw' (x y : Vertex) : w' y x=w' x y := by simp [w',wF,hws,hW']
  have hwn (x y : Vertex) : 0≤w x y := mul_nonneg (hwFn x y) (hn x y)
  have hwle (x y : Vertex) : w x y≤w' x y :=
    mul_le_mul_of_nonneg_left (hWle x y) (hwFn x y)
  have hr (z : Vertex) : 1≤r z := one_le_mul_of_one_le_of_one_le (hrF z) (hR z)
  have hrle (z : Vertex) : r z≤r' z :=
    mul_le_mul_of_nonneg_left (hRle z) (zero_le_one.trans (hrF z))
  have hr' (z : Vertex) : 1≤r' z := (hr z).trans (hrle z)
  have hRp (z : Vertex) : 1≤R' z := (hR z).trans (hRle z)
  have hψ := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
  have prot (X : Vertex→Vertex→ℝ) (Y : Vertex→ℝ)
      (hX : coreProtected (p.part i) X Y) :
      coreProtected (p.part i) (fun x y=>wF x y*X x y) (fun z=>rF z*Y z) := by
    intro x y e h
    obtain ⟨hc,hm⟩ := hX x y e h
    obtain ⟨ha,hb⟩ := hawayC x y e h
    obtain ⟨hu,hu'⟩ := hawayT (sectorEnds i 0) x y e h
    obtain ⟨hv,hv'⟩ := hawayT (sectorEnds i 1) x y e h
    have preserve (z : Vertex) (hz : z≠c) (hzu : z≠u) (hzv : z≠v)
        (hpz : unloadedAt X Y z) : unloadedAt
          (fun x y=>wF x y*X x y) (fun z=>rF z*Y z) z := by
      have hh := centerSpoke_unloaded c u v α β t d z hz hzu hzv
      exact ⟨by simp [rF,hh.1,hpz.1],fun a=>by
        simp [wF,(hh.2 a).1,(hh.2 a).2,(hpz.2 a).1,(hpz.2 a).2]⟩
    exact ⟨preserve _ ha.symm hu.symm hv.symm hc,
      fun k=>preserve _ (hb k).symm (hu' k).symm (hv' k).symm (hm k)⟩
  have H := hg ψ hψ w w' hw hw' hwn hwle r r' hr hrle (prot W R hp) (prot W' R' hp') t ht
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (D : Vertex→ℝ) (hD : ∀ u,1≤D u) :
      0<(loadedShift (p.part i) f A D (Subtype.val : verts (p.part i)→Vertex) t).det := by
    -- The argument order below is the original physical loaded matrix.
    exact weightedShift_det_positive (loadedAdj (p.part i) f A Subtype.val) _
      (fun z=>by dsimp;linarith [hD z.val]) (fun z : verts (p.part i)=>z.val.2.2) s
      (loadedAdj_hermitian (p.part i) f hf A hA Subtype.val)
      (loadedAdj_same_color (p.part i) f A Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ w hw r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp) w' hw' r' hr').le] at H
  have h1 := loaded_weighted_sector_spoke_det p i θ hθ W R hW hR hc0 ht0 t α β d φ ht hd
  have h2 := loaded_weighted_sector_spoke_det p i (fun _ _=>0) (by simp) W' R'
    hW' hRp hc0' ht0' t α β d 0 ht hd
  dsimp only at h1 h2
  rw [hrep] at h1
  rw [hrep',centerSpokePhase_zero] at h2
  dsimp [ψ,w,w',r,r',wF,rF,c,u,v] at H
  rw [h1,h2] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

section

namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- A single actual sector replacement. The remaining sector matrices
stay unchanged; the new sector may be phase-rotated to align its present
outside Schur load. This operation does not require the other sectors to
be catacondensed or already compared. -/
theorem glued_core_replace_one (x : ℝ) (hx : 0≤x)
    (i : Fin 3) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hd : ∀ j,0≤d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      d i*(1+S i+T).det.re≤d' i*(1+S' i+alignedSamePort T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,R.PosSemidef ∧
      dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      (∏ j,d j)*(gluedCore x S).det.re≤
        (∏ j,Function.update d i (d' i) j)*
          (gluedCore x (Function.update S i R)).det.re := by
  classical
  let O := gluedCore x (Function.update S i 0)
  have hK : (O-1).PosSemidef := gluedCore_minus_one_psd x hx _
    (by
      intro j
      by_cases h : j=i
      · subst j
        simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
      · simpa [Function.update,h] using hS j)
  have hO : O.PosSemidef := by
    have H := hK.add Matrix.PosSemidef.one
    rw [sub_add_cancel] at H
    exact H
  have hdO : 0<O i i := by
    have H := hK.diag_nonneg (i:=i)
    change 0≤(O-1) i i at H
    simp only [Matrix.sub_apply,Matrix.one_apply,if_pos rfl] at H
    exact zero_lt_one.trans_le (sub_nonneg.mp H)
  let T := outsideT O i
  have hT := outsideT_psd O i hO.isHermitian hK
  obtain ⟨Q,hQ,hQ',hQT,hdata,hdet⟩ := align_same_port_similarity T hT.isHermitian
  let R := Qᴴ*S' i*Q
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hR : R.PosSemidef := (hS' i).conjTranspose_mul_mul_same Q
  have hdataR : dataOf (d' i) R=dataOf (d' i) (S' i) := hdata _ _
  have hsplit : gluedCore x S=O+terminalBlockLift i (S i) := by
    have H := gluedCore_update x S i (S i)
    simpa [Function.update_eq_self,O] using H
  have hsplit' : gluedCore x Ss=O+terminalBlockLift i R := gluedCore_update x S i R
  have hdre : 0≤(O i i).re := (RCLike.pos_iff.mp hdO).1.le
  have hb : (O i i).im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (gluedCore x S).det.re=(O i i).re*(1+S i+T).det.re := by
    rw [hsplit,outsideT_factor O i hO.isHermitian hdO]
    simp [T,Complex.mul_re,hb]
  have hf' : (gluedCore x Ss).det.re=(O i i).re*(1+S' i+alignedSamePort T).det.re := by
    rw [hsplit',outsideT_factor O i hO.isHermitian hdO,←hdet (S' i)]
    simp [T,Complex.mul_re,hb]
  have hprod (f : Fin 3→ℝ) (v : ℝ) :
      ∏ j,Function.update f i v j=(∏ j∈Finset.univ.erase i,f j)*v := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hpd : (∏ j,d j)=(∏ j∈Finset.univ.erase i,d j)*d i := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hpds : (∏ j,ds j)=(∏ j∈Finset.univ.erase i,d j)*d' i := hprod d _
  have hP : 0≤∏ j∈Finset.univ.erase i,d j := Finset.prod_nonneg (fun _ _=>hd _)
  have hfirst : (∏ j,d j)*(gluedCore x S).det.re≤
      (∏ j,ds j)*(gluedCore x Ss).det.re := by
    rw [hpd,hpds,hf,hf']
    have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hdre)
    calc
      _=( (∏ j∈Finset.univ.erase i,d j)*(O i i).re)*
          (d i*(1+S i+T).det.re) := by ring
      _≤((∏ j∈Finset.univ.erase i,d j)*(O i i).re)*
          (d' i*(1+S' i+alignedSamePort T).det.re) := H
      _=_ := by ring
  exact ⟨R,hR,hdataR,hfirst⟩

/-- Three successive genuine sector replacements followed by a single
alignment comparison. The only required local inequality is domination
for each arbitrary outside positive-semidefinite two-port matrix. -/
theorem glued_core_compare_all_loaded (x : ℝ) (hx : 0≤x)
    (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hV' : ∀ j,(dataOf (d' j) (S' j)).Valid x)
    (hd : ∀ j,0≤d j) (hd' : ∀ j,0≤d' j)
    (hsgn : ∀ j,S' j 0 1≤0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),T.PosSemidef →
      d i*(1+S i+T).det.re≤d' i*(1+S' i+alignedSamePort T).det.re) :
    (∏ j,d j)*(gluedCore x S).det.re≤
      (∏ j,d' j)*(gluedCore x S').det.re := by
  classical
  obtain ⟨R0,hR0,hdata0,h0⟩ := glued_core_replace_one x hx 0 d d' S S' hS hS' hd (hmid 0)
  let d0 := Function.update d 0 (d' 0)
  let S0 := Function.update S 0 R0
  have hd0 (j : Fin 3) : 0≤d0 j := by
    by_cases h : j=0
    · subst j;simpa [d0] using hd' 0
    · simpa [d0,Function.update,h] using hd j
  have hS0 (j : Fin 3) : (S0 j).PosSemidef := by
    by_cases h : j=0
    · subst j;simpa [S0] using hR0
    · simpa [S0,Function.update,h] using hS j
  have hm1 (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      d0 1*(1+S0 1+T).det.re≤d' 1*(1+S' 1+alignedSamePort T).det.re := by
    simpa [d0,S0,Function.update] using hmid 1 T hT
  obtain ⟨R1,hR1,hdata1,h1⟩ := glued_core_replace_one x hx 1 d0 d' S0 S' hS0 hS' hd0 hm1
  let d1 := Function.update d0 1 (d' 1)
  let S1 := Function.update S0 1 R1
  have hd1 (j : Fin 3) : 0≤d1 j := by
    by_cases h : j=1
    · subst j;simpa [d1] using hd' 1
    · simpa [d1,Function.update,h] using hd0 j
  have hS1 (j : Fin 3) : (S1 j).PosSemidef := by
    by_cases h : j=1
    · subst j;simpa [S1] using hR1
    · simpa [S1,Function.update,h] using hS0 j
  have hm2 (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      d1 2*(1+S1 2+T).det.re≤d' 2*(1+S' 2+alignedSamePort T).det.re := by
    simpa [d1,d0,S1,S0,Function.update] using hmid 2 T hT
  obtain ⟨R2,hR2,hdata2,h2⟩ := glued_core_replace_one x hx 2 d1 d' S1 S' hS1 hS' hd1 hm2
  let d2 := Function.update d1 2 (d' 2)
  let S2 := Function.update S1 2 R2
  have hd2 : d2=d' := by
    funext j
    fin_cases j <;> simp [d2,d1,d0,Function.update]
  have hS2 (j : Fin 3) : (S2 j).PosSemidef := by
    fin_cases j
    · simpa [S2,S1,S0,Function.update] using hR0
    · simpa [S2,S1,S0,Function.update] using hR1
    · simpa [S2,S1,S0,Function.update] using hR2
  have hdata (j : Fin 3) : dataOf (d2 j) (S2 j)=dataOf (d' j) (S' j) := by
    rw [hd2]
    fin_cases j
    · simpa [S2,S1,S0,Function.update] using hdata0
    · simpa [S2,S1,S0,Function.update] using hdata1
    · simpa [S2,S1,S0,Function.update] using hdata2
  have hlast := glued_core_comparison x d2 d' S2 S' hx hS2 hS'
    (fun j=>by rw [hdata];exact hV' j) hV' hsgn (fun j=>by
      rw [hdata]
      exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩)
  exact h0.trans (h1.trans (h2.trans hlast))

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

/-- Assembly at one selected edge-isolated full triangle. The other
full triangles in each sector may have arbitrarily many shared edges;
only the selected core and its own terminal star must be safe. -/
theorem good_loaded_selected_core_join (H : Finset Cell)
    (a b : ℤ) (s : Bool) (hp : selectedEdgeDisjoint H (a,b,s))
    (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H)
    (hg : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hWle R R' hR hRle hprot hprot' t ht
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hWle u v)
  have hR' (u : Vertex) : 1≤R' u := (hR u).trans (hRle u)
  obtain ⟨hc,hm⟩ := hprot a b s htri
  obtain ⟨hc',hm'⟩ := hprot' a b s htri
  have hsub (i : Fin 3) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  let D := fun j=>SharedCase.loadedSectorD p j ψ W R t
  let D' := fun j=>SharedCase.loadedSectorD p j θ₀ W' R' t
  let S := fun j=>SharedCase.loadedSectorS p j ψ W R t
  let S' := fun j=>SharedCase.loadedSectorS p j θ₀ W' R' t
  have hD (j : Fin 3) : 0<(D j).det :=
    SharedCase.loadedSectorD_pos p j ψ hψ W hW R hR t
  have hD' (j : Fin 3) : 0<(D' j).det :=
    SharedCase.loadedSectorD_pos p j θ₀ hθ₀ W' hW' R' hR' t
  have hV (j : Fin 3) := SharedCase.loadedSector_valid p j ψ hψ W hW R hR t
  have hV' (j : Fin 3) := SharedCase.loadedSector_valid p j θ₀ hθ₀ W' hW' R' hR' t
  have Hmid (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      ((D i).det*(1+S i+T).det).re≤((D' i).det*(1+S' i+alignedSamePort T).det).re := by
    obtain ⟨ha,hb⟩ := selected_partition_stars_away H a b s hp htri p i
    exact SharedCase.good_loaded_sector_outside_compare p i (hg i) ha hb ψ hψ
      W W' hW hW' hn hWle R R' hR hRle (protected_restrict (hsub i) W R hprot)
      (protected_restrict (hsub i) W' R' hprot') hc hm hc' hm' t ht T hT
  have hmid0 (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      ((D' i).det*(1+S' i+T).det).re≤((D' i).det*(1+S' i+alignedSamePort T).det).re := by
    obtain ⟨ha,hb⟩ := selected_partition_stars_away H a b s hp htri p i
    exact SharedCase.good_loaded_sector_outside_compare p i (hg i) ha hb θ₀ hθ₀
      W' W' hW' hW' hn' (fun _ _=>le_rfl) R' R' hR' (fun _=>le_rfl)
      (protected_restrict (hsub i) W' R' hprot') (protected_restrict (hsub i) W' R' hprot')
      hc' hm' hc' hm' t ht T hT
  have hsign (i : Fin 3) : S' i 0 1≤0 := by
    have H := shared_body_zero_sign_of_comparison (D' i).det (hD' i)
      (S' i) (hV' i).1 (t^2) (pow_pos ht 2) (hmid0 i)
    rw [H]
    exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg _)
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (P : Vertex→ℝ) (hP : ∀ u,1≤P u) :
      0<(loadedShift H f A P (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H f A Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts H=>z.val.2.2) s
      (loadedAdj_hermitian H f hf A hA Subtype.val)
      (loadedAdj_same_color H f A Subtype.val) t
  rw [←loadedShift_gauge_det H θ W R (a,b,s) Subtype.val t]
  change ‖(loadedShift H ψ W R Subtype.val t).det‖≤‖(loadedShift H θ₀ W' R' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' R' hR').le,
    SharedCase.loaded_full_physical_det_factorization p ψ hψ hψg W hW R hR hc hm t,
    SharedCase.loaded_full_physical_det_factorization p θ₀ hθ₀ hθ₀g W' hW' R' hR' hc' hm' t]
  change ((∏ j,(D j).det)*(gluedCore (t^2) S).det).re≤
    ((∏ j,(D' j).det)*(gluedCore (t^2) S').det).re
  have hprod (F : Fin 3→ℂ) (hF : ∀ j,0<F j) :
      ∏ j,F j=((∏ j,(F j).re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    exact real_of_complex_nonneg _ (hF j).le
  rw [hprod (fun j=>(D j).det) hD,hprod (fun j=>(D' j).det) hD']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_compare_all_loaded (t^2) (sq_nonneg t)
  · intro j;exact (hV j).1
  · intro j;exact (hV' j).1
  · intro j;exact (hV' j).2
  · intro j;exact (RCLike.pos_iff.mp (hD j)).1.le
  · intro j;exact (RCLike.pos_iff.mp (hD' j)).1.le
  · exact hsign
  · intro j T hT
    have H := Hmid j T hT
    have h1 : (D j).det.im=0 := (RCLike.pos_iff.mp (hD j)).2
    have h2 : (D' j).det.im=0 := (RCLike.pos_iff.mp (hD' j)).2
    simp only [Complex.mul_re,h1,h2,zero_mul,sub_zero] at H
    exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

/-- Assembly at a selected full triangle, where all three sectors may
contain arbitrarily many other full triangles. Every recursive sector
retains its own protected original center/terminal stars. -/
theorem good_loaded_edgeDisjoint_join (H : Finset Cell)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H)
    (hg : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hWle R R' hR hRle hprot hprot' t ht
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hWle u v)
  have hR' (u : Vertex) : 1≤R' u := (hR u).trans (hRle u)
  obtain ⟨hc,hm⟩ := hprot a b s htri
  obtain ⟨hc',hm'⟩ := hprot' a b s htri
  have hsub (i : Fin 3) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  let D := fun j=>SharedCase.loadedSectorD p j ψ W R t
  let D' := fun j=>SharedCase.loadedSectorD p j θ₀ W' R' t
  let S := fun j=>SharedCase.loadedSectorS p j ψ W R t
  let S' := fun j=>SharedCase.loadedSectorS p j θ₀ W' R' t
  have hD (j : Fin 3) : 0<(D j).det :=
    SharedCase.loadedSectorD_pos p j ψ hψ W hW R hR t
  have hD' (j : Fin 3) : 0<(D' j).det :=
    SharedCase.loadedSectorD_pos p j θ₀ hθ₀ W' hW' R' hR' t
  have hV (j : Fin 3) := SharedCase.loadedSector_valid p j ψ hψ W hW R hR t
  have hV' (j : Fin 3) := SharedCase.loadedSector_valid p j θ₀ hθ₀ W' hW' R' hR' t
  have Hmid (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      ((D i).det*(1+S i+T).det).re≤((D' i).det*(1+S' i+alignedSamePort T).det).re := by
    obtain ⟨ha,hb⟩ := edgeDisjoint_partition_stars_away H hp a b s htri p i
    exact SharedCase.good_loaded_sector_outside_compare p i (hg i) ha hb ψ hψ
      W W' hW hW' hn hWle R R' hR hRle (protected_restrict (hsub i) W R hprot)
      (protected_restrict (hsub i) W' R' hprot') hc hm hc' hm' t ht T hT
  have hmid0 (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      ((D' i).det*(1+S' i+T).det).re≤((D' i).det*(1+S' i+alignedSamePort T).det).re := by
    obtain ⟨ha,hb⟩ := edgeDisjoint_partition_stars_away H hp a b s htri p i
    exact SharedCase.good_loaded_sector_outside_compare p i (hg i) ha hb θ₀ hθ₀
      W' W' hW' hW' hn' (fun _ _=>le_rfl) R' R' hR' (fun _=>le_rfl)
      (protected_restrict (hsub i) W' R' hprot') (protected_restrict (hsub i) W' R' hprot')
      hc' hm' hc' hm' t ht T hT
  have hsign (i : Fin 3) : S' i 0 1≤0 := by
    have H := shared_body_zero_sign_of_comparison (D' i).det (hD' i)
      (S' i) (hV' i).1 (t^2) (pow_pos ht 2) (hmid0 i)
    rw [H]
    exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg _)
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (P : Vertex→ℝ) (hP : ∀ u,1≤P u) :
      0<(loadedShift H f A P (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H f A Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts H=>z.val.2.2) s
      (loadedAdj_hermitian H f hf A hA Subtype.val)
      (loadedAdj_same_color H f A Subtype.val) t
  rw [←loadedShift_gauge_det H θ W R (a,b,s) Subtype.val t]
  change ‖(loadedShift H ψ W R Subtype.val t).det‖≤‖(loadedShift H θ₀ W' R' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' R' hR').le,
    SharedCase.loaded_full_physical_det_factorization p ψ hψ hψg W hW R hR hc hm t,
    SharedCase.loaded_full_physical_det_factorization p θ₀ hθ₀ hθ₀g W' hW' R' hR' hc' hm' t]
  change ((∏ j,(D j).det)*(gluedCore (t^2) S).det).re≤
    ((∏ j,(D' j).det)*(gluedCore (t^2) S').det).re
  have hprod (F : Fin 3→ℂ) (hF : ∀ j,0<F j) :
      ∏ j,F j=((∏ j,(F j).re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    exact real_of_complex_nonneg _ (hF j).le
  rw [hprod (fun j=>(D j).det) hD,hprod (fun j=>(D' j).det) hD']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_compare_all_loaded (t^2) (sq_nonneg t)
  · intro j;exact (hV j).1
  · intro j;exact (hV' j).1
  · intro j;exact (hV' j).2
  · intro j;exact (RCLike.pos_iff.mp (hD j)).1.le
  · intro j;exact (RCLike.pos_iff.mp (hD' j)).1.le
  · exact hsign
  · intro j T hT
    have H := Hmid j T hT
    have h1 : (D j).det.im=0 := (RCLike.pos_iff.mp (hD j)).2
    have h2 : (D' j).det.im=0 := (RCLike.pos_iff.mp (hD' j)).2
    simp only [Complex.mul_re,h1,h2,zero_mul,sub_zero] at H
    exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix

/-- Every benzenoid with pairwise edge-disjoint complete dual triangles,
regardless of the number of such triangles or of shared cells. The chosen
full triangle splits into three strictly smaller actual benzenoids;
the strong weighted determinant induction uses the true Schur assembly. -/
theorem good_body_of_edgeDisjoint_cores (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : edgeDisjointCores H) : GoodLoadedBody H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hfull : ∃ u : Vertex,cellsOf u⊆H
    · obtain ⟨⟨a,b,s⟩,ho⟩ := hfull
      obtain ⟨p,hp'⟩ := edgeDisjoint_actual_sector_partition H hB hp a b s ho
      apply good_loaded_edgeDisjoint_join H hp a b s ho p
      intro i
      have hsub : p.part i⊆H := fun c hc=>(p.cover c).mpr ⟨i,hc⟩
      have hss : p.part i⊂H := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun e=>by have HH := (hp' i).2.2;rw [e] at HH;exact (lt_irrefl _ HH)⟩
      exact ih _ hss (hp' i).1 (hp' i).2.1
    · have hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2 := by
        intro v hv
        by_contra hn
        have hle : (cellsOf v).card≤(cellsOf v∩H).card := by rw [cells_card];omega
        have he : cellsOf v∩H=cellsOf v := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
        exact hfull ⟨v,he ▸ Finset.inter_subset_right⟩
      exact good_cata_body H hB hcata

lemma unweighted_loaded_eq_physical (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (t : ℝ) :
    loadedShift H θ (fun _ _=>1) (fun _=>1) (Subtype.val : verts H→Vertex) t=
      physicalShift H θ (Subtype.val : verts H→Vertex) t := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  ext i j
  simp [WeightedDet.weightedPhaseMatrix]

/-- Every actual benzenoid whose complete dual triangles are pairwise
edge-disjoint (allowing shared cells) maximizes its physical Hückel energy at zero flux, with
no bound on the number, sizes, or separation of the triangles. -/
theorem edgeDisjoint_cores_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : edgeDisjointCores H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  let W : Vertex → Vertex → ℝ := fun _ _=>1
  let r : Vertex → ℝ := fun _=>1
  have hc : coreProtected H W r := by
    intro a b s he
    exact ⟨by simp [unloadedAt,W,r],fun _=>by simp [unloadedAt,W,r]⟩
  have Hgood := good_body_of_edgeDisjoint_cores H hB hp
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift,←unweighted_loaded_eq_physical,←unweighted_loaded_eq_physical]
    exact Hgood θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
      (by simp) r r (by simp [r]) (by simp) hc hc _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- No complete elementary triangle straddles the unique physical dual
bridge between its two original cell regions. -/
theorem full_triangle_one_bridge_side {H L R : Finset Cell} (hunion : L∪R=H)
    (hdisj : Disjoint L R) (x y : Cell) (hx : x∈L) (hy : y∈R)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d→c=x∧d=y)
    (w : Vertex) (hw : cellsOf w⊆H) :
    cellsOf w⊆L∨cellsOf w⊆R := by
  exact Astra2.BenzenoidCoreCombinatorics.three_clique_one_bridge_side
    cellGraph H L R (cellsOf w) hunion hdisj hw (cells_card w)
    (fun c hc d hd hne=>sector_cells_adj hc hd hne) x y hx hy hcross

lemma complete_center_terminal_edge_general {L : Finset Cell} {a b : ℤ} {s : Bool}
    (ho : cellsOf (a,b,s)⊆L) (k : Fin 3) : IsEdge L (a,b,s) (terminal a b s k) := by
  obtain ⟨i,hi⟩ := exists_ne k
  have he := (core_center_neighbors a b s i (terminal a b s k)).mpr ⟨k,hi,rfl⟩
  have hm : coreCells a b s i∈cellsOf (a,b,s) := by
    rw [←coreCells_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hn,hc,c,hci,hcs⟩ := he
  rw [Finset.mem_singleton] at hcs
  exact ⟨hn,hc,c,hci,ho (hcs.symm ▸ hm)⟩

/-- Every shared physical port of a genuine dual bridge is away from
every complete physical center and terminal in either side. Unlike
the earlier disjoint-core argument, this requires no assumption about
how the full triangles share cells within the original regions. -/
theorem shared_bridge_port_away_general {H L R : Finset Cell}
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (x y : Cell) (hx : x∈L) (hy : y∈R)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d→c=x∧d=y)
    (u : Vertex) (huR : u∈verts R) : awayFromCores L u := by
  intro a b s ho
  have hnotleft := shared_not_side_triple L R hdisj u huR
  have hn : u≠(a,b,s) := fun h=>hnotleft (h.symm ▸ ho)
  refine ⟨hn,?_⟩
  intro k hk
  have he : IsEdge L (a,b,s) u := hk.symm ▸ complete_center_terminal_edge_general ho k
  have hu : cellsOf u⊆H := shared_neighbor_of_triple_is_original_triple H L R hunion hdisj _ u ho huR he
  rcases full_triangle_one_bridge_side hunion hdisj x y hx hy hcross u hu with hL|hR
  · exact hnotleft hL
  · obtain ⟨_,_,c,hc,hcL⟩ := he
    exact Finset.disjoint_left.mp hdisj hcL (hR (Finset.mem_inter.mp hc).2)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- An adjacent full pair is physically isolated in the graph of full
cell triangles sharing any cell. Other cores may share cells with one
another, so the no-adjacent-pair class is not artificially restricted. -/
def isolatedAdjacentPairs (H : Finset Cell) : Prop :=
  ∀ u v w : Vertex,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    lace u v → w≠u → w≠v → Disjoint (cellsOf w) (cellsOf u∪cellsOf v)

lemma isolatedAdjacentPairs_restrict {S H : Finset Cell} (hle : S⊆H)
    (h : isolatedAdjacentPairs H) : isolatedAdjacentPairs S :=
  fun u v w hu hv hw hl hwu hwv=>h u v w (hu.trans hle) (hv.trans hle) (hw.trans hle) hl hwu hwv

/-- The two coordinate sums identify the three incident cells' original
lattice vertex; no distinct full vertices have the same cell triangle. -/
lemma actual_cell_coordinate_lower (a b : ℤ) (s : Bool) {z : Cell}
    (hz : z∈cellsOf (a,b,s)) : a≤z.1 ∧ b≤z.2 := by
  cases s <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hz
  all_goals rcases hz with rfl|rfl|rfl <;> simp <;> omega

lemma actual_cellsOf_injective : Function.Injective cellsOf := by
  intro u v e
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨c,d,t⟩
  have ha : (a,b+1)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hb : (a+1,b)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hc : (c,d+1)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hd : (c+1,d)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hca := (actual_cell_coordinate_lower c d t (e ▸ ha)).1
  have hdb := (actual_cell_coordinate_lower c d t (e ▸ hb)).2
  have hac := (actual_cell_coordinate_lower a b s (e.symm ▸ hc)).1
  have hbd := (actual_cell_coordinate_lower a b s (e.symm ▸ hd)).2
  have E1 : c=a := by omega
  have E2 : d=b := by omega
  subst c d
  cases s <;> cases t
  · rfl
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [←e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · rfl

lemma actual_distinct_cells_inter_le_two (u v : Vertex) (hne : u≠v) :
    (cellsOf u∩cellsOf v).card≤2 := by
  have hle := Finset.card_le_card (Finset.inter_subset_left :
    cellsOf u∩cellsOf v⊆cellsOf u)
  rw [cells_card] at hle
  by_contra hn
  have he : (cellsOf u∩cellsOf v).card=3 := by omega
  have hu : cellsOf u∩cellsOf v=cellsOf u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [he,cells_card])
  have hv : cellsOf u∩cellsOf v=cellsOf v :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [he,cells_card])
  exact hne (actual_cellsOf_injective (hu.symm.trans hv))

lemma no_full_adjacent_pair_edgeDisjoint (H : Finset Cell)
    (h : ¬∃ u v : Vertex,cellsOf u⊆H ∧ cellsOf v⊆H ∧ lace u v) :
    edgeDisjointCores H := by
  intro u v hu hv hne
  have hle := actual_distinct_cells_inter_le_two u v hne
  by_contra hn
  exact h ⟨u,v,hu,hv,⟨hne,by omega⟩⟩

/-- The original dual boundary of an isolated adjacent-triangle pair
contains a genuine bridge whenever another complete triangle exists.
Each original simple cycle edge belongs to a full triangle; no such
triangle can cross this selected pair's cell support. -/
theorem isolated_pair_has_bridge (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : isolatedAdjacentPairs H) (u v w : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hw : cellsOf w⊆H)
    (hl : lace u v) (hwu : w≠u) (hwv : w≠v) :
    ∃ x y : ↑(H:Set Cell),(cellGraph.induce (H:Set Cell)).Adj x y ∧
      (cellGraph.induce (H:Set Cell)).IsBridge s(x,y) := by
  classical
  let G := cellGraph.induce (H:Set Cell)
  let A : Set ↑(H:Set Cell) := {c | c.val∈cellsOf u∪cellsOf v}
  have hdis := hp u v w hu hv hw hl hwu hwv
  obtain ⟨c,hc⟩ : (cellsOf u).Nonempty := Finset.card_pos.mp (by rw [cells_card];decide)
  obtain ⟨d,hd⟩ : (cellsOf w).Nonempty := Finset.card_pos.mp (by rw [cells_card];decide)
  let x₀ : ↑(H:Set Cell) := ⟨c,hu hc⟩
  let y₀ : ↑(H:Set Cell) := ⟨d,hw hd⟩
  have hx₀ : x₀∈A := Finset.mem_union.mpr (Or.inl hc)
  have hy₀ : y₀∉A := fun h=>Finset.disjoint_left.mp hdis hd h
  obtain ⟨p,hpPath⟩ := hB.2.1.exists_isPath x₀ y₀
  obtain ⟨x,y,hx,hy,hxy,_⟩ := Astra2.BenzenoidSeparated.crossing_edge G A p hx₀ hy₀
  refine ⟨x,y,hxy,?_⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hxy)).mpr
  intro z C hC he
  have hadj := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  obtain ⟨q,hq,hqx,hqy⟩ := dual_cycle_edge_has_full_triangle H hB C hC x y hadj
  by_cases hqu : q=u
  · exact hy (Finset.mem_union.mpr (Or.inl (hqu ▸ hqy)))
  by_cases hqv : q=v
  · exact hy (Finset.mem_union.mpr (Or.inr (hqv ▸ hqy)))
  exact Finset.disjoint_left.mp (hp u v q hu hv hq hl hqu hqv) hqx hx

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix

/-- At most one unordered adjacent pair of full physical centers.
There can be arbitrarily many other full triangles, and these can
share one occupied cell with the adjacent pair or one another. -/
def atMostOneAdjacentPair (H : Finset Cell) : Prop :=
  ∀ u v x y : Vertex,
    cellsOf u⊆H → cellsOf v⊆H → cellsOf x⊆H → cellsOf y⊆H →
    lace u v → lace x y → (x=u∧y=v)∨(x=v∧y=u)

lemma atMostOneAdjacentPair_restrict {S H : Finset Cell} (hle : S⊆H)
    (hp : atMostOneAdjacentPair H) : atMostOneAdjacentPair S :=
  fun u v x y hu hv hx hy h1 h2=>
    hp u v x y (hu.trans hle) (hv.trans hle) (hx.trans hle) (hy.trans hle) h1 h2

/-- Peel any selected full triangle isolated along its three sides.
The actual connected sectors may retain the adjacent pair with any
number of other full triangles. If no such selected triangle remains,
there are either no adjacent pairs or exactly the one weighted pair
already covered by the strong protected-body comparison. -/
theorem good_body_of_at_most_one_adjacent_pair (H : Finset Cell)
    (hB : IsBenzenoid H) (hp : atMostOneAdjacentPair H) : GoodLoadedBody H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hsingle : ∃ w : Vertex,cellsOf w⊆H ∧ selectedEdgeDisjoint H w
    · obtain ⟨⟨a,b,s⟩,htri,hiso⟩ := hsingle
      obtain ⟨p,hpPart⟩ := selected_core_actual_sector_partition H hB a b s htri hiso
      have hgood (i : Fin 3) : GoodLoadedBody (p.part i) := by
        have hsub : p.part i⊆H := fun c hc=>(p.cover c).mpr ⟨i,hc⟩
        have hss : p.part i⊂H := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub,fun e=>by have h := (hpPart i).2;rw [e] at h;omega⟩
        exact ih (p.part i) hss (hpPart i).1 (atMostOneAdjacentPair_restrict hsub hp)
      exact good_loaded_selected_core_join H a b s hiso htri p hgood
    · by_cases hpair : ∃ u v : Vertex,cellsOf u⊆H ∧ cellsOf v⊆H ∧ lace u v
      · obtain ⟨u,v,hu,hv,hlace⟩ := hpair
        have huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v := by
          intro w hw
          by_contra hn
          apply hsingle
          refine ⟨w,hw,?_⟩
          intro x hx hne
          have hc := actual_distinct_cells_inter_le_two w x hne
          by_contra hc'
          have hl : lace w x := ⟨hne,by omega⟩
          rcases hp u v w x hu hv hw hx hlace hl with H1|H2
          · exact hn (Or.inl H1.1)
          · exact hn (Or.inr H2.1)
        exact good_two_adjacent_body H hB u v hu hv hlace huniq
      · exact good_body_of_edgeDisjoint_cores H hB (no_full_adjacent_pair_edgeDisjoint H hpair)

/-- Original zero-flux Hückel-energy comparison in the arbitrary-size
at-most-one-adjacent-pair family, with no restriction on sharing cells
with that pair. This is a prospective full proof until the new selected
core geometric and weighted dependencies have actual Lean verdicts. -/
theorem at_most_one_adjacent_pair_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : atMostOneAdjacentPair H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  let W : Vertex → Vertex → ℝ := fun _ _=>1
  let r : Vertex → ℝ := fun _=>1
  have hc : coreProtected H W r := by
    intro a b s he
    exact ⟨by simp [unloadedAt,W,r],fun _=>by simp [unloadedAt,W,r]⟩
  have Hgood := good_body_of_at_most_one_adjacent_pair H hB hp
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift,←unweighted_loaded_eq_physical,←unweighted_loaded_eq_physical]
    exact Hgood θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
      (by simp) r r (by simp [r]) (by simp) hc hc _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix

/-- In the actual dual elementary-triangle adjacency graph, every
full triangle has at most one neighboring full triangle across an
edge. Different adjacent pairs may share occupied original cells. -/
def coreAdjacencyIsMatching (H : Finset Cell) : Prop :=
  ∀ u v : Vertex,cellsOf u⊆H → cellsOf v⊆H → lace u v →
    locallyIsolatedPair H u v

lemma coreAdjacencyIsMatching_restrict {S H : Finset Cell} (hle : S⊆H)
    (hp : coreAdjacencyIsMatching H) : coreAdjacencyIsMatching S := by
  intro u v hu hv hl w hw hwu hwv
  exact hp u v (hu.trans hle) (hv.trans hle) hl w (hw.trans hle) hwu hwv

/-- Strong weighted comparison for arbitrary-size physical regions
whose complete dual elementary triangles form a matching under
edge adjacency. A selected adjacent pair splits the region into
genuine strictly smaller hole-free regions; each inherits the
condition even when several distinct pairs share original cells. -/
theorem good_body_of_adjacent_matching (H : Finset Cell)
    (hB : IsBenzenoid H) (hp : coreAdjacencyIsMatching H) : GoodLoadedBody H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hpair : ∃ u v : Vertex,cellsOf u⊆H ∧ cellsOf v⊆H ∧ lace u v
    · obtain ⟨u,v,hu,hv,hl⟩ := hpair
      have orient (a b : ℤ) (o : Fin 3)
          (hu' : cellsOf (a,b,true)⊆H) (hv' : cellsOf (pairLower a b o)⊆H) :
          GoodLoadedBody H := by
        have hloc := hp (a,b,true) (pairLower a b o) hu' hv' (pair_lace_centers a b o)
        obtain ⟨p,hpart⟩ := selected_pair_actual_root_partition H hB a b o hu' hv' hloc
        have hgood (i : Fin 4) : GoodLoadedBody (p.part i) := by
          have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
          have hss : p.part i⊂H := Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub,fun e=>by have h := (hpart i).2;rw [e] at h;omega⟩
          exact ih (p.part i) hss (hpart i).1 (coreAdjacencyIsMatching_restrict hsub hp)
        exact good_loaded_selected_pair_join a b o hu' hv' hloc p hgood
      have applyUp (a b : ℤ) (w : Vertex) (ha : cellsOf (a,b,true)⊆H)
          (hw : cellsOf w⊆H) (hl : lace (a,b,true) w) : GoodLoadedBody H := by
        rcases (lace_up a b w).mp hl with rfl|rfl|rfl
        · exact orient a b 0 ha hw
        · exact orient a b 1 ha hw
        · exact orient a b 2 ha hw
      obtain ⟨a,b,t⟩ := u
      cases t
      · rcases (lace_down a b v).mp hl with rfl|rfl|rfl
        · exact applyUp a b (a,b,false) hv hu (lace_symm hl)
        · exact applyUp a (b+1) (a,b,false) hv hu (lace_symm hl)
        · exact applyUp (a+1) b (a,b,false) hv hu (lace_symm hl)
      · exact applyUp a b v hu hv hl
    · exact good_body_of_edgeDisjoint_cores H hB (no_full_adjacent_pair_edgeDisjoint H hpair)

/-- Original trace-energy comparison, with no bound on size or on
the number of adjacent pairs. The graph of full triangle adjacency
must be a matching; more complicated adjacent clusters are excluded. -/
theorem adjacent_matching_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : coreAdjacencyIsMatching H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0) := by
  let W : Vertex → Vertex → ℝ := fun _ _=>1
  let r : Vertex → ℝ := fun _=>1
  have hc : coreProtected H W r := by
    intro a b s he
    exact ⟨by simp [unloadedAt,W,r],fun _=>by simp [unloadedAt,W,r]⟩
  have Hgood := good_body_of_adjacent_matching H hB hp
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift,←unweighted_loaded_eq_physical,←unweighted_loaded_eq_physical]
    exact Hgood θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
      (by simp) r r (by simp [r]) (by simp) hc hc _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/- Genuine original physical lattice automorphisms, with both exact
cell and physical vertex maps. -/
namespace TripleLattice

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
  right_inv c := by rcases c with ⟨a, b⟩; simp <;> omega

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega





structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d

def ident : Auto := ⟨Equiv.refl _,Equiv.refl _,by simp,by simp⟩
def swap : Auto := ⟨swapCell,swapVert,cellsOf_swap,cellAdj_swap⟩
def shear : Auto := ⟨shearCell,shearVert,cellsOf_shear,cellAdj_shear⟩
def flip : Auto := ⟨flipCell,flipVert,cellsOf_flip,cellAdj_flip⟩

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

lemma Auto.vert_mem_image_iff (e : Auto) (C : Finset Vertex) (v : Vertex) :
    e.vert v ∈ C.image e.vert ↔ v∈C := by
  simp [Finset.mem_image,e.vert.injective.eq_iff]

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

lemma Auto.edge_iff (e : Auto) (H : Finset Cell) (u v : Vertex) :
    IsEdge (H.image e.cell) (e.vert u) (e.vert v) ↔ IsEdge H u v := by
  unfold IsEdge
  rw [e.inter_card,e.vert.injective.ne_iff,e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective]
  constructor
  · rintro ⟨hne,hcard,c,hc,hH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨hne,hcard,d,hd,(e.mem_image_iff H d).mp hH⟩
  · rintro ⟨hne,hcard,c,hc,hH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hH⟩

lemma Auto.verts_iff (e : Auto) (H : Finset Cell) (u : Vertex) :
    e.vert u∈verts (H.image e.cell) ↔ u∈verts H := by
  rw [vert_iff,vert_iff,e.cells]
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨d,hd,(e.mem_image_iff (cellsOf u) d).mp hu⟩
  · rintro ⟨c,hc,hu⟩
    exact ⟨e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hu⟩

end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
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

/-- The selected three actual adjacent full triangle centers form the
path endpoint–middle–endpoint, in that order. The original unloaded
physical center block retains the identity masses. -/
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

/-- The four real outer ports incident to the two endpoints, followed
by the fifth outer port of the middle full triangle. -/
def triplePortCenterIndex (j : Fin 5) : Fin 3 := ![0,0,2,2,1] j

noncomputable def centerTripleTerminalB (t : ℝ) : Matrix (Fin 5) (Fin 3) ℂ :=
  fun i j => if triplePortCenterIndex i=j then Complex.I*(t:ℂ) else 0
noncomputable def centerTripleTerminalC (t : ℝ) : Matrix (Fin 3) (Fin 5) ℂ :=
  fun i j => if triplePortCenterIndex j=i then Complex.I*(t:ℂ) else 0

noncomputable def centerTripleContribution (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => (t:ℂ)^2*centerTripleInverse t (triplePortCenterIndex i) (triplePortCenterIndex j)

/-- Actual three-center Schur elimination, including the negative
same-colour cross-coupling between different endpoint centers. -/
theorem centerTriple_schur (t : ℝ) :
    -(centerTripleTerminalB t*(centerTripleMatrix t)⁻¹*centerTripleTerminalC t) =
      centerTripleContribution t := by
  rw [centerTriple_inv]
  ext i j
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_three,
    centerTripleTerminalB,centerTripleTerminalC,centerTripleContribution]
  fin_cases i <;> fin_cases j <;>
    simp [triplePortCenterIndex] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

noncomputable def tripleEndpointMass (t : ℝ) : ℝ :=
  t^2*(1+t^2)/(1+2*t^2)
noncomputable def tripleMiddleMass (t : ℝ) : ℝ :=
  t^2/(1+2*t^2)
noncomputable def tripleCrossEndpoints (t : ℝ) : ℝ :=
  t^4/(1+2*t^2)
noncomputable def tripleCrossMiddle (t : ℝ) : ℝ :=
  t^3/(1+2*t^2)

/-- The literal effective five-port coefficients of the full selected
path block; this is before any external-sector load or phase claim. -/
theorem centerTriple_contribution_entries (t : ℝ) (i j : Fin 5) :
    centerTripleContribution t i j =
      if triplePortCenterIndex i=triplePortCenterIndex j then
        if triplePortCenterIndex i=1 then (tripleMiddleMass t:ℂ) else (tripleEndpointMass t:ℂ)
      else if triplePortCenterIndex i=1 ∨ triplePortCenterIndex j=1 then
        -Complex.I*(tripleCrossMiddle t:ℂ)
      else -(tripleCrossEndpoints t:ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [centerTripleContribution,triplePortCenterIndex,centerTripleInverse,
      tripleEndpointMass,tripleMiddleMass,tripleCrossEndpoints,tripleCrossMiddle,
      Matrix.smul_apply] <;> push_cast <;> ring

/-- Exact determinant factor of the original three-center block for
any actual five-port matrix, without assuming PSD or flux alignment. -/
theorem centerTriple_eliminate (t : ℝ) (P : Matrix (Fin 5) (Fin 5) ℂ) :
    (Matrix.fromBlocks P (centerTripleTerminalB t) (centerTripleTerminalC t)
      (centerTripleMatrix t)).det =
      ((1+2*t^2:ℝ):ℂ)*(P+centerTripleContribution t).det := by
  have hd : IsUnit (centerTripleMatrix t).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  letI : Invertible (centerTripleMatrix t) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerTriple_det,
    ←sub_neg_eq_add,←centerTriple_schur]
  ring

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidThreeAdjacent

/-- Canonical translated actual three-center path (up-down-up), with
two consecutive shared dual edges. The five root cells occur in the
order endpoint/special central root/endpoint/opposite/opposite. -/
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

lemma triplePhysicalVertex_injective (a b : ℤ) :
    Function.Injective (triplePhysicalVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [triplePhysicalVertex,triplePhysicalPort,triplePhysicalCenter,Prod.mk.injEq] <;> omega

lemma tripleEnds_injective (i : Fin 5) : Function.Injective (tripleEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [tripleEnds]

/-- Every actual root cell has exactly the two ports listed by the
five-sector boundary order, including the middle positive-sign root. -/
lemma triplePort_root_iff (a b : ℤ) (i j : Fin 5) :
    tripleRoot a b i ∈ cellsOf (triplePhysicalPort a b j) ↔
      j ∈ Finset.univ.image (tripleEnds i) := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleRoot,triplePhysicalPort,tripleEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma triplePort_color (a b : ℤ) (j : Fin 5) :
    (triplePhysicalPort a b j).2.2 = decide (j=4) := by
  fin_cases j <;> rfl

/-- The selected original three centers have exactly their physical
two-edge path: no additional edge joins the same-colour endpoints. -/
lemma tripleCenter_lace_iff (a b : ℤ) (i j : Fin 3) :
    lace (triplePhysicalCenter a b i) (triplePhysicalCenter a b j) ↔
      (i=0∧j=1)∨(i=1∧j=0)∨(i=1∧j=2)∨(i=2∧j=1) := by
  fin_cases i <;> fin_cases j <;>
    simp [triplePhysicalCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega

/-- Actual five ports attach to their stated centers, two at the first,
two at the last, and one at the middle. -/
lemma triplePort_center_lace_iff (a b : ℤ) (i : Fin 5) (j : Fin 3) :
    lace (triplePhysicalCenter a b j) (triplePhysicalPort a b i) ↔
      triplePortCenterIndex i=j := by
  fin_cases i <;> fin_cases j <;>
    simp [triplePhysicalCenter,triplePhysicalPort,triplePortCenterIndex,
      lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma triplePort_is_center_terminal (a b : ℤ) (i : Fin 5) :
    ∃ j : Fin 3, triplePhysicalPort a b i=
      terminal (triplePhysicalCenter a b (triplePortCenterIndex i)).1
        (triplePhysicalCenter a b (triplePortCenterIndex i)).2.1
        (triplePhysicalCenter a b (triplePortCenterIndex i)).2.2 j := by
  fin_cases i <;>
    simp [triplePhysicalPort,triplePhysicalCenter,triplePortCenterIndex,terminal,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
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
  let k := Astra2.BenzenoidThreeAdjacent.triplePortCenterIndex j
  have hno : triplePhysicalPort a b j ∉ tripleCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := triplePhysicalVertex_injective a b
      (show triplePhysicalVertex a b (Sum.inr i)=triplePhysicalVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : triplePhysicalCenter a b k∈tripleCluster a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (triplePort_center_lace_iff a b j k).mpr rfl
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

/-- All seven actual dual edges of a three-center closed path are
linear combinations of its three triangle flags. The three
noncentral exposed chords recover those three flags, hence removing
them leaves each central star edge a bridge. -/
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

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma tripleCluster_literal (a b : ℤ) :
    tripleCluster a b = ({(a,b,true),(a,b,false),(a+1,b,true)} : Finset Vertex) := by
  ext u
  constructor
  · intro hu
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
    fin_cases i <;> simp [triplePhysicalCenter]
  · intro hu
    have hu' : u=(a,b,true)∨u=(a,b,false)∨u=(a+1,b,true) := by simpa using hu
    rcases hu' with rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩

/-- All three unordered paths with the actual downward center;
reflection and shear exchange the physically equivalent directions. -/
theorem orient_down (a b : ℤ) (u w : Vertex) (hne : u≠w)
    (hu : lace (a,b,false) u) (hw : lace (a,b,false) w) :
    ∃ e : Auto,∃ x y : ℤ,({u,(a,b,false),w}:Finset Vertex).image e.vert=tripleCluster x y := by
  rcases (lace_down a b u).mp hu with rfl|rfl|rfl <;>
    rcases (lace_down a b w).mp hw with rfl|rfl|rfl
  · exact (hne rfl).elim
  · refine ⟨swap,b,a,?_⟩
    ext z
    simp [tripleCluster_literal,swap,swapVert]
  · refine ⟨ident,a,b,?_⟩
    simp [tripleCluster_literal,ident]
  · refine ⟨swap,b,a,?_⟩
    ext z
    simp [tripleCluster_literal,swap,swapVert,or_comm,or_left_comm,or_assoc]
  · exact (hne rfl).elim
  · refine ⟨shear.trans swap,b,-1-a-b,?_⟩
    have e0 : -a-(b+1) = -1-a-b := by omega
    have e1 : -(a+1)-b = -1-a-b := by omega
    have e2 : -1 + -a - b = -1-a-b := by omega
    ext z
    simp [tripleCluster_literal,Auto.trans,shear,swap,shearVert,swapVert,e0,e1,e2,or_comm,or_left_comm,or_assoc]
  · refine ⟨ident,a,b,?_⟩
    ext z
    simp [tripleCluster_literal,ident,or_comm,or_left_comm,or_assoc]
  · refine ⟨shear.trans swap,b,-1-a-b,?_⟩
    have e0 : -a-(b+1) = -1-a-b := by omega
    have e1 : -(a+1)-b = -1-a-b := by omega
    have e2 : -1 + -a - b = -1-a-b := by omega
    ext z
    simp [tripleCluster_literal,Auto.trans,shear,swap,shearVert,swapVert,e0,e1,e2,or_comm,or_left_comm,or_assoc]
  · exact (hne rfl).elim

theorem orient_path (u v w : Vertex) (hne : u≠w) (hu : lace u v) (hw : lace v w) :
    ∃ e : Auto,∃ x y : ℤ,({u,v,w}:Finset Vertex).image e.vert=tripleCluster x y := by
  obtain ⟨a,b,t⟩:=v
  cases t
  · exact orient_down a b u w hne (lace_symm hu) hw
  · have hu' : lace (-a,-b,false) (flip.vert u) :=
      (flip.lace_iff (a,b,true) u).mpr (lace_symm hu)
    have hw' : lace (-a,-b,false) (flip.vert w) :=
      (flip.lace_iff (a,b,true) w).mpr hw
    obtain ⟨e,x,y,h⟩:=orient_down (-a) (-b) (flip.vert u) (flip.vert w)
      (fun he=>hne (flip.vert.injective he)) hu' hw'
    refine ⟨flip.trans e,x,y,?_⟩
    change ({u,(a,b,true),w}:Finset Vertex).image (e.vert ∘ flip.vert)=_
    rw [←Finset.image_image]
    simpa [flip,flipVert] using h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Order the actual three-center path, with its middle vertex downward.
The physical shear exchanges the two possible endpoint directions. -/
theorem orient_path_ordered (u v w : Vertex) (hne : u≠w)
    (huv : lace u v) (hvw : lace v w) :
    ∃ e : Auto,∃ a b : ℤ,
      e.vert u=(a,b,true) ∧ e.vert v=(a,b,false) ∧ e.vert w=(a+1,b,true) := by
  obtain ⟨e,a,b,himg⟩ := orient_path u v w hne huv hvw
  have U : e.vert u∈tripleCluster a b := by
    rw [←himg]
    exact Finset.mem_image_of_mem _ (by simp)
  have V : e.vert v∈tripleCluster a b := by
    rw [←himg]
    exact Finset.mem_image_of_mem _ (by simp)
  have W : e.vert w∈tripleCluster a b := by
    rw [←himg]
    exact Finset.mem_image_of_mem _ (by simp)
  simp only [tripleCluster_literal,Finset.mem_insert,Finset.mem_singleton] at U V W
  have h1 := (e.lace_iff u v).mpr huv
  have h2 := (e.lace_iff v w).mpr hvw
  have h3 : e.vert u≠e.vert w := fun h=>hne (e.vert.injective h)
  have H :
      (e.vert u=(a,b,true) ∧ e.vert v=(a,b,false) ∧ e.vert w=(a+1,b,true)) ∨
      (e.vert u=(a+1,b,true) ∧ e.vert v=(a,b,false) ∧ e.vert w=(a,b,true)) := by
    rcases U with hu|hu|hu <;> rcases V with hv|hv|hv <;> rcases W with hw|hw|hw <;>
      simp_all [lace_up,lace_down,Prod.mk.injEq] <;> omega
  rcases H with H|⟨hu,hv,hw⟩
  · exact ⟨e,a,b,H⟩
  · refine ⟨e.trans shear,-1-a-b,b,?_⟩
    change shear.vert (e.vert u)=(-1-a-b,b,true) ∧
      shear.vert (e.vert v)=(-1-a-b,b,false) ∧
      shear.vert (e.vert w)=(-1-a-b+1,b,true)
    rw [hu,hv,hw]
    simp [shear,shearVert,Prod.mk.injEq] <;> omega

/-- The two original four-center path templates are exactly the
physical native sparse-matrix configurations (straight and bent). -/
def straightNativePathCluster (a b : ℤ) : Finset Vertex :=
  {(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}

def bentNativePathCluster (a b : ℤ) : Finset Vertex :=
  {(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}

theorem orient_four_path_native (u v w z : Vertex) (huw : u≠w)
    (hvz : v≠z) (huz : u≠z)
    (huv : lace u v) (hvw : lace v w) (hwz : lace w z) :
    ∃ e : Auto,∃ a b : ℤ,
      ({u,v,w,z}:Finset Vertex).image e.vert=straightNativePathCluster a b ∨
      ({u,v,w,z}:Finset Vertex).image e.vert=bentNativePathCluster a b := by
  obtain ⟨e,a,b,hu,hv,hw⟩ := orient_path_ordered u v w huw huv hvw
  have hz := (e.lace_iff w z).mpr hwz
  rw [hw] at hz
  have hn : e.vert z≠(a,b,false) := fun h=>hvz (e.vert.injective (hv.trans h.symm))
  rcases (lace_up (a+1) b (e.vert z)).mp hz with hz|hz|hz
  all_goals try (exact (hn (by simpa using hz)).elim)
  · refine ⟨e.trans swap,b,a,Or.inl ?_⟩
    change ({u,v,w,z}:Finset Vertex).image (swap.vert ∘ e.vert)=_
    rw [←Finset.image_image]
    ext x
    simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,hz,straightNativePathCluster,swap,swapVert,
      or_comm,or_left_comm,or_assoc]
  · refine ⟨(e.trans swap).trans shear,-1-a-b,a,Or.inr ?_⟩
    change ({u,v,w,z}:Finset Vertex).image (shear.vert ∘ swap.vert ∘ e.vert)=_
    rw [←Finset.image_image,←Finset.image_image]
    have hU : shear.vert (swap.vert (e.vert u))=(-1-a-b+1,a,true) := by
      rw [hu]
      simp [swap,swapVert,shear,shearVert,Prod.mk.injEq] <;> omega
    have hV : shear.vert (swap.vert (e.vert v))=(-1-a-b,a,false) := by
      rw [hv]
      simp [swap,swapVert,shear,shearVert,Prod.mk.injEq] <;> omega
    have hW : shear.vert (swap.vert (e.vert w))=(-1-a-b,a+1,true) := by
      rw [hw]
      simp [swap,swapVert,shear,shearVert,Prod.mk.injEq] <;> omega
    have hZ : shear.vert (swap.vert (e.vert z))=(-1-a-b,a+1,false) := by
      rw [hz]
      simp [swap,swapVert,shear,shearVert,Prod.mk.injEq] <;> omega
    ext x
    simp [Finset.image_insert,Finset.image_singleton,hU,hV,hW,hZ,bentNativePathCluster,
      or_comm,or_left_comm,or_assoc]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder

/-- The selected four actual full elementary triangles form the
central path on four vertices, in consecutive physical order. -/
noncomputable def centerFourPath (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,Complex.I*(t:ℂ),0,0;
    Complex.I*(t:ℂ),1,Complex.I*(t:ℂ),0;
    0,Complex.I*(t:ℂ),1,Complex.I*(t:ℂ);
    0,0,Complex.I*(t:ℂ),1]

/-- The other actual central tree is a star, with its degree-three
center first and three full-triangle leaves afterward. -/
noncomputable def centerFourStar (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,Complex.I*(t:ℂ),Complex.I*(t:ℂ),Complex.I*(t:ℂ);
    Complex.I*(t:ℂ),1,0,0;
    Complex.I*(t:ℂ),0,1,0;
    Complex.I*(t:ℂ),0,0,1]

noncomputable def fourPathDen (t : ℝ) : ℂ := 1+3*(t:ℂ)^2+(t:ℂ)^4
noncomputable def fourStarDen (t : ℝ) : ℂ := 1+3*(t:ℂ)^2

lemma fourPathDen_ne (t : ℝ) : fourPathDen t ≠ 0 := by
  unfold fourPathDen
  exact_mod_cast (show (1+3*t^2+t^4:ℝ) ≠ 0 by positivity)

lemma fourStarDen_ne (t : ℝ) : fourStarDen t ≠ 0 := by
  unfold fourStarDen
  exact_mod_cast (show (1+3*t^2:ℝ) ≠ 0 by positivity)

theorem centerFourPath_det (t : ℝ) :
    (centerFourPath t).det = fourPathDen t := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [centerFourPath,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove, fourPathDen]
  ring_nf
  simp [Complex.I_sq,Complex.I_pow_four] <;> ring

theorem centerFourStar_det (t : ℝ) :
    (centerFourStar t).det = fourStarDen t := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [centerFourStar,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,fourStarDen]
  ring_nf
  simp [Complex.I_sq,Complex.I_pow_four] <;> ring

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder

noncomputable def centerFourPathInverse (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (fourPathDen t)⁻¹ •
  !![1+2*(t:ℂ)^2,-Complex.I*(t:ℂ)*(1+(t:ℂ)^2),-(t:ℂ)^2,Complex.I*(t:ℂ)^3;
    -Complex.I*(t:ℂ)*(1+(t:ℂ)^2),1+(t:ℂ)^2,-Complex.I*(t:ℂ),-(t:ℂ)^2;
    -(t:ℂ)^2,-Complex.I*(t:ℂ),1+(t:ℂ)^2,-Complex.I*(t:ℂ)*(1+(t:ℂ)^2);
    Complex.I*(t:ℂ)^3,-(t:ℂ)^2,-Complex.I*(t:ℂ)*(1+(t:ℂ)^2),1+2*(t:ℂ)^2]

noncomputable def centerFourStarInverse (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (fourStarDen t)⁻¹ •
  !![1,-Complex.I*(t:ℂ),-Complex.I*(t:ℂ),-Complex.I*(t:ℂ);
    -Complex.I*(t:ℂ),1+2*(t:ℂ)^2,-(t:ℂ)^2,-(t:ℂ)^2;
    -Complex.I*(t:ℂ),-(t:ℂ)^2,1+2*(t:ℂ)^2,-(t:ℂ)^2;
    -Complex.I*(t:ℂ),-(t:ℂ)^2,-(t:ℂ)^2,1+2*(t:ℂ)^2]

theorem centerFourPath_mul_inverse (t : ℝ) :
    centerFourPath t*centerFourPathInverse t=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerFourPath,centerFourPathInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_four] <;>
    field_simp [fourPathDen_ne t] <;> unfold fourPathDen <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;> ring

theorem centerFourStar_mul_inverse (t : ℝ) :
    centerFourStar t*centerFourStarInverse t=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerFourStar,centerFourStarInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_four] <;>
    field_simp [fourStarDen_ne t] <;> unfold fourStarDen <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;> ring

theorem centerFourPath_inv (t : ℝ) : (centerFourPath t)⁻¹=centerFourPathInverse t := by
  have hd : IsUnit (centerFourPath t).det := by
    rw [centerFourPath_det]
    exact isUnit_iff_ne_zero.mpr (fourPathDen_ne t)
  calc
    _=(centerFourPath t)⁻¹*1 := by simp
    _=(centerFourPath t)⁻¹*(centerFourPath t*centerFourPathInverse t) := by rw [centerFourPath_mul_inverse]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

theorem centerFourStar_inv (t : ℝ) : (centerFourStar t)⁻¹=centerFourStarInverse t := by
  have hd : IsUnit (centerFourStar t).det := by
    rw [centerFourStar_det]
    exact isUnit_iff_ne_zero.mpr (fourStarDen_ne t)
  calc
    _=(centerFourStar t)⁻¹*1 := by simp
    _=(centerFourStar t)⁻¹*(centerFourStar t*centerFourStarInverse t) := by rw [centerFourStar_mul_inverse]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder

/-- Two physical missing-neighbor ports at each of the three star leaves. -/
def fourStarPortGroup (j : Fin 6) : Fin 3 := ![0,0,1,1,2,2] j

def fourStarPortCenter (j : Fin 6) : Fin 4 := (fourStarPortGroup j).succ

/-- Two ports at either end of a path, one at each of its two middle centers. -/
def fourPathPortCenter (j : Fin 6) : Fin 4 := ![0,0,1,2,3,3] j

def fourPortB (f : Fin 6 → Fin 4) (t : ℝ) : Matrix (Fin 6) (Fin 4) ℂ :=
  fun i j=>if f i=j then Complex.I*(t:ℂ) else 0

def fourPortC (f : Fin 6 → Fin 4) (t : ℝ) : Matrix (Fin 4) (Fin 6) ℂ :=
  fun i j=>if f j=i then Complex.I*(t:ℂ) else 0

noncomputable def fourPortContribution (R : Matrix (Fin 4) (Fin 4) ℂ)
    (f : Fin 6 → Fin 4) (t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j=>(t:ℂ)^2*R (f i) (f j)

lemma fourPort_schur (R : Matrix (Fin 4) (Fin 4) ℂ) (f : Fin 6 → Fin 4) (t : ℝ) :
    -(fourPortB f t*R*fourPortC f t)=fourPortContribution R f t := by
  classical
  ext i j
  have hb (k : Fin 4) : (fourPortB f t*R) i k = (Complex.I*(t:ℂ))*R (f i) k := by
    rw [Matrix.mul_apply]
    simp [fourPortB]
  rw [Matrix.neg_apply,Matrix.mul_apply]
  simp only [hb,fourPortC,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold fourPortContribution
  ring_nf
  simp [Complex.I_sq] <;> ring

noncomputable def fourStarContribution (t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fourPortContribution (centerFourStarInverse t) fourStarPortCenter t

noncomputable def fourPathContribution (t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fourPortContribution (centerFourPathInverse t) fourPathPortCenter t

theorem fourStar_schur (t : ℝ) :
    -(fourPortB fourStarPortCenter t*(centerFourStar t)⁻¹*fourPortC fourStarPortCenter t)=
      fourStarContribution t := by
  rw [centerFourStar_inv,fourPort_schur]
  rfl

theorem fourPath_schur (t : ℝ) :
    -(fourPortB fourPathPortCenter t*(centerFourPath t)⁻¹*fourPortC fourPathPortCenter t)=
      fourPathContribution t := by
  rw [centerFourPath_inv,fourPort_schur]
  rfl

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidFourAdjacent

/-- The actual closed three-armed four-core geometry. Six physical root
cells lie in the cyclic order of the scalar star matrix; every leaf
has two external opposite-colour ports. -/
def starPhysicalRoot (a b : ℤ) : Fin 6 → Cell :=
  ![(a,b),(a+1,b),(a+2,b),(a+1,b+1),(a,b+2),(a,b+1)]

def starPhysicalCenter (a b : ℤ) : Fin 4 → Vertex :=
  ![(a,b,false),(a,b,true),(a+1,b,true),(a,b+1,true)]

def starPhysicalPort (a b : ℤ) : Fin 6 → Vertex :=
  ![(a-1,b,false),(a,b-1,false),(a+1,b-1,false),(a+1,b,false),
    (a,b+1,false),(a-1,b+1,false)]

def starPhysicalEnds (i : Fin 6) : Fin 2 → Fin 6 :=
  ![![0,1],![1,2],![2,3],![3,4],![4,5],![5,0]] i

def starPhysicalVertex (a b : ℤ) : Fin 6 ⊕ Fin 4 → Vertex :=
  Sum.elim (starPhysicalPort a b) (starPhysicalCenter a b)

lemma starPhysicalRoot_image (a b : ℤ) :
    Finset.univ.image (starPhysicalRoot a b) =
      cellsOf (a,b,false)∪cellsOf (a,b,true)∪cellsOf (a+1,b,true)∪cellsOf (a,b+1,true) := by
  ext z
  obtain ⟨i,j⟩ := z
  simp [starPhysicalRoot,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma starPhysicalRoot_injective (a b : ℤ) : Function.Injective (starPhysicalRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [starPhysicalRoot,Prod.mk.injEq] <;> omega

lemma starPhysicalEnds_injective (i : Fin 6) : Function.Injective (starPhysicalEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [starPhysicalEnds]

lemma starPhysicalPort_color (a b : ℤ) (i : Fin 6) :
    (starPhysicalPort a b i).2.2 = false := by
  fin_cases i <;> rfl

lemma starPhysicalCenter_color (a b : ℤ) (i : Fin 4) :
    (starPhysicalCenter a b i).2.2 = decide (i ≠ 0) := by
  fin_cases i <;> rfl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidFourAdjacent

lemma starPhysicalVertex_injective (a b : ℤ) :
    Function.Injective (starPhysicalVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [starPhysicalVertex,starPhysicalPort,starPhysicalCenter,Prod.mk.injEq] <;> omega

lemma starPhysicalPort_root_iff (a b : ℤ) (i j : Fin 6) :
    starPhysicalRoot a b i ∈ cellsOf (starPhysicalPort a b j) ↔
      j ∈ Finset.univ.image (starPhysicalEnds i) := by
  fin_cases i <;> fin_cases j <;>
    simp [starPhysicalRoot,starPhysicalPort,starPhysicalEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma starPhysicalCenter_lace_iff (a b : ℤ) (i j : Fin 4) :
    lace (starPhysicalCenter a b i) (starPhysicalCenter a b j) ↔
      (i=0∧j≠0)∨(i≠0∧j=0) := by
  fin_cases i <;> fin_cases j <;>
    simp [starPhysicalCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma starPhysicalPort_center_lace_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    lace (starPhysicalCenter a b j) (starPhysicalPort a b i) ↔
      fourStarPortCenter i=j := by
  fin_cases i <;> fin_cases j <;>
    simp [starPhysicalCenter,starPhysicalPort,fourStarPortCenter,fourStarPortGroup,
      lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma starPhysicalPort_is_center_terminal (a b : ℤ) (i : Fin 6) :
    ∃ j : Fin 3, starPhysicalPort a b i=
      terminal (starPhysicalCenter a b (fourStarPortCenter i)).1
        (starPhysicalCenter a b (fourStarPortCenter i)).2.1
        (starPhysicalCenter a b (fourStarPortCenter i)).2.2 j := by
  fin_cases i <;>
    simp [starPhysicalPort,starPhysicalCenter,fourStarPortCenter,fourStarPortGroup,terminal,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset
open Astra2.BenzenoidFourAdjacent
open scoped SimpleGraph BigOperators

def starPhysicalCluster (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (starPhysicalCenter a b)

lemma starPhysical_center_full {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (starPhysicalCluster a b)) (j : Fin 4) :
    cellsOf (starPhysicalCenter a b j)⊆H :=
  hC.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma starPhysical_no_full_port {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (starPhysicalCluster a b)) (j : Fin 6) :
    ¬cellsOf (starPhysicalPort a b j)⊆H := by
  intro hf
  let k := fourStarPortCenter j
  have hno : starPhysicalPort a b j ∉ starPhysicalCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := starPhysicalVertex_injective a b
      (show starPhysicalVertex a b (Sum.inr i)=starPhysicalVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : starPhysicalCenter a b k∈starPhysicalCluster a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (starPhysicalPort_center_lace_iff a b j k).mpr rfl
  have hcard := lace_shared_card_two hl
  have H := hC.2 _ hCk _ hf hno
  omega

lemma starPhysical_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (starPhysicalCluster a b)) (i : Fin 6) :
    starPhysicalRoot a b i∈H := by
  have hm := Finset.mem_image_of_mem (starPhysicalRoot a b) (Finset.mem_univ i)
  rw [starPhysicalRoot_image] at hm
  have h0 := starPhysical_center_full hC 0
  have h1 := starPhysical_center_full hC 1
  have h2 := starPhysical_center_full hC 2
  have h3 := starPhysical_center_full hC 3
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3 hm

lemma starPhysical_center_root_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    starPhysicalRoot a b i ∈ cellsOf (starPhysicalCenter a b j) ↔
      i ∈ ![({1,3,5}:Finset (Fin 6)),{0,1,5},{1,2,3},{3,4,5}] j := by
  fin_cases i <;> fin_cases j <;>
    simp [starPhysicalRoot,starPhysicalCenter,cellsOf,Prod.mk.injEq] <;> omega

lemma starPhysical_port_other_sector (i j : Fin 6) :
    ∃ k : Fin 6,k≠i ∧ j∈Finset.univ.image (starPhysicalEnds k) := by
  fin_cases i <;> fin_cases j <;> decide

lemma starPhysical_center_other_sector (i : Fin 6) (j : Fin 4) :
    ∃ k : Fin 6,k≠i ∧ k∈![({1,3,5}:Finset (Fin 6)),{0,1,5},{1,2,3},{3,4,5}] j := by
  fin_cases i <;> fin_cases j <;> decide

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Each length-two path through distinct complete elementary
triangles is a closed three-center component. Isolated centers and
isolated adjacent pairs may occur without restriction. -/
def coreClustersAtMostThree (H : Finset Cell) : Prop :=
  ∀ u v w : Vertex,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    u≠w → lace u v → lace v w → closedFullCluster H ({u,v,w}:Finset Vertex)

/-- The closed triple property passes to every actual smaller
subregion, which is essential for strong weighted induction. -/
theorem coreClustersAtMostThree_restrict {S H : Finset Cell}
    (hsub : S⊆H) (hp : coreClustersAtMostThree H) :
    coreClustersAtMostThree S := by
  intro u v w hu hv hw huw huv hvw
  have HC := hp u v w (hu.trans hsub) (hv.trans hsub) (hw.trans hsub) huw huv hvw
  refine ⟨?_,?_⟩
  · intro j hj
    have HJ : j=u∨j=v∨j=w := by simpa using hj
    rcases HJ with rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    exact HC.2 j hj k (hk.trans hsub) hkn

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- No simple path of three physical edges in the graph of full
elementary triangles. Four-center stars are allowed; four-center
paths are excluded. This condition is hereditary. -/
def coreNoFourPath (H : Finset Cell) : Prop :=
  ∀ u v w z : Vertex,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → cellsOf z⊆H →
    u≠w → v≠z → u≠z → lace u v → lace v w → lace w z → False

def coreHasThreeNeighbours (H : Finset Cell) : Prop :=
  ∃ v u w z : Vertex,cellsOf v⊆H ∧ cellsOf u⊆H ∧ cellsOf w⊆H ∧ cellsOf z⊆H ∧
    u≠w ∧ u≠z ∧ w≠z ∧ lace v u ∧ lace v w ∧ lace v z

lemma coreNoFourPath_restrict {S H : Finset Cell} (hsub : S⊆H)
    (h : coreNoFourPath H) : coreNoFourPath S := by
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  exact h u v w z (hu.trans hsub) (hv.trans hsub) (hw.trans hsub) (hz.trans hsub)
    huw hvz huz huv hvw hwz

lemma core_three_neighbors_closed (H : Finset Cell) (hn : coreNoFourPath H)
    (v u w z : Vertex) (hv : cellsOf v⊆H) (hu : cellsOf u⊆H)
    (hw : cellsOf w⊆H) (hz : cellsOf z⊆H)
    (huw : u≠w) (huz : u≠z) (hwz : w≠z)
    (hvu : lace v u) (hvw : lace v w) (hvz : lace v z) :
    closedFullCluster H ({v,u,w,z}:Finset Vertex) := by
  refine ⟨?_,?_⟩
  · intro j hj
    have H' : j=v∨j=u∨j=w∨j=z := by simpa using hj
    rcases H' with rfl|rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    by_contra hb
    have H' := actual_distinct_cells_inter_le_two j k (fun e=>hkn (e ▸ hj))
    have hjk : lace j k := ⟨fun e=>hkn (e ▸ hj),by omega⟩
    have hnv : k≠v := fun e=>hkn (e.symm ▸ (by simp : v∈({v,u,w,z}:Finset Vertex)))
    have hnu : k≠u := fun e=>hkn (e.symm ▸ (by simp : u∈({v,u,w,z}:Finset Vertex)))
    have hnw : k≠w := fun e=>hkn (e.symm ▸ (by simp : w∈({v,u,w,z}:Finset Vertex)))
    have hnz : k≠z := fun e=>hkn (e.symm ▸ (by simp : z∈({v,u,w,z}:Finset Vertex)))
    have HJ : j=v∨j=u∨j=w∨j=z := by simpa using hj
    rcases HJ with hjv|hju|hjw|hjz
    all_goals subst j
    · obtain ⟨a,b,t⟩ := v
      cases t
      · rcases (lace_down a b u).mp hvu with hu|hu|hu <;>
          rcases (lace_down a b w).mp hvw with hw|hw|hw <;>
          rcases (lace_down a b z).mp hvz with hz|hz|hz <;>
          rcases (lace_down a b k).mp hjk with h|h|h <;>
          first | exact huw (hu.trans hw.symm) | exact huz (hu.trans hz.symm) |
            exact hwz (hw.trans hz.symm) | exact hnu (h.trans hu.symm) |
            exact hnw (h.trans hw.symm) | exact hnz (h.trans hz.symm)
      · rcases (lace_up a b u).mp hvu with hu|hu|hu <;>
          rcases (lace_up a b w).mp hvw with hw|hw|hw <;>
          rcases (lace_up a b z).mp hvz with hz|hz|hz <;>
          rcases (lace_up a b k).mp hjk with h|h|h <;>
          first | exact huw (hu.trans hw.symm) | exact huz (hu.trans hz.symm) |
            exact hwz (hw.trans hz.symm) | exact hnu (h.trans hu.symm) |
            exact hnw (h.trans hw.symm) | exact hnz (h.trans hz.symm)
    · exact hn w v u k hw hv hu hk huw.symm hnv.symm hnw.symm (lace_symm hvw) hvu hjk
    · exact hn u v w k hu hv hw hk huw hnv.symm hnu.symm (lace_symm hvu) hvw hjk
    · exact hn u v z k hu hv hz hk huz hnv.symm hnu.symm (lace_symm hvu) hvz hjk

theorem coreNoFourPath_no_degree_three_is_small (H : Finset Cell)
    (hn : coreNoFourPath H) (hnd : ¬coreHasThreeNeighbours H) :
    coreClustersAtMostThree H := by
  intro u v w hu hv hw huw huv hvw
  refine ⟨?_,?_⟩
  · intro j hj
    have H' : j=u∨j=v∨j=w := by simpa using hj
    rcases H' with rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    by_contra hb
    have H' := actual_distinct_cells_inter_le_two j k (fun e=>hkn (e ▸ hj))
    have hjk : lace j k := ⟨fun e=>hkn (e ▸ hj),by omega⟩
    have hnu : k≠u := fun e=>hkn (e.symm ▸ (by simp : u∈({u,v,w}:Finset Vertex)))
    have hnv : k≠v := fun e=>hkn (e.symm ▸ (by simp : v∈({u,v,w}:Finset Vertex)))
    have hnw : k≠w := fun e=>hkn (e.symm ▸ (by simp : w∈({u,v,w}:Finset Vertex)))
    have HJ : j=u∨j=v∨j=w := by simpa using hj
    rcases HJ with hju|hjv|hjw
    all_goals subst j
    · exact hn k u v w hk hu hv hw hnv huw hnw (lace_symm hjk) huv hvw
    · exact hnd ⟨v,u,w,k,hv,hu,hw,hk,huw,hnu.symm,hnw.symm,lace_symm huv,hvw,hjk⟩
    · exact hn u v w k hu hv hw hk huw hnv.symm hnu.symm huv hvw hjk

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Connectivity of either the occupied region or its entire infinite
complement is preserved by the same genuine cell graph automorphism. -/
theorem Auto.connected (e : Auto) (S T : Set Cell)
    (hST : ∀ c,e.cell c∈T ↔ c∈S) (hS : (cellGraph.induce S).Connected) :
    (cellGraph.induce T).Connected := by
  let E : S≃T :=
    { toFun := fun x=>⟨e.cell x.val,(hST x.val).mpr x.property⟩
      invFun := fun y=>⟨e.cell.symm y.val,(hST _).mp (by simpa using y.property)⟩
      left_inv := fun x=>Subtype.ext (by simp)
      right_inv := fun y=>Subtype.ext (by simp) }
  let g : cellGraph.induce S ≃g cellGraph.induce T :=
    { toEquiv := E
      map_rel_iff' := by
        intro x y
        change cellGraph.Adj (e.cell x.val) (e.cell y.val) ↔ cellGraph.Adj x.val y.val
        simp only [cellGraph,SimpleGraph.fromRel_adj,e.cell.injective.ne_iff,e.adjacent] }
  exact hS.map g.toHom g.surjective

theorem Auto.benzenoid (e : Auto) {H : Finset Cell} (hB : IsBenzenoid H) :
    IsBenzenoid (H.image e.cell) := by
  refine ⟨hB.1.image _,?_,?_⟩
  · exact e.connected _ _ (by intro c; exact e.mem_image_iff H c) hB.2.1
  · exact e.connected _ _ (by intro c; simp only [Set.mem_compl_iff,Finset.mem_coe,e.mem_image_iff]) hB.2.2

theorem Auto.closedCluster (e : Auto) (H : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C) :
    closedFullCluster (H.image e.cell) (C.image e.vert) := by
  constructor
  · intro v hv
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    exact (e.full_iff H u).mpr (hC.1 u hu)
  · intro v hv w hw hnot
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z,rfl⟩:=e.vert.surjective w
    rw [e.inter_card]
    exact hC.2 u hu z ((e.full_iff H z).mp hw) (fun hz=>hnot (Finset.mem_image_of_mem _ hz))

theorem Auto.cluster_scope (e : Auto) {H : Finset Cell} (h : coreClustersAtMostThree H) :
    coreClustersAtMostThree (H.image e.cell) := by
  intro u v w hu hv hw huw huv hvw
  obtain ⟨a,rfl⟩:=e.vert.surjective u
  obtain ⟨b,rfl⟩:=e.vert.surjective v
  obtain ⟨c,rfl⟩:=e.vert.surjective w
  have H := h a b c ((e.full_iff _ _).mp hu) ((e.full_iff _ _).mp hv) ((e.full_iff _ _).mp hw)
    (fun h=>huw (congrArg e.vert h)) ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw)
  simpa only [Finset.image_insert,Finset.image_singleton] using e.closedCluster _ _ H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma starPhysicalCluster_literal (a b : ℤ) :
    starPhysicalCluster a b=({(a,b,false),(a,b,true),(a+1,b,true),(a,b+1,true)}:Finset Vertex) := by
  ext u
  constructor
  · intro hu
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
    fin_cases i <;> simp [starPhysicalCenter]
  · intro hu
    have H : u=(a,b,false)∨u=(a,b,true)∨u=(a+1,b,true)∨u=(a,b+1,true) := by simpa using hu
    rcases H with rfl|rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩

lemma orient_down_star (a b : ℤ) (u w z : Vertex)
    (huw : u≠w) (huz : u≠z) (hwz : w≠z)
    (hu : lace (a,b,false) u) (hw : lace (a,b,false) w) (hz : lace (a,b,false) z) :
    ({(a,b,false),u,w,z}:Finset Vertex)=starPhysicalCluster a b := by
  rcases (lace_down a b u).mp hu with rfl|rfl|rfl <;>
    rcases (lace_down a b w).mp hw with rfl|rfl|rfl <;>
    rcases (lace_down a b z).mp hz with rfl|rfl|rfl <;>
    first | exact (huw rfl).elim | exact (huz rfl).elim | exact (hwz rfl).elim |
      (ext q; simp [starPhysicalCluster_literal,or_comm,or_left_comm,or_assoc])

theorem orient_core_star (v u w z : Vertex)
    (huw : u≠w) (huz : u≠z) (hwz : w≠z)
    (hvu : lace v u) (hvw : lace v w) (hvz : lace v z) :
    ∃ e : Auto,∃ a b : ℤ,({v,u,w,z}:Finset Vertex).image e.vert=starPhysicalCluster a b := by
  obtain ⟨a,b,t⟩:=v
  cases t
  · refine ⟨ident,a,b,?_⟩
    simpa [ident] using orient_down_star a b u w z huw huz hwz hvu hvw hvz
  · have hu' : lace (-a,-b,false) (flip.vert u) := (flip.lace_iff (a,b,true) u).mpr hvu
    have hw' : lace (-a,-b,false) (flip.vert w) := (flip.lace_iff (a,b,true) w).mpr hvw
    have hz' : lace (-a,-b,false) (flip.vert z) := (flip.lace_iff (a,b,true) z).mpr hvz
    refine ⟨flip,-a,-b,?_⟩
    have H := orient_down_star (-a) (-b) (flip.vert u) (flip.vert w) (flip.vert z)
      (fun h=>huw (flip.vert.injective h)) (fun h=>huz (flip.vert.injective h))
      (fun h=>hwz (flip.vert.injective h)) hu' hw' hz'
    simpa [Finset.image_insert,Finset.image_singleton,flip,flipVert] using H

theorem Auto.no_four_path_scope (e : Auto) {H : Finset Cell} (h : coreNoFourPath H) :
    coreNoFourPath (H.image e.cell) := by
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  obtain ⟨a,rfl⟩:=e.vert.surjective u
  obtain ⟨b,rfl⟩:=e.vert.surjective v
  obtain ⟨c,rfl⟩:=e.vert.surjective w
  obtain ⟨d,rfl⟩:=e.vert.surjective z
  exact h a b c d ((e.full_iff _ _).mp hu) ((e.full_iff _ _).mp hv)
    ((e.full_iff _ _).mp hw) ((e.full_iff _ _).mp hz)
    (fun q=>huw (congrArg e.vert q)) (fun q=>hvz (congrArg e.vert q)) (fun q=>huz (congrArg e.vert q))
    ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw) ((e.lace_iff _ _).mp hwz)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Each actual simple four-center full-triangle path is a closed
component. In the complementary no-four-path case the previously
studied closed stars and smaller components remain unrestricted. -/
def corePathsClosed (H : Finset Cell) : Prop :=
  ∀ u v w z : Vertex,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → cellsOf z⊆H →
    u≠w → v≠z → u≠z → lace u v → lace v w → lace w z →
    closedFullCluster H ({u,v,w,z}:Finset Vertex)

theorem corePathsClosed_restrict {S H : Finset Cell} (hsub : S⊆H)
    (h : corePathsClosed H) : corePathsClosed S := by
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  have HC := h u v w z (hu.trans hsub) (hv.trans hsub) (hw.trans hsub) (hz.trans hsub)
    huw hvz huz huv hvw hwz
  refine ⟨?_,?_⟩
  · intro j hj
    have HJ : j=u∨j=v∨j=w∨j=z := by simpa using hj
    rcases HJ with rfl|rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    exact HC.2 j hj k (hk.trans hsub) hkn

namespace TripleLattice

theorem Auto.closed_path_scope (e : Auto) {H : Finset Cell} (h : corePathsClosed H) :
    corePathsClosed (H.image e.cell) := by
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  obtain ⟨a,rfl⟩ := e.vert.surjective u
  obtain ⟨b,rfl⟩ := e.vert.surjective v
  obtain ⟨c,rfl⟩ := e.vert.surjective w
  obtain ⟨d,rfl⟩ := e.vert.surjective z
  have HC := h a b c d ((e.full_iff _ _).mp hu) ((e.full_iff _ _).mp hv)
    ((e.full_iff _ _).mp hw) ((e.full_iff _ _).mp hz)
    (fun q=>huw (congrArg e.vert q)) (fun q=>hvz (congrArg e.vert q)) (fun q=>huz (congrArg e.vert q))
    ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw) ((e.lace_iff _ _).mp hwz)
  simpa only [Finset.image_insert,Finset.image_singleton] using e.closedCluster _ _ HC

theorem select_native_four_path (H : Finset Cell) (hB : IsBenzenoid H)
    (h : corePathsClosed H) (hn : ¬coreNoFourPath H) :
    ∃ e : Auto,∃ a b : ℤ,
      IsBenzenoid (H.image e.cell) ∧ corePathsClosed (H.image e.cell) ∧
        (closedFullCluster (H.image e.cell) (straightNativePathCluster a b) ∨
          closedFullCluster (H.image e.cell) (bentNativePathCluster a b)) := by
  classical
  unfold coreNoFourPath at hn
  push_neg at hn
  obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩ := hn
  have HC := h u v w z hu hv hw hz huw hvz huz huv hvw hwz.1
  obtain ⟨e,a,b,he⟩ := orient_four_path_native u v w z huw hvz huz huv hvw hwz.1
  refine ⟨e,a,b,e.benzenoid hB,e.closed_path_scope h,?_⟩
  have HH := e.closedCluster H ({u,v,w,z}:Finset Vertex) HC
  rcases he with he|he
  · rw [he] at HH; exact Or.inl HH
  · rw [he] at HH; exact Or.inr HH

end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- After an ordered three-center path is normalized, the three viable
closed five-center path templates are the following literal native sets.
The fourth continuation necessarily fills a sixth adjacent triangle. -/
def fiveNativePathA (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)}
def fiveNativePathB (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+2,b,true)}
def fiveNativePathC (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true),(a+1,b-1,false),(a+2,b-1,true)}
def fiveNativePathForcedSix (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true),(a+1,b-1,false),(a+1,b-1,true)}

lemma fiveNativePathForcedSix_not_closed (a b : ℤ) (H : Finset Cell) :
    ¬closedFullCluster H (fiveNativePathForcedSix a b) := by
  intro h
  have hU : cellsOf (a,b,true)⊆H := h.1 (a,b,true) (by simp [fiveNativePathForcedSix])
  have hT : cellsOf (a+1,b-1,true)⊆H :=
    h.1 (a+1,b-1,true) (by simp [fiveNativePathForcedSix])
  have hx : cellsOf (a,b-1,false)⊆H := by
    intro c hc
    simp [cellsOf,Prod.mk.injEq] at hc
    rcases hc with rfl|rfl|rfl
    · apply hT
      simp [cellsOf,Prod.mk.injEq]
    · apply hU
      simp [cellsOf,Prod.mk.injEq] <;> omega
    · apply hU
      simp [cellsOf,Prod.mk.injEq] <;> omega
  have hn : (a,b-1,false)∉fiveNativePathForcedSix a b := by
    simp [fiveNativePathForcedSix,Prod.mk.injEq] <;> omega
  have hA := h.2 (a,b,true) (by simp [fiveNativePathForcedSix]) (a,b-1,false) hx hn
  have hh : lace (a,b,true) (a,b-1,false) := (lace_up a b _).mpr (Or.inr (Or.inl rfl))
  have he := hh.2
  omega

theorem orient_closed_five_path_native {H : Finset Cell} (u v w z t : Vertex)
    (huw : u≠w) (hvz : v≠z) (hwt : w≠t)
    (huv : lace u v) (hvw : lace v w) (hwz : lace w z) (hzt : lace z t)
    (hc : closedFullCluster H ({u,v,w,z,t}:Finset Vertex)) :
    ∃ e : Auto,∃ a b : ℤ,
      ({u,v,w,z,t}:Finset Vertex).image e.vert=fiveNativePathA a b ∨
      ({u,v,w,z,t}:Finset Vertex).image e.vert=fiveNativePathB a b ∨
      ({u,v,w,z,t}:Finset Vertex).image e.vert=fiveNativePathC a b := by
  obtain ⟨e,a,b,hu,hv,hw⟩:=orient_path_ordered u v w huw huv hvw
  have hZ := (e.lace_iff w z).mpr hwz
  rw [hw] at hZ
  have hnz : e.vert z≠(a,b,false) := fun h=>hvz (e.vert.injective (hv.trans h.symm))
  have hnt : e.vert t≠(a+1,b,true) := fun h=>hwt (e.vert.injective (hw.trans h.symm))
  rcases (lace_up (a+1) b (e.vert z)).mp hZ with hz|hz|hz
  · have hT := (e.lace_iff z t).mpr hzt
    rw [hz] at hT
    rcases (lace_down (a+1) b (e.vert t)).mp hT with ht|ht|ht
    · exact (hnt ht).elim
    · refine ⟨e,a,b,Or.inl ?_⟩
      ext q
      simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,hz,ht,fiveNativePathA]
    · refine ⟨e,a,b,Or.inr (Or.inl ?_)⟩
      ext q
      simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,hz,ht,fiveNativePathB,add_assoc]
  · have hT := (e.lace_iff z t).mpr hzt
    rw [hz] at hT
    rcases (lace_down (a+1) (b-1) (e.vert t)).mp hT with ht|ht|ht
    · have hEq : ({u,v,w,z,t}:Finset Vertex).image e.vert=fiveNativePathForcedSix a b := by
        ext q
        simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,hz,ht,fiveNativePathForcedSix]
      exact False.elim (fiveNativePathForcedSix_not_closed a b _ (hEq ▸ e.closedCluster H _ hc))
    · exact (hnt (by simpa using ht)).elim
    · refine ⟨e,a,b,Or.inr (Or.inr ?_)⟩
      ext q
      simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,hz,ht,fiveNativePathC,add_assoc]
  · exact (hnz (by simpa using hz)).elim

/-- A three-spoke center with one leaf extended by one core: after
the first three centers are oriented, exactly two native templates
remain (no equivalence between the two is assumed). -/
def fiveNativeForkA (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)}
def fiveNativeForkB (a b : ℤ) : Finset Vertex :=
  {(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b-1,false)}

theorem orient_five_fork_native (u v w x z : Vertex)
    (huw : u≠w) (hux : u≠x) (hwx : w≠x) (hvz : v≠z)
    (huv : lace u v) (hvw : lace v w) (hvx : lace v x) (hwz : lace w z) :
    ∃ e : Auto,∃ a b : ℤ,
      ({u,v,w,x,z}:Finset Vertex).image e.vert=fiveNativeForkA a b ∨
      ({u,v,w,x,z}:Finset Vertex).image e.vert=fiveNativeForkB a b := by
  obtain ⟨e,a,b,hu,hv,hw⟩:=orient_path_ordered u v w huw huv hvw
  have hX := (e.lace_iff v x).mpr hvx
  rw [hv] at hX
  have hxu : e.vert x≠(a,b,true) := fun h=>hux (e.vert.injective (hu.trans h.symm))
  have hxw : e.vert x≠(a+1,b,true) := fun h=>hwx (e.vert.injective (hw.trans h.symm))
  have hx : e.vert x=(a,b+1,true) := by
    rcases (lace_down a b _).mp hX with q|q|q
    · exact (hxu q).elim
    · exact q
    · exact (hxw q).elim
  have hZ := (e.lace_iff w z).mpr hwz
  rw [hw] at hZ
  have hnz : e.vert z≠(a,b,false) := fun h=>hvz (e.vert.injective (hv.trans h.symm))
  rcases (lace_up (a+1) b _).mp hZ with hz|hz|hz
  · refine ⟨e,a,b,Or.inl ?_⟩
    ext q
    simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,hx,hz,fiveNativeForkA]
  · refine ⟨e,a,b,Or.inr ?_⟩
    ext q
    simp [Finset.image_insert,Finset.image_singleton,hu,hv,hw,hx,hz,fiveNativeForkB]
  · exact (hnz (by simpa using hz)).elim

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.ExtendedForkPhysicalStructuralV1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix

/-- The literal matrix uses only the genuine public Hamiltonian. This
is exactly the previously proved physical weighted shift, not a new
or approximate graph model. -/
theorem loaded_eq (H : Finset C) (θ : V→V→ℝ) (W : V→V→ℝ) (r : V→ℝ) (t : ℝ) :
    loaded H θ W r t=loadedShift H θ W r (Subtype.val : verts H→V) t := by
  unfold loaded loadedShift Astra2.BenzenoidOneInterior.weightedShift loadedAdj
  rw [hamiltonian_eq_physicalAdj]
  rfl

theorem protected_eq (H : Finset C) (W : V→V→ℝ) (r : V→ℝ) :
    isProtected H W r=coreProtected H W r := rfl

theorem good_eq (H : Finset C) : good H=GoodLoadedBody H := by
  unfold good GoodLoadedBody
  simp only [protected_eq,loaded_eq]

end Astra2.ExtendedForkPhysicalStructuralV1
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- If an actual simple four-center full-triangle path has an
exterior adjacent full triangle, the five selected centers constitute
a closed component. This condition is inherited by subsets of cells. -/
def coreExtendedPathsClosed (H : Finset Cell) : Prop :=
  ∀ u v w z p : Vertex,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    cellsOf z⊆H → cellsOf p⊆H → u≠w → v≠z → u≠z →
    lace u v → lace v w → lace w z → p∉({u,v,w,z}:Finset Vertex) →
    (lace u p∨lace v p∨lace w p∨lace z p) →
    closedFullCluster H ({u,v,w,z,p}:Finset Vertex)

theorem coreExtendedPathsClosed_restrict {S H : Finset Cell} (hsub : S⊆H)
    (h : coreExtendedPathsClosed H) : coreExtendedPathsClosed S := by
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  have HC := h u v w z p (hu.trans hsub) (hv.trans hsub) (hw.trans hsub)
    (hz.trans hsub) (hp.trans hsub) huw hvz huz huv hvw hwz hpn hpa
  refine ⟨?_,?_⟩
  · intro j hj
    have HJ : j=u∨j=v∨j=w∨j=z∨j=p := by simpa using hj
    rcases HJ with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    exact HC.2 j hj k (hk.trans hsub) hkn

namespace TripleLattice

theorem Auto.extended_path_scope (e : Auto) {H : Finset Cell} (h : coreExtendedPathsClosed H) :
    coreExtendedPathsClosed (H.image e.cell) := by
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  obtain ⟨a,rfl⟩:=e.vert.surjective u
  obtain ⟨b,rfl⟩:=e.vert.surjective v
  obtain ⟨c,rfl⟩:=e.vert.surjective w
  obtain ⟨d,rfl⟩:=e.vert.surjective z
  obtain ⟨f,rfl⟩:=e.vert.surjective p
  have hfn : f∉({a,b,c,d}:Finset Vertex) := by
    intro hf
    apply hpn
    have hh := Finset.mem_image_of_mem e.vert hf
    simpa only [Finset.image_insert,Finset.image_singleton] using hh
  have hfa : lace a f∨lace b f∨lace c f∨lace d f := by
    rcases hpa with q|q|q|q
    · exact Or.inl ((e.lace_iff a f).mp q)
    · exact Or.inr (Or.inl ((e.lace_iff b f).mp q))
    · exact Or.inr (Or.inr (Or.inl ((e.lace_iff c f).mp q)))
    · exact Or.inr (Or.inr (Or.inr ((e.lace_iff d f).mp q)))
  have HC := h a b c d f ((e.full_iff _ _).mp hu) ((e.full_iff _ _).mp hv)
    ((e.full_iff _ _).mp hw) ((e.full_iff _ _).mp hz) ((e.full_iff _ _).mp hp)
    (fun q=>huw (congrArg e.vert q)) (fun q=>hvz (congrArg e.vert q))
    (fun q=>huz (congrArg e.vert q)) ((e.lace_iff _ _).mp huv)
    ((e.lace_iff _ _).mp hvw) ((e.lace_iff _ _).mp hwz) hfn hfa
  simpa only [Finset.image_insert,Finset.image_singleton] using e.closedCluster _ _ HC

/-- The first genuinely nonclosed four-path in the extended-closed
scope belongs to one of five literal native closed five-center shapes.
Three are paths, two are extended forks. No claim that these five
templates are pairwise nonisomorphic is needed. -/
theorem select_native_five_core (H : Finset Cell) (hB : IsBenzenoid H)
    (h : coreExtendedPathsClosed H) (hn : ¬corePathsClosed H) :
    ∃ e : Auto,∃ a b : ℤ,
      IsBenzenoid (H.image e.cell) ∧ coreExtendedPathsClosed (H.image e.cell) ∧
        (closedFullCluster (H.image e.cell) (fiveNativePathA a b) ∨
         closedFullCluster (H.image e.cell) (fiveNativePathB a b) ∨
         closedFullCluster (H.image e.cell) (fiveNativePathC a b) ∨
         closedFullCluster (H.image e.cell) (fiveNativeForkA a b) ∨
         closedFullCluster (H.image e.cell) (fiveNativeForkB a b)) := by
  classical
  unfold corePathsClosed at hn
  push_neg at hn
  obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz,hbad⟩:=hn
  let C : Finset Vertex := {u,v,w,z}
  have hfull : ∀ a∈C,cellsOf a⊆H := by
    intro a ha
    have ha' : a=u∨a=v∨a=w∨a=z := by simpa [C] using ha
    rcases ha' with rfl|rfl|rfl|rfl <;> assumption
  have hex : ∃ a∈C,∃ p : Vertex,cellsOf p⊆H ∧ p∉C ∧ lace a p := by
    by_contra he
    apply hbad
    refine ⟨hfull,?_⟩
    intro a ha p hp hpn
    by_contra hb
    have hne : a≠p := fun h=>hpn (h ▸ ha)
    have hh := actual_distinct_cells_inter_le_two a p hne
    exact he ⟨a,ha,p,hp,hpn,hne,by omega⟩
  obtain ⟨a,ha,p,hp,hpn,hap⟩:=hex
  have ha' : a=u∨a=v∨a=w∨a=z := by simpa [C] using ha
  have hpu : p≠u := fun q=>hpn (by simp [C,q])
  have hpv : p≠v := fun q=>hpn (by simp [C,q])
  have hpw : p≠w := fun q=>hpn (by simp [C,q])
  have hpz : p≠z := fun q=>hpn (by simp [C,q])
  have hpa : lace u p∨lace v p∨lace w p∨lace z p := by
    rcases ha' with rfl|rfl|rfl|rfl
    · exact Or.inl hap
    · exact Or.inr (Or.inl hap)
    · exact Or.inr (Or.inr (Or.inl hap))
    · exact Or.inr (Or.inr (Or.inr hap))
  have HC := h u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  let D : Finset Vertex := {u,v,w,z,p}
  have HD : closedFullCluster H D := HC
  have hor : ∃ e : Auto,∃ a b : ℤ,
      D.image e.vert=fiveNativePathA a b ∨ D.image e.vert=fiveNativePathB a b ∨
      D.image e.vert=fiveNativePathC a b ∨ D.image e.vert=fiveNativeForkA a b ∨
      D.image e.vert=fiveNativeForkB a b := by
    rcases hpa with hpu'|hpv'|hpw'|hpz'
    · have hset : ({p,u,v,w,z}:Finset Vertex)=D := by ext q; simp [D,or_comm,or_left_comm,or_assoc]
      obtain ⟨e,a,b,h0|h1|h2⟩:=orient_closed_five_path_native p u v w z hpv huw hvz
        (lace_symm hpu') huv hvw hwz (hset.symm ▸ HD)
      · exact ⟨e,a,b,Or.inl (hset ▸ h0)⟩
      · exact ⟨e,a,b,Or.inr (Or.inl (hset ▸ h1))⟩
      · exact ⟨e,a,b,Or.inr (Or.inr (Or.inl (hset ▸ h2)))⟩
    · have hset : ({u,v,w,p,z}:Finset Vertex)=D := by ext q; simp [D,or_comm,or_left_comm,or_assoc]
      obtain ⟨e,a,b,h0|h1⟩:=orient_five_fork_native u v w p z huw (Ne.symm hpu)
        (Ne.symm hpw) hvz huv hvw hpv' hwz
      · exact ⟨e,a,b,Or.inr (Or.inr (Or.inr (Or.inl (hset ▸ h0))))⟩
      · exact ⟨e,a,b,Or.inr (Or.inr (Or.inr (Or.inr (hset ▸ h1))))⟩
    · have hset : ({z,w,v,p,u}:Finset Vertex)=D := by ext q; simp [D,or_comm,or_left_comm,or_assoc]
      obtain ⟨e,a,b,h0|h1⟩:=orient_five_fork_native z w v p u (Ne.symm hvz)
        (Ne.symm hpz) (Ne.symm hpv) (Ne.symm huw) (lace_symm hwz)
        (lace_symm hvw) hpw' (lace_symm huv)
      · exact ⟨e,a,b,Or.inr (Or.inr (Or.inr (Or.inl (hset ▸ h0))))⟩
      · exact ⟨e,a,b,Or.inr (Or.inr (Or.inr (Or.inr (hset ▸ h1))))⟩
    · obtain ⟨e,a,b,h0|h1|h2⟩:=orient_closed_five_path_native u v w z p huw hvz
        (Ne.symm hpw) huv hvw hwz hpz' HC
      · exact ⟨e,a,b,Or.inl h0⟩
      · exact ⟨e,a,b,Or.inr (Or.inl h1)⟩
      · exact ⟨e,a,b,Or.inr (Or.inr (Or.inl h2))⟩
  obtain ⟨e,a,b,hEq⟩:=hor
  have hC := e.closedCluster H D HC
  refine ⟨e,a,b,e.benzenoid hB,e.extended_path_scope h,?_⟩
  rcases hEq with h0|h1|h2|h3|h4
  · exact Or.inl (h0 ▸ hC)
  · exact Or.inr (Or.inl (h1 ▸ hC))
  · exact Or.inr (Or.inr (Or.inl (h2 ▸ hC)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h3 ▸ hC))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h4 ▸ hC))))

end TripleLattice

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- The two bent five-center path continuations are exactly related
by the genuine physical lattice symmetry. -/
theorem fiveNativePathC_to_A (a b : ℤ) :
    (fiveNativePathC a b).image (shear.trans swap).vert =
      fiveNativePathA (b-1) (-a-b-1) := by
  ext q
  obtain ⟨i,j,s⟩:=q
  cases s <;>
    simp [fiveNativePathC,fiveNativePathA,Finset.image_insert,Finset.image_singleton,
      Auto.trans,shear,swap,shearVert,swapVert,Prod.mk.injEq] <;> omega

/-- Reflection interchanges the two extended forks. -/
theorem fiveNativeForkB_to_A (a b : ℤ) :
    (fiveNativeForkB a b).image ((swap.trans shear).trans swap).vert =
      fiveNativeForkA a (-a-b-1) := by
  ext q
  obtain ⟨i,j,s⟩:=q
  cases s <;>
    simp [fiveNativeForkB,fiveNativeForkA,Finset.image_insert,Finset.image_singleton,
      Auto.trans,shear,swap,shearVert,swapVert,Prod.mk.injEq] <;> omega

/-- The three native representatives suffice for the actual inherited
extended-closed-path family. This eliminates the two redundant
coordinate templates using physical symmetries, not graph relabeling
alone. -/
theorem select_native_five_core_three (H : Finset Cell) (hB : IsBenzenoid H)
    (h : coreExtendedPathsClosed H) (hn : ¬corePathsClosed H) :
    ∃ e : Auto,∃ a b : ℤ,
      IsBenzenoid (H.image e.cell) ∧ coreExtendedPathsClosed (H.image e.cell) ∧
        (closedFullCluster (H.image e.cell) (fiveNativePathA a b) ∨
         closedFullCluster (H.image e.cell) (fiveNativePathB a b) ∨
         closedFullCluster (H.image e.cell) (fiveNativeForkA a b)) := by
  obtain ⟨e,a,b,hK,hS,hA|hB'|hC|hF|hG⟩:=select_native_five_core H hB h hn
  · exact ⟨e,a,b,hK,hS,Or.inl hA⟩
  · exact ⟨e,a,b,hK,hS,Or.inr (Or.inl hB')⟩
  · let f := shear.trans swap
    let E := e.trans f
    have Himg : H.image E.cell=(H.image e.cell).image f.cell := by
      change H.image (f.cell ∘ e.cell)=_
      rw [Finset.image_image]
    have K := f.benzenoid hK
    have S := f.extended_path_scope hS
    have C := f.closedCluster (H.image e.cell) (fiveNativePathC a b) hC
    change closedFullCluster ((H.image e.cell).image f.cell) ((fiveNativePathC a b).image (shear.trans swap).vert) at C
    rw [fiveNativePathC_to_A,←Himg] at C
    exact ⟨E,b-1,-a-b-1,Himg.symm ▸ K,Himg.symm ▸ S,Or.inl C⟩
  · exact ⟨e,a,b,hK,hS,Or.inr (Or.inr hF)⟩
  · let f := (swap.trans shear).trans swap
    let E := e.trans f
    have Himg : H.image E.cell=(H.image e.cell).image f.cell := by
      change H.image (f.cell ∘ e.cell)=_
      rw [Finset.image_image]
    have K := f.benzenoid hK
    have S := f.extended_path_scope hS
    have C := f.closedCluster (H.image e.cell) (fiveNativeForkB a b) hG
    change closedFullCluster ((H.image e.cell).image f.cell) ((fiveNativeForkB a b).image ((swap.trans shear).trans swap).vert) at C
    rw [fiveNativeForkB_to_A,←Himg] at C
    exact ⟨E,a,-a-b-1,Himg.symm ▸ K,Himg.symm ▸ S,Or.inr (Or.inr C)⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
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

noncomputable def Auto.vertexEquiv (e : Auto) (H : Finset Cell) : (verts H)≃(verts (H.image e.cell)) where
  toFun u:=⟨e.vert u.val,(e.verts_iff H u.val).mpr u.property⟩
  invFun v:=⟨e.vert.symm v.val,(e.verts_iff H _).mp (by simpa using v.property)⟩
  left_inv u:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)

theorem Auto.loadedShift_reindex (e : Auto) (H : Finset Cell)
    (θ : Vertex → Vertex→ℝ) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (t : ℝ) :
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val : verts (H.image e.cell) → Vertex) t).submatrix (e.vertexEquiv H) (e.vertexEquiv H) =
      loadedShift H θ W r (Subtype.val : verts H → Vertex) t := by
  classical
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  ext u v
  have he (z : verts H) : (e.vertexEquiv H z).val=e.vert z.val := rfl
  simp only [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,he,
    (e.vertexEquiv H).injective.eq_iff,Auto.phase,Auto.diag,phaseZ,Equiv.symm_apply_apply,e.edge_iff]

lemma Auto.det_loadedShift (e : Auto) (H : Finset Cell)
    (θ : Vertex → Vertex→ℝ) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (t : ℝ) :
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val : verts (H.image e.cell) → Vertex) t).det =
      (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det := by
  rw [←Matrix.det_submatrix_equiv_self (e.vertexEquiv H),e.loadedShift_reindex]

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

theorem Auto.good_back (e : Auto) (H : Finset Cell)
    (hg : GoodLoadedBody (H.image e.cell)) : GoodLoadedBody H := by
  intro θ hθ W W' hW hW' hn hwle r r' hr hrle hp hp' t ht
  have h := hg (e.phase θ) (fun u v=>hθ _ _) (e.phase W) (e.phase W')
    (fun u v=>hW _ _) (fun u v=>hW' _ _) (fun u v=>hn _ _) (fun u v=>hwle _ _)
    (e.diag r) (e.diag r') (fun u=>hr _) (fun u=>hrle _)
    (e.protected W r hp) (e.protected W' r' hp') t ht
  rw [show (fun _ _ : Vertex=> (0:ℝ))=e.phase (fun _ _=>0) from rfl,
    e.det_loadedShift,e.det_loadedShift] at h
  exact h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix TripleLattice

def ForkStructuralNativeJoin (shape : ℤ→ℤ→Finset Vertex) : Prop :=
  ∀ (H : Finset Cell),IsBenzenoid H→∀ a b : ℤ,closedFullCluster H (shape a b)→
    (∀ K : Finset Cell,K⊆H→K.card<H.card→IsBenzenoid K→GoodLoadedBody K)→GoodLoadedBody H

/-- Excluding full support for either native five-path (not merely
closed support) gives an inherited family permitting arbitrary
numbers of actual native five-forks, and every smaller core. -/
def forkStructuralNoFivePathSupport (H : Finset Cell) : Prop :=
  ∀ (e : Auto) (a b : ℤ),
    ¬(∀ v∈fiveNativePathA a b,cellsOf v⊆H.image e.cell) ∧
    ¬(∀ v∈fiveNativePathB a b,cellsOf v⊆H.image e.cell)

lemma forkStructuralNoFivePathSupport_restrict {S H : Finset Cell} (hsub : S⊆H)
    (h : forkStructuralNoFivePathSupport H) : forkStructuralNoFivePathSupport S := by
  intro e a b
  have E : S.image e.cell⊆H.image e.cell := Finset.image_subset_image hsub
  exact ⟨fun A=>(h e a b).1 (fun v hv=>(A v hv).trans E),
    fun B=>(h e a b).2 (fun v hv=>(B v hv).trans E)⟩

lemma TripleLattice.Auto.fork_structural_no_five_path_scope (e : Auto) {H : Finset Cell} (h : forkStructuralNoFivePathSupport H) :
    forkStructuralNoFivePathSupport (H.image e.cell) := by
  intro f a b
  have E : (H.image e.cell).image f.cell=H.image (e.trans f).cell := by
    change _=H.image (f.cell ∘ e.cell)
    rw [Finset.image_image]
  rw [E]
  exact h (e.trans f) a b

def forkStructuralExtendedOnly (H : Finset Cell) : Prop :=
  coreExtendedPathsClosed H ∧ forkStructuralNoFivePathSupport H

lemma forkStructuralExtendedOnly_restrict {S H : Finset Cell} (hsub : S⊆H) (h : forkStructuralExtendedOnly H) :
    forkStructuralExtendedOnly S := ⟨coreExtendedPathsClosed_restrict hsub h.1,forkStructuralNoFivePathSupport_restrict hsub h.2⟩

/-- Genuine narrower arbitrary-size family: it requires no path-A/B
scalar theorem, and the sole remaining five-center mathematical
hypothesis is the physical ForkA joining theorem. -/
theorem fork_structural_good_body_of_joins
    (hF : ForkStructuralNativeJoin fiveNativeForkA)
    (hBase : ∀ H : Finset Cell,IsBenzenoid H→corePathsClosed H→GoodLoadedBody H)
    (H : Finset Cell) (hB : IsBenzenoid H) (h : forkStructuralExtendedOnly H) : GoodLoadedBody H := by
  classical
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih=>
    by_cases hclosed : corePathsClosed H
    · exact hBase H hB hclosed
    · obtain ⟨e,a,b,hK,hscope,hshape⟩:=select_native_five_core_three H hB h.1 hclosed
      let K:=H.image e.cell
      have hcard : K.card=n := by
        rw [←hn]
        exact Finset.card_image_of_injective H e.cell.injective
      have Hscope : forkStructuralExtendedOnly K := ⟨hscope,e.fork_structural_no_five_path_scope h.2⟩
      have hsmall (L : Finset Cell) (hsub : L⊆K) (hlt : L.card<K.card) (hL : IsBenzenoid L) : GoodLoadedBody L :=
        ih L.card (by rw [←hcard];exact hlt) L hL (forkStructuralExtendedOnly_restrict hsub Hscope) rfl
      rcases hshape with A|B|F
      · exact ((h.2 e a b).1 A.1).elim
      · exact ((h.2 e a b).2 B.1).elim
      · exact e.good_back H (hF K hK a b F hsmall)

theorem fork_structural_energy_of_good_loaded_body (H : Finset Cell) (Hgood : GoodLoadedBody H)
    (θ : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0) := by
  let W : Vertex → Vertex→ℝ := fun _ _=>1
  let r : Vertex→ℝ := fun _=>1
  have hc : coreProtected H W r := by
    intro a b s he
    exact ⟨by simp [unloadedAt,W,r],fun _=>by simp [unloadedAt,W,r]⟩
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb' : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift,←unweighted_loaded_eq_physical,←unweighted_loaded_eq_physical]
    exact Hgood θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
      (by simp) r r (by simp [r]) (by simp) hc hc _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb']
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb' t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2

/-- Literal absence of a five-distinct-center simple four-edge path.
The lace relation is bipartite, so all cross-colour inequalities
are automatic; these are all possible same-colour repeats. -/
def forkStructuralNoFiveSimplePath (H : Finset Cell) : Prop :=
  ∀ u v w z p : Vertex,cellsOf u⊆H→cellsOf v⊆H→cellsOf w⊆H→cellsOf z⊆H→cellsOf p⊆H→
    u≠w→v≠z→w≠p→u≠p→lace u v→lace v w→lace w z→lace z p→False

theorem TripleLattice.Auto.fork_structural_no_five_simple_path (e : Auto) {H : Finset Cell}
    (h : forkStructuralNoFiveSimplePath H) : forkStructuralNoFiveSimplePath (H.image e.cell) := by
  intro u v w z p hu hv hw hz hp huw hvz hwp hup huv hvw hwz hzp
  obtain ⟨a,rfl⟩:=e.vert.surjective u
  obtain ⟨b,rfl⟩:=e.vert.surjective v
  obtain ⟨c,rfl⟩:=e.vert.surjective w
  obtain ⟨d,rfl⟩:=e.vert.surjective z
  obtain ⟨f,rfl⟩:=e.vert.surjective p
  exact h a b c d f ((e.full_iff _ _).mp hu) ((e.full_iff _ _).mp hv) ((e.full_iff _ _).mp hw)
    ((e.full_iff _ _).mp hz) ((e.full_iff _ _).mp hp)
    (fun q=>huw (congrArg e.vert q)) (fun q=>hvz (congrArg e.vert q))
    (fun q=>hwp (congrArg e.vert q)) (fun q=>hup (congrArg e.vert q))
    ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw) ((e.lace_iff _ _).mp hwz) ((e.lace_iff _ _).mp hzp)

theorem forkStructuralNoFiveSimplePath_support {H : Finset Cell}
    (h : forkStructuralNoFiveSimplePath H) : forkStructuralNoFivePathSupport H := by
  intro e a b
  have E := e.fork_structural_no_five_simple_path h
  have l0 : lace (a,b,true) (a,b,false) := (lace_up a b _).mpr (Or.inl rfl)
  have l1 : lace (a,b,false) (a+1,b,true) := (lace_down a b _).mpr (Or.inr (Or.inr rfl))
  have l2 : lace (a+1,b,true) (a+1,b,false) := (lace_up (a+1) b _).mpr (Or.inl rfl)
  constructor
  · intro A
    exact E (a,b,true) (a,b,false) (a+1,b,true) (a+1,b,false) (a+1,b+1,true)
      (A _ (by simp [fiveNativePathA])) (A _ (by simp [fiveNativePathA])) (A _ (by simp [fiveNativePathA]))
      (A _ (by simp [fiveNativePathA])) (A _ (by simp [fiveNativePathA]))
      (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
      (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
      l0 l1 l2 ((lace_down (a+1) b _).mpr (Or.inr (Or.inl rfl)))
  · intro B
    exact E (a,b,true) (a,b,false) (a+1,b,true) (a+1,b,false) (a+2,b,true)
      (B _ (by simp [fiveNativePathB])) (B _ (by simp [fiveNativePathB])) (B _ (by simp [fiveNativePathB]))
      (B _ (by simp [fiveNativePathB])) (B _ (by simp [fiveNativePathB]))
      (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
      (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
      l0 l1 l2 ((lace_down (a+1) b _).mpr (Or.inr (Or.inr (by congr 1 <;> omega))))


/-- Pure structural extension: a genuine physical five-fork joining
lemma plus the stronger loaded closed-four base gives all arbitrary-size
closed five-fork components. The old base proof itself is not imported. -/
theorem fork_structural_extended_energy
    (hF : ForkStructuralNativeJoin fiveNativeForkA)
    (hBase : ∀ H : Finset Cell,IsBenzenoid H→corePathsClosed H→GoodLoadedBody H)
    (H : Finset Cell) (hB : IsBenzenoid H) (h : coreExtendedPathsClosed H) (hn : forkStructuralNoFiveSimplePath H)
    (θ : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0) := by
  exact fork_structural_energy_of_good_loaded_body H
    (fork_structural_good_body_of_joins hF hBase H hB ⟨h,forkStructuralNoFiveSimplePath_support hn⟩) θ hθ
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.ExtendedForkPhysicalStructuralV1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex TripleLattice

theorem actual_structural_induction : H3 := by
  intro hF hBase
  have F : ForkStructuralNativeJoin fiveNativeForkA := by
    intro H hB a b hC hsmall
    rw [←good_eq]
    apply hF H hB a b hC
    intro K hK hcard hBK
    rw [good_eq]
    exact hsmall K hK hcard hBK
  have B : ∀ H : Finset C,IsBenzenoid H→corePathsClosed H→GoodLoadedBody H := by
    intro H hB h
    rw [←good_eq]
    exact hBase H hB h
  dsimp only [Family]
  intro H hB he hn θ hs
  exact fork_structural_extended_energy F B H hB
    (show coreExtendedPathsClosed H from he) (show forkStructuralNoFiveSimplePath H from hn) θ hs
end Astra2.ExtendedForkPhysicalStructuralV1
end

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
open TripleLattice
/-- Native physical four-path joins, with arbitrary original protected
weights, separated completely from the global lattice induction. -/
def ClosedFourNativeJoin (F : ℤ→ℤ→Finset Vertex) : Prop :=
  ∀ H,IsBenzenoid H→∀ a b:ℤ,closedFullCluster H (F a b)→
    (∀ K : Finset Cell,K⊆H→K.card<H.card→IsBenzenoid K→GoodLoadedBody K)→
    GoodLoadedBody H
theorem good_body_closed_four_from_native_joins
    (hs : ClosedFourNativeJoin straightNativePathCluster)
    (hb : ClosedFourNativeJoin bentNativePathCluster)
    (hbase : ∀ H,IsBenzenoid H→coreNoFourPath H→GoodLoadedBody H)
    (H : Finset Cell) (hB : IsBenzenoid H) (h : corePathsClosed H) : GoodLoadedBody H := by
  classical
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hno : coreNoFourPath H
    · exact hbase H hB hno
    · obtain ⟨e,a,b,hK,hscope,hclosed⟩:=select_native_four_path H hB h hno
      let K := H.image e.cell
      have hcard : K.card=n := by
        rw [←hn]
        exact Finset.card_image_of_injective H e.cell.injective
      have hsmall (S : Finset Cell) (hsub : S⊆K) (hlt : S.card<K.card)
          (hBS : IsBenzenoid S) : GoodLoadedBody S := by
        exact ih S.card (hcard ▸ hlt) S hBS (corePathsClosed_restrict hsub hscope) rfl
      rcases hclosed with hS|hB'
      · exact e.good_back H (hs K hK a b hS hsmall)
      · exact e.good_back H (hb K hK a b hB' hsmall)
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

namespace Astra2.ForkAWeightedNativeBaseStandaloneV1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex TripleLattice
theorem actual_weighted_native_base_induction : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro hs hb hn H hB hp
  have S : ClosedFourNativeJoin straightNativePathCluster := by
    intro K hK a b hC hsm
    rw [←Astra2.ExtendedForkPhysicalStructuralV1.good_eq]
    apply hs K hK a b hC
    intro A hA hl hBA
    change Astra2.ExtendedForkPhysicalStructuralV1.good A
    rw [Astra2.ExtendedForkPhysicalStructuralV1.good_eq]
    exact hsm A hA hl hBA
  have T : ClosedFourNativeJoin bentNativePathCluster := by
    intro K hK a b hC hsm
    rw [←Astra2.ExtendedForkPhysicalStructuralV1.good_eq]
    apply hb K hK a b hC
    intro A hA hl hBA
    change Astra2.ExtendedForkPhysicalStructuralV1.good A
    rw [Astra2.ExtendedForkPhysicalStructuralV1.good_eq]
    exact hsm A hA hl hBA
  have N : ∀ K,IsBenzenoid K→coreNoFourPath K→GoodLoadedBody K := by
    intro K hK hk
    rw [←Astra2.ExtendedForkPhysicalStructuralV1.good_eq]
    exact hn K hK hk
  change Astra2.ExtendedForkPhysicalStructuralV1.good H
  rw [Astra2.ExtendedForkPhysicalStructuralV1.good_eq]
  exact good_body_closed_four_from_native_joins S T N H hB hp

end Astra2.ForkAWeightedNativeBaseStandaloneV1

/- Credit: @nlhoahiep (problem), merged reduction authors, @damred. Native weighted four-path gluing induction, independent of the two local scalar proofs. -/
theorem checked : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := Astra2.ForkAWeightedNativeBaseStandaloneV1.actual_weighted_native_base_induction

end ClusterBaseD

#print axioms ClusterBaseD.checked
