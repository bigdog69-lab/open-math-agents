import BaseDPart6

namespace ClusterBaseD


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

/-- After alignment, each same-colour sector is replaceable using only its
five physical determinant invariants, with all other sector data fixed. -/
theorem alignedScore_replace_same (x a c : ℝ) (s s' e f g : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (he : e.Valid x) (hf : CrossValid x f) (hg : CrossValid x g)
    (hle : s.InvariantsLE s') :
    alignedScore a c s e f g ≤ alignedScore a c s' e f g := by
  obtain ⟨hDe,heα,heβ,heb,heh,_,_,heP⟩ := he
  obtain ⟨hDf,hfα,hfβ,hfb,hfA,hfB⟩ := hf
  obtain ⟨hDg,hgα,hgβ,hgb,hgA,hgB⟩ := hg
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have ha1 : a≤1 := by rw [ha]; unfold centerA; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have haq : a*(1+x)=x := by rw [ha]; unfold centerA; field_simp [show 1+x≠0 by linarith]
  have hca : a*(1+a)+c^2=x := by linarith only [haq,hcc]
  let d1 := 1+a+f.α
  let d2 := 1+a+g.α
  let d3 := 1+a+e.α+f.β
  let d4 := 1+a+e.β+g.β
  let q := a-e.b
  let U := c+f.b
  let V := c+g.b
  have h1 : 0<d1 := by dsimp [d1]; positivity
  have h2 : 0<d2 := by dsimp [d2]; positivity
  have h3 : 0<d3 := by dsimp [d3]; positivity
  have h4 : 0<d4 := by dsimp [d4]; positivity
  have hQ : 0≤d3*d4-q^2 := (pair_block_det_positive a e.α e.β e.b f.β g.β
    ha0 heα heβ heb hfβ hgβ heP).le
  have hP0 : 0≤d1*d2-a^2 := by
    simpa [d1,d2] using (pair_block_det_positive a 0 0 0 f.α g.α
      ha0 (by norm_num) (by norm_num) (by norm_num) hfα hgα (by norm_num)).le
  let K := alignedDet a q U V c d1 d2 d3 d4
  let A := d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4
  let B := d1*(d3*d4-q^2)+U^2*d4-2*U*c*q+c^2*d3
  let P := d3*d4-q^2
  let C := 2*(a*(d3*d4-q^2)+c*(U*d4+V*d3)-q*(U*V+c^2))
  have hK : 0≤K := alignedDet_nonneg _ _ _ _ _ _ _ _ _ h1 h3 hP0 hQ
  have hA0 : 0≤A := aligned_cofactor_nonneg _ _ _ _ _ _ h2.le h3 hQ
  have hB0 : 0≤B := by
    dsimp [B]
    have H := aligned_cofactor_nonneg d1 d4 d3 q U c h1.le h4 (by simpa [mul_comm] using hQ)
    linarith only [H]
  have hC0 : 0≤C := by
    unfold C d3 d4 q U V
    apply mul_nonneg (by norm_num)
    exact aligned_same_coefficient_nonneg a e.b c f.b g.b _ _
      ha0 ha1 heb hc hfb hgb (by linarith) (by linarith)
      (singleton_coefficient_bound x a c e.b e.α e.β f.β g.β f.b g.b
        hx ha0 hca heα heβ hfβ hgβ heP hfB hgB)
  have form (r : SectorData) : alignedScore a c r e f g =
      (e.D*f.D*g.D)*(K*r.D+A*(r.D*r.α)+B*(r.D*r.β)+
        P*(r.D*(r.α*r.β-r.b^2))+C*(r.D*r.b)) := by
    unfold alignedScore
    have H := aligned_same_update a q U V c d1 d2 d3 d4 r.α r.β r.b
    unfold d1 d2 d3 d4 q U V at H
    rw [show 1+a+r.α+f.α=1+a+f.α+r.α by ring,
      show 1+a+r.β+g.α=1+a+g.α+r.β by ring,H]
    unfold K A B P C d1 d2 d3 d4 q U V
    ring
  rw [form,form]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hK) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hQ))
    (mul_le_mul_of_nonneg_left hC hC0)

/-- Same for an opposite-colour sector: the signed principal minor
invariant is now D*(αβ+b²), with the plus sign forced by the exact block. -/
theorem alignedScore_replace_cross (x a c : ℝ) (s e f f' g : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (he : e.Valid x) (hg : CrossValid x g)
    (hle : CrossInvLE f f') :
    alignedScore a c s e f g ≤ alignedScore a c s e f' g := by
  obtain ⟨hDs,hsα,hsβ,hsb,hsh,_,_,hsP⟩ := hs
  obtain ⟨hDe,heα,heβ,heb,heh,_,_,heP⟩ := he
  obtain ⟨hDg,hgα,hgβ,hgb,hgA,hgB⟩ := hg
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  let d1 := 1+a+s.α
  let d2 := 1+a+s.β+g.α
  let d3 := 1+a+e.α
  let d4 := 1+a+e.β+g.β
  let p := a-s.b
  let q := a-e.b
  let V := c+g.b
  have h1 : 0<d1 := by dsimp [d1]; positivity
  have h2 : 0<d2 := by dsimp [d2]; positivity
  have h3 : 0<d3 := by dsimp [d3]; positivity
  have h4 : 0<d4 := by dsimp [d4]; positivity
  have hP0 : 0≤d1*d2-p^2 := by
    simpa [d1,d2,p] using (pair_block_det_positive a s.α s.β s.b 0 g.α
      ha0 hsα hsβ hsb (by norm_num) hgα hsP).le
  have hQ : 0≤d3*d4-q^2 := by
    simpa [d3,d4,q] using (pair_block_det_positive a e.α e.β e.b 0 g.β
      ha0 heα heβ heb (by norm_num) hgβ heP).le
  let K := alignedDet p q c V c d1 d2 d3 d4
  let A := d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4
  let B := d4*(d1*d2-p^2)+V^2*d1-2*V*c*p+c^2*d2
  let P := d2*d4+V^2
  let C := 2*(c*(d2*d4+V^2)-V*c^2+V*p*q-c*d2*q-c*d4*p)
  have hK : 0≤K := alignedDet_nonneg _ _ _ _ _ _ _ _ _ h1 h3 hP0 hQ
  have hA0 : 0≤A := aligned_cofactor_nonneg _ _ _ _ _ _ h2.le h3 hQ
  have hB0 : 0≤B := aligned_cofactor_nonneg _ _ _ _ _ _ h4.le h1 hP0
  have hP1 : 0≤P := by unfold P; positivity
  have hC0 : 0≤C := by
    unfold C d2 d4 p q V
    apply mul_nonneg (by norm_num)
    exact aligned_cross_coefficient_nonneg x a s.b e.b c g.b _ _
      ha0 hsb heb (by linarith) hc hgb (by linarith) (by linarith) hcc
  have form (r : SectorData) : alignedScore a c s e r g =
      (s.D*e.D*g.D)*(K*r.D+A*(r.D*r.α)+B*(r.D*r.β)+
        P*(r.D*(r.α*r.β+r.b^2))+C*(r.D*r.b)) := by
    unfold alignedScore
    have H := aligned_cross_update p q c V c d1 d2 d3 d4 r.α r.β r.b
    unfold d1 d2 d3 d4 p q V at H
    rw [H]
    unfold K A B P C d1 d2 d3 d4 p q V
    ring
  rw [form,form]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hK) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hP1))
    (mul_le_mul_of_nonneg_left hC hC0)

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

def flipSector (s : SectorData) : SectorData := ⟨s.D,s.β,s.α,s.b⟩

lemma flip_same_valid (x : ℝ) (s : SectorData) (h : s.Valid x) : (flipSector s).Valid x := by
  obtain ⟨hD,hA,hB,hb,hh,hAA,hBB,hP⟩ := h
  exact ⟨hD,hB,hA,hb,hh,hBB,hAA,by simpa [flipSector,mul_comm] using hP⟩

lemma flip_cross_valid (x : ℝ) (s : SectorData) (h : CrossValid x s) : CrossValid x (flipSector s) :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

lemma flip_same_inv (s t : SectorData) (h : s.InvariantsLE t) : (flipSector s).InvariantsLE (flipSector t) := by
  obtain ⟨hD,hA,hB,hP,hC⟩ := h
  exact ⟨hD,hB,hA,by simpa [flipSector,mul_comm] using hP,hC⟩

lemma flip_cross_inv (s t : SectorData) (h : CrossInvLE s t) : CrossInvLE (flipSector s) (flipSector t) := by
  obtain ⟨hD,hA,hB,hP,hC⟩ := h
  exact ⟨hD,hB,hA,by simpa [flipSector,mul_comm] using hP,hC⟩

lemma alignedScore_swap_groups (a c : ℝ) (s e f g : SectorData) :
    alignedScore a c s e f g = alignedScore a c e s (flipSector f) (flipSector g) := by
  simp [alignedScore,alignedDet,flipSector]
  ring

lemma alignedScore_swap_columns (a c : ℝ) (s e f g : SectorData) :
    alignedScore a c s e f g = alignedScore a c (flipSector s) (flipSector e) g f := by
  simp [alignedScore,alignedDet,flipSector]
  ring

theorem alignedScore_replace_second_same (x a c : ℝ) (s e e' f g : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (hf : CrossValid x f) (hg : CrossValid x g)
    (h : e.InvariantsLE e') :
    alignedScore a c s e f g ≤ alignedScore a c s e' f g := by
  rw [alignedScore_swap_groups a c s e f g,alignedScore_swap_groups a c s e' f g]
  exact alignedScore_replace_same x a c e e' s (flipSector f) (flipSector g)
    hx ha hc hcc hs (flip_cross_valid _ _ hf) (flip_cross_valid _ _ hg) h

theorem alignedScore_replace_second_cross (x a c : ℝ) (s e f g g' : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (he : e.Valid x) (hf : CrossValid x f)
    (h : CrossInvLE g g') :
    alignedScore a c s e f g ≤ alignedScore a c s e f g' := by
  rw [alignedScore_swap_columns a c s e f g,alignedScore_swap_columns a c s e f g']
  exact alignedScore_replace_cross x a c (flipSector s) (flipSector e) g g' f
    hx ha hc hcc (flip_same_valid _ _ hs) (flip_same_valid _ _ he) hf h

/-- Entire four-sector scalar determinant comparison with arbitrary phases
and all five exact invariants for every physical same/cross sector. -/
theorem four_sector_invariant_comparison (x a c : ℝ) (s s' e e' f f' g g' : SectorData)
    (φ ψ η ξ : ℝ) (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (hs' : s'.Valid x) (he : e.Valid x) (he' : e'.Valid x)
    (hf : CrossValid x f) (hf' : CrossValid x f') (hg : CrossValid x g) (hg' : CrossValid x g')
    (hss : s.InvariantsLE s') (hee : e.InvariantsLE e')
    (hff : CrossInvLE f f') (hgg : CrossInvLE g g') :
    adjacentScore a c s e f g φ ψ η ξ ≤ adjacentScore a c s' e' f' g' 0 0 0 0 := by
  rw [alignedScore_eq]
  calc
    _ ≤ alignedScore a c s e f g := adjacentScore_align x a c s e f g φ ψ η ξ hx ha hc hcc hs he hf hg
    _ ≤ alignedScore a c s' e f g := alignedScore_replace_same x a c s s' e f g hx ha hc hcc he hf hg hss
    _ ≤ alignedScore a c s' e' f g := alignedScore_replace_second_same x a c s' e e' f g hx ha hc hcc hs' hf hg hee
    _ ≤ alignedScore a c s' e' f' g := alignedScore_replace_cross x a c s' e' f f' g hx ha hc hcc hs' he' hg hff
    _ ≤ alignedScore a c s' e' f' g' := alignedScore_replace_second_cross x a c s' e' f' g g' hx ha hc hcc hs' he' hf' hgg

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loaded_two_adjacent_det_compare {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (W W' : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0≤W u v) (hle : ∀ u v,W u v≤W' u v)
    (r r' : Vertex → ℝ) (hr : ∀ u,1≤r u) (hrle : ∀ u,r u≤r' u)
    (hc : ∀ k,unloadedAt W r (pairCenter a b o k))
    (hport : ∀ k,unloadedAt W r (pairPort a b o k))
    (hc' : ∀ k,unloadedAt W' r' (pairCenter a b o k))
    (hport' : ∀ k,unloadedAt W' r' (pairPort a b o k))
    (t : ℝ) (ht : 0<t) :
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := pairTreePhase a b o θ
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (pairTreePotential a b o θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  obtain ⟨hgC,hgP⟩ := pairTreePhase_zero a b o θ hθ
  have hr' (u : Vertex) : 1≤r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hle u v)
  have hp (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←loadedShift_pairGauge_det H θ W r (pairTreePotential a b o θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖≤‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hp ψ hψ W hW r hr).le,
    complex_norm_eq_re_of_nonneg _ (hp θ₀ hθ₀ W' hW' r' hr').le,
    loaded_pair_full_det_factorization p ψ hψ hgC hgP W hW r hr hc hport t,
    loaded_pair_full_det_factorization p θ₀ hθ₀ (by simp [θ₀]) (by simp [θ₀]) W' hW' r' hr' hc' hport' t]
  let S (i : Fin 4) := loadedPairS p i ψ W r t
  let S' (i : Fin 4) := loadedPairS p i θ₀ W' r' t
  let d (i : Fin 4) := dataOf (loadedPairD p i ψ W r t).det.re (S i)
  let d' (i : Fin 4) := dataOf (loadedPairD p i θ₀ W' r' t).det.re (S' i)
  obtain ⟨hS0,hd0⟩ := loadedPairSame_valid p 0 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hS1,hd1⟩ := loadedPairSame_valid p 1 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hS2,hskew2,hd2⟩ := loadedPairCross_valid p 2 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hS3,hskew3,hd3⟩ := loadedPairCross_valid p 3 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hS0',hd0'⟩ := loadedPairSame_valid p 0 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hS1',hd1'⟩ := loadedPairSame_valid p 1 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hS2',hskew2',hd2'⟩ := loadedPairCross_valid p 2 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hS3',hskew3',hd3'⟩ := loadedPairCross_valid p 3 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨φ,hφ⟩ := same_shape_exists (loadedPairD p 0 ψ W r t).det.re (S 0) hS0
  obtain ⟨χ,hχ⟩ := same_shape_exists (loadedPairD p 1 ψ W r t).det.re (S 1) hS1
  obtain ⟨η,hη⟩ := cross_shape_exists (loadedPairD p 2 ψ W r t).det.re (S 2) hS2 hskew2
  obtain ⟨ξ,hξ⟩ := cross_shape_exists (loadedPairD p 3 ψ W r t).det.re (S 3) hS3 hskew3
  have h0' : SameShape (S' 0) (d' 0) 0 :=
    same_shape_zero _ _ hS0' (loaded_pair_actual_same_zero p 0 (Or.inl rfl) hB huniq W' hW' hn' r' hr' hport' t ht.le)
  have h1' : SameShape (S' 1) (d' 1) 0 :=
    same_shape_zero _ _ hS1' (loaded_pair_actual_same_zero p 1 (Or.inr rfl) hB huniq W' hW' hn' r' hr' hport' t ht.le)
  have h2' : CrossShape (S' 2) (d' 2) 0 :=
    cross_shape_zero _ _ hS2' hskew2' (loaded_pair_actual_cross_zero p 2 (by decide) hB huniq W' hW' hn' r' hr' hport' t ht.le)
  have h3' : CrossShape (S' 3) (d' 3) 0 :=
    cross_shape_zero _ _ hS3' hskew3' (loaded_pair_actual_cross_zero p 3 (by decide) hB huniq W' hW' hn' r' hr' hport' t ht.le)
  have hmat : pairTerminalSum S+centralContribution t =
      adjacentCore (centerA (t^2)) (t*centerA (t^2)) (d 0) (d 1) (d 2) (d 3) φ χ η ξ :=
    pair_core_representation t S _ _ _ _ φ χ η ξ hφ hχ hη hξ
  have hmat' : pairTerminalSum S'+centralContribution t =
      adjacentCore (centerA (t^2)) (t*centerA (t^2)) (d' 0) (d' 1) (d' 2) (d' 3) 0 0 0 0 :=
    pair_core_representation t S' _ _ _ _ 0 0 0 0 h0' h1' h2' h3'
  change ((∏ i : Fin 4,(loadedPairD p i ψ W r t).det)*((1+t^2:ℝ):ℂ)*
      (pairTerminalSum S+centralContribution t).det).re ≤
    ((∏ i : Fin 4,(loadedPairD p i θ₀ W' r' t).det)*((1+t^2:ℝ):ℂ)*
      (pairTerminalSum S'+centralContribution t).det).re
  rw [hmat,hmat']
  have hprod (ϕ : Vertex → Vertex → ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      ∏ i : Fin 4,(loadedPairD p i ϕ A R t).det =
        ((∏ i : Fin 4,(loadedPairD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (loadedPairD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,mul_zero,add_zero]
  have hle := four_sector_invariant_comparison (t^2) (centerA (t^2)) (t*centerA (t^2))
    (d 0) (d' 0) (d 1) (d' 1) (d 2) (d' 2) (d 3) (d' 3) φ χ η ξ
    (by positivity) rfl (by unfold centerA; positivity) (pair_center_scalar_rel t)
    hd0 hd0' hd1 hd1' hd2 hd2' hd3 hd3'
    (loaded_pair_same_invariants hB huniq p 0 (Or.inl rfl) ψ hψ W W' hW hW' hn hle r r' hr hrle hport hport' t ht.le)
    (loaded_pair_same_invariants hB huniq p 1 (Or.inr rfl) ψ hψ W W' hW hW' hn hle r r' hr hrle hport hport' t ht.le)
    (loaded_pair_cross_invariants hB huniq p 2 (Or.inl rfl) ψ hψ W W' hW hW' hn hle r r' hr hrle hport hport' t ht.le)
    (loaded_pair_cross_invariants hB huniq p 3 (Or.inr rfl) ψ hψ W W' hW hW' hn hle r r' hr hrle hport hport' t ht.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  calc
    _ = (1+t^2)*adjacentScore (centerA (t^2)) (t*centerA (t^2)) (d 0) (d 1) (d 2) (d 3) φ χ η ξ := by
      unfold adjacentScore
      change ((d 0).D*(d 1).D*(d 2).D*(d 3).D)*(1+t^2)*_ = _
      ring
    _ ≤ (1+t^2)*adjacentScore (centerA (t^2)) (t*centerA (t^2)) (d' 0) (d' 1) (d' 2) (d' 3) 0 0 0 0 :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by
      unfold adjacentScore
      change _ = ((d' 0).D*(d' 1).D*(d' 2).D*(d' 3).D)*(1+t^2)*_
      ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- Each of the four physical outer ports of the adjacent pair is a true
terminal of its own complete original lattice vertex. -/
lemma pairPort_is_core_terminal (a b : ℤ) (o : Fin 3) (k : Fin 4) :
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

/-- The actual weighted adjacent-pair body satisfies the strong protected
body property, allowing arbitrary previously added safe outside loads.
This is stronger than the original unweighted exactly-two result. -/
theorem good_two_adjacent_body_oriented (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=pairCenter a b o 0∨w=pairCenter a b o 1) :
    GoodLoadedBody H := by
  classical
  obtain ⟨p⟩ := pair_partition H hB hu hv (pair_lace_centers a b o) huniq
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 2) : cellsOf (pairCenter a b o k)⊆H := by
    fin_cases k
    · exact hu
    · exact hv
  have protect (A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (pairCenter a b o k)) ∧
        ∀ k,unloadedAt A R (pairPort a b o k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : pairCenter a b o k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := pairPort_is_core_terminal a b o k
      rw [hj]
      have hk := hfull (pairPortCenterIndex k)
      generalize he : pairCenter a b o (pairPortCenterIndex k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  exact loaded_two_adjacent_det_compare hB huniq p θ hθ W W' hW hW' hn hle
    r r' hr hrle hc hm hc' hm' t ht

theorem good_two_adjacent_body (H : Finset Cell) (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : GoodLoadedBody H := by
  have orient (a b : ℤ) (w : Vertex) (ha : cellsOf (a,b,true)⊆H)
      (hw : cellsOf w⊆H) (hl : lace (a,b,true) w)
      (hs : ∀ z : Vertex,cellsOf z⊆H→z=(a,b,true)∨z=w) : GoodLoadedBody H := by
    rcases (lace_up a b w).mp hl with rfl|rfl|rfl
    · exact good_two_adjacent_body_oriented H hB a b 0 ha hw hs
    · exact good_two_adjacent_body_oriented H hB a b 1 ha hw hs
    · exact good_two_adjacent_body_oriented H hB a b 2 ha hw hs
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp huv with rfl|rfl|rfl
    · exact orient a b (a,b,false) hv hu (lace_symm huv) (fun z hz=>(huniq z hz).symm)
    · exact orient a (b+1) (a,b,false) hv hu (lace_symm huv) (fun z hz=>(huniq z hz).symm)
    · exact orient (a+1) b (a,b,false) hv hu (lace_symm huv) (fun z hz=>(huniq z hz).symm)
  · exact orient a b v hu hv huv huniq

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma locallyIsolatedPair_symm {H : Finset Cell} {u v : Vertex}
    (h : locallyIsolatedPair H u v) : locallyIsolatedPair H v u :=
  fun w hw huv hwu=>(h w hw hwu huv).symm

/-- The selected adjacent pair's two stars are disjoint from the
protected star of any third actual full elementary triangle. A third
full center cannot be a common terminal, even if it shares a cell
with one of the selected pair. -/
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
    Astra2.BenzenoidCoreCombinatorics.common_terminal_forces_full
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

/-- All six physical selected pair vertices are safe in each actual
rooted sector, since both selected centers occur in both shared roots
2 and 3 and therefore neither is a full center of any individual sector. -/
theorem selected_pair_partition_core_away {H : Finset Cell}
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o))
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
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
  obtain ⟨j,hj⟩ := pairPort_is_core_terminal a b o k
  rw [hj]
  exact (starSafe (pairPortCenterIndex k)).2 j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter00V1.lean 46e635bd5e53c83dd3b09b1fc93f5ef4913beb9e -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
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

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/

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

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter01V1.lean 9fbc034fb8fce82b258cff64d59649a1c3821c3c -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Actual core intersection guarantee, assembled from the three separately
verified finite coordinate charts. -/
theorem rootAny_pair_global_vertex_sector_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    pairGlobalVertex a b o k∈verts (p.part i) ↔
      pairRoot a b o i∈cellsOf (pairGlobalVertex a b o k) := by
  obtain ⟨j,hji,hj⟩ := pair_global_other_root a b o i k
  have H : pairGlobalVertex a b o k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,rootAny_sector_core_mem_general p j,hj⟩
  constructor
  · intro h
    have e : pairGlobalVertex a b o k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H⟩
    rw [rootAny_sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,rootAny_sector_core_mem_general p i,h⟩


theorem rootAny_pair_sector_interior_unique {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (w : Vertex)
    (hw : ∀ k, w≠pairGlobalVertex a b o k)
    (i j : Fin 4) (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [rootAny_sector_vertices_inter_general p i j hn] at H
  obtain ⟨k,hk⟩ := pair_root_shared_vertex a b o i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H).1) ((corner_iff _ _).mp (Finset.mem_inter.mp H).2)
  exact hw k hk



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter02V1.lean 3872bf64725ea1f963ef885643dd1075e7322bbc -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def rootAny_pairInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) : Finset Vertex :=
  verts (p.part i) \ pairGlobalSet a b o


lemma rootAny_pairInterior_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (w : Vertex) :
    w∈rootAny_pairInterior p i ↔ w∈verts (p.part i) ∧ ∀ k, w≠pairGlobalVertex a b o k := by
  simp only [rootAny_pairInterior,pairGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩


def rootAny_pairNextInside {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) : rootAny_pairInterior p i :=
  ⟨pairNext a b o i j, (rootAny_pairInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,rootAny_sector_core_mem_general p i,pairNext_root_mem a b o i j⟩,
      pairNext_not_global a b o i j⟩⟩


lemma rootAny_pairNextInside_injective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    Function.Injective (rootAny_pairNextInside p i) := by
  intro j k h
  exact pairNext_injective a b o i (congrArg Subtype.val h)


def rootAny_pairLocalEmbedding {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    (rootAny_pairInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>pairPort a b o (pairEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((rootAny_pairInterior_iff p i x.val).mp x.property).2 (.inl (pairEnds i y)) h)
    · exact False.elim (((rootAny_pairInterior_iff p i y.val).mp y.property).2 (.inl (pairEnds i x)) h.symm)
    · exact congrArg Sum.inr ((pairEnds_injective i) (Sum.inl.inj ((pairGlobalVertex_injective a b o)
        (show pairGlobalVertex a b o (.inl (pairEnds i x)) =
          pairGlobalVertex a b o (.inl (pairEnds i y)) from h))))


lemma rootAny_pairLocalEmbedding_inl {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i) :
    rootAny_pairLocalEmbedding p i (.inl u)=u.val := rfl

lemma rootAny_pairLocalEmbedding_inr {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) :
    rootAny_pairLocalEmbedding p i (.inr j)=pairPort a b o (pairEnds i j) := rfl


lemma rootAny_pairLocalEmbedding_no_center {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (u : rootAny_pairInterior p i ⊕ Fin 2) (j : Fin 2) :
    rootAny_pairLocalEmbedding p i u≠pairCenter a b o j := by
  cases u with
  | inl u => exact ((rootAny_pairInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl (pairEnds i k)) =
      pairGlobalVertex a b o (.inr j) from h)
    contradiction

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter03V1.lean 5579a11c73753ffacc083774285f7b62a519defd -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

theorem rootAny_pair_actual_sector_port_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (v : Vertex) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) v ↔
      v=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ v=pairNext a b o i j := by
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inl (pairEnds i j))
  have H : pairPort a b o (pairEnds i j)∈verts (p.part k) :=
    (rootAny_pair_global_vertex_sector_iff p k (.inl (pairEnds i j))).mpr hk
  rw [rootAny_sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H]
  exact pair_root_port_edges a b o i j v


theorem rootAny_pair_local_internal_port_edge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (u : rootAny_pairInterior p i) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val ↔ u=rootAny_pairNextInside p i j := by
  rw [rootAny_pair_actual_sector_port_edges p i j]
  have H := ((rootAny_pairInterior_iff p i u.val).mp u.property).2 (.inr (pairPortCenterIndex (pairEnds i j)))
  simp only [pairGlobalVertex,Sum.elim_inr] at H
  simp only [H,false_or]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩


lemma rootAny_pair_center_edge_in_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3) :
    IsEdge (p.part i) (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H0 : pairRoot a b o i∈cellsOf (pairCenter a b o 0) :=
    (pairCenter_root_iff a b o i 0).mpr (by tauto)
  have H1 : pairRoot a b o i∈cellsOf (pairCenter a b o 1) :=
    (pairCenter_root_iff a b o i 1).mpr (by tauto)
  exact ⟨(pair_lace_centers a b o).1,(pair_lace_centers a b o).2,
    ⟨_,Finset.mem_inter.mpr ⟨H0,H1⟩,rootAny_sector_core_mem_general p i⟩⟩


lemma rootAny_pair_root_sub_H {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) :
    Finset.univ.image (pairRoot a b o)⊆H := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact (p.cover _).mpr ⟨i,rootAny_sector_core_mem_general p i⟩


theorem rootAny_pair_actual_center_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (j : Fin 2) (v : Vertex) :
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


theorem rootAny_pair_internal_edge_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i)
    (v : Vertex) : IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (rootAny_sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (rootAny_pairInterior_iff p i u.val).mp u.property
    have e := rootAny_pair_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩


lemma rootAny_pair_internal_port_missing {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i k : Fin 4)
    (hk : k∉Finset.univ.image (pairEnds i)) (u : rootAny_pairInterior p i) :
    ¬ IsEdge H (pairPort a b o k) u.val := by
  intro h
  have he := (rootAny_pair_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (rootAny_pair_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((pairPort_root_iff a b o i k).mp hv)


lemma rootAny_pair_internal_center_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i)
    (j : Fin 2) : ¬ IsEdge H (pairCenter a b o j) u.val := by
  intro h
  have hnot := ((rootAny_pairInterior_iff p i u.val).mp u.property).2
  rcases (rootAny_pair_actual_center_edges p j _).mp h with he|⟨k,hk,hv⟩
  · exact hnot (.inr (1-j)) he
  · exact hnot (.inl k) hv


lemma rootAny_pair_internal_cross_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i j : Fin 4)
    (hij : i≠j) (u : rootAny_pairInterior p i) (v : rootAny_pairInterior p j) : ¬ IsEdge H u.val v.val := by
  intro h
  have he := (rootAny_pair_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (rootAny_pairInterior_iff p j v.val).mp v.property
  exact hij ((rootAny_pair_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)



end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter04V1.lean 814679257c7357d483b91d6ac408108ff7013ed4 -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def rootAny_pairInternalAdj {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) :
    Matrix (rootAny_pairInterior p i) (rootAny_pairInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val


noncomputable def rootAny_pairD {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (rootAny_pairInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t


noncomputable def rootAny_pairZ {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (rootAny_pairNextInside p i j).val (pairPort a b o (pairEnds i j))


noncomputable def rootAny_pairB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (rootAny_pairNextInside p i) (rootAny_pairZ p i θ) t


noncomputable def rootAny_pairC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (rootAny_pairInterior p i) ℂ :=
  terminalCouplingC (rootAny_pairNextInside p i) (rootAny_pairZ p i θ) t


noncomputable def rootAny_pairS {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (rootAny_pairNextInside p i) (rootAny_pairZ p i θ) (rootAny_pairD p i θ t) t


lemma rootAny_pairS_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rootAny_pairS p i θ t= -rootAny_pairC p i θ t*(rootAny_pairD p i θ t)⁻¹*rootAny_pairB p i θ t := by
  simp [rootAny_pairS,effectiveSector,rootAny_pairC,rootAny_pairB,Matrix.neg_mul]


lemma rootAny_pairInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (rootAny_pairInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _


lemma rootAny_pairInternalAdj_same {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u v : rootAny_pairInterior p i) (h : u.val.2.2=v.val.2.2) : rootAny_pairInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h


theorem rootAny_pairD_pos {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (rootAny_pairD p i θ t).det :=
  bipartite_det_positive (rootAny_pairInternalAdj p i θ) (fun u=>u.val.2.2) false
    (rootAny_pairInternalAdj_hermitian p i θ hθ) (rootAny_pairInternalAdj_same p i θ) t

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter05V1.lean f0e0009baceacdc7f45bdcdd481f736f4d4d7e1e -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def rootAny_pairNextSameColor {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (j : Fin 2) :
    {u : rootAny_pairInterior p i // ¬u.val.2.2≠decide (i=0)} :=
  ⟨rootAny_pairNextInside p i j,not_not.mpr (by
    change (pairNext a b o i j).2.2 = decide (i=0)
    rcases hi with rfl|rfl <;> simp [pairNext_colour])⟩


lemma rootAny_pairNextSameColor_inj {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) :
    Function.Injective (rootAny_pairNextSameColor p i hi) :=
  fun _ _ h=>rootAny_pairNextInside_injective p i (congrArg Subtype.val h)


noncomputable def rootAny_pairP {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : rootAny_pairInterior p i=>u.val.2.2) (decide (i=0)) (rootAny_pairInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (rootAny_pairNextSameColor p i hi) (rootAny_pairNextSameColor p i hi)


theorem rootAny_pairP_contraction {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (rootAny_pairP p i hi θ t).PosSemidef ∧ (1-rootAny_pairP p i hi θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : rootAny_pairInterior p i=>u.val.2.2) (decide (i=0)) (rootAny_pairInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := rootAny_pairNextSameColor p i hi
  have he : Function.Injective e := rootAny_pairNextSameColor_inj p i hi
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-rootAny_pairP p i hi θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,rootAny_pairP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh


theorem rootAny_pairSameS_is_gram {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    rootAny_pairS p i θ t=gramSector (rootAny_pairP p i hi θ t) (rootAny_pairZ p i θ) (t^2) := by
  ext j k
  unfold rootAny_pairS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (rootAny_pairInternalAdj p i θ)
    (fun u : rootAny_pairInterior p i=>u.val.2.2) (decide (i=0)) (rootAny_pairInternalAdj_hermitian p i θ hθ)
    (rootAny_pairInternalAdj_same p i θ) t (rootAny_pairNextSameColor p i hi j) (rootAny_pairNextSameColor p i hi k)
  change (rootAny_pairD p i θ t)⁻¹ (rootAny_pairNextInside p i j) (rootAny_pairNextInside p i k) = _ at h
  rw [h]
  rfl


theorem rootAny_pairSameS_psd_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (rootAny_pairS p i θ t).PosSemidef ∧
      (dataOf (rootAny_pairD p i θ t).det.re (rootAny_pairS p i θ t)).Valid (t^2) := by
  have hP := rootAny_pairP_contraction p i hi θ t
  have hD : 0 < (rootAny_pairD p i θ t).det.re :=
    (RCLike.pos_iff.mp (rootAny_pairD_pos p i θ hθ t)).1
  have hz : ∀ j,‖rootAny_pairZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [rootAny_pairSameS_is_gram p i hi θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩




end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter06V1.lean f9d057a6cbeddb8c0c352caf9bb77782413cb52d -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma rootAny_pair_B_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_pairInterior p i) (j : Fin 2) (t : ℝ) :
    rootAny_pairB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (pairPort a b o (pairEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) ↔
      u=rootAny_pairNextInside p i j :=
    ⟨fun h=>(rootAny_pair_local_internal_port_edge p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((rootAny_pair_local_internal_port_edge p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=rootAny_pairNextInside p i j
  · subst u; simp [rootAny_pairB,terminalCouplingB,rootAny_pairZ]
  · simp [rootAny_pairB,terminalCouplingB,h]


lemma rootAny_pair_C_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_pairInterior p i) (j : Fin 2) (t : ℝ) :
    rootAny_pairC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (pairPort a b o (pairEnds i j)) u.val else 0) := by
  classical
  rw [rootAny_pair_local_internal_port_edge p i j u]
  by_cases h : u=rootAny_pairNextInside p i j
  · subst u; simp [rootAny_pairC,terminalCouplingC,rootAny_pairZ,phaseZ_star θ hθ]
  · simp [rootAny_pairC,terminalCouplingC,h]


theorem rootAny_pair_local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (rootAny_pairD p i θ t) (rootAny_pairB p i θ t) (rootAny_pairC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (rootAny_pairLocalEmbedding p i u) (rootAny_pairLocalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (rootAny_pairLocalEmbedding p i u) (rootAny_pairLocalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [rootAny_pairD,localAmp,WeightedDet.weightedPhaseMatrix,rootAny_pairLocalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : rootAny_pairInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,rootAny_pair_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,rootAny_pairLocalEmbedding_inl,rootAny_pairLocalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,rootAny_pair_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,rootAny_pairLocalEmbedding_inl,rootAny_pairLocalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (pairPort a b o (pairEnds i u)) (pairPort a b o (pairEnds i v)) := by
      intro h
      exact pair_ports_no_lace a b o (pairEnds i u) (pairEnds i v) ⟨h.1,h.2.1⟩
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,rootAny_pairLocalEmbedding_inr,hno,h]



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter07V1.lean 79dad49190119fb6a41a9dcc251aeb0585c25d89 -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

abbrev rootAny_PairAllInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) :=
  Σ i : Fin 4, rootAny_pairInterior p i


def rootAny_pairGlobalPhysicalVertex {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (u : rootAny_PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (pairGlobalVertex a b o) u


lemma rootAny_pairGlobalPhysicalVertex_mem {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (u : rootAny_PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) :
    rootAny_pairGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨u.1,((rootAny_pairInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := pair_global_other_root a b o 0 u
    exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨j,(rootAny_pair_global_vertex_sector_iff p j u).mpr hroot⟩


def rootAny_pairGlobalMap {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (u : rootAny_PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) : verts H :=
  ⟨rootAny_pairGlobalPhysicalVertex p u,rootAny_pairGlobalPhysicalVertex_mem p u⟩


theorem rootAny_pairGlobalMap_bijective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) : Function.Bijective (rootAny_pairGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change rootAny_pairGlobalPhysicalVertex p u=rootAny_pairGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (rootAny_pairInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (rootAny_pairInterior_iff p j v.val).mp v.property
      have e : i=j := rootAny_pair_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((rootAny_pairInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((rootAny_pairInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((pairGlobalVertex_injective a b o) H)
  · intro w
    by_cases h : ∃ k : Fin 4 ⊕ Fin 2,w.val=pairGlobalVertex a b o k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (rootAny_sector_vertex_cover_general p w.val).mp w.property
      have hn (k : Fin 4 ⊕ Fin 2) : w.val≠pairGlobalVertex a b o k := fun he=>h ⟨k,he⟩
      let wi : rootAny_pairInterior p i := ⟨w.val,(rootAny_pairInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩


noncomputable def rootAny_pairGlobalEquiv {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) :
    rootAny_PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2) ≃ verts H :=
  Equiv.ofBijective (rootAny_pairGlobalMap p) (rootAny_pairGlobalMap_bijective p)



end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter08V1.lean d0a5a3ffdd1f0f3e3845749a5c7d3c539f5fb365 -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def rootAny_pairGlobalShift {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((rootAny_PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2))) ((rootAny_PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2))) ℂ :=
  physicalShift H θ (rootAny_pairGlobalPhysicalVertex p) t


noncomputable def rootAny_pairGlobalB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 4,rootAny_pairInterior p i) (Fin 4 ⊕ Fin 2) ℂ := fun u v=>
      rootAny_pairGlobalShift p θ t (.inl u) (.inr v)


noncomputable def rootAny_pairGlobalC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 4 ⊕ Fin 2) (Σ i : Fin 4,rootAny_pairInterior p i) ℂ := fun u v=>
      rootAny_pairGlobalShift p θ t (.inr u) (.inl v)


theorem rootAny_pairGlobalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0) (t : ℝ) :
    rootAny_pairGlobalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>rootAny_pairD p i θ t))
      (rootAny_pairGlobalB p θ t) (rootAny_pairGlobalC p θ t) (pairCentralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold rootAny_pairGlobalShift rootAny_pairD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,rootAny_pairGlobalPhysicalVertex,rootAny_pair_internal_edge_iff p i u]
      by_cases he : u=v
      · subst v; simp [IsEdge]
      · have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
        by_cases h : IsEdge (p.part i) u.val v.val
        · have hh := (rootAny_pair_internal_edge_iff p i u v.val).mpr h
          simp [h,hh]
        · have hh : ¬IsEdge H u.val v.val := fun H=>(h ((rootAny_pair_internal_edge_iff p i u v.val).mp H))
          simp [h,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 4=>rootAny_pairD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := rootAny_pair_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,he,hh]
  · rfl
  · rfl

  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬ IsEdge H (pairPort a b o u) (pairPort a b o v) :=
        fun h=>pair_ports_no_lace a b o u v ⟨h.1,h.2.1⟩
      simp [rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,
        pairCentralBlock,hno,Matrix.one_apply]
    · have he : IsEdge H (pairPort a b o u) (pairCenter a b o v) ↔ pairPortCenterIndex u=v := by
        constructor
        · intro h
          rcases (rootAny_pair_actual_center_edges p v _).mp (physical_edge_symm h) with h|⟨k,hk,h⟩
          · have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl u)=
                pairGlobalVertex a b o (.inr (1-v)) from h)
            contradiction
          · have H := Sum.inl.inj ((pairGlobalVertex_injective a b o)
                (show pairGlobalVertex a b o (.inl u)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact physical_edge_symm ((rootAny_pair_actual_center_edges p v _).mpr (Or.inr ⟨u,h,rfl⟩))
      by_cases h : pairPortCenterIndex u=v
      · have hz : θ (pairPort a b o u) (pairCenter a b o v)=0 := by
          rw [hθ,←h,hgP,neg_zero]
        simp [rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h,phaseZ,hz]
      · simp [rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h]
    · have he : IsEdge H (pairCenter a b o u) (pairPort a b o v) ↔ pairPortCenterIndex v=u := by
        constructor
        · intro h
          rcases (rootAny_pair_actual_center_edges p u _).mp h with h|⟨k,hk,h⟩
          · have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl v)=
                pairGlobalVertex a b o (.inr (1-u)) from h)
            contradiction
          · have H := Sum.inl.inj ((pairGlobalVertex_injective a b o)
                (show pairGlobalVertex a b o (.inl v)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact (rootAny_pair_actual_center_edges p u _).mpr (Or.inr ⟨v,h,rfl⟩)
      by_cases h : pairPortCenterIndex v=u
      · have hz : θ (pairCenter a b o u) (pairPort a b o v)=0 := by rw [←h,hgP]
        simp [rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h,phaseZ,hz]
      · simp [rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h]
    · have h01 : IsEdge H (pairCenter a b o 0) (pairCenter a b o 1) :=
        (rootAny_pair_actual_center_edges p 0 _).mpr (Or.inl rfl)
      have h10 := physical_edge_symm h01
      have hz10 : θ (pairCenter a b o 1) (pairCenter a b o 0)=0 := by rw [hθ,hgC,neg_zero]
      fin_cases u <;> fin_cases v <;>
        simp [rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerPairMatrix,h01,h10,phaseZ,hgC,hz10] <;> simp [IsEdge]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter09V1.lean 5de09c9503f95a979b30c5ad315e9e0e9c43774f -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma rootAny_pairGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_pairInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i k))=rootAny_pairB p i θ t u k := by
  classical
  rw [rootAny_pair_B_entry]
  simp [rootAny_pairGlobalB,rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,
    pairGlobalVertex,rootAny_pair_internal_edge_iff p i u]


lemma rootAny_pairGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_pairInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_pairGlobalC p θ t (.inl (pairEnds i k)) ⟨i,u⟩=rootAny_pairC p i θ t k u := by
  classical
  rw [rootAny_pair_C_entry _ _ _ hθ]
  have h : IsEdge H (pairPort a b o (pairEnds i k)) u.val ↔
      IsEdge (p.part i) (pairPort a b o (pairEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((rootAny_pair_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((rootAny_pair_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [rootAny_pairGlobalC,rootAny_pairGlobalShift,physicalShift,physicalAdj,rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,h]


theorem rootAny_pairGlobalB_rowBlock {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (rootAny_pairGlobalB p θ t) i=pairExtendB i (rootAny_pairB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change rootAny_pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 0))=_
      rw [rootAny_pairGlobalB_terminal_entry]
      simp [pairExtendB]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change rootAny_pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 1))=_
        rw [rootAny_pairGlobalB_terminal_entry]
        simp [pairExtendB,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (pairPort a b o k) :=
          fun h=>rootAny_pair_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,pairExtendB,rootAny_pairGlobalB,rootAny_pairGlobalShift,physicalShift,physicalAdj,
          rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (pairCenter a b o k) :=
      fun h=>rootAny_pair_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,pairExtendB,rootAny_pairGlobalB,rootAny_pairGlobalShift,physicalShift,physicalAdj,
      rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,hno]


theorem rootAny_pairGlobalC_colBlock {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (rootAny_pairGlobalC p θ t) i=pairExtendC i (rootAny_pairC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change rootAny_pairGlobalC p θ t (.inl (pairEnds i 0)) ⟨i,u⟩=_
      rw [rootAny_pairGlobalC_terminal_entry _ _ _ hθ]
      simp [pairExtendC]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change rootAny_pairGlobalC p θ t (.inl (pairEnds i 1)) ⟨i,u⟩=_
        rw [rootAny_pairGlobalC_terminal_entry _ _ _ hθ]
        simp [pairExtendC,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := rootAny_pair_internal_port_missing p i k hk u
        simp [colBlock,pairExtendC,rootAny_pairGlobalC,rootAny_pairGlobalShift,physicalShift,physicalAdj,
          rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,hno,h0,h1]
  · have hno := rootAny_pair_internal_center_noedge p i u k
    simp [colBlock,pairExtendC,rootAny_pairGlobalC,rootAny_pairGlobalShift,physicalShift,physicalAdj,
      rootAny_pairGlobalPhysicalVertex,pairGlobalVertex,hno]



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter10V1.lean b4f5730f173a3eda39f9503618417662db204590 -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

theorem rootAny_pairGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    rootAny_pairGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_pairD p i θ t))⁻¹*rootAny_pairGlobalB p θ t =
      -((∑ i : Fin 4,pairLiftSector i (rootAny_pairS p i θ t)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) := by
  classical
  have hD (i : Fin 4) : IsUnit (rootAny_pairD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_pairD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_pairGlobalC_colBlock p i θ hθ t,rootAny_pairGlobalB_rowBlock p i θ t,pairExtend_sector_mul]
  rw [←pairLiftSector_neg,rootAny_pairS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem rootAny_pair_full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 4,(rootAny_pairD p i θ t).det)*((1+t^2:ℝ):ℂ)*
        (pairTerminalSum (fun i=>rootAny_pairS p i θ t)+centralContribution t).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (rootAny_pairGlobalEquiv p) (rootAny_pairGlobalEquiv p)=rootAny_pairGlobalShift p θ t := by
    ext u v
    have hh : (rootAny_pairGlobalEquiv p u).val=rootAny_pairGlobalPhysicalVertex p u := rfl
    have hh' : (rootAny_pairGlobalEquiv p v).val=rootAny_pairGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,rootAny_pairGlobalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (rootAny_pairGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (rootAny_pairGlobalEquiv p),hg',
    rootAny_pairGlobalShift_fromBlocks p θ hθ hgC hgP t]
  have hD (i : Fin 4) : IsUnit (rootAny_pairD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_pairD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,rootAny_pairGlobalSchur_sum p θ hθ t,sub_neg_eq_add,pairCentralBlock_eliminate]
  ring



end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter11V1.lean 74567253d041511951ec7c4ee7bec12bc059808b -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder
open Matrix

noncomputable def rootAny_loadedPairD {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (rootAny_pairInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t


noncomputable def rootAny_loadedPairS {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (rootAny_pairNextInside p i) (rootAny_pairZ p i θ) (rootAny_loadedPairD p i θ W r t) t


lemma rootAny_loadedPairS_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedPairS p i θ W r t= -rootAny_pairC p i θ t*(rootAny_loadedPairD p i θ W r t)⁻¹*rootAny_pairB p i θ t := by
  simp [rootAny_loadedPairS,effectiveSector,rootAny_pairC,rootAny_pairB,Matrix.neg_mul]


theorem rootAny_loadedPairD_pos {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    0<(rootAny_loadedPairD p i θ W r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : rootAny_pairInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t


theorem rootAny_loadedPairSame_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=0∨i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    (rootAny_loadedPairS p i θ W r t).PosSemidef ∧
      (dataOf (rootAny_loadedPairD p i θ W r t).det.re (rootAny_loadedPairS p i θ W r t)).Valid (t^2) :=
  weighted_sector_valid (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_pairInterior p i=>u.val.2.2) (decide (i=0))
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_pairNextSameColor p i hi) (rootAny_pairNextSameColor_inj p i hi) (rootAny_pairZ p i θ)
    (fun j=>phaseZ_norm θ _ _)


theorem rootAny_loadedPairCross_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=2∨i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    (∀ j,0≤rootAny_loadedPairS p i θ W r t j j) ∧
    star (rootAny_loadedPairS p i θ W r t 1 0)= -rootAny_loadedPairS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (rootAny_loadedPairD p i θ W r t).det.re (rootAny_loadedPairS p i θ W r t)) := by
  have hc : (rootAny_pairNextInside p i 0).val.2.2≠(rootAny_pairNextInside p i 1).val.2.2 := by
    change (pairNext a b o i 0).2.2≠(pairNext a b o i 1).2.2
    rcases hi with rfl|rfl <;> simp [pairNext_colour]
  exact weighted_cross_sector_valid (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_pairInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_pairNextInside p i) (rootAny_pairZ p i θ) (fun j=>phaseZ_norm θ _ _) hc



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter12V1.lean 4f57d78a42b95156952b68bab85c83691bb1eacf -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def rootAny_loadedPairLocalAmp {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ)
    (u v : rootAny_pairInterior p i ⊕ Fin 2) : ℝ :=
  if u=v then (match u with | .inl z=>(r z.val)^2 | .inr _=>0)
  else t*W (rootAny_pairLocalEmbedding p i u) (rootAny_pairLocalEmbedding p i v)


lemma rootAny_loadedPairLocalAmp_nonneg {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,0≤W u v)
    (r : Vertex → ℝ) (t : ℝ) (ht : 0≤t)
    (u v : rootAny_pairInterior p i ⊕ Fin 2) :
    0≤rootAny_loadedPairLocalAmp p i W r t u v := by
  unfold rootAny_loadedPairLocalAmp
  split
  · cases u <;> positivity
  · exact mul_nonneg ht (hW _ _)


lemma rootAny_loadedPairLocalAmp_mono {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (W W' : Vertex → Vertex → ℝ) (hW : ∀ u v,W u v≤W' u v)
    (r r' : Vertex → ℝ) (hr : ∀ u,1≤r u) (hrle : ∀ u,r u≤r' u)
    (t : ℝ) (ht : 0≤t) (u v : rootAny_pairInterior p i ⊕ Fin 2) :
    rootAny_loadedPairLocalAmp p i W r t u v≤rootAny_loadedPairLocalAmp p i W' r' t u v := by
  unfold rootAny_loadedPairLocalAmp
  split_ifs
  · cases u with
    | inl z=>exact pow_le_pow_left₀ (zero_le_one.trans (hr _)) (hrle _) 2
    | inr _=>exact le_rfl
  · exact mul_le_mul_of_nonneg_left (hW _ _) ht


theorem rootAny_loaded_pair_local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j)) (t : ℝ) :
    Matrix.fromBlocks (rootAny_loadedPairD p i θ W r t) (rootAny_pairB p i θ t) (rootAny_pairC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (rootAny_pairLocalEmbedding p i u) (rootAny_pairLocalEmbedding p i v))
      (rootAny_loadedPairLocalAmp p i W r t) (fun u v=>phaseZ θ (rootAny_pairLocalEmbedding p i u) (rootAny_pairLocalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [rootAny_loadedPairD,rootAny_loadedPairLocalAmp,WeightedDet.weightedPhaseMatrix,rootAny_pairLocalEmbedding_inl] using
      congrFun (congrFun (loadedShift_as_weighted (p.part i) θ W r
        (Subtype.val : rootAny_pairInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,rootAny_pair_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,rootAny_loadedPairLocalAmp,rootAny_pairLocalEmbedding_inl,rootAny_pairLocalEmbedding_inr,
      ((hport (pairEnds i v)).2 u.val).2]
  · rw [Matrix.fromBlocks_apply₂₁,rootAny_pair_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,rootAny_loadedPairLocalAmp,rootAny_pairLocalEmbedding_inl,rootAny_pairLocalEmbedding_inr,
      ((hport (pairEnds i u)).2 v.val).1]
  · have hno : ¬ IsEdge (p.part i) (pairPort a b o (pairEnds i u)) (pairPort a b o (pairEnds i v)) := by
      intro h;exact pair_ports_no_lace a b o (pairEnds i u) (pairEnds i v) ⟨h.1,h.2.1⟩
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,rootAny_loadedPairLocalAmp,rootAny_pairLocalEmbedding_inr,hno,h]



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter13V1.lean 19f5ae02d2c75b84b34276e41b65cfecada32f98 -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- All boundary rows of the four physical sectors are unchanged;
only their genuine internal determinant blocks carry outside loads. -/
theorem rootAny_loadedPairGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (pairCenter a b o k))
    (hport : ∀ k,unloadedAt W r (pairPort a b o k)) (t : ℝ) :
    loadedShift H θ W r (rootAny_pairGlobalPhysicalVertex p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>rootAny_loadedPairD p i θ W r t))
        (rootAny_pairGlobalB p θ t) (rootAny_pairGlobalC p θ t) (pairCentralBlock t) := by
  classical
  have hcore (k : Fin 4 ⊕ Fin 2) : unloadedAt W r (rootAny_pairGlobalPhysicalVertex p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,rootAny_loadedPairD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,rootAny_pairGlobalPhysicalVertex]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,rootAny_pair_internal_edge_iff p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 4=>rootAny_loadedPairD p k θ W r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := rootAny_pair_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 4,rootAny_pairInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,rootAny_pairGlobalPhysicalVertex,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    exact congrFun (congrFun (rootAny_pairGlobalShift_fromBlocks p θ hθ hgC hgP t) (.inr u)) (.inr v)


theorem rootAny_loadedPairGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1≤r u) (t : ℝ) :
    rootAny_pairGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_loadedPairD p i θ W r t))⁻¹*rootAny_pairGlobalB p θ t =
      -((∑ i : Fin 4,pairLiftSector i (rootAny_loadedPairS p i θ W r t)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) := by
  classical
  have hD (i : Fin 4) : IsUnit (rootAny_loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedPairD_pos p i θ hθ W hW r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_pairGlobalC_colBlock p i θ hθ t,rootAny_pairGlobalB_rowBlock p i θ t,pairExtend_sector_mul]
  rw [←pairLiftSector_neg,rootAny_loadedPairS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem rootAny_loaded_pair_full_det_factorization {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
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
      (rootAny_pairGlobalEquiv p) (rootAny_pairGlobalEquiv p)=loadedShift H θ W r (rootAny_pairGlobalPhysicalVertex p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (rootAny_pairGlobalEquiv p u).val=rootAny_pairGlobalPhysicalVertex p u := rfl
    have hh' : (rootAny_pairGlobalEquiv p v).val=rootAny_pairGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(rootAny_pairGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (rootAny_pairGlobalEquiv p),hg',
    rootAny_loadedPairGlobal_fromBlocks p θ hθ hgC hgP W r hc hport t]
  have hD (i : Fin 4) : IsUnit (rootAny_loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedPairD_pos p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),det_dependent_block_diagonal,
    rootAny_loadedPairGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,pairCentralBlock_eliminate]
  ring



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

/- Exact source component BenzenoidSelectedPairWholeSectorEquivV1 3f423bd792ee9c73b59310e0163731fc2b2bd384 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Precisely those selected pair centers belonging to an actual
root cell. The two tip roots have one center, the two shared roots
have both centers. -/
abbrev SelectedPairSectorCenter (i : Fin 4) :=
  {k : Fin 2 // (i=0∧k=0)∨(i=1∧k=1)∨i=2∨i=3}

def selectedPairWholeSectorVertex {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (u : (rootAny_pairInterior p i⊕Fin 2)⊕SelectedPairSectorCenter i) : Vertex :=
  Sum.elim (rootAny_pairLocalEmbedding p i) (fun k=>pairCenter a b o k.val) u

lemma selectedPairWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (u : (rootAny_pairInterior p i⊕Fin 2)⊕SelectedPairSectorCenter i) :
    selectedPairWholeSectorVertex p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((rootAny_pairInterior_iff p i u.val).mp u.property).1
  · apply (rootAny_pair_global_vertex_sector_iff p i (.inl (pairEnds i u))).mpr
    exact (pairPort_root_iff a b o i _).mpr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  · apply (rootAny_pair_global_vertex_sector_iff p i (.inr u.val)).mpr
    exact (pairCenter_root_iff a b o i u.val).mpr u.property

def selectedPairWholeSectorMap {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (u : (rootAny_pairInterior p i⊕Fin 2)⊕SelectedPairSectorCenter i) : verts (p.part i) :=
  ⟨selectedPairWholeSectorVertex p i u,selectedPairWholeSectorVertex_mem p i u⟩

theorem selectedPairWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    Function.Bijective (selectedPairWholeSectorMap p i) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((rootAny_pairLocalEmbedding p i).injective e)
    · exact False.elim (rootAny_pairLocalEmbedding_no_center p i j k.val e)
    · exact False.elim (rootAny_pairLocalEmbedding_no_center p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 4⊕Fin 2)=Sum.inr k.val :=
        pairGlobalVertex_injective a b o e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 4⊕Fin 2,w.val=pairGlobalVertex a b o k
    · obtain ⟨k,hk⟩ := h
      have hw : pairGlobalVertex a b o k∈verts (p.part i) := hk ▸ w.property
      have hr := (rootAny_pair_global_vertex_sector_iff p i k).mp hw
      rcases k with k|k
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((pairPort_root_iff a b o i k).mp hr)
        refine ⟨.inl (.inr j),Subtype.ext ?_⟩
        change pairPort a b o (pairEnds i j)=w.val
        rw [hj,hk]
        rfl
      · have hk' := (pairCenter_root_iff a b o i k).mp hr
        exact ⟨.inr ⟨k,hk'⟩,Subtype.ext hk.symm⟩
    · have hn : ∀ k : Fin 4⊕Fin 2,w.val≠pairGlobalVertex a b o k := fun k e=>h ⟨k,e⟩
      have hmem : w.val∈rootAny_pairInterior p i :=
        (rootAny_pairInterior_iff p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩

noncomputable def selectedPairWholeSectorEquiv {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    ((rootAny_pairInterior p i⊕Fin 2)⊕SelectedPairSectorCenter i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedPairWholeSectorMap_bijective p i)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairWholeSectorBlocksV1 25ea0ee846dc9166a789029a4cad0f6fc8458828 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Keep the selected two boundary ports and all the selected centers
present in this actual root cell; the remaining vertices are exactly
the sector's real internal block. -/
def selectedPairRetainedVertex (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    Fin 2⊕SelectedPairSectorCenter i→Vertex :=
  Sum.elim (fun j=>pairPort a b o (pairEnds i j)) (fun k=>pairCenter a b o k.val)

def selectedPairBlockVertex {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    rootAny_pairInterior p i⊕(Fin 2⊕SelectedPairSectorCenter i)→Vertex :=
  Sum.elim Subtype.val (selectedPairRetainedVertex a b o i)

noncomputable def selectedPairBlockEquiv {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    (rootAny_pairInterior p i⊕(Fin 2⊕SelectedPairSectorCenter i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_pairInterior p i) (Fin 2) (SelectedPairSectorCenter i)).symm.trans
    (selectedPairWholeSectorEquiv p i)

lemma selectedPairBlockEquiv_val {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (u : rootAny_pairInterior p i⊕(Fin 2⊕SelectedPairSectorCenter i)) :
    (selectedPairBlockEquiv p i u).val=selectedPairBlockVertex p i u := by
  rcases u with u|(u|u) <;> rfl

noncomputable def selectedPairRetainedB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex→Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (Fin 2⊕SelectedPairSectorCenter i) ℂ :=
  fun u=>Sum.elim (rootAny_pairB p i θ t u) (fun _=>0)

noncomputable def selectedPairRetainedC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex→Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕SelectedPairSectorCenter i) (rootAny_pairInterior p i) ℂ :=
  Sum.elim (rootAny_pairC p i θ t) (fun _ _=>0)

lemma selectedPairRetained_mem_global (a b : ℤ) (o : Fin 3) (i : Fin 4)
    (j : Fin 2⊕SelectedPairSectorCenter i) :
    selectedPairRetainedVertex a b o i j∈pairGlobalSet a b o := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (pairEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩

lemma selectedPairInterior_not_global {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (u : rootAny_pairInterior p i) : u.val∉pairGlobalSet a b o := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((rootAny_pairInterior_iff p i _).mp u.property).2 k he.symm

/-- The selected finite star modification leaves the actual loaded
sector internal block and its two genuine physical port couplings
unaltered. Every other retained-center coupling to the internal
vertices is zero by original lattice incidence. -/
theorem selectedPairWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ φ W W' : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (pairPort a b o j)) (t : ℝ) :
    let U := pairGlobalSet a b o
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (selectedPairBlockVertex p i) t =
    Matrix.fromBlocks (rootAny_loadedPairD p i θ W r t)
      (selectedPairRetainedB p i θ t) (selectedPairRetainedC p i θ t)
      (loadedShift (p.part i) φ W' r' (selectedPairRetainedVertex a b o i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [loadedShift_safe_replace_outside (p.part i) (pairGlobalSet a b o) (selectedPairBlockVertex p i)
        (.inl u) (.inl v) (Or.inl (selectedPairInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₁,rootAny_loadedPairD,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedPairBlockVertex,h]
  · rw [loadedShift_safe_replace_outside (p.part i) (pairGlobalSet a b o) (selectedPairBlockVertex p i)
        (.inl u) (.inr v) (Or.inl (selectedPairInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show selectedPairRetainedB p i θ t u (.inl v)=rootAny_pairB p i θ t u v from rfl,
        rootAny_pair_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,selectedPairBlockVertex,selectedPairRetainedVertex,
        ((hport (pairEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (pairCenter a b o v.val) :=
        fun h=>(rootAny_pair_internal_center_noedge p i u v.val) (physical_edge_symm ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,selectedPairBlockVertex,selectedPairRetainedVertex,
        selectedPairRetainedB,hno]
  · rw [loadedShift_safe_replace_outside (p.part i) (pairGlobalSet a b o) (selectedPairBlockVertex p i)
        (.inr u) (.inl v) (Or.inr (selectedPairInterior_not_global p i v)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show selectedPairRetainedC p i θ t (.inl u) v=rootAny_pairC p i θ t u v from rfl,
        rootAny_pair_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,selectedPairBlockVertex,selectedPairRetainedVertex,
        ((hport (pairEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (pairCenter a b o u.val) v.val :=
        fun h=>(rootAny_pair_internal_center_noedge p i v u.val) ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,selectedPairBlockVertex,selectedPairRetainedVertex,
        selectedPairRetainedC,hno] <;> rfl
  · rw [loadedShift_safe_replace_inside (p.part i) (pairGlobalSet a b o) (selectedPairBlockVertex p i)
        (.inr u) (.inr v)
        (selectedPairRetained_mem_global a b o i u) (selectedPairRetained_mem_global a b o i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedPairBlockVertex,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairWholeSectorSchurV1 76cb14dbdbbef885adf70df19f7fadec6986677a -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Only the two original retained boundary ports receive a Schur
load from the actual sector interior. The selected centers have
identically zero interior couplings. -/
theorem selectedPairRetainedCoupling_product {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex→Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_pairInterior p i) (rootAny_pairInterior p i) ℂ) :
    selectedPairRetainedC p i θ t*X*selectedPairRetainedB p i θ t =
      Matrix.fromBlocks (rootAny_pairC p i θ t*X*rootAny_pairB p i θ t)
        (0 : Matrix (Fin 2) (SelectedPairSectorCenter i) ℂ)
        (0 : Matrix (SelectedPairSectorCenter i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_pairInterior p i) :
      (selectedPairRetainedC p i θ t*X) (.inl j) k=(rootAny_pairC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : SelectedPairSectorCenter i) (k : rootAny_pairInterior p i) :
      (selectedPairRetainedC p i θ t*X) (.inr j) k=0 := by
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
  · simp [Matrix.mul_apply,selectedPairRetainedB]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,selectedPairRetainedB]

/-- First eliminate the true physical sector interior. Its same
Schur block is retained under arbitrary modifications of the
center-star submatrix; all new loads act on the actual root cell. -/
theorem selectedPairWholeSector_schur {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (θ φ W W' : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j)) (t : ℝ) :
    let U := pairGlobalSet a b o
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i)→Vertex) t).det =
      (rootAny_loadedPairD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (selectedPairRetainedVertex a b o i) t+
        Matrix.fromBlocks (rootAny_loadedPairS p i θ W r t)
          (0 : Matrix (Fin 2) (SelectedPairSectorCenter i) ℂ)
          (0 : Matrix (SelectedPairSectorCenter i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := pairGlobalSet a b o
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i)→Vertex) t
  change M.det=_
  have hM : M.submatrix (selectedPairBlockEquiv p i) (selectedPairBlockEquiv p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (selectedPairBlockVertex p i) t := by
    unfold M
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,selectedPairBlockEquiv_val,
      (selectedPairBlockEquiv p i).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (rootAny_loadedPairD_pos p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (selectedPairBlockEquiv p i),hM,
    selectedPairWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedPairRetainedCoupling_product]
  have hs : - (rootAny_pairC p i θ t*(rootAny_loadedPairD p i θ W r t)⁻¹*
      rootAny_pairB p i θ t)=rootAny_loadedPairS p i θ W r t := by
    rw [rootAny_loadedPairS_eq]
    simp [Matrix.neg_mul]
  congr 2
  rw [sub_eq_add_neg]
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [Matrix.sub_apply,Matrix.add_apply,←hs,Matrix.neg_apply]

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

/-- Turning every actual non-diagonal imaginary-adjacency entry
to its positive imaginary amplitude, while retaining the diagonal. -/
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

/-- Matrices whose original couplings are already positive imaginary
amplitudes are unchanged. This identifies the actual zero-phase
retained-star or retained-path matrix independently of the shape. -/
theorem phaseFreeRetained_fixed {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : ∀ i j,i≠j→∃ x : ℝ,0≤x ∧ M i j=Complex.I*(x:ℂ)) :
    phaseFreeRetainedMatrix M=M := by
  ext i j
  by_cases h : i=j
  · simp [phaseFreeRetainedMatrix,h]
  · obtain ⟨x,hx,hxM⟩ := hM i j h
    simp [phaseFreeRetainedMatrix,h,hxM,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx]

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

/- Exact source component BenzenoidSelectedPairGenericSectorCompareV1 4933e00945c32f8cee30a1ab2fd2b3994e19a3f5 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- Apply the exact strong physical determinant comparison of the
actual smaller sector with an arbitrary safely modified retained
star matrix. This represents every allowable outside load by actual
physical amplitudes and diagonal masses before eliminating the
selected centers. No catacondensed supposition on the sector or
artificial enlargement of its vertex set is used. -/
theorem selected_pair_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (i : Fin 4) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈pairGlobalSet a b o,awayFromCores (p.part i) u)
    (θ : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex→Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕SelectedPairSectorCenter i) (Fin 2⊕SelectedPairSectorCenter i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k→M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedPairRetainedVertex a b o i j) (selectedPairRetainedVertex a b o i k)→M j k=0) :
    ((rootAny_loadedPairD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedPairS p i θ W r t)
        (0 : Matrix (Fin 2) (SelectedPairSectorCenter i) ℂ)
        (0 : Matrix (SelectedPairSectorCenter i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedPairS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (SelectedPairSectorCenter i) ℂ)
        (0 : Matrix (SelectedPairSectorCenter i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := selectedPairRetainedVertex a b o i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_pairInterior p i⊕(Fin 2⊕SelectedPairSectorCenter i))=Sum.inr k := by
      apply (selectedPairBlockEquiv p i).injective
      apply Subtype.ext
      simpa only [selectedPairBlockEquiv_val,selectedPairBlockVertex,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    physical_retained_matrix_realization (p.part i) f hf M hdiag hskew hzero t ht
  let U := pairGlobalSet a b o
  let F := replaceSafePair U θ φ
  let A := replaceSafePair U W X
  let A' := replaceSafePair U W' X
  let R := replaceSafeDiagonal U r ρ
  let R' := replaceSafeDiagonal U r' ρ
  have hF := replaceSafePair_antisymm U θ φ hθ hφ
  have hA := replaceSafePair_symm U W X hW hX
  have hA' := replaceSafePair_symm U W' X hW' hX
  have hAn := replaceSafePair_nonneg U W X hn hnX
  have hAle := replaceSafePair_mono U W W' X X hwle (fun _ _=>le_rfl)
  have hR := replaceSafeDiagonal_ge_one U r ρ hr hρ
  have hRle := replaceSafeDiagonal_mono U r r' ρ ρ hrle (fun _=>le_rfl)
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hR' (u : Vertex) : 1 ≤ R' u := (hR u).trans (hRle u)
  have H := hg F hF A A' hA hA' hAn hAle R R' hR hRle
    (replaceSafe_coreProtected U hsafe W X r ρ hp)
    (replaceSafe_coreProtected U hsafe W' X r' ρ hp') t ht
  have hpos (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (B : Vertex→Vertex→ℝ) (hB : ∀ u v,B v u=B u v)
      (P : Vertex→ℝ) (hP : ∀ u,1 ≤ P u) :
      0<(loadedShift (p.part i) ϕ B P (Subtype.val : verts (p.part i)→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj (p.part i) ϕ B Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts (p.part i)=>z.val.2.2) false
      (loadedAdj_hermitian (p.part i) ϕ hϕ B hB Subtype.val)
      (loadedAdj_same_color (p.part i) ϕ B Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos F hF A hA R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp) A' hA' R' hR').le] at H
  have hL := selectedPairWholeSector_schur p i θ φ W X hθ hW r ρ hr hport t
  have hQ := selectedPairWholeSector_schur p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (selectedPairRetainedVertex a b o i) t=
      phaseFreeRetainedMatrix M := hM'
  change loadedShift (p.part i) φ X ρ (selectedPairRetainedVertex a b o i) t=M at hM
  rw [hM] at hL
  rw [hM0,hθ0] at hQ
  change (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W X)
    (replaceSafeDiagonal U r ρ) (Subtype.val : verts (p.part i)→Vertex) t).det.re ≤
    (loadedShift (p.part i) (fun _ _=>0) (replaceSafePair U W' X)
      (replaceSafeDiagonal U r' ρ) (Subtype.val : verts (p.part i)→Vertex) t).det.re at H
  rw [hL,hQ] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairRetainedReindexV1 ac53102f8577cad95a5f630645349a1024a25428 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Only the retained physical center labels are changed. The actual
two ports keep their original ordering throughout the Schur comparison. -/
theorem selected_pair_reindexed_sector_compare {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (i : Fin 4) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈pairGlobalSet a b o,awayFromCores (p.part i) u)
    (θ : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex→Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : SelectedPairSectorCenter i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k→M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedPairRetainedVertex a b o i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (selectedPairRetainedVertex a b o i ((Equiv.sumCongr (Equiv.refl _) e).symm k))→M j k=0) :
    ((rootAny_loadedPairD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedPairS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedPairS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕SelectedPairSectorCenter i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕SelectedPairSectorCenter i) := hdiag (E j)
  have hs (j k : Fin 2⊕SelectedPairSectorCenter i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕SelectedPairSectorCenter i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (selectedPairRetainedVertex a b o i j)
        (selectedPairRetainedVertex a b o i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (selectedPairRetainedVertex a b o i (E.symm (E j)))
          (selectedPairRetainedVertex a b o i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_pair_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (SelectedPairSectorCenter i) ℂ)
          (0 : Matrix (SelectedPairSectorCenter i) (Fin 2) ℂ) 0 := by
    ext j k
    rcases j with j|j <;> rcases k with k|k <;> simp [E,Matrix.submatrix_apply]
  have hadd (A B : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ) :
      A.submatrix E E+B.submatrix E E=(A+B).submatrix E E := rfl
  rw [phaseFreeRetained_submatrix_equiv,←hblock,←hblock,hadd,hadd,
      Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] at H
  exact H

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

/- Exact source component BenzenoidSelectedPairChainRealizationV2 4d3f3cb6ff7cdf942f553c0b72a7fc5189bfad03 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

/-- Two selected central vertices of opposite colour, coupled by a
genuine physical edge, with the two exterior ports attached one to
each center. q and x already include the common positive t scaling. -/
noncomputable def pairChainCoupling (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun _=>Complex.I*(x:ℂ))

noncomputable def pairChainOutside (q x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainCoupling x * (centerPairMatrix q)⁻¹ * pairChainCoupling x)

/-- Exact opposite-colour two-port Schur data of the physical
three-edge central path. Increasing its central edge allows its
off-diagonal term to remain prescribed while both diagonal loads
tend to zero. -/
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

/-- Exact prescribed cross-coupling with diagonal load c/q. The
positive original edge amplitudes x are constructed explicitly. -/
theorem pairChain_realize_cross (q c : ℝ) (hq : 0<q) (hc : 0 ≤ c) :
    pairChainOutside q (Real.sqrt (c*(1+q^2)/q)) =
      !![((c/q:ℝ):ℂ),-Complex.I*(c:ℂ);
         -Complex.I*(c:ℂ),((c/q:ℝ):ℂ)] := by
  rw [pairChainOutside_eq]
  have hs : (Real.sqrt (c*(1+q^2)/q))^2 = c*(1+q^2)/q :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hc (by positivity)) hq.le)
  rw [hs]
  have hden : 1+q^2≠0 := by positivity
  have E1 : (c*(1+q^2)/q)/(1+q^2)=c/q := by field_simp [hq.ne',hden] <;> ring
  have E2 : q*(c*(1+q^2)/q)/(1+q^2)=c := by field_simp [hq.ne',hden] <;> ring
  rw [E1,E2]

/-- Every required positive limiting skew load is approximated by
the actual central three-edge chain with nonnegative amplitudes;
the diagonal error is arbitrarily small. This is a mathematical
Schur realization lemma, not yet a weighted core assembly proof. -/
theorem pairChain_arbitrarily_small_diagonal (c ε : ℝ) (hc : 0 ≤ c) (hε : 0<ε) :
    ∃ q x : ℝ,0<q ∧ 0 ≤ x ∧ c/q<ε ∧
      pairChainOutside q x =
        !![((c/q:ℝ):ℂ),-Complex.I*(c:ℂ);
           -Complex.I*(c:ℂ),((c/q:ℝ):ℂ)] := by
  let q := (c+1)/ε
  have hq : 0<q := div_pos (by linarith) hε
  refine ⟨q,Real.sqrt (c*(1+q^2)/q),hq,Real.sqrt_nonneg _,?_,pairChain_realize_cross q c hq hc⟩
  apply (div_lt_iff₀ hq).mpr
  change c<ε*((c+1)/ε)
  calc
    c < c+1 := by linarith
    _ = ε*((c+1)/ε) := by field_simp [hε.ne'] <;> ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairChainPhaseLoadV1 c6d0d4a096053cdae9d4ac65478f88b060f7a267 -/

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

/-- Every admissible opposite-colour load is approximated by a genuine
three-edge central path and actual nonnegative diagonal loads at
the two retained ports. The same amplitudes at zero phase produce
the aligned negative imaginary load. -/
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

/- Exact source component BenzenoidSelectedPairChainLimitV1 ea993a32fa3bb9917bb3c33a434a1dc228997e9c -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Filter
open scoped Matrix ComplexOrder Topology

/-- The diagonal mass of an arbitrarily fine Schur-load realization
can be removed in a determinant comparison by continuity. There is
no claim about the existence of the sector comparison used as input. -/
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

noncomputable def pureOppositeCoreLoad (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0,-Complex.I*(c:ℂ);-Complex.I*(c:ℂ),0]

/-- Comparison against every actual three-edge-chain realization
implies comparison against the exact pure opposite-colour load.
The latter has no residual positive diagonal. -/
theorem determinant_comparison_pure_opposite_load (A A' : Matrix (Fin 2) (Fin 2) ℂ)
    (D D' c : ℝ) (hc : 0<c)
    (h : ∀ q : ℝ,0<q →
      D*(A+pairChainOutside q (Real.sqrt (c*(1+q^2)/q))).det.re ≤
      D'*(A'+pairChainOutside q (Real.sqrt (c*(1+q^2)/q))).det.re) :
    D*(A+pureOppositeCoreLoad c).det.re ≤ D'*(A'+pureOppositeCoreLoad c).det.re := by
  apply determinant_comparison_zero_diagonal_limit
  intro ε hε
  let q := c/ε
  have hq : 0<q := div_pos hc hε
  have he : c/q=ε := by
    dsimp [q]
    field_simp [hc.ne',hε.ne']
  have eqLoad : pairChainOutside q (Real.sqrt (c*(1+q^2)/q))=
      pureOppositeCoreLoad c+(ε:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pairChain_realize_cross q c hq hc.le,he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureOppositeCoreLoad,Matrix.one_apply]
  have H := h q hq
  rwa [eqLoad,←add_assoc,←add_assoc] at H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairPathRetainedV1 4caecb4bc71b0e8d7f154304f9be06db19f0e1e4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- The selected physical adjacent centers and the two opposite-colour
ports. The only possible retained edges are the two like-index spokes
and the center-center edge. -/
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

/- Exact source component BenzenoidSelectedPairPathLoadCompareV1 ea8435e48facaf5caec3664c52b4d503ee28361a -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

/-- Genuine finite path comparisons imply domination against every
admissible opposite-colour exterior. The two retained center
determinants are equal and real positive, so their common factor
cancels before taking the zero extra diagonal mass limit. -/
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
open Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- On either tip root, precisely one selected physical center remains. -/
def selectedPairTipCenterEquiv (i : Fin 4) (hi : i=0∨i=1) :
    SelectedPairSectorCenter i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨if i=0 then 0 else 1,by rcases hi with rfl|rfl <;> decide⟩
  left_inv := by
    intro k
    apply Subtype.ext
    have hk := k.property
    change (if i=0 then 0 else 1)=k.val
    rcases hi with rfl|rfl <;> simp_all
  right_inv := by intro k;cases k;rfl

lemma selectedPairTipCenter_val (i : Fin 4) (hi : i=0∨i=1) (j : Fin 2) :
    ((selectedPairTipCenterEquiv i hi).symm ()).val =
      pairPortCenterIndex (pairEnds i j) := by
  rcases hi with rfl|rfl <;> fin_cases j <;> rfl

/-- On either shared root both genuine selected physical centers remain,
with their original numerical labels. -/
def selectedPairCrossCenterEquiv (i : Fin 4) (hi : i=2∨i=3) :
    SelectedPairSectorCenter i ≃ Fin 2 where
  toFun := Subtype.val
  invFun := fun k=>⟨k,by rcases hi with rfl|rfl <;> simp⟩
  left_inv := by intro k;rfl
  right_inv := by intro k;rfl

lemma selectedPairCrossCenter_port (i : Fin 4) (hi : i=2∨i=3) (j : Fin 2) :
    pairPortCenterIndex (pairEnds i j)=j := by
  rcases hi with rfl|rfl <;> fin_cases j <;> rfl

/-- All the nonzero off-diagonal entries of the star template are
supported by the actual physical selected center's two spokes. -/
theorem selected_pair_star_physical_support {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (i : Fin 4) (hi : i=0∨i=1)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedPairTipCenterEquiv i hi)
    let f := (selectedPairRetainedVertex a b o i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairStarRetainedMatrix x y d φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairStarRetained_valid x y d φ hd).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · cases k
    have he := (rootAny_pair_actual_sector_port_edges p i j
      (pairCenter a b o (pairPortCenterIndex (pairEnds i j)))).mpr (Or.inl rfl)
    apply False.elim
    apply hn
    change IsEdge (p.part i) (pairPort a b o (pairEnds i j))
      (pairCenter a b o (((selectedPairTipCenterEquiv i hi).symm ()).val))
    rw [selectedPairTipCenter_val i hi j]
    exact he
  · cases j
    have he := (rootAny_pair_actual_sector_port_edges p i k
      (pairCenter a b o (pairPortCenterIndex (pairEnds i k)))).mpr (Or.inl rfl)
    apply False.elim
    apply hn
    change IsEdge (p.part i) (pairCenter a b o (((selectedPairTipCenterEquiv i hi).symm ()).val))
      (pairPort a b o (pairEnds i k))
    rw [selectedPairTipCenter_val i hi k]
    exact physical_edge_symm he
  · cases j
    cases k
    exact (hjk rfl).elim

/-- All the nonzero off-diagonal entries of the path template are
supported by the actual two spokes and the actual center-center edge. -/
theorem selected_pair_path_physical_support {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (i : Fin 4) (hi : i=2∨i=3)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedPairCrossCenterEquiv i hi)
    let f := (selectedPairRetainedVertex a b o i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairPathRetainedMatrix q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairPathRetained_valid q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      apply False.elim
      apply hn
      change IsEdge (p.part i) (pairPort a b o (pairEnds i j)) (pairCenter a b o j)
      exact (rootAny_pair_actual_sector_port_edges p i j _).mpr
        (Or.inl (congrArg (pairCenter a b o) (selectedPairCrossCenter_port i hi j).symm))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      apply False.elim
      apply hn
      change IsEdge (p.part i) (pairCenter a b o j) (pairPort a b o (pairEnds i j))
      exact physical_edge_symm ((rootAny_pair_actual_sector_port_edges p i j _).mpr
        (Or.inl (congrArg (pairCenter a b o) (selectedPairCrossCenter_port i hi j).symm)))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i) (pairCenter a b o j) (pairCenter a b o k)
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact rootAny_pair_center_edge_in_cross p i hi
    · exact physical_edge_symm (rootAny_pair_center_edge_in_cross p i hi)
    · exact (hjk rfl).elim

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

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- On a genuine smaller rooted sector, the strong weighted physical
zero-phase comparison implies comparison against *every* admissible
same-colour two-port exterior. The artificial star weights only modify
the actual selected center and its actual spokes, all safe vertices. -/
theorem selected_pair_same_load_compare {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (i : Fin 4) (hi : i=0∨i=1) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈pairGlobalSet a b o,awayFromCores (p.part i) u)
    (θ : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex→Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedPairD p i θ W r t).det.re*(1+rootAny_loadedPairS p i θ W r t+T).det.re ≤
      (rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedPairS p i (fun _ _=>0) W' r' t+alignedSamePort T).det.re := by
  apply arbitrary_same_load_of_star_comparison _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := rootAny_loadedPairD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedPairD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_pair_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedPairTipCenterEquiv i hi)
    (pairStarRetainedMatrix x y d φ) (pairStarRetained_valid x y d φ hd).1
    (pairStarRetained_valid x y d φ hd).2.1
    (selected_pair_star_physical_support p i hi x y d φ hd)
  rw [pairStarRetained_phaseFree x y d φ hx hy] at H
  have hi0 : (rootAny_loadedPairD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

/-- A genuine shared-root sector sees its two actual opposite-colour
ports and the actual selected three-edge central path. Fine physical
path realizations yield the exact general exterior by continuity. -/
theorem selected_pair_cross_load_compare {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : RootedSectorPartitionAny (pairRoot a b o) H)
    (i : Fin 4) (hi : i=2∨i=3) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈pairGlobalSet a b o,awayFromCores (p.part i) u)
    (θ : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex→Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (pairPort a b o j))
    (hport' : ∀ j,unloadedAt W' r' (pairPort a b o j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0 ≤ T i i)
    (hskew : star (T 1 0)= -T 0 1) :
    (rootAny_loadedPairD p i θ W r t).det.re*(1+rootAny_loadedPairS p i θ W r t+T).det.re ≤
      (rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedPairS p i (fun _ _=>0) W' r' t+
          (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
            -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply arbitrary_opposite_load_of_path_comparison _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := rootAny_loadedPairD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedPairD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_pair_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedPairCrossCenterEquiv i hi)
    (pairPathRetainedMatrix q x d e φ) (pairPathRetained_valid q x d e φ hd he).1
    (pairPathRetained_valid q x d e φ hd he).2.1
    (selected_pair_path_physical_support p i hi q x d e φ hd he)
  rw [pairPathRetained_phaseFree q x d e φ hq.le hx] at H
  have hi0 : (rootAny_loadedPairD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end ClusterBaseD
