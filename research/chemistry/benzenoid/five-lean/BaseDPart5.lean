import BaseDPart4

namespace ClusterBaseD


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- The up triangle is (a,b,true); orientation names its three possible
adjacent down triangles. Root order: upper tip, lower tip, shared x, shared y. -/
def pairLower (a b : ℤ) (o : Fin 3) : Vertex :=
  ![(a,b,false),(a,b-1,false),(a-1,b,false)] o

def pairRoot (a b : ℤ) (o : Fin 3) : Fin 4 → Cell :=
  ![![(a,b),(a+1,b+1),(a+1,b),(a,b+1)],
    ![(a,b+1),(a+1,b-1),(a,b),(a+1,b)],
    ![(a+1,b),(a-1,b+1),(a,b),(a,b+1)]] o

/-- Terminal order: A1,A2,B1,B2, respectively the two spokes of each center. -/
def pairPort (a b : ℤ) (o : Fin 3) : Fin 4 → Vertex :=
  ![![(a,b-1,false),(a-1,b,false),(a+1,b,true),(a,b+1,true)],
    ![(a-1,b,false),(a,b,false),(a,b-1,true),(a+1,b-1,true)],
    ![(a,b-1,false),(a,b,false),(a-1,b,true),(a-1,b+1,true)]] o

def pairEnds (i : Fin 4) : Fin 2 → Fin 4 :=
  ![![0,1],![2,3],![0,2],![1,3]] i

def pairCenter (a b : ℤ) (o : Fin 3) (j : Fin 2) : Vertex :=
  ![(a,b,true),pairLower a b o] j

def pairGlobalVertex (a b : ℤ) (o : Fin 3) : Fin 4 ⊕ Fin 2 → Vertex :=
  Sum.elim (pairPort a b o) (pairCenter a b o)

lemma pairRoot_image (a b : ℤ) (o : Fin 3) :
    Finset.univ.image (pairRoot a b o) = cellsOf (a,b,true)∪cellsOf (pairLower a b o) := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases o <;>
    simp [pairRoot,pairLower,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma pairRoot_injective (a b : ℤ) (o : Fin 3) : Function.Injective (pairRoot a b o) := by
  intro i j h
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp_all [pairRoot,Prod.mk.injEq] <;> omega

lemma pairRoot_adj (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    cellGraph.Adj (pairRoot a b o i) (pairRoot a b o j) ↔
      i≠j ∧ ¬(i=0 ∧ j=1) ∧ ¬(i=1 ∧ j=0) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,grid_neighbors,Prod.mk.injEq] <;> omega

lemma pairGlobalVertex_injective (a b : ℤ) (o : Fin 3) :
    Function.Injective (pairGlobalVertex a b o) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp_all [pairGlobalVertex,pairPort,pairCenter,pairLower,Prod.mk.injEq] <;> omega

lemma pairPort_color (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    (pairPort a b o i).2.2 = decide (2≤ i.val) := by
  fin_cases o <;> fin_cases i <;> rfl

lemma pairEnds_injective (i : Fin 4) : Function.Injective (pairEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [pairEnds]

lemma pairPort_root_iff (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    pairRoot a b o i∈cellsOf (pairPort a b o j) ↔ j∈Finset.univ.image (pairEnds i) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,pairPort,pairEnds,cellsOf,Prod.mk.injEq,Fin.exists_fin_succ] <;> omega

lemma pairCenter_root_iff (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairCenter a b o j) ↔
      (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ i=2 ∨ i=3 := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,pairCenter,pairLower,cellsOf,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Unique inward neighbor of a terminal in its actual root sector. -/
def pairNext (a b : ℤ) (o : Fin 3) : Fin 4 → Fin 2 → Vertex :=
  ![![![(a,b-1,true), (a-1,b,true)], ![(a+1,b,false), (a,b+1,false)], ![(a+1,b-1,true), (a+1,b-1,false)], ![(a-1,b+1,true), (a-1,b+1,false)]],
    ![![(a-1,b+1,true), (a,b+1,true)], ![(a,b-2,false), (a+1,b-2,false)], ![(a-1,b,true), (a-1,b-1,false)], ![(a+1,b,true), (a+1,b-1,false)]],
    ![![(a+1,b-1,true), (a+1,b,true)], ![(a-2,b,false), (a-2,b+1,false)], ![(a,b-1,true), (a-1,b-1,false)], ![(a,b+1,true), (a-1,b+1,false)]]] o

def pairPortCenterIndex (j : Fin 4) : Fin 2 := ![0,0,1,1] j

lemma pairPortCenterIndex_color (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    (pairCenter a b o (pairPortCenterIndex i)).2.2 ≠ (pairPort a b o i).2.2 := by
  fin_cases o <;> fin_cases i <;> simp [pairPortCenterIndex,pairCenter,pairLower,pairPort]

lemma pairNext_root_mem (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairNext a b o i j) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp [pairNext,pairRoot,cellsOf,Prod.mk.injEq] <;> omega

lemma pairNext_injective (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    Function.Injective (pairNext a b o i) := by
  intro j k h
  fin_cases o <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [pairNext,Prod.mk.injEq] <;> omega

lemma pairNext_not_global (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (k : Fin 4 ⊕ Fin 2) :
    pairNext a b o i j ≠ pairGlobalVertex a b o k := by
  rcases k with k|k <;> fin_cases o <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pairNext,pairGlobalVertex,pairPort,pairCenter,pairLower,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGauge (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-g u+g v

lemma pairGauge_antisymm (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) : ∀ u v,pairGauge θ g v u= -pairGauge θ g u v := by
  intro u v
  unfold pairGauge
  rw [hθ]
  ring

lemma pairGauge_phase (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (u v : Vertex) :
    phaseZ (pairGauge θ g) u v =
      (Complex.exp (Complex.I*(g u:ℂ)))⁻¹ * phaseZ θ u v * Complex.exp (Complex.I*(g v:ℂ)) := by
  unfold pairGauge phaseZ
  push_cast
  rw [show Complex.I*((θ u v:ℂ)-(g u:ℂ)+(g v:ℂ)) =
    -(Complex.I*(g u:ℂ))+Complex.I*(θ u v:ℂ)+Complex.I*(g v:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

theorem pairGauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (physicalShift H (pairGauge θ g) f t).det=(physicalShift H θ f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : physicalShift H (pairGauge θ g) f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*physicalShift H θ f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i=j
    · subst j
      simp [physicalShift,physicalAdj,IsEdge,Matrix.one_apply,Matrix.add_apply,
        Matrix.smul_apply,hd]
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,
          Matrix.smul_apply,h,hr,pairGauge_phase,d]
        ring
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(physicalShift H θ f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(physicalShift H θ f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

/-- Normalize the original five physical center/terminal spokes, which
form a tree. No noncentral phase is assumed or altered outside a gauge. -/
noncomputable def pairTreePotential (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  if w∈({pairCenter a b o 1,pairPort a b o 2,pairPort a b o 3}:Finset Vertex)
  then -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) w
  else -θ (pairCenter a b o 0) w

noncomputable def pairTreePhase (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) :=
  pairGauge θ (pairTreePotential a b o θ)

lemma pairTreePotential_centers (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePotential a b o θ (pairCenter a b o 0)=0 ∧
    pairTreePotential a b o θ (pairCenter a b o 1)= -θ (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H (j : Fin 2) : θ (pairCenter a b o j) (pairCenter a b o j)=0 := by
    linarith only [hθ (pairCenter a b o j) (pairCenter a b o j)]
  have he (k l : Fin 4 ⊕ Fin 2) (h : k≠l) : pairGlobalVertex a b o k≠pairGlobalVertex a b o l :=
    (pairGlobalVertex_injective a b o).ne h
  have hn1 : pairCenter a b o 0≠pairCenter a b o 1 := he (.inr 0) (.inr 1) (by decide)
  have hn2 : pairCenter a b o 0≠pairPort a b o 2 := he (.inr 0) (.inl 2) (by decide)
  have hn3 : pairCenter a b o 0≠pairPort a b o 3 := he (.inr 0) (.inl 3) (by decide)
  simp [pairTreePotential,hn1,hn2,hn3,H]

lemma pairTreePotential_ports (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (k : Fin 4) :
    pairTreePotential a b o θ (pairPort a b o k) =
      if k.val<2 then -θ (pairCenter a b o 0) (pairPort a b o k)
      else -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) (pairPort a b o k) := by
  have hc : pairPort a b o k≠pairCenter a b o 1 :=
    (pairGlobalVertex_injective a b o).ne (show (Sum.inl k : Fin 4⊕Fin 2)≠Sum.inr 1 by simp)
  have hp (j : Fin 4) : pairPort a b o k=pairPort a b o j ↔ k=j := by
    constructor
    · intro h
      exact Sum.inl.inj ((pairGlobalVertex_injective a b o) h)
    · rintro rfl; rfl
  unfold pairTreePotential
  simp only [Finset.mem_insert,Finset.mem_singleton,hc,false_or,hp]
  fin_cases k <;> simp

theorem pairTreePhase_zero (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePhase a b o θ (pairCenter a b o 0) (pairCenter a b o 1)=0 ∧
    ∀ k : Fin 4, pairTreePhase a b o θ (pairCenter a b o (pairPortCenterIndex k))
      (pairPort a b o k)=0 := by
  obtain ⟨h0,h1⟩ := pairTreePotential_centers a b o θ hθ
  constructor
  · simp [pairTreePhase,pairGauge,h0,h1]
  · intro k
    unfold pairTreePhase pairGauge
    rw [pairTreePotential_ports]
    fin_cases k <;> simp [pairPortCenterIndex,h0,h1] <;> ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/-! Reuse the genuine original verified phase, cross contraction,
cross determinant invariant and gauge modules. This import-only
aggregation introduces no new mathematical declaration. -/
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def portLoadR (a b : Vertex) (α β : ℝ) (u : Vertex) : ℝ := by
  classical
  exact if u=a then Real.sqrt (1+α) else if u=b then Real.sqrt (1+β) else 1

noncomputable def portWeight (a b : Vertex) (w : ℝ) (u v : Vertex) : ℝ := by
  classical
  exact if (u=a ∧ v=b) ∨ (u=b ∧ v=a) then w else 1

noncomputable def portPhase (a b : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (u v : Vertex) : ℝ := by
  classical
  exact if u=a ∧ v=b then φ else if u=b ∧ v=a then -φ else θ u v

noncomputable def physicalPortLift {H : Finset Cell} (a b : verts H)
    (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (verts H) (verts H) ℂ := by
  classical
  exact fun u v=>if u=a then (if v=a then S 0 0 else if v=b then S 0 1 else 0)
     else if u=b then (if v=a then S 1 0 else if v=b then S 1 1 else 0) else 0

lemma portLoadR_ge_one (a b : Vertex) (α β : ℝ) (ha : 0≤α) (hb : 0≤β) (u : Vertex) :
    1≤portLoadR a b α β u := by
  classical
  unfold portLoadR
  split_ifs
  · have H := Real.sq_sqrt (show 0≤1+α by positivity)
    have h := Real.sqrt_nonneg (1+α)
    nlinarith
  · have H := Real.sq_sqrt (show 0≤1+β by positivity)
    have h := Real.sqrt_nonneg (1+β)
    nlinarith
  · exact le_rfl

lemma portWeight_symm (a b : Vertex) (w : ℝ) (u v : Vertex) :
    portWeight a b w v u=portWeight a b w u v := by
  classical
  by_cases h : (u=a ∧ v=b) ∨ (u=b ∧ v=a)
  · have h' : (v=a ∧ u=b) ∨ (v=b ∧ u=a) := by tauto
    simp [portWeight,h,h']
  · have h' : ¬((v=a ∧ u=b) ∨ (v=b ∧ u=a)) := by tauto
    simp [portWeight,h,h']

lemma portWeight_nonneg (a b : Vertex) (w : ℝ) (hw : 0≤w) (u v : Vertex) :
    0≤portWeight a b w u v := by
  classical
  unfold portWeight
  split
  · exact hw
  · norm_num

lemma portWeight_mono (a b : Vertex) (w w' : ℝ) (hw : w≤w') (u v : Vertex) :
    portWeight a b w u v≤portWeight a b w' u v := by
  classical
  unfold portWeight
  split_ifs
  · exact hw
  · exact le_rfl

lemma portPhase_antisymm (a b : Vertex) (hne : a≠b) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (u v : Vertex) :
    portPhase a b φ θ v u= -portPhase a b φ θ u v := by
  classical
  by_cases hu : u=a
  · subst u
    by_cases hv : v=b
    · subst v; simp [portPhase,hne,hne.symm]
    · simp [portPhase,hne,hv,hθ a v]
  · by_cases hv : u=b
    · subst u
      by_cases h : v=a
      · subst v; simp [portPhase,hne,hne.symm]
      · simp [portPhase,hne.symm,h,hθ b v]
    · simp [portPhase,hu,hv,hθ u v]

/-- Exact absorption of a same-edge two-port Schur correction as one
loaded original physical matrix. All loads are real diagonal or
skew-Hermitian opposite-colour edge corrections. -/
theorem physical_shift_port_absorb {H : Finset Cell} (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (a b : verts H)
    (he : IsEdge H a.val b.val) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1)
    (t w φ : ℝ)
    (hf : Complex.I*(t:ℂ)*phaseZ θ a.val b.val+S 0 1 =
      Complex.I*((t*w:ℝ):ℂ)*phaseZ (fun _ _=>φ) a.val b.val) :
    physicalShift H θ (Subtype.val : verts H→Vertex) t+physicalPortLift a b S =
      loadedShift H (portPhase a.val b.val φ θ) (portWeight a.val b.val w)
        (portLoadR a.val b.val (S 0 0).re (S 1 1).re)
        (Subtype.val : verts H→Vertex) t := by
  classical
  have hn : a.val≠b.val := he.1
  have hne : a≠b := fun h=>hn (congrArg Subtype.val h)
  have he' := physical_edge_symm he
  have hα : 0≤(S 0 0).re := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hβ : 0≤(S 1 1).re := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have h00 := real_of_complex_nonneg _ (hdiag 0)
  have h11 := real_of_complex_nonneg _ (hdiag 1)
  have hrev : Complex.I*(t:ℂ)*phaseZ θ b.val a.val+S 1 0 =
      Complex.I*((t*w:ℝ):ℂ)*phaseZ (fun _ _=> -φ) b.val a.val := by
    have hs : S 1 0 = -star (S 0 1) := by
      calc
        _=star (star (S 1 0)) := by simp
        _=_ := by rw [hskew,star_neg]
    have hp : star (phaseZ (fun _ _=>φ) a.val b.val)=phaseZ (fun _ _=> -φ) b.val a.val := by
      rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
    have HH := congrArg (fun z : ℂ=> -star z) hf
    simp only [star_add,star_mul] at HH
    rw [phaseZ_star θ hθ,hp] at HH
    rw [hs]
    simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal] at HH ⊢
    linear_combination HH
  ext u v
  rw [Matrix.add_apply,physicalShift_weighted,loadedShift_as_weighted]
  by_cases hu : u=a
  · subst u
    by_cases hv : v=a
    · subst v
      simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portLoadR,Real.sq_sqrt (by positivity : 0≤1+(S 0 0).re)]
      exact h00
    · by_cases h : v=b
      · subst v
        simpa [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,he,hn,hn.symm,hne,hne.symm,
          phaseZ] using hf
      · have hv' : v.val≠a.val := fun H=>hv (Subtype.ext H)
        have h' : v.val≠b.val := fun H=>h (Subtype.ext H)
        by_cases H : IsEdge H a.val v.val <;>
          simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,phaseZ,hv,h,Ne.symm hv,hv',h',hn,H]
  · by_cases hv : u=b
    · subst u
      by_cases h : v=a
      · subst v
        simpa [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,he',hn,hn.symm,hne,hne.symm,
          phaseZ] using hrev
      · by_cases h' : v=b
        · subst v
          simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portLoadR,hn.symm,hne.symm,
            Real.sq_sqrt (by positivity : 0≤1+(S 1 1).re)]
          exact h11
        · have hv' : v.val≠a.val := fun H=>h (Subtype.ext H)
          have k : v.val≠b.val := fun H=>h' (Subtype.ext H)
          by_cases H : IsEdge H b.val v.val <;>
            simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,phaseZ,h,h',Ne.symm h',hv',k,
              hn.symm,hne.symm,H]
    · have ha' : u.val≠a.val := fun H=>hu (Subtype.ext H)
      have hb' : u.val≠b.val := fun H=>hv (Subtype.ext H)
      by_cases h : u=v
      · subst v
        simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portLoadR,hu,hv,ha',hb']
      · by_cases H : IsEdge H u.val v.val <;>
          simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,phaseZ,hu,hv,ha',hb',h,H]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
theorem loaded_sector_invariants_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) (ht : 0≤t) :
    (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).InvariantsLE
    (dataOf (loadedSectorD p i (fun _ _=>0) w r t).det.re (loadedSectorS p i (fun _ _=>0) w r t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := loadedSectorD p i θ w r t
  let D' := loadedSectorD p i θ₀ w r t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := loadedSectorD_pos p i θ hθ w hw r hr t
  have hdpos' : 0<D'.det := loadedSectorD_pos p i θ₀ hθ₀ w hw r hr t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ hθ w hw r hr t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(loadedSectorD p i θ₀ w r t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).1
  change (dataOf D.det.re (loadedSectorS p i θ w r t)).InvariantsLE
    (dataOf D'.det.re (loadedSectorS p i θ₀ w r t))
  rw [loadedSectorS_eq,loadedSectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(loadedSectorD p i θ w r t).det‖≤‖(loadedSectorD p i θ₀ w r t).det‖
    unfold loadedSectorD
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split; positivity; exact mul_nonneg ht (hwn _ _)) θ
  · intro k
    change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w r t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w hw hterm r t,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>loadedLocalAmp_nonneg p i w hwn r t ht _ _) θ
  · change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w hw hterm r t]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i (localPhysicalEmbedding p i) _
      (loadedLocalAmp_nonneg p i w hwn r t ht) θ
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ₀ w r t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ₀ w r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w hw hterm r t]
    simp only [θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (loadedLocalAmp_nonneg p i w hwn r t ht) θ

theorem loaded_sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) (ht : 0≤t) :
    loadedSectorS p i (fun _ _=>0) w r t 0 1 ≤ 0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u = -θ u v := by simp [θ]
  let D := loadedSectorD p i θ w r t
  let B := sectorB p i θ t
  let C := sectorC p i θ t
  have hdpos : 0<D.det := loadedSectorD_pos p i θ hθ w hw r hr t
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
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (loadedLocalAmp_nonneg p i w hwn r t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : loadedSectorS p i θ w r t= -C*D⁻¹*B := loadedSectorS_eq p i θ w r t
  rw [←hs,real_of_complex_nonneg D.det hdpos.le] at hh
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  let z := loadedSectorS p i θ w r t 0 1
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
theorem loadedGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (loadedSectorS p i θ w r t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,loadedSectorS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem loaded_full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(loadedSectorD p i θ w r t).det)*(gluedCore (t^2) (fun i=>loadedSectorS p i θ w r t)).det := by
  classical
  have hg' : (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=loadedShift H θ w r (globalPhysicalEmbedding p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    loadedGlobal_fromBlocks p θ hθ hg w r hc htm t]
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,loadedGlobalSchur_sum p θ hθ w hw r hr t,sub_neg_eq_add,centralBlock_det_eliminate]

theorem actual_loaded_one_interior_det_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(loadedShift H (fun _ _=>0) w r (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hpos (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      0<(loadedShift H φ w r (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H φ w Subtype.val) _
      (fun u=>by dsimp; linarith [hr u.val]) (fun u : verts H=>u.val.2.2) s
      (loadedAdj_hermitian H φ hφ w hw Subtype.val) (loadedAdj_same_color H φ w Subtype.val) t
  rw [←loadedShift_gauge_det H θ w r (a,b,s) Subtype.val t]
  change ‖(loadedShift H ψ w r Subtype.val t).det‖≤‖(loadedShift H θ₀ w r Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    loaded_full_physical_det_factorization p ψ hψ hψg w hw r hr hc htm t,
    loaded_full_physical_det_factorization p θ₀ hθ₀ hθ₀g w hw r hr hc htm t]
  have hprod (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      ∏ i : Fin 3,(loadedSectorD p i φ w r t).det = ((∏ i : Fin 3,(loadedSectorD p i φ w r t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (loadedSectorD_pos p i φ hφ w hw r hr t).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (loadedSector_valid p i ψ hψ w hw r hr t).1
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).1
  · intro i; exact (loadedSector_valid p i ψ hψ w hw r hr t).2
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).2
  · intro i; exact loaded_sector_zero_sign hB huniq p i w hw hwn (fun j=>(htm (sectorEnds i j)).2 _ |>.2) r hr t ht
  · intro i; exact loaded_sector_invariants_compare hB huniq p i ψ hψ w hw hwn (fun j=>(htm (sectorEnds i j)).2 _ |>.2) r hr t ht

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma loadedLocalAmp_order {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w w' : Vertex → Vertex → ℝ) (hle : ∀ u v,w u v≤w' u v)
    (r : Vertex → ℝ) (t : ℝ) (ht : 0≤t) (u v : sectorInterior p i ⊕ Fin 2) :
    loadedLocalAmp p i w r t u v ≤ loadedLocalAmp p i w' r t u v := by
  unfold loadedLocalAmp
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (hle _ _) ht

theorem loaded_sector_invariants_monotone {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (w' : Vertex → Vertex → ℝ) (hw' : ∀ u v,w' v u=w' u v)
    (hle : ∀ u v,w u v≤w' u v)
    (hterm' : ∀ j,w' (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) (ht : 0≤t) :
    (dataOf (loadedSectorD p i (fun _ _=>0) w r t).det.re (loadedSectorS p i (fun _ _=>0) w r t)).InvariantsLE
    (dataOf (loadedSectorD p i (fun _ _=>0) w' r t).det.re (loadedSectorS p i (fun _ _=>0) w' r t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  let θ := θ₀
  have hθ : ∀ u v,θ v u= -θ u v := by simp [θ,θ₀]
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := loadedSectorD p i θ w r t
  let D' := loadedSectorD p i θ₀ w' r t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := loadedSectorD_pos p i θ hθ w hw r hr t
  have hdpos' : 0<D'.det := loadedSectorD_pos p i θ₀ hθ₀ w' hw' r hr t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ hθ w hw r hr t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(loadedSectorD p i θ₀ w' r t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ₀ hθ₀ w' hw' r hr t).1
  change (dataOf D.det.re (loadedSectorS p i θ w r t)).InvariantsLE
    (dataOf D'.det.re (loadedSectorS p i θ₀ w' r t))
  rw [loadedSectorS_eq,loadedSectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(loadedSectorD p i θ w r t).det‖≤‖(loadedSectorD p i θ₀ w' r t).det‖
    unfold loadedSectorD
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    simp only [θ,θ₀,phaseZ_zero]
    exact WeightedDet.weighted_zero_norm_monotone _ _ _
      (fun u v=>by split; positivity; exact mul_nonneg ht (hwn _ _))
      (fun u v=>by split; exact le_rfl; exact mul_le_mul_of_nonneg_left (hle _ _) ht)
      (sector_cycleType_any_embedding hB huniq p i ⟨Subtype.val,Subtype.val_injective⟩)
  · intro k
    change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w' hw' hterm' r t,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ,θ₀,phaseZ_zero]
    exact WeightedDet.weighted_zero_norm_monotone _ _ _
      (fun u v=>loadedLocalAmp_nonneg p i w hwn r t ht _ _)
      (fun u v=>loadedLocalAmp_order p i w w' hle r t ht _ _)
      (sector_cycleType_any_embedding hB huniq p i ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)))
  · change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w' hw' hterm' r t]
    simp only [θ,θ₀,phaseZ_zero]
    exact WeightedDet.weighted_zero_norm_monotone _ _ _
      (loadedLocalAmp_nonneg p i w hwn r t ht) (loadedLocalAmp_order p i w w' hle r t ht)
      (sector_cycleType_any_embedding hB huniq p i (localPhysicalEmbedding p i))
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w' hw' hterm' r t]
    simp only [θ,θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    rw [WeightedDet.det_arc_difference,WeightedDet.det_arc_difference]
    · exact WeightedDet.weighted_zero_arc_norm_monotone _ _ _ _ _ (by simp)
        (loadedLocalAmp_nonneg p i w hwn r t ht) (loadedLocalAmp_order p i w w' hle r t ht)
        (sector_artificial_cycleType_any_embedding hB huniq p i (localPhysicalEmbedding p i) ho
          (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1))
    · simp [WeightedDet.weightedPhaseMatrix,hno]
    · simp [WeightedDet.weightedPhaseMatrix,hno]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- At zero phase every loaded one-interior body is monotone in arbitrary
internal edge amplitudes, keeping the central spokes and all core ports
unloaded. The increase occurs in its actual physical matrix. -/
theorem loaded_one_interior_det_monotone {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H)
    (w w' : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (hw' : ∀ u v,w' v u=w' u v)
    (hwn : ∀ u v,0≤w u v) (hle : ∀ u v,w u v≤w' u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (hc' : unloadedAt w' r (a,b,s)) (htm' : ∀ k,unloadedAt w' r (terminal a b s k))
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H (fun _ _=>0) w r (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(loadedShift H (fun _ _=>0) w' r (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hg : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hwn' (u v : Vertex) := (hwn u v).trans (hle u v)
  have hp (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u=f u v) :
      0<(loadedShift H θ₀ f r (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H θ₀ f Subtype.val) _
      (fun u=>by dsimp; linarith [hr u.val]) (fun u : verts H=>u.val.2.2) s
      (loadedAdj_hermitian H θ₀ hθ₀ f hf Subtype.val) (loadedAdj_same_color H θ₀ f Subtype.val) t
  change ‖(loadedShift H θ₀ w r Subtype.val t).det‖≤‖(loadedShift H θ₀ w' r Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hp w hw).le,complex_norm_eq_re_of_nonneg _ (hp w' hw').le,
    loaded_full_physical_det_factorization p θ₀ hθ₀ hg w hw r hr hc htm t,
    loaded_full_physical_det_factorization p θ₀ hθ₀ hg w' hw' r hr hc' htm' t]
  have hprod (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u=f u v) :
      ∏ i : Fin 3,(loadedSectorD p i θ₀ f r t).det = ((∏ i : Fin 3,(loadedSectorD p i θ₀ f r t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (loadedSectorD_pos p i θ₀ hθ₀ f hf r hr t).le
  rw [hprod w hw,hprod w' hw']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).1
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w' hw' r hr t).1
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).2
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w' hw' r hr t).2
  · intro i; exact loaded_sector_zero_sign hB huniq p i w' hw' hwn'
      (fun j=>(htm' (sectorEnds i j)).2 _ |>.2) r hr t ht
  · intro i; exact loaded_sector_invariants_monotone hB huniq p i w hw hwn
      (fun j=>(htm (sectorEnds i j)).2 _ |>.2) w' hw' hle
      (fun j=>(htm' (sectorEnds i j)).2 _ |>.2) r hr t ht

/-- An arbitrary magnetic phase with the smaller actual internal edge
weights is dominated by zero phase with the larger edge weights, while
the diagonal loads and unchanged core terminal couplings are fixed. -/
theorem loaded_one_interior_phase_and_amplitude {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (w w' : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (hw' : ∀ u v,w' v u=w' u v)
    (hwn : ∀ u v,0≤w u v) (hle : ∀ u v,w u v≤w' u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (hc' : unloadedAt w' r (a,b,s)) (htm' : ∀ k,unloadedAt w' r (terminal a b s k))
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(loadedShift H (fun _ _=>0) w' r (Subtype.val : verts H→Vertex) t).det‖ :=
  (actual_loaded_one_interior_det_compare hB huniq p θ hθ w hw hwn r hr hc htm t ht).trans
    (loaded_one_interior_det_monotone hB huniq p w w' hw hw' hwn hle r hr hc htm hc' htm' t ht)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidTwoAdjacent (cross_phase_exists phase)

lemma port_unloaded (a b : Vertex) (α β w : ℝ) (u : Vertex) (ha : u≠a) (hb : u≠b) :
    unloadedAt (portWeight a b w) (portLoadR a b α β) u := by
  refine ⟨by simp [portLoadR,ha,hb],?_⟩
  intro v
  constructor <;> simp [portWeight,ha,hb]

noncomputable def alignedPort (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![S 0 0,Complex.I*(‖S 0 1‖:ℂ);Complex.I*(‖S 0 1‖:ℂ),S 1 1]

lemma alignedPort_diag (S : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    alignedPort S i i=S i i := by fin_cases i <;> rfl

lemma alignedPort_skew (S : Matrix (Fin 2) (Fin 2) ℂ) :
    star (alignedPort S 1 0)= -alignedPort S 0 1 := by
  simp [alignedPort,Complex.conj_I]

/-- Whole original one-interior body after an arbitrary opposite-colour
two-terminal Schur load at an internal edge not touching the core. The
body and its shared boundary edge can be zeroed and aligned to the
outside correction without relying on false individual maximization
of the exterior rooted directed cofactor. -/
theorem one_interior_loaded_boundary_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (u v : verts H) (he : IsEdge H u.val v.val)
    (hu : u.val≠(a,b,s)) (hv : v.val≠(a,b,s))
    (hut : ∀ k,u.val≠terminal a b s k) (hvt : ∀ k,v.val≠terminal a b s k)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0≤S i i)
    (hskew : star (S 1 0)= -S 0 1) (t : ℝ) (ht : 0<t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t+physicalPortLift u v S).det‖ ≤
      ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t+
        physicalPortLift u v (alignedPort S)).det‖ := by
  classical
  let Q := Complex.I*(t:ℂ)*phaseZ θ u.val v.val+S 0 1
  let w := ‖Q‖/t
  let w' := 1+‖S 0 1‖/t
  let r := portLoadR u.val v.val (S 0 0).re (S 1 1).re
  have hw : 0≤w := div_nonneg (norm_nonneg _) ht.le
  have hQ : ‖Q‖≤t+‖S 0 1‖ := by
    calc
      _≤‖Complex.I*(t:ℂ)*phaseZ θ u.val v.val‖+‖S 0 1‖ := norm_add_le _ _
      _=_ := by simp [Complex.norm_real,Real.norm_of_nonneg ht.le,phaseZ_norm]
  have hwle : w≤w' := by
    apply (div_le_iff₀ ht).2
    have H : w'*t=t+‖S 0 1‖ := by
      unfold w'
      field_simp [ne_of_gt ht]
    linarith only [hQ,H]
  obtain ⟨φ,hφ⟩ := cross_phase_exists (-Q)
  have heff : Q=Complex.I*((t*w:ℝ):ℂ)*phaseZ (fun _ _=>φ) u.val v.val := by
    have H : t*w=‖Q‖ := by unfold w; field_simp [ne_of_gt ht]
    rw [H]
    simp only [norm_neg] at hφ
    have hph : phaseZ (fun _ _=>φ) u.val v.val=phase φ := by
      unfold phaseZ phase
      rw [mul_comm]
    rw [hph]
    linear_combination -hφ
  let θ' := portPhase u.val v.val φ θ
  let W := portWeight u.val v.val w
  let W' := portWeight u.val v.val w'
  have hu' : 0≤(S 0 0).re := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hv' : 0≤(S 1 1).re := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have hθ' := portPhase_antisymm u.val v.val he.1 φ θ hθ
  have hr : ∀ k,1≤r k := portLoadR_ge_one _ _ _ _ hu' hv'
  have hleft := physical_shift_port_absorb θ hθ u v he S hdiag hskew t w φ heff
  have hright : physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t+
      physicalPortLift u v (alignedPort S)=loadedShift H (fun _ _=>0) W' r Subtype.val t := by
    have heff' : Complex.I*(t:ℂ)*phaseZ (fun _ _=>0) u.val v.val+alignedPort S 0 1 =
        Complex.I*((t*w':ℝ):ℂ)*phaseZ (fun _ _=>0) u.val v.val := by
      simp only [phaseZ_zero,mul_one]
      change Complex.I*(t:ℂ)+Complex.I*(‖S 0 1‖:ℂ)=Complex.I*((t*w':ℝ):ℂ)
      have h : t*w'=t+‖S 0 1‖ := by unfold w'; field_simp [ne_of_gt ht]
      rw [h,Complex.ofReal_add]
      ring
    have H := physical_shift_port_absorb (fun _ _=>0) (by simp) u v he (alignedPort S)
      (fun i=>by rw [alignedPort_diag];exact hdiag i) (alignedPort_skew S) t w' 0 heff'
    have hphase : portPhase u.val v.val 0 (fun _ _=>0)=(fun _ _=>0) := by
      funext i j; simp [portPhase]
    rw [hphase,alignedPort_diag,alignedPort_diag] at H
    exact H
  rw [hleft,hright]
  exact loaded_one_interior_phase_and_amplitude hB huniq p θ' hθ' W W'
    (portWeight_symm _ _ _) (portWeight_symm _ _ _) (portWeight_nonneg _ _ _ hw)
    (portWeight_mono _ _ _ _ hwle) r hr
    (port_unloaded _ _ _ _ _ _ (Ne.symm hu) (Ne.symm hv))
    (fun k=>port_unloaded _ _ _ _ _ _ (Ne.symm (hut k)) (Ne.symm (hvt k)))
    (port_unloaded _ _ _ _ _ _ (Ne.symm hu) (Ne.symm hv))
    (fun k=>port_unloaded _ _ _ _ _ _ (Ne.symm (hut k)) (Ne.symm (hvt k))) t ht.le

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def edgePortMatrix (t φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,Complex.I*(t:ℂ)*phase φ;Complex.I*(t:ℂ)*phase (-φ),1]

lemma edgePort_diag (t φ : ℝ) (i : Fin 2) : edgePortMatrix t φ i i=1 := by
  fin_cases i <;> rfl

lemma edgePort_skew (t φ : ℝ) :
    star (edgePortMatrix t φ 1 0)= -edgePortMatrix t φ 0 1 := by
  change star (Complex.I*(t:ℂ)*phase (-φ))= -(Complex.I*(t:ℂ)*phase φ)
  simp only [star_mul,phase_star,neg_neg,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring

lemma edge_plus_sector_det (t φ : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    (edgePortMatrix t φ+S).det =
      (((1+(S 0 0).re)*(1+(S 1 1).re)+‖Complex.I*(t:ℂ)*phase φ+S 0 1‖^2:ℝ):ℂ) := by
  have hd (i : Fin 2) : 0≤(edgePortMatrix t φ+S) i i := by
    rw [Matrix.add_apply,edgePort_diag]
    exact add_nonneg zero_le_one (hS i)
  have he : star ((edgePortMatrix t φ+S) 1 0)= -((edgePortMatrix t φ+S) 0 1) := by
    simp only [Matrix.add_apply,star_add,edgePort_skew,hskew,neg_add_rev]
    ring
  rw [cross_two_det_formula _ hd he]
  simp only [Matrix.add_apply,edgePort_diag,Complex.add_re,Complex.one_re]
  rfl

/-- If the complete matrix determinant is maximized when just its original
edge phase is zero, the Schur correction of the rest of the graph is
necessarily aligned with that edge. This bypasses separate (and false)
maximization of the rooted directed modulus. -/
theorem edge_phase_max_forces_positive_imaginary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : 0<D.det)
    (hS : ∀ i,0≤(-C*D⁻¹*B) i i)
    (hskew : star ((-C*D⁻¹*B) 1 0)= -(-C*D⁻¹*B) 0 1)
    (t : ℝ) (ht : 0<t)
    (hmax : ∀ φ : ℝ,
      ‖(Matrix.fromBlocks D B C (edgePortMatrix t φ)).det‖ ≤
      ‖(Matrix.fromBlocks D B C (edgePortMatrix t 0)).det‖) :
    (-C*D⁻¹*B) 0 1=Complex.I*(‖(-C*D⁻¹*B) 0 1‖:ℂ) := by
  let S := -C*D⁻¹*B
  let z := S 0 1
  let A := (1+(S 0 0).re)*(1+(S 1 1).re)
  have h0 : 0≤(S 0 0).re := (RCLike.nonneg_iff.mp (hS 0)).1
  have h1 : 0≤(S 1 1).re := (RCLike.nonneg_iff.mp (hS 1)).1
  have hA : 0≤A := by
    unfold A
    exact mul_nonneg (by linarith only [h0]) (by linarith only [h1])
  have hd : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hD))
  have hfac (φ : ℝ) : (Matrix.fromBlocks D B C (edgePortMatrix t φ)).det =
      D.det*((A+‖Complex.I*(t:ℂ)*phase φ+z‖^2:ℝ):ℂ) := by
    rw [det_sector_schur _ _ _ _ hd,sub_eq_add_neg]
    rw [show -(C*D⁻¹*B)=S by simp [S,Matrix.neg_mul]]
    rw [edge_plus_sector_det _ _ S hS hskew]
  have hd' : 0<‖D.det‖ := norm_pos_iff.mpr (ne_of_gt hD)
  obtain ⟨ψ,hψ⟩ := cross_phase_exists (-z)
  have hz : z=Complex.I*(‖z‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
  have H := hmax ψ
  rw [hfac,hfac,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (add_nonneg hA (sq_nonneg _)),
    Complex.norm_real,Real.norm_of_nonneg (add_nonneg hA (sq_nonneg _))] at H
  have H' := le_of_mul_le_mul_left H hd'
  have hnphase : ‖phase ψ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hn : ‖Complex.I*(t:ℂ)*phase ψ+z‖=t+‖z‖ := by
    calc
      _=‖Complex.I*(t:ℂ)*phase ψ+Complex.I*(‖z‖:ℂ)*phase ψ‖ :=
        congrArg norm (congrArg (fun q : ℂ=>Complex.I*(t:ℂ)*phase ψ+q) hz)
      _=‖Complex.I*((t+‖z‖:ℝ):ℂ)*phase ψ‖ := by congr 1; push_cast;ring
      _=_ := by
        simp only [norm_mul,Complex.norm_I,one_mul,hnphase,mul_one]
        rw [Complex.norm_real,Real.norm_of_nonneg (add_nonneg ht.le (norm_nonneg z))]
  rw [hn,phase_zero,mul_one] at H'
  have hzsq : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hzsum : ‖Complex.I*(t:ℂ)+z‖^2=z.re^2+(t+z.im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  rw [hzsum] at H'
  have him : ‖z‖≤z.im := by
    by_contra hn
    have Hpos := mul_pos ht (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only [H',hzsq,Hpos]
  have him' : z.im≤‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have he : z.im=‖z‖ := le_antisymm him' him
  have hre : z.re=0 := by
    rw [he] at hzsq
    have H : z.re*z.re=0 := by nlinarith only [hzsq]
    exact (mul_eq_zero.mp H).elim id id
  change z=Complex.I*(‖z‖:ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hre,he]

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- If the complete determinant with two same-colour terminals and an
eliminated two-spoke center is maximal at zero relative phase, its
background cross correction must be nonpositive real. The scalar square
condition is precisely the phase-dependent term of that determinant. -/
theorem same_color_phase_min_forces_negative_real (z : ℂ) (x : ℝ) (hx : 0<x)
    (hmin : ∀ φ : ℝ, ‖z+(x:ℂ)*phase 0‖^2 ≤ ‖z+(x:ℂ)*phase φ‖^2) :
    z=-(‖z‖:ℂ) := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists z
  have hnphase : ‖phase ψ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hnorm : ‖z+(x:ℂ)*phase ψ‖^2=(x-‖z‖)^2 := by
    calc
      _=‖-(‖z‖:ℂ)*phase ψ+(x:ℂ)*phase ψ‖^2 :=
        congrArg (fun w : ℂ=>‖w+(x:ℂ)*phase ψ‖^2) hψ
      _=‖((x-‖z‖:ℝ):ℂ)*phase ψ‖^2 := by congr 1;congr 1;push_cast;ring
      _= _ := by rw [norm_mul,hnphase,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hzsum : ‖z+(x:ℂ)‖^2=(z.re+x)^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.add_re,Complex.add_im]
    ring
  have hzsq : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have H := hmin ψ
  rw [phase_zero,mul_one,hzsum,hnorm] at H
  have hre : z.re≤ -‖z‖ := by
    by_contra hn
    have Hpos := mul_pos hx (show 0<z.re+‖z‖ by linarith only [lt_of_not_ge hn])
    nlinarith only [H,hzsq,Hpos]
  have hre' : -‖z‖≤z.re := by
    have h := Complex.abs_re_le_norm z
    exact (abs_le.mp h).1
  have he : z.re= -‖z‖ := le_antisymm hre hre'
  have him : z.im=0 := by
    rw [he] at hzsq
    have H : z.im*z.im=0 := by nlinarith only [hzsq]
    exact (mul_eq_zero.mp H).elim id id
  apply Complex.ext <;> simp [he,him]

/-- Every PSD same-colour two-port correction is a diagonal nonnegative
load plus a rank-one load from an auxiliary two-spoke center.
This exact scalar parametrization is used with the *existing* center of
a physical component, not with a surrogate graph. -/
theorem two_port_psd_spoke_representation (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hherm : star (S 1 0)=S 0 1)
    (hbound : ‖S 0 1‖^2≤(S 0 0).re*(S 1 1).re) :
    ∃ a b d φ : ℝ,0≤a ∧ 0≤b ∧ 0≤d ∧
      S 0 0=((a^2:ℝ):ℂ) ∧ S 1 1=((b^2+d:ℝ):ℂ) ∧
      S 0 1=((a*b:ℝ):ℂ)*phase φ ∧ S 1 0=star (((a*b:ℝ):ℂ)*phase φ) := by
  let α := (S 0 0).re
  let β := (S 1 1).re
  have ha : 0≤α := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hb : 0≤β := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have h00 : S 0 0=(α:ℂ) := real_of_complex_nonneg _ (hdiag 0)
  have h11 : S 1 1=(β:ℂ) := real_of_complex_nonneg _ (hdiag 1)
  have h10 : S 1 0=star (S 0 1) := by rw [←hherm,star_star]
  by_cases hα : α=0
  · have H : ‖S 0 1‖^2≤0 := by simpa [α,β,hα] using hbound
    have hn : ‖S 0 1‖=0 := by nlinarith only [H,norm_nonneg (S 0 1)]
    have hz := norm_eq_zero.mp hn
    refine ⟨0,0,β,0,le_rfl,le_rfl,hb,?_,?_,?_,?_⟩
    · rw [h00,hα];norm_num
    · rw [h11];norm_num
    · rw [hz];norm_num
    · rw [h10,hz];norm_num
  let a := Real.sqrt α
  have hapos : 0<a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hα))
  have hasq : a^2=α := Real.sq_sqrt ha
  let b := ‖S 0 1‖/a
  have hbn : 0≤b := div_nonneg (norm_nonneg _) hapos.le
  have hab : a*b=‖S 0 1‖ := by unfold b;field_simp [ne_of_gt hapos]
  have hbsq : b^2≤β := by
    unfold b
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hapos 2)).2
    rw [hasq,mul_comm]
    exact hbound
  obtain ⟨φ,hφ⟩ := same_phase_exists (-(S 0 1))
  have he : S 0 1=(‖S 0 1‖:ℂ)*phase φ := by
    simp only [norm_neg] at hφ
    linear_combination -hφ
  refine ⟨a,b,β-b^2,φ,hapos.le,hbn,sub_nonneg.mpr hbsq,?_,?_,?_,?_⟩
  · rw [h00,hasq]
  · rw [h11,show b^2+(β-b^2)=β by ring]
  · rw [hab];exact he
  · rw [hab,←he,h10]

end Astra2.BenzenoidSeparated
end

section

/- Actual component BenzenoidSharedAwayOtherCoreV2 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

def rightA (a b : ℤ) (k : Fin 3) : ℤ := (sharedRight a b k).1
def rightB (a b : ℤ) (k : Fin 3) : ℤ := (sharedRight a b k).2.1

lemma sharedRight_coords (a b : ℤ) (k : Fin 3) :
    sharedRight a b k=(rightA a b k,rightB a b k,false) := by
  fin_cases k <;> rfl

/-- The modified degree-two center of the outer star lies away from
the other complete triangular core and all of its three terminals. -/
theorem shared_left_center_away (a b : ℤ) (k : Fin 3) :
    sharedLeft a b k≠sharedRight a b k ∧
    ∀ j,sharedLeft a b k≠terminal (rightA a b k) (rightB a b k) false j := by
  constructor
  · fin_cases k <;> simp [sharedLeft,sharedRight]
  · intro j
    fin_cases k <;> fin_cases j <;>
      simp [sharedLeft,sharedRight,rightA,rightB,terminal,Prod.mk.injEq] <;> omega

/-- All the three left terminal vertices, in particular the two
modified ports on the shared cell, lie outside the right core spokes. -/
theorem shared_left_terminal_away (a b : ℤ) (k i : Fin 3) :
    terminal (leftA a b k) (leftB a b k) true i≠sharedRight a b k ∧
    ∀ j,terminal (leftA a b k) (leftB a b k) true i≠
      terminal (rightA a b k) (rightB a b k) false j := by
  constructor
  · fin_cases k <;> fin_cases i <;>
      simp [leftA,leftB,sharedLeft,sharedRight,terminal,Prod.mk.injEq] <;> omega
  · intro j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [leftA,leftB,rightA,rightB,sharedLeft,sharedRight,terminal,Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Actual component BenzenoidSharedSectorBodyEquivV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Each actual sector, reinstating its left center, is precisely its
internal vertices, the two distinct terminal vertices, and the center.
This is the whole physical cell body, not an auxiliary graph. -/
noncomputable def sectorBodyVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ((sectorInterior p i ⊕ Fin 2) ⊕ Unit) → verts (p.part i)
  | .inl u=>⟨(localSectorVertex p i u).val,
      (Finset.mem_erase.mp (localSectorVertex p i u).property).2⟩
  | .inr _=>⟨(a,b,s),actual_center_in_sector p i⟩

lemma sectorBodyVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (sectorBodyVertex p i) := by
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have he := congrArg (fun z : verts (p.part i)=>z.val) h
      exact congrArg Sum.inl ((localSectorVertex_bijective p i).1 (Subtype.ext he))
    · exact False.elim ((Finset.mem_erase.mp (localSectorVertex p i j).property).1
        (congrArg Subtype.val h))
    · exact False.elim ((Finset.mem_erase.mp (localSectorVertex p i k).property).1
        ((congrArg Subtype.val h).symm))
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨.inr (),Subtype.ext h.symm⟩
    · obtain ⟨j,hj⟩ := (localSectorVertex_bijective p i).2
          ⟨v.val,Finset.mem_erase.mpr ⟨h,v.property⟩⟩
      have he := congrArg (fun z : sectorWithoutCenter p i=>z.val) hj
      exact ⟨.inl j,Subtype.ext he⟩

noncomputable def sectorBodyEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ((sectorInterior p i ⊕ Fin 2) ⊕ Unit) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (sectorBodyVertex_bijective p i)

lemma sectorBodyEquiv_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (z : sectorInterior p i) :
    (sectorBodyEquiv p i (.inl (.inl z))).val=z.val := rfl
lemma sectorBodyEquiv_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    (sectorBodyEquiv p i (.inl (.inr j))).val=terminal a b s (sectorEnds i j) := rfl
lemma sectorBodyEquiv_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : Unit) :
    (sectorBodyEquiv p i (.inr u)).val=(a,b,s) := rfl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedSpokeLoadV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

/-- Modify only the two genuine spokes of one degree-two vertex in a
physical one-interior body. The body center and its own terminals are
elsewhere, so their weights and load remain unit. -/
noncomputable def centerSpokeWeight (c u v : Vertex) (a b t : ℝ) (x y : Vertex) : ℝ :=
  portWeight c u (a/t) x y*portWeight c v (b/t) x y

noncomputable def centerSpokePhase (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ) :
    Vertex → Vertex → ℝ :=
  portPhase c v φ (portPhase c u 0 θ)

lemma centerSpokeWeight_symm (c u v : Vertex) (a b t : ℝ) (x y : Vertex) :
    centerSpokeWeight c u v a b t y x=centerSpokeWeight c u v a b t x y := by
  unfold centerSpokeWeight
  rw [portWeight_symm c u (a/t) x y,portWeight_symm c v (b/t) x y]

lemma centerSpokeWeight_nonneg (c u v : Vertex) (a b t : ℝ)
    (ha : 0≤a) (hb : 0≤b) (ht : 0<t) (x y : Vertex) :
    0≤centerSpokeWeight c u v a b t x y :=
  mul_nonneg (portWeight_nonneg _ _ _ (div_nonneg ha ht.le) _ _)
    (portWeight_nonneg _ _ _ (div_nonneg hb ht.le) _ _)

lemma centerSpokePhase_antisymm (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hcu : c≠u) (hcv : c≠v) (hθ : ∀ x y,θ y x= -θ x y) :
    ∀ x y,centerSpokePhase c u v φ θ y x= -centerSpokePhase c u v φ θ x y :=
  portPhase_antisymm c v hcv φ _ (portPhase_antisymm c u hcu 0 θ hθ)

lemma centerSpoke_unloaded (c u v : Vertex) (a b t d : ℝ) (z : Vertex)
    (hz : z≠c) (hu : z≠u) (hv : z≠v) :
    unloadedAt (centerSpokeWeight c u v a b t) (portLoadR u v 0 d) z := by
  refine ⟨by simp [portLoadR,hu,hv],?_⟩
  intro w
  constructor <;> simp [centerSpokeWeight,portWeight,hz,hu,hv]

lemma centerSpoke_weight_away (c u v : Vertex) (a b t : ℝ) (x y : Vertex)
    (hx : x≠c) (hy : y≠c) : centerSpokeWeight c u v a b t x y=1 := by
  simp [centerSpokeWeight,portWeight,hx,hy]

lemma centerSpoke_phase_away (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (x y : Vertex) (hx : x≠c) (hy : y≠c) : centerSpokePhase c u v φ θ x y=θ x y := by
  simp [centerSpokePhase,portPhase,hx,hy]

lemma centerSpoke_weight_u (c u v : Vertex) (a b t : ℝ)
    (hc : c≠u) (hv : c≠v) (huv : u≠v) : centerSpokeWeight c u v a b t c u=a/t := by
  simp [centerSpokeWeight,portWeight,hc,hv,huv]

lemma centerSpoke_weight_v (c u v : Vertex) (a b t : ℝ)
    (hc : c≠u) (hv : c≠v) (huv : u≠v) : centerSpokeWeight c u v a b t c v=b/t := by
  simp [centerSpokeWeight,portWeight,hc,hv,huv.symm]

lemma centerSpoke_phase_u (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hc : c≠u) (hv : c≠v) (huv : u≠v) : centerSpokePhase c u v φ θ c u=0 := by
  simp [centerSpokePhase,portPhase,hc,hv,huv]

lemma centerSpoke_phase_v (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    : centerSpokePhase c u v φ θ c v=φ := by
  simp [centerSpokePhase,portPhase]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Actual component BenzenoidTwoSpokeBlockV2 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Two physical same-colour terminals with a shared opposite-colour
degree-two center. Sign conventions are those of I+i t A, with
phase measured from the center to terminal 1. -/
noncomputable def spokeCol (a b φ : ℝ) : Matrix (Fin 2) Unit ℂ :=
  fun i _=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase (-φ)

noncomputable def spokeRow (a b φ : ℝ) : Matrix Unit (Fin 2) ℂ :=
  fun _ i=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase φ

noncomputable def spokePortD (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1:ℂ),(1+d:ℂ)]

noncomputable def spokeCorrection (a b d φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((a^2:ℝ):ℂ),((a*b:ℝ):ℂ)*phase φ;
    star (((a*b:ℝ):ℂ)*phase φ),((b^2+d:ℝ):ℂ)]

lemma spokePortD_sub_product (a b d φ : ℝ) :
    spokePortD d-spokeCol a b φ*spokeRow a b φ=1+spokeCorrection a b d φ := by
  have hp : phase (-φ)*phase φ=1 := by
    rw [phase,phase,←Complex.exp_add]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spokePortD,spokeCol,spokeRow,spokeCorrection,Matrix.diagonal_apply,
      Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply,phase_star,star_mul,
      Complex.star_def,Complex.conj_ofReal,←Complex.star_def]
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    calc
      _=1+(d:ℂ)-Complex.I^2*(b:ℂ)^2*(phase (-φ)*phase φ) := by ring
      _=_ := by rw [hp,Complex.I_sq];ring

/-- Exact elimination of the genuine center and arbitrary finite
interior. No change of the original terminal-to-interior couplings. -/
theorem two_spoke_body_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    [Invertible D] (a b d φ : ℝ) :
    (Matrix.fromBlocks (Matrix.fromBlocks D B C (spokePortD d))
      (Matrix.fromRows (0:Matrix ι Unit ℂ) (spokeCol a b φ))
      (Matrix.fromCols (0:Matrix Unit ι ℂ) (spokeRow a b φ))
      (1:Matrix Unit Unit ℂ)).det =
      D.det*(1+(-C*D⁻¹*B)+spokeCorrection a b d φ).det := by
  rw [Matrix.det_fromBlocks_one₂₂]
  have he :
      Matrix.fromBlocks D B C (spokePortD d)-
        Matrix.fromRows (0:Matrix ι Unit ℂ) (spokeCol a b φ)*
        Matrix.fromCols (0:Matrix Unit ι ℂ) (spokeRow a b φ)=
      Matrix.fromBlocks D B C (spokePortD d-spokeCol a b φ*spokeRow a b φ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,
        Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,mul_zero,sub_zero]
  rw [he,spokePortD_sub_product,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  congr 1
  apply congrArg Matrix.det
  simp only [Matrix.neg_mul,sub_eq_add_neg]
  abel

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSameColorStarDetV1 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Two original center spokes, after eliminating their center of
diagonal one, give this Hermitian rank-one load on two same-colour
terminals, in addition to the two unit terminal diagonals. -/
noncomputable def sameColorStar (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1+x:ℝ):ℂ),(x:ℂ)*phase φ;(x:ℂ)*phase (-φ),((1+x:ℝ):ℂ)]

lemma sameColorStar_diag (x φ : ℝ) (i : Fin 2) : sameColorStar x φ i i=((1+x:ℝ):ℂ) := by
  fin_cases i <;> rfl

lemma sameColorStar_herm (x φ : ℝ) : star (sameColorStar x φ 1 0)=sameColorStar x φ 0 1 := by
  change star ((x:ℂ)*phase (-φ))=(x:ℂ)*phase φ
  simp [star_mul,phase_star,neg_neg,Complex.star_def,mul_comm]

theorem sameColorStar_plus_det (x φ : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ i,0≤S i i) (hs : star (S 1 0)=S 0 1) :
    (sameColorStar x φ+S).det =
      (((1+x+(S 0 0).re)*(1+x+(S 1 1).re)-‖S 0 1+(x:ℂ)*phase φ‖^2:ℝ):ℂ) := by
  have H10 : (sameColorStar x φ+S) 1 0=star ((sameColorStar x φ+S) 0 1) := by
    have H : star ((sameColorStar x φ+S) 1 0)=(sameColorStar x φ+S) 0 1 := by
      simp only [Matrix.add_apply,star_add,sameColorStar_herm,hs]
    rw [←H,star_star]
  rw [Matrix.det_fin_two,H10,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h00 : (sameColorStar x φ+S) 0 0=(((1+x+(S 0 0).re:ℝ)):ℂ) := by
    rw [Matrix.add_apply,sameColorStar_diag]
    nth_rw 1 [real_of_complex_nonneg _ (hd 0)]
    push_cast
    ring
  have h11 : (sameColorStar x φ+S) 1 1=(((1+x+(S 1 1).re:ℝ)):ℂ) := by
    rw [Matrix.add_apply,sameColorStar_diag]
    nth_rw 1 [real_of_complex_nonneg _ (hd 1)]
    push_cast
    ring
  have h01 : (sameColorStar x φ+S) 0 1=S 0 1+(x:ℂ)*phase φ := by
    change (x:ℂ)*phase φ+S 0 1=S 0 1+(x:ℂ)*phase φ
    ring
  rw [h00,h11,h01]
  push_cast
  ring

/-- Actual whole determinant optimality with the center spokes' relative
phase varied forces the isolated background two-port correction at zero
to be negative real. Positivity is the original bipartite determinant
positivity; no independent false cofactor modulus monotonicity assumed. -/
theorem sameColorStar_phase_max_forces_sign (D : ℂ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ i,0≤S i i) (hs : star (S 1 0)=S 0 1)
    (x : ℝ) (hx : 0<x)
    (hpos : ∀ φ,0≤D*(sameColorStar x φ+S).det)
    (hmax : ∀ φ,‖D*(sameColorStar x φ+S).det‖≤‖D*(sameColorStar x 0+S).det‖) :
    S 0 1=-(‖S 0 1‖:ℂ) := by
  have hDre : 0<D.re := (RCLike.pos_iff.mp hD).1
  apply same_color_phase_min_forces_negative_real _ x hx
  intro φ
  have H := hmax φ
  rw [complex_norm_eq_re_of_nonneg _ (hpos φ),complex_norm_eq_re_of_nonneg _ (hpos 0),
    sameColorStar_plus_det x φ S hd hs,sameColorStar_plus_det x 0 S hd hs] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at H
  have H' := le_of_mul_le_mul_left H hDre
  linarith only [H']

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSharedPositivePortAlignV1 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedSamePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,(‖T 0 1‖:ℂ);(‖T 0 1‖:ℂ),T 1 1]

/-- Rotate a PSD outside two-port correction to positive real cross
coupling. Rotating the remaining sector back preserves its *entire*
scalar data, and preserves the exact two-terminal determinant. -/
theorem align_same_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedSamePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedSamePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists (-(T 0 1))
  have hz : T 0 1=(‖T 0 1‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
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
  have hTalign : alignedSamePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedSamePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(‖T 0 1‖:ℂ)*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(‖T 0 1‖:ℂ) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((‖T 0 1‖:ℂ)*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(‖T 0 1‖:ℂ)*(q*star q) := by
            rw [star_mul]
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
    have heq : Qᴴ*(1+S+alignedSamePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedSamePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedSamePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedSamePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSharedOutsideSchurV1 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Astra2.BenzenoidOneInterior.Geometry.FluxHex Matrix
open scoped Matrix ComplexOrder BigOperators

lemma terminalBlockLift_psd (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) : (terminalBlockLift i S).PosSemidef := by
  let F : Matrix (Fin 2) (Fin 3) ℂ := fun j k=>if k=sectorEnds i j then 1 else 0
  have he : terminalBlockLift i S=Fᴴ*S*F := by
    ext j k
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [F,terminalBlockLift,sectorEnds]
  rw [he]
  exact hS.conjTranspose_mul_mul_same F

/-- The three-terminal glued core exceeds its identity in PSD order,
for arbitrary phases in the individual genuine Schur sectors. -/
theorem gluedCore_minus_one_psd (x : ℝ) (hx : 0≤x)
    (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,(S i).PosSemidef) :
    (gluedCore x S-1).PosSemidef := by
  let J : Matrix (Fin 1) (Fin 3) ℂ := fun _ _=>1
  let X : Matrix (Fin 3) (Fin 3) ℂ := fun _ _=>(x:ℂ)
  have hX : X.PosSemidef := by
    have H : (Matrix.diagonal (fun _ : Fin 1=>(x:ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun _=>show 0≤(x:ℂ) by exact_mod_cast hx)
    have he : X=Jᴴ*Matrix.diagonal (fun _ : Fin 1=>(x:ℂ))*J := by
      ext i j
      simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
      simp [J,X]
    rw [he]
    exact H.conjTranspose_mul_mul_same J
  have he : gluedCore x S-1=X+((terminalBlockLift 0 (S 0)+terminalBlockLift 1 (S 1))+terminalBlockLift 2 (S 2)) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply]
    simp [gluedCore,X,Fin.sum_univ_three]
    ring
  rw [he]
  exact hX.add (((terminalBlockLift_psd 0 _ (hS 0)).add (terminalBlockLift_psd 1 _ (hS 1))).add
    (terminalBlockLift_psd 2 _ (hS 2)))

def corePortIndex (i : Fin 3) : Fin 2 ⊕ Fin 1 → Fin 3 :=
  fun j=>match j with | .inl k=>sectorEnds i k | .inr _=>i

lemma corePortIndex_bijective (i : Fin 3) : Function.Bijective (corePortIndex i) := by
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl (sectorEnds_injective i h)
    · exact False.elim (sectorEnds_ne i j h.symm)
    · exact False.elim (sectorEnds_ne i k h)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro j
    by_cases h : j=i
    · exact ⟨.inr 0,h.symm⟩
    · obtain ⟨k,hk⟩ := sectorEnds_cover i j (Ne.symm h)
      exact ⟨.inl k,hk⟩

noncomputable def corePortEquiv (i : Fin 3) : (Fin 2 ⊕ Fin 1) ≃ Fin 3 :=
  Equiv.ofBijective _ (corePortIndex_bijective i)

def outsideA (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  O.submatrix (sectorEnds i) (sectorEnds i)
def outsideB (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 1) ℂ :=
  O.submatrix (sectorEnds i) (fun _=>i)
def outsideD (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 1) (Fin 1) ℂ :=
  O.submatrix (fun _=>i) (fun _=>i)

noncomputable def outsideT (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  outsideA O i-1-outsideB O i*(outsideD O i)⁻¹*(outsideB O i)ᴴ

/-- Eliminate the third terminal of the original outside core. If its
shifted identity part is PSD, the resulting two-port increment is PSD. -/
theorem outsideT_psd (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3)
    (hO : O.IsHermitian) (hK : (O-1).PosSemidef) : (outsideT O i).PosSemidef := by
  classical
  have hd : 0<O i i := by
    have h := hK.diag_nonneg (i:=i)
    change 0≤(O-1) i i at h
    simp only [Matrix.sub_apply,Matrix.one_apply,if_pos rfl] at h
    exact zero_lt_one.trans_le (sub_nonneg.mp h)
  let A := outsideA O i
  let B := outsideB O i
  let D := outsideD O i
  have Ddiag : D=Matrix.diagonal (fun _ : Fin 1=>O i i) := by ext j k;fin_cases j <;> fin_cases k <;> rfl
  have hDp : D.PosDef := by rw [Ddiag,Matrix.posDef_diagonal_iff];intro j;exact hd
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp hDp.isUnit)
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun k=>if k=i then 1 else 0)
  have hE : E.PosSemidef := Matrix.PosSemidef.diagonal (fun k=>by by_cases h : k=i <;> simp [h])
  have H := (hK.add hE).submatrix (corePortEquiv i)
  have he : (O-1+E).submatrix (corePortEquiv i) (corePortEquiv i)=Matrix.fromBlocks (A-1) B Bᴴ D := by
    ext j k
    rcases j with j|j <;> rcases k with k|k
    · simp [corePortEquiv,corePortIndex,A,outsideA,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,(sectorEnds_injective i).eq_iff,(sectorEnds_ne i j).symm]
      rw [Matrix.diagonal_apply]
      by_cases h : sectorEnds i j=sectorEnds i k <;> simp [h,(sectorEnds_ne i j).symm,(sectorEnds_ne i k).symm]
    · simp [corePortEquiv,corePortIndex,B,outsideB,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,(sectorEnds_ne i j).symm]
    · simp [corePortEquiv,corePortIndex,B,outsideB,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,sectorEnds_ne i k,hO.apply]
    · simp [corePortEquiv,corePortIndex,D,outsideD,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply]
  rw [he] at H
  exact (Matrix.PosDef.fromBlocks₂₂ (A-1) B hDp).mp H

/-- Exact outside factor for an arbitrary two-port sector correction at
the genuine two remaining terminal indices of the three-terminal core. -/
theorem outsideT_factor (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3)
    (hO : O.IsHermitian) (hd : 0<O i i) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+terminalBlockLift i S).det=O i i*(1+S+outsideT O i).det := by
  classical
  let A := outsideA O i
  let B := outsideB O i
  let D := outsideD O i
  have hdetD : D.det=O i i := by rw [Matrix.det_fin_one];rfl
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (by rw [hdetD];exact ne_of_gt hd))
  have ee : ∀ k,(corePortEquiv i) k=corePortIndex i k := fun k=>rfl
  have he : (O+terminalBlockLift i S).submatrix (corePortEquiv i) (corePortEquiv i)=Matrix.fromBlocks (A+S) B Bᴴ D := by
    ext j k
    rcases j with j|j <;> rcases k with k|k
    · change O (sectorEnds i j) (sectorEnds i k)+terminalBlockLift i S (sectorEnds i j) (sectorEnds i k)=
          O (sectorEnds i j) (sectorEnds i k)+S j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [terminalBlockLift,sectorEnds]
    · change O (sectorEnds i j) i+terminalBlockLift i S (sectorEnds i j) i=O (sectorEnds i j) i
      fin_cases i <;> fin_cases j <;> simp [terminalBlockLift,sectorEnds]
    · change O i (sectorEnds i k)+terminalBlockLift i S i (sectorEnds i k)=star (O (sectorEnds i k) i)
      rw [hO.apply i (sectorEnds i k)]
      fin_cases i <;> fin_cases k <;> simp [terminalBlockLift,sectorEnds]
    · change O i i+terminalBlockLift i S i i=O i i
      fin_cases i <;> simp [terminalBlockLift]
  rw [←Matrix.det_submatrix_equiv_self (corePortEquiv i),he,Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,hdetD]
  congr 1
  apply congrArg Matrix.det
  change A+S-B*D⁻¹*Bᴴ=1+S+(A-1-B*D⁻¹*Bᴴ)
  abel

end Astra2.BenzenoidSeparated
end

section

/- Actual component BenzenoidSharedSectorSpokePhysicalV6 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- All internal/port/center blocks of one real loaded body. The two
modified physical center spokes are those of the original shared-cell
core, and no other edge is changed. -/
theorem loaded_sector_spoke_matrix {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (centerSpokeWeight c u v α β t) (portLoadR u v 0 d)
      (fun z=>(sectorBodyEquiv p i z).val) t)=
      Matrix.fromBlocks (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) (spokePortD d))
      (Matrix.fromRows (0:Matrix (sectorInterior p i) Unit ℂ) (spokeCol α β φ))
      (Matrix.fromCols (0:Matrix Unit (sectorInterior p i) ℂ) (spokeRow α β φ))
      (1:Matrix Unit Unit ℂ) := by
  classical
  dsimp only
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  have hcU : c≠u := (terminal_ne_center a b s _).symm
  have hcV : c≠v := (terminal_ne_center a b s _).symm
  have huV : u≠v := fun h=>by
    have e := (terminal_injective a b s h)
    exact (by decide : (0:Fin 2)≠1) (sectorEnds_injective i e)
  have hU (z : sectorInterior p i) : z.val≠u := ((sectorInterior_mem_iff p i _).mp z.property).2.2 _
  have hV (z : sectorInterior p i) : z.val≠v := ((sectorInterior_mem_iff p i _).mp z.property).2.2 _
  have hC (z : sectorInterior p i) : z.val≠c := ((sectorInterior_mem_iff p i _).mp z.property).2.1
  have heU : IsEdge (p.part i) c u :=
    (actual_sector_center_neigh p i _).mpr ⟨_,sectorEnds_ne i _,rfl⟩
  have heV : IsEdge (p.part i) c v :=
    (actual_sector_center_neigh p i _).mpr ⟨_,sectorEnds_ne i _,rfl⟩
  have hno (z : sectorInterior p i) : ¬IsEdge (p.part i) c z.val := by
    intro h
    obtain ⟨j,_,hj⟩ := (actual_sector_center_neigh p i _).mp h
    exact ((sectorInterior_mem_iff p i _).mp z.property).2.2 j hj
  have hnoRev (z : sectorInterior p i) : ¬IsEdge (p.part i) z.val c := fun h=>hno z (physical_edge_symm h)
  have hθ' := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
  have hsqrt : (Real.sqrt (1+d))^2=1+d := Real.sq_sqrt (by positivity)
  have htα : t*(α/t)=α := by field_simp [ne_of_gt ht]
  have htβ : t*(β/t)=β := by field_simp [ne_of_gt ht]
  have hC' (z : sectorInterior p i) : z.val≠(a,b,s) := hC z
  have hW (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      centerSpokeWeight (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) α β t x y=1 :=
    centerSpoke_weight_away c u v α β t x y hx hy
  have hP (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      phaseZ (centerSpokePhase (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) φ θ) x y=phaseZ θ x y := by
    unfold phaseZ
    rw [centerSpoke_phase_away c u v φ θ x y hx hy]
  rw [loadedShift_as_weighted]
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y
  · have H := congrFun (congrFun (physicalShift_weighted (p.part i) θ
        (Subtype.val : sectorInterior p i → Vertex) t) x) y
    by_cases h : x=y <;> simpa [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,
      sectorD,c,u,v,portLoadR,hU,hV,hC,hC',hW,hP,h] using H.symm
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center]
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hnoRev]
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center]
  · have hno' : ∀ j k : Fin 2,¬IsEdge (p.part i)
          (terminal a b s (sectorEnds i j)) (terminal a b s (sectorEnds i k)) := by
      intro j k h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    fin_cases x <;> fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,portLoadR,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,spokePortD,Matrix.diagonal_apply,u,v,huV,huV.symm,hno',hsqrt]
  · have hrevU := physical_edge_symm heU
    have hrevV := physical_edge_symm heV
    fin_cases x <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,spokeCol,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,hrevU,hrevV]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hno]
  · fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,spokeRow,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,heU,heV]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_center,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,portLoadR,c,u,v,hcU,hcV,Matrix.one_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedAbstractGlueV4 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

lemma terminalBlockLift_zero (i : Fin 3) : terminalBlockLift i 0=0 := by
  ext j k
  simp [terminalBlockLift]

lemma gluedCore_update (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    gluedCore x (Function.update S i T)=
      gluedCore x (Function.update S i 0)+terminalBlockLift i T := by
  ext j k
  fin_cases i <;>
    simp [gluedCore,Matrix.add_apply,Fin.sum_univ_three,Function.update,terminalBlockLift_zero] <;> ring

/-- Replace a genuine one-interior body by its zero-phase determinant
and an admissibly phase-rotated zero-phase sector correction. The other
two bodies' scalar certificates remain unchanged. The final comparison
uses the ordinary three-sector invariant theorem. -/
theorem shared_core_compare (x : ℝ) (hx : 0≤x)
    (i : Fin 3) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hV : ∀ j,(dataOf (d j) (S j)).Valid x)
    (hV' : ∀ j,(dataOf (d' j) (S' j)).Valid x)
    (hd : ∀ j,0≤d j)
    (hsgn : ∀ j,S' j 0 1≤0)
    (hle : ∀ j,j≠i→(dataOf (d j) (S j)).InvariantsLE (dataOf (d' j) (S' j)))
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      d i*(1+S i+T).det.re≤d' i*(1+S' i+alignedSamePort T).det.re) :
    (∏ j,d j)*(gluedCore x S).det.re≤
      (∏ j,d' j)*(gluedCore x S').det.re := by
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
  refine hfirst.trans (glued_core_comparison x ds d' Ss S' hx ?_ hS' ?_ hV' hsgn ?_)
  · intro j
    by_cases h : j=i
    · subst j;simpa [Ss] using hR
    · simpa [Ss,Function.update,h] using hS j
  · intro j
    by_cases h : j=i
    · subst j;simpa [ds,Ss,hdataR] using hV' i
    · simpa [ds,Ss,Function.update,h] using hV j
  · intro j
    by_cases h : j=i
    · subst j
      have hh : (dataOf (d' i) (S' i)).InvariantsLE (dataOf (d' i) (S' i)) := ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
      simpa [ds,Ss,hdataR] using hh
    · simpa [ds,Ss,Function.update,h] using hle j h

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidAdjacentSharedCardV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- Adjacent physical vertices share exactly the two cells incident
to their common edge, in each of the six lattice orientations. -/
theorem lace_shared_card_two {u v : Vertex} (h : lace u v) :
    (cellsOf u∩cellsOf v).card=2 := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,false)∩cellsOf (a,b,true)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a,b+1,true)={(a,b+1),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a+1,b,true)={(a+1,b),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,true)∩cellsOf (a,b,false)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a,b-1,false)={(a,b),(a+1,b)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a-1,b,false)={(a,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma core_terminal_lace (a b : ℤ) (s : Bool) (k : Fin 3) : lace (a,b,s) (terminal a b s k) := by
  cases s <;> fin_cases k <;> simp [terminal,lace_up,lace_down]

/-- No two full elementary triangles in this class have intersecting
physical center-and-terminal stars. For a common terminal, its two
two-cell intersections must cover all three incident cells; it would
itself be a full elementary triangle adjacent to the first center. -/
theorem edgeDisjoint_protected_stars (H : Finset Cell) (hp : edgeDisjointCores H)
    (a b c d : ℤ) (s t : Bool)
    (ha : cellsOf (a,b,s)⊆H) (hb : cellsOf (c,d,t)⊆H)
    (hn : (a,b,s)≠(c,d,t)) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧
        ∀ j,terminal a b s i≠terminal c d t j := by
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    have hc' := hp _ _ ha hb hn
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro e
    exact hno (e ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro e
    have H := core_terminal_lace c d t j
    rw [←e] at H
    have hcard := lace_shared_card_two H
    have hcard' := hp _ _ hb ha hn.symm
    omega
  refine ⟨⟨hn,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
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
      (hp _ _ ha hb hn) (cells_card w)
  have hbound := hp (a,b,s) w ha hw hla.1
  change A.card≤1 at hbound
  omega

/-- Each cut sector loses the selected center while retaining all its
own full centers. Thus the original center and all three terminals are
safe for any physical spoke load in this sector. -/
theorem edgeDisjoint_partition_stars_away (H : Finset Cell)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H) (i : Fin 3) :
    awayFromCores (p.part i) (a,b,s) ∧
      ∀ j,awayFromCores (p.part i) (terminal a b s j) := by
  classical
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hn (c d : ℤ) (t : Bool) (h : cellsOf (c,d,t)⊆p.part i) :
      (a,b,s)≠(c,d,t) := by
    intro e
    obtain ⟨j,hji⟩ := exists_ne i
    have hmem : coreCells a b s j∈cellsOf (a,b,s) := by
      rw [←coreCells_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [e] at hmem
    exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (h hmem)
  exact ⟨fun c d t h=>(edgeDisjoint_protected_stars H hp a b c d s t htri
    (h.trans hsub) (hn c d t h)).1,
    fun j c d t h=>(edgeDisjoint_protected_stars H hp a b c d s t htri
      (h.trans hsub) (hn c d t h)).2 j⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Only the selected complete original cell triangle has no shared
dual edge with any other complete triangle. The other physical cores
may be arbitrarily adjacent among themselves. -/
def selectedEdgeDisjoint (H : Finset Cell) (u : Vertex) : Prop :=
  ∀ v : Vertex, cellsOf v⊆H → u≠v → (cellsOf u∩cellsOf v).card≤1

lemma selectedEdgeDisjoint_restrict {S H : Finset Cell} {u : Vertex}
    (hsub : S⊆H) (hp : selectedEdgeDisjoint H u) : selectedEdgeDisjoint S u :=
  fun v hv hne=>hp v (hv.trans hsub) hne

/-- A selected full elementary triangle isolated from every other full triangle along its edges has a disjoint
physical center-and-terminal stars. For a common terminal, its two
two-cell intersections must cover all three incident cells; it would
itself be a full elementary triangle adjacent to the first center. -/
theorem selected_protected_stars (H : Finset Cell)
    (a b c d : ℤ) (s t : Bool) (hp : selectedEdgeDisjoint H (a,b,s))
    (ha : cellsOf (a,b,s)⊆H) (hb : cellsOf (c,d,t)⊆H)
    (hn : (a,b,s)≠(c,d,t)) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧
        ∀ j,terminal a b s i≠terminal c d t j := by
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    have hc' := hp _ hb hn
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro e
    exact hno (e ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro e
    have H := core_terminal_lace c d t j
    rw [←e] at H
    have hcard := lace_shared_card_two H
    have hcard' := hp _ hb hn
    rw [Finset.inter_comm] at hcard'
    omega
  refine ⟨⟨hn,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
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
      (hp _ hb hn) (cells_card w)
  have hbound := hp w hw hla.1
  change A.card≤1 at hbound
  omega

/-- Each cut sector loses the selected center while retaining all its
own full centers. Thus the original center and all three terminals are
safe for any physical spoke load in this sector. -/
theorem selected_partition_stars_away (H : Finset Cell)
    (a b : ℤ) (s : Bool) (hp : selectedEdgeDisjoint H (a,b,s)) (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H) (i : Fin 3) :
    awayFromCores (p.part i) (a,b,s) ∧
      ∀ j,awayFromCores (p.part i) (terminal a b s j) := by
  classical
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hn (c d : ℤ) (t : Bool) (h : cellsOf (c,d,t)⊆p.part i) :
      (a,b,s)≠(c,d,t) := by
    intro e
    obtain ⟨j,hji⟩ := exists_ne i
    have hmem : coreCells a b s j∈cellsOf (a,b,s) := by
      rw [←coreCells_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [e] at hmem
    exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (h hmem)
  exact ⟨fun c d t h=>(selected_protected_stars H a b c d s t hp htri
    (h.trans hsub) (hn c d t h)).1,
    fun j c d t h=>(selected_protected_stars H a b c d s t hp htri
      (h.trans hsub) (hn c d t h)).2 j⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

lemma selected_core_no_other_full_edge (H : Finset Cell) {u w : Vertex}
    (hp : selectedEdgeDisjoint H u) (hw : cellsOf w⊆H) (hne : u≠w)
    {x y : Cell} (hxy : x≠y)
    (hxu : x∈cellsOf u) (hyu : y∈cellsOf u)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w) : False := by
  have hc : ({x,y} : Finset Cell)⊆cellsOf u∩cellsOf w := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hxu,hyu,hxw,hyw]
  have hcard : ({x,y} : Finset Cell).card=2 := Finset.card_pair hxy
  have hle := Finset.card_le_card hc
  have hb := hp w hw hne
  omega

/-- In every genuine original dual simple cycle, the three physical
sides of a selected edge-isolated complete triangle have exactly the
same F₂ flag. Only the selected triangle is isolated; other complete
triangles can share arbitrarily many edges. This is the finite
triangle-fill support theorem applied to its three actual adjacent
opposite elementary triangles. -/
theorem selected_core_cycle_side_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (hiso : selectedEdgeDisjoint H (a,b,s))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support→w∈H) :
    flag p (coreCells a b s 0) (coreCells a b s 1)=
      flag p (coreCells a b s 0) (coreCells a b s 2) ∧
    flag p (coreCells a b s 0) (coreCells a b s 1)=
      flag p (coreCells a b s 1) (coreCells a b s 2) := by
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
  cases s
  · have hu0 : ¬cellsOf (a,b,true)⊆H := by
      intro he
      exact selected_core_no_other_full_edge H hiso he (by simp)
        (x:=(a+1,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have hu1 : ¬cellsOf (a+1,b,true)⊆H := by
      intro he
      exact selected_core_no_other_full_edge H hiso he (by simp)
        (x:=(a+1,b)) (y:=(a+1,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have hu2 : ¬cellsOf (a,b+1,true)⊆H := by
      intro he
      exact selected_core_no_other_full_edge H hiso he (by simp)
        (x:=(a,b+1)) (y:=(a+1,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have ed : d a b=D a b := by rw [←eD,Uout _ _ hu0,zero_add]
    have ev : v (a+1) b=D a b := by rw [←eV,Uout _ _ hu1,zero_add];simp
    have eh : h a (b+1)=D a b := by rw [←eH,Uout _ _ hu2,zero_add];simp
    change d a b = v (a+1) b ∧ d a b = h a (b+1)
    exact ⟨ed.trans ev.symm,ed.trans eh.symm⟩
  · have hd0 : ¬cellsOf (a,b,false)⊆H := by
      intro he
      exact selected_core_no_other_full_edge H hiso he (by simp)
        (x:=(a+1,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have hd1 : ¬cellsOf (a,b-1,false)⊆H := by
      intro he
      exact selected_core_no_other_full_edge H hiso he (by simp)
        (x:=(a,b)) (y:=(a+1,b)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have hd2 : ¬cellsOf (a-1,b,false)⊆H := by
      intro he
      exact selected_core_no_other_full_edge H hiso he (by simp)
        (x:=(a,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have ed : d a b=U a b := by rw [←eD,Dout _ _ hd0,add_zero]
    have eh : h a b=U a b := by rw [←eH,Dout _ _ hd1,add_zero]
    have ev : v a b=U a b := by rw [←eV,Dout _ _ hd2,add_zero]
    change d a b=flag p (a+1,b) (a,b) ∧ d a b=flag p (a,b+1) (a,b)
    rw [flag_symm p (a+1,b) (a,b),flag_symm p (a,b+1) (a,b)]
    exact ⟨ed.trans eh.symm,ed.trans ev.symm⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Two selected adjacent complete triangles can share their one
original dual edge, but neither shares an edge with a third full
triangle. Other full triangles may share cells with this pair and
arbitrarily many edges with one another. -/
def locallyIsolatedPair (H : Finset Cell) (u v : Vertex) : Prop :=
  ∀ w : Vertex,cellsOf w⊆H → w≠u → w≠v →
    (cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1

lemma locallyIsolatedPair_no_other_edge (H : Finset Cell) {u v z w : Vertex}
    (hp : locallyIsolatedPair H u v) (hz : z=u∨z=v)
    (hw : cellsOf w⊆H) (hwu : w≠u) (hwv : w≠v)
    {x y : Cell} (hne : x≠y)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w) : False := by
  have hc : ({x,y} : Finset Cell)⊆cellsOf z∩cellsOf w := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hxz,hyz,hxw,hyw]
  have hcard : ({x,y} : Finset Cell).card=2 := Finset.card_pair hne
  have hle := Finset.card_le_card hc
  obtain ⟨h1,h2⟩ := hp w hw hwu hwv
  rcases hz with rfl|rfl <;> omega

/-- The selected pair's original dual cycle flags. Root order:
tips 0,1 and common cells 2,3. There are two equal pairs of exposed
boundary flags, and their sum is the shared dual edge's flag. This
uses only local isolation of the chosen pair in the original finite
F₂ fill, not absence of other interior vertices. -/
theorem selected_pair_cycle_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support→w∈H) :
    flag p (pairRoot a b o 0) (pairRoot a b o 2)=flag p (pairRoot a b o 0) (pairRoot a b o 3) ∧
    flag p (pairRoot a b o 1) (pairRoot a b o 2)=flag p (pairRoot a b o 1) (pairRoot a b o 3) ∧
    flag p (pairRoot a b o 2) (pairRoot a b o 3)=
      flag p (pairRoot a b o 0) (pairRoot a b o 3)+
      flag p (pairRoot a b o 1) (pairRoot a b o 3) := by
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
  fin_cases o
  · change locallyIsolatedPair H (a,b,true) (a,b,false) at hiso
    have hn02 : ¬cellsOf (a,b-1,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : h a b=U a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a,b) (a+1,b)=U a b := by
      exact e02raw
    have hn03 : ¬cellsOf (a-1,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : v a b=U a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a,b) (a,b+1)=U a b := by
      exact e03raw
    have hn12 : ¬cellsOf (a+1,b,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : v (a+1) b=D a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a+1,b+1) (a+1,b)=D a b := by
      rw [flag_symm p (a+1,b+1) (a+1,b)]
      exact e12raw
    have hn13 : ¬cellsOf (a,b+1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : h a (b+1)=D a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a+1,b+1) (a,b+1)=D a b := by
      rw [flag_symm p (a+1,b+1) (a,b+1)]
      exact e13raw
    have e23 : flag p (a+1,b) (a,b+1)=U a b+D a b := by
      exact (eD a b).symm
    change flag p (a,b) (a+1,b)=flag p (a,b) (a,b+1) ∧
      flag p (a+1,b+1) (a+1,b)=flag p (a+1,b+1) (a,b+1) ∧
      flag p (a+1,b) (a,b+1)=flag p (a,b) (a,b+1)+flag p (a+1,b+1) (a,b+1)
    simp only [e02,e03,e12,e13,e23, and_self]
  · change locallyIsolatedPair H (a,b,true) (a,b-1,false) at hiso
    have hn02 : ¬cellsOf (a-1,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : v a b=U a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a,b+1) (a,b)=U a b := by
      rw [flag_symm p (a,b+1) (a,b)]
      exact e02raw
    have hn03 : ¬cellsOf (a,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : d a b=U a b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a,b+1) (a+1,b)=U a b := by
      rw [flag_symm p (a,b+1) (a+1,b)]
      exact e03raw
    have hn12 : ¬cellsOf (a,b-1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : d a (b-1)=D a (b-1) := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a+1,b-1) (a,b)=D a (b-1) := by
      simpa [d] using e12raw
    have hn13 : ¬cellsOf (a+1,b-1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : v (a+1) (b-1)=D a (b-1) := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a+1,b-1) (a+1,b)=D a (b-1) := by
      simpa [v] using e13raw
    have e23 : flag p (a,b) (a+1,b)=U a b+D a (b-1) := by
      exact (eH a b).symm
    change flag p (a,b+1) (a,b)=flag p (a,b+1) (a+1,b) ∧
      flag p (a+1,b-1) (a,b)=flag p (a+1,b-1) (a+1,b) ∧
      flag p (a,b) (a+1,b)=flag p (a,b+1) (a+1,b)+flag p (a+1,b-1) (a+1,b)
    simp only [e02,e03,e12,e13,e23, and_self]
  · change locallyIsolatedPair H (a,b,true) (a-1,b,false) at hiso
    have hn02 : ¬cellsOf (a,b-1,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : h a b=U a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a+1,b) (a,b)=U a b := by
      rw [flag_symm p (a+1,b) (a,b)]
      exact e02raw
    have hn03 : ¬cellsOf (a,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : d a b=U a b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a+1,b) (a,b+1)=U a b := by
      exact e03raw
    have hn12 : ¬cellsOf (a-1,b,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : d (a-1) b=D (a-1) b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a-1,b+1) (a,b)=D (a-1) b := by
      rw [flag_symm p (a-1,b+1) (a,b)]
      simpa [d] using e12raw
    have hn13 : ¬cellsOf (a-1,b+1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : h (a-1) (b+1)=D (a-1) b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a-1,b+1) (a,b+1)=D (a-1) b := by
      simpa [h] using e13raw
    have e23 : flag p (a,b) (a,b+1)=U a b+D (a-1) b := by
      exact (eV a b).symm
    change flag p (a+1,b) (a,b)=flag p (a+1,b) (a,b+1) ∧
      flag p (a-1,b+1) (a,b)=flag p (a-1,b+1) (a,b+1) ∧
      flag p (a,b) (a,b+1)=flag p (a+1,b) (a,b+1)+flag p (a-1,b+1) (a,b+1)
    simp only [e02,e03,e12,e13,e23, and_self]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- Deleting an arbitrary set of edges supported on a collection of
root vertices preserves connectivity if their retained genuine
edges still form a connected star around a specified root. -/
theorem connected_delete_root_edges_of_star {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j)
    (hstar : ∀ i : Fin n,i≠k→(G.deleteEdges E).Adj (r i) (r k)) :
    (G.deleteEdges E).Connected := by
  classical
  let T := G.deleteEdges E
  have reachRoot (i : Fin n) : T.Reachable (r i) (r k) := by
    by_cases h : i=k
    · subst i;exact SimpleGraph.Reachable.rfl
    · exact (hstar i h).reachable
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈E
    · obtain ⟨i,j,rfl,rfl⟩ := hcut x y hc
      exact (reachRoot i).trans (reachRoot j).symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hG.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hG x y
  exact lift p

/-- Once a whole connected region is cut along edges whose endpoints
are specified roots, every remaining component has a root. -/
theorem root_supported_cut_cover {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j) :
    ∀ x : V,∃ i : Fin n,(G.deleteEdges E).Reachable (r i) x := by
  classical
  let F := G.deleteEdges E
  have lift {x y : V} (p : G.Walk x y) :
      (∃ i : Fin n,F.Reachable (r i) x) → (∃ i : Fin n,F.Reachable (r i) y) := by
    induction p with
    | nil => exact id
    | @cons x y z h p ih =>
      rintro ⟨i,hi⟩
      by_cases hc : s(x,y)∈E
      · obtain ⟨j,l,_,rfl⟩ := hcut x y hc
        exact ih ⟨l,SimpleGraph.Reachable.rfl⟩
      · exact ih ⟨i,hi.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : F.Adj x y).reachable⟩
  intro x
  obtain ⟨p⟩ := hG (r k) x
  exact lift p ⟨k,SimpleGraph.Reachable.rfl⟩

/-- All actual edges in a retained root star are bridges. Removing
them separates every distinct root, even if there are many unrelated
cycles away from the original selected cluster. -/
theorem bridge_star_cut_separates {V : Type*} {n : ℕ}
    (T : SimpleGraph V) (r : Fin n→V) (k : Fin n) (hr : Function.Injective r)
    (E : Set (Sym2 V))
    (hstar : ∀ i : Fin n,i≠k→T.Adj (r i) (r k))
    (hbridge : ∀ i : Fin n,i≠k→T.IsBridge s(r i,r k))
    (hcut : ∀ i : Fin n,i≠k→s(r i,r k)∈E) :
    ∀ i j : Fin n,i≠j→¬(T.deleteEdges E).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges E
  have hn (i : Fin n) (hi : i≠k) : ¬F.Reachable (r i) (r k) := by
    intro h
    exact (SimpleGraph.isBridge_iff.mp (hbridge i hi))
      (h.mono (T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i hi))))
  intro i j hij hp
  by_cases hi : i=k
  · subst i;exact hn j hij.symm hp.symm
  · by_cases hj : j=k
    · subst j;exact hn i hi hp
    · have hne : s(r j,r k)≠s(r i,r k) := by
        intro he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨e,_⟩|⟨e,_⟩
        · exact hij.symm (hr e)
        · exact hj (hr e)
      have hd : (T.deleteEdges {s(r i,r k)}).Adj (r j) (r k) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hstar j hj,by simpa using hne⟩
      have hle : F≤T.deleteEdges {s(r i,r k)} :=
        T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i hi))
      exact (SimpleGraph.isBridge_iff.mp (hbridge i hi)) ((hp.mono hle).trans hd.reachable)

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- All four physical roots of the selected pair are occupied. -/
def selectedPairRoot (H : Finset Cell) (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (i : Fin 4) : ↑(H : Set Cell) :=
  ⟨pairRoot a b o i,by
    have hm : pairRoot a b o i∈Finset.univ.image (pairRoot a b o) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [pairRoot_image] at hm
    exact (Finset.mem_union.mp hm).elim (fun h=>hu h) (fun h=>hv h)⟩

/-- Delete just the two exposed boundary edges of one selected
edge-isolated adjacent pair, keeping its original shared root 2 as
the center of a three-edge star. The original region stays connected
and all three retained star edges are actual bridges, although the
other original complete triangles may have many cycles. -/
theorem selected_pair_boundary_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3) (hu : cellsOf (a,b,true)⊆H)
    (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) :
    let r := selectedPairRoot H a b o hu hv
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges {s(r 0,r 3),s(r 1,r 3)}
    T.Connected ∧ ∀ i : Fin 4,i≠2→T.Adj (r i) (r 2) ∧ T.IsBridge s(r i,r 2) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedPairRoot H a b o hu hv
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 3),s(r 1,r 3)}
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>pairRoot_injective a b o (congrArg Subtype.val e)
  have heSupport (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    have E' : s(x,y)=s(r 0,r 3)∨s(x,y)=s(r 1,r 3) := by simpa [E] using h
    rcases E' with E'|E' <;> rw [Sym2.eq_iff] at E' <;>
      rcases E' with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,3,ex,ey⟩
    · exact ⟨3,0,ex,ey⟩
    · exact ⟨1,3,ex,ey⟩
    · exact ⟨3,1,ex,ey⟩
  have hstar (i : Fin 4) (hi : i≠2) : T.Adj (r i) (r 2) := by
    have hGadj : G.Adj (r i) (r 2) := (pairRoot_adj a b o i 2).mpr
      ⟨hi,by simp,by simp⟩
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hGadj,?_⟩
    intro h
    have h' : s(r i,r 2)=s(r 0,r 3)∨s(r i,r 2)=s(r 1,r 3) := by simpa [E] using h
    rcases h' with h'|h' <;> rw [Sym2.eq_iff] at h' <;>
      rcases h' with ⟨_,e⟩|⟨_,e⟩
    · exact (hr.ne (by decide : (2:Fin 4)≠3)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠0)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠3)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠1)) e
  have hconn : T.Connected := connected_delete_root_edges_of_star G hB.2.1 r 2 E heSupport hstar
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
  have hflags := selected_pair_cycle_flags H hB a b o hu hv hiso p hp hsup
  have hmap (i j : Fin 4) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (pairRoot a b o i) (pairRoot a b o j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hn03 : flag p (pairRoot a b o 0) (pairRoot a b o 3)=0 := by
    by_contra hn
    have hc' := (hmap 0 3).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 (by simp [E])
  have hn13 : flag p (pairRoot a b o 1) (pairRoot a b o 3)=0 := by
    by_contra hn
    have hc' := (hmap 1 3).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 (by simp [E])
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  fin_cases i
  · have H := (flag_nonzero p _ _).mpr ((hmap 0 2).mp ha)
    exact H (hflags.1.trans hn03)
  · have H := (flag_nonzero p _ _).mpr ((hmap 1 2).mp ha)
    exact H (hflags.2.1.trans hn13)
  · exact hi rfl
  · have H := (flag_nonzero p _ _).mpr ((hmap 2 3).mp ha.symm)
    exact H (by rw [hflags.2.2,hn03,hn13,add_zero])

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Each of the selected triangle's three occupied original cells has
an actual outside neighbor. The missing third cell of the opposite
triangle follows from isolation only of this selected core. -/
theorem selected_core_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (hiso : selectedEdgeDisjoint H (a,b,s)) (i : Fin 3) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (coreCells a b s i) d := by
  classical
  cases s
  · have h0 : (a+1,b)∈H := htri (by simp [cellsOf])
    have h1 : (a,b+1)∈H := htri (by simp [cellsOf])
    have h2 : (a+1,b+1)∈H := htri (by simp [cellsOf])
    have hnotA : (a,b)∉H := by
      intro hx
      have hf : cellsOf (a,b,true)⊆H := by
        simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,h0,h1]
      exact selected_core_no_other_full_edge H hiso hf (by simp)
        (x:=(a+1,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have hnotB : (a+1+1,b)∉H := by
      intro hx
      have hf : cellsOf (a+1,b,true)⊆H := by
        simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,h0,h2]
      exact selected_core_no_other_full_edge H hiso hf (by simp)
        (x:=(a+1,b)) (y:=(a+1,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    fin_cases i
    · exact ⟨(a,b),hnotA,by simp [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega⟩
    · exact ⟨(a,b),hnotA,by simp [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega⟩
    · exact ⟨(a+1+1,b),hnotB,by simp [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega⟩
  · have h0 : (a+1,b)∈H := htri (by simp [cellsOf])
    have h1 : (a,b+1)∈H := htri (by simp [cellsOf])
    have h2 : (a,b)∈H := htri (by simp [cellsOf])
    have hnotA : (a+1,b+1)∉H := by
      intro hx
      have hf : cellsOf (a,b,false)⊆H := by
        simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,h0,h1]
      exact selected_core_no_other_full_edge H hiso hf (by simp)
        (x:=(a+1,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    have hnotB : (a+1,b-1)∉H := by
      intro hx
      have hf : cellsOf (a,b-1,false)⊆H := by
        simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,h0,h2]
      exact selected_core_no_other_full_edge H hiso hf (by simp)
        (x:=(a,b)) (y:=(a+1,b)) (by simp [Prod.mk.injEq])
        (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf]) (by simp [cellsOf])
    fin_cases i
    · exact ⟨(a+1,b+1),hnotA,by simp [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega⟩
    · exact ⟨(a+1,b+1),hnotA,by simp [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega⟩
    · exact ⟨(a+1,b-1),hnotB,by simp [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega⟩

/-- In a disjoint connected-cell partition of a hole-free finite
benzenoid, if each retained part contains one true original external
neighbor root, then each part itself is hole-free. Removed cells in
any other part reach that part's outside root along its actual
connected cell graph. -/
theorem rooted_partition_hole_free (H : Finset Cell) (hB : IsBenzenoid H)
    (part : Fin 3 → Finset Cell) (r : Fin 3 → Cell)
    (hroot : ∀ i,r i∈part i)
    (hcover : ∀ c : Cell,c∈H↔∃ i,c∈part i)
    (hdis : ∀ i j : Fin 3,i≠j→Disjoint (part i) (part j))
    (hconn : ∀ i,(cellGraph.induce (part i : Set Cell)).Connected)
    (hout : ∀ i,∃ d : Cell,d∉H ∧ cellGraph.Adj (r i) d)
    (i : Fin 3) : IsBenzenoid (part i) := by
  classical
  refine ⟨⟨r i,hroot i⟩,hconn i,?_⟩
  let S := part i
  have hs : S⊆H := fun c hc=>(hcover c).mpr ⟨i,hc⟩
  let L := cellGraph.induce (S : Set Cell)ᶜ
  let K := cellGraph.induce (H : Set Cell)ᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑(S : Set Cell)ᶜ) : ∃ v : ↑(H : Set Cell)ᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨j,hj⟩ := (hcover _).mp hu
      have hji : j≠i := by
        intro e
        have hmem : u.val∈part i := by simpa only [e] using hj
        exact u.property (show u.val∈S from hmem)
      let g : (cellGraph.induce (part j : Set Cell)) →g L :=
        ⟨fun x=>⟨x.val,fun hx=>Finset.disjoint_left.mp (hdis j i hji) x.property hx⟩,fun {_ _} h=>h⟩
      let x : ↑(part j : Set Cell) := ⟨u.val,hj⟩
      let y : ↑(part j : Set Cell) := ⟨r j,hroot j⟩
      have e : g x=u := Subtype.ext rfl
      have hx : L.Reachable u (g y) := by
        have h := (hconn j x y).map g
        rwa [e] at h
      obtain ⟨d,hd,had⟩ := hout j
      let v : ↑(H : Set Cell)ᶜ := ⟨d,hd⟩
      have h : L.Adj (g y) (f v) := had
      exact ⟨v,hx.trans h.reachable⟩
    · let v : ↑(H : Set Cell)ᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hB.2.2.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hB.2.2 x y).map f).trans hy.symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma selected_pair_boundary_outside {H : Finset Cell} {u v z w : Vertex}
    (hp : locallyIsolatedPair H u v) (hz : z=u∨z=v)
    (hwu : w≠u) (hwv : w≠v)
    {x y : Cell} (hxH : x∈H) (hne : x≠y)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj x d := by
  have hn : ¬cellsOf w⊆H := fun hw=>locallyIsolatedPair_no_other_edge H hp hz hw hwu hwv hne hxz hyz hxw hyw
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp hn
  exact ⟨d,hout,sector_cells_adj hxw hd (fun e=>hout (e ▸ hxH))⟩

/-- Each of the four physical roots of an edge-isolated adjacent
pair has an actual exterior neighbor, by the missing third cell of
an unshared opposite elementary triangle. -/
theorem selected_pair_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (o : Fin 3) (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) (i : Fin 4) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (pairRoot a b o i) d := by
  have hmem : pairRoot a b o i∈H := (selectedPairRoot H a b o hu hv i).property
  fin_cases o
  · change locallyIsolatedPair H (a,b,true) (a,b,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inr rfl) (w:=(a+1,b,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
  · change locallyIsolatedPair H (a,b,true) (a,b-1,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b-1) d
      exact selected_pair_boundary_outside hiso (Or.inr rfl) (w:=(a,b-1,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a,b+1)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b+1)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
  · change locallyIsolatedPair H (a,b,true) (a-1,b,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a-1,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inr rfl) (w:=(a-1,b,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)

/-- In a disjoint connected-cell partition of a hole-free finite
benzenoid, if each retained part contains one true original external
neighbor root, then each part itself is hole-free. Removed cells in
any other part reach that part's outside root along its actual
connected cell graph. -/
theorem rooted_partition_hole_free_general {n : ℕ} (H : Finset Cell) (hB : IsBenzenoid H)
    (part : Fin n → Finset Cell) (r : Fin n → Cell)
    (hroot : ∀ i,r i∈part i)
    (hcover : ∀ c : Cell,c∈H↔∃ i,c∈part i)
    (hdis : ∀ i j : Fin n,i≠j→Disjoint (part i) (part j))
    (hconn : ∀ i,(cellGraph.induce (part i : Set Cell)).Connected)
    (hout : ∀ i,∃ d : Cell,d∉H ∧ cellGraph.Adj (r i) d)
    (i : Fin n) : IsBenzenoid (part i) := by
  classical
  refine ⟨⟨r i,hroot i⟩,hconn i,?_⟩
  let S := part i
  have hs : S⊆H := fun c hc=>(hcover c).mpr ⟨i,hc⟩
  let L := cellGraph.induce (S : Set Cell)ᶜ
  let K := cellGraph.induce (H : Set Cell)ᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑(S : Set Cell)ᶜ) : ∃ v : ↑(H : Set Cell)ᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨j,hj⟩ := (hcover _).mp hu
      have hji : j≠i := by intro e; subst j; exact u.property hj
      let g : (cellGraph.induce (part j : Set Cell)) →g L :=
        ⟨fun x=>⟨x.val,fun hx=>Finset.disjoint_left.mp (hdis j i hji) x.property hx⟩,fun {_ _} h=>h⟩
      let x : ↑(part j : Set Cell) := ⟨u.val,hj⟩
      let y : ↑(part j : Set Cell) := ⟨r j,hroot j⟩
      have e : g x=u := Subtype.ext rfl
      have hx : L.Reachable u (g y) := by
        have h := (hconn j x y).map g
        rwa [e] at h
      obtain ⟨d,hd,had⟩ := hout j
      let v : ↑(H : Set Cell)ᶜ := ⟨d,hd⟩
      have h : L.Adj (g y) (f v) := had
      exact ⟨v,hx.trans h.reachable⟩
    · let v : ↑(H : Set Cell)ᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hB.2.2.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hB.2.2 x y).map f).trans hy.symm)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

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

/-- Remove only the five physical dual edges of a locally edge-isolated
complete adjacent pair. The four original roots separate into four
disjoint nonempty connected, hole-free, strictly smaller sectors.
Other full triangles are allowed to share original cells with the
selected pair and arbitrary edges with one another. -/
theorem selected_pair_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) :
    ∃ p : RootedSectorPartitionAny (pairRoot a b o) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedPairRoot H a b o hu hv
  have hr : Function.Injective r := fun _ _ e=>pairRoot_injective a b o (congrArg Subtype.val e)
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 3),s(r 1,r 3)}
  let T := G.deleteEdges E
  let E' : Set (Sym2 ↑(H : Set Cell)) := {e | ∃ i : Fin 4,i≠2∧e=s(r i,r 2)}
  let F := T.deleteEdges E'
  have hdata := selected_pair_boundary_deleted_bridges H hB a b o hu hv hiso
  change T.Connected ∧ ∀ i : Fin 4,i≠2→T.Adj (r i) (r 2) ∧ T.IsBridge s(r i,r 2) at hdata
  obtain ⟨hconnT,hstar⟩ := hdata
  have hsSupp (x y : ↑(H : Set Cell)) (h : s(x,y)∈E') :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    obtain ⟨i,hi,e⟩ := h
    rw [Sym2.eq_iff] at e
    rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨i,2,ex,ey⟩
    · exact ⟨2,i,ex,ey⟩
  have hE (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    have e : s(x,y)=s(r 0,r 3)∨s(x,y)=s(r 1,r 3) := by simpa [E] using h
    rcases e with e|e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,3,ex,ey⟩
    · exact ⟨3,0,ex,ey⟩
    · exact ⟨1,3,ex,ey⟩
    · exact ⟨3,1,ex,ey⟩
  have hsep := bridge_star_cut_separates T r 2 hr E'
    (fun i hi=>(hstar i hi).1) (fun i hi=>(hstar i hi).2) (fun i hi=>⟨i,hi,rfl⟩)
  have hcover := root_supported_cut_cover T hconnT r 2 E' hsSupp
  let part : Fin 4→Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 4) : pairRoot a b o i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 4) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 4) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 4,c=pairRoot a b o l) : c=pairRoot a b o k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 4) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=pairRoot a b o i ∧ v=pairRoot a b o j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 4,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : RootedSectorPartitionAny (pairRoot a b o) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F≤G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 4) : (cellGraph.induce (part i : Set Cell)).Connected :=
    componentCells_connected hle (r i)
  have hout (i : Fin 4) := selected_pair_root_outside_neighbor H a b o hu hv hiso i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨rooted_partition_hole_free_general H hB part (pairRoot a b o) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : pairRoot a b o j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page0 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 0 i∈cellsOf w)
    (hj : pairRoot a b 0 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 0 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page1 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 1 i∈cellsOf w)
    (hj : pairRoot a b 1 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 1 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page2 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 2 i∈cellsOf w)
    (hj : pairRoot a b 2 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 2 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end ClusterBaseD
