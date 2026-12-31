import BaseCPart7

namespace ClusterBaseC

section
namespace Astra2.Zz001.Geometry.Zz007.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma Zz350 (a b : ℤ) :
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
theorem orient_down (a b : ℤ) (u w : Vertex) (hne : u≠w)
    (hu : lace (a,b,false) u) (hw : lace (a,b,false) w) :
    ∃ e : Auto,∃ x y : ℤ,({u,(a,b,false),w}:Finset Vertex).image e.vert=tripleCluster x y := by
  rcases (lace_down a b u).mp hu with rfl|rfl|rfl <;>
    rcases (lace_down a b w).mp hw with rfl|rfl|rfl
  · exact (hne rfl).elim
  · refine ⟨swap,b,a,?_⟩
    ext z
    simp [Zz350,swap,swapVert]
  · refine ⟨ident,a,b,?_⟩
    simp [Zz350,ident]
  · refine ⟨swap,b,a,?_⟩
    ext z
    simp [Zz350,swap,swapVert,or_comm,or_left_comm,or_assoc]
  · exact (hne rfl).elim
  · refine ⟨shear.trans swap,b,-1-a-b,?_⟩
    have e0 : -a-(b+1) = -1-a-b := by omega
    have e1 : -(a+1)-b = -1-a-b := by omega
    have e2 : -1 + -a - b = -1-a-b := by omega
    ext z
    simp [Zz350,Auto.trans,shear,swap,shearVert,swapVert,e0,e1,e2,or_comm,or_left_comm,or_assoc]
  · refine ⟨ident,a,b,?_⟩
    ext z
    simp [Zz350,ident,or_comm,or_left_comm,or_assoc]
  · refine ⟨shear.trans swap,b,-1-a-b,?_⟩
    have e0 : -a-(b+1) = -1-a-b := by omega
    have e1 : -(a+1)-b = -1-a-b := by omega
    have e2 : -1 + -a - b = -1-a-b := by omega
    ext z
    simp [Zz350,Auto.trans,shear,swap,shearVert,swapVert,e0,e1,e2,or_comm,or_left_comm,or_assoc]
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
end Astra2.Zz001.Geometry.Zz007.TripleLattice
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix TripleLattice
theorem no_core_path_matching (H : Finset Cell)
    (h : ¬∃ u v w : Vertex,cellsOf u⊆H ∧ cellsOf v⊆H ∧ cellsOf w⊆H ∧
      u≠w ∧ lace u v ∧ lace v w) : Zz060 H := by
  intro u v hu hv hl w hw hwu hwv
  have he1 := Zz017 u w (Ne.symm hwu)
  have he2 := Zz017 v w (Ne.symm hwv)
  constructor
  · by_contra hn
    have h' : lace u w := ⟨Ne.symm hwu,by omega⟩
    exact h ⟨v,u,w,hv,hu,hw,Ne.symm hwv,lace_symm hl,h'⟩
  · by_contra hn
    have h' : lace v w := ⟨Ne.symm hwv,by omega⟩
    exact h ⟨u,v,w,hu,hv,hw,Ne.symm hwu,hl,h'⟩
theorem good_body_of_triple_clusters (H : Finset Cell)
    (hB : IsBenzenoid H) (h : Zz061 H) : GoodLoadedBody H := by
  classical
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hpath : ∃ u v w : Vertex,cellsOf u⊆H ∧ cellsOf v⊆H ∧ cellsOf w⊆H ∧
        u≠w ∧ lace u v ∧ lace v w
    · obtain ⟨u,v,w,hu,hv,hw,hne,huv,hvw⟩:=hpath
      have hclosed := h u v w hu hv hw hne huv hvw
      obtain ⟨e,a,b,he⟩ := orient_path u v w hne huv hvw
      let K := H.image e.cell
      have hK : IsBenzenoid K := e.benzenoid hB
      have hscope : Zz061 K := e.cluster_scope h
      have hC : closedFullCluster K (tripleCluster a b) := by
        rw [←he]
        exact e.closedCluster H _ hclosed
      have hcard : K.card=n := by
        rw [←hn]
        exact Finset.card_image_of_injective H e.cell.injective
      obtain ⟨p,hpart⟩:=triple_actual_root_partition K hK a b hC
      have hgood (i : Fin 5) : GoodLoadedBody (p.part i) := by
        have hsub : p.part i⊆K := fun c hc=>(p.cover c).mpr ⟨i,hc⟩
        have hlt : (p.part i).card<n := by rw [←hcard];exact (hpart i).2
        exact ih (p.part i).card hlt (p.part i) (hpart i).1
          (coreClustersAtMostThree_restrict hsub hscope) rfl
      exact e.good_back H (good_loaded_selected_triple_join a b hC p hgood)
    · exact Zz088 H hB (no_core_path_matching H hpath)
end Astra2.Zz001.Geometry.Zz007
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

noncomputable def fourStarDen (t : ℝ) : ℂ := 1+3*(t:ℂ)^2

lemma fourStarDen_ne (t : ℝ) : fourStarDen t ≠ 0 := by
  unfold fourStarDen
  exact_mod_cast (show (1+3*t^2:ℝ) ≠ 0 by positivity)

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

noncomputable def centerFourStarInverse (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (fourStarDen t)⁻¹ •
  !![1,-Complex.I*(t:ℂ),-Complex.I*(t:ℂ),-Complex.I*(t:ℂ);
    -Complex.I*(t:ℂ),1+2*(t:ℂ)^2,-(t:ℂ)^2,-(t:ℂ)^2;
    -Complex.I*(t:ℂ),-(t:ℂ)^2,1+2*(t:ℂ)^2,-(t:ℂ)^2;
    -Complex.I*(t:ℂ),-(t:ℂ)^2,-(t:ℂ)^2,1+2*(t:ℂ)^2]

theorem centerFourStar_mul_inverse (t : ℝ) :
    centerFourStar t*centerFourStarInverse t=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerFourStar,centerFourStarInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_four] <;>
    field_simp [fourStarDen_ne t] <;> unfold fourStarDen <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;> ring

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

theorem fourStar_schur (t : ℝ) :
    -(fourPortB fourStarPortCenter t*(centerFourStar t)⁻¹*fourPortC fourStarPortCenter t)=
      fourStarContribution t := by
  rw [centerFourStar_inv,fourPort_schur]
  rfl

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.Zz001.Geometry.Zz007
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

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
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

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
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

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset
open scoped SimpleGraph BigOperators

/-- On the original cell dual, removing the closing exterior side
and the three interior sides kills every selected four-triangle
cycle flag. In particular every other exterior side carries zero
flag in any remaining actual cycle. -/
theorem star_physical_outer_cycle_zero (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (starPhysicalCluster a b))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H)
    (h05 : flag p (starPhysicalRoot a b 0) (starPhysicalRoot a b 5)=0)
    (h13 : flag p (starPhysicalRoot a b 1) (starPhysicalRoot a b 3)=0)
    (h35 : flag p (starPhysicalRoot a b 3) (starPhysicalRoot a b 5)=0)
    (h15 : flag p (starPhysicalRoot a b 1) (starPhysicalRoot a b 5)=0) :
    ∀ i : Fin 5, flag p (starPhysicalRoot a b i.castSucc) (starPhysicalRoot a b i.succ)=0 := by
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
  have hd0 : D (a-1) b=0 := Dout _ _ (starPhysical_no_full_port hC 0)
  have hd1 : D a (b-1)=0 := Dout _ _ (starPhysical_no_full_port hC 1)
  have hd2 : D (a+1) (b-1)=0 := Dout _ _ (starPhysical_no_full_port hC 2)
  have hd3 : D (a+1) b=0 := Dout _ _ (starPhysical_no_full_port hC 3)
  have hd4 : D a (b+1)=0 := Dout _ _ (starPhysical_no_full_port hC 4)
  have hd5 : D (a-1) (b+1)=0 := Dout _ _ (starPhysical_no_full_port hC 5)
  change v a b=0 at h05
  change v (a+1) b=0 at h13
  change flag p (a+1,b+1) (a,b+1)=0 at h35
  rw [flag_symm p (a+1,b+1) (a,b+1)] at h35
  change h a (b+1)=0 at h35
  change d a b=0 at h15
  have hu0 : U a b=0 := by rw [←eV,hd0,add_zero] at h05;exact h05
  have hd : D a b=0 := by rw [←eD,hu0,zero_add] at h15;exact h15
  have hu1 : U (a+1) b=0 := by
    rw [←eV,show a+1-1=a by omega,hd,add_zero] at h13
    exact h13
  have hu2 : U a (b+1)=0 := by
    rw [←eH,show b+1-1=b by omega,hd,add_zero] at h35
    exact h35
  have he01 : h a b=0 := by rw [←eH,hu0,hd1,add_zero]
  have he12 : h (a+1) b=0 := by rw [←eH,hu1,hd2,add_zero]
  have he23 : d (a+1) b=0 := by rw [←eD,hu1,hd3,add_zero]
  have he34 : d a (b+1)=0 := by rw [←eD,hu2,hd4,add_zero]
  have he45 : v a (b+1)=0 := by rw [←eV,hu2,hd5,add_zero]
  intro i
  fin_cases i
  · exact he01
  · simpa [h,starPhysicalRoot,show a+1+1=a+2 by omega] using he12
  · simpa [d,starPhysicalRoot,show a+1+1=a+2 by omega] using he23
  · simpa [d,starPhysicalRoot,show b+1+1=b+2 by omega] using he34
  · change flag p (a,b+2) (a,b+1)=0
    rw [flag_symm p (a,b+2) (a,b+1)]
    simpa [v,show b+1+1=b+2 by omega] using he45

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz002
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
  have hle (i : Fin 5) : F≤ T.deleteEdges {e i} :=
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

end Astra2.Zz002
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.Zz002
open scoped SimpleGraph BigOperators

def selectedStarPhysicalRoot (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (starPhysicalCluster a b)) (i : Fin 6) : ↑(H : Set Cell) :=
  ⟨starPhysicalRoot a b i,starPhysical_root_mem hC i⟩

def starPhysicalChordCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {s(r 0,r 5),s(r 1,r 3),s(r 3,r 5),s(r 1,r 5)}

def starPhysicalPathCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {e | ∃ i : Fin 5,e=s(r i.castSucc,r i.succ)}

lemma starPhysicalChordCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈starPhysicalChordCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  have H' : s(x,y)=s(r 0,r 5)∨s(x,y)=s(r 1,r 3)∨s(x,y)=s(r 3,r 5)∨s(x,y)=s(r 1,r 5) := by
    simpa [starPhysicalChordCut] using h
  rcases H' with H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
    rcases H' with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨0,5,ex,ey⟩
  · exact ⟨5,0,ex,ey⟩
  · exact ⟨1,3,ex,ey⟩
  · exact ⟨3,1,ex,ey⟩
  · exact ⟨3,5,ex,ey⟩
  · exact ⟨5,3,ex,ey⟩
  · exact ⟨1,5,ex,ey⟩
  · exact ⟨5,1,ex,ey⟩
lemma starPhysicalPathCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈starPhysicalPathCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  obtain ⟨i,e⟩ := h
  rw [Sym2.eq_iff] at e
  rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨i.castSucc,i.succ,ex,ey⟩
  · exact ⟨i.succ,i.castSucc,ex,ey⟩

lemma starPhysical_root_path_adj (a b : ℤ) (i : Fin 5) :
    cellGraph.Adj (starPhysicalRoot a b i.castSucc) (starPhysicalRoot a b i.succ) := by
  fin_cases i <;> simp [starPhysicalRoot,grid_neighbors,Prod.mk.injEq] <;> omega

/-- Deleting the four actual chord edges leaves a connected graph
with all five boundary path edges genuine bridges. -/
theorem starPhysical_chord_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (starPhysicalCluster a b)) :
    let r := selectedStarPhysicalRoot H a b hC
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges (starPhysicalChordCut r)
    T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStarPhysicalRoot H a b hC
  let E := starPhysicalChordCut r
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>starPhysicalRoot_injective a b (congrArg Subtype.val e)
  have heSupport := starPhysicalChordCut_support r
  have hpath (i : Fin 5) : T.Adj (r i.castSucc) (r i.succ) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨starPhysical_root_path_adj a b i,?_⟩
    intro h
    have H' : s(r i.castSucc,r i.succ)=s(r 0,r 5)∨s(r i.castSucc,r i.succ)=s(r 1,r 3)∨s(r i.castSucc,r i.succ)=s(r 3,r 5)∨s(r i.castSucc,r i.succ)=s(r 1,r 5) := by
      simpa [E,starPhysicalChordCut] using h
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
      p.toSubgraph.Adj (starPhysicalRoot a b i) (starPhysicalRoot a b j) := by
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
      flag p (starPhysicalRoot a b i) (starPhysicalRoot a b j)=0 := by
    by_contra hn
    have hc' := (hmap i j).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 hh
  have hn05 := hzero 0 5 (by simp [E,starPhysicalChordCut])
  have hn13 := hzero 1 3 (by simp [E,starPhysicalChordCut])
  have hn35 := hzero 3 5 (by simp [E,starPhysicalChordCut])
  have hn15 := hzero 1 5 (by simp [E,starPhysicalChordCut])
  have hflags := star_physical_outer_cycle_zero H hB a b hC p hp hsup hn05 hn13 hn35 hn15 i
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  exact ((flag_nonzero p _ _).mpr ((hmap i.castSucc i.succ).mp ha)) hflags

lemma starPhysical_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (starPhysicalCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (starPhysicalRoot a b i) d := by
  let j := starPhysicalEnds i 0
  have hj : starPhysicalRoot a b i∈cellsOf (starPhysicalPort a b j) :=
    (starPhysicalPort_root_iff a b i j).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp (starPhysical_no_full_port hC j)
  exact ⟨d,hout,sector_cells_adj hj hd (fun e=>hout (e ▸ starPhysical_root_mem hC i))⟩

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.Zz002

/-- Removing the nine actual dual edges of a selected closed
four-center star separates the six physical roots into disjoint
nonempty connected, hole-free and strictly smaller original
benzenoids. Other full clusters may be arbitrarily large. -/
theorem starPhysical_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (starPhysicalCluster a b)) :
    ∃ p : Zz009 (starPhysicalRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStarPhysicalRoot H a b hC
  have hr : Function.Injective r := fun _ _ e=>starPhysicalRoot_injective a b (congrArg Subtype.val e)
  let E := starPhysicalChordCut r
  let T := G.deleteEdges E
  let E' := starPhysicalPathCut r
  let F := T.deleteEdges E'
  have hdata := starPhysical_chord_deleted_bridges H hB a b hC
  change T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) at hdata
  obtain ⟨hconnT,hpath⟩ := hdata
  have hsSupp := starPhysicalPathCut_support r
  have hE := starPhysicalChordCut_support r
  have hsep := bridge_path_six_cut_separates T r hr E'
    (fun i=>(hpath i).1) (fun i=>(hpath i).2) (fun i=>⟨i,rfl⟩)
  have hcover := Zz272 T hconnT r 0 E' hsSupp
  let part : Fin 6 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 6) : starPhysicalRoot a b i∈part i :=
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
      (hm : ∃ l : Fin 6,c=starPhysicalRoot a b l) : c=starPhysicalRoot a b k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 6) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=starPhysicalRoot a b i ∧ v=starPhysicalRoot a b j := by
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
  let p : Zz009 (starPhysicalRoot a b) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F ≤ G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 6) : (cellGraph.induce (part i : Set Cell)).Connected :=
    Zz058 hle (r i)
  have hout (i : Fin 6) := starPhysical_root_outside_neighbor H a b hC i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨Zz273 H hB part (starPhysicalRoot a b) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : starPhysicalRoot a b j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma starPhysicalListedCorner_translate (a b : ℤ) (i : Fin 6) (k : Fin 6) :
    tripleListedCorner (starPhysicalRoot a b i) k =
      tripleShiftVertex a b (tripleListedCorner (starPhysicalRoot 0 0 i) k) := by
  fin_cases i <;> fin_cases k <;> simp [tripleListedCorner,starPhysicalRoot,tripleShiftVertex,Prod.mk.injEq] <;> omega

lemma starPhysicalVertex_translate (a b : ℤ) (k : Fin 6⊕Fin 4) :
    starPhysicalVertex a b k = tripleShiftVertex a b (starPhysicalVertex 0 0 k) := by
  rcases k with k|k <;> fin_cases k <;>
    simp [starPhysicalVertex,starPhysicalPort,starPhysicalCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega

/-- This finite original-coordinate table contains all thirty-six real root corners.
A corner pair from different roots is shared only at the ten specified
physical vertices. The exact finite comparison has no geometric surrogate. -/
theorem starPhysical_literal_corner_shared :
    ∀ (i j : Fin 6) (k l : Fin 6),i≠j →
      tripleListedCorner (starPhysicalRoot 0 0 i) k = tripleListedCorner (starPhysicalRoot 0 0 j) l →
      ∃ z : Fin 6⊕Fin 4,tripleListedCorner (starPhysicalRoot 0 0 i) k=starPhysicalVertex 0 0 z := by
  decide +kernel

/-- All shared actual vertices of the six-root cluster are among the
four protected centers and six protected physical outer ports. -/
theorem starPhysical_root_shared_vertex (a b : ℤ) (i j : Fin 6) (hij : i≠j)
    (w : Vertex) (hi : starPhysicalRoot a b i∈cellsOf w)
    (hj : starPhysicalRoot a b j∈cellsOf w) :
    ∃ k : Fin 6⊕Fin 4,w=starPhysicalVertex a b k := by
  obtain ⟨k,hk⟩:=Zz354 (starPhysicalRoot a b i) w hi
  obtain ⟨l,hl⟩:=Zz354 (starPhysicalRoot a b j) w hj
  rw [starPhysicalListedCorner_translate] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=starPhysical_literal_corner_shared i j k l hij H
  use z
  rw [hk,hz,←starPhysicalVertex_translate]

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Each even root has two distinct inward up-vertices. Each odd root
has a single coincident inward up-vertex. This is the true alternating
geometry behind the normalized star scalar cone. -/
def starPhysicalNext (a b : ℤ) : Fin 6 → Fin 2 → Vertex :=
  ![![(a-1,b,true),(a,b-1,true)],
    ![(a+1,b-1,true),(a+1,b-1,true)],
    ![(a+2,b-1,true),(a+2,b,true)],
    ![(a+1,b+1,true),(a+1,b+1,true)],
    ![(a,b+2,true),(a-1,b+2,true)],
    ![(a-1,b+1,true),(a-1,b+1,true)]]

def starPhysicalGlobalSet (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (starPhysicalVertex a b)

lemma starPhysicalNext_root_mem (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    starPhysicalRoot a b i∈cellsOf (starPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;> simp [starPhysicalNext,starPhysicalRoot,cellsOf,Prod.mk.injEq] <;> omega

lemma starPhysicalNext_injective (a b : ℤ) (i : Fin 6) (hi : i.val%2=0) :
    Function.Injective (starPhysicalNext a b i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [starPhysicalNext,Prod.mk.injEq] <;> omega

lemma starPhysicalNext_coincident (a b : ℤ) (i : Fin 6) (hi : i.val%2=1) :
    starPhysicalNext a b i 0=starPhysicalNext a b i 1 := by
  fin_cases i <;> simp_all [starPhysicalNext]

lemma starPhysicalNext_color (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    (starPhysicalNext a b i j).2.2=true := by
  fin_cases i <;> fin_cases j <;> rfl

lemma starPhysicalNext_lace (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    lace (starPhysicalPort a b (starPhysicalEnds i j)) (starPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [starPhysicalNext,starPhysicalPort,starPhysicalEnds,lace_up,lace_down,Prod.mk.injEq] <;> omega

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma starPhysicalNext_not_global (a b : ℤ) (i : Fin 6) (j : Fin 2) (k : Fin 6 ⊕ Fin 4) :
    starPhysicalNext a b i j ≠ starPhysicalVertex a b k := by
  rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [starPhysicalNext,starPhysicalVertex,starPhysicalCenter,starPhysicalPort,Prod.mk.injEq] <;> omega

lemma starPhysicalNext_lace_unique (a b : ℤ) (i : Fin 6) (j : Fin 2) (w : Vertex)
    (hw : starPhysicalRoot a b i∈cellsOf w)
    (hnot : ∀ k : Fin 6 ⊕ Fin 4,w≠starPhysicalVertex a b k)
    (hl : lace (starPhysicalPort a b (starPhysicalEnds i j)) w) :
    w=starPhysicalNext a b i j := by
  obtain ⟨x,y,s⟩ := w
  have hn0 := hnot (.inr 0)
  have hn1 := hnot (.inr 1)
  have hn2 := hnot (.inr 2)
  have hn3 := hnot (.inr 3)
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp_all [starPhysicalNext,starPhysicalRoot,starPhysicalPort,starPhysicalVertex,
      starPhysicalCenter,starPhysicalEnds,cellsOf,lace_up,lace_down,Prod.mk.injEq] <;> omega

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def rootAny_starPhysicalInterior {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) : Finset Vertex :=
  verts (p.part i) \ starPhysicalGlobalSet a b

lemma rootAny_starPhysicalInterior_iff {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (w : Vertex) :
    w∈rootAny_starPhysicalInterior p i ↔ w∈verts (p.part i) ∧
      ∀ k,w≠starPhysicalVertex a b k := by
  simp only [rootAny_starPhysicalInterior,starPhysicalGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩

def rootAny_starPhysicalNextInside {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    rootAny_starPhysicalInterior p i :=
  ⟨starPhysicalNext a b i j, (rootAny_starPhysicalInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,p.root_mem i,starPhysicalNext_root_mem a b i j⟩,
      starPhysicalNext_not_global a b i j⟩⟩

lemma rootAny_starPhysicalNextInside_injective {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (hi : i.val%2=0) :
    Function.Injective (rootAny_starPhysicalNextInside p i) := by
  intro j k h
  exact starPhysicalNext_injective a b i hi (congrArg Subtype.val h)

lemma rootAny_starPhysicalNextInside_coincident {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (hi : i.val%2=1) :
    rootAny_starPhysicalNextInside p i 0=rootAny_starPhysicalNextInside p i 1 :=
  Subtype.ext (starPhysicalNext_coincident a b i hi)

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma starPhysical_global_other_root (a b : ℤ) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    ∃ j : Fin 6,j≠i ∧ starPhysicalRoot a b j∈cellsOf (starPhysicalVertex a b k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := starPhysical_port_other_sector i k
    exact ⟨j,hji,(starPhysicalPort_root_iff a b j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := starPhysical_center_other_sector i k
    exact ⟨j,hji,(starPhysical_center_root_iff a b j k).mpr hj⟩

theorem rootAny_starPhysical_global_vertex_sector_iff {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    starPhysicalVertex a b k∈verts (p.part i) ↔
      starPhysicalRoot a b i∈cellsOf (starPhysicalVertex a b k) := by
  obtain ⟨j,hji,hj⟩ := starPhysical_global_other_root a b i k
  have H' : starPhysicalVertex a b k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,p.root_mem j,hj⟩
  constructor
  · intro h
    have e : starPhysicalVertex a b k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H'⟩
    rw [Zz248 p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,p.root_mem i,h⟩

theorem rootAny_starPhysical_sector_interior_unique {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (w : Vertex)
    (hw : ∀ k,w≠starPhysicalVertex a b k) (i j : Fin 6)
    (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H' : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [Zz248 p i j hn] at H'
  obtain ⟨k,hk⟩ := starPhysical_root_shared_vertex a b i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H').1) ((corner_iff _ _).mp (Finset.mem_inter.mp H').2)
  exact hw k hk

/-- No selected full cluster triangle can lie wholly in one rooted
smaller sector. This invokes only the actual root membership and the
literal center incidence, not the desired energy theorem. -/
theorem starPhysical_sector_selected_center_not_full {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (k : Fin 4) :
    ¬cellsOf (starPhysicalCenter a b k)⊆p.part i := by
  intro hfull
  obtain ⟨j,hji,hj⟩ := starPhysical_center_other_sector i k
  have hr := (starPhysical_center_root_iff a b j k).mpr hj
  exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (hfull hr)

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- All ten selected physical vertices are safe for actual external
weighted loading inside any of the six genuine smaller sectors. -/
theorem starPhysical_sector_protected_safe {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (starPhysicalCluster a b))
    (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    awayFromCores (p.part i) (starPhysicalVertex a b k) := by
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hnot (v : Vertex) (hv : v∈starPhysicalCluster a b) : ¬cellsOf v⊆p.part i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact starPhysical_sector_selected_center_not_full p i j
  have H := closed_cluster_stars_away H (p.part i) (starPhysicalCluster a b) hC hsub hnot
  have center_safe (j : Fin 4) :
      awayFromCores (p.part i) (starPhysicalCenter a b j) ∧
        ∀ l,awayFromCores (p.part i) (terminal (starPhysicalCenter a b j).1
          (starPhysicalCenter a b j).2.1 (starPhysicalCenter a b j).2.2 l) := by
    have hj : starPhysicalCenter a b j∈starPhysicalCluster a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    generalize he : starPhysicalCenter a b j=v at hj ⊢
    obtain ⟨x,y,s⟩ := v
    exact H x y s hj
  rcases k with k|k
  · obtain ⟨j,hj⟩ := starPhysicalPort_is_center_terminal a b k
    change awayFromCores (p.part i) (starPhysicalPort a b k)
    rw [hj]
    exact (center_safe _).2 j
  · exact (center_safe k).1

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma starPhysical_center_lace_global (a b : ℤ) (j : Fin 4) (v : Vertex)
    (h : lace (starPhysicalCenter a b j) v) :
    ∃ k : Fin 6 ⊕ Fin 4,v=starPhysicalVertex a b k := by
  obtain ⟨x,y,t⟩ := v
  rw [Sum.exists]
  fin_cases j <;> cases t <;>
    simp_all [starPhysicalVertex,starPhysicalCenter,starPhysicalPort,
      lace_up,lace_down,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma starPhysical_ports_no_lace (a b : ℤ) (i j : Fin 6) :
    ¬lace (starPhysicalPort a b i) (starPhysicalPort a b j) := by
  fin_cases i <;> fin_cases j <;>
    simp [starPhysicalPort,lace_up,lace_down,Prod.mk.injEq] <;> omega

/-- A retained original port's edge to a sector's internal vertex is
precisely its unique true inward neighbor. The two middle root ports
legitimately share that same internal vertex. -/
theorem rootAny_starPhysical_local_internal_port_edge {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (j : Fin 2) (u : rootAny_starPhysicalInterior p i) :
    IsEdge (p.part i) (starPhysicalPort a b (starPhysicalEnds i j)) u.val ↔
      u=rootAny_starPhysicalNextInside p i j := by
  obtain ⟨k,hki,hk⟩ := starPhysical_global_other_root a b i (.inl (starPhysicalEnds i j))
  have H' : starPhysicalPort a b (starPhysicalEnds i j)∈verts (p.part k) :=
    (rootAny_starPhysical_global_vertex_sector_iff p k (.inl (starPhysicalEnds i j))).mpr hk
  rw [Zz245 p i k hki.symm _ _ H']
  constructor
  · intro h
    obtain ⟨c,hc,hmem⟩ := h.2.2
    rw [Finset.mem_singleton.mp hmem] at hc
    exact Subtype.ext (starPhysicalNext_lace_unique a b i j u.val (Finset.mem_inter.mp hc).2
      ((rootAny_starPhysicalInterior_iff p i u.val).mp u.property).2 ⟨h.1,h.2.1⟩)
  · intro h
    subst u
    have hl := starPhysicalNext_lace a b i j
    have hport : starPhysicalRoot a b i∈cellsOf (starPhysicalPort a b (starPhysicalEnds i j)) :=
      (starPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hport,starPhysicalNext_root_mem a b i j⟩,
      Finset.mem_singleton_self _⟩⟩

theorem rootAny_starPhysical_internal_edge_iff {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_starPhysicalInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (Zz244 p _ _).mp h
    obtain ⟨hi,hnot⟩ := (rootAny_starPhysicalInterior_iff p i u.val).mp u.property
    have e := rootAny_starPhysical_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (Zz244 p _ _).mpr ⟨i,h⟩

lemma rootAny_starPhysical_internal_port_missing {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i k : Fin 6)
    (hk : k∉Finset.univ.image (starPhysicalEnds i)) (u : rootAny_starPhysicalInterior p i) :
    ¬IsEdge H (starPhysicalPort a b k) u.val := by
  intro h
  have he := (rootAny_starPhysical_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (rootAny_starPhysical_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((starPhysicalPort_root_iff a b i k).mp hv)

lemma rootAny_starPhysical_internal_center_noedge {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_starPhysicalInterior p i) (j : Fin 4) :
    ¬IsEdge H (starPhysicalCenter a b j) u.val := by
  intro h
  obtain ⟨k,hk⟩ := starPhysical_center_lace_global a b j u.val ⟨h.1,h.2.1⟩
  exact ((rootAny_starPhysicalInterior_iff p i u.val).mp u.property).2 k hk

lemma rootAny_starPhysical_internal_cross_noedge {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i j : Fin 6)
    (hij : i≠j) (u : rootAny_starPhysicalInterior p i) (v : rootAny_starPhysicalInterior p j) :
    ¬IsEdge H u.val v.val := by
  intro h
  have he := (rootAny_starPhysical_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (rootAny_starPhysicalInterior_iff p j v.val).mp v.property
  exact hij ((rootAny_starPhysical_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)

/-- The protected physical global edges are exactly the nine original
star-and-spoke edges. No assumption on any distant cluster is used. -/
theorem starPhysical_global_edge_iff_lace {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (starPhysicalCluster a b)) (i j : Fin 6 ⊕ Fin 4) :
    IsEdge H (starPhysicalVertex a b i) (starPhysicalVertex a b j) ↔
      lace (starPhysicalVertex a b i) (starPhysicalVertex a b j) := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro hl
    have main (k : Fin 4) (v : Vertex) (h : lace (starPhysicalCenter a b k) v) :
      IsEdge H (starPhysicalCenter a b k) v := by
      obtain ⟨c,hc⟩ : (cellsOf (starPhysicalCenter a b k)∩cellsOf v).Nonempty :=
        Finset.card_pos.mp (by rw [h.2];decide)
      exact ⟨h.1,h.2,⟨c,hc,starPhysical_center_full hC k (Finset.mem_inter.mp hc).1⟩⟩
    rcases i with i|i <;> rcases j with j|j
    · exact False.elim (starPhysical_ports_no_lace a b i j hl)
    · exact physical_edge_symm (main j _ (lace_symm hl))
    · exact main i _ hl
    · exact main i _ hl

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def rootAny_starPhysicalLocalEmbedding {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_starPhysicalInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>starPhysicalPort a b (starPhysicalEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((rootAny_starPhysicalInterior_iff p i x.val).mp x.property).2 (.inl (starPhysicalEnds i y)) h)
    · exact False.elim (((rootAny_starPhysicalInterior_iff p i y.val).mp y.property).2 (.inl (starPhysicalEnds i x)) h.symm)
    · exact congrArg Sum.inr ((starPhysicalEnds_injective i) (Sum.inl.inj ((starPhysicalVertex_injective a b)
        (show starPhysicalVertex a b (.inl (starPhysicalEnds i x)) =
          starPhysicalVertex a b (.inl (starPhysicalEnds i y)) from h))))

lemma rootAny_starPhysicalLocalEmbedding_inl {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (u : rootAny_starPhysicalInterior p i) :
    rootAny_starPhysicalLocalEmbedding p i (.inl u)=u.val := rfl

lemma rootAny_starPhysicalLocalEmbedding_inr {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    rootAny_starPhysicalLocalEmbedding p i (.inr j)=starPhysicalPort a b (starPhysicalEnds i j) := rfl

lemma rootAny_starPhysicalLocalEmbedding_no_center {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_starPhysicalInterior p i ⊕ Fin 2) (j : Fin 4) :
    rootAny_starPhysicalLocalEmbedding p i u≠starPhysicalCenter a b j := by
  cases u with
  | inl u => exact ((rootAny_starPhysicalInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := starPhysicalVertex_injective a b (show starPhysicalVertex a b (.inl (starPhysicalEnds i k)) =
      starPhysicalVertex a b (.inr j) from h)
    contradiction

abbrev SelectedStarPhysicalSectorCenter (i : Fin 6) :=
  {k : Fin 4 // i∈![({1,3,5}:Finset (Fin 6)),{0,1,5},{1,2,3},{3,4,5}] k}

def selectedStarPhysicalWholeSectorVertex {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_starPhysicalInterior p i⊕Fin 2)⊕SelectedStarPhysicalSectorCenter i) : Vertex :=
  Sum.elim (rootAny_starPhysicalLocalEmbedding p i) (fun k=>starPhysicalCenter a b k.val) u

lemma selectedStarPhysicalWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_starPhysicalInterior p i⊕Fin 2)⊕SelectedStarPhysicalSectorCenter i) :
    selectedStarPhysicalWholeSectorVertex p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((rootAny_starPhysicalInterior_iff p i u.val).mp u.property).1
  · apply (rootAny_starPhysical_global_vertex_sector_iff p i (.inl (starPhysicalEnds i u))).mpr
    exact (starPhysicalPort_root_iff a b i _).mpr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  · apply (rootAny_starPhysical_global_vertex_sector_iff p i (.inr u.val)).mpr
    exact (starPhysical_center_root_iff a b i u.val).mpr u.property

def selectedStarPhysicalWholeSectorMap {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_starPhysicalInterior p i⊕Fin 2)⊕SelectedStarPhysicalSectorCenter i) : verts (p.part i) :=
  ⟨selectedStarPhysicalWholeSectorVertex p i u,selectedStarPhysicalWholeSectorVertex_mem p i u⟩

theorem selectedStarPhysicalWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) :
    Function.Bijective (selectedStarPhysicalWholeSectorMap p i) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((rootAny_starPhysicalLocalEmbedding p i).injective e)
    · exact False.elim (rootAny_starPhysicalLocalEmbedding_no_center p i j k.val e)
    · exact False.elim (rootAny_starPhysicalLocalEmbedding_no_center p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 6⊕Fin 4)=Sum.inr k.val :=
        starPhysicalVertex_injective a b e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 6⊕Fin 4,w.val=starPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      have hw : starPhysicalVertex a b k∈verts (p.part i) := hk ▸ w.property
      have hr := (rootAny_starPhysical_global_vertex_sector_iff p i k).mp hw
      rcases k with k|k
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((starPhysicalPort_root_iff a b i k).mp hr)
        refine ⟨.inl (.inr j),Subtype.ext ?_⟩
        change starPhysicalPort a b (starPhysicalEnds i j)=w.val
        rw [hj,hk]
        rfl
      · have hk' := (starPhysical_center_root_iff a b i k).mp hr
        exact ⟨.inr ⟨k,hk'⟩,Subtype.ext hk.symm⟩
    · have hn : ∀ k : Fin 6⊕Fin 4,w.val≠starPhysicalVertex a b k := fun k e=>h ⟨k,e⟩
      have hmem : w.val∈rootAny_starPhysicalInterior p i :=
        (rootAny_starPhysicalInterior_iff p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩

noncomputable def selectedStarPhysicalWholeSectorEquiv {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) :
    ((rootAny_starPhysicalInterior p i⊕Fin 2)⊕SelectedStarPhysicalSectorCenter i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedStarPhysicalWholeSectorMap_bijective p i)

abbrev rootAny_StarPhysicalAllInterior {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) :=
  Σ i : Fin 6, rootAny_starPhysicalInterior p i

def rootAny_starPhysicalGlobalPhysicalVertex {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H)
    (u : rootAny_StarPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (starPhysicalVertex a b) u

lemma rootAny_starPhysicalGlobalPhysicalVertex_mem {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H)
    (u : rootAny_StarPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) :
    rootAny_starPhysicalGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (Zz246 p _).mpr
      ⟨u.1,((rootAny_starPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := starPhysical_global_other_root a b 0 u
    exact (Zz246 p _).mpr
      ⟨j,(rootAny_starPhysical_global_vertex_sector_iff p j u).mpr hroot⟩

def rootAny_starPhysicalGlobalMap {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H)
    (u : rootAny_StarPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : verts H :=
  ⟨rootAny_starPhysicalGlobalPhysicalVertex p u,rootAny_starPhysicalGlobalPhysicalVertex_mem p u⟩

theorem rootAny_starPhysicalGlobalMap_bijective {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) : Function.Bijective (rootAny_starPhysicalGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change rootAny_starPhysicalGlobalPhysicalVertex p u=rootAny_starPhysicalGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (rootAny_starPhysicalInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (rootAny_starPhysicalInterior_iff p j v.val).mp v.property
      have e : i=j := rootAny_starPhysical_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((rootAny_starPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((rootAny_starPhysicalInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((starPhysicalVertex_injective a b) H)
  · intro w
    by_cases h : ∃ k : Fin 6 ⊕ Fin 4,w.val=starPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (Zz246 p w.val).mp w.property
      have hn (k : Fin 6 ⊕ Fin 4) : w.val≠starPhysicalVertex a b k := fun he=>h ⟨k,he⟩
      let wi : rootAny_starPhysicalInterior p i := ⟨w.val,(rootAny_starPhysicalInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩

noncomputable def rootAny_starPhysicalGlobalEquiv {a b : ℤ} {H : Finset Cell}
    (p : Zz009 (starPhysicalRoot a b) H) :
    rootAny_StarPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4) ≃ verts H :=
  Equiv.ofBijective (rootAny_starPhysicalGlobalMap p) (rootAny_starPhysicalGlobalMap_bijective p)

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.Zz001 Astra2.Zz004 Astra2.Zz003

noncomputable def rootAny_starPhysicalZ {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (rootAny_starPhysicalNextInside p i j).val (starPhysicalPort a b (starPhysicalEnds i j))

noncomputable def rootAny_starPhysicalB {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_starPhysicalInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (rootAny_starPhysicalNextInside p i) (rootAny_starPhysicalZ p i θ) t

noncomputable def rootAny_starPhysicalC {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (rootAny_starPhysicalInterior p i) ℂ :=
  terminalCouplingC (rootAny_starPhysicalNextInside p i) (rootAny_starPhysicalZ p i θ) t

noncomputable def rootAny_loadedStarPhysicalD {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_starPhysicalInterior p i) (rootAny_starPhysicalInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t

noncomputable def rootAny_loadedStarPhysicalS {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (rootAny_starPhysicalNextInside p i) (rootAny_starPhysicalZ p i θ) (rootAny_loadedStarPhysicalD p i θ W r t) t

lemma rootAny_loadedStarPhysicalS_eq {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedStarPhysicalS p i θ W r t= -rootAny_starPhysicalC p i θ t*(rootAny_loadedStarPhysicalD p i θ W r t)⁻¹*rootAny_starPhysicalB p i θ t := by
  simp [rootAny_loadedStarPhysicalS,effectiveSector,rootAny_starPhysicalC,rootAny_starPhysicalB,Matrix.neg_mul]

theorem rootAny_loadedStarPhysicalD_pos {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    0<(rootAny_loadedStarPhysicalD p i θ W r t).det :=
  Zz387 (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : rootAny_starPhysicalInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t

lemma rootAny_starPhysical_B_entry {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_starPhysicalInterior p i) (j : Fin 2) (t : ℝ) :
    rootAny_starPhysicalB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (starPhysicalPort a b (starPhysicalEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (starPhysicalPort a b (starPhysicalEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (starPhysicalPort a b (starPhysicalEnds i j)) ↔
      u=rootAny_starPhysicalNextInside p i j :=
    ⟨fun h=>(rootAny_starPhysical_local_internal_port_edge p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((rootAny_starPhysical_local_internal_port_edge p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=rootAny_starPhysicalNextInside p i j
  · subst u; simp [rootAny_starPhysicalB,terminalCouplingB,rootAny_starPhysicalZ]
  · simp [rootAny_starPhysicalB,terminalCouplingB,h]

lemma rootAny_starPhysical_C_entry {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_starPhysicalInterior p i) (j : Fin 2) (t : ℝ) :
    rootAny_starPhysicalC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (starPhysicalPort a b (starPhysicalEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (starPhysicalPort a b (starPhysicalEnds i j)) u.val else 0) := by
  classical
  rw [rootAny_starPhysical_local_internal_port_edge p i j u]
  by_cases h : u=rootAny_starPhysicalNextInside p i j
  · subst u; simp [rootAny_starPhysicalC,terminalCouplingC,rootAny_starPhysicalZ,phaseZ_star θ hθ]
  · simp [rootAny_starPhysicalC,terminalCouplingC,h]

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.Zz001

/-- Keep the selected two boundary ports and all the selected centers
present in this actual root cell; the remaining vertices are exactly
the sector's real internal block. -/
def selectedStarPhysicalRetainedVertex (a b : ℤ) (i : Fin 6) :
    Fin 2⊕SelectedStarPhysicalSectorCenter i → Vertex :=
  Sum.elim (fun j=>starPhysicalPort a b (starPhysicalEnds i j)) (fun k=>starPhysicalCenter a b k.val)

def selectedStarPhysicalBlockVertex {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) :
    rootAny_starPhysicalInterior p i⊕(Fin 2⊕SelectedStarPhysicalSectorCenter i) → Vertex :=
  Sum.elim Subtype.val (selectedStarPhysicalRetainedVertex a b i)

noncomputable def selectedStarPhysicalBlockEquiv {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_starPhysicalInterior p i⊕(Fin 2⊕SelectedStarPhysicalSectorCenter i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_starPhysicalInterior p i) (Fin 2) (SelectedStarPhysicalSectorCenter i)).symm.trans
    (selectedStarPhysicalWholeSectorEquiv p i)

lemma selectedStarPhysicalBlockEquiv_val {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_starPhysicalInterior p i⊕(Fin 2⊕SelectedStarPhysicalSectorCenter i)) :
    (selectedStarPhysicalBlockEquiv p i u).val=selectedStarPhysicalBlockVertex p i u := by
  rw [selectedStarPhysicalBlockEquiv,Equiv.trans_apply,selectedStarPhysicalWholeSectorEquiv,Equiv.ofBijective_apply]
  change selectedStarPhysicalWholeSectorVertex p i ((Equiv.sumAssoc _ _ _).symm u)=_
  rcases u with u|(u|u)
  · simp only [Equiv.sumAssoc_symm_apply_inl,selectedStarPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_starPhysicalLocalEmbedding_inl,selectedStarPhysicalBlockVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inl,selectedStarPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_starPhysicalLocalEmbedding_inr,selectedStarPhysicalBlockVertex,Sum.elim_inr,selectedStarPhysicalRetainedVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inr,selectedStarPhysicalWholeSectorVertex,
      Sum.elim_inr,selectedStarPhysicalBlockVertex,selectedStarPhysicalRetainedVertex]

noncomputable def selectedStarPhysicalRetainedB {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_starPhysicalInterior p i) (Fin 2⊕SelectedStarPhysicalSectorCenter i) ℂ :=
  fun u=>Sum.elim (rootAny_starPhysicalB p i θ t u) (fun _=>0)

noncomputable def selectedStarPhysicalRetainedC {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕SelectedStarPhysicalSectorCenter i) (rootAny_starPhysicalInterior p i) ℂ :=
  Sum.elim (rootAny_starPhysicalC p i θ t) (fun _ _=>0)

lemma selectedStarPhysicalRetained_mem_global (a b : ℤ) (i : Fin 6)
    (j : Fin 2⊕SelectedStarPhysicalSectorCenter i) :
    selectedStarPhysicalRetainedVertex a b i j∈starPhysicalGlobalSet a b := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (starPhysicalEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩

lemma selectedStarPhysicalInterior_not_global {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_starPhysicalInterior p i) : u.val∉starPhysicalGlobalSet a b := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((rootAny_starPhysicalInterior_iff p i _).mp u.property).2 k he.symm

/-- The selected finite star modification leaves the actual loaded
sector internal block and its two genuine physical port couplings
unaltered. Every other retained-center coupling to the internal
vertices is zero by original lattice incidence. -/
theorem selectedStarPhysicalWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (starPhysicalPort a b j)) (t : ℝ) :
    let U := starPhysicalGlobalSet a b
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (selectedStarPhysicalBlockVertex p i) t =
    Matrix.fromBlocks (rootAny_loadedStarPhysicalD p i θ W r t)
      (selectedStarPhysicalRetainedB p i θ t) (selectedStarPhysicalRetainedC p i θ t)
      (loadedShift (p.part i) φ W' r' (selectedStarPhysicalRetainedVertex a b i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [Zz109 (p.part i) (starPhysicalGlobalSet a b) (selectedStarPhysicalBlockVertex p i)
        (.inl u) (.inl v) (Or.inl (selectedStarPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₁₁,rootAny_loadedStarPhysicalD,Zz105]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStarPhysicalBlockVertex,h]
  · rw [Zz109 (p.part i) (starPhysicalGlobalSet a b) (selectedStarPhysicalBlockVertex p i)
        (.inl u) (.inr v) (Or.inl (selectedStarPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show selectedStarPhysicalRetainedB p i θ t u (.inl v)=rootAny_starPhysicalB p i θ t u v from rfl,
        rootAny_starPhysical_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,selectedStarPhysicalBlockVertex,selectedStarPhysicalRetainedVertex,
        ((hport (starPhysicalEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (starPhysicalCenter a b v.val) :=
        fun h=>(rootAny_starPhysical_internal_center_noedge p i u v.val) (physical_edge_symm ((Zz244 p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,selectedStarPhysicalBlockVertex,selectedStarPhysicalRetainedVertex,
        selectedStarPhysicalRetainedB,hno]
  · rw [Zz109 (p.part i) (starPhysicalGlobalSet a b) (selectedStarPhysicalBlockVertex p i)
        (.inr u) (.inl v) (Or.inr (selectedStarPhysicalInterior_not_global p i v)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show selectedStarPhysicalRetainedC p i θ t (.inl u) v=rootAny_starPhysicalC p i θ t u v from rfl,
        rootAny_starPhysical_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,selectedStarPhysicalBlockVertex,selectedStarPhysicalRetainedVertex,
        ((hport (starPhysicalEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (starPhysicalCenter a b u.val) v.val :=
        fun h=>(rootAny_starPhysical_internal_center_noedge p i v u.val) ((Zz244 p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,selectedStarPhysicalBlockVertex,selectedStarPhysicalRetainedVertex,
        selectedStarPhysicalRetainedC,hno] <;> rfl
  · rw [Zz108 (p.part i) (starPhysicalGlobalSet a b) (selectedStarPhysicalBlockVertex p i)
        (.inr u) (.inr v)
        (selectedStarPhysicalRetained_mem_global a b i u) (selectedStarPhysicalRetained_mem_global a b i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,Zz105,Zz105]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStarPhysicalBlockVertex,h]

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.Zz001

/-- Only the two original retained boundary ports receive a Schur
load from the actual sector interior. The selected centers have
identically zero interior couplings. -/
theorem selectedStarPhysicalRetainedCoupling_product {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_starPhysicalInterior p i) (rootAny_starPhysicalInterior p i) ℂ) :
    selectedStarPhysicalRetainedC p i θ t*X*selectedStarPhysicalRetainedB p i θ t =
      Matrix.fromBlocks (rootAny_starPhysicalC p i θ t*X*rootAny_starPhysicalB p i θ t)
        (0 : Matrix (Fin 2) (SelectedStarPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStarPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_starPhysicalInterior p i) :
      (selectedStarPhysicalRetainedC p i θ t*X) (.inl j) k=(rootAny_starPhysicalC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : SelectedStarPhysicalSectorCenter i) (k : rootAny_starPhysicalInterior p i) :
      (selectedStarPhysicalRetainedC p i θ t*X) (.inr j) k=0 := by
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
  · simp [Matrix.mul_apply,selectedStarPhysicalRetainedB]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,selectedStarPhysicalRetainedB]

/-- First eliminate the true physical sector interior. Its same
Schur block is retained under arbitrary modifications of the
center-star submatrix; all new loads act on the actual root cell. -/
theorem selectedStarPhysicalWholeSector_schur {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (starPhysicalPort a b j)) (t : ℝ) :
    let U := starPhysicalGlobalSet a b
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t).det =
      (rootAny_loadedStarPhysicalD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (selectedStarPhysicalRetainedVertex a b i) t+
        Matrix.fromBlocks (rootAny_loadedStarPhysicalS p i θ W r t)
          (0 : Matrix (Fin 2) (SelectedStarPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStarPhysicalSectorCenter i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := starPhysicalGlobalSet a b
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t
  change M.det=_
  have hM : M.submatrix (selectedStarPhysicalBlockEquiv p i) (selectedStarPhysicalBlockEquiv p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (selectedStarPhysicalBlockVertex p i) t := by
    unfold M
    rw [Zz105,Zz105]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,selectedStarPhysicalBlockEquiv_val,
      (selectedStarPhysicalBlockEquiv p i).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedStarPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (rootAny_loadedStarPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (selectedStarPhysicalBlockEquiv p i),hM,
    selectedStarPhysicalWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedStarPhysicalRetainedCoupling_product]
  have hs : - (rootAny_starPhysicalC p i θ t*(rootAny_loadedStarPhysicalD p i θ W r t)⁻¹*
      rootAny_starPhysicalB p i θ t)=rootAny_loadedStarPhysicalS p i θ W r t := by
    rw [rootAny_loadedStarPhysicalS_eq]
    simp [Matrix.neg_mul]
  congr 2
  rw [sub_eq_add_neg]
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [Matrix.sub_apply,Matrix.add_apply,←hs,Matrix.neg_apply]

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- Apply the exact strong physical determinant comparison of the
actual smaller sector with an arbitrary safely modified retained
star matrix. This represents every allowable outside load by actual
physical amplitudes and diagonal masses before eliminating the
selected centers. No catacondensed supposition on the sector or
artificial enlargement of its vertex set is used. -/
theorem selected_starPhysical_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈starPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (starPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (starPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕SelectedStarPhysicalSectorCenter i) (Fin 2⊕SelectedStarPhysicalSectorCenter i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStarPhysicalRetainedVertex a b i j) (selectedStarPhysicalRetainedVertex a b i k) → M j k=0) :
    ((rootAny_loadedStarPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStarPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) (SelectedStarPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStarPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStarPhysicalD p i (fun _ _=>0) W' r' t).det*
      (Zz177 M+Matrix.fromBlocks
        (rootAny_loadedStarPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (SelectedStarPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStarPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := selectedStarPhysicalRetainedVertex a b i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_starPhysicalInterior p i⊕(Fin 2⊕SelectedStarPhysicalSectorCenter i))=Sum.inr k := by
      apply (selectedStarPhysicalBlockEquiv p i).injective
      apply Subtype.ext
      simpa only [selectedStarPhysicalBlockEquiv_val,selectedStarPhysicalBlockVertex,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    Zz186 (p.part i) f hf M hdiag hskew hzero t ht
  let U := starPhysicalGlobalSet a b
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
  have hL := selectedStarPhysicalWholeSector_schur p i θ φ W X hθ hW r ρ hr hport t
  have hQ := selectedStarPhysicalWholeSector_schur p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (selectedStarPhysicalRetainedVertex a b i) t=
      Zz177 M := hM'
  change loadedShift (p.part i) φ X ρ (selectedStarPhysicalRetainedVertex a b i) t=M at hM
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

theorem selected_starPhysical_reindexed_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈starPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (starPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (starPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : SelectedStarPhysicalSectorCenter i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStarPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (selectedStarPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm k)) → M j k=0) :
    ((rootAny_loadedStarPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStarPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStarPhysicalD p i (fun _ _=>0) W' r' t).det*
      (Zz177 M+Matrix.fromBlocks
        (rootAny_loadedStarPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕SelectedStarPhysicalSectorCenter i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕SelectedStarPhysicalSectorCenter i) := hdiag (E j)
  have hs (j k : Fin 2⊕SelectedStarPhysicalSectorCenter i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕SelectedStarPhysicalSectorCenter i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (selectedStarPhysicalRetainedVertex a b i j)
        (selectedStarPhysicalRetainedVertex a b i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (selectedStarPhysicalRetainedVertex a b i (E.symm (E j)))
          (selectedStarPhysicalRetainedVertex a b i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_starPhysical_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (SelectedStarPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStarPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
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
open Matrix Astra2.BenzenoidFourAdjacent

/-- Each even root has exactly one selected center, the leaf whose
two true physical ports border that root. -/
def selectedStarPhysicalTipCenterEquiv (i : Fin 6) (hi : i.val%2=0) :
    SelectedStarPhysicalSectorCenter i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨fourStarPortCenter (starPhysicalEnds i 0),by fin_cases i <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),i.val%2=0 → ∀ (k : Fin 4),
        i∈![({1,3,5}:Finset (Fin 6)),{0,1,5},{1,2,3},{3,4,5}] k →
        fourStarPortCenter (starPhysicalEnds i 0)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by intro k;cases k;rfl

lemma selectedStarPhysicalTipCenter_val (i : Fin 6) (hi : i.val%2=0) (j : Fin 2) :
    ((selectedStarPhysicalTipCenterEquiv i hi).symm ()).val = fourStarPortCenter (starPhysicalEnds i j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl

/-- On each odd root the two leaf centers and common central
triangle form the ordered four-edge retained path between ports. -/
def starPhysicalMiddleCenterIndex (i : Fin 6) (j : Fin 3) : Fin 4 :=
  ![fourStarPortCenter (starPhysicalEnds i 0),0,fourStarPortCenter (starPhysicalEnds i 1)] j

def selectedStarPhysicalMiddleCenterEquiv (i : Fin 6) (hi : i.val%2=1) :
    SelectedStarPhysicalSectorCenter i ≃ Fin 3 where
  toFun := fun k=>if k.val=fourStarPortCenter (starPhysicalEnds i 0) then 0 else if k.val=0 then 1 else 2
  invFun := fun j=>⟨starPhysicalMiddleCenterIndex i j,by fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),i.val%2=1 → ∀ (k : Fin 4),
        i∈![({1,3,5}:Finset (Fin 6)),{0,1,5},{1,2,3},{3,4,5}] k →
        starPhysicalMiddleCenterIndex i (if k=fourStarPortCenter (starPhysicalEnds i 0) then 0 else if k=0 then 1 else 2)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro j
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl

lemma starPhysical_port_center_root_mem (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    starPhysicalRoot a b i∈cellsOf (starPhysicalCenter a b (fourStarPortCenter (starPhysicalEnds i j))) := by
  apply (starPhysical_center_root_iff a b i _).mpr
  have h : ∀ (i : Fin 6) (j : Fin 2),
      i∈![({1,3,5}:Finset (Fin 6)),{0,1,5},{1,2,3},{3,4,5}] (fourStarPortCenter (starPhysicalEnds i j)) := by decide +kernel
  exact h i j

lemma starPhysical_sector_retained_spoke {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    IsEdge (p.part i) (starPhysicalPort a b (starPhysicalEnds i j))
      (starPhysicalCenter a b (fourStarPortCenter (starPhysicalEnds i j))) := by
  have hl := lace_symm ((starPhysicalPort_center_lace_iff a b (starPhysicalEnds i j) _).mpr rfl)
  have hc : starPhysicalRoot a b i∈cellsOf (starPhysicalPort a b (starPhysicalEnds i j)) :=
    (starPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hc,starPhysical_port_center_root_mem a b i j⟩,p.root_mem i⟩⟩

lemma starPhysical_sector_retained_center_edge {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (j k : SelectedStarPhysicalSectorCenter i)
    (hl : lace (starPhysicalCenter a b j.val) (starPhysicalCenter a b k.val)) :
    IsEdge (p.part i) (starPhysicalCenter a b j.val) (starPhysicalCenter a b k.val) := by
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr
    ⟨(starPhysical_center_root_iff a b i j.val).mpr j.property,(starPhysical_center_root_iff a b i k.val).mpr k.property⟩,
    p.root_mem i⟩⟩

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz003 Astra2.BenzenoidFourAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Both true endpoint stars use only the two actual physical spokes
of their own selected center. -/
theorem selected_starPhysical_star_physical_support {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (hi : i.val%2=0)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStarPhysicalTipCenterEquiv i hi)
    let f := (selectedStarPhysicalRetainedVertex a b i) ∘ E.symm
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
    change IsEdge (p.part i) (starPhysicalPort a b (starPhysicalEnds i j))
      (starPhysicalCenter a b (((selectedStarPhysicalTipCenterEquiv i hi).symm ()).val))
    rw [selectedStarPhysicalTipCenter_val i hi j]
    exact starPhysical_sector_retained_spoke p i j
  · cases j
    apply False.elim
    apply hn
    change IsEdge (p.part i) (starPhysicalCenter a b (((selectedStarPhysicalTipCenterEquiv i hi).symm ()).val))
      (starPhysicalPort a b (starPhysicalEnds i k))
    rw [selectedStarPhysicalTipCenter_val i hi k]
    exact physical_edge_symm (starPhysical_sector_retained_spoke p i k)
  · cases j;cases k;exact (hjk rfl).elim

/-- Every nonzero edge of the actual four-edge retained path on the
middle root exists in that original root cell with its exact labels. -/
theorem selected_starPhysical_middle_physical_support {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (hi : i.val%2=1) (q x y φ : ℝ) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStarPhysicalMiddleCenterEquiv i hi)
    let f := (selectedStarPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      Zz355 q x y φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (Zz357 q x y φ).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (starPhysical_sector_retained_spoke p i 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (starPhysical_sector_retained_spoke p i 1))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (physical_edge_symm (starPhysical_sector_retained_spoke p i 0)))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (physical_edge_symm (starPhysical_sector_retained_spoke p i 1)))
  · fin_cases j <;> fin_cases k
    all_goals first
      | exact (hjk rfl).elim
      | rfl
      | apply False.elim
        apply hn
        apply starPhysical_sector_retained_center_edge p i
        apply (starPhysicalCenter_lace_iff a b _ _).mpr
        have hv (j : Fin 3) : ((selectedStarPhysicalMiddleCenterEquiv i hi).symm j).val =
            starPhysicalMiddleCenterIndex i j := rfl
        simp only [hv]
        fin_cases i <;> first | contradiction | decide

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz002 Astra2.Zz004 Astra2.Zz001
open scoped Matrix ComplexOrder

/-- Genuine star tests suffice for comparison against every admissible
same-colour two-port exterior. Both its diagonal and its magnitude are
encoded by actual nonnegative physical weights. -/
theorem arbitrary_same_load_of_star_comparison (D D' : ℝ)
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

/-- On a genuine smaller rooted sector, the strong weighted physical
zero-phase comparison implies comparison against *every* admissible
same-colour two-port exterior. The artificial star weights only modify
the actual selected center and its actual spokes, all safe vertices. -/
theorem selected_starPhysical_same_load_compare {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (hi : i.val%2=0) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈starPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (starPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (starPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStarPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStarPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStarPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStarPhysicalS p i (fun _ _=>0) W' r' t+alignedSamePort T).det.re := by
  apply arbitrary_same_load_of_star_comparison _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := rootAny_loadedStarPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStarPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_starPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStarPhysicalTipCenterEquiv i hi)
    (Zz150 x y d φ) (Zz152 x y d φ hd).1
    (Zz152 x y d φ hd).2.1
    (selected_starPhysical_star_physical_support p i hi x y d φ hd)
  rw [Zz151 x y d φ hx hy] at H
  have hi0 : (rootAny_loadedStarPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStarPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz001 Astra2.Zz002 Astra2.Zz003
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem selected_starPhysical_middle_load_compare {H : Finset Cell}
    {a b : ℤ} (p : Zz009 (starPhysicalRoot a b) H)
    (i : Fin 6) (hi : i.val%2=1) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈starPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (starPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (starPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStarPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStarPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStarPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStarPhysicalS p i (fun _ _=>0) W' r' t+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_retained_path_comparison _ _ _ _ _ T hT
  intro q x y φ hq hx hy
  have hp0 := rootAny_loadedStarPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStarPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_starPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStarPhysicalMiddleCenterEquiv i hi)
    (Zz355 q x y φ) (Zz357 q x y φ).1
    (Zz357 q x y φ).2.1
    (selected_starPhysical_middle_physical_support p i hi q x y φ)
  rw [triplePathRetained_phaseFree q x y φ hq hx hy] at H
  have hi0 : (rootAny_loadedStarPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStarPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder

noncomputable def starK (t : ℝ) : ℝ := t^4/(1+3*t^2)

def starGroupMatrix : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j=>if fourStarPortGroup i=fourStarPortGroup j then 1 else 0

def starOnesMatrix : Matrix (Fin 6) (Fin 6) ℂ := fun _ _=>1

/-- The actual central star load is a positive three-group block
minus one exact rank-one cross contribution. It applies to all
six real ports, no sector alignment assumptions. -/
theorem fourStarContribution_rank (t : ℝ) :
    fourStarContribution t=((t^2:ℝ):ℂ) • starGroupMatrix-
      ((starK t:ℝ):ℂ) • starOnesMatrix := by
  have hd : (1+3*(t:ℂ)^2)≠0 := fourStarDen_ne t
  have hd' : (1+(t:ℂ)^2*3)≠0 := by rw [mul_comm ((t:ℂ)^2) 3]; exact hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourStarContribution,fourPortContribution,centerFourStarInverse,
      fourStarPortCenter,fourStarPortGroup,fourStarDen,starGroupMatrix,starOnesMatrix,
      starK,Matrix.sub_apply,Matrix.smul_apply] <;> push_cast <;>
    field_simp [hd,hd'] <;> ring_nf <;> field_simp [hd,hd'] <;> ring

lemma starK_nonneg (t : ℝ) : 0 ≤ starK t := by unfold starK; positivity
lemma starK_bound (t : ℝ) : 3*starK t ≤ t^2 := by
  unfold starK
  have h : 0<1+3*t^2 := by positivity
  rw [←mul_div_assoc]
  apply (div_le_iff₀ h).mpr
  nlinarith only [sq_nonneg t]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Each physical pair of ports belongs to one star leaf. The three
difference rows form the exact Laplacian Gram matrix of those leaves. -/
def starGroupSelector : Matrix (Fin 3) (Fin 6) ℂ :=
  fun i j=>if i=fourStarPortGroup j then 1 else 0

def starGroupDifference : Matrix (Fin 3) (Fin 6) ℂ :=
  fun i j=>
    if i.val=0 then (if (fourStarPortGroup j).val=0 then 1 else if (fourStarPortGroup j).val=1 then -1 else 0)
    else if i.val=1 then (if (fourStarPortGroup j).val=0 then 1 else if (fourStarPortGroup j).val=2 then -1 else 0)
    else (if (fourStarPortGroup j).val=1 then 1 else if (fourStarPortGroup j).val=2 then -1 else 0)

lemma starGroupSelector_gram :
    starGroupSelectorᴴ*starGroupSelector=starGroupMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_three,starGroupSelector,starGroupMatrix,
      fourStarPortGroup,Matrix.conjTranspose_apply]

lemma starGroupDifference_gram :
    starGroupDifferenceᴴ*starGroupDifference=(3:ℝ) • starGroupMatrix-starOnesMatrix := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [starGroupDifference,starGroupMatrix,starOnesMatrix,fourStarPortGroup,Fin.ext_iff]

/-- The full eliminated four-center contribution is positive
semidefinite for every real spectral parameter, with no arbitrary
sector-phase restriction. -/
theorem fourStarContribution_psd (t : ℝ) : (fourStarContribution t).PosSemidef := by
  have H := (Matrix.posSemidef_conjTranspose_mul_self starGroupSelector).smul
    (sub_nonneg.mpr (starK_bound t))
  have J := (Matrix.posSemidef_conjTranspose_mul_self starGroupDifference).smul
    (starK_nonneg t)
  rw [starGroupSelector_gram] at H
  rw [starGroupDifference_gram] at J
  have e : fourStarContribution t =
      (t^2-3*starK t) • starGroupMatrix + starK t • ((3:ℝ) • starGroupMatrix-starOnesMatrix) := by
    rw [fourStarContribution_rank]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  rw [e]
  exact H.add J

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent

noncomputable def starPhysicalExtendB {ι : Type*} (i : Fin 6) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 6 ⊕ Fin 4) ℂ := fun u v=>match v with
    | .inl k=>if k=starPhysicalEnds i 0 then B u 0 else if k=starPhysicalEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def starPhysicalExtendC {ι : Type*} (i : Fin 6) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) ι ℂ := fun u v=>match u with
    | .inl k=>if k=starPhysicalEnds i 0 then C 0 v else if k=starPhysicalEnds i 1 then C 1 v else 0
    | .inr _=>0

def starPhysicalTerminalLift (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun u v=>
      if u=starPhysicalEnds i 0 then
        if v=starPhysicalEnds i 0 then S 0 0 else if v=starPhysicalEnds i 1 then S 0 1 else 0
      else if u=starPhysicalEnds i 1 then
        if v=starPhysicalEnds i 0 then S 1 0 else if v=starPhysicalEnds i 1 then S 1 1 else 0
      else 0

def starPhysicalLiftSector (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ :=
  Matrix.fromBlocks (starPhysicalTerminalLift i S) (0 : Matrix (Fin 6) (Fin 4) ℂ)
    (0 : Matrix (Fin 4) (Fin 6) ℂ) (0 : Matrix (Fin 4) (Fin 4) ℂ)

theorem starPhysicalExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 6)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    starPhysicalExtendC i C*P*starPhysicalExtendB i B=starPhysicalLiftSector i (C*P*B) := by
  have hne : starPhysicalEnds i 1 ≠ starPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (starPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=starPhysicalEnds i 0 <;> by_cases hu1 : u=starPhysicalEnds i 1 <;>
      by_cases hv0 : v=starPhysicalEnds i 0 <;> by_cases hv1 : v=starPhysicalEnds i 1 <;>
      simp [starPhysicalExtendC,starPhysicalExtendB,starPhysicalLiftSector,starPhysicalTerminalLift,Matrix.mul_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [starPhysicalExtendB,Matrix.mul_apply,starPhysicalLiftSector]
  · simp [starPhysicalExtendC,Matrix.mul_apply,starPhysicalLiftSector]
  · simp [starPhysicalExtendC,Matrix.mul_apply,starPhysicalLiftSector]

lemma starPhysicalLiftSector_neg (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    starPhysicalLiftSector i (-S) = -starPhysicalLiftSector i S := by
  have hne : starPhysicalEnds i 1 ≠ starPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (starPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=starPhysicalEnds i 0 <;> by_cases hu1 : u=starPhysicalEnds i 1 <;>
      by_cases hv0 : v=starPhysicalEnds i 0 <;> by_cases hv1 : v=starPhysicalEnds i 1 <;>
      simp [starPhysicalLiftSector,starPhysicalTerminalLift,Matrix.neg_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [starPhysicalLiftSector,Matrix.neg_apply]
  · simp [starPhysicalLiftSector,Matrix.neg_apply]
  · simp [starPhysicalLiftSector,Matrix.neg_apply]

noncomputable def starPhysicalTerminalSum (S : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := 1+∑ i,starPhysicalTerminalLift i (S i)

noncomputable def starPhysicalCentralBlock (t : ℝ) : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 6) (Fin 6) ℂ)
    ((fourPortB fourStarPortCenter t)) ((fourPortC fourStarPortCenter t)) (centerFourStar t)

lemma starPhysicalCentralBlock_add_lifts (t : ℝ) (S : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) :
    starPhysicalCentralBlock t+((∑ i : Fin 6,starPhysicalLiftSector i (S i)) : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ) =
    Matrix.fromBlocks (starPhysicalTerminalSum S) ((fourPortB fourStarPortCenter t)) ((fourPortC fourStarPortCenter t)) (centerFourStar t) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [starPhysicalCentralBlock,starPhysicalLiftSector,starPhysicalTerminalSum,Matrix.add_apply,Matrix.sum_apply]

lemma starPhysicalCentralBlock_eliminate (t : ℝ) (S : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) :
    (starPhysicalCentralBlock t+((∑ i : Fin 6,starPhysicalLiftSector i (S i)) : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ)).det =
      ((1+3*t^2:ℝ):ℂ)*(starPhysicalTerminalSum S+fourStarContribution t).det := by
  rw [starPhysicalCentralBlock_add_lifts]
  have hD : IsUnit (centerFourStar t).det := by
    rw [centerFourStar_det]
    exact isUnit_iff_ne_zero.mpr (fourStarDen_ne t)
  letI : Invertible (centerFourStar t) := Matrix.invertibleOfIsUnitDet _ hD
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerFourStar_det]
  have H := fourStar_schur t
  rw [sub_eq_add_neg, H]
  congr 1
  unfold fourStarDen
  push_cast
  ring

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Astra2.BenzenoidFourAdjacent

/-- Gauge-normalize the nine true retained edges of the physical
four-center star, with the three full-triangle leaves attached to
the middle root before their own two outside ports. -/
noncomputable def starPhysicalTreePotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  if w∈({starPhysicalCenter a b 1,starPhysicalPort a b 0,starPhysicalPort a b 1}:Finset Vertex)
  then -θ (starPhysicalCenter a b 0) (starPhysicalCenter a b 1)-θ (starPhysicalCenter a b 1) w
  else if w∈({starPhysicalCenter a b 2,starPhysicalPort a b 2,starPhysicalPort a b 3}:Finset Vertex)
  then -θ (starPhysicalCenter a b 0) (starPhysicalCenter a b 2)-θ (starPhysicalCenter a b 2) w
  else if w∈({starPhysicalCenter a b 3,starPhysicalPort a b 4,starPhysicalPort a b 5}:Finset Vertex)
  then -θ (starPhysicalCenter a b 0) (starPhysicalCenter a b 3)-θ (starPhysicalCenter a b 3) w
  else -θ (starPhysicalCenter a b 0) w

noncomputable def starPhysicalTreePhase (a b : ℤ) (θ : Vertex → Vertex→ℝ) :=
  pairGauge θ (starPhysicalTreePotential a b θ)

lemma starPhysicalCenter_eq_iff (a b : ℤ) (i j : Fin 4) :
    starPhysicalCenter a b i=starPhysicalCenter a b j↔i=j :=
  ⟨fun h=>Sum.inr.inj (starPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma starPhysicalPort_eq_iff (a b : ℤ) (i j : Fin 6) :
    starPhysicalPort a b i=starPhysicalPort a b j↔i=j :=
  ⟨fun h=>Sum.inl.inj (starPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma starPhysicalCenter_ne_port (a b : ℤ) (i : Fin 4) (j : Fin 6) :
    starPhysicalCenter a b i≠starPhysicalPort a b j := by
  intro h
  have H := starPhysicalVertex_injective a b
    (show starPhysicalVertex a b (.inr i)=starPhysicalVertex a b (.inl j) from h)
  cases H

lemma starPhysicalTreePotential_center (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (i : Fin 4) :
    starPhysicalTreePotential a b θ (starPhysicalCenter a b i)=
      -θ (starPhysicalCenter a b 0) (starPhysicalCenter a b i) := by
  have H (j : Fin 4) : θ (starPhysicalCenter a b j) (starPhysicalCenter a b j)=0 := by
    linarith only [hθ (starPhysicalCenter a b j) (starPhysicalCenter a b j)]
  fin_cases i <;> simp [starPhysicalTreePotential,starPhysicalCenter_eq_iff,starPhysicalCenter_ne_port,H]

lemma starPhysicalTreePotential_port (a b : ℤ) (θ : Vertex → Vertex→ℝ) (i : Fin 6) :
    starPhysicalTreePotential a b θ (starPhysicalPort a b i)=
      -θ (starPhysicalCenter a b 0) (starPhysicalCenter a b (fourStarPortCenter i))
      -θ (starPhysicalCenter a b (fourStarPortCenter i)) (starPhysicalPort a b i) := by
  have hn (i : Fin 6) (j : Fin 4) : starPhysicalPort a b i≠starPhysicalCenter a b j :=
    (starPhysicalCenter_ne_port a b j i).symm
  fin_cases i <;> simp [starPhysicalTreePotential,starPhysicalPort_eq_iff,hn,fourStarPortCenter,fourStarPortGroup]

theorem starPhysicalTreePhase_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    (∀ i : Fin 4,starPhysicalTreePhase a b θ (starPhysicalCenter a b 0) (starPhysicalCenter a b i)=0) ∧
    ∀ k : Fin 6,starPhysicalTreePhase a b θ (starPhysicalCenter a b (fourStarPortCenter k))
      (starPhysicalPort a b k)=0 := by
  have hz : θ (starPhysicalCenter a b 0) (starPhysicalCenter a b 0)=0 := by
    linarith only [hθ (starPhysicalCenter a b 0) (starPhysicalCenter a b 0)]
  constructor
  · intro j
    rw [starPhysicalTreePhase,pairGauge,starPhysicalTreePotential_center a b θ hθ,
      starPhysicalTreePotential_center a b θ hθ,hz]
    ring
  · intro j
    rw [starPhysicalTreePhase,pairGauge,starPhysicalTreePotential_port,
      starPhysicalTreePotential_center a b θ hθ]
    ring

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent

/-- All ten retained original vertices have exactly the physical
star-and-spoke block, after gauge normalization of their nine edges. -/
theorem starPhysical_physical_central_block_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (starPhysicalCluster a b)) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i : Fin 4,θ (starPhysicalCenter a b 0) (starPhysicalCenter a b i)=0)
    (hgP : ∀ k,θ (starPhysicalCenter a b (fourStarPortCenter k)) (starPhysicalPort a b k)=0)
    (t : ℝ) :
    physicalShift H θ (starPhysicalVertex a b) t=starPhysicalCentralBlock t := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · have hno : ¬IsEdge H (starPhysicalPort a b u) (starPhysicalPort a b v) :=
      fun h=>starPhysical_ports_no_lace a b u v ⟨h.1,h.2.1⟩
    simp [physicalShift,physicalAdj,starPhysicalVertex,starPhysicalCentralBlock,hno,Matrix.one_apply]
  · have he : IsEdge H (starPhysicalPort a b u) (starPhysicalCenter a b v) ↔ fourStarPortCenter u=v := by
      exact (starPhysical_global_edge_iff_lace hC (.inl u) (.inr v)).trans
        ⟨fun h=>(starPhysicalPort_center_lace_iff a b u v).mp (lace_symm h),
         fun h=>lace_symm ((starPhysicalPort_center_lace_iff a b u v).mpr h)⟩
    by_cases h : fourStarPortCenter u=v
    · have hz : θ (starPhysicalPort a b u) (starPhysicalCenter a b v)=0 := by
        rw [hθ,←h,hgP,neg_zero]
      simp [physicalShift,physicalAdj,starPhysicalVertex,starPhysicalCentralBlock,
        fourPortB,he,h,phaseZ,hz]
    · simp [physicalShift,physicalAdj,starPhysicalVertex,starPhysicalCentralBlock,
        fourPortB,he,h]
  · have he : IsEdge H (starPhysicalCenter a b u) (starPhysicalPort a b v) ↔ fourStarPortCenter v=u :=
      (starPhysical_global_edge_iff_lace hC (.inr u) (.inl v)).trans (starPhysicalPort_center_lace_iff a b v u)
    by_cases h : fourStarPortCenter v=u
    · have hz : θ (starPhysicalCenter a b u) (starPhysicalPort a b v)=0 := by rw [←h,hgP]
      simp [physicalShift,physicalAdj,starPhysicalVertex,starPhysicalCentralBlock,
        fourPortC,he,h,phaseZ,hz]
    · simp [physicalShift,physicalAdj,starPhysicalVertex,starPhysicalCentralBlock,
        fourPortC,he,h]
  · have he (u v : Fin 4) : IsEdge H (starPhysicalCenter a b u) (starPhysicalCenter a b v) ↔
      (u=0∧v≠0)∨(u≠0∧v=0) :=
      (starPhysical_global_edge_iff_lace hC (.inr u) (.inr v)).trans (starPhysicalCenter_lace_iff a b u v)
    have hz (i : Fin 4) : θ (starPhysicalCenter a b i) (starPhysicalCenter a b 0)=0 := by
      rw [hθ,hgC,neg_zero]
    fin_cases u <;> fin_cases v <;>
      simp [physicalShift,physicalAdj,starPhysicalVertex,starPhysicalCentralBlock,
        centerFourStar,he,phaseZ,hgC,hz,Matrix.one_apply]

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

noncomputable def rootAny_starPhysicalGlobalShift {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((rootAny_StarPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ((rootAny_StarPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ℂ :=
  physicalShift H θ (rootAny_starPhysicalGlobalPhysicalVertex p) t

noncomputable def rootAny_starPhysicalGlobalB {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 6,rootAny_starPhysicalInterior p i) (Fin 6 ⊕ Fin 4) ℂ := fun u v=>
      rootAny_starPhysicalGlobalShift p θ t (.inl u) (.inr v)

noncomputable def rootAny_starPhysicalGlobalC {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 6 ⊕ Fin 4) (Σ i : Fin 6,rootAny_starPhysicalInterior p i) ℂ := fun u v=>
      rootAny_starPhysicalGlobalShift p θ t (.inr u) (.inl v)

lemma rootAny_starPhysicalGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_starPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_starPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (starPhysicalEnds i k))=rootAny_starPhysicalB p i θ t u k := by
  classical
  rw [rootAny_starPhysical_B_entry]
  simp [rootAny_starPhysicalGlobalB,rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_starPhysicalGlobalPhysicalVertex,
    starPhysicalVertex,rootAny_starPhysical_internal_edge_iff p i u]

lemma rootAny_starPhysicalGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_starPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_starPhysicalGlobalC p θ t (.inl (starPhysicalEnds i k)) ⟨i,u⟩=rootAny_starPhysicalC p i θ t k u := by
  classical
  rw [rootAny_starPhysical_C_entry _ _ _ hθ]
  have h : IsEdge H (starPhysicalPort a b (starPhysicalEnds i k)) u.val ↔
      IsEdge (p.part i) (starPhysicalPort a b (starPhysicalEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((rootAny_starPhysical_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((rootAny_starPhysical_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [rootAny_starPhysicalGlobalC,rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_starPhysicalGlobalPhysicalVertex,starPhysicalVertex,h]

theorem rootAny_starPhysicalGlobalB_rowBlock {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (rootAny_starPhysicalGlobalB p θ t) i=starPhysicalExtendB i (rootAny_starPhysicalB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=starPhysicalEnds i 0
    · subst k
      change rootAny_starPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (starPhysicalEnds i 0))=_
      rw [rootAny_starPhysicalGlobalB_terminal_entry]
      simp [starPhysicalExtendB]
    · by_cases h1 : k=starPhysicalEnds i 1
      · subst k
        change rootAny_starPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (starPhysicalEnds i 1))=_
        rw [rootAny_starPhysicalGlobalB_terminal_entry]
        simp [starPhysicalExtendB,h0]
      · have hk : k∉Finset.univ.image (starPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (starPhysicalPort a b k) :=
          fun h=>rootAny_starPhysical_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,starPhysicalExtendB,rootAny_starPhysicalGlobalB,rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_starPhysicalGlobalPhysicalVertex,starPhysicalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (starPhysicalCenter a b k) :=
      fun h=>rootAny_starPhysical_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,starPhysicalExtendB,rootAny_starPhysicalGlobalB,rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_starPhysicalGlobalPhysicalVertex,starPhysicalVertex,hno]

theorem rootAny_starPhysicalGlobalC_colBlock {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (rootAny_starPhysicalGlobalC p θ t) i=starPhysicalExtendC i (rootAny_starPhysicalC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=starPhysicalEnds i 0
    · subst k
      change rootAny_starPhysicalGlobalC p θ t (.inl (starPhysicalEnds i 0)) ⟨i,u⟩=_
      rw [rootAny_starPhysicalGlobalC_terminal_entry _ _ _ hθ]
      simp [starPhysicalExtendC]
    · by_cases h1 : k=starPhysicalEnds i 1
      · subst k
        change rootAny_starPhysicalGlobalC p θ t (.inl (starPhysicalEnds i 1)) ⟨i,u⟩=_
        rw [rootAny_starPhysicalGlobalC_terminal_entry _ _ _ hθ]
        simp [starPhysicalExtendC,h0]
      · have hk : k∉Finset.univ.image (starPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := rootAny_starPhysical_internal_port_missing p i k hk u
        simp [colBlock,starPhysicalExtendC,rootAny_starPhysicalGlobalC,rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_starPhysicalGlobalPhysicalVertex,starPhysicalVertex,hno,h0,h1]
  · have hno := rootAny_starPhysical_internal_center_noedge p i u k
    simp [colBlock,starPhysicalExtendC,rootAny_starPhysicalGlobalC,rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_starPhysicalGlobalPhysicalVertex,starPhysicalVertex,hno]

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent

noncomputable def rootAny_starPhysicalD {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_starPhysicalInterior p i) (rootAny_starPhysicalInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

theorem rootAny_starPhysicalGlobalShift_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (hC : closedFullCluster H (starPhysicalCluster a b))
    (hgC : ∀ i : Fin 4,θ (starPhysicalCenter a b 0) (starPhysicalCenter a b i)=0)
    (hgP : ∀ k,θ (starPhysicalCenter a b (fourStarPortCenter k)) (starPhysicalPort a b k)=0) (t : ℝ) :
    rootAny_starPhysicalGlobalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>rootAny_starPhysicalD p i θ t))
      (rootAny_starPhysicalGlobalB p θ t) (rootAny_starPhysicalGlobalC p θ t) (starPhysicalCentralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold rootAny_starPhysicalGlobalShift rootAny_starPhysicalD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,rootAny_starPhysicalGlobalPhysicalVertex,rootAny_starPhysical_internal_edge_iff p i u]
      by_cases he : u=v
      · subst v; simp [IsEdge]
      · have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_starPhysicalInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
        by_cases h : IsEdge (p.part i) u.val v.val
        · have hh := (rootAny_starPhysical_internal_edge_iff p i u v.val).mpr h
          simp [h,hh]
        · have hh : ¬IsEdge H u.val v.val := fun H=>(h ((rootAny_starPhysical_internal_edge_iff p i u v.val).mp H))
          simp [h,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 6=>rootAny_starPhysicalD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := rootAny_starPhysical_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_starPhysicalInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_starPhysicalGlobalPhysicalVertex,he,hh]
  · rfl
  · rfl

  · have H' := congrFun (congrFun (starPhysical_physical_central_block_eq hC θ hθ hgC hgP t) u) v
    by_cases he : IsEdge H (starPhysicalVertex a b u) (starPhysicalVertex a b v) <;>
      simpa [rootAny_starPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_starPhysicalGlobalPhysicalVertex,
        Matrix.fromBlocks_apply₂₂,Matrix.one_apply,he] using H'

theorem rootAny_loadedStarPhysicalGlobal_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hC : closedFullCluster H (starPhysicalCluster a b))
    (hgC : ∀ i : Fin 4,θ (starPhysicalCenter a b 0) (starPhysicalCenter a b i)=0)
    (hgP : ∀ k,θ (starPhysicalCenter a b (fourStarPortCenter k)) (starPhysicalPort a b k)=0)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (starPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (starPhysicalPort a b k)) (t : ℝ) :
    loadedShift H θ W r (rootAny_starPhysicalGlobalPhysicalVertex p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>rootAny_loadedStarPhysicalD p i θ W r t))
        (rootAny_starPhysicalGlobalB p θ t) (rootAny_starPhysicalGlobalC p θ t) (starPhysicalCentralBlock t) := by
  classical
  have hcore (k : Fin 6 ⊕ Fin 4) : unloadedAt W r (rootAny_starPhysicalGlobalPhysicalVertex p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,rootAny_loadedStarPhysicalD,
        Zz105,Zz105]
      simp only [WeightedDet.weightedPhaseMatrix,rootAny_starPhysicalGlobalPhysicalVertex]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_starPhysicalInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,rootAny_starPhysical_internal_edge_iff p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 6=>rootAny_loadedStarPhysicalD p k θ W r t) u v h,Zz105]
      have he : ¬IsEdge H u.val v.val := rootAny_starPhysical_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_starPhysicalInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,rootAny_starPhysicalGlobalPhysicalVertex,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    exact congrFun (congrFun (rootAny_starPhysicalGlobalShift_fromBlocks p θ hθ hC hgC hgP t) (.inr u)) (.inr v)

theorem rootAny_loadedStarPhysicalGlobalSchur_sum {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    rootAny_starPhysicalGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_loadedStarPhysicalD p i θ W r t))⁻¹*rootAny_starPhysicalGlobalB p θ t =
      -((∑ i : Fin 6,starPhysicalLiftSector i (rootAny_loadedStarPhysicalS p i θ W r t)) : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ) := by
  classical
  have hD (i : Fin 6) : IsUnit (rootAny_loadedStarPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedStarPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [Zz279 _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_starPhysicalGlobalC_colBlock p i θ hθ t,rootAny_starPhysicalGlobalB_rowBlock p i θ t,starPhysicalExtend_sector_mul]
  rw [←starPhysicalLiftSector_neg,rootAny_loadedStarPhysicalS_eq]
  congr 1
  simp [Matrix.neg_mul]

theorem rootAny_loaded_starPhysical_full_det_factorization {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (hC : closedFullCluster H (starPhysicalCluster a b))
    (hgC : ∀ i : Fin 4,θ (starPhysicalCenter a b 0) (starPhysicalCenter a b i)=0)
    (hgP : ∀ k,θ (starPhysicalCenter a b (fourStarPortCenter k)) (starPhysicalPort a b k)=0)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u)
    (hc : ∀ k,unloadedAt W r (starPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (starPhysicalPort a b k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det =
      (∏ i : Fin 6,(rootAny_loadedStarPhysicalD p i θ W r t).det)*((1+3*t^2:ℝ):ℂ)*
        (starPhysicalTerminalSum (fun i=>rootAny_loadedStarPhysicalS p i θ W r t)+fourStarContribution t).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).submatrix
      (rootAny_starPhysicalGlobalEquiv p) (rootAny_starPhysicalGlobalEquiv p)=loadedShift H θ W r (rootAny_starPhysicalGlobalPhysicalVertex p) t := by
    rw [Zz105,Zz105]
    ext u v
    have hh : (rootAny_starPhysicalGlobalEquiv p u).val=rootAny_starPhysicalGlobalPhysicalVertex p u := rfl
    have hh' : (rootAny_starPhysicalGlobalEquiv p v).val=rootAny_starPhysicalGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(rootAny_starPhysicalGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (rootAny_starPhysicalGlobalEquiv p),hg',
    rootAny_loadedStarPhysicalGlobal_fromBlocks p θ hθ hC hgC hgP W r hc hport t]
  have hD (i : Fin 6) : IsUnit (rootAny_loadedStarPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedStarPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (Zz037 _ hD),Zz069,
    rootAny_loadedStarPhysicalGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,starPhysicalCentralBlock_eliminate]
  ring

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder

/-- Coincident actual original exterior neighbors force equality of both
diagonal increments and the cross modulus, not merely a generic PSD
inequality. This is the essential star's positive middle-sector mass. -/
theorem starCoincident_exact_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (he : e 0=e 1) (z : Fin 2 → ℂ) (hm : ∀ i,‖z i‖=1) :
    let D := weightedShift A r t
    let d := dataOf D.det.re (effectiveSector e z D t)
    d.α=d.b ∧ d.β=d.b ∧ 0≤ d.b ∧ d.b≤ t^2 := by
  dsimp only
  let D := weightedShift A r t
  let P := D⁻¹.submatrix e e
  have E : effectiveSector e z D t=gramSector P z (t^2) := by
    ext i j
    rw [Zz078]
    rfl
  have H := Zz399 A r (fun i=>by linarith [hr i]) color s hA hz t (e 0)
  have hpos : 0 ≤ D⁻¹ (e 0) (e 0) := H
  obtain ⟨hre,him⟩ := RCLike.nonneg_iff.mp hpos
  have hre' : 0≤(D⁻¹ (e 0) (e 0)).re := hre
  have hreal : D⁻¹ (e 0) (e 0) = (((D⁻¹ (e 0) (e 0)).re:ℝ):ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hnorm : ‖D⁻¹ (e 0) (e 0)‖ = (D⁻¹ (e 0) (e 0)).re := by
    calc
      _ = ‖(((D⁻¹ (e 0) (e 0)).re:ℝ):ℂ)‖ := congrArg norm hreal
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg hre']
  have G0 := gramSector_diag P z (t^2) hm 0
  have G1 := gramSector_diag P z (t^2) hm 1
  have Gn := gramSector_norm P z (t^2) (sq_nonneg t) hm 0 1
  have hb := Zz396 A r hr color s hA hz t e z hm
  change (effectiveSector e z D t 0 0).re=‖effectiveSector e z D t 0 1‖ ∧
    (effectiveSector e z D t 1 1).re=‖effectiveSector e z D t 0 1‖ ∧
    0≤‖effectiveSector e z D t 0 1‖ ∧ ‖effectiveSector e z D t 0 1‖≤ t^2
  refine ⟨?_,?_,norm_nonneg _,hb⟩
  · rw [E,G0,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · rw [E,G1,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003
open Astra2.BenzenoidFourAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

def rootAny_starPhysicalNextSameColor {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6)
    (j : Fin 2) : {v : rootAny_starPhysicalInterior p i // ¬v.val.2.2≠true} :=
  ⟨rootAny_starPhysicalNextInside p i j,fun h=>h (starPhysicalNext_color a b i j)⟩

lemma rootAny_starPhysicalNextSameColor_inj {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (hi : i.val%2=0) :
    Function.Injective (rootAny_starPhysicalNextSameColor p i) := by
  intro j k h
  exact rootAny_starPhysicalNextInside_injective p i hi (congrArg Subtype.val h)

/-- Every distinct physical same-colour pair has precisely the true
half-modulus bound and PSD gap used in the Fourier certificate. -/
theorem rootAny_loadedStarPhysicalEven_valid {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (hi : i.val%2=0)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStarPhysicalS p i θ W r t).PosSemidef ∧
      (dataOf (rootAny_loadedStarPhysicalD p i θ W r t).det.re
        (rootAny_loadedStarPhysicalS p i θ W r t)).Valid (t^2) := by
  exact Zz401 (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_starPhysicalInterior p i=>u.val.2.2) true
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_starPhysicalNextSameColor p i) (rootAny_starPhysicalNextSameColor_inj p i hi)
    (rootAny_starPhysicalZ p i θ) (fun j=>phaseZ_norm θ _ _)

/-- The three true coincident inward ports yield an exact rank-one
mass, not a looser PSD surrogate. -/
theorem rootAny_loadedStarPhysicalOdd_valid {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (hi : i.val%2=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStarPhysicalS p i θ W r t).PosSemidef ∧
      let d := dataOf (rootAny_loadedStarPhysicalD p i θ W r t).det.re
        (rootAny_loadedStarPhysicalS p i θ W r t)
      d.α=d.b ∧ d.β=d.b ∧ 0 ≤ d.b ∧ d.b ≤ t^2 := by
  let e := rootAny_starPhysicalNextSameColor p i
  constructor
  · exact Zz390 (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_starPhysicalInterior p i=>u.val.2.2) true
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t e (rootAny_starPhysicalZ p i θ)
  · exact starCoincident_exact_mass (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_starPhysicalInterior p i=>u.val.2.2) true
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
      (rootAny_starPhysicalNextInside p i) (rootAny_starPhysicalNextInside_coincident p i hi)
      (rootAny_starPhysicalZ p i θ) (fun j=>phaseZ_norm θ _ _)

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003
open Astra2.BenzenoidFourAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem rootAny_loadedStarPhysicalOdd_zero_shape {H : Finset Cell} {a b : ℤ}
    (p : Zz009 (starPhysicalRoot a b) H) (i : Fin 6) (hi : i.val%2=1)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v) (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    PositiveSameShape (rootAny_loadedStarPhysicalS p i (fun _ _=>0) W r t)
      (dataOf (rootAny_loadedStarPhysicalD p i (fun _ _=>0) W r t).det.re
        (rootAny_loadedStarPhysicalS p i (fun _ _=>0) W r t)) 0 := by
  have hp := (rootAny_loadedStarPhysicalOdd_valid p i hi (fun _ _=>0) (by simp) W hW r hr t).1
  apply positive_same_shape_zero _ _ hp
  convert weighted_coincident_port_zero_cross_nonneg
    (loadedAdj (p.part i) (fun _ _=>0) W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_starPhysicalInterior p i=>u.val.2.2) true
    (loadedAdj_hermitian _ _ (by simp) W hW _) (loadedAdj_same_color _ _ W _) t
    (rootAny_starPhysicalNextInside p i) (rootAny_starPhysicalNextInside_coincident p i hi) using 1
  unfold rootAny_loadedStarPhysicalS rootAny_loadedStarPhysicalD rootAny_starPhysicalZ
  simp [phaseZ,loadedShift]

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.Zz001.Geometry.Zz007
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent
def starPhysicalTerminalSelector (i : Fin 6) : Matrix (Fin 2) (Fin 6) ℂ :=
  fun j k => if k=starPhysicalEnds i j then 1 else 0

/-- A single genuine two-terminal Gram representation for every
sector. Injectivity of the actual port map makes only nine membership
cases necessary, instead of enumerating all sixty-four physical entries. -/
lemma starPhysical_terminal_lift_gram (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    starPhysicalTerminalLift i T=(starPhysicalTerminalSelector i)ᴴ*T*(starPhysicalTerminalSelector i) := by
  have hF (j : Fin 6) (k : Fin 2) :
      (starPhysicalTerminalSelector i)ᴴ j k=(if j=starPhysicalEnds i k then 1 else 0) := by
    change star (if j=starPhysicalEnds i k then (1:ℂ) else 0)=(if j=starPhysicalEnds i k then 1 else 0)
    split_ifs <;> simp
  have hne : starPhysicalEnds i 0 ≠ starPhysicalEnds i 1 :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (starPhysicalEnds_injective i h)
  ext j k
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hF]
  by_cases hj0 : j=starPhysicalEnds i 0
  · have hj1 : j≠starPhysicalEnds i 1 := fun h=>hne (hj0.symm.trans h)
    by_cases hk0 : k=starPhysicalEnds i 0
    · have hk1 : k≠starPhysicalEnds i 1 := fun h=>hne (hk0.symm.trans h)
      simp [starPhysicalTerminalSelector,starPhysicalTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · by_cases hk1 : k=starPhysicalEnds i 1 <;>
        simp [starPhysicalTerminalSelector,starPhysicalTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
  · by_cases hj1 : j=starPhysicalEnds i 1
    · by_cases hk0 : k=starPhysicalEnds i 0
      · have hk1 : k≠starPhysicalEnds i 1 := fun h=>hne (hk0.symm.trans h)
        simp [starPhysicalTerminalSelector,starPhysicalTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
      · by_cases hk1 : k=starPhysicalEnds i 1 <;>
          simp [starPhysicalTerminalSelector,starPhysicalTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · simp [starPhysicalTerminalSelector,starPhysicalTerminalLift,hj0,hj1]

lemma starPhysical_lift_psd (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (starPhysicalTerminalLift i T).PosSemidef := by
  rw [starPhysical_terminal_lift_gram]
  exact hT.conjTranspose_mul_mul_same (starPhysicalTerminalSelector i)

noncomputable def starPhysicalLoadCore (t : ℝ) (S : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  1+(∑ i,starPhysicalTerminalLift i (S i))+fourStarContribution t

theorem starPhysicalLoadCore_minus_one_psd (t : ℝ) (S : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) : (starPhysicalLoadCore t S-1).PosSemidef := by
  have Hset (u : Finset (Fin 6)) : (∑ i∈u,starPhysicalTerminalLift i (S i)).PosSemidef := by
    classical
    induction u using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 6) (Fin 6) ℂ).PosSemidef)
    | @insert i u hi ih =>
      rw [Finset.sum_insert hi]
      exact (starPhysical_lift_psd i (S i) (hS i)).add ih
  have H : (∑ i,starPhysicalTerminalLift i (S i)).PosSemidef := Hset Finset.univ
  have he : starPhysicalLoadCore t S-1= (∑ i,starPhysicalTerminalLift i (S i))+fourStarContribution t := by
    unfold starPhysicalLoadCore
    abel
  rw [he]
  exact H.add (fourStarContribution_psd t)

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators

def starPhysicalComplement (i : Fin 6) : Fin 4 → Fin 6 :=
  ![![2,3,4,5],![0,3,4,5],![0,1,4,5],![0,1,2,5],![0,1,2,3],![1,2,3,4]] i

lemma starPhysicalComplement_injective (i : Fin 6) : Function.Injective (starPhysicalComplement i) := by
  fin_cases i <;> decide

def starPhysicalOutsideIndex (i : Fin 6) : Fin 2⊕Fin 4 → Fin 6 :=
  Sum.elim (starPhysicalEnds i) (starPhysicalComplement i)

lemma starPhysicalOutsideIndex_bijective (i : Fin 6) : Function.Bijective (starPhysicalOutsideIndex i) := by
  fin_cases i <;> decide

noncomputable def starPhysicalOutsideEquiv (i : Fin 6) : (Fin 2⊕Fin 4)≃Fin 6 :=
  Equiv.ofBijective _ (starPhysicalOutsideIndex_bijective i)

def starPhysicalOutsideA (O : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) :=
  O.submatrix (starPhysicalEnds i) (starPhysicalEnds i)
def starPhysicalOutsideB (O : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) :=
  O.submatrix (starPhysicalEnds i) (starPhysicalComplement i)
def starPhysicalOutsideC (O : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) :=
  O.submatrix (starPhysicalComplement i) (starPhysicalEnds i)
def starPhysicalOutsideD (O : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) :=
  O.submatrix (starPhysicalComplement i) (starPhysicalComplement i)

noncomputable def starPhysicalOutsideLoad (O : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) :=
  starPhysicalOutsideA O i-1-starPhysicalOutsideB O i*(starPhysicalOutsideD O i)⁻¹*starPhysicalOutsideC O i

lemma starPhysical_lift_reindex (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (starPhysicalTerminalLift i T).submatrix (starPhysicalOutsideEquiv i) (starPhysicalOutsideEquiv i)=
      Matrix.fromBlocks T (0 : Matrix (Fin 2) (Fin 4) ℂ) 0 0 := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma starPhysical_outside_reindex (O : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) :
    O.submatrix (starPhysicalOutsideEquiv i) (starPhysicalOutsideEquiv i)=
    Matrix.fromBlocks (starPhysicalOutsideA O i) (starPhysicalOutsideB O i) (starPhysicalOutsideC O i) (starPhysicalOutsideD O i) := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> rfl

theorem starPhysical_outside_det_factor (O : Matrix (Fin 6) (Fin 6) ℂ)
    (i : Fin 6) (hd : IsUnit (starPhysicalOutsideD O i).det)
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+starPhysicalTerminalLift i T).det=
      (starPhysicalOutsideD O i).det*(1+T+starPhysicalOutsideLoad O i).det := by
  letI : Invertible (starPhysicalOutsideD O i) := Matrix.invertibleOfIsUnitDet _ hd
  rw [←Matrix.det_submatrix_equiv_self (starPhysicalOutsideEquiv i)]
  have he : (O+starPhysicalTerminalLift i T).submatrix (starPhysicalOutsideEquiv i) (starPhysicalOutsideEquiv i)=
      O.submatrix (starPhysicalOutsideEquiv i) (starPhysicalOutsideEquiv i)+
        (starPhysicalTerminalLift i T).submatrix (starPhysicalOutsideEquiv i) (starPhysicalOutsideEquiv i) := by rfl
  rw [he,starPhysical_outside_reindex,starPhysical_lift_reindex,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  congr 2
  unfold starPhysicalOutsideLoad
  abel

/-- The selected four other actual ports have positive definite
block D, and removing them yields a positive two-port outside load. -/
theorem starPhysical_outsideD_posDef (O : Matrix (Fin 6) (Fin 6) ℂ)
    (i : Fin 6) (hK : (O-1).PosSemidef) : (starPhysicalOutsideD O i).PosDef := by
  have H := (Matrix.PosDef.one : (1:Matrix (Fin 6) (Fin 6) ℂ).PosDef).add_posSemidef hK
  have e : (1:Matrix (Fin 6) (Fin 6) ℂ)+(O-1)=O := by abel
  rw [e] at H
  exact H.submatrix (e:=starPhysicalComplement i) (starPhysicalComplement_injective i)

theorem starPhysical_outside_load_psd (O : Matrix (Fin 6) (Fin 6) ℂ)
    (i : Fin 6) (hK : (O-1).PosSemidef) : (starPhysicalOutsideLoad O i).PosSemidef := by
  classical
  have hO' := (Matrix.PosDef.one : (1:Matrix (Fin 6) (Fin 6) ℂ).PosDef).add_posSemidef hK
  have hO : O.IsHermitian := by
    have e : (1:Matrix (Fin 6) (Fin 6) ℂ)+ (O-1)=O := by abel
    rw [e] at hO'
    exact hO'.isHermitian
  let A := starPhysicalOutsideA O i
  let B := starPhysicalOutsideB O i
  let C := starPhysicalOutsideC O i
  let D := starPhysicalOutsideD O i
  have hD := starPhysical_outsideD_posDef O i hK
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)
  have hc : C=Bᴴ := by
    ext j k
    exact (hO.apply (starPhysicalComplement i j) (starPhysicalEnds i k)).symm
  let F : Matrix (Fin 2⊕Fin 4) (Fin 2⊕Fin 4) ℂ :=
    Matrix.diagonal (Sum.elim (fun _=>0) (fun _=>1))
  have hF : F.PosSemidef := Matrix.PosSemidef.diagonal (fun j=>by rcases j with j|j <;> simp [F])
  let E := starPhysicalOutsideEquiv i
  have H := (hK.submatrix E).add hF
  have he : (O-1).submatrix E E+F = Matrix.fromBlocks (A-1) B Bᴴ D := by
    ext j k
    have hOe := starPhysical_outside_reindex O i
    have h := congrFun (congrFun hOe j) k
    change O (E j) (E k) = Matrix.fromBlocks A B C D j k at h
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,E.injective.eq_iff,h]
    rcases j with j|j <;> rcases k with k|k <;>
      simp [F,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂,Matrix.diagonal_apply,Matrix.sub_apply,Matrix.one_apply,hc] <;> ring
  rw [he] at H
  have G := (Matrix.PosDef.fromBlocks₂₂ (A-1) B hD).mp H
  change (A-1-B*D⁻¹*C).PosSemidef
  rw [hc]
  exact G

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz002 Astra2.Zz003 Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- At the even root, the genuine zero sector has negative cross
entry, so its physical outside load aligns positively. At the odd
root the inward vertex is shared, so the outside aligns negatively. -/
noncomputable def alignedStarPhysicalOutside (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
  if i.val%2=0 then alignedSamePort T else alignedNegativePort T

theorem starPhysical_load_alignment (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.PosSemidef) (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,R.PosSemidef ∧
      dataOf d R=dataOf d S ∧ (1+S+alignedStarPhysicalOutside i T).det=(1+R+T).det := by
  by_cases hi : i.val%2=0
  · obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := Zz023 T hT.isHermitian
    exact ⟨Qᴴ*S*Q,hS.conjTranspose_mul_mul_same Q,hdata _ _,by simpa [alignedStarPhysicalOutside,hi] using hdet S⟩
  · obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_negative_port_similarity T hT.isHermitian
    exact ⟨Qᴴ*S*Q,hS.conjTranspose_mul_mul_same Q,hdata _ _,by simpa [alignedStarPhysicalOutside,hi] using hdet S⟩

noncomputable def starPhysicalLoadScore (t : ℝ) (d : Fin 6→ℝ) (S : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) :=
  (∏ j,d j)*(starPhysicalLoadCore t S).det.re

lemma starPhysical_lift_update (t : ℝ) (S : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 6) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    starPhysicalLoadCore t (Function.update S i R)=
      starPhysicalLoadCore t (Function.update S i 0)+starPhysicalTerminalLift i R := by
  classical
  have hf (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ j,starPhysicalTerminalLift j (Function.update S i X j)=
        (∑ j∈Finset.univ.erase i,starPhysicalTerminalLift j (S j))+starPhysicalTerminalLift i X := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hzero : starPhysicalTerminalLift i 0 = 0 := by
    ext j k
    simp [starPhysicalTerminalLift]
  unfold starPhysicalLoadCore
  rw [hf R,hf 0,hzero]
  abel

theorem starPhysical_replace_one (t : ℝ) (i : Fin 6)
    (d d' : Fin 6→ℝ) (S S' : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hd : ∀ j,0 ≤ d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedStarPhysicalOutside i T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,R.PosSemidef ∧ dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      starPhysicalLoadScore t d S ≤ starPhysicalLoadScore t (Function.update d i (d' i)) (Function.update S i R) := by
  classical
  let O := starPhysicalLoadCore t (Function.update S i 0)
  have hO (j : Fin 6) : (Function.update S i 0 j).PosSemidef := by
    by_cases h : j=i
    · subst j;simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
    · simpa [Function.update,h] using hS j
  have hK : (O-1).PosSemidef := starPhysicalLoadCore_minus_one_psd t _ hO
  have hdO : 0<(starPhysicalOutsideD O i).det := (starPhysical_outsideD_posDef O i hK).det_pos
  have hD : IsUnit (starPhysicalOutsideD O i).det := isUnit_iff_ne_zero.mpr (ne_of_gt hdO)
  let T := starPhysicalOutsideLoad O i
  have hT : T.PosSemidef := starPhysical_outside_load_psd O i hK
  obtain ⟨R,hR,hdata,hdet⟩ := starPhysical_load_alignment i T hT (d' i) (S' i) (hS' i)
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hsplit : starPhysicalLoadCore t S=O+starPhysicalTerminalLift i (S i) := by
    simpa [Function.update_eq_self,O] using starPhysical_lift_update t S i (S i)
  have hsplit' : starPhysicalLoadCore t Ss=O+starPhysicalTerminalLift i R :=
    starPhysical_lift_update t S i R
  let z := (starPhysicalOutsideD O i).det
  have hz : 0 ≤ z.re := (RCLike.pos_iff.mp hdO).1.le
  have hzi : z.im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (starPhysicalLoadCore t S).det.re=z.re*(1+S i+T).det.re := by
    rw [hsplit,starPhysical_outside_det_factor O i hD]
    change (z*(1+S i+T).det).re=_
    simp [Complex.mul_re,hzi]
  have hf' : (starPhysicalLoadCore t Ss).det.re=z.re*(1+S' i+alignedStarPhysicalOutside i T).det.re := by
    rw [hsplit',starPhysical_outside_det_factor O i hD]
    change (z*(1+R+T).det).re=_
    rw [←hdet]
    simp [Complex.mul_re,hzi]
  have hprod (f : Fin 6→ℝ) (v : ℝ) :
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
  have hP : 0 ≤ ∏ j∈Finset.univ.erase i,d j := Finset.prod_nonneg (fun _ _=>hd _)
  refine ⟨R,hR,hdata,?_⟩
  change (∏ j,d j)*(starPhysicalLoadCore t S).det.re ≤ (∏ j,ds j)*(starPhysicalLoadCore t Ss).det.re
  rw [hpd,hpds,hf,hf']
  have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hz)
  calc
    _=((∏ j∈Finset.univ.erase i,d j)*z.re)*(d i*(1+S i+T).det.re) := by ring
    _ ≤ ((∏ j∈Finset.univ.erase i,d j)*z.re)*
        (d' i*(1+S' i+alignedStarPhysicalOutside i T).det.re) := H
    _=_ := by ring

end Astra2.Zz001.Geometry.Zz007
end

end ClusterBaseC
