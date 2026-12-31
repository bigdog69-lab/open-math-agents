import BaseCPart8

namespace ClusterBaseC


section

namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators

/-- After all six true sector comparisons, the replaced sectors have
exactly their target scalar data. Their actual retained phases are
not assumed to be simultaneously optimal until the separate alignment. -/
theorem starPhysical_replace_all_rotated (t : ℝ)
    (d d' : Fin 6→ℝ) (S S' : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hd : ∀ j,0 ≤ d j) (hd' : ∀ j,0 ≤ d' j)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),T.PosSemidef→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedStarPhysicalOutside i T).det.re) :
    ∃ R : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j,(R j).PosSemidef) ∧
      (∀ j,dataOf (d' j) (R j)=dataOf (d' j) (S' j)) ∧
      starPhysicalLoadScore t d S ≤ starPhysicalLoadScore t d' R := by
  classical
  have hex (J : Finset (Fin 6)) :
      ∃ (e : Fin 6→ℝ) (R : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j,0 ≤ e j) ∧ (∀ j,(R j).PosSemidef) ∧
        (∀ j∈J,e j=d' j ∧ dataOf (e j) (R j)=dataOf (d' j) (S' j)) ∧
        (∀ j∉J,e j=d j ∧ R j=S j) ∧
        starPhysicalLoadScore t d S ≤ starPhysicalLoadScore t e R := by
    induction J using Finset.induction_on with
    | empty => exact ⟨d,S,hd,hS,by simp,fun _ _=>⟨rfl,rfl⟩,le_rfl⟩
    | @insert k J hk ih =>
      obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := ih
      have hm (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
          e k*(1+R k+T).det.re ≤ d' k*(1+S' k+alignedStarPhysicalOutside k T).det.re := by
        obtain ⟨hed,hRs⟩ := hnot k hk
        rw [hed,hRs]
        exact hmid k T hT
      obtain ⟨A,hA,hdata,hcomp⟩ :=
        starPhysical_replace_one t k e d' R S' hR hS' he hm
      let e' := Function.update e k (d' k)
      let R' := Function.update R k A
      refine ⟨e',R',?_,?_,?_,?_,hscore.trans hcomp⟩
      · intro j
        by_cases h : j=k
        · subst j;simpa [e'] using hd' k
        · simpa [e',Function.update,h] using he j
      · intro j
        by_cases h : j=k
        · subst j;simpa [R'] using hA
        · simpa [R',Function.update,h] using hR j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact ⟨by simp [e'],by simpa [e',R'] using hdata⟩
        · have h : j≠k := fun hh=>hk (hh ▸ hj)
          simpa [e',R',Function.update,h] using hJ j hj
      · intro j hj
        have h : j≠k := fun hh=>hj (Finset.mem_insert.mpr (Or.inl hh))
        have hn : j∉J := fun hmem=>hj (Finset.mem_insert_of_mem hmem)
        simpa [e',R',Function.update,h] using hnot j hn
  obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := hex Finset.univ
  have hed : e=d' := funext (fun j=>(hJ j (Finset.mem_univ _)).1)
  have hdata (i : Fin 6) : dataOf (e i) (R i)=dataOf (d' i) (S' i) :=
    (hJ i (Finset.mem_univ _)).2
  subst e
  exact ⟨R,hR,hdata,hscore⟩
end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
def starSparseMatrix (d u l : Fin 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![d 0, u 0, 0, 0, 0, l 5;
    l 0, d 1, u 1, 0, 0, 0;
    0, l 1, d 2, u 2, 0, 0;
    0, 0, l 2, d 3, u 3, 0;
    0, 0, 0, l 3, d 4, u 4;
    u 5, 0, 0, 0, l 4, d 5]
end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Add one constant scalar to every entry of precisely the selected rows. -/
def starAddRows (A : Matrix ι ι R) (s : Finset ι) (c : R) : Matrix ι ι R :=
  fun i j => A i j + if i ∈ s then c else 0

lemma starAddRows_nil (A : Matrix ι ι R) (c : R) : starAddRows A ∅ c = A := by
  ext i j
  simp [starAddRows]

lemma starAddRows_insert (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    starAddRows A (insert j s) c =
      (starAddRows A s c).updateRow j ((starAddRows A s c) j + c • (fun _ => 1)) := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [starAddRows,hj,Matrix.updateRow,Function.update,smul_eq_mul]
  · simp [starAddRows,h,Matrix.updateRow,Function.update,smul_eq_mul]

lemma starAddRows_constant_unchanged (A : Matrix ι ι R) (s : Finset ι) (i : ι) (c : R)
    (hi : i ∉ s) (hA : A i = fun _ => 1) : (starAddRows A s c).det = A.det := by
  induction s using Finset.induction_on with
  | empty => rw [starAddRows_nil]
  | insert j s hj ih =>
    have his : i ∉ s := fun hs => hi (Finset.mem_insert_of_mem hs)
    have hji : j ≠ i := by
      intro e
      apply hi
      rw [←e]
      exact Finset.mem_insert_self j s
    have Hrow : (starAddRows A s c) i = fun _ => 1 := by
      funext k
      simp [starAddRows,his,congrFun hA k]
    rw [starAddRows_insert A s j c hj,←Hrow,
      Matrix.det_updateRow_add_smul_self _ hji c,ih his]

lemma starAddRows_replace_comm (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    (starAddRows A s c).updateRow j (fun _ => 1) =
      starAddRows (A.updateRow j (fun _ => 1)) s c := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [starAddRows,hj,Matrix.updateRow,Function.update]
  · simp [starAddRows,h,Matrix.updateRow,Function.update]

/-- Universal rank-one determinant identity without any invertibility
hypothesis, obtained by genuine determinant multilinearity. -/
theorem starAddRows_det (A : Matrix ι ι R) (s : Finset ι) (c : R) :
    (starAddRows A s c).det =
      A.det+c*∑ i ∈ s, (A.updateRow i (fun _ => 1)).det := by
  induction s using Finset.induction_on with
  | empty => simp [starAddRows_nil]
  | insert j s hj ih =>
    rw [starAddRows_insert A s j c hj,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,
      Matrix.det_updateRow_smul,starAddRows_replace_comm A s j c hj]
    have H := starAddRows_constant_unchanged (A.updateRow j (fun _ => 1)) s j c hj (by simp)
    rw [H,ih,Finset.sum_insert hj]
    ring

def starConstMatrix (c : R) : Matrix ι ι R := fun _ _ => c

/-- All-row rank-one update, valid also for the singular sparse base. -/
theorem starRankOne_det (A : Matrix ι ι R) (c : R) :
    (A + starConstMatrix c).det =
      A.det+c*∑ i, (A.updateRow i (fun _ => 1)).det := by
  have E : A + starConstMatrix c = starAddRows A Finset.univ c := by
    ext i j
    simp [starAddRows,starConstMatrix,Matrix.add_apply]
  rw [E,starAddRows_det]

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.Zz001 Astra2.Zz004

/-- Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/-- Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/-- Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤ n) (hp : 0≤ p) (hc : 0≤ c)
    (hw : 0≤ w) (h : n≤ c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.Zz001 Astra2.Zz004

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤ v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.Zz004 Matrix
open scoped Matrix BigOperators

/-- Exact six-port cyclic diagonal: endpoint pairs (0,1),(2,3),(4,5),
and coincident middle sectors (1,2),(3,4),(5,0). -/
noncomputable def starNormalizedDiag (d : StarScalarData) : Fin 6 → ℂ :=
  ![1+(d.v 0:ℂ)*(1+(d.v 1:ℂ)+(d.v 12:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 2:ℂ)+(d.v 10:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 3:ℂ)+(d.v 10:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 4:ℂ)+(d.v 11:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 5:ℂ)+(d.v 11:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 6:ℂ)+(d.v 12:ℂ))]

noncomputable def starNormalizedEdges (d : StarScalarData) (θ : Fin 6 → ℝ) : Fin 6 → ℂ :=
  ![(d.v 0:ℂ)*(1-(d.v 7:ℂ)*phase (θ 0)),
    (d.v 0:ℂ)*(d.v 10:ℂ)*phase (θ 1),
    (d.v 0:ℂ)*(1-(d.v 8:ℂ)*phase (θ 2)),
    (d.v 0:ℂ)*(d.v 11:ℂ)*phase (θ 3),
    (d.v 0:ℂ)*(1-(d.v 9:ℂ)*phase (θ 4)),
    (d.v 0:ℂ)*(d.v 12:ℂ)*phase (θ 5)]

noncomputable def starNormalizedBase (d : StarScalarData) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  starSparseMatrix (starNormalizedDiag d) (starNormalizedEdges d θ) (starNormalizedEdges d (-θ))

noncomputable def starNormalizedCore (d : StarScalarData) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  starNormalizedBase d θ + starConstMatrix (-(d.v 0:ℂ)^2/(1+3*(d.v 0:ℂ)))

/-- The exact denominator-cleared six-port gap is the difference of the
two sparse cyclic determinants and six actual row-replacement
determinants, with no residual rank-one powers or inverse assumptions. -/
theorem starNormalizedCore_gap_sparse (d : StarScalarData) (θ : Fin 6 → ℝ) :
    (1+3*(d.v 0:ℂ))*((starNormalizedCore d 0).det-(starNormalizedCore d θ).det) =
      (1+3*(d.v 0:ℂ))*((starNormalizedBase d 0).det-(starNormalizedBase d θ).det)-
      (d.v 0:ℂ)^2*(∑ i, ((starNormalizedBase d 0).updateRow i (fun _ => 1)).det -
        ∑ i, ((starNormalizedBase d θ).updateRow i (fun _ => 1)).det) := by
  have hr : 0 < 1+3*d.v 0 := by linarith [d.nonneg 0]
  have h : (1+3*(d.v 0:ℂ)) ≠ 0 := by
    exact_mod_cast hr.ne'
  unfold starNormalizedCore
  rw [starRankOne_det,starRankOne_det]
  field_simp [h] <;> ring

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.Zz001

/-- Instantiation of all normalized scalar variables from three genuine
distinct same-colour endpoint-sector cones and three coincident
middle masses. No auxiliary cone beyond the actual weighted sectors. -/
noncomputable def starOfSectors (X : ℝ) (s : Fin 3 → SectorData) (m : Fin 3 → ℝ)
    (hX : 0 < X) (hs : ∀ i, (s i).Valid X) (hm0 : ∀ i, 0 ≤ m i) (hm1 : ∀ i, m i ≤ X) :
    StarScalarData := by
  let a (i : Fin 3) := (s i).α/X
  let b (i : Fin 3) := (s i).β/X
  let e (i : Fin 3) := (s i).b/X
  let g (i : Fin 3) := m i/X
  let p (i : Fin 3) := a i*b i-(e i)^2
  have ha (i : Fin 3) : 0≤ a i := div_nonneg (hs i).2.1 hX.le
  have hb (i : Fin 3) : 0≤ b i := div_nonneg (hs i).2.2.1 hX.le
  have he (i : Fin 3) : 0≤ e i := div_nonneg (hs i).2.2.2.1 hX.le
  have hg (i : Fin 3) : 0≤ g i := div_nonneg (hm0 i) hX.le
  have he1 (i : Fin 3) : e i≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [(hs i).2.2.2.2.1]
  have hg1 (i : Fin 3) : g i≤1 := (div_le_iff₀ hX).mpr (by simpa using hm1 i)
  have hp (i : Fin 3) : 0≤ p i := by
    unfold p a b e
    rw [div_mul_div_comm,div_pow,pow_two X]
    apply sub_nonneg.mpr
    exact (div_le_div_iff_of_pos_right (mul_pos hX hX)).mpr (hs i).2.2.2.2.2.2.2
  refine ⟨![X,a 0,b 0,a 1,b 1,a 2,b 2,e 0,e 1,e 2,g 0,g 1,g 2,p 0,p 1,p 2],
    ?_,he1 0,he1 1,he1 2,hg1 0,hg1 1,hg1 2⟩
  intro i
  fin_cases i
  · exact hX.le
  · exact ha 0
  · exact hb 0
  · exact ha 1
  · exact hb 1
  · exact ha 2
  · exact hb 2
  · exact he 0
  · exact he 1
  · exact he 2
  · exact hg 0
  · exact hg 1
  · exact hg 2
  · exact hp 0
  · exact hp 1
  · exact hp 2

/-- The three PSD substitutions are exact physical identities, not just
a set of independent nonnegative variables. -/
theorem starOfSectors_psd (X : ℝ) (s : Fin 3 → SectorData) (m : Fin 3 → ℝ)
    (hX : 0 < X) (hs : ∀ i,(s i).Valid X) (hm0 : ∀ i,0≤ m i) (hm1 : ∀ i,m i≤ X) :
    let d := starOfSectors X s m hX hs hm0 hm1
    d.v 1*d.v 2=d.v 13+(d.v 7)^2 ∧
    d.v 3*d.v 4=d.v 14+(d.v 8)^2 ∧
    d.v 5*d.v 6=d.v 15+(d.v 9)^2 := by
  dsimp [starOfSectors]
  constructor
  · ring
  · constructor <;> ring

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix BigOperators

/-- Actual six sector increments in physical cyclic order: the three
same-center endpoint sectors have negative real coupling; three
coincident-neighbor sectors have positive coupling and equal diagonals. -/
noncomputable def starPhysicalSectors (s : Fin 3 → SectorData) (m : Fin 3 → ℝ)
    (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![((s 0).α+m 2:ℝ), -((s 0).b:ℂ)*phase (θ 0),0,0,0,(m 2:ℂ)*phase (-θ 5);
    -((s 0).b:ℂ)*phase (-θ 0),((s 0).β+m 0:ℝ),(m 0:ℂ)*phase (θ 1),0,0,0;
    0,(m 0:ℂ)*phase (-θ 1),((s 1).α+m 0:ℝ),-((s 1).b:ℂ)*phase (θ 2),0,0;
    0,0,-((s 1).b:ℂ)*phase (-θ 2),((s 1).β+m 1:ℝ),(m 1:ℂ)*phase (θ 3),0;
    0,0,0,(m 1:ℂ)*phase (-θ 3),((s 2).α+m 1:ℝ),-((s 2).b:ℂ)*phase (θ 4);
    (m 2:ℂ)*phase (θ 5),0,0,0,-((s 2).b:ℂ)*phase (-θ 4),((s 2).β+m 2:ℝ)]

/-- Identification of the normalized scalar star with the genuine
six-port Schur core, without changing its original physical entries. -/
theorem starPhysicalCore_eq (t : ℝ) (ht : 0 < t^2)
    (s : Fin 3 → SectorData) (m : Fin 3 → ℝ) (θ : Fin 6 → ℝ)
    (hs : ∀ i,(s i).Valid (t^2)) (hm0 : ∀ i,0 ≤ m i) (hm1 : ∀ i,m i ≤ t^2) :
    1+starPhysicalSectors s m θ+fourStarContribution t =
      starNormalizedCore (starOfSectors (t^2) s m ht hs hm0 hm1) θ := by
  rw [fourStarContribution_rank]
  have h : (t:ℂ)^2 ≠ 0 := by exact_mod_cast ht.ne'
  have h' : (t:ℂ) ≠ 0 := fun e=>h (by simp [e])
  have hd : (1+3*(t:ℂ)^2)≠0 := fourStarDen_ne t
  have hd' : (1+(t:ℂ)^2*3)≠0 := by rw [mul_comm ((t:ℂ)^2) 3]; exact hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starPhysicalSectors,starGroupMatrix,starOnesMatrix,fourStarPortGroup,
      starNormalizedCore,starNormalizedBase,starNormalizedDiag,starNormalizedEdges,starSparseMatrix,starConstMatrix,
      starOfSectors,starK,Matrix.add_apply,Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply] <;>
    push_cast <;> field_simp [h,h',hd,hd'] <;> ring

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.BenzenoidFourAdjacent
open Astra2.Zz003 Matrix
open scoped Matrix ComplexOrder BigOperators

noncomputable def starPhysicalEvenSector (s : SectorData) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s.α:ℂ),-(s.b:ℂ)*phase φ;-(s.b:ℂ)*phase (-φ),(s.β:ℂ)]

noncomputable def starPhysicalOddSector (m φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(m:ℂ),(m:ℂ)*phase φ;(m:ℂ)*phase (-φ),(m:ℂ)]

noncomputable def starPhysicalSectorModel (s : Fin 3 → SectorData) (m : Fin 3 → ℝ)
    (θ : Fin 6 → ℝ) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![starPhysicalEvenSector (s 0) (θ 0),starPhysicalOddSector (m 0) (θ 1),
    starPhysicalEvenSector (s 1) (θ 2),starPhysicalOddSector (m 1) (θ 3),
    starPhysicalEvenSector (s 2) (θ 4),starPhysicalOddSector (m 2) (θ 5)]

lemma starPhysicalEvenSector_eq (S : Matrix (Fin 2) (Fin 2) ℂ) (s : SectorData) (φ : ℝ)
    (h : SameShape S s φ) : S=starPhysicalEvenSector s φ := by
  obtain ⟨h0,h1,h01,h10⟩:=h
  ext i j;fin_cases i <;> fin_cases j <;> simp [starPhysicalEvenSector,h0,h1,h01,h10]

lemma starPhysicalOddSector_eq (S : Matrix (Fin 2) (Fin 2) ℂ) (s : SectorData) (φ : ℝ)
    (ha : s.α=s.b) (hb : s.β=s.b) (h : PositiveSameShape S s φ) :
    S=starPhysicalOddSector s.b φ := by
  obtain ⟨h0,h1,h01,h10⟩:=h
  ext i j;fin_cases i <;> fin_cases j <;> simp [starPhysicalOddSector,h0,h1,h01,h10,ha,hb]

/-- Every physical entry of the six retained ports uses exactly the
alternating signed sector data proved by their original geometry. -/
theorem starPhysicalSectorModel_core (t : ℝ) (s : Fin 3 → SectorData) (m : Fin 3 → ℝ) (θ : Fin 6 → ℝ) :
    starPhysicalLoadCore t (starPhysicalSectorModel s m θ)=
      1+starPhysicalSectors s m θ+fourStarContribution t := by
  unfold starPhysicalLoadCore
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_six,starPhysicalTerminalLift,starPhysicalSectorModel,starPhysicalEnds,
      starPhysicalEvenSector,starPhysicalOddSector,starPhysicalSectors] <;> ring

end Astra2.Zz001.Geometry.Zz007
end

section
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
open Astra2.Zz004

/-- Literal cyclic physical six-port matrix, independent of all
private scalar structures. This is a useful exact statement boundary
for a future proof whose total source cannot fit one registration. -/
noncomputable def starLiteralMatrix (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X : ℂ := v 0
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
    X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
       else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e θ i
    else if i=j+1 then e (-θ) j else 0)-X^2/(1+3*X)

lemma starLiteralMatrix_eq (d : StarScalarData) (θ : Fin 6 → ℝ) :
    starLiteralMatrix d.v θ=starNormalizedCore d θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starLiteralMatrix,starNormalizedCore,starNormalizedBase,
      starNormalizedDiag,starNormalizedEdges,starSparseMatrix,starConstMatrix,
      phase,Matrix.add_apply] <;> push_cast <;> ring

/-- Exact literal determinant proposition. All bounds and PSD relations
are the original ones, without imposing extra symmetry or equal masses. -/
def StarScalarLiteralClaim : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    let X : ℂ := v 0
    let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
    let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
    let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
      X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
         else b i*Complex.exp ((φ i:ℂ)*Complex.I))
    let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
      fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i
        else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X)
    (M θ).det.re≤(M 0).det.re

theorem starScalarLiteral_to_alignment (h : StarScalarLiteralClaim)
    (d : StarScalarData) (θ : Fin 6 → ℝ)
    (ha : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (hb : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (hc : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starNormalizedCore d θ).det.re≤(starNormalizedCore d 0).det.re := by
  have H := h d.v θ d.nonneg d.hs0 d.hs1 d.hs2 d.hm0 d.hm1 d.hm2 ha hb hc
  change (starLiteralMatrix d.v θ).det.re≤(starLiteralMatrix d.v 0).det.re at H
  simpa only [starLiteralMatrix_eq] using H

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix BigOperators

/-- All six actual star-sector phases have an aligned determinant
maximum after elimination of the original four physical centers. -/
theorem starPhysicalCore_align_conditional (hL : StarScalarLiteralClaim) (t : ℝ) (ht : 0<t)
    (s : Fin 3 → SectorData) (m : Fin 3 → ℝ) (θ : Fin 6 → ℝ)
    (hs : ∀ i,(s i).Valid (t^2)) (hm0 : ∀ i,0 ≤ m i) (hm1 : ∀ i,m i ≤ t^2) :
    (1+starPhysicalSectors s m θ+fourStarContribution t).det.re ≤
      (1+starPhysicalSectors s m 0+fourStarContribution t).det.re := by
  have h : 0<t^2 := sq_pos_of_pos ht
  rw [starPhysicalCore_eq t h s m θ hs hm0 hm1,starPhysicalCore_eq t h s m 0 hs hm0 hm1]
  obtain ⟨h0,h1,h2⟩ := starOfSectors_psd (t^2) s m h hs hm0 hm1
  exact starScalarLiteral_to_alignment hL _ θ h0 h1 h2

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003
open Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- All six real star sectors can be replaced under their genuine
smaller-region weighted comparisons, then aligned simultaneously. -/
theorem starPhysical_compare_all_loaded_conditional (hL : StarScalarLiteralClaim) (t : ℝ) (ht : 0<t)
    (d d' : Fin 6 → ℝ) (S S' : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) (hS' : ∀ i,(S' i).PosSemidef)
    (hd : ∀ i,0 ≤ d i) (hd' : ∀ i,0 ≤ d' i)
    (hve : ∀ i : Fin 6,i.val%2=0 → (dataOf (d' i) (S' i)).Valid (t^2))
    (hvo : ∀ i : Fin 6,i.val%2=1 →
      let q := dataOf (d' i) (S' i)
      q.α=q.b ∧ q.β=q.b ∧ 0 ≤ q.b ∧ q.b ≤ t^2)
    (hse : ∀ i : Fin 6,i.val%2=0 → SameShape (S' i) (dataOf (d' i) (S' i)) 0)
    (hso : ∀ i : Fin 6,i.val%2=1 → PositiveSameShape (S' i) (dataOf (d' i) (S' i)) 0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),T.PosSemidef →
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedStarPhysicalOutside i T).det.re) :
    starPhysicalLoadScore t d S ≤ starPhysicalLoadScore t d' S' := by
  classical
  obtain ⟨R,hR,hdata,hscore⟩:=starPhysical_replace_all_rotated t d d' S S' hS hS' hd hd' hmid
  let sd (i : Fin 6) := dataOf (d' i) (S' i)
  let s : Fin 3 → SectorData := ![sd 0,sd 2,sd 4]
  let m : Fin 3 → ℝ := ![(sd 1).b,(sd 3).b,(sd 5).b]
  have hs (i : Fin 3) : (s i).Valid (t^2) := by
    fin_cases i
    · exact hve 0 (by decide)
    · exact hve 2 (by decide)
    · exact hve 4 (by decide)
  have ho1 := hvo 1 (by decide)
  have ho3 := hvo 3 (by decide)
  have ho5 := hvo 5 (by decide)
  have hm0 (i : Fin 3) : 0 ≤ m i := by
    fin_cases i <;> first | exact ho1.2.2.1 | exact ho3.2.2.1 | exact ho5.2.2.1
  have hm1 (i : Fin 3) : m i ≤ t^2 := by
    fin_cases i <;> first | exact ho1.2.2.2 | exact ho3.2.2.2 | exact ho5.2.2.2
  have H (i : Fin 6) : ∃ φ : ℝ,
      if i.val%2=0 then SameShape (R i) (sd i) φ else PositiveSameShape (R i) (sd i) φ := by
    by_cases hi : i.val%2=0
    · obtain ⟨φ,hφ⟩:=same_shape_exists (d' i) (R i) (hR i)
      rw [hdata i] at hφ
      exact ⟨φ,by simpa [hi,sd] using hφ⟩
    · obtain ⟨φ,hφ⟩:=positive_same_shape_exists (d' i) (R i) (hR i)
      rw [hdata i] at hφ
      exact ⟨φ,by simpa [hi,sd] using hφ⟩
  choose θ hθ using H
  have hRe : R=starPhysicalSectorModel s m θ := by
    funext i
    fin_cases i
    · exact starPhysicalEvenSector_eq _ _ _ (by simpa [s] using hθ 0)
    · exact starPhysicalOddSector_eq _ _ _ ho1.1 ho1.2.1 (by simpa using hθ 1)
    · exact starPhysicalEvenSector_eq _ _ _ (by simpa [s] using hθ 2)
    · exact starPhysicalOddSector_eq _ _ _ ho3.1 ho3.2.1 (by simpa using hθ 3)
    · exact starPhysicalEvenSector_eq _ _ _ (by simpa [s] using hθ 4)
    · exact starPhysicalOddSector_eq _ _ _ ho5.1 ho5.2.1 (by simpa using hθ 5)
  have hS'e : S'=starPhysicalSectorModel s m 0 := by
    funext i
    fin_cases i
    · exact starPhysicalEvenSector_eq _ _ _ (hse 0 (by decide))
    · exact starPhysicalOddSector_eq _ _ _ ho1.1 ho1.2.1 (hso 1 (by decide))
    · exact starPhysicalEvenSector_eq _ _ _ (hse 2 (by decide))
    · exact starPhysicalOddSector_eq _ _ _ ho3.1 ho3.2.1 (hso 3 (by decide))
    · exact starPhysicalEvenSector_eq _ _ _ (hse 4 (by decide))
    · exact starPhysicalOddSector_eq _ _ _ ho5.1 ho5.2.1 (hso 5 (by decide))
  have hl : starPhysicalLoadScore t d' R ≤ starPhysicalLoadScore t d' S' := by
    unfold starPhysicalLoadScore
    rw [hRe,hS'e,starPhysicalSectorModel_core,starPhysicalSectorModel_core]
    exact mul_le_mul_of_nonneg_left (starPhysicalCore_align_conditional hL t ht s m θ hs hm0 hm1)
      (Finset.prod_nonneg (fun i _=>hd' i))
  exact hscore.trans hl

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003 Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Physical weighted join for a closed canonical four-center star.
Its six rooted sectors may have any number of further full vertices;
all we require is their actual strong weighted comparison. -/
theorem good_loaded_selected_starPhysical_join_conditional {H : Finset Cell}
    (hL : StarScalarLiteralClaim)
    (a b : ℤ)
    (hC : closedFullCluster H (starPhysicalCluster a b))
    (p : Zz009 (starPhysicalRoot a b) H)
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 4) : cellsOf (starPhysicalCenter a b k)⊆H :=
    starPhysical_center_full hC k
  have protect (A : Vertex → Vertex → ℝ) (R : Vertex → ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (starPhysicalCenter a b k)) ∧
        ∀ k,unloadedAt A R (starPhysicalPort a b k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : starPhysicalCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := starPhysicalPort_is_center_terminal a b k
      rw [hj]
      have hk := hfull (fourStarPortCenter k)
      generalize he : starPhysicalCenter a b (fourStarPortCenter k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 6) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 6) (u : Vertex) (hu' : u∈starPhysicalGlobalSet a b) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu'
    exact starPhysical_sector_protected_safe hC p i k
  let ψ := starPhysicalTreePhase a b θ
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (starPhysicalTreePotential a b θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  obtain ⟨hgC,hgP⟩ := starPhysicalTreePhase_zero a b θ hθ
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0 ≤ W' u v := (hn u v).trans (hle u v)
  have hpos (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex → Vertex → ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex → ℝ) (hR : ∀ u,1 ≤ R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H → Vertex) t).det :=
    Zz387 (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←Zz107 H θ W r (starPhysicalTreePotential a b θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖ ≤ ‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [Zz057 _ (hpos ψ hψ W hW r hr).le,
    Zz057 _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    rootAny_loaded_starPhysical_full_det_factorization p ψ hψ hC hgC hgP W hW r hr hc hm t,
    rootAny_loaded_starPhysical_full_det_factorization p θ₀ hθ₀ hC (by simp [θ₀]) (by simp [θ₀]) W' hW' r' hr' hc' hm' t]
  let S (i : Fin 6) := rootAny_loadedStarPhysicalS p i ψ W r t
  let S' (i : Fin 6) := rootAny_loadedStarPhysicalS p i θ₀ W' r' t
  let e (i : Fin 6) := (rootAny_loadedStarPhysicalD p i ψ W r t).det.re
  let e' (i : Fin 6) := (rootAny_loadedStarPhysicalD p i θ₀ W' r' t).det.re
  have he (i : Fin 6) : 0<e i :=
    (RCLike.pos_iff.mp (rootAny_loadedStarPhysicalD_pos p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 6) : 0<e' i :=
    (RCLike.pos_iff.mp (rootAny_loadedStarPhysicalD_pos p i θ₀ hθ₀ W' hW' r' hr' t)).1
  have hval (i : Fin 6) : (S i).PosSemidef := by
    by_cases hi : i.val%2=0
    · exact (rootAny_loadedStarPhysicalEven_valid p i hi ψ hψ W hW r hr t).1
    · have hio : i.val%2=1 := by omega
      exact (rootAny_loadedStarPhysicalOdd_valid p i hio ψ hψ W hW r hr t).1
  have hval' (i : Fin 6) : (S' i).PosSemidef := by
    by_cases hi : i.val%2=0
    · exact (rootAny_loadedStarPhysicalEven_valid p i hi θ₀ hθ₀ W' hW' r' hr' t).1
    · have hio : i.val%2=1 := by omega
      exact (rootAny_loadedStarPhysicalOdd_valid p i hio θ₀ hθ₀ W' hW' r' hr' t).1
  have hve (i : Fin 6) (hi : i.val%2=0) : (dataOf (e' i) (S' i)).Valid (t^2) :=
    (rootAny_loadedStarPhysicalEven_valid p i hi θ₀ hθ₀ W' hW' r' hr' t).2
  have hvo (i : Fin 6) (hi : i.val%2=1) :
      let d := dataOf (e' i) (S' i)
      d.α=d.b ∧ d.β=d.b ∧ 0 ≤ d.b ∧ d.b ≤ t^2 :=
    (rootAny_loadedStarPhysicalOdd_valid p i hi θ₀ hθ₀ W' hW' r' hr' t).2
  have hsameself (i : Fin 6) (hi : i.val%2=0) (T : Matrix (Fin 2) (Fin 2) ℂ)
      (hT : T.PosSemidef) :
      e' i*(1+S' i+T).det.re ≤ e' i*(1+S' i+Astra2.Zz002.alignedSamePort T).det.re :=
    selected_starPhysical_same_load_compare p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
      (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
      (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
  have hse (i : Fin 6) (hi : i.val%2=0) : SameShape (S' i) (dataOf (e' i) (S' i)) 0 :=
    Zz276 (e' i) (he' i) (S' i) (hval' i) (hsameself i hi)
  have hso (i : Fin 6) (hi : i.val%2=1) : PositiveSameShape (S' i) (dataOf (e' i) (S' i)) 0 :=
    rootAny_loadedStarPhysicalOdd_zero_shape p i hi W' hW' r' hr' t
  have hmid (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      e i*(1+S i+T).det.re ≤ e' i*(1+S' i+alignedStarPhysicalOutside i T).det.re := by
    by_cases hi : i.val%2=0
    · simpa only [alignedStarPhysicalOutside,if_pos hi] using
        selected_starPhysical_same_load_compare p i hi (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT
    · have hio : i.val%2=1 := by omega
      simpa only [alignedStarPhysicalOutside,if_neg hi] using
        selected_starPhysical_middle_load_compare p i hio (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT
  have H := starPhysical_compare_all_loaded_conditional hL t ht e e' S S' hval hval'
    (fun i=>(he i).le) (fun i=>(he' i).le) hve hvo hse hso hmid
  have hprod (ϕ : Vertex → Vertex → ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex → Vertex → ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex → ℝ) (hR : ∀ u,1 ≤ R u) :
      ∏ i : Fin 6,(rootAny_loadedStarPhysicalD p i ϕ A R t).det =
        ((∏ i : Fin 6,(rootAny_loadedStarPhysicalD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact Zz191 _ (rootAny_loadedStarPhysicalD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,mul_zero,add_zero]
  change (∏ i,e i)*(1+3*t^2)*(starPhysicalLoadCore t S).det.re ≤
    (∏ i,e' i)*(1+3*t^2)*(starPhysicalLoadCore t S').det.re
  calc
    _=(1+3*t^2)*starPhysicalLoadScore t e S := by unfold starPhysicalLoadScore;ring
    _ ≤ (1+3*t^2)*starPhysicalLoadScore t e' S' := mul_le_mul_of_nonneg_left H (by positivity)
    _=_ := by unfold starPhysicalLoadScore;ring

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007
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
    have H' := Zz017 j k (fun e=>hkn (e ▸ hj))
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
    Zz061 H := by
  intro u v w hu hv hw huw huv hvw
  refine ⟨?_,?_⟩
  · intro j hj
    have H' : j=u∨j=v∨j=w := by simpa using hj
    rcases H' with rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    by_contra hb
    have H' := Zz017 j k (fun e=>hkn (e ▸ hj))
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

end Astra2.Zz001.Geometry.Zz007
end

section

namespace Astra2.Zz001.Geometry.Zz007.TripleLattice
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

end Astra2.Zz001.Geometry.Zz007.TripleLattice
end

section

namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix TripleLattice Astra2.BenzenoidFourAdjacent

/-- Strong physical weighted comparison for any finite connected
hole-free benzenoid whose graph of full triangles contains no simple
path of three edges. Arbitrarily many full four-center stars and
smaller components are permitted, without restrictions on spacing. -/
theorem good_body_with_no_four_path
    (hL : StarScalarLiteralClaim) (H : Finset Cell)
    (hB : IsBenzenoid H) (h : coreNoFourPath H) : GoodLoadedBody H := by
  classical
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hstar : coreHasThreeNeighbours H
    · obtain ⟨v,u,w,z,hv,hu,hw,hz,huw,huz,hwz,hvu,hvw,hvz⟩:=hstar
      have hclosed := core_three_neighbors_closed H h v u w z hv hu hw hz huw huz hwz hvu hvw hvz
      obtain ⟨e,a,b,he⟩ := orient_core_star v u w z huw huz hwz hvu hvw hvz
      let K := H.image e.cell
      have hK : IsBenzenoid K := e.benzenoid hB
      have hscope : coreNoFourPath K := e.no_four_path_scope h
      have hC : closedFullCluster K (starPhysicalCluster a b) := by
        rw [←he]
        exact e.closedCluster H _ hclosed
      have hcard : K.card=n := by
        rw [←hn]
        exact Finset.card_image_of_injective H e.cell.injective
      obtain ⟨p,hpart⟩:=starPhysical_actual_root_partition K hK a b hC
      have hgood (i : Fin 6) : GoodLoadedBody (p.part i) := by
        have hsub : p.part i⊆K := fun c hc=>(p.cover c).mpr ⟨i,hc⟩
        have hlt : (p.part i).card<n := by rw [←hcard];exact (hpart i).2
        exact ih (p.part i).card hlt (p.part i) (hpart i).1
          (coreNoFourPath_restrict hsub hscope) rfl
      exact e.good_back H (good_loaded_selected_starPhysical_join_conditional hL a b hC p hgood)
    · exact good_body_of_triple_clusters H hB (coreNoFourPath_no_degree_three_is_small H h hstar)
end Astra2.Zz001.Geometry.Zz007
end

noncomputable section
open PortStar

theorem portStarBound : Astra2.BenzenoidFourAdjacent.StarScalarLiteralClaim := by
  intro v θ hp h7 h8 h9 h10 h11 h12 h1 h2 h3
  have h := scalar (admissible v hp h7 h8 h9 h10 h11 h12 h1 h2 h3) (phaseAt θ)
  rw [← phase_zero, border_det v θ (hp 0), border_det v 0 (hp 0)] at h
  exact le_of_mul_le_mul_left h (show 0 < 1+3*v 0 by have := hp 0; positivity)

end

theorem checked : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro H hB hn
  exact Astra2.Zz001.Geometry.Zz007.good_body_with_no_four_path portStarBound H hB hn

end ClusterBaseC

#print axioms ClusterBaseC.checked
