import BaseCPart6

namespace ClusterBaseC

section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
noncomputable def alignedOppositePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]
theorem Zz022 (T : Matrix (Fin 2) (Fin 2) ℂ)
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
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz002 Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def alignedPairOutside (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
  if i=0∨i=1 then alignedSamePort T else alignedOppositePort T
theorem pair_load_alignment (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : PairLoadValid i T) (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : PairLoadValid i S) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,PairLoadValid i R ∧
      dataOf d R=dataOf d S ∧ (1+S+alignedPairOutside i T).det=(1+R+T).det := by
  by_cases hi : i=0∨i=1
  · have hT' : T.PosSemidef := by simpa [PairLoadValid,hi] using hT
    have hS' : S.PosSemidef := by simpa [PairLoadValid,hi] using hS
    obtain ⟨Q,h1,h2,hTQ,hdata,hdet⟩ := Zz023 T hT'.isHermitian
    refine ⟨Qᴴ*S*Q,?_,hdata _ _,?_⟩
    · simpa [PairLoadValid,hi] using hS'.conjTranspose_mul_mul_same Q
    · simpa [alignedPairOutside,hi] using hdet S
  · have hT' : (∀ j,0 ≤ T j j) ∧ star (T 1 0)= -T 0 1 := by simpa [PairLoadValid,hi] using hT
    have hS' : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by simpa [PairLoadValid,hi] using hS
    obtain ⟨Q,h1,h2,hTQ,hdata,hvalid,hdet⟩ := Zz022 T hT'.2
    exact ⟨Qᴴ*S*Q,by simpa [PairLoadValid,hi] using hvalid S hS',hdata _ _,
      by simpa [alignedPairOutside,hi] using hdet S⟩
noncomputable def pairLoadCore (t : ℝ) (S : Fin 4→Matrix (Fin 2) (Fin 2) ℂ) :=
  pairTerminalSum S+centralContribution t
noncomputable def pairLoadScore (t : ℝ) (d : Fin 4→ℝ) (S : Fin 4→Matrix (Fin 2) (Fin 2) ℂ) :=
  (∏ j,d j)*(pairLoadCore t S).det.re
lemma pair_lift_update (t : ℝ) (S : Fin 4→Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 4) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    pairLoadCore t (Function.update S i R)=
      pairLoadCore t (Function.update S i 0)+pairTerminalLift i R := by
  classical
  have hf (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ j,pairTerminalLift j (Function.update S i X j)=
        (∑ j∈Finset.univ.erase i,pairTerminalLift j (S j))+pairTerminalLift i X := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hzero : pairTerminalLift i 0 = 0 := by
    ext j k
    simp [pairTerminalLift]
  unfold pairLoadCore pairTerminalSum
  rw [hf R,hf 0,hzero]
  abel
theorem adjacent_pair_replace_one (t : ℝ) (i : Fin 4)
    (d d' : Fin 4→ℝ) (S S' : Fin 4→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,PairLoadValid j (S j)) (hS' : ∀ j,PairLoadValid j (S' j))
    (hd : ∀ j,0 ≤ d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,PairLoadValid i T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedPairOutside i T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,PairLoadValid i R ∧ dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      pairLoadScore t d S ≤ pairLoadScore t (Function.update d i (d' i)) (Function.update S i R) := by
  classical
  let O := pairLoadCore t (Function.update S i 0)
  have hO (j : Fin 4) : PairLoadValid j (Function.update S i 0 j) := by
    by_cases h : j=i
    · subst j;simpa using pair_load_zero i
    · simpa [Function.update,h] using hS j
  have hK : (O+Oᴴ-(1+1)).PosSemidef := pair_core_hermitianLoad_psd t _ hO
  have hcol j k := adjacent_pair_core_colour_parity t _ hO j k
  have hdO : 0<(pairOutsideD O i).det := Zz168 O i hK hcol
  have hD : IsUnit (pairOutsideD O i).det := isUnit_iff_ne_zero.mpr (ne_of_gt hdO)
  let T := pairOutsideLoad O i
  have hT : PairLoadValid i T := pair_outside_load_valid O i hK hcol
  obtain ⟨R,hR,hdata,hdet⟩ := pair_load_alignment i T hT (d' i) (S' i) (hS' i)
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hsplit : pairLoadCore t S=O+pairTerminalLift i (S i) := by
    simpa [Function.update_eq_self,O] using pair_lift_update t S i (S i)
  have hsplit' : pairLoadCore t Ss=O+pairTerminalLift i R :=
    pair_lift_update t S i R
  let z := (pairOutsideD O i).det
  have hz : 0 ≤ z.re := (RCLike.pos_iff.mp hdO).1.le
  have hzi : z.im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (pairLoadCore t S).det.re=z.re*(1+S i+T).det.re := by
    rw [hsplit,Zz169 O i hD]
    change (z*(1+S i+T).det).re=_
    simp [Complex.mul_re,hzi]
  have hf' : (pairLoadCore t Ss).det.re=z.re*(1+S' i+alignedPairOutside i T).det.re := by
    rw [hsplit',Zz169 O i hD]
    change (z*(1+R+T).det).re=_
    rw [←hdet]
    simp [Complex.mul_re,hzi]
  have hprod (f : Fin 4→ℝ) (v : ℝ) :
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
  change (∏ j,d j)*(pairLoadCore t S).det.re ≤ (∏ j,ds j)*(pairLoadCore t Ss).det.re
  rw [hpd,hpds,hf,hf']
  have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hz)
  calc
    _=((∏ j∈Finset.univ.erase i,d j)*z.re)*(d i*(1+S i+T).det.re) := by ring
    _ ≤ ((∏ j∈Finset.univ.erase i,d j)*z.re)*
        (d' i*(1+S' i+alignedPairOutside i T).det.re) := H
    _=_ := by ring
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder BigOperators
theorem adjacent_pair_compare_all_loaded (t : ℝ) (ht : 0<t)
    (d d' : Fin 4→ℝ) (S S' : Fin 4→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,PairLoadValid j (S j)) (hS' : ∀ j,PairLoadValid j (S' j))
    (hd : ∀ j,0 ≤ d j) (hd' : ∀ j,0 ≤ d' j)
    (hv0 : (dataOf (d' 0) (S' 0)).Valid (t^2))
    (hv1 : (dataOf (d' 1) (S' 1)).Valid (t^2))
    (hv2 : CrossValid (t^2) (dataOf (d' 2) (S' 2)))
    (hv3 : CrossValid (t^2) (dataOf (d' 3) (S' 3)))
    (hs0 : SameShape (S' 0) (dataOf (d' 0) (S' 0)) 0)
    (hs1 : SameShape (S' 1) (dataOf (d' 1) (S' 1)) 0)
    (hs2 : CrossShape (S' 2) (dataOf (d' 2) (S' 2)) 0)
    (hs3 : CrossShape (S' 3) (dataOf (d' 3) (S' 3)) 0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),PairLoadValid i T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedPairOutside i T).det.re) :
    pairLoadScore t d S ≤ pairLoadScore t d' S' := by
  classical
  have hex (J : Finset (Fin 4)) :
      ∃ (e : Fin 4→ℝ) (R : Fin 4→Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j,0 ≤ e j) ∧ (∀ j,PairLoadValid j (R j)) ∧
        (∀ j∈J,e j=d' j ∧ dataOf (e j) (R j)=dataOf (d' j) (S' j)) ∧
        (∀ j∉J,e j=d j ∧ R j=S j) ∧
        pairLoadScore t d S ≤ pairLoadScore t e R := by
    induction J using Finset.induction_on with
    | empty => exact ⟨d,S,hd,hS,by simp,fun _ _=>⟨rfl,rfl⟩,le_rfl⟩
    | @insert k J hk ih =>
      obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := ih
      have hm (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : PairLoadValid k T) :
          e k*(1+R k+T).det.re ≤ d' k*(1+S' k+alignedPairOutside k T).det.re := by
        obtain ⟨hed,hRs⟩ := hnot k hk
        rw [hed,hRs]
        exact hmid k T hT
      obtain ⟨A,hA,hdata,hcomp⟩ :=
        adjacent_pair_replace_one t k e d' R S' hR hS' he hm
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
  have hdata (i : Fin 4) : dataOf (e i) (R i)=dataOf (d' i) (S' i) :=
    (hJ i (Finset.mem_univ _)).2
  have hR0 : (R 0).PosSemidef := by simpa [PairLoadValid] using hR 0
  have hR1 : (R 1).PosSemidef := by simpa [PairLoadValid] using hR 1
  have hR2 : (∀ j,0 ≤ R 2 j j) ∧ star (R 2 1 0)= -R 2 0 1 := by
    simpa [PairLoadValid] using hR 2
  have hR3 : (∀ j,0 ≤ R 3 j j) ∧ star (R 3 1 0)= -R 3 0 1 := by
    simpa [PairLoadValid] using hR 3
  obtain ⟨φ,hφ⟩ := same_shape_exists (e 0) (R 0) hR0
  obtain ⟨ψ,hψ⟩ := same_shape_exists (e 1) (R 1) hR1
  obtain ⟨η,hη⟩ := cross_shape_exists (e 2) (R 2) hR2.1 hR2.2
  obtain ⟨ξ,hξ⟩ := cross_shape_exists (e 3) (R 3) hR3.1 hR3.2
  rw [hdata 0] at hφ
  rw [hdata 1] at hψ
  rw [hdata 2] at hη
  rw [hdata 3] at hξ
  have hlast : pairLoadScore t e R ≤ pairLoadScore t d' S' := by
    unfold pairLoadScore pairLoadCore
    rw [hed,Zz157 t R _ _ _ _ φ ψ η ξ hφ hψ hη hξ,
      Zz157 t S' _ _ _ _ 0 0 0 0 hs0 hs1 hs2 hs3,Fin.prod_univ_four]
    have H := adjacentScore_align (t^2) (centerA (t^2)) (t*centerA (t^2))
      (dataOf (d' 0) (S' 0)) (dataOf (d' 1) (S' 1))
      (dataOf (d' 2) (S' 2)) (dataOf (d' 3) (S' 3)) φ ψ η ξ
      (pow_pos ht 2) rfl (by unfold centerA;positivity)
      (Zz156 t) hv0 hv1 hv2 hv3
    rw [←alignedScore_eq] at H
    exact H
  exact hscore.trans hlast
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz002 Astra2.Zz003 Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def alignedTripleOutside (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
  if i=1 then alignedNegativePort T else if i=0∨i=2 then alignedSamePort T else alignedOppositePort T
theorem triple_load_alignment (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : TripleLoadValid i T) (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : TripleLoadValid i S) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,TripleLoadValid i R ∧
      dataOf d R=dataOf d S ∧ (1+S+alignedTripleOutside i T).det=(1+R+T).det := by
  by_cases hi : i=0∨i=1∨i=2
  · have hT' : T.PosSemidef := by simpa [TripleLoadValid,hi] using hT
    have hS' : S.PosSemidef := by simpa [TripleLoadValid,hi] using hS
    by_cases h1 : i=1
    · obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_negative_port_similarity T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,?_,hdata _ _,?_⟩
      · simpa [TripleLoadValid,hi] using hS'.conjTranspose_mul_mul_same Q
      · simpa [alignedTripleOutside,h1] using hdet S
    · have h02 : i=0∨i=2 := by tauto
      obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := Zz023 T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,?_,hdata _ _,?_⟩
      · simpa [TripleLoadValid,hi] using hS'.conjTranspose_mul_mul_same Q
      · simpa [alignedTripleOutside,h1,h02] using hdet S
  · have h1 : i≠1 := by tauto
    have h02 : ¬(i=0∨i=2) := by tauto
    have hT' : (∀ j,0 ≤ T j j) ∧ star (T 1 0)= -T 0 1 := by simpa [TripleLoadValid,hi] using hT
    have hS' : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by simpa [TripleLoadValid,hi] using hS
    obtain ⟨Q,hq1,hq2,hTQ,hdata,hvalid,hdet⟩ := Zz022 T hT'.2
    exact ⟨Qᴴ*S*Q,by simpa [TripleLoadValid,hi] using hvalid S hS',hdata _ _,
      by simpa [alignedTripleOutside,h1,h02] using hdet S⟩
noncomputable def tripleLoadCore (t : ℝ) (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :=
  tripleTerminalSum S+Zz049 t
noncomputable def tripleLoadScore (t : ℝ) (d : Fin 5→ℝ) (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :=
  (∏ j,d j)*(tripleLoadCore t S).det.re
lemma triple_lift_update (t : ℝ) (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 5) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleLoadCore t (Function.update S i R)=
      tripleLoadCore t (Function.update S i 0)+tripleTerminalLift i R := by
  classical
  have hf (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ j,tripleTerminalLift j (Function.update S i X j)=
        (∑ j∈Finset.univ.erase i,tripleTerminalLift j (S j))+tripleTerminalLift i X := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hzero : tripleTerminalLift i 0 = 0 := by
    ext j k
    simp [tripleTerminalLift]
  unfold tripleLoadCore tripleTerminalSum
  rw [hf R,hf 0,hzero]
  abel
theorem triple_replace_one (t : ℝ) (i : Fin 5)
    (d d' : Fin 5→ℝ) (S S' : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,TripleLoadValid j (S j)) (hS' : ∀ j,TripleLoadValid j (S' j))
    (hd : ∀ j,0 ≤ d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,TripleLoadValid i T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedTripleOutside i T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,TripleLoadValid i R ∧ dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      tripleLoadScore t d S ≤ tripleLoadScore t (Function.update d i (d' i)) (Function.update S i R) := by
  classical
  let O := tripleLoadCore t (Function.update S i 0)
  have hO (j : Fin 5) : TripleLoadValid j (Function.update S i 0 j) := by
    by_cases h : j=i
    · subst j;simpa using triple_load_zero i
    · simpa [Function.update,h] using hS j
  have hK : (O+Oᴴ-(1+1)).PosSemidef := triple_core_hermitianLoad_psd t _ hO
  have hcol j k := adjacent_triple_core_colour_parity t _ hO j k
  have hdO : 0<(tripleOutsideD O i).det := Zz373 O i hK hcol
  have hD : IsUnit (tripleOutsideD O i).det := isUnit_iff_ne_zero.mpr (ne_of_gt hdO)
  let T := tripleOutsideLoad O i
  have hT : TripleLoadValid i T := triple_outside_load_valid O i hK hcol
  obtain ⟨R,hR,hdata,hdet⟩ := triple_load_alignment i T hT (d' i) (S' i) (hS' i)
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hsplit : tripleLoadCore t S=O+tripleTerminalLift i (S i) := by
    simpa [Function.update_eq_self,O] using triple_lift_update t S i (S i)
  have hsplit' : tripleLoadCore t Ss=O+tripleTerminalLift i R :=
    triple_lift_update t S i R
  let z := (tripleOutsideD O i).det
  have hz : 0 ≤ z.re := (RCLike.pos_iff.mp hdO).1.le
  have hzi : z.im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (tripleLoadCore t S).det.re=z.re*(1+S i+T).det.re := by
    rw [hsplit,Zz374 O i hD]
    change (z*(1+S i+T).det).re=_
    simp [Complex.mul_re,hzi]
  have hf' : (tripleLoadCore t Ss).det.re=z.re*(1+S' i+alignedTripleOutside i T).det.re := by
    rw [hsplit',Zz374 O i hD]
    change (z*(1+R+T).det).re=_
    rw [←hdet]
    simp [Complex.mul_re,hzi]
  have hprod (f : Fin 5→ℝ) (v : ℝ) :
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
  change (∏ j,d j)*(tripleLoadCore t S).det.re ≤ (∏ j,ds j)*(tripleLoadCore t Ss).det.re
  rw [hpd,hpds,hf,hf']
  have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hz)
  calc
    _=((∏ j∈Finset.univ.erase i,d j)*z.re)*(d i*(1+S i+T).det.re) := by ring
    _ ≤ ((∏ j∈Finset.univ.erase i,d j)*z.re)*
        (d' i*(1+S' i+alignedTripleOutside i T).det.re) := H
    _=_ := by ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators
theorem triple_replace_all_rotated (t : ℝ)
    (d d' : Fin 5→ℝ) (S S' : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,TripleLoadValid j (S j)) (hS' : ∀ j,TripleLoadValid j (S' j))
    (hd : ∀ j,0 ≤ d j) (hd' : ∀ j,0 ≤ d' j)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),TripleLoadValid i T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedTripleOutside i T).det.re) :
    ∃ R : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j,TripleLoadValid j (R j)) ∧
      (∀ j,dataOf (d' j) (R j)=dataOf (d' j) (S' j)) ∧
      tripleLoadScore t d S ≤ tripleLoadScore t d' R := by
  classical
  have hex (J : Finset (Fin 5)) :
      ∃ (e : Fin 5→ℝ) (R : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j,0 ≤ e j) ∧ (∀ j,TripleLoadValid j (R j)) ∧
        (∀ j∈J,e j=d' j ∧ dataOf (e j) (R j)=dataOf (d' j) (S' j)) ∧
        (∀ j∉J,e j=d j ∧ R j=S j) ∧
        tripleLoadScore t d S ≤ tripleLoadScore t e R := by
    induction J using Finset.induction_on with
    | empty => exact ⟨d,S,hd,hS,by simp,fun _ _=>⟨rfl,rfl⟩,le_rfl⟩
    | @insert k J hk ih =>
      obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := ih
      have hm (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : TripleLoadValid k T) :
          e k*(1+R k+T).det.re ≤ d' k*(1+S' k+alignedTripleOutside k T).det.re := by
        obtain ⟨hed,hRs⟩ := hnot k hk
        rw [hed,hRs]
        exact hmid k T hT
      obtain ⟨A,hA,hdata,hcomp⟩ :=
        triple_replace_one t k e d' R S' hR hS' he hm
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
  have hdata (i : Fin 5) : dataOf (e i) (R i)=dataOf (d' i) (S' i) :=
    (hJ i (Finset.mem_univ _)).2
  subst e
  exact ⟨R,hR,hdata,hscore⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
namespace TripleFiveData
noncomputable def mod (d : TripleFiveData) : Fin 5 → ℝ :=
  ![d.s,d.m,d.e,d.f,d.g]
noncomputable def modelSector (d : TripleFiveData) (i : Fin 5) (φ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let v : ℂ := if i=1 then 1 else if i=3∨i=4 then -Complex.I else -1
  !![(d.a i:ℂ),v*(d.mod i:ℂ)*phase φ;
     v*(d.mod i:ℂ)*phase (-φ),(d.b i:ℂ)]
end TripleFiveData
end Astra2.Zz003
namespace Astra2.Zz001.Geometry.Zz007

open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003 Matrix
open scoped Matrix ComplexOrder BigOperators

open ThreeFlux

noncomputable def threeParameters (d : TripleFiveData) : Fin 19 → ℝ :=
  ![d.t, d.a 0, d.b 0, d.s, d.a 1, d.b 1, d.m, d.a 2, d.b 2, d.e,
    d.a 3, d.b 3, d.f, d.a 4, d.b 4, d.g,
    d.a 0*d.b 0-d.s^2, d.a 1*d.b 1-d.m^2, d.a 2*d.b 2-d.e^2]

theorem three_admissible (d : TripleFiveData) :
    ThreeFlux.Valid (ThreeFlux.par (threeParameters d)) := by
  apply ThreeFlux.admissible
  · intro i
    fin_cases i
    · exact d.t_nonneg
    · exact d.a_nonneg 0
    · exact d.b_nonneg 0
    · exact d.s_nonneg
    · exact d.a_nonneg 1
    · exact d.b_nonneg 1
    · exact d.m_nonneg
    · exact d.a_nonneg 2
    · exact d.b_nonneg 2
    · exact d.e_nonneg
    · exact d.a_nonneg 3
    · exact d.b_nonneg 3
    · exact d.f_nonneg
    · exact d.a_nonneg 4
    · exact d.b_nonneg 4
    · exact d.g_nonneg
    · exact sub_nonneg.mpr d.s_psd
    · exact sub_nonneg.mpr d.m_psd
    · exact sub_nonneg.mpr d.e_psd
  · have h := d.s_half
    rw [d.X_eq] at h
    exact h
  · have h := d.e_half
    rw [d.X_eq] at h
    exact h
  · have h := d.s_a
    rw [d.X_eq] at h
    exact h
  · have h := d.s_b
    rw [d.X_eq] at h
    exact h
  · have h := d.m_a
    rw [d.X_eq] at h
    exact h
  · have h := d.m_b
    rw [d.X_eq] at h
    exact h
  · have h := d.e_a
    rw [d.X_eq] at h
    exact h
  · have h := d.e_b
    rw [d.X_eq] at h
    exact h
  · have h := d.f_b
    rw [d.X_eq] at h
    exact h
  · have h := d.g_b
    rw [d.X_eq] at h
    exact h
  · exact (sub_add_cancel (d.a 0*d.b 0) (d.s^2)).symm
  · exact (sub_add_cancel (d.a 1*d.b 1) (d.m^2)).symm
  · exact (sub_add_cancel (d.a 2*d.b 2) (d.e^2)).symm

/-- Put the three centers first and the five terminals last. -/
def threeOrder : Fin 5 ⊕ Fin 3 ≃ Fin 8 :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem three_block (d : TripleFiveData) (α β γ η ξ : ℝ) :
    (ThreeFlux.originalMatrix (threeParameters d) ![α,β,γ,η,ξ,0]).det =
    ((1+2*d.t^2:ℝ):ℂ) *
      (tripleTerminalSum (fun i=>d.modelSector i (![α,β,γ,η,ξ] i))+
       Zz049 d.t).det := by
  rw [←centerTriple_eliminate, ←Matrix.det_submatrix_equiv_self threeOrder]
  congr 1
  have hL0 : threeOrder (.inl 0) = 3 := rfl
  have hL1 : threeOrder (.inl 1) = 4 := rfl
  have hL2 : threeOrder (.inl 2) = 5 := rfl
  have hL3 : threeOrder (.inl 3) = 6 := rfl
  have hL4 : threeOrder (.inl 4) = 7 := rfl
  have hR0 : threeOrder (.inr 0) = 0 := rfl
  have hR1 : threeOrder (.inr 1) = 1 := rfl
  have hR2 : threeOrder (.inr 2) = 2 := rfl
  ext i j : 1
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, hL0, hL1, hL2, hL3, hL4, hR0, hR1, hR2,
      Matrix.fromBlocks, Zz050, Zz051, Zz359, centerTripleMatrix, tripleTerminalSum,
      tripleTerminalLift, tripleEnds, Matrix.add_apply, Matrix.sum_apply,
      Fin.sum_univ_five, Matrix.one_apply, TripleFiveData.modelSector,
      TripleFiveData.mod, ThreeFlux.originalMatrix, threeParameters, ThreeFlux.amplitude, Astra2.Zz004.phase]
  all_goals try ring

theorem triple_physical_core_align (d : TripleFiveData) (α β γ η ξ : ℝ)
    (_hB : tripleMiddleMass d.t=d.B)
    (_hK : tripleCrossEndpoints d.t=d.K)
    (_hC : tripleCrossMiddle d.t=d.C)
    (_hA : tripleEndpointMass d.t=d.B+d.K) :
    (tripleTerminalSum (fun i=>d.modelSector i (![α,β,γ,η,ξ] i))+
      Zz049 d.t).det.re ≤
    (tripleTerminalSum (fun i=>d.modelSector i 0)+Zz049 d.t).det.re := by
  have h := ThreeFlux.scalar (three_admissible d) (ThreeFlux.phaseAt ![α,β,γ,η,ξ,0])
  have hz : (0 : Fin 6 → ℝ) = ![0,0,0,0,0,0] := by funext i; fin_cases i <;> rfl
  rw [←ThreeFlux.phase_zero, ThreeFlux.determinant, ThreeFlux.determinant, hz, three_block, three_block] at h
  have he : (fun i : Fin 5=>d.modelSector i (![0,0,0,0,0] i)) =
      (fun i : Fin 5=>d.modelSector i 0) := by
    funext i; fin_cases i <;> rfl
  rw [he] at h
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz003
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
namespace TripleFiveData
lemma modelSector_same (d : TripleFiveData) (i : Fin 5) (hi : i=0∨i=2)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (sd : SectorData) (φ : ℝ)
    (ha : sd.α=d.a i) (hb : sd.β=d.b i) (hm : sd.b=d.mod i)
    (h : SameShape S sd φ) : S=d.modelSector i φ := by
  obtain ⟨h0,h1,h01,h10⟩ := h
  have hn : i≠1 := by rcases hi with rfl|rfl <;> decide
  have hn' : ¬(i=3∨i=4) := by rcases hi with rfl|rfl <;> decide
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [modelSector,hn,hn',h0,h1,h01,h10,ha,hb,hm]
lemma modelSector_middle (d : TripleFiveData)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (sd : SectorData) (φ : ℝ)
    (ha : sd.α=d.a 1) (hb : sd.β=d.b 1) (hm : sd.b=d.mod 1)
    (h : PositiveSameShape S sd φ) : S=d.modelSector 1 φ := by
  obtain ⟨h0,h1,h01,h10⟩ := h
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [modelSector,h0,h1,h01,h10,ha,hb,hm]
lemma modelSector_cross (d : TripleFiveData) (i : Fin 5) (hi : i=3∨i=4)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (sd : SectorData) (φ : ℝ)
    (ha : sd.α=d.a i) (hb : sd.β=d.b i) (hm : sd.b=d.mod i)
    (h : CrossShape S sd φ) : S=d.modelSector i φ := by
  obtain ⟨h0,h1,h01,h10⟩ := h
  have hn : i≠1 := by rcases hi with rfl|rfl <;> decide
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [modelSector,hn,hi,h0,h1,h01,h10,ha,hb,hm]
end TripleFiveData
end Astra2.Zz003
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003 Matrix
open scoped Matrix ComplexOrder BigOperators
theorem triple_compare_all_loaded (t : ℝ) (ht : 0<t)
    (d d' : Fin 5→ℝ) (S S' : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,TripleLoadValid j (S j)) (hS' : ∀ j,TripleLoadValid j (S' j))
    (hd : ∀ j,0 ≤ d j) (hd' : ∀ j,0 ≤ d' j)
    (hv0 : (dataOf (d' 0) (S' 0)).Valid (t^2))
    (hv1 : MiddleSectorValid (t^2) (dataOf (d' 1) (S' 1)))
    (hv2 : (dataOf (d' 2) (S' 2)).Valid (t^2))
    (hv3 : CrossValid (t^2) (dataOf (d' 3) (S' 3)))
    (hv4 : CrossValid (t^2) (dataOf (d' 4) (S' 4)))
    (hb3 : (dataOf (d' 3) (S' 3)).b≤ t^2) (hb4 : (dataOf (d' 4) (S' 4)).b≤ t^2)
    (hs0 : SameShape (S' 0) (dataOf (d' 0) (S' 0)) 0)
    (hs1 : PositiveSameShape (S' 1) (dataOf (d' 1) (S' 1)) 0)
    (hs2 : SameShape (S' 2) (dataOf (d' 2) (S' 2)) 0)
    (hs3 : CrossShape (S' 3) (dataOf (d' 3) (S' 3)) 0)
    (hs4 : CrossShape (S' 4) (dataOf (d' 4) (S' 4)) 0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),TripleLoadValid i T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+alignedTripleOutside i T).det.re) :
    tripleLoadScore t d S ≤ tripleLoadScore t d' S' := by
  classical
  obtain ⟨R,hR,hdata,hscore⟩ := triple_replace_all_rotated t d d' S S' hS hS' hd hd' hmid
  let sd (i : Fin 5) := dataOf (d' i) (S' i)
  let D := tripleOfSectors t ht.le (sd 0) (sd 1) (sd 2) (sd 3) (sd 4) hv0 hv1 hv2 hv3 hv4 hb3 hb4
  have hR0 : (R 0).PosSemidef := by simpa [TripleLoadValid] using hR 0
  have hR1 : (R 1).PosSemidef := by simpa [TripleLoadValid] using hR 1
  have hR2 : (R 2).PosSemidef := by simpa [TripleLoadValid] using hR 2
  have hR3 : (∀ j,0 ≤ R 3 j j) ∧ star (R 3 1 0)= -R 3 0 1 := by simpa [TripleLoadValid] using hR 3
  have hR4 : (∀ j,0 ≤ R 4 j j) ∧ star (R 4 1 0)= -R 4 0 1 := by simpa [TripleLoadValid] using hR 4
  obtain ⟨α,hα⟩ := same_shape_exists (d' 0) (R 0) hR0
  obtain ⟨β,hβ⟩ := positive_same_shape_exists (d' 1) (R 1) hR1
  obtain ⟨γ,hγ⟩ := same_shape_exists (d' 2) (R 2) hR2
  obtain ⟨η,hη⟩ := cross_shape_exists (d' 3) (R 3) hR3.1 hR3.2
  obtain ⟨ξ,hξ⟩ := cross_shape_exists (d' 4) (R 4) hR4.1 hR4.2
  rw [hdata 0] at hα
  rw [hdata 1] at hβ
  rw [hdata 2] at hγ
  rw [hdata 3] at hη
  rw [hdata 4] at hξ
  have hRrep : R=fun i=>D.modelSector i (![α,β,γ,η,ξ] i) := by
    funext i
    fin_cases i
    · exact D.modelSector_same 0 (Or.inl rfl) _ (sd 0) α rfl rfl rfl hα
    · exact D.modelSector_middle _ (sd 1) β rfl rfl rfl hβ
    · exact D.modelSector_same 2 (Or.inr rfl) _ (sd 2) γ rfl rfl rfl hγ
    · exact D.modelSector_cross 3 (Or.inl rfl) _ (sd 3) η rfl rfl rfl hη
    · exact D.modelSector_cross 4 (Or.inr rfl) _ (sd 4) ξ rfl rfl rfl hξ
  have hSrep : S'=fun i=>D.modelSector i 0 := by
    funext i
    fin_cases i
    · exact D.modelSector_same 0 (Or.inl rfl) _ (sd 0) 0 rfl rfl rfl hs0
    · exact D.modelSector_middle _ (sd 1) 0 rfl rfl rfl hs1
    · exact D.modelSector_same 2 (Or.inr rfl) _ (sd 2) 0 rfl rfl rfl hs2
    · exact D.modelSector_cross 3 (Or.inl rfl) _ (sd 3) 0 rfl rfl rfl hs3
    · exact D.modelSector_cross 4 (Or.inr rfl) _ (sd 4) 0 rfl rfl rfl hs4
  have hA : tripleEndpointMass D.t=D.B+D.K := by
    change tripleEndpointMass t=tripleMiddleMass t+tripleCrossEndpoints t
    unfold tripleEndpointMass tripleMiddleMass tripleCrossEndpoints
    field_simp <;> ring
  have H := triple_physical_core_align D α β γ η ξ rfl rfl rfl hA
  have hlast : tripleLoadScore t d' R ≤ tripleLoadScore t d' S' := by
    unfold tripleLoadScore tripleLoadCore
    rw [hRrep,hSrep]
    exact mul_le_mul_of_nonneg_left H (Finset.prod_nonneg (fun i _=>hd' i))
  exact hscore.trans hlast
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz001 Astra2.Zz004 Astra2.Zz003 Matrix
open scoped Matrix ComplexOrder BigOperators
theorem good_loaded_selected_triple_join {H : Finset Cell}
    (a b : ℤ)
    (hC : closedFullCluster H (tripleCluster a b))
    (p : Zz009 (tripleRoot a b) H)
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 3) : cellsOf (triplePhysicalCenter a b k)⊆H :=
    triple_center_full hC k
  have protect (A : Vertex → Vertex→ℝ) (R : Vertex→ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (triplePhysicalCenter a b k)) ∧
        ∀ k,unloadedAt A R (triplePhysicalPort a b k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : triplePhysicalCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := Zz361 a b k
      rw [hj]
      have hk := hfull (Zz359 k)
      generalize he : triplePhysicalCenter a b (Zz359 k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 5) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 5) (u : Vertex) (hu' : u∈tripleGlobalSet a b) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu'
    exact triple_sector_protected_safe hC p i k
  let ψ := tripleTreePhase a b θ
  let θ₀ : Vertex → Vertex→ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (tripleTreePotential a b θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  obtain ⟨hg01,hg12,hgP⟩ := tripleTreePhase_zero a b θ hθ
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0 ≤ W' u v := (hn u v).trans (hle u v)
  have hpos (φ : Vertex → Vertex→ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex → Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1 ≤ R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H → Vertex) t).det :=
    Zz387 (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←Zz107 H θ W r (tripleTreePotential a b θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖ ≤ ‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [Zz057 _ (hpos ψ hψ W hW r hr).le,
    Zz057 _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    Zz212 p ψ hψ hC hg01 hg12 hgP W hW r hr hc hm t,
    Zz212 p θ₀ hθ₀ hC (by simp [θ₀]) (by simp [θ₀]) (by simp [θ₀]) W' hW' r' hr' hc' hm' t]
  let S (i : Fin 5) := Zz209 p i ψ W r t
  let S' (i : Fin 5) := Zz209 p i θ₀ W' r' t
  let e (i : Fin 5) := (Zz205 p i ψ W r t).det.re
  let e' (i : Fin 5) := (Zz205 p i θ₀ W' r' t).det.re
  have he (i : Fin 5) : 0<e i :=
    (RCLike.pos_iff.mp (Zz206 p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 5) : 0<e' i :=
    (RCLike.pos_iff.mp (Zz206 p i θ₀ hθ₀ W' hW' r' hr' t)).1
  obtain ⟨hs0,hv0⟩ := Zz207 p 0 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hs1,hv1⟩ := Zz208 p ψ hψ W hW r hr t
  obtain ⟨hs2,hv2⟩ := Zz207 p 2 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hs3,hskew3,hv3,hb3⟩ := Zz204 p 3 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hs4,hskew4,hv4,hb4⟩ := Zz204 p 4 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hs0',hv0'⟩ := Zz207 p 0 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs1',hv1'⟩ := Zz208 p θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs2',hv2'⟩ := Zz207 p 2 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs3',hskew3',hv3',hb3'⟩ := Zz204 p 3 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs4',hskew4',hv4',hb4'⟩ := Zz204 p 4 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
  have hval (i : Fin 5) : TripleLoadValid i (S i) := by
    fin_cases i <;> simp only [TripleLoadValid] <;> norm_num
    · exact hs0
    · exact hs1
    · exact hs2
    · exact ⟨⟨hs3 0,hs3 1⟩,hskew3⟩
    · exact ⟨⟨hs4 0,hs4 1⟩,hskew4⟩
  have hval' (i : Fin 5) : TripleLoadValid i (S' i) := by
    fin_cases i <;> simp only [TripleLoadValid] <;> norm_num
    · exact hs0'
    · exact hs1'
    · exact hs2'
    · exact ⟨⟨hs3' 0,hs3' 1⟩,hskew3'⟩
    · exact ⟨⟨hs4' 0,hs4' 1⟩,hskew4'⟩
  have hsameself (i : Fin 5) (hi : i=0∨i=2) (T : Matrix (Fin 2) (Fin 2) ℂ)
      (hT : T.PosSemidef) :
      e' i*(1+S' i+T).det.re ≤ e' i*(1+S' i+Astra2.Zz002.alignedSamePort T).det.re :=
    Zz328 p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
      (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl) (protected_restrict (hsub i) W' r' hp')
      (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
  have hcrossself (i : Fin 5) (hi : i=3∨i=4) (T : Matrix (Fin 2) (Fin 2) ℂ)
      (hTd : ∀ j,0 ≤ T j j) (hTk : star (T 1 0)= -T 0 1) :
      e' i*(1+S' i+T).det.re ≤ e' i*(1+S' i+alignedOppositePort T).det.re :=
    Zz326 p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
      (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl) (protected_restrict (hsub i) W' r' hp')
      (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hTd hTk
  have h0' := Zz276 (e' 0) (he' 0) (S' 0) hs0' (hsameself 0 (Or.inl rfl))
  have h1' := rootAny_loadedTripleMiddle_zero_shape p W' hW' r' hr' t
  have h2' := Zz276 (e' 2) (he' 2) (S' 2) hs2' (hsameself 2 (Or.inr rfl))
  have h3' := Zz065 (e' 3) (he' 3) (S' 3) hs3' hskew3'
    (hcrossself 3 (Or.inl rfl) (S' 3) hs3' hskew3')
  have h4' := Zz065 (e' 4) (he' 4) (S' 4) hs4' hskew4'
    (hcrossself 4 (Or.inr rfl) (S' 4) hs4' hskew4')
  have hmid (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : TripleLoadValid i T) :
      e i*(1+S i+T).det.re ≤ e' i*(1+S' i+alignedTripleOutside i T).det.re := by
    by_cases h1 : i=1
    · subst i
      have hT' : T.PosSemidef := by simpa [TripleLoadValid] using hT
      simpa only [alignedTripleOutside,if_pos rfl,if_true] using
        selected_triple_middle_load_compare p (hgood 1) (hsafe 1) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub 1) W r hp) (protected_restrict (hsub 1) W' r' hp') hm hm' t ht T hT'
    · by_cases hi : i=0∨i=2
      · have hb : i=0∨i=1∨i=2 := by tauto
        have hT' : T.PosSemidef := by simpa [TripleLoadValid,hb] using hT
        simpa only [alignedTripleOutside,if_neg h1,if_pos hi] using
          Zz328 p i hi (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
            (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
      · have hsmall : ∀ j : Fin 5, j≠1→¬(j=0∨j=2) → j=3∨j=4 := by decide +kernel
        have hj := hsmall i h1 hi
        have hb : ¬(i=0∨i=1∨i=2) := by tauto
        have hT' : (∀ j,0 ≤ T j j)∧star (T 1 0)= -T 0 1 := by simpa [TripleLoadValid,hb] using hT
        simpa only [alignedTripleOutside,if_neg h1,if_neg hi,alignedOppositePort] using
          Zz326 p i hj (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
            (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'.1 hT'.2
  have H := triple_compare_all_loaded t ht e e' S S' hval hval'
    (fun i=>(he i).le) (fun i=>(he' i).le) hv0' hv1' hv2' hv3' hv4' hb3' hb4'
    h0' h1' h2' h3' h4' hmid
  have hprod (ϕ : Vertex → Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex → Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1 ≤ R u) :
      ∏ i : Fin 5,(Zz205 p i ϕ A R t).det =
        ((∏ i : Fin 5,(Zz205 p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact Zz191 _ (Zz206 p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,mul_zero,add_zero]
  change (∏ i,e i)*(1+2*t^2)*(tripleLoadCore t S).det.re ≤
    (∏ i,e' i)*(1+2*t^2)*(tripleLoadCore t S').det.re
  calc
    _=(1+2*t^2)*tripleLoadScore t e S := by unfold tripleLoadScore;ring
    _ ≤ (1+2*t^2)*tripleLoadScore t e' S' := mul_le_mul_of_nonneg_left H (by positivity)
    _=_ := by unfold tripleLoadScore;ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
abbrev Zz011 (i : Fin 4) :=
  {k : Fin 2 // (i=0∧k=0)∨(i=1∧k=1)∨i=2∨i=3}
def Zz303 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (u : (rootAny_pairInterior p i⊕Fin 2)⊕Zz011 i) : Vertex :=
  Sum.elim (Zz226 p i) (fun k=>pairCenter a b o k.val) u
lemma selectedPairWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (u : (rootAny_pairInterior p i⊕Fin 2)⊕Zz011 i) :
    Zz303 p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((Zz222 p i u.val).mp u.property).1
  · apply (Zz236 p i (.inl (pairEnds i u))).mpr
    exact (pairPort_root_iff a b o i _).mpr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  · apply (Zz236 p i (.inr u.val)).mpr
    exact (pairCenter_root_iff a b o i u.val).mpr u.property
def selectedPairWholeSectorMap {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (u : (rootAny_pairInterior p i⊕Fin 2)⊕Zz011 i) : verts (p.part i) :=
  ⟨Zz303 p i u,selectedPairWholeSectorVertex_mem p i u⟩
theorem selectedPairWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) :
    Function.Bijective (selectedPairWholeSectorMap p i) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((Zz226 p i).injective e)
    · exact False.elim (Zz229 p i j k.val e)
    · exact False.elim (Zz229 p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 4⊕Fin 2)=Sum.inr k.val :=
        Zz141 a b o e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 4⊕Fin 2,w.val=pairGlobalVertex a b o k
    · obtain ⟨k,hk⟩ := h
      have hw : pairGlobalVertex a b o k∈verts (p.part i) := hk ▸ w.property
      have hr := (Zz236 p i k).mp hw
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
        (Zz222 p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩
noncomputable def selectedPairWholeSectorEquiv {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) :
    ((rootAny_pairInterior p i⊕Fin 2)⊕Zz011 i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedPairWholeSectorMap_bijective p i)
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.Zz001
def Zz299 (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    Fin 2⊕Zz011 i→Vertex :=
  Sum.elim (fun j=>pairPort a b o (pairEnds i j)) (fun k=>pairCenter a b o k.val)
def Zz293 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) :
    rootAny_pairInterior p i⊕(Fin 2⊕Zz011 i)→Vertex :=
  Sum.elim Subtype.val (Zz299 a b o i)
noncomputable def Zz291 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4) :
    (rootAny_pairInterior p i⊕(Fin 2⊕Zz011 i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_pairInterior p i) (Fin 2) (Zz011 i)).symm.trans
    (selectedPairWholeSectorEquiv p i)
lemma Zz292 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (u : rootAny_pairInterior p i⊕(Fin 2⊕Zz011 i)) :
    (Zz291 p i u).val=Zz293 p i u := by
  rcases u with u|(u|u) <;> rfl
noncomputable def Zz297 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex→Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_pairInterior p i) (Fin 2⊕Zz011 i) ℂ :=
  fun u=>Sum.elim (rootAny_pairB p i θ t u) (fun _=>0)
noncomputable def Zz298 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex→Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕Zz011 i) (rootAny_pairInterior p i) ℂ :=
  Sum.elim (rootAny_pairC p i θ t) (fun _ _=>0)
lemma Zz300 (a b : ℤ) (o : Fin 3) (i : Fin 4)
    (j : Fin 2⊕Zz011 i) :
    Zz299 a b o i j∈pairGlobalSet a b o := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (pairEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩
lemma Zz296 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (u : rootAny_pairInterior p i) : u.val∉pairGlobalSet a b o := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((Zz222 p i _).mp u.property).2 k he.symm
theorem selectedPairWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ φ W W' : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (pairPort a b o j)) (t : ℝ) :
    let U := pairGlobalSet a b o
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Zz293 p i) t =
    Matrix.fromBlocks (rootAny_loadedPairD p i θ W r t)
      (Zz297 p i θ t) (Zz298 p i θ t)
      (loadedShift (p.part i) φ W' r' (Zz299 a b o i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [Zz109 (p.part i) (pairGlobalSet a b o) (Zz293 p i)
        (.inl u) (.inl v) (Or.inl (Zz296 p i u)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₁₁,rootAny_loadedPairD,Zz105]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,Zz293,h]
  · rw [Zz109 (p.part i) (pairGlobalSet a b o) (Zz293 p i)
        (.inl u) (.inr v) (Or.inl (Zz296 p i u)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show Zz297 p i θ t u (.inl v)=rootAny_pairB p i θ t u v from rfl,
        rootAny_pair_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,Zz293,Zz299,
        ((hport (pairEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (pairCenter a b o v.val) :=
        fun h=>(Zz237 p i u v.val) (physical_edge_symm ((Zz244 p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,Zz293,Zz299,
        Zz297,hno]
  · rw [Zz109 (p.part i) (pairGlobalSet a b o) (Zz293 p i)
        (.inr u) (.inl v) (Or.inr (Zz296 p i v)) θ φ W W' r r' t]
    rw [Zz105,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show Zz298 p i θ t (.inl u) v=rootAny_pairC p i θ t u v from rfl,
        rootAny_pair_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,Zz293,Zz299,
        ((hport (pairEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (pairCenter a b o u.val) v.val :=
        fun h=>(Zz237 p i v u.val) ((Zz244 p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,Zz293,Zz299,
        Zz298,hno] <;> rfl
  · rw [Zz108 (p.part i) (pairGlobalSet a b o) (Zz293 p i)
        (.inr u) (.inr v)
        (Zz300 a b o i u) (Zz300 a b o i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,Zz105,Zz105]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,Zz293,h]
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.Zz001
theorem selectedPairRetainedCoupling_product {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex→Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_pairInterior p i) (rootAny_pairInterior p i) ℂ) :
    Zz298 p i θ t*X*Zz297 p i θ t =
      Matrix.fromBlocks (rootAny_pairC p i θ t*X*rootAny_pairB p i θ t)
        (0 : Matrix (Fin 2) (Zz011 i) ℂ)
        (0 : Matrix (Zz011 i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_pairInterior p i) :
      (Zz298 p i θ t*X) (.inl j) k=(rootAny_pairC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : Zz011 i) (k : rootAny_pairInterior p i) :
      (Zz298 p i θ t*X) (.inr j) k=0 := by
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
  · simp [Matrix.mul_apply,Zz297]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,Zz297]
theorem Zz304 {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : Zz009 (pairRoot a b o) H) (i : Fin 4)
    (θ φ W W' : Vertex→Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (pairPort a b o j)) (t : ℝ) :
    let U := pairGlobalSet a b o
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i)→Vertex) t).det =
      (rootAny_loadedPairD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (Zz299 a b o i) t+
        Matrix.fromBlocks (rootAny_loadedPairS p i θ W r t)
          (0 : Matrix (Fin 2) (Zz011 i) ℂ)
          (0 : Matrix (Zz011 i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := pairGlobalSet a b o
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i)→Vertex) t
  change M.det=_
  have hM : M.submatrix (Zz291 p i) (Zz291 p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (Zz293 p i) t := by
    unfold M
    rw [Zz105,Zz105]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,Zz292,
      (Zz291 p i).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedPairD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (Zz200 p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (Zz291 p i),hM,
    selectedPairWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedPairRetainedCoupling_product]
  have hs : - (rootAny_pairC p i θ t*(rootAny_loadedPairD p i θ W r t)⁻¹*
      rootAny_pairB p i θ t)=rootAny_loadedPairS p i θ W r t := by
    rw [Zz202]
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
theorem selected_pair_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : Zz009 (pairRoot a b o) H)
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
    (M : Matrix (Fin 2⊕Zz011 i) (Fin 2⊕Zz011 i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k→M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (Zz299 a b o i j) (Zz299 a b o i k)→M j k=0) :
    ((rootAny_loadedPairD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedPairS p i θ W r t)
        (0 : Matrix (Fin 2) (Zz011 i) ℂ)
        (0 : Matrix (Zz011 i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det*
      (Zz177 M+Matrix.fromBlocks
        (rootAny_loadedPairS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (Zz011 i) ℂ)
        (0 : Matrix (Zz011 i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := Zz299 a b o i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_pairInterior p i⊕(Fin 2⊕Zz011 i))=Sum.inr k := by
      apply (Zz291 p i).injective
      apply Subtype.ext
      simpa only [Zz292,Zz293,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    Zz186 (p.part i) f hf M hdiag hskew hzero t ht
  let U := pairGlobalSet a b o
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
  have hpos (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (B : Vertex→Vertex→ℝ) (hB : ∀ u v,B v u=B u v)
      (P : Vertex→ℝ) (hP : ∀ u,1 ≤ P u) :
      0<(loadedShift (p.part i) ϕ B P (Subtype.val : verts (p.part i)→Vertex) t).det :=
    Zz387 (loadedAdj (p.part i) ϕ B Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts (p.part i)=>z.val.2.2) false
      (loadedAdj_hermitian (p.part i) ϕ hϕ B hB Subtype.val)
      (loadedAdj_same_color (p.part i) ϕ B Subtype.val) t
  rw [Zz057 _ (hpos F hF A hA R hR).le,
    Zz057 _ (hpos (fun _ _=>0) (by simp) A' hA' R' hR').le] at H
  have hL := Zz304 p i θ φ W X hθ hW r ρ hr hport t
  have hQ := Zz304 p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (Zz299 a b o i) t=
      Zz177 M := hM'
  change loadedShift (p.part i) φ X ρ (Zz299 a b o i) t=M at hM
  rw [hM] at hL
  rw [hM0,hθ0] at hQ
  change (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W X)
    (replaceSafeDiagonal U r ρ) (Subtype.val : verts (p.part i)→Vertex) t).det.re ≤
    (loadedShift (p.part i) (fun _ _=>0) (replaceSafePair U W' X)
      (replaceSafeDiagonal U r' ρ) (Subtype.val : verts (p.part i)→Vertex) t).det.re at H
  rw [hL,hQ] at H
  exact H
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem Zz322 {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : Zz009 (pairRoot a b o) H)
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
    (e : Zz011 i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k→M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (Zz299 a b o i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (Zz299 a b o i ((Equiv.sumCongr (Equiv.refl _) e).symm k))→M j k=0) :
    ((rootAny_loadedPairD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedPairS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det*
      (Zz177 M+Matrix.fromBlocks
        (rootAny_loadedPairS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕Zz011 i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕Zz011 i) := hdiag (E j)
  have hs (j k : Fin 2⊕Zz011 i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕Zz011 i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (Zz299 a b o i j)
        (Zz299 a b o i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (Zz299 a b o i (E.symm (E j)))
          (Zz299 a b o i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_pair_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Zz011 i) ℂ)
          (0 : Matrix (Zz011 i) (Fin 2) ℂ) 0 := by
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
open Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
def Zz301 (i : Fin 4) (hi : i=0∨i=1) :
    Zz011 i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨if i=0 then 0 else 1,by rcases hi with rfl|rfl <;> decide⟩
  left_inv := by
    intro k
    apply Subtype.ext
    have hk := k.property
    change (if i=0 then 0 else 1)=k.val
    rcases hi with rfl|rfl <;> simp_all
  right_inv := by intro k;cases k;rfl
lemma Zz302 (i : Fin 4) (hi : i=0∨i=1) (j : Fin 2) :
    ((Zz301 i hi).symm ()).val =
      pairPortCenterIndex (pairEnds i j) := by
  rcases hi with rfl|rfl <;> fin_cases j <;> rfl
def Zz294 (i : Fin 4) (hi : i=2∨i=3) :
    Zz011 i ≃ Fin 2 where
  toFun := Subtype.val
  invFun := fun k=>⟨k,by rcases hi with rfl|rfl <;> simp⟩
  left_inv := by intro k;rfl
  right_inv := by intro k;rfl
lemma Zz295 (i : Fin 4) (hi : i=2∨i=3) (j : Fin 2) :
    pairPortCenterIndex (pairEnds i j)=j := by
  rcases hi with rfl|rfl <;> fin_cases j <;> rfl
theorem selected_pair_star_physical_support {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : Zz009 (pairRoot a b o) H)
    (i : Fin 4) (hi : i=0∨i=1)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (Zz301 i hi)
    let f := (Zz299 a b o i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      Zz150 x y d φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (Zz152 x y d φ hd).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · cases k
    have he := (Zz234 p i j
      (pairCenter a b o (pairPortCenterIndex (pairEnds i j)))).mpr (Or.inl rfl)
    apply False.elim
    apply hn
    change IsEdge (p.part i) (pairPort a b o (pairEnds i j))
      (pairCenter a b o (((Zz301 i hi).symm ()).val))
    rw [Zz302 i hi j]
    exact he
  · cases j
    have he := (Zz234 p i k
      (pairCenter a b o (pairPortCenterIndex (pairEnds i k)))).mpr (Or.inl rfl)
    apply False.elim
    apply hn
    change IsEdge (p.part i) (pairCenter a b o (((Zz301 i hi).symm ()).val))
      (pairPort a b o (pairEnds i k))
    rw [Zz302 i hi k]
    exact physical_edge_symm he
  · cases j
    cases k
    exact (hjk rfl).elim
theorem selected_pair_path_physical_support {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : Zz009 (pairRoot a b o) H)
    (i : Fin 4) (hi : i=2∨i=3)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (Zz294 i hi)
    let f := (Zz299 a b o i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      Zz146 q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (Zz148 q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      apply False.elim
      apply hn
      change IsEdge (p.part i) (pairPort a b o (pairEnds i j)) (pairCenter a b o j)
      exact (Zz234 p i j _).mpr
        (Or.inl (congrArg (pairCenter a b o) (Zz295 i hi j).symm))
    · exact ((Zz148 q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      apply False.elim
      apply hn
      change IsEdge (p.part i) (pairCenter a b o j) (pairPort a b o (pairEnds i j))
      exact physical_edge_symm ((Zz234 p i j _).mpr
        (Or.inl (congrArg (pairCenter a b o) (Zz295 i hi j).symm)))
    · exact ((Zz148 q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i) (pairCenter a b o j) (pairCenter a b o k)
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact Zz235 p i hi
    · exact physical_edge_symm (Zz235 p i hi)
    · exact (hjk rfl).elim
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Matrix Astra2.Zz001 Astra2.Zz002
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem Zz323 {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : Zz009 (pairRoot a b o) H)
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
  apply Zz030 _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := Zz200 p i θ hθ W hW r hr t
  have hp1 := Zz200 p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := Zz322 p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (Zz301 i hi)
    (Zz150 x y d φ) (Zz152 x y d φ hd).1
    (Zz152 x y d φ hd).2.1
    (selected_pair_star_physical_support p i hi x y d φ hd)
  rw [Zz151 x y d φ hx hy] at H
  have hi0 : (rootAny_loadedPairD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H
theorem Zz321 {H : Finset Cell}
    {a b : ℤ} {o : Fin 3} (p : Zz009 (pairRoot a b o) H)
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
  apply Zz029 _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := Zz200 p i θ hθ W hW r hr t
  have hp1 := Zz200 p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := Zz322 p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (Zz294 i hi)
    (Zz146 q x d e φ) (Zz148 q x d e φ hd he).1
    (Zz148 q x d e φ hd he).2.1
    (selected_pair_path_physical_support p i hi q x d e φ hd he)
  rw [Zz147 q x d e φ hq.le hx] at H
  have hi0 : (rootAny_loadedPairD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedPairD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder BigOperators
theorem good_loaded_selected_pair_join {H : Finset Cell}
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o))
    (p : Zz009 (pairRoot a b o) H)
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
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
      obtain ⟨j,hj⟩ := Zz149 a b o k
      rw [hj]
      have hk := hfull (pairPortCenterIndex k)
      generalize he : pairCenter a b o (pairPortCenterIndex k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 4) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 4) (u : Vertex) (hu' : u∈pairGlobalSet a b o) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu'
    have h := selected_pair_partition_core_away a b o hu hv hiso p i
    rcases k with k|k
    · exact h.2 k
    · exact h.1 k
  let ψ := pairTreePhase a b o θ
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (pairTreePotential a b o θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  obtain ⟨hgC,hgP⟩ := pairTreePhase_zero a b o θ hθ
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0 ≤ W' u v := (hn u v).trans (hle u v)
  have hpos (φ : Vertex→Vertex→ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1 ≤ R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H→Vertex) t).det :=
    Zz387 (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←Zz107 H θ W r (pairTreePotential a b o θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖ ≤ ‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [Zz057 _ (hpos ψ hψ W hW r hr).le,
    Zz057 _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    Zz211 p ψ hψ hgC hgP W hW r hr hc hm t,
    Zz211 p θ₀ hθ₀ (by simp [θ₀]) (by simp [θ₀]) W' hW' r' hr' hc' hm' t]
  let S (i : Fin 4) := rootAny_loadedPairS p i ψ W r t
  let S' (i : Fin 4) := rootAny_loadedPairS p i θ₀ W' r' t
  let e (i : Fin 4) := (rootAny_loadedPairD p i ψ W r t).det.re
  let e' (i : Fin 4) := (rootAny_loadedPairD p i θ₀ W' r' t).det.re
  have he (i : Fin 4) : 0<e i :=
    (RCLike.pos_iff.mp (Zz200 p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 4) : 0<e' i :=
    (RCLike.pos_iff.mp (Zz200 p i θ₀ hθ₀ W' hW' r' hr' t)).1
  obtain ⟨hs0,hv0⟩ := Zz203 p 0 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hs1,hv1⟩ := Zz203 p 1 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hs2,hskew2,hv2⟩ := Zz199 p 2 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hs3,hskew3,hv3⟩ := Zz199 p 3 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hs0',hv0'⟩ := Zz203 p 0 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs1',hv1'⟩ := Zz203 p 1 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs2',hskew2',hv2'⟩ := Zz199 p 2 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs3',hskew3',hv3'⟩ := Zz199 p 3 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
  have hval (i : Fin 4) : PairLoadValid i (S i) := by
    fin_cases i
    · exact hs0
    · exact hs1
    · exact ⟨hs2,hskew2⟩
    · exact ⟨hs3,hskew3⟩
  have hval' (i : Fin 4) : PairLoadValid i (S' i) := by
    fin_cases i
    · exact hs0'
    · exact hs1'
    · exact ⟨hs2',hskew2'⟩
    · exact ⟨hs3',hskew3'⟩
  have hsameself (i : Fin 4) (hi : i=0∨i=1) (T : Matrix (Fin 2) (Fin 2) ℂ)
      (hT : T.PosSemidef) :
      e' i*(1+S' i+T).det.re ≤ e' i*(1+S' i+Astra2.Zz002.alignedSamePort T).det.re :=
    Zz323 p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
      (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl) (protected_restrict (hsub i) W' r' hp')
      (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
  have hcrossself (i : Fin 4) (hi : i=2∨i=3) (T : Matrix (Fin 2) (Fin 2) ℂ)
      (hTd : ∀ j,0 ≤ T j j) (hTk : star (T 1 0)= -T 0 1) :
      e' i*(1+S' i+T).det.re ≤ e' i*(1+S' i+alignedOppositePort T).det.re :=
    Zz321 p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
      (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl) (protected_restrict (hsub i) W' r' hp')
      (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hTd hTk
  have h0' := Zz276 (e' 0) (he' 0) (S' 0) hs0' (hsameself 0 (Or.inl rfl))
  have h1' := Zz276 (e' 1) (he' 1) (S' 1) hs1' (hsameself 1 (Or.inr rfl))
  have h2' := Zz065 (e' 2) (he' 2) (S' 2) hs2' hskew2'
    (hcrossself 2 (Or.inl rfl) (S' 2) hs2' hskew2')
  have h3' := Zz065 (e' 3) (he' 3) (S' 3) hs3' hskew3'
    (hcrossself 3 (Or.inr rfl) (S' 3) hs3' hskew3')
  have hmid (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : PairLoadValid i T) :
      e i*(1+S i+T).det.re ≤ e' i*(1+S' i+alignedPairOutside i T).det.re := by
    by_cases hi : i=0∨i=1
    · have hT' : T.PosSemidef := by simpa [PairLoadValid,hi] using hT
      simpa only [alignedPairOutside,if_pos hi] using
        Zz323 p i hi (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
    · have hsmall : ∀ j : Fin 4, ¬(j=0∨j=1) → j=2∨j=3 := by decide +kernel
      have hj : i=2∨i=3 := hsmall i hi
      have hT' : (∀ j,0 ≤ T j j)∧star (T 1 0)= -T 0 1 := by simpa [PairLoadValid,hi] using hT
      simpa only [alignedPairOutside,if_neg hi,alignedOppositePort] using
        Zz321 p i hj (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'.1 hT'.2
  have H := adjacent_pair_compare_all_loaded t ht e e' S S' hval hval'
    (fun i=>(he i).le) (fun i=>(he' i).le) hv0' hv1' hv2' hv3' h0' h1' h2' h3' hmid
  have hprod (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1 ≤ R u) :
      ∏ i : Fin 4,(rootAny_loadedPairD p i ϕ A R t).det =
        ((∏ i : Fin 4,(rootAny_loadedPairD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact Zz191 _ (Zz200 p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,mul_zero,add_zero]
  change (∏ i,e i)*(1+t^2)*(pairLoadCore t S).det.re ≤
    (∏ i,e' i)*(1+t^2)*(pairLoadCore t S').det.re
  calc
    _=(1+t^2)*pairLoadScore t e S := by unfold pairLoadScore;ring
    _ ≤ (1+t^2)*pairLoadScore t e' S' := mul_le_mul_of_nonneg_left H (by positivity)
    _=_ := by unfold pairLoadScore;ring
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz002
open scoped SimpleGraph
end Astra2.Zz002
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.Zz002
open scoped SimpleGraph BigOperators
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.Zz002
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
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
  Zz387 (loadedAdj (p.part i) θ w Subtype.val) _
    (fun u=>by dsimp; linarith [hr u.val]) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
theorem loadedSector_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    (loadedSectorS p i θ w r t).PosSemidef ∧
      (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).Valid (t^2) :=
  Zz401 (loadedAdj (p.part i) θ w Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
    (nextSameColor p i) (nextSameColor_inj p i) (sectorZ p i θ) (fun j=>phaseZ_norm θ _ _)
end Astra2.Zz001.Geometry.Zz007.SharedCase
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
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
        Zz105,Zz105]
      simp only [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,
        internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 3=>loadedSectorD p k θ w r t) u v h,Zz105]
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
end Astra2.Zz001.Geometry.Zz007.SharedCase
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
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
  rw [Zz279 _ _ _ hD,←Finset.sum_neg_distrib]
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
    rw [Zz105,Zz105]
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    loadedGlobal_fromBlocks p θ hθ hg w r hc htm t]
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [det_sector_schur _ _ _ _ (Zz037 _ hD),
    Zz069,loadedGlobalSchur_sum p θ hθ w hw r hr t,sub_neg_eq_add,centralBlock_det_eliminate]
end Astra2.Zz001.Geometry.Zz007.SharedCase
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
open Astra2.Zz002 Astra2.Zz004 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem loaded_weighted_sector_spoke_matrix {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (R : Vertex → ℝ)
    (hc0 : unloadedAt W R (a,b,s))
    (ht0 : ∀ k,unloadedAt W R (terminal a b s k))
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (fun x y=>centerSpokeWeight c u v α β t x y*W x y)
      (fun z=>portLoadR u v 0 d z*R z)
      (fun z=>(sectorBodyEquiv p i z).val) t)=
      Matrix.fromBlocks (Matrix.fromBlocks (loadedSectorD p i θ W R t) (sectorB p i θ t)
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
  have hθ' := Zz043 c u v φ θ hcU hcV hθ
  have hsqrt : (Real.sqrt (1+d))^2=1+d := Real.sq_sqrt (by positivity)
  have htα : t*(α/t)=α := by field_simp [ne_of_gt ht]
  have htβ : t*(β/t)=β := by field_simp [ne_of_gt ht]
  have hC' (z : sectorInterior p i) : z.val≠(a,b,s) := hC z
  have hwC (z : Vertex) : W c z=1 := (hc0.2 z).1
  have hwCr (z : Vertex) : W z c=1 := (hc0.2 z).2
  have hwU (z : Vertex) : W u z=1 := ((ht0 (sectorEnds i 0)).2 z).1
  have hwUr (z : Vertex) : W z u=1 := ((ht0 (sectorEnds i 0)).2 z).2
  have hwV (z : Vertex) : W v z=1 := ((ht0 (sectorEnds i 1)).2 z).1
  have hwVr (z : Vertex) : W z v=1 := ((ht0 (sectorEnds i 1)).2 z).2
  have hrC : R c=1 := hc0.1
  have hrU : R u=1 := (ht0 (sectorEnds i 0)).1
  have hrV : R v=1 := (ht0 (sectorEnds i 1)).1
  have hwT (j : Fin 2) (z : Vertex) : W (terminal a b s (sectorEnds i j)) z=1 :=
    ((ht0 (sectorEnds i j)).2 z).1
  have hwTr (j : Fin 2) (z : Vertex) : W z (terminal a b s (sectorEnds i j))=1 :=
    ((ht0 (sectorEnds i j)).2 z).2
  have hW (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      centerSpokeWeight (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) α β t x y=1 :=
    Zz048 c u v α β t x y hx hy
  have hP (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      phaseZ (centerSpokePhase (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) φ θ) x y=phaseZ θ x y := by
    unfold phaseZ
    rw [Zz047 c u v φ θ x y hx hy]
  rw [Zz105]
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y
  · have H := congrFun (congrFun (Zz105 (p.part i) θ W R
        (Subtype.val : sectorInterior p i → Vertex) t) x) y
    by_cases h : x=y <;> simpa [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,WeightedDet.weightedPhaseMatrix,Zz281,
      loadedSectorD,c,u,v,portLoadR,hU,hV,hC,hC',hW,hP,h] using H.symm
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,Zz281,Zz282,
      hW,hP,hC',terminal_ne_center,hwT,hwTr]
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      Zz281,Zz280,c,hnoRev]
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,Zz281,Zz282,
      hW,hP,hC',terminal_ne_center,hwT,hwTr]
  · have hno' : ∀ j k : Fin 2,¬IsEdge (p.part i)
          (terminal a b s (sectorEnds i j)) (terminal a b s (sectorEnds i k)) := by
      intro j k h
      exact Zz185 h (by rw [terminal_color,terminal_color])
    fin_cases x <;> fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,Zz282,portLoadR,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,spokePortD,Matrix.diagonal_apply,u,v,huV,huV.symm,hno',hsqrt,hwU,hwUr,hwV,hwVr,hrU,hrV]
  · have hrevU := physical_edge_symm heU
    have hrevV := physical_edge_symm heV
    fin_cases x <;>
      simp [WeightedDet.weightedPhaseMatrix,Zz282,Zz280,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,spokeCol,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,hrevU,hrevV,hwCr,hwC]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      Zz281,Zz280,c,hno]
  · fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,Zz282,Zz280,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,spokeRow,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,heU,heV,hwCr,hwC]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [WeightedDet.weightedPhaseMatrix,Zz280,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,portLoadR,c,u,v,hcU,hcV,Matrix.one_apply,hrC]
end Astra2.Zz001.Geometry.Zz007.SharedCase
end
section
namespace Astra2.Zz002
open scoped SimpleGraph BigOperators
theorem figure_eight_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card=Fintype.card V+1)
    (r : Fin 5 → V) (hr : Function.Injective r)
    (hcore : ∀ i j,G.Adj (r i) (r j) ↔ figureEightAdj i j)
    (hproper : ∃ v : V,v∉Finset.univ.image r) :
    ∃ v : V,v∉Finset.univ.image r ∧ G.degree v=1 := by
  classical
  let C := Finset.univ.image r
  letI : Nontrivial V := ⟨r 0,r 1,hr.ne (by decide)⟩
  have hinner (i : Fin 5) : (G.neighborFinset (r i)∩C).card=(if i=0 then 4 else 2) := by
    let N := Finset.univ.filter (figureEightAdj i)
    have he : G.neighborFinset (r i)∩C=N.image r := by
      ext v
      simp only [C,N,Finset.mem_inter,SimpleGraph.mem_neighborFinset,
        Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨h,⟨j,rfl⟩⟩
        exact ⟨j,(hcore i j).mp h,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(hcore i j).mpr h,j,rfl⟩
    rw [he,Finset.card_image_of_injective _ hr]
    change (Finset.univ.filter (figureEightAdj i)).card=_
    have f0 : Finset.univ.filter (figureEightAdj 0)={1,2,3,4} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f1 : Finset.univ.filter (figureEightAdj 1)={0,2} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f2 : Finset.univ.filter (figureEightAdj 2)={0,1} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f3 : Finset.univ.filter (figureEightAdj 3)={0,4} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f4 : Finset.univ.filter (figureEightAdj 4)={0,3} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    fin_cases i
    · change (Finset.univ.filter (figureEightAdj 0)).card=4
      rw [f0];decide
    · change (Finset.univ.filter (figureEightAdj 1)).card=2
      rw [f1];decide
    · change (Finset.univ.filter (figureEightAdj 2)).card=2
      rw [f2];decide
    · change (Finset.univ.filter (figureEightAdj 3)).card=2
      rw [f3];decide
    · change (Finset.univ.filter (figureEightAdj 4)).card=2
      rw [f4];decide
  by_contra hn
  push Not at hn
  let base (v : V) : ℕ := 2+if v=r 0 then 2 else 0
  have hbase (v : V) : base v≤G.degree v := by
    by_cases h : v∈C
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      have hh := Finset.card_le_card (Finset.inter_subset_left : G.neighborFinset (r i)∩C⊆G.neighborFinset (r i))
      rw [hinner,G.card_neighborFinset_eq_degree] at hh
      by_cases hi : i=0 <;> simpa [base,hr.eq_iff,hi] using hh
    · have h0 : v≠r 0 := fun h'=>h (h'.symm ▸ Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
      have hd := hconn.preconnected.degree_pos_of_nontrivial v
      have hh := hn v h
      simp [base,h0]
      omega
  have htotal : (∑ v : V,base v)=∑ v : V,G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [base,Finset.sum_add_distrib]
    omega
  have hdeg (v : V) : G.degree v=base v :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ)=>hbase v).mp htotal) v (Finset.mem_univ _)).symm
  have hstable (u v : V) (had : G.Adj u v) (hu : u∈C) : v∈C := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have hc : (G.neighborFinset (r i)).card≤(G.neighborFinset (r i)∩C).card := by
      rw [G.card_neighborFinset_eq_degree,hdeg,hinner]
      by_cases hi : i=0 <;> simp [base,hr.eq_iff,hi]
    have he : G.neighborFinset (r i)∩C=G.neighborFinset (r i) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
    have hv : v∈G.neighborFinset (r i) := (G.mem_neighborFinset (r i) v).mpr had
    rw [←he] at hv
    exact (Finset.mem_inter.mp hv).2
  obtain ⟨w,hw⟩ := hproper
  obtain ⟨p⟩ := hconn.preconnected (r 0) w
  have along {a b : V} (p : G.Walk a b) : a∈C→b∈C := by
    induction p with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      exact ih (hstable a b hab ha)
  exact hw (along p (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩))
end Astra2.Zz002
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz002
open scoped SimpleGraph BigOperators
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
open scoped SimpleGraph
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz002 (figureEightAdj)
open scoped SimpleGraph BigOperators
structure SharedClusterLayout (H : Finset Cell) (a b : ℤ) (k : Fin 3) where
  p : SharedCase.SectorPartition (coreCells (leftA a b k) (leftB a b k) true) H
  rightInside : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k)
  hBpart : ∀ i,IsBenzenoid (p.part i)
  hRightUnique : ∀ w : Vertex,cellsOf w⊆p.part (sharedIndex k)→w=sharedRight a b k
  hOuterCata : ∀ i,i≠sharedIndex k→∀ w∈verts (p.part i),(cellsOf w∩p.part i).card≤2
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz001.Geometry.Zz007
open scoped SimpleGraph BigOperators
theorem sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 := primal_cycle_mod (p.part i) hB hcata q hq
end Astra2.Zz001.Geometry.Zz007.SharedCase
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv
lemma sector_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := sector_all_cycle_parity p i hB hcata (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.Zz067 J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))
theorem sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ := by
  exact WeightedDet.Zz395 _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>sector_cycleType_any_embedding p i hB hcata f σ hσ)
theorem sector_artificial_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (σ : Perm ι) (hσ : σ u=v)
    (hedge : ∀ x,σ x≠x → x≠u → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  exact FluxPermCycle.Zz126 G
    (fun _ q hq=>sector_all_cycle_parity p i hB hcata q hq) f (a,b,s) ho u v huv
    ((primal_adj _ _ _).mpr hu) ((primal_adj _ _ _).mpr hv).symm σ hσ
    (fun x hx hxu=>(primal_adj _ _ _).mpr (hedge x hx hxu))
theorem sector_directed_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    let M := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    ‖(WeightedDet.addArc M u v).det-M.det‖≤‖(WeightedDet.addArc N u v).det-N.det‖ := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v,WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.Zz397 _ _ _ _ _ huv ha
      (fun x y _=>phaseZ_norm θ (f x) (f y))
      (sector_artificial_cycleType_any_embedding p i hB hcata f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
theorem sector_directed_zero_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) :
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    0≤(WeightedDet.addArc N u v).det-N.det := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.Zz398 _ _ _ _ huv ha
      (sector_artificial_cycleType_any_embedding p i hB hcata f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
end Astra2.Zz001.Geometry.Zz007.SharedCase
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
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
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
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
  apply Zz096 D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(sectorD p i θ t).det‖≤‖(sectorD p i θ₀ t).det‖
    unfold sectorD
    rw [Zz184,Zz184]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound p i hB hcata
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
    exact sector_weighted_norm_bound p i hB hcata
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>localAmp_nonneg t ht _ _) θ
  · change ‖(Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound p i hB hcata (localPhysicalEmbedding p i) _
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
      intro h; exact Zz185 h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound p i hB hcata (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht) θ
theorem sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2) (t : ℝ) (ht : 0≤t) :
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
    intro h; exact Zz185 h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
  have hh : 0≤(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.inr 0) (Sum.inr 1)).det-(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [local_sector_matrix_eq _ _ _ hθ]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg p i hB hcata (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : sectorS p i θ t= -C*D⁻¹*B := sectorS_eq p i θ t
  rw [←hs,Zz191 D.det hdpos.le] at hh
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
end Astra2.Zz001.Geometry.Zz007.SharedCase
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
open Astra2.Zz002 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
lemma Zz044 (c u v : Vertex) :
    centerSpokePhase c u v 0 (fun _ _=>0)=fun _ _=>0 := by
  funext x y
  simp [centerSpokePhase,portPhase]
end Astra2.Zz001.Geometry.Zz007.SharedCase
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007 Astra2.Zz001
open Astra2.Zz002 Astra2.Zz004 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
end Astra2.Zz001.Geometry.Zz007.SharedCase
namespace Astra2.Zz002
open Astra2.Zz004 Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
lemma Zz274 (x φ : ℝ) (hx : 0≤x) :
    (sameColorStar x φ-1).PosSemidef := by
  let F : Matrix (Fin 1) (Fin 2) ℂ := fun _ j=>if j=0 then 1 else phase φ
  have H := (Matrix.PosSemidef.diagonal (fun _ : Fin 1=>show 0≤(x:ℂ) by exact_mod_cast hx)).conjTranspose_mul_mul_same F
  have hunit : star (phase φ)*phase φ=1 := by
    rw [phase_star,phase,phase,←Complex.exp_add]
    simp
  have he : sameColorStar x φ-1=Fᴴ*(Matrix.diagonal (fun _ : Fin 1=>(x:ℂ)))*F := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Matrix.sub_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [F,sameColorStar,phase_star] <;> try ring
    have hu : phase (-φ)*phase φ=1 := by rw [←phase_star,hunit]
    rw [show phase (-φ)*(x:ℂ)*phase φ=(x:ℂ)*(phase (-φ)*phase φ) by ring,hu,mul_one]
  rw [he]
  exact H
lemma sameColorStar_load_align (x φ : ℝ) (hx : 0≤x) :
    alignedSamePort (sameColorStar x φ-1)=sameColorStar x 0-1 := by
  have H : ‖(x:ℂ)*phase φ‖=x := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hunit : ‖phase φ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alignedSamePort,sameColorStar,Matrix.sub_apply,Matrix.one_apply,H,phase_zero,
      abs_of_nonneg hx,hunit]
theorem Zz329 (D : ℂ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (x : ℝ) (hx : 0<x)
    (hmax : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      (D*(1+S+T).det).re≤(D*(1+S+alignedSamePort T).det).re) :
    S 0 1=-(‖S 0 1‖:ℂ) := by
  have hp (φ : ℝ) : 0≤D*(sameColorStar x φ+S).det := by
    have H := (Matrix.PosSemidef.one.add hS).add (Zz274 x φ hx.le)
    have he : 1+S+(sameColorStar x φ-1)=sameColorStar x φ+S := by abel
    rw [he] at H
    exact mul_nonneg hD.le H.det_nonneg
  apply sameColorStar_phase_max_forces_sign D hD S (fun _=>hS.diag_nonneg)
    (hS.isHermitian.apply 0 1) x hx hp
  intro φ
  have H := hmax (sameColorStar x φ-1) (Zz274 x φ hx.le)
  rw [sameColorStar_load_align x φ hx.le] at H
  rw [show 1+S+(sameColorStar x φ-1)=sameColorStar x φ+S by abel,
      show 1+S+(sameColorStar x 0-1)=sameColorStar x 0+S by abel] at H
  rw [Zz057 _ (hp φ),Zz057 _ (hp 0)]
  exact H
end Astra2.Zz002
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz002 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
open Astra2.Zz002 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem Zz123 {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (R : Vertex → ℝ)
    (hW : ∀ x y,W y x=W x y) (hR : ∀ z,1≤R z)
    (hc0 : unloadedAt W R (a,b,s))
    (ht0 : ∀ k,unloadedAt W R (terminal a b s k))
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (fun x y=>centerSpokeWeight c u v α β t x y*W x y)
      (fun z=>portLoadR u v 0 d z*R z)
      (Subtype.val : verts (p.part i)→Vertex) t).det =
      (loadedSectorD p i θ W R t).det*(1+loadedSectorS p i θ W R t+spokeCorrection α β d φ).det := by
  classical
  dsimp only
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  let w := fun x y=>centerSpokeWeight c u v α β t x y*W x y
  let r := fun z=>portLoadR u v 0 d z*R z
  let ψ := centerSpokePhase c u v φ θ
  let e := sectorBodyEquiv p i
  have he : (loadedShift (p.part i) ψ w r (Subtype.val : verts (p.part i)→Vertex) t).submatrix e e =
      loadedShift (p.part i) ψ w r (fun z=>(e z).val) t := by
    ext x y
    simp [Zz105,Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,e.injective.eq_iff]
  letI : Invertible (loadedSectorD p i θ W R t) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ W hW R hR t)))
  change (loadedShift (p.part i) ψ w r Subtype.val t).det=_
  rw [←Matrix.det_submatrix_equiv_self e,he]
  change (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (fun x y=>centerSpokeWeight c u v α β t x y*W x y)
      (fun z=>portLoadR u v 0 d z*R z) (fun z=>(sectorBodyEquiv p i z).val) t).det=_
  rw [loaded_weighted_sector_spoke_matrix p i θ hθ W R hc0 ht0 t α β d φ ht hd,
    two_spoke_body_det,loadedSectorS_eq]
end Astra2.Zz001.Geometry.Zz007.SharedCase
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007 Astra2.Zz001
open Astra2.Zz002 Astra2.Zz004 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem Zz090 {H : Finset Cell}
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
    Zz383 T (fun _=>hT.diag_nonneg)
      (hT.isHermitian.apply 0 1) (Zz189 T hT)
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
  have hws := Zz046 c u v α β t
  have hwFn := Zz045 c u v α β t hα hβ ht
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
  have hψ := Zz043 c u v φ θ hcU hcV hθ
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
    exact Zz387 (loadedAdj (p.part i) f A Subtype.val) _
      (fun z=>by dsimp;linarith [hD z.val]) (fun z : verts (p.part i)=>z.val.2.2) s
      (loadedAdj_hermitian (p.part i) f hf A hA Subtype.val)
      (loadedAdj_same_color (p.part i) f A Subtype.val) t
  rw [Zz057 _ (hpos ψ hψ w hw r hr).le,
    Zz057 _ (hpos (fun _ _=>0) (by simp) w' hw' r' hr').le] at H
  have h1 := Zz123 p i θ hθ W R hW hR hc0 ht0 t α β d φ ht hd
  have h2 := Zz123 p i (fun _ _=>0) (by simp) W' R'
    hW' hRp hc0' ht0' t α β d 0 ht hd
  dsimp only at h1 h2
  rw [hrep] at h1
  rw [hrep',Zz044] at h2
  dsimp [ψ,w,w',r,r',wF,rF,c,u,v] at H
  rw [h1,h2] at H
  exact H
end Astra2.Zz001.Geometry.Zz007.SharedCase
end
section
namespace Astra2.Zz002
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators
theorem Zz087 (x : ℝ) (hx : 0≤x)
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
  have hK : (O-1).PosSemidef := Zz083 x hx _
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
  obtain ⟨Q,hQ,hQ',hQT,hdata,hdet⟩ := Zz023 T hT.isHermitian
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
theorem Zz085 (x : ℝ) (hx : 0≤x)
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
  obtain ⟨R0,hR0,hdata0,h0⟩ := Zz087 x hx 0 d d' S S' hS hS' hd (hmid 0)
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
  obtain ⟨R1,hR1,hdata1,h1⟩ := Zz087 x hx 1 d0 d' S0 S' hS0 hS' hd0 hm1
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
  obtain ⟨R2,hR2,hdata2,h2⟩ := Zz087 x hx 2 d1 d' S1 S' hS1 hS' hd1 hm2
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
  have hlast := Zz086 x d2 d' S2 S' hx hS2 hS'
    (fun j=>by rw [hdata];exact hV' j) hV' hsgn (fun j=>by
      rw [hdata]
      exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩)
  exact h0.trans (h1.trans (h2.trans hlast))
end Astra2.Zz002
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz002 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open Astra2.Zz001 Astra2.Zz002 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
theorem good_loaded_edgeDisjoint_join (H : Finset Cell)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H)
    (hg : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hWle R R' hR hRle hprot hprot' t ht
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := Zz404 θ (a,b,s) hθ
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
    obtain ⟨ha,hb⟩ := Zz075 H hp a b s htri p i
    exact SharedCase.Zz090 p i (hg i) ha hb ψ hψ
      W W' hW hW' hn hWle R R' hR hRle (protected_restrict (hsub i) W R hprot)
      (protected_restrict (hsub i) W' R' hprot') hc hm hc' hm' t ht T hT
  have hmid0 (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      ((D' i).det*(1+S' i+T).det).re≤((D' i).det*(1+S' i+alignedSamePort T).det).re := by
    obtain ⟨ha,hb⟩ := Zz075 H hp a b s htri p i
    exact SharedCase.Zz090 p i (hg i) ha hb θ₀ hθ₀
      W' W' hW' hW' hn' (fun _ _=>le_rfl) R' R' hR' (fun _=>le_rfl)
      (protected_restrict (hsub i) W' R' hprot') (protected_restrict (hsub i) W' R' hprot')
      hc' hm' hc' hm' t ht T hT
  have hsign (i : Fin 3) : S' i 0 1≤0 := by
    have H := Zz329 (D' i).det (hD' i)
      (S' i) (hV' i).1 (t^2) (pow_pos ht 2) (hmid0 i)
    rw [H]
    exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg _)
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (P : Vertex→ℝ) (hP : ∀ u,1≤P u) :
      0<(loadedShift H f A P (Subtype.val : verts H→Vertex) t).det :=
    Zz387 (loadedAdj H f A Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts H=>z.val.2.2) s
      (loadedAdj_hermitian H f hf A hA Subtype.val)
      (loadedAdj_same_color H f A Subtype.val) t
  rw [←Zz106 H θ W R (a,b,s) Subtype.val t]
  change ‖(loadedShift H ψ W R Subtype.val t).det‖≤‖(loadedShift H θ₀ W' R' Subtype.val t).det‖
  rw [Zz057 _ (hpos ψ hψ W hW R hR).le,
    Zz057 _ (hpos θ₀ hθ₀ W' hW' R' hR').le,
    SharedCase.loaded_full_physical_det_factorization p ψ hψ hψg W hW R hR hc hm t,
    SharedCase.loaded_full_physical_det_factorization p θ₀ hθ₀ hθ₀g W' hW' R' hR' hc' hm' t]
  change ((∏ j,(D j).det)*(gluedCore (t^2) S).det).re≤
    ((∏ j,(D' j).det)*(gluedCore (t^2) S').det).re
  have hprod (F : Fin 3→ℂ) (hF : ∀ j,0<F j) :
      ∏ j,F j=((∏ j,(F j).re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    exact Zz191 _ (hF j).le
  rw [hprod (fun j=>(D j).det) hD,hprod (fun j=>(D' j).det) hD']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply Zz085 (t^2) (sq_nonneg t)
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix
theorem Zz089 (H : Finset Cell) (hB : IsBenzenoid H)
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma Zz016 (a b : ℤ) (s : Bool) {z : Cell}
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
  have hca := (Zz016 c d t (e ▸ ha)).1
  have hdb := (Zz016 c d t (e ▸ hb)).2
  have hac := (Zz016 a b s (e.symm ▸ hc)).1
  have hbd := (Zz016 a b s (e.symm ▸ hd)).2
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
lemma Zz017 (u v : Vertex) (hne : u≠v) :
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
lemma Zz125 (H : Finset Cell)
    (h : ¬∃ u v : Vertex,cellsOf u⊆H ∧ cellsOf v⊆H ∧ lace u v) :
    edgeDisjointCores H := by
  intro u v hu hv hne
  have hle := Zz017 u v hne
  by_contra hn
  exact h ⟨u,v,hu,hv,⟨hne,by omega⟩⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix
def Zz060 (H : Finset Cell) : Prop :=
  ∀ u v : Vertex,cellsOf u⊆H → cellsOf v⊆H → lace u v →
    locallyIsolatedPair H u v
lemma coreAdjacencyIsMatching_restrict {S H : Finset Cell} (hle : S⊆H)
    (hp : Zz060 H) : Zz060 S := by
  intro u v hu hv hl w hw hwu hwv
  exact hp u v (hu.trans hle) (hv.trans hle) hl w (hw.trans hle) hwu hwv
theorem Zz088 (H : Finset Cell)
    (hB : IsBenzenoid H) (hp : Zz060 H) : GoodLoadedBody H := by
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
    · exact Zz089 H hB (Zz125 H hpair)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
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
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
def Zz061 (H : Finset Cell) : Prop :=
  ∀ u v w : Vertex,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    u≠w → lace u v → lace v w → closedFullCluster H ({u,v,w}:Finset Vertex)
theorem coreClustersAtMostThree_restrict {S H : Finset Cell}
    (hsub : S⊆H) (hp : Zz061 H) :
    Zz061 S := by
  intro u v w hu hv hw huw huv hvw
  have HC := hp u v w (hu.trans hsub) (hv.trans hsub) (hw.trans hsub) huw huv hvw
  refine ⟨?_,?_⟩
  · intro j hj
    have HJ : j=u∨j=v∨j=w := by simpa using hj
    rcases HJ with rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    exact HC.2 j hj k (hk.trans hsub) hkn
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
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
theorem Auto.cluster_scope (e : Auto) {H : Finset Cell} (h : Zz061 H) :
    Zz061 (H.image e.cell) := by
  intro u v w hu hv hw huw huv hvw
  obtain ⟨a,rfl⟩:=e.vert.surjective u
  obtain ⟨b,rfl⟩:=e.vert.surjective v
  obtain ⟨c,rfl⟩:=e.vert.surjective w
  have H := h a b c ((e.full_iff _ _).mp hu) ((e.full_iff _ _).mp hv) ((e.full_iff _ _).mp hw)
    (fun h=>huw (congrArg e.vert h)) ((e.lace_iff _ _).mp huv) ((e.lace_iff _ _).mp hvw)
  simpa only [Finset.image_insert,Finset.image_singleton] using e.closedCluster _ _ H
end Astra2.Zz001.Geometry.Zz007.TripleLattice
end
section
namespace Astra2.Zz001.Geometry.Zz007.TripleLattice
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
  rw [Zz105,Zz105]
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
end Astra2.Zz001.Geometry.Zz007.TripleLattice
end

end ClusterBaseC
