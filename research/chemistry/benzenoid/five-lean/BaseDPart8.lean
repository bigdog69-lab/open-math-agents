import BaseDPart7

namespace ClusterBaseD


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

/- Exact source component BenzenoidAdjacentPairAccretiveCoreV1 2c149b5c9f00162a2bbf1f4c63a2b0cc66aaa828 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Precisely the two physically different types of adjacent-pair sector
loads, excluding the stronger coefficient signs used only at final
phase alignment. -/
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
      rw [real_of_complex_nonneg _ (H.1 j)]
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

/-- A single genuine two-terminal Gram representation for every
sector. Injectivity of the actual port map makes only nine membership
cases necessary, instead of enumerating all sixty-four physical entries. -/
lemma pair_terminal_lift_gram (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :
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
  rw [pair_terminal_lift_gram i T,pair_terminal_lift_gram i (T+Tᴴ)]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

lemma pair_lift_psd (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (pairTerminalLift i T).PosSemidef := by
  rw [pair_terminal_lift_gram]
  exact hT.conjTranspose_mul_mul_same (pairTerminalSelector i)

/-- The selected two-center contribution's Hermitian part is the sum
of two actual rank-one positive terms. Its opposite-colour entries
are skew and cancel in the Hermitian part. -/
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

/-- Every mixed, successively replaced adjacent-pair core has a
positive semidefinite Hermitian load above its original identity.
No zero-flux sign or comparison invariant is assumed. -/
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

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/- Exact source component BenzenoidAdjacentPairCoreColourV1 7427fcfa506d07fe972da52605c4ec2f30058372 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

def adjacentPairPortColour (i : Fin 4) : Bool := decide (2 ≤ i.val)

lemma pair_load_colour_parity (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : PairLoadValid i S) (j k : Fin 2) :
    star (S k j)=
    if adjacentPairPortColour (pairEnds i j)=adjacentPairPortColour (pairEnds i k)
      then S j k else -S j k := by
  by_cases hi : i=0∨i=1
  · have H : S.PosSemidef := by simpa [PairLoadValid,hi] using hS
    have hc : adjacentPairPortColour (pairEnds i j)=adjacentPairPortColour (pairEnds i k) := by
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
      rw [real_of_complex_nonneg _ (H.1 j)]
      simp [Complex.star_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [pairEnds,adjacentPairPortColour,hdiag,H.2,h01]

lemma pair_lift_colour_parity (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : PairLoadValid i S) (j k : Fin 4) :
    star (pairTerminalLift i S k j)=
      if adjacentPairPortColour j=adjacentPairPortColour k
        then pairTerminalLift i S j k else -pairTerminalLift i S j k := by
  have hne : pairEnds i 0 ≠ pairEnds i 1 :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (pairEnds_injective i h)
  by_cases hj0 : j=pairEnds i 0
  · have hj1 : j≠pairEnds i 1 := fun h=>hne (hj0.symm.trans h)
    by_cases hk0 : k=pairEnds i 0
    · have hk1 : k≠pairEnds i 1 := fun h=>hne (hk0.symm.trans h)
      simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
        pair_load_colour_parity i S hS 0 0
    · by_cases hk1 : k=pairEnds i 1
      · simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
          pair_load_colour_parity i S hS 0 1
      · simp [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
  · by_cases hj1 : j=pairEnds i 1
    · by_cases hk0 : k=pairEnds i 0
      · have hk1 : k≠pairEnds i 1 := fun h=>hne (hk0.symm.trans h)
        simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
          pair_load_colour_parity i S hS 1 0
      · by_cases hk1 : k=pairEnds i 1
        · simpa [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne] using
            pair_load_colour_parity i S hS 1 1
        · simp [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · by_cases hk0 : k=pairEnds i 0 <;> by_cases hk1 : k=pairEnds i 1 <;>
        simp [pairTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]

lemma pair_center_colour_parity (t : ℝ) (j k : Fin 4) :
    star (centralContribution t k j)=
      if adjacentPairPortColour j=adjacentPairPortColour k
        then centralContribution t j k else -centralContribution t j k := by
  fin_cases j <;> fin_cases k <;>
    simp [centralContribution,pairPortCenterIndex,adjacentPairPortColour,Complex.star_def,Complex.conj_I] <;> ring

/-- All four successive physical sector substitutions preserve the
actual central bipartite colour signature. -/
theorem adjacent_pair_core_colour_parity (t : ℝ)
    (S : Fin 4→Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,PairLoadValid i (S i))
    (j k : Fin 4) :
    let O := pairTerminalSum S+centralContribution t
    star (O k j)=if adjacentPairPortColour j=adjacentPairPortColour k then O j k else -O j k := by
  dsimp only
  have h1 : star ((1:Matrix (Fin 4) (Fin 4) ℂ) k j)=
      if adjacentPairPortColour j=adjacentPairPortColour k
        then (1:Matrix (Fin 4) (Fin 4) ℂ) j k else -(1:Matrix (Fin 4) (Fin 4) ℂ) j k := by
    fin_cases j <;> fin_cases k <;> simp [Matrix.one_apply,adjacentPairPortColour]
  have hL (i : Fin 4) := pair_lift_colour_parity i (S i) (hS i) j k
  have hc := pair_center_colour_parity t j k
  simp only [pairTerminalSum,Matrix.add_apply,Matrix.sum_apply,star_add,star_sum,h1,hc,hL]
  split_ifs
  · rfl
  · rw [Finset.sum_neg_distrib]
    ring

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

/- Exact source component BenzenoidAdjacentPairOutsideFactorV1 5b462d997103608df4acd2afecc96fd4b99c9e94 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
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

theorem pair_outside_det_factor (O : Matrix (Fin 4) (Fin 4) ℂ)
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

/-- The actual complementary two-terminal block has positive real
determinant, even after arbitrary intermediate sector substitutions. -/
theorem pair_outsideD_det_positive (O : Matrix (Fin 4) (Fin 4) ℂ)
    (i : Fin 4) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if adjacentPairPortColour j=adjacentPairPortColour k
      then O j k else -O j k) : 0<(pairOutsideD O i).det := by
  let e := pairEnds (complementaryPair i)
  let D := O.submatrix e e
  have H := ((Matrix.PosDef.one : (1:Matrix (Fin 4) (Fin 4) ℂ).PosDef).add_posSemidef
    Matrix.PosSemidef.one).add_posSemidef hacc
  rw [add_comm (1+1) _,sub_add_cancel] at H
  have H' := H.submatrix (e:=e) (pairEnds_injective _)
  have he : (O+Oᴴ).submatrix e e=D+Dᴴ := by ext j k;rfl
  rw [he] at H'
  exact accretive_colour_det_positive D (adjacentPairPortColour ∘ e) H'
    (fun j k=>hcol (e j) (e k))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidAdjacentPairOutsideValidityV1 b50b87b4a27324f77ae32e60cde878d6976e5836 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Eliminate the two other ports with their true identity diagonal
retained. The resulting two-port outside increment has positive
Hermitian part and the actual retained colour signature. In
particular, it is PSD on same-colour ports, or has nonnegative
diagonal and skew cross entry on opposite-colour ports. -/
theorem pair_outside_load_valid (O : Matrix (Fin 4) (Fin 4) ℂ)
    (i : Fin 4) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if adjacentPairPortColour j=adjacentPairPortColour k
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
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt (pair_outsideD_det_positive O i hacc hcol))
  let T := pairOutsideLoad O i
  have hT : (T+Tᴴ).PosSemidef :=
    accretive_schur_hermitianPart (A-1) B C D hD hN
  let cm := adjacentPairPortColour ∘ pairEnds i
  let cn := adjacentPairPortColour ∘ pairEnds (complementaryPair i)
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
    schur_colour_signature (A-1) B C D cm cn hD
      (colour_signature_adjoint_rect cm cm _ _ ha)
      (colour_signature_adjoint_rect cn cm C B hb)
      (colour_signature_adjoint_rect cm cn B C hc)
      (colour_signature_adjoint_rect cn cn D D hd)
  have hpar (j k : Fin 2) : star (T k j)=if cm j=cm k then T j k else -T j k := by
    change Tᴴ j k=_
    rw [hform,colour_signature_rect]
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
    have hh : cm 0≠cm 1 := by fin_cases i <;> simp_all [cm,adjacentPairPortColour,pairEnds]
    exact ⟨hdiag,(hpar 0 1).trans (if_neg hh)⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

/- Exact source component BenzenoidAdjacentPairOppositeSimilarityV1 22e8c3ce7d34a32eb44cf5595b48879948c4d86d -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedOppositePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]

/-- Rotate only the two actual boundary coordinates, with the
opposite-colour zero-phase direction arising from its real central
three-edge chain. Rotating the replacement sector back keeps all its
scalar data and its cross parity. -/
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

/- Exact source component BenzenoidAdjacentPairReplaceOneV1 d6d1a72d21a6960cdd3334b3702b595e2e1a9bd6 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidSeparated Matrix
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
    obtain ⟨Q,h1,h2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT'.isHermitian
    refine ⟨Qᴴ*S*Q,?_,hdata _ _,?_⟩
    · simpa [PairLoadValid,hi] using hS'.conjTranspose_mul_mul_same Q
    · simpa [alignedPairOutside,hi] using hdet S
  · have hT' : (∀ j,0 ≤ T j j) ∧ star (T 1 0)= -T 0 1 := by simpa [PairLoadValid,hi] using hT
    have hS' : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by simpa [PairLoadValid,hi] using hS
    obtain ⟨Q,h1,h2,hTQ,hdata,hvalid,hdet⟩ := align_opposite_port_similarity T hT'.2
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

/-- Replace a genuine sector, allowing its zero-flux replacement
to be rotated by only the actual two-port exterior alignment. The
other three sectors remain literally the same. -/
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
  have hdO : 0<(pairOutsideD O i).det := pair_outsideD_det_positive O i hK hcol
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
    rw [hsplit,pair_outside_det_factor O i hD]
    change (z*(1+S i+T).det).re=_
    simp [Complex.mul_re,hzi]
  have hf' : (pairLoadCore t Ss).det.re=z.re*(1+S' i+alignedPairOutside i T).det.re := by
    rw [hsplit',pair_outside_det_factor O i hD]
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

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidAdjacentPairReplaceAllV1 d8e40bc24bfb181503a63915f6b5c296969b2604 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- All four actual sectors can be replaced successively using only
domination against an arbitrary admissible outside Schur load. Then
the already-proved true adjacent-pair alignment theorem aligns the
four remaining sector phases simultaneously. No directed-minor
comparison or catacondensed internal geometry is assumed. -/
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
    rw [hed,pair_core_representation t R _ _ _ _ φ ψ η ξ hφ hψ hη hξ,
      pair_core_representation t S' _ _ _ _ 0 0 0 0 hs0 hs1 hs2 hs3,Fin.prod_univ_four]
    have H := adjacentScore_align (t^2) (centerA (t^2)) (t*centerA (t^2))
      (dataOf (d' 0) (S' 0)) (dataOf (d' 1) (S' 1))
      (dataOf (d' 2) (S' 2)) (dataOf (d' 3) (S' 3)) φ ψ η ξ
      (pow_pos ht 2) rfl (by unfold centerA;positivity)
      (pair_center_scalar_rel t) hv0 hv1 hv2 hv3
    rw [←alignedScore_eq] at H
    exact H
  exact hscore.trans hlast

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Join the four actual sectors of a locally edge-isolated adjacent
pair. The sectors themselves can have arbitrary numbers of other full
centers, even other adjacent pairs. Their strong physical weighted
comparisons suffice, with no catacondensed or directed-minor assumption. -/
theorem good_loaded_selected_pair_join {H : Finset Cell}
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o))
    (p : RootedSectorPartitionAny (pairRoot a b o) H)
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
      obtain ⟨j,hj⟩ := pairPort_is_core_terminal a b o k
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
    weightedShift_det_positive (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←loadedShift_pairGauge_det H θ W r (pairTreePotential a b o θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖ ≤ ‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    rootAny_loaded_pair_full_det_factorization p ψ hψ hgC hgP W hW r hr hc hm t,
    rootAny_loaded_pair_full_det_factorization p θ₀ hθ₀ (by simp [θ₀]) (by simp [θ₀]) W' hW' r' hr' hc' hm' t]
  let S (i : Fin 4) := rootAny_loadedPairS p i ψ W r t
  let S' (i : Fin 4) := rootAny_loadedPairS p i θ₀ W' r' t
  let e (i : Fin 4) := (rootAny_loadedPairD p i ψ W r t).det.re
  let e' (i : Fin 4) := (rootAny_loadedPairD p i θ₀ W' r' t).det.re
  have he (i : Fin 4) : 0<e i :=
    (RCLike.pos_iff.mp (rootAny_loadedPairD_pos p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 4) : 0<e' i :=
    (RCLike.pos_iff.mp (rootAny_loadedPairD_pos p i θ₀ hθ₀ W' hW' r' hr' t)).1
  obtain ⟨hs0,hv0⟩ := rootAny_loadedPairSame_valid p 0 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hs1,hv1⟩ := rootAny_loadedPairSame_valid p 1 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hs2,hskew2,hv2⟩ := rootAny_loadedPairCross_valid p 2 (Or.inl rfl) ψ hψ W hW r hr t
  obtain ⟨hs3,hskew3,hv3⟩ := rootAny_loadedPairCross_valid p 3 (Or.inr rfl) ψ hψ W hW r hr t
  obtain ⟨hs0',hv0'⟩ := rootAny_loadedPairSame_valid p 0 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs1',hv1'⟩ := rootAny_loadedPairSame_valid p 1 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs2',hskew2',hv2'⟩ := rootAny_loadedPairCross_valid p 2 (Or.inl rfl) θ₀ hθ₀ W' hW' r' hr' t
  obtain ⟨hs3',hskew3',hv3'⟩ := rootAny_loadedPairCross_valid p 3 (Or.inr rfl) θ₀ hθ₀ W' hW' r' hr' t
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
      e' i*(1+S' i+T).det.re ≤ e' i*(1+S' i+Astra2.BenzenoidSeparated.alignedSamePort T).det.re :=
    selected_pair_same_load_compare p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
      (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl) (protected_restrict (hsub i) W' r' hp')
      (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
  have hcrossself (i : Fin 4) (hi : i=2∨i=3) (T : Matrix (Fin 2) (Fin 2) ℂ)
      (hTd : ∀ j,0 ≤ T j j) (hTk : star (T 1 0)= -T 0 1) :
      e' i*(1+S' i+T).det.re ≤ e' i*(1+S' i+alignedOppositePort T).det.re :=
    selected_pair_cross_load_compare p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
      (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl) (protected_restrict (hsub i) W' r' hp')
      (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hTd hTk
  have h0' := same_shape_of_self_load_compare (e' 0) (he' 0) (S' 0) hs0' (hsameself 0 (Or.inl rfl))
  have h1' := same_shape_of_self_load_compare (e' 1) (he' 1) (S' 1) hs1' (hsameself 1 (Or.inr rfl))
  have h2' := cross_shape_of_self_load_compare (e' 2) (he' 2) (S' 2) hs2' hskew2'
    (hcrossself 2 (Or.inl rfl) (S' 2) hs2' hskew2')
  have h3' := cross_shape_of_self_load_compare (e' 3) (he' 3) (S' 3) hs3' hskew3'
    (hcrossself 3 (Or.inr rfl) (S' 3) hs3' hskew3')
  have hmid (i : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : PairLoadValid i T) :
      e i*(1+S i+T).det.re ≤ e' i*(1+S' i+alignedPairOutside i T).det.re := by
    by_cases hi : i=0∨i=1
    · have hT' : T.PosSemidef := by simpa [PairLoadValid,hi] using hT
      simpa only [alignedPairOutside,if_pos hi] using
        selected_pair_same_load_compare p i hi (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
    · have hsmall : ∀ j : Fin 4, ¬(j=0∨j=1) → j=2∨j=3 := by decide +kernel
      have hj : i=2∨i=3 := hsmall i hi
      have hT' : (∀ j,0 ≤ T j j)∧star (T 1 0)= -T 0 1 := by simpa [PairLoadValid,hi] using hT
      simpa only [alignedPairOutside,if_neg hi,alignedOppositePort] using
        selected_pair_cross_load_compare p i hj (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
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
    exact real_of_complex_nonneg _ (rootAny_loadedPairD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,mul_zero,add_zero]
  change (∏ i,e i)*(1+t^2)*(pairLoadCore t S).det.re ≤
    (∏ i,e' i)*(1+t^2)*(pairLoadCore t S').det.re
  calc
    _=(1+t^2)*pairLoadScore t e S := by unfold pairLoadScore;ring
    _ ≤ (1+t^2)*pairLoadScore t e' S' := mul_le_mul_of_nonneg_left H (by positivity)
    _=_ := by unfold pairLoadScore;ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- Deleting the diagonal of an arbitrary graph triangle preserves
connectivity; if every cycle through one remaining side contains
that diagonal, the remaining sides are actual bridges. No global
tree/acyclicity assumption. -/
theorem triangle_diagonal_deleted_bridges {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (r : Fin 3 → V) (hr : Function.Injective r)
    (h01 : G.Adj (r 0) (r 1)) (h02 : G.Adj (r 0) (r 2)) (h12 : G.Adj (r 1) (r 2))
    (hcyc : ∀ {u : V} (c : G.Walk u u), c.IsCycle →
      (c.toSubgraph.Adj (r 0) (r 2) → c.toSubgraph.Adj (r 0) (r 1)) ∧
      (c.toSubgraph.Adj (r 1) (r 2) → c.toSubgraph.Adj (r 0) (r 1))) :
    let T := G.deleteEdges {s(r 0,r 1)}
    T.Connected ∧ T.Adj (r 0) (r 2) ∧ T.Adj (r 1) (r 2) ∧
      T.IsBridge s(r 0,r 2) ∧ T.IsBridge s(r 1,r 2) := by
  classical
  dsimp only
  let T := G.deleteEdges {s(r 0,r 1)}
  have hne02 : s(r 0,r 2)≠s(r 0,r 1) := by
    intro e
    rw [Sym2.eq_iff] at e
    rcases e with ⟨_,e⟩|⟨e,_⟩
    · exact (hr.ne (by decide : (2:Fin 3)≠1)) e
    · exact (hr.ne (by decide : (0:Fin 3)≠1)) e
  have hne12 : s(r 1,r 2)≠s(r 0,r 1) := by
    intro e
    rw [Sym2.eq_iff] at e
    rcases e with ⟨e,_⟩|⟨_,e⟩
    · exact (hr.ne (by decide : (1:Fin 3)≠0)) e
    · exact (hr.ne (by decide : (2:Fin 3)≠0)) e
  have hT02 : T.Adj (r 0) (r 2) := SimpleGraph.deleteEdges_adj.mpr ⟨h02,by simpa using hne02⟩
  have hT12 : T.Adj (r 1) (r 2) := SimpleGraph.deleteEdges_adj.mpr ⟨h12,by simpa using hne12⟩
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈({s(r 0,r 1)} : Set (Sym2 V))
    · have he := Set.mem_singleton_iff.mp hc
      have hh := hT02.reachable.trans hT12.reachable.symm
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · exact hh.symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  have hconn : T.Connected := by
    haveI := hG.nonempty
    refine ⟨fun x y=>?_⟩
    obtain ⟨p⟩ := hG x y
    exact lift p
  have hle : T≤G := G.deleteEdges_le _
  have impossible {u : V} (c : T.Walk u u) (hc : c.IsCycle)
      (ha : c.toSubgraph.Adj (r 0) (r 2) ∨ c.toSubgraph.Adj (r 1) (r 2)) : False := by
    let p := c.mapLe hle
    have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_mapLe hle).mpr hc
    have hd : p.toSubgraph.Adj (r 0) (r 1) := by
      rcases ha with ha|ha
      · exact (hcyc p hp).1 ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr ha)
      · exact (hcyc p hp).2 ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr ha)
    have hTadj : T.Adj (r 0) (r 1) := c.toSubgraph.adj_sub ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp hd)
    exact (SimpleGraph.deleteEdges_adj.mp hTadj).2 (by simp)
  have hb02 : T.IsBridge s(r 0,r 2) := by
    apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr hT02)).mpr
    intro u c hc he
    exact impossible c hc (Or.inl (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he))
  have hb12 : T.IsBridge s(r 1,r 2) := by
    apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr hT12)).mpr
    intro u c hc he
    exact impossible c hc (Or.inr (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he))
  exact ⟨hconn,hT02,hT12,hb02,hb12⟩

/-- The three roots belong to distinct components after removing their two actual bridges, even if the remaining graph elsewhere has cycles. -/
theorem threeRootCut_separated_of_bridges {V : Type*} (T : SimpleGraph V)
    (r : Fin 3 → V) (hr : Function.Injective r)
    (h12 : T.Adj (r 1) (r 2))
    (hb02 : T.IsBridge s(r 0,r 2)) (hb12 : T.IsBridge s(r 1,r 2)) :
    ∀ i j : Fin 3,i≠j→¬(T.deleteEdges (threeRootCut r)).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges (threeRootCut r)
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

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- The three original physical occupied cells at the selected center. -/
def selectedCoreRoot (H : Finset Cell) (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H) (i : Fin 3) : ↑(H : Set Cell) :=
  ⟨coreCells a b s i,htri (by
    rw [←coreCells_image]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩

/-- Deleting only the one diagonal of a selected edge-isolated full
triangle preserves the original region's connectivity. Its other two
sides are now genuine graph bridges even when the other original
cores have shared edges and many cycles. -/
theorem selected_core_diagonal_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (hiso : selectedEdgeDisjoint H (a,b,s)) :
    let r := selectedCoreRoot H a b s htri
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges {s(r 0,r 1)}
    T.Connected ∧ T.Adj (r 0) (r 2) ∧ T.Adj (r 1) (r 2) ∧
      T.IsBridge s(r 0,r 2) ∧ T.IsBridge s(r 1,r 2) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedCoreRoot H a b s htri
  have hr : Function.Injective r := fun _ _ e=>coreCells_injective a b s (congrArg Subtype.val e)
  have h01 : G.Adj (r 0) (r 1) := coreCells_adj a b s 0 1 (by decide)
  have h02 : G.Adj (r 0) (r 2) := coreCells_adj a b s 0 2 (by decide)
  have h12 : G.Adj (r 1) (r 2) := coreCells_adj a b s 1 2 (by decide)
  apply triangle_diagonal_deleted_bridges G hB.2.1 r hr h01 h02 h12
  intro u c hc
  let φ : G →g cellGraph := ⟨Subtype.val, fun {_ _} h=>h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w∈(c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have he := selected_core_cycle_side_flags H hB a b s htri hiso p hp hsup
  have hmap (i j : Fin 3) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (coreCells a b s i) (coreCells a b s j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  constructor
  · intro h
    have H := (flag_nonzero p _ _).mpr ((hmap 0 2).mp h)
    have hd : flag p (coreCells a b s 0) (coreCells a b s 1)≠0 := by
      rwa [he.1]
    exact (hmap 0 1).mpr ((flag_nonzero p _ _).mp hd)
  · intro h
    have H := (flag_nonzero p _ _).mpr ((hmap 1 2).mp h)
    have hd : flag p (coreCells a b s 0) (coreCells a b s 1)≠0 := by
      rwa [he.2]
    exact (hmap 0 1).mpr ((flag_nonzero p _ _).mp hd)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Cut only the three actual dual sides of ONE selected edge-isolated
full triangle. Each of the resulting three connected cell sectors
is a genuine strictly smaller hole-free benzenoid; their only cross
edges are the original three sides. Other full triangles are allowed
to share arbitrarily many physical edges. -/
theorem selected_core_actual_sector_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (hiso : selectedEdgeDisjoint H (a,b,s)) :
    ∃ p : SharedCase.SectorPartition (coreCells a b s) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  have hcm (i : Fin 3) : coreCells a b s i∈cellsOf (a,b,s) := by
    rw [←coreCells_image]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let r := selectedCoreRoot H a b s htri
  have hr : Function.Injective r := fun _ _ e=>coreCells_injective a b s (congrArg Subtype.val e)
  let T := G.deleteEdges {s(r 0,r 1)}
  have hdata := selected_core_diagonal_deleted_bridges H hB a b s htri hiso
  change T.Connected ∧ T.Adj (r 0) (r 2) ∧ T.Adj (r 1) (r 2) ∧
    T.IsBridge s(r 0,r 2) ∧ T.IsBridge s(r 1,r 2) at hdata
  obtain ⟨hconnT,h02,h12,hb02,hb12⟩ := hdata
  let F := T.deleteEdges (threeRootCut r)
  have hsep := threeRootCut_separated_of_bridges T r hr h12 hb02 hb12
  have hcover := threeRootCut_cover T hconnT r
  let part : Fin 3 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 3) : coreCells a b s i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 3) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hcutChosen {x y : ↑(H:Set Cell)} (hc : s(x,y)∈threeRootCut r) :
      x.val∈cellsOf (a,b,s) ∧ y.val∈cellsOf (a,b,s) := by
    have he : s(x,y)=s(r 0,r 2)∨s(x,y)=s(r 1,r 2) := by simpa [threeRootCut] using hc
    rcases he with he|he <;> rw [Sym2.eq_iff] at he <;>
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hcm 0,hcm 2⟩
    · exact ⟨hcm 2,hcm 0⟩
    · exact ⟨hcm 1,hcm 2⟩
    · exact ⟨hcm 2,hcm 1⟩
  have hcross (i j : Fin 3) (hne : i≠j) (u : Cell) (hu : u∈part i)
      (v : Cell) (hv : v∈part j) (had : cellGraph.Adj u v) :
      u=coreCells a b s i ∧ v=coreCells a b s j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv
    let x : ↑(H:Set Cell) := ⟨u,huH⟩
    let y : ↑(H:Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hboth : u∈cellsOf (a,b,s) ∧ v∈cellsOf (a,b,s) := by
      by_cases hc : s(x,y)∈({s(r 0,r 1)} : Set (Sym2 ↑(H : Set Cell)))
      · have he := Set.mem_singleton_iff.mp hc
        rw [Sym2.eq_iff] at he
        rcases he with ⟨ex,ey⟩|⟨ex,ey⟩
        · have ex' : u=coreCells a b s 0 := congrArg Subtype.val ex
          have ey' : v=coreCells a b s 1 := congrArg Subtype.val ey
          exact ⟨by rw [ex']; exact hcm 0,by rw [ey']; exact hcm 1⟩
        · have ex' : u=coreCells a b s 1 := congrArg Subtype.val ex
          have ey' : v=coreCells a b s 0 := congrArg Subtype.val ey
          exact ⟨by rw [ex']; exact hcm 1,by rw [ey']; exact hcm 0⟩
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈threeRootCut r
        · exact hcutChosen hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    have hroot_unique (k : Fin 3) (c : Cell) (hc : c∈part k) (hc' : c∈cellsOf (a,b,s)) :
        c=coreCells a b s k := by
      rw [←coreCells_image] at hc'
      obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hc'
      have hlk : l=k := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl.symm ▸ hc)
      rw [←hl,hlk]
    exact ⟨hroot_unique i u hu hboth.1,hroot_unique j v hv hboth.2⟩
  let p : SharedCase.SectorPartition (coreCells a b s) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F≤G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 3) : (cellGraph.induce (part i : Set Cell)).Connected :=
    componentCells_connected hle (r i)
  have hout (i : Fin 3) := selected_core_root_outside_neighbor H a b s htri hiso i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨rooted_partition_hole_free H hB part (coreCells a b s) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : coreCells a b s j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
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

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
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

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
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

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Load the selected sector's original degree-two center spokes and
port mass, retaining every existing internal positive load and physical
edge weight. The selected original core was protected beforehand. -/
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
  have hθ' := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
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
    centerSpoke_weight_away c u v α β t x y hx hy
  have hP (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      phaseZ (centerSpokePhase (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) φ θ) x y=phaseZ θ x y := by
    unfold phaseZ
    rw [centerSpoke_phase_away c u v φ θ x y hx hy]
  rw [loadedShift_as_weighted]
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y
  · have H := congrFun (congrFun (loadedShift_as_weighted (p.part i) θ W R
        (Subtype.val : sectorInterior p i → Vertex) t) x) y
    by_cases h : x=y <;> simpa [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,
      loadedSectorD,c,u,v,portLoadR,hU,hV,hC,hC',hW,hP,h] using H.symm
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center,hwT,hwTr]
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hnoRev]
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center,hwT,hwTr]
  · have hno' : ∀ j k : Fin 2,¬IsEdge (p.part i)
          (terminal a b s (sectorEnds i j)) (terminal a b s (sectorEnds i k)) := by
      intro j k h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    fin_cases x <;> fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,portLoadR,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,spokePortD,Matrix.diagonal_apply,u,v,huV,huV.symm,hno',hsqrt,hwU,hwUr,hwV,hwVr,hrU,hrV]
  · have hrevU := physical_edge_symm heU
    have hrevV := physical_edge_symm heV
    fin_cases x <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,spokeCol,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,hrevU,hrevV,hwCr,hwC]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hno]
  · fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,spokeRow,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,heU,heV,hwCr,hwC]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_center,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,portLoadR,c,u,v,hcU,hcV,Matrix.one_apply,hrC]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- The actual bicyclic graph with a figure-eight core has an outside
leaf whenever it has any vertex outside the core. The graph's degree
sum leaves exactly two excess degrees, both at the common core vertex. -/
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

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- The actual two opposite triple vertices give a genuine outside
dual leaf unless the benzenoid is its five-cell figure-eight core. -/
theorem shared_figure_eight_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (k : Fin 3)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k)
    (hproper : ∃ c∈H,c∉Finset.univ.image (sharedCore a b k)) :
    ∃ c : ↑(H : Set Cell),c.val∉Finset.univ.image (sharedCore a b k) ∧
      (cellGraph.induce (H : Set Cell)).degree c=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let C := Finset.univ.image (sharedCore a b k)
  have hcsub : C⊆H := by change Finset.univ.image (sharedCore a b k)⊆H;rw [sharedCore_image];exact Finset.union_subset hu hv
  let r : Fin 5 → ↑(H : Set Cell) := fun i=>⟨sharedCore a b k i,hcsub (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  have hr : Function.Injective r := fun i j h=>
    sharedCore_injective a b k (congrArg Subtype.val h)
  have hcore (i j : Fin 5) : G.Adj (r i) (r j) ↔ figureEightAdj i j := sharedCore_adj a b k i j
  have hcy (u : ↑(H : Set Cell)) (p : G.Walk u u) (hp : p.IsCycle)
      (x y : ↑(H : Set Cell)) (had : p.toSubgraph.Adj x y) :
      (∃ i : Fin 5,x=r i) ∧ (∃ j : Fin 5,y=r j) := by
    obtain ⟨w,hw,hx,hy⟩ := dual_cycle_edge_has_full_triangle H hB p hp x y had
    have Hsub : cellsOf w⊆C := by
      change cellsOf w⊆Finset.univ.image (sharedCore a b k)
      rw [sharedCore_image]
      rcases huniq w hw with h|h
      · rw [h]; exact Finset.subset_union_left
      · rw [h]; exact Finset.subset_union_right
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Hsub hx)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Hsub hy)
    exact ⟨⟨i,Subtype.ext hi.symm⟩,⟨j,Subtype.ext hj.symm⟩⟩
  have tree := figure_eight_delete_two_tree G hB.2.1 r hr hcore hcy
  let G1 := G.deleteEdges {s(r 1,r 2)}
  let G2 := G1.deleteEdges {s(r 3,r 4)}
  have h12 : G.Adj (r 1) (r 2) := (hcore 1 2).mpr (by simp [figureEightAdj])
  have h34 : G1.Adj (r 3) (r 4) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(hcore 3 4).mpr (by simp [figureEightAdj]),?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have hcd := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  change G2.edgeSet.ncard+1=Nat.card ↑(H : Set Cell) at hcd
  have hcd1 := Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr h12)
  have hcd2 := Set.ncard_sdiff_singleton_add_one (G1.mem_edgeSet.mpr h34)
  rw [←SimpleGraph.edgeSet_deleteEdges] at hcd1 hcd2
  change G1.edgeSet.ncard+1=G.edgeSet.ncard at hcd1
  change G2.edgeSet.ncard+1=G1.edgeSet.ncard at hcd2
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell)+1 := by
    rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    omega
  have him (v : ↑(H : Set Cell)) : v∈Finset.univ.image r ↔ v.val∈C := by
    simp [C,r,Subtype.ext_iff]
  obtain ⟨w,hw,hout⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  obtain ⟨c,hc,hdeg⟩ := figure_eight_outside_leaf G hB.2.1 hgcard r hr hcore
    ⟨w',fun h=>hout ((him w').mp h)⟩
  exact ⟨c,fun h=>hc ((him c).mpr h),hdeg⟩

/-- Every original physical two-opposite-core set is a five-cell
figure-eight followed by genuine single-edge leaf grafts. -/
theorem shared_figure_eight_graft_order (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (k : Fin 3)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k) :
    GraftedCells (Finset.univ.image (sharedCore a b k)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    let C := Finset.univ.image (sharedCore a b k)
    have hC : C⊆H := by change Finset.univ.image (sharedCore a b k)⊆H;rw [sharedCore_image];exact Finset.union_subset hu hv
    by_cases h : H=C
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H,w∉C := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn hC)
      obtain ⟨u,hn,hdeg⟩ := shared_figure_eight_physical_leaf H hB a b k hu hv huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have hCs : C⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e=>hn (e ▸ hw),hC hw⟩
      have hsubL : cellsOf (sharedLeft a b k)⊆C := by
        change cellsOf (sharedLeft a b k)⊆Finset.univ.image (sharedCore a b k)
        rw [sharedCore_image]
        exact Finset.subset_union_left
      have hsubR : cellsOf (sharedRight a b k)⊆C := by
        change cellsOf (sharedRight a b k)⊆Finset.univ.image (sharedCore a b k)
        rw [sharedCore_image]
        exact Finset.subset_union_right
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) :
          w=sharedLeft a b k∨w=sharedRight a b k :=
        huniq w (fun x hx=>Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS (hsubL.trans hCs) (hsubR.trans hCs) huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv',hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e=>hv'.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell,d∈S∧cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv'⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H : Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H : Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def Peelable (A : Finset Cell) (r : Cell) : Prop :=
  ∀ E : Finset Cell,Disjoint A E →
    (∀ c∈A,c≠r→∀ e∈E,¬cellGraph.Adj c e) →
    IsBenzenoid (A∪E) → IsBenzenoid (insert r E)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_cluster (K A E : Finset Cell)
    (hg : GraftedCells K A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c∉K → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (K∪E) := by
  classical
  induction hg with
  | base => exact hB
  | add S c hg hc hneighbor ih =>
    have hcr : c∉K := fun h=>hc (grafted_core_subset hg h)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c∉K → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


/-- An entire physical branch in the three-sector decomposition is a
    connected hole-free benzenoid in its own right. -/
theorem one_sector_benzenoid_peelable (A B C : Finset Cell) (r s t : Cell)
    (hr : r∈A) (hs : s∈B) (ht : t∈C)
    (gB : Peelable B s) (gC : Peelable C t)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cAB : ∀ u∈A, ∀ v∈B, cellGraph.Adj u v → u=r ∧ v=s)
    (cAC : ∀ u∈A, ∀ v∈C, cellGraph.Adj u v → u=r ∧ v=t)
    (cBC : ∀ u∈B, ∀ v∈C, cellGraph.Adj u v → u=s ∧ v=t)
    (hrs : cellGraph.Adj r s) (hst : cellGraph.Adj s t) (htr : cellGraph.Adj t r)
    (hH : IsBenzenoid (A∪B∪C)) :
    IsBenzenoid A := by
  classical
  have hsA : s∉A := fun h => Finset.disjoint_left.mp dAB h hs
  have htA : t∉A := fun h => Finset.disjoint_left.mp dAC h ht
  have hst' : s≠t := hst.ne
  have bdisj : Disjoint B (A∪C) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.disjoint_left.mp dAB h hw
    · exact Finset.disjoint_left.mp dBC hw h
  have bx : ∀ u∈B, u≠s → ∀ e∈A∪C, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_union.mp he with h|h
    · exact hne (cAB e h u hu ha.symm).2
    · exact hne (cBC u hu e h ha).1
  have hH₁ : IsBenzenoid (B∪(A∪C)) := by
    simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hH
  have cutB := gB (A∪C) bdisj bx hH₁
  have cdisj : Disjoint C (insert s A) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.disjoint_left.mp dBC hs hw
    · exact Finset.disjoint_left.mp dAC h hw
  have cx : ∀ u∈C, u≠t → ∀ e∈insert s A, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_insert.mp he with heq|h
    · rw [heq] at ha
      exact hne (cBC s hs u hu ha.symm).2
    · exact hne (cAC e h u hu ha.symm).2
  have hH₂ : IsBenzenoid (C∪insert s A) := by
    simpa [Finset.union_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cutB
  have cutC := gC (insert s A) cdisj cx hH₂
  let T := insert t (insert s A)
  let u : ↑(T:Set Cell) := ⟨t,by simp [T]⟩
  let v : ↑(T:Set Cell) := ⟨r,by simp [T,hr]⟩
  let w : ↑(T:Set Cell) := ⟨s,by simp [T]⟩
  have honly : ∀ j, (cellGraph.induce (T:Set Cell)).Adj u j → j=v ∨ j=w := by
    intro j hj
    have hAdj : cellGraph.Adj t j.val := hj
    have hjm : j.val=t ∨ j.val=s ∨ j.val∈A := by simpa [T] using j.property
    rcases hjm with h|h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Or.inr (Subtype.ext h)
    · have he := (cAC j.val h t ht hAdj.symm).1
      exact Or.inl (Subtype.ext he)
  have cutTip := benzenoid_erase_triangle_tip T cutC u v w htr hrs hst honly
  have heq : T.erase u.val=insert s A := by
    ext d
    change d∈(insert t (insert s A)).erase t ↔ d∈insert s A
    by_cases h : d=t
    · subst d; simp [htA,hst'.symm]
    · simp [h]
  rw [heq] at cutTip
  let U := insert s A
  let u' : ↑(U:Set Cell) := ⟨s,by simp [U]⟩
  let v' : ↑(U:Set Cell) := ⟨r,by simp [U,hr]⟩
  have hdegree : (cellGraph.induce (U:Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrs.symm,?_⟩
    intro j hj
    have hAdj : cellGraph.Adj s j.val := hj
    have hjm : j.val=s ∨ j.val∈A := by simpa [U] using j.property
    rcases hjm with h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Subtype.ext (cAB j.val h s hs hAdj.symm).1
  have cutLast := benzenoid_erase_dual_leaf U cutTip u' hdegree
  have heq' : U.erase u'.val=A := by
    ext d
    change d∈(insert s A).erase s ↔ d∈A
    by_cases h : d=s
    · subst d; simp [hsA]
    · simp [h]
  rwa [heq'] at cutLast

/-- The three rooted physical sectors are each benzenoid. -/
theorem cluster_sectors_benzenoid (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell) (H : Finset Cell)
    (p : ClusterPartition base core H) (hB : IsBenzenoid H)
    (hpeel : ∀ i,Peelable (p.part i) (core i))
    (ht : ∀ i j, i≠j → cellGraph.Adj (core i) (core j)) :
    ∀ i, IsBenzenoid (p.part i) := by
  classical
  have hroot (i : Fin 3) : core i∈p.part i :=
    p.root_mem i
  have hU : p.part 0∪p.part 1∪p.part 2=H := by
    ext c
    simp only [Finset.mem_union,p.cover]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  intro i
  fin_cases i
  · exact one_sector_benzenoid_peelable _ _ _ _ _ _ (hroot 0) (hroot 1) (hroot 2)
      (hpeel 1) (hpeel 2) (p.disj 0 1 (by decide)) (p.disj 0 2 (by decide))
      (p.disj 1 2 (by decide)) (p.cross 0 1 (by decide)) (p.cross 0 2 (by decide))
      (p.cross 1 2 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide)) (ht 2 0 (by decide)) (by change IsBenzenoid (p.part 0∪p.part 1∪p.part 2); rw [hU]; exact hB)
  · apply one_sector_benzenoid_peelable (p.part 1) (p.part 2) (p.part 0) (core 1) (core 2) (core 0)
      (hroot 1) (hroot 2) (hroot 0) (hpeel 2) (hpeel 0)
      (p.disj 1 2 (by decide)) (p.disj 1 0 (by decide)) (p.disj 2 0 (by decide))
      (p.cross 1 2 (by decide)) (p.cross 1 0 (by decide)) (p.cross 2 0 (by decide))
      (ht 1 2 (by decide)) (ht 2 0 (by decide)) (ht 0 1 (by decide))
    rw [show p.part 1∪p.part 2∪p.part 0=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB
  · apply one_sector_benzenoid_peelable (p.part 2) (p.part 0) (p.part 1) (core 2) (core 0) (core 1)
      (hroot 2) (hroot 0) (hroot 1) (hpeel 0) (hpeel 1)
      (p.disj 2 0 (by decide)) (p.disj 2 1 (by decide)) (p.disj 0 1 (by decide))
      (p.cross 2 0 (by decide)) (p.cross 2 1 (by decide)) (p.cross 0 1 (by decide))
      (ht 2 0 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide))
    rw [show p.part 2∪p.part 0∪p.part 1=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- A physical branch with a whole triangular cluster attached through
one distinguished root is peelable in the same sense as a singleton
graft branch. This is a genuine erasure of the other two triangle tips. -/
theorem peelable_triangle_cluster (r x y : Cell) (A : Finset Cell)
    (hrx : cellGraph.Adj r x) (hry : cellGraph.Adj r y) (hxy : cellGraph.Adj x y)
    (hg : GraftedCells {r,x,y} A) : Peelable A r := by
  classical
  intro E hdisj hcross hB
  have hsub : ({r,x,y}:Finset Cell)⊆A := grafted_core_subset hg
  have hr : r∈A := hsub (by simp)
  have hx : x∈A := hsub (by simp)
  have hy : y∈A := hsub (by simp)
  have hxE : x∉E := fun h=>Finset.disjoint_left.mp hdisj hx h
  have hyE : y∉E := fun h=>Finset.disjoint_left.mp hdisj hy h
  have H := peel_graft_cluster {r,x,y} A E hg hdisj
    (fun c hc hn e he=>hcross c hc (fun h=>hn (by simp [h])) e he) hB
  let T := insert y (insert x (insert r E))
  have hT : IsBenzenoid T := by
    have H' : ({r,x,y}:Finset Cell)∪E=T := by ext w; simp [T,or_assoc,or_comm,or_left_comm]
    rwa [H'] at H
  let u : ↑(T : Set Cell) := ⟨y,by simp [T]⟩
  let v : ↑(T : Set Cell) := ⟨r,by simp [T]⟩
  let w : ↑(T : Set Cell) := ⟨x,by simp [T]⟩
  have honly : ∀ j,(cellGraph.induce (T : Set Cell)).Adj u j → j=v∨j=w := by
    intro j h
    have had : cellGraph.Adj y j.val := h
    have hm : j.val=y∨j.val=x∨j.val=r∨j.val∈E := by simpa [T] using j.property
    rcases hm with he|he|he|he
    · exact False.elim (had.ne he.symm)
    · exact Or.inr (Subtype.ext he)
    · exact Or.inl (Subtype.ext he)
    · exact False.elim (hcross y hy hry.ne.symm j.val he had)
  have cut := benzenoid_erase_triangle_tip T hT u v w hry.symm hrx hxy honly
  let U := insert x (insert r E)
  have heq : T.erase u.val=U := by
    ext z
    change z∈(insert y (insert x (insert r E))).erase y ↔ z∈insert x (insert r E)
    by_cases h : z=y
    · subst z; simp [hxy.ne.symm,hry.ne.symm,hyE]
    · simp [h]
  rw [heq] at cut
  let u' : ↑(U : Set Cell) := ⟨x,by simp [U]⟩
  let v' : ↑(U : Set Cell) := ⟨r,by simp [U]⟩
  have hdeg : (cellGraph.induce (U : Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrx.symm,?_⟩
    intro j h
    have had : cellGraph.Adj x j.val := h
    have hm : j.val=x∨j.val=r∨j.val∈E := by simpa [U] using j.property
    rcases hm with he|he|he
    · exact False.elim (had.ne he.symm)
    · exact Subtype.ext he
    · exact False.elim (hcross x hx hrx.ne.symm j.val he had)
  have last := benzenoid_erase_dual_leaf U cut u' hdeg
  have heq' : U.erase u'.val=insert r E := by
    ext z
    change z∈(insert x (insert r E)).erase x ↔ z∈insert r E
    by_cases h : z=x
    · subst z; simp [hrx.ne.symm,hxE]
    · simp [h]
  rwa [heq'] at last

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

theorem actual_shared_cluster_layout (H : Finset Cell) (a b : ℤ) (k : Fin 3)
    (hB : IsBenzenoid H)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k) :
    Nonempty (SharedClusterLayout H a b k) := by
  classical
  let core := coreCells (leftA a b k) (leftB a b k) true
  let base := sharedBase a b k
  have g := shared_figure_eight_graft_order H hB a b k hu hv huniq
  obtain ⟨p⟩ := cluster_partition_of_graft base core (Finset.univ.image (sharedCore a b k)) H
    (sharedBase_root a b k) (sharedBase_cover a b k)
    (sharedBase_disj a b k) (sharedBase_cross a b k) g
  have hpeel (i : Fin 3) : Peelable (p.part i) (core i) := by
    by_cases hi : i=sharedIndex k
    · subst i
      have hg := p.graft (sharedIndex k)
      change GraftedCells (sharedBase a b k (sharedIndex k)) (p.part (sharedIndex k)) at hg
      rw [show sharedBase a b k (sharedIndex k)=cellsOf (sharedRight a b k) by simp [sharedBase],sharedCore_right] at hg
      have h := peelable_triangle_cluster (sharedCore a b k 0) (sharedCore a b k 3) (sharedCore a b k 4)
        (p.part (sharedIndex k)) ((sharedCore_adj a b k 0 3).mpr (by simp [figureEightAdj]))
        ((sharedCore_adj a b k 0 4).mpr (by simp [figureEightAdj]))
        ((sharedCore_adj a b k 3 4).mpr (by simp [figureEightAdj])) hg
      change Peelable (p.part (sharedIndex k)) (coreCells (leftA a b k) (leftB a b k) true (sharedIndex k))
      rw [sharedIndex_root]
      have he : sharedCore a b k 0=(a,b) := by fin_cases k <;> rfl
      rw [he] at h
      exact h
    · have hg := p.graft i
      change GraftedCells (sharedBase a b k i) (p.part i) at hg
      simp only [sharedBase,if_neg hi] at hg
      intro E hdisj hcross hB'
      exact peel_graft_branch (core i) (p.part i) E hg hdisj hcross hB'
  have hBpart := cluster_sectors_benzenoid base core H p hB hpeel (coreCells_adj _ _ _)
  let p' : SharedCase.SectorPartition core H :=
    ⟨p.part,p.root_mem,p.cover,p.disj,p.cross⟩
  have hright : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k) := by
    have h := core_subset_of_grafted (p.graft (sharedIndex k))
    simpa [base,sharedBase] using h
  have left_not_inside (i : Fin 3) : ¬cellsOf (sharedLeft a b k)⊆p.part i := by
    intro h
    obtain ⟨j,hji⟩ := exists_ne i
    have hj : core j∈cellsOf (sharedLeft a b k) := by
      rw [sharedLeft_coords,←coreCells_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact Finset.disjoint_left.mp (p.disj i j hji.symm) (h hj) (p.root_mem j)
  have right_not_outer (i : Fin 3) (hi : i≠sharedIndex k) :
      ¬cellsOf (sharedRight a b k)⊆p.part i := by
    intro h
    obtain ⟨z,hz⟩ : (cellsOf (sharedRight a b k)).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact Finset.disjoint_left.mp (p.disj i (sharedIndex k) hi) (h hz) (hright hz)
  refine ⟨⟨p',hright,hBpart,?_,?_⟩⟩
  · intro w hw
    have hh := huniq w (fun z hz=>(p.cover z).mpr ⟨sharedIndex k,hw hz⟩)
    rcases hh with h|h
    · exact False.elim (left_not_inside (sharedIndex k) (h ▸ hw))
    · exact h
  · intro i hi w hw
    change (cellsOf w∩p.part i).card≤2
    by_contra hn
    have hcard : (cellsOf w∩p.part i).card=3 := by
      have hc := Finset.card_le_card (Finset.inter_subset_left :
        cellsOf w∩p.part i⊆cellsOf w)
      rw [cells_card] at hc
      omega
    have he : cellsOf w∩p.part i=cellsOf w := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      rw [hcard,cells_card]
    have hsub : cellsOf w⊆p.part i := Finset.inter_eq_left.mp he
    have hh := huniq w (fun z hz=>(p.cover z).mpr ⟨i,hsub hz⟩)
    rcases hh with h|h
    · exact left_not_inside i (h ▸ hsub)
    · exact right_not_outer i hi (h ▸ hsub)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open scoped SimpleGraph BigOperators

theorem sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 := primal_cycle_mod (p.part i) hB hcata q hq

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
/- Adapted only the actual individual catacondensed sector hypothesis: BenzenoidOneInteriorPhysicalDetBoundsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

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
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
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
  exact WeightedDet.weighted_determinant_bound _ _ _ ha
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
  exact FluxPermCycle.one_artificial_cycleType G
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
  · exact WeightedDet.weighted_interface_norm_bound _ _ _ _ _ huv ha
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
  · exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ huv ha
      (sector_artificial_cycleType_any_embedding p i hB hcata f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted only the actual individual catacondensed sector hypothesis: BenzenoidOneInteriorPhysicalInvariantV4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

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
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(sectorD p i θ t).det‖≤‖(sectorD p i θ₀ t).det‖
    unfold sectorD
    rw [physicalShift_weighted,physicalShift_weighted]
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
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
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
    intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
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


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

section

/- Actual component BenzenoidSharedSectorSpokeDetV3 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

lemma centerSpokePhase_zero (c u v : Vertex) :
    centerSpokePhase c u v 0 (fun _ _=>0)=fun _ _=>0 := by
  funext x y
  simp [centerSpokePhase,portPhase]

/-- Determinant of the complete original sector including its physical
degree-two center, with exactly those center spokes weighted and a
diagonal port increment. This supplies all outside-load comparisons. -/
theorem loaded_sector_spoke_det {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (centerSpokeWeight c u v α β t) (portLoadR u v 0 d)
      (Subtype.val : verts (p.part i)→Vertex) t).det =
      (sectorD p i θ t).det*(1+sectorS p i θ t+spokeCorrection α β d φ).det := by
  classical
  dsimp only
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  let w := centerSpokeWeight c u v α β t
  let r := portLoadR u v 0 d
  let ψ := centerSpokePhase c u v φ θ
  let e := sectorBodyEquiv p i
  have he : (loadedShift (p.part i) ψ w r (Subtype.val : verts (p.part i)→Vertex) t).submatrix e e =
      loadedShift (p.part i) ψ w r (fun z=>(e z).val) t := by
    ext x y
    simp [loadedShift_as_weighted,Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,e.injective.eq_iff]
  letI : Invertible (sectorD p i θ t) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  change (loadedShift (p.part i) ψ w r Subtype.val t).det=_
  rw [←Matrix.det_submatrix_equiv_self e,he]
  change (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (centerSpokeWeight c u v α β t) (portLoadR u v 0 d) (fun z=>(sectorBodyEquiv p i z).val) t).det=_
  rw [loaded_sector_spoke_matrix p i θ hθ t α β d φ ht hd,
    two_spoke_body_det,sectorS_eq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedLoadedBodyCompareV4 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex Astra2.BenzenoidOneInterior
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- An arbitrary PSD outside load at the two original same-colour
ports of a one-interior body is dominated by the aligned load and
zero phases. It is represented through the original degree-two
center, not by inserting any new graph edge or vertex. -/
theorem one_interior_shared_loaded_compare {H : Finset Cell}
    {a b ra rb : ℤ} {s rs : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcore : cellsOf (ra,rb,rs)⊆p.part i)
    (huniq : ∀ w : Vertex,cellsOf w⊆p.part i→w=(ra,rb,rs))
    (hawayC : (a,b,s)≠(ra,rb,rs) ∧ ∀ k,(a,b,s)≠terminal ra rb rs k)
    (hawayT : ∀ j,terminal a b s (sectorEnds i j)≠(ra,rb,rs) ∧
      ∀ k,terminal a b s (sectorEnds i j)≠terminal ra rb rs k)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    ((sectorD p i θ t).det*(1+sectorS p i θ t+T).det).re≤
    ((sectorD p i (fun _ _=>0) t).det*(1+sectorS p i (fun _ _=>0) t+alignedSamePort T).det).re := by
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
  let w := centerSpokeWeight c u v α β t
  let r := portLoadR u v 0 d
  let ψ := centerSpokePhase c u v φ θ
  have hw := centerSpokeWeight_symm c u v α β t
  have hwn := centerSpokeWeight_nonneg c u v α β t hα hβ ht
  have hr := portLoadR_ge_one u v 0 d le_rfl hd
  have hψ := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
  have hθ0 : ∀ x y : Vertex,(0:ℝ)= -0 := by simp
  have hc : unloadedAt w r (ra,rb,rs) := centerSpoke_unloaded c u v α β t d _
    hawayC.1.symm (hawayT 0).1.symm (hawayT 1).1.symm
  have htm (k : Fin 3) : unloadedAt w r (terminal ra rb rs k) :=
    centerSpoke_unloaded c u v α β t d _ (hawayC.2 k).symm
      ((hawayT 0).2 k).symm ((hawayT 1).2 k).symm
  obtain ⟨q⟩ := actual_one_interior_partition (p.part i) hB ra rb rs hcore huniq
  have H := actual_loaded_one_interior_det_compare hB huniq q ψ hψ w hw hwn r hr hc htm t ht.le
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ x y,f y x= -f x y) :
      0<(loadedShift (p.part i) f w r (Subtype.val : verts (p.part i)→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj (p.part i) f w Subtype.val) _
      (fun z=>by dsimp;linarith [hr z.val]) (fun z : verts (p.part i)=>z.val.2.2) rs
      (loadedAdj_hermitian (p.part i) f hf w hw Subtype.val)
      (loadedAdj_same_color (p.part i) f w Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp)).le] at H
  have h1 := loaded_sector_spoke_det p i θ hθ t α β d φ ht hd
  have h2 := loaded_sector_spoke_det p i (fun _ _=>0) (by simp) t α β d 0 ht hd
  dsimp only at h1 h2
  rw [hrep] at h1
  rw [hrep',centerSpokePhase_zero] at h2
  change _ ≤ (loadedShift (p.part i) (fun _ _=>0) w r Subtype.val t).det.re at H
  dsimp [ψ,w,r,c,u,v] at H
  rw [h1,h2] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedStarSignV4 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

lemma sameColorStar_load_psd (x φ : ℝ) (hx : 0≤x) :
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

/-- At zero phase in the original one-interior body, comparison with
every physical degree-two center phase forces the residual two-terminal
off-diagonal to be a negative real number. -/
theorem shared_body_zero_sign_of_comparison (D : ℂ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (x : ℝ) (hx : 0<x)
    (hmax : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      (D*(1+S+T).det).re≤(D*(1+S+alignedSamePort T).det).re) :
    S 0 1=-(‖S 0 1‖:ℂ) := by
  have hp (φ : ℝ) : 0≤D*(sameColorStar x φ+S).det := by
    have H := (Matrix.PosSemidef.one.add hS).add (sameColorStar_load_psd x φ hx.le)
    have he : 1+S+(sameColorStar x φ-1)=sameColorStar x φ+S := by abel
    rw [he] at H
    exact mul_nonneg hD.le H.det_nonneg
  apply sameColorStar_phase_max_forces_sign D hD S (fun _=>hS.diag_nonneg)
    (hS.isHermitian.apply 0 1) x hx hp
  intro φ
  have H := hmax (sameColorStar x φ-1) (sameColorStar_load_psd x φ hx.le)
  rw [sameColorStar_load_align x φ hx.le] at H
  rw [show 1+S+(sameColorStar x φ-1)=sameColorStar x φ+S by abel,
      show 1+S+(sameColorStar x 0-1)=sameColorStar x 0+S by abel] at H
  rw [complex_norm_eq_re_of_nonneg _ (hp φ),complex_norm_eq_re_of_nonneg _ (hp 0)]
  exact H

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSharedFullCompareV5 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

/-- Entire actual physical determinant for the exactly-two opposite
corners sharing one cell. The shared-sector body is controlled by its
weighted one-interior theorem, rather than assuming it catacondensed. -/
theorem shared_two_det_compare (H : Finset Cell) (a b : ℤ) (k : Fin 3)
    (L : SharedClusterLayout H a b k)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0<t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let p := L.p
  let A := leftA a b k
  let B := leftB a b k
  let i := sharedIndex k
  let ψ := zeroSpokePhase θ (A,B,true)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (A,B,true) hθ
  have hψg : ∀ v,ψ (A,B,true) v=0 := fun v=>zeroSpokePhase_spoke θ (A,B,true) v hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (A,B,true) v=0 := by simp [θ₀]
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v) :
      0<(physicalShift H f (Subtype.val : verts H→Vertex) t).det :=
    bipartite_det_positive (physicalAdj H f Subtype.val) (fun u : verts H=>u.val.2.2) true
      (physicalAdj_hermitian H f hf Subtype.val) (physicalAdj_same_color H f Subtype.val) t
  have hD (j : Fin 3) (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v) :
      0<(SharedCase.sectorD p j f t).det := SharedCase.sectorD_pos p j f hf t
  have hcore : cellsOf (rightA a b k,rightB a b k,false)⊆p.part i := by
    rw [←sharedRight_coords];exact L.rightInside
  have huniq : ∀ w : Vertex,cellsOf w⊆p.part i→w=(rightA a b k,rightB a b k,false) := by
    rw [←sharedRight_coords];exact L.hRightUnique
  have hc : (A,B,true)≠(rightA a b k,rightB a b k,false) ∧
      ∀ j,(A,B,true)≠terminal (rightA a b k) (rightB a b k) false j := by
    rw [←sharedLeft_coords,←sharedRight_coords]
    exact shared_left_center_away a b k
  have hterm : ∀ j,terminal A B true (SharedCase.sectorEnds i j)≠
      (rightA a b k,rightB a b k,false) ∧
      ∀ l,terminal A B true (SharedCase.sectorEnds i j)≠
        terminal (rightA a b k) (rightB a b k) false l := by
    rw [←sharedRight_coords]
    intro j
    exact shared_left_terminal_away a b k (SharedCase.sectorEnds i j)
  have hcMid (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :=
    SharedCase.one_interior_shared_loaded_compare p i (L.hBpart i) hcore huniq hc hterm f hf t ht T hT
  have hsign (j : Fin 3) : SharedCase.sectorS p j θ₀ t 0 1≤0 := by
    by_cases hj : j=i
    · subst j
      have h := shared_body_zero_sign_of_comparison (SharedCase.sectorD p i θ₀ t).det
        (hD i θ₀ hθ₀) (SharedCase.sectorS p i θ₀ t) (SharedCase.sectorS_psd_valid p i θ₀ hθ₀ t).1
        (t^2) (pow_pos ht 2) (hcMid θ₀ hθ₀)
      rw [h]
      exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg _)
    · exact SharedCase.sector_zero_sign p j (L.hBpart j) (L.hOuterCata j hj) t ht.le
  rw [←physicalShift_gauge_det H θ (A,B,true) Subtype.val t]
  change ‖(physicalShift H ψ Subtype.val t).det‖≤‖(physicalShift H θ₀ Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    SharedCase.full_physical_det_factorization p ψ hψ hψg t,
    SharedCase.full_physical_det_factorization p θ₀ hθ₀ hθ₀g t]
  have hprod (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v) :
      ∏ j : Fin 3,(SharedCase.sectorD p j f t).det =
        ((∏ j : Fin 3,(SharedCase.sectorD p j f t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    exact real_of_complex_nonneg _ (hD j f hf).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply shared_core_compare (t^2) (sq_nonneg t) i
  · intro j;exact (SharedCase.sectorS_psd_valid p j ψ hψ t).1
  · intro j;exact (SharedCase.sectorS_psd_valid p j θ₀ hθ₀ t).1
  · intro j;exact (SharedCase.sectorS_psd_valid p j ψ hψ t).2
  · intro j;exact (SharedCase.sectorS_psd_valid p j θ₀ hθ₀ t).2
  · intro j;exact (RCLike.pos_iff.mp (hD j ψ hψ)).1.le
  · exact hsign
  · intro j hj
    exact SharedCase.sector_invariants_compare p j (L.hBpart j) (L.hOuterCata j hj) ψ hψ t ht.le
  · intro T hT
    have H := hcMid ψ hψ T hT
    change ((SharedCase.sectorD p i ψ t).det*(1+SharedCase.sectorS p i ψ t+T).det).re≤
      ((SharedCase.sectorD p i θ₀ t).det*(1+SharedCase.sectorS p i θ₀ t+alignedSamePort T).det).re at H
    have h1 : (SharedCase.sectorD p i ψ t).det.im=0 := (RCLike.pos_iff.mp (hD i ψ hψ)).2
    have h2 : (SharedCase.sectorD p i θ₀ t).det.im=0 := (RCLike.pos_iff.mp (hD i θ₀ hθ₀)).2
    simp only [Complex.mul_re,h1,h2,zero_mul,sub_zero] at H
    exact H

/-- Complete original magnetic Hückel-energy statement for exactly
two nonadjacent interior triples with a common cell, arbitrary finite
cell count, arbitrary magnetic phase. -/
theorem shared_two_interior_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hne : u≠v)
    (hnot : ¬lace u v) (hshared : ¬Disjoint (cellsOf u) (cellsOf v))
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ x y,θ y x= -θ x y) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  classical
  obtain ⟨z,hzu,hzv⟩ : ∃ z,z∈cellsOf u∧z∈cellsOf v := by
    by_contra hn
    exact hshared (Finset.disjoint_left.mpr (fun z hz h'z=>hn ⟨z,hz,h'z⟩))
  obtain ⟨a,b⟩ := z
  have hcanon := two_shared_nonadjacent_opposite H a b u v hu hv hzu hzv hne hnot huniq
  obtain ⟨k,hk⟩ := oppositeOnCell_canonical hcanon
  have hL : Nonempty (SharedClusterLayout H a b k) := by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact actual_shared_cluster_layout H a b k hB hu hv huniq
    · exact actual_shared_cluster_layout H a b k hB hv hu (fun w hw=>(huniq w hw).symm)
  obtain ⟨L⟩ := hL
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun j=>abs_nonneg _) (fun j=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [scaled_eq_physicalShift,scaled_eq_physicalShift]
  exact shared_two_det_compare H a b k L θ hθ _ (inv_pos.mpr ht)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem loaded_weighted_sector_spoke_det {H : Finset Cell} {a b : ℤ} {s : Bool}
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
    simp [loadedShift_as_weighted,Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,e.injective.eq_iff]
  letI : Invertible (loadedSectorD p i θ W R t) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ W hW R hR t)))
  change (loadedShift (p.part i) ψ w r Subtype.val t).det=_
  rw [←Matrix.det_submatrix_equiv_self e,he]
  change (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (fun x y=>centerSpokeWeight c u v α β t x y*W x y)
      (fun z=>portLoadR u v 0 d z*R z) (fun z=>(sectorBodyEquiv p i z).val) t).det=_
  rw [loaded_weighted_sector_spoke_matrix p i θ hθ W R hc0 ht0 t α β d φ ht hd,
    two_spoke_body_det,loadedSectorS_eq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end

end ClusterBaseD
