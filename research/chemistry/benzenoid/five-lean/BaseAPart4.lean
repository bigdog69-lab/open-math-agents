import BaseAPart3

namespace ClusterBaseA


section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the corrected bent
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
five actual two-port contractions lower-bound both diagonal loads. -/
structure BentCorrectedScalarData where
  v : Fin 18 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs4 : v 12≤1/2
  hs5 : v 15≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h1a : (v 6)^2≤v 4
  h1b : (v 6)^2≤v 5
  h2a : (v 9)^2≤v 7
  h2b : (v 9)^2≤v 8
  h4a : (v 12)^2≤v 10
  h4b : (v 12)^2≤v 11
  h5a : (v 15)^2≤v 13
  h5b : (v 15)^2≤v 14

noncomputable def bentCorrectedProd (v : Fin 18 → ℝ) : List (Fin 18) → ℝ
  | [] => 1
  | i::l => v i*bentCorrectedProd v l

lemma bentCorrectedProd_nonneg (d : BentCorrectedScalarData) (l : List (Fin 18)) : 0≤bentCorrectedProd d.v l := by
  induction l with
  | nil => simp [bentCorrectedProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def bentCorrectedCap (d : BentCorrectedScalarData) (i : Fin 18) : ℝ :=
  if i=12 ∨ i=15 then 1/2 else if i=0 then d.v i else 1

lemma bentCorrectedCap_bound (d : BentCorrectedScalarData) (i : Fin 18) : d.v i≤bentCorrectedCap d i := by
  by_cases h : i=12 ∨ i=15
  · rw [bentCorrectedCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs4
    · exact d.hs5
  · rw [bentCorrectedCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma bentCorrectedCap_nonneg (d : BentCorrectedScalarData) (i : Fin 18) : 0≤bentCorrectedCap d i :=
  (d.nonneg i).trans (bentCorrectedCap_bound d i)

lemma bentCorrectedProd_cap (d : BentCorrectedScalarData) (l : List (Fin 18)) :
    bentCorrectedProd d.v l≤bentCorrectedProd (bentCorrectedCap d) l := by
  induction l with
  | nil => simp [bentCorrectedProd]
  | cons i l ih =>
    exact mul_le_mul (bentCorrectedCap_bound d i) ih (bentCorrectedProd_nonneg d l) (bentCorrectedCap_nonneg d i)

lemma bentCorrectedProduct_drop (d : BentCorrectedScalarData) (l q e : List (Fin 18)) (c : ℝ)
    (h : bentCorrectedProd d.v l=bentCorrectedProd d.v q*bentCorrectedProd d.v e)
    (hc : bentCorrectedProd (bentCorrectedCap d) e≤c) :
    bentCorrectedProd d.v l≤c*bentCorrectedProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((bentCorrectedProd_cap d e).trans hc) (bentCorrectedProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma bentCorrectedProduct_lower_replace (d : BentCorrectedScalarData) (l k c : List (Fin 18))
    (a m : Fin 18) (h : (d.v m)^2≤d.v a)
    (hl : bentCorrectedProd d.v l=d.v a*bentCorrectedProd d.v c)
    (hk : bentCorrectedProd d.v k=(d.v m)^2*bentCorrectedProd d.v c) :
    bentCorrectedProd d.v k≤bentCorrectedProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (bentCorrectedProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the corrected bent-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem bentCorrectedAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- All genuinely physically realized exterior entries are at most
the coupling scale X=t², and each two-port modulus squared is bounded
by X times the corresponding diagonal. -/
def PathPortBounds (X : ℝ) (s : SectorData) : Prop :=
  0≤ s.α ∧ s.α≤X ∧ 0≤ s.β ∧ s.β≤X ∧ 0≤ s.b ∧ s.b≤X ∧
    s.b^2≤X*s.α ∧ s.b^2≤X*s.β

lemma pathPortBounds_of_same (X : ℝ) (s : SectorData) (h : s.Valid X)
    (hX : 0≤X) (ha : s.α≤X) (hb : s.β≤X) : PathPortBounds X s := by
  refine ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,?_,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  linarith only [h.2.2.2.2.1,hX]

lemma pathPortBounds_of_cross (X : ℝ) (s : SectorData) (h : CrossValid X s)
    (ha : s.α≤X) (hb : s.β≤X) (he : s.b≤X) : PathPortBounds X s :=
  ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,he,h.2.2.2.2.1,h.2.2.2.2.2⟩

lemma pathPortBounds_of_coincident (X : ℝ) (s : SectorData)
    (ha : s.α=s.b) (hb : s.β=s.b) (hn : 0≤ s.b) (he : s.b≤X) : PathPortBounds X s := by
  have H := mul_le_mul_of_nonneg_right he hn
  refine ⟨by simpa [ha] using hn,by simpa [ha] using he,
    by simpa [hb] using hn,by simpa [hb] using he,hn,he,?_,?_⟩
  · rw [ha];nlinarith only [H]
  · rw [hb];nlinarith only [H]

lemma path_normalize_square_le (X a b : ℝ) (hX : 0<X) (h : b^2≤X*a) :
    (b/X)^2≤a/X := by
  calc
    _=b^2/X^2 := by rw [div_pow]
    _≤(X*a)/X^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _=a/X := by field_simp [hX.ne'] <;> ring

lemma path_normalize_gap_nonneg (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : s.b^2≤ s.α*s.β) : 0≤(s.α/X)*(s.β/X)-(s.b/X)^2 := by
  rw [div_mul_div_comm,div_pow,pow_two X]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right h (mul_nonneg hX.le hX.le))

lemma path_normalize_gap_le_one (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : PathPortBounds X s) : (s.α/X)*(s.β/X)-(s.b/X)^2≤1 := by
  have ha0 := div_nonneg h.1 hX.le
  have ha1 : s.α/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.1)
  have hb0 := div_nonneg h.2.2.1 hX.le
  have hb1 : s.β/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.2.2.1)
  have H := mul_le_mul ha1 hb1 hb0 zero_le_one
  nlinarith only [H,sq_nonneg (s.b/X)]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior

/-- Exact normalization of the real original physical sector data.
The PSD gaps belong only to the actual same-colour distinct endpoint
sectors; opposite-colour sectors need no false PSD assumption. -/
noncomputable def straightOfPhysicalSectors (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 0).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 0).b^2≤(s 0).α*(s 0).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) : StraightScalarData := by
  let X := t^2
  have hX : 0<X := sq_pos_of_pos ht
  let A (i : Fin 6) := (s i).α/X
  let B (i : Fin 6) := (s i).β/X
  let C (i : Fin 6) := (s i).b/X
  let G (i : Fin 6) := A i*B i-(C i)^2
  have hA0 (i : Fin 6) : 0≤A i := div_nonneg (h i).1 hX.le
  have hB0 (i : Fin 6) : 0≤B i := div_nonneg (h i).2.2.1 hX.le
  have hC0 (i : Fin 6) : 0≤C i := div_nonneg (h i).2.2.2.2.1 hX.le
  have hA1 (i : Fin 6) : A i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.1)
  have hB1 (i : Fin 6) : B i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.1)
  have hC1 (i : Fin 6) : C i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.2.2.1)
  have hA_sq (i : Fin 6) : (C i)^2≤A i := path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.1
  have hB_sq (i : Fin 6) : (C i)^2≤B i := path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.2
  have hC_half0 : C 0≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf0]
  have hC_half5 : C 5≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf1]
  have hG00 : 0≤G 0 := path_normalize_gap_nonneg X _ hX hpsd0
  have hG01 : 0≤G 5 := path_normalize_gap_nonneg X _ hX hpsd1
  have hG1 (i : Fin 6) : G i≤1 := path_normalize_gap_le_one X _ hX (h i)
  refine ⟨![t,A 0,B 0,C 0,C 1,A 2,B 2,C 2,A 3,B 3,C 3,C 4,A 5,B 5,C 5,G 0,G 5],?_,?_,hC_half0, hC_half5, hA_sq 0, hB_sq 0, hA_sq 2, hB_sq 2, hA_sq 3, hB_sq 3, hA_sq 5, hB_sq 5⟩
  · intro i
    fin_cases i
    · exact ht.le
    · exact hA0 0
    · exact hB0 0
    · exact hC0 0
    · exact hC0 1
    · exact hA0 2
    · exact hB0 2
    · exact hC0 2
    · exact hA0 3
    · exact hB0 3
    · exact hC0 3
    · exact hC0 4
    · exact hA0 5
    · exact hB0 5
    · exact hC0 5
    · exact hG00
    · exact hG01
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hA1 0
    · exact hB1 0
    · exact hC1 0
    · exact hC1 1
    · exact hA1 2
    · exact hB1 2
    · exact hC1 2
    · exact hA1 3
    · exact hB1 3
    · exact hC1 3
    · exact hC1 4
    · exact hA1 5
    · exact hB1 5
    · exact hC1 5
    · exact hG1 0
    · exact hG1 5

theorem straightOfPhysicalSectors_psd (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 0).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 0).b^2≤(s 0).α*(s 0).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) :
    let d := straightOfPhysicalSectors t ht s h hhalf0 hhalf1 hpsd0 hpsd1
    d.v 1*d.v 2=d.v 15+(d.v 3)^2 ∧
      d.v 12*d.v 13=d.v 16+(d.v 14)^2 := by
  dsimp [straightOfPhysicalSectors]
  constructor <;> ring

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Unlike both endpoint sector outer paths, the actual middle root
has positive real zero-phase Schur sign. -/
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
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0=(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _=star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _=star ((‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _=_ := by rw [star_mul,phase_star];simp only [Complex.star_def,Complex.conj_ofReal];ring

lemma positive_same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) (hzero : 0 ≤ S 0 1) :
    PositiveSameShape S (dataOf D S) 0 := by
  have H := real_of_complex_nonneg _ hzero
  rw [←complex_norm_eq_re_of_nonneg _ hzero] at H
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using H
  · rw [←hS.isHermitian.apply 1 0,H]
    simp [dataOf,phase_zero,Complex.star_def]

end Astra2.BenzenoidThreeAdjacent
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
open scoped Matrix ComplexOrder BigOperators

/-- All six exact original physical sector shapes, not a surrogate
common-colour graph. In particular kind zero has no Schur load. -/
def straightPhysicalSectorShapes (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (q : Fin 6→SectorData) (φ : Fin 6→ℝ) : Prop :=
  ∀ i,if straightPhysicalSectorKind i=1 then SameShape (S i) (q i) (φ i)
    else if straightPhysicalSectorKind i=2 then CrossShape (S i) (q i) (φ i)
    else if straightPhysicalSectorKind i=3 then PositiveSameShape (S i) (q i) (φ i)
    else S i=0

theorem straightPhysicalSectorScalarModel_eq (t : ℝ) (ht : 0<t)
    (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 0).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 0).b^2≤(q 0).α*(q 0).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : straightPhysicalSectorShapes S q φ) :
    S=straightPhysicalScalarSector
      (straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v φ := by
  have hm (x : ℝ) : t^2*(x/t^2)=x := by field_simp [ht.ne'] <;> ring
  funext i
  fin_cases i
  · have H : SameShape (S 0) (q 0) (φ 0) := by
      simpa [straightPhysicalSectorKind] using hs 0
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : PositiveSameShape (S 1) (q 1) (φ 1) := by
      simpa [straightPhysicalSectorKind] using hs 1
    obtain ⟨h0,h1,h01,h10⟩:=H
    obtain ⟨ha,hb'⟩:=hcoin 1 (by decide)
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10,ha,hb']
  · have H : CrossShape (S 2) (q 2) (φ 2) := by
      simpa [straightPhysicalSectorKind] using hs 2
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 3) (q 3) (φ 3) := by
      simpa [straightPhysicalSectorKind] using hs 3
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : PositiveSameShape (S 4) (q 4) (φ 4) := by
      simpa [straightPhysicalSectorKind] using hs 4
    obtain ⟨h0,h1,h01,h10⟩:=H
    obtain ⟨ha,hb'⟩:=hcoin 4 (by decide)
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10,ha,hb']
  · have H : SameShape (S 5) (q 5) (φ 5) := by
      simpa [straightPhysicalSectorKind] using hs 5
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]

/-- After replacing all exterior sectors, retaining actual phase
dependence at the original ten vertices, the determinant is the
corresponding exact ungauged physical scalar determinant. -/
theorem straightPhysicalSectorScalarDet_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t) (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 0).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 0).b^2≤(q 0).α*(q 0).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : straightPhysicalSectorShapes S q φ) :
    (straightPhysicalLoadRetained H a b θ t S).det =
      (straightPhysicalUngaugedMatrix (straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v φ).det := by
  rw [straightPhysicalSectorScalarModel_eq t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S φ hcoin hs]
  let d := straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  change (straightPhysicalLoadRetained H a b θ (d.v 0) (straightPhysicalScalarSector d.v φ)).det=
    (straightPhysicalUngaugedMatrix d.v φ).det
  calc
    _=(((straightPhysicalLoadRetained H a b θ (d.v 0) (straightPhysicalScalarSector d.v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv)).det :=
      (Matrix.det_submatrix_equiv_self straightPhysicalRetainedEquiv _).symm
    _=_ := by rw [straightPhysicalLoadRetained_scalar_eq hC θ hθ hgC hgP d.v φ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Zero diagonal and off-diagonal scalar data force the actual mixed
colour Schur load to be zero, including the reversed coupling. -/
theorem anyPhysicalLoad_zero_of_data (c : Fin 2→Bool)
    (R : Matrix (Fin 2) (Fin 2) ℂ) (D : ℝ) (hR : AnyPhysicalLoadValid c R)
    (hdata : dataOf D R=dataOf D 0) : R=0 := by
  have ha : (R 0 0).re=0 := by
    simpa [dataOf] using congrArg SectorData.α hdata
  have hb : (R 1 1).re=0 := by
    simpa [dataOf] using congrArg SectorData.β hdata
  have hc : ‖R 0 1‖=0 := by
    simpa [dataOf] using congrArg SectorData.b hdata
  have hdiag := anyPhysicalLoad_diagonal_nonneg c R hR
  have h00 : R 0 0=0 := by rw [real_of_complex_nonneg _ (hdiag 0),ha];simp
  have h11 : R 1 1=0 := by rw [real_of_complex_nonneg _ (hdiag 1),hb];simp
  have h01 : R 0 1=0 := norm_eq_zero.mp hc
  have h10 : R 1 0=0 := by
    have H := hR.2 0 1
    rw [h01] at H
    have H' : star (R 1 0)=0 := by simpa using H
    have H'' := congrArg star H'
    simpa using H''
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00,h11,h01,h10]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
open scoped Matrix ComplexOrder BigOperators

theorem straightPhysical_compare_all_loaded_conditional
    (hAlign : straightPhysicalScalarAlignClaim)
    {H : Finset Cell} {a b : ℤ} (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t)
    (d d' : Fin 6→ℝ) (S S' : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S i))
    (hS' : ∀ i,AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S' i))
    (hd : ∀ i,0≤d i) (hd' : ∀ i,0≤d' i)
    (hb : ∀ i,PathPortBounds (t^2) (dataOf (d' i) (S' i)))
    (hhalf0 : 2*(dataOf (d' 0) (S' 0)).b≤t^2)
    (hhalf1 : 2*(dataOf (d' 5) (S' 5)).b≤t^2)
    (hpsd0 : (dataOf (d' 0) (S' 0)).b^2≤
      (dataOf (d' 0) (S' 0)).α*(dataOf (d' 0) (S' 0)).β)
    (hpsd1 : (dataOf (d' 5) (S' 5)).b^2≤
      (dataOf (d' 5) (S' 5)).α*(dataOf (d' 5) (S' 5)).β)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 →
      (dataOf (d' i) (S' i)).α=(dataOf (d' i) (S' i)).b ∧
      (dataOf (d' i) (S' i)).β=(dataOf (d' i) (S' i)).b)
    (hzero : straightPhysicalSectorShapes S' (fun i=>dataOf (d' i) (S' i)) 0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),
      AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
        (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) T →
      d i*(1+S i+T).det.re≤
        d' i*(1+S' i+anyRetainedAlignedOutside (straightPhysicalSectorKind i) T).det.re) :
    (∏ i,d i)*(straightPhysicalLoadRetained H a b θ t S).det.re≤
      (∏ i,d' i)*(straightPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
  classical
  obtain ⟨R,hR,hdata,hscore⟩ := anyRetained_replace_all_rotated H θ hθ (straightPhysicalVertex a b) t
    straightPhysicalSectorRetainedEquiv straightPhysicalSectorKind
    (straightPhysicalSectorRetained_colour a b) d d' S S' hS hS' hd hd' hmid
  let q (i : Fin 6) := dataOf (d' i) (S' i)
  let c (i : Fin 6) (j : Fin 2) := (straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hex (i : Fin 6) : ∃ φ : ℝ,
      if straightPhysicalSectorKind i=1 then SameShape (R i) (q i) φ
      else if straightPhysicalSectorKind i=2 then CrossShape (R i) (q i) φ
      else if straightPhysicalSectorKind i=3 then PositiveSameShape (R i) (q i) φ
      else R i=0 := by
    by_cases h1 : straightPhysicalSectorKind i=1
    · have he : c i 0=c i 1 := (straightPhysicalSectorRetained_colour a b i).mpr (Or.inl h1)
      obtain ⟨φ,hφ⟩ := same_shape_exists (d' i) (R i) (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
      rw [hdata i] at hφ
      exact ⟨φ,by simpa [h1,q] using hφ⟩
    · by_cases h2 : straightPhysicalSectorKind i=2
      · have he : c i 0≠c i 1 := by
          intro H
          have E := (straightPhysicalSectorRetained_colour a b i).mp H
          rcases E with h|h <;> rw [h2] at h <;> contradiction
        obtain ⟨hd,hsk⟩ := anyPhysicalLoad_cross_skew (c i) _ (hR i) he
        obtain ⟨φ,hφ⟩ := cross_shape_exists (d' i) (R i) hd hsk
        rw [hdata i] at hφ
        exact ⟨φ,by simpa [h1,h2,q] using hφ⟩
      · by_cases h3 : straightPhysicalSectorKind i=3
        · have he : c i 0=c i 1 := (straightPhysicalSectorRetained_colour a b i).mpr (Or.inr h3)
          obtain ⟨φ,hφ⟩ := positive_same_shape_exists (d' i) (R i)
            (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
          rw [hdata i] at hφ
          exact ⟨φ,by simpa [h1,h2,h3,q] using hφ⟩
        · have hSz : S' i=0 := by simpa [straightPhysicalSectorShapes,h1,h2,h3] using hzero i
          have hrz : R i=0 := anyPhysicalLoad_zero_of_data (c i) _ (d' i) (hR i) (by rw [hdata i,hSz])
          exact ⟨0,by simp [h1,h2,h3,hrz]⟩
  choose φ hφ using hex
  let ψ := φ
  have hψ : straightPhysicalSectorShapes R q ψ := hφ
  let D := straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  obtain ⟨ha,hb'⟩ := straightOfPhysicalSectors_psd t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  have he := straightPhysicalSectorScalarDet_eq hC θ hθ hgC hgP t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 R ψ hcoin hψ
  have he' := straightPhysicalSectorScalarDet_eq hC (fun _ _=>0) (by simp) (by simp) (by simp)
    t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S' 0 hcoin hzero
  have hal : (straightPhysicalLoadRetained H a b θ t R).det.re≤
      (straightPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
    rw [he,he']
    exact hAlign D ψ ha hb'
  unfold anyRetainedLoadScore at hscore
  rw [straightPhysicalLoadRetained_generic,straightPhysicalLoadRetained_generic] at hscore
  exact hscore.trans (mul_le_mul_of_nonneg_left hal (Finset.prod_nonneg (fun i _=>hd' i)))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- All ten selected physical vertices are safe for actual external
weighted loading inside any of the six genuine smaller sectors. -/
theorem straightPhysical_sector_protected_safe {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    awayFromCores (p.part i) (straightPhysicalVertex a b k) := by
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hnot (v : Vertex) (hv : v∈straightPhysicalCluster a b) : ¬cellsOf v⊆p.part i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact straightPhysical_sector_selected_center_not_full p i j
  have H := closed_cluster_stars_away H (p.part i) (straightPhysicalCluster a b) hC hsub hnot
  have center_safe (j : Fin 4) :
      awayFromCores (p.part i) (straightPhysicalCenter a b j) ∧
        ∀ l,awayFromCores (p.part i) (terminal (straightPhysicalCenter a b j).1
          (straightPhysicalCenter a b j).2.1 (straightPhysicalCenter a b j).2.2 l) := by
    have hj : straightPhysicalCenter a b j∈straightPhysicalCluster a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    generalize he : straightPhysicalCenter a b j=v at hj ⊢
    obtain ⟨x,y,s⟩ := v
    exact H x y s hj
  rcases k with k|k
  · obtain ⟨j,hj⟩ := straightPhysicalPort_is_center_terminal a b k
    change awayFromCores (p.part i) (straightPhysicalPort a b k)
    rw [hj]
    exact (center_safe _).2 j
  · exact (center_safe k).1

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Keep the selected two boundary ports and all the selected centers
present in this actual root cell; the remaining vertices are exactly
the sector's real internal block. -/
def selectedStraightPhysicalRetainedVertex (a b : ℤ) (i : Fin 6) :
    Fin 2⊕SelectedStraightPhysicalSectorCenter i → Vertex :=
  Sum.elim (fun j=>straightPhysicalPort a b (straightPhysicalEnds i j)) (fun k=>straightPhysicalCenter a b k.val)

def selectedStraightPhysicalBlockVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i) → Vertex :=
  Sum.elim Subtype.val (selectedStraightPhysicalRetainedVertex a b i)

noncomputable def selectedStraightPhysicalBlockEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_straightPhysicalInterior p i) (Fin 2) (SelectedStraightPhysicalSectorCenter i)).symm.trans
    (selectedStraightPhysicalWholeSectorEquiv p i)

lemma selectedStraightPhysicalBlockEquiv_val {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i)) :
    (selectedStraightPhysicalBlockEquiv p i u).val=selectedStraightPhysicalBlockVertex p i u := by
  rw [selectedStraightPhysicalBlockEquiv,Equiv.trans_apply,selectedStraightPhysicalWholeSectorEquiv,Equiv.ofBijective_apply]
  change selectedStraightPhysicalWholeSectorVertex p i ((Equiv.sumAssoc _ _ _).symm u)=_
  rcases u with u|(u|u)
  · simp only [Equiv.sumAssoc_symm_apply_inl,selectedStraightPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_straightPhysicalLocalEmbedding_inl,selectedStraightPhysicalBlockVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inl,selectedStraightPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_straightPhysicalLocalEmbedding_inr,selectedStraightPhysicalBlockVertex,Sum.elim_inr,selectedStraightPhysicalRetainedVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inr,selectedStraightPhysicalWholeSectorVertex,
      Sum.elim_inr,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex]

noncomputable def selectedStraightPhysicalRetainedB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_straightPhysicalInterior p i) (Fin 2⊕SelectedStraightPhysicalSectorCenter i) ℂ :=
  fun u=>Sum.elim (rootAny_straightPhysicalB p i θ t u) (fun _=>0)

noncomputable def selectedStraightPhysicalRetainedC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕SelectedStraightPhysicalSectorCenter i) (rootAny_straightPhysicalInterior p i) ℂ :=
  Sum.elim (rootAny_straightPhysicalC p i θ t) (fun _ _=>0)

lemma selectedStraightPhysicalRetained_mem_global (a b : ℤ) (i : Fin 6)
    (j : Fin 2⊕SelectedStraightPhysicalSectorCenter i) :
    selectedStraightPhysicalRetainedVertex a b i j∈straightPhysicalGlobalSet a b := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (straightPhysicalEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩

lemma selectedStraightPhysicalInterior_not_global {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i) : u.val∉straightPhysicalGlobalSet a b := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((rootAny_straightPhysicalInterior_iff p i _).mp u.property).2 k he.symm

/-- The selected finite star modification leaves the actual loaded
sector internal block and its two genuine physical port couplings
unaltered. Every other retained-center coupling to the internal
vertices is zero by original lattice incidence. -/
theorem selectedStraightPhysicalWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j)) (t : ℝ) :
    let U := straightPhysicalGlobalSet a b
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (selectedStraightPhysicalBlockVertex p i) t =
    Matrix.fromBlocks (rootAny_loadedStraightPhysicalD p i θ W r t)
      (selectedStraightPhysicalRetainedB p i θ t) (selectedStraightPhysicalRetainedC p i θ t)
      (loadedShift (p.part i) φ W' r' (selectedStraightPhysicalRetainedVertex a b i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inl u) (.inl v) (Or.inl (selectedStraightPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₁,rootAny_loadedStraightPhysicalD,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,h]
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inl u) (.inr v) (Or.inl (selectedStraightPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show selectedStraightPhysicalRetainedB p i θ t u (.inl v)=rootAny_straightPhysicalB p i θ t u v from rfl,
        rootAny_straightPhysical_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        ((hport (straightPhysicalEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (straightPhysicalCenter a b v.val) :=
        fun h=>(rootAny_straightPhysical_internal_center_noedge p i u v.val) (physical_edge_symm ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        selectedStraightPhysicalRetainedB,hno]
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inr u) (.inl v) (Or.inr (selectedStraightPhysicalInterior_not_global p i v)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show selectedStraightPhysicalRetainedC p i θ t (.inl u) v=rootAny_straightPhysicalC p i θ t u v from rfl,
        rootAny_straightPhysical_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        ((hport (straightPhysicalEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (straightPhysicalCenter a b u.val) v.val :=
        fun h=>(rootAny_straightPhysical_internal_center_noedge p i v u.val) ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        selectedStraightPhysicalRetainedC,hno] <;> rfl
  · rw [loadedShift_safe_replace_inside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inr u) (.inr v)
        (selectedStraightPhysicalRetained_mem_global a b i u) (selectedStraightPhysicalRetained_mem_global a b i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Only the two original retained boundary ports receive a Schur
load from the actual sector interior. The selected centers have
identically zero interior couplings. -/
theorem selectedStraightPhysicalRetainedCoupling_product {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_straightPhysicalInterior p i) (rootAny_straightPhysicalInterior p i) ℂ) :
    selectedStraightPhysicalRetainedC p i θ t*X*selectedStraightPhysicalRetainedB p i θ t =
      Matrix.fromBlocks (rootAny_straightPhysicalC p i θ t*X*rootAny_straightPhysicalB p i θ t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_straightPhysicalInterior p i) :
      (selectedStraightPhysicalRetainedC p i θ t*X) (.inl j) k=(rootAny_straightPhysicalC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : SelectedStraightPhysicalSectorCenter i) (k : rootAny_straightPhysicalInterior p i) :
      (selectedStraightPhysicalRetainedC p i θ t*X) (.inr j) k=0 := by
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
  · simp [Matrix.mul_apply,selectedStraightPhysicalRetainedB]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,selectedStraightPhysicalRetainedB]

/-- First eliminate the true physical sector interior. Its same
Schur block is retained under arbitrary modifications of the
center-star submatrix; all new loads act on the actual root cell. -/
theorem selectedStraightPhysicalWholeSector_schur {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j)) (t : ℝ) :
    let U := straightPhysicalGlobalSet a b
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t).det =
      (rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (selectedStraightPhysicalRetainedVertex a b i) t+
        Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
          (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := straightPhysicalGlobalSet a b
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t
  change M.det=_
  have hM : M.submatrix (selectedStraightPhysicalBlockEquiv p i) (selectedStraightPhysicalBlockEquiv p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (selectedStraightPhysicalBlockVertex p i) t := by
    unfold M
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockEquiv_val,
      (selectedStraightPhysicalBlockEquiv p i).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedStraightPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (selectedStraightPhysicalBlockEquiv p i),hM,
    selectedStraightPhysicalWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedStraightPhysicalRetainedCoupling_product]
  have hs : - (rootAny_straightPhysicalC p i θ t*(rootAny_loadedStraightPhysicalD p i θ W r t)⁻¹*
      rootAny_straightPhysicalB p i θ t)=rootAny_loadedStraightPhysicalS p i θ W r t := by
    rw [rootAny_loadedStraightPhysicalS_eq]
    simp [Matrix.neg_mul]
  congr 2
  rw [sub_eq_add_neg]
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [Matrix.sub_apply,Matrix.add_apply,←hs,Matrix.neg_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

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
theorem selected_straightPhysical_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕SelectedStraightPhysicalSectorCenter i) (Fin 2⊕SelectedStraightPhysicalSectorCenter i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStraightPhysicalRetainedVertex a b i j) (selectedStraightPhysicalRetainedVertex a b i k) → M j k=0) :
    ((rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := selectedStraightPhysicalRetainedVertex a b i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i))=Sum.inr k := by
      apply (selectedStraightPhysicalBlockEquiv p i).injective
      apply Subtype.ext
      simpa only [selectedStraightPhysicalBlockEquiv_val,selectedStraightPhysicalBlockVertex,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    physical_retained_matrix_realization (p.part i) f hf M hdiag hskew hzero t ht
  let U := straightPhysicalGlobalSet a b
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
  have hpos (ϕ : Vertex → Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (B : Vertex → Vertex→ℝ) (hB : ∀ u v,B v u=B u v)
      (P : Vertex→ℝ) (hP : ∀ u,1 ≤ P u) :
      0<(loadedShift (p.part i) ϕ B P (Subtype.val : verts (p.part i) → Vertex) t).det :=
    weightedShift_det_positive (loadedAdj (p.part i) ϕ B Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts (p.part i)=>z.val.2.2) false
      (loadedAdj_hermitian (p.part i) ϕ hϕ B hB Subtype.val)
      (loadedAdj_same_color (p.part i) ϕ B Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos F hF A hA R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp) A' hA' R' hR').le] at H
  have hL := selectedStraightPhysicalWholeSector_schur p i θ φ W X hθ hW r ρ hr hport t
  have hQ := selectedStraightPhysicalWholeSector_schur p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (selectedStraightPhysicalRetainedVertex a b i) t=
      phaseFreeRetainedMatrix M := hM'
  change loadedShift (p.part i) φ X ρ (selectedStraightPhysicalRetainedVertex a b i) t=M at hM
  rw [hM] at hL
  rw [hM0,hθ0] at hQ
  change (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W X)
    (replaceSafeDiagonal U r ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re ≤
    (loadedShift (p.part i) (fun _ _=>0) (replaceSafePair U W' X)
      (replaceSafeDiagonal U r' ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re at H
  rw [hL,hQ] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem selected_straightPhysical_reindexed_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : SelectedStraightPhysicalSectorCenter i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStraightPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (selectedStraightPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm k)) → M j k=0) :
    ((rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕SelectedStraightPhysicalSectorCenter i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕SelectedStraightPhysicalSectorCenter i) := hdiag (E j)
  have hs (j k : Fin 2⊕SelectedStraightPhysicalSectorCenter i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕SelectedStraightPhysicalSectorCenter i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (selectedStraightPhysicalRetainedVertex a b i j)
        (selectedStraightPhysicalRetainedVertex a b i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (selectedStraightPhysicalRetainedVertex a b i (E.symm (E j)))
          (selectedStraightPhysicalRetainedVertex a b i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_straightPhysical_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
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
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
def selectedStraightPhysicalTipCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=1) :
    SelectedStraightPhysicalSectorCenter i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨straightPhysicalPortCenter (straightPhysicalEnds i 0),by fin_cases i <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=1 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalPortCenter (straightPhysicalEnds i 0)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by intro k;cases k;rfl

lemma selectedStraightPhysicalTipCenter_val (i : Fin 6) (hi : straightPhysicalSectorKind i=1) (j : Fin 2) :
    ((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val = straightPhysicalPortCenter (straightPhysicalEnds i j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl

def selectedStraightPhysicalCrossCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=2) :
    SelectedStraightPhysicalSectorCenter i ≃ Fin 2 where
  toFun := fun k=>if k.val=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else 1
  invFun := fun k=>⟨straightPhysicalPortCenter (straightPhysicalEnds i k),by
    fin_cases i <;> fin_cases k <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=2 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalPortCenter (straightPhysicalEnds i (if k=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else 1))=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro k
    fin_cases i <;> fin_cases k <;> first | contradiction | rfl

def straightPhysicalMiddleCenter (i : Fin 6) : Fin 4 := ![0,0,0,0,3,0] i
def straightPhysicalMiddleCenterIndex (i : Fin 6) (j : Fin 3) : Fin 4 :=
  ![straightPhysicalPortCenter (straightPhysicalEnds i 0),straightPhysicalMiddleCenter i,
    straightPhysicalPortCenter (straightPhysicalEnds i 1)] j
def selectedStraightPhysicalMiddleCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=3) :
    SelectedStraightPhysicalSectorCenter i ≃ Fin 3 where
  toFun := fun k=>if k.val=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else if k.val=straightPhysicalMiddleCenter i then 1 else 2
  invFun := fun j=>⟨straightPhysicalMiddleCenterIndex i j,by fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=3 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalMiddleCenterIndex i (if k=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else if k=straightPhysicalMiddleCenter i then 1 else 2)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro j
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl
lemma straightPhysical_port_center_root_mem (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    straightPhysicalRoot a b i∈cellsOf (straightPhysicalCenter a b (straightPhysicalPortCenter (straightPhysicalEnds i j))) := by
  apply (straightPhysical_center_root_iff a b i _).mpr
  have h : ∀ (i : Fin 6) (j : Fin 2),
      i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] (straightPhysicalPortCenter (straightPhysicalEnds i j)) := by decide +kernel
  exact h i j

lemma straightPhysical_sector_retained_spoke {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j))
      (straightPhysicalCenter a b (straightPhysicalPortCenter (straightPhysicalEnds i j))) := by
  have hl := lace_symm ((straightPhysicalPort_center_lace_iff a b (straightPhysicalEnds i j) _).mpr rfl)
  have hc : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b (straightPhysicalEnds i j)) :=
    (straightPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hc,straightPhysical_port_center_root_mem a b i j⟩,p.root_mem i⟩⟩

lemma straightPhysical_sector_retained_center_edge {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (j k : SelectedStraightPhysicalSectorCenter i)
    (hl : lace (straightPhysicalCenter a b j.val) (straightPhysicalCenter a b k.val)) :
    IsEdge (p.part i) (straightPhysicalCenter a b j.val) (straightPhysicalCenter a b k.val) := by
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr
    ⟨(straightPhysical_center_root_iff a b i j.val).mpr j.property,(straightPhysical_center_root_iff a b i k.val).mpr k.property⟩,
    p.root_mem i⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior.Geometry.FluxHex
open scoped Matrix ComplexOrder

/-- The selected middle root sees the actual four-edge path via its
three selected original centers. Endpoint amplitudes may differ;
both interior bonds have amplitude q. -/
noncomputable def triplePathRetainedMatrix (q x y φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 2) (Fin 2) ℂ)
    (tripleChainB x y φ) (tripleChainC x y φ) (centerTripleMatrix q)

theorem triplePathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x y φ : ℝ) :
    (triplePathRetainedMatrix q x y φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
        (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det =
      ((1+2*q^2:ℝ):ℂ)*(1+S+tripleChainOutside q x y φ).det := by
  have hd : IsUnit (centerTripleMatrix q).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerTripleMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [triplePathRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerTriple_det]
  unfold tripleChainOutside
  rw [sub_eq_add_neg]

theorem triplePathRetained_phaseFree (q x y φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phaseFreeRetainedMatrix (triplePathRetainedMatrix q x y φ) =
      triplePathRetainedMatrix q x y 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (centerTripleMatrix q)=centerTripleMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseFreeRetainedMatrix,centerTripleMatrix,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq]
  have hB : imaginaryAmplitudeMatrix (tripleChainB x y φ)=tripleChainB x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,tripleChainB,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (tripleChainC x y φ)=tripleChainC x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,tripleChainC,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hI : phaseFreeRetainedMatrix (1:Matrix (Fin 2) (Fin 2) ℂ)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseFreeRetainedMatrix,Matrix.one_apply]
  simp only [triplePathRetainedMatrix,phaseFreeRetained_fromBlocks,hI,hB,hC,hD]

theorem triplePathRetained_valid (q x y φ : ℝ) :
    (∀ i,1 ≤ (triplePathRetainedMatrix q x y φ i i).re ∧
        (triplePathRetainedMatrix q x y φ i i).im=0) ∧
    (∀ i j,i≠j → triplePathRetainedMatrix q x y φ j i =
        -star (triplePathRetainedMatrix q x y φ i j)) ∧
    (∀ i j : Fin 2,i≠j → triplePathRetainedMatrix q x y φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [triplePathRetainedMatrix,Matrix.one_apply]
    · fin_cases j <;> simp [triplePathRetainedMatrix,centerTripleMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [triplePathRetainedMatrix,centerTripleMatrix,tripleChainB,tripleChainC,
        Matrix.one_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  · intro i j h
    simp [triplePathRetainedMatrix,Matrix.one_apply,h]

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Both true endpoint stars use only the two actual physical spokes
of their own selected center. -/
theorem selected_straightPhysical_star_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=1)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalTipCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairStarRetainedMatrix x y d φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairStarRetained_valid x y d φ hd).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · cases k
    apply False.elim
    apply hn
    change IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j))
      (straightPhysicalCenter a b (((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val))
    rw [selectedStraightPhysicalTipCenter_val i hi j]
    exact straightPhysical_sector_retained_spoke p i j
  · cases j
    apply False.elim
    apply hn
    change IsEdge (p.part i) (straightPhysicalCenter a b (((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val))
      (straightPhysicalPort a b (straightPhysicalEnds i k))
    rw [selectedStraightPhysicalTipCenter_val i hi k]
    exact physical_edge_symm (straightPhysical_sector_retained_spoke p i k)
  · cases j;cases k;exact (hjk rfl).elim

theorem selected_straightPhysical_cross_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=2)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalCrossCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairPathRetainedMatrix q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairPathRetained_valid q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (straightPhysical_sector_retained_spoke p i j))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i j)))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i)
      (straightPhysicalCenter a b ((selectedStraightPhysicalCrossCenterEquiv i hi).symm j).val)
      (straightPhysicalCenter a b ((selectedStraightPhysicalCrossCenterEquiv i hi).symm k).val)
    apply straightPhysical_sector_retained_center_edge p i
    apply (straightPhysicalCenter_lace_iff a b _ _).mpr
    have hv (j : Fin 2) : ((selectedStraightPhysicalCrossCenterEquiv i hi).symm j).val =
        straightPhysicalPortCenter (straightPhysicalEnds i j) := rfl
    simp only [hv]
    have hne : j≠k := fun h=>hjk (congrArg Sum.inr h)
    have h : ∀ (i : Fin 6) (j k : Fin 2),
        straightPhysicalSectorKind i=2 → j≠k →
        let u := straightPhysicalPortCenter (straightPhysicalEnds i j)
        let v := straightPhysicalPortCenter (straightPhysicalEnds i k)
        (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=3) ∨ (u=3 ∧ v=0) ∨ (u=2 ∧ v=3) ∨ (u=3 ∧ v=2) := by decide +kernel
    exact h i j k hi hne

/-- Every nonzero edge of the actual four-edge retained path on the
middle root exists in that original root cell with its exact labels. -/
theorem selected_straightPhysical_middle_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=3) (q x y φ : ℝ) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalMiddleCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      triplePathRetainedMatrix q x y φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (triplePathRetained_valid q x y φ).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (straightPhysical_sector_retained_spoke p i 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (straightPhysical_sector_retained_spoke p i 1))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i 0)))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i 1)))
  · fin_cases j <;> fin_cases k
    all_goals first
      | exact (hjk rfl).elim
      | rfl
      | apply False.elim
        apply hn
        apply straightPhysical_sector_retained_center_edge p i
        apply (straightPhysicalCenter_lace_iff a b _ _).mpr
        have hv (j : Fin 3) : ((selectedStraightPhysicalMiddleCenterEquiv i hi).symm j).val =
            straightPhysicalMiddleCenterIndex i j := rfl
        simp only [hv]
        fin_cases i <;> first | contradiction | decide

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- On a genuine smaller rooted sector, the strong weighted physical
zero-phase comparison implies comparison against *every* admissible
same-colour two-port exterior. The artificial star weights only modify
the actual selected center and its actual spokes, all safe vertices. -/
theorem selected_straightPhysical_same_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=1) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+alignedSamePort T).det.re := by
  apply arbitrary_same_load_of_star_comparison _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalTipCenterEquiv i hi)
    (pairStarRetainedMatrix x y d φ) (pairStarRetained_valid x y d φ hd).1
    (pairStarRetained_valid x y d φ hd).2.1
    (selected_straightPhysical_star_physical_support p i hi x y d φ hd)
  rw [pairStarRetained_phaseFree x y d φ hx hy] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
/-- A genuine shared-root sector sees its two actual opposite-colour
ports and the actual selected three-edge central path. Fine physical
path realizations yield the exact general exterior by continuity. -/
theorem selected_straightPhysical_cross_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=2) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0 ≤ T i i)
    (hskew : star (T 1 0)= -T 0 1) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+
          (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
            -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply arbitrary_opposite_load_of_path_comparison _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalCrossCenterEquiv i hi)
    (pairPathRetainedMatrix q x d e φ) (pairPathRetained_valid q x d e φ hd he).1
    (pairPathRetained_valid q x d e φ hd he).2.1
    (selected_straightPhysical_cross_physical_support p i hi q x d e φ hd he)
  rw [pairPathRetained_phaseFree q x d e φ hq.le hx] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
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
    d.α=d.b ∧ d.β=d.b ∧ 0≤d.b ∧ d.b≤t^2 := by
  dsimp only
  let D := weightedShift A r t
  let P := D⁻¹.submatrix e e
  have E : effectiveSector e z D t=gramSector P z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have H := weighted_inverse_diagonal_nonneg A r (fun i=>by linarith [hr i]) color s hA hz t (e 0)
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
  have hb := weighted_effective_all_port_bound A r hr color s hA hz t e z hm
  change (effectiveSector e z D t 0 0).re=‖effectiveSector e z D t 0 1‖ ∧
    (effectiveSector e z D t 1 1).re=‖effectiveSector e z D t 0 1‖ ∧
    0≤‖effectiveSector e z D t 0 1‖ ∧ ‖effectiveSector e z D t 0 1‖≤t^2
  refine ⟨?_,?_,norm_nonneg _,hb⟩
  · rw [E,G0,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · rw [E,G1,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidFourAdjacent

def rootAny_straightPhysicalNextSameColor {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3)
    (j : Fin 2) : {u : rootAny_straightPhysicalInterior p i // ¬u.val.2.2≠(straightPhysicalNext a b i 0).2.2} :=
  ⟨rootAny_straightPhysicalNextInside p i hi j,by
    change ¬(straightPhysicalNext a b i j).2.2≠(straightPhysicalNext a b i 0).2.2
    have H : straightPhysicalSectorKind i≠2 := by rcases hk with h|h <;> rw [h] <;> decide
    have h := (straightPhysicalNext_color a b i hi).mpr H
    fin_cases j <;> simp_all⟩

lemma rootAny_straightPhysicalNextSameColor_inj {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1) :
    Function.Injective (rootAny_straightPhysicalNextSameColor p i hi (Or.inl hk)) := by
  intro j k h
  exact rootAny_straightPhysicalNextInside_injective p i hi (Or.inl hk) (congrArg Subtype.val h)

theorem rootAny_loadedStraightPhysicalSame_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStraightPhysicalS p i θ W r t).PosSemidef ∧
      (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re
        (rootAny_loadedStraightPhysicalS p i θ W r t)).Valid (t^2) := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  exact weighted_sector_valid (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) (straightPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextSameColor p i hi (Or.inl hk)) (rootAny_straightPhysicalNextSameColor_inj p i hi hk)
    (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedStraightPhysicalCoincident_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStraightPhysicalS p i θ W r t).PosSemidef ∧
      let d := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re
        (rootAny_loadedStraightPhysicalS p i θ W r t)
      d.α=d.b ∧ d.β=d.b ∧ 0≤d.b ∧ d.b≤t^2 := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  let e := rootAny_straightPhysicalNextSameColor p i hi (Or.inr hk)
  constructor
  · exact weighted_coincident_port_sector_psd (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
      (straightPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t e (rootAny_straightPhysicalZ p i hi θ)
  · exact starCoincident_exact_mass (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
      (straightPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
      (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalNextInside_coincident p i hi hk)
      (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedStraightPhysicalCoincident_zero_shape {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    PositiveSameShape (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W r t)
      (dataOf (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W r t).det.re
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W r t)) 0 := by
  have hp := (rootAny_loadedStraightPhysicalCoincident_valid p i hi hk (fun _ _=>0) (by simp) W hW r hr t).1
  apply positive_same_shape_zero _ _ hp
  rw [rootAny_loadedStraightPhysicalS_active p i hi _ (by simp)]
  convert weighted_coincident_port_zero_cross_nonneg
    (loadedAdj (p.part i) (fun _ _=>0) W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
    (straightPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ _ (by simp) W hW _) (loadedAdj_same_color _ _ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalNextInside_coincident p i hi hk) using 1
  unfold rootAny_loadedStraightPhysicalD rootAny_straightPhysicalZ
  simp [phaseZ,loadedShift]

theorem rootAny_loadedStraightPhysicalCross_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=2)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (∀ j,0≤rootAny_loadedStraightPhysicalS p i θ W r t j j) ∧
    star (rootAny_loadedStraightPhysicalS p i θ W r t 1 0)= -rootAny_loadedStraightPhysicalS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re (rootAny_loadedStraightPhysicalS p i θ W r t)) ∧
    (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re (rootAny_loadedStraightPhysicalS p i θ W r t)).b≤t^2 := by
  have hc : (rootAny_straightPhysicalNextInside p i hi 0).val.2.2≠(rootAny_straightPhysicalNextInside p i hi 1).val.2.2 := by
    intro h
    exact (straightPhysicalNext_color a b i hi).mp h hk
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  obtain ⟨h0,h1,h2⟩ := weighted_cross_sector_valid (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _) hc
  refine ⟨h0,h1,h2,?_⟩
  exact weighted_effective_all_port_bound (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

/-- Genuine physical resolvent contraction bounds every active load
entry, including its diagonal, by t squared. -/
theorem rootAny_loadedStraightPhysical_all_entry_bound {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) (j k : Fin 2) :
    ‖rootAny_loadedStraightPhysicalS p i θ W r t j k‖≤t^2 := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  let e := rootAny_straightPhysicalNextInside p i hi
  let z := rootAny_straightPhysicalZ p i hi θ
  let D := rootAny_loadedStraightPhysicalD p i θ W r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext a b;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t j k‖≤t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) (fun l=>phaseZ_norm θ _ _) j k]
  have H := weighted_inverse_all_entry_norm_le_one (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t (e j) (e k)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one,rootAny_loadedStraightPhysicalD,loadedShift] using H'
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- After genuine four-edge physical comparison and cancellation of
the positive equal center factor, every negative-aligned PSD outside
load follows by the same exact zero-diagonal-surplus limit. -/
theorem arbitrary_negative_load_of_schur_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(1+S+tripleChainOutside q x y φ).det.re ≤
      D'*(1+S'+tripleChainOutside q x y 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply Astra2.BenzenoidOneInterior.Geometry.FluxHex.determinant_comparison_zero_diagonal_limit
  intro ε hε
  obtain ⟨q,x,y,φ,hq,hx,hy,hreal,hzero⟩ :=
    arbitrary_negative_same_load_phase_realization T hT ε hε
  have H := h q x y φ hq hx hy
  rw [hreal,hzero,←add_assoc,←add_assoc] at H
  exact H

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- All actual retained four-edge path comparisons are sufficient for
arbitrary PSD negative-aligned outside loads at the middle root. -/
theorem arbitrary_negative_load_of_retained_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(triplePathRetainedMatrix q x y φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re ≤
      D'*(triplePathRetainedMatrix q x y 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_schur_path_comparison D D' S S' _ T hT
  intro q x y φ hq hx hy
  have H := h q x y φ hq hx hy
  rw [triplePathRetained_det,triplePathRetained_det] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0 < 1+2*q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+2*q^2)*(1+S+tripleChainOutside q x y φ).det.re) := by ring
    _ ≤ D'*((1+2*q^2)*(1+S'+tripleChainOutside q x y 0).det.re) := H
    _ = _ := by ring

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem selected_straightPhysical_middle_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=3) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_retained_path_comparison _ _ _ _ _ T hT
  intro q x y φ hq hx hy
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalMiddleCenterEquiv i hi)
    (triplePathRetainedMatrix q x y φ) (triplePathRetained_valid q x y φ).1
    (triplePathRetained_valid q x y φ).2.1
    (selected_straightPhysical_middle_physical_support p i hi q x y φ)
  rw [triplePathRetained_phaseFree q x y φ hq hx hy] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- All six real exterior sectors have the exact physical load
signature and normalized modulus bounds. Only the same-colour
distinct endpoints supply PSD gaps and half bounds. -/
theorem straightPhysical_sector_real_data {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex→ℝ) (hr : ∀ u,1≤r u) (t : ℝ) (i : Fin 6) :
    let T := rootAny_loadedStraightPhysicalS p i θ W r t
    let q := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re T
    AnyPhysicalLoadValid (fun j=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2) T ∧
    PathPortBounds (t^2) q ∧
    (straightPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (straightPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2) := by
  let T := rootAny_loadedStraightPhysicalS p i θ W r t
  let q := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re T
  let c (j : Fin 2) := (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  change AnyPhysicalLoadValid c T ∧ PathPortBounds (t^2) q ∧
    (straightPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (straightPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2)
  have hc : c 0=c 1 ↔ straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 :=
    straightPhysicalSectorRetained_colour a b i
  have hb (hi : straightPhysicalActive i) (j l : Fin 2) : ‖T j l‖≤t^2 :=
    rootAny_loadedStraightPhysical_all_entry_bound p i hi θ hθ W hW r hr t j l
  have ha (hi : straightPhysicalActive i) : q.α≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 0 0))
  have hβ (hi : straightPhysicalActive i) : q.β≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 1 1))
  have hkall : ∀ j : Fin 6,straightPhysicalSectorKind j=0∨straightPhysicalSectorKind j=1∨
      straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
  rcases hkall i with hk|hk|hk|hk
  · fin_cases i <;> simp [straightPhysicalSectorKind] at hk
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedStraightPhysicalSame_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inl hk)) hp,
      pathPortBounds_of_same (t^2) q hq (sq_nonneg t) (ha hi) (hβ hi),
      fun _=>hq,fun h=>False.elim ((by decide : (1:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hd,hsk,hq,hb'⟩ := rootAny_loadedStraightPhysicalCross_valid p i hi hk θ hθ W hW r hr t
    have he : c 0≠c 1 := by
      intro h;rcases hc.mp h with e|e <;> rw [hk] at e <;> contradiction
    exact ⟨anyPhysicalLoad_of_cross c T he ⟨hd,hsk⟩,
      pathPortBounds_of_cross (t^2) q hq (ha hi) (hβ hi) hb',
      fun h=>False.elim ((by decide : (2:Fin 4)≠1) (hk.symm.trans h)),
      fun h=>False.elim ((by decide : (2:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedStraightPhysicalCoincident_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inr hk)) hp,
      pathPortBounds_of_coincident (t^2) q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2,
      fun h=>False.elim ((by decide : (3:Fin 4)≠1) (hk.symm.trans h)),fun _=>hq⟩

/-- Genuine original weighted comparison for any closed four-center
straight core, conditional only on the exact scalar determinant
inequality, using strongly weighted smaller-body comparisons. -/
theorem good_loaded_selected_straightPhysical_join_conditional {H : Finset Cell}
    (hAlign : straightPhysicalScalarAlignClaim) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 4) : cellsOf (straightPhysicalCenter a b k)⊆H :=
    straightPhysical_center_full hC k
  have protect (A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (straightPhysicalCenter a b k)) ∧
        ∀ k,unloadedAt A R (straightPhysicalPort a b k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : straightPhysicalCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := straightPhysicalPort_is_center_terminal a b k
      rw [hj]
      have hk := hfull (straightPhysicalPortCenter k)
      generalize he : straightPhysicalCenter a b (straightPhysicalPortCenter k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 6) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 6) (u : Vertex) (hu' : u∈straightPhysicalGlobalSet a b) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hu'
    exact straightPhysical_sector_protected_safe hC p i k
  let ψ := straightPhysicalTreePhase a b θ
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (straightPhysicalTreePotential a b θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hgC := straightPhysicalTreePhase_center_zero a b θ hθ
  have hgP := straightPhysicalTreePhase_port_zero a b θ
  have hr' (u : Vertex) : 1≤r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hle u v)
  have hpos (φ : Vertex→Vertex→ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←loadedShift_pairGauge_det H θ W r (straightPhysicalTreePotential a b θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖≤‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    rootAny_loaded_straightPhysical_full_det_factorization p ψ hψ W hW r hr hc hm t,
    rootAny_loaded_straightPhysical_full_det_factorization p θ₀ hθ₀ W' hW' r' hr' hc' hm' t]
  let S (i : Fin 6) := rootAny_loadedStraightPhysicalS p i ψ W r t
  let S' (i : Fin 6) := rootAny_loadedStraightPhysicalS p i θ₀ W' r' t
  let e (i : Fin 6) := (rootAny_loadedStraightPhysicalD p i ψ W r t).det.re
  let e' (i : Fin 6) := (rootAny_loadedStraightPhysicalD p i θ₀ W' r' t).det.re
  let col (i : Fin 6) (j : Fin 2) := (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hcol (i : Fin 6) : col i 0=col i 1 ↔ straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 :=
    straightPhysicalSectorRetained_colour a b i
  have he (i : Fin 6) : 0<e i :=
    (RCLike.pos_iff.mp (rootAny_loadedStraightPhysicalD_pos p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 6) : 0<e' i :=
    (RCLike.pos_iff.mp (rootAny_loadedStraightPhysicalD_pos p i θ₀ hθ₀ W' hW' r' hr' t)).1
  have hdata (i : Fin 6) := straightPhysical_sector_real_data hC p hpart ψ hψ W hW r hr t i
  have hdata' (i : Fin 6) := straightPhysical_sector_real_data hC p hpart θ₀ hθ₀ W' hW' r' hr' t i
  have hS (i : Fin 6) : AnyPhysicalLoadValid (col i) (S i) := (hdata i).1
  have hS' (i : Fin 6) : AnyPhysicalLoadValid (col i) (S' i) := (hdata' i).1
  have hv0 := (hdata' 0).2.2.1 (by decide)
  have hv1 := (hdata' 5).2.2.1 (by decide)
  have hzero : straightPhysicalSectorShapes S' (fun i=>dataOf (e' i) (S' i)) 0 := by
    intro i
    by_cases h1 : straightPhysicalSectorKind i=1
    · simp only [h1,if_true]
      have hpsd := anyPhysicalLoad_same_psd (col i) _ (hS' i) ((hcol i).mpr (Or.inl h1))
      apply same_shape_of_self_load_compare (e' i) (he' i) (S' i) hpsd
      intro T hT
      exact selected_straightPhysical_same_load_compare p i h1 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
        (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
        (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
    · by_cases h2 : straightPhysicalSectorKind i=2
      · simp only [h1,h2,if_false,if_true]
        have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩ := anyPhysicalLoad_cross_skew (col i) _ (hS' i) hncol
        apply cross_shape_of_self_load_compare (e' i) (he' i) (S' i) hdiag hskew
        exact selected_straightPhysical_cross_load_compare p i h2 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
          (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
          (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht (S' i) hdiag hskew
      · by_cases h3 : straightPhysicalSectorKind i=3
        · simp only [h1,h2,h3,if_false,if_true]
          have hi : straightPhysicalActive i := by rw [straightPhysicalActive,h3];decide
          exact rootAny_loadedStraightPhysicalCoincident_zero_shape p i hi h3 W' hW' r' hr' t
        · simp only [h1,h2,h3,if_false]
          have hk : ∀ j : Fin 6,straightPhysicalSectorKind j=1∨straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
          rcases hk i with h|h|h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (h3 h).elim
  have hmid (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (col i) T) :
      e i*(1+S i+T).det.re≤e' i*(1+S' i+anyRetainedAlignedOutside (straightPhysicalSectorKind i) T).det.re := by
    by_cases h1 : straightPhysicalSectorKind i=1
    · have hT' := anyPhysicalLoad_same_psd (col i) T hT ((hcol i).mpr (Or.inl h1))
      simpa [anyRetainedAlignedOutside,h1] using selected_straightPhysical_same_load_compare p i h1
        (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
        (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
    · by_cases h2 : straightPhysicalSectorKind i=2
      · have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩:=anyPhysicalLoad_cross_skew (col i) _ hT hncol
        simpa [anyRetainedAlignedOutside,h2,alignedOppositePort] using selected_straightPhysical_cross_load_compare p i h2
          (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hdiag hskew
      · by_cases h3 : straightPhysicalSectorKind i=3
        · have hT' := anyPhysicalLoad_same_psd (col i) T hT ((hcol i).mpr (Or.inr h3))
          simpa [anyRetainedAlignedOutside,h3] using selected_straightPhysical_middle_load_compare p i h3
            (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
            (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
        · have hk : ∀ j : Fin 6,straightPhysicalSectorKind j=1∨straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
          rcases hk i with h|h|h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (h3 h).elim
  have H := straightPhysical_compare_all_loaded_conditional hAlign hC ψ hψ hgC hgP t ht e e' S S' hS hS'
    (fun i=>(he i).le) (fun i=>(he' i).le) (fun i=>(hdata' i).2.1)
    hv0.2.2.2.2.1 hv1.2.2.2.2.1 hv0.2.2.2.2.2.2.2 hv1.2.2.2.2.2.2.2
    (fun i hi=>⟨((hdata' i).2.2.2 hi).1,((hdata' i).2.2.2 hi).2.1⟩) hzero hmid
  have hprod (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      ∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i ϕ A R t).det =
        ((∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (rootAny_loadedStraightPhysicalD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end ClusterBaseA
