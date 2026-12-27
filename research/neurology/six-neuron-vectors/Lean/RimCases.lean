import Rim
import Sunflower
import BasicCases

/-! Two applications of Mohammed's Rim rule. Roles and applications from
the Rim-rule archive, cases FiveFac681 and SixFac1562. -/

namespace NeuralPoly
open Set
noncomputable section

def RimTest (C : Code) (i j k l m p : Word) : Prop :=
  (∀ w ∈ C, i ⊆ w → m ⊆ w → ¬j ⊆ w → k ⊆ w) ∧
  (∀ w ∈ C, j ⊆ w → m ⊆ w → ¬i ⊆ w → l ⊆ w) ∧
  (trunk C k ∩ trunk C l).Nonempty ∧
  trunk C k ∩ trunk C l ∩ trunk C m = ∅ ∧
  (∃ w ∈ C, i ⊆ w ∧ m ⊆ w ∧ p ⊆ w ∧ ¬j ⊆ w) ∧
  (∃ w ∈ C, j ⊆ w ∧ m ⊆ w ∧ p ⊆ w) ∧
  (∃ w ∈ C, i ⊆ w ∧ j ⊆ w ∧ m ⊆ w) ∧
  (∀ w ∈ C, i ⊆ w → j ⊆ w → k ⊆ w → m ⊆ w → p ⊆ w → False)

set_option synthInstance.maxSize 2048 in
instance (C : Code) (i j k l m p : Word) : Decidable (RimTest C i j k l m p) := by
  unfold RimTest
  infer_instance

theorem rim_exclusion {C : Code} {i j k l m p : Word} (ht : RimTest C i j k l m p) :
    ∀ d, ¬ OpenAt C d := by
  rintro d ⟨U,hr,hv⟩
  obtain ⟨h₁,h₂,h₃,h₄,⟨a,ha,ai,am,ap,aj⟩,⟨b,hb,bj,bm,bp⟩,⟨z,hz,zi,zj,zm⟩,hf⟩ := ht
  obtain ⟨x,hx⟩ := (hr a).mp ha
  obtain ⟨y,hy⟩ := (hr b).mp hb
  obtain ⟨u,hu⟩ := (hr z).mp hz
  have o := common_op fun r => (hv r).1
  have c := common_cv fun r => (hv r).2
  refine rim_rule (o i) (o j) (o k) (o l) (o m) (o p)
    (c i) (c j) (c k) (c l) (c m) (c p) ?_ ?_
    (pair_hit hr h₃) (triple_avoid hr h₄)
    ⟨x,(ClosedCode.in_region hx i).mpr ai,(ClosedCode.in_region hx m).mpr am,
      (ClosedCode.in_region hx p).mpr ap,fun h => aj ((ClosedCode.in_region hx j).mp h)⟩
    ⟨y,⟨(ClosedCode.in_region hy j).mpr bj,(ClosedCode.in_region hy m).mpr bm⟩,
      (ClosedCode.in_region hy p).mpr bp⟩
    ⟨u,⟨(ClosedCode.in_region hu i).mpr zi,(ClosedCode.in_region hu j).mpr zj⟩,
      (ClosedCode.in_region hu m).mpr zm⟩ ?_
  · intro v
    obtain ⟨w,hw,h⟩ := ClosedCode.word_at hr v
    simp only [common,ClosedCode.in_region h]
    exact h₁ w hw
  · intro v
    obtain ⟨w,hw,h⟩ := ClosedCode.word_at hr v
    simp only [common,ClosedCode.in_region h]
    exact h₂ w hw
  · intro v
    obtain ⟨w,hw,h⟩ := ClosedCode.word_at hr v
    simp only [common,ClosedCode.in_region h]
    exact hf w hw

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem noOpenB24 : ∀ d, ¬ OpenAt codeB24 d :=
  rim_exclusion (i:={1}) (j:={2}) (k:={5}) (l:={3}) (m:={0}) (p:={4}) (by decide +kernel)

theorem noOpenB27 : ∀ d, ¬ OpenAt codeB27 d :=
  rim_exclusion (i:={0}) (j:={2}) (k:={1}) (l:={4}) (m:={3}) (p:={5}) (by decide +kernel)

theorem minimumB24 : VectorIs codeB24 ⊤ ⊤ ⊤ :=
  vector_none noOpenB24 noClosedB24

theorem minimumB27 : VectorIs codeB27 ⊤ ⊤ ⊤ :=
  vector_none noOpenB27 noClosedB27

end
end NeuralPoly
