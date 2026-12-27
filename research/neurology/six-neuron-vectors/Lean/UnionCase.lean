import TwoUnions
import PetalCases

/-! A.3 (7) is not closed planar. -/
namespace NeuralPoly
open Set

variable {E : Type*} {U : Label → Set E} {C : Code}

theorem union_same {a b c : Word} (hr : Realizes U C)
    (h : trunk C a ∪ trunk C b = trunk C c) :
    common U a ∪ common U b = common U c := by
  ext x
  obtain ⟨w,_,hw⟩ := at_pattern hr x
  simp only [mem_union,hw,← Finset.mem_union,h]

theorem extra_point {a b : Word} (hr : Realizes U C)
    (h : (trunk C b \ trunk C a).Nonempty) :
    (common U b \ (common U a ∩ common U b)).Nonempty := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨wb,na⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨wc,bw⟩ := trunk_iff.mp wb
  obtain ⟨x,hx⟩ := (hr w).mp wc
  exact ⟨x,(ClosedCode.in_region hx b).mpr bw,
    fun h' => na (trunk_iff.mpr ⟨wc,(ClosedCode.in_region hx a).mp h'.1⟩)⟩

theorem closedA37 : ∀ d, ClosedAt codeA37 d → 3 ≤ d := by
  rintro d ⟨U,hr,hv⟩
  have c := common_cl fun i => (hv i).1
  have v := common_cv fun i => (hv i).2
  have e₁ := union_same (a:={3,4}) (b:={3,5}) (c:={3}) hr (by decide +kernel)
  have e₂ := union_same (a:={4,5}) (b:={3,5}) (c:={5}) hr (by decide +kernel)
  exact two_unions (c {3,4}) (c {3,5}) (c {4,5}) (v _) (v _) (v _) (v {2}) (v {0})
    (by rw [e₁]; exact v _) (by rw [e₂]; exact v _) rfl
    (pair_same hr (by decide +kernel)) (pair_same hr (by decide +kernel))
    (pair_same hr (by decide +kernel)) (pair_same hr (by decide +kernel))
    (pair_hit hr (by decide +kernel)) (triple_avoid hr (by decide +kernel))
    (extra_point hr (by decide +kernel))
    (pair_hit hr (by decide +kernel)) (pair_hit hr (by decide +kernel))
    (pair_hit hr (by decide +kernel))

theorem minimumA37 : VectorIs codeA37 3 3 3 :=
  vector_finite jointA37 jointA37.both.2 petalsA37 closedA37

end NeuralPoly
