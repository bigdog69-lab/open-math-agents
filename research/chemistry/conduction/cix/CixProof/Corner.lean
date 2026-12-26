import CixProof.Five
namespace Conduct
open SimpleGraph Finset Matrix
/-! # The two spare neighbours of a negative corner -/
set_option maxHeartbeats 1500000 in
theorem corner_algebra (ax ay bx' by' xy : Prop)
    [Decidable ax] [Decidable ay] [Decidable bx'] [Decidable by'] [Decidable xy]
    (p a b x y t : ℚ) (pn : p < 0) (an : a ≠ 0) (xn : x ≠ 0) (yn : y ≠ 0)
    (total : p + a + b + x + y = 1) (he : a + b = t)
    (ha : p + (if ax then x else 0) + (if ay then y else 0) = t)
    (hb : p + (if bx' then x else 0) + (if by' then y else 0) = t)
    (hx : (if ax then a else 0) + (if bx' then b else 0) + (if xy then y else 0) = t)
    (hy : (if ay then a else 0) + (if by' then b else 0) + (if xy then x else 0) = t) :
    (ax ∨ ay) ∧ (ax ↔ bx') ∧ (ay ↔ by') := by
  split_ifs at ha hb hx hy <;>
    first | linarith | exact (an (by linarith)).elim | exact (xn (by linarith)).elim
          | exact (yn (by linarith)).elim | exact ⟨by tauto,by tauto,by tauto⟩

end Conduct
