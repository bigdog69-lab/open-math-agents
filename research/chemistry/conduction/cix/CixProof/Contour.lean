import CixProof.Five
namespace Conduct
open SimpleGraph Finset

set_option maxHeartbeats 6500000 in
theorem five_pattern (ad bc bd ae be ce de : Prop)
    [Decidable ad] [Decidable bc] [Decidable bd] [Decidable ae]
    [Decidable be] [Decidable ce] [Decidable de]
    (a b c d e : ℚ) (pa : 0 < a) (pb : 0 < b) (nc : c < 0) (nd : d < 0)
    (_ne : e ≠ 0) (total : a + b + c + d + e = 1)
    (ha : b + c + (if ad then d else 0) + (if ae then e else 0) = 0)
    (hb : a + (if bc then c else 0) + (if bd then d else 0) + (if be then e else 0) = 0)
    (hc : a + (if bc then b else 0) + d + (if ce then e else 0) = 0)
    (hd : (if ad then a else 0) + (if bd then b else 0) + c + (if de then e else 0) = 0)
    (he : (if ae then a else 0) + (if be then b else 0) +
      (if ce then c else 0) + (if de then d else 0) = 0) :
    ¬ ad ∧ ¬ bc ∧ bd ∧ ¬ ae ∧ ¬ be ∧ ¬ ce ∧ ¬ de := by
  split_ifs at ha hb hc hd he <;> first | linarith | exact ⟨by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption⟩

end Conduct
