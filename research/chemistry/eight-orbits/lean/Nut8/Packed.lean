import Nut8.Check
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word operations in the search

The two row totals change at distinct endpoints, the single row
total changes once on the diagonal. Every digit write is bounded
beforehand, precluding carries to a neighboring digit.
-/
namespace EightOrbits.Check

def digit (k w i : ℕ) := w / k^i % k

theorem update (k w i j v : ℕ) (hk : 0 < k) (h : digit k w i + v < k) :
    digit k (w + v*k^i) j = digit k w j + if j = i then v else 0 := by
  have hp : 0 < k^i := by positivity
  unfold digit at *
  by_cases he : j = i
  · subst j
    rw [if_pos rfl,Nat.add_mul_div_right _ _ hp, ← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
  rw [if_neg he,add_zero]
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have hd : k^j * k ∣ k^i := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ hlt
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self w,
        ← Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ hd]
  · have hm : (w+v*k^i) / k^(i+1) = w / k^(i+1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul w,
          Nat.add_mul_div_right _ _ hp]
      have hx : w / k^i + v = (w / k^i % k + v) + (w / k^i / k)*k := by
        rw [add_right_comm, Nat.mod_add_div']
      rw [hx, Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt h,zero_add]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hlt)
    rw [ha, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul w, hm]

theorem used_eq (u i : ℕ) : used u i = digit 4 u i := by
  change ((u >>> (2*i)) &&& (2^2-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem addU_eq (u i w : ℕ) : addU u i w = u + w * 4^i := by
  change u + (w <<< (2*i)) = _
  rw [Nat.shiftLeft_eq, pow_mul]
  rfl

theorem used_addU (u i w k : ℕ) (h : used u i + w < 4) :
    used (addU u i w) k = used u k + if k = i then w else 0 := by
  rw [used_eq] at h
  rw [addU_eq, used_eq, used_eq]
  exact update 4 u i k w (by decide) h

theorem used_putU (u i j w k : ℕ) (hi : used u i + w < 4) (hj : used u j + w < 4) :
    used (putU u i j w) k = used u k + if k = i ∨ k = j then w else 0 := by
  simp only [putU, Nat.beq_eq]
  by_cases he : i=j
  · subst j
    simpa using used_addU u i w k hi
  have hp : used (addU u i w) j + w < 4 := by rw [used_addU _ _ _ _ hi, if_neg (Ne.symm he),add_zero]; exact hj
  rw [if_neg he, used_addU _ _ _ _ hp, used_addU _ _ _ _ hi]
  split_ifs <;> omega

theorem getB_eq (b i j : ℕ) : getB b i j = digit 8 b (8*i+j) := by
  change ((b >>> (3*(8*i+j))) &&& (2^3-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem addB_eq (b i j v : ℕ) : addB b i j v = b + v * 8^(8*i+j) := by
  change b + (v <<< (3*(8*i+j))) = _
  rw [Nat.shiftLeft_eq, pow_mul]
  rfl

theorem get_addB (b i j v k l : ℕ) (hj : j < 8) (hl : l < 8)
    (h : getB b i j + v < 8) :
    getB (addB b i j v) k l = getB b k l + if k = i ∧ l = j then v else 0 := by
  rw [getB_eq] at h
  rw [addB_eq, getB_eq, getB_eq, update _ _ _ _ _ (by decide) h]
  split_ifs <;> omega

theorem get_putB (b i j v k l : ℕ) (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (h1 : getB b i j = 0) (h2 : getB b j i = 0) (hv : v < 8) :
    getB (putB b i j v) k l =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then v else getB b k l := by
  have ha : getB b i j + v < 8 := by omega
  simp only [putB, Nat.beq_eq]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,get_addB _ _ _ _ _ _ hi hl ha]
    split_ifs <;> grind
  have hp : getB (addB b i j v) j i + v < 8 := by
    rw [get_addB _ _ _ _ _ _ hj hi ha, if_neg (by omega)]
    omega
  rw [if_neg he, get_addB _ _ _ _ _ _ hi hl hp, get_addB _ _ _ _ _ _ hj hl ha]
  split_ifs <;> grind

end EightOrbits.Check
