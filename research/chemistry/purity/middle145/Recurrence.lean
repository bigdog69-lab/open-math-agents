import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring


namespace StablePack

def lane : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | _, _, 0 => 0
  | B, f, r+1 => (B:ℤ)*lane B f r + f r


def jump (B h i : ℕ) (V M : ℤ) : ℤ :=
  ((B+1:ℕ):ℤ)*M-(((2*i+h+1)*B:ℕ):ℤ)*V

def head (B h i : ℕ) (V N : ℤ) : ℤ :=
  ((B+1:ℕ):ℤ)*V+((((2*i+h+2:ℕ):ℤ)*N)/(((i+1)*(h+i+1):ℕ):ℤ))

def judge (B k i T : ℕ) (G V : ℤ) : Bool :=
  let v : ℤ := (B^k:ℕ)
  let top : ℤ := (B^(k+1):ℕ)
  let col : ℤ := (((B+1)^(k-i):ℕ):ℤ)*V
  decide ((2*(G*col - T*v)+v) % (2*top) < top)

def loop (B k S x : ℕ) (G : ℤ) : ℕ → ℕ → ℤ → ℤ → Bool
| 0,_,_,_ => true
| n+1,i,a,b => (if x=k ∧ i%2 ≠ x%2 then true else
    judge B k i (if x=k ∧ i=k then S else 0) G a) &&
    let m := jump B (k-x) i a b
    loop B k S x G n (i+1) (head B (k-x) i a m) m

def line (B k S x : ℕ) (g : ℕ → ℤ) : Bool :=
  loop B k S x (lane B g (k+1)) (k+1) 0 1 0

open Finset

def D (a b : ℕ) (z : ℤ) : ℤ :=
  ∑ r ∈ range (a+1), (a.choose r:ℤ) * b.choose r * z^r

def M (a b : ℕ) (z : ℤ) : ℤ :=
  ∑ r ∈ range (a+1), (r:ℤ) * ((a.choose r:ℤ) * b.choose r * z^r)

lemma mult (n r : ℕ) : ((n:ℤ)+1)*n.choose r = ((n+1).choose (r+1):ℤ)*(r+1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq n r

lemma m_local (a b r : ℕ) :
    ((r:ℤ)+1) * (((a+1).choose (r+1):ℤ)*(b+1).choose (r+1)) =
      ((r:ℤ)+1)*((a.choose (r+1):ℤ)*b.choose (r+1))+
        ((a:ℤ)+b+1-r)*((a.choose r:ℤ)*b.choose r) := by
  have hx := mult a r
  have hy := mult b r
  rw [Nat.choose_succ_succ', Nat.cast_add] at hx hy
  rw [Nat.choose_succ_succ',Nat.choose_succ_succ']
  push_cast
  linear_combination - (b.choose r:ℤ)*hx - (a.choose r:ℤ)*hy

lemma d_local (a b r : ℕ) :
    ((a:ℤ)+1)*(b+1)*(((a+1).choose (r+1):ℤ)*(b+1).choose (r+1) -
      (a.choose (r+1):ℤ)*b.choose (r+1)+(a.choose r:ℤ)*b.choose r) =
      ((a:ℤ)+b+2)*((r:ℤ)+1)*(((a+1).choose (r+1):ℤ)*(b+1).choose (r+1)) := by
  have hx := mult a r
  have hy := mult b r
  rw [Nat.choose_succ_succ', Nat.cast_add] at hx hy
  rw [Nat.choose_succ_succ',Nat.choose_succ_succ']
  push_cast
  linear_combination ((b:ℤ)+1)*((b.choose r:ℤ)+b.choose (r+1))*hx +
    ((a:ℤ)+1)*((a.choose r:ℤ)+a.choose (r+1))*hy

lemma m_step (a b : ℕ) (z : ℤ) :
    M (a+1) (b+1) z = (1-z)*M a b z + ((a:ℤ)+b+1)*z*D a b z := by
  have e : M a b z = ∑ r ∈ range (a+1),
      ((r:ℤ)+1) * ((a.choose (r+1):ℤ)*b.choose (r+1)*z^(r+1)) := by
    unfold M
    let h0 (r : ℕ) : ℤ := (r:ℤ) * ((a.choose r:ℤ)*b.choose r*z^r)
    have h := Finset.sum_range_succ' h0 (a+1)
    rw [sum_range_succ h0] at h
    simpa [h0,Nat.choose_succ_self] using h
  conv_lhs => unfold M; rw [sum_range_succ']
  rw [sub_mul,one_mul]
  nth_rw 1 [e]
  simp only [M,D,Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro r _
  push_cast
  linear_combination z^(r+1) * m_local a b r


lemma d_step (a b : ℕ) (z : ℤ) :
    ((a:ℤ)+1)*(b+1)*(D (a+1) (b+1) z-(1-z)*D a b z) =
      ((a:ℤ)+b+2)*M (a+1) (b+1) z := by
  have e : D a b z = (∑ r ∈ range (a+1),
      (a.choose (r+1):ℤ)*b.choose (r+1)*z^(r+1))+1 := by
    let g (r : ℕ) : ℤ := (a.choose r:ℤ)*b.choose r*z^r
    have h := Finset.sum_range_succ' g (a+1)
    rw [sum_range_succ g] at h
    simpa only [g,D,Nat.choose_zero_right,Nat.choose_succ_self,Nat.cast_one,
      Nat.cast_zero,zero_mul,one_mul,pow_zero,add_zero] using h
  unfold M
  rw [sum_range_succ']
  have e2 : D (a+1) (b+1) z = (∑ r ∈ range (a+1),
      ((a+1).choose (r+1):ℤ)*(b+1).choose (r+1)*z^(r+1))+1 := by
    unfold D
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero]
  rw [e2,sub_mul,one_mul]
  nth_rw 1 [e]
  have join (x y t : ℤ) : x+1-(y+1-t) = x-y+t := by ring
  rw [join]
  simp only [D,Nat.cast_zero,zero_mul,add_zero,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro r _
  push_cast
  linear_combination z^(r+1) * d_local a b r

lemma jump_value (B h i : ℕ) :
    jump B h i (D i (h+i) (-B)) (M i (h+i) (-B)) =
      M (i+1) (h+(i+1)) (-B) := by
  rw [← Nat.add_assoc h, m_step]
  unfold jump
  push_cast
  ring

lemma head_value (B h i : ℕ) :
    head B h i (D i (h+i) (-B)) (M (i+1) (h+(i+1)) (-B)) =
      D (i+1) (h+(i+1)) (-B) := by
  rw [←Nat.add_assoc h]
  have h0 := d_step i (h+i) (-B)
  have hn : (((i+1)*(h+i+1):ℕ):ℤ) ≠ 0 := by positivity
  have he : ((2*i+h+2:ℕ):ℤ)*M (i+1) (h+i+1) (-B) =
      (((i+1)*(h+i+1):ℕ):ℤ)*(D (i+1) (h+i+1) (-B) - ((B+1:ℕ):ℤ) * D i (h+i) (-B)) := by
    push_cast at h0 ⊢
    linear_combination -h0
  unfold head
  rw [he, Int.mul_ediv_cancel_left _ hn]
  ring

end StablePack
