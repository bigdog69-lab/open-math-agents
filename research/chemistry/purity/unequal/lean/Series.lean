import Quick

/-! A three-term recurrence for the signed Johnson eigenvalues.
One integer division per new coefficient replaces the alternating sum. -/

namespace FermionOffset.Series
open Finset FermionOffset.Fast

def u (i q r : ℕ) : ℤ := (-1 : ℤ)^r * i.choose r * q.choose r
def v (p s : ℕ) : ℤ := p.choose s
def W (p i q b r : ℕ) : ℤ := u i q r * v p (b-r)
def H (p i q b : ℕ) : ℤ := ∑ r ∈ range (b+1), W p i q b r
def M (p i q b : ℕ) : ℤ := ∑ r ∈ range (b+1), (b-r:ℕ) * W p i q b r

def mid (p i q b : ℤ) : ℤ := p - i*q + b*(i+q+2*p-2*b)
def left (p i q b : ℤ) : ℤ := (p+i-b)*(p+q-b)

lemma v_next (p r : ℕ) : ((r:ℤ)+1)*v p (r+1) = ((p:ℤ)-r)*v p r := by
  have h := Nat.add_one_mul_choose_eq p r
  rw [Nat.choose_succ_succ'] at h
  have H := congrArg (fun t : ℕ => (t:ℤ)) h
  dsimp at H
  unfold v
  linear_combination -H

lemma u_next (i q r : ℕ) : ((r:ℤ)+1)^2*u i q (r+1) =
    - ((i:ℤ)-r) * ((q:ℤ)-r) * u i q r := by
  have hv := v_next i r
  have hv' := v_next q r
  unfold v at hv hv'
  unfold u
  rw [pow_succ]
  calc
    _ = -( (-1:ℤ)^r) * (((r:ℤ)+1) * i.choose (r+1)) *
          (((r:ℤ)+1) * q.choose (r+1)) := by ring
    _ = _ := by rw [hv, hv']; ring

lemma right_step (p i q b r : ℕ) (hr : r ≤ b) :
    (↑(b+1-r:ℕ):ℤ)*W p i q (b+1) r =
      ((p:ℤ)-(b-r:ℕ))*W p i q b r := by
  rw [show b+1-r = (b-r)+1 by omega]
  unfold W
  rw [show b+1-r = (b-r)+1 by omega, Nat.cast_add, Nat.cast_one]
  rw [mul_left_comm, v_next]
  ring

lemma left_step (p i q b r : ℕ) :
    ((r:ℤ)+1)^2*W p i q (b+1) (r+1) =
      - ((i:ℤ)-r) * ((q:ℤ)-r) * W p i q b r := by
  unfold W
  rw [Nat.add_sub_add_right, ← mul_assoc, u_next]
  ring

lemma m_step (p i q b : ℕ) :
    M p i q (b+1) = ∑ r ∈ range (b+1), ((p:ℤ)-(b-r:ℕ))*W p i q b r := by
  unfold M
  rw [sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  exact sum_congr rfl fun r hr => right_step p i q b r (Nat.le_of_lt_succ (mem_range.mp hr))

lemma split_squares (p i q b : ℕ) :
    ((b:ℤ)+1)^2*H p i q (b+1) = ∑ r ∈ range (b+1),
       (- ((i:ℤ)-r) * ((q:ℤ)-r) + (2*(r:ℤ)+(b-r:ℕ)+1)*((p:ℤ)-(b-r:ℕ)))*W p i q b r := by
  let T := fun r => W p i q (b+1) r
  let A := fun r : ℕ => (r:ℤ)^2 * T r
  let B := fun r : ℕ => (2*(r:ℤ)+(b+1-r:ℕ)) * ((↑(b+1-r:ℕ):ℤ)*T r)
  have h : ((b:ℤ)+1)^2*H p i q (b+1) =
      (∑ r ∈ range (b+1+1), A r) + (∑ r ∈ range (b+1+1), B r) := by
    rw [H, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    have t := Nat.le_of_lt_succ (mem_range.mp hr)
    dsimp [A,B,T]
    rw [Nat.cast_sub t]
    push_cast
    ring
  have ha : A 0 = 0 := by simp [A]
  have hb : B (b+1) = 0 := by simp [B]
  rw [h, sum_range_succ' A, sum_range_succ B, ha, hb, add_zero, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have t := Nat.le_of_lt_succ (mem_range.mp hr)
  dsimp [A,B,T]
  rw [left_step, right_step _ _ _ _ _ t]
  rw [show b+1-r = (b-r)+1 by omega]
  push_cast
  ring

lemma sum_balance (p i q b : ℕ) : ((b:ℤ)+1)^2*H p i q (b+1) =
    mid p i q b * H p i q b + ((b:ℤ)^2*H p i q b -
       ((p:ℤ)+i+q+1)*M p i q b) := by
  rw [split_squares, H, M, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have t := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [Nat.cast_sub t, mid]
  ring

lemma prior (p i q b : ℕ) :
    ((b:ℤ)+1)^2*H p i q (b+1) - ((p:ℤ)+i+q+1)*M p i q (b+1) =
     -left p i q b * H p i q b := by
  rw [split_squares, m_step, H, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  have t := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [Nat.cast_sub t, left]
  ring

lemma H_zero (p i q : ℕ) : H p i q 0 = 1 := by
  simp [H,W,u,v]

lemma H_one (p i q : ℕ) : H p i q 1 = (p:ℤ) - i*q := by
  have hm : M p i q 0 = 0 := by simp [M]
  have h := sum_balance p i q 0
  simp only [Nat.cast_zero, zero_add, one_pow, one_mul, mul_one, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_mul, H_zero, hm, mul_zero, sub_zero, add_zero, mid] at h
  exact h

theorem recurrence (p i q b : ℕ) :
    ((b:ℤ)+2)^2*H p i q (b+2) =
      mid p i q ((b:ℤ)+1) * H p i q (b+1) -
      left p i q b * H p i q b := by
  have h := sum_balance p i q (b+1)
  rw [Nat.cast_add,Nat.cast_one,prior] at h
  rw [show (b:ℤ)+2 = b+1+1 by ring,h]
  ring

def divide (p i q b : ℕ) (x y : ℤ) : ℤ :=
  (mid p i q ((b:ℤ)+1) * y - left p i q b * x) / ((b:ℤ)+2)^2

lemma divide_ok (p i q b : ℕ) :
    divide p i q b (H p i q b) (H p i q (b+1)) = H p i q (b+2) := by
  rw [divide, ← recurrence]
  have h : ((b:ℤ)+2)^2 ≠ 0 := by positivity
  exact Int.ediv_eq_of_eq_mul_right h rfl

lemma H_coeff (k a c i b : ℕ) (hb : b ≤ k) :
    H (k-i) i (a-c+i) b = coeff k a c i b := by
  rw [coeff, sigma_correct]
  let g : ℕ → ℤ := fun r =>
    if r ≤ b ∧ r ≤ i ∧ b-r ≤ k-i then
      (-1:ℤ)^r * bin i r * bin (a-c+i) r * bin (k-i) (b-r) else 0
  change H (k-i) i (a-c+i) b = ∑ r : Fin (k+1), g r.val
  rw [Fin.sum_univ_eq_sum_range g]
  have cut : ∑ r ∈ range (b+1), g r = ∑ r ∈ range (k+1), g r := by
    apply sum_subset (range_mono (Nat.add_le_add_right hb 1))
    intro r _ hr
    have h : ¬ r ≤ b := by simpa [mem_range, Nat.lt_succ_iff] using hr
    simp [g,h]
  rw [← cut,H]
  apply sum_congr rfl
  intro r hr
  have h := Nat.le_of_lt_succ (mem_range.mp hr)
  by_cases x : r ≤ i
  · by_cases y : b-r ≤ k-i
    · simp only [g,if_pos (show r ≤ b ∧ r ≤ i ∧ b-r ≤ k-i from ⟨h,x,y⟩),W,u,v,bin_correct]
    · have ht : ¬(r ≤ b ∧ r ≤ i ∧ b-r ≤ k-i) := fun z => y z.2.2
      simp only [g,if_neg ht,W,v,Nat.choose_eq_zero_of_lt (lt_of_not_ge y),Nat.cast_zero,mul_zero]
  · simp [g,W,u,x,Nat.choose_eq_zero_of_lt (lt_of_not_ge x)]

def dot (p i q : ℕ) (t : ℕ → ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _ => 0
  | m+1, b, x, y => t b * x + dot p i q t m (b+1) y (divide p i q b x y)

lemma dot_ok (p i q : ℕ) (t : ℕ → ℤ) (m b : ℕ) :
    dot p i q t m b (H p i q b) (H p i q (b+1)) =
      ∑ j ∈ range m, t (b+j) * H p i q (b+j) := by
  induction m generalizing b with
  | zero => simp [dot]
  | succ m ih =>
    rw [dot,divide_ok,ih (b+1),sum_range_succ']
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
    rw [add_comm]

def nova (k a : ℕ) (d : ℤ) (T : List Poly) (c i : ℕ) : ℤ :=
  let p := k-i
  let q := a-c+i
  d*((if c=0 then 1 else 0)-(if c=k ∧ i=k then 1 else 0)) +
    dot p i q (fun b => (entry T c b).headD 0) (k+1) 0 1 ((p:ℤ)-(i:ℤ)*q)

lemma nova_eq (k a : ℕ) (d : ℤ) (T : List Poly) (c i : ℕ) :
    nova k a d T c i = subtotal k a d T c i := by
  let g := fun b => (entry T c b).headD 0 * coeff k a c i b
  unfold nova subtotal
  dsimp only
  congr 1
  rw [sigma_correct (k+1) g, Fin.sum_univ_eq_sum_range g]
  have h := dot_ok (k-i) i (a-c+i) (fun b => (entry T c b).headD 0) (k+1) 0
  simp only [Nat.zero_add, H_zero, H_one] at h
  rw [h]
  exact sum_congr rfl (fun b hb => by dsimp [g]; rw [H_coeff _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hb))])

def rowCheck (k a : ℕ) (D : Poly) (T : List Poly) (c : ℕ) : Bool :=
  (List.range (k+1)).all fun i => decide (0 ≤ nova k a (D.headD 0) T c i)

theorem certify {k a : ℕ} {D : Poly} {T : List Poly} (hp : 0 < D.headD 0)
    (hr : ∀ c : Fin (k+1), rowCheck k a D T c.val = true) : Certified k a := by
  apply FermionOffset.Fast.point (T:=T) hp
  intro c
  simpa only [quick,rowCheck,nova_eq] using hr c

end FermionOffset.Series
