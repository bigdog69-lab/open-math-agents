import Complete

/-! Direct integer checks for the individual sizes below the polynomial range. -/
namespace FermionOffset.Fast
open private AquilaGeneral.V AquilaGeneral.R AquilaDense.eval
  from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

def sigma : ℕ → (ℕ → ℤ) → ℤ
 | 0, _ => 0
 | n+1, f => sigma n f + f n

lemma sigma_correct (n : ℕ) (f : ℕ → ℤ) :
    sigma n f = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma, ih, Finset.sum_range_succ]

def bin (m n : ℕ) := m.descFactorial n / n.factorial

lemma bin_correct (m n : ℕ) : bin m n = m.choose n := by
  unfold bin
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]

def coeff (k a c i b : ℕ) : ℤ :=
  sigma (k+1) fun r => if r ≤ b ∧ r ≤ i ∧ b-r ≤ k-i then
    (-1:ℤ)^r * bin i r * bin (a-c+i) r * bin (k-i) (b-r) else 0

lemma coeff_correct {k : ℕ} (a : ℕ) (c i b : Fin (k+1)) :
    coeff k a c.val i.val b.val = AquilaGeneral.V k a c i b := by
  rw [coeff, sigma_correct, AquilaGeneral.V]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hb : r.val ≤ b.val
  · by_cases hi : r.val ≤ i.val
    · by_cases hx : b.val - r.val ≤ k - i.val
      · simp [hb, hi, hx, bin_correct]
      · simp [hb, hi, hx, Nat.choose_eq_zero_of_lt (lt_of_not_ge hx)]
    · simp [hb, hi, Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
  · simp [hb]

def subtotal (k a : ℕ) (d : ℤ) (T : List Poly) (c i : ℕ) : ℤ :=
  d*((if c=0 then 1 else 0)-(if c=k ∧ i=k then 1 else 0)) +
    sigma (k+1) fun b => (entry T c b).headD 0 * coeff k a c i b

def quick (k a : ℕ) (D : Poly) (T : List Poly) (c : ℕ) : Bool :=
  (List.range (k+1)).all fun i => decide (0 ≤ subtotal k a (D.headD 0) T c i)

lemma head_coeff (p : Poly) : p.headD 0 = AquilaDense.eval 0 p := by
  cases p <;> simp [AquilaDense.eval]

lemma right {k : ℕ} (a : ℕ) (d : ℤ) (T : List Poly) (c i : Fin (k+1)) :
    subtotal k a d T c.val i.val =
    AquilaGeneral.R k a d (fun c b => AquilaDense.eval 0 (entry T c.val b.val)) c i := by
  rw [subtotal, sigma_correct, AquilaGeneral.R]
  have h0 : c.val = 0 ↔ c = 0 := by
    change c.val = (0 : Fin (k+1)).val ↔ c = 0
    exact Fin.ext_iff.symm
  have hc : c.val = k ↔ c = Fin.last k := by
    change c.val = (Fin.last k).val ↔ c = Fin.last k
    exact Fin.ext_iff.symm
  have hi : i.val = k ↔ i = Fin.last k := by
    change i.val = (Fin.last k).val ↔ i = Fin.last k
    exact Fin.ext_iff.symm
  simp only [h0, hc, hi, head_coeff, coeff_correct]

theorem point {k a : ℕ} {D : Poly} {T : List Poly} (hp : 0 < D.headD 0)
    (hr : ∀ c : Fin (k+1), quick k a D T c.val = true) : Certified k a := by
  refine ⟨D.headD 0, fun c b => AquilaDense.eval 0 (entry T c.val b.val), hp,
    fun c b => reflect _ _ _ _, ?_⟩
  intro c i
  rw [←right]
  have h := hr c
  rw [quick, List.all_eq_true] at h
  exact of_decide_eq_true (h i.val (List.mem_range.mpr i.isLt))

end FermionOffset.Fast
