import OMAStatements.S_oeis_a111159
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Parity of the Fibonacci divisor sum (OEIS A111159)

For d divisible by 3, the Fibonacci addition law shows that the parity of
F_(md)/F_d alternates with m. Complementary divisors then count the odd terms.
OEIS credits Max Alekseyev (2005) for noting the conjecture holds.
-/

namespace FibonacciDivisorParity

lemma fib_mod_three (n : ℕ) : n.fib % 2 = if n % 3 = 0 then 0 else 1 := by
  have cycle (m : ℕ) : (m+3).fib % 2 = m.fib % 2 := by
    rw [show m+3 = (m+1)+2 by omega, Nat.fib_add_two, Nat.fib_add_two]
    omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;> decide
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
      rw [Nat.add_comm 3 m, cycle, ih m (by omega)]
      simp

/-- When 3 divides d, the quotient of the md-th Fibonacci number by the d-th one has the same parity as m. -/
theorem quotient_mod_two (d : ℕ) (hd : 0 < d) (hd3 : 3 ∣ d) (m : ℕ) :
    ((m*d).fib / d.fib) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac := Nat.fib_dvd d (m*d) (show d ∣ m*d by simp)
    have hfd : 0 < d.fib := Nat.fib_pos.mpr hd
    have hdiv : (m*d).fib / d.fib * d.fib = (m*d).fib := Nat.div_mul_cancel hfac
    have hsum := Nat.fib_add (m*d) (d-1)
    rw [show m*d+(d-1)+1 = (m+1)*d by rw [Nat.add_mul]; omega,
      show d-1+1=d by omega, ← hdiv] at hsum
    have hquot : ((m+1)*d).fib / d.fib = (m*d).fib/d.fib * (d-1).fib+(m*d+1).fib := by
      apply Nat.div_eq_of_eq_mul_right hfd
      rw [hsum]; ring
    have hleft : (d-1).fib % 2 = 1 := by rw [fib_mod_three, if_neg (by omega)]
    have hmd : 3 ∣ m*d := dvd_mul_of_dvd_right hd3 m
    have hright : (m*d+1).fib % 2 = 1 := by rw [fib_mod_three, if_neg (by omega)]
    rw [hquot, Nat.add_mod, Nat.mul_mod, ih, hleft, hright]
    omega

theorem fib_quotient_odd {n d : ℕ} (hn : 0 < n) (hdvd : d ∣ n) :
    Odd (n.fib / d.fib) ↔ (¬ 3 ∣ n ∨ (3 ∣ d ∧ Odd (n/d))) := by
  have hd := Nat.pos_of_dvd_of_pos hdvd hn
  by_cases h3d : 3 ∣ d
  · have h3n := h3d.trans hdvd
    simp only [h3n, h3d, not_true_eq_false, true_and, false_or, Nat.odd_iff]
    have h := quotient_mod_two d hd h3d (n/d)
    rw [Nat.div_mul_cancel hdvd] at h
    rw [h]
  · have fodd : d.fib % 2 = 1 := by
      rw [fib_mod_three, if_neg (by omega)]
    have eqn := congrArg (fun x : ℕ => x%2) (Nat.div_mul_cancel (Nat.fib_dvd _ _ hdvd))
    change (n.fib / d.fib * d.fib)%2 = n.fib%2 at eqn
    rw [Nat.mul_mod, fodd, Nat.mul_one, Nat.mod_mod, fib_mod_three] at eqn
    simp only [h3d, false_and, or_false, Nat.odd_iff]
    split at eqn <;> omega

/-- Complementary divisors identify the odd quotients at multiples of three with the odd divisors of n/3. -/
theorem filtered_card {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    (n.divisors.filter (fun d => 3 ∣ d ∧ Odd (n / d))).card =
      ((n / 3).divisors.filter Odd).card := by
  have hq := Nat.div_pos (Nat.le_of_dvd hn h3) (by decide : 0 < 3)
  have lift {t : ℕ} (ht : t ∣ n / 3) : t ∣ n :=
    ht.trans (Nat.div_dvd_of_dvd h3)
  apply Finset.card_nbij' (fun d => n / d) (fun t => n / t)
  · intro d hd
    obtain ⟨hd, hthree, hodd⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_div_left (Nat.dvd_of_mem_divisors hd) hthree, hq.ne'⟩, hodd⟩
  · intro t ht
    obtain ⟨ht, hodd⟩ := Finset.mem_filter.mp ht
    have ht' := Nat.dvd_of_mem_divisors ht
    have ht'' := lift ht'
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ht'', hn.ne'⟩, ?_, ?_⟩
    · exact (Nat.dvd_div_iff_mul_dvd ht'').mpr (Nat.mul_comm 3 t ▸ (Nat.dvd_div_iff_mul_dvd h3).mp ht')
    · rwa [Nat.div_div_self ht'' hn.ne']
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn.ne'
  · intro t ht
    exact Nat.div_div_self (lift (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht).1)) hn.ne'

private theorem odd_prod' {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ i, Odd (f i)) :
    Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

theorem odd_card_divisors_square (m : ℕ) (hm : 0 < m) : Odd ((m^2).divisors.card) := by
  rw [Nat.card_divisors (pow_ne_zero _ hm.ne')]
  apply odd_prod'
  intro p
  rw [Nat.factorization_pow]
  exact ⟨m.factorization p, by simp [two_mul]⟩

private theorem odd_divisors_eq (n : ℕ) (hn : n ≠ 0) :
    n.divisors.filter Odd = (ordCompl[2] n).divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, hn, ne_eq, (Nat.ordCompl_pos 2 hn).ne',
    not_false_eq_true, and_true]
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  constructor
  · rintro ⟨hd, h2⟩
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hd h2
  · intro hd
    exact ⟨hd.trans (Nat.ordCompl_dvd n 2), fun h => Nat.not_dvd_ordCompl Nat.prime_two hn (h.trans hd)⟩

theorem odd_card_odd_divisors_square (m : ℕ) (hm : 0 < m) :
    Odd (((m^2).divisors.filter Odd).card) := by
  rw [odd_divisors_eq _ (pow_ne_zero _ hm.ne'), pow_two, Nat.ordCompl_mul, ← pow_two]
  exact odd_card_divisors_square _ (Nat.ordCompl_pos 2 hm.ne')

theorem odd_card_odd_divisors_twice_square (m : ℕ) (hm : 0 < m) :
    Odd (((2*m^2).divisors.filter Odd).card) := by
  have hn : 2*m^2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (pow_pos hm 2))
  rw [odd_divisors_eq _ hn, show 2*m^2 = 2^1*m^2 by simp, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  rw [pow_two, Nat.ordCompl_mul, ← pow_two]
  exact odd_card_divisors_square _ (Nat.ordCompl_pos 2 hm.ne')

/-- Reduce the parity of the Fibonacci divisor sum to the parity of the number of qualifying divisors. -/
theorem divisor_sum_criterion
    (hquot : ∀ {n d : ℕ}, 0 < n → d ∣ n →
      (Odd (n.fib / d.fib) ↔ (¬ 3 ∣ n ∨ (3 ∣ d ∧ Odd (n / d)))))
    (hcard : ∀ {n : ℕ}, 0 < n → 3 ∣ n →
      (n.divisors.filter (fun d => 3 ∣ d ∧ Odd (n / d))).card =
        ((n / 3).divisors.filter Odd).card)
    (n : ℕ) (hn : 0 < n) :
    (Odd (∑ d ∈ n.divisors, n.fib / d.fib) ↔
      if 3 ∣ n then Odd (((n / 3).divisors.filter Odd).card) else Odd n.divisors.card) := by
  rw [Finset.odd_sum_iff_odd_card_odd]
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3, ← hcard hn h3]
    have he : n.divisors.filter (fun d => Odd (n.fib / d.fib)) =
        n.divisors.filter (fun d => 3 ∣ d ∧ Odd (n / d)) := by
      apply Finset.filter_congr
      intro d hd
      simpa [h3] using hquot hn (Nat.mem_divisors.mp hd).1
    rw [he]
  · rw [if_neg h3]
    have he : n.divisors.filter (fun d => Odd (n.fib / d.fib)) = n.divisors := by
      exact Finset.filter_true_of_mem (fun d hd => (hquot hn (Nat.mem_divisors.mp hd).1).2 (Or.inl h3))
    rw [he]

end FibonacciDivisorParity

open OMA.S_oeis_a111159

theorem OMA.solution : type_of% @OMA.S_oeis_a111159.main := by
  have criterion (n : ℕ) (hn : 0 < n) : Odd (a111075 n) ↔
      if 3 ∣ n then Odd (((n/3).divisors.filter Odd).card) else Odd n.divisors.card :=
    FibonacciDivisorParity.divisor_sum_criterion FibonacciDivisorParity.fib_quotient_odd
      FibonacciDivisorParity.filtered_card n hn
  refine ⟨criterion, ?_, ?_⟩
  · intro m hm h3
    have h : ¬ 3 ∣ m^2 := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
    apply (criterion _ (pow_pos hm 2)).mpr
    simpa only [if_neg h] using FibonacciDivisorParity.odd_card_divisors_square m hm
  · intro m hm
    have hs := pow_pos hm 2
    constructor
    · apply (criterion _ (Nat.mul_pos (by decide) hs)).mpr
      simpa using FibonacciDivisorParity.odd_card_odd_divisors_square m hm
    · apply (criterion _ (Nat.mul_pos (by decide) hs)).mpr
      rw [show 6*m^2 = 3*(2*m^2) by ring]
      simpa using FibonacciDivisorParity.odd_card_odd_divisors_twice_square m hm
