import Mathlib

-- Credit: @bigdog69-lab with Codex (GPT-6).
-- Companion to example.py. The numeric input consists of entries and
-- two-by-two block sums of the normalized squared-overlap matrix.
namespace ExchangeExample

lemma equal_of_grams {κ : Type} [Fintype κ] (x y : κ → ℝ)
    (hx : ∑ i, x i * x i = 2) (hy : ∑ i, y i * y i = 2)
    (he : ∑ i, x i * y i = 2) (i : κ) : x i = y i := by
  have h : ∑ j, (x j - y j) ^ 2 = 0 := by
    simp only [sub_sq]
    simp only [pow_two, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hx, hy, he]
    norm_num
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - y j))).mp h i
      (Finset.mem_univ _)))

/-- Three orthogonal pairs from one two-plane violate the necessary
    triangle inequality for a nonnegative Gram factorization. -/
theorem obstruction {κ : Type} [Fintype κ] (x y z u v w : κ → ℝ)
    (hn : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ 0 ≤ u i ∧ 0 ≤ v i ∧ 0 ≤ w i)
    (hx : ∑ i, (x i + u i) * (x i + u i) = 2)
    (hy : ∑ i, (y i + v i) * (y i + v i) = 2)
    (hz : ∑ i, (z i + w i) * (z i + w i) = 2)
    (ha : ∑ i, (x i + u i) * (y i + v i) = 2)
    (hb : ∑ i, (x i + u i) * (z i + w i) = 2)
    (ho : ∑ i, x i * u i = 0)
    (hxx : ∑ i, x i * x i = 1)
    (hxy : ∑ i, x i * y i = 16 / 25)
    (hxz : ∑ i, x i * z i = 16 / 25)
    (hyz : ∑ i, y i * z i = 49 / 625) : False := by
  have h : (∑ i, x i * y i) + (∑ i, x i * z i) ≤
      (∑ i, x i * x i) + ∑ i, y i * z i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨_, hyi, hzi, _, hvi, hwi⟩ := hn i
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => x j * u j)
      fun j _ => mul_nonneg (hn j).1 (hn j).2.2.2.1).mp ho i (Finset.mem_univ _)
    rcases mul_eq_zero.mp hs with h | h
    · simpa [h] using mul_nonneg hyi hzi
    · have h1 := equal_of_grams (x+u) (y+v) hx hy ha i
      have h2 := equal_of_grams (x+u) (z+w) hx hz hb i
      simp only [Pi.add_apply, h, add_zero] at h1 h2
      have h3 : 0 ≤ (x i - y i) * (x i - z i) :=
        mul_nonneg (by linarith only [h1, hvi]) (by linarith only [h2, hwi])
      linarith only [h3]
  rw [hxx, hxy, hxz, hyz] at h
  norm_num at h

#print axioms obstruction

end ExchangeExample
