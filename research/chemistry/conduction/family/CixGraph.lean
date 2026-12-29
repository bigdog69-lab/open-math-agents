import CixJoin

/-! # The adjacency matrix of the CIX family -/
namespace CixFamily
open SimpleGraph Matrix Conduct
variable {t : ℕ}

lemma qsym (i j : V t) : Q i j = Q j i := by
  rcases i with ⟨a,i⟩|i <;> rcases j with ⟨b,j⟩|j
  · simp only [Q, block, (shape i j).1, eq_comm (a := b) (b := a)]
  all_goals simp [Q, block, eq_comm]

lemma qdiag (i : V t) : Q i i = 1 := by
  rcases i with ⟨a,i⟩|i
  · simp [Q, block, (signed i).2.1]
  · simp [Q, block]

lemma qbit (i j : V t) : Q i j = 0 ∨ Q i j = 1 := by
  rcases i with ⟨a,i⟩|i <;> rcases j with ⟨b,j⟩|j
  · by_cases h : a = b
    · simpa [Q, block, h] using (shape i j).2.1
    · simp [Q, block, h]
  all_goals simp [Q, block]
  exact (em _).symm

lemma support {i j : V t} (ne : i ≠ j) : B i j ≠ 0 ↔ Q i j = 0 := by
  rcases i with ⟨a,i⟩|i <;> rcases j with ⟨b,j⟩|j
  · by_cases h : a = b
    · subst b
      have ij : i ≠ j := by simpa using ne
      simpa [B, x, Q, L, block] using (shape i j).2.2 ij
    · simp [B, x, Q, L, block, h, (signed i).1, (signed j).1]
  · simp [B, x, Q, L, block, (signed i).1]
  · simp [B, x, Q, L, block, (signed j).1]
  · have h : i ≠ j := by simpa using ne
    simp [B, x, Q, L, block, h]

def graph (t : ℕ) : SimpleGraph (V t) where
  Adj i j := Q i j = 0
  symm := by
    constructor
    intro i j h
    exact (qsym j i).trans h
  loopless := by
    constructor
    intro i h
    exact one_ne_zero ((qdiag i).symm.trans h)

instance decidableGraph (t : ℕ) : DecidableRel (graph t).Adj :=
  fun i j => inferInstanceAs (Decidable (Q i j = 0))

def hub (t : ℕ) : V t := .inr 0

theorem universal {i : V t} (h : i ≠ hub t) : (graph t).Adj i (hub t) := by
  change Q i (hub t) = 0
  rcases i with ⟨a,i⟩|i
  · rfl
  · simp [hub] at h
    simp [hub, Q, block, h]

theorem connected (t : ℕ) : (graph t).Connected := by
  have link (i : V t) : (graph t).Reachable i (hub t) := by
    by_cases h : i = hub t
    · subst i
      exact Reachable.refl _
    exact (universal h).reachable
  exact (connected_iff _).mpr ⟨fun i j => (link i).trans (link j).symm, ⟨hub t⟩⟩

lemma entry (i j : V t) : Ad (graph t) i j = (↑(1 - Q i j : ℤ) : ℚ) := by
  rw [Ad, adjMatrix_apply]
  rcases qbit i j with h|h
  · have e : (graph t).Adj i j := h
    rw [if_pos e, h]
    norm_num
  · have e : ¬(graph t).Adj i j := fun w => one_ne_zero (h.symm.trans w)
    rw [if_neg e, h]
    norm_num

def inv (t : ℕ) : Mat (V t) := Matrix.of fun i j => (B i j : ℚ)

theorem right (t : ℕ) : Ad (graph t) * inv t = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [inv, Matrix.of_apply, entry]
  exact_mod_cast product i j

theorem nonsingular (t : ℕ) : nullity (Ad (graph t)) = 0 := by
  have h := congrArg Matrix.det (right t)
  rw [Matrix.det_mul, Matrix.det_one] at h
  by_contra hn
  have hz := (leading (Ad (graph t))).1 0 (Nat.pos_of_ne_zero hn)
  rw [Matrix.det_eq_sign_charpoly_coeff (Ad (graph t)), hz, mul_zero, zero_mul] at h
  exact zero_ne_one h

theorem identification (t : ℕ) : invLayer (Ad (graph t)) = inv t := by
  have hm : (inv t)ᵀ * Ad (graph t) = 1 := by
    have e := congrArg Matrix.transpose (right t)
    have hs : (Ad (graph t)).IsSymm := (graph t).isSymm_adjMatrix
    rwa [Matrix.transpose_mul, hs.eq, Matrix.transpose_one] at e
  have uniq (M : Mat (V t)) (h : Ad (graph t) * M = 1) : M = (inv t)ᵀ := by
    calc
      M = ((inv t)ᵀ * Ad (graph t)) * M := by rw [hm, one_mul]
      _ = (inv t)ᵀ := by rw [mul_assoc, h, mul_one]
  exact (uniq _ (Conduct.inverse (nonsingular t))).trans (uniq _ (right t)).symm

end CixFamily
