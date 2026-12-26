import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.Ring

/-!
# Orders at zero and the distinct-terminal conduction rule

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
The order of the zero polynomial is infinite. "Low p k" is the
assertion that p has order at least k, including this case.
-/
namespace Conduct
open Polynomial

abbrev Poly := Polynomial ℚ

def Low (p : Poly) (k : ℕ) : Prop := ∀ i < k, p.coeff i = 0

def Leading (p : Poly) (k : ℕ) : Prop := Low p k ∧ p.coeff k ≠ 0

/-- The order of j is the least order among the four polynomials.
We require the least order to be finite, automatic because s is monic. -/
def Pass (s t u v j : Poly) : Prop :=
  ∃ k, Leading j k ∧ Low s k ∧ Low t k ∧ Low u k ∧ Low v k ∧
    (s.coeff k ≠ 0 ∨ t.coeff k ≠ 0 ∨ u.coeff k ≠ 0 ∨ v.coeff k ≠ 0)

variable {p q s t u v j : Poly} {k l : ℕ}

theorem Leading.atOrder (hp : p ≠ 0) : Leading p p.natTrailingDegree :=
  ⟨fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h,coeff_natTrailingDegree_ne_zero.mpr hp⟩

theorem Low.mono (h : Low p k) (e : l ≤ k) : Low p l := fun i hi => h i (hi.trans_le e)

theorem Low.next (h : Low p k) (e : p.coeff k = 0) : Low p (k+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h _ hlt
  · exact e

theorem Low.mul (hp : Low p k) (hq : Low q l) : Low (p*q) (k+l) := by
  apply X_pow_dvd_iff.mp
  rw [pow_add]
  exact mul_dvd_mul (X_pow_dvd_iff.mpr hp) (X_pow_dvd_iff.mpr hq)

theorem Low.sub (hp : Low p k) (hq : Low q k) : Low (p-q) k := by
  intro i hi
  rw [coeff_sub,hp _ hi,hq _ hi,sub_zero]

theorem Low.coeff_mul (hp : Low p k) (hq : Low q l) :
    (p*q).coeff (k+l) = p.coeff k * q.coeff l := by
  obtain ⟨a,rfl⟩ := X_pow_dvd_iff.mpr hp
  obtain ⟨b,rfl⟩ := X_pow_dvd_iff.mpr hq
  rw [mul_mul_mul_comm, ← pow_add]
  have he (r : Poly) (n : ℕ) : (X^n * r).coeff n = r.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul r n 0
  rw [he,he,he]
  exact (constantCoeff : Poly →+* ℚ).map_mul a b

theorem Leading.cancel (hp : Leading p k) (h : Low (p*q) (k+l)) : Low q l := by
  by_cases hq : q = 0
  · subst q
    intro i _
    simp
  have hl := Leading.atOrder hq
  have hn : (p*q).coeff (k+q.natTrailingDegree) ≠ 0 := by
    rw [hp.1.coeff_mul hl.1]
    exact mul_ne_zero hp.2 hl.2
  exact hl.1.mono (by by_contra! he; exact hn (h _ (by omega)))

theorem Pass.atMin (h : Pass s t u v j) (hj : Low j k)
    (hmin : s.coeff k ≠ 0 ∨ t.coeff k ≠ 0 ∨ u.coeff k ≠ 0) :
    j.coeff k ≠ 0 ∧ Low v k := by
  obtain ⟨i,⟨hi,hne⟩,hs,ht,hu,hv,_⟩ := h
  have hl : k ≤ i := by by_contra! e; exact hne (hj i e)
  have he : i ≤ k := by
    by_contra! e
    rcases hmin with h|h|h
    · exact h (hs _ e)
    · exact h (ht _ e)
    · exact h (hu _ e)
  obtain rfl := le_antisymm hl he
  exact ⟨hne,hv⟩

theorem offCore (hs : Leading s k) (ht : Low t k) (hu : Low u k) (hj : Low j k)
    (id : s*v = t*u - j*j) : Pass s t u v j ↔ j.coeff k ≠ 0 := by
  refine ⟨fun p => (p.atMin hj (Or.inl hs.2)).1, fun h => ?_⟩
  have hv : Low v k := hs.cancel (by rw [id]; exact (ht.mul hu).sub (hj.mul hj))
  exact ⟨k,⟨hj,h⟩,hs.1,ht,hu,hv,Or.inl hs.2⟩

theorem onCore (hs : Leading s (k+1)) (ht : Leading t k) (hu : Leading u k)
    (hj : Low j k) (id : s*v = t*u - j*j) :
    Pass s t u v j ↔ j.coeff k * j.coeff k = t.coeff k * u.coeff k := by
  have he : (s*v).coeff (k+k) = t.coeff k*u.coeff k - j.coeff k*j.coeff k := by
    rw [id, coeff_sub,ht.1.coeff_mul hu.1,hj.coeff_mul hj]
  constructor
  · intro h
    have hv := (h.atMin hj (Or.inr (Or.inl ht.2))).2
    exact (sub_eq_zero.mp (he.symm.trans (hs.1.mul hv _ (by omega)))).symm
  · intro h
    have hn : j.coeff k ≠ 0 := fun hz => (mul_ne_zero ht.2 hu.2)
      (by rw [← h,hz,zero_mul])
    have hl : Low (s*v) (k+k) := by
      rw [id]
      exact (ht.1.mul hu.1).sub (hj.mul hj)
    have hm := hl.next (by rw [he,h,sub_self])
    have hv : Low v k := hs.cancel (by rwa [show k+1+k=k+k+1 by omega])
    exact ⟨k,⟨hj,hn⟩,hs.1.mono (by omega),ht.1,hu.1,hv,Or.inr (Or.inl ht.2)⟩

end Conduct
