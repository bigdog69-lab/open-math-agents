import Nut8.Line
import Mathlib.Logic.Equiv.Fin.Basic

namespace EightOrbits
open Finset
noncomputable section

def perm (B : Table) (p : Equiv.Perm I) : Table := fun i j => B (p i) (p j)

theorem Admissible.perm {B : Table} (h : Admissible B) (p : Equiv.Perm I) :
    Admissible (EightOrbits.perm B p) := by
  refine ⟨fun i j => h.symm (p i) (p j), fun i => ?_,
    fun i j => h.bound (p i) (p j), fun i => h.diag (p i), ?_⟩
  · exact (Equiv.sum_comp p (fun k => (B (p i) k).natAbs)).trans (h.rows (p i))
  · obtain ⟨w, hw, h0, hu⟩ := h.line
    refine ⟨fun i => w (p i),fun i => hw (p i), fun i => ?_, fun y hy => ?_⟩
    · exact (Equiv.sum_comp p (fun k => (B (p i) k : ℝ) * w k)).trans (h0 (p i))
    · have hk : Null B (fun j => y (p.symm j)) := by
        intro i
        refine Eq.trans ?_ (hy (p.symm i))
        refine Fintype.sum_equiv p.symm _ _ (fun j => ?_)
        simp [EightOrbits.perm]
      obtain ⟨c,hc⟩ := hu _ hk
      exact ⟨c,fun i => by simpa using hc (p i)⟩

def switch (B : Table) (d : I → ℤ) : Table := fun i j => d i * B i j * d j

theorem Admissible.switch {B : Table} (h : Admissible B) (d : I → ℤ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) : Admissible (EightOrbits.switch B d) := by
  have hv (i j : I) : (EightOrbits.switch B d i j).natAbs = (B i j).natAbs := by
    rcases hd i with e|e <;> rcases hd j with f|f <;> simp [EightOrbits.switch, e, f]
  have inv (i : I) (a : ℝ) : (d i : ℝ) * ((d i : ℝ) * a) = a := by
    rcases hd i with e|e <;> simp [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold EightOrbits.switch
    rw [h.symm i j]
    ring
  · intro i
    simp_rw [hv, h.rows]
  · intro i j
    rw [hv]
    exact h.bound i j
  · intro i
    rcases hd i with e|e <;> simpa [EightOrbits.switch, e] using h.diag i
  · obtain ⟨w, hw, h0, hu⟩ := h.line
    refine ⟨fun i => d i * w i, ?_, ?_, ?_⟩
    · intro i
      rcases hd i with e|e <;> simp [e, hw]
    · intro i
      calc
        _ = d i * ∑ j, (B i j : ℝ) * w j := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          simp only [EightOrbits.switch, Int.cast_mul, mul_assoc, inv]
        _ = 0 := by rw [h0 i, mul_zero]
    · intro y hy
      have hk : Null B (fun j => d j * y j) := by
        intro i
        calc
          _ = d i * ∑ j, (EightOrbits.switch B d i j : ℝ) * y j := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            simp only [EightOrbits.switch, Int.cast_mul, mul_assoc, inv]
          _ = 0 := by rw [hy i, mul_zero]
      obtain ⟨c,hc⟩ := hu _ hk
      refine ⟨c,fun i => ?_⟩
      calc
        _ = d i * ((d i : ℝ) * y i) := (inv i _).symm
        _ = c * (d i * w i) := by rw [hc i]; ring

end
end EightOrbits
