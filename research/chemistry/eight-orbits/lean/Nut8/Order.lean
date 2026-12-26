import Nut8.Line
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# Canonical representatives

Maximize the row-major entries of the matrix, preferring larger
absolute values and, in ties, positive entries. No canonicity or
completeness property of an external graph generator is assumed.
-/
namespace EightOrbits
open Finset
noncomputable section

/-- Greedily optimize finitely many successive objectives. -/
theorem greed {α : Type} (S : Finset α) (h : S.Nonempty) (F : α → ℕ → ℕ)
    (n : ℕ) : ∃ x ∈ S, ∀ y ∈ S, ∀ k < n, (∀ t < k, F y t = F x t) → F y k ≤ F x k := by
  classical
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,fun _ _ k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    obtain ⟨x,hx,hopt⟩ := ih
    let U := S.filter fun y => ∀ t < n, F y t = F x t
    have hn : U.Nonempty := ⟨x, mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩
    obtain ⟨z,hz,hmax⟩ := U.exists_max_image (fun y => F y n) hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    refine ⟨z,h1,fun y hy k hk he => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|rfl
    · rw [h2 k hl]
      exact hopt y hy k hl fun t ht => (he t ht).trans (h2 t (ht.trans hl))
    · exact hmax y (mem_filter.mpr ⟨hy,fun t ht => (he t ht).trans (h2 t ht)⟩)

def priority (x : ℤ) : ℕ := 2*x.natAbs + if x < 0 then 0 else 1

theorem abs_le {x y : ℤ} (h : priority x ≤ priority y) : x.natAbs ≤ y.natAbs := by
  unfold priority at h
  split_ifs at h <;> omega

def objective (B : Table) (n : ℕ) : ℕ :=
  if hn : n < 64 then priority (B ⟨n / 8, by omega⟩ ⟨n % 8, by omega⟩) else 0

theorem objective_at (B : Table) (i j : I) :
    objective B (8 * i.val + j.val) = priority (B i j) := by
  unfold objective
  rw [dif_pos (by omega)]
  congr 2 <;> ext <;> simp only <;> omega

def Leading (B : Table) : Prop :=
  ∀ (i j : I) (C : Table), Admissible C →
    (∀ a b, a < i ∨ (a = i ∧ b < j) → C a b = B a b) →
    priority (C i j) ≤ priority (B i j)

theorem chooseBest {α β : Type} [Fintype α] (decode : α → β) (P : β → Prop)
    (inc : ∀ x, P x → ∃ y, decode y = x) (h : ∃ x, P x)
    (F : β → ℕ → ℕ) (n : ℕ) :
    ∃ x, P x ∧ ∀ y, P y → ∀ k < n, (∀ t < k, F y t = F x t) → F y k ≤ F x k := by
  classical
  let S := (univ.image decode).filter P
  have mem (x : β) (hx : P x) : x ∈ S := by
    obtain ⟨y,hy⟩ := inc x hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y, mem_univ _, hy⟩, hx⟩
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb,hmax⟩ := greed S ⟨A,mem A ha⟩ F n
  exact ⟨B,(mem_filter.mp hb).2,fun y hy => hmax y (mem y hy)⟩

theorem leading_exists (h : ∃ B, Admissible B) : ∃ B, Admissible B ∧ Leading B := by
  classical
  let decode : (I → I → Fin 5) → Table := fun x i j => (x i j).val - (2 : ℤ)
  have inc (B : Table) (a : Admissible B) : ∃ y, decode y = B := by
    refine ⟨fun i j => ⟨(B i j + 2).toNat, ?_⟩, ?_⟩
    · have := a.bound i j
      omega
    · funext i j
      simp only [decode]
      have := a.bound i j
      omega
  obtain ⟨B,hb,hmax⟩ := chooseBest decode Admissible inc h objective 64
  refine ⟨B,hb,fun i j C hc he => ?_⟩
  rw [← objective_at, ← objective_at B]
  refine hmax C hc _ (by omega) (fun t ht => ?_)
  unfold objective
  rw [dif_pos (by omega), dif_pos (by omega), he]
  simp only [Fin.lt_def, Fin.ext_iff]
  omega

end
end EightOrbits
