import Nut8.Graph

/-!
# Absolute row weights

A signed sum from a cell loses an even nonnegative amount of its
absolute weight. Losing two units in a cubic row would leave only
one unit, impossible in a matrix killing a nowhere-zero vector.
-/
namespace EightOrbits
open Finset SimpleGraph
noncomputable section

theorem loss {V : Type} (s : V → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1)
    (T : Finset V) : ∃ k : ℕ, #T = (∑ v ∈ T, s v).natAbs + 2*k := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨k,hk⟩ := ih
    rw [card_insert_of_notMem ha, sum_insert ha]
    by_cases h : (∑ v ∈ T, s v) < 0
    · rcases hs a with h'|h'
      · exact ⟨k+1, by rw [h']; omega⟩
      · exact ⟨k, by rw [h']; omega⟩
    · rcases hs a with h'|h'
      · exact ⟨k, by rw [h']; omega⟩
      · by_cases hz : (∑ v ∈ T, s v) = 0
        · exact ⟨k, by rw [h']; omega⟩
        · exact ⟨k+1, by rw [h']; omega⟩

theorem no_lone {B : Table} (line : KernelLine (Null B)) (i j : I)
    (h : ∑ k, (B i k).natAbs = (B i j).natAbs) : B i j = 0 := by
  obtain ⟨w,hw,h0,_⟩ := line
  have e : ∑ k ∈ univ.erase j, (B i k).natAbs = 0 := by
    have he := sum_erase_add (s := (univ : Finset I)) (fun k => (B i k).natAbs) (mem_univ j)
    omega
  have he : ∑ k, (B i k : ℝ) * w k = (B i j : ℝ) * w j := by
    refine sum_eq_single j ?_ (by simp)
    intro k _ hk
    have hv := single_le_sum (f := fun t => (B i t).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hk, mem_univ _⟩)
    have hz : B i k = 0 := by omega
    simp [hz]
  rw [h0 i] at he
  exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (hw j)

variable {m : ℕ} [NeZero m] (G : SimpleGraph (Vert m)) [DecidableRel G.Adj]

theorem exact_weight (cubic : ∀ v, G.degree v = 3) {s : ZMod m → ℤ}
    (hs : Character s) (line : KernelLine (Null (quot G s))) (i : I) :
    (∑ j, (quot G s i j).natAbs = 3) ∧
    ∀ j, (quot G s i j).natAbs = #(shifts G i j) := by
  choose k hk using fun j => loss s hs.sign (shifts G i j)
  have he : 3 = (∑ j, (quot G s i j).natAbs) + 2 * ∑ j, k j := by
    rw [← cubic (i,0), ← shifts_degree, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => hk j
  have hz : ∑ j, k j = 0 := by
    by_contra hn
    have ho : ∑ j, (quot G s i j).natAbs = 1 := by omega
    have hall : ∀ j, (quot G s i j).natAbs = 0 := by
      intro j
      have hl := single_le_sum (f := fun t => (quot G s i t).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      by_contra hne
      have ht := no_lone line i j (by omega)
      simp [ht] at hne
    simp [hall] at ho
  refine ⟨by omega, fun j => ?_⟩
  have hj := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)
  change (∑ r ∈ shifts G i j, s r).natAbs = _
  have ht := hk j
  omega

/-- Every cyclic cubic nut graph would give an admissible matrix. -/
theorem reduction (cyclic : Cyclic G) (cubic : ∀ v, G.degree v = 3)
    (nut : KernelLine (GraphNull G)) : ∃ B, Admissible B := by
  obtain ⟨s,hs,line⟩ := line_quot G cyclic nut
  have hq := quot_symm G cyclic hs
  have hw := exact_weight G cubic hs line
  have b (i j : I) : (quot G s i j).natAbs ≤ 2 := by
    have h1 := (hw i).1
    have h2 := single_le_sum (f := fun t => (quot G s i t).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    by_contra h
    have h3 := no_lone line i j (by omega)
    omega
  have hd (i : I) (he : (quot G s i i).natAbs = 1) :
      quot G s i i = s ((m / 2 : ℕ) : ZMod m) :=
    single_diag G cyclic s i ((hw i).2 i |>.symm.trans he)
  rcases hs.sign ((m / 2 : ℕ) : ZMod m) with h|h
  · refine ⟨quot G s, hq, fun i => (hw i).1, b, ?_, line⟩
    intro i he
    have hp := hd i (by omega)
    omega
  · refine ⟨fun i j => -quot G s i j, fun i j => congrArg Neg.neg (hq i j), ?_, ?_, ?_, line.negate⟩
    · intro i
      simpa only [Int.natAbs_neg] using (hw i).1
    · intro i j
      simpa only [Int.natAbs_neg] using b i j
    · intro i he
      have hp := hd i (by omega)
      omega

end
end EightOrbits
