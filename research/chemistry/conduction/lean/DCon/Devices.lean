import DCon.Links

/-!
# The polynomial model of the d-omni conduction questions

The three tests in this file agree with the definitions of Fowler,
Borg, Pickup and Sciriha, PCCP (2020), DOI 10.1039/C9CP05792G,
and the problem briefs on Left to Solve. The cut matrices delete
a row and the corresponding column, including in the empty case.
-/
namespace Conduct
open Polynomial Matrix
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def nullity (A : Mat V) : ℕ := A.charpoly.natTrailingDegree

/-- Both wires at one vertex. -/
def Ipso (A : Mat V) (i : V) : Prop := nullity (cut A i) ≤ nullity A

/-- Distinct terminals. The second deletion is in the remaining graph. -/
def Pair (A : Mat V) (i j : V) : Prop :=
  ∃ h : i ≠ j, Pass A.charpoly (cut A i).charpoly (cut A j).charpoly
    (cut (cut A i) ⟨j,h.symm⟩).charpoly (J A i j)

theorem leading (A : Mat V) : Leading A.charpoly (nullity A) :=
  Leading.atOrder A.charpoly_monic.ne_zero

theorem delete_one (A : Mat V) (i : V) : (cut A i).charpoly = J A i i := by
  rw [J,adj_cut,cut_char]
  rfl

theorem device_eq {A : Mat V} (ha : A.IsSymm) {i j : V} (h : i ≠ j) :
    A.charpoly * (cut (cut A i) ⟨j,h.symm⟩).charpoly =
      J A i i * J A j j - J A i j * J A i j := by
  have ht := minor_identity A.charmatrix i j h
  rw [cut_char,cut_char] at ht
  rw [show A.charmatrix.adjugate j i = J A i j from congrFun (congrFun (symJ ha).eq i) j] at ht
  exact ht

theorem pair_iff {A : Mat V} {i j : V} (h : i ≠ j) :
    Pair A i j ↔ Pass A.charpoly (J A i i) (J A j j)
      (cut (cut A i) ⟨j,h.symm⟩).charpoly (J A i j) := by
  unfold Pair
  rw [delete_one,delete_one]
  exact ⟨fun ⟨_,e⟩ => e, fun e => ⟨h,e⟩⟩

/-- All the information from the polynomial test which is used in
the graph arguments. -/
structure Rules (A P Q : Mat V) : Prop where
  ipso : ∀ i, Ipso A i ↔ P i i ≠ 0 ∨ Q i i ≠ 0
  core : ∀ i j, i ≠ j → P i i ≠ 0 → P j j ≠ 0 → (Pair A i j ↔ Linked P i j)
  mixed : ∀ i j, P i i ≠ 0 → P j j = 0 → ¬ Pair A i j
  outside : ∀ i j, i ≠ j → P i i = 0 → P j j = 0 → (Pair A i j ↔ Q i j ≠ 0)

theorem rules {A : Mat V} (ha : A.IsSymm) {k : ℕ} (he : nullity A = k+1) :
    Rules A (layer A k) (layer A (k+1)) := by
  have hs := leading A
  rw [he] at hs
  have r := resolves ha hs
  have hj := lowJ ha hs.1
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hc := leading (cut A i)
    rw [delete_one] at hc
    rw [Ipso,he]
    change _ ↔ (J A i i).coeff k ≠ 0 ∨ (J A i i).coeff (k+1) ≠ 0
    constructor
    · intro h
      have hl : k ≤ nullity (cut A i) := by
        by_contra! hlt
        exact hc.2 (hj i i _ hlt)
      have e : nullity (cut A i) = k ∨ nullity (cut A i) = k+1 := by omega
      rcases e with e|e
      · exact Or.inl (e ▸ hc.2)
      · exact Or.inr (e ▸ hc.2)
    · rintro (h|h) <;> by_contra! hf <;> exact h (hc.1 _ (by omega))
  · intro i j hij hi hj'
    rw [pair_iff hij,onCore hs ⟨hj _ _,hi⟩ ⟨hj _ _,hj'⟩ (hj _ _) (device_eq ha hij)]
    exact ⟨r.linked hi hj',fun h => h.eq r.ps⟩
  · intro i j hi hj' h
    have hij : i ≠ j := by rintro rfl; exact hi hj'
    have hn := ((pair_iff hij).mp h).atMin (hj i j) (Or.inr (Or.inl hi))
    exact hn.1 (r.zero_col hj' i)
  · intro i j hij hi hj'
    rw [pair_iff hij]
    exact offCore hs ((hj i i).next hi) ((hj j j).next hj')
      ((hj i j).next (r.zero_col hj' i)) (device_eq ha hij)

end
end Conduct
