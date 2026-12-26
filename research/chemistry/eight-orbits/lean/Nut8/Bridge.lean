import Nut8.Fits

/-!
# A path for any canonical matrix

With n entries left, the invariant on i,j is twice the number of
remaining entries in the upper triangle, including the diagonal.
-/
namespace EightOrbits.Check

def Index (n i j : ℕ) : Prop :=
  ((i ≤ j ∧ j < 8) ∨ (i = 8 ∧ j = 8)) ∧
    2*n + 16*i + 2*j = 72 + i*(i+1)

theorem Index.finish {i j : ℕ} (h : Index 0 i j) : i = 8 ∧ j = 8 := by
  obtain ⟨hj,he⟩ := h
  rcases hj with ⟨h1,h2⟩|h
  · nlinarith [sq_nonneg (8 - (i : ℤ))]
  · exact h

theorem Index.step {n i j : ℕ} (h : Index (n+1) i j) :
    i ≤ j ∧ j < 8 ∧ Index n (nextI i j) (nextJ i j) := by
  obtain ⟨hj,he⟩ := h
  rcases hj with ⟨h1,h2⟩|⟨rfl,rfl⟩
  · refine ⟨h1,h2,?_⟩
    simp only [Index, nextI, nextJ, Nat.beq_eq, Nat.add_eq]
    split
    · next e =>
        refine ⟨by omega, ?_⟩
        subst j
        ring_nf at he ⊢
        omega
    · exact ⟨by omega, by omega⟩
  · omega

theorem path {B : Table} (a : Canonical B) {n i j b u c : ℕ}
    (idx : Index n i j) (h : Fits B i j b u c) : Path n i j b u c := by
  induction n generalizing i j b u c with
  | zero =>
    obtain ⟨rfl,rfl⟩ := idx.finish
    exact .last a.toAdmissible (h.finish a)
  | succ n ih =>
    obtain ⟨hij,hj,hnext⟩ := idx.step
    let x : I := ⟨i, by omega⟩
    let y : I := ⟨j,hj⟩
    exact .more _ (code_le (a.bound x y)) (Fits.accept (i:=x) (j:=y) a hij h)
      (ih hnext (Fits.commit (i:=x) (j:=y) a hij h))

theorem necessary {B : Table} (a : Canonical B) : Path 36 0 0 0 0 2 :=
  path a ⟨Or.inl ⟨le_rfl,by decide⟩,rfl⟩ (Fits.start a)

end EightOrbits.Check
