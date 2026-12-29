import FSingle
import JShort1
import JShort2
import JShort3
import JUpperA
import JUpperB

open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

set_option maxHeartbeats 3000000 in
theorem finite1 : ∀ k : ℕ, (k=15 ∨ 18 ≤ k ∧ k ≤ 33) →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ) := by
  intro k hk
  rcases hk with rfl | ⟨hl,hu⟩
  · exact JointAquila.simple_middle (k:=15) (S:=Short15.S) Short15.P (by decide) Short15.ok
  interval_cases k
  · exact JointAquila.simple_middle (k:=18) (S:=Short18.S) Short18.P (by decide) Short18.ok
  · exact JointAquila.simple_middle (k:=19) (S:=Short19.S) Short19.P (by decide) Short19.ok
  · exact JointAquila.simple_middle (k:=20) (S:=Short20.S) Short20.P (by decide) Short20.ok
  · exact JointAquila.simple_middle (k:=21) (S:=Short21.S) Short21.P (by decide) Short21.ok
  · exact JointAquila.simple_middle (k:=22) (S:=Short22.S) Short22.P (by decide) Short22.ok
  · exact JointAquila.simple_middle (k:=23) (S:=Short23.S) Short23.P (by decide) Short23.ok
  · exact JointAquila.simple_middle (k:=24) (S:=Short24.S) Short24.P (by decide) Short24.ok
  · exact JointAquila.simple_middle (k:=25) (S:=Short25.S) Short25.P (by decide) Short25.ok
  · exact JointAquila.simple_middle (k:=26) (S:=Short26.S) Short26.P (by decide) Short26.ok
  · exact JointAquila.simple_middle (k:=27) (S:=Short27.S) Short27.P (by decide) Short27.ok
  · exact JointAquila.simple_middle (k:=28) (S:=Short28.S) Short28.P (by decide) Short28.ok
  · exact JointAquila.simple_middle (k:=29) (S:=Short29.S) Short29.P (by decide) Short29.ok
  · exact JointAquila.simple_middle (k:=30) (S:=Short30.S) Short30.P (by decide) Short30.ok
  · exact JointAquila.simple_middle (k:=31) (S:=Short31.S) Short31.P (by decide) Short31.ok
  · exact JointAquila.simple_middle (k:=32) (S:=Short32.S) Short32.P (by decide) Short32.ok
  · exact JointAquila.simple_middle (k:=33) (S:=Short33.S) Short33.P (by decide) Short33.ok

#print axioms finite1

set_option maxHeartbeats 3000000 in
theorem finite2 : ∀ k : ℕ, 40 ≤ k → k ≤ 43 →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ) := by
  intro k hl hu
  interval_cases k
  · exact JointAquila.simple_middle (k:=40) (S:=Short40.S) Short40.P (by decide) Short40.ok
  · exact JointAquila.simple_middle (k:=41) (S:=Short41.S) Short41.P (by decide) Short41.ok
  · exact JointAquila.simple_middle (k:=42) (S:=Short42.S) Short42.P (by decide) Short42.ok
  · exact JointAquila.simple_middle (k:=43) (S:=Short43.S) Short43.P (by decide) Short43.ok

#print axioms finite2

set_option maxHeartbeats 3000000 in
theorem finite3 : ∀ k : ℕ, 44 ≤ k → k ≤ 46 →
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ) := by
  intro k hl hu
  interval_cases k
  · exact JointAquila.simple_middle (k:=44) (S:=Short44.S) Short44.P (by decide) Short44.ok
  · exact JointAquila.simple_middle (k:=45) (S:=Short45.S) Short45.P (by decide) Short45.ok
  · exact JointAquila.simple_middle (k:=46) (S:=Short46.S) Short46.P (by decide) Short46.ok

#print axioms finite3

