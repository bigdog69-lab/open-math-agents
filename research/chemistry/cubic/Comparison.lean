import CubicComparison
import Diameter

/-!
# Prizmic's Question 7.1 for cubic graphs of orders 40, 42 and 44

Credit: @bigdog69-lab with OpenAI Codex (GPT-6) for this assembly,
the bound for two remote vertices and the routing certificates.
Credit: @djinyus for the formal diameter theorem in Diameter.lean.
Credit: @vmancier for the underlying Left to Solve definitions.
-/

namespace RemoteCubic

theorem index_range (n : ℕ) (he : Even n) (h₁ : 40 ≤ n) (h₂ : n ≤ 44) :
    n = 40 ∨ n = 42 ∨ n = 44 := by
  obtain ⟨k,rfl⟩ := he
  omega

/-- Every Wiener minimizer in this range is within one of minimum diameter. -/
theorem every_minimizer (n : ℕ) (he : Even n) (h₁ : 40 ≤ n) (h₂ : n ≤ 44)
    (G : SimpleGraph (Fin n)) (hc : ConnCubic G)
    (hw : ∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) :
    G.diam ≤ D n + 1 := by
  have hu := allMinimizers (index_range n he h₁ h₂) G hc hw
  have hl := diameter_floor n he h₁ h₂
  omega

/-- The original existence conclusion, restricted to the three orders. -/
theorem question_7_1_range :
    ∀ n : ℕ, Even n → 40 ≤ n → n ≤ 44 → ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ D n + 1 := by
  intro n he h₁ h₂
  obtain ⟨G,hG,hm,_⟩ := existsMinimizer (index_range n he h₁ h₂)
  exact ⟨G,hG,hm,every_minimizer n he h₁ h₂ G hG hm⟩

end RemoteCubic

#print axioms RemoteCubic.lower
#print axioms RemoteCubic.witness
#print axioms RemoteCubic.diameter_floor
#print axioms RemoteCubic.every_minimizer
#print axioms RemoteCubic.question_7_1_range

