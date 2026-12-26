import Nut8.Bridge
import Nut8.Weight
import Nut8.AllCases

/-!
# No cubic 8-circulant nut graph exists

This version takes the eight cycles as the coordinates. The order
of the cyclic action is any positive integer m. No upper bound on
m or connectedness hypothesis is needed.
-/

namespace EightOrbits

theorem impossible (B : Table) : ¬ Admissible B := by
  intro h
  obtain ⟨C,hc⟩ := canonical_exists ⟨B,h⟩
  exact Proof.all.excludes (Check.necessary hc)

theorem no_cubic_eight {m : ℕ} [NeZero m] (G : SimpleGraph (I × ZMod m))
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (cyclic : ∀ (i j : I) (s t r : ZMod m),
      G.Adj (i,s) (j,t) ↔ G.Adj (i,s+r) (j,t+r)) :
    ¬ KernelLine (GraphNull G) := by
  intro h
  obtain ⟨B,a⟩ := reduction G cyclic cubic h
  exact impossible B a

end EightOrbits
