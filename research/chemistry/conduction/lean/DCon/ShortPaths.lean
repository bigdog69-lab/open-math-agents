import DCon.Devices
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Consequences of conduction at distances one and two -/
namespace Conduct
open Matrix SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Ad (G : SimpleGraph V) [DecidableRel G.Adj] : Mat V := G.adjMatrix ℚ

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Mat V}
  {x y z : V}

def OddI (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, Odd (G.dist x y) → ¬ Pair (Ad G) x y

def EvenC (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, x ≠ y → Even (G.dist x y) → Pair (Ad G) x y

def EdgeI (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, G.Adj x y → ¬ Pair (Ad G) x y

def TwoC (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, G.dist x y = 2 → Pair (Ad G) x y

theorem OddI.edges (o : OddI G) : EdgeI G :=
  fun _ _ e => o _ _ (by rw [dist_eq_one_iff_adj.mpr e]; exact ⟨0,rfl⟩)

theorem EvenC.twos (f : EvenC G) : TwoC G := by
  intro i j e
  have ne : i ≠ j := by rintro rfl; simp at e
  exact f i j ne (by rw [e]; exact ⟨1,rfl⟩)

theorem EdgeI.edge (o : EdgeI G) (e : G.Adj x y) : ¬ Pair (Ad G) x y :=
  o _ _ e

theorem TwoC.two (f : TwoC G) (hG : G.Connected) (hxy : x ≠ y)
    (hx : G.Adj x z) (hy : G.Adj y z) (hne : ¬G.Adj x y) : Pair (Ad G) x y := by
  have hle : G.dist x y ≤ G.dist x z + G.dist z y := hG.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hx,dist_eq_one_iff_adj.mpr hy.symm] at hle
  have h₀ := (hG.dist_eq_zero_iff).ne.mpr hxy
  have h₁ := dist_eq_one_iff_adj.not.mpr hne
  exact f _ _ (by omega)

theorem Rules.no_link (r : Rules (Ad G) P Q) (o : EdgeI G)
    (hx : P x x ≠ 0) (hy : P y y ≠ 0) (e : G.Adj x y) :
    ¬ Linked P x y := fun l => o.edge e ((r.core _ _ e.ne hx hy).mpr l)

theorem Rules.silent (r : Rules (Ad G) P Q) (o : EdgeI G)
    (hx : P x x = 0) (hy : P y y = 0) (e : G.Adj x y) : Q x y = 0 :=
  Classical.byContradiction fun h => o.edge e ((r.outside _ _ e.ne hx hy).mpr h)

theorem Rules.close (r : Rules (Ad G) P Q) (f : TwoC G) (hG : G.Connected)
    (hx : P x x ≠ 0) (hy : P y y = 0) (ex : G.Adj x z) (ey : G.Adj y z) :
    G.Adj x y := by
  have hxy : x ≠ y := by rintro rfl; exact hx hy
  exact Classical.byContradiction fun h => r.mixed x y hx hy (f.two hG hxy ex ey h)

theorem Rules.same (r : Rules (Ad G) P Q) (f : TwoC G) (hG : G.Connected)
    (hx : P x x ≠ 0) (hy : P y y ≠ 0) (ex : G.Adj x z) (ey : G.Adj y z)
    (h : ¬ G.Adj x y) : Linked P x y := by
  by_cases hxy : x = y
  · subst y; exact linked_self _ _
  exact (r.core x y hxy hx hy).mp (f.two hG hxy ex ey h)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem propagate (hG : G.Connected) {R : V → Prop} (h : R x)
    (step : ∀ i j, R i → G.Adj i j → R j) (u : V) : R u := by
  suffices ∀ a b, G.Reachable a b → R a → R b from this _ _ (hG x u) h
  rintro a b ⟨p⟩
  induction p with
  | nil => exact id
  | cons e _ ih => exact fun ha => ih (step _ _ ha e)

end
end Conduct
