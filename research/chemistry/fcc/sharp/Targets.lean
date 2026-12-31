import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Have
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin

-- Original definitions by @vmancier from the Left to Solve statements.
-- Both main theorem declarations are omitted.

namespace OMA.S_fcc_clusters_have_most_contacts_large_n

/-- Squared Euclidean distance in `ℝ³` (points as `Fin 3 → ℝ`). -/
def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Number of contacts (pairs `i < j` at distance exactly 1) of the points `x`. -/
noncomputable def contacts {n : ℕ} (x : Fin n → Fin 3 → ℝ) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}

/-- The points are centres of balls of diameter 1 with disjoint interiors: all distances at least 1. -/
def Packing {n : ℕ} (x : Fin n → Fin 3 → ℝ) : Prop := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

/-- `c(n)`: the largest number of contacts among `n` balls of diameter 1 with disjoint interiors. -/
noncomputable def c (n : ℕ) : ℕ := sSup {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m}

/-- The face-centred cubic lattice `{(a, b, c)/√2 : a + b + c even}`, shortest vectors of length 1. -/
def A : Set (Fin 3 → ℝ) := {x | ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧ ∀ i, x i = v i / Real.sqrt 2}

/-- `c_A(n)`: the same maximum with all centres in `A`. -/
noncomputable def cA (n : ℕ) : ℕ :=
  sSup {m | ∃ x : Fin n → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}

end OMA.S_fcc_clusters_have_most_contacts_large_n

namespace OMA.S_truncated_octahedron_clusters_most_contacts

/-- Squared Euclidean distance in `ℝ³` (points as `Fin 3 → ℝ`). -/
def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Number of contacts (pairs `i < j` at distance exactly 1) of the points `x`. -/
noncomputable def contacts {n : ℕ} (x : Fin n → Fin 3 → ℝ) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}

/-- The points are centres of balls of diameter 1 with disjoint interiors: all distances at least 1. -/
def Packing {n : ℕ} (x : Fin n → Fin 3 → ℝ) : Prop := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

/-- `c(n)`: the largest number of contacts among `n` balls of diameter 1 with disjoint interiors. -/
noncomputable def c (n : ℕ) : ℕ := sSup {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m}

/-- `n_k = 16k³ - 33k² + 24k - 6`, the number of fcc points in the truncated octahedron with `k` points
on each edge (positive for `k ≥ 2`). -/
def nk (k : ℕ) : ℕ := (16 * (k : ℤ) ^ 3 - 33 * k ^ 2 + 24 * k - 6).toNat

end OMA.S_truncated_octahedron_clusters_most_contacts
