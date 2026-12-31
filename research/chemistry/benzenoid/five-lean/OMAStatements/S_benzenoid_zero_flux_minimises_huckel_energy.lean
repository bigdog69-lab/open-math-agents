import Mathlib

/-!
# Does every benzenoid have its lowest Hückel energy at zero magnetic flux?

Source: https://arxiv.org/abs/cond-mat/9410025 (E. H. Lieb and M. Loss; N. Macris and
B. Nachtergaele; E. H. Lieb, flux phase problem, 1994)
Problem: https://lefttosolve.com/p/benzenoid-zero-flux-minimises-huckel-energy
Credit: @nlhoahiep

Question, as the source states it: "A benzenoid here is a finite graph G formed by the vertices and
edges of a set of hexagons of the regular hexagonal tiling of the plane, such that the union of
these closed hexagons is connected and simply connected and any two hexagons of the set are joined
by a chain of hexagons of the set, consecutive ones sharing an edge. Let G have vertex set V and let
θ assign to each ordered pair (x,y) of adjacent vertices a real phase with θ(y,x)=−θ(x,y). Let A_θ
be the Hermitian matrix indexed by V with entries e^{iθ(x,y)} when x,y are adjacent and 0
otherwise. E_G(θ)=−Tr|A_θ|, where Tr|A_θ| is the sum of the absolute values of the eigenvalues.
Conjecture. For every benzenoid G and every θ, E_G(θ)≥E_G(0)."

Conventions:
* Hexagons of the tiling are cells `(a, b) ∈ ℤ²` (axial coordinates of the dual triangular
  lattice); two cells share an edge when their difference is `±(1,0)`, `±(0,1)` or `±(1,-1)`.
  Vertices of the tiling are the triangles of the dual lattice: `(a, b, true)` with cells
  `(a,b), (a+1,b), (a,b+1)` and `(a, b, false)` with cells `(a+1,b), (a,b+1), (a+1,b+1)`; a vertex
  lies on the three hexagons of its triangle. Two vertices are joined by an edge of the tiling
  when they share exactly two cells (the two hexagons on either side of that edge).
* A benzenoid is a nonempty finite set `H` of cells that is connected for edge-sharing, and whose
  complement in `ℤ²` is connected for edge-sharing (for the hexagonal tiling this is the
  simple connectivity of the union of the closed hexagons: there is no hole). Its graph has the
  vertices of its hexagons and the edges of its hexagons (an edge of the tiling with at least one
  of its two cells in `H`).
* The eigenvalues of the Hermitian matrix `A_θ`, with multiplicity, are the roots of its
  characteristic polynomial over `ℂ`, so `Tr|A_θ| = ∑ |roots|`.
* Phases are given on all ordered pairs of lattice vertices; only those on edges matter.

`main` states the conjecture. Its negation (one benzenoid and one choice of phases with a strictly
larger `Tr|A_θ|`) disproves it.
-/

namespace OMA.S_benzenoid_zero_flux_minimises_huckel_energy

open BigOperators

/-- Two cells of the hexagonal tiling share an edge. -/
def cellAdj (c d : ℤ × ℤ) : Prop :=
  d - c ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))

/-- The edge-sharing graph of the cells. -/
def cellGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel cellAdj

/-- The three cells (hexagons) around a vertex of the tiling. -/
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

/-- The six corners of a cell. -/
def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

/-- `H` is a benzenoid: nonempty, connected, and without holes. -/
def IsBenzenoid (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (cellGraph.induce (H : Set (ℤ × ℤ))).Connected ∧
    (cellGraph.induce (H : Set (ℤ × ℤ))ᶜ).Connected

/-- The vertices of the benzenoid `H`. -/
def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ × Bool) :=
  H.biUnion corners

/-- `u v` is an edge of the benzenoid `H`. -/
def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H

/-- The magnetic Hückel matrix `A_θ` of the benzenoid `H`. -/
noncomputable def hamiltonian (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    Matrix (verts H) (verts H) ℂ := by
  classical exact
    fun u v => if IsEdge H u v then Complex.exp (Complex.I * θ u v) else 0

/-- `Tr|A|`, the sum of the absolute values of the eigenvalues. -/
noncomputable def traceAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

/- Modified 2026-12-31. This copy omits the open target and retains its definitions. -/

end OMA.S_benzenoid_zero_flux_minimises_huckel_energy
