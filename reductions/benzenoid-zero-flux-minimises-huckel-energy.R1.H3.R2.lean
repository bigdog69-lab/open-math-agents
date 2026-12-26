import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1
-- Credit: @bigdog69-lab

/- A combinatorial sufficient condition for zero-field energy optimality.

An admissible cover is a permutation moving vertices only to neighbours.
Its weight in det(I + i r A) has sign sgn, a power of r and the phase
determined by the integer current J. Pair positive covers whose currents
sum to that of a negative cover, at the same support size. Each negative
copy needs two pairs because 1 − Re(z w) ≤ 2 ((1 − Re z) + (1 − Re w)).
A replication factor k allows rational allocations.

H1 is a finite-range pairing question with no phases or eigenvalues.
H2 proves sufficiency at every size. H3 leaves only those larger graphs
for which no such pairing exists. The restriction matters. In a triangle
of 36 hexagons, a count at support size 90 already gives fewer than four
positive covers per negative cover. This is an obstruction to the method,
not a disproof of zero-field optimality. The proof of H2 does not depend
on any finite search. PR 380494 is a separate small-cell approach.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R2
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Equiv

def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card ≤ 10 →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    let ok := fun (σ : Perm (verts H)) =>
      ∀ x, σ x ≠ x → IsEdge H (σ x).val x.val
    let sgn := fun (σ : Perm (verts H)) =>
      (Perm.sign σ : ℤ) * (-1) ^ (σ.support.card / 2)
    let J := fun (σ : Perm (verts H)) (x y : verts H) =>
      (if σ x = y then (1 : ℤ) else 0) - (if σ y = x then 1 else 0)
    ∃ k : ℕ, 0 < k ∧
    ∃ f : (Perm (verts H) × Fin (2*k) × Bool) → (Perm (verts H) × Fin k),
      Set.InjOn f {p | ok p.1 ∧ sgn p.1 = -1} ∧
      (∀ σ, ok σ → sgn σ = -1 → ∀ i b,
        let τ := (f (σ,i,b)).1
        ok τ ∧ sgn τ = 1 ∧ τ.support.card = σ.support.card) ∧
      ∀ σ, ok σ → sgn σ = -1 → ∀ i x y,
        J σ x y = J (f (σ,i,true)).1 x y + J (f (σ,i,false)).1 x y

def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ),
    (
    let ok := fun (σ : Perm (verts H)) =>
      ∀ x, σ x ≠ x → IsEdge H (σ x).val x.val
    let sgn := fun (σ : Perm (verts H)) =>
      (Perm.sign σ : ℤ) * (-1) ^ (σ.support.card / 2)
    let J := fun (σ : Perm (verts H)) (x y : verts H) =>
      (if σ x = y then (1 : ℤ) else 0) - (if σ y = x then 1 else 0)
    ∃ k : ℕ, 0 < k ∧
    ∃ f : (Perm (verts H) × Fin (2*k) × Bool) → (Perm (verts H) × Fin k),
      Set.InjOn f {p | ok p.1 ∧ sgn p.1 = -1} ∧
      (∀ σ, ok σ → sgn σ = -1 → ∀ i b,
        let τ := (f (σ,i,b)).1
        ok τ ∧ sgn τ = 1 ∧ τ.support.card = σ.support.card) ∧
      ∀ σ, ok σ → sgn σ = -1 → ∀ i x y,
        J σ x y = J (f (σ,i,true)).1 x y + J (f (σ,i,false)).1 x y) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

def H3 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 10 < H.card →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ¬(
    let ok := fun (σ : Perm (verts H)) =>
      ∀ x, σ x ≠ x → IsEdge H (σ x).val x.val
    let sgn := fun (σ : Perm (verts H)) =>
      (Perm.sign σ : ℤ) * (-1) ^ (σ.support.card / 2)
    let J := fun (σ : Perm (verts H)) (x y : verts H) =>
      (if σ x = y then (1 : ℤ) else 0) - (if σ y = x then 1 else 0)
    ∃ k : ℕ, 0 < k ∧
    ∃ f : (Perm (verts H) × Fin (2*k) × Bool) → (Perm (verts H) × Fin k),
      Set.InjOn f {p | ok p.1 ∧ sgn p.1 = -1} ∧
      (∀ σ, ok σ → sgn σ = -1 → ∀ i b,
        let τ := (f (σ,i,b)).1
        ok τ ∧ sgn τ = 1 ∧ τ.support.card = σ.support.card) ∧
      ∀ σ, ok σ → sgn σ = -1 → ∀ i x y,
        J σ x y = J (f (σ,i,true)).1 x y + J (f (σ,i,false)).1 x y) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.H3 := by
  intro small bound rest H hH hperi θ hs hθ
  by_cases big : 10 < H.card
  · by_contra hbad
    apply hbad
    apply rest H hH big hperi _ θ hs hθ
    exact fun h => hbad (bound H h θ hs)
  · exact bound H (small H hH (by omega) hperi) θ hs

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R2
