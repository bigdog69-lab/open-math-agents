import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @bigdog69-lab
/-!
# From FCC comparison to an exact upper bound at truncated-octahedron sizes

* H1 isolates the unrestricted geometric question. It is Strachan's first
  conjecture restricted to the given sequence, phrased by pointwise comparison.
* H2 compresses an FCC witness into integer coordinates by root reflections.
* H3 asks only for an additive error of two on compressed integer sets. Its
  cube has no radicals. The half-level method of wiki insight
  dbd52e01a25471869f0e gives a mathematical approach to this inequality.

Here edges are counted in both directions, hence the factor of two in H2
and the division by two in H3. The displacement used for compression is
(1,2,4)/100. In the rounding lemma m denotes a deficit, not a contact count.
-/

namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1

open OMA.S_truncated_octahedron_clusters_most_contacts

/-- A packing at one of the specified sizes can eventually be matched on FCC. -/
def H1 : Prop :=
  ∃ k₁ : ℕ, ∀ k ≥ k₁, 2 ≤ k →
    ∀ x : Fin (nk k) → Fin 3 → ℝ, Packing x →
      ∃ y : Fin (nk k) → Fin 3 → ℝ, Packing y ∧ contacts x ≤ contacts y ∧
        ∀ i, ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧
          ∀ j, y i j = v j / Real.sqrt 2

/-- Replace an arbitrary FCC cluster by a compressed one with no fewer edges. -/
def H2 : Prop :=
  let w (v : Fin 3 → ℤ) : ℤ := ∑ i, (100 * v i - 2 ^ i.val) ^ 2
  ∀ (n : ℕ) (x : Fin n → Fin 3 → ℝ), Packing x →
    (∀ i, ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧
       ∀ j, x i j = v j / Real.sqrt 2) →
    ∃ A : Finset (Fin 3 → ℤ), A.card = n ∧ (∀ v ∈ A, Even (∑ i, v i)) ∧
      2 * contacts x ≤ ((A ×ˢ A).filter (fun p => ∑ i, (p.1 i - p.2 i)^2 = 2)).card ∧
      ∀ v ∈ A, ∀ r : Fin 3 → ℤ, (∑ i, r i^2) = 2 → ∀ m : ℤ,
        w (fun i => v i - m * r i) < w v → (fun i => v i - m * r i) ∈ A

/-- A one-sided edge estimate with bounded additive error, for all large sizes. -/
def H3 : Prop :=
  let w (v : Fin 3 → ℤ) : ℤ := ∑ i, (100 * v i - 2 ^ i.val) ^ 2
  ∃ n₀ : ℕ, ∀ A : Finset (Fin 3 → ℤ), n₀ ≤ A.card → (∀ v ∈ A, Even (∑ i, v i)) →
    (∀ v ∈ A, ∀ r : Fin 3 → ℤ, (∑ i, r i^2) = 2 → ∀ m : ℤ,
      w (fun i => v i - m * r i) < w v → (fun i => v i - m * r i) ∈ A) →
    let e := ((A ×ˢ A).filter (fun p => ∑ i, (p.1 i - p.2 i)^2 = 2)).card / 2
    432 * (A.card : ℤ)^2 ≤ (6 * (A.card : ℤ) - (e : ℤ) + 2)^3

/-- An additive error of two in the FCC deficit suffices at every truncated-octahedron size. -/
private lemma rounding {t m : ℤ} (ht : 0 ≤ t)
    (bound : 432 * (16*t^3 + 15*t^2 + 6*t + 1)^2 ≤ (m + 2)^3) :
    48*t^2 + 30*t + 6 ≤ m := by
  by_contra h
  have hle : m + 2 ≤ 48*t^2 + 30*t + 7 := by omega
  have cube : (m + 2)^3 ≤ (48*t^2 + 30*t + 7)^3 := by
    by_cases hpos : 0 ≤ m + 2
    · exact pow_le_pow_left₀ hpos hle 3
    · have hv : (m + 2)^3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
      exact hv.trans (by positivity)
  have gap : 0 < 2160*t^4 + 4104*t^3 + 2556*t^2 + 774*t + 89 := by positivity
  linarith only [bound, cube, gap]

theorem main : H1 → H2 → H3 → OMA.R_truncated_octahedron_clusters_most_contacts_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨k₁,matchFCC⟩ := h1
  obtain ⟨n₀,upper⟩ := h3
  refine ⟨max k₁ n₀, ?_⟩
  intro k hk hk2 x pack
  let t : ℤ := (k : ℤ) - 1
  have ht : 0 ≤ t := by unfold t; omega
  have poly : 16 * (k : ℤ)^3 - 33 * k^2 + 24 * k - 6 =
      16*t^3 + 15*t^2 + 6*t + 1 := by unfold t; ring
  have size : (nk k : ℤ) = 16*t^3 + 15*t^2 + 6*t + 1 := by
    unfold nk
    rw [poly, Int.toNat_of_nonneg (by positivity)]
  have hlarge : n₀ ≤ nk k := by
    have hpos : 0 ≤ 16*t^3 + 15*t^2 + 5*t := by positivity
    have htk : t = (k : ℤ) - 1 := rfl
    omega
  obtain ⟨y,py,hxy,fy⟩ := matchFCC k (le_trans (le_max_left _ _) hk) hk2 x pack
  obtain ⟨A,hcard,sites,enough,closed⟩ := h2 (nk k) y py fy
  let e := ((A ×ˢ A).filter (fun p => ∑ i, (p.1 i - p.2 i)^2 = 2)).card / 2
  have he : contacts x ≤ e := by unfold e; omega
  have b : 432 * (A.card : ℤ)^2 ≤ (6 * (A.card : ℤ) - (e : ℤ) + 2)^3 :=
    upper A (hcard.symm ▸ hlarge) sites closed
  rw [hcard] at b
  have bm : 48*t^2 + 30*t + 6 ≤ 6 * (nk k : ℤ) - (e : ℤ) :=
    rounding ht (by rw [← size]; exact b)
  have value : 6 * (8 * (k : ℤ)^2 - 11 * k + 4) = 48*t^2 + 30*t + 6 := by
    unfold t
    ring
  omega

end OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1
