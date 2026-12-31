import Sites
import Threshold

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- Translation to @vmancier's two project statements and to PR #379200.

namespace FCC
open OMA.S_fcc_clusters_have_most_contacts_large_n
open OMA.S_truncated_octahedron_clusters_most_contacts (nk)

theorem size_at (m : ℕ) : nk (m+1) = population m := by
  unfold nk population
  have he : 16*((m:ℤ)+1)^3-33*((m:ℤ)+1)^2+24*((m:ℤ)+1)-6 =
      16*(m:ℤ)^3 + 15*(m:ℤ)^2 + 6*m + 1 := by ring
  rw [Nat.cast_add,Nat.cast_one,he]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (by positivity)]
  push_cast
  rfl

def requested (k : ℕ) : ℤ :=
  6 * nk k - 6 * (8 * (k:ℤ)^2 - 11 * k + 4)

theorem requested_at (m : ℕ) :
    requested (m+1) = 6 * (population m:ℤ) - deficit m := by
  unfold requested
  rw [size_at]
  unfold deficit
  push_cast
  ring

/-- Exact answer to the FCC-restricted question at the project's indices. -/
theorem truncated {k : ℕ} (hk : M+1 ≤ k) :
    (cA (nk k):ℤ) = 6 * nk k - 6 * (8 * (k:ℤ)^2 - 11 * k + 4) := by
  change _ = requested k
  obtain ⟨m,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
  rw [requested_at,size_at]
  have h := exact_nominal (show M ≤ m by omega)
  omega

theorem attained {k : ℕ} (hk : M+1 ≤ k) :
    ∃ y : Fin (nk k) → Fin 3 → ℝ, (∀ i, y i ∈ A) ∧ Packing y ∧ contacts y = cA (nk k) := by
  obtain ⟨m,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
  rw [size_at]
  obtain ⟨x,hx,hp,he⟩ := witness (show 100 ≤ m by have := M_large; omega)
  have h := exact_nominal (show M ≤ m by omega)
  exact ⟨x,hx,hp,by omega⟩

theorem largest {n : ℕ} {x : Fin n → Fin 3 → ℝ} (hp : Packing x) :
    contacts x ≤ c n := by
  unfold c
  apply le_csSup _ (show contacts x ∈ {a | ∃ y : Fin n → Fin 3 → ℝ,
    Packing y ∧ contacts y = a} from ⟨x,hp,rfl⟩)
  refine ⟨Nat.card (Fin n × Fin n), ?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact Set.ncard_le_card _

theorem largest_fcc {n : ℕ} {x : Fin n → Fin 3 → ℝ} (hx : ∀ i, x i ∈ A)
    (hp : Packing x) : contacts x ≤ cA n := by
  unfold cA
  apply le_csSup _ (show contacts x ∈ {a | ∃ y : Fin n → Fin 3 → ℝ,
    (∀ i, y i ∈ A) ∧ Packing y ∧ contacts y = a} from ⟨x,hx,hp,rfl⟩)
  refine ⟨Nat.card (Fin n × Fin n), ?_⟩
  rintro _ ⟨y,_,_,rfl⟩
  exact Set.ncard_le_card _

theorem comparison {k : ℕ} (hk : M+1 ≤ k) :
    (c (nk k):ℤ) = requested k ↔
      ∀ x : Fin (nk k) → Fin 3 → ℝ, Packing x →
        ∃ y : Fin (nk k) → Fin 3 → ℝ, Packing y ∧ contacts x ≤ contacts y ∧ ∀ i, y i ∈ A := by
  have hA : (cA (nk k):ℤ) = requested k := truncated hk
  obtain ⟨y,hy,hp,hey⟩ := attained hk
  constructor
  · intro he x hx
    have h := largest hx
    exact ⟨y,hp,by omega,hy⟩
  · intro hc
    have hlo := largest hp
    have hhi : c (nk k) ≤ cA (nk k) := by
      unfold c
      apply csSup_le
      · exact ⟨contacts y,y,hp,rfl⟩
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨z,hz,hxz,hF⟩ := hc x hx
        exact hxz.trans (largest_fcc hF hz)
    omega

end FCC

namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1
open OMA.S_truncated_octahedron_clusters_most_contacts

/-- A packing at one of the specified sizes can eventually be matched on FCC. -/
def H1 : Prop :=
  ∃ k₁ : ℕ, ∀ k ≥ k₁, 2 ≤ k →
    ∀ x : Fin (nk k) → Fin 3 → ℝ, Packing x →
      ∃ y : Fin (nk k) → Fin 3 → ℝ, Packing y ∧ contacts x ≤ contacts y ∧
        ∀ i, ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧
          ∀ j, y i j = v j / Real.sqrt 2

/-- This is the remaining unrestricted statement, expressed as a biconditional.
Its left-hand side is exactly the target of the truncated-octahedron problem. -/
theorem equivalent :
    (∃ k₀ : ℕ, ∀ k ≥ k₀, 2 ≤ k →
      (c (nk k):ℤ) = 6 * nk k - 6 * (8 * (k:ℤ)^2 - 11 * k + 4)) ↔ H1 := by
  constructor
  · rintro ⟨k₀,h⟩
    refine ⟨max k₀ (FCC.M+1),?_⟩
    intro k hk hk2
    exact (FCC.comparison ((le_max_right _ _).trans hk)).mp
      (h k ((le_max_left _ _).trans hk) hk2)
  · rintro ⟨k₀,h⟩
    refine ⟨max k₀ (FCC.M+1),?_⟩
    intro k hk hk2
    exact (FCC.comparison ((le_max_right _ _).trans hk)).mpr
      (h k ((le_max_left _ _).trans hk) hk2)

end OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1
