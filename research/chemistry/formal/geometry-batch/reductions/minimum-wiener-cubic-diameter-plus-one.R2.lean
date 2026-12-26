import OMAStatements.S_minimum_wiener_cubic_diameter_plus_one

-- Credit: @bigdog69-lab
/- Prizmic, arXiv 2612.04745, Question 7.1 at degree three.
   The +36 lower bound at 40 and 42 was also established by The Omega
   Institute (trureturing, PrizmicOrder40Bound and PrizmicOrder42Bound).
   For n ≥ 44, the proposed +45 improvement counts short paths between
   shells of two remote vertices. A short second shell forces a triangle
   or a square. For full second shells, count the possible paths of length
   at most four from a first shell to the opposite second and third shells.
   The diameter floor uses Buset, Discrete Appl. Math. 101 (2000), 53-61.
   The last comparison only asks to beat graphs exceeding the diameter
   limit. In particular it allows ties. -/
namespace OMA.R_minimum_wiener_cubic_diameter_plus_one_R2
open OMA.S_minimum_wiener_cubic_diameter_plus_one

def H1 : Prop :=
  ∀ n : ℕ, 40 ≤ n → ∀ G : SimpleGraph (Fin n), ConnCubic G → 7 ≤ G.diam →
    4*n*n + (if 44 ≤ n then 90 else 72) ≤ 2*wiener G + 37*n

def H2 : Prop :=
  ∀ n : ℕ, Even n → 40 ≤ n → n ≤ 44 →
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      2*wiener G + 37*n < 4*n*n + (if 44 ≤ n then 90 else 72)

def H3 : Prop := ∀ n : ℕ, Even n → 40 ≤ n → n ≤ 44 → 5 ≤ D n

def H4 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → (n < 40 ∨ 44 < n) →
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ D n + 1 ∧
      ∀ H : SimpleGraph (Fin n), ConnCubic H → D n + 1 < H.diam → wiener G ≤ wiener H

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_minimum_wiener_cubic_diameter_plus_one.main := by
  classical
  intro lower witness floorD outside n he hn
  have comparison : ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ D n + 1 ∧
      ∀ H : SimpleGraph (Fin n), ConnCubic H → D n + 1 < H.diam → wiener G ≤ wiener H := by
    by_cases h : n < 40 ∨ 44 < n
    · exact outside n he hn h
    have hl : 40 ≤ n := by omega
    have hd := floorD n he hl (by omega)
    obtain ⟨G,hG,hw⟩ := witness n he hl (by omega)
    have lt : ∀ H : SimpleGraph (Fin n), ConnCubic H → D n + 1 < H.diam →
        wiener G < wiener H := by
      intro H hH hD
      have hb := lower n hl H hH (by omega)
      omega
    refine ⟨G,hG,?_,fun H hH hD => Nat.le_of_lt (lt H hH hD)⟩
    apply Nat.le_of_not_gt
    intro hD
    exact (Nat.lt_irrefl _) (lt G hG hD)
  obtain ⟨G,hG,hd,hcomp⟩ := comparison
  have good : ∃ w : ℕ, ∃ K : SimpleGraph (Fin n),
      ConnCubic K ∧ K.diam ≤ D n + 1 ∧ wiener K = w :=
    ⟨wiener G,G,hG,hd,rfl⟩
  obtain ⟨K,hK,hkd,hw⟩ := Nat.find_spec good
  have best : ∀ H : SimpleGraph (Fin n), ConnCubic H → H.diam ≤ D n + 1 →
      wiener K ≤ wiener H := by
    intro H hH hdH
    rw [hw]
    exact Nat.find_min' good ⟨H,hH,hdH,rfl⟩
  refine ⟨K,hK,?_,hkd⟩
  intro H hH
  rcases le_or_gt H.diam (D n + 1) with hdH | hdH
  · exact best H hH hdH
  · exact Nat.le_trans (best G hG hd) (hcomp H hH hdH)

end OMA.R_minimum_wiener_cubic_diameter_plus_one_R2
