import Rows
import Uniform

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- The lower construction is Strachan's truncated octahedron.
-- We count its vertices and edges directly in sum-level coordinates.

namespace FCC
open OMA.S_fcc_clusters_have_most_contacts_large_n

def population (m : ℕ) := 16*m^3+15*m^2+6*m+1
def deficit (m : ℕ) := 48*m^2+30*m+6

theorem nominal_counts {m : ℕ} (hm : 100 ≤ m) :
    (poly m 0 0 0).card = population m ∧
    J (poly m 0 0 0) = deficit m := by
  have hs {n : ℕ} : Small m (0 : Fin n → ℤ) := by
    intro i
    simp
  have h : (J (poly m 0 0 0):ℝ) = 48*(m:ℝ)^2+30*m+6 := by
    rw [J_poly hm hs hs hs]
    simp [Fit.rectangles,Fit.reals,Fit.pairSum,Fit.oppositeSum,Fit.pairProd,Fin.sum_univ_six]
    ring
  unfold population deficit
  exact ⟨by exact_mod_cast nominal_card hm, by exact_mod_cast h⟩

private theorem index_set (s : Finset Site) {r : ℤ} (h : ∀ x ∈ s, level x = r)
    (n : ℕ) (hn : s.card = n) :
    ∃ x : Fin n → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧ 2*contacts x = oriented s embed := by
  subst n
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let φ : Fin s.card → Site := fun i => (e i).val
  let x : Fin s.card → Fin 3 → ℝ := fun i => embed (φ i)
  have hi : Function.Injective φ := fun _ _ hh => e.injective (Subtype.ext hh)
  have hp : Packing x := by
    intro i j hij
    exact embed_sep ((h _ (e i).property).trans (h _ (e j).property).symm) (hi.ne hij)
  have hsur : ∀ j ∈ s, ∃ i ∈ Finset.univ, φ i = j := by
    intro j hj
    exact ⟨e.symm ⟨j,hj⟩, Finset.mem_univ _, by simp [φ]⟩
  refine ⟨x,fun i => embed_mem _,hp,?_⟩
  rw [← oriented_univ]
  exact oriented_congr _ _ _ _ φ (fun i _ => (e i).property) hi hsur (fun _ _ _ _ => Iff.rfl)

/-- The lower witness has the asserted count already for m ≥ 100. -/
theorem witness {m : ℕ} (hm : 100 ≤ m) :
    ∃ x : Fin (population m) → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧
      contacts x + deficit m = 6 * population m := by
  obtain ⟨hn,hj⟩ := nominal_counts hm
  have hs : ∀ x ∈ poly m 0 0 0, level x = 6*(m:ℤ) := fun _ h => (mem_poly.mp h).1
  obtain ⟨x,hx,hp,he⟩ := index_set _ hs _ hn
  refine ⟨x,hx,hp,?_⟩
  have h := Line.poly_exact m 0 0 0
  omega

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

theorem large_population {m : ℕ} (hm : M ≤ m) : N₀ ≤ population m := by
  have h := Nat.pow_le_pow_left hm 3
  unfold N₀ population
  omega

/-- Arbitrary FCC packings at a truncated-octahedron population. -/
theorem upper_nominal {m : ℕ} (hm : M ≤ m)
    (x : Fin (population m) → Fin 3 → ℝ) (hx : ∀ i, x i ∈ A) (hp : Packing x) :
    contacts x + deficit m ≤ 6 * population m := by
  have hb := integer_bound (large_population hm) x hx hp
  have h : (deficit m:ℤ) ≤ 6*(population m:ℤ) - contacts x := by
    unfold deficit
    push_cast
    apply rounding (by positivity)
    unfold population at hb
    push_cast at hb
    exact hb
  omega

/-- Exact equality for the supremum cA in the original project definition. -/
theorem exact_nominal {m : ℕ} (hm : M ≤ m) :
    cA (population m) + deficit m = 6 * population m := by
  obtain ⟨x,hx,hp,he⟩ := witness (show 100 ≤ m by have := M_large; omega)
  let U := {e | ∃ x : Fin (population m) → Fin 3 → ℝ,
    (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = e}
  have hxU : contacts x ∈ U := ⟨x,hx,hp,rfl⟩
  have hmax : IsGreatest U (contacts x) := by
    refine ⟨hxU,?_⟩
    rintro _ ⟨y,hy,hpy,rfl⟩
    have h := upper_nominal hm y hy hpy
    omega
  change sSup U + _ = _
  rw [hmax.csSup_eq,he]

/-- An error of precisely 21/16 fails infinitely often. -/
theorem sharp_nominal {m : ℕ} (hm : M ≤ m) :
    (6 * (population m:ℝ) - cA (population m) + 21/16)^3 <
      432 * (population m:ℝ)^2 := by
  have h : (cA (population m):ℝ) + deficit m = 6*(population m:ℝ) := by
    exact_mod_cast exact_nominal hm
  rw [show 6*(population m:ℝ) - cA (population m) = deficit m by linarith only [h]]
  unfold deficit population
  push_cast
  have gap : 0 < 1404*(m:ℝ)^3 + 17091*(m:ℝ)^2/16 + 47547*(m:ℝ)/128 +
      167859/4096 := by positivity
  linarith only [gap]

end FCC
