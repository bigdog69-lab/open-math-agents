import Uniform

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).

namespace FCC.Cells
open OMA.S_fcc_clusters_have_most_contacts_large_n
open Finset

abbrev V := Fin 3 → ℤ

def cell (r : ℤ) (v : V) : Site :=
  let h := (v 0+v 1+v 2)/2
  ![h-v 2,h-v 1,h-v 0,r-h]

noncomputable def fcc (v : V) : Fin 3 → ℝ := fun i => (v i:ℝ)/Real.sqrt 2

theorem inj (r : ℤ) : Function.Injective (cell r) := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [cell] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> omega

theorem cell_props (r : ℤ) {v : V} (he : Even (∑ i, v i)) :
    level (cell r v) = r ∧ embed (cell r v) = fcc v := by
  rw [Fin.sum_univ_three] at he
  obtain ⟨k,hk⟩ := he
  let h := (v 0+v 1+v 2)/2
  have hh : h = k := by dsimp [h]; omega
  constructor
  · change h-v 2 + (h-v 1) + (h-v 0) + (r-h) = r
    omega
  · have h0 : ((h-v 2:ℤ):ℝ) + (h-v 1:ℤ) = v 0 := by
      exact_mod_cast (show h-v 2+(h-v 1) = v 0 by omega)
    have h1 : ((h-v 2:ℤ):ℝ) + (h-v 0:ℤ) = v 1 := by
      exact_mod_cast (show h-v 2+(h-v 0) = v 1 by omega)
    have h2 : ((h-v 1:ℤ):ℝ) + (h-v 0:ℤ) = v 2 := by
      exact_mod_cast (show h-v 1+(h-v 0) = v 2 by omega)
    funext i
    fin_cases i
    · exact congrArg (fun a : ℝ => a / Real.sqrt 2) h0
    · exact congrArg (fun a : ℝ => a / Real.sqrt 2) h1
    · exact congrArg (fun a : ℝ => a / Real.sqrt 2) h2

theorem contact_iff (x y : V) :
    sqDist (fcc x) (fcc y) = 1 ↔ ∑ i, (x i-y i)^2 = 2 := by
  have h : sqDist (fcc x) (fcc y) = (↑(∑ i, (x i-y i)^2) : ℝ)/2 := by
    simp only [sqDist,fcc,← sub_div,div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Fin.sum_univ_three]
    push_cast
    ring
  rw [h,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),one_mul]
  exact_mod_cast Iff.rfl

def directed (s : Finset V) : ℕ :=
  ((s ×ˢ s).filter (fun p => ∑ i, (p.1 i-p.2 i)^2 = 2)).card

theorem directed_eq (s : Finset V) {r : ℤ} (h : ∀ v ∈ s, Even (∑ i, v i)) :
    directed s = oriented (s.image (cell r)) embed := by
  classical
  have ha : directed s = oriented s fcc := by
    unfold directed oriented
    apply congrArg Finset.card
    ext ⟨x,y⟩
    simp only [mem_arrows,mem_filter,mem_product,contact_iff,and_assoc]
  rw [ha]
  apply oriented_congr s _ _ _ (cell r) (fun _ hv => mem_image_of_mem _ hv) (inj r)
    (fun _ hm => mem_image.mp hm)
  intro v hv w hw
  rw [(cell_props r (h v hv)).2,(cell_props r (h w hw)).2]

/-- No compression assumption is needed. -/
theorem integer_sites (s : Finset V) (hs : N₀ ≤ s.card)
    (hev : ∀ v ∈ s, Even (∑ i, v i)) :
    432*(s.card:ℤ)^2 ≤ (6*(s.card:ℤ) - ((directed s / 2:ℕ):ℤ) + 2)^3 := by
  obtain ⟨m,h⟩ := find_shell hs
  apply edge_bound h (s := s.image (cell (6*(m:ℤ))))
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (cell_props _ (hev w hw)).1
  · exact card_image_of_injective _ (inj _)
  · rw [← directed_eq _ hev]
    omega

end FCC.Cells

namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1

/-- A one-sided edge estimate with bounded additive error, for all large sizes. -/
def H3 : Prop :=
  let w (v : Fin 3 → ℤ) : ℤ := ∑ i, (100 * v i - 2 ^ i.val) ^ 2
  ∃ n₀ : ℕ, ∀ A : Finset (Fin 3 → ℤ), n₀ ≤ A.card → (∀ v ∈ A, Even (∑ i, v i)) →
    (∀ v ∈ A, ∀ r : Fin 3 → ℤ, (∑ i, r i^2) = 2 → ∀ m : ℤ,
      w (fun i => v i - m * r i) < w v → (fun i => v i - m * r i) ∈ A) →
    let e := ((A ×ˢ A).filter (fun p => ∑ i, (p.1 i - p.2 i)^2 = 2)).card / 2
    432 * (A.card : ℤ)^2 ≤ (6 * (A.card : ℤ) - (e : ℤ) + 2)^3


/-- The exact H3 declaration from PR #379200. -/
theorem solved : H3 := by
  refine ⟨FCC.N₀, ?_⟩
  intro A hA hEven _
  exact FCC.Cells.integer_sites A hA hEven

end OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1
