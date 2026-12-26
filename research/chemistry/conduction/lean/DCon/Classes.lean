import DCon.Links

/-! # Totals over proportionality classes -/
namespace Conduct
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def cores (P : Mat V) : Finset V := univ.filter fun x => P x x ≠ 0
def others (P : Mat V) : Finset V := (cores P)ᶜ

variable {P : Mat V} {i j : V}

omit [DecidableEq V] in
@[simp] theorem mem_cores : i ∈ cores P ↔ P i i ≠ 0 := by simp [cores]
@[simp] theorem mem_others : i ∈ others P ↔ P i i = 0 := by simp [others]

open scoped Classical in
def blockOf (P : Mat V) (x : V) : Finset V := (cores P).filter (Linked P x)

omit [DecidableEq V] in
@[simp] theorem mem_blockOf : j ∈ blockOf P i ↔ P j j ≠ 0 ∧ Linked P i j := by
  classical
  simp [blockOf]

omit [DecidableEq V] in
theorem Linked.blocks (h : Linked P i j) : blockOf P i = blockOf P j := by
  ext x
  simp only [mem_blockOf]
  exact and_congr_right fun _ => ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

/-- If the total of the cores is -1, and every class has total
t - 1, then 0 < t < 1 as soon as two classes are present. -/
theorem class_bounds (hi : P i i ≠ 0) (hj : P j j ≠ 0) (hne : ¬ Linked P i j)
    {w : V → ℚ} {t : ℚ} (total : ∑ x ∈ cores P, w x = -1)
    (each : ∀ x, P x x ≠ 0 → ∑ y ∈ blockOf P x, w y = t - 1) :
    0 < t ∧ t < 1 := by
  classical
  let B := (cores P).image (blockOf P)
  have mem (x : V) (hx : P x x ≠ 0) : blockOf P x ∈ B :=
    mem_image_of_mem _ (mem_cores.mpr hx)
  have diff : blockOf P i ≠ blockOf P j := by
    intro he
    have h : j ∈ blockOf P i := he.symm ▸ mem_blockOf.mpr ⟨hj,linked_self P j⟩
    exact hne (mem_blockOf.mp h).2
  have big : 1 < B.card := one_lt_card.mpr ⟨_,mem i hi,_,mem j hj,diff⟩
  have union : B.biUnion id = cores P := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,hxs⟩ := mem_biUnion.mp hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hs
      exact mem_cores.mpr (mem_blockOf.mp hxs).1
    · intro hx
      exact mem_biUnion.mpr ⟨_,mem x (mem_cores.mp hx),mem_blockOf.mpr
        ⟨mem_cores.mp hx,linked_self P x⟩⟩
  have disj : (↑B : Set (Finset V)).PairwiseDisjoint id := by
    intro s hs u hu hsu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro z hx hy
    exact hsu ((mem_blockOf.mp hx).2.trans (mem_blockOf.mp hy).2.symm).blocks
  have h : -1 = (B.card:ℚ)*(t-1) := by
    calc
      _ = ∑ x ∈ B.biUnion id, w x := by rw [union,total]
      _ = ∑ _ ∈ B, (t-1) := by
        rw [sum_biUnion disj]
        apply sum_congr rfl
        intro s hs
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
        exact each x (mem_cores.mp hx)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have r : (1:ℚ) < B.card := by exact_mod_cast big
  have pos : (0:ℚ) < B.card := lt_trans zero_lt_one r
  constructor
  · exact (mul_lt_mul_iff_right₀ pos).mp (by rw [mul_zero]; linarith)
  · exact (mul_lt_mul_iff_right₀ pos).mp (by rw [mul_one]; linarith)

end
end Conduct
