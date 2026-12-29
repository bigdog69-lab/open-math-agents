import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
import JCode

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JointCode Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

lemma fac_eq (n : ℕ) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ,Nat.mul_comm]

lemma bin_eq (n j : ℕ) : bin n j=n.choose j := by
  unfold bin
  split
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  rw [fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

lemma total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

lemma every_ok {m : ℕ} {f : ℕ → Bool} (h : every m f=true) (i : ℕ) (hi : i < m) :
    f i=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|g
    · exact ih h.1 g
    · exact g.symm ▸ h.2

lemma move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
    (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
  let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
  have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
    rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
    simp [f]
  rw [e]
  apply sum_subset
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    have := mem_range.mp ht
    exact mem_range.mpr (by omega)
  · intro b hb hn
    by_cases h : j ≤ b
    · have hlt : m-i < b-j := by
        by_contra e'
        exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
      simp [f,h,Nat.choose_eq_zero_of_lt hlt]
    simp [f,h]

/-- Compute all coefficients with two short one-dimensional sums. -/
lemma weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
    weight m (y-x.val) i.val g =
      ∑ b : Fin (m+1),g b.val * AquilaGeneral.V m y x i b := by
  unfold weight AquilaGeneral.V
  simp_rw [total_eq,bin_eq,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  let C (j : ℕ) := (-1:ℤ)^j * (i.val.choose j:ℤ) * ((y-x.val+i.val).choose j:ℤ)
  let f (j b : ℕ) := g b * (if j ≤ b then C j * ((m-i.val).choose (b-j):ℤ) else 0)
  change _ = ∑ j : Fin (m+1),∑ b : Fin (m+1),f j.val b.val
  have hf (j : ℕ) : (∑ b : Fin (m+1),f j b.val) = ∑ b ∈ range (m+1),f j b :=
    Fin.sum_univ_eq_sum_range (f j) (m+1)
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ b ∈ range (m+1),f j b)]
  trans ∑ j ∈ range (i.val+1),∑ b ∈ range (m+1),f j b
  · apply sum_congr rfl
    intro j hj
    have hji : j ≤ i.val := by have := mem_range.mp hj; omega
    rw [← Finset.mul_sum,move_sum hji (by omega : i.val ≤ m) g,Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    dsimp [f,C]
    split <;> ring
  · apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hlt : i.val < j := by simp at hj; omega
    simp [f,C,Nat.choose_eq_zero_of_lt hlt]

theorem v_end (m y : ℕ) (x i : Fin (m+1)) (h : y=x.val) :
    AquilaGeneral.V m y x i (Fin.last m) = (-1:ℤ)^i.val := by
  unfold AquilaGeneral.V
  rw [sum_eq_single i]
  · simp [h,show i.val ≤ m by omega]
  · intro j _ hn
    have : j.val ≠ i.val := fun e => hn (Fin.ext e)
    rcases lt_or_gt_of_ne this with hl|hl
    · have e : m-i.val < m-j.val := by omega
      simp [Nat.choose_eq_zero_of_lt e]
    · simp [Nat.choose_eq_zero_of_lt hl]
  · simp

end JointAquila
end
end
