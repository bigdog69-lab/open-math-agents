import Nut8.Relabel
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The adjacency matrix and the kernel condition -/
namespace EightOrbits
open Matrix SimpleGraph Module LinearMap
noncomputable section

variable {V : Type} [Fintype V]

theorem rank_multiple {F : Type} [Field F] (A : Matrix V V F) (card : 0 < Fintype.card V)
    (rk : A.rank = Fintype.card V - 1) (w : V → F)
    (hw : ∀ x, w x ≠ 0) (h0 : A *ᵥ w = 0) :
    ∀ y, A *ᵥ y = 0 → ∃ c : F, ∀ v, y v = c * w v := by
  let K := LinearMap.ker A.mulVecLin
  have hk : finrank F K = 1 := by
    have he := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi] at he
    unfold Matrix.rank at rk
    unfold K
    omega
  let z : K := ⟨w, LinearMap.mem_ker.mpr h0⟩
  have hn : z ≠ 0 := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp card
    exact fun h => hw x (congrArg (fun k : K => k.val x) h)
  intro y hy
  let q : K := ⟨y, LinearMap.mem_ker.mpr hy⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hk hn q
  exact ⟨c, fun v => congrArg (fun k : K => k.val v) hc.symm⟩

theorem rank_line (A : Matrix V V ℝ) (card : 0 < Fintype.card V)
    (rk : A.rank = Fintype.card V - 1) (w : V → ℝ)
    (hw : ∀ x, w x ≠ 0) (h0 : A *ᵥ w = 0) :
    KernelLine (fun y => A *ᵥ y = 0) := by
  exact ⟨w,hw,h0,rank_multiple A card rk w hw h0⟩

theorem adj_line (G : SimpleGraph V) [DecidableRel G.Adj] (card : 0 < Fintype.card V)
    (rk : (G.adjMatrix ℝ).rank = Fintype.card V - 1)
    (w : V → ℝ) (hw : ∀ v, w v ≠ 0) (h0 : (G.adjMatrix ℝ) *ᵥ w = 0) :
    KernelLine (AdjNull G) := by
  have he : AdjNull G = (fun y => (G.adjMatrix ℝ) *ᵥ y = 0) := by
    funext y
    exact propext (by simp only [AdjNull, funext_iff, adjMatrix_mulVec_apply, Pi.zero_apply])
  rw [he]
  exact rank_line _ card rk w hw h0

end
end EightOrbits
