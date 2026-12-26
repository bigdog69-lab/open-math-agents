import Nut8.Cycles
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Relabeling the vertices

Transport arbitrary finite graphs, degrees and real kernel lines
along an equivalence of vertex sets.
-/
namespace EightOrbits
open Finset SimpleGraph Function
noncomputable section

variable {V : Type} [Fintype V] {m : ℕ} [NeZero m]

omit [Fintype V] in
theorem iterate_preserves (G : SimpleGraph V) (g : G ≃g G)
    (n : ℕ) (x y : V) :
    G.Adj x y ↔ G.Adj ((⇑g)^[n] x) ((⇑g)^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',g.map_rel_iff]
    exact ih

theorem cyclic_coordinates (G : SimpleGraph V) (g : G ≃g G)
    (card : Fintype.card V = 8*m)
    (per : ∀ v, minimalPeriod g v = m) :
    ∃ e : (I × ZMod m) ≃ V, Cyclic (G.comap e) := by
  obtain ⟨e,he⟩ := coordinates g.toEquiv card per
  refine ⟨e,fun i j s t r => ?_⟩
  rw [comap_adj,comap_adj,he,he]
  exact iterate_preserves G g r.val _ _

variable (G : SimpleGraph V) [DecidableRel G.Adj] (e : Vert m ≃ V)

theorem relabel_degree (v : Vert m) : (G.comap e).degree v = G.degree (e v) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_bij (fun x _ => e x) ?_ (fun _ _ _ _ he => e.injective he) ?_
  · intro x hx
    simpa [comap_adj] using hx
  · intro y hy
    exact ⟨e.symm y,by simpa [comap_adj] using hy,e.apply_symm_apply y⟩

def AdjNull (w : V → ℝ) : Prop := ∀ v, ∑ u ∈ G.neighborFinset v, w u = 0

theorem relabel_null (w : V → ℝ) :
    GraphNull (G.comap e) (fun v => w (e v)) ↔ AdjNull G w := by
  have h (v : Vert m) :
      ∑ u ∈ (G.comap e).neighborFinset v, w (e u) = ∑ u ∈ G.neighborFinset (e v), w u := by
    refine sum_bij (fun x _ => e x) ?_ (fun _ _ _ _ he => e.injective he) ?_ (fun _ _ => rfl)
    · intro x hx
      simpa [comap_adj] using hx
    · intro y hy
      exact ⟨e.symm y,by simpa [comap_adj] using hy,e.apply_symm_apply y⟩
  constructor
  · intro ha v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [← h x]
    exact ha x
  · intro ha v
    rw [h v,ha]

theorem relabel_line (line : KernelLine (AdjNull G)) : KernelLine (GraphNull (G.comap e)) := by
  obtain ⟨w,hw,h0,hu⟩ := line
  refine ⟨fun v => w (e v),fun v => hw (e v),(relabel_null G e w).mpr h0,fun y hy => ?_⟩
  have hk : AdjNull G (fun v => y (e.symm v)) := by
    rw [← relabel_null G e]
    simpa using hy
  obtain ⟨c,hc⟩ := hu _ hk
  exact ⟨c,fun v => by simpa using hc (e v)⟩

end
end EightOrbits
