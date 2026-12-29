import KleinFour

/-!
# A second certificate for twelve terminals

Use a lower bound doubled to permit half-integer site weights.
An odd cut with no tight edge crossing it forces strict inequality.
-/

namespace Isolated
open KleinSites

def feasible (d : Metric) (w : Site → ℕ) :=
  ∀ x y, x ≠ y → w x + w y ≤ 2 * d x y

def closedCut (d : Metric) (w s : Site → ℕ) :=
  ∀ x y, x ≠ y → w x + w y = 2 * d x y → s x = s y

def heads (s : Site → ℕ) : List Edge → ℕ
  | [] => 0
  | (x,_) :: m => s x + heads s m

lemma charge (d : Metric) (w s : Site → ℕ)
    (h : feasible d w) (c : closedCut d w s) (m : List Edge)
    (hne : ∀ e ∈ m, e.1 ≠ e.2) :
    tally w m ≤ 2 * pairsCost d m ∧
    (tally w m = 2 * pairsCost d m → tally s m = 2 * heads s m) := by
  induction m with
  | nil => exact ⟨le_refl _, fun _ => rfl⟩
  | cons e ms ih =>
    obtain ⟨x,y⟩ := e
    have hn : x ≠ y := hne (x,y) List.mem_cons_self
    have h1 := h x y hn
    obtain ⟨h2,he⟩ := ih (fun e hm => hne e (List.mem_cons_of_mem _ hm))
    change w x + (w y + tally w ms) ≤ 2 * (d x y + pairsCost d ms) ∧
      (w x + (w y + tally w ms) = 2 * (d x y + pairsCost d ms) →
        s x + (s y + tally s ms) = 2 * (s x + heads s ms))
    refine ⟨by omega, fun hb => ?_⟩
    have a := c x y hn (by omega)
    have b := he (by omega)
    omega

/-- Equality at an integer lower bound. -/
theorem tight (d : Metric) (w : Site → ℕ) (m : List Edge) (k : ℕ)
    (h : ∀ x y, x ≠ y → w x + w y ≤ 2 * d x y)
    (hw : tally w witness = 2 * k)
    (hm : Perfect m) (hc : pairsCost d m = k) :
    IsLeast {z | ∃ l, Perfect l ∧ pairsCost d l = z} k := by
  refine ⟨⟨m,hm,hc⟩,?_⟩
  rintro z ⟨l,hl,rfl⟩
  have h0 := (charge d w (fun _ => 0) h (fun _ _ _ _ => rfl) l hl.2).1
  rw [total hl, hw] at h0
  omega

/-- Strict inequality at the first integer bound and equality at its successor. -/
theorem successor (d : Metric) (w s : Site → ℕ) (m : List Edge) (k : ℕ)
    (h : ∀ x y, x ≠ y → w x + w y ≤ 2 * d x y)
    (c : ∀ x y, x ≠ y → w x + w y = 2 * d x y → s x = s y)
    (hw : tally w witness = 2 * k) (odd : tally s witness % 2 = 1)
    (hm : Perfect m) (hc : pairsCost d m = k + 1) :
    IsLeast {z | ∃ l, Perfect l ∧ pairsCost d l = z} (k + 1) := by
  refine ⟨⟨m,hm,hc⟩,?_⟩
  rintro z ⟨l,hl,rfl⟩
  obtain ⟨h1,h2⟩ := charge d w s h c l hl.2
  rw [total hl,hw] at h1
  rw [total hl,hw,total hl] at h2
  omega

end Isolated
