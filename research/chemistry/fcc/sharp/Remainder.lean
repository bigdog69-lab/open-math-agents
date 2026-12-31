import Balance

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.


namespace FCC

/-- All sufficiently large scales, without a parity restriction. -/
def scale (k : ℕ) : ℕ := k

/-- Compare every population in a cubic shell at once. -/
def Competitive (k : ℕ) (s : Finset Site) : Prop :=
  (∀ x ∈ s, level x = 6 * (scale k : ℤ)) ∧
  (16 * (scale k:ℝ)^3 ≤ s.card ∧ (s.card:ℝ) ≤ 16 * (scale k:ℝ)^3 + 50 * (scale k:ℝ)^2) ∧
  Balanced s ∧ (J s : ℝ) ≤ 48 * (scale k:ℝ)^2 + 120 * (scale k:ℝ)

end FCC

section LocalCostPart

namespace FCC
open Finset

/-- The two geometric line estimates separated at the intersection. -/
def LineCosts (m : ℝ) (s p : Finset Site) : Prop :=
  23 * ((s \ p).card : ℝ) ≤ 10*m*((J s : ℝ)-J (s ∩ p)) ∧
  10*m*((J p : ℝ)-J (s ∩ p)) ≤ 17 * ((p \ s).card : ℝ)

/-- Gain in the projection count relative to the signed population difference. -/
theorem stability_cost {m : ℝ} {s p : Finset Site} (h : LineCosts m s p) :
    ∃ E : ℝ, |(s.card : ℝ)-p.card| ≤ E ∧
      2*((s.card : ℝ)-p.card)+3*E/10 ≤ m*((J s : ℝ)-J p) := by
  have ha : ((s \ p).card : ℝ) + (s ∩ p).card = s.card := by
    exact_mod_cast card_sdiff_add_card_inter s p
  have hb : ((p \ s).card : ℝ) + (s ∩ p).card = p.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter p s
  have hp : (0 : ℝ) ≤ (s \ p).card := by positivity
  have hq : (0 : ℝ) ≤ (p \ s).card := by positivity
  refine ⟨((s \ p).card : ℝ) + (p \ s).card, abs_le.mpr ⟨?_,?_⟩, ?_⟩
  · linarith only [ha,hb,hp]
  · linarith only [ha,hb,hq]
  · linarith only [ha,hb,hp,h.1,h.2]

namespace Fit

noncomputable def predicted (m : ℝ) (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) : ℝ :=
  nominal m + m^2*weighted (reals p) (reals q) (reals r) +
  m*(directQuad (reals p) (reals q) (reals r) +
    lin (weighted (reals p) (reals q) (reals r)) (∑ i, (reals p i + reals q i)))

/-- A sufficient finite certificate using the actual set of comparison sites.
The projection equation and the population remainder refer to the same shifts. -/
theorem of_set {k : ℕ} {s P : Finset Site}
    (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ) {T : ℝ}
    (hz : |weighted (reals p) (reals q) (reals r)| ≤ 3*(scale k : ℝ)/50)
    (hr : (∑ i, (residual (reals p) (reals q) i)^2) ≤ 1)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r))
    (htm : T ≤ 3*(scale k : ℝ)/100)
    (hh : |(P.card : ℝ)-predicted (scale k) p q r| ≤ 78*T^3/25 + 29*T^2 + 25*T)
    (hj : (J P : ℝ) = rectangles (scale k) (reals p) (reals q) (reals r))
    (hc : LineCosts (scale k) s P) :
    Fitted (scale k) s.card (J s) := by
  obtain ⟨E,hw,hd⟩ := stability_cost hc
  rw [hj] at hd
  refine of_support p q r (P := P.card) hz hr ht0 ht htm hh ?_ ?_ hw hd ?_
  · unfold predicted
    ring
  · rfl
  · exact ⟨(J P:ℤ), by simpa using hj.symm⟩

end Fit
end FCC

end LocalCostPart


section PolynomialPart

/-!
A polynomial remainder bound for the fourteen perturbed supports.
The exact count formula is separated from the inequalities, so this
file does not need an ordering of unit steps on the boundary.
-/

namespace FCC.Fit

noncomputable section

/-- Inclusion-exclusion expression with four individual upper caps
and six cuts on the coordinate pairs. -/
def exactSize (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  let f := fun t : ℝ => (t+1)*(t+2)*(t+3)/6
  let Q := ∑ i, q i
  f (6*m+Q) - (∑ i, f (3*m+Q-p i-q i-1)) -
    ∑ j, (let a := m + pairSum p j - r j
          let b := m + oppositeSum q j - r j
          b*(b+1)*(3*a-b+1)/6)

private def vertexTerm (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  p i ^ 3 - 3*(p i)^2*((∑ k, q k)-q i)

private def edgeTerm (a b r : ℝ) : ℝ :=
  2*r^3 - 3*(a+b)*r^2 + 6*a*b*r

private def cubicTerm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ i, vertexTerm p q i) + (∑ i, vertexTerm q p i) +
    ∑ j, edgeTerm (pairSum p j) (oppositeSum q j) (r j)

private def quadraticTerm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  (∑ j, (pairSum p j + oppositeSum q j)*r j) - normSq p q r

private def linearTerm (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  2*(∑ i, p i) + 2*(∑ i, q i) + ∑ j, r j

private theorem expansion (m : ℝ) (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    6*(exactSize m p q r - (nominal m + m^2*weighted p q r +
      m*(directQuad p q r + lin (weighted p q r) (∑ i, (p i+q i))))) =
      cubicTerm p q r + 3*quadraticTerm p q r + linearTerm p q r := by
  simp [exactSize, nominal, weighted, directQuad, lin, cubicTerm, quadraticTerm,
    linearTerm, vertexTerm, edgeTerm, pairSum, oppositeSum, pairProd, normSq,
    Fin.sum_univ_four, Fin.sum_univ_six]
  ring

private theorem product_bound (a b r T : ℝ) (ht : 0 ≤ T) (hr : |r| ≤ T)
    (hab : a^2+b^2 ≤ 2*T^2) :
    |6*a*b*r| ≤ T*(a^2+b^2) + 5*T*r^2 := by
  rcases ht.eq_or_lt with h | h
  · have he : r = 0 := abs_nonpos_iff.mp (by linarith only [hr, h])
    simp [he, ← h]
  have hab' : 2*|a| * |b| ≤ a^2+b^2 := by
    linarith only [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
  have h' : 12*T*|r| ≤ 4*T^2 + 9*r^2 := by
    linarith only [sq_nonneg (2*T-3*|r|), sq_abs r]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_right hab' (mul_nonneg ht (abs_nonneg r)),
    mul_le_mul_of_nonneg_right h' (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    mul_le_mul_of_nonneg_right hab (sq_nonneg r), mul_nonneg (sq_nonneg T) (sq_nonneg r)]

private theorem edge_bound (a b r T : ℝ) (ht : 0 ≤ T) (hr : |r| ≤ T)
    (hab : a^2+b^2 ≤ 2*T^2) :
    |edgeTerm a b r| ≤ T*(a^2+b^2) + 13*T*r^2 := by
  have hx : (a+b)^2 ≤ (2*T)^2 := by
    linarith only [hab, sq_nonneg (a-b)]
  have ha : |a+b| ≤ 2*T := by
    have ha' := sq_le_sq.mp hx
    rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*T)] at ha'
  have hlo : -8*T ≤ 2*r - 3*(a+b) := by
    linarith only [(abs_le.mp hr).1, (abs_le.mp ha).2]
  have hhi : 2*r - 3*(a+b) ≤ 8*T := by
    linarith only [(abs_le.mp hr).2, (abs_le.mp ha).1]
  obtain ⟨hp, hq⟩ := abs_le.mp (product_bound a b r T ht hr hab)
  unfold edgeTerm
  apply abs_le.mpr
  constructor
  · linarith only [hp, mul_le_mul_of_nonneg_right hlo (sq_nonneg r)]
  · linarith only [hq, mul_le_mul_of_nonneg_right hhi (sq_nonneg r)]

private theorem vertex_bound (p q : Fin 4 → ℝ) (T : ℝ)
    (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) (i : Fin 4) :
    |vertexTerm p q i| ≤ 10*T*(p i)^2 := by
  have h3 : |(∑ k, q k)-q i| ≤ 3*T := by
    rw [Fin.sum_univ_four]
    apply abs_le.mpr
    fin_cases i <;> constructor <;> simp <;>
      linarith only [(abs_le.mp (hq 0)).1, (abs_le.mp (hq 0)).2,
        (abs_le.mp (hq 1)).1, (abs_le.mp (hq 1)).2,
        (abs_le.mp (hq 2)).1, (abs_le.mp (hq 2)).2,
        (abs_le.mp (hq 3)).1, (abs_le.mp (hq 3)).2]
  have hlo : -10*T ≤ p i - 3*((∑ k, q k)-q i) := by
    linarith only [(abs_le.mp (hp i)).1, (abs_le.mp h3).2]
  have hhi : p i - 3*((∑ k, q k)-q i) ≤ 10*T := by
    linarith only [(abs_le.mp (hp i)).2, (abs_le.mp h3).1]
  unfold vertexTerm
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hlo (sq_nonneg (p i))]
  · linarith only [mul_le_mul_of_nonneg_right hhi (sq_nonneg (p i))]

private def sqSum {n : ℕ} (p : Fin n → ℝ) : ℝ := ∑ i, (p i)^2

private theorem sqSum_nonneg {n : ℕ} (p : Fin n → ℝ) : 0 ≤ sqSum p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem coordinate_bound {n : ℕ} (p : Fin n → ℝ) {T : ℝ}
    (ht : 0 ≤ T) (h : sqSum p ≤ T^2) (i : Fin n) :
    |p i| ≤ T := by
  have hi : (p i)^2 ≤ sqSum p :=
    Finset.single_le_sum (f := fun j => (p j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have ha := sq_le_sq.mp (hi.trans h)
  rwa [abs_of_nonneg ht] at ha

private theorem pair_bounds (p : Fin 4 → ℝ) (j : Fin 6) :
    (pairSum p j)^2 ≤ 2*sqSum p ∧ (oppositeSum p j)^2 ≤ 2*sqSum p := by
  fin_cases j <;> constructor <;>
    simp [pairSum, oppositeSum, sqSum, Fin.sum_univ_four] <;>
    linarith only [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3),
      sq_nonneg (p 0-p 1), sq_nonneg (p 0-p 2), sq_nonneg (p 0-p 3),
      sq_nonneg (p 1-p 2), sq_nonneg (p 1-p 3), sq_nonneg (p 2-p 3)]

private theorem all_pairs (p : Fin 4 → ℝ) :
    (∑ j, (pairSum p j)^2) ≤ 6*sqSum p ∧
    (∑ j, (oppositeSum p j)^2) ≤ 6*sqSum p := by
  simp [sqSum, pairSum, oppositeSum, Fin.sum_univ_six, Fin.sum_univ_four]
  constructor <;>
    linarith only [sq_nonneg (p 0-p 1), sq_nonneg (p 0-p 2), sq_nonneg (p 0-p 3),
      sq_nonneg (p 1-p 2), sq_nonneg (p 1-p 3), sq_nonneg (p 2-p 3)]

private theorem sum_vertices (p q : Fin 4 → ℝ) {T : ℝ}
    (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) :
    |∑ i, vertexTerm p q i| ≤ 10*T*sqSum p := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [sqSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => vertex_bound p q T hp hq i

private theorem cubic_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {T : ℝ} (ht : 0 ≤ T) (hs : T^2 = sqSum p + sqSum q + sqSum r)
    (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) (hr : ∀ j, |r j| ≤ T) :
    |cubicTerm p q r| ≤ 16*T^3 := by
  have hpoint (j : Fin 6) :
      (pairSum p j)^2 + (oppositeSum q j)^2 ≤ 2*T^2 := by
    linarith only [(pair_bounds p j).1, (pair_bounds q j).2, hs, sqSum_nonneg r]
  have he : |∑ j, edgeTerm (pairSum p j) (oppositeSum q j) (r j)| ≤
      ∑ j, (T*((pairSum p j)^2 + (oppositeSum q j)^2) + 13*T*(r j)^2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => edge_bound _ _ _ T ht (hr j) (hpoint j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum] at he
  change _ ≤ T*((∑ j, (pairSum p j)^2) + ∑ j, (oppositeSum q j)^2) +
    13*T*sqSum r at he
  have hv := sum_vertices p q hp hq
  have hw := sum_vertices q p hq hp
  unfold cubicTerm
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) he).trans
  linarith only [hv, hw, congrArg (fun z => T*z) hs,
    mul_le_mul_of_nonneg_left (all_pairs p).1 ht,
    mul_le_mul_of_nonneg_left (all_pairs q).2 ht, mul_nonneg ht (sqSum_nonneg r)]

private theorem quadratic_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {T : ℝ} (ht : T^2 = normSq p q r) (hs : T^2 = sqSum p + sqSum q + sqSum r) :
    |quadraticTerm p q r| ≤ 7*T^2 := by
  have hpoint (a b c : ℝ) : |(a+b)*c| ≤ (a^2+b^2)+c^2 := by
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg (a+c), sq_nonneg (b+c), sq_nonneg a, sq_nonneg b]
    · linarith only [sq_nonneg (a-c), sq_nonneg (b-c), sq_nonneg a, sq_nonneg b]
  have h : |∑ j, (pairSum p j + oppositeSum q j)*r j| ≤
      ∑ j, (((pairSum p j)^2+(oppositeSum q j)^2) + (r j)^2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun _ _ => hpoint _ _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  change _ ≤ (∑ j, (pairSum p j)^2) + (∑ j, (oppositeSum q j)^2) + sqSum r at h
  unfold quadraticTerm
  rw [← ht]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg T)]
  linarith only [h, hs, sqSum_nonneg r, (all_pairs p).1, (all_pairs q).2]

private theorem linear_bound (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    {T : ℝ} (hp : ∀ i, |p i| ≤ T) (hq : ∀ i, |q i| ≤ T) (hr : ∀ j, |r j| ≤ T) :
    |linearTerm p q r| ≤ 22*T := by
  have hsum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ T) :
      |∑ i, x i| ≤ n*T := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  have h1 : |∑ i, p i| ≤ 4*T := by simpa using hsum p hp
  have h2 : |∑ i, q i| ≤ 4*T := by simpa using hsum q hq
  have h3 : |∑ j, r j| ≤ 6*T := by simpa using hsum r hr
  unfold linearTerm
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1]
  · linarith only [(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2]

/-- Direct bound on the remainder after the leading size terms.
This slightly sharper inequality holds for real as well as integral shifts. -/
theorem exactSize_bound_real {m T : ℝ} (p q : Fin 4 → ℝ) (r : Fin 6 → ℝ)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq p q r) :
    |exactSize m p q r - (nominal m + m^2*weighted p q r +
      m*(directQuad p q r + lin (weighted p q r) (∑ i, (p i+q i))))| ≤
      8*T^3/3 + 7*T^2/2 + 11*T/3 := by
  have hs : T^2 = sqSum p + sqSum q + sqSum r := by
    simpa [normSq, sqSum, Finset.sum_add_distrib] using ht
  have hp := coordinate_bound p ht0 (by linarith only [hs, sqSum_nonneg q, sqSum_nonneg r])
  have hq := coordinate_bound q ht0 (by linarith only [hs, sqSum_nonneg p, sqSum_nonneg r])
  have hr := coordinate_bound r ht0 (by linarith only [hs, sqSum_nonneg p, sqSum_nonneg q])
  obtain ⟨hc1, hc2⟩ := abs_le.mp (cubic_bound p q r ht0 hs hp hq hr)
  obtain ⟨hq1, hq2⟩ := abs_le.mp (quadratic_bound p q r ht hs)
  obtain ⟨hl1, hl2⟩ := abs_le.mp (linear_bound p q r hp hq hr)
  apply abs_le.mpr
  constructor
  · linarith only [expansion m p q r, hc1, hq1, hl1]
  · linarith only [expansion m p q r, hc2, hq2, hl2]

/-- An exact size count implies the error bound required by the finite
stability argument, without any assumption on how the levels are moved. -/
theorem exactSize_bound {m T : ℝ} (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r)) :
    |exactSize m (reals p) (reals q) (reals r) - predicted m p q r| ≤
      78*T^3/25 + 29*T^2 + 25*T := by
  unfold predicted
  apply (exactSize_bound_real _ _ _ ht0 ht).trans
  linarith only [ht0, sq_nonneg T, show 0 ≤ T^3 by positivity]

/-- The norm hypothesis for the remainder estimate puts all fourteen
integer levels in the coordinate ranges needed for the cut counts. -/
theorem exactSize_coordinates {m : ℕ} {T : ℝ} (p q : Fin 4 → ℤ) (r : Fin 6 → ℤ)
    (ht0 : 0 ≤ T) (ht : T^2 = normSq (reals p) (reals q) (reals r))
    (hm : T ≤ 3*(m : ℝ)/100) :
    (∀ i, 100*|p i| ≤ 3*(m : ℤ)) ∧ (∀ i, 100*|q i| ≤ 3*(m : ℤ)) ∧
      ∀ j, 100*|r j| ≤ 3*(m : ℤ) := by
  have hs : T^2 = sqSum (reals p) + sqSum (reals q) + sqSum (reals r) := by
    simpa [normSq, sqSum, Finset.sum_add_distrib] using ht
  have cap {n : ℕ} (x : Fin n → ℤ) (hh : sqSum (reals x) ≤ T^2) (i : Fin n) :
      100*|x i| ≤ 3*(m : ℤ) := by
    have hv : |(x i : ℝ)| ≤ T := coordinate_bound (reals x) ht0 hh i
    have hi : 100*|(x i : ℝ)| ≤ 3*(m : ℝ) := by linarith only [hv, hm]
    exact_mod_cast hi
  refine ⟨cap p ?_, cap q ?_, cap r ?_⟩ <;>
    linarith only [hs, sqSum_nonneg (reals p), sqSum_nonneg (reals q), sqSum_nonneg (reals r)]

end

end FCC.Fit

end PolynomialPart


section ProjectionFormulaPart

namespace FCC
open Fit

variable {m : ℕ} {p q : Fin 4 → ℤ} {r : Fin 6 → ℤ}

private theorem cut_size (hp : Small m p) (hq : Small m q) (hr : Small m r)
    (i j : Fin 4) (a b : Fin 6) :
    ((cutRect (-q i) (3*(m:ℤ)+p i) (-q j) (3*(m:ℤ)+p j)
      ((m:ℤ)-r b) (5*(m:ℤ)+r a)).card : ℝ) =
    (3*(m:ℝ) + p i + q i + 1)*(3*(m:ℝ) + p j + q j + 1) -
    ((m:ℝ) + (p i + (p j:ℝ)) - r a)*((m:ℝ) + (p i + (p j:ℝ)) - r a+1)/2 -
    ((m:ℝ) + (q i + (q j:ℝ)) - r b)*((m:ℝ) + (q i + (q j:ℝ)) - r b+1)/2 := by
  have hpi := hp.bounds i
  have hpj := hp.bounds j
  have hqi := hq.bounds i
  have hqj := hq.bounds j
  have hra := hr.bounds a
  have hrb := hr.bounds b
  rw [cut_count _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  push_cast
  ring

/-- Exact number of occupied lines of the fitted polytope. The rectangle
calculation counts actual fibers, even at the corners. -/
theorem J_poly (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    (J (poly m p q r) : ℝ) = rectangles m (reals p) (reals q) (reals r) := by
  rw [J, proj01 hm hp hq hr, proj02 hm hp hq hr, proj03 hm hp hq hr,
    proj12 hm hp hq hr, proj13 hm hp hq hr, proj23 hm hp hq hr]
  simp only [Nat.cast_add, cut_size hp hq hr]
  simp [rectangles, Fin.sum_univ_six, pairProd, pairSum, oppositeSum, reals]
  ring

end FCC

end ProjectionFormulaPart


section RemainingPart

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC
open Fit

/-- Compare every compressed rival with some slightly shifted polytope.
The two bounds in LineCosts count the losses at their intersection. -/
def LocalGeometry (k : ℕ) : Prop :=
  ∀ s, Competitive k s → ∃ (p q : Site) (r : Fin 6 → ℤ),
    Tight (scale k) p ∧ Tight (scale k) q ∧ Tight (scale k) r ∧
    LineCosts (scale k) s (poly (scale k) p q r)

/-- Bound the error in the cubic population formula uniformly over
small integer shifts, after removing a common translation. -/
def LatticeRemainder (m : ℕ) : Prop :=
  ∀ (p q : Site) (r : Fin 6 → ℤ) (T : ℝ), 0 ≤ T →
    T^2 = Fit.normSq (reals p) (reals q) (reals r) → T ≤ 3*(m:ℝ)/100 →
    |((poly m p q r).card : ℝ) - predicted m p q r| ≤ 78*T^3/25 + 29*T^2 + 25*T

/-- One way to prove the second estimate is to verify the actual
layer-by-layer telescoping identity, including its stepwise error. -/
theorem remainder_of_layers {m : ℕ}
    (h : ∀ (p q : Site) (r : Fin 6 → ℤ),
      Real.sqrt (Fit.normSq (reals p) (reals q) (reals r)) ≤ 3*(m:ℝ)/100 →
      LayerData m (poly m p q r).card p q r) : LatticeRemainder m := by
  intro p q r T ht0 ht htm
  have hsq : Real.sqrt (Fit.normSq (reals p) (reals q) (reals r)) = T := by
    rw [← ht, Real.sqrt_sq ht0]
  have hdata := h p q r (hsq.trans_le htm)
  unfold LayerData at hdata
  rw [hsq] at hdata
  obtain ⟨n,f,hn,hf,he⟩ := hdata
  have hb := path_remainder n f ht0 hn hf
  rw [he]
  unfold predicted
  simpa only [add_sub_cancel_left] using hb

/-- All hypotheses required by the verified integer obstruction follow
from these two explicit estimates. -/
theorem fit_of_estimates {k : ℕ} (hk : 1000 ≤ scale k)
    (hgeom : LocalGeometry k) (hpop : LatticeRemainder (scale k))
    (s : Finset Site) (hs : Competitive k s) : Fitted (scale k) s.card (J s) := by
  obtain ⟨p,q,r,hp,hq,hr,hcost⟩ := hgeom s hs
  obtain ⟨v,T,hv,hz,he,ht0,ht,htm⟩ := Fit.normalize hk hp hq hr
  have hh := hpop (p-v) (q+v) (r-intPair v) T ht0 ht htm
  rw [← translate_count _ p q r v hv] at hh
  refine Fit.of_set (k := k) _ _ _ hz he ht0 ht htm hh ?_ hcost
  rw [translate_rectangles _ _ _ _ _ hv]
  exact J_poly (by omega) hp.small hq.small hr.small

end FCC

end RemainingPart


section FinalStepPart

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC
open Fit

/-- The signed inclusion-exclusion polynomial counts all lattice points exactly. -/
theorem exact_population {m : ℕ} {p q : Site} {r : Fin 6 → ℤ}
    (hm : 100 ≤ m) (hp : Small m p) (hq : Small m q) (hr : Small m r) :
    ((poly m p q r).card : ℝ) = exactSize m (reals p) (reals q) (reals r) := by
  rw [poly_count hm hp hq hr]
  rfl

theorem lattice_remainder {m : ℕ} (hm : 100 ≤ m) : LatticeRemainder m := by
  intro p q r T ht0 ht htm
  obtain ⟨hp,hq,hr⟩ := exactSize_coordinates p q r ht0 ht htm
  rw [exact_population hm hp hq hr]
  exact exactSize_bound p q r ht0 ht


end FCC

end FinalStepPart


