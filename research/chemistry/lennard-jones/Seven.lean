import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Credit: @bigdog69-lab
/-!
# Strict separation through seven particles and cut balance for arbitrary sizes

Source: M. K.-H. Kiessling and D. J. Wales, A note on the minimal pairwise distance in optimal
Lennard-Jones N-body clusters, Section 2.3, inequality (12), https://arxiv.org/abs/2511.15008

The energy is equations (1) and (2) of the paper. A cluster is a tuple of N distinct points of R^3
and is optimal when no other tuple of N distinct points has smaller energy. The conjecture says that
every pair distance in an optimal cluster is at least 1.
-/

namespace LJProject

/-- Lennard-Jones pair energy `r⁻¹² - r⁻⁶`, equation (1). -/
noncomputable def pairEnergy (r : ℝ) : ℝ := (r ^ 12)⁻¹ - (r ^ 6)⁻¹

/-- Total energy of a cluster, equation (2): the sum over unordered pairs `i < j`. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairEnergy (dist (x i) (x j))

/-- A global minimiser of the energy among configurations of distinct points. -/
def IsOptimal {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧
    ∀ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y → energy x ≤ energy y

end LJProject

namespace LJ
noncomputable section

/-- Pair contribution to the first variation, divided by six. -/
def force (r s : ℝ) := (r ^ 6 - 2) * s / r ^ 14

/-- A two-point polynomial certificate for the scalar force envelope. -/
theorem tangent (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    13 * q ^ 7 * r ^ 6 ≤ 6 * r ^ 13 + 7 * q ^ 13 := by
  rw [← sub_nonneg]
  have e : 6 * r ^ 13 + 7 * q ^ 13 - 13 * q ^ 7 * r ^ 6 =
      (r-q)^2 * (6*r^11 + 12*q*r^10 + 18*q^2*r^9 + 24*q^3*r^8 +
      30*q^4*r^7 + 36*q^5*r^6 + 42*q^6*r^5 + 35*q^7*r^4 +
      28*q^8*r^3 + 21*q^9*r^2 + 14*q^10*r + 7*q^11) := by ring
  rw [e]
  positivity

theorem peak (r : ℝ) (hr : 0 < r) : 10 * (r^6 - 2) ≤ r^13 := by
  have h := tangent r (163/131) hr.le (by norm_num)
  have l : (60 : ℝ) ≤ 13 * (163/131 : ℝ)^7 := by norm_num
  have u : (7 : ℝ) * (163/131 : ℝ)^13 ≤ 120 := by norm_num
  linarith only [h, mul_le_mul_of_nonneg_right l (pow_nonneg hr.le 6), u]

theorem allPairs {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hle : s ≤ r) :
    force r s ≤ 1/10 := by
  rw [force, div_le_iff₀ (pow_pos hr 14)]
  rcases le_total 0 (r^6-2) with h | h
  · have h' := mul_le_mul_of_nonneg_left hle h
    have hb := mul_le_mul_of_nonneg_right (peak r hr) hr.le
    linarith only [h', hb]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h hs) (by positivity)

theorem endpoint {d r s : ℝ} (hd : 0 < d) (hr : 0 < r) (hs : 0 ≤ s)
    (hang : 2*d*s ≤ r^2) : d * force r s ≤ 1/16 := by
  rw [force, ← mul_div_assoc, div_le_iff₀ (pow_pos hr 14)]
  rcases le_total 0 (r^6-2) with h | h
  · have h' := mul_le_mul_of_nonneg_left hang h
    have hb := mul_nonneg (sq_nonneg r) (sq_nonneg (r^6-4))
    linarith only [h', hb]
  · have he := mul_nonpos_of_nonneg_of_nonpos hd.le (mul_nonpos_of_nonpos_of_nonneg h hs)
    exact le_trans he (by positivity)

theorem incident {d r s : ℝ} (hd : 99/100 ≤ d) (hr : 0 < r) (hs : 0 ≤ s)
    (hang : 2*d*s ≤ r^2) : force r s ≤ 1/15 := by
  have hd' : 0 < d := by linarith
  apply le_of_mul_le_mul_left _ hd'
  exact le_trans (endpoint hd' hr hs hang) (by linarith only [hd])

end
end LJ

namespace LJ
open Finset
noncomputable section

/-- Replace each undirected contribution by its two ordered parts. -/
theorem orderedSum {ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]
    (F : ι → ι → ℝ) (hd : ∀ a, F a a = 0) :
    (∑ a, ∑ b ∈ Ioi a, (F a b + F b a)) = ∑ a, ∑ b, F a b := by
  have su (a : ι) : Ioi a = univ.filter (fun b => a < b) := by
    ext b
    simp
  simp_rw [su, sum_add_distrib, sum_filter]
  rw [sum_comm (f := fun a b => if a < b then F b a else 0), ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst b
    simp [hd]
  · simp [h, not_lt_of_ge h.le]

variable {N : ℕ}

def left (z : Fin N → ℝ) := univ.filter (fun a => z a ≤ 0)
def right (z : Fin N → ℝ) := univ.filter (fun a => 0 < z a)
def remSum (z : Fin N → ℝ) (i j : Fin N) (F : Fin N → Fin N → ℝ) :=
  ∑ a, ∑ b, if z a ≤ 0 ∧ 0 < z b ∧ (a ≠ i ∨ b ≠ j) then F a b else 0

def fullSum (z : Fin N → ℝ) (F : Fin N → Fin N → ℝ) :=
  ∑ a, ∑ b, if z a ≤ 0 ∧ 0 < z b then F a b else 0

theorem splitOff (z : Fin N → ℝ) (i j : Fin N) (hi : z i ≤ 0) (hj : 0 < z j)
    (F : Fin N → Fin N → ℝ) :
    fullSum z F = remSum z i j F + F i j := by
  have hx : F i j = ∑ a, ∑ b, if a = i then (if b = j then F a b else 0) else 0 := by
    simp [sum_ite_irrel, sum_ite_eq']
  unfold fullSum remSum
  rw [hx, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      simp [hi,hj]
    · simp [hb]
  · simp [ha]

theorem fullRows (z : Fin N → ℝ) (F : Fin N → Fin N → ℝ) :
    fullSum z F = ∑ a ∈ left z, ∑ b ∈ right z, F a b := by
  unfold fullSum left right
  simp_rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : z a ≤ 0 <;> simp [h]

theorem partition (z : Fin N → ℝ) (i j : Fin N) (hi : z i ≤ 0) (hj : 0 < z j)
    (F : Fin N → Fin N → ℝ) :
    remSum z i j F =
      (∑ b ∈ (right z).erase j, F i b) + (∑ a ∈ (left z).erase i, F a j) +
      ∑ a ∈ (left z).erase i, ∑ b ∈ (right z).erase j, F a b := by
  have hi' : i ∈ left z := by simp [left,hi]
  have hj' : j ∈ right z := by simp [right,hj]
  have h := splitOff z i j hi hj F
  rw [fullRows, ← add_sum_erase _ _ hi'] at h
  simp_rw [← add_sum_erase (right z) _ hj', sum_add_distrib] at h
  linarith only [h]

theorem counts (z : Fin N → ℝ) (i j : Fin N) (hi : z i ≤ 0) (hj : 0 < z j)
    (hn : N ≤ 7) :
    ((left z).erase i).card + ((right z).erase j).card ≤ 5 ∧
    ((left z).erase i).card * ((right z).erase j).card ≤ 6 := by
  have hi' : i ∈ left z := by simp [left,hi]
  have hj' : j ∈ right z := by simp [right,hj]
  have both : (left z).card + (right z).card = N := by
    simpa only [left,right,not_le,card_univ,Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (fun a => z a ≤ 0)
  have h1 := card_pos.mpr (show (left z).Nonempty from ⟨i,hi'⟩)
  have h2 := card_pos.mpr (show (right z).Nonempty from ⟨j,hj'⟩)
  have he : ∀ a b : ℕ, a+b ≤ 5 → a*b ≤ 6 := by
    intro a b ha
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [card_erase_of_mem hi', card_erase_of_mem hj']
  exact ⟨by omega, he _ _ (by omega)⟩

end
end LJ

namespace LJ
open Finset
noncomputable section
variable {N : ℕ}

/-- At most five pairs share an endpoint. At most six further pairs cross the cut. -/
theorem cutBound (z : Fin N → ℝ) (i j : Fin N) (hi : z i ≤ 0) (hj : 0 < z j)
    (hn : N ≤ 7) (F : Fin N → Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hai : ∀ b, 0 < z b → b ≠ j → F i b ≤ c)
    (haj : ∀ a, z a ≤ 0 → a ≠ i → F a j ≤ c)
    (hany : ∀ a b, z a ≤ 0 → 0 < z b → F a b ≤ 1/10) :
    remSum z i j F ≤ 5*c + 6*(1/10) := by
  let A := (left z).erase i
  let B := (right z).erase j
  have ma : ∀ a ∈ A, a ≠ i ∧ z a ≤ 0 := by simp [A,left]
  have mb : ∀ b ∈ B, b ≠ j ∧ 0 < z b := by simp [B,right]
  have hiB : (∑ b ∈ B, F i b) ≤ (B.card : ℝ)*c := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul B (fun b => F i b) c
      (fun b hb => hai b (mb b hb).2 (mb b hb).1)
  have hjA : (∑ a ∈ A, F a j) ≤ (A.card : ℝ)*c := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul A (fun a => F a j) c
      (fun a ha => haj a (ma a ha).2 (ma a ha).1)
  have hAB : (∑ a ∈ A, ∑ b ∈ B, F a b) ≤ (A.card : ℝ)*(B.card*(1/10)) := by
    have hB : ∀ a ∈ A, (∑ b ∈ B, F a b) ≤ (B.card : ℝ)*(1/10) := by
      intro a ha
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul B (fun b => F a b) (1/10)
        (fun b hb => hany a b (ma a ha).2 (mb b hb).2)
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul A (fun a => ∑ b ∈ B, F a b)
      (B.card*(1/10)) hB
  have hcard : A.card + B.card ≤ 5 ∧ A.card * B.card ≤ 6 := counts z i j hi hj hn
  have hsum : (A.card : ℝ) + B.card ≤ 5 := by exact_mod_cast hcard.1
  have hprod : (A.card : ℝ) * B.card ≤ 6 := by exact_mod_cast hcard.2
  rw [partition z i j hi hj]
  exact le_trans (add_le_add (add_le_add hiB hjA) hAB) (by
    linarith only [mul_le_mul_of_nonneg_right hsum hc, hprod])

end
end LJ

namespace LJ
noncomputable section
variable {N : ℕ}

/-- Projection measured from the midpoint of the ordered pair (i,j). -/
def axis (r : Fin N → Fin N → ℝ) (i j a : Fin N) :=
  (r i a ^ 2 - r j a ^ 2) / (2*r i j)

def term (r : Fin N → Fin N → ℝ) (z : Fin N → ℝ) (a b : Fin N) :=
  force (r a b) (z b - z a)

theorem ends (r : Fin N → Fin N → ℝ) (i j : Fin N) (hd : 0 < r i j)
    (sym : ∀ a b, r a b = r b a) (self : ∀ a, r a a = 0) :
    axis r i j i = -(r i j)/2 ∧ axis r i j j = r i j/2 := by
  unfold axis
  rw [self, self, sym j i]
  constructor <;> field_simp <;> ring

/-- A projected distance table suffices for the estimate. -/
theorem geometry (r : Fin N → Fin N → ℝ) (i j : Fin N) (hn : N ≤ 7) (hij : i ≠ j)
    (sym : ∀ a b, r a b = r b a) (self : ∀ a, r a a = 0)
    (pos : ∀ a b, a ≠ b → 0 < r a b)
    (near : ∀ a b, a ≠ b → r i j ≤ r a b)
    (proj : ∀ a b, axis r i j b - axis r i j a ≤ r a b) :
    remSum (axis r i j) i j (term r (axis r i j)) ≤ 11/10 ∧
      (99/100 ≤ r i j → remSum (axis r i j) i j (term r (axis r i j)) ≤ 249/250) := by
  let z := axis r i j
  let F := term r z
  have hd := pos i j hij
  obtain ⟨hi,hj⟩ := ends r i j hd sym self
  have hzi : z i ≤ 0 := by unfold z; rw [hi]; linarith
  have hzj : 0 < z j := by unfold z; rw [hj]; linarith
  have diff : ∀ a b, z a ≤ 0 → 0 < z b → a ≠ b := by
    intro a b ha hb e
    subst b
    exact not_lt_of_ge ha hb
  have anyPair : ∀ a b, z a ≤ 0 → 0 < z b → F a b ≤ 1/10 := by
    intro a b ha hb
    exact allPairs (pos a b (diff a b ha hb)) (sub_nonneg.mpr (ha.trans hb.le)) (proj a b)
  constructor
  · have h := cutBound z i j hzi hzj hn F (1/10) (by norm_num)
      (fun b hb _ => anyPair i b hzi hb) (fun a ha _ => anyPair a j ha hzj) anyPair
    exact le_trans h (by norm_num)
  intro hd'
  have ai : ∀ b, 0 < z b → b ≠ j → F i b ≤ 1/15 := by
    intro b hb hbj
    apply incident hd' (pos i b (diff i b hzi hb)) (sub_nonneg.mpr (hzi.trans hb.le))
    have hb2 := pow_le_pow_left₀ hd.le (near j b hbj.symm) 2
    unfold z
    rw [hi, axis]
    have e : 2*r i j*((r i b ^ 2 - r j b ^ 2) / (2*r i j) - -(r i j)/2)
        = r i b^2 - r j b^2 + r i j^2 := by field_simp; ring
    rw [e]
    linarith only [hb2]
  have aj : ∀ a, z a ≤ 0 → a ≠ i → F a j ≤ 1/15 := by
    intro a ha hai
    apply incident hd' (pos a j (diff a j ha hzj)) (sub_nonneg.mpr (ha.trans hzj.le))
    have ha2 := pow_le_pow_left₀ hd.le (near i a hai.symm) 2
    unfold z
    rw [hj, axis]
    have e : 2*r i j*(r i j/2 - (r i a ^ 2 - r j a ^ 2) / (2*r i j))
        = r i j^2 - r i a^2 + r j a^2 := by field_simp; ring
    rw [e, sym a j]
    linarith only [ha2]
  exact le_trans (cutBound z i j hzi hzj hn F (1/15) (by norm_num) ai aj anyPair) (by norm_num)
end
end LJ

namespace LJ
noncomputable section
variable {N : ℕ}

/-- A zero sum of projected forces for a cut gives its exact residual balance. -/
theorem balance (r : Fin N → Fin N → ℝ) (i j : Fin N) (hd : 0 < r i j)
    (sym : ∀ a b, r a b = r b a) (self : ∀ a, r a a = 0)
    (hz : fullSum (axis r i j) (term r (axis r i j)) = 0) :
    remSum (axis r i j) i j (term r (axis r i j)) * r i j ^ 13 = 2 - r i j ^ 6 := by
  obtain ⟨hi,hj⟩ := ends r i j hd sym self
  have hzi : axis r i j i ≤ 0 := by rw [hi]; linarith
  have hzj : 0 < axis r i j j := by rw [hj]; linarith
  have hT : term r (axis r i j) i j * r i j ^ 13 = r i j ^ 6 - 2 := by
    unfold term force
    rw [hi,hj]
    field_simp
    ring
  rw [splitOff _ i j hzi hzj] at hz
  linarith only [congrArg (fun t : ℝ => t * r i j ^ 13) hz, hT]

theorem noShort {d R : ℝ} (hd : 0 < d)
    (eq : R * d ^ 13 = 2 - d ^ 6)
    (cap : R ≤ 11/10 ∧ (99/100 ≤ d → R ≤ 249/250)) : 1 < d := by
  by_contra! bad
  have h6 : d ^ 6 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le bad 6
  have hl : 1 ≤ R * d ^ 13 := by linarith only [eq, h6]
  rcases le_or_gt (99/100 : ℝ) d with h | h
  · have hu : d ^ 13 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le bad 13
    have hb : R * d ^ 13 ≤ 249/250 * 1 :=
      mul_le_mul (cap.2 h) hu (pow_nonneg hd.le 13) (by norm_num)
    exact (not_lt_of_ge hl) (lt_of_le_of_lt hb (by norm_num))
  · have hu := pow_le_pow_left₀ hd.le h.le 13
    have hb : R * d ^ 13 ≤ 11/10 * (99/100 : ℝ) ^ 13 :=
      mul_le_mul cap.1 hu (pow_nonneg hd.le 13) (by norm_num)
    exact (not_lt_of_ge hl) (lt_of_le_of_lt hb (by norm_num))

/-- The force balance and projection inequalities alone suffice through seven atoms. -/
theorem finiteSeparation (r : Fin N → Fin N → ℝ) (hn : N ≤ 7)
    (sym : ∀ a b, r a b = r b a) (self : ∀ a, r a a = 0)
    (pos : ∀ a b, a ≠ b → 0 < r a b)
    (proj : ∀ i j, i ≠ j → ∀ a b, axis r i j b - axis r i j a ≤ r a b)
    (zero : ∀ i j, i ≠ j → fullSum (axis r i j) (term r (axis r i j)) = 0)
    (a b : Fin N) (hab : a ≠ b) : 1 < r a b := by
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hs : (a,b) ∈ S := by simp [S,hab]
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image S (fun q => r q.1 q.2) ⟨(a,b), hs⟩
  have ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  have near : ∀ i j, i ≠ j → r p.1 p.2 ≤ r i j := fun i j h =>
    hm (i,j) (by simp [S,h])
  have hb := balance r p.1 p.2 (pos p.1 p.2 ne) sym self (zero p.1 p.2 ne)
  have hg := geometry r p.1 p.2 hn ne sym self pos near (proj p.1 p.2 ne)
  exact lt_of_lt_of_le (noShort (pos p.1 p.2 ne) hb hg) (near a b hab)

end
end LJ

namespace LJ
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E]
variable {N : ℕ}

/-- Distances of a tuple. -/
def table (x : Fin N → E) := fun a b => dist (x a) (x b)

theorem distSym (x : Fin N → E) (a b : Fin N) : table x a b = table x b a :=
  dist_comm _ _

theorem diagonal (x : Fin N → E) (a : Fin N) : table x a a = 0 := dist_self _

theorem apart {x : Fin N → E} (hx : Function.Injective x) (i j : Fin N) (hij : i ≠ j) :
    0 < table x i j := dist_pos.mpr (hx.ne hij)

variable [InnerProductSpace ℝ E]

/-- Subtracting squared distances gives the signed projection along the chosen pair. -/
theorem dot (x : Fin N → E) (i j : Fin N) (h : 0 < table x i j) (a b : Fin N) :
    table x i j * (axis (table x) i j b - axis (table x) i j a) =
    ⟪x j - x i, x b - x a⟫_ℝ := by
  have e : table x i j * (axis (table x) i j b - axis (table x) i j a) =
      ((table x i b ^ 2 - table x j b ^ 2) - (table x i a ^ 2 - table x j a ^ 2))/2 := by
    unfold axis
    field_simp
  rw [e]
  simp only [table,dist_eq_norm,norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem projection (x : Fin N → E) (i j : Fin N) (h : 0 < table x i j) (a b : Fin N) :
    axis (table x) i j b - axis (table x) i j a ≤ table x a b := by
  apply le_of_mul_le_mul_left _ h
  rw [dot x i j h]
  have he := real_inner_le_norm (x j - x i) (x b - x a)
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (x j), dist_comm (x b)] at he
  exact he

end
end LJ

namespace LJ
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N : ℕ}

/-- Differentiate the pair potential as a rational function of squared distance.
This avoids differentiating the square root or the norm at zero. -/
def V (r : ℝ) := (r ^ 12)⁻¹ - (r ^ 6)⁻¹

theorem derivativeV (g : ℝ → ℝ) (s : ℝ) (h : 0 < g 0)
    (hg : HasDerivAt (fun t => g t ^ 2) (2 * s) 0) :
    HasDerivAt (fun t => V (g t)) (6 * force (g 0) s) 0 := by
  have h6 := (hg.fun_pow 6).fun_inv (by change (g 0 ^ 2) ^ 6 ≠ 0; positivity)
  have h3 := (hg.fun_pow 3).fun_inv (by change (g 0 ^ 2) ^ 3 ≠ 0; positivity)
  have he : (fun t => V (g t)) =
      (fun t => ((g t ^ 2)^6)⁻¹ - ((g t ^ 2)^3)⁻¹) := by
    funext t
    simp only [V,← pow_mul]
  rw [he]
  convert! h6.sub h3 using 1
  norm_num [force]
  field_simp
  ring

/-- For a cut with velocity field v, each squared distance follows an exact quadratic. -/
theorem sqDerivative (x v : Fin N → E) (a b : Fin N) :
    HasDerivAt (fun t : ℝ => dist (x a + t • v a) (x b + t • v b) ^ 2)
      (2 * ⟪v a - v b, x a - x b⟫_ℝ) 0 := by
  let y := x a - x b
  let u := v a - v b
  have he : (fun t : ℝ => dist (x a + t • v a) (x b + t • v b) ^ 2) =
      (fun t : ℝ => ‖y‖^2 + t*(2*⟪u,y⟫_ℝ) + t^2 * ‖u‖^2) := by
    funext t
    have h : (x a + t • v a) - (x b + t • v b) = t • u + y := by
      dsimp [u,y]
      rw [smul_sub,add_sub_add_comm,add_comm]
    rw [dist_eq_norm,h,norm_add_sq_real,real_inner_smul_left]
    rw [← real_inner_self_eq_norm_sq (t • u),real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  rw [he]
  have ht := hasDerivAt_id' (0:ℝ)
  have hc := hasDerivAt_const (0:ℝ) (‖y‖^2)
  have hlin := ht.mul_const (2*⟪u,y⟫_ℝ)
  have hsq := (ht.fun_pow 2).mul_const (‖u‖^2)
  simpa only [Nat.cast_ofNat, one_mul, zero_add, zero_mul, add_zero,
    show 2-1=1 from rfl,pow_one,mul_zero] using! (hc.add hlin).add hsq

/-- Distinct tuples remain distinct for small variations, by finiteness. -/
theorem stillDistinct (x v : Fin N → E) (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun a => x a + t • v a) := by
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b, a ≠ b →
      dist (x a + t • v a) (x b + t • v b) ^ 2 ≠ 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    have hne : dist (x a + (0:ℝ) • v a) (x b + (0:ℝ) • v b) ^ 2 ≠ 0 := by
      simpa only [zero_smul,add_zero,table] using pow_ne_zero 2 (apart hx a b h).ne'
    exact ((sqDerivative x v a b).continuousAt.eventually_ne hne).mono fun _ h' _ => h'
  refine good.mono fun t ht a b he => ?_
  by_contra e
  apply ht a b e
  change x a + t • v a = x b + t • v b at he
  simp [he]

def weight (z : Fin N → ℝ) (a : Fin N) : ℝ := if 0 < z a then 1 else 0

def velocity (x : Fin N → E) (z : Fin N → ℝ) (i j a : Fin N) : E :=
  weight z a • (x j - x i)

def crossing (r : Fin N → Fin N → ℝ) (z w : Fin N → ℝ) (a b : Fin N) :=
  if w a ≤ 0 ∧ 0 < w b then term r z a b else 0

def clusterEnergy (x : Fin N → E) :=
  ∑ a, ∑ b ∈ Ioi a, V (dist (x a) (x b))

theorem pairDerivative (x : Fin N → E) (hx : Function.Injective x) (i j : Fin N) (hij : i ≠ j)
    (w : Fin N → ℝ) (a b : Fin N) (hab : a ≠ b) :
    let r := table x
    let z := axis r i j
    let v := velocity x w i j
    HasDerivAt (fun t : ℝ => V (dist (x a + t • v a) (x b + t • v b)))
      (6 * r i j * (crossing r z w a b + crossing r z w b a)) 0 := by
  let r := table x
  let z := axis r i j
  let v := velocity x w i j
  let g := fun t : ℝ => dist (x a + t • v a) (x b + t • v b)
  have h0 : g 0 = r a b := by simp [g,r,table]
  have hr : 0 < g 0 := h0.symm ▸ apart hx a b hab
  have h := derivativeV g _ hr (sqDerivative x v a b)
  rw [h0] at h
  have e : ⟪v a - v b, x a - x b⟫_ℝ =
      (weight w a - weight w b) * (r i j * (z a - z b)) := by
    unfold v velocity
    rw [← sub_smul,real_inner_smul_left]
    exact congrArg (fun q => (weight w a - weight w b) * q)
      (dot x i j (apart hx i j hij) b a).symm
  rw [e] at h
  have hs : r b a = r a b := distSym x b a
  have coeff : 6 * force (r a b) ((weight w a - weight w b) * (r i j * (z a - z b))) =
      6 * r i j * (crossing r z w a b + crossing r z w b a) := by
    unfold crossing weight term force
    rw [hs]
    by_cases ha : 0 < w a <;> by_cases hb : 0 < w b <;>
      simp only [ha,hb,← not_lt, and_true,and_false,
        not_true_eq_false,not_false_eq_true,if_true,if_false] <;> ring
  rw [coeff] at h
  exact h

/-- Translate an arbitrary fixed group in the direction of a chosen ordered pair.
The positive values of w select the group. The signed projections still use the original axis. -/
theorem cutZeroFor (x : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → clusterEnergy x ≤ clusterEnergy y)
    (i j : Fin N) (hij : i ≠ j) (w : Fin N → ℝ) :
    fullSum w (term (table x) (axis (table x) i j)) = 0 := by
  let r := table x
  let z := axis r i j
  let v := velocity x w i j
  let y := fun (t : ℝ) (a : Fin N) => x a + t • v a
  let F := crossing r z w
  have hy : y 0 = x := by funext a; simp [y]
  have station : IsLocalMin (fun t => clusterEnergy (y t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), clusterEnergy (y 0) ≤ clusterEnergy (y t)
    rw [hy]
    exact (stillDistinct x v hx).mono fun t ht => hmin (y t) ht
  have hd : HasDerivAt (fun t : ℝ => clusterEnergy (y t))
      (∑ a, ∑ b ∈ Ioi a, 6 * r i j * (F a b + F b a)) 0 := by
    unfold clusterEnergy
    refine HasDerivAt.fun_sum (A := fun a t => ∑ b ∈ Ioi a, V (dist (y t a) (y t b))) ?_
    intro a _
    refine HasDerivAt.fun_sum (A := fun b t => V (dist (y t a) (y t b))) ?_
    exact fun b hb => pairDerivative x hx i j hij w a b (Finset.mem_Ioi.mp hb).ne
  have hdg : ∀ a, F a a = 0 := by
    intro a
    have hn : ¬ (w a ≤ 0 ∧ 0 < w a) := fun h => not_lt_of_ge h.1 h.2
    exact if_neg hn
  have eq := station.hasDerivAt_eq_zero hd
  simp_rw [← Finset.mul_sum] at eq
  rw [orderedSum F hdg] at eq
  have hpos : 0 < 6*r i j := mul_pos (by norm_num) (apart hx i j hij)
  exact (mul_eq_zero.mp eq).resolve_left hpos.ne'

theorem cutZero (x : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → clusterEnergy x ≤ clusterEnergy y)
    (i j : Fin N) (hij : i ≠ j) :
    fullSum (axis (table x) i j) (term (table x) (axis (table x) i j)) = 0 :=
  cutZeroFor x hx hmin i j hij _

end
end LJ

namespace LJ
open LJProject

/-- For the project energy, every fixed group is in projected force balance.
The group consists of exactly the indices a where w a is positive. -/
theorem optimalBalance {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) (w : Fin N → ℝ) :
    fullSum w (term (table x) (axis (table x) i j)) = 0 :=
  cutZeroFor x hx.1 hx.2 i j hij w

theorem separationThroughSeven (N : ℕ) (hn : N ≤ 7)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (a b : Fin N) (hab : a ≠ b) : 1 < dist (x a) (x b) :=
  finiteSeparation (table x) hn (distSym x) (diagonal x) (apart hx.1)
    (fun i j hij => projection x i j (apart hx.1 i j hij)) (cutZero x hx.1 hx.2) a b hab

end LJ
