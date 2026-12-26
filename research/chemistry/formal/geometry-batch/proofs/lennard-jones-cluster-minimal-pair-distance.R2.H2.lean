import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R2

-- Credit: @bigdog69-lab
/- A force envelope from a polynomial identity and a sharper estimate
   for pairs sharing an endpoint with the chosen closest pair.
   Only the geometry of the distance table is used. -/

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

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R2.H2 := by
  intro N _ hn x hx i j hij near
  exact LJ.geometry (LJ.table x) i j hn hij (LJ.distSym x) (LJ.diagonal x)
    (LJ.apart hx) near (LJ.projection x i j (LJ.apart hx i j hij))
