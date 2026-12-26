import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R2

-- Credit: @bigdog69-lab
/- An arbitrary set of particles may be translated while fixing its complement.
   At an optimal tuple the derivative is zero. Pick the positive half of the
   projected distance table and separate out the chosen pair. -/

namespace LJ
noncomputable section

/-- Pair contribution to the first variation, divided by six. -/
def force (r s : ℝ) := (r ^ 6 - 2) * s / r ^ 14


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

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R2.H1 := by
  intro N _ x hx i j hij
  exact LJ.balance (LJ.table x) i j (LJ.apart hx.1 i j hij)
    (LJ.distSym x) (LJ.diagonal x) (LJ.cutZero x hx.1 hx.2 i j hij)
