import Mathlib

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- Source: https://erikdemaine.org/papers/Flat2Flat_CCCG2002/paper.pdf
-- Source: https://erikdemaine.org/papers/Flat2Flat_ISAAC2002/paper.pdf
-- Source: https://lefttosolve.com/chemistry/p/fixed-angle-chain-flat-state-connected
-- The definitions in the OMA namespace are those of @nlhoahiep in the
-- Apache-licensed project statement. The open declaration is omitted.

/-!
# Flat-state connectivity by lifting and tilting open chains

* unit_acute covers unit-length chains with arbitrary acute or right
  angles, the special case highlighted in Section 4 of CCCG 2002.
* forward_chain allows unequal lengths under a local condition.
* support_suffices is an independent sufficient test on planar prefixes.
* one_exception and gate_witness use feasible heights and clearances.
* swing_path is the tilt of a whole prefix, joined to a suffix moving
  in the opposite half-space.
* Fold.escape proves that six edges can force loss of monotonicity
  in every direction, even though a valid spatial path exists.
* five_or_less covers arbitrary lengths and angles up to five edges.
* peaked handles acute or right angles and unimodal edge lengths.
* short_gap permits separated obstructions to the two directions.
* bilateral lets two rigid parts tilt independently before and after
  a selected joint. six_tilt and six_motion give individual tests for
  any six-edge data set.
* spin_lift lets a half-turn end in a raised code when all contacts
  of its planar shadow lie on one side of the pivot. six_spin applies
  it to a single simple six-edge drawing.
* No theorem here asserts unrestricted flat-state connectivity.

The final print commands audit the dependencies of the main results.
-/

namespace OMA.S_fixed_angle_chain_flat_state_connected

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The edge `[v_e, v_{e+1}]` of an open chain `v_0, …, v_m`. -/
def edge {m : ℕ} (v : Fin (m + 1) → E3) (e : Fin m) : Set E3 :=
  segment ℝ (v e.castSucc) (v e.succ)

/-- A configuration of the open fixed-angle chain with edge lengths `l` and angle `a i` at the vertex `v_{i+1}`:
the lengths and angles are right, adjacent edges share only their common vertex and non-adjacent edges are disjoint. -/
def IsConfiguration {m : ℕ} (l : Fin m → ℝ) (a : ℕ → ℝ) (v : Fin (m + 1) → E3) : Prop :=
  (∀ e : Fin m, dist (v e.castSucc) (v e.succ) = l e) ∧
    (∀ e f : Fin m, f.val = e.val + 1 →
      EuclideanGeometry.angle (v e.castSucc) (v e.succ) (v f.succ) = a e.val) ∧
    (∀ e f : Fin m, f.val = e.val + 1 → edge v e ∩ edge v f ⊆ {v e.succ}) ∧
    ∀ e f : Fin m, e.val + 1 < f.val → Disjoint (edge v e) (edge v f)

/-- The configuration space. -/
def configurations {m : ℕ} (l : Fin m → ℝ) (a : ℕ → ℝ) : Set (Fin (m + 1) → E3) :=
  {v | IsConfiguration l a v}

/-- A flat state: all vertices lie in a plane. -/
def IsFlat {k : ℕ} (v : Fin k → E3) : Prop :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ 2

end OMA.S_fixed_angle_chain_flat_state_connected

/- Starts -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ}

/-- Edge prefix sums, with vertices indexed by Fin (m+1). -/
def total {E : Type} [AddCommMonoid E] (f : Fin m → E) (n : ℕ) :=
  ∑ i : Fin m, if i.val < n then f i else 0

def bearing (z : Fin m → ℂ) (n : ℕ) : ℂ :=
  ∏ i : Fin m, if i.val < n then z i else 1

def integral {E : Type} [AddCommMonoid E] (f : Fin m → E) (i : Fin (m+1)) := total f i.val

@[simp] lemma total_zero {E : Type} [AddCommMonoid E] (f : Fin m → E) :
    total f 0 = 0 := by simp [total]

@[simp] lemma bearing_zero (z : Fin m → ℂ) : bearing z 0 = 1 := by simp [bearing]

lemma total_next {E : Type} [AddCommMonoid E] (f : Fin m → E) (i : Fin m) :
    total f (i.val+1) = total f i.val + f i := by
  have id (j : Fin m) : (if j.val < i.val+1 then f j else 0) =
      (if j.val < i.val then f j else 0) + (if i = j then f i else 0) := by
    by_cases r : i = j
    · subst j; simp
    rw [if_neg r,add_zero]
    have e : (j.val < i.val+1) ↔ j.val < i.val := by omega
    rw [if_congr e rfl rfl]
  unfold total
  simp only [id,Finset.sum_add_distrib]
  simp

lemma bearing_next (z : Fin m → ℂ) (i : Fin m) :
    bearing z (i.val+1) = bearing z i.val * z i := by
  have id (j : Fin m) : (if j.val < i.val+1 then z j else 1) =
      (if j.val < i.val then z j else 1) * (if i = j then z i else 1) := by
    by_cases r : i = j
    · subst j; simp
    rw [if_neg r,mul_one]
    have e : (j.val < i.val+1) ↔ j.val < i.val := by omega
    rw [if_congr e rfl rfl]
  unfold bearing
  simp only [id,Finset.prod_mul_distrib]
  simp

lemma integral_step {E : Type} [AddCommGroup E] (f : Fin m → E) (i : Fin m) :
    integral f i.succ - integral f i.castSucc = f i := by
  change total f (i.val+1) - total f i.val = f i
  rw [total_next,add_sub_cancel_left]

lemma total_commute {E F : Type} [AddCommMonoid E] [AddCommMonoid F]
    (f : Fin m → E) (g : E →+ F) (n : ℕ) :
    g (total f n) = total (fun i => g (f i)) n := by
  simp [total,map_sum,apply_ite g]

lemma blend_total {f g : Fin m → ℝ} {t : ℝ} (n : ℕ) :
    total (fun i => (1-t)*f i + t*g i) n = (1-t)*total f n + t*total g n := by
  simp only [total,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> ring

end
end ChainLift

/- Convexity -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {a : ℕ → ℝ} {l f g : Fin m → ℝ}

def dotAt (a : ℕ → ℝ) (i : Fin m) := -Real.cos (a i.val)

def disk (c x y : ℝ) := 1-c^2-x^2-y^2+2*c*x*y

def mix (t x y : ℝ) := (1-t)*x+t*y

def blend (f g : Fin m → ℝ) (t : ℝ) := fun i => mix t (f i) (g i)

def feasible (a : ℕ → ℝ) (f : Fin m → ℝ) : Prop :=
  (∀ i, 0 < 1-(f i)^2) ∧
  ∀ i j, j.val = i.val+1 → 0 ≤ disk (dotAt a i) (f i) (f j)

def free (l f : Fin m → ℝ) : Prop :=
  (∀ i j : Fin (m+1), i.val + 2 ≤ j.val →
    total (fun e => l e*f e) i.val < total (fun e => l e*f e) j.val) ∧
  ∀ i j, j.val = i.val+1 → 0 < f i + f j

def safe (l : Fin m → ℝ) (a : ℕ → ℝ) (f : Fin m → ℝ) : Prop :=
  feasible a f ∧ free l f

@[simp] lemma blend_zero (f g : Fin m → ℝ) : blend f g 0 = f := by
  ext; simp [blend,mix]

@[simp] lemma blend_one (f g : Fin m → ℝ) : blend f g 1 = g := by
  ext; simp [blend,mix]

lemma range_dot (a : ℕ → ℝ) (i : Fin m) : 0 ≤ 1-(dotAt a i)^2 := by
  unfold dotAt
  rw [neg_sq]
  linarith only [Real.sin_sq_add_cos_sq (a i.val),sq_nonneg (Real.sin (a i.val))]

lemma feasible_zero (a : ℕ → ℝ) : feasible a (0 : Fin m → ℝ) := by
  refine ⟨by simp,fun i j _ => ?_⟩
  simpa [disk] using range_dot a i

lemma blend_pos {x y t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < mix t x y := by
  rcases ht.1.eq_or_lt with e|e
  · simpa [← e,mix] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos e hy)

lemma feasible.blend_ok (b : feasible a f) (d : feasible a g) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : feasible a (blend f g t) := by
  have u := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  constructor
  · intro i
    have h := blend_pos ht (b.1 i) (d.1 i)
    unfold mix at h
    unfold blend mix
    linarith only [h,mul_nonneg u (sq_nonneg (f i-g i))]
  intro i j hij
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (b.2 i j hij))
    (mul_nonneg ht.1 (d.2 i j hij))
  have q := mul_nonneg u (add_nonneg
    (sq_nonneg (f i-g i-dotAt a i*(f j-g j)))
    (mul_nonneg (range_dot a i) (sq_nonneg (f j-g j))))
  unfold disk at h
  unfold blend mix disk
  linarith only [q,h]

lemma blend_weight (l f g : Fin m → ℝ) (t : ℝ) (n : ℕ) :
    total (fun e => l e*blend f g t e) n =
    mix t (total (fun e => l e*f e) n) (total (fun e => l e*g e) n) := by
  unfold mix
  rw [← blend_total]
  congr 1
  ext; unfold blend mix; ring

lemma free.blend_ok (b : free l f ∨ f = 0) (d : free l g) {t : ℝ}
    (ht : t ∈ Set.Ioc (0:ℝ) 1) : free l (blend f g t) := by
  constructor
  · intro i j h
    rw [blend_weight,blend_weight]
    have h₁ : total (fun e => l e*f e) i.val ≤ total (fun e => l e*f e) j.val := by
      rcases b with b|rfl
      · exact (b.1 i j h).le
      simp [total]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left (d.1 i j h) ht.1)
  intro i j h
  have h₁ : 0 ≤ f i + f j := by
    rcases b with b|rfl
    · exact (b.2 i j h).le
    simp
  unfold blend mix
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) h₁,mul_pos ht.1 (d.2 i j h)]

end
end ChainLift

/- Twist -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped ComplexConjugate

noncomputable section

def horizontal (x : ℝ) := Real.sqrt (1-x^2)

def sided (b : Bool) (y : ℝ) := if b then Real.sqrt y else -Real.sqrt y

def twist (c x y : ℝ) (b : Bool) : ℂ :=
  ⟨(c-x*y)/(horizontal x*horizontal y), sided b (disk c x y)/(horizontal x*horizontal y)⟩

variable {c x y : ℝ} {b : Bool}

lemma horizontal_pos (h : 0 < 1-x^2) : 0 < horizontal x := Real.sqrt_pos.mpr h

lemma horizontal_sq (h : 0 < 1-x^2) : horizontal x ^ 2 = 1-x^2 := Real.sq_sqrt h.le

lemma sided_sq {u : ℝ} (b : Bool) (h : 0 ≤ u) : sided b u ^ 2 = u := by
  cases b <;> simp [sided,Real.sq_sqrt h]

lemma twist_unit (hx : 0 < 1-x^2) (hy : 0 < 1-y^2) (hd : 0 ≤ disk c x y) (b : Bool) :
    Complex.normSq (twist c x y b) = 1 := by
  let z := horizontal x*horizontal y
  have hz := mul_pos (horizontal_pos hx) (horizontal_pos hy)
  change (c-x*y)/z*((c-x*y)/z)+sided b (disk c x y)/z*(sided b (disk c x y)/z) = 1
  rw [← sq,← sq,div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 hz.ne'),sided_sq b hd]
  unfold disk
  rw [mul_pow,horizontal_sq hx,horizontal_sq hy]
  ring

lemma twist_re (hx : 0 < 1-x^2) (hy : 0 < 1-y^2) (c : ℝ) (b : Bool) :
    horizontal x*horizontal y*(twist c x y b).re + x*y = c := by
  have hz := mul_pos (horizontal_pos hx) (horizontal_pos hy)
  simp only [twist,mul_div_cancel₀ _ hz.ne',sub_add_cancel]

lemma twist_match (h : disk c x y = 0) (b d : Bool) : twist c x y b = twist c x y d := by
  simp [twist,sided,h]

lemma twist_zero (c : ℝ) (b : Bool) : twist c 0 0 b = ⟨c,sided b (1-c^2)⟩ := by
  simp [twist,horizontal,disk]

lemma twist_inverse {v : ℂ} (hv : Complex.normSq v = 1) (hr : v.re = c) :
    ∃ b, twist c 0 0 b = v := by
  subst c
  rw [Complex.normSq_apply] at hv
  have q : 1-v.re^2 = v.im^2 := by linarith
  rcases le_total 0 v.im with e|e
  · exact ⟨true,by rw [twist_zero,q]; simp [sided,Real.sqrt_sq_eq_abs,abs_of_nonneg e]⟩
  exact ⟨false,by rw [twist_zero,q]; simp [sided,Real.sqrt_sq_eq_abs,abs_of_nonpos e]⟩

lemma twist_conj (c x y : ℝ) (b : Bool) :
    twist c x y (!b) = conj (twist c x y b) := by
  apply Complex.ext <;> cases b <;> simp [twist,sided,neg_div]

variable {m : ℕ} {a : ℕ → ℝ} {h : Fin m → ℝ}

def turn (a : ℕ → ℝ) (h : Fin m → ℝ) (s : Fin m → Bool) (i : Fin m) :=
  if e : i.val+1 < m then twist (dotAt a i) (h i) (h ⟨i.val+1,e⟩) (s i)
  else 1

lemma turn_next {i j : Fin m} (s : Fin m → Bool) (hij : j.val = i.val+1) :
    turn a h s i = twist (dotAt a i) (h i) (h j) (s i) := by
  rw [turn,dif_pos (hij ▸ j.isLt)]
  congr 2
  exact Fin.ext hij.symm

lemma turn_unit (p : feasible a h) (s : Fin m → Bool) (i : Fin m) :
    Complex.normSq (turn a h s i) = 1 := by
  unfold turn
  split
  · exact twist_unit (p.1 _) (p.1 _) (p.2 _ _ rfl) _
  exact Complex.normSq_one

lemma bearing_unit (p : feasible a h) (s : Fin m → Bool) (n : ℕ) :
    Complex.normSq (bearing (turn a h s) n) = 1 := by
  unfold bearing
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact turn_unit p s i
  exact Complex.normSq_one

lemma bearing_link {i j : Fin m} (s : Fin m → Bool) (hij : j.val = i.val+1) :
    bearing (turn a h s) j.val =
      bearing (turn a h s) i.val * twist (dotAt a i) (h i) (h j) (s i) := by
  rw [hij,bearing_next,turn_next s hij]

end
end ChainLift

/- Initial -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {a : ℕ → ℝ} {l f : Fin m → ℝ}

def proper (m : ℕ) (a : ℕ → ℝ) := ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi

lemma dot_gt (p : proper m a) (i : Fin m) (e : i.val+1 < m) :
    -1 < dotAt a i := by
  obtain ⟨lo,hi⟩ := p i.val e
  have h := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨lo.le,hi⟩ lo
  rw [Real.cos_zero] at h
  exact neg_lt_neg h

lemma dot_le (a : ℕ → ℝ) (i : Fin m) : dotAt a i ≤ 1 :=
  neg_le.mp (by simpa using Real.neg_one_le_cos (a i.val))

lemma small_lift (p : proper m a) (s : Finset (Fin m)) :
    ∃ x : ℝ, (0 < x ∧ x < 1) ∧ ∀ i ∈ s, i.val+1 < m → 2*x < 1 + dotAt a i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2,by constructor <;> norm_num,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨y,⟨hy,hy'⟩,hf⟩ := ih
    by_cases h : k.val+1 < m
    · have t := dot_gt p k h
      refine ⟨min y ((1+dotAt a k)/4), ⟨lt_min hy (by linarith),
        (min_le_left _ _).trans_lt hy'⟩, ?_⟩
      intro i hi r
      rcases Finset.mem_insert.mp hi with rfl|hi
      · linarith only [t,min_le_right y ((1+dotAt a i)/4)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (hf i hi r)
    refine ⟨y,⟨hy,hy'⟩,?_⟩
    intro i hi r
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (h r).elim
    exact hf i hi r

lemma total_strict (h : ∀ i, 0 < f i) {i j : Fin (m+1)}
    (e : i.val < j.val) : total f i.val < total f j.val := by
  unfold total
  apply Finset.sum_lt_sum
  · intro x _
    split_ifs with u v v
    · exact le_rfl
    · omega
    · exact (h x).le
    exact le_rfl
  let z : Fin m := ⟨i.val, by omega⟩
  refine ⟨z,Finset.mem_univ _,?_⟩
  rw [if_neg (show ¬z.val < i.val from lt_irrefl _), if_pos (show z.val < j.val from e)]
  exact h z

lemma free_positive (ml : ∀ i, 0 < l i) (h : ∀ i, 0 < f i) : free l f := by
  refine ⟨fun i j e => total_strict (f := fun i => l i*f i)
    (fun x => mul_pos (ml x) (h x)) (i:=i) (j:=j) (by omega),fun i j _ => add_pos (h i) (h j)⟩

lemma get_safe (ml : ∀ i, 0 < l i) (p : proper m a) : ∃ g, safe l a g := by
  obtain ⟨x,⟨lo,hi⟩,h⟩ := small_lift p Finset.univ
  have ht : x^2 < x := by nlinarith only [mul_pos lo (sub_pos.mpr hi)]
  refine ⟨fun _ => x,⟨fun _ => sub_pos.mpr (ht.trans hi),?_⟩,free_positive ml (fun _ => lo)⟩
  intro i j e
  have g := h i (Finset.mem_univ _) (e ▸ j.isLt)
  have u : 0 < 1+dotAt a i - 2*x^2 := by linarith
  have v := mul_nonneg (sub_nonneg.mpr (dot_le a i)) u.le
  unfold disk
  linarith only [v]

end
end ChainLift

/- Slope -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

/-- Edges may descend. Distances of at least two steps must rise,
and adjacent unit directions must have positive combined height. -/
def rises {m : ℕ} (v : Fin (m+1) → E3) : Prop :=
  ∀ i j, i.val + 2 ≤ j.val → v i 2 < v j 2

def safePair (x y z : E3) : Prop :=
  0 < dist y z * (y 2 - x 2) + dist x y * (z 2 - y 2)

lemma on_line {x y z : E3} (h : z ∈ segment ℝ x y) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, x + t • (y - x) = z := by
  rw [segment_eq_image'] at h
  exact h

lemma read_height (x y : E3) (t : ℝ) :
    (x + t • (y - x)) 2 = x 2 + t*(y 2-x 2) := by
  simp [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply]

lemma before {x y z w : E3} (hz : z ∈ segment ℝ x y)
    (p : x 2 < w 2) (q : y 2 < w 2) : z 2 < w 2 := by
  obtain ⟨t,ht,rfl⟩ := on_line hz
  rw [read_height]
  rcases le_total (y 2) (x 2) with e|e
  · linarith only [p,mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr e)]
  linarith only [q,mul_le_of_le_one_left (sub_nonneg.mpr e) ht.2]

lemma after {x y z w : E3} (hz : z ∈ segment ℝ x y)
    (p : w 2 < x 2) (q : w 2 < y 2) : w 2 < z 2 := by
  obtain ⟨t,ht,rfl⟩ := on_line hz
  rw [read_height]
  rcases le_total (x 2) (y 2) with e|e
  · linarith only [p,mul_nonneg ht.1 (sub_nonneg.mpr e)]
  linarith only [q,mul_le_of_le_one_left (sub_nonneg.mpr e) ht.2]

lemma below_block (u v w a b c p q : ℝ)
    (hv : 0 < v) (hw : 0 < w)
    (g : 0 < v*a+u*b) (h : 0 < w*b+v*c)
    (hb : b ≤ 0) (hp : 0 ≤ p) (hq : 0 ≤ q) (tri : v ≤ p*u+q*w) :
    0 < p*a+b+q*c := by
  have e : 0 < p*(v*a+u*b)+q*(w*b+v*c) := by
    rcases hp.eq_or_lt with z|z
    · rw [← z,zero_mul,zero_add] at tri ⊢
      have d : 0 < q := pos_of_mul_pos_left (hv.trans_le tri) hw.le
      exact mul_pos d h
    exact add_pos_of_pos_of_nonneg (mul_pos z g) (mul_nonneg hq h.le)
  have k := mul_le_mul_of_nonpos_right tri hb
  apply pos_of_mul_pos_left _ hv.le
  linarith only [e,k]

end
end ChainLift

/- Clear -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

lemma overlook {x y z w : E3}
    (xz : x 2 < z 2) (xw : x 2 < w 2) (yz : y 2 < z 2) (yw : y 2 < w 2) :
    Disjoint (segment ℝ x y) (segment ℝ z w) := by
  apply Set.disjoint_left.mpr
  intro k u v
  exact (lt_irrefl (k 2)) (after v (before u xz yz) (before u xw yw))

lemma cover_triangle {x y z w : E3} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (eq : y+p • (x-y) = z+q • (w-z)) :
    dist y z ≤ p*dist x y + q*dist z w := by
  calc
    _ ≤ dist y (y+p • (x-y)) + dist (y+p • (x-y)) z := dist_triangle _ _ _
    _ = _ := by
      conv => lhs; rhs; rw [eq]
      rw [dist_self_add_right,dist_comm (z+_) z,dist_self_add_right,norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hq,dist_eq_norm x y,dist_comm z w,
        dist_eq_norm w z]

lemma apart_three {x y z w : E3}
    (yz : 0 < dist y z) (zw : 0 < dist z w)
    (xy1 : safePair x y z) (xy2 : safePair y z w)
    (xz : x 2 < z 2) (yw : y 2 < w 2) (xw : x 2 < w 2) :
    Disjoint (segment ℝ x y) (segment ℝ z w) := by
  by_cases a : y 2 < z 2
  · exact overlook xz xw a yw
  apply Set.disjoint_left.mpr
  intro u r t
  rw [segment_symm] at r
  obtain ⟨p,hp,d⟩ := on_line r
  obtain ⟨q,hq,e⟩ := on_line t
  have h := d.trans e.symm
  have k := cover_triangle hp.1 hq.1 h
  have eq := congrArg (fun f : E3 => f 2) h
  change (y+p • (x-y)) 2 = (z+q • (w-z)) 2 at eq
  rw [read_height,read_height] at eq
  have out := below_block (dist x y) _ _ (y 2-x 2) (z 2-y 2) (w 2-z 2) _ _
    yz zw xy1 xy2 (sub_nonpos.mpr (not_lt.mp a)) hp.1 hq.1 k
  linarith only [out,eq]

variable {m : ℕ} {v : Fin (m+1) → E3}

def locallySafe (v : Fin (m+1) → E3) : Prop :=
  ∀ e f : Fin m, f.val = e.val + 1 →
      safePair (v e.castSucc) (v e.succ) (v f.succ)

/-- Increases over two or more edges suffice if the sums of adjacent
unit directions have positive height. A single edge may descend. -/
theorem clear (h : rises v) (k : locallySafe v)
    (l : ∀ i : Fin m, 0 < dist (v i.castSucc) (v i.succ))
    (e f : Fin m) (p : e.val + 1 < f.val) : Disjoint (edge v e) (edge v f) := by
  have xz := h e.castSucc f.castSucc (by simp; omega)
  have yw := h e.succ f.succ (by simp; omega)
  have xw := h e.castSucc f.succ (by simp; omega)
  by_cases q : e.val+2 < f.val
  · exact overlook xz xw (h e.succ f.castSucc (by simp;omega)) yw
  let i : Fin m := ⟨e.val+1,by omega⟩
  have a : i.succ = f.castSucc := Fin.ext (by simp [i];omega)
  have b : i.castSucc = e.succ := rfl
  have z := l i
  rw [a,b] at z
  have r := k e i rfl
  rw [a] at r
  have t := k i f (by simp [i];omega)
  rw [a,b] at t
  exact apart_three z (l f) r t xz yw xw

end
end ChainLift

/- Adjacent -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

lemma meet_once {x y z : E3} (h : 0 < EuclideanGeometry.angle x y z) :
    segment ℝ x y ∩ segment ℝ y z ⊆ {y} := by
  intro u s
  have a := s.1
  rw [segment_symm] at a
  obtain ⟨p,hp,e⟩ := on_line a
  obtain ⟨q,hq,t⟩ := on_line s.2
  rcases hp.1.eq_or_lt with j|j
  · rw [← e,← j,zero_smul,add_zero]
    exact Set.mem_singleton _
  rcases hq.1.eq_or_lt with k|k
  · rw [← t,← k,zero_smul,add_zero]
    exact Set.mem_singleton _
  have g : p • (x-y) = q • (z-y) := add_left_cancel (e.trans t.symm)
  change 0 < InnerProductGeometry.angle (x-y) (z-y) at h
  rw [← InnerProductGeometry.angle_smul_left_of_pos _ _ j,
    ← InnerProductGeometry.angle_smul_right_of_pos _ _ k,g] at h
  have n := ne_of_gt h
  by_cases r : q • (z-y) = 0
  · rw [r] at g
    rw [← t,r,add_zero]
    exact Set.mem_singleton _
  exact (n (InnerProductGeometry.angle_self r)).elim

variable {m : ℕ} {a : ℕ → ℝ} {l : Fin m → ℝ} {v : Fin (m+1) → E3}

def correct (l : Fin m → ℝ) (a : ℕ → ℝ) (v : Fin (m+1) → E3) : Prop :=
  (∀ e : Fin m, dist (v e.castSucc) (v e.succ) = l e) ∧
    ∀ e f : Fin m, f.val = e.val + 1 →
      EuclideanGeometry.angle (v e.castSucc) (v e.succ) (v f.succ) = a e.val

lemma linked {e f : Fin m} (h : f.val = e.val+1) : e.succ = f.castSucc := by
  apply Fin.ext
  exact h.symm

theorem ready (ml : ∀ i, 0 < l i) (lo : ∀ i, i+1 < m → 0 < a i)
    (b : correct l a v) (h : rises v) (p : locallySafe v) : v ∈ configurations l a := by
  refine ⟨b.1,b.2,?_,clear h p (fun i => by rw [b.1]; exact ml i)⟩
  intro e f t
  have g := lo e.val (t ▸ f.isLt)
  rw [← b.2 _ _ t] at g
  unfold edge
  rw [← linked t]
  exact meet_once g

end
end ChainLift

/- Directions -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

def unitVec (x : ℝ) (z : ℂ) : E3 :=
  !₂[horizontal x*z.re,horizontal x*z.im,x]

lemma dot_xyz (x y : E3) :
    ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

lemma unitVec_norm {x : ℝ} {z : ℂ} (h : 0 < 1-x^2) (u : Complex.normSq z = 1) :
    ‖unitVec x z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,dot_xyz]
  change horizontal x*z.re*(horizontal x*z.re) + horizontal x*z.im*(horizontal x*z.im) + x*x = 1^2
  rw [Complex.normSq_apply] at u
  linear_combination horizontal x^2 * u + horizontal_sq h

lemma dot_mul (x y : ℝ) (z w : ℂ) (u : Complex.normSq z = 1) :
    ⟪unitVec x z,unitVec y (z*w)⟫ = horizontal x * horizontal y*w.re + x*y := by
  rw [dot_xyz]
  change horizontal x*z.re*(horizontal y*(z*w).re) +
    horizontal x*z.im*(horizontal y*(z*w).im) + x*y = _
  rw [Complex.mul_re,Complex.mul_im]
  rw [Complex.normSq_apply] at u
  linear_combination horizontal x * horizontal y * w.re * u

variable {m : ℕ} {a : ℕ → ℝ} {l h : Fin m → ℝ}

def direction (a : ℕ → ℝ) (h : Fin m → ℝ) (s : Fin m → Bool) (i : Fin m) :=
  unitVec (h i) (bearing (turn a h s) i.val)

def draw (l : Fin m → ℝ) (a : ℕ → ℝ) (h : Fin m → ℝ) (s : Fin m → Bool) :=
  integral (fun i => l i • direction a h s i)

lemma step_draw (l : Fin m → ℝ) (a : ℕ → ℝ) (h : Fin m → ℝ) (s : Fin m → Bool) (i : Fin m) :
    draw l a h s i.succ - draw l a h s i.castSucc = l i • direction a h s i :=
  integral_step _ i

lemma length_ok (b : feasible a h) (s : Fin m → Bool) (i : Fin m) :
    ‖direction a h s i‖ = 1 :=
  unitVec_norm (b.1 i) (bearing_unit b s i.val)

lemma dot_ok (b : feasible a h) (s : Fin m → Bool) (i j : Fin m) (e : j.val = i.val+1) :
    ⟪direction a h s i, direction a h s j⟫ = dotAt a i := by
  unfold direction
  rw [bearing_link s e,dot_mul _ _ _ _ (bearing_unit b s _),twist_re (b.1 i) (b.1 j)]

lemma draw_correct (ml : ∀ i, 0 < l i) (p : proper m a)
    (b : feasible a h) (s : Fin m → Bool) : correct l a (draw l a h s) := by
  constructor
  · intro i
    rw [dist_comm,dist_eq_norm,step_draw,norm_smul,length_ok b,Real.norm_eq_abs,
      abs_of_pos (ml i),mul_one]
  intro i j e
  change InnerProductGeometry.angle (draw l a h s i.castSucc - draw l a h s i.succ)
    (draw l a h s j.succ - draw l a h s i.succ) = _
  rw [← neg_sub,step_draw,linked e,step_draw,← smul_neg,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (ml i),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (ml j)]
  obtain ⟨lo,hi⟩ := p i.val (e ▸ j.isLt)
  apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
    ⟨lo.le,hi⟩
  have g := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (-direction a h s i) (direction a h s j)
  rw [norm_neg,length_ok b,length_ok b,mul_one,mul_one,inner_neg_left,dot_ok b s i j e,
    dotAt,neg_neg] at g
  exact g

end
end ChainLift

/- Rigid -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
open Submodule
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

lemma distance_move (R : E3 ≃ₗᵢ[ℝ] E3) (p q x y : E3) :
    dist (R (x-p) + q) (R (y-p) + q) = dist x y := by
  rw [dist_add_right, R.isometry.dist_eq, dist_sub_right]

lemma rigid_preimage (R : E3 ≃ₗᵢ[ℝ] E3) (p q x y z : E3)
    (h : z ∈ segment ℝ (R (x-p) + q) (R (y-p) + q)) :
    ∃ u ∈ segment ℝ x y, R (u-p) + q = z := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨_,⟨t,ht,rfl⟩,?_⟩
  rw [add_sub_right_comm, map_add,R.map_smul,
    add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right,add_right_comm]

lemma move_all (hv : v ∈ configurations l a)
    (R : E3 ≃ₗᵢ[ℝ] E3) (p q : E3) :
    (fun i => R (v i-p)+q) ∈ configurations l a := by
  have k (i : Fin m) :
      dist (R (v i.castSucc-p)+q) (R (v i.succ-p)+q) = l i :=
    (distance_move _ _ _ _ _).trans (hv.1 i)
  have inj {x y : E3} (h : R (x-p)+q = R (y-p)+q) : x = y :=
    sub_left_inj.mp (R.injective (add_right_cancel h))
  refine ⟨k,?_,?_,?_⟩
  · intro i j e
    change InnerProductGeometry.angle
      (R (v i.castSucc-p)+q-(R (v i.succ-p)+q))
      (R (v j.succ-p)+q-(R (v i.succ-p)+q)) = _
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← map_sub,← map_sub,
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact (R.toLinearIsometry.angle_map _ _).trans (hv.2.1 i j e)
  · intro i j e z hz
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i.castSucc) (v i.succ) _ hz.1
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j.castSucc) (v j.succ) _ hz.2
    have r := inj (b.trans c.symm)
    subst y
    have ex : x = v i.succ := hv.2.2.1 i j e ⟨u,t⟩
    exact Set.mem_singleton_iff.mpr (by rw [← b,ex])
  · intro i j n
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i.castSucc) (v i.succ) _ hz
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j.castSucc) (v j.succ) _ hz'
    have r := inj (b.trans c.symm)
    subst y
    exact Set.disjoint_left.mp (hv.2.2.2 i j n) u t

lemma get_normal (h : IsFlat v) :
    ∃ n : E3, n ≠ 0 ∧ ∀ i j, ⟪v i-v j,n⟫ = 0 := by
  have bad : (vectorSpan ℝ (Set.range v))ᗮ ≠ ⊥ := by
    intro e
    unfold IsFlat at h
    rw [orthogonal_eq_bot_iff.mp e] at h
    simp [E3] at h
  obtain ⟨n,hn,t⟩ := exists_mem_ne_zero_of_ne_bot bad
  exact ⟨n,t,fun i j => (mem_orthogonal _ _).mp hn _
    (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j))⟩

lemma mirror_moves (hv : v ∈ configurations l a)
    {n : E3} (hn : n ≠ 0) (perp : ∀ i j, ⟪v i-v j,n⟫ = 0)
    (i : Fin (m+1)) {d : E3} (hd : d ≠ 0) (q : E3) :
    JoinedIn (configurations l a) v (fun j => (ℝ ∙ d)ᗮ.reflection (v j-v i)+q) := by
  have dim : 1 < Module.rank ℝ E3 := Module.one_lt_rank_of_one_lt_finrank (by simp [E3])
  have con := isPathConnected_compl_singleton_of_one_lt_rank dim (0:E3)
  obtain ⟨γ,g⟩ := con.joinedIn n (Set.mem_compl_singleton_iff.mpr hn)
    d (Set.mem_compl_singleton_iff.mpr hd)
  let path := fun t : unitInterval => fun j =>
    (ℝ ∙ γ t)ᗮ.reflection (v j-v i) + (v i + (t:ℝ) • (q-v i))
  have a0 : path 0 = v := by
    funext j
    dsimp only [path]
    rw [γ.source,Submodule.reflection_eq_self_iff _ |>.mpr
      (mem_orthogonal_singleton_iff_inner_left.mpr (perp j i))]
    simp
  have a1 : path 1 = fun j => (ℝ ∙ d)ᗮ.reflection (v j-v i)+q := by
    funext j
    simp [path]
  have cont : Continuous path := by
    apply continuous_pi_iff.mpr
    intro j
    have cn : ∀ t, ‖γ t‖ ^ 2 ≠ (0:ℝ) := fun t =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp (g t)))
    simp only [path,reflection_orthogonal_apply,reflection_singleton_apply,RCLike.ofReal_real_eq_id,
      id_eq]
    fun_prop (disch := exact cn _)
  exact ⟨⟨⟨path,cont⟩,a0,a1⟩,fun _ => move_all hv _ _ _⟩

end
end ChainLift

/- Congruent -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
open Submodule
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

/-- Composing reflections is enough. Fix a prescribed list of vertices
one at a time, moving the whole chain by an isometry at every instant. -/
lemma placements (hv : v ∈ configurations l a)
    (flat : ∃ n : E3, n ≠ 0 ∧ ∀ i j, ⟪v i-v j,n⟫ = 0)
    (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) (S : Finset (Fin (m+1))) :
    ∃ (u : Fin (m+1) → E3) (n : E3), JoinedIn (configurations l a) v u ∧
      n ≠ 0 ∧ (∀ i j, ⟪u i-u j,n⟫ = 0) ∧ (∀ i j, dist (u i) (u j) = dist (w i) (w j)) ∧
      ∀ i ∈ S, u i = w i := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨n,hn,t⟩ := flat
    exact ⟨v,n,JoinedIn.refl hv,hn,t,eq,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨u,n,j,hn,perp,metric,fixed⟩ := ih
    by_cases hi : u i = w i
    · refine ⟨u,n,j,hn,perp,metric,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact hi
      exact fixed k h
    let d := w i-u i
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
    let R := (ℝ ∙ d)ᗮ.reflection
    let y := fun k => R (u k-u i) + w i
    have go : JoinedIn (configurations l a) u y :=
      mirror_moves j.target_mem hn perp i hd (w i)
    have t : R n ≠ 0 := fun e => hn (R.injective (e.trans (map_zero R).symm))
    refine ⟨y,R n,j.trans go,t,?_,?_,?_⟩
    · intro k l'
      dsimp only [y]
      rw [add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right,R.inner_map_map]
      exact perp k l'
    · intro k r
      exact (distance_move _ _ _ _ _).trans (metric k r)
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · simp [y]
    have e := metric k i
    rw [← fixed k h,dist_eq_norm,dist_eq_norm] at e
    have a := Submodule.reflection_sub e
    rw [sub_sub_sub_cancel_left] at a
    change (ℝ ∙ (w i-u i))ᗮ.reflection (u k-u i)+w i = w k
    rw [a,sub_add_cancel,fixed k h]

theorem congruent_normal (hv : v ∈ configurations l a)
    (flat : ∃ n : E3, n ≠ 0 ∧ ∀ i j, ⟪v i-v j,n⟫ = 0) (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    JoinedIn (configurations l a) v w := by
  obtain ⟨u,_,j,_,_,_,e⟩ := placements hv flat eq Finset.univ
  rw [← show u = w from funext fun i => e i (Finset.mem_univ i)]
  exact j

theorem congruent_path (hv : v ∈ configurations l a)
    (flat : IsFlat v) (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    JoinedIn (configurations l a) v w := congruent_normal hv (get_normal flat) eq

end
end ChainLift

/- Place -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
open Submodule

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

def axisX : E3 := !₂[1,0,0]
def axisY : E3 := !₂[0,1,0]
def axisZ : E3 := !₂[0,0,1]

@[simp] lemma xDot (x : E3) : ⟪x,axisX⟫ = x 0 := by
  rw [dot_xyz]
  change x 0*1+x 1*0+x 2*0 = _
  ring

@[simp] lemma yDot (x : E3) : ⟪x,axisY⟫ = x 1 := by
  rw [dot_xyz]
  change x 0*0+x 1*1+x 2*0 = _
  ring

@[simp] lemma zDot (x : E3) : ⟪x,axisZ⟫ = x 2 := by
  rw [dot_xyz]
  change x 0*0+x 1*0+x 2*1 = _
  ring

lemma xUnit : ‖axisX‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,xDot,one_pow]
  rfl

lemma zUnit : ‖axisZ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,zDot,one_pow]
  rfl

lemma flatten (hv : v ∈ configurations l a) (flat : IsFlat v) :
    ∃ w, JoinedIn (configurations l a) v w ∧ w 0 = 0 ∧ ∀ i, w i 2 = 0 := by
  obtain ⟨n,hn,h⟩ := get_normal flat
  let N := ‖n‖⁻¹ • n
  have hu : ‖N‖ = ‖axisZ‖ := by
    rw [zUnit]
    exact norm_smul_inv_norm hn
  let R := (ℝ ∙ (N-axisZ))ᗮ.reflection
  have k : R N = axisZ := reflection_sub hu
  let w := fun i => R (v i - v 0)
  refine ⟨w,congruent_path hv flat ?_,by simp [w],?_⟩
  · intro i j
    exact ((R.isometry.dist_eq (v i-v 0) (v j-v 0)).trans (dist_sub_right _ _ _)).symm
  intro i
  unfold w
  rw [← zDot,← k,R.inner_map_map]
  unfold N
  rw [inner_smul_right,h,mul_zero]

lemma adjust (hv : v ∈ configurations l a) (z : ∀ i, v i 2 = 0)
    (R : E3 ≃ₗᵢ[ℝ] E3) (r : R axisZ = axisZ) :
    JoinedIn (configurations l a) v (fun i => R (v i)) ∧ ∀ i, R (v i) 2 = 0 := by
  have h (i j) : ⟪v i-v j,axisZ⟫ = 0 := by
    rw [inner_sub_left,zDot,zDot,z,z,sub_zero]
  have ne : axisZ ≠ 0 := norm_ne_zero_iff.mp (by rw [zUnit]; exact one_ne_zero)
  have eq (i j) : dist (v i) (v j) = dist (R (v i)) (R (v j)) := (R.isometry.dist_eq _ _).symm
  refine ⟨congruent_normal hv ⟨axisZ,ne,h⟩ eq,fun i => ?_⟩
  rw [← zDot,← r,R.inner_map_map,zDot,z]

lemma standard (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a) (flat : IsFlat v) :
    ∃ w, JoinedIn (configurations l a) v w ∧ w 0 = 0 ∧ (∀ i, w i 2 = 0) ∧
      ∀ i : Fin m, i.val = 0 → w i.succ - w i.castSucc = l i • axisX := by
  obtain ⟨u,j,o,z⟩ := flatten hv flat
  by_cases hm : 0 < m
  · let e : Fin m := ⟨0,hm⟩
    let x := u e.succ - u e.castSucc
    let d := x - l e • axisX
    let R := (ℝ ∙ d)ᗮ.reflection
    have q : R axisZ = axisZ := by
      apply (reflection_eq_self_iff _).mpr
      apply mem_orthogonal_singleton_iff_inner_left.mpr
      rw [real_inner_comm,zDot]
      simp only [d,x,PiLp.sub_apply,PiLp.smul_apply,z]
      change (0:ℝ)-0-l e*0 = 0
      ring
    have b : ‖x‖ = ‖l e • axisX‖ := by
      rw [norm_smul,xUnit,mul_one,Real.norm_eq_abs,abs_of_pos (ml e)]
      rw [← j.target_mem.1 e,dist_comm,dist_eq_norm]
    obtain ⟨go,k⟩ := adjust j.target_mem z R q
    refine ⟨_,j.trans go,by rw [o,map_zero],k,?_⟩
    intro i h
    have hi : i = e := Fin.ext h
    rw [hi,← map_sub]
    exact reflection_sub b
  refine ⟨u,j,o,z,?_⟩
  intro i _
  omega

end
end ChainLift

/- Rotation -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

def tilt (b : E3) (c s : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := x + ((c-1)*⟪x,b⟫ - s*x 2) • b + (s*⟪x,b⟫ + (c-1)*x 2) • axisZ
  map_add' x y := by
    simp only [inner_add_left,PiLp.add_apply,mul_add,add_sub_add_comm,add_smul]
    module
  map_smul' a x := by
    simp only [RingHom.id_apply,real_inner_smul_left,PiLp.smul_apply,smul_eq_mul,
      smul_add,smul_smul]
    module

lemma tilt_start (b x : E3) : tilt b 1 0 x = x := by simp [tilt]

lemma tilt_height {b : E3} (z : b 2 = 0) (c s : ℝ) (x : E3) :
    tilt b c s x 2 = c*x 2 + s*⟪x,b⟫ := by
  simp only [tilt,LinearMap.coe_mk,AddHom.coe_mk,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    z,mul_zero,add_zero]
  have h : axisZ 2 = 1 := rfl
  rw [h]
  ring

lemma tilt_dot {b : E3} {c s : ℝ} (u : ‖b‖ = 1) (z : b 2 = 0)
    (h : c^2+s^2 = 1) (x y : E3) : ⟪tilt b c s x,tilt b c s y⟫ = ⟪x,y⟫ := by
  have e : ⟪axisZ,b⟫ = 0 := by rw [real_inner_comm,zDot,z]
  simp only [tilt,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,u,zUnit,
    e,zDot,z,real_inner_comm y b,real_inner_comm y axisZ]
  linear_combination (⟪x,b⟫*⟪y,b⟫ + x 2*y 2)*h

lemma tilt_unit {b : E3} {c s : ℝ} (u : ‖b‖ = 1) (z : b 2 = 0)
    (h : c^2+s^2 = 1) (x : E3) : ‖tilt b c s x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,tilt_dot u z h]

lemma decompose (t : ℝ) (d : ℂ) :
    unitVec t d = horizontal t • unitVec 0 d + t • axisZ := by
  have h : horizontal 0 = 1 := by simp [horizontal]
  ext k
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases k
  · change horizontal t*d.re = horizontal t*(horizontal 0*d.re)+t*0
    rw [h]; ring
  · change horizontal t*d.im = horizontal t*(horizontal 0*d.im)+t*0
    rw [h]; ring
  change t = horizontal t*0+t*1
  ring

def co (x y : ℝ) := horizontal x*horizontal y+x*y
def si (x y : ℝ) := horizontal x*y-x*horizontal y

lemma unitCS {x y : ℝ} (h : 0 < 1-x^2) (g : 0 < 1-y^2) :
    co x y ^ 2 + si x y ^ 2 = 1 := by
  unfold co si
  linear_combination (horizontal y^2+y^2)*horizontal_sq h + horizontal_sq g

lemma tilt_goal {x y : ℝ} {d : ℂ} (h : 0 < 1-x^2) (u : Complex.normSq d = 1) :
    tilt (unitVec 0 d) (co x y) (si x y) (unitVec x d) = unitVec y d := by
  let b := unitVec 0 d
  have n : ‖b‖ = 1 := unitVec_norm (by norm_num) u
  have e : ⟪axisZ,b⟫ = 0 := by rw [real_inner_comm,zDot]; rfl
  have q : ⟪unitVec x d,b⟫ = horizontal x := by
    rw [decompose,inner_add_left,real_inner_smul_left,real_inner_smul_left,e,
      real_inner_self_eq_norm_sq,n,one_pow,mul_one,mul_zero,add_zero]
  have r : unitVec x d 2 = x := rfl
  change unitVec x d + ((co x y-1)*⟪unitVec x d,b⟫-si x y*unitVec x d 2) • b +
      (si x y*⟪unitVec x d,b⟫+(co x y-1)*unitVec x d 2) • axisZ = _
  have a : (co x y-1)*horizontal x-si x y*x = horizontal y - horizontal x := by
    unfold co si
    linear_combination horizontal y * horizontal_sq h
  have k : si x y*horizontal x+(co x y-1)*x = y-x := by
    unfold co si
    linear_combination y * horizontal_sq h
  rw [q,r,a,k,decompose x d,decompose y d]
  unfold b
  module

end
end ChainLift

/- FrameAxes -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

variable {x y : ℝ}

lemma co_pos (lo : 0 < x) (e : x ≤ y) (h : 0 < 1-x^2) (g : 0 < 1-y^2) :
    0 < co x y := add_pos (mul_pos (horizontal_pos h) (horizontal_pos g))
    (mul_pos lo (lo.trans_le e))

lemma si_nonneg (lo : 0 < x) (e : x ≤ y) :
    0 ≤ si x y := by
  have h : horizontal y ≤ horizontal x :=
    Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr e) (add_nonneg lo.le (lo.le.trans e))])
  rw [si,sub_nonneg,mul_comm _ y]
  exact mul_le_mul e h (Real.sqrt_nonneg _) (lo.le.trans e)

lemma tilt_at_start (h : 0 < 1-x^2) (b v : E3) : tilt b (co x x) (si x x) v = v := by
  have a : co x x = 1 := by
    unfold co
    linarith only [horizontal_sq h]
  have e : si x x = 0 := by unfold si;ring
  rw [a,e,tilt_start]

lemma continuous_tilt (b : E3) (x : ℝ) (v : E3) :
    Continuous (fun y => tilt b (co x y) (si x y) v) := by
  simp only [tilt,LinearMap.coe_mk,AddHom.coe_mk,co,si,horizontal]
  fun_prop

lemma disk_slope {c : ℝ}
    (small : 0 < 1-x^2) (valid : 0 ≤ disk c x x) (off : c ≠ x) :
    ∃ u ∈ Set.Icc x 1, u < 1 ∧ disk c u x = 0 := by
  have p : x < 1 := by nlinarith
  have q : disk c 1 x < 0 := by
    unfold disk
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr off)]
  have h : ContinuousOn (fun t => disk c t x) (Set.Icc x 1) := by unfold disk;fun_prop
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' p.le h (show (0:ℝ) ∈ Set.Icc (disk c 1 x) (disk c x x)
    from ⟨q.le,valid⟩)
  exact ⟨u,hu,hu.2.lt_of_ne (by rintro rfl; exact q.ne eq),eq⟩

end
end ChainLift

/- Code -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}

def side (v : Fin (m+1) → E3) (i : Fin m) := v i.succ - v i.castSucc

def lineDir (l : Fin m → ℝ) (v : Fin (m+1) → E3) (i : Fin m) := (l i)⁻¹ • side v i

def az (l : Fin m → ℝ) (v : Fin (m+1) → E3) (i : Fin m) : ℂ :=
  ⟨lineDir l v i 0, lineDir l v i 1⟩

lemma normalize_unit (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a) (i : Fin m) :
    ‖lineDir l v i‖ = 1 := by
  have h := hv.1 i
  rw [dist_comm,dist_eq_norm] at h
  rw [lineDir,side,norm_smul,h,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ml i)),
    inv_mul_cancel₀ (ml i).ne']

lemma normalize_zero (l : Fin m → ℝ) (z : ∀ i, v i 2 = 0) (i : Fin m) :
    lineDir l v i 2 = 0 := by
  simp [lineDir,side,PiLp.sub_apply,PiLp.smul_apply,z]

lemma az_unit (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a) (z : ∀ i, v i 2 = 0)
    (i : Fin m) : Complex.normSq (az l v i) = 1 := by
  have h := congrArg (fun t : ℝ => t^2) (normalize_unit ml hv i)
  change ‖lineDir l v i‖^2 = (1:ℝ)^2 at h
  rw [← real_inner_self_eq_norm_sq,dot_xyz,normalize_zero l z,zero_mul,add_zero,one_pow] at h
  exact h

lemma az_back (ml : ∀ i, 0 < l i) (z : ∀ i, v i 2 = 0) (i : Fin m) :
    l i • unitVec 0 (az l v i) = side v i := by
  have eq : unitVec 0 (az l v i) = lineDir l v i := by
    ext k
    have h : horizontal 0 = 1 := by simp [horizontal]
    fin_cases k
    · exact (show horizontal 0*lineDir l v i 0 = lineDir l v i 0 by rw [h,one_mul])
    · exact (show horizontal 0*lineDir l v i 1 = lineDir l v i 1 by rw [h,one_mul])
    exact (normalize_zero l z i).symm
  rw [eq,lineDir,smul_smul,mul_inv_cancel₀ (ml i).ne',one_smul]

lemma dir_angle (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (i j : Fin m) (e : j.val = i.val+1) :
    InnerProductGeometry.angle (-lineDir l v i) (lineDir l v j) = a i.val := by
  unfold lineDir
  rw [← smul_neg,InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (ml i)),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (ml j))]
  rw [side,side,neg_sub,← linked e]
  exact hv.2.1 _ _ e

lemma az_real (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (z : ∀ i, v i 2 = 0) (i j : Fin m) (e : j.val = i.val+1) :
    (conj (az l v i)*az l v j).re = dotAt a i := by
  have k := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (-lineDir l v i) (lineDir l v j)
  rw [dir_angle ml hv i j e,norm_neg,normalize_unit ml hv,normalize_unit ml hv,
    mul_one,mul_one,inner_neg_left,dot_xyz,normalize_zero l z,zero_mul,add_zero] at k
  rw [dotAt,k,neg_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  rfl

lemma choose_signs (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a) (z : ∀ i, v i 2 = 0) :
    ∃ s : Fin m → Bool, ∀ i j : Fin m, j.val = i.val+1 →
      turn a 0 s i = conj (az l v i)*az l v j := by
  have e (i : Fin m) : ∃ b : Bool, ∀ j : Fin m, j.val = i.val+1 →
      twist (dotAt a i) 0 0 b = conj (az l v i)*az l v j := by
    by_cases g : i.val+1 < m
    · let j : Fin m := ⟨i.val+1,g⟩
      have u : Complex.normSq (conj (az l v i)*az l v j) = 1 := by
        rw [Complex.normSq_mul,Complex.normSq_conj,az_unit ml hv z,az_unit ml hv z,mul_one]
      obtain ⟨b,h⟩ := twist_inverse u (az_real ml hv z i j rfl)
      exact ⟨b,fun k hk => by rw [show k = j from Fin.ext hk]; exact h⟩
    exact ⟨false,fun k hk => False.elim (g (hk ▸ k.isLt))⟩
  choose s hs using e
  exact ⟨s,fun i j h => by rw [turn_next s h];exact hs i j h⟩

end
end ChainLift

/- Height -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {a : ℕ → ℝ} {l h : Fin m → ℝ}

def zAdd : E3 →+ ℝ where
  toFun x := x 2
  map_zero' := rfl
  map_add' _ _ := rfl

lemma draw_height (l : Fin m → ℝ) (a : ℕ → ℝ) (h : Fin m → ℝ)
    (s : Fin m → Bool) (i : Fin (m+1)) :
    draw l a h s i 2 = total (fun e => l e*h e) i.val :=
  total_commute (fun e => l e • direction a h s e) zAdd i.val

lemma diff_height (l : Fin m → ℝ) (a : ℕ → ℝ) (h : Fin m → ℝ)
    (s : Fin m → Bool) (i : Fin m) :
    draw l a h s i.succ 2 - draw l a h s i.castSucc 2 = l i*h i := by
  rw [draw_height,draw_height,Fin.val_succ,Fin.val_castSucc,total_next,add_sub_cancel_left]

theorem draw_valid (ml : ∀ i, 0 < l i) (p : proper m a)
    (b : safe l a h) (s : Fin m → Bool) : draw l a h s ∈ configurations l a := by
  have g := draw_correct ml p b.1 s
  apply ready ml (fun i u => (p i u).1) g
  · intro i j u
    rw [draw_height,draw_height]
    exact b.2.1 i j u
  intro i j e
  unfold safePair
  rw [g.1,diff_height,linked e,g.1,diff_height]
  linarith only [mul_pos (mul_pos (ml i) (ml j)) (b.2.2 i j e)]

end
end ChainLift

/- Motion -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

lemma continuous_coords {z : ℝ → ℂ} (u : ContinuousOn (fun t => (z t).re) unitInterval)
    (v : ContinuousOn (fun t => (z t).im) unitInterval) : ContinuousOn z unitInterval := by
  have e := (Complex.continuous_ofReal.comp_continuousOn u).add
    ((Complex.continuous_ofReal.comp_continuousOn v).mul_const Complex.I)
  exact e.congr fun t _ => (Complex.re_add_im (z t)).symm

lemma continuous_twist (c : ℝ) (b : Bool) {x y : ℝ → ℝ}
    (u : ContinuousOn x unitInterval) (v : ContinuousOn y unitInterval)
    (h : ∀ t ∈ unitInterval, 0 < 1-x t^2) (g : ∀ t ∈ unitInterval, 0 < 1-y t^2) :
    ContinuousOn (fun t => twist c (x t) (y t) b) unitInterval := by
  have m : ContinuousOn (fun t => horizontal (x t)*horizontal (y t)) unitInterval := by
    unfold horizontal
    fun_prop
  have n (t : ℝ) (ht : t ∈ unitInterval) : horizontal (x t)*horizontal (y t) ≠ 0 :=
    (mul_pos (horizontal_pos (h t ht)) (horizontal_pos (g t ht))).ne'
  apply continuous_coords
  · exact (show ContinuousOn (fun t => c-x t*y t) unitInterval from by fun_prop).div m n
  have d : ContinuousOn (fun t => sided b (disk c (x t) (y t))) unitInterval := by
    cases b <;> simp only [sided,disk,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  exact d.div m n

lemma continuous_vec {x : ℝ → ℝ} {z : ℝ → ℂ}
    (h : ContinuousOn x unitInterval) (r : ContinuousOn z unitInterval) :
    ContinuousOn (fun t => unitVec (x t) (z t)) unitInterval := by
  have a : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) := PiLp.continuous_toLp _ _
  have b : ContinuousOn (fun t => ![horizontal (x t)*(z t).re,
      horizontal (x t)*(z t).im,x t]) unitInterval := by
    have m : ContinuousOn (fun t => horizontal (x t)) unitInterval := by
      unfold horizontal; fun_prop
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact m.mul (Complex.continuous_re.comp_continuousOn r)
    · exact m.mul (Complex.continuous_im.comp_continuousOn r)
    exact h
  exact a.comp_continuousOn b

variable {m : ℕ} {a : ℕ → ℝ} {l f g : Fin m → ℝ} {H : ℝ → Fin m → ℝ}

lemma continuous_bearing (b : ∀ t ∈ unitInterval, feasible a (H t))
    (d : ∀ i, ContinuousOn (fun t => H t i) unitInterval) (s : Fin m → Bool) (n : ℕ) :
    ContinuousOn (fun t => bearing (turn a (H t) s) n) unitInterval := by
  unfold bearing
  apply continuousOn_finsetProd
  intro i _
  by_cases k : i.val < n
  · simp only [if_pos k]
    by_cases e : i.val+1 < m
    · simp only [turn,dif_pos e]
      exact continuous_twist _ _ (d _) (d _) (fun t ht => (b t ht).1 _)
        (fun t ht => (b t ht).1 _)
    simp only [turn,dif_neg e]
    exact continuousOn_const
  simp only [if_neg k]
  exact continuousOn_const

lemma continuous_draw (b : ∀ t ∈ unitInterval, feasible a (H t))
    (d : ∀ i, ContinuousOn (fun t => H t i) unitInterval) (s : Fin m → Bool) :
    ContinuousOn (fun t => draw l a (H t) s) unitInterval := by
  apply continuousOn_pi.mpr
  intro k
  unfold draw integral total
  apply continuousOn_finsetSum
  intro i _
  by_cases e : i.val < k.val
  · simp only [if_pos e]
    exact (show ContinuousOn (fun _ : ℝ => l i) unitInterval from continuousOn_const).smul (continuous_vec (d i) (continuous_bearing b d s i.val))
  simp only [if_neg e]
  exact continuousOn_const

theorem walk (ml : ∀ i, 0 < l i) (p : proper m a) (b : feasible a f)
    (d : free l f ∨ f = 0) (u : safe l a g) (s : Fin m → Bool)
    (start : draw l a f s ∈ configurations l a) :
    JoinedIn (configurations l a) (draw l a f s) (draw l a g s) := by
  have pos (t : ℝ) (e : t ∈ unitInterval) := b.blend_ok u.1 e
  have cont (i : Fin m) : ContinuousOn (fun t => blend f g t i) unitInterval := by
    unfold blend mix
    fun_prop
  refine JoinedIn.ofLine (continuous_draw (l:=l) pos cont s) (by simp) (by simp) ?_
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with e|e
  · simpa [← e] using start
  exact draw_valid ml p ⟨pos t ht,free.blend_ok d u.2 ⟨e,ht.2⟩⟩ s

end
end ChainLift

/- Encode -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

lemma same_sides (o : v 0 = w 0) (k : ∀ i, side v i = side w i) : v = w := by
  have e (n : ℕ) : ∀ i : Fin (m+1), i.val = n → v i = w i := by
    induction n with
    | zero =>
      intro i h
      rw [show i = 0 from Fin.ext h]
      exact o
    | succ n ih =>
      intro i h
      let j : Fin m := ⟨n,by omega⟩
      have hi : i = j.succ := Fin.ext h
      have eq := k j
      unfold side at eq
      rw [ih j.castSucc rfl] at eq
      rw [hi]
      exact sub_left_inj.mp eq
  exact funext fun i => e _ i rfl

lemma readback (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a) (z : ∀ i, v i 2 = 0)
    (x : ∀ i : Fin m, i.val = 0 → side v i = l i • axisX)
    {s : Fin m → Bool} (k : ∀ i j : Fin m, j.val = i.val+1 →
      turn a 0 s i = conj (az l v i)*az l v j) (n : ℕ) :
    ∀ i : Fin m, i.val = n → bearing (turn a 0 s) n = az l v i := by
  induction n with
  | zero =>
    intro i h
    have u : lineDir l v i = axisX := by
      rw [lineDir,x i h,smul_smul,inv_mul_cancel₀ (ml i).ne',one_smul]
    rw [bearing_zero,az,u]
    rfl
  | succ n ih =>
    intro i h
    let j : Fin m := ⟨n,by omega⟩
    change bearing (turn a 0 s) (j.val+1) = _
    rw [bearing_next,ih j rfl,k j i h,← mul_assoc,Complex.mul_conj,az_unit ml hv z,
      Complex.ofReal_one,one_mul]

theorem encode (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a) (flat : IsFlat v) :
    ∃ s, JoinedIn (configurations l a) v (draw l a 0 s) := by
  obtain ⟨u,go,o,z,x⟩ := standard ml hv flat
  obtain ⟨s,k⟩ := choose_signs ml go.target_mem z
  refine ⟨s,?_⟩
  have eq : draw l a 0 s = u := by
    apply same_sides
    · simp [draw,integral,o]
    intro i
    unfold side
    rw [step_draw,direction,readback ml go.target_mem z x k _ i rfl]
    exact az_back ml z i
  rwa [eq]

end
end ChainLift

/- Gates -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {a : ℕ → ℝ} {l f g : Fin m → ℝ} {s r : Fin m → Bool} {i : Fin m}

/-- A joint at which the two choices can meet away from collisions.
The final, unused turn is harmless. -/
def gate (l : Fin m → ℝ) (a : ℕ → ℝ) (i : Fin m) : Prop :=
  ∃ h, safe l a h ∧ ∀ j : Fin m, j.val = i.val+1 → disk (dotAt a i) (h i) (h j) = 0

lemma gate_meet (d : ∀ j : Fin m, j.val = i.val+1 → disk (dotAt a i) (f i) (f j) = 0)
    (c : ∀ j, j ≠ i → s j = r j) : draw l a f s = draw l a f r := by
  have eq : turn a f s = turn a f r := by
    funext k
    by_cases e : k = i
    · subst k
      by_cases u : i.val+1 < m
      · let j : Fin m := ⟨i.val+1,u⟩
        have h : j.val = i.val+1 := rfl
        rw [turn_next s h, turn_next r h, twist_match (d j h) (s i) (r i)]
      simp [turn,u]
    simp only [turn,c k e]
  unfold draw direction
  rw [eq]

lemma join_one (ml : ∀ j, 0 < l j) (p : proper m a) (u : safe l a g)
    (e : gate l a i) (c : ∀ j, j ≠ i → s j = r j) :
    JoinedIn (configurations l a) (draw l a g s) (draw l a g r) := by
  obtain ⟨h,b,d⟩ := e
  have first := walk ml p u.1 (Or.inl u.2) b s (draw_valid ml p u s)
  rw [gate_meet d c] at first
  exact first.trans (walk ml p b.1 (Or.inl b.2) u r (draw_valid ml p b r))

lemma join_many (ml : ∀ j, 0 < l j) (p : proper m a) (u : safe l a g)
    (S : Finset (Fin m)) (c : ∀ j, s j ≠ r j → j ∈ S ∧ gate l a j) :
    JoinedIn (configurations l a) (draw l a g s) (draw l a g r) := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have eq : s = r := funext fun i => by
      by_contra n
      exact Finset.notMem_empty i (c i n).1
    rw [eq]
    exact JoinedIn.refl (draw_valid ml p u r)
  | @insert k S _ ih =>
    by_cases e : s k = r k
    · apply ih
      intro i t
      rcases Finset.mem_insert.mp (c i t).1 with rfl|v
      · exact (t e).elim
      exact ⟨v,(c i t).2⟩
    let s' := Function.update s k (r k)
    have q : ∀ j, j ≠ k → s j = s' j := fun j h => (Function.update_of_ne h _ _).symm
    apply (join_one ml p u (c k e).2 q).trans
    apply ih
    intro i t
    have ne : i ≠ k := by
      rintro rfl
      exact t (Function.update_self _ _ _)
    rw [← q i ne] at t
    exact ⟨(Finset.mem_insert.mp (c i t).1).resolve_left ne,(c i t).2⟩

/-- Only the endpoints have to be simple in the plane. The intermediate
turn choices are made in space even if they cross when drawn flat. -/
theorem join_codes (ml : ∀ j, 0 < l j) (p : proper m a)
    (x : draw l a 0 s ∈ configurations l a) (y : draw l a 0 r ∈ configurations l a)
    (c : ∀ i, s i ≠ r i → gate l a i) :
    JoinedIn (configurations l a) (draw l a 0 s) (draw l a 0 r) := by
  obtain ⟨g,u⟩ := get_safe ml p
  have start := walk ml p (feasible_zero a) (Or.inr rfl) u s x
  have finish := walk ml p (feasible_zero a) (Or.inr rfl) u r y
  exact start.trans ((join_many ml p u Finset.univ (s:=s) (r:=r)
    (fun j h => ⟨Finset.mem_univ _,c j h⟩)).trans finish.symm)

end
end ChainLift

/- Mirror -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
open Submodule

noncomputable section

def flipY := (ℝ ∙ axisY)ᗮ.reflection

lemma flipY_z : flipY axisZ = axisZ := by
  apply (reflection_eq_self_iff _).mpr
  apply mem_orthogonal_singleton_iff_inner_left.mpr
  rw [yDot]
  rfl

lemma flipY_x : flipY axisX = axisX := by
  apply (reflection_eq_self_iff _).mpr
  apply mem_orthogonal_singleton_iff_inner_left.mpr
  rw [yDot]
  rfl

lemma flipY_y : flipY axisY = -axisY := reflection_orthogonalComplement_singleton_eq_neg _

lemma unit_horizontal (z : ℂ) : unitVec 0 z = z.re • axisX + z.im • axisY := by
  have h : horizontal 0 = 1 := by simp [horizontal]
  ext k
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases k
  · change horizontal 0*z.re = z.re*1+z.im*0
    rw [h]; ring
  · change horizontal 0*z.im = z.re*0+z.im*1
    rw [h]; ring
  change (0:ℝ) = z.re*0+z.im*0
  ring

lemma flipY_unit (z : ℂ) : flipY (unitVec 0 z) = unitVec 0 (conj z) := by
  rw [unit_horizontal,unit_horizontal,map_add,flipY.map_smul,flipY.map_smul,flipY_x,flipY_y,
    Complex.conj_re,Complex.conj_im,neg_smul,smul_neg]

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s : Fin m → Bool}

def mirror (s : Fin m → Bool) := fun i => !(s i)

lemma mirror_turn (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) :
    turn a 0 (mirror s) i = conj (turn a 0 s i) := by
  unfold turn
  split
  · exact twist_conj _ _ _ _
  exact (map_one _).symm

lemma mirror_dir (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) :
    direction a 0 (mirror s) i = flipY (direction a 0 s i) := by
  change unitVec 0 _ = flipY (unitVec 0 _)
  rw [flipY_unit]
  congr 1
  unfold bearing
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  split
  · exact mirror_turn _ _ _
  exact (map_one _).symm

lemma flip_draw (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool) :
    draw l a 0 (mirror s) = fun i => flipY (draw l a 0 s i) := by
  apply same_sides
  · simp [draw,integral]
  intro i
  unfold side
  rw [step_draw,← map_sub,step_draw,flipY.map_smul,mirror_dir]

lemma mirror_move (b : draw l a 0 s ∈ configurations l a) :
    JoinedIn (configurations l a) (draw l a 0 s) (draw l a 0 (mirror s)) := by
  rw [flip_draw]
  refine (adjust b ?_ flipY flipY_z).1
  intro i
  simp [draw_height,total]

end
end ChainLift

/- Pivot -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ}

def evenH (m : ℕ) (x : ℝ) : Fin m → ℝ := fun _ => x

def along (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (x : ℝ) : E3 :=
  unitVec 0 (bearing (turn a (evenH m x) s) i.val)

def rotor (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (x y : ℝ) :=
  tilt (along a s i x) (co x y) (si x y)

def rotateTurn (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (x y : ℝ) (k : Fin m) :=
  if k = i then twist (dotAt a i) y x (s i) else turn a (evenH m x) s k

def rod (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (x y : ℝ) (k : Fin m) :=
  if k ≤ i then rotor a s i x y (direction a (evenH m x) s k)
  else unitVec x (bearing (rotateTurn a s i x y) k.val)

def swing (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (x y : ℝ) :=
  integral (fun k => l k • rod a s i x y k)

def backed (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (x : ℝ) :=
  ∀ k : Fin (m+1), k.val ≤ i.val →
    0 < ⟪draw l a (evenH m x) s i.succ - draw l a (evenH m x) s k,along a s i x⟫

variable {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool} {i j : Fin m} {x y : ℝ}

lemma bearing_agree {f g : Fin m → ℂ} {n : ℕ} (h : ∀ k, k.val < n → f k = g k) :
    bearing f n = bearing g n := by
  unfold bearing
  apply Finset.prod_congr rfl
  intro k _
  split
  · exact h k (by assumption)
  rfl

lemma along_unit (u : feasible a (evenH m x)) (s : Fin m → Bool) (i : Fin m) :
    ‖along a s i x‖ = 1 := unitVec_norm (by norm_num) (bearing_unit u s _)

lemma along_zero (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (x : ℝ) :
    along a s i x 2 = 0 := rfl

lemma swing_step (k : Fin m) :
    swing l a s i x y k.succ - swing l a s i x y k.castSucc = l k • rod a s i x y k :=
  integral_step _ k

lemma swing_init (e : j.val = i.val+1) (u : feasible a (evenH m x)) (s : Fin m → Bool) :
    swing l a s i x x = draw l a (evenH m x) s := by
  have eq : rotateTurn a s i x x = turn a (evenH m x) s := by
    funext k
    by_cases h : k = i
    · subst k
      rw [rotateTurn,if_pos rfl,turn_next s e]; rfl
    exact if_neg h
  have r : rod a s i x x = direction a (evenH m x) s := by
    funext k
    unfold rod rotor
    split
    · exact tilt_at_start (u.1 i) _ _
    rw [eq]
    rfl
  rw [swing,draw,r]

lemma same_before (d : ∀ k, k < i → s k = r k) {k : Fin m} (e : k ≤ i) (a : ℕ → ℝ)
    (f : Fin m → ℝ) :
    bearing (turn a f s) k.val = bearing (turn a f r) k.val := by
  apply bearing_agree
  intro n h
  simp only [turn,d n (lt_of_lt_of_le (show n < k from h) e)]

lemma swing_end (d : ∀ k, k ≠ i → s k = r k)
    (b : disk (dotAt a i) y x = 0) :
    swing l a s i x y = swing l a r i x y := by
  have z : rotateTurn a s i x y = rotateTurn a r i x y := by
    funext k
    by_cases e : k = i
    · subst k
      rw [rotateTurn,rotateTurn,if_pos rfl,if_pos rfl,twist_match b (s i) (r i)]
    simp only [rotateTurn,if_neg e,turn,d k e]
  have before : ∀ k, k < i → s k = r k := fun k h => d k h.ne
  have q : rod a s i x y = rod a r i x y := by
    funext k
    unfold rod rotor along direction
    split
    · rename_i e
      rw [same_before before e,same_before before (le_refl i)]
    rw [z]
  rw [swing,swing,q]

end
end ChainLift

/- PivotMetric -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s : Fin m → Bool}
    {i : Fin m} {x y : ℝ}

lemma rotated_unit (b : feasible a (evenH m x)) (s : Fin m → Bool)
    (g : 0 < 1-y^2) (d : 0 ≤ disk (dotAt a i) y x) (n : ℕ) :
    Complex.normSq (bearing (rotateTurn a s i x y) n) = 1 := by
  unfold bearing
  rw [map_prod]
  apply Finset.prod_eq_one
  intro k _
  unfold rotateTurn
  split
  · split
    · exact twist_unit g (b.1 i) d _
    exact turn_unit b s k
  exact Complex.normSq_one

lemma rotor_dot (b : feasible a (evenH m x)) (s : Fin m → Bool)
    (i : Fin m) (g : 0 < 1-y^2) (v w : E3) :
    ⟪rotor a s i x y v,rotor a s i x y w⟫ = ⟪v,w⟫ :=
  tilt_dot (along_unit b s i) (along_zero a s i x) (unitCS (h:=b.1 i) g) v w

lemma rod_unit (b : feasible a (evenH m x)) (s : Fin m → Bool)
    (g : 0 < 1-y^2) (d : 0 ≤ disk (dotAt a i) y x) (k : Fin m) :
    ‖rod a s i x y k‖ = 1 := by
  unfold rod
  split
  · unfold rotor
    rw [tilt_unit (along_unit b s i) (along_zero a s i x) (unitCS (x:=x) (b.1 i) g),length_ok b]
  exact unitVec_norm (b.1 i) (rotated_unit b s g d _)

lemma pivot_value (b : feasible a (evenH m x)) (s : Fin m → Bool)
    (i : Fin m) (y : ℝ) :
    rod a s i x y i = unitVec y (bearing (rotateTurn a s i x y) i.val) := by
  have h : bearing (rotateTurn a s i x y) i.val = bearing (turn a (evenH m x) s) i.val := by
    apply bearing_agree
    intro k e
    exact if_neg (show k ≠ i from (show k < i from e).ne)
  rw [rod,if_pos le_rfl,h]
  exact tilt_goal (b.1 i) (bearing_unit b s _)

lemma rod_pair (b : feasible a (evenH m x)) (s : Fin m → Bool)
    (g : 0 < 1-y^2) (d : 0 ≤ disk (dotAt a i) y x) (k j : Fin m) (e : j.val = k.val+1) :
    ⟪rod a s i x y k,rod a s i x y j⟫ = dotAt a k := by
  have kj : k < j := by omega
  by_cases u : j ≤ i
  · rw [rod,rod,if_pos u,if_pos (kj.le.trans u),rotor_dot b s i g,dot_ok b s k j e]
  have t : rod a s i x y j = unitVec x
      (bearing (rotateTurn a s i x y) k.val * rotateTurn a s i x y k) := by
    rw [rod,if_neg u,e,bearing_next]
  rw [t]
  have z := rotated_unit b s g d k.val
  by_cases v : k = i
  · subst k
    rw [pivot_value b,dot_mul _ _ _ _ z,rotateTurn,if_pos rfl,twist_re (y:=x) g (b.1 i)]
  have w : ¬k ≤ i := by omega
  rw [rod,if_neg w,dot_mul _ _ _ _ z,rotateTurn,if_neg v,turn_next s e]
  exact twist_re (b.1 k) (b.1 j) _ _

lemma swing_ok (ml : ∀ k, 0 < l k) (p : proper m a)
    (b : feasible a (evenH m x)) (s : Fin m → Bool)
    (g : 0 < 1-y^2) (d : 0 ≤ disk (dotAt a i) y x) : correct l a (swing l a s i x y) := by
  constructor
  · intro k
    rw [dist_comm,dist_eq_norm,swing_step,norm_smul,rod_unit b s g d,Real.norm_eq_abs,
      abs_of_pos (ml k),mul_one]
  intro k j e
  change InnerProductGeometry.angle (swing l a s i x y k.castSucc - swing l a s i x y k.succ)
    (swing l a s i x y j.succ - swing l a s i x y k.succ) = _
  rw [← neg_sub,swing_step,linked e,swing_step,← smul_neg,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (ml k),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (ml j)]
  obtain ⟨lo,hi⟩ := p k.val (e ▸ j.isLt)
  apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
    ⟨lo.le,hi⟩
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (-rod a s i x y k) (rod a s i x y j)
  rw [norm_neg,rod_unit b s g d,rod_unit b s g d,mul_one,mul_one,inner_neg_left,
    rod_pair b s g d k j e,dotAt,neg_neg] at h
  exact h

end
end ChainLift

/- Split -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s : Fin m → Bool}
    {i : Fin m} {x y : ℝ} {v : Fin (m+1) → E3}

lemma swing_left {k : Fin (m+1)} (e : k.val ≤ i.val+1) :
    swing l a s i x y k = rotor a s i x y (draw l a (evenH m x) s k) := by
  unfold swing draw integral total
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < k.val
  · simp only [if_pos h,rod,if_pos (show j ≤ i by omega),map_smul]
  rw [if_neg h,if_neg h,map_zero]

lemma swing_strict (ml : ∀ k, 0 < l k) (s : Fin m → Bool) (a : ℕ → ℝ)
    (lo : 0 < x) {k j : Fin (m+1)} (e : k.val < j.val) :
    draw l a (evenH m x) s k 2 < draw l a (evenH m x) s j 2 := by
  rw [draw_height,draw_height]
  exact total_strict (f:=fun n => l n*evenH m x n) (fun n => mul_pos (ml n) lo) e

lemma swing_below (ml : ∀ k, 0 < l k) (b : feasible a (evenH m x))
    (t : backed l a s i x) (lo : 0 < x) (up : x ≤ y) (g : 0 < 1-y^2)
    {k : Fin (m+1)} (e : k.val ≤ i.val) :
    swing l a s i x y k 2 < swing l a s i x y i.succ 2 := by
  apply sub_pos.mp
  rw [swing_left (show i.succ.val ≤ i.val+1 from le_rfl),swing_left (by omega : k.val ≤ i.val+1)]
  change 0 < (rotor a s i x y (draw l a (evenH m x) s i.succ) -
    rotor a s i x y (draw l a (evenH m x) s k)) 2
  rw [← map_sub,rotor,tilt_height (along_zero _ _ _ _),PiLp.sub_apply]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (co_pos lo up (b.1 i) g) (sub_pos.mpr (swing_strict ml s a lo
      (k:=k) (j:=i.succ) (by simp;omega))))
    (mul_nonneg (si_nonneg lo up) (t k e).le)

lemma after_pivot (ml : ∀ k, 0 < l k) (s : Fin m → Bool) (a : ℕ → ℝ)
    (lo : 0 < x) (y : ℝ) {k j : Fin (m+1)} (e : i.val < k.val) (d : k.val < j.val) :
    swing l a s i x y k 2 < swing l a s i x y j 2 := by
  have f : ∀ n : Fin m, i < n →
      swing l a s i x y n.castSucc 2 < swing l a s i x y n.succ 2 := by
    intro n h
    apply sub_pos.mp
    change 0 < (swing l a s i x y n.succ - swing l a s i x y n.castSucc) 2
    rw [swing_step,rod,if_neg h.not_ge,PiLp.smul_apply,smul_eq_mul]
    exact mul_pos (ml n) lo
  have p (r : ℕ) : ∀ w : Fin (m+1), k.val < w.val → w.val = r →
      swing l a s i x y k 2 < swing l a s i x y w 2 := by
    induction r with
    | zero => intros;omega
    | succ r ih =>
      intro w h hw
      let u : Fin m := ⟨r,by omega⟩
      have q : w = u.succ := Fin.ext hw
      rw [q]
      have z := f u (by change i.val < r;omega)
      rcases (show k.val ≤ r by omega).eq_or_lt with b|b
      · rw [show k = u.castSucc from Fin.ext b]
        exact z
      exact (ih u.castSucc b rfl).trans z
  exact p j.val j d rfl

lemma project_max {b v w X : E3} (s' : X ∈ segment ℝ v w) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, ⟪X,b⟫ = ⟪v,b⟫ + p*(⟪w,b⟫-⟪v,b⟫) := by
  obtain ⟨p,hp,h⟩ := on_line s'
  exact ⟨p,hp,by rw [← h,inner_add_left,real_inner_smul_left,inner_sub_left]⟩

lemma proj_edge {b : E3} {k : Fin m}
    (u : ⟪v k.castSucc,b⟫ < ⟪v k.succ,b⟫) {X : E3} (s' : X ∈ edge v k) :
    ⟪v k.castSucc,b⟫ ≤ ⟪X,b⟫ ∧ ⟪X,b⟫ ≤ ⟪v k.succ,b⟫ := by
  obtain ⟨p,hp,h⟩ := project_max (b:=b) s'
  have h' := (sub_pos.mpr u).le
  constructor
  · linarith only [h,mul_nonneg hp.1 h']
  linarith only [h,mul_le_of_le_one_left h' hp.2]

end
end ChainLift

/- Separate -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s : Fin m → Bool}
    {i : Fin m} {x y : ℝ}

lemma swing_proj (ml : ∀ k, 0 < l k) (b : feasible a (evenH m x))
    (s : Fin m → Bool) (lo : 0 < x) (g : 0 < 1-y^2)
    {u v : Fin (m+1)} (e : u.val < v.val) (q : v.val ≤ i.val+1) :
    ⟪swing l a s i x y u,rotor a s i x y axisZ⟫ <
    ⟪swing l a s i x y v,rotor a s i x y axisZ⟫ := by
  rw [swing_left (e.le.trans q),swing_left q,rotor_dot b s i g,rotor_dot b s i g,zDot,zDot]
  exact swing_strict ml s a lo e

lemma swing_order (ml : ∀ k, 0 < l k) (b : feasible a (evenH m x))
    (t : backed l a s i x) (lo : 0 < x) (up : x ≤ y) (g : 0 < 1-y^2)
    {u v : Fin (m+1)} (e : u.val < v.val) (q : i.val < v.val) :
    swing l a s i x y u 2 < swing l a s i x y v 2 := by
  by_cases h : i.val < u.val
  · exact after_pivot ml s a lo y h e
  have k := swing_below ml b t lo up g (le_of_not_gt h)
  rcases (show i.succ.val ≤ v.val by simp;omega).eq_or_lt with r|r
  · rw [← show i.succ = v from Fin.ext r]
    exact k
  exact k.trans (after_pivot ml s a lo y (by simp) r)

lemma swing_disjoint (ml : ∀ k, 0 < l k) (b : feasible a (evenH m x))
    (t : backed l a s i x) (lo : 0 < x) (up : x ≤ y) (g : 0 < 1-y^2)
    (k j : Fin m) (d : k.val+1 < j.val) :
    Disjoint (edge (swing l a s i x y) k) (edge (swing l a s i x y) j) := by
  by_cases r : j ≤ i
  · have z {u v : Fin (m+1)} := swing_proj (i:=i) ml b s lo g (u:=u) (v:=v)
    have u := z (u:=k.castSucc) (v:=k.succ) (by simp) (by simp;omega)
    have v := z (u:=j.castSucc) (v:=j.succ) (by simp) (by simp;omega)
    have q := z (u:=k.succ) (v:=j.castSucc) d (by simp;omega)
    apply Set.disjoint_left.mpr
    intro p h e
    exact (not_lt_of_ge ((proj_edge v e).1.trans (proj_edge u h).2)) q
  apply overlook <;> apply swing_order ml b t lo up g <;> simp <;> omega

lemma swing_valid (ml : ∀ k, 0 < l k) (p : proper m a) (b : feasible a (evenH m x))
    (t : backed l a s i x) (lo : 0 < x) (up : x ≤ y) (g : 0 < 1-y^2)
    (d : 0 ≤ disk (dotAt a i) y x) : swing l a s i x y ∈ configurations l a := by
  have h := swing_ok ml p b s g d
  refine ⟨h.1,h.2,?_,swing_disjoint ml b t lo up g⟩
  intro k j e
  have r := (p k.val (e ▸ j.isLt)).1
  rw [← h.2 k j e] at r
  unfold edge
  rw [← linked e]
  exact meet_once r

end
end ChainLift

/- Spin -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {Y : ℝ → ℝ}

lemma continuous_rot (s : Fin m → Bool) (a : ℕ → ℝ) (i : Fin m)
    (u : 0 < 1-x^2) (t : ContinuousOn Y unitInterval)
    (g : ∀ z ∈ unitInterval, 0 < 1-Y z^2) (n : ℕ) :
    ContinuousOn (fun z => bearing (rotateTurn a s i x (Y z)) n) unitInterval := by
  unfold bearing
  apply continuousOn_finsetProd
  intro k _
  by_cases h : k.val < n
  · by_cases e : k = i
    · simp only [if_pos h,rotateTurn,if_pos e]
      exact continuous_twist _ _ t continuousOn_const g (fun _ _ => u)
    simp only [if_pos h,rotateTurn,if_neg e]
    exact continuousOn_const
  simp only [if_neg h]
  exact continuousOn_const

lemma continuous_swing (s : Fin m → Bool) (a : ℕ → ℝ) (i : Fin m)
    (u : 0 < 1-x^2) (t : ContinuousOn Y unitInterval)
    (g : ∀ z ∈ unitInterval, 0 < 1-Y z^2) :
    ContinuousOn (fun z => swing l a s i x (Y z)) unitInterval := by
  apply continuousOn_pi.mpr
  intro k
  unfold swing integral total
  apply continuousOn_finsetSum
  intro f _
  by_cases e : f.val < k.val
  · simp only [if_pos e]
    have b : ContinuousOn (fun z => rod a s i x (Y z) f) unitInterval := by
      by_cases v : f ≤ i
      · simp only [rod,if_pos v,rotor]
        exact (continuous_tilt _ _ _).comp_continuousOn t
      simp only [rod,if_neg v]
      exact continuous_vec continuousOn_const (continuous_rot s a i u t g f.val)
    exact (show ContinuousOn (fun _ : ℝ => l f) unitInterval from continuousOn_const).smul b
  simp only [if_neg e]
  exact continuousOn_const

lemma swing_path (ml : ∀ k, 0 < l k) (p : proper m a) (b : feasible a (evenH m x))
    (e : j.val = i.val+1) (t : backed l a s i x) (lo : 0 < x) (up : x ≤ y)
    (hi : y < 1) (eq : disk (dotAt a i) y x = 0) :
    JoinedIn (configurations l a) (draw l a (evenH m x) s) (swing l a s i x y) := by
  let F (u : ℝ) := mix u x y
  have c : ContinuousOn F unitInterval := by unfold F mix;fun_prop
  have h (u : ℝ) (hu : u ∈ unitInterval) : x ≤ F u ∧ F u ≤ y := by
    unfold F mix
    constructor
    · linarith only [mul_nonneg hu.1 (sub_nonneg.mpr up)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr up)]
  have g (u : ℝ) (hu : u ∈ unitInterval) : 0 < 1-F u^2 := by
    have v := lo.trans_le (h u hu).1
    have q := (h u hu).2.trans_lt hi
    nlinarith only [mul_pos (sub_pos.mpr q) (add_pos zero_lt_one v)]
  have u : 0 < 1-x^2 := b.1 i
  refine JoinedIn.ofLine (continuous_swing (l:=l) s a i u c g) ?_ ?_ ?_
  · simpa [F,mix] using (swing_init (l:=l) e b s)
  · simp [F,mix]
  rintro _ ⟨z,hz,rfl⟩
  apply swing_valid ml p b t lo (h z hz).1 (g z hz)
  have r : 0 ≤ disk (dotAt a i) x x := b.2 i j e
  have w := mul_nonneg (sub_nonneg.mpr hz.2) r
  have v := mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg (x-y))
  have k := congrArg (fun a : ℝ => z*a) eq
  unfold disk at w k
  unfold disk F mix
  linarith only [w,v,k]

lemma flip_pivot (ml : ∀ k, 0 < l k) (p : proper m a) (b : feasible a (evenH m x))
    (e : j.val = i.val+1) (t : backed l a s i x) (t' : backed l a r i x)
    (d : ∀ k, k ≠ i → s k = r k) (lo : 0 < x) (off : dotAt a i ≠ x) :
    JoinedIn (configurations l a) (draw l a (evenH m x) s) (draw l a (evenH m x) r) := by
  obtain ⟨y,hy,g,h⟩ := disk_slope (x:=x) (b.1 i) (b.2 i j e) off
  have first := swing_path ml p b e t lo hy.1 g h
  rw [swing_end d h] at first
  exact first.trans (swing_path ml p b e t' lo hy.1 g h).symm

end
end ChainLift

/- Small -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Topology

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x : ℝ}

lemma even_feasible (p : proper m a) :
    ∃ u, 0 < u ∧ ∀ t ∈ unitInterval, feasible a (evenH m (t*u)) := by
  obtain ⟨u,⟨lo,hi⟩,h⟩ := small_lift p Finset.univ
  have ht : u^2 < u := by nlinarith only [mul_pos lo (sub_pos.mpr hi)]
  have v : feasible a (evenH m u) := by
    refine ⟨fun _ => sub_pos.mpr (ht.trans hi),?_⟩
    intro i j e
    have g := h i (Finset.mem_univ _) (e ▸ j.isLt)
    have r : 0 < 1+dotAt a i - 2*u^2 := by linarith
    have w := mul_nonneg (sub_nonneg.mpr (dot_le a i)) r.le
    unfold disk evenH
    linarith only [w]
  refine ⟨u,lo,?_⟩
  intro t e
  have q := (feasible_zero a).blend_ok v e
  have id : blend 0 (evenH m u) t = evenH m (t*u) := by ext; simp [blend,mix,evenH]
  rwa [id] at q

lemma any_small {u : ℝ} (b : ∀ t ∈ unitInterval, feasible a (evenH m (t*u)))
    (h : backed l a s i 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), backed l a s i (t*u) := by
  have c (k : Fin m) : ContinuousOn (fun t => evenH m (t*u) k) unitInterval := by
    unfold evenH; fun_prop
  have z := continuous_draw (l:=l) b c s
  have r : ContinuousOn (fun t => along a s i (t*u)) unitInterval :=
    continuous_vec continuousOn_const (continuous_bearing b c s i.val)
  unfold backed
  apply Filter.eventually_all.mpr
  intro k
  by_cases e : k.val ≤ i.val
  · have f := ((continuousOn_pi.mp z i.succ).sub (continuousOn_pi.mp z k)).inner (𝕜:=ℝ) r
    have v : unitInterval ∈ 𝓝[>] (0:ℝ) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Set.Ioc_subset_Icc_self
    have g := (f.continuousWithinAt (show (0:ℝ) ∈ unitInterval from ⟨le_rfl,zero_le_one⟩)).mono_of_mem_nhdsWithin v
    exact (g.tendsto.eventually (lt_mem_nhds (by simpa using h k e))).mono
      (fun _ q _ => q)
  exact Filter.Eventually.of_forall (fun _ r => (e r).elim)

lemma positive_lift (p : proper m a) (h : backed l a s i 0) :
    ∃ x, 0 < x ∧ feasible a (evenH m x) ∧ backed l a s i x ∧ dotAt a i ≠ x := by
  obtain ⟨u,hu,b⟩ := even_feasible p
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), dotAt a i ≠ t*u := by
    by_cases v : dotAt a i = 0
    · rw [v]
      exact (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).mono
        (fun t h => (mul_pos h.1 hu).ne)
    have z : IsOpen {t : ℝ | dotAt a i ≠ t*u} := isOpen_ne_fun continuous_const (by fun_prop)
    exact mem_nhdsWithin_of_mem_nhds
      (z.mem_nhds (show (0:ℝ) ∈ {t : ℝ | dotAt a i ≠ t*u} from by simp [v]))
  have gt : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,w,d⟩ := (gt.and ((any_small b h).and near)).exists
  exact ⟨t*u,mul_pos ht.1 hu,b t ⟨ht.1.le,ht.2⟩,w,d⟩

lemma backed_same (d : ∀ k, k < i → s k = r k) (b : backed l a s i x) : backed l a r i x := by
  have eq (u : Fin (m+1)) (p : u.val ≤ i.val+1) :
      draw l a (evenH m x) s u = draw l a (evenH m x) r u := by
    unfold draw integral total
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.val < u.val
    · simp only [if_pos h,direction,same_before d (show k ≤ i by omega)]
    simp only [if_neg h]
  have t : along a s i x = along a r i x := by
    rw [along,along,same_before d (le_refl i)]
  intro u p
  rw [← t,← eq i.succ le_rfl,← eq u (by omega)]
  exact b u p

end
end ChainLift

/- Criterion -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

def connects (l : Fin m → ℝ) (a : ℕ → ℝ) :=
  ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
    JoinedIn (configurations l a) v w

/-- At most one inaccessible turn suffices, since a global reversal of
all turn signs is allowed by a rigid motion in space. -/
theorem one_exception (ml : ∀ i, 0 < l i) (p : proper m a)
    (g : ∀ i j, i ≠ j → gate l a i ∨ gate l a j) : connects l a := by
  intro v w hv hw vf wf
  obtain ⟨s,x⟩ := encode ml hv vf
  obtain ⟨r,y⟩ := encode ml hw wf
  refine x.trans (JoinedIn.trans ?_ y.symm)
  by_cases b : ∀ i, s i ≠ r i → gate l a i
  · exact join_codes ml p x.target_mem y.target_mem b
  push Not at b
  obtain ⟨i,d,h⟩ := b
  have k := mirror_move y.target_mem
  refine (join_codes ml p x.target_mem k.target_mem ?_).trans k.symm
  intro j e
  by_cases t : i = j
  · subst j
    unfold mirror at e
    cases u : s i <;> cases z : r i <;> simp [u,z] at d e
  exact (g i j t).resolve_left h

theorem gates_suffice (ml : ∀ i, 0 < l i) (p : proper m a) (g : ∀ i, gate l a i) :
    connects l a := one_exception ml p (fun i _ _ => Or.inl (g i))

lemma gate_last (ml : ∀ i, 0 < l i) (p : proper m a) {i : Fin m} (e : ¬i.val+1 < m) :
    gate l a i := by
  obtain ⟨f,h⟩ := get_safe ml p
  exact ⟨f,h,fun j hj => (e (hj ▸ j.isLt)).elim⟩

lemma gate_here {i j : Fin m} (e : j.val = i.val+1) {h : Fin m → ℝ} (u : safe l a h)
    (k : disk (dotAt a i) (h i) (h j) = 0) : gate l a i :=
  ⟨h,u,fun z q => by rw [show z = j from Fin.ext (q.trans e.symm)]; exact k⟩

lemma gate_straight (ml : ∀ i, 0 < l i) (p : proper m a) {i : Fin m}
    (t : dotAt a i = 1) : gate l a i := by
  obtain ⟨f,h⟩ := get_safe ml p
  refine ⟨f,h,?_⟩
  intro j e
  have b := h.1.2 i j e
  rw [t,disk] at b ⊢
  linarith only [b,sq_nonneg (f i-f j)]

/-- To reach the sign change at i, it suffices to violate just that
disk inequality, keeping the clearance and all other local tests. -/
lemma gate_witness (ml : ∀ i, 0 < l i) (p : proper m a) {i j : Fin m} (e : j.val = i.val+1)
    {f : Fin m → ℝ} (hf : free l f) (small : ∀ x, 0 < 1-f x^2)
    (other : ∀ x y : Fin m, x ≠ i → y.val = x.val+1 → 0 ≤ disk (dotAt a x) (f x) (f y))
    (bad : disk (dotAt a i) (f i) (f j) ≤ 0) : gate l a i := by
  by_cases b : dotAt a i = 1
  · exact gate_straight ml p b
  have q := dot_gt p i (e ▸ j.isLt)
  have z := mul_pos (sub_pos.mpr ((dot_le a i).lt_of_ne b)) (by linarith : 0 < 1+dotAt a i)
  let D := fun t => disk (dotAt a i) (blend 0 f t i) (blend 0 f t j)
  have init : 0 < D 0 := by
    simp only [D,blend_zero,Pi.zero_apply,disk]
    linarith only [z]
  have final : D 1 ≤ 0 := by simpa [D] using bad
  have cont : ContinuousOn D (Set.Icc 0 1) := by
    unfold D disk blend mix
    fun_prop
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' zero_le_one cont (show (0:ℝ) ∈ Set.Icc (D 1) (D 0)
    from ⟨final,init.le⟩)
  have ht' : 0 < t := ht.1.lt_of_ne fun r => init.ne (by subst t; exact eq.symm)
  refine gate_here e (h:=blend 0 f t) ⟨⟨?_,?_⟩,free.blend_ok (Or.inr rfl) hf ⟨ht',ht.2⟩⟩ eq
  · intro x
    simp only [blend,mix,Pi.zero_apply,mul_zero,zero_add]
    rw [mul_pow]
    have h1 : t^2 ≤ 1 := by nlinarith only [ht.2,ht.1]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (f x)),small x]
  intro x y hy
  by_cases k : x = i
  · subst x
    rw [show y = j from Fin.ext (hy.trans e.symm)]
    exact eq.ge
  have r := other x y k hy
  have z1 := range_dot a x
  have h1 : t^2 ≤ 1 := by nlinarith only [ht.2,ht.1]
  have v := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) z1) (mul_nonneg (sq_nonneg t) r)
  simp only [blend,mix,Pi.zero_apply,mul_zero,zero_add,disk]
  unfold disk at v
  linarith only [v]

end
end ChainLift

/- Arrange -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l g : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x : ℝ}

def switches (l : Fin m → ℝ) (a : ℕ → ℝ) (i : Fin m) : Prop :=
  ∀ {g : Fin m → ℝ} {s r : Fin m → Bool}, safe l a g → (∀ k, k ≠ i → s k = r k) →
    JoinedIn (configurations l a) (draw l a g s) (draw l a g r)

lemma switch_gate (ml : ∀ k, 0 < l k) (p : proper m a)
    (q : gate l a i) : switches l a i :=
  fun u d => join_one ml p u q d

lemma switch_many (ml : ∀ j, 0 < l j) (p : proper m a) (u : safe l a g)
    (S : Finset (Fin m)) (c : ∀ j, s j ≠ r j → j ∈ S ∧ switches l a j) :
    JoinedIn (configurations l a) (draw l a g s) (draw l a g r) := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have eq : s = r := funext fun i => by
      by_contra n
      exact Finset.notMem_empty i (c i n).1
    rw [eq]
    exact JoinedIn.refl (draw_valid ml p u r)
  | @insert k S _ ih =>
    by_cases e : s k = r k
    · apply ih
      intro i t
      rcases Finset.mem_insert.mp (c i t).1 with rfl|v
      · exact (t e).elim
      exact ⟨v,(c i t).2⟩
    let s' := Function.update s k (r k)
    have q : ∀ j, j ≠ k → s j = s' j := fun j h => (Function.update_of_ne h _ _).symm
    apply ((c k e).2 u q).trans
    apply ih
    intro i t
    have ne : i ≠ k := by
      rintro rfl
      exact t (Function.update_self _ _ _)
    rw [← q i ne] at t
    exact ⟨(Finset.mem_insert.mp (c i t).1).resolve_left ne,(c i t).2⟩

lemma switches_away (ml : ∀ k, 0 < l k) (p : proper m a) (u : safe l a g)
    (c : ∀ k, s k ≠ r k → switches l a k) :
    JoinedIn (configurations l a) (draw l a g s) (draw l a g r) :=
  switch_many ml p u Finset.univ (fun k h => ⟨Finset.mem_univ _,c k h⟩)

lemma swing_given (ml : ∀ k, 0 < l k) (p : proper m a) (u : safe l a g)
    (b : backed l a s i 0) (e : j.val = i.val+1) (d : ∀ k, k ≠ i → s k = r k) :
    JoinedIn (configurations l a) (draw l a g s) (draw l a g r) := by
  obtain ⟨t,lo,f,k,z⟩ := positive_lift p b
  have v : safe l a (evenH m t) := ⟨f,free_positive ml (fun _ => lo)⟩
  have k' := backed_same (r:=r) (fun j h => d j h.ne) k
  have go := flip_pivot ml p f e k k' d lo z
  have one := walk ml p u.1 (Or.inl u.2) v s (draw_valid ml p u s)
  have two := walk ml p u.1 (Or.inl u.2) v r (draw_valid ml p u r)
  exact one.trans (go.trans two.symm)

/-- Prior changes can be used temporarily, and undone after the tilt. -/
lemma prepare (ml : ∀ k, 0 < l k) (p : proper m a)
    (e : j.val = i.val+1)
    (b : ∀ s : Fin m → Bool, ∃ t, backed l a t i 0 ∧ ∀ k, s k ≠ t k → switches l a k) :
    switches l a i := by
  intro g s r u d
  obtain ⟨t,h,c⟩ := b s
  let t' := Function.update t i (r i)
  have q : ∀ k, k ≠ i → t k = t' k := fun k w => (Function.update_of_ne w _ _).symm
  have c' : ∀ k, r k ≠ t' k → switches l a k := by
    intro k ne
    by_cases w : k = i
    · subst k
      exact (ne (by simp [t'])).elim
    rw [← d k w,← q k w] at ne
    exact c k ne
  exact (switches_away ml p u c).trans
    ((swing_given ml p u h e q).trans (switches_away ml p u c').symm)

lemma prepare_left (ml : ∀ k, 0 < l k) (p : proper m a)
    (b : ∃ s, backed l a s i 0) (prev : ∀ k, k < i → switches l a k) : switches l a i := by
  by_cases q : i.val+1 < m
  · obtain ⟨t,h⟩ := b
    apply prepare ml p (j:=⟨i.val+1,q⟩) rfl
    intro s
    refine ⟨fun k => if k < i then t k else s k,
      backed_same (fun k u => (if_pos u).symm) h,?_⟩
    intro k ne
    exact prev k (by by_contra v; exact ne (if_neg v).symm)
  exact switch_gate ml p (gate_last ml p q)

theorem switch_suffices (ml : ∀ k, 0 < l k) (p : proper m a)
    (q : ∀ i, switches l a i) : connects l a := by
  intro v w hv hw vf wf
  obtain ⟨s,first⟩ := encode ml hv vf
  obtain ⟨r,second⟩ := encode ml hw wf
  obtain ⟨g,u⟩ := get_safe ml p
  have start := walk ml p (feasible_zero a) (Or.inr rfl) u s first.target_mem
  have finish := walk ml p (feasible_zero a) (Or.inr rfl) u r second.target_mem
  exact (first.trans start).trans ((switches_away ml p u (s:=s) (r:=r)
    (fun k _ => q k)).trans (second.trans finish).symm)

theorem support_suffices (ml : ∀ k, 0 < l k) (p : proper m a)
    (b : ∀ i : Fin m, i.val+1 < m → ∃ s, backed l a s i 0) : connects l a := by
  apply switch_suffices ml p
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases e : i.val+1 < m
    · exact prepare_left ml p (b i e) ih
    exact switch_gate ml p (gate_last ml p e)

end
end ChainLift

/- Greedy -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i k j : Fin m}

/-- Net in-plane change of heading from edge k through edge i. -/
def suffixTurn (a : ℕ → ℝ) (s : Fin m → Bool) (i k : Fin m) :=
  ∏ t : Fin m, if k ≤ t ∧ t < i then turn a 0 s t else 1

lemma bearing_tail (a : ℕ → ℝ) (s : Fin m → Bool) (h : k ≤ i) :
    bearing (turn a 0 s) i.val = bearing (turn a 0 s) k.val * suffixTurn a s i k := by
  unfold bearing suffixTurn
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  by_cases e : t < k
  · rw [if_pos (show t.val < i.val from e.trans_le h),if_pos (show t.val < k.val from e),
      if_neg (fun b => e.not_ge b.1),mul_one]
  simp only [if_neg (show ¬t.val < k.val from e),one_mul,le_of_not_gt e,true_and]
  rfl

lemma suffix_next (a : ℕ → ℝ) (s : Fin m → Bool)
    (e : j.val = k.val+1) (h : k < i) :
    suffixTurn a s i k = turn a 0 s k * suffixTurn a s i j := by
  have t := bearing_tail a s h.le
  have q := bearing_tail a s (show j ≤ i by omega)
  rw [q,e,bearing_next,mul_assoc] at t
  have u : bearing (turn a 0 s) k.val ≠ 0 := by
    intro z
    have b := bearing_unit (feasible_zero a) s k.val
    rw [z,map_zero] at b
    exact zero_ne_one b
  exact (mul_left_cancel₀ u t).symm

lemma suffix_same (h : ∀ n, k ≤ n → s n = r n) (a : ℕ → ℝ) (i : Fin m) :
    suffixTurn a s i k = suffixTurn a r i k := by
  unfold suffixTurn
  apply Finset.prod_congr rfl
  intro n _
  split
  · rename_i e
    simp only [turn,h n e.1]
  rfl

lemma pick_turn (c : ℝ) (z : ℂ) :
    ∃ b, c*z.re ≤ (twist c 0 0 b * z).re := by
  have h : (twist c 0 0 true * z).re + (twist c 0 0 false * z).re = 2*(c*z.re) := by
    simp [twist_zero,Complex.mul_re,sided]
    ring
  by_cases t : c*z.re ≤ (twist c 0 0 true * z).re
  · exact ⟨true,t⟩
  exact ⟨false,by linarith⟩

lemma greedy_from (a : ℕ → ℝ) (i : Fin m) (n : ℕ) :
    ∃ s : Fin m → Bool, ∀ k j : Fin m, i.val ≤ k.val+n → k < i → j.val = k.val+1 →
      dotAt a k * (suffixTurn a s i j).re ≤ (suffixTurn a s i k).re := by
  induction n with
  | zero => exact ⟨fun _ => false,fun k j _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨s,t⟩ := ih
    by_cases g : n < i.val
    · let u : Fin m := ⟨i.val-(n+1),by omega⟩
      have hu : u.val = i.val-(n+1) := rfl
      let v : Fin m := ⟨u.val+1,by omega⟩
      have uv : v.val = u.val+1 := rfl
      obtain ⟨b,hb⟩ := pick_turn (dotAt a u) (suffixTurn a s i v)
      let s' := Function.update s u b
      have q (k : Fin m) (e : u < k) : suffixTurn a s' i k = suffixTurn a s i k :=
        suffix_same (fun x hx => Function.update_of_ne (e.trans_le hx).ne' _ _) _ _
      refine ⟨s',?_⟩
      intro k j e lo hj
      have ku : u ≤ k := by omega
      rcases ku.eq_or_lt with z|z
      · subst k
        have eq : j = v := Fin.ext (hj.trans uv.symm)
        subst j
        rw [suffix_next a s' uv lo,turn_next s' uv,q v (by omega)]
        have ht : s' u = b := by simp [s']
        rw [ht]
        exact hb
      rw [q j (by omega),q k z]
      exact t k j (by omega) lo hj
    exact ⟨s,fun k j _ lo h => t k j (by omega) lo h⟩

lemma greedy (a : ℕ → ℝ) (i : Fin m) :
    ∃ s : Fin m → Bool, ∀ k j : Fin m, k < i → j.val = k.val+1 →
      dotAt a k * (suffixTurn a s i j).re ≤ (suffixTurn a s i k).re := by
  obtain ⟨s,h⟩ := greedy_from a i i.val
  exact ⟨s,fun k j => h k j (by omega)⟩

lemma along_dot (a : ℕ → ℝ) (s : Fin m → Bool) (e : k ≤ i) :
    ⟪direction a 0 s k,along a s i 0⟫ = (suffixTurn a s i k).re := by
  change ⟪unitVec 0 (bearing (turn a 0 s) k.val),unitVec 0 (bearing (turn a 0 s) i.val)⟫ = _
  rw [bearing_tail a s e,dot_mul _ _ _ _ (bearing_unit (feasible_zero a) s _)]
  simp [horizontal]

end
end ChainLift

/- Acute -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s : Fin m → Bool}
    {i k j : Fin m}

def projection (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool)
    (i k : Fin m) :=
  ⟪draw l a 0 s i.succ - draw l a 0 s k.castSucc,along a s i 0⟫

lemma last_projection (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) :
    projection l a s i i = l i ∧ (suffixTurn a s i i).re = 1 := by
  have h : suffixTurn a s i i = 1 := by
    apply Finset.prod_eq_one
    intro k _
    exact if_neg (fun q => q.2.not_ge q.1)
  rw [projection,step_draw,real_inner_smul_left,along_dot a s (le_refl i),h,
    Complex.one_re,mul_one]
  exact ⟨rfl,rfl⟩

lemma project_more (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool)
    (h : k < i) (e : j.val = k.val+1) :
    projection l a s i k = projection l a s i j + l k * (suffixTurn a s i k).re := by
  unfold projection
  rw [← linked e,← along_dot a s h.le,← real_inner_smul_left,← step_draw,
    ← inner_add_left,sub_add_sub_cancel]

lemma add_back {x y u v c p : ℝ} (hu : 0 < u) (hc : c ≤ 0) (hv : 0 < v + u*c)
    (e : c*y ≤ x) (h : 0 < p) (b : v*y ≤ p) : 0 < p + u*x := by
  have t := mul_le_mul_of_nonneg_left e hu.le
  rcases le_or_gt y 0 with hy|hy
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hu.le ((mul_nonneg_of_nonpos_of_nonpos hc hy).trans e))
  linarith only [b,t,mul_pos hv hy]

/-- Enough length to compensate a backward step along the final direction.
A small decrease in length is allowed. -/
def forwardAt (l : Fin m → ℝ) (a : ℕ → ℝ) (k j : Fin m) :=
  dotAt a k ≤ 0 ∧ 0 < l j+l k*dotAt a k

lemma greedy_backs (ml : ∀ n, 0 < l n)
    (c : ∀ k j : Fin m, k < i → j.val = k.val+1 → forwardAt l a k j)
    (r : ∀ k j : Fin m, k < i → j.val = k.val+1 →
      dotAt a k * (suffixTurn a s i j).re ≤ (suffixTurn a s i k).re) :
    backed l a s i 0 := by
  have h (n : ℕ) : ∀ k : Fin m, k.val+n = i.val →
      0 < projection l a s i k ∧ l k*(suffixTurn a s i k).re ≤ projection l a s i k := by
    induction n with
    | zero =>
      intro k hk
      rw [show k = i from Fin.ext (by omega)]
      obtain ⟨u,v⟩ := last_projection l a s i
      rw [u,v,mul_one]
      exact ⟨ml i,le_rfl⟩
    | succ n ih =>
      intro k hk
      let j : Fin m := ⟨k.val+1,by omega⟩
      have e : j.val = k.val+1 := rfl
      have t : k < i := by omega
      obtain ⟨p,b⟩ := ih j (by omega)
      obtain ⟨w,y⟩ := c k j t e
      rw [project_more l a s t e]
      exact ⟨add_back (ml k) w y (r k j t e) p b,le_add_of_nonneg_left p.le⟩
  intro u e
  let k : Fin m := ⟨u.val,by omega⟩
  rw [show u = k.castSucc from Fin.ext rfl]
  exact (h (i.val-u.val) k (by change u.val+_ = _;omega)).1

theorem acute_support (ml : ∀ n, 0 < l n)
    (c : ∀ k j : Fin m, k < i → j.val = k.val+1 → forwardAt l a k j) :
    ∃ s, backed l a s i 0 := by
  obtain ⟨s,r⟩ := greedy a i
  exact ⟨s,greedy_backs ml c r⟩

theorem forward_chain (ml : ∀ n, 0 < l n) (p : proper m a)
    (c : ∀ k j : Fin m, j.val = k.val+1 → j.val+1 < m → forwardAt l a k j) :
    connects l a := by
  apply support_suffices ml p
  intro i h
  exact acute_support ml (fun k j t e => c k j e (by omega))

lemma acute_forward (ml : ∀ n, 0 < l n) (p : proper m a)
    (e : j.val = k.val+1) (b : a k.val ≤ Real.pi/2) (t : l k ≤ l j) :
    forwardAt l a k j := by
  have q : k.val+1 < m := e ▸ j.isLt
  have h := (p k.val q).1
  refine ⟨neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc ⟨by linarith,b⟩),?_⟩
  linarith only [t,mul_lt_mul_of_pos_left (dot_gt p k q) (ml k)]

/-- Arbitrary acute and right angles, including unequal sharp folds,
and lengths nondecreasing towards the last edge. -/
theorem acute_chain (ml : ∀ n, 0 < l n) (p : proper m a)
    (angles : ∀ n, n+1 < m → a n ≤ Real.pi/2) (lengths : Monotone l) :
    connects l a := by
  apply forward_chain ml p
  intro k j e _
  exact acute_forward ml p e (angles _ (e ▸ j.isLt)) (lengths (by omega))

theorem unit_acute (p : proper m a) (angles : ∀ n, n+1 < m → a n ≤ Real.pi/2) :
    connects (fun _ : Fin m => (1:ℝ)) a :=
  acute_chain (fun _ => zero_lt_one) p angles (fun _ _ _ => le_rfl)

end
end ChainLift

/- Normals -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Fold

def perp (u v : E3) : E3 := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

lemma real_dot (u v : E3) : ⟪u,v⟫ = (u.ofLp ⬝ᵥ v.ofLp) := by
  rw [dot_xyz,dotProduct,Fin.sum_univ_three]

lemma perp_inner (u v w y : E3) :
    ⟪perp u v,perp w y⟫ = ⟪u,w⟫ * ⟪v,y⟫ - ⟪u,y⟫ * ⟪v,w⟫ := by
  simp only [real_dot]
  exact cross_dot_cross _ _ _ _

lemma perp_perp (n u v : E3) :
    perp n (perp u v) = ⟪n,v⟫ • u - ⟪u,n⟫ • v := by
  rw [real_dot,real_dot]
  exact congrArg (WithLp.toLp 2) (cross_cross_eq_smul_sub_smul' n.ofLp u.ofLp v.ofLp)

variable {n u v : E3}

lemma perp_unit (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) : ‖perp u v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,perp_inner,h,zero_mul,sub_zero,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv,one_pow,mul_one]

lemma orthogonal_sum (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) :
    ⟪n,u⟫^2 + ⟪n,v⟫^2 + ⟪n,perp u v⟫^2 = 1 := by
  have q := perp_inner n (perp u v) n (perp u v)
  have p : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans h
  rw [perp_perp,inner_sub_left,inner_sub_right,inner_sub_right] at q
  simp only [real_inner_smul_left,real_inner_smul_right,h,p] at q
  simp only [real_inner_self_eq_norm_sq,perp_unit hu hv h,hu,hv,hn] at q
  rw [real_inner_comm n (perp u v),real_inner_comm n u] at q
  linarith only [q]

lemma pair_limit (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) :
    ⟪n,u⟫^2 + ⟪n,v⟫^2 ≤ 1 := by
  linarith only [orthogonal_sum hn hu hv h,sq_nonneg ⟪n,perp u v⟫]

lemma cos_limit (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = -(12/13))
    (a : 0 ≤ ⟪n,u⟫) (b : 0 ≤ ⟪n,v⟫) : ⟪n,u⟫^2 ≤ (5/13:ℝ)^2 := by
  have q : ‖u + (12/13:ℝ) • v‖ = 5/13 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5/13)).mp
    rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u v,h,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv]
    norm_num
  have e := real_inner_le_norm n (u + (12/13:ℝ) • v)
  rw [hn,q,inner_add_right,real_inner_smul_right] at e
  exact pow_le_pow_left₀ a (by linarith only [e,b]) 2

end Fold

end
end ChainLift

/- Barrier -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

namespace Fold

def sizes : Fin 6 → ℝ := fun _ => 1

def ratio (k : ℕ) : ℝ := if k = 1 ∨ k = 3 then 0 else 12/13

def opening (k : ℕ) := Real.arccos (ratio k)

lemma limit_ratio (i : ℕ) : 0 ≤ ratio i ∧ ratio i < 1 := by
  unfold ratio
  split <;> constructor <;> norm_num

lemma opening_ok (i : ℕ) : 0 < opening i ∧ opening i ≤ Real.pi/2 :=
  ⟨Real.arccos_pos.mpr (limit_ratio i).2,Real.arccos_le_pi_div_two.mpr (limit_ratio i).1⟩

lemma good_angles : proper 6 opening := fun i _ =>
  ⟨(opening_ok i).1,(opening_ok i).2.trans (half_le_self Real.pi_pos.le)⟩

lemma opening_cos (i : ℕ) : Real.cos (opening i) = ratio i :=
  Real.cos_arccos ((by norm_num : -(1:ℝ) ≤ 0).trans (limit_ratio i).1) (limit_ratio i).2.le

variable {v w : Fin 7 → E3}

lemma lengths (h : v ∈ configurations sizes opening) (k : Fin 6) : ‖side v k‖ = 1 := by
  have g := h.1 k
  rw [dist_comm,dist_eq_norm] at g
  exact g

lemma angle_pair (h : v ∈ configurations sizes opening)
    (i j : Fin 6) (e : j.val = i.val+1) :
    ⟪side v i,side v j⟫ = -ratio i.val := by
  have q := dir_angle (l:=sizes) (fun _ => zero_lt_one) h i j e
  simp only [lineDir,sizes,inv_one,one_smul] at q
  have r := InnerProductGeometry.cos_angle_mul_norm_mul_norm (-side v i) (side v j)
  rw [q,opening_cos,norm_neg,lengths h,lengths h,mul_one,mul_one,inner_neg_left] at r
  exact (neg_eq_iff_eq_neg.mp r.symm)

def weak (v : Fin 7 → E3) : Prop :=
  ∃ n : E3, ‖n‖ = 1 ∧ ∀ k : Fin 6, 0 ≤ ⟪n,side v k⟫

def contrast (v : Fin 7 → E3) :=
  ⟪perp (side v 1) (side v 2),perp (side v 3) (side v 4)⟫

lemma contrast_cont : Continuous contrast := by
  have h (i : Fin 6) : Continuous (fun v : Fin 7 → E3 => side v i) := by
    unfold side; fun_prop
  have e : contrast = fun v =>
      ⟪side v 1,side v 3⟫ * ⟪side v 2,side v 4⟫ -
      ⟪side v 1,side v 4⟫ * ⟪side v 2,side v 3⟫ :=
    funext (fun _ => perp_inner _ _ _ _)
  rw [e]
  exact ((h 1).inner (𝕜:=ℝ) (h 3) |>.mul ((h 2).inner (𝕜:=ℝ) (h 4))).sub
    (((h 1).inner (𝕜:=ℝ) (h 4)).mul ((h 2).inner (𝕜:=ℝ) (h 3)))

lemma contrast_ne (h : v ∈ configurations sizes opening) (t : weak v) : contrast v ≠ 0 := by
  obtain ⟨n,hn,b⟩ := t
  have p (i j : Fin 6) (e : j.val = i.val+1) (r : ratio i.val = 12/13) :
      ⟪n,side v i⟫^2 ≤ (5/13:ℝ)^2 ∧ ⟪n,side v j⟫^2 ≤ (5/13:ℝ)^2 := by
    have q := angle_pair h i j e
    rw [r] at q
    exact ⟨cos_limit hn (lengths h i) (lengths h j) q (b i) (b j),
      cos_limit hn (lengths h j) (lengths h i) ((real_inner_comm _ _).trans q) (b j) (b i)⟩
  have h1 := (p 0 1 rfl (by norm_num [ratio])).2
  obtain ⟨h2,h3⟩ := p 2 3 rfl (by norm_num [ratio])
  have h4 := (p 4 5 rfl (by norm_num [ratio])).1
  have e : ⟪side v 1,side v 2⟫ = 0 := by rw [angle_pair h 1 2 rfl];norm_num [ratio]
  have g : ⟪side v 3,side v 4⟫ = 0 := by rw [angle_pair h 3 4 rfl];norm_num [ratio]
  have z := orthogonal_sum hn (lengths h 1) (lengths h 2) e
  have w := orthogonal_sum hn (lengths h 3) (lengths h 4) g
  intro x
  have k := pair_limit hn (perp_unit (lengths h 1) (lengths h 2) e)
    (perp_unit (lengths h 3) (lengths h 4) g) x
  linarith only [k,z,w,h1,h2,h3,h4]

theorem forced_turn (a : contrast v = 1) (b : contrast w = -1)
    (γ : Path v w) (s : ∀ t, γ t ∈ configurations sizes opening) :
    ∃ t, ¬weak (γ t) := by
  have c : Continuous (fun t => contrast (γ t)) := contrast_cont.comp γ.continuous
  have d : (0:ℝ) ∈ Set.Icc (contrast (γ 1)) (contrast (γ 0)) := by
    rw [γ.target,γ.source,b,a]
    constructor <;> norm_num
  obtain ⟨t,_,e⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ (1:unitInterval)) (Set.mem_univ (0:unitInterval)) c.continuousOn d
  exact ⟨t,fun q => contrast_ne (s t) q e⟩

end Fold

end
end ChainLift

/- Coordinates -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section

namespace Fold

lemma drawn_flat {m : ℕ} {v : Fin m → E3} (h : ∀ i, v i 2 = 0) : IsFlat v := by
  let e : Fin 2 → E3 := ![!₂[1,0,0],!₂[0,1,0]]
  let S := Submodule.span ℝ (Set.range e)
  have a (i : Fin m) : v i ∈ S := by
    have u : v i = v i 0 • e 0 + v i 1 • e 1 := by
      apply PiLp.ext
      intro j
      fin_cases j
      · change v i 0 = v i 0 * 1 + v i 1 * 0
        ring
      · change v i 1 = v i 0 * 0 + v i 1 * 1
        ring
      · change v i 2 = v i 0 * 0 + v i 1 * 0
        rw [h]; ring
    rw [u]
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))
      (S.smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))
  have b : vectorSpan ℝ (Set.range v) ≤ S := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,⟨i,rfl⟩,y,⟨j,rfl⟩,rfl⟩
    exact S.sub_mem (a i) (a j)
  exact (Submodule.finrank_mono b).trans (by simpa [S,Set.finrank] using finrank_range_le_card (R:=ℝ) e)

def pt (x y : ℝ) : E3 := !₂[x/13,y/13,0]

def face (q : Bool) : Fin 7 → E3 :=
  fun i => if i.val = 0 then pt 0 0 else if i.val = 1 then pt 13 0 else
    if i.val = 2 then pt 1 5 else if i.val = 3 then pt (-4) (-7) else
    if i.val = 4 then pt (-4) 6 else if i.val = 5 then
      (if q then pt 9 6 else pt (-17) 6) else (if q then pt (-3) 11 else pt (-5) 1)

@[simp] lemma pt_x (x y : ℝ) : pt x y 0 = x/13 := rfl
@[simp] lemma pt_y (x y : ℝ) : pt x y 1 = y/13 := rfl
@[simp] lemma pt_z (x y : ℝ) : pt x y 2 = 0 := rfl

lemma in_plane (q : Bool) : IsFlat (face q) := by
  apply drawn_flat
  intro i
  fin_cases i <;> cases q <;> rfl

lemma face_size (q : Bool) (k : Fin 6) : ‖side (face q) k‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,dot_xyz]
  fin_cases k <;> cases q <;> norm_num [side,face,PiLp.sub_apply]

lemma face_dot (q : Bool) (k j : Fin 6) (e : j.val = k.val+1) :
    ⟪side (face q) k,side (face q) j⟫ = -ratio k.val := by
  rw [dot_xyz]
  fin_cases k <;> fin_cases j <;> try norm_num at e
  all_goals cases q <;> norm_num [side,face,PiLp.sub_apply,ratio]

lemma opposite (q : Bool) : contrast (face q) = if q then -1 else 1 := by
  rw [contrast,perp_inner,dot_xyz,dot_xyz,dot_xyz,dot_xyz]
  cases q <;> norm_num [side,face,PiLp.sub_apply]

lemma face_angle (q : Bool) (k j : Fin 6) (e : j.val = k.val+1) :
    EuclideanGeometry.angle (face q k.castSucc) (face q k.succ) (face q j.succ) =
      opening k.val := by
  have v : InnerProductGeometry.angle (-side (face q) k) (side (face q) j) = opening k.val := by
    apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
      ⟨(opening_ok _).1.le,Real.arccos_le_pi _⟩
    have r := InnerProductGeometry.cos_angle_mul_norm_mul_norm (-side (face q) k) (side (face q) j)
    rw [norm_neg,face_size,face_size,mul_one,mul_one,inner_neg_left,face_dot q k j e,neg_neg] at r
    rw [r,opening_cos]
  unfold side at v
  rw [neg_sub,← linked e] at v
  exact v
end Fold

end
end ChainLift

/- Escape -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

namespace Fold

lemma test_separate {x y z w : E3}
    (h : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      x 0+p*(y 0-x 0) = z 0+q*(w 0-z 0) →
      x 1+p*(y 1-x 1) = z 1+q*(w 1-z 1) → False) :
    Disjoint (segment ℝ x y) (segment ℝ z w) := by
  apply Set.disjoint_left.mpr
  intro u t r
  obtain ⟨p,hp,e⟩ := on_line t
  obtain ⟨q,hq,g⟩ := on_line r
  exact h p q hp.1 hp.2 hq.1 hq.2 (congrArg (fun v : E3 => v 0) (e.trans g.symm))
    (congrArg (fun v : E3 => v 1) (e.trans g.symm))

lemma face_separate (b : Bool) (k j : Fin 6) (e : k.val+1 < j.val) :
    Disjoint (edge (face b) k) (edge (face b) j) := by
  fin_cases k <;> fin_cases j <;> norm_num at e
  all_goals
    apply test_separate
    intro p q hp hp' hq hq' x y
    cases b <;> norm_num [face] at x y <;> linarith

lemma face_valid (b : Bool) : face b ∈ configurations sizes opening := by
  refine ⟨?_,face_angle b,?_,face_separate b⟩
  · intro k
    rw [dist_comm,dist_eq_norm]
    exact face_size b k
  intro i j r
  have h := (opening_ok i.val).1
  rw [← face_angle b i j r] at h
  unfold edge
  rw [← linked r]
  exact meet_once h

lemma endpoints_joined : JoinedIn (configurations sizes opening) (face false) (face true) :=
  unit_acute good_angles (fun k _ => (opening_ok k).2) _ _
    (face_valid false) (face_valid true) (in_plane false) (in_plane true)

/-- The path must leave the set of weakly monotone chains, even with
arbitrary changes of the axis. -/
theorem escape :
    IsFlat (face false) ∧ IsFlat (face true) ∧
    JoinedIn (configurations sizes opening) (face false) (face true) ∧
    ∀ γ : Path (face false) (face true), (∀ t, γ t ∈ configurations sizes opening) →
      ∃ t, ¬weak (γ t) := by
  refine ⟨in_plane false,in_plane true,endpoints_joined,?_⟩
  exact forced_turn (opposite false) (opposite true)

end Fold

end
end ChainLift

/- Horizontal -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

def yaw (z : ℂ) : E3 →ₗ[ℝ] E3 where
  toFun x := !₂[z.re*x 0-z.im*x 1, z.im*x 0+z.re*x 1, x 2]
  map_add' x y := by
    ext k
    fin_cases k
    · change z.re*(x 0+y 0)-z.im*(x 1+y 1) = z.re*x 0-z.im*x 1+(z.re*y 0-z.im*y 1)
      ring
    · change z.im*(x 0+y 0)+z.re*(x 1+y 1) = z.im*x 0+z.re*x 1+(z.im*y 0+z.re*y 1)
      ring
    · rfl
  map_smul' c x := by
    ext k
    fin_cases k
    · change z.re*(c*x 0)-z.im*(c*x 1) = c*(z.re*x 0-z.im*x 1)
      ring
    · change z.im*(c*x 0)+z.re*(c*x 1) = c*(z.im*x 0+z.re*x 1)
      ring
    · rfl

lemma yaw_zero (x : E3) : yaw 1 x = x := by
  ext k
  fin_cases k
  · change (1:ℝ)*x 0-0*x 1 = x 0
    ring
  · change (0:ℝ)*x 0+1*x 1 = x 1
    ring
  rfl

lemma yaw_vec (z w : ℂ) (x : ℝ) : yaw z (unitVec x w) = unitVec x (z*w) := by
  ext k
  fin_cases k
  · change z.re*(horizontal x*w.re)-z.im*(horizontal x*w.im) = horizontal x*(z*w).re
    rw [Complex.mul_re]
    ring
  · change z.im*(horizontal x*w.re)+z.re*(horizontal x*w.im) = horizontal x*(z*w).im
    rw [Complex.mul_im]
    ring
  rfl

lemma yaw_norm {z : ℂ} (h : Complex.normSq z = 1) (x : E3) : ‖yaw z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,dot_xyz,dot_xyz]
  change (z.re*x 0-z.im*x 1)*(z.re*x 0-z.im*x 1) +
    (z.im*x 0+z.re*x 1)*(z.im*x 0+z.re*x 1) + x 2*x 2 = _
  rw [Complex.normSq_apply] at h
  linear_combination ((x 0)^2+(x 1)^2)*h

def yaw_iso (z : ℂ) (h : Complex.normSq z = 1) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv
    (show E3 →ₗᵢ[ℝ] E3 from ⟨yaw z,yaw_norm h⟩) rfl

lemma continuous_yaw (x : E3) : Continuous (fun z => yaw z x) := by
  have a : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) := PiLp.continuous_toLp _ _
  have q : Continuous (fun z : ℂ => ![z.re*x 0-z.im*x 1,z.im*x 0+z.re*x 1,x 2]) := by
    apply continuous_pi_iff.mpr
    intro k
    fin_cases k
    · exact (Complex.continuous_re.mul_const _).sub (Complex.continuous_im.mul_const _)
    · exact (Complex.continuous_im.mul_const _).add (Complex.continuous_re.mul_const _)
    exact continuous_const
  exact a.comp q

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}

lemma turn_view (hv : v ∈ configurations l a) {z : ℂ} (hz : Complex.normSq z = 1)
    (q : E3) : JoinedIn (configurations l a) v (fun n => yaw z (v n) + q) := by
  have u : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hz
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hz.trans (one_pow 2).symm)
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff z).mp u
  let f (t : ℝ) := Complex.exp (↑(t*θ) * Complex.I)
  have hf : Continuous f := by unfold f;fun_prop
  have b (t : ℝ) : Complex.normSq (f t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,(Complex.norm_eq_one_iff _).mpr ⟨t*θ,rfl⟩,one_pow]
  let path (t : ℝ) := fun n => yaw (f t) (v n) + t • q
  have h : Continuous path := by
    apply continuous_pi_iff.mpr
    intro n
    exact ((continuous_yaw _).comp hf).add (continuous_id.smul continuous_const)
  refine JoinedIn.ofLine h.continuousOn ?_ ?_ ?_
  · funext n
    simp [path,f,yaw_zero]
  · funext n
    simp [path,f,hθ]
  rintro _ ⟨t,_,rfl⟩
  have k := move_all hv (yaw_iso (f t) (b t)) 0 (t • q)
  simp only [sub_zero] at k
  exact k

end
end ChainLift

/- Reverse -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a b : ℕ → ℝ} {v w : Fin (m+1) → E3}
    {i j : Fin m}

def backwards (l : Fin m → ℝ) : Fin m → ℝ := fun i => l i.rev

def opposite (m : ℕ) (a : ℕ → ℝ) := fun k => a (m-2-k)

def otherEnd (v : Fin (m+1) → E3) : Fin (m+1) → E3 := fun i => -v i.rev

def reversed (m : ℕ) (a b : ℕ → ℝ) :=
  ∀ i j : Fin m, j.val = i.val+1 → b j.rev.val = a i.val

lemma next_rev (e : j.val = i.val+1) : i.rev.val = j.rev.val+1 := by
  rw [Fin.val_rev,Fin.val_rev]
  omega

lemma reversed.symm (h : reversed m a b) : reversed m b a := by
  intro i j e
  have q := h j.rev i.rev (next_rev e)
  rw [Fin.rev_rev] at q
  exact q.symm

lemma reverse_of (m : ℕ) (a : ℕ → ℝ) : reversed m a (opposite m a) := by
  intro i j e
  rw [opposite,Fin.val_rev]
  congr 1
  omega

lemma proper.rev (h : proper m a) (q : reversed m a b) : proper m b := by
  intro k hk
  let i : Fin m := ⟨k,by omega⟩
  let j : Fin m := ⟨k+1,hk⟩
  have e : j.val = i.val+1 := rfl
  have g := h j.rev.val (by rw [← next_rev e]; exact i.rev.isLt)
  rw [q.symm i j e] at g
  exact g

@[simp] lemma backwards_back (l : Fin m → ℝ) : backwards (backwards l) = l := by
  funext k; simp [backwards]

@[simp] lemma other_twice (v : Fin (m+1) → E3) : otherEnd (otherEnd v) = v := by
  funext k; simp [otherEnd]

lemma side_other (v : Fin (m+1) → E3) (i : Fin m) :
    side (otherEnd v) i = side v i.rev := by
  simp only [side,otherEnd,Fin.rev_succ,Fin.rev_castSucc,neg_sub_neg]

lemma rev_edge (v : Fin (m+1) → E3) (i : Fin m) :
    edge (fun k => v k.rev) i = edge v i.rev := by
  rw [edge,edge,Fin.rev_castSucc,Fin.rev_succ,segment_symm]

lemma other_valid (q : reversed m a b) (hv : v ∈ configurations l a) :
    otherEnd v ∈ configurations (backwards l) b := by
  have z : (fun k => v k.rev) ∈ configurations (backwards l) b := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      dsimp only
      rw [Fin.rev_castSucc,Fin.rev_succ,dist_comm]
      exact hv.1 i.rev
    · intro i j e
      dsimp only
      rw [Fin.rev_castSucc,Fin.rev_succ,Fin.rev_succ,EuclideanGeometry.angle_comm,
        ← linked (next_rev e),hv.2.1 j.rev i.rev (next_rev e)]
      exact q.symm i j e
    · intro i j e
      dsimp only
      rw [rev_edge,rev_edge,Set.inter_comm,Fin.rev_succ,← linked (next_rev e)]
      exact hv.2.2.1 _ _ (next_rev e)
    intro i j e
    rw [rev_edge,rev_edge]
    exact (hv.2.2.2 j.rev i.rev (by simp only [Fin.val_rev];omega)).symm
  have g := move_all z (LinearIsometryEquiv.neg ℝ) 0 0
  simp only [add_zero,sub_zero] at g
  exact g

lemma other_path (q : reversed m a b) (h : JoinedIn (configurations l a) v w) :
    JoinedIn (configurations (backwards l) b) (otherEnd v) (otherEnd w) := by
  have c : Continuous (otherEnd (m:=m)) := by
    unfold otherEnd;fun_prop
  apply (h.map c).mono
  rintro _ ⟨u,t,rfl⟩
  exact other_valid q t

end
end ChainLift

/- ReverseCode -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped ComplexConjugate

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a b : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x : ℝ}

def fromEnd (s : Fin m → Bool) (i : Fin m) : Bool :=
  if h : i.val+1 < m then !(s (⟨i.val+1,h⟩ : Fin m).rev) else false

lemma fromEnd_next (s : Fin m → Bool) (e : j.val = i.val+1) :
    fromEnd s i = !(s j.rev) := by
  rw [fromEnd,dif_pos (e ▸ j.isLt),show (⟨i.val+1,e ▸ j.isLt⟩ : Fin m) = j from Fin.ext e.symm]

lemma fromEnd_other (e : j.val = i.val+1) (g : ∀ k, k ≠ i → s k = r k) :
    ∀ k, k ≠ j.rev → fromEnd s k = fromEnd r k := by
  intro k d
  unfold fromEnd
  split
  · rename_i u
    let t : Fin m := ⟨k.val+1,u⟩
    have v : t.rev ≠ i := by
      intro b
      have h : t = i.rev := by rw [← b,Fin.rev_rev]
      have a : t.val = k.val+1 := rfl
      rw [h,next_rev e] at a
      exact d (Fin.ext (by omega))
    rw [g t.rev v]
  rfl

lemma reversed_feasible (d : reversed m a b) (u : feasible a (evenH m x)) :
    feasible b (evenH m x) := by
  refine ⟨u.1,?_⟩
  intro i j e
  have h := u.2 j.rev i.rev (next_rev e)
  rw [dotAt,d.symm i j e] at h
  exact h

lemma fromEnd_turn (d : reversed m a b) (s : Fin m → Bool)
    (e : j.val = i.val+1) (x : ℝ) :
    turn b (evenH m x) (fromEnd s) i = conj (turn a (evenH m x) s j.rev) := by
  rw [turn_next _ e,turn_next s (next_rev e),fromEnd_next s e,twist_conj,
    dotAt,dotAt,d.symm i j e]
  rfl

lemma align_bearing (d : reversed m a b) (u : feasible a (evenH m x)) (s : Fin m → Bool)
    {z : ℂ} (h : ∀ i : Fin m, i.val = 0 → z * bearing (turn a (evenH m x) s) i.rev.val = 1)
    (k : Fin m) : bearing (turn b (evenH m x) (fromEnd s)) k.val =
      z*bearing (turn a (evenH m x) s) k.rev.val := by
  have g (n : ℕ) : ∀ j : Fin m, j.val = n →
      bearing (turn b (evenH m x) (fromEnd s)) n =
      z*bearing (turn a (evenH m x) s) j.rev.val := by
    induction n with
    | zero =>
      intro j e
      rw [bearing_zero,h j e]
    | succ n ih =>
      intro j e
      let i : Fin m := ⟨n,by omega⟩
      have q : j.val = i.val+1 := e
      have k := turn_unit u s j.rev
      change bearing _ (i.val+1) = _
      rw [bearing_next,ih i rfl,fromEnd_turn d s q,next_rev q,bearing_next,
        mul_assoc,mul_assoc,Complex.mul_conj,k,Complex.ofReal_one,mul_one]
  exact g k.val k rfl

theorem look_back (d : reversed m a b) (u : safe l a (evenH m x))
    (s : Fin m → Bool) (ml : ∀ k, 0 < l k) (p : proper m a) (k : Fin m) :
    JoinedIn (configurations (backwards l) b)
      (otherEnd (draw l a (evenH m x) s))
      (draw (backwards l) b (evenH m x) (fromEnd s)) := by
  let first : Fin m := ⟨0,(Nat.zero_le k.val).trans_lt k.isLt⟩
  let z := conj (bearing (turn a (evenH m x) s) first.rev.val)
  let v := otherEnd (draw l a (evenH m x) s)
  have h : Complex.normSq z = 1 := by
    unfold z
    rw [Complex.normSq_conj,bearing_unit u.1]
  have g (i : Fin m) (e : i.val = 0) : z*bearing (turn a (evenH m x) s) i.rev.val = 1 := by
    rw [show i = first from Fin.ext e]
    unfold z
    rw [← Complex.normSq_eq_conj_mul_self,bearing_unit u.1,Complex.ofReal_one]
  have eq : (fun n => yaw z (v n) + -(yaw z (v 0))) =
      draw (backwards l) b (evenH m x) (fromEnd s) := by
    apply same_sides
    · simp [draw,integral]
    intro i
    unfold side
    rw [add_sub_add_right_eq_sub,← map_sub,step_draw]
    have r : v i.succ - v i.castSucc = l i.rev • direction a (evenH m x) s i.rev := by
      exact (side_other _ _).trans (step_draw _ _ _ _ _)
    rw [r,map_smul,direction,direction,yaw_vec,align_bearing d u.1 s g i]
    rfl
  rw [← eq]
  exact turn_view (other_valid d (draw_valid ml p u s)) h _

end
end ChainLift

/- TwoEnds -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a b : ℕ → ℝ} {i j : Fin m}

theorem switch_reverse (ml : ∀ k, 0 < l k) (p : proper m a)
    (d : reversed m a b) (e : j.val = i.val+1) (w : switches (backwards l) b j.rev) :
    switches l a i := by
  intro g s r u c
  obtain ⟨x,hx,f⟩ := even_feasible p
  have t := f 1 ⟨zero_le_one,le_rfl⟩
  rw [one_mul] at t
  have sf : safe l a (evenH m x) := ⟨t,free_positive ml (fun _ => hx)⟩
  have sb : safe (backwards l) b (evenH m x) :=
    ⟨reversed_feasible d t,free_positive (fun k => ml k.rev) (fun _ => hx)⟩
  have first := walk ml p u.1 (Or.inl u.2) sf s (draw_valid ml p u s)
  have endp := walk ml p u.1 (Or.inl u.2) sf r (draw_valid ml p u r)
  have a1 := look_back d sf s ml p i
  have a2 := look_back d sf r ml p i
  have middle := other_path d.symm (a1.trans ((w sb (fromEnd_other e c)).trans a2.symm))
  rw [backwards_back,other_twice,other_twice] at middle
  exact first.trans (middle.trans endp.symm)

theorem by_left (ml : ∀ k, 0 < l k) (p : proper m a)
    (h : ∀ t, t ≤ i → (∃ s, backed l a s t 0) ∨ gate l a t) :
    switches l a i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases h i le_rfl with b|g
    · exact prepare_left ml p b (fun k e => ih k e (fun t r => h t (r.trans e.le)))
    exact switch_gate ml p g

theorem by_right (ml : ∀ k, 0 < l k) (p : proper m a)
    (e : j.val = i.val+1)
    (h : ∀ t, t ≤ j.rev → (∃ s, backed (backwards l) (opposite m a) s t 0) ∨
      gate (backwards l) (opposite m a) t) : switches l a i := by
  have d := reverse_of m a
  intro g s r b' f
  exact switch_reverse ml p d e (by_left (fun k => ml k.rev) (p.rev d) h) b' f

/-- Each of the two ends may prepare its own prefix. One failed
change in between is harmless, because we can mirror a flat state. -/
theorem omit_one (ml : ∀ k, 0 < l k) (p : proper m a)
    (c : ∀ i j, i ≠ j → switches l a i ∨ switches l a j) :
    connects l a := by
  intro v w hv hw vf wf
  obtain ⟨s,first⟩ := encode ml hv vf
  obtain ⟨r,second⟩ := encode ml hw wf
  obtain ⟨g,u⟩ := get_safe ml p
  have start := walk ml p (feasible_zero a) (Or.inr rfl) u s first.target_mem
  have route (t : Fin m → Bool)
      (path : JoinedIn (configurations l a) w (draw l a 0 t))
      (q : ∀ i, s i ≠ t i → switches l a i) : JoinedIn (configurations l a) v w := by
    have finish := walk ml p (feasible_zero a) (Or.inr rfl) u t path.target_mem
    exact (first.trans start).trans ((switches_away ml p u q).trans (path.trans finish).symm)
  by_cases b : ∀ i, s i ≠ r i → switches l a i
  · exact route r second b
  push Not at b
  obtain ⟨i,d,h⟩ := b
  apply route (mirror r) (second.trans (mirror_move second.target_mem))
  intro j e
  by_cases t : i = j
  · subst j
    unfold mirror at e
    cases z : s i <;> cases y : r i <;> simp [z,y] at d e
  exact (c i j t).resolve_left h

end
end ChainLift

/- Obstructions -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ}
    {i j : Fin m}

def backwardAt (l : Fin m → ℝ) (a : ℕ → ℝ) (k u : Fin m) :=
  dotAt a k ≤ 0 ∧ 0 < l k+l u*dotAt a k

lemma backward_rev (l : Fin m → ℝ) (a : ℕ → ℝ) (e : j.val = i.val+1) :
    forwardAt (backwards l) (opposite m a) i j ↔ backwardAt l a j.rev i.rev := by
  unfold forwardAt backwardAt backwards dotAt
  rw [(reverse_of m a).symm i j e]

lemma switch_left (ml : ∀ k, 0 < l k) (p : proper m a)
    (g : ∀ k u : Fin m, k < i → u.val = k.val+1 → forwardAt l a k u) :
    switches l a i := by
  apply by_left ml p
  intro t e
  exact Or.inl (acute_support ml (fun k u h r => g k u (h.trans_le e) r))

lemma switch_right (ml : ∀ k, 0 < l k) (p : proper m a)
    (g : ∀ k u : Fin m, i < k → u.val = k.val+1 → backwardAt l a k u) : switches l a i := by
  by_cases h : i.val+1 < m
  · let j : Fin m := ⟨i.val+1,h⟩
    have e : j.val = i.val+1 := rfl
    apply by_right ml p e
    intro t u
    left
    apply acute_support (fun z => ml z.rev)
    intro k f r d
    apply (backward_rev _ _ d).mpr
    have w := r.trans_le u
    have wi : k.val < j.rev.val := w
    rw [Fin.val_rev] at wi
    exact g f.rev k.rev (by change i.val < f.rev.val;rw [Fin.val_rev];omega) (next_rev d)
  exact switch_gate ml p (gate_last ml p h)

lemma blockers (ml : ∀ k, 0 < l k) (p : proper m a) (b : ¬ switches l a i) :
    (∃ k u : Fin m, k < i ∧ u.val = k.val+1 ∧ ¬forwardAt l a k u) ∧
    (∃ k u : Fin m, i < k ∧ u.val = k.val+1 ∧ ¬backwardAt l a k u) := by
  constructor
  · by_contra! h
    apply b
    exact switch_left ml p h
  by_contra! h
  apply b
  exact switch_right ml p h

/-- The first failed test from the left and the first failed test
from the right must not leave two or more joints strictly between
them in this order. -/
theorem two_sided (ml : ∀ k, 0 < l k) (p : proper m a)
    (gap : ∀ k u r v : Fin m, u.val = k.val+1 → v.val = r.val+1 →
      ¬forwardAt l a k u → ¬backwardAt l a r v → r.val ≤ k.val+2) :
    connects l a := by
  apply omit_one ml p
  intro i j h
  by_contra! a'
  obtain ⟨⟨k,u,ki,x,b⟩,⟨r,v,ir,y,d⟩⟩ := blockers ml p a'.1
  obtain ⟨⟨e,f,ej,z,t⟩,⟨w,q,jw,g,l'⟩⟩ := blockers ml p a'.2
  have s := gap k u w q x g b l'
  have c := gap e f r v z y t d
  omega

theorem four_or_less (ml : ∀ k, 0 < l k) (p : proper m a)
    (short : m ≤ 4) : connects l a := by
  apply two_sided ml p
  intros
  omega

theorem peaked (ml : ∀ k, 0 < l k) (p : proper m a)
    (h : ∀ k, k+1 < m → a k ≤ Real.pi/2) (n : ℕ)
    (left : ∀ k u : Fin m, k.val < n → u.val = k.val+1 → l k ≤ l u)
    (right : ∀ k u : Fin m, n ≤ k.val → u.val = k.val+1 → l u ≤ l k) :
    connects l a := by
  apply two_sided ml p
  intro k u r v e g b d
  by_cases t : k.val < n
  · exact (b (acute_forward ml p e (h _ (e ▸ u.isLt)) (left k u t e))).elim
  by_cases z : n ≤ r.val
  · have x := (reverse_of m a).symm v.rev r.rev (next_rev g)
    rw [Fin.rev_rev] at x
    have z' := right r v z g
    apply False.elim
    apply d
    have q : forwardAt (backwards l) (opposite m a) v.rev r.rev := by
      apply acute_forward (fun i => ml i.rev) (p.rev (reverse_of m a)) (next_rev g)
      · rw [← x]
        exact h _ (g ▸ v.isLt)
      simp only [Fin.rev_rev]
      exact z'
    have w := (backward_rev _ _ (next_rev g)).mp q
    rwa [Fin.rev_rev,Fin.rev_rev] at w
  omega

end
end ChainLift

/- Neighbors -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {i j : Fin m}

lemma disk_swap (c x y : ℝ) : disk c x y = disk c y x := by
  unfold disk;ring

lemma uniform_off (p : proper m a) (c : ℝ) :
    ∃ x : ℝ, 0 < x ∧ feasible a (evenH m x) ∧ c ≠ x := by
  obtain ⟨u,h,b⟩ := even_feasible p
  by_cases e : c = u
  · refine ⟨1/2*u,by positivity,b (1/2) (by constructor <;> norm_num),by linarith⟩
  exact ⟨u,h,by simpa using b 1 ⟨zero_le_one,le_rfl⟩,e⟩

/-- Raise just the common edge of two joints. Either the first
disk reaches its boundary, or the next disk stops the motion first. -/
theorem consecutive (ml : ∀ k, 0 < l k) (p : proper m a) (e : j.val = i.val+1) :
    gate l a i ∨ gate l a j := by
  by_cases t : j.val+1 < m
  · let z : Fin m := ⟨j.val+1,t⟩
    have ez : z.val = j.val+1 := rfl
    obtain ⟨x,hx,f,off⟩ := uniform_off p (dotAt a i)
    obtain ⟨y,hy,hi,zero⟩ := disk_slope (x:=x) (f.1 i) (f.2 i j e) off
    have pos := hx.trans_le hy.1
    let g := fun k : Fin m => if k = j then y else x
    have small (k : Fin m) : 0 < 1-g k^2 := by
      unfold g;split
      · nlinarith only [mul_pos (sub_pos.mpr hi) (add_pos zero_lt_one pos)]
      exact f.1 i
    have full : free l g := free_positive ml (fun k => by unfold g;split <;> assumption)
    have eq : disk (dotAt a i) (g i) (g j) = 0 := by
      rw [disk_swap]
      simpa [g,show i ≠ j by omega] using zero
    have r (k v : Fin m) (d : k ≠ j) (q : v.val = k.val+1) :
        0 ≤ disk (dotAt a k) (g k) (g v) := by
      by_cases b : v = j
      · rw [b,show k = i from Fin.ext (by omega)]
        exact eq.ge
      simp only [g,if_neg d,if_neg b]
      exact f.2 k v q
    by_cases q : 0 ≤ disk (dotAt a j) (g j) (g z)
    · left
      apply gate_here e (h:=g) _ eq
      refine ⟨⟨small,?_⟩,full⟩
      intro k v d
      by_cases h : k = j
      · subst k
        rwa [show v = z from Fin.ext (d.trans ez.symm)]
      exact r k v h d
    exact Or.inr (gate_witness ml p ez full small r (le_of_not_ge q))
  exact Or.inr (gate_last ml p t)

lemma not_adjacent (ml : ∀ k, 0 < l k) (p : proper m a)
    (u : ¬ switches l a i) (v : ¬ switches l a j) (t : i < j) :
    i.val+2 ≤ j.val := by
  by_contra! h
  rcases consecutive ml p (show j.val = i.val+1 by omega) with x|y
  · apply u;exact switch_gate ml p x
  apply v
  exact switch_gate ml p y

theorem short_gap (ml : ∀ k, 0 < l k) (p : proper m a)
    (gap : ∀ k u r v : Fin m, u.val = k.val+1 → v.val = r.val+1 →
      ¬forwardAt l a k u → ¬backwardAt l a r v → r.val ≤ k.val+3) :
    connects l a := by
  have h (i j : Fin m) (t : i < j) (x : ¬ switches l a i) (y : ¬ switches l a j) : False := by
    obtain ⟨k,u,r,e,g⟩ := (blockers ml p x).1
    obtain ⟨w,z,v,q,l'⟩ := (blockers ml p y).2
    have b := not_adjacent ml p x y t
    have d := gap k u w z e q g l'
    omega
  apply omit_one ml p
  intro i j t
  by_contra! b
  rcases lt_or_gt_of_ne t with r|r
  · exact h i j r b.1 b.2
  exact h j i r b.2 b.1

theorem five_or_less (ml : ∀ k, 0 < l k) (p : proper m a) (small : m ≤ 5) : connects l a := by
  apply short_gap ml p
  intros
  omega

end
end ChainLift

/- Hinge -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

abbrev Map3 := E3 →ₗ[ℝ] E3

def keeps (F : Map3) := ∀ z, ‖F z‖ = ‖z‖

variable {F G : Map3}

def center (v : Fin (m+1) → E3) (i : Fin m) (F : Map3) :=
  fun k => F (v k - v i.succ) + v i.succ

def hinge (v : Fin (m+1) → E3) (i : Fin m) (F G : Map3) :=
  fun k : Fin (m+1) => if k.val ≤ i.val then center v i F k else center v i G k

lemma center_preserve (hv : v ∈ configurations l a) (i : Fin m) (u : keeps F) :
    center v i F ∈ configurations l a := by
  let Q := LinearIsometry.toLinearIsometryEquiv
    (show E3 →ₗᵢ[ℝ] E3 from ⟨F,u⟩) rfl
  exact move_all hv Q (v i.succ) (v i.succ)

lemma first_part (F G : Map3) {k : Fin (m+1)} (h : k.val ≤ i.val+1) :
    hinge v i F G k = center v i F k := by
  unfold hinge
  split
  · rfl
  rw [show k = i.succ from Fin.ext (by simp;omega)]
  simp [center]

lemma last_part (F G : Map3) {k : Fin (m+1)} (h : i.val < k.val) :
    hinge v i F G k = center v i G k := if_neg h.not_ge

lemma hinge_step (F G : Map3) (k : Fin m) :
    side (hinge v i F G) k = (if k ≤ i then F else G) (side v k) := by
  unfold side
  by_cases h : k ≤ i
  · rw [if_pos h,first_part _ _ (by simp;omega),first_part _ _ (by simp;omega)]
    simp only [center,add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right]
  rw [if_neg h,last_part _ _ (by simp;omega),last_part _ _ (by simp;omega)]
  simp only [center,add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right]

lemma hinge_valid (hv : v ∈ configurations l a) (p : proper m a) (u : keeps F) (b : keeps G)
    (e : j.val = i.val+1)
    (angle : EuclideanGeometry.angle (hinge v i F G i.castSucc) (hinge v i F G i.succ)
      (hinge v i F G j.succ) = a i.val)
    (cross : ∀ k n : Fin m, k ≤ i → i < n → k.val+1 < n.val →
      Disjoint (edge (hinge v i F G) k) (edge (hinge v i F G) n)) :
    hinge v i F G ∈ configurations l a := by
  have f := center_preserve hv i u
  have g := center_preserve hv i b
  have z : correct l a (hinge v i F G) := by
    constructor
    · intro k
      by_cases d : k ≤ i
      · rw [first_part _ _ (by simp;omega),first_part _ _ (by simp;omega)]
        exact f.1 k
      rw [last_part _ _ (by simp;omega),last_part _ _ (by simp;omega)]
      exact g.1 k
    intro k n q
    rcases lt_trichotomy k i with d|d|d
    · rw [first_part _ _ (by simp;omega),first_part _ _ (by simp;omega),
        first_part _ _ (by simp;omega)]
      exact f.2.1 k n q
    · rw [d,show n = j from Fin.ext (by omega)]
      exact angle
    rw [last_part _ _ (by simp;omega),last_part _ _ (by simp;omega),
      last_part _ _ (by simp;omega)]
    exact g.2.1 k n q
  refine ⟨z.1,z.2,?_,?_⟩
  · intro k n q
    have t := (p k.val (q ▸ n.isLt)).1
    rw [← z.2 k n q] at t
    unfold edge
    rw [← linked q]
    exact meet_once t
  intro k n d
  by_cases q : n ≤ i
  · unfold edge
    rw [first_part _ _ (by simp;omega),first_part _ _ (by simp;omega),
      first_part _ _ (by simp;omega),first_part _ _ (by simp;omega)]
    exact f.2.2.2 k n d
  by_cases t : k ≤ i
  · exact cross k n t (lt_of_not_ge q) d
  unfold edge
  rw [last_part _ _ (by simp;omega),last_part _ _ (by simp;omega),
      last_part _ _ (by simp;omega),last_part _ _ (by simp;omega)]
  exact g.2.2.2 k n d

lemma hinge_clear
    (lft : ∀ k : Fin (m+1), k.val ≤ i.val → F (v i.succ-v k) 2 > 0)
    (rgt : ∀ k : Fin (m+1), i.val+1 < k.val → G (v k-v i.succ) 2 > 0)
    (k n : Fin m) (h : k ≤ i) (d : i < n) (e : k.val+1 < n.val) :
    Disjoint (edge (hinge v i F G) k) (edge (hinge v i F G) n) := by
  have t (q z : Fin (m+1)) (a : q.val ≤ i.val+1) (b : i.val < z.val) (c : q.val < z.val) :
      hinge v i F G q 2 < hinge v i F G z 2 := by
    rw [first_part _ _ a,last_part _ _ b,center,center,PiLp.add_apply,PiLp.add_apply,
      add_lt_add_iff_right,← neg_sub (v i.succ),map_neg,PiLp.neg_apply]
    by_cases r : q.val ≤ i.val
    · have g := lft q r
      by_cases y : i.val+1 < z.val
      · exact lt_trans (neg_neg_of_pos g) (rgt z y)
      rw [show z = i.succ from Fin.ext (by simp;omega),sub_self,map_zero]
      exact neg_neg_of_pos g
    rw [show q = i.succ from Fin.ext (by simp;omega),sub_self,map_zero,PiLp.zero_apply,neg_zero]
    exact rgt z (by omega)
  apply overlook <;> apply t <;> simp <;> omega

end
end ChainLift

/- Compass -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

def compass (u : E3) : ℂ := ⟨u 0 / horizontal (u 2), u 1 / horizontal (u 2)⟩

variable {u v : E3} {c : ℝ}

lemma compass_exact (h : 0 < 1-u 2^2) : unitVec (u 2) (compass u) = u := by
  have p := (horizontal_pos h).ne'
  ext k
  fin_cases k
  · exact mul_div_cancel₀ _ p
  · exact mul_div_cancel₀ _ p
  rfl

lemma compass_unit (hu : ‖u‖ = 1) (h : 0 < 1-u 2^2) :
    Complex.normSq (compass u) = 1 := by
  have e : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  rw [dot_xyz] at e
  rw [Complex.normSq_apply]
  change u 0 / horizontal (u 2) * (u 0 / horizontal (u 2)) +
    u 1 / horizontal (u 2) * (u 1 / horizontal (u 2)) = 1
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,← sq (horizontal (u 2)),horizontal_sq h,div_eq_one_iff_eq h.ne']
  linarith only [e]

lemma compass_vec {x : ℝ} (z : ℂ) (h : 0 < 1-x^2) :
    compass (unitVec x z) = z := by
  have p := (horizontal_pos h).ne'
  apply Complex.ext
  · exact mul_div_cancel_left₀ _ p
  exact mul_div_cancel_left₀ _ p

def phaseAt (c : ℝ) (b : Bool) (u v : E3) :=
  compass u * twist c (u 2) (v 2) b * conj (compass v)

lemma phase_unit (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 0 < 1-u 2^2)
    (k : 0 < 1-v 2^2) (d : 0 ≤ disk c (u 2) (v 2)) (b : Bool) :
    Complex.normSq (phaseAt c b u v) = 1 := by
  rw [phaseAt,map_mul,map_mul,Complex.normSq_conj,compass_unit hu h,compass_unit hv k,
    twist_unit h k d,one_mul,one_mul]

lemma phase_dot (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 0 < 1-u 2^2)
    (k : 0 < 1-v 2^2) (c : ℝ) (b : Bool) :
    ⟪u,yaw (phaseAt c b u v) v⟫ = c := by
  have t := compass_unit hu h
  have b' := compass_unit hv k
  have r : yaw (phaseAt c b u v) v =
      unitVec (v 2) (compass u * twist c (u 2) (v 2) b) := by
    have q := yaw_vec (phaseAt c b u v) (compass v) (v 2)
    rw [compass_exact k,phaseAt,mul_assoc _ (conj _),← Complex.normSq_eq_conj_mul_self,
      b',Complex.ofReal_one,mul_one] at q
    exact q
  rw [r]
  have v' := dot_mul (u 2) (v 2) _ (twist c (u 2) (v 2) b) t
  rw [compass_exact h,twist_re h k] at v'
  exact v'

lemma continuous_compass {P : ℝ → E3} (f : ContinuousOn P unitInterval)
    (u : ∀ t ∈ unitInterval, 0 < 1-P t 2^2) :
    ContinuousOn (fun t => compass (P t)) unitInterval := by
  have a (k : Fin 3) : ContinuousOn (fun t => P t k) unitInterval :=
    (PiLp.continuous_apply _ _ k).comp_continuousOn f
  have h : ContinuousOn (fun t => horizontal (P t 2)) unitInterval := by
    unfold horizontal;exact (continuousOn_const.sub ((a 2).pow 2)).sqrt
  have k := fun t ht => (horizontal_pos (u t ht)).ne'
  apply continuous_coords
  · exact (a 0).div h k
  exact (a 1).div h k

lemma continuous_phase {P Q : ℝ → E3} (f : ContinuousOn P unitInterval)
    (g : ContinuousOn Q unitInterval) (u : ∀ t ∈ unitInterval, 0 < 1-P t 2^2)
    (v : ∀ t ∈ unitInterval, 0 < 1-Q t 2^2) (c : ℝ) (b : Bool) :
    ContinuousOn (fun t => phaseAt c b (P t) (Q t)) unitInterval := by
  have r := continuous_twist c b (x:=fun t => P t 2) (y:=fun t => Q t 2)
    ((PiLp.continuous_apply _ _ _).comp_continuousOn f)
    ((PiLp.continuous_apply _ _ _).comp_continuousOn g) u v
  exact ((continuous_compass f u).mul r).mul (continuous_star.comp_continuousOn (continuous_compass g v))

end
end ChainLift

/- LinkArms -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

def align (c : ℝ) (b : Bool) (u v : E3) (F G : Map3) :=
  (yaw (phaseAt c b (F u) (G v))).comp G

def joinArms (l : Fin m → ℝ) (a : ℕ → ℝ) (h : Fin m → ℝ)
    (s : Fin m → Bool) (i j : Fin m) (b : Bool) (F G : Map3) :=
  hinge (draw l a h s) i F (align (dotAt a i) b (direction a h s i) (direction a h s j) F G)

variable {h : Fin m → ℝ} {F G : Map3} {b : Bool}

lemma follow (d : ∀ k, k ≠ i → s k = r k) (f : feasible a h)
    (e : j.val = i.val+1) {k : Fin m} (p : i < k) :
    phaseAt (dotAt a i) (r i) (direction a h s i) (direction a h s j) *
      bearing (turn a h s) k.val = bearing (turn a h r) k.val := by
  let z := phaseAt (dotAt a i) (r i) (direction a h s i) (direction a h s j)
  have start : z * bearing (turn a h s) j.val = bearing (turn a h r) j.val := by
    simp only [z,phaseAt,direction,compass_vec _ (f.1 i),compass_vec _ (f.1 j)]
    rw [mul_assoc _ (conj _),← Complex.normSq_eq_conj_mul_self,bearing_unit f s,
      Complex.ofReal_one,mul_one,bearing_link r e,same_before (s:=s) (r:=r)
      (fun n q => d n q.ne) (le_refl i)]
    rfl
  have g (n : ℕ) : ∀ u : Fin m, u.val = n → i < u →
      z * bearing (turn a h s) u.val = bearing (turn a h r) u.val := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro u hu pu
      by_cases q : n = i.val
      · rwa [show u = j from Fin.ext (by omega)]
      let y : Fin m := ⟨n,by omega⟩
      have b' : i < y := by change i.val < n;omega
      have eq : u.val = y.val+1 := hu
      rw [bearing_link s eq,bearing_link r eq,← mul_assoc,ih y rfl b',d y b'.ne']
  exact g k.val k rfl p

lemma join_start (f : feasible a h) (e : j.val = i.val+1)
    (d : ∀ k, k ≠ i → s k = r k) :
    joinArms l a h s i j (r i) LinearMap.id LinearMap.id = draw l a h r := by
  apply same_sides
  · rw [joinArms,first_part _ _ (by simp)]
    simp [center,draw,integral]
  intro k
  rw [joinArms,hinge_step]
  unfold side
  rw [step_draw,step_draw,map_smul]
  by_cases q : k ≤ i
  · rw [if_pos q,LinearMap.id_apply,direction,direction,same_before (fun n t => d n t.ne) q]
  rw [if_neg q,align,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.id_apply,
    LinearMap.id_apply,show direction a h s k = unitVec (h k) (bearing (turn a h s) k.val) from rfl,yaw_vec,follow d f e (lt_of_not_ge q)]
  rfl

lemma hinge_angle (ml : ∀ k, 0 < l k) (p : proper m a)
    (e : j.val = i.val+1)
    (rF : keeps F) (rG : keeps G) (ok : feasible a h)
    (a' : ⟪F (direction a h s i),G (direction a h s j)⟫ = dotAt a i) :
    let q := hinge (draw l a h s) i F G
    EuclideanGeometry.angle (q i.castSucc) (q i.succ) (q j.succ) = a i.val := by
  let q := hinge (draw l a h s) i F G
  change InnerProductGeometry.angle (q i.castSucc - q i.succ) (q j.succ - q i.succ) = _
  rw [← neg_sub]
  have k : q i.succ - q i.castSucc = l i • F (direction a h s i) := by
    change side (hinge (draw l a h s) i F G) i = _
    rw [hinge_step,if_pos le_rfl,side,step_draw,map_smul]
  have o : q j.succ - q i.succ = l j • G (direction a h s j) := by
    rw [linked e]
    change side (hinge (draw l a h s) i F G) j = _
    rw [hinge_step,if_neg (show ¬j ≤ i by omega),side,step_draw,map_smul]
  rw [k,o,← smul_neg, InnerProductGeometry.angle_smul_left_of_pos _ _ (ml i),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (ml j)]
  obtain ⟨lo,hi⟩ := p i.val (e ▸ j.isLt)
  apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
    ⟨lo.le,hi⟩
  have t := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (-F (direction a h s i)) (G (direction a h s j))
  rw [norm_neg,rF,rG,length_ok ok,length_ok ok,mul_one,mul_one,inner_neg_left,a',dotAt,neg_neg] at t
  exact t

lemma join_valid (ml : ∀ k, 0 < l k) (p : proper m a)
    (ok : safe l a h) (e : j.val = i.val+1)
    (u : keeps F) (v : keeps G)
    (ip : 0 < 1 - F (direction a h s i) 2^2)
    (jp : 0 < 1 - G (direction a h s j) 2^2)
    (d : 0 ≤ disk (dotAt a i) (F (direction a h s i) 2) (G (direction a h s j) 2))
    (lft : ∀ k : Fin (m+1), k.val ≤ i.val → F (draw l a h s i.succ-draw l a h s k) 2 > 0)
    (rgt : ∀ k : Fin (m+1), i.val+1 < k.val → G (draw l a h s k-draw l a h s i.succ) 2 > 0)
    (b : Bool) : joinArms l a h s i j b F G ∈ configurations l a := by
  let R := align (dotAt a i) b (direction a h s i) (direction a h s j) F G
  have rf := (u (direction a h s i)).trans (length_ok ok.1 s i)
  have rg := (v (direction a h s j)).trans (length_ok ok.1 s j)
  have w : keeps R := fun z => (yaw_norm (phase_unit rf rg ip jp d b) (G z)).trans (v z)
  exact hinge_valid (draw_valid ml p ok s) p u w e (hinge_angle ml p e u w ok.1
    (phase_dot rf rg ip jp _ _)) (fun k n => hinge_clear lft (G:=R) rgt k n)

end
end ChainLift

/- CloseArms -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

lemma stop_zero {W : ℝ → ℝ} (h : ContinuousOn W unitInterval)
    (start : 0 ≤ W 0) (last : W 1 ≤ 0) :
    ∃ t ∈ unitInterval, W t = 0 ∧ ∀ b ∈ unitInterval, b ≤ t → 0 ≤ W b := by
  let K := unitInterval ∩ W ⁻¹' ({0} : Set ℝ)
  have k : IsCompact K := isCompact_Icc.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  obtain ⟨u,hu,q⟩ := intermediate_value_Icc' zero_le_one h
    (show (0:ℝ) ∈ Set.Icc (W 1) (W 0) from ⟨last,start⟩)
  obtain ⟨t,⟨ht,r⟩,f⟩ := k.exists_isLeast ⟨u,hu,q⟩
  refine ⟨t,ht,r,?_⟩
  intro b hb d
  by_contra! bad
  obtain ⟨w,hw,v⟩ := intermediate_value_Icc' hb.1 (h.mono (Set.Icc_subset_Icc_right hb.2))
    (show (0:ℝ) ∈ Set.Icc (W b) (W 0) from ⟨bad.le,start⟩)
  have m : t ≤ w := f (show w ∈ K from ⟨⟨hw.1,hw.2.trans hb.2⟩,v⟩)
  exact bad.ne (by rwa [le_antisymm (hw.2) (d.trans m)] at v)

lemma continuous_heading {z : ℝ → ℂ} {Q : ℝ → E3}
    (hz : ContinuousOn z unitInterval) (hu : ContinuousOn Q unitInterval) :
    ContinuousOn (fun t => yaw (z t) (Q t)) unitInterval := by
  have p (k : Fin 3) : ContinuousOn (fun t => Q t k) unitInterval :=
    (PiLp.continuous_apply _ _ k).comp_continuousOn hu
  have r := Complex.continuous_re.comp_continuousOn hz
  have s' := Complex.continuous_im.comp_continuousOn hz
  have h : ContinuousOn (fun t : ℝ => ![(z t).re*Q t 0-(z t).im*Q t 1,
      (z t).im*Q t 0+(z t).re*Q t 1,Q t 2]) unitInterval := by
    apply continuousOn_pi.mpr
    intro k
    fin_cases k
    · exact (r.mul (p 0)).sub (s'.mul (p 1))
    · exact (s'.mul (p 0)).add (r.mul (p 1))
    exact p 2
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn h

variable {h : Fin m → ℝ} {F G : ℝ → Map3}

lemma continuous_join (f : ∀ u, ContinuousOn (fun t => F t u) unitInterval)
    (g : ∀ u, ContinuousOn (fun t => G t u) unitInterval)
    (ip : ∀ t ∈ unitInterval, 0 < 1 - F t (direction a h s i) 2^2)
    (jp : ∀ t ∈ unitInterval, 0 < 1 - G t (direction a h s j) 2^2)
    (b : Bool) : ContinuousOn (fun t => joinArms l a h s i j b (F t) (G t)) unitInterval := by
  have z := continuous_phase (f _) (g _) ip jp (dotAt a i) b
  apply continuousOn_pi.mpr
  intro k
  by_cases d : k.val ≤ i.val
  · simp only [joinArms,hinge,if_pos d,center]
    exact (f _).add continuousOn_const
  simp only [joinArms,hinge,if_neg d,center]
  exact (continuous_heading z (g _)).add continuousOn_const

lemma path_until {P : ℝ → Fin (m+1) → E3} (c : ContinuousOn P unitInterval)
    {t : ℝ} (u : t ∈ unitInterval)
    (good : ∀ b ∈ unitInterval, b ≤ t → P b ∈ configurations l a) :
    JoinedIn (configurations l a) (P 0) (P t) := by
  have q : ∀ b ∈ unitInterval, b*t ≤ t := fun _ e => mul_le_of_le_one_left u.1 e.2
  have w : Set.MapsTo (fun b => b*t) unitInterval unitInterval :=
    fun b e => ⟨mul_nonneg e.1 u.1,(q b e).trans u.2⟩
  refine JoinedIn.ofLine (c.comp (continuousOn_id.mul_const _) w) ?_ ?_ ?_
  · simp
  · simp
  rintro _ ⟨b,hb,rfl⟩
  exact good _ (w hb) (q b hb)

theorem path_pair (ml : ∀ k, 0 < l k) (p : proper m a) (ok : safe l a h)
    (e : j.val = i.val+1) (d : ∀ k, k ≠ i → s k = r k)
    (f0 : F 0 = LinearMap.id) (g0 : G 0 = LinearMap.id)
    (f : ∀ u, ContinuousOn (fun t => F t u) unitInterval)
    (g : ∀ u, ContinuousOn (fun t => G t u) unitInterval)
    (f' : ∀ t ∈ unitInterval, keeps (F t)) (g' : ∀ t ∈ unitInterval, keeps (G t))
    (ip : ∀ t ∈ unitInterval, 0 < 1 - F t (direction a h s i) 2^2)
    (jp : ∀ t ∈ unitInterval, 0 < 1 - G t (direction a h s j) 2^2)
    (lft : ∀ t ∈ unitInterval, ∀ k : Fin (m+1), k.val ≤ i.val →
      F t (draw l a h s i.succ-draw l a h s k) 2 > 0)
    (rgt : ∀ t ∈ unitInterval, ∀ k : Fin (m+1), i.val+1 < k.val →
      G t (draw l a h s k-draw l a h s i.succ) 2 > 0)
    (endpt : disk (dotAt a i) (F 1 (direction a h s i) 2) (G 1 (direction a h s j) 2) ≤ 0) :
    JoinedIn (configurations l a) (draw l a h s) (draw l a h r) := by
  let X t := F t (direction a h s i) 2
  let Y t := G t (direction a h s j) 2
  let D t := disk (dotAt a i) (X t) (Y t)
  have d0 : 0 ≤ D 0 := by
    dsimp only [D,X,Y]
    rw [f0,g0]
    exact ok.1.2 i j e
  have cd : ContinuousOn D unitInterval := by
    have u : ContinuousOn X unitInterval := (PiLp.continuous_apply _ _ _).comp_continuousOn (f _)
    have v : ContinuousOn Y unitInterval := (PiLp.continuous_apply _ _ _).comp_continuousOn (g _)
    unfold D disk
    fun_prop
  obtain ⟨t,ht,zero,good⟩ := stop_zero cd d0 endpt
  have go (b : Fin m → Bool) (a' : ∀ k, k ≠ i → s k = b k) :
      JoinedIn (configurations l a) (draw l a h b) (joinArms l a h s i j (b i) (F t) (G t)) := by
    have h' := path_until (l:=l) (a:=a) (continuous_join (l:=l) f g ip jp (b i)) ht
      (fun q hq m => join_valid ml p ok e (f' q hq) (g' q hq) (ip q hq) (jp q hq)
        (good q hq m) (lft q hq) (rgt q hq) (b i))
    rwa [f0,g0,join_start ok.1 e a'] at h'
  have eq : joinArms l a h s i j (s i) (F t) (G t) =
      joinArms l a h s i j (r i) (F t) (G t) := by
    dsimp only [D,X,Y] at zero
    simp only [joinArms,align,phaseAt,twist_match zero (s i) (r i)]
  have first := go s (fun _ _ => rfl)
  rw [eq] at first
  exact first.trans (go r d).symm

end
end ChainLift

/- Incline -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

structure Incline where
  b : E3
  amount : ℝ
  unit : ‖b‖ = 1
  plane : b 2 = 0
  lo : 0 ≤ amount
  hi : amount < 1

namespace Incline
variable (R : Incline)

def rot (t : ℝ) := tilt R.b (horizontal (t*R.amount)) (t*R.amount)
def goal (u : E3) := R.amount * ⟪u,R.b⟫
def supports (u : E3) := R.amount = 0 ∨ 0 < ⟪u,R.b⟫

lemma small {t : ℝ} (u : t ∈ unitInterval) :
    0 ≤ t*R.amount ∧ t*R.amount ≤ R.amount ∧ 0 < 1-(t*R.amount)^2 := by
  have h := mul_nonneg u.1 R.lo
  have z := mul_le_of_le_one_left R.lo u.2
  have r := z.trans_lt R.hi
  exact ⟨h,z,by nlinarith only [mul_pos (sub_pos.mpr r) (by linarith : 0 < 1+t*R.amount)]⟩

lemma zero : R.rot 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [rot,horizontal,tilt_start]

lemma rigid (t : ℝ) (u : t ∈ unitInterval) : keeps (R.rot t) :=
  tilt_unit R.unit R.plane (by rw [horizontal_sq (R.small u).2.2];ring)

lemma smooth (u : E3) : Continuous (fun t => R.rot t u) := by
  simp only [rot,tilt,LinearMap.coe_mk,AddHom.coe_mk,horizontal]
  fun_prop

lemma finish {u : E3} (h : u 2 = 0) : R.rot 1 u 2 = R.goal u := by
  rw [rot,tilt_height R.plane,h,mul_zero,zero_add,one_mul,goal]

lemma lift {u : E3} (pos : 0 < u 2) (v : R.supports u)
    {t : ℝ} (ht : t ∈ unitInterval) : 0 < R.rot t u 2 := by
  rw [rot,tilt_height R.plane]
  apply add_pos_of_pos_of_nonneg (mul_pos (horizontal_pos (R.small ht).2.2) pos)
  rcases v with h|h
  · rw [h,mul_zero,zero_mul]
  exact mul_nonneg (R.small ht).1 h.le

lemma upper {u : E3} (d : ‖u‖ = 1) (h : |u 2| + R.amount < 1)
    {t : ℝ} (ht : t ∈ unitInterval) : 0 < 1-(R.rot t u 2)^2 := by
  obtain ⟨p,q,z⟩ := R.small ht
  have b := abs_real_inner_le_norm u R.b
  rw [d,R.unit,one_mul] at b
  have c : |horizontal (t*R.amount)| ≤ 1 := by
    rw [abs_of_pos (horizontal_pos z)]
    nlinarith only [horizontal_sq z,sq_nonneg (t*R.amount)]
  have v : |R.rot t u 2| < 1 := by
    rw [rot,tilt_height R.plane]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg p]
    exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_left (abs_nonneg _) c)
      ((mul_le_of_le_one_right p b).trans q)) h
  have w := mul_pos (sub_pos.mpr v) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (R.rot t u 2)))
  nlinarith only [sq_abs (R.rot t u 2),w]

end Incline

end
end ChainLift

/- Oppose -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

variable {R T : Incline}

def front (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool)
    (i j : Fin m) (R T : Incline) (x : ℝ) :=
  let A := draw l a (evenH m x) s
  (∀ k : Fin (m+1), k.val ≤ i.val → R.supports (A i.succ - A k)) ∧
  (∀ k : Fin (m+1), i.val+1 < k.val → T.supports (A k - A i.succ)) ∧
  |x| + R.amount < 1 ∧ |x| + T.amount < 1 ∧
  disk (dotAt a i) (R.rot 1 (direction a (evenH m x) s i) 2)
    (T.rot 1 (direction a (evenH m x) s j) 2) < 0

lemma front_join (ml : ∀ k, 0 < l k) (p : proper m a) (lo : 0 < x)
    (ok : feasible a (evenH m x)) (e : j.val = i.val+1)
    (d : ∀ k, k ≠ i → s k = r k) (h : front l a s i j R T x) :
    JoinedIn (configurations l a) (draw l a (evenH m x) s) (draw l a (evenH m x) r) := by
  obtain ⟨L,U,b,c,g⟩ := h
  have f : safe l a (evenH m x) := ⟨ok,free_positive ml (fun _ => lo)⟩
  apply path_pair ml p f e d R.zero T.zero (fun z => (R.smooth z).continuousOn)
    (fun z => (T.smooth z).continuousOn) R.rigid T.rigid
    (fun t ht => R.upper (length_ok ok s i) b ht)
    (fun t ht => T.upper (length_ok ok s j) c ht) _ _ g.le
  · intro t ht k q
    apply R.lift _ (L k q) ht
    rw [PiLp.sub_apply]
    exact sub_pos.mpr (swing_strict ml s a lo (by simp;omega))
  intro t ht k q
  apply T.lift _ (U k q) ht
  rw [PiLp.sub_apply]
  exact sub_pos.mpr (swing_strict ml s a lo q)

lemma near_gt {W : ℝ → ℝ} (c : ContinuousOn W unitInterval) {r : ℝ} (atZero : r < W 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), r < W t := by
  have h : unitInterval ∈ 𝓝[>] (0:ℝ) :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Set.Ioc_subset_Icc_self
  exact ((c.continuousWithinAt (show (0:ℝ) ∈ unitInterval from ⟨le_rfl,zero_le_one⟩)).mono_of_mem_nhdsWithin h).tendsto.eventually
    (lt_mem_nhds atZero)

lemma near_support {W : ℝ → E3} (c : ContinuousOn W unitInterval) (h : R.supports (W 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), R.supports (W t) := by
  rcases h with d|d
  · exact Filter.Eventually.of_forall fun _ => Or.inl d
  have z := near_gt (c.inner (𝕜:=ℝ) (continuousOn_const (c:=R.b))) d
  exact z.mono fun _ u => Or.inr u

lemma near_front {u : ℝ} (b : ∀ t ∈ unitInterval, feasible a (evenH m (t*u)))
    (h : front l a s i j R T 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), front l a s i j R T (t*u) := by
  have z (k : Fin m) : ContinuousOn (fun t => evenH m (t*u) k) unitInterval := by
    unfold evenH;fun_prop
  have d := continuous_draw (l:=l) b z s
  have y (k : Fin m) (V : Incline) :
      ContinuousOn (fun t => V.rot 1 (direction a (evenH m (t*u)) s k) 2) unitInterval := by
    have w := continuous_vec (z k) (continuous_bearing b z s k.val)
    exact (PiLp.continuous_apply _ _ _).comp_continuousOn
      ((V.rot 1).continuous_of_finiteDimensional.comp_continuousOn w)
  obtain ⟨L,U,_,_,v⟩ := h
  dsimp only [front]
  refine Filter.eventually_and.mpr ⟨Filter.eventually_all.mpr ?_,Filter.eventually_and.mpr
    ⟨Filter.eventually_all.mpr ?_,Filter.eventually_and.mpr ⟨?_,Filter.eventually_and.mpr ⟨?_,?_⟩⟩⟩⟩
  · intro k
    by_cases q : k.val ≤ i.val
    · exact (near_support (R:=R) ((continuousOn_pi.mp d i.succ).sub (continuousOn_pi.mp d k))
        (by simpa using L k q)).mono fun _ t _ => t
    exact Filter.Eventually.of_forall fun _ t => (q t).elim
  · intro k
    by_cases q : i.val+1 < k.val
    · exact (near_support (R:=T) ((continuousOn_pi.mp d k).sub (continuousOn_pi.mp d i.succ))
        (by simpa using U k q)).mono fun _ t _ => t
    exact Filter.Eventually.of_forall fun _ t => (q t).elim
  · have e := near_gt (W:=fun t => 1-(|t*u|+R.amount)) (by fun_prop)
      (r:=0) (by simpa using R.hi)
    exact e.mono fun _ q => sub_pos.mp q
  · have e := near_gt (W:=fun t => 1-(|t*u|+T.amount)) (by fun_prop)
      (r:=0) (by simpa using T.hi)
    exact e.mono fun _ q => sub_pos.mp q
  have f := y i R
  have g := y j T
  have e := near_gt (W:=fun t => -disk (dotAt a i)
    (R.rot 1 (direction a (evenH m (t*u)) s i) 2)
    (T.rot 1 (direction a (evenH m (t*u)) s j) 2))
    (by unfold disk;fun_prop) (r:=0) (by simpa using v)
  exact e.mono fun _ q => neg_pos.mp q

/-- Feasibility test entirely in the zero-height code. -/
def simultaneous (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool) (i j : Fin m) :=
  ∃ R T : Incline,
    (∀ k : Fin (m+1), k.val ≤ i.val →
      R.supports (draw l a 0 s i.succ - draw l a 0 s k)) ∧
    (∀ k : Fin (m+1), i.val+1 < k.val →
      T.supports (draw l a 0 s k - draw l a 0 s i.succ)) ∧
    disk (dotAt a i) (R.goal (direction a 0 s i)) (T.goal (direction a 0 s j)) < 0

theorem bilateral (ml : ∀ k, 0 < l k) (p : proper m a) {g : Fin m → ℝ}
    (ok : safe l a g) (e : j.val = i.val+1)
    (d : ∀ k, k ≠ i → s k = r k) (h : simultaneous l a s i j) :
    JoinedIn (configurations l a) (draw l a g s) (draw l a g r) := by
  obtain ⟨R,T,L,U,b⟩ := h
  have w : front l a s i j R T 0 := by
    refine ⟨L,U,by simpa using R.hi,by simpa using T.hi,?_⟩
    rw [R.finish (show direction a (evenH m 0) s i 2 = 0 from rfl),
      T.finish (show direction a (evenH m 0) s j 2 = 0 from rfl)]
    exact b
  obtain ⟨u,hu,f⟩ := even_feasible p
  have gt : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,good⟩ := (gt.and (near_front f w)).exists
  have lo := mul_pos ht.1 hu
  have v : safe l a (evenH m (t*u)) := ⟨f t ⟨ht.1.le,ht.2⟩,free_positive ml (fun _ => lo)⟩
  have path := front_join ml p lo v.1 e d good
  have one := walk ml p ok.1 (Or.inl ok.2) v s (draw_valid ml p ok s)
  have two := walk ml p ok.1 (Or.inl ok.2) v r (draw_valid ml p ok r)
  exact one.trans (path.trans two.symm)

theorem bilateral_switch (ml : ∀ k, 0 < l k) (p : proper m a)
    (e : j.val = i.val+1)
    (b : ∀ s : Fin m → Bool, ∃ t, simultaneous l a t i j ∧ ∀ k, s k ≠ t k → switches l a k) :
    switches l a i := by
  intro g s r u d
  obtain ⟨t,h,c⟩ := b s
  let t' := Function.update t i (r i)
  have q : ∀ k, k ≠ i → t k = t' k := fun k w => (Function.update_of_ne w _ _).symm
  have c' : ∀ k, r k ≠ t' k → switches l a k := by
    intro k ne
    by_cases w : k = i
    · subst k
      exact (ne (by simp [t'])).elim
    rw [← d k w,← q k w] at ne
    exact c k ne
  exact (switches_away ml p u c).trans
    ((bilateral ml p u e q h).trans (switches_away ml p u c').symm)

end
end ChainLift

/- Bridge -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected

noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

variable {g : Fin m → ℝ}

def bridge (l : Fin m → ℝ) (a : ℕ → ℝ) (i j : Fin m) :=
  ∃ (g : Fin m → ℝ) (s t : Fin m → Bool), safe l a g ∧ s i = s j ∧ t i ≠ t j ∧
    JoinedIn (configurations l a) (draw l a g s) (draw l a g t)

def bothSigns (l : Fin m → ℝ) (a : ℕ → ℝ) (i j : Fin m) :=
  ∃ s t : Fin m → Bool, s i = s j ∧ t i ≠ t j ∧
    draw l a 0 s ∈ configurations l a ∧ draw l a 0 t ∈ configurations l a

lemma different_pair (u : safe l a g)
    (ne : ¬ (s i = s j ↔ r i = r j))
    (path : JoinedIn (configurations l a) (draw l a g s) (draw l a g r)) :
    bridge l a i j := by
  by_cases p : s i = s j
  · exact ⟨g,s,r,u,p,fun q => ne (iff_of_true p q),path⟩
  exact ⟨g,r,s,u,by by_contra q;exact ne (iff_of_false p q),p,path.symm⟩

lemma bridge_flat (ml : ∀ k, 0 < l k) (p : proper m a)
    (ne : ¬ (s i = s j ↔ r i = r j))
    (path : JoinedIn (configurations l a) (draw l a 0 s) (draw l a 0 r)) :
    bridge l a i j := by
  obtain ⟨g,u⟩ := get_safe ml p
  have first := walk ml p (feasible_zero a) (Or.inr rfl) u s path.source_mem
  have second := walk ml p (feasible_zero a) (Or.inr rfl) u r path.target_mem
  exact different_pair u ne (first.symm.trans (path.trans second))

theorem bridge_tilt (ml : ∀ k, 0 < l k) (p : proper m a) {k n : Fin m}
    (d : i ≠ j) (e : n.val = k.val+1) (t : k = i ∨ k = j)
    (h : simultaneous l a s k n) : bridge l a i j := by
  obtain ⟨g,u⟩ := get_safe ml p
  let r := Function.update s k (!(s k))
  have b : ∀ v, v ≠ k → s v = r v := fun _ z => (Function.update_of_ne z _ _).symm
  have a' : r k = !(s k) := Function.update_self _ _ _
  apply different_pair u _ (bilateral ml p u e b h)
  rcases t with rfl|rfl
  · rw [a',← b j d.symm]
    cases s k <;> cases s j <;> simp
  rw [a',← b i d]
  cases s i <;> cases s k <;> simp

lemma to_relative (ml : ∀ k, 0 < l k) (p : proper m a)
    (h : ∀ k, k ≠ i → k ≠ j → switches l a k)
    (e : draw l a 0 s ∈ configurations l a) (u : safe l a g)
    (t : s i = s j ↔ r i = r j) :
    JoinedIn (configurations l a) (draw l a 0 s) (draw l a g r) := by
  have go (q : Fin m → Bool) (path : JoinedIn (configurations l a) (draw l a 0 s) (draw l a 0 q))
      (a' : q i = r i) (b' : q j = r j) :
      JoinedIn (configurations l a) (draw l a 0 s) (draw l a g r) := by
    have rise := walk ml p (feasible_zero a) (Or.inr rfl) u q path.target_mem
    refine (path.trans rise).trans (switches_away ml p u ?_)
    intro k ne
    exact h k (fun z => ne (z.symm ▸ a')) (fun z => ne (z.symm ▸ b'))
  by_cases q : s i = r i
  · apply go s (JoinedIn.refl e) q
    rw [q] at t
    cases u : r i <;> cases v : s j <;> cases w : r j <;> simp [u,v,w] at t ⊢
  apply go (mirror s) (mirror_move e)
  · unfold mirror;cases x : s i <;> cases y : r i <;> simp [x,y] at q ⊢
  unfold mirror
  cases x : s i <;> cases y : r i <;> cases v : s j <;> cases w : r j <;> simp [x,y,v,w] at q t ⊢

theorem two_turns (ml : ∀ k, 0 < l k) (p : proper m a)
    (h : ∀ k, k ≠ i → k ≠ j → switches l a k)
    (step : bothSigns l a i j → bridge l a i j) : connects l a := by
  intro v w hv hw vf wf
  obtain ⟨s,z⟩ := encode ml hv vf
  obtain ⟨r,y⟩ := encode ml hw wf
  refine z.trans (JoinedIn.trans ?_ y.symm)
  have u := z.target_mem
  have t := y.target_mem
  have join {A B : Fin m → Bool}
      (q : draw l a 0 A ∈ configurations l a) (f : draw l a 0 B ∈ configurations l a)
      (x : A i = A j) (k : B i ≠ B j) :
      JoinedIn (configurations l a) (draw l a 0 A) (draw l a 0 B) := by
    obtain ⟨g,S,T,ok,b,c,path⟩ := step ⟨A,B,x,k,q,f⟩
    exact (to_relative ml p h q ok (iff_of_true x b)).trans
      (path.trans (to_relative ml p h f ok (iff_of_false k c)).symm)
  by_cases e : s i = s j ↔ r i = r j
  · obtain ⟨g,ok⟩ := get_safe ml p
    have finish := walk ml p (feasible_zero a) (Or.inr rfl) ok r t
    exact (to_relative ml p h u ok e).trans finish.symm
  by_cases o : s i = s j
  · exact join u t o (fun q => e (iff_of_true o q))
  exact (join t u (by by_contra d;exact e (iff_of_false o d)) o).symm

lemma bad_pair (ml : ∀ k, 0 < l k) (p : proper m a) (bad : ¬connects l a) :
    ∃ i j : Fin m, i < j ∧ ¬switches l a i ∧ ¬switches l a j := by
  by_contra! h
  apply bad
  apply omit_one ml p
  intro i j d
  rcases lt_or_gt_of_ne d with e|e
  · exact or_iff_not_imp_left.mpr (h i j e)
  exact or_iff_not_imp_right.mpr (h j i e)

lemma inner_bad (ml : ∀ k, 0 < l k) (p : proper m a) (b : ¬switches l a i) :
    0 < i.val ∧ i.val+2 < m := by
  obtain ⟨⟨k,u,y,d,_⟩,⟨r,v,z,w,_⟩⟩ := blockers ml p b
  omega

theorem six_edges {L : Fin 6 → ℝ} (ml : ∀ k, 0 < L k) (p : proper 6 a)
    (step : bothSigns L a 1 3 → bridge L a 1 3) : connects L a := by
  by_contra bad
  obtain ⟨i,j,t,x,y⟩ := bad_pair ml p bad
  have ii := inner_bad ml p x
  have jj := inner_bad ml p y
  have d := not_adjacent ml p x y t
  have hi : i = 1 := Fin.ext (show i.val = 1 by omega)
  have hj : j = 3 := Fin.ext (show j.val = 3 by omega)
  apply bad
  apply two_turns ml p _ step
  intro k u v
  by_contra w
  have q := inner_bad ml p w
  rw [← hi] at u
  rw [← hj] at v
  have k' := not_adjacent ml p x w (by omega)
  omega

theorem six_tilt {L : Fin 6 → ℝ} {q : Fin 6 → Bool} (ml : ∀ k, 0 < L k) (p : proper 6 a)
    (h : simultaneous L a q 1 2 ∨ simultaneous L a q 3 4) : connects L a := by
  apply six_edges ml p
  intro _
  rcases h with t|t
  · exact bridge_tilt ml p (by decide) rfl (Or.inl rfl) t
  exact bridge_tilt ml p (by decide) rfl (Or.inr rfl) t

theorem six_motion {L : Fin 6 → ℝ} {q w : Fin 6 → Bool} (ml : ∀ k, 0 < L k) (p : proper 6 a)
    (d : ¬ (q 1 = q 3 ↔ w 1 = w 3))
    (path : JoinedIn (configurations L a) (draw L a 0 q) (draw L a 0 w)) :
    connects L a := six_edges ml p (fun _ => bridge_flat ml p d path)

end
end ChainLift

/- Axial -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Matrix Topology
open Fold
noncomputable section

def axial (u : E3) (c s : ℝ) : Map3 where
  toFun v := c • v + s • perp u v + ((1-c)*⟪v,u⟫) • u
  map_add' v w := by
    have h : perp u (v+w) = perp u v + perp u w :=
      congrArg (WithLp.toLp 2) (map_add (crossProduct u.ofLp) v.ofLp w.ofLp)
    rw [h,inner_add_left,mul_add]
    module
  map_smul' a v := by
    have h : perp u (a • v) = a • perp u v :=
      congrArg (WithLp.toLp 2) (map_smul (crossProduct u.ofLp) a v.ofLp)
    rw [h,real_inner_smul_left,RingHom.id_apply]
    module

lemma perp_orth (u v : E3) : ⟪u,perp u v⟫ = 0 ∧ ⟪v,perp u v⟫ = 0 := by
  rw [real_dot,real_dot]
  exact ⟨dot_self_cross _ _,dot_cross_self _ _⟩

lemma axial_axis {u : E3} (h : ‖u‖ = 1) (c s : ℝ) : axial u c s u = u := by
  have w : perp u u = 0 := congrArg (WithLp.toLp 2) (cross_self _)
  simp only [axial,LinearMap.coe_mk,AddHom.coe_mk,w,smul_zero,add_zero,real_inner_self_eq_norm_sq,h,
    one_pow,mul_one]
  module

lemma axial_unit {u : E3} {c s : ℝ} (h : ‖u‖ = 1) (k : c^2+s^2 = 1) :
    keeps (axial u c s) := by
  intro v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  have a : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,h,one_pow]
  have r := (perp_orth u v).1
  have q := (perp_orth u v).2
  have r' : ⟪perp u v,u⟫ = 0 := (real_inner_comm _ _).trans r
  have q' : ⟪perp u v,v⟫ = 0 := (real_inner_comm _ _).trans q
  simp only [axial,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,perp_inner,r,q,r',q',a,real_inner_comm v u]
  linear_combination (⟪v,v⟫ - ⟪v,u⟫^2)*k

def sweep (u : E3) (ε t : ℝ) := axial u (1-2*t^2) (ε*2*t*horizontal t)
def rateAt (u v : E3) (ε t : ℝ) :=
  ε*horizontal t*perp u v 2 + t*(⟪v,u⟫*u 2 - v 2)

lemma sweep_zero (u : E3) (ε : ℝ) : sweep u ε 0 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp [sweep,axial]

lemma sweep_height (u v : E3) (ε t : ℝ) :
    sweep u ε t v 2 = v 2 + 2*t*rateAt u v ε t := by
  simp only [sweep,axial,LinearMap.coe_mk,AddHom.coe_mk,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,rateAt]
  ring

lemma sweep_unit {u : E3} {ε t : ℝ} (h : ‖u‖ = 1) (e : ε^2=1) (q : t ∈ unitInterval) :
    keeps (sweep u ε t) := by
  have b : horizontal t ^ 2 = 1-t^2 :=
    Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr q.2) (add_nonneg zero_le_one q.1)])
  apply axial_unit h
  rw [mul_pow,mul_pow,mul_pow,e,b]
  ring

lemma sweep_half (u v : E3) (ε : ℝ) :
    sweep u ε 1 v = (2*⟪v,u⟫) • u - v := by
  simp only [sweep,axial,LinearMap.coe_mk,AddHom.coe_mk,horizontal,one_pow,sub_self,Real.sqrt_zero,
    mul_zero]
  module

lemma perp_z (u v : E3) : perp u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma level_fixed {u v : E3} {ε t : ℝ} (h : ‖u‖ = 1) (e : ε^2 = 1)
    (a : u 2 = 0) (b : v 2 = 0) (w : 0 < t) (q : t < 1)
    (k : sweep u ε t v 2 = 0) : sweep u ε t v = v ∧ sweep u ε 1 v = v := by
  have r : ε ≠ 0 := by intro x;rw [x] at e;norm_num at e
  have p : horizontal t ≠ 0 := (horizontal_pos (by
    nlinarith only [mul_pos (sub_pos.mpr q) (add_pos zero_lt_one w)])).ne'
  have z : perp u v 2 = 0 := by
    rw [sweep_height,rateAt,a,b,mul_zero,sub_zero,mul_zero,add_zero,zero_add] at k
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (mul_ne_zero two_ne_zero w.ne'))).resolve_left
      (mul_ne_zero r p)
  have d : perp u v = 0 := by
    ext i
    fin_cases i
    · change u 1*v 2-u 2*v 1=0
      simp [a,b]
    · change u 2*v 0-u 0*v 2=0
      simp [a,b]
    exact z
  have s := perp_perp u u v
  have z' : perp u 0 = 0 := congrArg (WithLp.toLp 2) (map_zero (crossProduct u.ofLp))
  rw [d,z',real_inner_self_eq_norm_sq,h,one_pow,one_smul,eq_comm,sub_eq_zero] at s
  have same (x : ℝ) : sweep u ε x v = v := by
    calc
      _ = sweep u ε x (⟪u,v⟫ • u) := by rw [s]
      _ = ⟪u,v⟫ • u := by rw [map_smul,sweep,axial_axis h]
      _ = v := s
  exact ⟨same t,same 1⟩

variable {X : Type*} [TopologicalSpace X] {U V : X → E3} {T : X → ℝ}

lemma cont_perp (f : Continuous U) (g : Continuous V) : Continuous (fun t => perp (U t) (V t)) := by
  have u (i : Fin 3) : Continuous (fun t => U t i) := (PiLp.continuous_apply _ _ i).comp f
  have v (i : Fin 3) : Continuous (fun t => V t i) := (PiLp.continuous_apply _ _ i).comp g
  have z : Continuous (fun t => (U t).ofLp ⨯₃ (V t).ofLp) := by
    apply continuous_pi_iff.mpr
    intro i
    fin_cases i
    · exact ((u 1).mul (v 2)).sub ((u 2).mul (v 1))
    · exact ((u 2).mul (v 0)).sub ((u 0).mul (v 2))
    exact ((u 0).mul (v 1)).sub ((u 1).mul (v 0))
  exact (PiLp.continuous_toLp 2 _).comp z

lemma cont_sweep (f : Continuous U) (g : Continuous V) (d : Continuous T) (ε : ℝ) :
    Continuous (fun t => sweep (U t) ε (T t) (V t)) := by
  have w := cont_perp f g
  simp only [sweep,axial,LinearMap.coe_mk,AddHom.coe_mk,horizontal]
  fun_prop

lemma cont_rate (f : Continuous U) (g : Continuous V) (d : Continuous T) (ε : ℝ) :
    Continuous (fun t => rateAt (U t) (V t) ε (T t)) := by
  have w : Continuous (fun t => perp (U t) (V t) 2) :=
    (PiLp.continuous_apply _ _ _).comp (cont_perp f g)
  unfold rateAt horizontal
  fun_prop

end
end ChainLift

/- HalfSpin -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Matrix Topology ComplexConjugate
open Fold
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

def turnTail (i : Fin m) (s : Fin m → Bool) := fun k => if k < i then s k else !(s k)

def opening (v : Fin (m+1) → E3) (i : Fin m) (u : E3) (ε t : ℝ) :=
  hinge v i LinearMap.id (sweep u ε t)

lemma reflected_bearing (a : ℕ → ℝ) (s : Fin m → Bool) {k : Fin m} (h : i ≤ k) :
    let z := bearing (turn a 0 s) i.val
    bearing (turn a 0 (turnTail i s)) k.val =
      z*z*conj (bearing (turn a 0 s) k.val) := by
  let z := bearing (turn a 0 s) i.val
  have r (n : ℕ) : ∀ w : Fin m, w.val = n → i ≤ w →
      bearing (turn a 0 (turnTail i s)) w.val = z*z*conj (bearing (turn a 0 s) w.val) := by
    intro w q d
    induction n generalizing w with
    | zero =>
      rw [show w = i from Fin.ext (by omega)]
      unfold z
      rw [same_before (s:=turnTail i s) (r:=s) (fun p e => if_pos e) (le_refl i),
        mul_assoc,Complex.mul_conj,bearing_unit (feasible_zero a),Complex.ofReal_one,mul_one]
    | succ n ih =>
      by_cases b : w = i
      · subst w
        unfold z
        rw [same_before (s:=turnTail i s) (r:=s) (fun p e => if_pos e) (le_refl i),
          mul_assoc,Complex.mul_conj,bearing_unit (feasible_zero a),Complex.ofReal_one,mul_one]
      let j : Fin m := ⟨n,by omega⟩
      have g : i ≤ j := by change i.val ≤ n;omega
      have f : w.val = j.val+1 := q
      rw [bearing_link _ f,bearing_link s f,ih j rfl g,map_mul,mul_assoc,turnTail,
        if_neg (not_lt_of_ge g),twist_conj]
  exact r k.val k rfl h

lemma reflect_vec {z : ℂ} (w : ℂ) (hz : Complex.normSq z = 1) (ε : ℝ) :
    sweep (unitVec 0 z) ε 1 (unitVec 0 w) = unitVec 0 (z*z*conj w) := by
  rw [sweep_half,dot_xyz]
  rw [Complex.normSq_apply] at hz
  have h : horizontal 0 = 1 := by simp [horizontal]
  ext k
  fin_cases k
  · change 2*(horizontal 0*w.re*(horizontal 0*z.re)+horizontal 0*w.im*(horizontal 0*z.im)+0*0)*
      (horizontal 0*z.re)-horizontal 0*w.re = horizontal 0*(z*z*conj w).re
    simp only [h,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination w.re*hz
  · change 2*(horizontal 0*w.re*(horizontal 0*z.re)+horizontal 0*w.im*(horizontal 0*z.im)+0*0)*
      (horizontal 0*z.im)-horizontal 0*w.im = horizontal 0*(z*z*conj w).im
    simp only [h,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination w.im*hz
  simp [unitVec]

lemma open_zero (v : Fin (m+1) → E3) (i : Fin m) (u : E3) (ε : ℝ) :
    opening v i u ε 0 = v := by
  funext k
  simp [opening,sweep_zero,hinge,center]

lemma open_half (l : Fin m → ℝ) (a : ℕ → ℝ) (s : Fin m → Bool) (i : Fin m) (ε : ℝ) :
    opening (draw l a 0 s) i (direction a 0 s i) ε 1 = draw l a 0 (turnTail i s) := by
  apply same_sides
  · rw [opening,first_part _ _ (by simp)]
    simp [center,draw,integral]
  intro k
  rw [opening,hinge_step,side,side,step_draw,step_draw,map_smul]
  by_cases b : k ≤ i
  · rw [if_pos b,LinearMap.id_apply,direction,direction,
      same_before (s:=turnTail i s) (r:=s) (fun p h => if_pos h) b]
  rw [if_neg b]
  simp only [direction,Pi.zero_apply,reflect_vec _ (bearing_unit (feasible_zero a) s i.val),
    reflected_bearing a s (lt_of_not_ge b).le]

end
end ChainLift

/- EdgePoints -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Matrix Topology
open Fold
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

variable {ε t : ℝ} {u : E3}
def pointOn (v : Fin (m+1) → E3) (i : Fin m) (r : unitInterval) :=
  v i.castSucc + (r:ℝ) • (v i.succ - v i.castSucc)

lemma point_mem (v : Fin (m+1) → E3) (i : Fin m) (r : unitInterval) :
    pointOn v i r ∈ edge v i := by
  rw [edge,segment_eq_image']
  exact ⟨r,r.property,rfl⟩

lemma point_eq {p : E3} (h : p ∈ edge v i) : ∃ r, pointOn v i r = p := by
  obtain ⟨a,b,c⟩ := on_line h
  exact ⟨⟨a,b⟩,c⟩

lemma point_cont {X : Type*} [TopologicalSpace X] {V : X → Fin (m+1) → E3}
    {R : X → unitInterval} (h : Continuous V) (k : Continuous R) (i : Fin m) :
    Continuous (fun t => pointOn (V t) i (R t)) := by
  exact (continuous_pi_iff.mp h i.castSucc).add
    ((continuous_subtype_val.comp k).smul
      ((continuous_pi_iff.mp h i.succ).sub (continuous_pi_iff.mp h i.castSucc)))

lemma point_level (flat : ∀ k, v k 2 = 0) (i : Fin m) (r : unitInterval) :
    pointOn v i r 2 = 0 := by simp [pointOn,flat]

lemma point_low (ml : ∀ k, 0 < l k) (lo : 0 < x) (a : ℕ → ℝ) (s : Fin m → Bool)
    (e : i.val+1 < j.val) (b c : unitInterval) :
    pointOn (draw l a (evenH m x) s) i b 2 < pointOn (draw l a (evenH m x) s) j c 2 := by
  exact after (point_mem _ _ c)
    (before (point_mem _ _ b) (swing_strict ml s a lo (by simp;omega))
      (swing_strict ml s a lo (by simp;omega)))
    (before (point_mem _ _ b) (swing_strict ml s a lo (by simp;omega))
      (swing_strict ml s a lo (by simp;omega)))

lemma point_front {k : Fin m} (b : k ≤ i) (r : unitInterval) :
    pointOn (opening v i u ε t) k r = pointOn v k r := by
  rw [pointOn,opening,first_part _ _ (by simp;omega),first_part _ _ (by simp;omega)]
  simp [pointOn,center]

lemma point_back {k : Fin m} (b : i < k) (r : unitInterval) :
    pointOn (opening v i u ε t) k r =
      sweep u ε t (pointOn v k r - v i.succ)+v i.succ := by
  rw [pointOn,opening,last_part _ _ (by simp;omega),last_part _ _ (by simp;omega),
    center,center,pointOn]
  rw [add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right,add_sub_right_comm,
    map_add,map_smul]
  abel

lemma sweep_dot {u : E3} (h : ‖u‖ = 1) (v : E3) (ε t : ℝ) :
    ⟪u,sweep u ε t v⟫ = ⟪u,v⟫ := by
  simp only [sweep,axial,LinearMap.coe_mk,AddHom.coe_mk,inner_add_right,real_inner_smul_right,
    (perp_orth u v).1,real_inner_self_eq_norm_sq,h,real_inner_comm u v]
  ring

lemma open_valid {h : Fin m → ℝ} (ml : ∀ k, 0 < l k) (p : proper m a) (ok : safe l a h)
    (e : j.val = i.val+1) (se : ε^2 = 1) (q : t ∈ unitInterval)
    (cross : ∀ k n : Fin m, k ≤ i → i < n → k.val+1 < n.val →
      ∀ b c : unitInterval, pointOn (draw l a h s) k b ≠
        sweep (direction a h s i) ε t (pointOn (draw l a h s) n c - draw l a h s i.succ)
          + draw l a h s i.succ) :
    opening (draw l a h s) i (direction a h s i) ε t ∈ configurations l a := by
  have r := length_ok ok.1 s i
  have u : keeps LinearMap.id := fun _ => rfl
  have v' := sweep_unit r se q
  refine hinge_valid (draw_valid ml p ok s) p u v' e (hinge_angle ml p e u v' ok.1
    ((sweep_dot r _ _ _).trans (dot_ok ok.1 s i j e))) ?_
  intro k n f g w
  apply Set.disjoint_left.mpr
  intro z a' b'
  obtain ⟨b,hb⟩ := point_eq a'
  obtain ⟨c,hc⟩ := point_eq b'
  apply cross k n f g w b c
  exact (point_front f b).symm.trans ((hb.trans hc.symm).trans (point_back g c))

end
end ChainLift

/- Overlap -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Matrix Topology
open Fold
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

variable {ε t : ℝ} {u : E3}

def on_one_side (v : Fin (m+1) → E3) (i : Fin m) (u : E3) (ε : ℝ) :=
  ∀ k n : Fin m, k ≤ i → i < n → k.val+1 < n.val →
    ∀ X ∈ edge v k ∩ edge v n, 0 < ε*perp u (X-v i.succ) 2

lemma clear_or_rate (hu : ‖u‖ = 1) (hor : u 2 = 0) (flat : ∀ k, v k 2 = 0)
    (e : ε^2 = 1) (q : t ∈ unitInterval)
    (top : opening v i u ε 1 ∈ configurations l a) (h : on_one_side v i u ε)
    (k n : Fin m) (f : k ≤ i) (g : i < n) (w : k.val+1 < n.val)
    (b c : unitInterval) :
    pointOn v k b ≠ sweep u ε t (pointOn v n c-v i.succ)+v i.succ ∨
      0 < rateAt u (pointOn v n c-v i.succ) ε t := by
  apply or_iff_not_imp_right.mpr
  intro z r
  have bad : pointOn v k b ≠ sweep u ε 1 (pointOn v n c-v i.succ)+v i.succ := by
    intro y
    have d := (point_front (v:=v) (ε:=ε) (u:=u) (t:=1) f b).trans
      (y.trans (point_back g c).symm)
    exact Set.disjoint_left.mp (top.2.2.2 k n w)
      (d ▸ point_mem (opening v i u ε 1) k b : pointOn (opening v i u ε 1) n c ∈
        edge (opening v i u ε 1) k) (point_mem _ _ c)
  rcases q.1.eq_or_lt with y|y
  · subst t
    rw [sweep_zero,LinearMap.id_apply,sub_add_cancel] at r
    have o := h k n f g w _ ⟨r ▸ point_mem v k b,point_mem v n c⟩
    exact z (by simpa [rateAt,horizontal] using o)
  rcases q.2.eq_or_lt with a'|a'
  · exact bad (a' ▸ r)
  have x0 : (pointOn v n c-v i.succ) 2 = 0 := by rw [PiLp.sub_apply,point_level flat,flat,sub_zero]
  have x1 : sweep u ε t (pointOn v n c-v i.succ) 2 = 0 := by
    have r' := congrArg (fun v : E3 => v 2) r
    dsimp only at r'
    rwa [PiLp.add_apply,flat,add_zero,point_level flat,eq_comm] at r'
  obtain ⟨v1,v2⟩ := level_fixed hu e hor x0 y a' x1
  rw [v1] at r
  exact bad (by rw [v2];exact r)

lemma compact_positive {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {A B : X × Y → E3} {D : X × Y → ℝ} {x : X} (c : Continuous A)
    (d : Continuous B) (k : Continuous D)
    (h : ∀ y, A (x,y) ≠ B (x,y) ∨ 0 < D (x,y)) :
    ∀ᶠ t in 𝓝 x, ∀ y, A (t,y) ≠ B (t,y) ∨ 0 < D (t,y) := by
  have o : IsOpen {z | A z ≠ B z ∨ 0 < D z} :=
    (isOpen_ne_fun c d).union (isOpen_lt continuous_const k)
  have p := isClosedMap_fst_of_compactSpace _ o.isClosed_compl
  apply (p.isOpen_compl.eventually_mem (x:=x) ?_).mono
  · intro a ha b
    by_contra f
    exact ha ⟨(a,b),f,rfl⟩
  rintro ⟨⟨a,b⟩,j,rfl⟩
  exact j (h b)

abbrev Markers := unitInterval × unitInterval × unitInterval

lemma near_clear {V : unitInterval → Fin (m+1) → E3} {U : unitInterval → E3}
    (d : Continuous V) (c : Continuous U) (hu : ‖U 0‖ = 1) (hor : U 0 2 = 0)
    (flat : ∀ k, V 0 k 2 = 0) (e : ε^2=1)
    (top : opening (V 0) i (U 0) ε 1 ∈ configurations l a)
    (h : on_one_side (V 0) i (U 0) ε)
    (k n : Fin m) (f : k ≤ i) (g : i < n) (w : k.val+1 < n.val) :
    ∀ᶠ x in 𝓝 (0:unitInterval), ∀ t b r : unitInterval,
      pointOn (V x) k b ≠ sweep (U x) ε t (pointOn (V x) n r-V x i.succ)+V x i.succ ∨
        0 < rateAt (U x) (pointOn (V x) n r-V x i.succ) ε t := by
  have a' : Continuous (fun m : unitInterval × Markers => pointOn (V m.1) k m.2.2.1) :=
    point_cont (d.comp continuous_fst) (by fun_prop) _
  have b' : Continuous (fun m : unitInterval × Markers => V m.1 i.succ) :=
    (continuous_pi_iff.mp d _).comp continuous_fst
  have z : Continuous (fun m : unitInterval × Markers => pointOn (V m.1) n m.2.2.2-V m.1 i.succ) :=
    (point_cont (d.comp continuous_fst) (by fun_prop) _).sub b'
  have t' : Continuous (fun m : unitInterval × Markers => (m.2.1:ℝ)) := by fun_prop
  have y := compact_positive (x:=(0:unitInterval)) a'
    ((cont_sweep (c.comp continuous_fst) z t' ε).add b') (cont_rate (c.comp continuous_fst) z t' ε)
    (fun p => clear_or_rate hu hor flat e p.1.property top h k n f g w p.2.1 p.2.2)
  exact y.mono fun _ s t b r => s (t,b,r)

end
end ChainLift

/- Thin -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Matrix Topology
open Fold
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

variable {ε : ℝ}

lemma cont_opening {X : Type*} [TopologicalSpace X] {V : X → Fin (m+1) → E3}
    {U : X → E3} {T : X → ℝ} (c : Continuous V) (d : Continuous U) (e : Continuous T)
    (i : Fin m) (ε : ℝ) : Continuous (fun x => opening (V x) i (U x) ε (T x)) := by
  apply continuous_pi_iff.mpr
  intro k
  by_cases h : k.val ≤ i.val
  · simp only [opening,hinge,if_pos h,center,LinearMap.id_apply,sub_add_cancel]
    exact continuous_pi_iff.mp c k
  simp only [opening,hinge,if_neg h,center]
  have p := continuous_pi_iff.mp c i.succ
  exact (cont_sweep d ((continuous_pi_iff.mp c k).sub p) e ε).add p

lemma small_interval {P : unitInterval → Prop} (h : ∀ᶠ t in 𝓝 (0:unitInterval), P t) :
    ∃ δ : unitInterval, 0 < (δ:ℝ) ∧ ∀ t : unitInterval, (t:ℝ) ≤ δ → P t := by
  obtain ⟨r,hr,f⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨⟨min (r/2) 1,le_min (half_pos hr).le zero_le_one,min_le_right _ _⟩,
    lt_min (half_pos hr) zero_lt_one,?_⟩
  intro t u
  apply f
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
  change |(t:ℝ) - 0| < r
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact (u.trans (min_le_left _ _)).trans_lt (half_lt_self hr)

lemma small_spins (ml : ∀ k, 0 < l k) (p : proper m a)
    (pos : 0 < x) (ev : ∀ t ∈ unitInterval, feasible a (evenH m (t*x)))
    (e : j.val = i.val+1) (se : ε^2 = 1)
    (endp : draw l a 0 (turnTail i s) ∈ configurations l a)
    (h : on_one_side (draw l a 0 s) i (direction a 0 s i) ε) :
    ∃ δ : unitInterval, 0 < (δ:ℝ) ∧ ∀ t : unitInterval, (t:ℝ) ≤ δ → 0 < (t:ℝ) →
      ∀ r : unitInterval, opening (draw l a (evenH m (t*x)) s) i
        (direction a (evenH m (t*x)) s i) ε r ∈ configurations l a := by
  let V := fun t : unitInterval => draw l a (evenH m (t*x)) s
  let U := fun t : unitInterval => direction a (evenH m (t*x)) s i
  have z (k : Fin m) : ContinuousOn (fun t => evenH m (t*x) k) unitInterval := by
    unfold evenH;fun_prop
  have cv : Continuous V := continuousOn_iff_continuous_domRestrict.mp (continuous_draw ev z s)
  have cu : Continuous U := continuousOn_iff_continuous_domRestrict.mp
    (continuous_vec (z i) (continuous_bearing ev z s i.val))
  have a0 : V 0 = draw l a 0 s := by simp [V];rfl
  have b0 : U 0 = direction a 0 s i := by simp [U];rfl
  have top : opening (V 0) i (U 0) ε 1 ∈ configurations l a := by
    rw [a0,b0,open_half]
    exact endp
  have F : ∀ k, V 0 k 2 = 0 := by intro k;rw [a0];simp [draw_height,total]
  have Q : ‖U 0‖ = 1 := by rw [b0];exact length_ok (feasible_zero a) _ _
  have Q' : U 0 2 = 0 := by rw [b0];rfl
  have B : on_one_side (V 0) i (U 0) ε := by rwa [a0,b0]
  have w : ∀ᶠ t in 𝓝 (0:unitInterval), ∀ k n : Fin m,
      k ≤ i → i < n → k.val+1 < n.val → ∀ r b c : unitInterval,
      pointOn (V t) k b ≠ sweep (U t) ε r (pointOn (V t) n c-V t i.succ)+V t i.succ ∨
        0 < rateAt (U t) (pointOn (V t) n c-V t i.succ) ε r := by
    apply Filter.eventually_all.mpr
    intro k
    apply Filter.eventually_all.mpr
    intro n
    by_cases d : k ≤ i ∧ i < n ∧ k.val+1 < n.val
    · exact (near_clear cv cu Q Q' F se top B k n d.1 d.2.1 d.2.2).mono
        (fun _ r _ _ _ => r)
    exact Filter.Eventually.of_forall fun _ f g v' => (d ⟨f,g,v'⟩).elim
  obtain ⟨δ,dδ,H⟩ := small_interval w
  refine ⟨δ,dδ,?_⟩
  intro t td ht r
  have pos' := mul_pos ht pos
  have ok : safe l a (evenH m (t*x)) := ⟨ev t t.property,free_positive ml (fun _ => pos')⟩
  apply open_valid ml p ok e se r.property
  intro k n f g q b c
  rcases H t td k n f g q r b c with y|y
  · exact y
  have o : pointOn (V t) k b 2 < pointOn (V t) n c 2 := point_low ml pos' a s q b c
  intro l'
  have hi : pointOn (V t) k b 2 = (sweep (U t) ε r (pointOn (V t) n c-V t i.succ)+V t i.succ) 2 :=
    congrArg (fun v : E3 => v 2) l'
  rw [PiLp.add_apply,sweep_height,PiLp.sub_apply] at hi
  linarith only [hi,o,mul_nonneg r.property.1 y.le]

end
end ChainLift

/- SpinLift -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace Matrix Topology
open Fold
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {s r : Fin m → Bool}
    {i j : Fin m} {x y : ℝ} {v w : Fin (m+1) → E3}

variable {ε : ℝ}

lemma unit_path {W : unitInterval → Fin (m+1) → E3}
    (h : Continuous W) (p : W 0 = v) (q : W 1 = w)
    (e : ∀ t, W t ∈ configurations l a) : JoinedIn (configurations l a) v w :=
  ⟨⟨⟨W,h⟩,p,q⟩,e⟩

/-- A flat half-turn may create a crossing diagram. When all contacts between
the two parts occur on the same side, the turn can finish in the raised code. -/
theorem spin_lift (ml : ∀ k, 0 < l k) (p : proper m a) {g : Fin m → ℝ}
    (ok : safe l a g) (e : j.val = i.val+1) (se : ε^2 = 1)
    (endp : draw l a 0 (turnTail i s) ∈ configurations l a)
    (h : on_one_side (draw l a 0 s) i (direction a 0 s i) ε) :
    JoinedIn (configurations l a) (draw l a 0 (turnTail i s)) (draw l a g s) := by
  obtain ⟨x,pos,ev⟩ := even_feasible p
  obtain ⟨δ,dδ,H⟩ := small_spins ml p pos ev e se endp h
  let V := fun t : unitInterval => draw l a (evenH m (t*x)) s
  let U := fun t : unitInterval => direction a (evenH m (t*x)) s i
  have z (k : Fin m) : ContinuousOn (fun t => evenH m (t*x) k) unitInterval := by
    unfold evenH;fun_prop
  have cv : Continuous V := continuousOn_iff_continuous_domRestrict.mp (continuous_draw ev z s)
  have cu : Continuous U := continuousOn_iff_continuous_domRestrict.mp
    (continuous_vec (z i) (continuous_bearing ev z s i.val))
  have a0 : V 0 = draw l a 0 s := by simp [V];rfl
  have b0 : U 0 = direction a 0 s i := by simp [U];rfl
  have first : JoinedIn (configurations l a) (draw l a 0 (turnTail i s))
      (opening (V δ) i (U δ) ε 1) := by
    have c : Continuous (fun t : unitInterval => t*δ) := by fun_prop
    apply unit_path (cont_opening (cv.comp c) (cu.comp c) (continuous_const (y:=(1:ℝ))) i ε)
    · simp only [Function.comp_apply,zero_mul,a0,b0,open_half]
    · simp
    intro t
    by_cases d : (t:ℝ) = 0
    · have r : t = 0 := Subtype.ext d
      simpa only [Function.comp_apply,r,zero_mul,a0,b0,open_half] using endp
    exact H (t*δ) (mul_le_of_le_one_left δ.property.1 t.property.2)
      (mul_pos (t.property.1.lt_of_ne (Ne.symm d)) dδ) 1
  have second : JoinedIn (configurations l a) (V δ) (opening (V δ) i (U δ) ε 1) := by
    refine unit_path (cont_opening (V:=fun _ : unitInterval => V δ) (U:=fun _ => U δ)
      continuous_const continuous_const continuous_subtype_val i ε) ?_ rfl (H δ le_rfl dδ)
    exact open_zero _ _ _ _
  have u : safe l a (evenH m (δ*x)) := ⟨ev δ δ.property,
    free_positive ml (fun _ => mul_pos dδ pos)⟩
  exact first.trans (second.symm.trans (walk ml p u.1 (Or.inl u.2) ok s (draw_valid ml p u s)))

theorem spin_bridge (ml : ∀ k, 0 < l k) (p : proper m a)
    (e : j.val = i.val+1) (se : ε^2 = 1)
    (endp : draw l a 0 (turnTail i s) ∈ configurations l a)
    (h : on_one_side (draw l a 0 s) i (direction a 0 s i) ε)
    (k n : Fin m) (u : k < i) (b : i ≤ n) : bridge l a k n := by
  obtain ⟨g,ok⟩ := get_safe ml p
  have top := walk ml p (feasible_zero a) (Or.inr rfl) ok (turnTail i s) endp
  have step := spin_lift ml p ok e se endp h
  apply different_pair ok _ (top.symm.trans step)
  simp only [turnTail,if_pos u,if_neg (not_lt_of_ge b)]
  cases s k <;> cases s n <;> simp

theorem six_spin {L : Fin 6 → ℝ} {i : Fin 6} {q : Fin 6 → Bool}
    (ml : ∀ k, 0 < L k) (p : proper 6 a)
    (mid : i = 2 ∨ i = 3) (se : ε^2 = 1)
    (endp : draw L a 0 (turnTail i q) ∈ configurations L a)
    (h : on_one_side (draw L a 0 q) i (direction a 0 q i) ε) :
    connects L a := by
  apply six_edges ml p
  intro _
  rcases mid with rfl|rfl
  · exact spin_bridge (j:=3) ml p rfl se endp h 1 3 (by decide) (by decide)
  exact spin_bridge (j:=4) ml p rfl se endp h 1 3 (by decide) (by decide)

end
end ChainLift

#print axioms ChainLift.clear
#print axioms ChainLift.ready
#print axioms ChainLift.feasible.blend_ok
#print axioms ChainLift.free.blend_ok
#print axioms ChainLift.get_safe
#print axioms ChainLift.draw_correct
#print axioms ChainLift.draw_valid
#print axioms ChainLift.continuous_draw
#print axioms ChainLift.walk
#print axioms ChainLift.join_codes
#print axioms ChainLift.congruent_path
#print axioms ChainLift.encode
#print axioms ChainLift.mirror_move
#print axioms ChainLift.one_exception
#print axioms ChainLift.gate_witness
#print axioms ChainLift.tilt_dot
#print axioms ChainLift.tilt_goal
#print axioms ChainLift.swing_end
#print axioms ChainLift.swing_ok
#print axioms ChainLift.swing_disjoint
#print axioms ChainLift.swing_path
#print axioms ChainLift.flip_pivot
#print axioms ChainLift.positive_lift
#print axioms ChainLift.prepare
#print axioms ChainLift.prepare_left
#print axioms ChainLift.switch_suffices
#print axioms ChainLift.support_suffices
#print axioms ChainLift.greedy
#print axioms ChainLift.greedy_backs
#print axioms ChainLift.acute_support
#print axioms ChainLift.forward_chain
#print axioms ChainLift.acute_chain
#print axioms ChainLift.unit_acute
#print axioms ChainLift.Fold.orthogonal_sum
#print axioms ChainLift.Fold.contrast_ne
#print axioms ChainLift.Fold.forced_turn
#print axioms ChainLift.Fold.in_plane
#print axioms ChainLift.Fold.face_valid
#print axioms ChainLift.Fold.endpoints_joined
#print axioms ChainLift.Fold.escape
#print axioms ChainLift.turn_view
#print axioms ChainLift.other_path
#print axioms ChainLift.look_back
#print axioms ChainLift.switch_reverse
#print axioms ChainLift.by_left
#print axioms ChainLift.by_right
#print axioms ChainLift.omit_one
#print axioms ChainLift.blockers
#print axioms ChainLift.two_sided
#print axioms ChainLift.peaked
#print axioms ChainLift.consecutive
#print axioms ChainLift.short_gap
#print axioms ChainLift.five_or_less
#print axioms ChainLift.hinge_valid
#print axioms ChainLift.hinge_clear
#print axioms ChainLift.phase_unit
#print axioms ChainLift.phase_dot
#print axioms ChainLift.join_start
#print axioms ChainLift.hinge_angle
#print axioms ChainLift.join_valid
#print axioms ChainLift.stop_zero
#print axioms ChainLift.continuous_join
#print axioms ChainLift.path_pair
#print axioms ChainLift.Incline.rigid
#print axioms ChainLift.Incline.lift
#print axioms ChainLift.Incline.upper
#print axioms ChainLift.front_join
#print axioms ChainLift.near_front
#print axioms ChainLift.bilateral
#print axioms ChainLift.bilateral_switch
#print axioms ChainLift.bridge_tilt
#print axioms ChainLift.bridge_flat
#print axioms ChainLift.to_relative
#print axioms ChainLift.two_turns
#print axioms ChainLift.six_edges
#print axioms ChainLift.six_tilt
#print axioms ChainLift.six_motion
#print axioms ChainLift.axial_unit
#print axioms ChainLift.sweep_height
#print axioms ChainLift.sweep_unit
#print axioms ChainLift.level_fixed
#print axioms ChainLift.reflected_bearing
#print axioms ChainLift.open_half
#print axioms ChainLift.point_low
#print axioms ChainLift.open_valid
#print axioms ChainLift.clear_or_rate
#print axioms ChainLift.compact_positive
#print axioms ChainLift.near_clear
#print axioms ChainLift.small_spins
#print axioms ChainLift.spin_lift
#print axioms ChainLift.spin_bridge
#print axioms ChainLift.six_spin
