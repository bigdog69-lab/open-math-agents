import Mathlib

-- Credit: @bigdog69-lab
-- Source: https://erikdemaine.org/papers/Flat2Flat_ISAAC2002/paper.pdf
-- Source: https://lefttosolve.com/chemistry/p/fixed-angle-ring-nonacute-flat-connected
-- The problem definitions below come from the Apache-licensed statement
-- by @nlhoahiep on Left to Solve. We omit the conjecture declaration.
-- We thank @brownjasonlee for the nontrivial eight-edge example in
-- the project desk notes, a special case of Four.family.

/-!
# A test for motions between two flat rings

* Frame.sweep proves a sufficient criterion with a specific path.
* sharp gives the exact interior collision test for two labels.
* Shared.shared_projection includes all pairs with a common projection.
* Four.family gives an infinite family without any such projection and
  checks both endpoints, all angles, lengths, separation and the motion.
* Corner.ring_iff characterizes which pairs of plane drawings permit
  an independent pair of directions for the local length tests.
* Corner.ring_path connects the criterion to Frame.sweep. A separate
  check for collisions is still needed.
* Schedule.by_blocks permits a different projection for each strongly
  connected class in the graph of dependencies between edge changes.
* congruent_path permits arbitrary congruent placements of each endpoint.
* RingDivision.reduce reduces the general question to two remaining cases.
  RingDivision.H1 and RingDivision.H2 are hypotheses, still open.

The final audit statements can be removed without changing any proof.
-/

namespace OMA.S_fixed_angle_ring_nonacute_flat_connected

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The edge `[v_i, v_{i+1}]`. -/
def edge {m : ℕ} (v : Fin m → E3) (i : Fin m) : Set E3 :=
  segment ℝ (v i) (v (finRotate m i))

/-- A configuration of the closed chain: lengths and angles are right, adjacent edges share only their common vertex and
non-adjacent edges are disjoint. -/
def IsConfiguration {m : ℕ} (l a : Fin m → ℝ) (v : Fin m → E3) : Prop :=
  (∀ i, dist (v i) (v (finRotate m i)) = l i) ∧
    (∀ i, EuclideanGeometry.angle (v ((finRotate m).symm i)) (v i) (v (finRotate m i)) = a i) ∧
    (∀ i j, finRotate m i = j → edge v i ∩ edge v j ⊆ {v j}) ∧
    ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i → Disjoint (edge v i) (edge v j)

/-- The configuration space. -/
def configurations {m : ℕ} (l a : Fin m → ℝ) : Set (Fin m → E3) :=
  {v | IsConfiguration l a v}

/-- A flat state: all vertices lie in a plane. -/
def IsFlat {k : ℕ} (v : Fin k → E3) : Prop :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ 2

end OMA.S_fixed_angle_ring_nonacute_flat_connected

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

abbrev Mark := Fin 4 → ℝ

def mix (s a b : ℝ) : ℝ := (1-s)*a+s*b

@[simp] lemma mix_zero (a b : ℝ) : mix 0 a b = a := by simp [mix]
@[simp] lemma mix_one (a b : ℝ) : mix 1 a b = b := by simp [mix]

lemma mix_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < mix s a b := by
  obtain ⟨l,r⟩ := hs
  unfold mix
  rcases eq_or_lt_of_le l with h|h
  · rw [← h]
    simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr r) ha.le) (mul_pos h hb)

structure Frame where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Frame

variable (f : Frame)

def L := f.a^2+f.b^2
def R := f.c^2+f.d^2
def gap := (f.a-f.c)^2+(f.b-f.d)^2

structure Good : Prop where
  left : 0 < f.L
  right : 0 < f.R
  sep : 0 < f.gap

def D (s : ℝ) := mix s f.L f.R
def X (s : ℝ) := mix s f.a f.c
def Y (s : ℝ) := mix s f.b f.d
def Z (s : ℝ) := Real.sqrt (s*(1-s)*f.gap)

def height (s : ℝ) (x : Mark) := mix s (x 2) (x 3) / f.D s

def place (s : ℝ) (x : Mark) : E3 :=
  !₂[x 0 + f.X s * f.height s x,
     x 1 + f.Y s * f.height s x,
     f.Z s * f.height s x]

variable {f} {s : ℝ}

lemma denom (h : f.Good) (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 < f.D s :=
  mix_pos h.left h.right hs

lemma raised (h : f.Good) (hs : s ∈ Set.Ioo (0:ℝ) 1) : 0 < f.Z s :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) h.sep)

lemma sphere (h : f.Good) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    f.X s ^ 2 + f.Y s ^ 2 + f.Z s ^ 2 = f.D s := by
  unfold Z
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) h.sep.le)]
  unfold X Y D gap L R mix
  ring

lemma track (h : f.Good) (x : Mark) : ContinuousOn (fun t => f.place t x) (Set.Icc (0:ℝ) 1) := by
  have den : ∀ t ∈ Set.Icc (0:ℝ) 1, f.D t ≠ 0 := fun _ ht => (denom h ht).ne'
  have u : ContinuousOn (fun t => f.height t x) (Set.Icc (0:ℝ) 1) := by
    apply ContinuousOn.div _ _ den
    · unfold mix
      fun_prop
    · unfold D mix
      fun_prop
  have a : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) := PiLp.continuous_toLp _ _
  have b : ContinuousOn (fun t => ![x 0 + f.X t * f.height t x, x 1 + f.Y t * f.height t x,
      f.Z t * f.height t x]) (Set.Icc (0:ℝ) 1) := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · change ContinuousOn (fun t => x 0 + f.X t * f.height t x) _
      unfold X mix
      fun_prop
    · change ContinuousOn (fun t => x 1 + f.Y t * f.height t x) _
      unfold Y mix
      fun_prop
    · change ContinuousOn (fun t => f.Z t * f.height t x) _
      unfold Z
      fun_prop
  exact a.comp_continuousOn b

end Frame
end
end RingSweep

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

lemma chart_sq (x y z a b c : ℝ) :
    dist (!₂[x,y,z] : E3) (!₂[a,b,c] : E3) ^ 2 = (x-a)^2+(y-b)^2+(z-c)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  rfl

namespace Frame

variable {f : Frame} {s : ℝ}

lemma distance_core (u v a b z k x y : ℝ)
    (h : a^2+b^2+z^2=k) (n : k ≠ 0) :
    k*((u+a*x/k - a*y/k)^2+(v+b*x/k-b*y/k)^2+(z*x/k-z*y/k)^2 - (u^2+v^2)) =
    (x-y)*(x-y + 2*(u*a+v*b)) := by
  field_simp
  linear_combination (x-y)^2 * h

def flatSq (x y : Mark) := (x 0-y 0)^2+(x 1-y 1)^2
def P (s : ℝ) (x y : Mark) := mix s (x 2-y 2) (x 3-y 3)
def W (f : Frame) (s : ℝ) (x y : Mark) :=
  P s x y + 2*((x 0-y 0)*f.X s + (x 1-y 1)*f.Y s)

lemma metric (h : f.Good) (hs : s ∈ Set.Icc (0:ℝ) 1) (x y : Mark) :
    f.D s * (dist (f.place s x) (f.place s y)^2 - flatSq x y) = P s x y * f.W s x y := by
  unfold place
  rw [chart_sq]
  unfold height flatSq W P
  have r := distance_core (x 0-y 0) (x 1-y 1) _ _ _ _
    (mix s (x 2) (x 3)) (mix s (y 2) (y 3)) (sphere h hs) (denom h hs).ne'
  rw [show mix s (x 2-y 2) (x 3-y 3) = mix s (x 2) (x 3) - mix s (y 2) (y 3) by
    unfold mix; ring]
  convert r using 1
  ring

lemma metric_step (f : Frame) (s : ℝ) (x y : Mark) :
    P s x y * f.W s x y =
    mix s (P 0 x y * f.W 0 x y) (P 1 x y * f.W 1 x y)
    - s*(1-s)*((P 1 x y - P 0 x y)*(f.W 1 x y-f.W 0 x y)) := by
  unfold W P X Y mix
  ring

def fixed (f : Frame) (x y : Mark) : Prop :=
  P 1 x y = P 0 x y ∨ f.W 1 x y = f.W 0 x y

lemma blend (f : Frame) (s r : ℝ) : mix s (f.D 0*r) (f.D 1*r) = f.D s*r := by
  simp only [D,mix_zero,mix_one]
  unfold mix
  ring

lemma all_times (h : f.Good) (hs : s ∈ Set.Icc (0:ℝ) 1) {x y : Mark}
    (ends : dist (f.place 1 x) (f.place 1 y) = dist (f.place 0 x) (f.place 0 y))
    (bar : f.fixed x y) :
    dist (f.place s x) (f.place s y) = dist (f.place 0 x) (f.place 0 y) := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have z : (P 1 x y - P 0 x y)*(f.W 1 x y-f.W 0 x y) = 0 :=
    bar.elim (fun e => mul_eq_zero.mpr (.inl (sub_eq_zero.mpr e)))
      (fun e => mul_eq_zero.mpr (.inr (sub_eq_zero.mpr e)))
  have a := metric h hs x y
  rw [metric_step,z,mul_zero,sub_zero,← metric h h0,← metric h h1,ends,blend] at a
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    (sub_left_inj.mp (mul_left_cancel₀ (denom h hs).ne' a))

lemma middle (h : f.Good) {x y : Mark}
    (ends : dist (f.place 1 x) (f.place 1 y) = dist (f.place 0 x) (f.place 0 y))
    (mid : dist (f.place (1/2) x) (f.place (1/2) y) = dist (f.place 0 x) (f.place 0 y)) :
    f.fixed x y := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have a := metric h (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) x y
  rw [metric_step,← metric h h0,← metric h h1,ends,mid,blend] at a
  have z : (P 1 x y - P 0 x y)*(f.W 1 x y-f.W 0 x y) = 0 := by linarith only [a]
  exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp

end Frame
end
end RingSweep

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

variable {m : ℕ} {s : ℝ}

def along (a b : Mark) (t : ℝ) : Mark := fun i => mix t (a i) (b i)
def wire (v : Fin m → Mark) (i : Fin m) (t : ℝ) :=
  along (v i) (v (finRotate m i)) t

def ordered (x y : Mark) : Prop :=
  x 0 = y 0 → x 1 = y 1 → 0 ≤ (x 2-y 2)*(x 3-y 3)

def clean (v : Fin m → Mark) : Prop :=
  ∀ (i j : Fin m) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
  ∀ (u : ℝ), u ∈ Set.Icc (0:ℝ) 1 → ordered (wire v i t) (wire v j u)

lemma mix_cancel {a b c d : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (p : 0 ≤ (a-c)*(b-d)) (h : mix s a b = mix s c d) : a = c ∧ b = d := by
  have t : (1-s)*(a-c)+s*(b-d)=0 := by unfold mix at h;linarith
  have k : (1-s)*(a-c)^2+s*((a-c)*(b-d)) = 0 := by linear_combination (a-c)*t
  have n : a-c=0 := by
    by_contra ne
    have g := mul_pos (sub_pos.mpr hs.2) (sq_pos_of_ne_zero ne)
    exact (add_pos_of_pos_of_nonneg g (mul_nonneg hs.1.le p)).ne' k
  rw [n,mul_zero,zero_add] at t
  exact ⟨sub_eq_zero.mp n, sub_eq_zero.mp (mul_eq_zero.mp t |>.resolve_left hs.1.ne')⟩

namespace Frame
variable {f : Frame} {x y : Mark}

def atTime (f : Frame) (v : Fin m → Mark) (s : ℝ) := fun i => f.place s (v i)

lemma interior_inj (h : f.Good) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (o : ordered x y) (eq : f.place s x = f.place s y) : x = y := by
  have z : f.Z s * f.height s x = f.Z s * f.height s y := congrArg (fun p : E3 => p 2) eq
  have hx : x 0 + f.X s * f.height s x = y 0 + f.X s * f.height s y :=
    congrArg (fun p : E3 => p 0) eq
  have hy : x 1 + f.Y s * f.height s x = y 1 + f.Y s * f.height s y :=
    congrArg (fun p : E3 => p 1) eq
  have hz := mul_left_cancel₀ (raised h hs).ne' z
  rw [hz] at hx hy
  have a := add_right_cancel hx
  have b := add_right_cancel hy
  have e := (div_left_inj' (denom h (Set.Ioo_subset_Icc_self hs)).ne').mp hz
  have r := mix_cancel hs (o a b) e
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact r.1
  · exact r.2

lemma linear (f : Frame) (s : ℝ) (x y : Mark) (t : ℝ) :
    f.place s (along x y t) = f.place s x + t • (f.place s y - f.place s x) := by
  have a : f.height s (along x y t) = mix t (f.height s x) (f.height s y) := by
    unfold height along mix
    ring
  apply PiLp.ext
  intro i
  fin_cases i
  · change mix t (x 0) (y 0) + f.X s * f.height s (along x y t) =
      x 0 + f.X s * f.height s x + t * (y 0 + f.X s * f.height s y - (x 0 + f.X s * f.height s x))
    rw [a]; unfold mix; ring
  · change mix t (x 1) (y 1) + f.Y s * f.height s (along x y t) =
      x 1 + f.Y s * f.height s x + t * (y 1 + f.Y s * f.height s y - (x 1 + f.Y s * f.height s x))
    rw [a]; unfold mix; ring
  · change f.Z s * f.height s (along x y t) =
      f.Z s * f.height s x + t * (f.Z s * f.height s y - f.Z s * f.height s x)
    rw [a]; unfold mix; ring

lemma on_edge {v : Fin m → Mark} {i : Fin m} {z : E3} :
    z ∈ edge (f.atTime v s) i ↔
    ∃ t ∈ Set.Icc (0:ℝ) 1, f.place s (wire v i t) = z := by
  simp only [edge, segment_eq_image', Set.mem_image, atTime, wire, linear]

end Frame
end
end RingSweep

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

lemma crosses {a b : ℝ} (h : a*b < 0) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, mix t a b = 0 := by
  have n : a-b ≠ 0 := fun e => by
    rw [sub_eq_zero.mp e] at h
    exact (mul_self_nonneg _).not_gt h
  refine ⟨a/(a-b),?_,?_⟩
  · rcases mul_neg_iff.mp h with ⟨p,q⟩|⟨p,q⟩
    · have f : 0 < a-b := by linarith
      exact ⟨div_pos p f,(div_lt_iff₀ f).mpr (by linarith)⟩
    · have f : a-b < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg p f,(div_lt_iff_of_neg f).mpr (by linarith)⟩
  · unfold mix
    field_simp
    ring

/-- A strict reversal gives the exact parameter of a meeting.
No choice of speeds along this particular sweep avoids it. -/
theorem conflict (f : Frame) {x y : Mark} (bad : ¬ordered x y) :
    x ≠ y ∧ ∃ t ∈ Set.Ioo (0:ℝ) 1, f.place t x = f.place t y := by
  have a : x 0 = y 0 := by
    by_contra ne
    exact bad (fun h => (ne h).elim)
  have b : x 1 = y 1 := by
    by_contra ne
    exact bad (fun _ h => (ne h).elim)
  have u : (x 2-y 2)*(x 3-y 3) < 0 := lt_of_not_ge fun h => bad (fun _ _ => h)
  constructor
  · intro t
    subst y
    simp at u
  obtain ⟨t,e,d⟩ := crosses u
  have s : mix t (x 2) (x 3) = mix t (y 2) (y 3) := by
    unfold mix at *
    linarith only [d]
  refine ⟨t,e,?_⟩
  unfold Frame.place Frame.height
  rw [a,b,s]

theorem sharp (f : Frame) (hf : f.Good) {x y : Mark} (n : x ≠ y) :
    ordered x y ↔ ∀ t ∈ Set.Ioo (0:ℝ) 1, f.place t x ≠ f.place t y := by
  constructor
  · exact fun r _ h e => n (Frame.interior_inj hf h r e)
  intro e
  by_contra bad
  obtain ⟨t,h,k⟩ := (conflict f bad).2
  exact e t h k

end
end RingSweep

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected EuclideanGeometry
noncomputable section

variable {m : ℕ} {s : ℝ} {l a : Fin m → ℝ}

lemma match_angles {v w : Fin m → E3} (ml : ∀ i, 0 < l i)
    (hv : v ∈ configurations l a)
    (len : ∀ i, dist (w i) (w (finRotate m i)) = l i)
    (chord : ∀ i, dist (w ((finRotate m).symm i)) (w (finRotate m i)) =
      dist (v ((finRotate m).symm i)) (v (finRotate m i))) (i : Fin m) :
    angle (w ((finRotate m).symm i)) (w i) (w (finRotate m i)) = a i := by
  let j := (finRotate m).symm i
  let k := finRotate m i
  have wj : dist (w j) (w i) = l j := by simpa only [j,Equiv.apply_symm_apply] using len j
  have vj : dist (v j) (v i) = l j := by simpa only [j,Equiv.apply_symm_apply] using hv.1 j
  have a₁ := law_cos (w j) (w i) (w k)
  have a₂ := law_cos (v j) (v i) (v k)
  rw [show dist (w j) (w k) = dist (v j) (v k) from chord i, wj,dist_comm (w k),len i] at a₁
  rw [vj,dist_comm (v k),hv.1 i] at a₂
  rw [← hv.2.1 i]
  apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  have g : 0 < 2 * l j * l i := mul_pos (mul_pos (by norm_num) (ml j)) (ml i)
  apply mul_left_cancel₀ g.ne'
  change 2 * l j * l i * Real.cos (angle (w j) (w i) (w k)) =
    2 * l j * l i * Real.cos (angle (v j) (v i) (v k))
  linarith only [a₁,a₂]

lemma chords_equal {v w : Fin m → E3}
    (hv : v ∈ configurations l a) (hw : w ∈ configurations l a) (i : Fin m) :
    dist (w ((finRotate m).symm i)) (w (finRotate m i)) =
    dist (v ((finRotate m).symm i)) (v (finRotate m i)) := by
  let j := (finRotate m).symm i
  let k := finRotate m i
  have wj : dist (w j) (w i) = l j := by simpa only [j,Equiv.apply_symm_apply] using hw.1 j
  have vj : dist (v j) (v i) = l j := by simpa only [j,Equiv.apply_symm_apply] using hv.1 j
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [sq,sq,law_cos (w j) (w i) (w k),law_cos (v j) (v i) (v k),wj,vj,dist_comm (w k),dist_comm (v k),
    hw.1 i,hv.1 i,hw.2.1 i,hv.2.1 i]

namespace Frame
variable {v : Fin m → Mark} {f : Frame}

def bars (f : Frame) (v : Fin m → Mark) : Prop :=
  ∀ i, f.fixed (v i) (v (finRotate m i)) ∧
      f.fixed (v ((finRotate m).symm i)) (v (finRotate m i))

lemma preserves (h : f.Good) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (cl : clean v) {i j : Fin m} {z : E3} (zi : z ∈ edge (f.atTime v s) i)
    (zj : z ∈ edge (f.atTime v s) j) :
    ∃ y : Mark, f.place s y = z ∧ f.place 0 y ∈ edge (f.atTime v 0) i ∧
      f.place 0 y ∈ edge (f.atTime v 0) j ∧
      ∃ u ∈ Set.Icc (0:ℝ) 1, wire v j u = y := by
  obtain ⟨t,ht,et⟩ := on_edge.mp zi
  obtain ⟨u,hu,eu⟩ := on_edge.mp zj
  have eq := interior_inj h hs (cl i j t ht u hu) (et.trans eu.symm)
  exact ⟨_,eu,on_edge.mpr ⟨t,ht,congrArg _ eq⟩,on_edge.mpr ⟨u,hu,rfl⟩,u,hu,rfl⟩

theorem valid (h : f.Good) (ml : ∀ i, 0 < l i)
    (start : f.atTime v 0 ∈ configurations l a)
    (finish : f.atTime v 1 ∈ configurations l a)
    (b : f.bars v) (cl : clean v) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    f.atTime v s ∈ configurations l a := by
  have hs' := Set.Ioo_subset_Icc_self hs
  have len (i : Fin m) : dist (f.atTime v s i) (f.atTime v s (finRotate m i)) = l i :=
    (all_times h hs' ((finish.1 i).trans (start.1 i).symm) (b i).1).trans (start.1 i)
  have diag (i : Fin m) : dist (f.atTime v s ((finRotate m).symm i))
      (f.atTime v s (finRotate m i)) =
      dist (f.atTime v 0 ((finRotate m).symm i)) (f.atTime v 0 (finRotate m i)) :=
    all_times h hs' (chords_equal start finish i) (b i).2
  refine ⟨len,match_angles ml start len diag,?_,?_⟩
  · intro i j e z hz
    obtain ⟨y,q,yi,yj,u,_,rfl⟩ := preserves h hs cl hz.1 hz.2
    have e0 : f.place 0 (wire v j u) = f.atTime v 0 j :=
      start.2.2.1 i j e ⟨yi,yj⟩
    have np : f.atTime v 0 (finRotate m j) ≠ f.atTime v 0 j :=
      (dist_pos.mp (by rw [start.1 j]; exact ml j)).symm
    unfold wire at e0
    rw [linear] at e0
    have ef : u • (f.atTime v 0 (finRotate m j) - f.atTime v 0 j) = 0 :=
      add_eq_left.mp e0
    have hu := (smul_eq_zero.mp ef).resolve_right (sub_ne_zero.mpr np)
    rw [← q,wire,linear,hu,zero_smul,add_zero]
    exact Set.mem_singleton _
  · intro i j n l₁ l₂
    apply Set.disjoint_left.mpr
    intro z zi zj
    obtain ⟨y,_,yi,yj,_⟩ := preserves h hs cl zi zj
    exact Set.disjoint_left.mp (start.2.2.2 i j n l₁ l₂) yi yj

theorem sweep (h : f.Good) (ml : ∀ i, 0 < l i)
    (start : f.atTime v 0 ∈ configurations l a)
    (finish : f.atTime v 1 ∈ configurations l a)
    (b : f.bars v) (cl : clean v) :
    JoinedIn (configurations l a) (f.atTime v 0) (f.atTime v 1) := by
  refine JoinedIn.ofLine (f := f.atTime v) ?_ rfl rfl ?_
  · exact continuousOn_pi.mpr fun i => track h (v i)
  rintro _ ⟨s,⟨lo,hi⟩,rfl⟩
  rcases lo.eq_or_lt with e|lo
  · rw [← e]; exact start
  rcases hi.eq_or_lt with e|hi
  · rw [e]; exact finish
  exact valid h ml start finish b cl ⟨lo,hi⟩

theorem three_times (h : f.Good) (ml : ∀ i, 0 < l i)
    (start : f.atTime v 0 ∈ configurations l a)
    (finish : f.atTime v 1 ∈ configurations l a)
    (mid : f.atTime v (1/2) ∈ configurations l a)
    (cl : clean v) :
    JoinedIn (configurations l a) (f.atTime v 0) (f.atTime v 1) := by
  apply sweep h ml start finish _ cl
  intro i
  exact ⟨middle h ((finish.1 i).trans (start.1 i).symm)
      ((mid.1 i).trans (start.1 i).symm),
    middle h (chords_equal start finish i) (chords_equal start mid i)⟩

end Frame
end
end RingSweep

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

namespace Shared

def axis : Frame := ⟨0,1,0,-1⟩

def label (x y z : ℝ) : Mark := ![x,(y+z)/2,(y-z)/2,(y-z)/2]

lemma endpoints (x y z : ℝ) :
    axis.place 0 (label x y z) = !₂[x,y,0] ∧ axis.place 1 (label x y z) = !₂[x,z,0] := by
  have k : label x y z 2 = (y-z)/2 := rfl
  have j : label x y z 3 = (y-z)/2 := rfl
  have a : label x y z 0 = x := rfl
  have b : label x y z 1 = (y+z)/2 := rfl
  constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    norm_num [Frame.place,Frame.X,Frame.Y,Frame.Z,Frame.height,Frame.D,Frame.L,
      Frame.R,axis,k,j,a,b] <;> ring

theorem shared_projection {m : ℕ} {l a : Fin m → ℝ} (ml : ∀ i, 0 < l i)
    (x y z : Fin m → ℝ)
    (start : (fun i => !₂[x i, y i, 0]) ∈ configurations l a)
    (finish : (fun i => !₂[x i, z i, 0]) ∈ configurations l a) :
    JoinedIn (configurations l a) (fun i => !₂[x i,y i,0]) (fun i => !₂[x i,z i,0]) := by
  let v := fun i => label (x i) (y i) (z i)
  have e₀ : axis.atTime v 0 = fun i => !₂[x i,y i,0] := funext fun _ => (endpoints _ _ _).1
  have e₁ : axis.atTime v 1 = fun i => !₂[x i,z i,0] := funext fun _ => (endpoints _ _ _).2
  rw [← e₀] at start ⊢
  rw [← e₁] at finish ⊢
  have h : axis.Good := by constructor <;> norm_num [axis,Frame.L,Frame.R,Frame.gap]
  have b (i j : Fin m) : axis.fixed (v i) (v j) := by
    left
    rw [Frame.P,Frame.P,mix_one,mix_zero]
    rfl
  apply Frame.sweep h ml start finish (fun i => ⟨b _ _, b _ _⟩)
  intro i j t _ u _ _ _
  exact mul_self_nonneg _

end Shared
end
end RingSweep

namespace RingSweep.Four
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

/- There are two fixed directions and two moving ones. The coefficient
vectors give coordinates along these four rays, in order X,Y,P,Q. -/
def coeff (x y p q : ℝ) : Mark := ![x,y,p,q]
@[simp] lemma coeff_x (x y p q : ℝ) : coeff x y p q 0 = x := rfl
@[simp] lemma coeff_y (x y p q : ℝ) : coeff x y p q 1 = y := rfl
@[simp] lemma coeff_p (x y p q : ℝ) : coeff x y p q 2 = p := rfl
@[simp] lemma coeff_q (x y p q : ℝ) : coeff x y p q 3 = q := rfl

def ray (s c : ℝ) : Frame := ⟨s-1,c,-1-s,c⟩

def tag (s c : ℝ) (u : Mark) :=
  coeff (u 0 + u 2) (u 1 + u 3)
    (2*((1-s)*u 2-c*u 3)) (2*((1+s)*u 2-c*u 3))

def flat (s c : ℝ) (u : Mark) : E3 :=
  !₂[u 0 + s*u 2 + c*u 3,u 1 + c*u 2 - s*u 3,0]

structure Settings (s c : ℝ) : Prop where
  ps : 0 < s
  pc : 0 < c
  unit : s^2 + c^2 = 1

variable {s c : ℝ}

lemma bounds (h : Settings s c) :
    (ray s c).L = 2*(1-s) ∧ (ray s c).R = 2*(1+s) ∧ (ray s c).Good := by
  have l : (ray s c).L = 2*(1-s) := by
    change (s-1)^2+c^2 = _
    linarith [h.unit]
  have r : (ray s c).R = 2*(1+s) := by
    change (-1-s)^2+c^2 = _
    linarith [h.unit]
  refine ⟨l,r,?_⟩
  constructor
  · change 0 < (s-1)^2+c^2
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos h.pc)
  · rw [r]
    linarith [h.ps]
  · change 0 < (s-1-(-1-s))^2+(c-c)^2
    nlinarith [sq_pos_of_pos h.ps]

lemma same {x y a b : ℝ} (h : x=a) (k : y=b) :
    (!₂[x,y,0] : E3) = !₂[a,b,0] := by rw [h,k]

lemma first (h : Settings s c) (u : Mark) :
    (ray s c).place 0 (tag s c u) = flat s c u := by
  obtain ⟨l,_,g⟩ := bounds h
  have n := g.left.ne'
  rw [l] at n
  have n' : 1-s ≠ 0 := right_ne_zero_of_mul n
  have ht : (ray s c).height 0 (tag s c u) = ((1-s)*u 2-c*u 3)/(1-s) := by
    simp only [Frame.height,Frame.D,mix_zero,l,tag,coeff_p]
    field_simp
  unfold Frame.place flat
  rw [ht]
  simp only [Frame.X,Frame.Y,Frame.Z,mix_zero,zero_mul,Real.sqrt_zero,
    ray,tag,coeff_x,coeff_y]
  apply same
  · field_simp; ring
  · field_simp
    linear_combination -u 3 * h.unit

lemma last (h : Settings s c) (u : Mark) :
    (ray s c).place 1 (tag s c u) = flat (-s) c u := by
  obtain ⟨_,r,g⟩ := bounds h
  have n := g.right.ne'
  rw [r] at n
  have n' : 1+s ≠ 0 := right_ne_zero_of_mul n
  have ht : (ray s c).height 1 (tag s c u) = ((1+s)*u 2-c*u 3)/(1+s) := by
    simp only [Frame.height,Frame.D,mix_one,r,tag,coeff_q]
    field_simp
  unfold Frame.place flat
  rw [ht]
  simp only [Frame.X,Frame.Y,Frame.Z,mix_one,sub_self,mul_zero,zero_mul,Real.sqrt_zero,
    ray,tag,coeff_x,coeff_y]
  apply same
  · field_simp; ring
  · field_simp
    linear_combination -u 3 * h.unit

def localPair (u v : Mark) : Prop := u 0 = v 0 ∨ u 2 = v 2

lemma fixed {u v : Mark} (h : localPair u v) :
    (ray s c).fixed (tag s c u) (tag s c v) := by
  rcases h with e|e
  · right
    simp only [Frame.W,Frame.P,Frame.X,Frame.Y,mix_one,mix_zero,tag,ray,
      coeff_x,coeff_y,coeff_p,coeff_q,e]
    ring
  · left
    simp only [Frame.P,mix_one,mix_zero,tag,coeff_p,coeff_q,e]
    ring

end
end RingSweep.Four

namespace RingSweep.Four
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

def outer (u : Mark) : Prop := u 0 = 0 ∧ u 1 = 0
def leftArm (u : Mark) : Prop := u 0 = 0 ∧ u 3 = 0 ∧ 0 ≤ u 2
def rightArm (u : Mark) : Prop := u 1 = 0 ∧ u 2 = 0 ∧ 0 ≤ u 3
def surface (u : Mark) : Prop := outer u ∨ leftArm u ∨ rightArm u
def panel (u v : Mark) : Prop :=
  outer u ∧ outer v ∨ leftArm u ∧ leftArm v ∨ rightArm u ∧ rightArm v

variable {s c t : ℝ} {u v : Mark}

lemma mix_nn {a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix t a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)

lemma on_surface (p : panel u v) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    surface (along u v t) := by
  rcases p with ⟨⟨a,b⟩,⟨d,e⟩⟩|⟨⟨a,b,g⟩,⟨d,e,k⟩⟩|⟨⟨a,b,g⟩,⟨d,e,k⟩⟩
  · left; simp [outer,along,mix,a,b,d,e]
  · right; left
    exact ⟨by simp [along,mix,a,d],by simp [along,mix,b,e],mix_nn ht g k⟩
  · right; right
    exact ⟨by simp [along,mix,a,d],by simp [along,mix,b,e],mix_nn ht g k⟩

lemma shadows (p : surface u) (q : surface v) (hx : u 0 + u 2 = v 0 + v 2)
    (hy : u 1 + u 3 = v 1 + v 3) : (u 2 - v 2)*(u 3 - v 3) ≤ 0 := by
  rcases p with ⟨a,b⟩|⟨a,b,g⟩|⟨a,b,g⟩ <;>
    rcases q with ⟨d,e⟩|⟨d,e,k⟩|⟨d,e,k⟩
  all_goals first
    | exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    | exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    | rw [show u 2-v 2 = 0 by linarith,zero_mul]
    | rw [show u 3-v 3 = 0 by linarith,mul_zero]

lemma tagged (h : Settings s c) (p : surface u) (q : surface v) :
    ordered (tag s c u) (tag s c v) := by
  simp only [ordered,tag,coeff_x,coeff_y,coeff_p,coeff_q]
  intro a b
  let i := u 2-v 2
  let j := u 3-v 3
  have r : i*j ≤ 0 := shadows p q a b
  have l := mul_nonpos_of_nonneg_of_nonpos h.pc.le r
  have m : 0 ≤ 4*(c^2*(i^2+j^2) - 2*c*(i*j)) := by
    have n := mul_nonneg (sq_nonneg c) (add_nonneg (sq_nonneg i) (sq_nonneg j))
    linarith
  refine m.trans (le_of_eq ?_)
  unfold i j
  linear_combination 4*(u 2-v 2)^2 * h.unit

lemma blend_tag (s c t : ℝ) (u v : Mark) :
    along (tag s c u) (tag s c v) t = tag s c (along u v t) := by
  funext i
  fin_cases i <;> simp [along,tag,mix] <;> ring

theorem motion {m : ℕ} {l a : Fin m → ℝ} {p : Fin m → Mark} (h : Settings s c)
    (ml : ∀ i, 0 < l i)
    (start : (fun i => flat s c (p i)) ∈ configurations l a)
    (finish : (fun i => flat (-s) c (p i)) ∈ configurations l a)
    (side : ∀ i, panel (p i) (p (finRotate m i)))
    (bars : ∀ i, localPair (p i) (p (finRotate m i)) ∧
      localPair (p ((finRotate m).symm i)) (p (finRotate m i))) :
    JoinedIn (configurations l a) (fun i => flat s c (p i)) (fun i => flat (-s) c (p i)) := by
  let v := fun i => tag s c (p i)
  have x : (ray s c).atTime v 0 = fun i => flat s c (p i) := funext fun _ => first h _
  have y : (ray s c).atTime v 1 = fun i => flat (-s) c (p i) := funext fun _ => last h _
  rw [← x] at start ⊢
  rw [← y] at finish ⊢
  apply Frame.sweep (bounds h).2.2 ml start finish
    (fun i => ⟨fixed (bars i).1,fixed (bars i).2⟩)
  intro i j t u r w
  unfold wire v
  rw [blend_tag,blend_tag]
  exact tagged h (on_surface (side i) u) (on_surface (side j) w)

end
end RingSweep.Four

namespace RingSweep.Four
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

/-- Two fixed legs on X,Y, two moving legs on P,Q and a rectangle
between the moving legs. -/
def arms (x y u v r w : ℝ) : Fin 8 → Mark :=
  ![coeff x 0 0 0, coeff 0 0 0 0, coeff 0 y 0 0, coeff 0 0 u 0,
    coeff 0 0 r 0, coeff 0 0 r w, coeff 0 0 0 w, coeff 0 0 0 v]

variable {s c x y u v r w : ℝ}
lemma arm_sides (hu : 0 ≤ u) (hv : 0 ≤ v) (i : Fin 8) :
    panel (arms x y u v r w i) (arms x y u v r w (finRotate 8 i)) := by
  fin_cases i
  · exact Or.inr (Or.inr ⟨⟨rfl,rfl,le_refl _⟩,⟨rfl,rfl,le_refl _⟩⟩)
  · exact Or.inr (Or.inl ⟨⟨rfl,rfl,le_refl _⟩,⟨rfl,rfl,le_refl _⟩⟩)
  · exact Or.inr (Or.inl ⟨⟨rfl,rfl,le_refl _⟩,⟨rfl,rfl,hu⟩⟩)
  · exact Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · exact Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · exact Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · exact Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · exact Or.inr (Or.inr ⟨⟨rfl,rfl,hv⟩,⟨rfl,rfl,le_refl _⟩⟩)

lemma arm_bars (i : Fin 8) :
    localPair (arms x y u v r w i) (arms x y u v r w (finRotate 8 i)) ∧
    localPair (arms x y u v r w ((finRotate 8).symm i)) (arms x y u v r w (finRotate 8 i)) := by
  fin_cases i <;> constructor <;> (first | exact Or.inl rfl | exact Or.inr rfl)

def wing (s c x y u v r w : ℝ) (i : Fin 8) := flat s c (arms x y u v r w i)

theorem octagons {l a : Fin 8 → ℝ} (h : Settings s c)
    (ml : ∀ i, 0 < l i) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (start : wing s c x y u v r w ∈ configurations l a)
    (finish : wing (-s) c x y u v r w ∈ configurations l a) :
    JoinedIn (configurations l a) (wing s c x y u v r w) (wing (-s) c x y u v r w) :=
  motion h ml start finish (arm_sides hu hv) arm_bars

/-- Even after moving the two flat states in their planes, no common linear
coordinate exists. A common affine coordinate has to be constant. -/
theorem independent (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (a b d e k : ℝ) (eq : ∀ i,
      a * (wing s c x y u v r w i) 0 + b * (wing s c x y u v r w i) 1 =
      d * (wing (-s) c x y u v r w i) 0 + e * (wing (-s) c x y u v r w i) 1 + k) :
    a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 ∧ k = 0 := by
  have o : a*(0+s*0+c*0)+b*(0+c*0-s*0) = d*(0+ -s*0+c*0)+e*(0+c*0- -s*0)+k := eq 1
  have t : k = 0 := by linarith only [o]
  subst k
  have h1 : a*(x+s*0+c*0)+b*(0+c*0-s*0) = d*(x+ -s*0+c*0)+e*(0+c*0- -s*0)+0 := eq 0
  have h2 : a*(0+s*0+c*0)+b*(y+c*0-s*0) = d*(0+ -s*0+c*0)+e*(y+c*0- -s*0)+0 := eq 2
  have i : a=d := mul_right_cancel₀ hx.ne' (by linarith only [h1])
  have j : b=e := mul_right_cancel₀ hy.ne' (by linarith only [h2])
  subst d; subst e
  have f : a*(0+s*u+c*0)+b*(0+c*u-s*0) = a*(0+ -s*u+c*0)+b*(0+c*u- -s*0)+0 := eq 3
  have g : a*(0+s*0+c*v)+b*(0+c*0-s*v) = a*(0+ -s*0+c*v)+b*(0+c*0- -s*v)+0 := eq 7
  have m : a=0 := mul_right_cancel₀ (mul_pos hs hu).ne' (by linarith only [f])
  have n : b=0 := mul_right_cancel₀ (mul_pos hs hv).ne' (by linarith only [g])
  exact ⟨m,n,m,n,rfl⟩

end
end RingSweep.Four

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected EuclideanGeometry
open scoped RealInnerProductSpace
noncomputable section

variable {m : ℕ}

lemma drawn_flat {v : Fin m → E3} (h : ∀ i, v i 2 = 0) : IsFlat v := by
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

def Wide (x y z : E3) : Prop :=
  dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2

lemma no_acute {x y z : E3} (h : Wide x y z) : ⟪x-y,z-y⟫ ≤ 0 := by
  have r := norm_sub_sq_real (x-y) (z-y)
  rw [sub_sub_sub_cancel_right] at r
  unfold Wide at h
  rw [dist_comm y z,dist_eq_norm,dist_eq_norm,dist_eq_norm] at h
  linarith

lemma obtuse {x y z : E3} (h : Wide x y z) : Real.pi/2 ≤ angle x y z := by
  unfold angle InnerProductGeometry.angle
  simp only [vsub_eq_sub]
  exact le_of_not_gt fun hk => (div_nonpos_of_nonpos_of_nonneg (no_acute h)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).not_gt (Real.arccos_lt_pi_div_two.mp hk)

lemma adjacent {x y z : E3} (h : Wide x y z) :
    segment ℝ x y ∩ segment ℝ y z ⊆ {y} := by
  intro u hu
  rw [segment_symm ℝ x y,segment_eq_image',segment_eq_image'] at hu
  obtain ⟨⟨r,hr,k⟩,⟨t,ht,g⟩⟩ := hu
  have a : u-y = r • (x-y) := by rw [← k,add_sub_cancel_left]
  have b : u-y = t • (z-y) := by rw [← g,add_sub_cancel_left]
  have nn : ⟪u-y,u-y⟫ ≤ 0 := by
    calc
      _ = ⟪r • (x-y), t • (z-y)⟫ := congrArg₂ (inner ℝ) a b
      _ ≤ 0 := by
        rw [real_inner_smul_left,real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos hr.1 (mul_nonpos_of_nonneg_of_nonpos ht.1 (no_acute h))
  rw [real_inner_self_eq_norm_sq] at nn
  exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm nn (sq_nonneg _)))))

def lengths (v : Fin m → E3) := fun i => dist (v i) (v (finRotate m i))
def angles (v : Fin m → E3) :=
  fun i => angle (v ((finRotate m).symm i)) (v i) (v (finRotate m i))
def isSimple (v : Fin m → E3) : Prop :=
  ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i → Disjoint (edge v i) (edge v j)

lemma admissible {v : Fin m → E3} (wi : ∀ i, Wide (v ((finRotate m).symm i))
    (v i) (v (finRotate m i))) (si : isSimple v) :
    v ∈ configurations (lengths v) (angles v) ∧
    ∀ i, Real.pi/2 ≤ angles v i ∧ angles v i ≤ Real.pi := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl,?_,si⟩,fun i => ⟨obtuse (wi i),angle_le_pi _ _ _⟩⟩
  intro i j hij
  have a := adjacent (wi j)
  rw [← hij,Equiv.symm_apply_apply] at a
  subst j
  exact a

end
end RingSweep

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

def measure (a b : ℝ) (p : E3) := a*p 0+b*p 1

lemma measure_on {a b : ℝ} {p q x : E3} (h : x ∈ segment ℝ p q) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, measure a b x = mix r (measure a b p) (measure a b q) := by
  rw [segment_eq_image'] at h
  obtain ⟨r,t,rfl⟩ := h
  refine ⟨r,t,?_⟩
  change a*(p 0 + r*(q 0-p 0)) + b*(p 1+r*(q 1-p 1)) = _
  unfold mix measure
  ring

lemma mix_lt {r a b c : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (ha : a < c) (hb : b < c) : mix r a b < c := by
  have h := mix_pos (sub_pos.mpr ha) (sub_pos.mpr hb) hr
  unfold mix at *
  linarith

lemma lt_mix {r a b c : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (ha : c < a) (hb : c < b) : c < mix r a b := by
  have h := mix_pos (sub_pos.mpr ha) (sub_pos.mpr hb) hr
  unfold mix at *
  linarith

lemma apart (a b : ℝ) {p q u v : E3}
    (pu : measure a b p < measure a b u) (pv : measure a b p < measure a b v)
    (qu : measure a b q < measure a b u) (qv : measure a b q < measure a b v) :
    Disjoint (segment ℝ p q) (segment ℝ u v) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨r,hr,g⟩ := measure_on (a:=a) (b:=b) hx
  obtain ⟨t,ht,h⟩ := measure_on (a:=a) (b:=b) hx'
  exact (mix_lt hr (lt_mix ht pu pv) (lt_mix ht qu qv)).ne (g.symm.trans h)

end
end RingSweep

namespace RingSweep.Four
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

def pt (x y : ℝ) : E3 := !₂[x,y,0]

def draw (s c k : ℝ) : Fin 8 → E3 :=
  ![pt c 0,pt 0 0,pt 0 c,pt s c,pt (k*s) (k*c),pt (k*(s+c)) (k*(c-s)),pt (k*c) (-(k*s)),pt c (-s)]

lemma at_pt {x y z a b : ℝ} (h : x=a) (l : y=b) (e : z=0) :
    (!₂[x,y,z] : E3) = pt a b := by rw [h,l,e]; rfl

lemma as_draw (s c k : ℝ) : wing s c c c 1 1 k k = draw s c k := by
  funext i
  fin_cases i
  · change flat s c (coeff c 0 0 0) = pt c 0
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring
  · change flat s c (coeff 0 0 0 0) = pt 0 0
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring
  · change flat s c (coeff 0 c 0 0) = pt 0 c
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring
  · change flat s c (coeff 0 0 1 0) = pt s c
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring
  · change flat s c (coeff 0 0 k 0) = pt (k*s) (k*c)
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring
  · change flat s c (coeff 0 0 k k) = pt (k*(s+c)) (k*(c-s))
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring
  · change flat s c (coeff 0 0 0 k) = pt (k*c) (-(k*s))
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring
  · change flat s c (coeff 0 0 0 1) = pt c (-s)
    unfold flat; simp only [coeff_x,coeff_y,coeff_p,coeff_q]; apply at_pt <;> ring

lemma planar (s c k : ℝ) : IsFlat (draw s c k) := by
  rw [← as_draw]
  exact drawn_flat fun _ => rfl

def swap (x : E3) : E3 := !₂[x 1,x 0,x 2]

lemma swap_seg {x y z : E3} (h : z ∈ segment ℝ x y) :
    swap z ∈ segment ℝ (swap y) (swap x) := by
  rw [segment_symm ℝ x y,segment_eq_image'] at h
  obtain ⟨t,k,rfl⟩ := h
  rw [segment_eq_image']
  refine ⟨t,k,?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

def flipV (i : Fin 8) := 2-i
def flipE (i : Fin 8) := 1-i

lemma swap_vertex (s c k : ℝ) (i : Fin 8) :
    swap (draw (-s) c k i) = draw s c k (flipV i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change pt c (-s) = pt c (-s)
    rfl
  · change pt (k*c) (k* -s) = pt (k*c) (-(k*s))
    rw [mul_neg]
  · change pt (k*(c- -s)) (k*(-s+c)) = pt (k*(s+c)) (k*(c-s))
    congr 1 <;> ring
  · change pt (-(k * -s)) (k*c) = pt (k*s) (k*c)
    rw [mul_neg,neg_neg]
  · change pt (- -s) c = pt s c
    rw [neg_neg]

lemma back {s c k : ℝ} {i : Fin 8} {x : E3} (h : x ∈ edge (draw (-s) c k) i) :
    swap x ∈ edge (draw s c k) (flipE i) := by
  have a : ∀ i, flipV (finRotate 8 i) = flipE i := by decide
  have b : ∀ i, flipV i = finRotate 8 (flipE i) := by decide
  have e := swap_seg h
  rw [swap_vertex,swap_vertex,a,b] at e
  exact e

lemma reverse_simple {s c k : ℝ} (h : isSimple (draw s c k)) :
    isSimple (draw (-s) c k) := by
  have t : ∀ i j, i ≠ j → finRotate 8 i ≠ j → finRotate 8 j ≠ i →
      flipE i ≠ flipE j ∧ finRotate 8 (flipE i) ≠ flipE j ∧ finRotate 8 (flipE j) ≠ flipE i := by
    decide
  intro i j n q r
  obtain ⟨a,b,d⟩ := t i j n q r
  exact Set.disjoint_left.mpr fun _ u v => Set.disjoint_left.mp (h _ _ a b d) (back u) (back v)

end
end RingSweep.Four

namespace RingSweep.Four
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section
lemma twenty {v : Fin 8 → E3}
    (h02 : Disjoint (edge v 0) (edge v 2))
    (h03 : Disjoint (edge v 0) (edge v 3))
    (h04 : Disjoint (edge v 0) (edge v 4))
    (h05 : Disjoint (edge v 0) (edge v 5))
    (h06 : Disjoint (edge v 0) (edge v 6))
    (h13 : Disjoint (edge v 1) (edge v 3))
    (h14 : Disjoint (edge v 1) (edge v 4))
    (h15 : Disjoint (edge v 1) (edge v 5))
    (h16 : Disjoint (edge v 1) (edge v 6))
    (h17 : Disjoint (edge v 1) (edge v 7))
    (h24 : Disjoint (edge v 2) (edge v 4))
    (h25 : Disjoint (edge v 2) (edge v 5))
    (h26 : Disjoint (edge v 2) (edge v 6))
    (h27 : Disjoint (edge v 2) (edge v 7))
    (h35 : Disjoint (edge v 3) (edge v 5))
    (h36 : Disjoint (edge v 3) (edge v 6))
    (h37 : Disjoint (edge v 3) (edge v 7))
    (h46 : Disjoint (edge v 4) (edge v 6))
    (h47 : Disjoint (edge v 4) (edge v 7))
    (h57 : Disjoint (edge v 5) (edge v 7))
    : isSimple v := by
  have sort : ∀ i j : Fin 8, i < j → finRotate 8 i ≠ j → finRotate 8 j ≠ i →
      (i = 0 ∧ j = 2) ∨
      (i = 0 ∧ j = 3) ∨
      (i = 0 ∧ j = 4) ∨
      (i = 0 ∧ j = 5) ∨
      (i = 0 ∧ j = 6) ∨
      (i = 1 ∧ j = 3) ∨
      (i = 1 ∧ j = 4) ∨
      (i = 1 ∧ j = 5) ∨
      (i = 1 ∧ j = 6) ∨
      (i = 1 ∧ j = 7) ∨
      (i = 2 ∧ j = 4) ∨
      (i = 2 ∧ j = 5) ∨
      (i = 2 ∧ j = 6) ∨
      (i = 2 ∧ j = 7) ∨
      (i = 3 ∧ j = 5) ∨
      (i = 3 ∧ j = 6) ∨
      (i = 3 ∧ j = 7) ∨
      (i = 4 ∧ j = 6) ∨
      (i = 4 ∧ j = 7) ∨
      (i = 5 ∧ j = 7) := by decide
  have asc (i j : Fin 8) (h : i < j) (a : finRotate 8 i ≠ j) (b : finRotate 8 j ≠ i) :
      Disjoint (edge v i) (edge v j) := by
    rcases sort i j h a b with
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩ <;> assumption
  intro i j n a b
  rcases lt_or_gt_of_ne n with t|t
  · exact asc i j t a b
  exact (asc j i t b a).symm
lemma simple {s c k : ℝ} (h : Settings s c) (hk : 1 < k) : isSimple (draw s c k) := by
  have a := h.ps
  have b := h.pc
  have d : 0 < k := lt_trans zero_lt_one hk
  have ka := mul_pos d a
  have kb := mul_pos d b
  have cc : c^2 < 1 := by linarith [sq_pos_of_pos a,h.unit]
  have sc : s*c < 1 := by nlinarith [sq_nonneg (s-c),h.unit]
  have z : 0 < s*c := mul_pos a b
  let v := draw s c k
  have y0 : measure 0 1 (v 0) = 0 := by
    change 0*c+1*0 = _
    ring
  have y1 : measure 0 1 (v 1) = 0 := by
    change 0*0+1*0 = _
    ring
  have y2 : measure 0 1 (v 2) = c := by
    change 0*0+1*c = _
    ring
  have y3 : measure 0 1 (v 3) = c := by
    change 0*s+1*c = _
    ring
  have y4 : measure 0 1 (v 4) = k*c := by
    change 0*(k*s)+1*(k*c) = _
    ring
  have p0 : measure s c (v 0) = s*c := by
    change s*c+c*0 = _
    ring
  have p1 : measure s c (v 1) = 0 := by
    change s*0+c*0 = _
    ring
  have p4 : measure s c (v 4) = k := by
    change s*(k*s)+c*(k*c) = _
    linear_combination k*h.unit
  have p5 : measure s c (v 5) = k := by
    change s*(k*(s+c))+c*(k*(c-s)) = _
    linear_combination k*h.unit
  have q0 : measure c (-s) (v 0) = c^2 := by
    change c*c+(-s)*0 = _
    ring
  have q1 : measure c (-s) (v 1) = 0 := by
    change c*0+(-s)*0 = _
    ring
  have q5 : measure c (-s) (v 5) = k := by
    change c*(k*(s+c))+(-s)*(k*(c-s)) = _
    linear_combination k*h.unit
  have q6 : measure c (-s) (v 6) = k := by
    change c*(k*c)+(-s)*(-(k*s)) = _
    linear_combination k*h.unit
  have y6 : measure 0 1 (v 6) = -(k*s) := by
    change 0*(k*c)+1*(-(k*s)) = _
    ring
  have y7 : measure 0 1 (v 7) = -s := by
    change 0*c+1*(-s) = _
    ring
  have p2 : measure s c (v 2) = c^2 := by
    change s*0+c*c = _
    ring
  have p3 : measure s c (v 3) = 1 := by
    change s*s+c*c = _
    linear_combination h.unit
  have q2 : measure c (-s) (v 2) = -(s*c) := by
    change c*0+(-s)*c = _
    ring
  have x1 : measure 1 0 (v 1) = 0 := by
    change 1*0+0*0 = _
    ring
  have x2 : measure 1 0 (v 2) = 0 := by
    change 1*0+0*c = _
    ring
  have x7 : measure 1 0 (v 7) = c := by
    change 1*c+0*(-s) = _
    ring
  have x0 : measure 1 0 (v 0) = c := by
    change 1*c+0*0 = _
    ring
  have q3 : measure c (-s) (v 3) = 0 := by
    change c*s+(-s)*c = _
    ring
  have q4 : measure c (-s) (v 4) = 0 := by
    change c*(k*s)+(-s)*(k*c) = _
    ring
  have p6 : measure s c (v 6) = 0 := by
    change s*(k*c)+c*(-(k*s)) = _
    ring
  have p7 : measure s c (v 7) = 0 := by
    change s*c+c*(-s) = _
    ring
  have q7 : measure c (-s) (v 7) = 1 := by
    change c*c+(-s)*(-s) = _
    linear_combination h.unit
  change isSimple v
  apply twenty
  · apply apart 0 1
    · rw [y0,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 0) < measure 0 1 (v 3)
      rw [y0,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 1) < measure 0 1 (v 2)
      rw [y1,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 1) < measure 0 1 (v 3)
      rw [y1,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart 0 1
    · rw [y0,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 0) < measure 0 1 (v 4)
      rw [y0,y4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 1) < measure 0 1 (v 3)
      rw [y1,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 1) < measure 0 1 (v 4)
      rw [y1,y4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart s c
    · rw [p0,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 0) < measure s c (v 5)
      rw [p0,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 1) < measure s c (v 4)
      rw [p1,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 1) < measure s c (v 5)
      rw [p1,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart c (-s)
    · rw [q0,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 0) < measure c (-s) (v 6)
      rw [q0,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 1) < measure c (-s) (v 5)
      rw [q1,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 1) < measure c (-s) (v 6)
      rw [q1,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart 0 1
    · rw [y6,y0]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 6) < measure 0 1 (v 1)
      rw [y6,y1]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 0)
      rw [y7,y0]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 1)
      rw [y7,y1]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart s c
    · rw [p1,p3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 1) < measure s c (v 4)
      rw [p1,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 2) < measure s c (v 3)
      rw [p2,p3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 2) < measure s c (v 4)
      rw [p2,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart s c
    · rw [p1,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 1) < measure s c (v 5)
      rw [p1,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 2) < measure s c (v 4)
      rw [p2,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 2) < measure s c (v 5)
      rw [p2,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart c (-s)
    · rw [q1,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 1) < measure c (-s) (v 6)
      rw [q1,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 2) < measure c (-s) (v 5)
      rw [q2,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 2) < measure c (-s) (v 6)
      rw [q2,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart 0 1
    · rw [y6,y1]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 6) < measure 0 1 (v 2)
      rw [y6,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 1)
      rw [y7,y1]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 2)
      rw [y7,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart 1 0
    · rw [x1,x7]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 1 0 (v 1) < measure 1 0 (v 0)
      rw [x1,x0]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 1 0 (v 2) < measure 1 0 (v 7)
      rw [x2,x7]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 1 0 (v 2) < measure 1 0 (v 0)
      rw [x2,x0]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart s c
    · rw [p2,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 2) < measure s c (v 5)
      rw [p2,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 3) < measure s c (v 4)
      rw [p3,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 3) < measure s c (v 5)
      rw [p3,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart c (-s)
    · rw [q2,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 2) < measure c (-s) (v 6)
      rw [q2,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 3) < measure c (-s) (v 5)
      rw [q3,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 3) < measure c (-s) (v 6)
      rw [q3,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart 0 1
    · rw [y6,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 6) < measure 0 1 (v 3)
      rw [y6,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 2)
      rw [y7,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 3)
      rw [y7,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart 0 1
    · rw [y7,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 3)
      rw [y7,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 0) < measure 0 1 (v 2)
      rw [y0,y2]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 0) < measure 0 1 (v 3)
      rw [y0,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply apart c (-s)
    · rw [q3,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 3) < measure c (-s) (v 6)
      rw [q3,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 4) < measure c (-s) (v 5)
      rw [q4,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 4) < measure c (-s) (v 6)
      rw [q4,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart 0 1
    · rw [y6,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 6) < measure 0 1 (v 4)
      rw [y6,y4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 3)
      rw [y7,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 4)
      rw [y7,y4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart 0 1
    · rw [y7,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 7) < measure 0 1 (v 4)
      rw [y7,y4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 0) < measure 0 1 (v 3)
      rw [y0,y3]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure 0 1 (v 0) < measure 0 1 (v 4)
      rw [y0,y4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart s c
    · rw [p6,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 6) < measure s c (v 5)
      rw [p6,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 7) < measure s c (v 4)
      rw [p7,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 7) < measure s c (v 5)
      rw [p7,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart s c
    · rw [p7,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 7) < measure s c (v 5)
      rw [p7,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 0) < measure s c (v 4)
      rw [p0,p4]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure s c (v 0) < measure s c (v 5)
      rw [p0,p5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
  · apply Disjoint.symm
    apply apart c (-s)
    · rw [q7,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 7) < measure c (-s) (v 6)
      rw [q7,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 0) < measure c (-s) (v 5)
      rw [q0,q5]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
    · change measure c (-s) (v 0) < measure c (-s) (v 6)
      rw [q0,q6]; linarith only [a,b,d,ka,kb,cc,sc,z,hk]
end
end RingSweep.Four

namespace RingSweep.Four
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

def lensq (s c k : ℝ) : Fin 8 → ℝ :=
  ![c^2,c^2,s^2,(k-1)^2,k^2,k^2,(k-1)^2,s^2]

def excess (s k : ℝ) : Fin 8 → ℝ :=
  ![0,0,0,2*(k-1)*s^2,0,0,0,2*(k-1)*s^2]

def diagsq (s c k : ℝ) (i : Fin 8) :=
  lensq s c k ((finRotate 8).symm i) + lensq s c k i + excess s k i

lemma pt_sq (x y a b : ℝ) :
    dist (pt x y) (pt a b)^2 = (x-a)^2+(y-b)^2 := by
  rw [pt,pt,chart_sq];ring

variable {s c k : ℝ}

lemma side_table (h : s^2+c^2=1) (k : ℝ) (i : Fin 8) :
    dist (draw s c k i) (draw s c k (finRotate 8 i))^2 = lensq s c k i := by
  fin_cases i
  · change dist (pt c 0) (pt 0 0) ^ 2 = (c^2)
    rw [pt_sq]; ring
  · change dist (pt 0 0) (pt 0 c) ^ 2 = (c^2)
    rw [pt_sq]; ring
  · change dist (pt 0 c) (pt s c) ^ 2 = (s^2)
    rw [pt_sq]; ring
  · change dist (pt s c) (pt (k*s) (k*c)) ^ 2 = ((k-1)^2)
    rw [pt_sq]; linear_combination (k^2-2*k+1) * h
  · change dist (pt (k*s) (k*c)) (pt (k*(s+c)) (k*(c-s))) ^ 2 = (k^2)
    rw [pt_sq]; linear_combination (k^2) * h
  · change dist (pt (k*(s+c)) (k*(c-s))) (pt (k*c) (-(k*s))) ^ 2 = (k^2)
    rw [pt_sq]; linear_combination (k^2) * h
  · change dist (pt (k*c) (-(k*s))) (pt c (-s)) ^ 2 = ((k-1)^2)
    rw [pt_sq]; linear_combination (k^2-2*k+1) * h
  · change dist (pt c (-s)) (pt c 0) ^ 2 = (s^2)
    rw [pt_sq]; ring

lemma diagonal_table (h : s^2+c^2=1) (k : ℝ) (i : Fin 8) :
    dist (draw s c k ((finRotate 8).symm i)) (draw s c k (finRotate 8 i))^2 =
    diagsq s c k i := by
  fin_cases i
  · change dist (pt c (-s)) (pt 0 0) ^ 2 = (s^2)+(c^2)+0
    rw [pt_sq]; ring
  · change dist (pt c 0) (pt 0 c) ^ 2 = (c^2)+(c^2)+0
    rw [pt_sq]; ring
  · change dist (pt 0 0) (pt s c) ^ 2 = (c^2)+(s^2)+0
    rw [pt_sq]; ring
  · change dist (pt 0 c) (pt (k*s) (k*c)) ^ 2 = (s^2)+((k-1)^2)+2*(k-1)*s^2
    rw [pt_sq]; linear_combination (k^2-2*k+1) * h
  · change dist (pt s c) (pt (k*(s+c)) (k*(c-s))) ^ 2 = ((k-1)^2)+(k^2)+0
    rw [pt_sq]; linear_combination (2*k^2-2*k+1) * h
  · change dist (pt (k*s) (k*c)) (pt (k*c) (-(k*s))) ^ 2 = (k^2)+(k^2)+0
    rw [pt_sq]; linear_combination (2*k^2) * h
  · change dist (pt (k*(s+c)) (k*(c-s))) (pt c (-s)) ^ 2 = (k^2)+((k-1)^2)+0
    rw [pt_sq]; linear_combination (2*k^2-2*k+1) * h
  · change dist (pt (k*c) (-(k*s))) (pt c 0) ^ 2 = ((k-1)^2)+(s^2)+2*(k-1)*s^2
    rw [pt_sq]; linear_combination (k^2-2*k+1) * h

lemma spread (h : s^2+c^2=1) (hk : 1 < k) (i : Fin 8) :
    Wide (draw s c k ((finRotate 8).symm i)) (draw s c k i)
      (draw s c k (finRotate 8 i)) := by
  have prev := side_table h k ((finRotate 8).symm i)
  rw [Equiv.apply_symm_apply] at prev
  unfold Wide
  rw [prev,side_table h,diagonal_table h]
  apply le_add_of_nonneg_right
  have t : 0 ≤ 2*(k-1)*s^2 := mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr hk.le)) (sq_nonneg _)
  fin_cases i <;> (first | exact le_refl _ | exact t)

lemma longer (h : Settings s c) (hk : 1 < k) (i : Fin 8) :
    0 < lengths (draw s c k) i := by
  have a : 0 < lensq s c k i := by
    have c₀ := sq_pos_of_pos h.pc
    have s₀ := sq_pos_of_pos h.ps
    have k₀ := sq_pos_of_pos (lt_trans zero_lt_one hk)
    have z := sq_pos_of_pos (sub_pos.mpr hk)
    fin_cases i <;> first | exact c₀ | exact s₀ | exact k₀ | exact z
  rw [← side_table h.unit] at a
  unfold lengths
  exact lt_of_le_of_ne dist_nonneg fun e => (ne_of_gt a) (by rw [← e,sq,zero_mul])

lemma flip_lengths (h : Settings s c) (k : ℝ) (i : Fin 8) :
    dist (draw (-s) c k i) (draw (-s) c k (finRotate 8 i)) = lengths (draw s c k) i := by
  have g : (-s)^2+c^2=1 := by rw [neg_sq,h.unit]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [side_table h.unit,side_table g]
  simp only [lensq,neg_sq]

lemma flip_diagonals (h : Settings s c) (k : ℝ) (i : Fin 8) :
    dist (draw (-s) c k ((finRotate 8).symm i)) (draw (-s) c k (finRotate 8 i)) =
    dist (draw s c k ((finRotate 8).symm i)) (draw s c k (finRotate 8 i)) := by
  have g : (-s)^2+c^2=1 := by rw [neg_sq,h.unit]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [diagonal_table h.unit,diagonal_table g]
  simp only [diagsq,excess,lensq,neg_sq]

end
end RingSweep.Four

namespace RingSweep.Four
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

variable {s c k : ℝ}

lemma both (h : Settings s c) (hk : 1 < k) :
    draw s c k ∈ configurations (lengths (draw s c k)) (angles (draw s c k)) ∧
    draw (-s) c k ∈ configurations (lengths (draw s c k)) (angles (draw s c k)) := by
  have a := (admissible (spread h.unit hk) (simple h hk)).1
  have g : (-s)^2+c^2=1 := by rw [neg_sq,h.unit]
  have b := (admissible (spread g hk) (reverse_simple (simple h hk))).1
  exact ⟨a,flip_lengths h k,
    match_angles (longer h hk) a (flip_lengths h k) (flip_diagonals h k),b.2.2⟩

/-- Every member has two valid, path-connected flat states, with no
common nonconstant affine coordinate. The conditions on the parameters
are the only hypotheses. -/
theorem family (h : Settings s c) (hk : 1 < k) :
    let v := draw s c k
    let w := draw (-s) c k
    let l := lengths v
    let a := angles v
    (∀ i, 0 < l i) ∧
    (∀ i, Real.pi/2 ≤ a i ∧ a i ≤ Real.pi) ∧
    v ∈ configurations l a ∧ w ∈ configurations l a ∧
    IsFlat v ∧ IsFlat w ∧ JoinedIn (configurations l a) v w ∧
    ∀ A B D E K : ℝ, (∀ i,
      A * (v i) 0 + B * (v i) 1 = D * (w i) 0 + E * (w i) 1 + K) →
      A = 0 ∧ B = 0 ∧ D = 0 ∧ E = 0 ∧ K = 0 := by
  obtain ⟨a,b⟩ := both h hk
  refine ⟨longer h hk, (admissible (spread h.unit hk) (simple h hk)).2,
    a,b,planar _ _ _, planar _ _ _,?_,?_⟩
  · have g : wing s c c c 1 1 k k ∈
        configurations (lengths (draw s c k)) (angles (draw s c k)) := by rw [as_draw]; exact a
    have j : wing (-s) c c c 1 1 k k ∈
        configurations (lengths (draw s c k)) (angles (draw s c k)) := by rw [as_draw]; exact b
    have e := octagons h (longer h hk) zero_le_one zero_le_one g j
    rw [as_draw,as_draw] at e
    exact e
  · intro A B D E K eq
    apply independent (c:=c) (r:=k) (w:=k) h.ps h.pc h.pc zero_lt_one zero_lt_one A B D E K
    rw [as_draw,as_draw]
    exact eq

theorem integer_ratio :
    JoinedIn (configurations (lengths (draw (3/5) (4/5) 2)) (angles (draw (3/5) (4/5) 2)))
      (draw (3/5) (4/5) 2) (draw (-(3/5)) (4/5) 2) := by
  have h : Settings (3/5) (4/5) := by constructor <;> norm_num
  exact (family h (show (1:ℝ)<2 by norm_num)).2.2.2.2.2.2.1

end
end RingSweep.Four

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
open Submodule
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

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

lemma move_all (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (R : E3 ≃ₗᵢ[ℝ] E3) (p q : E3) :
    (fun i => R (v i-p)+q) ∈ configurations l a := by
  have k (i : Fin m) :
      dist (R (v i-p)+q) (R (v (finRotate m i)-p)+q) = l i :=
    (distance_move _ _ _ _ _).trans (hv.1 i)
  have inj {x y : E3} (h : R (x-p)+q = R (y-p)+q) : x = y :=
    sub_left_inj.mp (R.injective (add_right_cancel h))
  refine ⟨k,match_angles (w:=fun i => R (v i-p)+q) ml hv k (fun i => distance_move R p q (v ((finRotate m).symm i)) (v (finRotate m i))),?_,?_⟩
  · intro i j e z hz
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i) (v (finRotate m i)) _ hz.1
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j) (v (finRotate m j)) _ hz.2
    have r := inj (b.trans c.symm)
    subst y
    have ex : x = v j := hv.2.2.1 i j e ⟨u,t⟩
    exact Set.mem_singleton_iff.mpr (by rw [← b,ex])
  · intro i j n l₁ l₂
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i) (v (finRotate m i)) _ hz
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j) (v (finRotate m j)) _ hz'
    have r := inj (b.trans c.symm)
    subst y
    exact Set.disjoint_left.mp (hv.2.2.2 i j n l₁ l₂) u t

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

lemma mirror_moves (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    {n : E3} (hn : n ≠ 0) (perp : ∀ i j, ⟪v i-v j,n⟫ = 0)
    (i : Fin m) {d : E3} (hd : d ≠ 0) (q : E3) :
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
  exact ⟨⟨⟨path,cont⟩,a0,a1⟩,fun _ => move_all ml hv _ _ _⟩

end
end RingSweep

namespace RingSweep
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
open Submodule
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

/-- Composing reflections is enough. Fix a prescribed list of vertices
one at a time, moving the whole ring by an isometry at every instant. -/
lemma placements (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (flat : IsFlat v)
    (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) (S : Finset (Fin m)) :
    ∃ (u : Fin m → E3) (n : E3), JoinedIn (configurations l a) v u ∧
      n ≠ 0 ∧ (∀ i j, ⟪u i-u j,n⟫ = 0) ∧ (∀ i j, dist (u i) (u j) = dist (w i) (w j)) ∧
      ∀ i ∈ S, u i = w i := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨n,hn,t⟩ := get_normal flat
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
      mirror_moves ml j.target_mem hn perp i hd (w i)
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

theorem congruent_path (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (flat : IsFlat v) (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    JoinedIn (configurations l a) v w := by
  obtain ⟨u,_,j,_,_,_,e⟩ := placements ml hv flat eq Finset.univ
  rw [← show u = w from funext fun i => e i (Finset.mem_univ i)]
  exact j

end
end RingSweep

namespace RingSweep.RingDivision
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
noncomputable section

/-- No pair of congruent placements admits the two direction vectors
and the local bar identities. Only the geometry of the vertices enters. -/
def H1 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → (∀ i, 0 < l i) →
  (∀ i, Real.pi/2 ≤ a i ∧ a i ≤ Real.pi) →
  ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
  (¬ ∃ (n A B : E3) (X : Fin m → E3) (p q : Fin m → ℝ),
    ‖n‖ = 1 ∧ A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧
    ⟪A,n⟫ = 0 ∧ ⟪B,n⟫ = 0 ∧ (∀ i, ⟪X i,n⟫ = 0) ∧
    (let P := fun i => X i + p i • A
     let Q := fun i => X i + q i • B
     let bar := fun i j =>
       ‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
       ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫
     (∀ i j, dist (v i) (v j) = dist (P i) (P j)) ∧
     (∀ i j, dist (w i) (w j) = dist (Q i) (Q j)) ∧
     ∀ i, bar i (finRotate m i) ∧ bar ((finRotate m).symm i) (finRotate m i))) →
   JoinedIn (configurations l a) v w

/-- Metric-compatible data for which the order of two points over
the same projected point is reversed. Seek a way around that collision. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → (∀ i, 0 < l i) →
  (∀ i, Real.pi/2 ≤ a i ∧ a i ≤ Real.pi) →
  ∀ (n A B : E3) (X : Fin m → E3) (p q : Fin m → ℝ),
    ‖n‖ = 1 → A ≠ 0 → B ≠ 0 → A ≠ B →
    ⟪A,n⟫ = 0 → ⟪B,n⟫ = 0 → (∀ i, ⟪X i,n⟫ = 0) →
    let P := fun i => X i + p i • A
    let Q := fun i => X i + q i • B
    let bar := fun i j =>
      ‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
      ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫
    let r := fun i => (X i,p i,q i)
    let lines := fun i => segment ℝ (r i) (r (finRotate m i))
    P ∈ configurations l a → Q ∈ configurations l a →
    (∀ i, bar i (finRotate m i) ∧ bar ((finRotate m).symm i) (finRotate m i)) →
    (∃ i j, ∃ u ∈ lines i, ∃ v ∈ lines j, u.1 = v.1 ∧ (u.2.1-v.2.1)*(u.2.2-v.2.2) < 0) →
    JoinedIn (configurations l a) P Q

end
end RingSweep.RingDivision

namespace RingSweep.RingDivision
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ}
variable {A B n : E3} {t : ℝ}

/-- The added square-root term makes the squared length affine,
while keeping the component off the plane positive in the interior. -/
lemma direction (unit : ‖n‖ = 1) (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n‖^2 =
      (1-t)*‖A‖^2 + t*‖B‖^2 := by
  have g := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg ‖A-B‖)
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, an, bn,
    norm_smul,Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt g, unit]
  rw [norm_sub_sq_real]
  ring

lemma charge (x y : E3) (p : ℝ) :
    ‖x+p • y‖^2 = ‖x‖^2 + p*(‖y‖^2*p+2*⟪x,y⟫) := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma numeric {a b r s p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : p*(a*p+2*r)=q*(b*q+2*s))
    (bar : a*p=b*q ∨ a*p+2*r=b*q+2*s) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let u := (1-t)*a*p+t*b*q
    let k := (1-t)*a+t*b
    u/k * (k*(u/k) + 2*((1-t)*r+t*s)) = p*(a*p+2*r) := by
  intro u k
  have hk : 0 < k := by
    rcases ht.1.eq_or_lt with z|z
    · unfold k
      rw [← z];simpa
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos z hb)
  have g := hk.ne'
  rw [mul_div_cancel₀ _ g, div_mul_eq_mul_div,div_eq_iff g]
  have z : (a*p-b*q)*(a*p+2*r-(b*q+2*s)) = 0 :=
    bar.elim (fun h => mul_eq_zero.mpr (.inl (sub_eq_zero.mpr h)))
      (fun h => mul_eq_zero.mpr (.inr (sub_eq_zero.mpr h)))
  unfold u k
  linear_combination -t*b*e - t*(1-t)*z

lemma keep_length {x : E3} {p q : ℝ}
    (unit : ‖n‖ = 1) (ha : A ≠ 0) (hb : B ≠ 0)
    (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0) (xn : ⟪x,n⟫ = 0)
    (e : ‖x+p • A‖ = ‖x+q • B‖)
    (bar : ‖A‖^2*p = ‖B‖^2*q ∨ ‖A‖^2*p+2*⟪x,A⟫ = ‖B‖^2*q+2*⟪x,B⟫)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let u := (1-t)*‖A‖^2*p + t*‖B‖^2*q
    let d := (1-t)*‖A‖^2 + t*‖B‖^2
    let N := (1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n
    ‖x+(u/d) • N‖ = ‖x+p • A‖ := by
  have g := congrArg (fun d : ℝ => d^2) e
  dsimp only at g ⊢
  rw [charge,charge] at g
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [charge,charge x A p,direction unit an bn ht]
  simp only [inner_add_right,real_inner_smul_right,xn,mul_zero,add_zero]
  exact congrArg (fun d => ‖x‖^2+d) (numeric
    (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_pos_of_pos (norm_pos_iff.mpr hb))
    (add_left_cancel g) bar ht)

end
end RingSweep.RingDivision

namespace RingSweep.RingDivision
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ}
variable {A B n N : E3} {d r s : ℝ}

/-- Map an edge of the labelled polygon onto its swept image. -/
lemma lift_to_wire (u v : E3 × ℝ × ℝ) (N : E3) (r s d : ℝ) :
    let F := fun x : E3 × ℝ × ℝ => x.1 + ((r*x.2.1+s*x.2.2)/d) • N
    ∀ z ∈ segment ℝ (F u) (F v), ∃ x ∈ segment ℝ u v, F x = z := by
  intro F z h
  rw [segment_eq_image'] at h
  obtain ⟨t,ht,rfl⟩ := h
  rw [segment_eq_image']
  refine ⟨_,⟨t,ht,rfl⟩,?_⟩
  change u.1+t • (v.1-u.1) +
    ((r*(u.2.1+t*(v.2.1-u.2.1))+s*(u.2.2+t*(v.2.2-u.2.2)))/d) • N = _
  unfold F
  simp only [div_eq_mul_inv]
  module

lemma base_wire {u v : E3 × ℝ × ℝ} {x : E3 × ℝ × ℝ} (A : E3)
    (h : x ∈ segment ℝ u v) :
    x.1+x.2.1 • A ∈ segment ℝ (u.1+u.2.1 • A) (v.1+v.2.1 • A) := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨t,ht,?_⟩
  change _ = u.1 + t • (v.1-u.1) + (u.2.1+t*(v.2.1-u.2.1)) • A
  module

lemma base_inj {u v : E3 × ℝ × ℝ} {x : E3 × ℝ × ℝ}
    (h : x ∈ segment ℝ u v)
    (ne : u.1+u.2.1 • A ≠ v.1+v.2.1 • A)
    (e : x.1+x.2.1 • A = u.1+u.2.1 • A) : x = u := by
  rw [segment_eq_image'] at h
  obtain ⟨t,ht,rfl⟩ := h
  have g : u.1+u.2.1 • A + t • ((v.1+v.2.1 • A) - (u.1+u.2.1 • A)) =
      u.1+u.2.1 • A := by
    refine Eq.trans ?_ e
    change _ = u.1 + t • (v.1-u.1) + (u.2.1+t*(v.2.1-u.2.1)) • A
    module
  have z := (smul_eq_zero.mp (add_eq_left.mp g)).resolve_right (sub_ne_zero.mpr (Ne.symm ne))
  simp [z]

lemma base_perp {u v x : E3 × ℝ × ℝ} (h : x ∈ segment ℝ u v)
    (a : ⟪u.1,n⟫ = 0) (b : ⟪v.1,n⟫ = 0) : ⟪x.1,n⟫ = 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨t,_,rfl⟩ := h
  change ⟪u.1 + t • (v.1-u.1),n⟫ = 0
  rw [inner_add_left,real_inner_smul_left,inner_sub_left,a,b]
  ring

lemma fibre_order {p q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r*p+s*q = 0) (e : 0 ≤ p*q) : p = 0 ∧ q = 0 := by
  have a : r*p^2+s*(p*q) = 0 := by linear_combination p*h
  have z : p=0 := by
    by_contra t
    exact (add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero t))
      (mul_nonneg hs.le e)).ne' a
  rw [z,mul_zero,zero_add] at h
  exact ⟨z,(mul_eq_zero.mp h).resolve_left hs.ne'⟩

lemma line_inj (hn : 0 < ⟪N,n⟫) (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    {x y : E3 × ℝ × ℝ} (hx : ⟪x.1,n⟫ = 0) (hy : ⟪y.1,n⟫ = 0)
    (eq : x.1 + ((r*x.2.1+s*x.2.2)/d) • N = y.1 + ((r*y.2.1+s*y.2.2)/d) • N)
    (clean : x.1 = y.1 → 0 ≤ (x.2.1-y.2.1)*(x.2.2-y.2.2)) :
    x = y := by
  have e := congrArg (fun v => inner ℝ v n) eq
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hx,hy,
    zero_add,zero_add] at e
  have f := mul_right_cancel₀ hn.ne' e
  rw [f] at eq
  have a := add_right_cancel eq
  have g := (div_left_inj' hd.ne').mp f
  obtain ⟨b,c⟩ := fibre_order hr hs (by linarith only [g] :
    r*(x.2.1-y.2.1)+s*(x.2.2-y.2.2) = 0) (clean a)
  exact Prod.ext a (Prod.ext (sub_eq_zero.mp b) (sub_eq_zero.mp c))

end
end RingSweep.RingDivision

namespace RingSweep.RingDivision
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ} {A B n N : E3} {t r s d : ℝ}

/-- Two preimages at a genuine interior time give the same label. -/
lemma contact (X : Fin m → E3) (p q : Fin m → ℝ)
    (xn : ∀ i, ⟪X i,n⟫ = 0) (hn : 0 < ⟪N,n⟫)
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (i j : Fin m) (z : E3) :
    let D := fun k => (X k,p k,q k)
    let L := fun k => segment ℝ (D k) (D (finRotate m k))
    let F := fun x : E3 × ℝ × ℝ => x.1 + ((r*x.2.1+s*x.2.2)/d) • N
    let v := fun k => F (D k)
    (∀ u ∈ L i, ∀ w ∈ L j, u.1 = w.1 → 0 ≤ (u.2.1-w.2.1)*(u.2.2-w.2.2)) →
    z ∈ edge v i → z ∈ edge v j → ∃ u ∈ L i, u ∈ L j ∧ F u = z := by
  intro D L F v order zi zj
  obtain ⟨x,hx,ex⟩ := lift_to_wire (D i) (D (finRotate m i)) N r s d z zi
  obtain ⟨y,hy,ey⟩ := lift_to_wire (D j) (D (finRotate m j)) N r s d z zj
  have ox := base_perp hx (xn i) (xn _)
  have oy := base_perp hy (xn j) (xn _)
  have e := line_inj hn hd hr hs ox oy (ex.trans ey.symm) (order x hx y hy)
  exact ⟨x,hx,e.symm ▸ hy,ex⟩

lemma no_cross (ml : ∀ i, 0 < l i) (X : Fin m → E3) (p q : Fin m → ℝ)
    (xn : ∀ i, ⟪X i,n⟫ = 0) (hn : 0 < ⟪N,n⟫)
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s) :
    let D := fun k => (X k,p k,q k)
    let L := fun k => segment ℝ (D k) (D (finRotate m k))
    let P := fun i => X i + p i • A
    let v := fun k => X k + ((r*p k+s*q k)/d) • N
    P ∈ configurations l a →
    (¬ ∃ i j, ∃ u ∈ L i, ∃ w ∈ L j, u.1 = w.1 ∧ (u.2.1-w.2.1)*(u.2.2-w.2.2) < 0) →
    (∀ i, dist (v i) (v (finRotate m i)) = l i) →
    (∀ i, dist (v ((finRotate m).symm i)) (v (finRotate m i)) =
      dist (P ((finRotate m).symm i)) (P (finRotate m i))) →
    v ∈ configurations l a := by
  intro D L P v start clean len diag
  have good (i j : Fin m) (u : E3 × ℝ × ℝ) (hu : u ∈ L i)
      (w : E3 × ℝ × ℝ) (hw : w ∈ L j) (e : u.1=w.1) :
      0 ≤ (u.2.1-w.2.1)*(u.2.2-w.2.2) :=
    le_of_not_gt fun g => clean ⟨i,j,u,hu,w,hw,e,g⟩
  have useLine (i : Fin m) (u : E3 × ℝ × ℝ) (hi : u ∈ L i) :
      u.1 + u.2.1 • A ∈ edge P i :=
    base_wire (u:=D i) (v:=D (finRotate m i)) (x:=u) A hi
  refine ⟨len,match_angles ml start len diag,?_,?_⟩
  · intro i j e z hz
    obtain ⟨u,hi,hj,g⟩ := contact X p q xn hn hd hr hs i j z (good i j) hz.1 hz.2
    have joint : u.1 + u.2.1 • A = P j :=
      start.2.2.1 i j e ⟨useLine i u hi,useLine j u hj⟩
    have nonzero : P j ≠ P (finRotate m j) :=
      dist_pos.mp (by rw [start.1 j];exact ml j)
    have h : u = D j := base_inj (A:=A) (u:=D j) (v:=D (finRotate m j)) (x:=u) hj nonzero joint
    rw [h] at g
    exact Set.mem_singleton_iff.mpr g.symm
  · intro i j n a b
    apply Set.disjoint_left.mpr
    intro z zi zj
    obtain ⟨u,hi,hj,_⟩ := contact X p q xn hn hd hr hs i j z (good i j) zi zj
    exact Set.disjoint_left.mp (start.2.2.2 i j n a b) (useLine i u hi) (useLine j u hj)

end
end RingSweep.RingDivision

namespace RingSweep.RingDivision
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ}
variable {A B n : E3} {t : ℝ}

lemma rail_metric (X : Fin m → E3) (p q : Fin m → ℝ)
    (unit : ‖n‖ = 1) (ha : A ≠ 0) (hb : B ≠ 0)
    (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0) (xn : ∀ i, ⟪X i,n⟫ = 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : Fin m) :
    let P := fun i => X i + p i • A
    let Q := fun i => X i + q i • B
    let r := (1-t)*‖A‖^2
    let s := t*‖B‖^2
    let N := (1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n
    let v := fun k => X k + ((r*p k+s*q k)/(r+s)) • N
    (‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
      ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫) →
    dist (P i) (P j) = dist (Q i) (Q j) → dist (v i) (v j) = dist (P i) (P j) := by
  intro P Q r s N v bar e
  dsimp only [v,P,Q] at e ⊢
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm,add_sub_add_comm (X i) (q i • B),
    ← sub_smul,← sub_smul] at e
  have jn : ⟪X i-X j,n⟫=0 := by rw [inner_sub_left,xn,xn,sub_zero]
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm,add_sub_add_comm (X i) (p i • A),
    ← sub_smul, ← sub_smul]
  rw [show (r*p i+s*q i)/(r+s)-(r*p j+s*q j)/(r+s) =
      (r*(p i-p j)+s*(q i-q j))/(r+s) by ring]
  exact keep_length unit ha hb an bn jn e bar ht

lemma route (ml : ∀ i, 0 < l i) (X : Fin m → E3) (p q : Fin m → ℝ)
    (unit : ‖n‖ = 1) (ha : A ≠ 0) (hb : B ≠ 0) (ne : A ≠ B)
    (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0) (xn : ∀ i, ⟪X i,n⟫ = 0) :
    let P := fun i => X i + p i • A
    let Q := fun i => X i + q i • B
    let bar := fun i j =>
      ‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
      ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫
    let d := fun i => (X i,p i,q i)
    let lines := fun i => segment ℝ (d i) (d (finRotate m i))
    P ∈ configurations l a → Q ∈ configurations l a →
    (∀ i, bar i (finRotate m i) ∧ bar ((finRotate m).symm i) (finRotate m i)) →
    (¬ ∃ i j, ∃ u ∈ lines i, ∃ v ∈ lines j, u.1 = v.1 ∧ (u.2.1-v.2.1)*(u.2.2-v.2.2) < 0) →
    JoinedIn (configurations l a) P Q := by
  intro P Q bar d lines start finish bars clean
  let r := fun t : ℝ => (1-t)*‖A‖^2
  let s := fun t : ℝ => t*‖B‖^2
  let N := fun t : ℝ => (1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n
  let v := fun (t : ℝ) k => X k + ((r t*p k+s t*q k)/(r t+s t)) • N t
  have a₀ := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have b₀ := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have e0 : v 0 = P := by
    funext i
    simp [v,r,s,N,P,mul_div_cancel_left₀ _ a₀.ne']
  have e1 : v 1 = Q := by
    funext i
    simp [v,r,s,N,Q,mul_div_cancel_left₀ _ b₀.ne']
  have pos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < r t+s t := by
    rcases ht.1.eq_or_lt with e|e
    · simpa [← e,r,s] using a₀
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) a₀.le) (mul_pos e b₀)
  apply JoinedIn.ofLine (f:=v) _ e0 e1
  · rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,e0]
      exact start
    rcases ht.2.eq_or_lt with k|k
    · rw [k,e1]
      exact finish
    have g : 0 < ⟪N t,n⟫ := by
      unfold N
      simp only [inner_add_left,real_inner_smul_left,an,bn,real_inner_self_eq_norm_sq,
        unit,one_pow,mul_zero,zero_add,mul_one]
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos e (sub_pos.mpr k))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))))
    have u := rail_metric X p q unit ha hb an bn xn ht
    have z : 0 < r t := mul_pos (sub_pos.mpr k) a₀
    have w : 0 < s t := mul_pos e b₀
    exact no_cross ml X p q xn g (pos t ht) z w start clean
      (fun i => (u _ _ (bars i).1 ((start.1 i).trans (finish.1 i).symm)).trans (start.1 i))
      (fun i => u _ _ (bars i).2 (chords_equal finish start i))
  · apply continuousOn_pi.mpr
    intro i
    have den : ∀ x ∈ unitInterval, r x + s x ≠ 0 := fun x h => (pos x h).ne'
    have ratio : ContinuousOn (fun t => (r t*p i + s t*q i)/(r t+s t)) unitInterval := by
      apply ContinuousOn.div _ _ den <;> unfold r s <;> fun_prop
    dsimp only [v,N]
    fun_prop

end
end RingSweep.RingDivision

namespace RingSweep.RingDivision
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped RealInnerProductSpace
noncomputable section

theorem reduce : H1 → H2 →
    ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → (∀ i, 0 < l i) →
    (∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w := by
  intro h1 h2 m l a hm ml ma v w hv hw fv fw
  by_contra bad
  have found := not_not.mp (mt (h1 m l a hm ml ma v w hv hw fv fw) bad)
  obtain ⟨n,A,B,X,p,q,unit,ha,hb,d,an,bn,xn,em,eq,bars⟩ := found
  let P := fun i => X i+p i • A
  let Q := fun i => X i+q i • B
  have j := congruent_path (w:=P) ml hv fv em
  have k := congruent_path (w:=Q) ml hw fw eq
  have u := j.target_mem
  have y := k.target_mem
  apply bad
  apply j.trans
  refine JoinedIn.trans ?_ k.symm
  by_contra hn
  have clean := mt (h2 m l a hm ml ma n A B X p q unit ha hb d an bn xn u y bars) hn
  exact hn (route ml X p q unit ha hb d an bn xn u y bars clean)

end
end RingSweep.RingDivision

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

/-- A unit complex number represents a planar rotation z ↦ uz
or a planar reflection z ↦ u conj z. -/
def OnCircle (u : ℂ) : Prop := u * conj u = 1

def phase (u : ℂ) := u / conj u

def det (a b : ℂ) := a * conj b - b * conj a

lemma invol (z : ℂ) : conj (conj z) = z := by simp

variable {u v a b x y : ℂ}

lemma OnCircle.nonzero (h : OnCircle u) : u ≠ 0 := by
  rintro rfl
  simp [OnCircle] at h

lemma OnCircle.mul (h : OnCircle u) (k : OnCircle v) : OnCircle (u*v) := by
  unfold OnCircle at *
  rw [map_mul]
  calc
    _ = (u*conj u)*(v*conj v) := by ring
    _ = 1 := by rw [h,k,one_mul]

lemma OnCircle.div (h : OnCircle u) (k : OnCircle v) : OnCircle (u/v) := by
  unfold OnCircle at *
  rw [map_div₀,div_mul_div_comm,h,k,div_one]

lemma OnCircle.neg (h : OnCircle u) : OnCircle (-u) := by
  unfold OnCircle at *
  rw [map_neg,neg_mul_neg,h]

lemma onPhase (h : u ≠ 0) : OnCircle (phase u) := by
  unfold OnCircle phase
  rw [map_div₀,invol,div_mul_div_comm,mul_comm (conj u),div_self]
  exact mul_ne_zero h ((map_ne_zero _).mpr h)

lemma phase_times (h : u ≠ 0) : phase u * conj u = u :=
  div_mul_cancel₀ _ ((map_ne_zero _).mpr h)

lemma phase_iff (h : u ≠ 0) (x : ℂ) : phase u = x ↔ u = x * conj u :=
  div_eq_iff ((map_ne_zero _).mpr h)

lemma parallel (ha : a ≠ 0) (hb : b ≠ 0) :
    det a b = 0 ↔ phase a = phase b := by
  unfold det phase
  rw [sub_eq_zero,div_eq_div_iff ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)]

lemma det_zero_self (x : ℂ) : det x x = 0 := sub_self _

/-- Distinct rotation/reflection types agree on a line. -/
lemma agreement {c d : ℂ} (hc : c ≠ 0) (ex : c*x = d*conj x)
    (ey : c*y = d*conj y) : det x y = 0 := by
  unfold det
  apply mul_left_cancel₀ hc
  rw [mul_zero]
  linear_combination conj y * ex - conj x * ey

def listBar (r s t v w : ℂ) : Prop :=
  w = v ∨ w = r*v ∨ w = s*conj v ∨ w = t*conj v

def tri (r s t v w x y : ℂ) : Prop :=
  listBar r s t v w ∧ listBar r s t x y ∧ listBar r s t (v+x) (w+y)

lemma pigeon {c s t : ℂ} (hc : c ≠ 0) (hne : det x y ≠ 0)
    (hx : c*x = s*conj x ∨ c*x = t*conj x)
    (hy : c*y = s*conj y ∨ c*y = t*conj y)
    (hz : c*(x+y) = s*conj (x+y) ∨ c*(x+y) = t*conj (x+y)) : False := by
  have hyz : det y (x+y) ≠ 0 := by
    intro p
    apply hne
    unfold det at *
    rw [map_add] at p
    linear_combination -p
  have hxz : det x (x+y) ≠ 0 := by
    intro p
    apply hne
    unfold det at *
    rw [map_add] at p
    linear_combination p
  rcases hx with h|h <;> rcases hy with k|k <;> rcases hz with l|l
  all_goals first
    | exact hne (agreement hc h k)
    | exact hyz (agreement hc k l)
    | exact hxz (agreement hc h l)

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

variable {r s t g x y : ℂ}

lemma sides (h : det x y ≠ 0) : x ≠ 0 ∧ y ≠ 0 ∧ x+y ≠ 0 := by
  constructor
  · rintro rfl
    simp [det] at h
  constructor
  · rintro rfl
    simp [det] at h
  intro e
  have a : x = -y := eq_neg_of_add_eq_zero_left e
  rw [a] at h
  simp [det] at h

lemma rotBar (e : x ≠ 0) (a : g ≠ 1) (b : g ≠ r)
    (h : listBar r s t x (g*x)) : g*x = s*conj x ∨ g*x = t*conj x := by
  rcases h with h|h|h
  · exact (a (mul_right_cancel₀ e (h.trans (one_mul _).symm))).elim
  · exact (b (mul_right_cancel₀ e h)).elim
  · exact h

theorem rotating (h : det x y ≠ 0) (nz : g ≠ 0) :
    tri r s t x (g*x) y (g*y) ↔ g = 1 ∨ g = r := by
  constructor
  · rintro ⟨a,b,d⟩
    rw [← mul_add] at d
    obtain ⟨p,q,f⟩ := sides h
    by_contra e
    obtain ⟨l,k⟩ := not_or.mp e
    exact pigeon nz h (rotBar p l k a) (rotBar q l k b) (rotBar f l k d)
  rintro (rfl|rfl)
  · simp [tri,listBar]
  · simp [tri,listBar,mul_add]

lemma revBar (e : x ≠ 0) (a : g ≠ s) (b : g ≠ t)
    (h : listBar r s t x (g*conj x)) :
    g*conj x = 1*conj (conj x) ∨ g*conj x = r*conj (conj x) := by
  rw [invol,one_mul]
  have hx : conj x ≠ 0 := (map_ne_zero _).mpr e
  rcases h with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact (a (mul_right_cancel₀ hx h)).elim
  · exact (b (mul_right_cancel₀ hx h)).elim

theorem reflecting (h : det x y ≠ 0) (nz : g ≠ 0) :
    tri r s t x (g*conj x) y (g*conj y) ↔ g = s ∨ g = t := by
  constructor
  · rintro ⟨a,b,d⟩
    rw [← mul_add,← map_add] at d
    obtain ⟨p,q,f⟩ := sides h
    by_contra e
    obtain ⟨l,k⟩ := not_or.mp e
    have u : det (conj x) (conj y) ≠ 0 := by
      intro m
      apply h
      unfold det at *
      rw [invol,invol] at m
      linear_combination -m
    have j := revBar f l k d
    rw [map_add] at j
    exact pigeon nz u (revBar p l k a) (revBar q l k b) j
  rintro (rfl|rfl)
  · simp [tri,listBar,map_add,mul_add]
  · simp [tri,listBar,map_add,mul_add]

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

variable {r s t a b d : ℂ}

lemma OnCircle.sqrt {z : ℂ} (h : OnCircle (z^2)) : OnCircle z := by
  unfold OnCircle at *
  rw [map_pow,← mul_pow] at h
  rcases sq_eq_one_iff.mp h with e|e
  · exact e
  rw [Complex.mul_conj] at e
  have n := congrArg Complex.re e
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.one_re] at n
  linarith [Complex.normSq_nonneg z]

lemma dirChoice (hr : OnCircle r) (hs : OnCircle s) (ht : OnCircle t)
    (ns : r ≠ -1 ∨ t ≠ -s) :
    ∃ a : ℂ, OnCircle a ∧ a^2 = s*t/r ∧ a ≠ -s ∧ r*a ≠ -s := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (s*t/r) (n:=2) (by decide)
  have hu : OnCircle z := OnCircle.sqrt (h.symm ▸ (hs.mul ht).div hr)
  suffices (z ≠ -s ∧ r*z ≠ -s) ∨ (-z ≠ -s ∧ r*(-z) ≠ -s) by
    rcases this with hx|hx
    · exact ⟨z,hu,h,hx⟩
    · exact ⟨-z,hu.neg,by rw [neg_sq,h],hx⟩
  have bad (a : ℂ) (u : a^2 = s*t/r) (e : a = -s) (f : r*a = s) : False := by
    subst a
    have b : r = -1 := by
      apply mul_right_cancel₀ hs.nonzero
      linear_combination -f
    have l : t = -s := by
      have k := (eq_div_iff hr.nonzero).mp u
      rw [b] at k
      apply mul_left_cancel₀ hs.nonzero
      linear_combination -k
    exact ns.elim (fun n => n b) (fun n => n l)
  by_contra no
  obtain ⟨x,y⟩ := not_or.mp no
  simp only [not_and_or,ne_eq,not_not,mul_neg,neg_inj] at x y
  rcases x with x|x <;> rcases y with y|y
  · exact hs.nonzero (by linear_combination (1/2 : ℂ) * (x-y))
  · exact bad z h x y
  · exact bad (-z) (by rw [neg_sq,h]) (by rw [y]) (by rw [mul_neg,x,neg_neg])
  · exact hs.nonzero (by linear_combination (1/2 : ℂ) * (x-y))

lemma prescribed (hs : OnCircle s) : ∃ d : ℂ, d ≠ 0 ∧ phase d = -s := by
  by_cases h : s = 1
  · subst s
    refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
    rw [phase_iff Complex.I_ne_zero,Complex.conj_I]
    ring
  have h1 : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨1-s,h1,(phase_iff h1 _).mpr ?_⟩
  rw [map_sub,map_one]
  unfold OnCircle at hs
  linear_combination -hs

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

structure Basis (A B : ℂ) : Prop where
  left : A ≠ 0
  right : B ≠ 0
  free : det A B ≠ 0

def spin (A B : ℂ) : ℂ := phase B / phase A
def flip (A B : ℂ) : ℂ := -phase (A-B)
def other (A B : ℂ) : ℂ := phase A * phase B / flip A B

variable {r s t a b d A B : ℂ}

lemma Basis.different (h : Basis A B) : A - B ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  rw [e] at h
  exact h.free (det_zero_self _)

lemma Basis.spin_diff (h : Basis A B) : spin A B ≠ 1 := by
  unfold spin
  rw [Ne,div_eq_iff (onPhase h.left).nonzero,one_mul]
  exact fun e => h.free ((parallel h.left h.right).mpr e.symm)

lemma recover (ha : OnCircle a) (hr : OnCircle r) (r1 : r ≠ 1)
    (hd : d ≠ 0) (badA : phase d ≠ r*a) (badB : phase d ≠ a) :
    ∃ A B, A-B=d ∧ Basis A B ∧ phase A = a ∧ phase B = r*a := by
  let P := (d-r*a*conj d)/(1-r)
  have k : 1-r ≠ 0 := sub_ne_zero.mpr r1.symm
  have e : (1-r)*P = d-r*a*conj d := mul_div_cancel₀ _ k
  have en : P ≠ 0 := by
    intro n
    rw [n,mul_zero] at e
    exact badA ((phase_iff hd _).mpr (sub_eq_zero.mp e.symm))
  have fn : P-d ≠ 0 := by
    intro n
    rw [sub_eq_zero.mp n] at e
    apply badB
    apply (phase_iff hd _).mpr
    apply mul_left_cancel₀ hr.nonzero
    linear_combination -e
  have u := congrArg (starRingEnd ℂ) e
  simp only [map_sub,map_mul,map_one,invol] at u
  have w : P = a * conj P := by
    apply mul_left_cancel₀ k
    unfold OnCircle at hr ha
    linear_combination e + r*a*u + (a*conj P - a*conj a*d)*hr - d*ha
  have x : P-d = r*a*conj (P-d) := by
    rw [map_sub]
    linear_combination e + r*w
  have z := (phase_iff en _).mpr w
  have y := (phase_iff fn _).mpr x
  refine ⟨P,P-d,by ring,⟨en,fn,?_⟩,z,y⟩
  intro eq
  have g := (parallel en fn).mp eq
  rw [z,y] at g
  exact r1 (mul_right_cancel₀ ha.nonzero (g.symm.trans (one_mul a).symm))

theorem realize (hr : OnCircle r) (hs : OnCircle s) (ht : OnCircle t)
    (r1 : r ≠ 1) (ns : r ≠ -1 ∨ t ≠ -s) :
    ∃ A B, Basis A B ∧ spin A B = r ∧ flip A B = s ∧ other A B = t := by
  obtain ⟨a,ha,e,na,nb⟩ := dirChoice hr hs ht ns
  obtain ⟨d,hd,fd⟩ := prescribed hs
  obtain ⟨P,Q,k,h,u,v⟩ := recover ha hr r1 hd (fd.symm ▸ nb.symm) (fd.symm ▸ na.symm)
  have f : flip P Q = s := by rw [flip,k,fd,neg_neg]
  refine ⟨P,Q,h,?_,f,?_⟩
  · rw [spin,u,v,mul_div_cancel_right₀ _ ha.nonzero]
  · rw [other,f,u,v,div_eq_iff hs.nonzero]
    linear_combination (eq_div_iff hr.nonzero).mp e

theorem exceptional (h : Basis A B) (e : spin A B = -1) :
    other A B ≠ -flip A B := by
  let a := phase A
  let b := phase B
  let s := flip A B
  have hs : OnCircle s := (onPhase h.different).neg
  have k : b = -a := by
    rw [spin,div_eq_iff (onPhase h.left).nonzero,neg_one_mul] at e
    exact e
  intro bad
  have z : a*b = -s*s := (div_eq_iff hs.nonzero).mp bad
  have w : a^2 = s^2 := by
    rw [k] at z
    linear_combination -z
  have y : A-B = -s*conj (A-B) := by
    unfold s flip
    rw [neg_neg,phase_times h.different]
  rw [map_sub] at y
  have ya : A = a*conj A := (phase_times h.left).symm
  have yb : B = b*conj B := (phase_times h.right).symm
  rw [k] at yb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with p|p
  · rw [p] at ya yb
    exact h.left (by linear_combination (1/2 : ℂ) * (y+ya+yb))
  · rw [p] at ya yb
    exact h.right (by linear_combination (1/2 : ℂ) * (ya+yb-y))

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

variable {A B x y v w : ℂ}

lemma skew (x y : ℂ) : conj (det x y) = -det x y := by
  simp only [det,map_sub,map_mul,invol]
  ring

lemma ratio_real (x y a b : ℂ) :
    ∃ u : ℝ, (u:ℂ) = det x y / det a b := by
  let z := det x y / det a b
  have h : conj z = z := by rw [show z = _ from rfl,map_div₀,skew,skew,neg_div_neg_eq]
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  refine ⟨z.re,?_⟩
  change (z.re:ℂ) = z
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im]
    linarith

/-- Given any two endpoint coordinates, solve the two equations for the mark. -/
theorem coordinates (h : Basis A B) (v w : ℂ) :
    ∃ (x : ℂ) (p q : ℝ), v = x + p*A ∧ w = x + q*B := by
  obtain ⟨p,a⟩ := ratio_real (v-w) B A B
  obtain ⟨q,b⟩ := ratio_real (v-w) A A B
  rw [eq_div_iff h.free] at a b
  refine ⟨v-p*A,p,q,by ring,?_⟩
  apply mul_left_cancel₀ h.free
  unfold det at *
  linear_combination A*a - B*b

lemma parallel_change (h : v * conj v = w * conj w) {d : ℂ} (nz : d ≠ 0) :
    det (v-w) d = 0 ↔ w = v ∨ w = -phase d * conj v := by
  have g : (v-w)*(w*conj d+d*conj v) = w*det (v-w) d := by
    rw [det,map_sub]
    linear_combination d*h
  have e : w = -phase d * conj v ↔ w*conj d+d*conj v = 0 := by
    rw [phase,← neg_div,mul_comm (-d / _),← mul_div_assoc,eq_div_iff ((map_ne_zero _).mpr nz)]
    constructor <;> intro t <;> linear_combination t
  rw [e]
  constructor
  · intro t
    rw [t,mul_zero] at g
    exact (mul_eq_zero.mp g).imp_left (fun k => (sub_eq_zero.mp k).symm)
  rintro (rfl|r)
  · simp [det]
  by_cases u : w = 0
  · rw [u,map_zero,mul_zero] at h
    rcases mul_eq_zero.mp h with h|h
    · simp [h,u,det]
    · have hy := (map_eq_zero (starRingEnd ℂ)).mp h
      simp [hy,u,det]
  rw [r,mul_zero] at g
  exact (mul_eq_zero.mp g.symm).resolve_left u

def dual (z : ℂ) : ℂ := (conj z)⁻¹

lemma dual_phase (h : Basis A B) :
    dual A - dual B ≠ 0 ∧ -phase (dual A - dual B) = other A B := by
  have u := h.left
  have v := h.right
  have a : conj A ≠ 0 := (map_ne_zero _).mpr u
  have b : conj B ≠ 0 := (map_ne_zero _).mpr v
  have c := h.different
  have d : conj A - conj B ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero _).mpr c
  have s : dual A - dual B ≠ 0 := by
    unfold dual
    exact sub_ne_zero.mpr (fun e => d (sub_eq_zero.mpr (inv_injective e)))
  refine ⟨s,?_⟩
  have k : -phase (A-B) ≠ 0 := neg_ne_zero.mpr (onPhase h.different).nonzero
  rw [other,flip,eq_div_iff k,neg_mul_neg]
  unfold phase dual
  rw [map_sub,map_sub,map_inv₀,map_inv₀,invol,invol]
  have j : A⁻¹ - B⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun e => c (sub_eq_zero.mpr (inv_injective e)))
  have r : B-A ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp c).symm
  have r1 : -A+B ≠ 0 := by rwa [add_comm,← sub_eq_add_neg]
  field_simp
  ring

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

variable {A B X : ℂ} {p q : ℝ}

lemma dual_nz {x : ℂ} (h : x ≠ 0) : dual x ≠ 0 :=
  inv_ne_zero ((map_ne_zero _).mpr h)

lemma dual_same (x : ℂ) : phase (dual x) = phase x := by
  rw [phase,dual,phase,map_inv₀,invol,inv_div_inv]

lemma Basis.both (h : Basis A B) : Basis (dual A) (dual B) := by
  refine ⟨dual_nz h.left,dual_nz h.right,?_⟩
  intro k
  have w := (parallel (dual_nz h.left) (dual_nz h.right)).mp k
  rw [dual_same,dual_same] at w
  exact h.free ((parallel h.left h.right).mpr w)

lemma axis_line (h : Basis A B) (x : ℂ) (p q : ℝ) :
    det (x + p*A - (x+q*B)) (A-B) = 0 ↔ p = q := by
  have e : det (x+p*A - (x+q*B)) (A-B) = ((q:ℂ)-p)*det A B := by
    simp only [det,map_sub,map_add,map_mul,Complex.conj_ofReal]
    ring
  rw [e,mul_eq_zero,or_iff_left h.free,sub_eq_zero,Complex.ofReal_inj,eq_comm]

def mass (z : ℂ) (p : ℝ) : ℝ := Complex.normSq z*p

def stress (x z : ℂ) (p : ℝ) : ℝ := mass z p + 2*(x.re*z.re+x.im*z.im)

def allowed (A B X : ℂ) (p q : ℝ) : Prop :=
  mass A p = mass B q ∨ stress X A p = stress X B q

lemma represent {A : ℂ} (ha : A ≠ 0) (p : ℝ) :
    (mass A p : ℂ) * dual A = p * A := by
  rw [mass,Complex.ofReal_mul,← Complex.mul_conj,dual]
  have nc : conj A ≠ 0 := (map_ne_zero _).mpr ha
  field_simp

lemma second_axis (h : Basis A B) (x : ℂ) (p q : ℝ) :
    det (x + p*A - (x+q*B)) (dual A-dual B) = 0 ↔ mass A p = mass B q := by
  have e := axis_line h.both x (mass A p) (mass B q)
  rw [represent h.left,represent h.right] at e
  exact e

lemma stressC (x z : ℂ) (p : ℝ) :
    (stress x z p : ℂ) = (p:ℂ)*z*conj z+x*conj z+z*conj x := by
  rw [stress,mass,Complex.normSq_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im] <;> ring

lemma energy (x z : ℂ) (p : ℝ) :
    (x+p*z)*conj (x+p*z) = x*conj x+((p*stress x z p : ℝ):ℂ) := by
  rw [Complex.ofReal_mul,stressC,map_add,map_mul,Complex.conj_ofReal]
  ring

lemma scalar (h : Basis A B) {a b : ℝ} :
    A*(a:ℂ) = B*(b:ℂ) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro e
    have f := congrArg (starRingEnd ℂ) e
    simp only [map_mul,Complex.conj_ofReal] at f
    have u : (a:ℂ)*det A B = 0 := by
      unfold det
      linear_combination (conj B)*e - B*f
    have w := (mul_eq_zero.mp u).resolve_right h.free
    rw [w,mul_zero] at e
    have g := (mul_eq_zero.mp e.symm).resolve_left h.right
    exact ⟨Complex.ofReal_eq_zero.mp w,Complex.ofReal_eq_zero.mp g⟩
  · rintro ⟨rfl,rfl⟩
    simp

lemma bothZero (h : Basis A B) (x : ℂ) (p q : ℝ) :
    x + q*B = spin A B * (x + p*A) ↔ stress x A p = 0 ∧ stress x B q = 0 := by
  have u := h.left
  have b : conj B ≠ 0 := (map_ne_zero _).mpr h.right
  rw [and_comm,← scalar h,stressC,stressC,spin,phase,phase,div_div_div_eq]
  have g : conj B*(A:ℂ) ≠ 0 := mul_ne_zero b u
  rw [div_mul_eq_mul_div,eq_div_iff g]
  constructor <;> intro e <;> linear_combination e

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

variable {A B x : ℂ} {p q : ℝ}

/-- Exact test of the midpoint condition under matching endpoint lengths. -/
theorem bar_iff (h : Basis A B)
    (e : (x+p*A)*conj (x+p*A) = (x+q*B)*conj (x+q*B)) :
    allowed A B x p q ↔ listBar (spin A B) (flip A B) (other A B) (x+p*A) (x+q*B) := by
  have a := (axis_line h x p q).symm.trans (parallel_change e h.different)
  obtain ⟨h1,h2⟩ := dual_phase h
  have b := (second_axis h x p q).symm.trans (parallel_change e h1)
  rw [h2] at b
  rw [energy,energy,add_right_inj,Complex.ofReal_inj] at e
  unfold listBar allowed
  constructor
  · rintro (k|k)
    · exact (b.mp k).imp_right (fun l => Or.inr (Or.inr l))
    rw [← k] at e
    by_cases z : stress x A p = 0
    · exact Or.inr (Or.inl ((bothZero h x p q).mpr ⟨z,k.symm.trans z⟩))
    exact (a.mp (mul_right_cancel₀ z e)).imp_right (fun l => Or.inr (Or.inl l))
  rintro (k|k|k|k)
  · exact Or.inl (b.mpr (Or.inl k))
  · obtain ⟨u,v⟩ := (bothZero h x p q).mp k
    exact Or.inr (u.trans v.symm)
  · have g := a.mpr (Or.inr k)
    subst q
    by_cases z : p = 0
    · left
      simp [mass,z]
    exact Or.inr (mul_left_cancel₀ z e)
  · exact Or.inl (b.mpr (Or.inr k))

/-- When the two prescribed rotations and the two prescribed reflections
are available for each bar, the directions can be chosen independently
of the number of vertices. -/
theorem metric_exists {r s t : ℂ}
    (hr : OnCircle r) (hs : OnCircle s) (ht : OnCircle t)
    (r1 : r ≠ 1) (ns : r ≠ -1 ∨ t ≠ -s)
    {ι : Type} (v w : ι → ℂ) (bar : ι → ι → Prop)
    (he : ∀ i j, bar i j → (v i - v j)*conj (v i - v j) = (w i - w j)*conj (w i - w j))
    (hl : ∀ i j, bar i j → listBar r s t (v i-v j) (w i-w j)) :
    ∃ (A B : ℂ) (X : ι → ℂ) (p q : ι → ℝ),
      Basis A B ∧ (∀ i, v i = X i + p i*A) ∧ (∀ i, w i = X i + q i*B) ∧
      ∀ i j, bar i j → allowed A B (X i-X j) (p i-p j) (q i-q j) := by
  obtain ⟨a,b,h,k,l,f⟩ := realize hr hs ht r1 ns
  choose X p q u d using fun i => coordinates h (v i) (w i)
  refine ⟨a,b,X,p,q,h,u,d,?_⟩
  intro i j hj
  have z : v i - v j = (X i-X j) + ((p i-p j:ℝ):ℂ)*a := by
    rw [u i,u j,Complex.ofReal_sub]
    ring
  have z' : w i - w j = (X i-X j) + ((q i-q j:ℝ):ℂ)*b := by
    rw [d i,d j,Complex.ofReal_sub]
    ring
  have hh := he i j hj
  rw [z,z'] at hh
  rw [bar_iff h hh,k,l,f,← z,← z']
  exact hl i j hj

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

variable {A B : ℂ} {ι : Type}

/-- Metric fit for prescribed coordinates. There are no segment tests here. -/
def fitted (v w : ι → ℂ) (bar : ι → ι → Prop) : Prop :=
  ∃ (A B : ℂ) (X : ι → ℂ) (p q : ι → ℝ),
      Basis A B ∧ (∀ i, v i = X i + p i*A) ∧ (∀ i, w i = X i + q i*B) ∧
      ∀ i j, bar i j → allowed A B (X i-X j) (p i-p j) (q i-q j)

def roster (v w : ι → ℂ) (bar : ι → ι → Prop) : Prop :=
  ∃ r s t : ℂ, OnCircle r ∧ OnCircle s ∧ OnCircle t ∧
    r ≠ 1 ∧ (r ≠ -1 ∨ t ≠ -s) ∧
    ∀ i j, bar i j → listBar r s t (v i-v j) (w i-w j)

lemma Basis.circles (h : Basis A B) :
    OnCircle (spin A B) ∧ OnCircle (flip A B) ∧ OnCircle (other A B) := by
  have x := onPhase h.left
  have y := onPhase h.right
  have z : OnCircle (flip A B) := (onPhase h.different).neg
  exact ⟨y.div x,z,(x.mul y).div z⟩

theorem fit_iff (v w : ι → ℂ) (bar : ι → ι → Prop)
    (he : ∀ i j, bar i j → (v i - v j)*conj (v i - v j) = (w i - w j)*conj (w i - w j)) :
    fitted v w bar ↔ roster v w bar := by
  constructor
  · rintro ⟨a,b,X,p,q,h,u,d,localFit⟩
    obtain ⟨hr,hs,ht⟩ := h.circles
    refine ⟨spin a b,flip a b,other a b,hr,hs,ht,h.spin_diff,?_,?_⟩
    · exact or_iff_not_imp_left.mpr (fun k => exceptional h (not_not.mp k))
    intro i j hj
    have z : v i - v j = (X i-X j) + ((p i-p j:ℝ):ℂ)*a := by
      rw [u i,u j,Complex.ofReal_sub]
      ring
    have z' : w i - w j = (X i-X j) + ((q i-q j:ℝ):ℂ)*b := by
      rw [d i,d j,Complex.ofReal_sub]
      ring
    have hh := he i j hj
    rw [z,z'] at hh ⊢
    exact (bar_iff h hh).mp (localFit i j hj)
  rintro ⟨r,s,t,hr,hs,ht,g,ns,n⟩
  exact metric_exists hr hs ht g ns v w bar he n

/-- A rigid coordinate chart for the plane z=0. -/
def to3 (x : ℂ) : OMA.S_fixed_angle_ring_nonacute_flat_connected.E3 :=
  !₂[x.re,x.im,0]

def mkFrame (A B : ℂ) : Frame := ⟨A.re,A.im,B.re,B.im⟩

def mkMark (A B x : ℂ) (p q : ℝ) : Mark := ![x.re,x.im,mass A p,mass B q]

lemma good (h : Basis A B) : (mkFrame A B).Good := by
  have u := Complex.normSq_pos.mpr h.left
  have v := Complex.normSq_pos.mpr h.right
  have z := Complex.normSq_pos.mpr h.different
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at u v z
  constructor
  · simpa only [Frame.L,mkFrame,sq] using u
  · simpa only [Frame.R,mkFrame,sq] using v
  · simpa only [Frame.gap,mkFrame,sq] using z

lemma fixed_mark {x y : ℂ} {p q r s : ℝ} (h : allowed A B (x-y) (p-r) (q-s)) :
    (mkFrame A B).fixed (mkMark A B x p q) (mkMark A B y r s) := by
  simp only [Frame.fixed,Frame.W,Frame.P,Frame.X,Frame.Y,mix_one,mix_zero]
  change mass B q - mass B s = mass A p - mass A r ∨
    mass B q - mass B s + 2*((x.re-y.re)*B.re+(x.im-y.im)*B.im) =
    mass A p - mass A r + 2*((x.re-y.re)*A.re+(x.im-y.im)*A.im)
  rcases h with h|h
  · left
    unfold mass at *
    linear_combination -h
  · right
    simp only [stress,Complex.sub_re,Complex.sub_im,mass] at h ⊢
    linear_combination -h

lemma end_mark (h : Basis A B) (x : ℂ) (p q : ℝ) :
    (mkFrame A B).place 0 (mkMark A B x p q) = to3 (x+p*A) ∧
      (mkFrame A B).place 1 (mkMark A B x p q) = to3 (x+q*B) := by
  have u : (mkFrame A B).L = Complex.normSq A := by simp [Frame.L,mkFrame,sq,Complex.normSq_apply]
  have v : (mkFrame A B).R = Complex.normSq B := by simp [Frame.R,mkFrame,sq,Complex.normSq_apply]
  have f : (mkFrame A B).height 0 (mkMark A B x p q) = p := by
    rw [Frame.height,mix_zero,Frame.D,mix_zero,u]
    exact mul_div_cancel_left₀ p (Complex.normSq_pos.mpr h.left).ne'
  have g : (mkFrame A B).height 1 (mkMark A B x p q) = q := by
    rw [Frame.height,mix_one,Frame.D,mix_one,v]
    exact mul_div_cancel_left₀ q (Complex.normSq_pos.mpr h.right).ne'
  simp only [Frame.place,f,g,Frame.X,Frame.Y,Frame.Z,mix_zero,mix_one,zero_mul,
    one_mul,sub_self,Real.sqrt_zero,to3,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,add_zero]
  rw [mul_comm p (A.re),mul_comm p (A.im),mul_comm q (B.re),mul_comm q (B.im)]
  exact ⟨rfl,rfl⟩

end
end RingSweep.Corner

namespace RingSweep.Corner
open scoped ComplexConjugate
noncomputable section

open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {m : ℕ} {v w : Fin m → ℂ} {l a : Fin m → ℝ}

def localBar (i j : Fin m) : Prop :=
    j = finRotate m i ∨ ∃ k, i = (finRotate m).symm k ∧ j = finRotate m k

lemma component (x y : ℂ) :
    (x-y) * conj (x-y) = (dist (to3 x) (to3 y)^2 : ℝ) := by
  rw [Complex.mul_conj,to3,to3,chart_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  congr 1
  ring

lemma same_magnitudes (hv : (fun i => to3 (v i)) ∈ configurations l a)
    (hw : (fun i => to3 (w i)) ∈ configurations l a)
    (i j : Fin m) (h : localBar i j) :
    (v i - v j)*conj (v i - v j) = (w i - w j)*conj (w i - w j) := by
  rw [component,component]
  rcases h with rfl | ⟨k,rfl,rfl⟩
  · exact congrArg (fun x : ℝ => ((x^2:ℝ):ℂ)) ((hv.1 i).trans (hw.1 i).symm)
  exact congrArg (fun x : ℝ => ((x^2:ℝ):ℂ)) (chords_equal hv hw k).symm

/-- A necessary and sufficient condition on bars in *fixed* plane coordinates,
when the two directions are required to be independent. -/
theorem ring_iff (hv : (fun i => to3 (v i)) ∈ configurations l a)
    (hw : (fun i => to3 (w i)) ∈ configurations l a) :
    fitted v w localBar ↔ roster v w localBar :=
  fit_iff _ _ _ (same_magnitudes hv hw)

/-- The algebraic condition yields marks with exactly the required
endpoints, all distance constraints and a conditional motion. -/
theorem ring_path (ml : ∀ i, 0 < l i)
    (hv : (fun i => to3 (v i)) ∈ configurations l a)
    (hw : (fun i => to3 (w i)) ∈ configurations l a)
    (maps : roster v w localBar) :
    ∃ (f : Frame) (M : Fin m → Mark), f.Good ∧
      f.atTime M 0 = (fun i => to3 (v i)) ∧ f.atTime M 1 = (fun i => to3 (w i)) ∧
      f.bars M ∧ (clean M →
      JoinedIn (configurations l a) (fun i => to3 (v i)) (fun i => to3 (w i))) := by
  obtain ⟨A,B,x,p,q,h,u,d,z⟩ := (ring_iff hv hw).mpr maps
  let f := mkFrame A B
  let M := fun i => mkMark A B (x i) (p i) (q i)
  have st : f.atTime M 0 = (fun i => to3 (v i)) := by
    funext i
    rw [u]
    exact (end_mark h _ _ _).1
  have en : f.atTime M 1 = (fun i => to3 (w i)) := by
    funext i
    rw [d]
    exact (end_mark h _ _ _).2
  have b : f.bars M := fun i =>
    ⟨fixed_mark (z i _ (Or.inl rfl)),
      fixed_mark (z _ _ (Or.inr ⟨i,rfl,rfl⟩))⟩
  refine ⟨f,M,good h,st,en,b,?_⟩
  intro cl
  rw [← st,← en]
  exact Frame.sweep (good h) ml (by rw [st]; exact hv) (by rw [en]; exact hw) b cl

end
end RingSweep.Corner

namespace RingSweep.Schedule
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

/-- A piece is an oriented segment, including both endpoints. -/
abbrev Piece := E3 × E3

def parts (v : Fin m → E3) (i : Fin m) : Piece := (v i,v (finRotate m i))

def legal (a : Fin m → ℝ) (i j : Fin m) (u z : Piece) : Prop :=
  (finRotate m i = j →
    u.2 = z.1 ∧ EuclideanGeometry.angle u.1 z.1 z.2 = a j ∧
    segment ℝ u.1 u.2 ∩ segment ℝ z.1 z.2 ⊆ {z.1}) ∧
  (i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i →
    Disjoint (segment ℝ u.1 u.2) (segment ℝ z.1 z.2))

def pair (a : Fin m → ℝ) (i j : Fin m) (u z : Piece) : Prop :=
  legal a i j u z ∧ legal a j i z u

def assembled (l a : Fin m → ℝ) (D : Fin m → Piece) : Prop :=
  (∀ i, dist (D i).1 (D i).2 = l i) ∧ ∀ i j, pair a i j (D i) (D j)

lemma nativePair (hv : v ∈ configurations l a) (i j : Fin m) :
    legal a i j (parts v i) (parts v j) := by
  refine ⟨?_,hv.2.2.2 i j⟩
  rintro rfl
  refine ⟨rfl,?_,hv.2.2.1 i _ rfl⟩
  simpa only [parts,Equiv.symm_apply_apply] using hv.2.1 (finRotate m i)

lemma already (hv : v ∈ configurations l a) : assembled l a (parts v) :=
  ⟨hv.1, fun i j => ⟨nativePair hv i j,nativePair hv j i⟩⟩

lemma endpoints {D : Fin m → Piece} (h : assembled l a D) (i : Fin m) :
    (D i).2 = (D (finRotate m i)).1 := ((h.2 i _).1.1 rfl).1

lemma realizes {D : Fin m → Piece} (h : assembled l a D) :
    (fun i => (D i).1) ∈ configurations l a := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    dsimp only
    rw [← endpoints h i]
    exact h.1 i
  · intro i
    dsimp only
    rw [← endpoints h i]
    exact ((h.2 ((finRotate m).symm i) i).1.1 (Equiv.apply_symm_apply _ i)).2.1
  · intro i j e
    unfold edge
    dsimp only
    rw [← endpoints h i,← endpoints h j]
    exact ((h.2 i j).1.1 e).2.2
  · intro i j u g f
    unfold edge
    dsimp only
    rw [← endpoints h i,← endpoints h j]
    exact (h.2 i j).1.2 u g f

def chooseAt (τ : Fin m → ℕ) (v w : Fin m → E3) (k : ℕ) (i : Fin m) : Piece :=
  if τ i < k then parts w i else parts v i

def compatible (a : Fin m → ℝ) (v w : Fin m → E3) (τ : Fin m → ℕ) : Prop :=
  ∀ i j, τ i < τ j → pair a i j (parts w i) (parts v j)

/-- A test on pairs of edges decides all intermediate placements.
A forbidden mixed pair imposes the inequality τ j ≤ τ i. -/
theorem switch_iff (hv : v ∈ configurations l a) (hw : w ∈ configurations l a)
    (τ : Fin m → ℕ) :
    compatible a v w τ ↔ ∀ k, assembled l a (chooseAt τ v w k) := by
  constructor
  · intro h k
    constructor
    · intro i
      unfold chooseAt
      split
      · exact hw.1 i
      · exact hv.1 i
    intro i j
    unfold chooseAt
    split <;> split
    · exact (already hw).2 i j
    · exact h i j (by omega)
    · exact And.symm (h j i (by omega))
    · exact (already hv).2 i j
  intro h i j ij
  have y := (h (τ i+1)).2 i j
  rw [chooseAt,if_pos (Nat.lt_succ_self _),chooseAt,if_neg (by omega)] at y
  exact y

end
end RingSweep.Schedule

namespace RingSweep.Schedule
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

open Corner
open scoped ComplexConjugate

def plane (v : Fin m → ℂ) (i : Fin m) := to3 (v i)

lemma same_dist {u : ℂ} (h : OnCircle u) (x y : ℂ) :
    dist (to3 x) (to3 y) = dist (to3 (u*x)) (to3 (u*y)) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  apply Complex.ofReal_injective
  rw [← component,← component,← mul_sub,map_mul]
  unfold OnCircle at h
  linear_combination -(x-y)*conj (x-y)*h

lemma rotating_plane {u : ℂ} {f : Fin m → ℂ}
    (ml : ∀ i, 0 < l i) (hf : plane f ∈ configurations l a) (h : OnCircle u) :
    JoinedIn (configurations l a) (plane f) (plane fun i => u*f i) :=
  congruent_path ml hf (drawn_flat fun _ => rfl) (fun i j => same_dist h (f i) (f j))

theorem collinear {u : ℂ} {f g : Fin m → ℂ}
    (ml : ∀ i, 0 < l i) (hf : plane f ∈ configurations l a)
    (hg : plane g ∈ configurations l a)
    (h : OnCircle u) (eq : ∀ i, (u*f i).re = (u*g i).re) :
    JoinedIn (configurations l a) (plane f) (plane g) := by
  have r := rotating_plane ml hf h
  have s := rotating_plane ml hg h
  let x := fun i => (u*f i).re
  let y := fun i => (u*f i).im
  let z := fun i => (u*g i).im
  have k : plane (fun i => u*g i) = (fun i => !₂[x i,z i,0]) := by
    funext i
    unfold plane to3
    dsimp only
    change !₂[(u*g i).re,(u*g i).im,0] = !₂[(u*f i).re,(u*g i).im,0]
    rw [eq i]
  apply r.trans
  refine JoinedIn.trans ?_ s.symm
  rw [k]
  exact Shared.shared_projection ml x y z r.target_mem (by rw [← k]; exact s.target_mem)

end
end RingSweep.Schedule

namespace RingSweep.Schedule
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

open Corner
variable {f g : Fin m → ℂ} {τ : Fin m → ℕ}

def stage (τ : Fin m → ℕ) (f g : Fin m → ℂ) (k : ℕ) (i : Fin m) :=
  if τ i < k then g i else f i

lemma step_state (v₀ : plane f ∈ configurations l a)
    (v₁ : plane g ∈ configurations l a)
    (h : compatible a (plane f) (plane g) τ) (k : ℕ) :
    plane (stage τ f g k) ∈ configurations l a := by
  have h1 := realizes ((switch_iff v₀ v₁ τ).mp h k)
  have h2 : plane (stage τ f g k) =
      (fun i => (chooseAt τ (plane f) (plane g) k i).1) := by
    funext i
    simp only [plane,stage,chooseAt,parts]
    split <;> rfl
  rw [h2]
  exact h1

/-- An arbitrary number of separately verified local moves can be composed. -/
theorem finish_steps
    (v₀ : plane f ∈ configurations l a)
    (move : ∀ k : ℕ, JoinedIn (configurations l a)
      (plane (stage τ f g k)) (plane (stage τ f g (k+1)))) :
    JoinedIn (configurations l a) (plane f) (plane g) := by
  have u : stage τ f g 0 = f := funext fun i => if_neg (Nat.not_lt_zero _)
  have p (k : ℕ) : JoinedIn (configurations l a) (plane f) (plane (stage τ f g k)) := by
    induction k with
    | zero => rw [u]; exact JoinedIn.refl v₀
    | succ j ih => exact ih.trans (move j)
  let r := Finset.univ.sup τ
  have z : stage τ f g (r+1) = g := by
    funext i
    have e : τ i ≤ r := Finset.le_sup (f:=τ) (Finset.mem_univ i)
    exact if_pos (Nat.lt_succ_of_le e)
  simpa only [z] using p (r+1)

/-- Each time class can have its own common projection. The mixed edge
tests compare only the two supplied drawings. -/
theorem by_slots
    (ml : ∀ i, 0 < l i)
    (v₀ : plane f ∈ configurations l a)
    (v₁ : plane g ∈ configurations l a)
    (h : compatible a (plane f) (plane g) τ)
    (dirs : ∀ k, ∃ u : ℂ, OnCircle u ∧ ∀ i, τ i = k → (u*f i).re = (u*g i).re) :
    JoinedIn (configurations l a) (plane f) (plane g) := by
  apply finish_steps (τ:=τ) v₀
  intro k
  obtain ⟨u,hu,dir⟩ := dirs k
  refine collinear ml (step_state v₀ v₁ h _) (step_state v₀ v₁ h _) hu ?_
  intro i
  by_cases e : τ i = k
  · simp only [stage,e,lt_self_iff_false,if_false,Nat.lt_succ_self,if_true]
    exact dir i e
  have a1 : (τ i < k+1) = (τ i < k) := by apply propext; omega
  simp only [stage,a1]

end
end RingSweep.Schedule

namespace RingSweep.Schedule
open OMA.S_fixed_angle_ring_nonacute_flat_connected
noncomputable section

variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

open Corner
open Relation

def needs (a : Fin m → ℝ) (v w : Fin m → E3) (i j : Fin m) : Prop :=
  ¬pair a i j (parts w i) (parts v j)

def block (R : Fin m → Fin m → Prop) (i : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j => ReflTransGen R i j)

lemma mem_block (R : Fin m → Fin m → Prop) (i j : Fin m) :
    j ∈ block R i ↔ ReflTransGen R i j := by
  classical
  simp [block]

/-- Order finite sets by cardinality, breaking ties by an injective code. -/
def number (s : Finset (Fin m)) :=
  s.card * Fintype.card (Finset (Fin m)) + (Fintype.equivFin _ s).val

lemma number_lt {s t : Finset (Fin m)} (h : s.card < t.card) : number s < number t := by
  have p := Nat.mul_le_mul_right (Fintype.card (Finset (Fin m))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at p
  have q := (Fintype.equivFin _ s).isLt
  unfold number
  omega

lemma number_mono {s t : Finset (Fin m)} (h : s ⊆ t) : number s ≤ number t := by
  rcases (Finset.card_le_card h).eq_or_lt with k|k
  · exact le_of_eq (congrArg number (Finset.eq_of_subset_of_card_le h k.ge))
  exact (number_lt k).le

lemma number_inj : Function.Injective (number (m:=m)) := by
  intro s t h
  rcases lt_trichotomy s.card t.card with k|k|k
  · exact ((number_lt k).ne h).elim
  · unfold number at h
    rw [k] at h
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))
  exact ((number_lt k).ne h.symm).elim

lemma respect (a : Fin m → ℝ) (v w : Fin m → E3) :
    compatible a v w (fun i => number (block (needs a v w) i)) := by
  intro i j e
  by_contra b
  apply (not_le.mpr e)
  apply number_mono
  intro y h
  rw [mem_block] at h ⊢
  exact ReflTransGen.head b h

/-- A strongly connected class of the dependency graph need only have
one common projection. Classes need not use the same projection. -/
theorem by_blocks {f g : Fin m → ℂ} (ml : ∀ i, 0 < l i)
    (v₀ : plane f ∈ configurations l a)
    (v₁ : plane g ∈ configurations l a)
    (dirs : ∀ i, ∃ u : ℂ, OnCircle u ∧ ∀ j,
      ReflTransGen (needs a (plane f) (plane g)) i j →
      ReflTransGen (needs a (plane f) (plane g)) j i →
      (u*f j).re = (u*g j).re) :
    JoinedIn (configurations l a) (plane f) (plane g) := by
  apply by_slots ml v₀ v₁ (respect _ _ _)
  intro k
  let R := needs a (plane f) (plane g)
  by_cases exists_i : ∃ i, number (block R i) = k
  · obtain ⟨i,hi⟩ := exists_i
    obtain ⟨u,hu,e⟩ := dirs i
    refine ⟨u,hu,?_⟩
    intro j hj
    have eq : block R i = block R j := number_inj (hi.trans hj.symm)
    apply e j
    · apply (mem_block R i j).mp
      rw [eq]
      exact (mem_block R j j).mpr ReflTransGen.refl
    · apply (mem_block R j i).mp
      rw [← eq]
      exact (mem_block R i i).mpr ReflTransGen.refl
  exact ⟨1,by simp [OnCircle],fun i b => (exists_i ⟨i,b⟩).elim⟩

end
end RingSweep.Schedule

#print axioms RingSweep.Frame.track
#print axioms RingSweep.Frame.metric
#print axioms RingSweep.Frame.middle
#print axioms RingSweep.Frame.all_times
#print axioms RingSweep.Frame.interior_inj
#print axioms RingSweep.conflict
#print axioms RingSweep.sharp
#print axioms RingSweep.Frame.valid
#print axioms RingSweep.Frame.sweep
#print axioms RingSweep.Frame.three_times
#print axioms RingSweep.Shared.shared_projection
#print axioms RingSweep.Four.motion
#print axioms RingSweep.Four.octagons
#print axioms RingSweep.Four.independent
#print axioms RingSweep.Four.simple
#print axioms RingSweep.Four.both
#print axioms RingSweep.Four.family
#print axioms RingSweep.Four.integer_ratio
#print axioms RingSweep.mirror_moves
#print axioms RingSweep.congruent_path
#print axioms RingSweep.RingDivision.keep_length
#print axioms RingSweep.RingDivision.no_cross
#print axioms RingSweep.RingDivision.route
#print axioms RingSweep.RingDivision.reduce
#print axioms RingSweep.Corner.rotating
#print axioms RingSweep.Corner.reflecting
#print axioms RingSweep.Corner.realize
#print axioms RingSweep.Corner.exceptional
#print axioms RingSweep.Corner.coordinates
#print axioms RingSweep.Corner.bar_iff
#print axioms RingSweep.Corner.metric_exists
#print axioms RingSweep.Corner.fit_iff
#print axioms RingSweep.Corner.ring_iff
#print axioms RingSweep.Corner.ring_path
#print axioms RingSweep.Schedule.switch_iff
#print axioms RingSweep.Schedule.collinear
#print axioms RingSweep.Schedule.finish_steps
#print axioms RingSweep.Schedule.by_slots
#print axioms RingSweep.Schedule.by_blocks
