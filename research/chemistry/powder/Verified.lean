import Mathlib

/-!
# Which irrational crystal lattices share all powder peak positions with another lattice?

Sources: R. Oishi-Tomiyasu; J. Ju (2020)
Problem page: https://lefttosolve.com/chemistry/p/irrational-lattices-same-powder-peak-positions
Credit: @nlhoahiep

For a positive definite ternary quadratic form `f` with real coefficients let `q(f) = {f(v) : v ∈ ℤ³ ∖ {0}}` (values
without multiplicities). Write `f ∼ g` if `g(x) = f(Ux)` for some `U ∈ GL₃(ℤ)`. Conjecture (Kaplansky): if `f, g` are
positive definite with `q(f) = q(g)`, `f ≁ g`, and `f` is not a real multiple of a form with rational coefficients,
then for some real `c, d`, up to `∼` and swapping `f` with `g`, either `f = c(x² - xy + y²) + d z²` and
`g = c(x² + 3y²) + d z²`, or `f = c(x² - xy + y²) + d(x + y + 3z)²` and `g = c(x² + 3y²) + d(x + 3z)²`.

Formalisation: a form is given by its symmetric matrix `A`, `f(x) = ∑ A_ij x_i x_j`; its coefficients are rational
exactly when the entries of `A` are. `U ∈ GL₃(ℤ)` is an integer matrix with determinant `±1`. Up to `∼` and swapping
means: `f ∼ F` and `g ∼ G`, or `f ∼ G` and `g ∼ F`, where `(F, G)` is one of the two pairs of the conjecture.
-/

namespace OMA.S_irrational_lattices_same_powder_peak_positions

/-- The quadratic form `f(x) = ∑ A_ij x_i x_j`. -/
def form (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

/-- `A` is a positive definite form. -/
def IsPosDefForm (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < form A x

/-- `q(f)`, the values at nonzero integer vectors. -/
def values (A : Matrix (Fin 3) (Fin 3) ℝ) : Set ℝ :=
  {r | ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ form A (fun k => (v k : ℝ)) = r}

/-- `f ∼ F`: `F(x) = f(Ux)` for some `U ∈ GL₃(ℤ)`. -/
def EquivTo (f F : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ U : Matrix (Fin 3) (Fin 3) ℤ, IsUnit U.det ∧ ∀ x, F x = f ((U.map (Int.cast : ℤ → ℝ)).mulVec x)

/-- `A` is a real multiple of a matrix with rational entries. -/
def IsRationalMultiple (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (c : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℚ), A = c • Q.map (Rat.cast : ℚ → ℝ)

/-- The hexagonal pair: `c(x² - xy + y²) + d z²` and `c(x² + 3y²) + d z²`. -/
def hexF (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2) + d * x 2 ^ 2

/-- See `hexF`. -/
def hexG (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 + 3 * x 1 ^ 2) + d * x 2 ^ 2

/-- The rhombohedral pair: `c(x² - xy + y²) + d(x + y + 3z)²` and `c(x² + 3y²) + d(x + 3z)²`. -/
def rhoF (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2) + d * (x 0 + x 1 + 3 * x 2) ^ 2

/-- See `rhoF`. -/
def rhoG (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 + 3 * x 1 ^ 2) + d * (x 0 + 3 * x 2) ^ 2

end OMA.S_irrational_lattices_same_powder_peak_positions

-- Adapted from the project statement above by replacing its placeholder with a full proof.

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- Source: https://lefttosolve.com/chemistry/p/irrational-lattices-same-powder-peak-positions
-- Statement by @nlhoahiep
-- Thanks to @budnitzjacob-design for suggesting the extreme directions (desk note 3255286).
-- See also R. Oishi-Tomiyasu, arXiv:1703.08854, and work of Ju, Delone and Watson.

/-!
Kaplansky's conjecture for irrational positive definite ternary forms.

Proof outline. Equality of single sets of values gives equality of joint
values for all rational-linear readings of the coefficients. A simple
spectrum forces equivalence, by taking limits along an extreme direction
and reconstructing a lattice from its coordinate squares (PBase through
QSimple, QAlgebra through QLink). Thus a pencil of rational readings
has repeated spectrum. Their common axis gives an axial period and
two independent planar vectors (QEntries through QCross). A comparison
of integer squares identifies the common axial and planar components
(QGap through QAligned). Reduce the projected binary forms and record
heights in the additive circle (BVec through BReduction). Short intervals
give the binary alternatives (BLow through BClassify). Compare labels on
a few shells, including shells with multiple directions. The exceptional
pair forces labels of order dividing three (LSign through LEnd).

All arguments, including the binary alternatives, are proved here.
Multiplicity, common indexing of peaks and rational diagonalization
are never assumed.
-/

/- PBase -/
namespace Powder
noncomputable section

/-- A subgroup of three real coordinates. -/
structure Grid where
  M : ℝ → ℝ → ℝ → Prop
  zero : M 0 0 0
  sub : ∀ {a b c x y z}, M a b c → M x y z → M (a-x) (b-y) (c-z)

namespace Grid

variable {P Q : Grid} {a b c x y z : ℝ}

theorem neg (P : Grid) (h : P.M a b c) : P.M (-a) (-b) (-c) := by
  simpa only [zero_sub] using P.sub P.zero h

theorem add (P : Grid) (h : P.M a b c) (k : P.M x y z) :
    P.M (a+x) (b+y) (c+z) := by
  simpa only [sub_neg_eq_add] using P.sub h (P.neg k)

theorem twice (P : Grid) (h : P.M a b c) : P.M (2*a) (2*b) (2*c) := by
  simpa only [two_mul] using P.add h h

/-- The first sign has been fixed using simultaneous negation. -/
def Orbit (Q : Grid) (a b c : ℝ) : Prop :=
  Q.M a b c ∨ Q.M a b (-c) ∨ Q.M a (-b) c ∨ Q.M a (-b) (-c)

def Covers (Q P : Grid) : Prop := ∀ ⦃a b c⦄, P.M a b c → Q.Orbit a b c

def Align (P Q : Grid) : Prop :=
  ∃ r s : ℝ, r^2 = 1 ∧ s^2 = 1 ∧ ∀ a b c, P.M a b c ↔ Q.M a (r*b) (s*c)

def Slice (P Q : Grid) : Prop := ∀ b c, P.M 0 b c ↔ Q.M 0 b c

def twist (Q : Grid) (r s : ℝ) : Grid where
  M a b c := Q.M a (r*b) (s*c)
  zero := by simpa only [mul_zero] using Q.zero
  sub := by
    intro a b c x y z h k
    rw [mul_sub, mul_sub]
    exact Q.sub h k

theorem untwist {r s : ℝ} (d : Align P (Q.twist r s))
    (hr : r^2 = 1) (hs : s^2 = 1) : Align P Q := by
  obtain ⟨u,v,hu,hv,w⟩ := d
  exact ⟨r*u,s*v,by rw [mul_pow,hr,hu,one_mul],by rw [mul_pow,hs,hv,one_mul],
    fun a b c => by simpa only [twist,mul_assoc] using w a b c⟩

theorem orbit_twist (Q : Grid) (hr : x^2 = 1) (hs : y^2 = 1) :
    (Q.twist x y).Orbit a b c ↔ Q.Orbit a b c := by
  rcases sq_eq_one_iff.mp hr with rfl|rfl <;> rcases sq_eq_one_iff.mp hs with rfl|rfl <;>
    simp only [Orbit,twist,one_mul,neg_one_mul,neg_neg,or_assoc,or_comm,or_left_comm]

/-- Two subgroups covering a group include the whole group in one of them. -/
theorem split (P Q R : Grid)
    (h : ∀ ⦃a b c⦄, P.M a b c → Q.M a b c ∨ R.M a b c) :
    (∀ ⦃a b c⦄, P.M a b c → Q.M a b c) ∨
    (∀ ⦃a b c⦄, P.M a b c → R.M a b c) := by
  classical
  by_contra! bad
  obtain ⟨⟨a,b,c,hp,hq⟩,⟨x,y,z,kp,kr⟩⟩ := bad
  rcases h (P.add hp kp) with q|r
  · exact hq (by simpa only [add_sub_cancel_right] using Q.sub q ((h kp).resolve_right kr))
  · exact kr (by simpa only [add_sub_cancel_left] using R.sub r ((h hp).resolve_left hq))

end Grid

end
end Powder

/- PPlane -/
namespace Powder
noncomputable section

namespace Grid
variable {P Q : Grid} {a b c u v : ℝ}

def plane (P : Grid) : Grid where
  M _ b c := P.M 0 b c
  zero := P.zero
  sub h k := by simpa only [sub_self] using P.sub h k

theorem plane_choice (h : Q.Covers P) :
    (∀ ⦃b c⦄, P.M 0 b c → Q.M 0 b c) ∨ (∀ ⦃b c⦄, P.M 0 b c → Q.M 0 b (-c)) := by
  have H : ∀ ⦃a b c⦄, P.plane.M a b c → Q.plane.M a b c ∨ (Q.plane.twist 1 (-1)).M a b c := by
    intro a b c m
    simp only [plane,twist,one_mul,neg_one_mul]
    rcases h (show P.M 0 b c from m) with g|g|g|g
    · exact .inl g
    · exact .inr g
    · exact .inr (by simpa only [neg_zero,neg_neg] using Q.neg g)
    · exact .inl (by simpa only [neg_zero,neg_neg] using Q.neg g)
  rcases split _ _ _ H with g|g
  · exact .inl fun _ _ m => g (a:=0) m
  · right
    intro b c m
    simpa only [plane,twist,one_mul,neg_one_mul] using g (a:=0) (b:=b) (c:=c) m

theorem same_slice (h : P.Covers Q) (g : ∀ ⦃b c⦄, P.M 0 b c → Q.M 0 b c) :
    Slice P Q := by
  intro b c
  refine ⟨fun q => g q,fun q => ?_⟩
  rcases plane_choice h with h₁|h₁
  · exact h₁ q
  · simpa only [neg_neg] using h₁ (g (h₁ q))

theorem prepare (h : Q.Covers P) (g : P.Covers Q) :
    ∃ t : ℝ, t^2 = 1 ∧ Slice P (Q.twist 1 t) := by
  rcases plane_choice h with h₁|h₁
  · refine ⟨1,by norm_num,?_⟩
    simpa only [Slice,twist,one_mul] using same_slice g h₁
  · refine ⟨-1,by norm_num, same_slice ?_ ?_⟩
    · intro a b c q
      simp only [twist,one_mul,neg_one_mul] at q
      simpa only [Orbit,neg_neg,or_comm,or_left_comm,or_assoc] using g q
    · intro b c p
      simpa only [twist,one_mul,neg_one_mul] using h₁ p

theorem flip_covers (h : Q.Covers P) (hu : u^2 = 1) (hv : v^2 = 1) :
    (Q.twist u v).Covers P := fun _ _ _ m => (orbit_twist _ hu hv).mpr (h m)

theorem reverse_covers (h : P.Covers Q) (hu : u^2 = 1) (hv : v^2 = 1) :
    P.Covers (Q.twist u v) := by
  intro a b c m
  have k := h (show Q.M a (u*b) (v*c) from m)
  rcases sq_eq_one_iff.mp hu with rfl|rfl <;> rcases sq_eq_one_iff.mp hv with rfl|rfl <;>
    simpa only [Orbit,one_mul,neg_one_mul,neg_neg,or_assoc,or_comm,or_left_comm] using k

theorem equal_of_slice (S : Slice P Q) (g : P.Covers Q)
    (inc : ∀ ⦃a b c⦄, P.M a b c → Q.M a b c) :
    ∀ a b c, P.M a b c ↔ Q.M a b c := by
  intro a b c
  refine ⟨fun p => inc p, fun q => ?_⟩
  have lift : ∀ ⦃u v⦄, P.M a u v → P.M a b c := by
    intro u v p
    have d := Q.sub q (inc p)
    rw [sub_self] at d
    simpa only [zero_add,sub_add_cancel] using P.add ((S _ _).mpr d) p
  rcases g q with p|p|p|p <;> exact lift p

end Grid

end
end Powder

/- PShift -/
namespace Powder
noncomputable section

namespace Grid
variable {P Q : Grid} {a b c u v : ℝ}

/-- No axis of a discrete grid can carry two independent classes of order two. -/
def Halves (P : Grid) : Prop :=
  ∀ x y : ℝ, P.M 0 0 (2*x) → P.M 0 0 (2*y) →
    P.M 0 0 x ∨ P.M 0 0 y ∨ P.M 0 0 (x+y)

def Skew (P : Grid) : Prop := ∃ u v, P.M 0 u v ∧ ¬P.M 0 0 (2*v)

/-- A transverse point already matched after just one flip has only one
possible sign pattern left after translation by an asymmetric slice vector. -/
theorem shifted (h : Q.Covers P) (S : Slice P Q)
    (p : P.M a b c) (q : Q.M a b (-c))
    (d : ¬Q.M a b c) (e : ¬Q.M a (-b) (-c))
    (k : Q.M 0 u v) (t : ¬Q.M 0 0 (2*v)) :
    Q.M 0 (2*b) (-2*c-2*v) := by
  have m := P.add p ((S u v).mpr k)
  rw [add_zero] at m
  rcases h m with f|f|f|f
  · exact (d (by simpa only [sub_zero,add_sub_cancel_right] using Q.sub f k)).elim
  · apply False.elim
    apply t
    convert Q.sub (Q.add q k) f using 1 <;> ring
  · convert Q.add (Q.sub q f) (Q.neg k) using 1 <;> ring
  · apply False.elim
    apply e
    convert Q.add f k using 1 <;> ring

theorem no_mixed (h : Q.Covers P) (S : Slice P Q) (H : P.Halves) (A : P.Skew)
    (p : P.M a b c) (q : Q.M a b (-c))
    (d : ¬Q.M a b c) (e : ¬Q.M a (-b) (-c)) : False := by
  obtain ⟨u,v,m,t⟩ := A
  have k := (S _ _).mp m
  have t' : ¬ Q.M 0 0 (2*v) := fun f => t ((S _ _).mpr f)
  have n : Q.M 0 (-u) (-v) := by simpa only [neg_zero] using Q.neg k
  have nt : ¬Q.M 0 0 (2*(-v)) := by
    intro f
    apply t'
    convert Q.neg f using 1 <;> ring
  have r := shifted h S p q d e k t'
  have s := shifted h S p q d e n nt
  have four : Q.M 0 0 (2*(2*v)) := by
    convert Q.sub s r using 1 <;> ring
  by_cases z : Q.M 0 0 (2*(-2*c-2*v))
  · rcases H _ _ ((S _ _).mpr z) ((S _ _).mpr four) with i|i|i
    · apply e
      convert Q.add (Q.sub q r) ((S _ _).mp i) using 1 <;> ring
    · exact t i
    · apply d
      convert Q.sub q ((S _ _).mp i) using 1 <;> ring
  · have w := shifted h S p q d e r z
    have l : Q.M 0 (2*b) (2*c) := by
      convert Q.sub w four using 1 <;> ring
    have j : P.M (2*a) 0 0 := by
      convert P.sub (P.twice p) ((S _ _).mpr l) using 1 <;> ring
    have i : Q.M (2*a) 0 0 := by
      simpa only [Orbit,neg_zero,or_self] using h j
    apply t'
    convert Q.sub (Q.sub (Q.twice q) i) r using 1 <;> ring

end Grid

end
end Powder

/- PSkew -/
namespace Powder
noncomputable section

namespace Grid
variable {P Q : Grid} {a b c u v : ℝ}

theorem skew_align (h : Q.Covers P) (g : P.Covers Q) (S : Slice P Q)
    (H : P.Halves) (A : P.Skew) : Align P Q := by
  have s : Slice P (Q.twist (-1) (-1)) := by
    intro b c
    simp only [twist,neg_one_mul,S b c]
    constructor <;> intro m <;> simpa only [neg_zero,neg_neg] using Q.neg m
  have hh : ∀ ⦃a b c⦄, P.M a b c → Q.M a b c ∨ (Q.twist (-1) (-1)).M a b c := by
    intro a b c p
    simp only [twist,neg_one_mul]
    by_contra! bad
    obtain ⟨d,e⟩ := bad
    rcases h p with q|q|q|q
    · exact d q
    · exact no_mixed h S H A p q d e
    · refine no_mixed (flip_covers h (by norm_num : (-1:ℝ)^2=1) (by norm_num : (-1:ℝ)^2=1)) s H A p ?_ ?_ ?_
      · simpa only [twist,neg_one_mul,neg_neg] using q
      · simpa only [twist,neg_one_mul] using e
      · simpa only [twist,neg_one_mul,neg_neg] using d
    · exact e q
  rcases split _ _ _ hh with f|f
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    simpa only [one_mul] using equal_of_slice S g f
  · exact ⟨-1,-1,by norm_num,by norm_num,
      equal_of_slice s (reverse_covers g (by norm_num) (by norm_num)) f⟩

/-- If the slice is symmetric then any choice of signs preserves it. -/
theorem symmetric_slice (S : Slice P Q) (A : ¬P.Skew) (hr : u^2=1) (hs : v^2=1) :
    Slice P (Q.twist u v) := by
  have m : ∀ b c, P.M 0 b c → P.M 0 b (-c) := by
    intro b c p
    have t : P.M 0 0 (2*c) := by
      by_contra bad
      exact A ⟨b,c,p,bad⟩
    convert P.sub p t using 1 <;> ring
  have n : ∀ b c, P.M 0 b c ↔ P.M 0 b (-c) := by
    intro b c
    exact ⟨m b c,fun p => by simpa only [neg_neg] using m b (-c) p⟩
  have w : ∀ b c, P.M 0 b c ↔ P.M 0 (-b) (-c) := by
    intro b c
    constructor <;> intro p <;> simpa only [neg_zero,neg_neg] using P.neg p
  intro b c
  change P.M 0 b c ↔ Q.M 0 (u*b) (v*c)
  rw [← S (u*b) (v*c)]
  rcases sq_eq_one_iff.mp hr with rfl|rfl <;> rcases sq_eq_one_iff.mp hs with rfl|rfl <;>
    simp only [one_mul,neg_one_mul]
  · exact n b c
  · exact (n b c).trans (by simpa only [neg_neg] using w b (-c))
  · exact w b c

end Grid

end
end Powder

/- PThin -/
namespace Powder
noncomputable section

namespace Grid
variable {P Q : Grid} {a b c u v : ℝ}

def left (P : Grid) : Grid where
  M a b _ := ∃ c, P.M a b c
  zero := ⟨0,P.zero⟩
  sub := by
    rintro _ _ _ _ _ _ ⟨c,h⟩ ⟨z,k⟩
    exact ⟨_,P.sub h k⟩

def right (P : Grid) : Grid where
  M a _ c := ∃ b, P.M a b c
  zero := ⟨0,P.zero⟩
  sub := by
    rintro _ _ _ _ _ _ ⟨b,h⟩ ⟨y,k⟩
    exact ⟨_,P.sub h k⟩

theorem left_sign (h : Q.Covers P) :
    ∃ r : ℝ, r^2=1 ∧ ∀ ⦃a b c⦄, P.M a b c → ∃ y, Q.M a (r*b) y := by
  have hit : ∀ ⦃a b c⦄, P.M a b c → Q.left.M a b c ∨ (Q.left.twist (-1) 1).M a b c := by
    intro a b c p
    simp only [left,twist,neg_one_mul]
    rcases h p with q|q|q|q
    · exact .inl ⟨_,q⟩
    · exact .inl ⟨_,q⟩
    · exact .inr ⟨_,q⟩
    · exact .inr ⟨_,q⟩
  rcases split _ _ _ hit with m|m
  · exact ⟨1,by norm_num,fun _ _ _ p => by rw [one_mul]; exact m p⟩
  · exact ⟨-1,by norm_num,fun _ _ _ p => m p⟩

theorem right_sign (h : Q.Covers P) :
    ∃ s : ℝ, s^2=1 ∧ ∀ ⦃a b c⦄, P.M a b c → ∃ x, Q.M a x (s*c) := by
  have hit : ∀ ⦃a b c⦄, P.M a b c → Q.right.M a b c ∨ (Q.right.twist 1 (-1)).M a b c := by
    intro a b c p
    simp only [right,twist,neg_one_mul]
    rcases h p with q|q|q|q
    · exact .inl ⟨_,q⟩
    · exact .inr ⟨_,q⟩
    · exact .inl ⟨_,q⟩
    · exact .inr ⟨_,q⟩
  rcases split _ _ _ hit with m|m
  · exact ⟨1,by norm_num,fun _ _ _ p => by rw [one_mul]; exact m p⟩
  · exact ⟨-1,by norm_num,fun _ _ _ p => m p⟩

theorem thin_align (h : Q.Covers P) (g : P.Covers Q) (S : Slice P Q)
    (A : ¬P.Skew) (thin : ∀ b c, P.M 0 b c → b=0 ∨ c=0) : Align P Q := by
  obtain ⟨r,hr,f⟩ := left_sign h
  obtain ⟨s,hs,k⟩ := right_sign h
  refine ⟨r,s,hr,hs,equal_of_slice (symmetric_slice S A hr hs)
    (reverse_covers g hr hs) ?_⟩
  intro a b c m
  obtain ⟨y,q⟩ := f m
  obtain ⟨x,p⟩ := k m
  have d := Q.sub q p
  rw [sub_self] at d
  change Q.M a (r*b) (s*c)
  rcases thin _ _ ((S _ _).mpr d) with i|i
  · rw [sub_eq_zero.mp i]
    exact p
  · rw [← sub_eq_zero.mp i]
    exact q

end Grid

end
end Powder

/- PCyclic -/
namespace Powder
noncomputable section

namespace Grid
variable {P Q : Grid} {a b c u v : ℝ}

theorem times (P : Grid) (n : ℤ) (p : P.M a b c) : P.M (n • a) (n • b) (n • c) := by
  induction n using Int.induction_on with
  | zero => simpa only [zero_smul] using P.zero
  | succ n h => simpa only [add_zsmul,one_zsmul] using P.add h p
  | pred n h =>
    simp only [sub_zsmul,one_zsmul]
    simpa only [sub_eq_add_neg] using P.sub h p

def X (P : Grid) : AddSubgroup ℝ where
  carrier := {a | ∃ b c, P.M a b c}
  zero_mem' := ⟨0,0,P.zero⟩
  add_mem' := by
    rintro a d ⟨b,c,h⟩ ⟨y,z,k⟩
    exact ⟨_,_,P.add h k⟩
  neg_mem' := by
    rintro a ⟨b,c,h⟩
    exact ⟨_,_,P.neg h⟩

def Z (P : Grid) : AddSubgroup ℝ where
  carrier := {z | P.M 0 0 z}
  zero_mem' := P.zero
  add_mem' := by
    intro c z h k
    simpa only [Set.mem_ofPred_eq,zero_add] using P.add (show P.M 0 0 c from h) (show P.M 0 0 z from k)
  neg_mem' := by
    intro c h
    simpa only [Set.mem_ofPred_eq,neg_zero] using P.neg (show P.M 0 0 c from h)

theorem cyclic (D : AddSubgroup ℝ)
    (F : {z : ℝ | z ∈ D ∧ 0 < z ∧ z ≤ 1}.Finite) :
    ∃ r ∈ D, ∀ x ∈ D, ∃ n : ℤ, n • r = x := by
  classical
  let E := insert (1:ℝ) F.toFinset
  have e : (1:ℝ) ∈ E := Finset.mem_insert_self _ _
  let t := E.min' ⟨1,e⟩
  have ht : t ∈ E := Finset.min'_mem _ _
  have pos : 0 < t := by
    rcases Finset.mem_insert.mp ht with k|k
    · exact k.symm ▸ zero_lt_one
    · exact (F.mem_toFinset.mp k).2.1
  have hd : Disjoint (D : Set ℝ) (Set.Ioo 0 t) := by
    refine Set.disjoint_left.mpr ?_
    rintro a d ⟨p,q⟩
    have am : a ∈ E := Finset.mem_insert_of_mem
      (F.mem_toFinset.mpr ⟨d,p,q.le.trans (Finset.min'_le E _ e)⟩)
    exact q.not_ge (Finset.min'_le E _ am)
  obtain ⟨r,hr⟩ := AddSubgroup.cyclic_of_isolated_zero pos hd
  rw [← AddSubgroup.zmultiples_eq_closure] at hr
  rw [hr]
  exact ⟨r,AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩,
    fun _ h => AddSubgroup.mem_zmultiples_iff.mp h⟩

theorem cyclic_align (h : Q.Covers P) (g : P.Covers Q) (S : Slice P Q)
    (A : ¬P.Skew) (F : {z : ℝ | z ∈ P.X ∧ 0 < z ∧ z ≤ 1}.Finite) : Align P Q := by
  obtain ⟨x,⟨y,z,m⟩,w⟩ := cyclic _ F
  have signed : ∃ r s : ℝ, r^2=1 ∧ s^2=1 ∧ (Q.twist r s).M x y z := by
    rcases h m with q|q|q|q
    · exact ⟨1,1,by norm_num,by norm_num,by simpa only [twist,one_mul] using q⟩
    · exact ⟨1,-1,by norm_num,by norm_num,by simpa only [twist,one_mul,neg_one_mul] using q⟩
    · exact ⟨-1,1,by norm_num,by norm_num,by simpa only [twist,one_mul,neg_one_mul] using q⟩
    · exact ⟨-1,-1,by norm_num,by norm_num,by simpa only [twist,neg_one_mul] using q⟩
  obtain ⟨r,s,hr,hs,q⟩ := signed
  have T := symmetric_slice S A hr hs
  refine ⟨r,s,hr,hs,equal_of_slice T (reverse_covers g hr hs) ?_⟩
  intro a b c p
  obtain ⟨n,rfl⟩ := w a ⟨b,c,p⟩
  have d := P.sub p (P.times n m)
  rw [sub_self] at d
  simpa only [zero_add,sub_add_cancel] using
    (Q.twist r s).add ((T _ _).mp d) ((Q.twist r s).times n q)

end Grid

end
end Powder

/- PDiscrete -/
namespace Powder
noncomputable section

namespace Grid
variable {P Q : Grid} {a b c u v : ℝ}

def Bounded (P : Grid) : Prop :=
  ∀ B : ℝ, {p : ℝ × ℝ × ℝ | P.M p.1 p.2.1 p.2.2 ∧
    |p.1| ≤ B ∧ |p.2.1| ≤ B ∧ |p.2.2| ≤ B}.Finite

theorem halves_of_bounded (D : P.Bounded) : P.Halves := by
  have fin : {z : ℝ | z ∈ P.Z ∧ 0 < z ∧ z ≤ 1}.Finite := by
    refine ((D 1).image (fun p => p.2.2)).subset ?_
    rintro z ⟨h,x,y⟩
    exact ⟨(0,0,z),⟨h,by norm_num,by norm_num,by simpa only [abs_of_pos x] using y⟩,rfl⟩
  obtain ⟨r,hr,w⟩ := cyclic _ fin
  intro x y hx hy
  obtain ⟨i,hi⟩ := w _ hx
  obtain ⟨j,hj⟩ := w _ hy
  rw [zsmul_eq_mul] at hi hj
  have half : ∀ (z : ℝ) (k : ℤ), (k:ℝ)*r = 2*z → (2:ℤ) ∣ k → P.M 0 0 z := by
    rintro z k e ⟨m,rfl⟩
    have mv := P.Z.zsmul_mem hr m
    have eq : m • r = z := by
      rw [zsmul_eq_mul]
      push_cast at e
      linarith
    rw [eq] at mv
    exact mv
  rcases (show 2 ∣ i ∨ 2 ∣ j ∨ 2 ∣ i+j by omega) with e|e|e
  · exact .inl (half x i hi e)
  · exact .inr (.inl (half y j hj e))
  · exact .inr (.inr (half (x+y) (i+j) (by push_cast; rw [add_mul];linarith) e))

theorem finite_first (D : P.Bounded) (pu : 0 < u) (pv : 0 < v)
    (h : P.M 0 u 0) (k : P.M 0 0 v) :
    {z : ℝ | z ∈ P.X ∧ 0 < z ∧ z ≤ 1}.Finite := by
  refine ((D (1+u+v)).image Prod.fst).subset ?_
  rintro a ⟨⟨b,c,p⟩,ha,ea⟩
  obtain ⟨m,bm⟩ := (existsUnique_sub_zsmul_mem_Ico pu b 0).exists
  obtain ⟨n,cn⟩ := (existsUnique_sub_zsmul_mem_Ico pv c 0).exists
  have point := P.sub (P.sub p (P.times m h)) (P.times n k)
  simp only [smul_zero,sub_zero] at point
  rcases bm with ⟨b₁,b₂⟩
  rcases cn with ⟨c₁,c₂⟩
  refine ⟨(a,b-m•u,c-n•v),⟨point,?_,?_,?_⟩,rfl⟩
  · change |a| ≤ _
    rw [abs_of_pos ha]
    linarith
  · change |b-m•u| ≤ _
    rw [abs_of_nonneg b₁]
    linarith
  · change |c-n•v| ≤ _
    rw [abs_of_nonneg c₁]
    linarith

theorem first_of_thick (D : P.Bounded) (A : ¬P.Skew)
    (h : P.M 0 b c) (hb : b ≠ 0) (hc : c ≠ 0) :
    {z : ℝ | z ∈ P.X ∧ 0 < z ∧ z ≤ 1}.Finite := by
  have c' : P.M 0 0 (2*c) := by
    by_contra n
    exact A ⟨b,c,h,n⟩
  have b' : P.M 0 (2*b) 0 := by
    convert P.sub (P.twice h) c' using 1 <;> ring
  refine finite_first D (abs_pos.mpr (mul_ne_zero two_ne_zero hb))
    (abs_pos.mpr (mul_ne_zero two_ne_zero hc)) ?_ ?_
  · rcases abs_choice (2*b) with i|i <;> rw [i]
    · exact b'
    · simpa only [neg_zero] using P.neg b'
  · rcases abs_choice (2*c) with i|i <;> rw [i]
    · exact c'
    · simpa only [neg_zero] using P.neg c'

/-- A discrete additive subgroup of three real coordinate lines is determined,
up to one global coordinate sign choice, by its set of unsigned triples. -/
theorem rigid (D : P.Bounded) (h : Q.Covers P) (g : P.Covers Q) : P.Align Q := by
  obtain ⟨t,ht,S⟩ := prepare h g
  have h' := flip_covers h (by norm_num : (1:ℝ)^2=1) ht
  have g' := reverse_covers g (by norm_num : (1:ℝ)^2=1) ht
  refine untwist (Q:=Q) (r:=1) (s:=t) ?_ (by norm_num) ht
  by_cases A : P.Skew
  · exact skew_align h' g' S (halves_of_bounded D) A
  by_cases thin : ∀ b c, P.M 0 b c → b=0 ∨ c=0
  · exact thin_align h' g' S A thin
  push Not at thin
  obtain ⟨b,c,m,hb,hc⟩ := thin
  exact cyclic_align h' g' S A (first_of_thick D A m hb hc)

end Grid

end
end Powder

/- PBridge -/
namespace Powder
noncomputable section

abbrev V := Fin 3 → ℤ
abbrev W := Fin 3 → ℝ
abbrev Chart := V →+ W

def lattice (F : Chart) : Grid where
  M a b c := ∃ z, F z 0 = a ∧ F z 1 = b ∧ F z 2 = c
  zero := ⟨0,by simp⟩
  sub := by
    rintro _ _ _ _ _ _ ⟨x,rfl,rfl,rfl⟩ ⟨y,rfl,rfl,rfl⟩
    exact ⟨x-y,by simp⟩

end
end Powder

/- PFrame -/
namespace Powder
noncomputable section

abbrev Frame := W ≃ₗ[ℝ] W
abbrev ZM := Matrix (Fin 3) (Fin 3) ℤ

def realVec (x : V) : W := fun i => x i

def coords (F : Frame) : Chart where
  toFun x := F (realVec x)
  map_zero' := by
    change F (realVec 0) = 0
    rw [show realVec 0 = 0 from by ext; simp [realVec],map_zero]
  map_add' x y := by
    change F (realVec (x+y)) = F (realVec x) + F (realVec y)
    rw [show realVec (x+y) = realVec x + realVec y from by ext; simp [realVec],map_add]

theorem frame_bound (F : Frame) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C*‖x‖ := by
  let A : W →L[ℝ] W := F.toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨‖A‖,norm_nonneg _,fun x => A.le_opNorm x⟩

theorem discrete_frame (F : Frame) : (lattice (coords F)).Bounded := by
  intro B
  obtain ⟨C,hc,q⟩ := frame_bound F.symm
  obtain ⟨N,n⟩ := exists_nat_gt (C*B)
  have fin : {x : V | ∀ i, x i ∈ Set.Icc (-(N:ℤ)) (N:ℤ)}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  refine (fin.image (fun x => (coords F x 0, coords F x 1, coords F x 2))).subset ?_
  rintro ⟨a,b,c⟩ ⟨⟨x,rfl,rfl,rfl⟩,p,r,s⟩
  have bnd : ‖F (realVec x)‖ ≤ B := by
    have bp : 0 ≤ B := (abs_nonneg _).trans p
    apply (pi_norm_le_iff_of_nonneg bp).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact p
    · exact r
    · exact s
  have ax := (q (F (realVec x))).trans ((mul_le_mul_of_nonneg_left bnd hc).trans n.le)
  rw [F.symm_apply_apply] at ax
  refine ⟨x,?_,rfl⟩
  intro i
  have u := (norm_le_pi_norm (realVec x) i).trans ax
  change ‖(x i : ℝ)‖ ≤ (N : ℝ) at u
  rw [Real.norm_eq_abs,abs_le] at u
  change -(N:ℤ) ≤ x i ∧ x i ≤ (N:ℤ)
  exact_mod_cast u

end
end Powder

/- PMat -/
namespace Powder
noncomputable section

def re (U : ZM) : Matrix (Fin 3) (Fin 3) ℝ := U.map (Int.cast : ℤ → ℝ)

theorem columns (D : W →ₗ[ℝ] W)
    (preserve : ∀ x : V, ∃ y, D (realVec x) = realVec y) :
    ∃ U : ZM, ∀ x, (re U).mulVec x = D x := by
  have col : ∀ j : Fin 3, ∃ y, D (Pi.single j 1) = realVec y := by
    intro j
    have basis : realVec (Pi.single j 1) = Pi.single j 1 := by
      ext i
      by_cases h : i = j <;> simp [realVec,h]
    rw [← basis]
    exact preserve _
  choose u hu using col
  let U : ZM := Matrix.of (fun i j => u j i)
  have e : Matrix.toLin' (re U) = D := by
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one,hu]
    rfl
  exact ⟨U,fun x => DFunLike.congr_fun e x⟩

theorem inverse_unit {U T : ZM} (h : ∀ x, (re U).mulVec ((re T).mulVec x) = x) :
    IsUnit U.det := by
  have eq : re U * re T = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  have e : U * T = 1 := by
    have eq' : (U * T).map (Int.castRingHom ℝ) = (1:ZM).map (Int.castRingHom ℝ) := by
      rw [Matrix.map_mul]
      change re U * re T = _
      rw [eq]
      ext i j
      rw [Matrix.one_apply,Matrix.map_apply,Matrix.one_apply]
      by_cases hj : i = j <;> simp [hj]
    ext i j
    have f := congrArg (fun M => M i j) eq'
    change (((U*T) i j:ℤ) : ℝ) = (((1:ZM) i j:ℤ) : ℝ) at f
    exact_mod_cast f
  have d : U.det * T.det = 1 := by rw [← Matrix.det_mul,e,Matrix.det_one]
  exact ⟨⟨U.det,T.det,d,by rw [mul_comm,d]⟩,rfl⟩

def signMap (r s : ℝ) : W →ₗ[ℝ] W where
  toFun x := ![x 0, r*x 1, s*x 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' k x := by
    funext i
    fin_cases i <;> simp [mul_left_comm]

theorem sign_squared {r s : ℝ} (hr : r^2=1) (hs : s^2=1)
    (x : W) (i : Fin 3) : (signMap r s x i)^2 = x i ^2 := by
  fin_cases i <;> simp [signMap,mul_pow,hr,hs]

theorem sign_invol {r s : ℝ} (hr : r^2=1) (hs : s^2=1) (x : W) :
    signMap r s (signMap r s x) = x := by
  rw [sq] at hr hs
  funext i
  fin_cases i <;> simp [signMap,← mul_assoc,hr,hs]

end
end Powder

/- PTransform -/
namespace Powder
noncomputable section

namespace Grid
variable {P Q : Grid} {a b c u v : ℝ}

theorem member_frame (F : Frame) (x : W) :
    (lattice (coords F)).M (x 0) (x 1) (x 2) ↔ ∃ z, F.symm x = realVec z := by
  constructor
  · rintro ⟨z,a,b,c⟩
    have f : F (realVec z) = x := by
      funext i
      fin_cases i
      · exact a
      · exact b
      · exact c
    exact ⟨z,by rw [← f, F.symm_apply_apply]⟩
  · rintro ⟨z,q⟩
    have g : F (realVec z) = x := by rw [← q,F.apply_symm_apply]
    exact ⟨z,congrFun g 0,congrFun g 1,congrFun g 2⟩

theorem frame_integral (F G : Frame)
    (h : Align (lattice (coords F)) (lattice (coords G))) :
    ∃ U : ZM, IsUnit U.det ∧ ∀ (x : W) (i : Fin 3), (G x i)^2 =
      (F ((re U).mulVec x) i)^2 := by
  obtain ⟨r,s,hr,hs,e⟩ := h
  let D := (F.symm.toLinearMap.comp (signMap r s)).comp G.toLinearMap
  let B := (G.symm.toLinearMap.comp (signMap r s)).comp F.toLinearMap
  have eq : ∀ x : W, (∃ z, F.symm x = realVec z) ↔
      (∃ y, G.symm (signMap r s x) = realVec y) := by
    intro x
    rw [← member_frame,← member_frame]
    exact e _ _ _
  obtain ⟨U,hu⟩ := columns D (by
    intro x
    apply (eq (signMap r s (G (realVec x)))).mpr
    rw [sign_invol hr hs,G.symm_apply_apply]
    exact ⟨x,rfl⟩)
  obtain ⟨T,ht⟩ := columns B (by
    intro x
    apply (eq (F (realVec x))).mp
    rw [F.symm_apply_apply]
    exact ⟨x,rfl⟩)
  refine ⟨U,inverse_unit (T:=T) ?_,?_⟩
  · intro x
    rw [hu,ht]
    change F.symm (signMap r s (G (G.symm (signMap r s (F x))))) = x
    rw [G.apply_symm_apply,sign_invol hr hs,F.symm_apply_apply]
  · intro x i
    rw [hu]
    change (G x i)^2 = (F (F.symm (signMap r s (G x))) i)^2
    rw [F.apply_symm_apply,sign_squared hr hs]

end Grid
end
end Powder

/- QAxis -/
namespace Powder
noncomputable section
open Filter Topology

/-- Approximate a ray by unbounded integer multiples with vanishing absolute error. -/
theorem integer_ray (p : W) :
    ∃ (t : ℕ → ℝ) (z : ℕ → V), Tendsto t atTop atTop ∧
      Tendsto (fun n => realVec (z n) - t n • p) atTop (𝓝 0) := by
  let u : ℕ → W := fun n i => Int.fract ((n:ℝ)*p i)
  have ub : ∀ n, u n ∈ Set.Icc (0 : W) 1 :=
    fun n => ⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩
  obtain ⟨a,_,φ,hφ,q⟩ := isCompact_Icc.tendsto_subseq ub
  let k : ℕ → ℕ := fun n => φ n + n
  have kt : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  let t : ℕ → ℝ := fun n => (φ (k n) : ℝ) - φ n
  have gt : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    change (n:ℝ) ≤ (φ (k n) : ℝ) - φ n
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (show φ n + n ≤ φ (k n) from hφ.id_le (k n))
  let z : ℕ → V := fun n i => ⌊(φ (k n) : ℝ)*p i⌋ - ⌊(φ n : ℝ)*p i⌋
  have eq : (fun n => realVec (z n) - t n • p) = (fun n => u (φ n) - u (φ (k n))) := by
    funext n i
    simp only [Pi.sub_apply,realVec,z,Int.cast_sub,← Int.self_sub_fract,
      Pi.smul_apply,smul_eq_mul,t,u]
    ring
  refine ⟨t,z,gt,?_⟩
  rw [eq]
  simpa only [Function.comp_def, sub_self] using q.sub (q.comp kt)

theorem frame_ray (F : Frame) (p : W) :
    ∃ (t : ℕ → ℝ) (z : ℕ → V), Tendsto t atTop atTop ∧
      ∀ i, Tendsto (fun n => coords F (z n) i - t n * p i) atTop (𝓝 0) := by
  obtain ⟨t,z,gt,h⟩ := integer_ray (F.symm p)
  have co : Continuous (F : W → W) := F.toContinuousLinearEquiv.continuous
  have e := (co.tendsto _).comp h
  simp only [Function.comp_def, map_zero, map_sub, map_smul, F.apply_symm_apply] at e
  exact ⟨t,z,gt,tendsto_pi_nhds.mp e⟩

namespace Grid

def Ray (P : Grid) (f g h : Filter ℝ) : Prop :=
  ∃ x y z : ℕ → ℝ, (∀ n, P.M (x n) (y n) (z n)) ∧ Tendsto x atTop f ∧
    Tendsto y atTop g ∧ Tendsto z atTop h

def Axes (P : Grid) : Prop :=
  P.Ray atTop (𝓝 0) (𝓝 0) ∧ P.Ray (𝓝 0) atTop (𝓝 0) ∧ P.Ray (𝓝 0) (𝓝 0) atTop

theorem frame_axes (F : Frame) : (lattice (coords F)).Axes := by
  have h : ∀ j : Fin 3, ∃ z : ℕ → V, ∀ i,
      Tendsto (fun n => coords F (z n) i) atTop (if i = j then atTop else 𝓝 0) := by
    intro j
    obtain ⟨t,z,gt,q⟩ := frame_ray F (Pi.single j 1)
    refine ⟨z,fun i => ?_⟩
    by_cases e : i = j
    · subst i
      rw [if_pos rfl]
      simpa only [Pi.single_eq_same,mul_one,sub_add_cancel]
        using (q j).add_atTop gt
    · simpa only [Pi.single_eq_of_ne e,mul_zero,sub_zero,if_neg e] using q i
  have mem : ∀ z : ℕ → V, ∀ n, (lattice (coords F)).M (coords F (z n) 0)
      (coords F (z n) 1) (coords F (z n) 2) := fun z n => ⟨z n,rfl,rfl,rfl⟩
  obtain ⟨x,l⟩ := h 0
  obtain ⟨y,m⟩ := h 1
  obtain ⟨z,r⟩ := h 2
  exact ⟨⟨_,_,_,mem x,l 0,l 1,l 2⟩,⟨_,_,_,mem y,m 0,m 1,m 2⟩,
    ⟨_,_,_,mem z,r 0,r 1,r 2⟩⟩

end Grid
end
end Powder

/- QEst -/
namespace Powder
noncomputable section
open Filter Topology

theorem plane_limit {x y : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto x atTop (𝓝 a)) (i : Tendsto y atTop (𝓝 b)) (r s : ℝ) :
    Tendsto (fun n => r*(x n)^2 + s*(y n)^2) atTop (𝓝 (r*a^2+s*b^2)) :=
  (tendsto_const_nhds.mul (h.pow 2)).add (tendsto_const_nhds.mul (i.pow 2))

theorem plane_subseq {x y : ℕ → ℝ} {r s c : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : Tendsto (fun n => r*(x n)^2 + s*(y n)^2) atTop (𝓝 c)) :
    ∃ (k : ℕ → ℕ) (u v : ℝ), Tendsto k atTop atTop ∧
      Tendsto (fun n => x (k n)) atTop (𝓝 u) ∧
      Tendsto (fun n => y (k n)) atTop (𝓝 v) ∧ r*u^2+s*v^2=c := by
  obtain ⟨B,hB⟩ := h.bddAbove_range
  have bound : ∀ w t : ℝ, 0 < t → t*w^2 ≤ B → w ∈ Set.Icc (-(B/t+1)) (B/t+1) := by
    intro w t ht p
    have j : w^2 ≤ B/t := (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact p)
    constructor
    · linarith only [j,sq_nonneg (w+1),sq_nonneg w]
    · linarith only [j,sq_nonneg (w-1),sq_nonneg w]
  have mem : ∀ n, (x n,y n) ∈ Set.Icc (-(B/r+1),-(B/s+1)) (B/r+1,B/s+1) := by
    intro n
    have p : r*(x n)^2 + s*(y n)^2 ≤ B := hB ⟨n,rfl⟩
    obtain ⟨a,b⟩ := bound (x n) r hr ((le_add_of_nonneg_right
      (mul_nonneg hs.le (sq_nonneg _))).trans p)
    obtain ⟨c',d⟩ := bound (y n) s hs ((le_add_of_nonneg_left
      (mul_nonneg hr.le (sq_nonneg _))).trans p)
    exact ⟨⟨a,c'⟩,b,d⟩
  obtain ⟨⟨u,v⟩,_,k,sm,lk⟩ := isCompact_Icc.tendsto_subseq mem
  have pk : Tendsto k atTop atTop := sm.tendsto_atTop
  have hx : Tendsto (fun n => x (k n)) atTop (𝓝 u) := lk.fst_nhds
  have hy : Tendsto (fun n => y (k n)) atTop (𝓝 v) := lk.snd_nhds
  refine ⟨k,u,v,pk,hx,hy,?_⟩
  exact tendsto_nhds_unique (plane_limit hx hy r s) (h.comp pk)

/-- Extract the leading coordinate with absolute rather than relative error. -/
theorem long_diff {x y : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop atTop) (hy : ∀ n, 0 ≤ y n)
    (h : Tendsto (fun n => (y n)^2 - (x n)^2) atTop (𝓝 a)) :
    Tendsto (fun n => y n - x n) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => y n + x n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (hy n)) hx
  apply (h.div_atTop hp).congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
  exact (div_eq_iff (ne_of_gt hn)).mpr (by ring)

namespace Grid
variable {P Q : Grid} {a b c d : ℝ}

theorem stationary (D : P.Bounded) {x y z : ℕ → ℝ}
    (m : ∀ n, P.M (x n) (y n) (z n))
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (hz : Tendsto z atTop (𝓝 c)) :
    ∃ᶠ n in atTop, x n = a ∧ y n = b ∧ z n = c := by
  obtain ⟨B,bx⟩ := hx.abs.bddAbove_range
  obtain ⟨C,by'⟩ := hy.abs.bddAbove_range
  obtain ⟨E,bz⟩ := hz.abs.bddAbove_range
  let R := max B (max C E)
  let S := {p : ℝ × ℝ × ℝ | P.M p.1 p.2.1 p.2.2 ∧
    |p.1| ≤ R ∧ |p.2.1| ≤ R ∧ |p.2.2| ≤ R}
  have inc : ∀ n, (x n,y n,z n) ∈ S := by
    intro n
    exact ⟨m n,(bx ⟨n,rfl⟩).trans (le_max_left _ _),
      (by' ⟨n,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (bz ⟨n,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  by_contra bad
  have ev : ∀ᶠ n in atTop, ¬ (x n = a ∧ y n = b ∧ z n = c) := not_frequently.mp bad
  have ev' : ∀ᶠ n in atTop, (x n,y n,z n) ∈ S \ {(a,b,c)} := by
    filter_upwards [ev] with n e
    exact ⟨inc n,by simpa using e⟩
  have fin : (S \ {(a,b,c)}).Finite := (D R).subset Set.sdiff_subset
  have v := fin.isClosed.mem_of_tendsto (hx.prodMk_nhds (hy.prodMk_nhds hz)) ev'
  exact v.2 rfl

end Grid
end
end Powder

/- QTrack -/
namespace Powder
noncomputable section
open Filter Topology
namespace Grid

/-- A simultaneous match in the Euclidean form and a diagonal form. -/
def Match (P Q : Grid) (a b c d e f : ℝ) : Prop :=
  ∀ ⦃x y z⦄, P.M x y z → ∃ u v w, Q.M u v w ∧
    x^2+y^2+z^2=u^2+v^2+w^2 ∧ a*x^2+b*y^2+c*z^2=d*u^2+e*v^2+f*w^2

/-- The same match after recovering the leading coordinate. -/
def Rest (P Q : Grid) (b c d e : ℝ) : Prop :=
  ∀ ⦃x y z⦄, P.M x y z → ∃ v w, Q.M x v w ∧
    y^2+z^2=v^2+w^2 ∧ b*y^2+c*z^2=d*v^2+e*w^2

variable {P Q : Grid} {a b c d e f : ℝ}

theorem Match.orient (h : P.Match Q 0 b c 0 d e) {x y z} (p : P.M x y z) :
    ∃ u v w, Q.M u v w ∧ 0 ≤ u ∧
    x^2+y^2+z^2=u^2+v^2+w^2 ∧ b*y^2+c*z^2=d*v^2+e*w^2 := by
  obtain ⟨u,v,w,m,h1,h2⟩ := h p
  simp only [zero_mul,zero_add] at h2
  rcases le_total 0 u with g|g
  · exact ⟨u,v,w,m,g,h1,h2⟩
  · exact ⟨-u,-v,-w,Q.neg m,neg_nonneg.mpr g,by simpa only [neg_sq] using h1,
      by simpa only [neg_sq] using h2⟩

theorem Match.track (h : P.Match Q 0 b c 0 d e) (hd : 0 < d) (he : 0 < e)
    {x y z : ℕ → ℝ} {l r : ℝ} (p : ∀ n, P.M (x n) (y n) (z n))
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop (𝓝 l)) (hz : Tendsto z atTop (𝓝 r)) :
    ∃ (k : ℕ → ℕ) (u v w : ℕ → ℝ) (s t : ℝ), Tendsto k atTop atTop ∧
      (∀ n, Q.M (u n) (v n) (w n)) ∧
      (∀ n, (x (k n))^2+(y (k n))^2+(z (k n))^2=(u n)^2+(v n)^2+(w n)^2) ∧
      Tendsto (fun n => u n - x (k n)) atTop (𝓝 0) ∧
      Tendsto v atTop (𝓝 s) ∧ Tendsto w atTop (𝓝 t) ∧
      b*l^2+c*r^2=d*s^2+e*t^2 := by
  choose u v w m h0 h1 h2 using fun n => h.orient (p n)
  have lim : Tendsto (fun n => d*(v n)^2+e*(w n)^2) atTop (𝓝 (b*l^2+c*r^2)) :=
    (plane_limit hy hz b c).congr' (Eventually.of_forall h2)
  obtain ⟨k,s,t,hk,hv,hw,q⟩ := plane_subseq hd he lim
  refine ⟨k,u ∘ k,v ∘ k,w ∘ k,s,t,hk,fun n => m _,fun n => h1 _,?_,hv,hw,q.symm⟩
  apply long_diff (hx.comp hk) (fun n => h0 _) (a:= l^2+r^2-(s^2+t^2))
  have g := (((hy.comp hk).pow 2).add ((hz.comp hk).pow 2)).sub
    ((hv.pow 2).add (hw.pow 2))
  apply g.congr'
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply]
  linarith only [h1 (k n)]

/-- Difference of the two norm equations after canceling their long common part. -/
theorem cross_cancel {x y z u v w p q r s t : ℝ}
    (h : x^2+y^2+z^2=u^2+v^2+w^2)
    (i : (x+p)^2+(y+q)^2+(z+r)^2=(u+p)^2+(v+s)^2+(w+t)^2) :
    q^2+r^2+2*(y*q+z*r) = s^2+t^2+2*((u-x)*p+v*s+w*t) := by
  linear_combination i-h

end Grid
end
end Powder

/- QLift -/
namespace Powder
noncomputable section
open Filter Topology

theorem zero_plane {d e s t : ℝ} (hd : 0 < d) (he : 0 < e)
    (q : d*s^2+e*t^2 = 0) : s = 0 ∧ t = 0 := by
  have n := mul_nonneg hd.le (sq_nonneg s)
  have m := mul_nonneg he.le (sq_nonneg t)
  constructor
  · by_contra hs
    linarith only [q,m,mul_pos hd (sq_pos_of_ne_zero hs)]
  · by_contra ht
    linarith only [q,n,mul_pos he (sq_pos_of_ne_zero ht)]

namespace Grid
variable {P Q : Grid} {a b c d e f : ℝ}

theorem cross_limit {x y z u v w : ℕ → ℝ} {p q r s t : ℝ}
    (hy : Tendsto y atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0))
    (hu : Tendsto (fun n => u n - x n) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (h : ∀ n, (x n)^2+(y n)^2+(z n)^2=(u n)^2+(v n)^2+(w n)^2)
    (i : ∃ᶠ n in atTop, (x n+p)^2+(y n+q)^2+(z n+r)^2=
      (u n+p)^2+(v n+s)^2+(w n+t)^2) :
    q^2+r^2=s^2+t^2 := by
  have l := (((hy.mul_const q).add (hz.mul_const r)).const_mul 2).const_add (q^2+r^2)
  have k := ((((hu.mul_const p).add (hv.mul_const s)).add (hw.mul_const t)).const_mul 2).const_add
    (s^2+t^2)
  have eq := tendsto_nhds_unique_of_frequently_eq l k
    (i.mono fun n j => cross_cancel (h n) j)
  simpa only [zero_mul,add_zero,mul_zero] using eq

/-- Matching the values of a pair with a common simple extremal direction
recovers the component along that direction point by point. -/
theorem Match.recover (h : P.Match Q 0 b c 0 d e) (hd : 0 < d) (he : 0 < e)
    (A : P.Ray atTop (𝓝 0) (𝓝 0)) (D : Q.Bounded) : P.Rest Q b c d e := by
  obtain ⟨x,y,z,m,hx,hy,hz⟩ := A
  obtain ⟨k,u,v,w,s,t,hk,m1,n1,hu,hv,hw,q⟩ := h.track hd he m hx hy hz
  have zq : d*s^2+e*t^2=0 := by simpa using q.symm
  obtain ⟨rfl,rfl⟩ := zero_plane hd he zq
  intro p j l g
  have mx := fun n => P.add (m (k n)) g
  have hx' := tendsto_atTop_add_const_right atTop p (hx.comp hk)
  have hy' : Tendsto (fun n => y (k n)+j) atTop (𝓝 j) := by
    simpa only [zero_add,Function.comp_apply] using (hy.comp hk).add_const j
  have hz' : Tendsto (fun n => z (k n)+l) atTop (𝓝 l) := by
    simpa only [zero_add,Function.comp_apply] using (hz.comp hk).add_const l
  obtain ⟨i,X,Y,Z,a',b',hi,m2,n2,hX,hY,hZ,eq⟩ := h.track hd he mx hx' hy' hz'
  have dh := hu.comp hi
  have dv := hv.comp hi
  have dw := hw.comp hi
  have dx : Tendsto (fun n => X n-u (i n)) atTop (𝓝 p) := by
    have f := (hX.sub dh).add_const p
    simp only [sub_self,zero_add] at f
    apply f.congr'
    exact Eventually.of_forall (fun n => by simp only [Function.comp_apply]; ring)
  have dy : Tendsto (fun n => Y n-v (i n)) atTop (𝓝 a') := by
    simpa only [sub_zero,Function.comp_apply] using hY.sub dv
  have dz : Tendsto (fun n => Z n-w (i n)) atTop (𝓝 b') := by
    simpa only [sub_zero,Function.comp_apply] using hZ.sub dw
  have fr := stationary D (fun n => Q.sub (m2 n) (m1 (i n))) dx dy dz
  obtain ⟨n,hn⟩ := fr.exists
  have mq := Q.sub (m2 n) (m1 (i n))
  rw [hn.1,hn.2.1,hn.2.2] at mq
  refine ⟨a',b',mq,?_,eq⟩
  apply cross_limit (x:=fun n => x (k (i n))) (u:=u ∘ i)
    ((hy.comp hk).comp hi) ((hz.comp hk).comp hi) dh dv dw (fun n => n1 (i n))
  apply fr.mono
  rintro N ⟨C,E,F⟩
  have e1 := (sub_eq_iff_eq_add'.mp C)
  have e2 := (sub_eq_iff_eq_add'.mp E)
  have e3 := (sub_eq_iff_eq_add'.mp F)
  simpa only [Function.comp_apply,e1,e2,e3] using n2 N

end Grid
end
end Powder

/- QOrder -/
namespace Powder
noncomputable section
open Filter Topology

theorem ray_coeff {x y z : ℕ → ℝ} {a b c : ℝ}
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 0)) (h : ∀ n, 0 ≤ a*(x n)^2+b*(y n)^2+c*(z n)^2) :
    0 ≤ a := by
  by_contra! neg
  have zt : Tendsto (fun n => b*(y n)^2+c*(z n)^2) atTop (𝓝 0) := by
    simpa using plane_limit hy hz b c
  obtain ⟨n,h1,h2,h3⟩ := ((hx.eventually (eventually_ge_atTop 1)).and
    (((hx.atTop_mul_const (neg_pos.mpr neg)).eventually (eventually_ge_atTop 1)).and
    (zt.eventually_lt_const (by norm_num : (0:ℝ) < 1)))).exists
  have ge := mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ x n)
  linarith only [h n,ge,h3]

namespace Grid
variable {P Q : Grid} {a b c d e f : ℝ}

def rev (P : Grid) : Grid where
  M x y z := P.M z y x
  zero := P.zero
  sub h g := P.sub h g

theorem Bounded.rev (h : P.Bounded) : P.rev.Bounded := by
  intro r
  refine ((h r).image (fun m : ℝ × ℝ × ℝ => (m.2.2,m.2.1,m.1))).subset ?_
  rintro ⟨x,y,z⟩ ⟨p,j,k,l⟩
  exact ⟨(z,y,x),⟨p,l,k,j⟩,rfl⟩

theorem Axes.rev (h : P.Axes) : P.rev.Axes := by
  obtain ⟨⟨x,y,z,m,u,v,w⟩,⟨i,j,k,g,r,s,t⟩,⟨l,n,o,p,q,d',f'⟩⟩ := h
  exact ⟨⟨o,n,l,p,f',d',q⟩,⟨k,j,i,g,t,s,r⟩,⟨z,y,x,m,w,v,u⟩⟩

theorem Match.rev (h : P.Match Q a b c d e f) :
    P.rev.Match Q.rev (-c) (-b) (-a) (-f) (-e) (-d) := by
  intro x y z p
  obtain ⟨u,v,w,m,i,j⟩ := h p
  exact ⟨w,v,u,m,by linarith only [i],by linarith only [j]⟩

theorem Match.min_le (h : P.Match Q a b c d e f) (A : P.Axes)
    (de : d ≤ e) (df : d ≤ f) : d ≤ a := by
  obtain ⟨x,y,z,p,hx,hy,hz⟩ := A.1
  apply sub_nonneg.mp
  apply ray_coeff (b:=b-d) (c:=c-d) hx hy hz
  intro n
  obtain ⟨u,v,w,_,i,j⟩ := h (p n)
  have l := mul_nonneg (sub_nonneg.mpr de) (sq_nonneg v)
  have k := mul_nonneg (sub_nonneg.mpr df) (sq_nonneg w)
  calc
    _ ≤ (e-d)*v^2+(f-d)*w^2 := add_nonneg l k
    _ = _ := by linear_combination d*i-j

theorem Match.ends (h : P.Match Q a b c d e f) (g : Q.Match P d e f a b c)
    (A : P.Axes) (B : Q.Axes) (ab : a ≤ b) (bc : b ≤ c) (de : d ≤ e) (ef : e ≤ f) :
    a = d ∧ c = f := by
  have i := h.min_le A de (de.trans ef)
  have j := g.min_le B ab (ab.trans bc)
  have k := h.rev.min_le A.rev (neg_le_neg ef) (neg_le_neg (de.trans ef))
  have l := g.rev.min_le B.rev (neg_le_neg bc) (neg_le_neg (ab.trans bc))
  exact ⟨le_antisymm j i,by linarith only [k,l]⟩

theorem Match.shift (h : P.Match Q a b c a d e) :
    P.Match Q 0 (b-a) (c-a) 0 (d-a) (e-a) := by
  intro x y z p
  obtain ⟨u,v,w,m,i,j⟩ := h p
  exact ⟨u,v,w,m,i,by linear_combination j-a*i⟩

theorem Rest.middle (h : P.Rest Q b c d e) (A : P.Axes) (de : d ≤ e) :
    d ≤ b := by
  obtain ⟨x,y,z,p,hx,hy,hz⟩ := A.2.1
  apply sub_nonneg.mp
  apply ray_coeff (b:=0) (c:=c-d) hy hx hz
  intro n
  obtain ⟨v,w,_,i,j⟩ := h (p n)
  calc
    _ ≤ (e-d)*w^2 := mul_nonneg (sub_nonneg.mpr de) (sq_nonneg _)
    _ = _ := by linear_combination d*i-j

end Grid
end
end Powder

/- QSimple -/
namespace Powder
noncomputable section
open Filter Topology
namespace Grid
variable {P Q : Grid} {a b c d e f : ℝ}

theorem Rest.covers (h : P.Rest Q b c b c) (bc : b < c) : Q.Covers P := by
  intro x y z p
  obtain ⟨v,w,m,i,j⟩ := h p
  have eq : (c-b)*(y^2-v^2)=0 := by linear_combination c*i-j
  have sy := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr bc.ne'))
  have sz : z^2=w^2 := by linarith only [i,sy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sy.symm with h1|h1 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sz.symm with h2|h2 <;> rw [h1,h2] at m
  · exact .inl m
  · exact .inr (.inl m)
  · exact .inr (.inr (.inl m))
  · exact .inr (.inr (.inr m))

theorem Match.middle (h : P.Match Q a b c a d c)
    (A : P.Axes) (E : Q.Bounded) (ad : a < d) (dc : d ≤ c) : d ≤ b := by
  have k := h.shift.recover (sub_pos.mpr ad) (sub_pos.mpr (ad.trans_le dc)) A.1 E
  have z := k.middle A (show d-a ≤ c-a by linarith only [dc])
  linarith only [z]

theorem Match.simple (h : P.Match Q a b c d e f) (g : Q.Match P d e f a b c)
    (A : P.Axes) (B : Q.Axes) (D : P.Bounded) (E : Q.Bounded)
    (ab : a < b) (bc : b < c) (de : d ≤ e) (ef : e ≤ f) :
    a = d ∧ b = e ∧ c = f ∧ P.Align Q := by
  obtain ⟨rfl,rfl⟩ := h.ends g A B ab.le bc.le de ef
  have i : b ≤ e := g.middle B D ab bc.le
  have j : a < e := ab.trans_le i
  have k : e ≤ b := h.middle A E j ef
  obtain rfl := le_antisymm i k
  have p := h.shift.recover (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc)) A.1 E
  have q := g.shift.recover (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc)) B.1 D
  have l : b-a < c-a := by linarith
  exact ⟨rfl,rfl,rfl,rigid D (p.covers l) (q.covers l)⟩

theorem simple_frames (F G : Frame)
    (h : (lattice (coords F)).Match (lattice (coords G)) a b c d e f)
    (g : (lattice (coords G)).Match (lattice (coords F)) d e f a b c)
    (ab : a < b) (bc : b < c) (de : d ≤ e) (ef : e ≤ f) :
    a = d ∧ b = e ∧ c = f ∧
    ∃ U : ZM, IsUnit U.det ∧ ∀ (x : W) (i : Fin 3),
      (G x i)^2=(F ((re U).mulVec x) i)^2 := by
  obtain ⟨i,j,k,p⟩ := h.simple g (frame_axes F) (frame_axes G)
    (discrete_frame F) (discrete_frame G) ab bc de ef
  exact ⟨i,j,k,frame_integral F G p⟩

end Grid
end
end Powder

/- QAlgebra -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

abbrev RM := Matrix (Fin 3) (Fin 3) ℝ
abbrev QM := Matrix (Fin 3) (Fin 3) ℚ

theorem form_dot (A : RM) (x : W) : form A x = x ⬝ᵥ (A *ᵥ x) := by
  simp only [form,dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_change (A C : RM) (x : W) :
    form A (C *ᵥ x) = form (Cᵀ * A * C) x := by
  rw [form_dot,form_dot,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec x Cᵀ,vecMul_transpose]

theorem diag_form (v x : W) :
    form (diagonal v) x = ∑ i, v i * (x i)^2 := by
  rw [form_dot]
  simp only [dotProduct,mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem one_form (x : W) : form 1 x = ∑ i, (x i)^2 := by
  simp only [form_dot,one_mulVec,dotProduct,sq]

structure Spectrum (A M : RM) where
  F : Frame
  a : ℝ
  b : ℝ
  c : ℝ
  ab : a ≤ b
  bc : b ≤ c
  first : ∀ x, form A x = (F x 0)^2+(F x 1)^2+(F x 2)^2
  second : ∀ x, form M x = a*(F x 0)^2+b*(F x 1)^2+c*(F x 2)^2

theorem spectrum_of_diag {A M T : RM} {d : W} (unit : IsUnit T)
    (hA : Tᵀ*A*T = 1) (hM : Tᵀ*M*T = diagonal d) : Nonempty (Spectrum A M) := by
  let C := T.toLinearEquiv' unit.invertible
  let s := Tuple.sort d
  let F := C.symm.trans (LinearEquiv.funCongrLeft ℝ ℝ s)
  have eq : ∀ x, T *ᵥ C.symm x = x := fun x => C.apply_symm_apply x
  have mon : Monotone (d ∘ s) := Tuple.monotone_sort d
  refine ⟨⟨F,d (s 0),d (s 1),d (s 2),mon (show 0 ≤ (1:Fin 3) by decide),
    mon (show (1:Fin 3) ≤ 2 by decide),?_,?_⟩⟩
  · intro x
    have z := form_change A T (C.symm x)
    rw [eq,hA,one_form,← Equiv.sum_comp s (fun i => (C.symm x i)^2),Fin.sum_univ_three] at z
    exact z
  · intro x
    have z := form_change M T (C.symm x)
    rw [eq,hM,diag_form,← Equiv.sum_comp s (fun i => d i * (C.symm x i)^2),
      Fin.sum_univ_three] at z
    exact z

end
end Powder

/- QSpectrum -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions
open scoped MatrixOrder

theorem pd_of_pos {A : RM} (h : IsPosDefForm A) : A.PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨isHermitian_iff_isSymm.mpr h.1,fun x hx => ?_⟩
  simpa only [star_trivial,← form_dot] using h.2 x hx

theorem whiten {A : RM} (h : IsPosDefForm A) :
    ∃ C : RM, IsUnit C ∧ Cᵀ*A*C=1 := by
  let S := CFC.sqrt A
  have sqr : S^2 = A := CFC.sq_sqrt A (pd_of_pos h).posSemidef.nonneg
  have u : IsUnit S := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (sqr.symm ▸ (pd_of_pos h).isUnit : IsUnit (S^2))
  have ht : Sᵀ = S := isHermitian_iff_isSymm.mp
    (show S.IsHermitian from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A))
  have rs : S*S⁻¹=1 := mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp u)
  have ls : (S⁻¹)ᵀ*S=1 := by
    simpa only [transpose_mul,ht,transpose_one] using congrArg Matrix.transpose rs
  refine ⟨S⁻¹,isUnit_nonsing_inv_iff.mpr u,?_⟩
  calc
    _ = (S⁻¹)ᵀ*(S*S)*S⁻¹ := congrArg (fun B => (S⁻¹)ᵀ*B*S⁻¹) (by rw [← sq,sqr])
    _ = 1 := by rw [← Matrix.mul_assoc,ls,Matrix.one_mul,rs]

theorem orthogonal {M : RM} (h : M.IsSymm) :
    ∃ U : RM, ∃ d : W, IsUnit U ∧ Uᵀ*U=1 ∧ Uᵀ*M*U=diagonal d := by
  have herm := isHermitian_iff_isSymm.mpr h
  let U : RM := herm.eigenvectorUnitary
  have st : star U = Uᵀ := U.conjTranspose_eq_transpose_of_trivial
  have on : Uᵀ*U=1 := by
    rw [← st]
    exact Unitary.coe_star_mul_self herm.eigenvectorUnitary
  have unit : IsUnit U := isUnit_of_mul_isUnit_right (on.symm ▸ isUnit_one : IsUnit (Uᵀ*U))
  refine ⟨U,herm.eigenvalues,unit,on,?_⟩
  have e := herm.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at e
  rw [← st]
  exact e

theorem spectral {A M : RM} (a : IsPosDefForm A) (m : M.IsSymm) :
    Nonempty (Spectrum A M) := by
  obtain ⟨C,cu,h⟩ := whiten a
  have z : (Cᵀ*M*C).IsSymm := by
    change (Cᵀ*M*C)ᵀ = Cᵀ*M*C
    rw [transpose_mul,transpose_mul,transpose_transpose,m.eq,Matrix.mul_assoc]
  obtain ⟨U,d,uu,u,q⟩ := orthogonal z
  refine spectrum_of_diag (d:=d) (cu.mul uu) ?_ ?_
  · calc
      _ = Uᵀ * (Cᵀ*A*C) * U := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h,Matrix.mul_one,u]
  · calc
      _ = Uᵀ * (Cᵀ*M*C) * U := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := q

end
end Powder

/- QLink -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

def Fits (A B M N : RM) : Prop :=
  ∀ x y : V, form A (realVec x) = form B (realVec y) →
    form M (realVec x) = form N (realVec y)

variable {A B M N : RM}

theorem Fits.symm (i : Fits A B M N) : Fits B A N M :=
  fun y x e => (i x y e.symm).symm

theorem peak_of_eq (q : values A = values B) (x : V) :
    ∃ y : V, form A (realVec x) = form B (realVec y) := by
  by_cases h : x=0
  · subst x
    exact ⟨0,by simp [form,realVec]⟩
  have m : form A (realVec x) ∈ values B := q ▸ (show form A (realVec x) ∈ values A from ⟨x,h,rfl⟩)
  obtain ⟨y,_,e⟩ := m
  exact ⟨y,e.symm⟩

theorem Fits.matches (i : Fits A B M N) (q : values A = values B)
    (p : Spectrum A M) (r : Spectrum B N) :
    (lattice (coords p.F)).Match (lattice (coords r.F)) p.a p.b p.c r.a r.b r.c := by
  rintro a b c ⟨x,rfl,rfl,rfl⟩
  obtain ⟨y,e⟩ := peak_of_eq q x
  have m := i x y e
  rw [p.first,r.first] at e
  rw [p.second,r.second] at m
  exact ⟨_,_,_,⟨y,rfl,rfl,rfl⟩,e,m⟩

theorem Fits.ordered (i : Fits A B M N) (q : values A = values B)
    (p : Spectrum A M) (r : Spectrum B N) :
    p.a = r.a ∧ p.c = r.c :=
  (i.matches q p r).ends (i.symm.matches q.symm r p) (Grid.frame_axes p.F)
    (Grid.frame_axes r.F) p.ab p.bc r.ab r.bc

theorem Fits.simple (i : Fits A B M N) (q : values A = values B)
    (p : Spectrum A M) (r : Spectrum B N) (l : p.a < p.b) (u : p.b < p.c) :
    ∃ U : ZM, IsUnit U.det ∧
    (∀ x, form B x = form A ((re U).mulVec x)) ∧
    (∀ x, form N x = form M ((re U).mulVec x)) := by
  obtain ⟨ea,eb,ec,T,unit,eq⟩ := Grid.simple_frames p.F r.F (i.matches q p r)
    (i.symm.matches q.symm r p) l u r.ab r.bc
  refine ⟨T,unit,?_,?_⟩
  · intro x
    rw [p.first,r.first,eq x 0,eq x 1,eq x 2]
  · intro x
    rw [p.second,r.second,eq x 0,eq x 1,eq x 2,ea,eb,ec]

theorem Fits.repeated (i : Fits A B M N) (q : values A = values B)
    (ne : ¬EquivTo (form A) (form B)) (b : IsPosDefForm B) (n : N.IsSymm)
    (p : Spectrum A M) : p.a=p.b ∨ p.b=p.c := by
  by_contra! h
  obtain ⟨r⟩ := spectral b n
  obtain ⟨T,u,z,_⟩ := i.simple q p r (lt_of_le_of_ne p.ab h.1) (lt_of_le_of_ne p.bc h.2)
  exact ne ⟨T,u,z⟩

end
end Powder

/- QEntries -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {A B M N : RM}

def Separate (M N : RM) : Prop :=
  ∀ r s : ℝ, (∀ x : W, r * form M x + s * form N x = 0) → r=0 ∧ s=0

theorem read_entry (A : RM) (h : A.IsSymm) (i j : Fin 3) :
    form A (Pi.single i 1 + Pi.single j 1) - form A (Pi.single i 1) -
    form A (Pi.single j 1) = 2 * A i j := by
  simp only [form_dot,mulVec_add,mulVec_single_one,add_dotProduct,
    dotProduct_add,single_one_dotProduct,col_apply]
  rw [h.apply i j]
  ring

theorem combo_entry (m : M.IsSymm) (n : N.IsSymm) (r s : ℝ)
    (z : ∀ x, r * form M x + s * form N x = 0) (i j : Fin 3) :
    r * M i j + s * N i j = 0 := by
  linear_combination (1/2) * z (Pi.single i 1 + Pi.single j 1) -
    (1/2) * z (Pi.single i 1) - (1/2) * z (Pi.single j 1) -
    (r/2) * read_entry M m i j - (s/2) * read_entry N n i j

abbrev Reader := ℝ →ₗ[ℚ] ℚ

def readForm (L : Reader) (A : RM) : RM :=
  A.map (fun x => (L x : ℝ))

theorem read_symm (L : Reader) (a : A.IsSymm) : (readForm L A).IsSymm := by
  ext i j
  simp only [readForm,transpose_apply,map_apply,a.apply i j]

theorem read_value (L : Reader) (A : RM) (x : V) :
    form (readForm L A) (realVec x) = (L (form A (realVec x)) : ℝ) := by
  have move : ∀ a : ℝ, ∀ m : ℤ, (L (a * m) : ℝ) = (L a : ℝ)*m := by
    intro a m
    rw [mul_comm a,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
    push_cast
    ring
  simp only [form,readForm,realVec,map_apply,map_sum,Rat.cast_sum,move]

theorem read_fit (L : Reader) : Fits A B (readForm L A) (readForm L B) := by
  intro x y k
  rw [read_value,read_value,k]

theorem independent_reads (a : A.IsSymm) (irr : ¬IsRationalMultiple A) :
    ∃ D E : Reader, Separate (readForm D A) (readForm E A) := by
  have entry : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    apply irr
    refine ⟨0,0,?_⟩
    ext i j
    simp [h]
  obtain ⟨i,j,h⟩ := entry
  obtain ⟨D,hd⟩ := Module.Projective.exists_dual_eq_one ℚ h
  have k : ∃ u v, A u v - (D (A u v)) • A i j ≠ 0 := by
    by_contra! h'
    apply irr
    refine ⟨A i j,A.map D,?_⟩
    ext u v
    have e := sub_eq_zero.mp (h' u v)
    rw [Rat.smul_def,mul_comm] at e
    exact e
  obtain ⟨u,v,k⟩ := k
  obtain ⟨L,l⟩ := Module.Projective.exists_dual_eq_one ℚ k
  let E : Reader := L - L (A i j) • D
  have e0 : E (A i j) = 0 := by simp [E,hd]
  have e1 : E (A u v) = 1 := by
    rw [map_sub,map_smul,smul_eq_mul,mul_comm] at l
    exact l
  refine ⟨D,E,?_⟩
  intro r s t
  have z := combo_entry (read_symm D a) (read_symm E a) r s t
  have r0 : r=0 := by simpa [readForm,hd,e0] using z i j
  exact ⟨r0, by simpa [readForm,r0,e1] using z u v⟩

end
end Powder

/- QSplit -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

structure Problem (A B : RM) : Prop where
  left : IsPosDefForm A
  right : IsPosDefForm B
  peaks : values A = values B
  apart : ¬ EquivTo (form A) (form B)
  irr : ¬ IsRationalMultiple A

structure Signal (A B : RM) where
  M : RM
  N : RM
  m : M.IsSymm
  n : N.IsSymm
  ok : Fits A B M N

variable {A B : RM}

theorem form_mix (A M : RM) (r s : ℝ) (x : W) :
    form (r • A + s • M) x = r * form A x + s * form M x := by
  simp only [form_dot,add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul]

def Signal.mix (L K : Signal A B) (r s : ℝ) : Signal A B where
  M := r • L.M + s • K.M
  N := r • L.N + s • K.N
  m := (L.m.smul r).add (K.m.smul s)
  n := (L.n.smul r).add (K.n.smul s)
  ok := by
    intro x y e
    rw [form_mix,form_mix,L.ok x y e,K.ok x y e]

def Problem.read (p : Problem A B) (L : Reader) : Signal A B :=
  ⟨readForm L A,readForm L B,read_symm L p.left.1,read_symm L p.right.1,read_fit L⟩

def Problem.base (p : Problem A B) : Signal A B :=
  ⟨A,B,p.left.1,p.right.1,fun _ _ e => e⟩

structure SplitForm (A M : RM) where
  F : Frame
  a : ℝ
  b : ℝ
  first : ∀ x, form A x = (F x 0)^2 + ((F x 1)^2+(F x 2)^2)
  second : ∀ x, form M x = a*(F x 0)^2 + b*((F x 1)^2+(F x 2)^2)

def height (F : Frame) : W →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp F.toLinearMap

theorem SplitForm.diff {M : RM} (p : SplitForm A M) (x : W) :
    form M x = p.b * form A x + (p.a-p.b) * (height p.F x)^2 := by
  rw [p.first,p.second]
  change _ = _ + _ * (p.F x 0)^2
  ring

theorem Signal.split (L : Signal A B) (left : IsPosDefForm A) (right : IsPosDefForm B)
    (peaks : values A = values B) (apart : ¬ EquivTo (form A) (form B)) : Nonempty (SplitForm A L.M) := by
  obtain ⟨d⟩ := spectral left L.m
  rcases L.ok.repeated peaks apart right L.n d with h|h
  · let G := d.F.trans (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0:Fin 3) 2))
    have q : ∀ x, G x 0 = d.F x 2 ∧ G x 1 = d.F x 1 ∧ G x 2 = d.F x 0 := by
      intro x
      change d.F x (Equiv.swap 0 2 0) = _ ∧ d.F x (Equiv.swap 0 2 1) = _ ∧
        d.F x (Equiv.swap 0 2 2) = _
      simp [Equiv.swap_apply_def]
    refine ⟨G,d.c,d.b,?_,?_⟩
    · intro x
      rw [d.first,(q x).1,(q x).2.1,(q x).2.2]
      ring
    · intro x
      rw [d.second,h,(q x).1,(q x).2.1,(q x).2.2]
      ring
  · refine ⟨d.F,d.a,d.b,?_,?_⟩
    · intro x
      rw [d.first,add_assoc]
    · intro x
      rw [d.second,← h,mul_add,add_assoc]

theorem Problem.split (p : Problem A B) (L : Signal A B) : Nonempty (SplitForm A L.M) :=
  L.split p.left p.right p.peaks p.apart

theorem Problem.read_distinct (p : Problem A B) (L : Reader)
    (H : SplitForm A (readForm L A)) (nonzero : ∃ x, form (readForm L A) x ≠ 0) :
    H.a ≠ H.b := by
  intro h
  have eq : ∀ x, form (readForm L A) x = H.b * form A x := by
    intro x
    simp only [H.diff,h,sub_self,zero_mul,add_zero]
  have pos : H.b ≠ 0 := by
    obtain ⟨x,hx⟩ := nonzero
    intro g
    exact hx (by rw [eq,g,zero_mul])
  have q := combo_entry (read_symm L p.left.1) p.left.1 1 (-H.b)
    (fun x => by rw [eq]; ring)
  apply p.irr
  refine ⟨H.b⁻¹,A.map L,?_⟩
  ext i j
  change A i j = H.b⁻¹ * readForm L A i j
  have t : readForm L A i j = H.b * A i j := by linarith only [q i j]
  rw [t,← mul_assoc,inv_mul_cancel₀ pos,one_mul]

end
end Powder

/- QKernel -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

theorem kernel_pair {K : Type} [Field K] (L J : (Fin 3 → K) →ₗ[K] K) :
    ∃ v, v ≠ 0 ∧ L v = 0 ∧ J v = 0 := by
  have h : LinearMap.ker (L.prod J) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Module.finrank_prod]
  obtain ⟨v,q,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hp : (L v,J v) = 0 := LinearMap.mem_ker.mp q
  exact ⟨v,ne,congrArg Prod.fst hp,congrArg Prod.snd hp⟩

theorem height_scale {G F : Frame}
    (h : ∀ x, height F x = 0 → height G x = 0) :
    ∃ c, ∀ x, height G x = c * height F x := by
  let y := F.symm (Pi.single 0 1)
  have g : height F y = 1 := by
    change F (F.symm _) 0 = 1
    rw [F.apply_symm_apply,Pi.single_eq_same]
  refine ⟨height G y,fun x => ?_⟩
  have p := h (x - (height F x) • y) (by rw [map_sub,map_smul,g,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,mul_comm (height F x)] at p
  exact sub_eq_zero.mp p

variable {A B : RM}

/-- A difference of two squared heights can have a repeated eigenvalue
only if the height maps are proportional. -/
theorem one_line (p : Problem A B) (F G : Frame) (K : Signal A B)
    (h : ∀ x, form K.M x = (height F x)^2 - (height G x)^2) :
    ∃ c, ∀ x, height G x = c * height F x := by
  obtain ⟨S⟩ := p.split K
  have i : ∀ x, (height F x)^2 - (height G x)^2 =
      S.b * form A x + (S.a-S.b) * (height S.F x)^2 :=
    fun x => (h x).symm.trans (S.diff x)
  obtain ⟨u,hu,q1,q2⟩ := kernel_pair (height F) (height S.F)
  obtain ⟨v,hv,r1,r2⟩ := kernel_pair (height G) (height S.F)
  have up : S.b ≤ 0 := by
    have e := i u
    rw [q1,q2] at e
    by_contra! pos
    linarith only [e,mul_pos pos (p.left.2 u hu),sq_nonneg (height G u)]
  have low : 0 ≤ S.b := by
    have e := i v
    rw [r1,r2] at e
    by_contra! neg
    linarith only [e,mul_neg_of_neg_of_pos neg (p.left.2 v hv),sq_nonneg (height F v)]
  have z := le_antisymm up low
  have j : ∀ x, (height F x)^2 - (height G x)^2 =
      S.a * (height S.F x)^2 := by
    intro x
    simpa only [z,zero_mul,zero_add,sub_zero] using i x
  rcases le_total 0 S.a with m|m
  · apply height_scale
    intro x f0
    have e := j x
    rw [f0] at e
    by_contra n
    linarith only [e,sq_pos_of_ne_zero n,mul_nonneg m (sq_nonneg (height S.F x))]
  · obtain ⟨c,hc⟩ := height_scale (G:=F) (F:=G) (by
      intro x g0
      have e := j x
      rw [g0] at e
      by_contra n
      linarith only [e,sq_pos_of_ne_zero n,mul_nonpos_of_nonpos_of_nonneg m (sq_nonneg (height S.F x))])
    have nz : c ≠ 0 := by
      intro n
      have v' := hc (F.symm (Pi.single 0 1))
      rw [n,zero_mul] at v'
      change F (F.symm _) 0 = 0 at v'
      rw [F.apply_symm_apply,Pi.single_eq_same] at v'
      exact one_ne_zero v'
    exact ⟨c⁻¹,fun x => by rw [hc,←mul_assoc,inv_mul_cancel₀ nz,one_mul]⟩

end
end Powder

/- QPencil -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {A B M N : RM}

theorem Problem.axis_signal (p : Problem A B) (L : Reader)
    (H : SplitForm A (readForm L A)) (nz : H.a ≠ H.b) :
    ∃ K : Signal A B, ∀ x, form K.M x = (height H.F x)^2 := by
  let t := (H.a-H.b)⁻¹
  refine ⟨(p.read L).mix p.base t (-(t*H.b)),fun x => ?_⟩
  change form (t • readForm L A + (-(t*H.b)) • A) x = _
  rw [form_mix,H.diff]
  have e : t * (H.a-H.b) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr nz)
  linear_combination (height H.F x)^2 * e

theorem Problem.axis_common (p : Problem A B) (D E : Reader)
    (F : SplitForm A (readForm D A)) (G : SplitForm A (readForm E A))
    (i : F.a ≠ F.b) (j : G.a ≠ G.b) :
    ∃ c, ∀ x, height G.F x = c * height F.F x := by
  obtain ⟨S,s⟩ := p.axis_signal D F i
  obtain ⟨T,t⟩ := p.axis_signal E G j
  apply one_line p F.F G.F (S.mix T 1 (-1))
  intro x
  change form ((1:ℝ) • S.M + (-1:ℝ) • T.M) x = _
  rw [form_mix,s,t]
  ring

structure Pencil (A : RM) where
  D : Reader
  E : Reader
  F : SplitForm A (readForm D A)
  c : ℝ
  d : ℝ
  second : ∀ x, form (readForm E A) x =
    c*(F.F x 0)^2+d*((F.F x 1)^2+(F.F x 2)^2)
  nz : F.a ≠ F.b
  det : F.a*d-F.b*c ≠ 0

theorem Separate.det (h : Separate M N) (F : SplitForm A M) {c d : ℝ}
    (j : ∀ x, form N x = c*(F.F x 0)^2+d*((F.F x 1)^2+(F.F x 2)^2)) :
    F.a*d-F.b*c ≠ 0 := by
  intro z
  have hb := h d (-F.b) (by
    intro x
    rw [F.second,j]
    linear_combination (F.F x 0)^2 * z)
  have ha := h c (-F.a) (by
    intro x
    rw [F.second,j]
    linear_combination -((F.F x 1)^2+(F.F x 2)^2) * z)
  have q := h 1 0 (by
    intro x
    rw [F.second,neg_eq_zero.mp ha.2,neg_eq_zero.mp hb.2]
    ring)
  exact one_ne_zero q.1

theorem Problem.pencil (p : Problem A B) : Nonempty (Pencil A) := by
  obtain ⟨D,E,i⟩ := independent_reads p.left.1 p.irr
  obtain ⟨F⟩ := p.split (p.read D)
  obtain ⟨G⟩ := p.split (p.read E)
  have m : F.a ≠ F.b := p.read_distinct D F (by
    by_contra! z
    exact one_ne_zero (i 1 0 (fun x => by simp [z])).1)
  have n : G.a ≠ G.b := p.read_distinct E G (by
    by_contra! z
    exact one_ne_zero (i 0 1 (fun x => by simp [z])).2)
  obtain ⟨t,ht⟩ := p.axis_common D E F G m n
  let c := G.b+(G.a-G.b)*t^2
  have h : ∀ x, form (readForm E A) x =
      c*(F.F x 0)^2+G.b*((F.F x 1)^2+(F.F x 2)^2) := by
    intro x
    change form (p.read E).M x = _
    rw [G.diff,F.first,ht]
    change _ + _ * (t*F.F x 0)^2 = _
    dsimp only [c]
    ring
  exact ⟨D,E,F,c,G.b,h,m,i.det F h⟩

end
end Powder

/- QIntegral -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

abbrev RW := Fin 3 → ℚ

def qvec : RW →ₗ[ℚ] W where
  toFun x := fun i => (x i : ℝ)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp [Rat.smul_def]

theorem integer_kernel (L J : RW →ₗ[ℚ] ℚ) :
    ∃ v : V, v ≠ 0 ∧ L (fun i => (v i:ℚ)) = 0 ∧ J (fun i => (v i:ℚ)) = 0 := by
  obtain ⟨x,hx,p,q⟩ := kernel_pair L J
  let d := ∏ i, (x i).den
  have pos : 0 < d := Finset.prod_pos (fun i _ => (x i).den_pos)
  have h : ∀ i : Fin 3, ∃ y : ℤ, (y:ℚ)=(d:ℚ)*x i := by
    intro i
    have dvd : (x i).den ∣ d := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    obtain ⟨k,hk⟩ := dvd
    refine ⟨(x i).num*k,?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose v hv using h
  have eq : (fun i => (v i:ℚ)) = (d:ℚ) • x := funext hv
  refine ⟨v,?_,by rw [eq,map_smul,p,smul_zero],by rw [eq,map_smul,q,smul_zero]⟩
  intro i
  rw [i] at eq
  have zero : (d:ℚ) • x = 0 := by rw [← eq]; ext; simp
  exact (smul_ne_zero (by exact_mod_cast pos.ne' : (d:ℚ) ≠ 0) hx) zero

theorem realVec_add (x y : V) : realVec (x+y) = realVec x + realVec y := by
  ext i
  simp [realVec]

theorem realVec_ne {x : V} (h : x ≠ 0) : realVec x ≠ 0 := by
  intro e
  apply h
  ext i
  have eq := congrFun e i
  simpa only [realVec,Pi.zero_apply,Int.cast_eq_zero] using eq

def polarAt (A : RM) (p : W) : W →ₗ[ℝ] ℝ where
  toFun x := p ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (A *ᵥ p)
  map_add' x y := by
    simp only [mulVec_add,dotProduct_add,add_dotProduct]
    ring
  map_smul' r x := by
    simp only [RingHom.id_apply,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring

theorem polar_at (A : RM) (p x : W) :
    polarAt A p x = form A (p+x) - form A p - form A x := by
  change p ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (A *ᵥ p) = _
  simp only [form_dot,mulVec_add,add_dotProduct,dotProduct_add]
  ring

def part (A : RM) (D : Reader) (p : V) : RW →ₗ[ℚ] ℚ :=
  D.comp (((polarAt A (realVec p)).restrictScalars ℚ).comp qvec)

theorem part_zero {A : RM} {D : Reader} {p x : V}
    (h : part A D p (fun i => (x i:ℚ))=0) :
    form (readForm D A) (realVec p + realVec x) =
      form (readForm D A) (realVec p) + form (readForm D A) (realVec x) := by
  have q : qvec (fun i => (x i:ℚ)) = realVec x := by
    ext i
    change (((x i:ℚ):ℝ)) = (x i:ℝ)
    simp
  change D (polarAt A (realVec p) (qvec (fun i => (x i:ℚ)))) = 0 at h
  rw [q,polar_at,← realVec_add,map_sub,map_sub] at h
  rw [← realVec_add,read_value,read_value,read_value]
  have f : D (form A (realVec (p+x))) =
      D (form A (realVec p)) + D (form A (realVec x)) := by linarith only [h]
  rw [f,Rat.cast_add]

end
end Powder

/- QNormal -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

theorem frame_mass (F : Frame) {x : V} (h : x ≠ 0) :
    0 < (F (realVec x) 0)^2 + (F (realVec x) 1)^2 + (F (realVec x) 2)^2 := by
  let y := F (realVec x)
  have nz : y ≠ 0 := F.map_ne_zero_iff.mpr (realVec_ne h)
  have e : ∃ i, y i ≠ 0 := by
    by_contra! g
    exact nz (funext g)
  obtain ⟨i,r⟩ := e
  change 0 < (y 0)^2 + (y 1)^2 + (y 2)^2
  have k : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases k with rfl|rfl|rfl <;> linarith only [sq_pos_of_ne_zero r,sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)]

theorem part_split {A : RM} {D : Reader} {F : Frame} {p x : V} {a b : ℝ}
    (s : ∀ y, form (readForm D A) y = a*(F y 0)^2+b*((F y 1)^2+(F y 2)^2))
    (h : part A D p (fun i => (x i:ℚ))=0) :
    a*(F (realVec p) 0 * F (realVec x) 0) +
    b*(F (realVec p) 1 * F (realVec x) 1 + F (realVec p) 2 * F (realVec x) 2)=0 := by
  have e := part_zero h
  rw [s,s,s,map_add,Pi.add_apply,Pi.add_apply,Pi.add_apply] at e
  linear_combination e/2

namespace Pencil
variable {A : RM} (T : Pencil A)

def grid : Grid := lattice (coords T.F.F)

theorem perp {x y z : ℝ} (hp : T.grid.M x y z) (ne : x ≠ 0) :
    ∃ u v, T.grid.M 0 u v ∧ 0 < u^2+v^2 ∧ y*u+z*v=0 := by
  obtain ⟨p,rfl,rfl,rfl⟩ := hp
  obtain ⟨w,nz,h,k⟩ := integer_kernel (part A T.D p) (part A T.E p)
  have i := part_split T.F.second h
  have j := part_split T.second k
  let F := T.F.F
  have er : (T.F.a*T.d-T.F.b*T.c) * (F (realVec p) 0 * F (realVec w) 0) = 0 := by
    linear_combination T.d*i - T.F.b*j
  have es : (T.F.a*T.d-T.F.b*T.c) *
      (F (realVec p) 1 * F (realVec w) 1 + F (realVec p) 2 * F (realVec w) 2) = 0 := by
    linear_combination T.F.a*j - T.c*i
  have z : F (realVec w) 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp er).resolve_left T.det)).resolve_left ne
  have l := frame_mass F nz
  rw [z] at l
  exact ⟨F (realVec w) 1,F (realVec w) 2,⟨w,z,rfl,rfl⟩,by linarith only [l],
    (mul_eq_zero.mp es).resolve_left T.det⟩

theorem transverse_reader :
    ∃ D : Reader, ∀ p w : V, T.F.F (realVec p) 0 = 0 →
    part A D p (fun i => (w i:ℚ)) = 0 →
    T.F.F (realVec p) 1 * T.F.F (realVec w) 1 +
      T.F.F (realVec p) 2 * T.F.F (realVec w) 2 = 0 := by
  by_cases b : T.F.b = 0
  · have d : T.d ≠ 0 := fun e => T.det (by rw [e,b]; ring)
    refine ⟨T.E,fun p w q h => ?_⟩
    have r := part_split T.second h
    rw [q,zero_mul,mul_zero,zero_add] at r
    exact (mul_eq_zero.mp r).resolve_left d
  · refine ⟨T.D,fun p w q h => ?_⟩
    have r := part_split T.F.second h
    rw [q,zero_mul,mul_zero,zero_add] at r
    exact (mul_eq_zero.mp r).resolve_left b

end Pencil

end
end Powder

/- QCross -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

open Filter Topology

theorem separate_perp {a b c d e f : ℝ} (u : a*c+b*d ≠ 0)
    (v : a*e+b*f = 0) (w : 0 < e^2+f^2) : c*f-d*e ≠ 0 := by
  intro l
  have p : (a*c+b*d)*e = 0 := by linear_combination c*v-b*l
  have q : (a*c+b*d)*f = 0 := by linear_combination d*v+a*l
  have e0 := (mul_eq_zero.mp p).resolve_left u
  have f0 := (mul_eq_zero.mp q).resolve_left u
  rw [e0,f0] at w
  norm_num at w

theorem pair_kernel {y z a b c d : ℝ} (h : a*d-b*c ≠ 0)
    (i : a*y+b*z=0) (j : c*y+d*z=0) : y=0 ∧ z=0 := by
  have p : (a*d-b*c)*y=0 := by linear_combination d*i-b*j
  have q : (a*d-b*c)*z=0 := by linear_combination a*j-c*i
  exact ⟨(mul_eq_zero.mp p).resolve_left h,(mul_eq_zero.mp q).resolve_left h⟩

def Grid.Flat (P : Grid) : Prop :=
  ∃ a b c d, P.M 0 a b ∧ P.M 0 c d ∧ a*d-b*c ≠ 0

def Grid.Axial (P : Grid) : Prop := ∃ x, P.M x 0 0 ∧ x ≠ 0

namespace Pencil
variable {A : RM} (T : Pencil A)

theorem flat : T.grid.Flat := by
  obtain ⟨x,y,z,m,hx,_,_⟩ := (Grid.frame_axes T.F.F).1
  obtain ⟨n,hn⟩ := (hx.eventually (eventually_gt_atTop 0)).exists
  obtain ⟨a,b,p,l,k⟩ := T.perp (m n) hn.ne'
  have c := T.grid.add (m n) p
  rw [add_zero] at c
  obtain ⟨u,v,g,t,e⟩ := T.perp c hn.ne'
  exact ⟨a,b,u,v,p,g,separate_perp (a:=y n+a) (b:=z n+b)
    (by linarith only [l,k]) e t⟩

theorem axial : T.grid.Axial := by
  obtain ⟨D,h⟩ := T.transverse_reader
  obtain ⟨a,b,c,d,⟨p,hp,rfl,rfl⟩,⟨q,hq,rfl,rfl⟩,ne⟩ := T.flat
  obtain ⟨w,nz,u,v⟩ := integer_kernel (part A D p) (part A D q)
  have s := h p w hp u
  have t := h q w hq v
  obtain ⟨y,z⟩ := pair_kernel ne s t
  refine ⟨T.F.F (realVec w) 0,⟨w,rfl,y,z⟩,?_⟩
  intro x
  have k := frame_mass T.F.F nz
  rw [x,y,z] at k
  norm_num at k

end Pencil

end
end Powder

/- QGap -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Grid

def Pole (P : Grid) : AddSubgroup ℝ where
  carrier := {x | P.M x 0 0}
  zero_mem' := P.zero
  add_mem' := by
    intro x y h k
    simpa only [Set.mem_ofPred_eq,add_zero] using P.add h k
  neg_mem' := by
    intro x h
    simpa only [Set.mem_ofPred_eq,neg_zero] using P.neg h

theorem generator {P : Grid} (d : P.Bounded) :
    ∃ r, P.M r 0 0 ∧ ∀ u, P.M u 0 0 → ∃ n : ℤ, (n:ℝ)*r=u := by
  have fin : {z : ℝ | z ∈ P.Pole ∧ 0 < z ∧ z ≤ 1}.Finite := by
    refine ((d 1).image Prod.fst).subset ?_
    rintro z ⟨h,l,u⟩
    exact ⟨(z,0,0),⟨h,by simpa only [abs_of_pos l] using u,by norm_num,by norm_num⟩,rfl⟩
  obtain ⟨r,h,q⟩ := cyclic _ fin
  exact ⟨r,h,fun u p => by simpa only [zsmul_eq_mul] using q u p⟩

theorem scaled (P : Grid) {x y z : ℝ} (k : ℤ) (h : P.M x y z) :
    P.M ((k:ℝ)*x) ((k:ℝ)*y) ((k:ℝ)*z) := by
  simpa only [zsmul_eq_mul] using P.times k h

end Grid

theorem square_gap (u v : ℤ) (hu : 0 ≤ u) (h : u^2 < v^2) : u ≤ v^2-u^2 := by
  rcases le_total v 0 with k|k
  · have i : v < -u := by
      by_contra! p
      nlinarith only [h,k,hu,p]
    have e : u+1 ≤ -v := by omega
    nlinarith
  · have i : u < v := by
      by_contra! p
      nlinarith only [h,k,hu,p]
    have e : u+1 ≤ v := by omega
    nlinarith

theorem no_fixed_gap (m t : ℤ) (hm : m ≠ 0) (r C : ℝ) (hr : 0 < r) (hc : 0 < C)
    (h : ∀ k : ℤ, ∃ j : ℤ, ((j:ℝ)^2 - ((k:ℝ)*m+t)^2)*r = C) : False := by
  obtain ⟨N,q⟩ := exists_nat_gt (C/r)
  let k : ℤ := m*((N:ℤ)+|t|)
  have l : (N:ℤ) ≤ k*m+t := by
    have i : (1:ℤ) ≤ m^2 := by
      have := sq_pos_of_ne_zero hm
      omega
    have p : 0 ≤ (N:ℤ)+|t| := by positivity
    dsimp [k]
    linarith only [mul_le_mul_of_nonneg_right i p,neg_le_abs t]
  obtain ⟨j,g⟩ := h k
  have aux : ((j:ℝ)^2 - (((k*m+t:ℤ):ℝ))^2) * r = C := by push_cast; exact g
  have p : (((k*m+t:ℤ):ℝ))^2 < (j:ℝ)^2 := by
    by_contra! neg
    linarith only [aux,hc,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr neg) hr.le]
  have t' := square_gap (k*m+t) j (le_trans (by positivity) l) (by exact_mod_cast p)
  have v : (N:ℝ) ≤ (j:ℝ)^2 - ((k:ℝ)*m+t)^2 := by exact_mod_cast (l.trans t')
  linarith only [g,(div_lt_iff₀ hr).mp q,mul_le_mul_of_nonneg_right v hr.le]

end
end Powder

/- QSquares -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

theorem gap_identity {a b c d m r t : ℝ} (k j : ℝ)
    (w : a^2+b^2=(m*r)^2) (s : 2*(a*c+b*d) = t*r^2)
    (e : (k*a+2*m*c)^2 + (k*b+2*m*d)^2=(j*r)^2) :
    (j^2 - (k*m+t)^2)*r^4 = 4*(a*d-b*c)^2 := by
  linear_combination (k^2*r^2-4*(c^2+d^2))*w +
    (2*k*m*r^2+2*(a*c+b*d)+t*r^2)*s - r^2*e

namespace Grid
variable {P Q : Grid}

theorem Flat.not_squares (h : P.Flat) (r : ℝ)
    (q : ∀ x y, P.M 0 x y → ∃ j : ℤ, x^2+y^2=((j:ℝ)*r)^2) : False := by
  obtain ⟨a,b,c,d,p,g,ne⟩ := h
  obtain ⟨m,w⟩ := q a b p
  obtain ⟨n,l⟩ := q c d g
  have z := P.add p g
  rw [zero_add] at z
  obtain ⟨i,e⟩ := q _ _ z
  have nz : (m:ℝ)*r ≠ 0 := by
    intro t
    rw [t] at w
    have u : a=0 := by nlinarith [sq_nonneg b]
    have v : b=0 := by nlinarith [sq_nonneg a]
    exact ne (by rw [u,v];ring)
  have mm : m ≠ 0 := by intro k;apply nz; rw [k];simp
  have rr : r ≠ 0 := by intro k; apply nz; rw [k,mul_zero]
  let t : ℤ := i^2-m^2-n^2
  have st : 2*(a*c+b*d)=(t:ℝ)*r^2 := by
    dsimp only [t]
    push_cast
    linear_combination e-w-l
  apply no_fixed_gap m t mm (r^4) (4*(a*d-b*c)^2) (by positivity)
    (mul_pos (by norm_num) (sq_pos_of_ne_zero ne))
  intro k
  have v := P.add (P.scaled k p) (P.scaled (2*m) g)
  simp only [mul_zero,zero_add,Int.cast_mul,Int.cast_ofNat] at v
  obtain ⟨j,f⟩ := q _ _ v
  exact ⟨j,gap_identity k j w st f⟩

theorem Flat.no_exchange (h : P.Flat) (d : Q.Bounded)
    (f : ∀ y z, P.M 0 y z → ∃ x, Q.M x 0 0 ∧ x^2 = y^2+z^2) : False := by
  obtain ⟨r,_,a⟩ := generator d
  apply h.not_squares r
  intro u v m
  obtain ⟨x,l,p⟩ := f u v m
  obtain ⟨j,q⟩ := a x l
  exact ⟨j,by rw [q,p]⟩

end Grid

end
end Powder

/- QEquiv -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

theorem re_mul (U T : ZM) : re (U*T) = re U * re T := by
  exact Matrix.map_mul (f:=Int.castRingHom ℝ)

theorem re_one : re 1 = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem equiv_back {f g : W → ℝ} (p : EquivTo f g) : EquivTo g f := by
  obtain ⟨U,h,q⟩ := p
  have u := (Matrix.isUnit_iff_isUnit_det U).mpr h
  have v := (Matrix.isUnit_iff_isUnit_det U⁻¹).mp (Matrix.isUnit_nonsing_inv_iff.mpr u)
  refine ⟨U⁻¹,v,fun x => ?_⟩
  change f x = g (re U⁻¹ *ᵥ x)
  have j : ∀ y, g y = f (re U *ᵥ y) := q
  rw [j,mulVec_mulVec,← re_mul,mul_nonsing_inv _ h,re_one,one_mulVec]

theorem equiv_trans {f g h : W → ℝ} (p : EquivTo f g) (q : EquivTo g h) : EquivTo f h := by
  obtain ⟨U,u,e⟩ := p
  obtain ⟨V,v,k⟩ := q
  refine ⟨U*V,by rw [det_mul]; exact u.mul v,fun x => ?_⟩
  change h x = f (re (U*V) *ᵥ x)
  rw [k,e,re_mul,← mulVec_mulVec]
  rfl

theorem equiv_refl (f : W → ℝ) : EquivTo f f := by
  refine ⟨1,by simp,?_⟩
  intro x
  change f x = f (re 1 *ᵥ x)
  rw [re_one,one_mulVec]

variable {A B M N : RM}

def SplitForm.grid (T : SplitForm A M) := lattice (coords T.F)

theorem SplitForm.matching (T : SplitForm A M) (S : SplitForm B N)
    (q : values A = values B) (f : Fits A B M N) :
    T.grid.Match S.grid T.a T.b T.b S.a S.b S.b := by
  rintro a b c ⟨x,rfl,rfl,rfl⟩
  obtain ⟨y,v⟩ := peak_of_eq q x
  have m := f x y v
  rw [T.first,S.first,← add_assoc,← add_assoc] at v
  rw [T.second,S.second,mul_add,mul_add,← add_assoc,← add_assoc] at m
  exact ⟨_,_,_,⟨y,rfl,rfl,rfl⟩,v,m⟩

end
end Powder

/- QMatch -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Grid
variable {P Q : Grid} {a b d e : ℝ}

theorem Match.negate (h : P.Match Q a b b d e e) :
    P.Match Q (-a) (-b) (-b) (-d) (-e) (-e) := by
  intro x y z m
  obtain ⟨u,v,w,n,i,j⟩ := h m
  exact ⟨u,v,w,n,i,by linarith only [j]⟩

theorem Match.low (h : P.Match Q a b b d e e) (A : P.Axes) :
    min d e ≤ min a b := by
  let s := min d e
  have co : ∀ x y z, P.M x y z → 0 ≤ (a-s)*x^2 + (b-s)*y^2 + (b-s)*z^2 := by
    intro x y z t
    obtain ⟨u,v,w,_,i,j⟩ := h t
    have i1 : 0 ≤ d-s := sub_nonneg.mpr (min_le_left _ _)
    have i2 : 0 ≤ e-s := sub_nonneg.mpr (min_le_right _ _)
    calc
      _ ≤ (d-s)*u^2 + (e-s)*v^2 + (e-s)*w^2 := by positivity
      _ = _ := by linear_combination s*i-j
  apply le_min
  · obtain ⟨x,y,z,m,i,j,k⟩ := A.1
    exact sub_nonneg.mp (ray_coeff i j k (fun n => co _ _ _ (m n)))
  · obtain ⟨x,y,z,m,i,j,k⟩ := A.2.1
    apply sub_nonneg.mp
    apply ray_coeff (b:=a-s) (c:=b-s) j i k
    intro n
    rw [add_comm ((b-s)*(y n)^2)]
    exact co _ _ _ (m n)

theorem Match.duo (h : P.Match Q a b b d e e) (g : Q.Match P d e e a b b)
    (A : P.Axes) (B : Q.Axes) : (a=d ∧ b=e) ∨ (a=e ∧ b=d) := by
  have l := le_antisymm (g.low B) (h.low A)
  have u := le_antisymm (g.negate.low B) (h.negate.low A)
  rcases le_total a b with ab|ba <;> rcases le_total d e with de|ed
  · rw [min_eq_left ab,min_eq_left de] at l
    rw [min_eq_right (neg_le_neg ab),min_eq_right (neg_le_neg de)] at u
    exact .inl ⟨l,neg_inj.mp u⟩
  · rw [min_eq_left ab,min_eq_right ed] at l
    rw [min_eq_right (neg_le_neg ab),min_eq_left (neg_le_neg ed)] at u
    exact .inr ⟨l,neg_inj.mp u⟩
  · rw [min_eq_right ba,min_eq_left de] at l
    rw [min_eq_left (neg_le_neg ba),min_eq_right (neg_le_neg de)] at u
    exact .inr ⟨neg_inj.mp u,l⟩
  · rw [min_eq_right ba,min_eq_right ed] at l
    rw [min_eq_left (neg_le_neg ba),min_eq_left (neg_le_neg ed)] at u
    exact .inl ⟨neg_inj.mp u,l⟩

def Mate (P Q : Grid) : Prop :=
  ∀ ⦃x y z⦄, P.M x y z → ∃ u v, Q.M x u v ∧ y^2+z^2=u^2+v^2

theorem Match.mate (h : P.Match Q a b b a b b) (ne : a ≠ b) :
    P.Mate Q := by
  intro x y z p
  obtain ⟨u,v,w,g,i,j⟩ := h p
  have t : (a-b)*(x^2-u^2)=0 := by linear_combination j-b*i
  have c := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne))
  have d' : y^2+z^2=v^2+w^2 := by linarith only [c,i]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp c with rfl|rfl
  · exact ⟨_,_,g,d'⟩
  · exact ⟨_,_,Q.neg g,by simpa only [neg_sq] using d'⟩

theorem Match.impossible (h : P.Match Q a b b b a a) (ne : a ≠ b)
    (flat : P.Flat) (D : Q.Bounded) : False := by
  apply flat.no_exchange D
  intro y z m
  obtain ⟨x,u,v,q,i,j⟩ := h m
  have k : (a-b)*(u^2+v^2)=0 := by linear_combination b*i-j
  have t := (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr ne)
  obtain ⟨rfl,rfl⟩ := zero_plane (s:=u) (t:=v) zero_lt_one zero_lt_one (by simpa using t)
  exact ⟨x,q,by linarith only [i]⟩

end Grid

end
end Powder

/- QAligned -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {A B : RM}

def Euclid (A : RM) (F : Frame) : Prop :=
  ∀ x, form A x = (F x 0)^2 + ((F x 1)^2+(F x 2)^2)

def points (F : Frame) := lattice (coords F)

structure ParallelPair (A B : RM) where
  F : Frame
  G : Frame
  first : Euclid A F
  second : Euclid B G
  axial : (points F).Axial
  forth : (points F).Mate (points G)
  back : (points G).Mate (points F)

theorem Grid.Mate.poles {P Q : Grid} (h : P.Mate Q)
    {x : ℝ} (m : P.M x 0 0) : Q.M x 0 0 := by
  obtain ⟨u,v,q,i⟩ := h m
  obtain ⟨rfl,rfl⟩ := zero_plane (s:=u) (t:=v) zero_lt_one zero_lt_one
    (by simpa using i.symm)
  exact q

/-- An inequivalent pair has a common splitting into one height and a plane.
Every point on either lattice has a mate with that height and squared radius. -/
theorem Problem.parallel (p : Problem A B) : Nonempty (ParallelPair A B) := by
  obtain ⟨T⟩ := p.pencil
  let M := readForm T.D A
  let N := readForm T.D B
  let R : Signal B A :=
    ⟨N,M,read_symm _ p.right.1,read_symm _ p.left.1,read_fit T.D⟩
  obtain ⟨S⟩ := R.split p.right p.left p.peaks.symm (fun q => p.apart (equiv_back q))
  have i := T.F.matching S p.peaks R.ok.symm
  have j := S.matching T.F p.peaks.symm R.ok
  rcases i.duo j (Grid.frame_axes T.F.F) (Grid.frame_axes S.F) with h|h
  · rw [← h.1,← h.2] at i j
    exact ⟨T.F.F,S.F,T.F.first,S.first,T.axial,i.mate T.nz,j.mate T.nz⟩
  · rw [← h.1,← h.2] at i
    exact (i.impossible T.nz T.flat (discrete_frame S.F)).elim

end
end Powder

/- BVec -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

abbrev XY := ℝ × ℝ

def radius2 (v : XY) : ℝ := v.1^2+v.2^2
def area2 (u v : XY) : ℝ := u.1*v.2-u.2*v.1
def inner2 (u v : XY) : ℝ := u.1*v.1+u.2*v.2
def blend (u v : XY) (x y : ℝ) : XY := x • u + y • v
def binary (h c x y : ℝ) := x^2-h*x*y+c*y^2

theorem blend_xy (u v : XY) (x y : ℝ) :
    blend u v x y = (x*u.1+y*v.1,x*u.2+y*v.2) := rfl

theorem blend_radius (u v : XY) (x y : ℝ) :
    radius2 (blend u v x y) =
      x^2 * radius2 u + 2*x*y*inner2 u v + y^2 * radius2 v := by
  rw [blend_xy]
  simp only [radius2,inner2]
  ring

theorem blend_int (u v : XY) (i j : ℤ) :
    blend u v (i:ℝ) (j:ℝ) = i • u + j • v := by
  simp only [blend,Int.cast_smul_eq_zsmul]

theorem blend_exists {u v : XY} (ne : area2 u v ≠ 0) (w : XY) :
    ∃ x y, blend u v x y = w := by
  refine ⟨area2 w v / area2 u v, area2 u w / area2 u v,?_⟩
  rw [blend_xy]
  apply Prod.ext
  · change _ * u.1 + _ * v.1 = w.1
    field_simp
    unfold area2
    ring
  · change _ * u.2 + _ * v.2 = w.2
    field_simp
    unfold area2
    ring

theorem area_zero (u : XY) : area2 u 0 = 0 := by simp [area2]

theorem radius2_pos {u : XY} (h : u ≠ 0) : 0 < radius2 u := by
  by_contra! bad
  unfold radius2 at bad
  exact h (Prod.ext (show u.1=0 by nlinarith [sq_nonneg u.2])
    (show u.2=0 by nlinarith [sq_nonneg u.1]))

namespace Grid

def foot (P : Grid) : AddSubgroup XY where
  carrier := {v | ∃ a, P.M a v.1 v.2}
  zero_mem' := ⟨0,P.zero⟩
  add_mem' := by
    rintro v w ⟨a,p⟩ ⟨b,q⟩
    exact ⟨_,P.add p q⟩
  neg_mem' := by
    rintro v ⟨a,p⟩
    exact ⟨_,P.neg p⟩

theorem min_period {P : Grid} (D : P.Bounded) (A : P.Axial) :
    ∃ r : ℝ, 0 < r ∧ P.M r 0 0 ∧ ∀ x, P.M x 0 0 → ∃ k : ℤ, (k:ℝ)*r=x := by
  obtain ⟨r,g,h⟩ := generator D
  obtain ⟨x,m,n⟩ := A
  obtain ⟨k,e⟩ := h x m
  have z : r≠0 := by
    rintro rfl
    exact n (by rw [← e,mul_zero])
  rcases lt_or_gt_of_ne z with i|i
  · refine ⟨-r,neg_pos.mpr i,?_,?_⟩
    · simpa only [neg_zero] using P.neg g
    · intro u v
      obtain ⟨l,q⟩ := h u v
      exact ⟨-l,by rw [Int.cast_neg,neg_mul_neg,q]⟩
  exact ⟨r,i,g,h⟩

theorem foot_finite {P : Grid} (D : P.Bounded) {r : ℝ} (hr : 0 < r) (t : P.M r 0 0)
    (b : ℝ) : {v | v ∈ P.foot ∧ radius2 v ≤ b}.Finite := by
  let R := max r (b+1)
  refine ((D R).image (fun m => m.2)).subset ?_
  rintro ⟨y,z⟩ ⟨⟨x,m⟩,a⟩
  change y^2+z^2 ≤ b at a
  let k := ⌊x/r⌋
  have i := (le_div_iff₀ hr).mp (Int.floor_le (x/r))
  have j := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (x/r))
  have mx : P.M (x-(k:ℝ)*r) y z := by
    simpa only [mul_zero,sub_zero] using P.sub m (P.scaled k t)
  refine ⟨(x-(k:ℝ)*r,y,z),⟨mx,?_,?_,?_⟩,rfl⟩
  · apply le_trans _ (le_max_left r (b+1))
    dsimp only [k]
    rw [abs_le]
    constructor <;> linarith
  · apply le_trans _ (le_max_right r (b+1))
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y+1),sq_nonneg (y-1),sq_nonneg z]
  · apply le_trans _ (le_max_right r (b+1))
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z+1),sq_nonneg (z-1),sq_nonneg y]

end Grid

end
end Powder

/- BMin -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions
open Filter Topology

namespace Grid
variable {P : Grid}

theorem Axes.away (A : P.Axes) : ∃ u ∈ P.foot, u ≠ 0 := by
  obtain ⟨x,y,z,h,_,hy,_⟩ := A.2.1
  obtain ⟨i,p⟩ := (hy.eventually (eventually_gt_atTop 0)).exists
  exact ⟨(y i,z i),⟨x i,h i⟩,fun e => p.ne' (congrArg Prod.fst e)⟩

theorem Axes.off (A : P.Axes) {u : XY} (ne : u ≠ 0) :
    ∃ v ∈ P.foot, area2 u v ≠ 0 := by
  by_contra! bad
  have iden : ∀ x y z, P.M x y z → u.1^2*z^2 - u.2^2*y^2=0 := by
    intro x y z m
    have e : u.1*z-u.2*y=0 := bad (y,z) ⟨x,m⟩
    linear_combination (u.1*z+u.2*y)*e
  have j : 0 ≤ -(u.2^2) := by
    obtain ⟨x,y,z,m,hx,hy,hz⟩ := A.2.1
    apply ray_coeff (b:=0) (c:=u.1^2) hy hx hz
    intro n
    linarith only [iden _ _ _ (m n)]
  have k : 0 ≤ -(u.1^2) := by
    obtain ⟨x,y,z,m,hx,hy,hz⟩ := A.2.2
    apply ray_coeff (b:=0) (c:=u.2^2) hz hx hy
    intro n
    linarith only [iden _ _ _ (m n)]
  exact ne (Prod.ext (show u.1=0 by nlinarith only [k]) (show u.2=0 by nlinarith only [j]))

theorem shortest (D : P.Bounded) {r : ℝ} (hr : 0 < r) (m : P.M r 0 0)
    (s : XY → Prop) (hit : ∃ v ∈ P.foot, s v) :
    ∃ u ∈ P.foot, s u ∧ ∀ w ∈ P.foot, s w → radius2 u ≤ radius2 w := by
  classical
  obtain ⟨v,p,q⟩ := hit
  have f : {w | (w ∈ P.foot ∧ radius2 w ≤ radius2 v) ∧ s w}.Finite :=
    (foot_finite D hr m (radius2 v)).subset (fun _ h => h.1)
  have h : v ∈ f.toFinset := f.mem_toFinset.mpr ⟨⟨p,le_rfl⟩,q⟩
  obtain ⟨u,g,t⟩ := Finset.exists_min_image _ radius2 ⟨v,h⟩
  obtain ⟨⟨a,b⟩,c⟩ := f.mem_toFinset.mp g
  refine ⟨u,a,c,fun w k l => ?_⟩
  rcases le_total (radius2 w) (radius2 v) with e|e
  · exact t _ (f.mem_toFinset.mpr ⟨⟨k,e⟩,l⟩)
  exact b.trans e

structure Reduced (P : Grid) where
  u : XY
  v : XY
  mu : u ∈ P.foot
  mv : v ∈ P.foot
  nz : u ≠ 0
  ind : area2 u v ≠ 0
  lower : ∀ w ∈ P.foot, w ≠ 0 → radius2 u ≤ radius2 w
  upper : ∀ w ∈ P.foot, area2 u w ≠ 0 → radius2 v ≤ radius2 w
  obtuse : inner2 u v ≤ 0

theorem reduced (D : P.Bounded) (A : P.Axes) {r : ℝ} (hr : 0 < r) (m : P.M r 0 0) :
    Nonempty (Reduced P) := by
  obtain ⟨u,p,i,w⟩ := shortest D hr m _ A.away
  obtain ⟨v,q,j,g⟩ := shortest D hr m _ (A.off i)
  by_cases h : inner2 u v ≤ 0
  · exact ⟨u,v,p,q,i,j,w,g,h⟩
  have e : area2 u (-v) = -area2 u v := by simp only [area2,Prod.fst_neg,Prod.snd_neg]; ring
  have f : inner2 u (-v) = -inner2 u v := by simp only [inner2,Prod.fst_neg,Prod.snd_neg]; ring
  refine ⟨u,-v,p,P.foot.neg_mem q,i,by rw [e];exact neg_ne_zero.mpr j,w,?_,?_⟩
  · simpa [radius2] using g
  · rw [f]
    exact neg_nonpos.mpr (le_of_not_ge h)

end Grid

end
end Powder

/- BBasis -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Grid
variable {P : Grid}

namespace Reduced

variable (B : Reduced P)

theorem positive : 0 < radius2 B.u := radius2_pos B.nz

theorem sorted : radius2 B.u ≤ radius2 B.v :=
  B.lower _ B.mv (fun e => B.ind (by rw [e,area_zero]))

theorem short : 0 ≤ radius2 B.u + 2*inner2 B.u B.v := by
  have i : area2 B.u (B.u+B.v) ≠ 0 := by
    have l : area2 B.u (B.u+B.v) = area2 B.u B.v := by
      simp only [area2,Prod.fst_add,Prod.snd_add]
      ring
    exact l ▸ B.ind
  have e := B.upper _ (P.foot.add_mem B.mu B.mv) i
  simp only [radius2,inner2,Prod.fst_add,Prod.snd_add] at e ⊢
  linarith only [e]

theorem near {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    radius2 (blend B.u B.v x y) < radius2 B.v := by
  have ix : x^2 ≤ 1/4 := by
    rcases abs_le.mp hx with ⟨l,r⟩
    nlinarith only [l,r]
  have iy : y^2 ≤ 1/4 := by
    rcases abs_le.mp hy with ⟨l,r⟩
    nlinarith only [l,r]
  have ip : 0 ≤ x*y+1/4 := by linarith only [ix,iy,sq_nonneg (x+y)]
  rw [blend_radius]
  linarith only [B.positive,B.sorted,B.short,
    mul_le_mul_of_nonneg_right ix B.positive.le,
    mul_le_mul_of_nonneg_right iy (B.positive.le.trans B.sorted),
    mul_nonpos_of_nonneg_of_nonpos ip B.obtuse]

theorem no_remainder {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (m : blend B.u B.v x y ∈ P.foot) : blend B.u B.v x y = 0 := by
  have a : area2 B.u (blend B.u B.v x y) = 0 :=
    by_contra fun ne => (B.near hx hy).not_ge (B.upper _ m ne)
  have d : area2 B.u (blend B.u B.v x y) = y * area2 B.u B.v := by
    rw [blend_xy]
    simp only [area2]
    ring
  have z := (mul_eq_zero.mp (d.symm.trans a)).resolve_right B.ind
  by_contra ne
  have s := B.lower _ m ne
  rw [blend_radius,z] at s
  have t : x^2 ≤ 1/4 := by
    rcases abs_le.mp hx with ⟨l,r⟩
    nlinarith only [l,r]
  linarith only [s,mul_le_mul_of_nonneg_right t B.positive.le,B.positive]

theorem coords_of {w : XY} (q : w ∈ P.foot) :
    ∃ i j : ℤ, blend B.u B.v (i:ℝ) (j:ℝ) = w := by
  obtain ⟨x,y,e⟩ := blend_exists B.ind w
  have b : blend B.u B.v (x-(round x:ℝ)) (y-(round y:ℝ)) =
      w - blend B.u B.v (round x:ℝ) (round y:ℝ) := by
    rw [← e]
    simp only [blend,sub_smul]
    abel
  have k : blend B.u B.v (round x:ℝ) (round y:ℝ) ∈ P.foot := by
    rw [blend_int]
    exact P.foot.add_mem (P.foot.zsmul_mem B.mu _) (P.foot.zsmul_mem B.mv _)
  have m := B.no_remainder (abs_sub_round x) (abs_sub_round y) (b.symm ▸ P.foot.sub_mem q k)
  exact ⟨round x,round y,(sub_eq_zero.mp (b.symm.trans m)).symm⟩

end Reduced
end Grid

end
end Powder

/- BMap -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

theorem unit_columns (D : W →ₗ[ℝ] W)
    (inward : ∀ x : V, ∃ y, D (realVec x) = realVec y)
    (onto : ∀ y : V, ∃ x, D (realVec x) = realVec y) :
    ∃ U : ZM, IsUnit U.det ∧ ∀ x, (re U) *ᵥ x = D x := by
  obtain ⟨U,e⟩ := columns D inward
  have z : ∀ j : Fin 3, ∃ x, D (realVec x) = Pi.single j 1 := by
    intro j
    have p : realVec (Pi.single j 1) = Pi.single j 1 := by
      ext i
      by_cases h : i=j <;> simp [realVec,h]
    rw [← p]
    exact onto _
  choose w h using z
  let T : ZM := Matrix.of (fun i j => w j i)
  have eq : (re U).toLin'.comp (re T).toLin' = LinearMap.id := by
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply,LinearMap.comp_apply,toLin'_apply,toLin'_apply,
        mulVec_single_one,e,LinearMap.id_apply]
    exact h j
  exact ⟨U,inverse_unit (T:=T) (fun x => DFunLike.congr_fun eq x),e⟩

theorem by_points {A : RM} {F : Frame} (h : Euclid A F) (L : W →ₗ[ℝ] W)
    (f : W → ℝ)
    (inward : ∀ x : V, (points F).M (L (realVec x) 0) (L (realVec x) 1) (L (realVec x) 2))
    (onto : ∀ y : V, ∃ x, L (realVec x) = F (realVec y))
    (value : ∀ x, (L x 0)^2+((L x 1)^2+(L x 2)^2) = f x) :
    EquivTo (form A) f := by
  let D := F.symm.toLinearMap.comp L
  have i : ∀ x : V, ∃ y, D (realVec x) = realVec y :=
    fun x => (Grid.member_frame F (L (realVec x))).mp (inward x)
  have o : ∀ y : V, ∃ x, D (realVec x) = realVec y := by
    intro y
    obtain ⟨x,e⟩ := onto y
    refine ⟨x,?_⟩
    change F.symm (L (realVec x)) = _
    rw [e,F.symm_apply_apply]
  obtain ⟨U,u,e⟩ := unit_columns D i o
  refine ⟨U,u,fun x => ?_⟩
  have t : F (D x) = L x := F.apply_symm_apply _
  change f x = form A (re U *ᵥ x)
  rw [e,h,t,value]

def lifted (u v : XY) (s t r : ℝ) : W →ₗ[ℝ] W where
  toFun x := ![s*x 0+t*x 1+r*x 2, x 0*u.1+x 1*v.1, x 0*u.2+x 1*v.2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' k x := by
    ext i
    fin_cases i <;> simp <;> ring

def shaped (a h c r s t : ℝ) (x : W) : ℝ :=
  a * binary h c (x 0) (x 1) + (s*x 0+t*x 1+r*x 2)^2

def Model (A : RM) (a h c r : ℝ) (u v : AddCircle r) : Prop :=
  ∀ s t : ℝ, (s : AddCircle r) = u → (t : AddCircle r) = v →
    EquivTo (form A) (shaped a h c r s t)

def tag {r : ℝ} (u v : AddCircle r) (i j : ℤ) : AddCircle r := i • u + j • v

theorem tag_real {r : ℝ} (s t : ℝ) (i j : ℤ) :
    (↑(s*i+t*j) : AddCircle r) = tag (s : AddCircle r) (t : AddCircle r) i j := by
  rw [mul_comm s,mul_comm t,← zsmul_eq_mul,← zsmul_eq_mul]
  rfl

theorem rep {r : ℝ} (u : AddCircle r) : ∃ x : ℝ, (x : AddCircle r) = u :=
  QuotientAddGroup.mk_surjective u

end
end Powder

/- BPeriod -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Grid
variable {P Q : Grid} {r s t : ℝ} {u v : XY}

structure Period (P : Grid) (r : ℝ) : Prop where
  pos : 0 < r
  pole : P.M r 0 0
  gen : ∀ x, P.M x 0 0 → ∃ k : ℤ, (k:ℝ)*r=x

theorem Period.transfer (D : P.Period r) (f : P.Mate Q) (g : Q.Mate P) : Q.Period r :=
  ⟨D.pos,f.poles D.pole,fun x h => D.gen x (g.poles h)⟩

theorem Period.adjust (D : P.Period r) {y z : ℝ} (p : P.M s y z)
    (h : (t : AddCircle r) = (s : AddCircle r)) : P.M t y z := by
  have i : (↑(t-s) : AddCircle r)=0 := sub_eq_zero.mpr h
  obtain ⟨k,e⟩ := (AddCircle.coe_eq_zero_iff r).mp i
  rw [zsmul_eq_mul] at e
  have m := P.add (P.scaled k D.pole) p
  simpa only [e,sub_add_cancel,mul_zero,zero_add] using m

theorem Period.difference (D : P.Period r) {y z : ℝ} (p : P.M s y z) (q : P.M t y z) :
    ∃ k : ℤ, t+r*k=s := by
  have m : P.M (s-t) 0 0 := by simpa only [sub_self] using P.sub p q
  obtain ⟨k,e⟩ := D.gen _ m
  exact ⟨k,by rw [mul_comm r,e,add_sub_cancel]⟩

theorem Period.same (D : P.Period r) {y z : ℝ} (p : P.M s y z) (q : P.M t y z) :
    (s : AddCircle r) = (t : AddCircle r) := by
  obtain ⟨k,e⟩ := D.difference p q
  apply sub_eq_zero.mp
  change (↑(s-t) : AddCircle r) = 0
  exact (AddCircle.coe_eq_zero_iff r).mpr ⟨k,by rw [zsmul_eq_mul]; linarith only [e]⟩

theorem lifted_mem (p : P.M s u.1 u.2) (q : P.M t v.1 v.2) (i j : ℤ) :
    P.M (s*i+t*j) (blend u v i j).1 (blend u v i j).2 := by
  rw [mul_comm s,mul_comm t]
  exact P.add (P.scaled i p) (P.scaled j q)

theorem Period.to_grid (D : P.Period r) (p : P.M s u.1 u.2) (q : P.M t v.1 v.2) (x : V) :
    P.M (lifted u v s t r (realVec x) 0)
      (lifted u v s t r (realVec x) 1) (lifted u v s t r (realVec x) 2) := by
  have k := P.add (lifted_mem (u:=u) (v:=v) p q (x 0) (x 1)) (P.scaled (x 2) D.pole)
  rw [mul_comm _ r,mul_zero,add_zero,add_zero] at k
  exact k

namespace Reduced
variable (B : Reduced P)

def h : ℝ := -(2*inner2 B.u B.v)/radius2 B.u
def c : ℝ := radius2 B.v/radius2 B.u

theorem h0 : 0 ≤ B.h := div_nonneg (neg_nonneg.mpr
  (mul_nonpos_of_nonneg_of_nonpos (by norm_num) B.obtuse)) B.positive.le

theorem h1 : B.h ≤ 1 :=
  (div_le_iff₀ B.positive).mpr (by linarith only [B.short])

theorem c1 : 1 ≤ B.c :=
  (le_div_iff₀ B.positive).mpr (by simpa using B.sorted)

theorem length (x y : ℝ) :
    radius2 (blend B.u B.v x y) = radius2 B.u * binary B.h B.c x y := by
  rw [blend_radius]
  unfold binary h c
  have k := B.positive.ne'
  field_simp
  ring

end Reduced
end Grid

end
end Powder

/- BModel -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Grid
variable {P Q : Grid} {r s t : ℝ} {A : RM} {F : Frame}

theorem Reduced.lifts (B : Reduced P) : ∃ s t, P.M s B.u.1 B.u.2 ∧ P.M t B.v.1 B.v.2 := by
  obtain ⟨x,p⟩ := B.mu
  obtain ⟨y,q⟩ := B.mv
  exact ⟨x,y,p,q⟩

theorem Reduced.out (B : Reduced P) (D : P.Period r)
    (p : P.M s B.u.1 B.u.2) (q : P.M t B.v.1 B.v.2)
    {x y z : ℝ} (m : P.M x y z) :
    ∃ i j k : ℤ, s*i+t*j+r*k=x ∧ blend B.u B.v i j = (y,z) := by
  obtain ⟨i,j,e⟩ := B.coords_of (w:=(y,z)) ⟨x,m⟩
  have l := lifted_mem (u:=B.u) (v:=B.v) p q i j
  rw [e] at l
  obtain ⟨k,d⟩ := D.difference m l
  exact ⟨i,j,k,d,e⟩

theorem Reduced.model (B : Reduced (points F)) (h : Euclid A F) (D : (points F).Period r)
    (p : (points F).M s B.u.1 B.u.2) (q : (points F).M t B.v.1 B.v.2) :
    Model A (radius2 B.u) B.h B.c r s t := by
  intro l m el em
  have g := D.adjust p el
  have k := D.adjust q em
  apply by_points h (lifted B.u B.v l m r) _
    (D.to_grid (u:=B.u) (v:=B.v) g k)
  · intro y
    have h' : (points F).M (F (realVec y) 0) (F (realVec y) 1) (F (realVec y) 2) :=
      ⟨y,rfl,rfl,rfl⟩
    obtain ⟨i,j,k',e,a⟩ := B.out D g k h'
    refine ⟨![i,j,k'],?_⟩
    funext b
    have i3 : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases i3 with rfl|rfl|rfl
    · exact e
    · exact congrArg Prod.fst a
    · exact congrArg Prod.snd a
  · intro x
    change (l*x 0+m*x 1+r*x 2)^2 + radius2 (blend B.u B.v (x 0) (x 1)) =
      radius2 B.u*binary B.h B.c (x 0) (x 1) + (l*x 0+m*x 1+r*x 2)^2
    rw [B.length,add_comm]

theorem Mate.scale (h : P.Mate Q) (B : Reduced P) (C : Reduced Q) :
    radius2 C.u ≤ radius2 B.u := by
  obtain ⟨s,_,p,_⟩ := B.lifts
  obtain ⟨v,w,q,e⟩ := h p
  have ex : radius2 B.u = radius2 (v,w) := e
  have ne : (v,w) ≠ (0:XY) := by
    intro z
    have k := B.positive
    rw [ex,z] at k
    simp [radius2] at k
  exact (C.lower (v,w) ⟨s,q⟩ ne).trans_eq ex.symm

end Grid

end
end Powder

/- BReduction -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

def Shell {r : ℝ} (h c : ℝ) (u v : AddCircle r) (w : ℝ) (b : AddCircle r) : Prop :=
  ∃ i j : ℤ, binary h c i j = w ∧ tag u v i j = b

def Has (h c w : ℝ) : Prop := ∃ i j : ℤ, binary h c i j = w

structure Bounds (h c : ℝ) : Prop where
  lo : 0 ≤ h
  hi : h ≤ 1
  cf : 1 ≤ c

def SameShape (h c d e : ℝ) : Prop := ∀ w, Has h c w ↔ Has d e w

theorem forget_label {r h c d e : ℝ} {u v U V : AddCircle r}
    (f : Shell h c u v = Shell d e U V) : SameShape h c d e := by
  intro w
  constructor
  · rintro ⟨i,j,t⟩
    have q : Shell d e U V w (tag u v i j) := f ▸ (show Shell h c u v w _ from ⟨i,j,t,rfl⟩)
    obtain ⟨a,b,k,_⟩ := q
    exact ⟨a,b,k⟩
  · rintro ⟨i,j,t⟩
    have q : Shell h c u v w (tag U V i j) := by rw [f]; exact ⟨i,j,t,rfl⟩
    obtain ⟨a,b,k,_⟩ := q
    exact ⟨a,b,k⟩

theorem Grid.Mate.transfer {P Q : Grid} {r s t l m : ℝ} (h : P.Mate Q)
    (B : Reduced P) (C : Reduced Q) (D : Q.Period r)
    (p : P.M s B.u.1 B.u.2) (q : P.M t B.v.1 B.v.2)
    (f : Q.M l C.u.1 C.u.2) (g : Q.M m C.v.1 C.v.2)
    (ca : radius2 B.u = radius2 C.u) (w : ℝ) (b : AddCircle r) :
    Shell B.h B.c s t w b → Shell C.h C.c l m w b := by
  rintro ⟨i,j,rfl,rfl⟩
  have bi := lifted_mem (u:=B.u) (v:=B.v) p q i j
  obtain ⟨x,y,n,eq⟩ := h bi
  obtain ⟨a,z,_,_,ax⟩ := C.out D f g n
  refine ⟨a,z,?_,?_⟩
  · have qr : radius2 (blend B.u B.v i j) = radius2 (blend C.u C.v a z) := by
      rw [ax]
      exact eq
    rw [B.length,C.length,ca] at qr
    exact (mul_left_cancel₀ C.positive.ne' qr).symm
  · have k := lifted_mem (u:=C.u) (v:=C.v) f g a z
    rw [ax] at k
    rw [← tag_real,← tag_real]
    exact D.same k n

structure Planar (A B : RM) where
  r : ℝ
  a : ℝ
  h : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  u : AddCircle r
  v : AddCircle r
  p : AddCircle r
  q : AddCircle r
  hr : 0 < r
  ha : 0 < a
  first : Bounds h c
  second : Bounds d e
  left : Model A a h c r u v
  right : Model B a d e r p q
  eq : Shell h c u v = Shell d e p q

theorem Problem.planar {A B : RM} (p : Problem A B) : Nonempty (Planar A B) := by
  obtain ⟨T⟩ := p.parallel
  obtain ⟨r,hr,m,j⟩ := Grid.min_period (discrete_frame T.F) T.axial
  have L : (points T.F).Period r := ⟨hr,m,j⟩
  have R := L.transfer T.forth T.back
  obtain ⟨U⟩ := Grid.reduced (discrete_frame T.F) (Grid.frame_axes T.F) hr m
  obtain ⟨V⟩ := Grid.reduced (discrete_frame T.G) (Grid.frame_axes T.G) hr R.pole
  obtain ⟨s,t,f,g⟩ := U.lifts
  obtain ⟨l,k,b,c⟩ := V.lifts
  have eq := le_antisymm (T.back.scale V U) (T.forth.scale U V)
  refine ⟨r,radius2 U.u,U.h,U.c,V.h,V.c,s,t,l,k,hr,U.positive,
    ⟨U.h0,U.h1,U.c1⟩,⟨V.h0,V.h1,V.c1⟩,U.model T.first L f g,?_,?_⟩
  · rw [eq]
    exact V.model T.second R b c
  · funext w a
    exact propext ⟨T.forth.transfer U V R f g b c eq w a,
      T.back.transfer V U L b c f g eq.symm w a⟩

end
end Powder

/- BLow -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {h c d e w : ℝ}

def AxisVal (w : ℝ) : Prop := ∃ i : ℤ, (i:ℝ)^2=w

theorem binary_neg (h c x y : ℝ) : binary h c (-x) (-y) = binary h c x y := by
  unfold binary
  ring

theorem Bounds.large (B : Bounds h c) (x : ℝ) {y : ℝ} (k : 4 ≤ y^2) :
    4*c-h^2 ≤ binary h c x y := by
  have h2 : h^2 ≤ 1 := by nlinarith only [B.lo,B.hi]
  have q : 0 ≤ 4*c-h^2 := by linarith only [h2,B.cf]
  unfold binary
  linarith only [sq_nonneg (2*x-h*y),mul_le_mul_of_nonneg_left k q]

theorem int_large {j : ℤ} (h : j ≠ 0) (k : j ≠ 1) (l : j ≠ -1) :
    4 ≤ (j:ℝ)^2 := by
  have q : j ≤ -2 ∨ 2 ≤ j := by omega
  have i : (4:ℤ) ≤ j^2 := by rcases q with u|u <;> nlinarith
  exact_mod_cast i

theorem Bounds.unit_choices (B : Bounds h c) (i : ℤ) :
    i=0 ∨ i=1 ∨ i= -1 ∨ c+4-2*h ≤ binary h c i 1 := by
  by_cases a : i=0
  · exact .inl a
  by_cases b : i=1
  · exact .inr (.inl b)
  by_cases f : i= -1
  · exact .inr (.inr (.inl f))
  right; right; right
  have p := int_large a b f
  have q : (i:ℝ) ≤ 2 ∨ 2 ≤ (i:ℝ) := le_total _ _
  unfold binary
  rcases q with l|l
  · linarith only [p,mul_nonneg (sub_nonneg.mpr l) B.lo]
  · have t : 0 ≤ (i:ℝ)+2-h := by linarith only [l,B.hi]
    linarith only [mul_nonneg (sub_nonneg.mpr l) t]

theorem Has.orient (H : Has h c w) :
    ∃ i j : ℤ, 0 ≤ j ∧ binary h c i j = w := by
  obtain ⟨i,j,g⟩ := H
  rcases le_total 0 j with p|p
  · exact ⟨i,j,p,g⟩
  · exact ⟨-i,-j,neg_nonneg.mpr p, by rw [Int.cast_neg,Int.cast_neg,binary_neg,g]⟩

theorem Bounds.options (B : Bounds h c) (H : Has h c w) :
    AxisVal w ∨ w=c ∨ w=c+1-h ∨ w=c+1+h ∨ c+4-2*h ≤ w ∨ 4*c-h^2 ≤ w := by
  obtain ⟨i,j,p,rfl⟩ := H.orient
  by_cases a : j=0
  · subst j
    exact .inl ⟨i,by simp [binary]⟩
  right
  by_cases b : j=1
  · subst j
    rw [Int.cast_one]
    rcases B.unit_choices i with rfl|rfl|rfl|l
    · left; simp [binary]
    · right;left; simp only [binary,Int.cast_one];ring
    · right;right;left; simp only [binary,Int.cast_neg,Int.cast_one];ring
    · exact .inr (.inr (.inr (.inl l)))
  exact .inr (.inr (.inr (.inr (B.large _ (int_large a b (by omega))))))

theorem Bounds.low (B : Bounds h c) (H : Has h c w) : AxisVal w ∨ c ≤ w := by
  rcases B.options H with q|q|q|q|q|q
  · exact .inl q
  all_goals right
  all_goals nlinarith only [B.cf,B.lo,B.hi,q]

theorem Bounds.near (B : Bounds h c) (H : Has h c w) (l : c < w) (u : w ≤ c+2) :
    AxisVal w ∨ w=c+1-h ∨ w=c+1+h := by
  have a : h^2 ≤ 1 := by nlinarith only [B.lo,B.hi]
  rcases B.options H with q|q|q|q|q|q
  · exact .inl q
  · exact (l.ne' q).elim
  · exact .inr (.inl q)
  · exact .inr (.inr q)
  · right;right;linarith only [q,u,B.hi]
  · right;right;nlinarith only [q,u,B.cf,B.lo,B.hi,a]

end
end Powder

/- BSquare -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {h c d e w : ℝ}

theorem AxisVal.gap (p : AxisVal c) (q : AxisVal w) (lo : 1 ≤ c) (gt : c < w) :
    c+3 ≤ w ∧ (c=1 ∨ (4 ≤ c ∧ c+5 ≤ w)) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  have i : (1:ℤ) ≤ a^2 := by exact_mod_cast lo
  have j : a^2 < b^2 := by exact_mod_cast gt
  have k : |a| < |b| := sq_lt_sq.mp j
  have az : a ≠ 0 := by intro l; rw [l] at i; norm_num at i
  have m : 1 ≤ |a| := by have u := abs_pos.mpr az; omega
  have t : |a|+1 ≤ |b| := by omega
  have u : (|a|+1)^2 ≤ |b|^2 := by nlinarith only [t,m]
  rw [sq_abs] at u
  have v : a^2 + 2*|a| + 1 ≤ b^2 := by linarith only [u,sq_abs a]
  have f : a^2+3 ≤ b^2 := by omega
  refine ⟨by exact_mod_cast f,?_⟩
  rcases eq_or_lt_of_le m with g|g
  · have : a^2 = 1 := by rw [← sq_abs,g.symm];norm_num
    exact .inl (by exact_mod_cast this)
  · have l : 2 ≤ |a| := by omega
    have p' : 4 ≤ a^2 := by nlinarith only [l,sq_abs a]
    have q' : a^2+5 ≤ b^2 := by omega
    exact .inr ⟨by exact_mod_cast p',by exact_mod_cast q'⟩

theorem AxisVal.avoid (p : AxisVal c) (lo : 1 ≤ c) (gt : c < w) (lt : w < c+3) :
    ¬AxisVal w := fun q => lt.not_ge (p.gap q lo gt).1

theorem AxisVal.separated (p : AxisVal c) (lo : 1 ≤ c) (ne : c ≠ 1) : 4 ≤ c := by
  have h : AxisVal 1 := ⟨1,by norm_num⟩
  have q := (h.gap p le_rfl (lt_of_le_of_ne lo (Ne.symm ne))).1
  linarith only [q]

theorem Has.base (h c : ℝ) : Has h c c := ⟨0,1,by simp [binary]⟩

theorem Has.up (h c : ℝ) : Has h c (c+1+h) :=
  ⟨-1,1,by simp only [binary,Int.cast_one,Int.cast_neg];ring⟩

theorem Has.down (h c : ℝ) : Has h c (c+1-h) :=
  ⟨1,1,by simp only [binary,Int.cast_one];ring⟩

theorem SameShape.symm (s : SameShape h c d e) : SameShape d e h c :=
  fun w => (s w).symm

theorem SameShape.hidden (s : SameShape h c d c)
    (B : Bounds h c) (D : Bounds d c) (n : h ≠ d) : AxisVal (c+1+h) := by
  have i := (s _).mp (Has.up h c)
  rcases D.near i (by linarith only [B.lo]) (by linarith only [B.hi]) with g|g|g
  · exact g
  · exact (n (by linarith only [g,B.lo,D.lo])).elim
  · exact (n (by linarith only [g])).elim

theorem SameShape.equalC (s : SameShape h c d c)
    (B : Bounds h c) (D : Bounds d c) : h=d := by
  by_contra n
  have p := s.hidden B D n
  have q := s.symm.hidden D B (Ne.symm n)
  rcases lt_or_gt_of_ne n with l|l
  · exact p.avoid (by linarith only [B.cf,B.lo]) (by linarith only [l])
      (by linarith only [B.lo,D.hi]) q
  · exact q.avoid (by linarith only [D.cf,D.lo]) (by linarith only [l])
      (by linarith only [D.lo,B.hi]) p

theorem SameShape.pivot (s : SameShape h c d e) (B : Bounds h c) (D : Bounds d e)
    (l : c < e) : AxisVal c ∧
    ((h=1 ∧ e=c+2) ∨ (h<1 ∧ e=c+1-h)) := by
  have p := (D.low ((s _).mp (Has.base h c))).resolve_right l.not_ge
  refine ⟨p,?_⟩
  have k := (s _).mpr (Has.base d e)
  rcases eq_or_lt_of_le B.hi with i|i
  · have t := (D.low ((s _).mp (Has.up h c))).resolve_left
      (p.avoid B.cf (by linarith only [i]) (by linarith only [i]))
    have r : e ≤ c+2 := by linarith only [t,i]
    rcases B.near k l r with f|f|f
    · exact (p.avoid B.cf l (by linarith only [r]) f).elim
    · linarith only [l,i,f]
    · exact .inl ⟨i,by linarith only [i,f]⟩
  · have t := (D.low ((s _).mp (Has.down h c))).resolve_left
      (p.avoid B.cf (by linarith only [i]) (by linarith only [B.lo]))
    have r : e ≤ c+2 := by linarith only [t,B.lo]
    rcases B.near k l r with f|f|f
    · exact (p.avoid B.cf l (by linarith only [r]) f).elim
    · exact .inr ⟨i,f⟩
    · exact .inr ⟨i,by linarith only [f,t,B.lo]⟩

end
end Powder

/- BShort -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {h c d e w : ℝ}

theorem Bounds.square_box (B : Bounds h c) {x y : ℝ} (k : binary h c x y < 6) :
    x^2 < 9 ∧ y^2 < 9 := by
  have l : h^2 ≤ 1 := by nlinarith only [B.lo,B.hi]
  unfold binary at k
  have u := mul_le_mul_of_nonneg_right l (sq_nonneg y)
  have v := mul_le_mul_of_nonneg_right B.cf (sq_nonneg y)
  have t : 3*y^2 < 24 := by linarith only [k,u,v,sq_nonneg (2*x-h*y)]
  have s : 3*x^2 < 24 := by linarith only [k,v,sq_nonneg (2*y-h*x),
    mul_le_mul_of_nonneg_right l (sq_nonneg x)]
  constructor <;> linarith only [t,s]

theorem Bounds.small (B : Bounds h c) (z : Has h c w) (l : w < 6) :
    ∃ i j : ℤ, -2 ≤ i ∧ i ≤ 2 ∧ 0 ≤ j ∧ j ≤ 2 ∧ binary h c i j = w := by
  obtain ⟨i,j,p,k⟩ := z.orient
  obtain ⟨x,y⟩ := B.square_box (k ▸ l : binary h c i j < 6)
  have x' : (i:ℤ)^2 < 9 := by exact_mod_cast x
  have y' : (j:ℤ)^2 < 9 := by exact_mod_cast y
  have a : -3 < i := by nlinarith
  have b : i < 3 := by nlinarith
  have c' : j < 3 := by nlinarith
  exact ⟨i,j,by omega,by omega,p,by omega,k⟩

theorem five_absent : ¬Has 1 2 5 := by
  intro h
  have b : Bounds 1 2 := ⟨by norm_num,le_rfl,by norm_num⟩
  obtain ⟨i,j,u,v,x,y,k⟩ := b.small h (by norm_num)
  interval_cases i <;> interval_cases j <;> norm_num [binary] at k

theorem half_absent : ¬Has (1/2) 1 (11/2) := by
  intro h
  have b : Bounds (1/2) 1 := ⟨by norm_num,by norm_num,le_rfl⟩
  obtain ⟨i,j,u,v,x,y,k⟩ := b.small h (by norm_num)
  interval_cases i <;> interval_cases j <;> norm_num [binary] at k

theorem hexagonal_gap (l : 4 < w) (u : w ≤ 5) (h : Has 1 1 w) : False := by
  have b : Bounds 1 1 := ⟨by norm_num,le_rfl,le_rfl⟩
  obtain ⟨i,j,a,c,f,g,k⟩ := b.small h (by linarith)
  interval_cases i <;> interval_cases j <;> norm_num [binary] at k <;>
    linarith only [k,l,u]

theorem axis_wide (s : AxisVal c) (b : 4 ≤ c) (l : c < w) (q : w < c+5) :
    ¬AxisVal w := by
  intro a
  rcases (s.gap a (by linarith) l).2 with k|k
  · linarith
  exact q.not_ge k.2

theorem no_sixth (s : AxisVal c) (b : 4 ≤ c) (l : c+2 < w) (q : w ≤ c+4)
    (e : Has 1 c w) : False := by
  obtain ⟨i,j,p,rfl⟩ := e.orient
  by_cases a : j=0
  · rw [a,Int.cast_zero] at l q
    simp [binary] at l q
    exact axis_wide s b (by linarith) (by linarith) (show AxisVal ((i:ℝ)^2) from ⟨i,rfl⟩)
  by_cases k : j=1
  · subst j
    rw [Int.cast_one] at l q
    unfold binary at l q
    have low : (-2:ℝ) < i := by nlinarith only [q]
    have high : (i:ℝ) < 3 := by nlinarith only [q]
    have x : (-2:ℤ) < i := by exact_mod_cast low
    have y : i < 3 := by exact_mod_cast high
    interval_cases i <;> norm_num at l <;> linarith only [l]
  have r : Bounds 1 c := ⟨by norm_num,le_rfl,by linarith⟩
  linarith only [r.large i (int_large a k (by omega)),b,q]

end
end Powder

/- BClassify -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {h c d e w : ℝ}

theorem SameShape.triangular (s : SameShape 1 c d e) (sq : AxisVal c)
    (B : Bounds 1 c) (D : Bounds d e) (k : e=c+2) : c=1 ∧ d=0 ∧ e=3 := by
  have f := (s _).mpr (Has.up d e)
  have g : c = 1 := by
    by_contra n
    exact no_sixth sq (sq.separated B.cf n) (by linarith only [k,D.lo])
      (by linarith only [D.hi,k]) f
  subst c
  refine ⟨rfl,?_,by linarith only [k]⟩
  by_contra n
  exact hexagonal_gap (by linarith only [k,lt_of_le_of_ne D.lo (Ne.symm n)])
    (by linarith only [D.hi,k]) f

theorem Bounds.middle_gap (B : Bounds h c) (small : h < 1) (axis : AxisVal c)
    (l : c+1-h < w) (q : w ≤ c+3-h) (value : Has h c w) :
    w=c+1+h ∨ (c=1 ∧ h=0 ∧ w=4) := by
  rcases B.options value with a|a|a|a|a|a
  · have g := axis.gap a B.cf (by linarith only [l,small])
    rcases g.2 with u|u
    · right
      exact ⟨u,by linarith only [g.1,q,B.lo],by linarith only [g.1,q,u,B.lo]⟩
    · linarith only [u.2,q,B.lo]
  · linarith only [a,l,small]
  · linarith only [a,l]
  · exact .inl a
  · linarith only [a,q,small]
  · have ht : 0 ≤ h*(1-h) := mul_nonneg B.lo (sub_nonneg.mpr B.hi)
    have z : h=0 := by
      by_contra n
      linarith only [a,q,B.cf,mul_pos (lt_of_le_of_ne B.lo (Ne.symm n)) (sub_pos.mpr small)]
    right
    exact ⟨by linarith only [a,q,ht,B.cf],z,by rw [z] at a q;linarith only [a,q,B.cf]⟩

theorem SameShape.half (s : SameShape (1/2) c 0 (c+1-1/2)) (sq : AxisVal c)
    (lo : 1 ≤ c) : False := by
  by_cases h : c=1
  · subst c
    apply half_absent
    apply (s _).mpr
    exact ⟨2,1,by norm_num [binary]⟩
  have u := sq.separated lo h
  have m := (s (c+3)).mp ⟨2,1,by simp only [binary,Int.cast_ofNat,Int.cast_one];ring⟩
  have b : Bounds 0 (c+1-1/2) := ⟨le_rfl,by norm_num,by linarith only [u]⟩
  rcases b.options m with j|j|j|j|j|j
  · exact axis_wide sq u (by linarith) (by linarith) j
  all_goals linarith only [u,j]

theorem SameShape.exclusive (s : SameShape h c d e) (sq : AxisVal c)
    (B : Bounds h c) (D : Bounds d e) (i : h < 1) (k : e=c+1-h) : False := by
  have z : ¬(c=1 ∧ h=0 ∧ d=1) := by
    rintro ⟨rfl,rfl,rfl⟩
    have u : e=2 := by linarith only [k]
    rw [u] at s
    apply five_absent
    exact (s 5).mp ⟨1,2,by norm_num [binary]⟩
  have first := B.middle_gap i sq (w:=e+1+d) (by linarith only [D.lo,k])
    (by linarith only [D.hi,k]) ((s _).mpr (Has.up _ _))
  have eq : e+1+d=c+1+h := first.resolve_right (by
    rintro ⟨a,b,f⟩
    exact z ⟨a,b,by linarith only [a,b,f,k]⟩)
  have lt : d<1 := by linarith only [eq,i,k]
  have second := B.middle_gap i sq (w:=e+1-d) (by linarith only [lt,k])
    (by linarith only [D.lo,k]) ((s _).mpr (Has.down _ _))
  have eq' : e+1-d=c+1+h := second.resolve_right (by
    rintro ⟨a,b,f⟩
    linarith only [a,b,k,f,D.lo])
  have m : d=0 := by linarith only [eq,eq']
  have n : h=1/2 := by linarith only [eq,eq',k]
  subst d h e
  exact s.half sq B.cf

theorem SameShape.strict (s : SameShape h c d e) (B : Bounds h c) (D : Bounds d e)
    (k : c<e) : h=1 ∧ c=1 ∧ d=0 ∧ e=3 := by
  obtain ⟨q,t⟩ := s.pivot B D k
  rcases t with ⟨rfl,l⟩|⟨u,v⟩
  · exact ⟨rfl,s.triangular q B D l⟩
  · exact (s.exclusive q B D u v).elim

/-- A short-interval proof of the Delone–Watson alternatives. -/
theorem SameShape.classify (s : SameShape h c d e) (B : Bounds h c) (D : Bounds d e) :
    (h=d ∧ c=e) ∨ (h=1 ∧ c=1 ∧ d=0 ∧ e=3) ∨ (d=1 ∧ e=1 ∧ h=0 ∧ c=3) := by
  rcases lt_trichotomy c e with k|k|k
  · exact .inr (.inl (s.strict B D k))
  · subst e; exact .inl ⟨s.equalC B D,rfl⟩
  · exact .inr (.inr (s.symm.strict D B k))

end
end Powder

/- LSign -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {r : ℝ} {u v w x y : AddCircle r}

def PM {r : ℝ} (u v : AddCircle r) : Prop := u=v ∨ u= -v

theorem PM.refl (u : AddCircle r) : PM u u := .inl rfl

theorem PM.symm (h : PM u v) : PM v u := by
  rcases h with e|e
  · exact .inl e.symm
  · exact .inr (by rw [e,neg_neg])

theorem PM.trans (h : PM u v) (g : PM v w) : PM u w := by
  rcases h with a|a <;> rcases g with b|b
  · exact .inl (a.trans b)
  · exact .inr (a.trans b)
  · exact .inr (by rw [a,b])
  · exact .inl (by rw [a,b,neg_neg])

theorem PM.flip (h : PM u v) : PM u (-v) := h.trans (.inr (neg_neg v).symm)

theorem PM.zero (h : PM u 0) : u=0 := by simpa [PM] using h

theorem PM.neg (h : PM u v) : PM (-u) v := h.symm.flip.symm

theorem PM.minus (h : PM u (w-v)) : PM u (v-w) :=
  h.trans (.inr (neg_sub _ _).symm)

theorem PM.angle (h : PM (u+v) (u-v)) : u= -u ∨ v= -v := by
  rcases h with e|e
  · right
    exact add_left_cancel (show u+v=u+ -v by rw [← sub_eq_add_neg,e])
  · left
    apply add_right_cancel (show u+v = -u+v from ?_)
    rw [e,neg_sub]
    abel

def AxisLabel {r : ℝ} (u : AddCircle r) (w : ℝ) (x : AddCircle r) : Prop :=
  ∃ i : ℤ, (i:ℝ)^2=w ∧ i • u = x

theorem AxisLabel.unique {a : ℝ} (p : AxisLabel u a x) (q : AxisLabel u a y) : PM x y := by
  obtain ⟨i,e,rfl⟩ := p
  obtain ⟨j,k,rfl⟩ := q
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans k.symm) with t|t
  · have v : i=j := by exact_mod_cast t
    exact .inl (by rw [v])
  · have v : i= -j := by exact_mod_cast t
    exact .inr (by rw [v,neg_smul])

theorem AxisLabel.unit (p : AxisLabel u 1 x) : PM x u :=
  p.unique ⟨1,by norm_num,one_zsmul _⟩

theorem AxisLabel.hide {a : ℝ} (p : AxisLabel u a x) : AxisVal a := by
  obtain ⟨i,k,_⟩ := p
  exact ⟨i,k⟩

theorem AxisLabel.unmask {a : ℝ}
    (p : AxisLabel u a x ∨ PM x y) (q : AxisLabel u a y ∨ PM y x) : PM x y := by
  rcases p with h|h
  · exact q.elim (fun g => h.unique g) PM.symm
  exact h

theorem AxisLabel.neg {w' : ℝ} (p : AxisLabel u w' x) : AxisLabel (-u) w' x := by
  obtain ⟨i,g,e⟩ := p
  exact ⟨-i,by rw [Int.cast_neg,neg_sq,g],by rw [neg_smul,smul_neg,neg_neg,e]⟩

end
end Powder

/- LShell -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Shell

variable {r h c w : ℝ} {u v x : AddCircle r}

theorem first (h c : ℝ) (u v : AddCircle r) : Shell h c u v 1 u :=
  ⟨1,0,by simp [binary],by simp [tag]⟩

theorem second (h c : ℝ) (u v : AddCircle r) : Shell h c u v c v :=
  ⟨0,1,by simp [binary],by simp [tag]⟩

theorem plus (h c : ℝ) (u v : AddCircle r) : Shell h c u v (c+1-h) (u+v) :=
  ⟨1,1,by simp only [binary,Int.cast_one];ring,by simp [tag]⟩

theorem diagonal (c : ℝ) (u v : AddCircle r) : Shell 1 c u v c (u+v) :=
  by simpa only [add_sub_cancel_right] using plus 1 c u v

theorem minus (c : ℝ) (u v : AddCircle r) : Shell 1 c u v (c+2) (u-v) :=
  ⟨1,-1,by simp only [binary,Int.cast_one,Int.cast_neg];ring,by simp [tag,sub_eq_add_neg]⟩

theorem direction (m : Shell h c u v w x) :
    AxisLabel u w x ∨ ∃ i j : ℤ, 1 ≤ j ∧ binary h c i j = w ∧ PM x (tag u v i j) := by
  obtain ⟨i,j,p,q⟩ := m
  rcases lt_trichotomy j 0 with k|k|k
  · refine .inr ⟨-i,-j,by omega,by rw [Int.cast_neg,Int.cast_neg,binary_neg,p],.inr ?_⟩
    simp only [← q,tag,neg_smul,neg_add,neg_neg]
  · subst j
    exact .inl ⟨i,by simpa [binary] using p,by simpa [tag] using q⟩
  · exact .inr ⟨i,j,by omega,p,.inl q.symm⟩

theorem unit_row (m : Shell h c u v w x) (B : Bounds h c) (lt : w < 4*c-h^2) :
    AxisLabel u w x ∨ ∃ i : ℤ, binary h c i 1=w ∧ PM x (i • u+v) := by
  rcases m.direction with k|⟨i,j,l,q,t⟩
  · exact .inl k
  have one : j=1 := by
    by_contra n
    have g := B.large i (int_large (j:=j) (by omega) n (by omega))
    exact lt.not_ge (q ▸ g)
  subst j
  exact .inr ⟨i,by simpa using q,by simpa [tag] using t⟩

theorem only_one (m : Shell h c u v 1 x) (B : Bounds h c) (k : 1<c) : PM x u := by
  rcases m.unit_row B (by nlinarith only [k,B.lo,B.hi]) with a|⟨i,g,_⟩
  · exact a.unit
  rcases B.unit_choices i with rfl|rfl|rfl|l
  · simp [binary] at g; linarith only [g,k]
  · norm_num [binary] at g; linarith only [g,k,B.hi]
  · norm_num [binary] at g; linarith only [g,k,B.lo]
  · linarith only [l,g,k,B.hi]

theorem at_c (m : Shell h c u v c x) (B : Bounds h c) :
    AxisLabel u c x ∨ PM x v ∨ (h=1 ∧ PM x (u+v)) := by
  rcases m.unit_row B (by nlinarith only [B.cf,B.lo,B.hi]) with a|⟨i,g,k⟩
  · exact .inl a
  rcases B.unit_choices i with rfl|rfl|rfl|l
  · exact .inr (.inl (by simpa using k))
  · right;right
    exact ⟨by norm_num [binary] at g; linarith only [g],by simpa using k⟩
  · norm_num [binary] at g; linarith only [g,B.lo]
  · linarith only [l,g,B.hi]

theorem short_c (m : Shell h c u v c x) (B : Bounds h c) (k : h<1) :
    AxisLabel u c x ∨ PM x v := by
  rcases m.at_c B with a|b|b
  · exact .inl a
  · exact .inr b
  · exact (k.ne b.1).elim

theorem cross (m : Shell h c u v (c+1-h) x) (B : Bounds h c) (lo : 0<h) (hi : h<1) :
    AxisLabel u (c+1-h) x ∨ PM x (u+v) := by
  rcases m.unit_row B (by nlinarith only [B.cf,lo,hi]) with a|⟨i,g,k⟩
  · exact .inl a
  rcases B.unit_choices i with rfl|rfl|rfl|l
  · norm_num [binary] at g; linarith only [g,hi]
  · exact .inr (by simpa using k)
  · norm_num [binary] at g; linarith only [g,lo]
  · linarith only [l,g,hi]

end Shell

end
end Powder

/- LThird -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Shell

variable {r c : ℝ} {u v x : AddCircle r}

theorem second_row {i j : ℤ} (cf : 1 ≤ c) (lg : 2 ≤ j)
    (p : binary 1 c i j=c+2) : i=1 ∧ j=2 := by
  have big : 2 ≤ (j:ℝ) := by exact_mod_cast lg
  have j4 : 4 ≤ (j:ℝ)^2 := by nlinarith only [big]
  have g : 0 ≤ (c-1)*((j:ℝ)^2-4) := mul_nonneg (sub_nonneg.mpr cf) (sub_nonneg.mpr j4)
  unfold binary at p
  have h : (j:ℝ)^2 ≤ 4 := by
    linarith only [p,g,sq_nonneg (2*(i:ℝ)-j),cf]
  have f : (j:ℝ)=2 := by nlinarith only [big,h]
  have y : j=2 := by exact_mod_cast f
  rw [f] at p
  have a : (i:ℝ)=1 := by nlinarith only [p,cf]
  exact ⟨by exact_mod_cast a,y⟩

theorem at_next (m : Shell 1 c u v (c+2) x) (cf : 1 ≤ c) :
    AxisLabel u (c+2) x ∨ PM x (u-v) ∨ PM x (u+u+v) ∨ PM x (u+v+v) := by
  rcases m.direction with a|⟨i,j,l,p,q⟩
  · exact .inl a
  right
  by_cases o : j=1
  · subst j
    norm_num [binary] at p
    have z : ((i:ℝ)+1)*((i:ℝ)-2) = 0 := by linarith only [p]
    rcases mul_eq_zero.mp z with s|s
    · have k : (i:ℝ)= -1 := by linarith only [s]
      have eq : i= -1 := by exact_mod_cast k
      subst i
      left
      have eq' : tag u v (-1) 1 = -(u-v) := by simp [tag];abel
      rw [eq'] at q
      simpa only [neg_neg] using q.flip
    · have eq : i=2 := by exact_mod_cast (sub_eq_zero.mp s)
      subst i
      exact .inr (.inl (by simpa [tag,two_smul] using q))
  · obtain ⟨rfl,rfl⟩ := second_row cf (by omega : 2 ≤ j) p
    right;right
    simpa [tag,two_smul,add_assoc] using q

theorem at_three (m : Shell 1 1 u v 3 x) :
    PM x (u-v) ∨ PM x (u+u+v) ∨ PM x (u+v+v) := by
  have a : Shell 1 1 u v (1+2) x := by norm_num; exact m
  exact (a.at_next le_rfl).resolve_left
    (fun p => (show AxisVal 1 from ⟨1,by norm_num⟩).avoid le_rfl
      (by norm_num) (by norm_num) p.hide)

end Shell

end
end Powder

/- LChange -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Model

variable {A B : RM} {r a h c : ℝ} {u v : AddCircle r}

theorem same (p : Model A a h c r u v) (q : Model B a h c r u v) :
    EquivTo (form A) (form B) := by
  obtain ⟨s,hs⟩ := rep u
  obtain ⟨t,ht⟩ := rep v
  exact equiv_trans (p s t hs ht) (equiv_back (q s t hs ht))

theorem both (p : Model A a h c r u v) : Model A a h c r (-u) (-v) := by
  intro s t hs ht
  apply equiv_trans (p (-s) (-t) (by rw [AddCircle.coe_neg,hs,neg_neg])
    (by rw [AddCircle.coe_neg,ht,neg_neg]))
  refine ⟨!![1,0,0;0,1,0;0,0,-1], by rw [Matrix.det_fin_three]; change IsUnit (-1:ℤ); simp, fun x => ?_⟩
  simp [shaped,binary,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem exchange (p : Model A a h 1 r u v) : Model A a h 1 r v u := by
  intro s t hs ht
  apply equiv_trans (p t s ht hs)
  refine ⟨!![0,1,0;1,0,0;0,0,1], by rw [Matrix.det_fin_three]; change IsUnit (-1:ℤ); simp, fun x => ?_⟩
  simp [shaped,binary,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem turn (p : Model A a 1 c r u v) : Model A a 1 c r u (-u-v) := by
  intro s t hs ht
  apply equiv_trans (p s (-s-t) hs (by rw [AddCircle.coe_sub,AddCircle.coe_neg,hs,ht];abel))
  refine ⟨!![1,-1,0;0,-1,0;0,0,1], by rw [Matrix.det_fin_three]; change IsUnit (-1:ℤ); simp, fun x => ?_⟩
  simp [shaped,binary,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem negY (p : Model A a 0 c r u v) : Model A a 0 c r u (-v) := by
  intro s t hs ht
  apply equiv_trans (p s (-t) hs (by rw [AddCircle.coe_neg,ht,neg_neg]))
  refine ⟨!![1,0,0;0,-1,0;0,0,1], by rw [Matrix.det_fin_three]; change IsUnit (-1:ℤ); simp, fun x => ?_⟩
  simp [shaped,binary,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

end Model
end
end Powder

/- LSym -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Shell

variable {r h c w : ℝ} {u v x : AddCircle r}

theorem negate (m : Shell h c u v w x) : Shell h c (-u) (-v) w x := by
  obtain ⟨i,j,a,b⟩ := m
  exact ⟨-i,-j,by rw [Int.cast_neg,Int.cast_neg,binary_neg,a],
    by simp only [← b,tag,neg_smul,smul_neg,neg_neg]⟩

theorem both (h c : ℝ) (u v : AddCircle r) : Shell h c u v = Shell h c (-u) (-v) := by
  funext w x
  exact propext ⟨negate,fun t => by simpa only [neg_neg] using t.negate⟩

theorem swap (m : Shell h 1 u v w x) : Shell h 1 v u w x := by
  obtain ⟨i,j,a,b⟩ := m
  exact ⟨j,i,by rw [← a];unfold binary;ring,by rw [← b];exact add_comm _ _⟩

theorem exchange (h : ℝ) (u v : AddCircle r) : Shell h 1 u v = Shell h 1 v u := by
  funext w x
  exact propext ⟨swap,swap⟩

theorem tilt (m : Shell 1 c u v w x) : Shell 1 c u (-u-v) w x := by
  obtain ⟨i,j,a,b⟩ := m
  refine ⟨i-j,-j,?_,?_⟩
  · rw [← a,Int.cast_sub,Int.cast_neg]
    unfold binary;ring
  · simp only [← b,tag,sub_smul,neg_smul,smul_sub,smul_neg]
    abel

theorem turn (c : ℝ) (u v : AddCircle r) : Shell 1 c u v = Shell 1 c u (-u-v) := by
  funext w x
  exact propext ⟨tilt,fun t => by simpa only [sub_sub_cancel] using t.tilt⟩

end Shell
end
end Powder

/- LAlign -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Model

variable {A B : RM} {r a h c : ℝ} {u v p q : AddCircle r}

theorem orient (g : Model B a h c r p q) (s : Shell h c u v = Shell h c p q)
    (t : PM u p) :
    ∃ y, Model B a h c r u y ∧ Shell h c u v = Shell h c u y := by
  rcases t with e|e
  · exact ⟨q,e.symm ▸ g,by rw [e] at s ⊢;exact s⟩
  · refine ⟨-q,by rw [e]; exact g.both,?_⟩
    exact s.trans ((Shell.both _ _ _ _).trans (by rw [e]))

theorem align (g : Model B a h c r p q) (s : Shell h c u v = Shell h c p q)
    (D : Bounds h c) :
    ∃ y, Model B a h c r u y ∧ Shell h c u v = Shell h c u y := by
  have k : Shell h c p q 1 u := by rw [← s];exact Shell.first _ _ _ _
  rcases D.cf.eq_or_lt with e|l
  · subst c
    rcases k.at_c D with f|f|⟨rfl,f⟩
    · exact g.orient s f.unit
    · exact g.exchange.orient (s.trans (Shell.exchange _ _ _)) f
    · have t : PM u (-p-q) := by rw [sub_eq_add_neg,← neg_add]; exact f.flip
      exact g.turn.exchange.orient
        ((s.trans (Shell.turn _ _ _)).trans (Shell.exchange _ _ _)) t
  · exact g.orient s (k.only_one D l)

theorem weak (f : Model A a h c r u v) (g : Model B a h c r u (-v))
    (t : u= -u ∨ v= -v) : EquivTo (form A) (form B) := by
  rcases t with t|t
  · apply f.same
    simpa only [neg_neg,← t] using g.both
  · apply f.same
    rwa [← t] at g

theorem interior (f : Model A a h c r u v) (g : Model B a h c r u q)
    (s : Shell h c u v = Shell h c u q) (D : Bounds h c) (l : h < 1) :
    EquivTo (form A) (form B) := by
  have a1 : Shell h c u v c q := by rw [s];exact Shell.second _ _ _ _
  have a2 : Shell h c u q c v := by rw [← s];exact Shell.second _ _ _ _
  rcases AxisLabel.unmask (a1.short_c D l) (a2.short_c D l) with eq|eq
  · subst q;exact f.same g
  subst q
  rcases D.lo.eq_or_lt with z|z
  · subst h;exact f.negY.same g
  have b1 : Shell h c u (-v) (c+1-h) (u+v) := by rw [← s];exact Shell.plus _ _ _ _
  have b2 : Shell h c u v (c+1-h) (u+ -v) := by rw [s];exact Shell.plus _ _ _ _
  have t := AxisLabel.unmask (b1.cross D z l) (b2.cross D z l)
  rw [← sub_eq_add_neg] at t
  exact f.weak g t.angle

end Model
end
end Powder

/- LBorder -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Shell

variable {r c : ℝ} {u v : AddCircle r}

/-- If a diagonal tag coincides with a side tag, use the next shell.
The hypothesis that the side shell contains a square rules out a square
at the next shell. -/
theorem next_sign (s : Shell 1 c u v = Shell 1 c u (-v)) (cf : 1 ≤ c)
    (sq : AxisVal c) (p : PM (u+v) v) : u= -u ∨ v= -v := by
  rcases p with p|p
  · have e : u=0 := add_right_cancel (p.trans (zero_add _).symm)
    exact .inl (by rw [e,neg_zero])
  have t : Shell 1 c u v (c+2) (u+v) := by
    rw [s]
    simpa only [sub_neg_eq_add] using minus c u (-v)
  rcases t.at_next cf with l|l|l|l
  · exact (sq.avoid cf (by linarith) (by linarith) l.hide).elim
  · exact l.angle
  · have q : u+u+v=u-v := by rw [add_assoc,p,sub_eq_add_neg]
    rw [q] at l
    exact l.angle
  · have q : u+v+v=0 := by rw [p,neg_add_cancel]
    rw [q] at l
    have z : -v=0 := p.symm.trans l.zero
    exact .inr (by rw [neg_eq_zero.mp z,neg_zero])

theorem diag_options (s : Shell 1 c u v = Shell 1 c u (-v)) (D : Bounds 1 c) :
    AxisLabel u c (u+v) ∨ PM (u+v) v ∨ PM (u+v) (u-v) := by
  have t : Shell 1 c u (-v) c (u+v) := by rw [← s];exact diagonal _ _ _
  rcases t.at_c D with e|e|⟨_,e⟩
  · exact .inl e
  · exact .inr (.inl (by simpa only [neg_neg] using e.flip))
  · exact .inr (.inr (by rwa [sub_eq_add_neg]))

theorem border_sign (s : Shell 1 c u v = Shell 1 c u (-v)) (D : Bounds 1 c) :
    u= -u ∨ v= -v := by
  have t : Shell 1 c u (-v) = Shell 1 c u (- -v) := by rw [neg_neg];exact s.symm
  have h := diag_options t D
  rw [← sub_eq_add_neg,sub_neg_eq_add] at h
  rcases diag_options s D with f|f|f
  · rcases h with g|g|g
    · exact (f.unique g).angle
    · have q := next_sign t D.cf f.hide (by rwa [← sub_eq_add_neg])
      rcases q with a|b
      · exact .inl a
      · exact .inr (by rw [neg_neg] at b; exact b.symm)
    · exact g.symm.angle
  · rcases h with g|g|g
    · exact next_sign s D.cf g.hide f
    · exact (f.flip.trans g.symm).angle
    · exact g.symm.angle
  · exact f.angle

end Shell
end
end Powder

/- LLocked -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

namespace Model

variable {r a h c : ℝ} {A B : RM} {u v p q : AddCircle r}

theorem aligned_border (f : Model A a 1 c r u v) (g : Model B a 1 c r u q)
    (s : Shell 1 c u v = Shell 1 c u q) (D : Bounds 1 c) (t : PM q v) :
    EquivTo (form A) (form B) := by
  rcases t with e|e
  · subst q;exact f.same g
  · subst q;exact f.weak g (Shell.border_sign s D)

theorem border (f : Model A a 1 c r u v) (g : Model B a 1 c r u q)
    (s : Shell 1 c u v = Shell 1 c u q) (D : Bounds 1 c) :
    EquivTo (form A) (form B) := by
  have a1 : Shell 1 c u v c q := by rw [s];exact Shell.second _ _ _ _
  have a2 : Shell 1 c u q c v := by rw [← s];exact Shell.second _ _ _ _
  rcases a1.at_c D with t|t|⟨_,t⟩
  · rcases a2.at_c D with b|b|⟨_,b⟩
    · exact f.aligned_border g s D (t.unique b)
    · exact f.aligned_border g s D b.symm
    · exact f.aligned_border g.turn (s.trans (Shell.turn _ _ _)) D
        (by rw [sub_eq_add_neg,← neg_add];exact b.symm.neg)
  · exact f.aligned_border g s D t
  · exact f.turn.aligned_border g ((Shell.turn _ _ _).symm.trans s) D
      (by rw [sub_eq_add_neg,← neg_add];exact t.flip)

/-- Equal reduced binary forms and equality of the labelled shells
force integral equivalence, even if a shell has several directions. -/
theorem locked (f : Model A a h c r u v) (g : Model B a h c r p q)
    (s : Shell h c u v = Shell h c p q) (D : Bounds h c) :
    EquivTo (form A) (form B) := by
  obtain ⟨y,b,k⟩ := g.align s D
  rcases D.hi.eq_or_lt with t|t
  · subst h;exact f.border b k D
  · exact f.interior b k D t

end Model
end
end Powder

/- LTri -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

variable {r : ℝ} {u v p q : AddCircle r}

theorem triple_eq (b : PM v u) (d : PM (u+v) u) : v=u ∧ u+u+u=0 := by
  rcases b with e|e
  · subst v
    refine ⟨rfl,?_⟩
    rcases d with k|k
    · have z : u=0 := add_left_cancel (k.trans (add_zero _).symm)
      simp [z]
    · rw [k,neg_add_cancel]
  · rw [e,add_neg_cancel] at d
    have z := d.symm.zero
    simp [e,z]

theorem Shell.exceptional (s : Shell 1 1 u v = Shell 0 3 p q) :
    v=u ∧ u+u+u=0 ∧ PM p u ∧ q=0 := by
  have D : Bounds 0 3 := ⟨le_rfl,by norm_num,by norm_num⟩
  have f : ∀ x, Shell 1 1 u v 1 x → PM x p := by
    intro x m
    rw [s] at m
    exact m.only_one D (by norm_num)
  have a := (f _ (first _ _ _ _)).symm
  have b := (f _ (second _ _ _ _)).trans a
  have d := (f _ (diagonal _ _ _)).trans a
  obtain ⟨e,t⟩ := triple_eq b d
  refine ⟨e,t,a,?_⟩
  have m : Shell 0 3 p q 3 0 := by
    rw [← s]
    have l := minus 1 u v
    rw [e,sub_self] at l
    norm_num at l
    rw [e];exact l
  rcases m.short_c D (by norm_num) with k|k
  · exact ((show AxisVal 1 from ⟨1,by norm_num⟩).avoid le_rfl
      (by norm_num) (by norm_num) k.hide).elim
  · exact k.symm.zero

theorem third_period (h : u+u+u=0) : u=0 ∨ PM u (↑(r/3) : AddCircle r) := by
  obtain ⟨s,rfl⟩ := rep u
  have t : (↑(s+s+s) : AddCircle r)=0 := h
  obtain ⟨k,e⟩ := (AddCircle.coe_eq_zero_iff r).mp t
  rw [zsmul_eq_mul] at e
  have rep3 : ∃ n : ℤ, k=3*n ∨ k=3*n+1 ∨ k=3*n-1 := by
    refine ⟨(k+1)/3,?_⟩
    omega
  obtain ⟨n,i|i|i⟩ := rep3
  · left
    rw [i,Int.cast_mul,Int.cast_ofNat] at e
    exact (AddCircle.coe_eq_zero_iff r).mpr ⟨n,by rw [zsmul_eq_mul];linarith only [e]⟩
  · right;left
    rw [i,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat] at e
    apply sub_eq_zero.mp
    change (↑(s-r/3) : AddCircle r) = 0
    exact (AddCircle.coe_eq_zero_iff r).mpr ⟨n,by rw [zsmul_eq_mul];linarith only [e]⟩
  · right;right
    rw [i,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat] at e
    apply sub_eq_zero.mp
    change (↑(s- -(r/3)) : AddCircle r) = 0
    exact (AddCircle.coe_eq_zero_iff r).mpr ⟨n,by rw [zsmul_eq_mul];linarith only [e]⟩
end
end Powder

/- LEnd -/
namespace Powder
noncomputable section
open Matrix OMA.S_irrational_lattices_same_powder_peak_positions

def Answer (A B : RM) : Prop :=
  ∃ c d : ℝ, ∃ F G : W → ℝ,
    ((F = hexF c d ∧ G = hexG c d) ∨ (F = rhoF c d ∧ G = rhoG c d)) ∧
    ((EquivTo (form A) F ∧ EquivTo (form B) G) ∨ (EquivTo (form A) G ∧ EquivTo (form B) F))

variable {A B : RM} {r a : ℝ} {u v p q : AddCircle r}

theorem Answer.symm (h : Answer A B) : Answer B A := by
  obtain ⟨c,d,F,G,e,b⟩ := h
  exact ⟨c,d,F,G,e,b.elim (fun p => .inr p.symm) (fun p => .inl p.symm)⟩

theorem Model.diagonal (f : Model A a 1 1 r u u) (e : PM u p) : Model A a 1 1 r p p := by
  rcases e.symm with k|k
  · rw [k];exact f
  · rw [k];exact f.both

theorem Model.line (g : Model B a 0 3 r p 0) (e : PM p u) : Model B a 0 3 r u 0 := by
  rcases e.symm with k|k
  · rw [k];exact g
  · rw [k];simpa only [neg_zero] using g.both

theorem Answer.hex (f : Model A a 1 1 r 0 0) (g : Model B a 0 3 r 0 0) : Answer A B := by
  refine ⟨a,r^2,hexF a (r^2),hexG a (r^2),.inl ⟨rfl,rfl⟩,.inl ⟨?_,?_⟩⟩
  · have t : hexF a (r^2) = shaped a 1 1 r 0 0 := by
      funext x
      unfold hexF shaped binary
      ring
    rw [t]
    exact f 0 0 rfl rfl
  · have t : hexG a (r^2) = shaped a 0 3 r 0 0 := by
      funext x
      unfold hexG shaped binary
      ring
    rw [t]
    exact g 0 0 rfl rfl

theorem Answer.rho (f : Model A a 1 1 r ↑(r/3:ℝ) ↑(r/3:ℝ)) (g : Model B a 0 3 r ↑(r/3:ℝ) 0) :
    Answer A B := by
  refine ⟨a,(r/3)^2,rhoF a ((r/3)^2),rhoG a ((r/3)^2),.inr ⟨rfl,rfl⟩,.inl ⟨?_,?_⟩⟩
  · have t : rhoF a ((r/3)^2) = shaped a 1 1 r (r/3) (r/3) := by
      funext x
      unfold rhoF shaped binary
      ring
    rw [t]
    exact f (r/3) (r/3) rfl rfl
  · have t : rhoG a ((r/3)^2) = shaped a 0 3 r (r/3) 0 := by
      funext x
      unfold rhoG shaped binary
      ring
    rw [t]
    exact g (r/3) 0 rfl rfl

theorem Answer.from_pair (f : Model A a 1 1 r u v) (g : Model B a 0 3 r p q)
    (s : Shell 1 1 u v = Shell 0 3 p q) : Answer A B := by
  obtain ⟨b,t,e,k⟩ := Shell.exceptional s
  subst v q
  rcases third_period t with z|z
  · subst u
    exact hex f (g.line e)
  · exact Answer.rho (f.diagonal z) (g.line (e.trans z))

/-- Kaplansky's irrational case for equality of sets of values. -/
theorem Problem.solve (m : Problem A B) : Answer A B := by
  obtain ⟨r,a,h,c,d,e,u,v,p,q,_,_,D,E,f,g,s⟩ := m.planar
  rcases (forget_label s).classify D E with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact (m.apart (f.locked g s D)).elim
  · exact Answer.from_pair f g s
  · exact (Answer.from_pair g f s.symm).symm
end
end Powder

open OMA.S_irrational_lattices_same_powder_peak_positions

theorem OMA.solution : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, IsPosDefForm A → IsPosDefForm B →
    values A = values B → ¬ EquivTo (form A) (form B) → ¬ IsRationalMultiple A →
    ∃ c d : ℝ, ∃ F G : (Fin 3 → ℝ) → ℝ,
      ((F = hexF c d ∧ G = hexG c d) ∨ (F = rhoF c d ∧ G = rhoG c d)) ∧
      ((EquivTo (form A) F ∧ EquivTo (form B) G) ∨ (EquivTo (form A) G ∧ EquivTo (form B) F)) := by
  intro A B ha hb e ne irr
  exact Powder.Problem.solve (A:=A) (B:=B) ⟨ha,hb,e,ne,irr⟩

#print axioms Powder.Grid.simple_frames
#print axioms Powder.spectral
#print axioms Powder.Fits.simple
#print axioms Powder.independent_reads
#print axioms Powder.Problem.pencil
#print axioms Powder.Pencil.axial
#print axioms Powder.Grid.Flat.not_squares
#print axioms Powder.Problem.parallel
#print axioms Powder.Problem.planar
#print axioms Powder.SameShape.classify
#print axioms Powder.Model.locked
#print axioms Powder.Shell.exceptional
#print axioms Powder.Problem.solve
#print axioms OMA.solution
