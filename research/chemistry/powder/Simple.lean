import Mathlib

-- @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- https://lefttosolve.com/chemistry/p/irrational-lattices-same-powder-peak-positions
-- Thanks to @budnitzjacob-design for the suggestion to work along extreme directions.
-- Related work: R. Oishi-Tomiyasu, arXiv:1703.08854, Propositions 1.1 and 1.2.

/-!
# Ternary lattices and two quadratic forms

Theorem Powder.Grid.simple_frames. Put a positive form into sum-of-squares
coordinates, and a second form into diagonal coordinates in the same frame.
Compare two lattices in such frames. Assume they give the same PAIRS of
values, ignoring multiplicity. If one ordered diagonal is strictly increasing,
both ordered diagonals agree and one integral change of basis carries all three
coordinate squares to their counterparts. The frames and weights may be real.

QAxis through QSimple give the argument along the extreme ray. The earlier
sections prove that matching coordinate squares imply a fixed sign choice
and hence a unimodular change. See the accompanying paper for the problem
of applying the result to equality of single sets of values.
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

#print axioms Powder.Grid.split
#print axioms Powder.Grid.prepare
#print axioms Powder.Grid.shifted
#print axioms Powder.Grid.no_mixed
#print axioms Powder.Grid.skew_align
#print axioms Powder.Grid.symmetric_slice
#print axioms Powder.Grid.thin_align
#print axioms Powder.Grid.cyclic_align
#print axioms Powder.Grid.halves_of_bounded
#print axioms Powder.Grid.finite_first
#print axioms Powder.Grid.first_of_thick
#print axioms Powder.Grid.rigid
#print axioms Powder.discrete_frame
#print axioms Powder.columns
#print axioms Powder.inverse_unit
#print axioms Powder.sign_invol
#print axioms Powder.Grid.frame_integral
#print axioms Powder.integer_ray
#print axioms Powder.frame_ray
#print axioms Powder.Grid.frame_axes
#print axioms Powder.plane_subseq
#print axioms Powder.long_diff
#print axioms Powder.Grid.stationary
#print axioms Powder.Grid.Match.track
#print axioms Powder.Grid.cross_cancel
#print axioms Powder.Grid.cross_limit
#print axioms Powder.Grid.Match.recover
#print axioms Powder.ray_coeff
#print axioms Powder.Grid.Match.ends
#print axioms Powder.Grid.Rest.middle
#print axioms Powder.Grid.Rest.covers
#print axioms Powder.Grid.Match.simple
#print axioms Powder.Grid.simple_frames
