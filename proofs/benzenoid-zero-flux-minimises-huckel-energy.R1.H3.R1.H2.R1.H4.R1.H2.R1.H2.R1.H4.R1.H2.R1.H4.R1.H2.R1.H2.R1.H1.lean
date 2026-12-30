import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-
A comparison for a closed four-core star.

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
Thanks to @nlhoahiep for the problem, and to the authors of the
preceding reductions, including @mrjohnson27 and @damred, for
isolating the determinant and the coefficient tests.

We border the matrix with one more vertex, then expand the resulting
seven by seven determinant. Terms with opposite phases give the same
real part. A phase w contributes a factor 1 - cos w to the difference.
Only 49 weights are negative after the exact diagonal substitutions.
We account for them with 71 two-part and 10 three-part applications
of the triangle inequality and Cauchy-Schwarz. The Lean kernel checks
the full expansion, all coefficient transfers and all signs.

The paper and a second, independent computation are available at
bigdog69-lab/open-math-agents, commit
24832dc51a2923e7df15e7ebb4b5e6b931258e4d, research/chemistry/benzenoid/star.
-/

noncomputable section

namespace PortStar
open ComplexConjugate

/- We encode monomials by products of small primes. The coefficient
   and both directions of a phase are represented separately. -/
def mag (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∏ r ∈ Finset.range 64, f r ^ m.factorization r

def argF (g : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ r ∈ Finset.range 16, (p.factorization r : ℝ) * g r

lemma mag_one (f : ℕ → ℝ) : mag f 1 = 1 := by simp [mag]

lemma mag_mul (f : ℕ → ℝ) (a b : ℕ) : mag f (a*b) = mag f a * mag f b := by
  by_cases ha : a = 0
  · simp [ha,mag]
  by_cases hb : b = 0
  · simp [hb,mag]
  simp [mag,ha,hb,Nat.factorization_mul ha hb,pow_add,Finset.prod_mul_distrib]

lemma mag_pos {f : ℕ → ℝ} (h : ∀ r, 0 ≤ f r) (m : ℕ) : 0 ≤ mag f m := by
  unfold mag
  split
  · exact le_rfl
  exact Finset.prod_nonneg fun r _ => pow_nonneg (h r) _

lemma mag_prime (f : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 64) :
    mag f p = f p := by
  simp [mag,h.ne_zero,h.factorization,Finsupp.single_apply,hp]

lemma arg_one (g : ℕ → ℝ) : argF g 1 = 0 := by simp [argF]

lemma arg_mul (g : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    argF g (a*b) = argF g a + argF g b := by
  simp [argF,Nat.factorization_mul ha hb,add_mul,Finset.sum_add_distrib]

lemma arg_prime (g : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 16) :
    argF g p = g p := by
  simp [argF,h.factorization,Finsupp.single_apply,hp,ite_mul]

structure Note where
  p : ℕ
  q : ℕ

def inc (a b : ℕ) := (a+1)*(b+1)-1

lemma inc_succ (a b : ℕ) : inc a b + 1 = (a+1)*(b+1) :=
  Nat.sub_add_cancel (by nlinarith)

def both (w v : Note) : Note := ⟨inc w.p v.p,inc w.q v.q⟩
def ang (g : ℕ → ℝ) (w : Note) : ℝ := argF g (w.p+1) - argF g (w.q+1)
def nilNote : Note := ⟨0,0⟩
lemma ang_nil (g : ℕ → ℝ) : ang g nilNote = 0 := by simp [ang,nilNote]
lemma ang_both (g : ℕ → ℝ) (w v : Note) : ang g (both w v) = ang g w + ang g v := by
  simp only [ang,both,inc_succ,arg_mul g (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]
  ring

def harm (g : ℕ → ℝ) (w : Note) : ℝ := 1 - Real.cos (ang g w)
lemma harm_nn (g : ℕ → ℝ) (w : Note) : 0 ≤ harm g w :=
  sub_nonneg.mpr (Real.cos_le_one _)

def wave (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]
lemma wave_re (x : ℝ) : (wave x).re = Real.cos x := by
  simp [wave, Complex.exp_mul_I, ← Complex.ofReal_cos]
lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by simp [wave]

lemma dist_wave (x : ℝ) : ‖1-wave x‖^2 = 2*(1-Real.cos x) := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm (wave x), wave_norm]
  simp [wave_re]
  ring

lemma harm_two (g : ℕ → ℝ) (w v : Note) :
    harm g (both w v) ≤ 2*(harm g w + harm g v) := by
  have t := dist_triangle (1:ℂ) (wave (ang g w)) (wave (ang g (both w v)))
  simp only [dist_eq_norm] at t
  rw [ang_both,wave_add] at t
  rw [show wave (ang g w)-wave (ang g w)*wave (ang g v) =
       wave (ang g w)*(1-wave (ang g v)) by ring,norm_mul,wave_norm,one_mul,← wave_add,
       ← ang_both] at t
  unfold harm
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2,dist_wave (ang g w), dist_wave (ang g v),
    dist_wave (ang g (both w v)),sq_nonneg (‖1-wave (ang g w)‖-‖1-wave (ang g v)‖)]
lemma wave_triangle (x y : ℝ) : ‖1-wave (x+y)‖ ≤ ‖1-wave x‖+‖1-wave y‖ := by
  have t := dist_triangle (1:ℂ) (wave x) (wave (x+y))
  simp only [dist_eq_norm] at t
  rw [wave_add, show wave x - wave x * wave y = wave x * (1-wave y) by ring,
    norm_mul,wave_norm,one_mul,← wave_add] at t
  exact t

lemma harm_three (g : ℕ → ℝ) (u w v : Note) :
    harm g (both (both u w) v) ≤ 3*(harm g u + harm g w + harm g v) := by
  have t := (wave_triangle (ang g u + ang g w) (ang g v)).trans
    (add_le_add (wave_triangle (ang g u) (ang g w)) le_rfl)
  rw [← ang_both,← ang_both] at t
  unfold harm
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2,dist_wave (ang g u),
    dist_wave (ang g w),dist_wave (ang g v),dist_wave (ang g (both (both u w) v)),
    sq_nonneg (‖1-wave (ang g u)‖-‖1-wave (ang g w)‖),
    sq_nonneg (‖1-wave (ang g u)‖-‖1-wave (ang g v)‖),
    sq_nonneg (‖1-wave (ang g w)‖-‖1-wave (ang g v)‖)]

def shortNote (w : Note) : Note :=
  let r := Nat.gcd (w.p+1) (w.q+1)
  let p := (w.p+1)/r - 1
  let q := (w.q+1)/r - 1
  if p < q then ⟨q,p⟩ else ⟨p,q⟩

lemma arg_reduce (g : ℕ → ℝ) {p d : ℕ} (h : d ∣ p+1) :
    argF g ((p+1)/d-1+1) + argF g d = argF g (p+1) := by
  have h1 : (p+1)/d*d = p+1 := Nat.div_mul_cancel h
  have ha : (p+1)/d ≠ 0 := by intro hn; rw [hn,zero_mul] at h1; omega
  have hb : d ≠ 0 := by intro hn; rw [hn,mul_zero] at h1; omega
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha), ← arg_mul _ ha hb,h1]

lemma harm_short (g : ℕ → ℝ) (w : Note) : harm g (shortNote w) = harm g w := by
  have e : argF g ((w.p+1)/Nat.gcd (w.p+1) (w.q+1)-1+1) -
      argF g ((w.q+1)/Nat.gcd (w.p+1) (w.q+1)-1+1) = ang g w := by
    unfold ang
    linarith [arg_reduce g (Nat.gcd_dvd_left (w.p+1) (w.q+1)),
      arg_reduce g (Nat.gcd_dvd_right (w.p+1) (w.q+1))]
  unfold harm shortNote
  dsimp only
  split
  · simp only [ang] at e ⊢
    rw [← Real.cos_neg (_ - _),neg_sub,e]
  · simp only [ang] at e ⊢
    rw [e]

end PortStar

namespace PortStar

structure Term where
  m : ℕ
  w : Note
  c : ℤ

def unitT : Term := ⟨1,nilNote,1⟩
def times (a b : Term) : Term := ⟨a.m*b.m,both a.w b.w,a.c*b.c⟩

def eval (f g : ℕ → ℝ) (a : Term) : ℂ :=
  (a.c:ℂ) * (mag f a.m:ℂ) * wave (ang g a.w)
def price (f g : ℕ → ℝ) (a : Term) : ℝ :=
  (a.c:ℝ) * mag f a.m * harm g a.w

lemma eval_times (f g : ℕ → ℝ) (x y : Term) :
    eval f g (times x y) = eval f g x * eval f g y := by
  simp only [eval,times,ang_both,wave_add,mag_mul,Complex.ofReal_mul,Int.cast_mul]
  ring

lemma eval_one (f g : ℕ → ℝ) : eval f g unitT = 1 := by
  simp [unitT,eval,mag_one,ang_nil,wave_zero]

lemma real_gap (f g : ℕ → ℝ) (t : Term) :
    (eval f 0 t).re - (eval f g t).re = price f g t := by
  have h : ang 0 t.w = 0 := by simp [ang,argF]
  rw [eval,eval,h,wave_zero,mul_one]
  simp [price,Complex.mul_re,Complex.mul_im,wave_re,harm]
  ring

def rowVal (f g : ℕ → ℝ) : List Term → ℝ
  | [] => 0
  | x::xs => price f g x + rowVal f g xs

def matchKey (x y : Term) : Bool :=
  x.m == y.m && x.w.p == y.w.p && x.w.q == y.w.q
def precedes (x y : Term) : Bool :=
  if x.m == y.m then
    if x.w.p == y.w.p then x.w.q < y.w.q else x.w.p < y.w.p
  else x.m < y.m

def tally (a b : Term) : Term := ⟨a.m,a.w,a.c+b.c⟩
lemma price_tally (f g : ℕ → ℝ) (a b : Term) (h : matchKey a b = true) :
    price f g (tally a b) = price f g a + price f g b := by
  rcases a with ⟨m,⟨p,q⟩,c⟩
  rcases b with ⟨n,⟨r,s⟩,d⟩
  simp only [matchKey,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  simp [price,tally,add_mul]

def insertRun (x : Term) (xs : List Term) (next : List Term → List Term) :
    List Term → List Term
  | [] => x :: xs
  | y::ys =>
    if matchKey x y then tally x y :: next ys
    else if precedes x y then x :: next (y :: ys)
    else y :: insertRun x xs next ys

def meld : List Term → List Term → List Term
  | [] => id
  | x::xs => insertRun x xs (meld xs)

lemma rowVal_meld (f g : ℕ → ℝ) (xs ys : List Term) :
    rowVal f g (meld xs ys) = rowVal f g xs + rowVal f g ys := by
  induction xs generalizing ys with
  | nil => simp [meld,rowVal]
  | cons x xs ih =>
    rw [meld,rowVal]
    induction ys with
    | nil => simp [insertRun,rowVal]
    | cons y ys iy =>
      rw [insertRun]
      split
      · next he => rw [rowVal,price_tally f g x y he,ih,rowVal]; ring
      · split
        · rw [rowVal,ih]; ring
        · rw [rowVal,iy,rowVal]; ring

def pulse (a : Term) : List Term :=
  if a.w.p == a.w.q then [] else [⟨a.m,shortNote a.w,a.c⟩]
lemma rowVal_pulse (f g : ℕ → ℝ) (a : Term) :
    rowVal f g (pulse a) = price f g a := by
  unfold pulse
  split
  · next h =>
      have he := beq_iff_eq.mp h
      simp [rowVal,price,harm,ang,he]
  · simp [rowVal,price,harm_short]

def pass : List Term → Bool
  | [] => true
  | t::ts => decide (0 ≤ t.c) && pass ts
lemma pass_sound {f : ℕ → ℝ} (hf : ∀ n,0 ≤ f n) (g : ℕ → ℝ)
    (l : List Term) (h : pass l = true) : 0 ≤ rowVal f g l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (t.c:ℝ) by exact_mod_cast h.1)
      (mag_pos hf t.m)) (harm_nn g t.w)) (ih h.2)

end PortStar

namespace PortStar
open Matrix

inductive Expr where
  | empty
  | one
  | add : Expr → Expr → Expr
  | scale : Term → Expr → Expr

def value (f g : ℕ → ℝ) : Expr → ℂ
  | .empty => 0
  | .one => 1
  | .add a b => value f g a + value f g b
  | .scale t a => eval f g t * value f g a

def tabulate : Expr → Term → List Term
  | .empty, _ => []
  | .one, t => pulse t
  | .add a b, t => meld (tabulate a t) (tabulate b t)
  | .scale s a, t => tabulate a (times t s)

lemma tabulate_sound (f g : ℕ → ℝ) (e : Expr) (t : Term) :
    rowVal f g (tabulate e t) =
      (eval f 0 t * value f 0 e).re - (eval f g t * value f g e).re := by
  induction e generalizing t with
  | empty => simp [tabulate,rowVal,value]
  | one => simp only [tabulate,rowVal_pulse,value,mul_one,real_gap]
  | add a b ia ib =>
    simp only [tabulate,rowVal_meld,ia,ib,value,mul_add,Complex.add_re]
    ring
  | scale s a ih =>
    simp only [tabulate,ih,eval_times,value,mul_assoc]

def entryVal (f g : ℕ → ℝ) : List Term → ℂ
  | [] => 0
  | a::l => eval f g a + entryVal f g l

def expand (e : Expr) : List Term → Expr
  | [] => .empty
  | a::l => .add (.scale a e) (expand e l)

lemma value_expand (f g : ℕ → ℝ) (e : Expr) (l : List Term) :
    value f g (expand e l) = entryVal f g l * value f g e := by
  induction l with
  | nil => simp [entryVal,expand,value]
  | cons a l ih => simp only [entryVal,expand,value,ih,add_mul]

def columns : (n : ℕ) → (Fin n → Expr) → Expr
  | 0, _ => .empty
  | n+1, h => .add (h 0) (columns n (fun i => h i.succ))

lemma value_columns (f g : ℕ → ℝ) (n : ℕ) (h : Fin n → Expr) :
    value f g (columns n h) = ∑ i, value f g (h i) := by
  induction n with
  | zero => simp [columns,value]
  | succ n ih => rw [columns,value,ih,Fin.sum_univ_succ]

def weight (n : ℕ) : Term := ⟨1,nilNote,(-1:ℤ)^n⟩
lemma eval_weight (f g : ℕ → ℝ) (n : ℕ) :
    eval f g (weight n) = (-1:ℂ)^n := by
  simp [weight,eval,mag_one,ang_nil,wave_zero]

def unfoldDet : (n : ℕ) → (Fin n → Fin n → List Term) → Expr
  | 0, _ => .one
  | n+1, A => columns (n+1) fun j =>
    expand (.scale (weight j.val) (unfoldDet n (fun r s => A r.succ (j.succAbove s)))) (A 0 j)

lemma value_det (f g : ℕ → ℝ) (n : ℕ) (A : Fin n → Fin n → List Term) :
    value f g (unfoldDet n A) =
      (Matrix.of fun i j => entryVal f g (A i j)).det := by
  induction n with
  | zero => simp [unfoldDet,value]
  | succ n ih =>
    rw [unfoldDet,value_columns,Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [value_expand,value,eval_weight,ih]
    change _ = (-1:ℂ)^i.val * entryVal f g (A 0 i) *
      (Matrix.of fun j k => entryVal f g (A j.succ (i.succAbove k))).det
    ring

end PortStar

namespace PortStar

def starTable : Fin 7 → Fin 7 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨6,⟨0,0⟩,1⟩, ⟨82,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩, ⟨38,⟨1,0⟩,-1⟩], [], [], [], [⟨82,⟨0,12⟩,1⟩], [⟨2,⟨0,0⟩,1⟩]],
    ![[⟨2,⟨0,0⟩,1⟩, ⟨38,⟨0,1⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨10,⟨0,0⟩,1⟩, ⟨62,⟨0,0⟩,1⟩], [⟨62,⟨2,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,1⟩]],
    ![[], [⟨62,⟨0,2⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨14,⟨0,0⟩,1⟩, ⟨62,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩, ⟨46,⟨4,0⟩,-1⟩], [], [], [⟨2,⟨0,0⟩,1⟩]],
    ![[], [], [⟨2,⟨0,0⟩,1⟩, ⟨46,⟨0,4⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨22,⟨0,0⟩,1⟩, ⟨74,⟨0,0⟩,1⟩], [⟨74,⟨6,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩]],
    ![[], [], [], [⟨74,⟨0,6⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨26,⟨0,0⟩,1⟩, ⟨74,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩, ⟨58,⟨10,0⟩,-1⟩], [⟨2,⟨0,0⟩,1⟩]],
    ![[⟨82,⟨12,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,1⟩, ⟨58,⟨0,10⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨34,⟨0,0⟩,1⟩, ⟨82,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩]],
    ![[⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,3⟩]]]

def target : Expr := unfoldDet 7 starTable

def factor : Term := ⟨1,nilNote,12⟩
def original : List Term := tabulate target factor

end PortStar

namespace PortStar

/- A balancing move replaces one paired diagonal contribution by its two
   summands. The last such rule splits the interval at variable ten. -/
def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (3*5,43,19*19)
  | 1 => (7*11,47,23*23)
  | 2 => (13*17,53,29*29)
  | _ => (1,31,59)

def bound : ℕ → ℕ × ℕ
  | 0 => (19,2)
  | 1 => (23,2)
  | 2 => (29,2)
  | 3 => (31,1)
  | 4 => (37,1)
  | _ => (41,1)

structure Valid (f : ℕ → ℝ) : Prop where
  pos : ∀ r, 0 ≤ f r
  eq : ∀ i, mag f (rule i).1 = mag f (rule i).2.1 + mag f (rule i).2.2
  le : ∀ i, ((bound i).2:ℝ) * mag f (bound i).1 ≤ 1

inductive Move where
  | sub : ℕ → ℕ → Note → ℤ → Move
  | drop : ℕ → ℕ → Note → ℕ → Move
  | split2 : ℕ → Note → Note → ℕ → Move
  | split3 : ℕ → Note → Note → Note → ℕ → Move

def term (m : ℕ) (w : Note) (c : ℤ) := pulse ⟨m,w,c⟩

def lines : Move → List Term
  | .sub i m w c =>
      meld (term (m*(rule i).1) w (-c))
        (meld (term (m*(rule i).2.1) w c) (term (m*(rule i).2.2) w c))
  | .drop i m w c =>
      meld (term (m*(bound i).1) w ((c:ℤ)*(bound i).2)) (term m w (-(c:ℤ)))
  | .split2 m w v c =>
      meld (term m (both w v) c)
        (meld (term m w (-2*(c:ℤ))) (term m v (-2*(c:ℤ))))
  | .split3 m u w v c =>
      meld (meld (term m (both (both u w) v) c) (term m u (-3*(c:ℤ))))
        (meld (term m w (-3*(c:ℤ))) (term m v (-3*(c:ℤ))))

lemma rowVal_term (f g : ℕ → ℝ) (m : ℕ) (w : Note) (c : ℤ) :
    rowVal f g (term m w c) = (c:ℝ) * mag f m * harm g w := rowVal_pulse _ _ _

lemma lines_ok {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) (x : Move) :
    rowVal f g (lines x) ≤ 0 := by
  cases x with
  | sub i m w c =>
      simp only [lines,rowVal_meld,rowVal_term,mag_mul,h.eq,Int.cast_neg]
      exact le_of_eq (by ring)
  | drop i m w c =>
      simp only [lines,rowVal_meld,rowVal_term,mag_mul,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
      have k := mul_le_mul_of_nonneg_left (h.le i)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mag_pos h.pos m)) (harm_nn g w))
      linarith only [k]
  | split2 m w v c =>
      simp only [lines,rowVal_meld,rowVal_term,Int.cast_mul,Int.cast_natCast,Int.cast_neg,
        Int.cast_ofNat]
      have k := mul_le_mul_of_nonneg_left (harm_two g w v)
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mag_pos h.pos m))
      linarith only [k]
  | split3 m u w v c =>
      simp only [lines,rowVal_meld,rowVal_term,Int.cast_mul,Int.cast_natCast,Int.cast_neg,
        Int.cast_ofNat]
      have k := mul_le_mul_of_nonneg_left (harm_three g u w v)
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mag_pos h.pos m))
      linarith only [k]

inductive ProofTree where
  | leaf : List Move → ProofTree
  | branch : ProofTree → ProofTree → ProofTree

def moves : List Move → List Term
  | [] => []
  | x::xs => meld (lines x) (moves xs)

def totals : ProofTree → List Term
  | .leaf l => moves l
  | .branch u v => meld (totals u) (totals v)

lemma moves_ok {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) (l : List Move) :
    rowVal f g (moves l) ≤ 0 := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [moves,rowVal_meld]
    exact add_nonpos (lines_ok h g x) ih

lemma totals_ok {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) (p : ProofTree) :
    rowVal f g (totals p) ≤ 0 := by
  induction p with
  | leaf l => exact moves_ok h g l
  | branch u v i j =>
    rw [totals,rowVal_meld]
    exact add_nonpos i j

end PortStar

namespace PortStar

def budget : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 368 ⟨4,0⟩ 24,
      .sub 0 464 ⟨10,0⟩ 24,
      .sub 0 6496 ⟨10,0⟩ 24,
      .sub 0 10208 ⟨10,0⟩ 24,
      .sub 0 9568 ⟨4,0⟩ 24,
      .sub 0 12512 ⟨4,0⟩ 24])
    (.leaf [.sub 0 736 ⟨4,0⟩ 96,
      .sub 0 27232 ⟨4,0⟩ 24,
      .sub 0 30176 ⟨4,0⟩ 24,
      .sub 0 928 ⟨10,0⟩ 96,
      .sub 0 28768 ⟨10,0⟩ 24,
      .sub 0 34336 ⟨10,0⟩ 24,
      .sub 0 1184 ⟨6,0⟩ 24]))
    (.branch
    (.leaf [.sub 0 142912 ⟨10,0⟩ 24,
      .sub 0 12992 ⟨10,0⟩ 72,
      .sub 0 480704 ⟨10,0⟩ 24,
      .sub 0 16576 ⟨6,0⟩ 24,
      .sub 0 20416 ⟨10,0⟩ 72,
      .sub 0 632896 ⟨10,0⟩ 24,
      .sub 0 325312 ⟨4,0⟩ 24])
    (.leaf [.sub 0 19136 ⟨4,0⟩ 72,
      .sub 0 784576 ⟨4,0⟩ 24,
      .sub 0 25024 ⟨4,0⟩ 72,
      .sub 0 925888 ⟨4,0⟩ 24,
      .sub 0 40256 ⟨6,0⟩ 24,
      .sub 0 1472 ⟨4,0⟩ 48,
      .sub 0 981824 ⟨10,0⟩ (-24)])))
    (.branch
    (.branch
    (.leaf [.sub 0 42688 ⟨4,10⟩ 24,
      .sub 0 42688 ⟨54,0⟩ 24,
      .sub 0 1237952 ⟨4,0⟩ (-24),
      .sub 0 54464 ⟨4,0⟩ 72,
      .sub 0 54464 ⟨34,0⟩ 24,
      .sub 0 2233024 ⟨4,0⟩ 24])
    (.leaf [.sub 0 60352 ⟨4,0⟩ 72,
      .sub 0 1856 ⟨10,0⟩ 48,
      .sub 0 57536 ⟨10,0⟩ 72,
      .sub 0 2128832 ⟨10,0⟩ 24,
      .sub 0 68672 ⟨10,0⟩ 72,
      .sub 0 68672 ⟨76,0⟩ 24,
      .sub 0 73408 ⟨6,0⟩ 24]))
    (.branch
    (.leaf [.sub 0 97088 ⟨6,0⟩ 24,
      .sub 0 285824 ⟨10,0⟩ 48,
      .sub 0 563584 ⟨6,0⟩ 24,
      .sub 0 25984 ⟨10,0⟩ 24,
      .sub 0 961408 ⟨10,0⟩ 48,
      .sub 0 961408 ⟨76,0⟩ 24,
      .sub 0 1359232 ⟨6,0⟩ 24])
    (.leaf [.sub 0 40832 ⟨10,0⟩ 24,
      .sub 0 1265792 ⟨10,0⟩ 48,
      .sub 0 650624 ⟨4,0⟩ 48,
      .sub 0 38272 ⟨4,0⟩ 24,
      .sub 0 1569152 ⟨4,0⟩ 48,
      .sub 0 50048 ⟨4,0⟩ 24,
      .sub 0 1851776 ⟨4,0⟩ 48]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 1851776 ⟨34,0⟩ 24,
      .sub 0 2495872 ⟨6,0⟩ 24,
      .sub 0 1963648 ⟨10,0⟩ (-48),
      .sub 0 85376 ⟨4,10⟩ 24,
      .sub 0 85376 ⟨54,0⟩ 24,
      .sub 0 2475904 ⟨4,0⟩ (-48)])
    (.leaf [.sub 0 3158912 ⟨384,0⟩ 24,
      .sub 0 108928 ⟨4,0⟩ 24,
      .sub 0 4466048 ⟨4,0⟩ 48,
      .sub 0 4466048 ⟨34,0⟩ 24,
      .sub 0 120704 ⟨4,0⟩ 24,
      .sub 0 115072 ⟨10,0⟩ 24,
      .sub 0 4257664 ⟨10,0⟩ 48]))
    (.branch
    (.leaf [.sub 0 4257664 ⟨76,0⟩ 24,
      .sub 0 137344 ⟨10,0⟩ 24,
      .sub 0 6019456 ⟨6,0⟩ 24,
      .sub 1 304 ⟨1,0⟩ 24,
      .sub 1 464 ⟨10,0⟩ 24,
      .sub 1 2784 ⟨10,0⟩ 24,
      .sub 1 4640 ⟨10,0⟩ 24])
    (.leaf [.sub 1 7904 ⟨1,0⟩ 24,
      .sub 1 10336 ⟨1,0⟩ 24,
      .sub 1 608 ⟨1,0⟩ 96,
      .sub 1 22496 ⟨1,0⟩ 24,
      .sub 1 24928 ⟨1,0⟩ 24,
      .sub 1 928 ⟨10,0⟩ 96,
      .sub 1 28768 ⟨10,0⟩ 24])))
    (.branch
    (.branch
    (.leaf [.sub 1 38048 ⟨10,0⟩ 24,
      .sub 1 1312 ⟨12,0⟩ 24,
      .sub 1 5568 ⟨10,0⟩ 72,
      .sub 1 172608 ⟨10,0⟩ 24,
      .sub 1 9280 ⟨10,0⟩ 72,
      .sub 1 380480 ⟨10,0⟩ 24,
      .sub 1 13120 ⟨12,0⟩ 24])
    (.leaf [.sub 1 268736 ⟨1,0⟩ 24,
      .sub 1 15808 ⟨1,0⟩ 72,
      .sub 1 648128 ⟨1,0⟩ 24,
      .sub 1 34112 ⟨12,0⟩ 24,
      .sub 1 20672 ⟨1,0⟩ 72,
      .sub 1 764864 ⟨1,0⟩ 24,
      .sub 1 1216 ⟨1,0⟩ 48]))
    (.branch
    (.leaf [.sub 1 35264 ⟨1,10⟩ 24,
      .sub 1 35264 ⟨21,0⟩ 24,
      .sub 1 1022656 ⟨1,0⟩ (-24),
      .sub 1 44992 ⟨1,0⟩ 72,
      .sub 1 1844672 ⟨1,0⟩ 24,
      .sub 1 49856 ⟨1,0⟩ 72,
      .sub 1 49856 ⟨25,0⟩ 24])
    (.leaf [.sub 1 1856 ⟨10,0⟩ 48,
      .sub 1 57536 ⟨10,0⟩ 72,
      .sub 1 2358976 ⟨10,0⟩ 24,
      .sub 1 76096 ⟨10,0⟩ 72,
      .sub 1 76096 ⟨142,0⟩ 24,
      .sub 1 79808 ⟨10,0⟩ 24,
      .sub 1 81344 ⟨12,0⟩ 24])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 97088 ⟨12,0⟩ 24,
      .sub 1 11136 ⟨10,0⟩ 24,
      .sub 1 345216 ⟨10,0⟩ 48,
      .sub 1 341120 ⟨12,0⟩ 24,
      .sub 1 18560 ⟨10,0⟩ 24,
      .sub 1 760960 ⟨10,0⟩ 48])
    (.leaf [.sub 1 760960 ⟨142,0⟩ 24,
      .sub 1 970880 ⟨12,0⟩ 24,
      .sub 1 537472 ⟨1,0⟩ 48,
      .sub 1 31616 ⟨1,0⟩ 24,
      .sub 1 1296256 ⟨1,0⟩ 48,
      .sub 1 1296256 ⟨25,0⟩ 24,
      .sub 1 2114944 ⟨12,0⟩ 24]))
    (.branch
    (.leaf [.sub 1 41344 ⟨1,0⟩ 24,
      .sub 1 1529728 ⟨1,0⟩ 48,
      .sub 1 70528 ⟨1,10⟩ 24,
      .sub 1 70528 ⟨21,0⟩ 24,
      .sub 1 2045312 ⟨1,0⟩ (-48),
      .sub 1 2891648 ⟨285,0⟩ 24,
      .sub 1 89984 ⟨1,0⟩ 24])
    (.leaf [.sub 1 3689344 ⟨1,0⟩ 48,
      .sub 1 3689344 ⟨25,0⟩ 24,
      .sub 1 99712 ⟨1,0⟩ 24,
      .sub 1 115072 ⟨10,0⟩ 24,
      .sub 1 4717952 ⟨10,0⟩ 48,
      .sub 1 4717952 ⟨142,0⟩ 24,
      .sub 1 152192 ⟨10,0⟩ 24])))
    (.branch
    (.branch
    (.leaf [.sub 1 159616 ⟨10,0⟩ 48,
      .sub 1 6019456 ⟨12,0⟩ 24,
      .sub 2 304 ⟨1,0⟩ 24,
      .sub 2 368 ⟨4,0⟩ 24,
      .sub 2 2208 ⟨4,0⟩ 24,
      .sub 2 3680 ⟨4,0⟩ 24])
    (.leaf [.sub 2 4256 ⟨1,0⟩ 24,
      .sub 2 6688 ⟨1,0⟩ 24,
      .sub 2 608 ⟨1,0⟩ 96,
      .sub 2 18848 ⟨1,0⟩ 24,
      .sub 2 22496 ⟨1,0⟩ 24,
      .sub 2 736 ⟨4,0⟩ 96,
      .sub 2 22816 ⟨4,0⟩ 24]))
    (.branch
    (.leaf [.sub 2 30176 ⟨4,0⟩ 24,
      .sub 2 992 ⟨2,0⟩ 24,
      .sub 2 4416 ⟨4,0⟩ 72,
      .sub 2 136896 ⟨4,0⟩ 24,
      .sub 2 5952 ⟨2,0⟩ 24,
      .sub 2 7360 ⟨4,0⟩ 72,
      .sub 2 301760 ⟨4,0⟩ 24])
    (.leaf [.sub 2 8512 ⟨1,0⟩ 72,
      .sub 2 314944 ⟨1,0⟩ 24,
      .sub 2 13376 ⟨1,0⟩ 72,
      .sub 2 414656 ⟨1,0⟩ 24,
      .sub 2 21824 ⟨2,0⟩ 24,
      .sub 2 1216 ⟨1,0⟩ 48,
      .sub 2 27968 ⟨1,4⟩ 24]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 2 27968 ⟨9,0⟩ 24,
      .sub 2 37696 ⟨1,0⟩ 72,
      .sub 2 37696 ⟨5,0⟩ 24,
      .sub 2 1394752 ⟨1,0⟩ 24,
      .sub 2 44992 ⟨1,0⟩ 72,
      .sub 2 57152 ⟨1,0⟩ 24])
    (.leaf [.sub 2 1472 ⟨4,0⟩ 48,
      .sub 2 45632 ⟨4,0⟩ 72,
      .sub 2 45632 ⟨14,0⟩ 24,
      .sub 2 1870912 ⟨4,0⟩ 24,
      .sub 2 60352 ⟨4,0⟩ 72,
      .sub 2 63296 ⟨4,0⟩ 24,
      .sub 2 73408 ⟨2,0⟩ 24]))
    (.branch
    (.leaf [.sub 2 81344 ⟨2,0⟩ 24,
      .sub 2 130944 ⟨2,0⟩ 24,
      .sub 2 8832 ⟨4,0⟩ 24,
      .sub 2 273792 ⟨4,0⟩ 48,
      .sub 2 273792 ⟨14,0⟩ 24,
      .sub 2 440448 ⟨2,0⟩ 24,
      .sub 2 14720 ⟨4,0⟩ 24])
    (.leaf [.sub 2 603520 ⟨4,0⟩ 48,
      .sub 2 17024 ⟨1,0⟩ 24,
      .sub 2 629888 ⟨1,0⟩ 48,
      .sub 2 26752 ⟨1,0⟩ 24,
      .sub 2 829312 ⟨1,0⟩ 48,
      .sub 2 829312 ⟨5,0⟩ 24,
      .sub 2 1789568 ⟨2,0⟩ 24])))
    (.branch
    (.branch
    (.leaf [.sub 2 55936 ⟨1,4⟩ 24,
      .sub 2 55936 ⟨9,0⟩ 24,
      .sub 2 1734016 ⟨29,0⟩ 24,
      .sub 2 75392 ⟨1,0⟩ 24,
      .sub 2 2789504 ⟨1,0⟩ 48,
      .sub 2 2789504 ⟨5,0⟩ 24,
      .sub 2 89984 ⟨1,0⟩ 24])
    (.leaf [.sub 2 114304 ⟨1,0⟩ 48,
      .sub 2 91264 ⟨4,0⟩ 24,
      .sub 2 3741824 ⟨4,0⟩ 48,
      .sub 2 3741824 ⟨14,0⟩ 24,
      .sub 2 120704 ⟨4,0⟩ 24,
      .sub 2 126592 ⟨4,0⟩ 48,
      .sub 2 6019456 ⟨2,0⟩ 24]))
    (.branch
    (.leaf [.sub 3 60019328 ⟨1,384⟩ 24,
      .sub 3 60019328 ⟨769,0⟩ 24,
      .sub 3 2460792448 ⟨10009,0⟩ (-24),
      .sub 3 66507904 ⟨285,4⟩ 24,
      .sub 3 66507904 ⟨1429,0⟩ 24,
      .sub 3 84854912 ⟨1,34⟩ 24,
      .sub 3 84854912 ⟨1,4⟩ 24])
    (.leaf [.sub 3 84854912 ⟨25,4⟩ 24,
      .sub 3 84854912 ⟨9,0⟩ 24,
      .sub 3 84854912 ⟨129,0⟩ 24,
      .sub 3 84854912 ⟨69,0⟩ 24,
      .sub 3 84854912 ⟨909,0⟩ 24,
      .sub 3 106990976 ⟨285,0⟩ 24,
      .sub 3 129515392 ⟨384,0⟩ 24]))))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 844192 ⟨4,0⟩ ⟨20,0⟩ 24,
      .drop 1 36704 ⟨20,0⟩ 24,
      .split2 772768 ⟨38,0⟩ ⟨1,0⟩ 24,
      .drop 0 40672 ⟨38,0⟩ 24,
      .split2 1407776 ⟨10,0⟩ ⟨90,0⟩ 24,
      .drop 2 48544 ⟨90,0⟩ 24])
    (.leaf [.split2 19708864 ⟨10,0⟩ ⟨90,0⟩ 24,
      .drop 2 679616 ⟨90,0⟩ 24,
      .split2 17000896 ⟨38,0⟩ ⟨1,0⟩ 24,
      .drop 0 894784 ⟨38,0⟩ 24,
      .split2 48963136 ⟨4,0⟩ ⟨230,0⟩ 24,
      .drop 2 1688384 ⟨4,0⟩ 24,
      .drop 1 2128832 ⟨230,0⟩ 24]))
    (.branch
    (.leaf [.split2 69223744 ⟨4,0⟩ ⟨20,0⟩ 48,
      .drop 1 3009728 ⟨20,0⟩ 48,
      .split2 3009728 ⟨6,0⟩ ⟨38,0⟩ 12,
      .split2 3009728 ⟨90,0⟩ ⟨2,0⟩ 12,
      .split2 2007488576 ⟨4,0⟩ ⟨3002,0⟩ 24,
      .drop 2 69223744 ⟨4,0⟩ 24,
      .drop 1 87282112 ⟨3002,0⟩ 24])
    (.leaf [.split2 1658360128 ⟨10,0⟩ ⟨545,0⟩ 24,
      .drop 0 87282112 ⟨10,0⟩ 24,
      .drop 2 57184832 ⟨545,0⟩ 24,
      .split2 1315251136 ⟨1364,0⟩ ⟨1,0⟩ 24,
      .drop 0 69223744 ⟨1364,0⟩ 24,
      .drop 1 57184832 ⟨1,0⟩ 24,
      .split2 32079296 ⟨14,0⟩ ⟨13,0⟩ 24])))
    (.branch
    (.branch
    (.leaf [.drop 0 1688384 ⟨14,0⟩ 24,
      .drop 1 1394752 ⟨13,0⟩ 24,
      .split2 35547328 ⟨194,0⟩ ⟨1,0⟩ 24,
      .drop 0 1870912 ⟨194,0⟩ 24,
      .drop 1 1545536 ⟨1,0⟩ 24,
      .split2 57184832 ⟨2,0⟩ ⟨25,0⟩ 24])
    (.leaf [.drop 0 3009728 ⟨2,0⟩ 24,
      .split2 57184832 ⟨38,0⟩ ⟨1,0⟩ 24,
      .drop 0 3009728 ⟨38,0⟩ 24,
      .split2 44820544 ⟨428,0⟩ ⟨1,0⟩ 24,
      .drop 0 2358976 ⟨428,0⟩ 24,
      .drop 2 1545536 ⟨1,0⟩ 24,
      .split2 53495488 ⟨10,0⟩ ⟨181,0⟩ 24]))
    (.branch
    (.leaf [.drop 0 2815552 ⟨10,0⟩ 24,
      .drop 2 1844672 ⟨181,0⟩ 24,
      .split2 87282112 ⟨142,0⟩ ⟨6,0⟩ 24,
      .drop 2 3009728 ⟨6,0⟩ 24,
      .split2 87282112 ⟨12,0⟩ ⟨76,0⟩ 24,
      .drop 2 3009728 ⟨12,0⟩ 24,
      .split2 64757696 ⟨76,0⟩ ⟨64,0⟩ 24])
    (.leaf [.drop 1 2815552 ⟨76,0⟩ 24,
      .drop 2 2233024 ⟨64,0⟩ 24,
      .split2 28702528 ⟨4,0⟩ ⟨20,0⟩ 24,
      .drop 1 1247936 ⟨20,0⟩ 24,
      .split2 20091968 ⟨38,0⟩ ⟨1,0⟩ 24,
      .drop 0 1057472 ⟨38,0⟩ 24,
      .split2 14077760 ⟨10,0⟩ ⟨90,0⟩ 24]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.drop 2 485440 ⟨90,0⟩ 24,
      .split2 5065152 ⟨4,0⟩ ⟨20,0⟩ 24,
      .drop 1 220224 ⟨20,0⟩ 24,
      .split2 197088640 ⟨10,0⟩ ⟨90,0⟩ 24,
      .drop 2 6796160 ⟨90,0⟩ 24,
      .split2 872821120 ⟨10,0⟩ ⟨90,0⟩ 24])
    (.leaf [.drop 2 30097280 ⟨90,0⟩ 24,
      .split2 647576960 ⟨10,0⟩ ⟨454,0⟩ 24,
      .drop 1 28155520 ⟨10,0⟩ 24,
      .drop 2 22330240 ⟨454,0⟩ 24,
      .split2 748936832 ⟨10,0⟩ ⟨181,0⟩ 24,
      .drop 0 39417728 ⟨10,0⟩ 24,
      .drop 2 25825408 ⟨181,0⟩ 24]))
    (.branch
    (.leaf [.split2 1221949568 ⟨10,0⟩ ⟨90,0⟩ 24,
      .drop 2 42136192 ⟨90,0⟩ 24,
      .split2 924230528 ⟨14,0⟩ ⟨25,0⟩ 24,
      .drop 0 48643712 ⟨14,0⟩ 24,
      .drop 1 40183936 ⟨25,0⟩ 24,
      .split2 1486805632 ⟨2,0⟩ ⟨25,0⟩ 12,
      .drop 0 78252928 ⟨2,0⟩ 12])
    (.leaf [.split2 1486805632 ⟨12,0⟩ ⟨5,0⟩ 12,
      .drop 0 78252928 ⟨12,0⟩ 12,
      .split2 2353607296 ⟨4,0⟩ ⟨20,0⟩ 24,
      .drop 1 102330752 ⟨20,0⟩ 24,
      .split2 1090696064 ⟨4,0⟩ ⟨41,0⟩ 24,
      .drop 0 57405056 ⟨4,0⟩ 24,
      .drop 1 47421568 ⟨41,0⟩ 24])))
    (.branch
    (.branch
    (.leaf [.split2 4014977152 ⟨4,0⟩ ⟨230,0⟩ 4,
      .drop 2 138447488 ⟨4,0⟩ 4,
      .drop 1 174564224 ⟨230,0⟩ 4,
      .split2 4014977152 ⟨34,0⟩ ⟨32,0⟩ 12,
      .drop 2 138447488 ⟨34,0⟩ 12,
      .drop 1 174564224 ⟨32,0⟩ 12,
      .split2 4014977152 ⟨76,0⟩ ⟨14,0⟩ 8])
    (.leaf [.drop 1 174564224 ⟨76,0⟩ 8,
      .drop 2 138447488 ⟨14,0⟩ 8,
      .split2 4014977152 ⟨4,0⟩ ⟨3002,0⟩ 24,
      .drop 2 138447488 ⟨4,0⟩ 24,
      .drop 1 174564224 ⟨3002,0⟩ 24,
      .split2 4014977152 ⟨10,0⟩ ⟨1364,0⟩ 4,
      .drop 1 174564224 ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.drop 2 138447488 ⟨1364,0⟩ 4,
      .split2 4014977152 ⟨76,0⟩ ⟨194,0⟩ 16,
      .drop 1 174564224 ⟨76,0⟩ 16,
      .drop 2 138447488 ⟨194,0⟩ 16,
      .split2 4014977152 ⟨64,0⟩ ⟨230,0⟩ 4,
      .drop 2 138447488 ⟨64,0⟩ 4,
      .drop 1 174564224 ⟨230,0⟩ 4])
    (.leaf [.split2 3316720256 ⟨10,0⟩ ⟨545,0⟩ 16,
      .drop 0 174564224 ⟨10,0⟩ 16,
      .drop 2 114369664 ⟨545,0⟩ 16,
      .split2 3316720256 ⟨230,0⟩ ⟨25,0⟩ 16,
      .drop 0 174564224 ⟨230,0⟩ 16,
      .drop 2 114369664 ⟨25,0⟩ 16,
      .split2 3316720256 ⟨32,0⟩ ⟨181,0⟩ 8])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.drop 0 174564224 ⟨32,0⟩ 8,
      .drop 2 114369664 ⟨181,0⟩ 8,
      .split2 3316720256 ⟨428,0⟩ ⟨13,0⟩ 4,
      .drop 0 174564224 ⟨428,0⟩ 4,
      .drop 2 114369664 ⟨13,0⟩ 4,
      .split2 3316720256 ⟨142,0⟩ ⟨41,0⟩ 4])
    (.leaf [.drop 0 174564224 ⟨142,0⟩ 4,
      .drop 2 114369664 ⟨41,0⟩ 4,
      .split2 2630502272 ⟨4,0⟩ ⟨545,0⟩ 4,
      .drop 0 138447488 ⟨4,0⟩ 4,
      .drop 1 114369664 ⟨545,0⟩ 4,
      .split2 2630502272 ⟨14,0⟩ ⟨181,0⟩ 16,
      .drop 0 138447488 ⟨14,0⟩ 16]))
    (.branch
    (.leaf [.drop 1 114369664 ⟨181,0⟩ 16,
      .split2 2630502272 ⟨1364,0⟩ ⟨1,0⟩ 20,
      .drop 0 138447488 ⟨1364,0⟩ 20,
      .drop 1 114369664 ⟨1,0⟩ 20,
      .split2 2630502272 ⟨64,0⟩ ⟨41,0⟩ 4,
      .drop 0 138447488 ⟨64,0⟩ 4,
      .drop 1 114369664 ⟨41,0⟩ 4])
    (.leaf [.split3 2630502272 ⟨34,1⟩ ⟨25,4⟩ ⟨29,0⟩ 4,
      .split3 1860599168 ⟨10,1⟩ ⟨153,0⟩ ⟨29,10⟩ 8,
      .drop 1 80895616 ⟨1,10⟩ 12,
      .drop 1 80895616 ⟨153,0⟩ 12,
      .drop 4 50286464 ⟨29,10⟩ 24,
      .split3 1860599168 ⟨0,21⟩ ⟨769,0⟩ ⟨65,0⟩ 8,
      .drop 1 80895616 ⟨21,0⟩ 12])))
    (.branch
    (.branch
    (.leaf [.drop 1 80895616 ⟨65,0⟩ 12,
      .split3 1860599168 ⟨384,1⟩ ⟨21,0⟩ ⟨5,10⟩ 8,
      .drop 1 80895616 ⟨21,0⟩ 12,
      .drop 1 80895616 ⟨5,10⟩ 12,
      .split2 2630502272 ⟨4,0⟩ ⟨41,0⟩ 16,
      .drop 0 138447488 ⟨4,0⟩ 16,
      .drop 1 114369664 ⟨41,0⟩ 16])
    (.leaf [.split2 2630502272 ⟨34,0⟩ ⟨5,0⟩ 8,
      .drop 0 138447488 ⟨34,0⟩ 8,
      .drop 1 114369664 ⟨5,0⟩ 8,
      .split2 2630502272 ⟨194,0⟩ ⟨1,0⟩ 8,
      .drop 0 138447488 ⟨194,0⟩ 8,
      .drop 1 114369664 ⟨1,0⟩ 8,
      .split2 2630502272 ⟨64,0⟩ ⟨5,0⟩ 16]))
    (.branch
    (.leaf [.drop 0 138447488 ⟨64,0⟩ 16,
      .drop 1 114369664 ⟨5,0⟩ 16,
      .split3 2061745024 ⟨4,10⟩ ⟨164,0⟩ ⟨285,4⟩ 8,
      .drop 0 108512896 ⟨4,10⟩ 12,
      .drop 0 108512896 ⟨164,0⟩ 12,
      .split3 2061745024 ⟨0,54⟩ ⟨714,0⟩ ⟨329,0⟩ 8,
      .drop 0 108512896 ⟨54,0⟩ 12])
    (.leaf [.drop 0 108512896 ⟨714,0⟩ 12,
      .drop 5 50286464 ⟨329,0⟩ 24,
      .split3 2061745024 ⟨0,714⟩ ⟨2144,0⟩ ⟨1429,0⟩ 8,
      .drop 0 108512896 ⟨714,0⟩ 12,
      .drop 0 108512896 ⟨2144,0⟩ 12,
      .split2 3316720256 ⟨32,0⟩ ⟨25,0⟩ 4,
      .drop 0 174564224 ⟨32,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.drop 2 114369664 ⟨25,0⟩ 4,
      .split2 3316720256 ⟨428,0⟩ ⟨1,0⟩ 20,
      .drop 0 174564224 ⟨428,0⟩ 20,
      .drop 2 114369664 ⟨1,0⟩ 20,
      .split2 3316720256 ⟨10,2⟩ ⟨545,0⟩ 4,
      .drop 0 174564224 ⟨2,10⟩ 4])
    (.leaf [.drop 2 114369664 ⟨545,0⟩ 4,
      .split2 3316720256 ⟨142,0⟩ ⟨13,0⟩ 20,
      .drop 0 174564224 ⟨142,0⟩ 20,
      .drop 2 114369664 ⟨13,0⟩ 20,
      .split2 76284565888 ⟨384,0⟩ ⟨25,0⟩ 8,
      .drop 0 4014977152 ⟨384,0⟩ 8,
      .drop 1 3316720256 ⟨25,0⟩ 8]))
    (.branch
    (.leaf [.drop 2 114369664 ⟨25,0⟩ 4,
      .split2 76284565888 ⟨34,0⟩ ⟨285,0⟩ 8,
      .drop 0 4014977152 ⟨34,0⟩ 8,
      .drop 2 138447488 ⟨34,0⟩ 4,
      .drop 1 3316720256 ⟨285,0⟩ 8,
      .split2 76284565888 ⟨10,0⟩ ⟨909,0⟩ 8,
      .drop 0 4014977152 ⟨10,0⟩ 8])
    (.leaf [.drop 1 174564224 ⟨10,0⟩ 4,
      .drop 2 2630502272 ⟨909,0⟩ 8,
      .split2 4014977152 ⟨10,0⟩ ⟨454,0⟩ 24,
      .drop 1 174564224 ⟨10,0⟩ 24,
      .drop 2 138447488 ⟨454,0⟩ 24,
      .split2 442023296 ⟨38,0⟩ ⟨1,0⟩ 24,
      .drop 0 23264384 ⟨38,0⟩ 24])))
    (.branch
    (.branch
    (.leaf [.split2 1258066304 ⟨2,0⟩ ⟨25,0⟩ 12,
      .drop 0 66214016 ⟨2,0⟩ 12,
      .split2 1258066304 ⟨12,0⟩ ⟨5,0⟩ 12,
      .drop 0 66214016 ⟨12,0⟩ 12,
      .split2 986051968 ⟨428,0⟩ ⟨1,0⟩ 24,
      .drop 0 51897472 ⟨428,0⟩ 24,
      .drop 2 34001792 ⟨1,0⟩ 24])
    (.leaf [.split2 293778816 ⟨76,0⟩ ⟨14,0⟩ 24,
      .drop 1 12772992 ⟨76,0⟩ 24,
      .drop 2 10130304 ⟨14,0⟩ 24,
      .split2 415342464 ⟨6,0⟩ ⟨14,0⟩ 12,
      .drop 1 18058368 ⟨6,0⟩ 12,
      .split2 415342464 ⟨34,0⟩ ⟨2,0⟩ 12,
      .drop 1 18058368 ⟨2,0⟩ 12]))
    (.branch
    (.leaf [.split2 172215168 ⟨4,0⟩ ⟨20,0⟩ 24,
      .drop 1 7487616 ⟨20,0⟩ 24,
      .split3 145186754432 ⟨0,9⟩ ⟨129,0⟩ ⟨769,0⟩ 8,
      .drop 2 5006439808 ⟨9,0⟩ 12,
      .drop 2 5006439808 ⟨129,0⟩ 12,
      .drop 5 3541140352 ⟨769,0⟩ 24,
      .split3 145186754432 ⟨0,9⟩ ⟨1429,0⟩ ⟨69,0⟩ 8])
    (.leaf [.drop 2 5006439808 ⟨9,0⟩ 12,
      .drop 4 3923966336 ⟨1429,0⟩ 24,
      .drop 2 5006439808 ⟨69,0⟩ 12,
      .split3 145186754432 ⟨384,1⟩ ⟨1,4⟩ ⟨129,0⟩ 8,
      .drop 5 3541140352 ⟨1,384⟩ 24,
      .drop 2 5006439808 ⟨1,4⟩ 12,
      .drop 2 5006439808 ⟨129,0⟩ 12])))))))

def checkStar : Bool := pass (meld original (totals budget))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem arithmetic : checkStar = true := by decide +kernel

theorem scalar {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  have z := pass_sound h.pos g (meld original (totals budget)) arithmetic
  have e := totals_ok h g budget
  rw [rowVal_meld,original,tabulate_sound] at z
  have e0 : ∀ k : ℕ → ℝ, eval f k factor = 12 := by
    intro k
    simp [eval,factor,ang_nil,wave_zero,mag_one]
  rw [e0,e0] at z
  norm_num [Complex.mul_re] at z
  linarith

end PortStar

namespace PortStar

def par (v : Fin 16 → ℝ) : ℕ → ℝ
  | 2 => v 0
  | 3 => v 1
  | 5 => v 2
  | 7 => v 3
  | 11 => v 4
  | 13 => v 5
  | 17 => v 6
  | 19 => v 7
  | 23 => v 8
  | 29 => v 9
  | 31 => v 10
  | 37 => v 11
  | 41 => v 12
  | 43 => v 13
  | 47 => v 14
  | 53 => v 15
  | 59 => 1-v 10
  | _ => 0

def phaseAt (θ : Fin 6 → ℝ) : ℕ → ℝ
  | 2 => θ 0
  | 3 => θ 1
  | 5 => θ 2
  | 7 => θ 3
  | 11 => θ 4
  | 13 => θ 5
  | _ => 0

lemma phase_zero : phaseAt 0 = 0 := by
  funext r
  unfold phaseAt
  split <;> rfl

lemma a2 (v : Fin 16 → ℝ) : mag (par v) 2 = v 0 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a3 (v : Fin 16 → ℝ) : mag (par v) 3 = v 1 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a5 (v : Fin 16 → ℝ) : mag (par v) 5 = v 2 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a7 (v : Fin 16 → ℝ) : mag (par v) 7 = v 3 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a11 (v : Fin 16 → ℝ) : mag (par v) 11 = v 4 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a13 (v : Fin 16 → ℝ) : mag (par v) 13 = v 5 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a17 (v : Fin 16 → ℝ) : mag (par v) 17 = v 6 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a19 (v : Fin 16 → ℝ) : mag (par v) 19 = v 7 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a23 (v : Fin 16 → ℝ) : mag (par v) 23 = v 8 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a29 (v : Fin 16 → ℝ) : mag (par v) 29 = v 9 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a31 (v : Fin 16 → ℝ) : mag (par v) 31 = v 10 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a37 (v : Fin 16 → ℝ) : mag (par v) 37 = v 11 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a41 (v : Fin 16 → ℝ) : mag (par v) 41 = v 12 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a43 (v : Fin 16 → ℝ) : mag (par v) 43 = v 13 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a47 (v : Fin 16 → ℝ) : mag (par v) 47 = v 14 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a53 (v : Fin 16 → ℝ) : mag (par v) 53 = v 15 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a59 (v : Fin 16 → ℝ) : mag (par v) 59 = 1-v 10 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma z2 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 2 = θ 0 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z3 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 3 = θ 1 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z5 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 5 = θ 2 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z7 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 7 = θ 3 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z11 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 11 = θ 4 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z13 (θ : Fin 6 → ℝ) : argF (phaseAt θ) 13 = θ 5 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl

lemma e6 (v : Fin 16 → ℝ) : mag (par v) 6 = v 0 * v 1 := by
  rw [show 6 = 2*3 by rfl,mag_mul,a2,a3]
lemma e10 (v : Fin 16 → ℝ) : mag (par v) 10 = v 0 * v 2 := by
  rw [show 10 = 2*5 by rfl,mag_mul,a2,a5]
lemma e14 (v : Fin 16 → ℝ) : mag (par v) 14 = v 0 * v 3 := by
  rw [show 14 = 2*7 by rfl,mag_mul,a2,a7]
lemma e22 (v : Fin 16 → ℝ) : mag (par v) 22 = v 0 * v 4 := by
  rw [show 22 = 2*11 by rfl,mag_mul,a2,a11]
lemma e26 (v : Fin 16 → ℝ) : mag (par v) 26 = v 0 * v 5 := by
  rw [show 26 = 2*13 by rfl,mag_mul,a2,a13]
lemma e34 (v : Fin 16 → ℝ) : mag (par v) 34 = v 0 * v 6 := by
  rw [show 34 = 2*17 by rfl,mag_mul,a2,a17]
lemma e38 (v : Fin 16 → ℝ) : mag (par v) 38 = v 0 * v 7 := by
  rw [show 38 = 2*19 by rfl,mag_mul,a2,a19]
lemma e46 (v : Fin 16 → ℝ) : mag (par v) 46 = v 0 * v 8 := by
  rw [show 46 = 2*23 by rfl,mag_mul,a2,a23]
lemma e58 (v : Fin 16 → ℝ) : mag (par v) 58 = v 0 * v 9 := by
  rw [show 58 = 2*29 by rfl,mag_mul,a2,a29]
lemma e62 (v : Fin 16 → ℝ) : mag (par v) 62 = v 0 * v 10 := by
  rw [show 62 = 2*31 by rfl,mag_mul,a2,a31]
lemma e74 (v : Fin 16 → ℝ) : mag (par v) 74 = v 0 * v 11 := by
  rw [show 74 = 2*37 by rfl,mag_mul,a2,a37]
lemma e82 (v : Fin 16 → ℝ) : mag (par v) 82 = v 0 * v 12 := by
  rw [show 82 = 2*41 by rfl,mag_mul,a2,a41]

theorem admissible (v : Fin 16 → ℝ) (hp : ∀ i, 0 ≤ v i)
    (h7 : v 7 ≤ 1/2) (h8 : v 8 ≤ 1/2) (h9 : v 9 ≤ 1/2)
    (h10 : v 10 ≤ 1) (h11 : v 11 ≤ 1) (h12 : v 12 ≤ 1)
    (h1 : v 1 * v 2 = v 13 + (v 7)^2)
    (h2 : v 3 * v 4 = v 14 + (v 8)^2)
    (h3 : v 5 * v 6 = v 15 + (v 9)^2) : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact sub_nonneg.mpr h10 | exact le_rfl
  · intro i
    rcases i with _|⟨_|⟨_|i⟩⟩
    · change mag (par v) (3*5) = mag (par v) 43 + mag (par v) (19*19)
      rw [mag_mul,mag_mul,a3,a5,a19,a43,← sq,h1]
    · change mag (par v) (7*11) = mag (par v) 47 + mag (par v) (23*23)
      rw [mag_mul,mag_mul,a7,a11,a23,a47,← sq,h2]
    · change mag (par v) (13*17) = mag (par v) 53 + mag (par v) (29*29)
      rw [mag_mul,mag_mul,a13,a17,a29,a53,← sq,h3]
    · change mag (par v) 1 = mag (par v) 31 + mag (par v) 59
      rw [mag_one,a31,a59]; ring
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩
    · change ((2:ℕ):ℝ) * mag (par v) 19 ≤ 1
      rw [a19]; push_cast; linarith
    · change ((2:ℕ):ℝ) * mag (par v) 23 ≤ 1
      rw [a23]; push_cast; linarith
    · change ((2:ℕ):ℝ) * mag (par v) 29 ≤ 1
      rw [a29]; push_cast; linarith
    · change ((1:ℕ):ℝ) * mag (par v) 31 ≤ 1
      simpa [a31] using h10
    · change ((1:ℕ):ℝ) * mag (par v) 37 ≤ 1
      simpa [a37] using h11
    · change ((1:ℕ):ℝ) * mag (par v) 41 ≤ 1
      simpa [a41] using h12

end PortStar

namespace PortStar
open Matrix
open scoped Matrix

def small (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X : ℂ := v 0
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
    X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
        else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  fun i j => if i=j then 1+X*(1+d i) else if j=i+1 then e θ i
    else if i=j+1 then e (-θ) j else 0

def outerCol (x : ℂ) : Matrix (Fin 6) (Fin 1) ℂ := fun _ _ => x
def outerRow (x : ℂ) : Matrix (Fin 1) (Fin 6) ℂ := fun _ _ => x
def pivot (x : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => x

set_option maxHeartbeats 0 in
lemma val_det (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    value (par v) (phaseAt θ) target =
    (fromBlocks (small v θ) (outerCol (v 0)) (outerRow (v 0)) (pivot (1+3*(v 0:ℂ)))).det := by
  let e : Fin 6 ⊕ Fin 1 ≃ Fin 7 := finSumFinEquiv
  rw [target,value_det,← Matrix.det_submatrix_equiv_self e]
  apply congrArg Matrix.det
  ext i j : 1
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j
    · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨6,⟨0,0⟩,1⟩, ⟨82,⟨0,0⟩,1⟩] = 1+(v 0:ℂ)*(1+((v 1:ℂ)+(v 12:ℂ)))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e6,e82]; ring
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩, ⟨38,⟨1,0⟩,-1⟩] = (v 0:ℂ)*(1-(v 7:ℂ)*Complex.exp ((θ 0:ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e38,z2]; ring
    · rfl
    · rfl
    · rfl
    · change entryVal (par v) (phaseAt θ) [⟨82,⟨0,12⟩,1⟩] = (v 0:ℂ)*((v 12:ℂ)*Complex.exp (((-(θ 5):ℝ):ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e82,z13]; ring
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩, ⟨38,⟨0,1⟩,-1⟩] = (v 0:ℂ)*(1-(v 7:ℂ)*Complex.exp (((-(θ 0):ℝ):ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e38,z2]; ring
    · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨10,⟨0,0⟩,1⟩, ⟨62,⟨0,0⟩,1⟩] = 1+(v 0:ℂ)*(1+((v 2:ℂ)+(v 10:ℂ)))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e10,e62]; ring
    · change entryVal (par v) (phaseAt θ) [⟨62,⟨2,0⟩,1⟩] = (v 0:ℂ)*((v 10:ℂ)*Complex.exp ((θ 1:ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e62,z3]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · change entryVal (par v) (phaseAt θ) [⟨62,⟨0,2⟩,1⟩] = (v 0:ℂ)*((v 10:ℂ)*Complex.exp (((-(θ 1):ℝ):ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e62,z3]; ring
    · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨14,⟨0,0⟩,1⟩, ⟨62,⟨0,0⟩,1⟩] = 1+(v 0:ℂ)*(1+((v 3:ℂ)+(v 10:ℂ)))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e14,e62]; ring
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩, ⟨46,⟨4,0⟩,-1⟩] = (v 0:ℂ)*(1-(v 8:ℂ)*Complex.exp ((θ 2:ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e46,z5]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩, ⟨46,⟨0,4⟩,-1⟩] = (v 0:ℂ)*(1-(v 8:ℂ)*Complex.exp (((-(θ 2):ℝ):ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e46,z5]; ring
    · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨22,⟨0,0⟩,1⟩, ⟨74,⟨0,0⟩,1⟩] = 1+(v 0:ℂ)*(1+((v 4:ℂ)+(v 11:ℂ)))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e22,e74]; ring
    · change entryVal (par v) (phaseAt θ) [⟨74,⟨6,0⟩,1⟩] = (v 0:ℂ)*((v 11:ℂ)*Complex.exp ((θ 3:ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e74,z7]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · change entryVal (par v) (phaseAt θ) [⟨74,⟨0,6⟩,1⟩] = (v 0:ℂ)*((v 11:ℂ)*Complex.exp (((-(θ 3):ℝ):ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e74,z7]; ring
    · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨26,⟨0,0⟩,1⟩, ⟨74,⟨0,0⟩,1⟩] = 1+(v 0:ℂ)*(1+((v 5:ℂ)+(v 11:ℂ)))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e26,e74]; ring
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩, ⟨58,⟨10,0⟩,-1⟩] = (v 0:ℂ)*(1-(v 9:ℂ)*Complex.exp ((θ 4:ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e58,z11]; ring
    · change entryVal (par v) (phaseAt θ) [⟨82,⟨12,0⟩,1⟩] = (v 0:ℂ)*((v 12:ℂ)*Complex.exp ((θ 5:ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e82,z13]; ring
    · rfl
    · rfl
    · rfl
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩, ⟨58,⟨0,10⟩,-1⟩] = (v 0:ℂ)*(1-(v 9:ℂ)*Complex.exp (((-(θ 4):ℝ):ℂ)*Complex.I))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e58,z11]; ring
    · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,1⟩, ⟨34,⟨0,0⟩,1⟩, ⟨82,⟨0,0⟩,1⟩] = 1+(v 0:ℂ)*(1+((v 6:ℂ)+(v 12:ℂ)))
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2,e34,e82]; ring
  · fin_cases i <;> fin_cases j
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
  · fin_cases i; fin_cases j
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
    · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = (v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]
  · fin_cases i; fin_cases j
    · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨2,⟨0,0⟩,3⟩] = 1+3*(v 0:ℂ)
      norm_num [entryVal,eval,ang,arg_one,wave,mag_one,a2]

end PortStar

namespace PortStar
open Matrix
open scoped Matrix

def six (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j => small v θ i j - (v 0:ℂ)^2 / (1+3*(v 0:ℂ))

lemma border_det (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (h : 0 ≤ v 0) :
    (value (par v) (phaseAt θ) target).re = (1+3*v 0) * (six v θ).det.re := by
  let x : ℂ := v 0
  let y : ℂ := 1 + 3*x
  have hy : y ≠ 0 := by
    have r : 0 < 1+3*v 0 := by positivity
    have e : y = ((1+3*v 0:ℝ):ℂ) := by push_cast; rfl
    rw [e]
    exact_mod_cast r.ne'
  let inv : Invertible (pivot y) :=
    { invOf := pivot y⁻¹
      invOf_mul_self := by
        ext i j : 1
        have hij : i = j := Subsingleton.elim _ _
        simp [Matrix.mul_apply,pivot,Matrix.one_apply,hij,hy]
      mul_invOf_self := by
        ext i j : 1
        have hij : i = j := Subsingleton.elim _ _
        simp [Matrix.mul_apply,pivot,Matrix.one_apply,hij,hy] }
  have hs : small v θ - outerCol x * ⅟(pivot y) * outerRow x = six v θ := by
    ext i j : 1
    change (small v θ - outerCol x * pivot y⁻¹ * outerRow x) i j = small v θ i j - x^2/y
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_one]
    change small v θ i j - x * y⁻¹ * x = _
    ring
  rw [val_det]
  change (fromBlocks (small v θ) (outerCol x) (outerRow x) (pivot y)).det.re = _
  rw [Matrix.det_fromBlocks₂₂,hs,Matrix.det_fin_one]
  change (y * (six v θ).det).re = _
  norm_num [y,x,Complex.mul_re]

end PortStar

open PortStar

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro v θ hp h7 h8 h9 h10 h11 h12 h1 h2 h3
  have h := scalar (admissible v hp h7 h8 h9 h10 h11 h12 h1 h2 h3) (phaseAt θ)
  rw [← phase_zero, border_det v θ (hp 0), border_det v 0 (hp 0)] at h
  exact le_of_mul_le_mul_left h (show 0 < 1+3*v 0 by have := hp 0; positivity)
