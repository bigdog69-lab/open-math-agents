import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-
Magnetic determinant comparison for the bent four-center core.

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
Thanks to @nlhoahiep for the problem, to @mrjohnson27 and the
preceding reduction authors, and to @damred for this H1 statement.

A diagonal similarity removes the imaginary factors from the edge
coefficients. Expand the resulting ten by ten determinant and group
opposite phases. Use the two product identities and write the real
difference in terms of 1 - cos(w). Of the 1265 resulting coefficients,
40 are negative. Use 42 two-angle inequalities and 53 arithmetic-geometric
mean bounds, allowing different powers of the radius to cover a term.
The Lean kernel checks the entire expansion and every transfer.
No division by a real parameter is needed. This proves the matrix
inequality. The graph implication H2 is a separate step.
-/

noncomputable section

namespace BentPathFlux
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

end BentPathFlux

namespace BentPathFlux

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

end BentPathFlux

namespace BentPathFlux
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

end BentPathFlux

namespace BentPathFlux

def pathTable : Fin 10 → Fin 10 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], []],
    ![[], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨2,⟨0,0⟩,1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [⟨1,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [⟨2,⟨0,0⟩,-1⟩], []],
    ![[], [], [⟨2,⟨0,0⟩,1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨12,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩], [⟨28,⟨1,0⟩,-1⟩], [⟨68,⟨2,0⟩,-1⟩], [], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [], [⟨28,⟨0,1⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨20,⟨0,0⟩,1⟩, ⟨76,⟨0,0⟩,1⟩], [], [⟨116,⟨4,0⟩,1⟩], [], []],
    ![[], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨68,⟨0,2⟩,1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨52,⟨0,0⟩,1⟩, ⟨124,⟨0,0⟩,1⟩], [], [], [⟨164,⟨10,0⟩,-1⟩]],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [], [⟨116,⟨0,4⟩,-1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨92,⟨0,0⟩,1⟩, ⟨172,⟨0,0⟩,1⟩], [⟨212,⟨12,0⟩,-1⟩], []],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨212,⟨0,12⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨188,⟨0,0⟩,1⟩], [⟨2,⟨6,0⟩,1⟩]],
    ![[], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [⟨164,⟨0,10⟩,-1⟩], [], [⟨2,⟨0,6⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩]]]

def target : Expr := unfoldDet 10 pathTable
def factor : Term := ⟨1,nilNote,2⟩
def original : List Term := tabulate target factor

end BentPathFlux

namespace BentPathFlux

def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (1147,59,1681)
  | _ => (2021,61,2809)

def bound : ℕ → ℕ × ℕ × ℕ
  | 0 => (3,1,1)
  | 1 => (13,1,1)
  | 2 => (41,1,2)
  | 3 => (47,1,1)
  | 4 => (53,1,2)
  | 5 => (49,3,1)
  | 6 => (49,5,1)
  | 7 => (289,11,1)
  | 8 => (289,13,1)
  | 9 => (841,19,1)
  | 10 => (841,23,1)
  | 11 => (1681,31,1)
  | 12 => (1681,37,1)
  | 13 => (2809,43,1)
  | 14 => (2809,47,1)
  | 15 => (1681,1147,1)
  | _ => (2809,2021,1)

lemma bound_one (i : ℕ) : 1 ≤ (bound i).2.2 := by
  unfold bound
  split <;> decide

structure Valid (f : ℕ → ℝ) : Prop where
  pos : ∀ r, 0 ≤ f r
  eq : ∀ i, mag f (rule i).1 = mag f (rule i).2.1 + mag f (rule i).2.2
  le : ∀ i, ((bound i).2.2:ℝ) * mag f (bound i).1 ≤ mag f (bound i).2.1

/- A chain of elementary bounds witnesses a comparison between
   monomials. It never divides by a real parameter. -/
def follows (m n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => m == n
  | (i,r)::l => (m == r*(bound i).1) && follows (r*(bound i).2.1) n l

lemma follows_ok {f : ℕ → ℝ} (h : Valid f) {m n : ℕ} {l : List (ℕ × ℕ)}
    (a : follows m n l = true) : mag f m ≤ mag f n := by
  induction l generalizing m with
  | nil =>
    simp [follows] at a
    rw [a]
  | cons t l ih =>
    rcases t with ⟨i,r⟩
    simp only [follows,Bool.and_eq_true,beq_iff_eq] at a
    apply le_trans _ (ih a.2)
    rw [a.1,mag_mul,mag_mul]
    apply mul_le_mul_of_nonneg_left _ (mag_pos h.pos r)
    apply le_trans _ (h.le i)
    exact le_mul_of_one_le_left (mag_pos h.pos _) (by exact_mod_cast bound_one i)

lemma mean_bound {m x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : m*m ≤ x*y) : 2*m ≤ x+y := by
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  nlinarith only [h,sq_nonneg (x-y)]

inductive Move where
  | sub : ℕ → ℕ → Note → ℤ → Move
  | drop : ℕ → ℕ → Note → ℕ → Move
  | pair : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Note → ℕ → Move
  | split2 : ℕ → Note → Note → ℕ → Move

def term (m : ℕ) (w : Note) (c : ℤ) := pulse ⟨m,w,c⟩

def lines : Move → List Term
  | .sub i m w c =>
      meld (term (m*(rule i).1) w (-c))
        (meld (term (m*(rule i).2.1) w c) (term (m*(rule i).2.2) w c))
  | .drop i m w c =>
      meld (term (m*(bound i).1) w ((c:ℤ)*(bound i).2.2))
           (term (m*(bound i).2.1) w (-(c:ℤ)))
  | .pair m x y l w c =>
      if follows (m*m) (x*y) l then
        meld (term m w (2*(c:ℤ))) (meld (term x w (-(c:ℤ))) (term y w (-(c:ℤ))))
      else []
  | .split2 m w v c =>
      meld (term m (both w v) c)
        (meld (term m w (-2*(c:ℤ))) (term m v (-2*(c:ℤ))))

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
  | pair m x y l w c =>
      rw [lines]
      split
      · rename_i e
        have p := follows_ok h e
        rw [mag_mul,mag_mul] at p
        have k := mul_le_mul_of_nonneg_left
          (mean_bound (mag_pos h.pos x) (mag_pos h.pos y) p)
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (harm_nn g w))
        simp only [rowVal_meld,rowVal_term,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_ofNat]
        linarith only [k]
      · exact (le_refl 0 : (0:ℝ) ≤ 0)
  | split2 m w v c =>
      simp only [lines,rowVal_meld,rowVal_term,Int.cast_mul,Int.cast_natCast,Int.cast_neg,
        Int.cast_ofNat]
      have k := mul_le_mul_of_nonneg_left (harm_two g w v)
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

end BentPathFlux

namespace BentPathFlux

def budget : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 13568 ⟨12,0⟩ 4,
      .sub 0 3584 ⟨1,0⟩ 4,
      .sub 0 14848 ⟨4,0⟩ 4,
      .sub 0 162816 ⟨12,0⟩ 4,
      .sub 0 271360 ⟨12,0⟩ 4,
      .sub 0 596992 ⟨12,0⟩ 4,
      .sub 0 1031168 ⟨12,0⟩ 4])
    (.leaf [.sub 0 54272 ⟨12,0⟩ 16,
      .sub 0 178176 ⟨4,0⟩ 4,
      .sub 0 329728 ⟨1,0⟩ 4,
      .sub 0 14336 ⟨1,0⟩ 8,
      .sub 0 616448 ⟨1,0⟩ 4,
      .sub 0 673792 ⟨1,0⟩ 4,
      .sub 0 653312 ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 59392 ⟨4,0⟩ 8,
      .sub 0 2791424 ⟨4,0⟩ 4,
      .sub 0 3147776 ⟨64,0⟩ 4,
      .sub 0 3256320 ⟨12,0⟩ 4,
      .sub 0 12374016 ⟨12,0⟩ 4,
      .sub 0 651264 ⟨12,0⟩ 12,
      .sub 0 11939840 ⟨12,0⟩ 4])
    (.leaf [.sub 0 1085440 ⟨12,0⟩ 12,
      .sub 0 10637312 ⟨12,0⟩ 4,
      .sub 0 831488 ⟨9,0⟩ 4,
      .sub 0 45371392 ⟨12,0⟩ 4,
      .sub 0 2387968 ⟨12,0⟩ 12,
      .sub 0 4124672 ⟨12,0⟩ 12,
      .sub 0 217088 ⟨12,0⟩ 8])))
    (.branch
    (.branch
    (.leaf [.sub 0 712704 ⟨4,0⟩ 4,
      .sub 0 33497088 ⟨4,0⟩ 4,
      .sub 0 37773312 ⟨64,0⟩ 4,
      .sub 0 1318912 ⟨1,0⟩ 4,
      .sub 0 61988864 ⟨1,0⟩ 4,
      .sub 0 2465792 ⟨1,0⟩ 4,
      .sub 0 115892224 ⟨1,0⟩ 4])
    (.leaf [.sub 0 2695168 ⟨1,0⟩ 4,
      .sub 0 3039232 ⟨1,12⟩ 4,
      .sub 0 3039232 ⟨25,0⟩ 4,
      .sub 0 161079296 ⟨1,0⟩ (-4),
      .sub 0 2613248 ⟨4,0⟩ 4,
      .sub 0 122822656 ⟨4,0⟩ 4,
      .sub 0 138502144 ⟨64,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 11165696 ⟨4,0⟩ 8,
      .sub 0 12591104 ⟨64,0⟩ 8,
      .sub 0 13025280 ⟨12,0⟩ 8,
      .sub 0 49496064 ⟨12,0⟩ 8,
      .sub 0 2605056 ⟨12,0⟩ 4,
      .sub 0 47759360 ⟨12,0⟩ 8,
      .sub 0 42549248 ⟨12,0⟩ 8])
    (.leaf [.sub 0 156319744 ⟨9,0⟩ 4,
      .sub 0 176275456 ⟨129,0⟩ 4,
      .sub 0 181485568 ⟨12,0⟩ 8,
      .sub 0 9551872 ⟨12,0⟩ 4,
      .sub 0 133988352 ⟨4,0⟩ 4,
      .sub 0 151093248 ⟨64,0⟩ 4,
      .sub 0 491290624 ⟨4,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 554008576 ⟨64,0⟩ 4,
      .sub 1 10496 ⟨10,0⟩ 4,
      .sub 1 3584 ⟨1,0⟩ 4,
      .sub 1 8704 ⟨2,0⟩ 4,
      .sub 1 125952 ⟨10,0⟩ 4,
      .sub 1 209920 ⟨10,0⟩ 4,
      .sub 1 461824 ⟨10,0⟩ 4])
    (.leaf [.sub 1 797696 ⟨10,0⟩ 4,
      .sub 1 41984 ⟨10,0⟩ 16,
      .sub 1 174080 ⟨2,0⟩ 4,
      .sub 1 186368 ⟨1,0⟩ 4,
      .sub 1 444416 ⟨1,0⟩ 4,
      .sub 1 530432 ⟨1,0⟩ 4,
      .sub 1 14336 ⟨1,0⟩ 8]))
    (.branch
    (.leaf [.sub 1 661504 ⟨2,0⟩ 4,
      .sub 1 1288192 ⟨2,0⟩ 4,
      .sub 1 1427456 ⟨32,0⟩ 4,
      .sub 1 34816 ⟨2,0⟩ 8,
      .sub 1 2519040 ⟨10,0⟩ 4,
      .sub 1 9572352 ⟨10,0⟩ 4,
      .sub 1 503808 ⟨10,0⟩ 12])
    (.leaf [.sub 1 9236480 ⟨10,0⟩ 4,
      .sub 1 839680 ⟨10,0⟩ 12,
      .sub 1 8228864 ⟨10,0⟩ 4,
      .sub 1 487424 ⟨1,2⟩ 4,
      .sub 1 35098624 ⟨10,0⟩ 4,
      .sub 1 1847296 ⟨10,0⟩ 12,
      .sub 1 3190784 ⟨10,0⟩ 12])))
    (.branch
    (.branch
    (.leaf [.sub 1 167936 ⟨10,0⟩ 8,
      .sub 1 25763840 ⟨2,0⟩ 4,
      .sub 1 28549120 ⟨32,0⟩ 4,
      .sub 1 696320 ⟨2,0⟩ 4,
      .sub 1 27582464 ⟨1,0⟩ 4,
      .sub 1 745472 ⟨1,0⟩ 4,
      .sub 1 1777664 ⟨1,0⟩ 4])
    (.leaf [.sub 1 2121728 ⟨1,0⟩ 4,
      .sub 1 2351104 ⟨1,10⟩ 4,
      .sub 1 2351104 ⟨21,0⟩ 4,
      .sub 1 3383296 ⟨1,0⟩ 4,
      .sub 1 97902592 ⟨2,0⟩ 4,
      .sub 1 108486656 ⟨32,0⟩ 4,
      .sub 1 2646016 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 5152768 ⟨2,0⟩ 8,
      .sub 1 5709824 ⟨32,0⟩ 8,
      .sub 1 10076160 ⟨10,0⟩ 8,
      .sub 1 38289408 ⟨10,0⟩ 8,
      .sub 1 36945920 ⟨10,0⟩ 8,
      .sub 1 3358720 ⟨10,0⟩ 4,
      .sub 1 32915456 ⟨10,0⟩ 8])
    (.leaf [.sub 1 72138752 ⟨1,2⟩ 4,
      .sub 1 79937536 ⟨1,32⟩ 4,
      .sub 1 140394496 ⟨10,0⟩ 8,
      .sub 1 12763136 ⟨10,0⟩ 4,
      .sub 1 103055360 ⟨2,0⟩ 4,
      .sub 1 114196480 ⟨32,0⟩ 4,
      .sub 1 391610368 ⟨2,0⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 433946624 ⟨32,0⟩ 4,
      .split2 356864 ⟨0,6⟩ ⟨32,0⟩ 4,
      .split2 786944 ⟨12,0⟩ ⟨34,0⟩ 4,
      .split2 121856 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 207872 ⟨6,0⟩ ⟨9,0⟩ 4,
      .split2 9443328 ⟨6,0⟩ ⟨64,0⟩ 4,
      .split2 7137280 ⟨0,6⟩ ⟨32,0⟩ 4])
    (.leaf [.split2 289773568 ⟨6,10⟩ ⟨9,2⟩ 4,
      .split2 374585344 ⟨12,0⟩ ⟨69,2⟩ 4,
      .split2 34625536 ⟨6,0⟩ ⟨64,0⟩ 4,
      .split2 40921088 ⟨90,0⟩ ⟨4,0⟩ 4,
      .split2 27121664 ⟨0,6⟩ ⟨32,0⟩ 4,
      .split2 32831488 ⟨10,6⟩ ⟨2,0⟩ 4,
      .split2 61380608 ⟨10,0⟩ ⟨2,6⟩ 4]))
    (.branch
    (.leaf [.split2 75655168 ⟨10,90⟩ ⟨2,0⟩ 4,
      .split2 97581056 ⟨90,0⟩ ⟨4,0⟩ 4,
      .split2 129058816 ⟨6,10⟩ ⟨64,0⟩ 4,
      .split2 10809344 ⟨6,0⟩ ⟨9,0⟩ 4,
      .split2 11210752 ⟨6,0⟩ ⟨1,2⟩ 4,
      .split2 20959232 ⟨6,0⟩ ⟨1,2⟩ 4,
      .split2 25833472 ⟨90,0⟩ ⟨1,2⟩ 4])
    (.leaf [.split2 25776128 ⟨34,0⟩ ⟨1,0⟩ 4,
      .split2 34091008 ⟨34,10⟩ ⟨1,0⟩ 4,
      .split2 82792448 ⟨10,0⟩ ⟨2,34⟩ 4,
      .split2 107024384 ⟨0,4⟩ ⟨2,90⟩ 4,
      .split2 491053056 ⟨6,0⟩ ⟨64,0⟩ 4,
      .split2 1170972672 ⟨6,0⟩ ⟨64,0⟩ 4,
      .split2 1548705792 ⟨6,10⟩ ⟨64,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 656629760 ⟨0,6⟩ ⟨32,0⟩ 4,
      .split2 1227612160 ⟨0,6⟩ ⟨32,0⟩ 4,
      .split2 1513103360 ⟨10,0⟩ ⟨2,90⟩ 4,
      .split2 1159094272 ⟨6,10⟩ ⟨9,2⟩ 4,
      .split2 1159094272 ⟨4,0⟩ ⟨13,32⟩ 4,
      .split2 1498341376 ⟨6,2⟩ ⟨129,0⟩ 4,
      .split2 1498341376 ⟨0,2⟩ ⟨909,0⟩ 4])
    (.leaf [.split2 1800527872 ⟨6,0⟩ ⟨64,0⟩ 4,
      .split2 4293566464 ⟨6,0⟩ ⟨64,0⟩ 4,
      .split2 5678587904 ⟨12,0⟩ ⟨34,10⟩ 4,
      .split2 3638829056 ⟨12,0⟩ ⟨34,0⟩ 4,
      .split2 2495193088 ⟨0,6⟩ ⟨32,0⟩ 4,
      .split2 4664926208 ⟨0,6⟩ ⟨32,0⟩ 4,
      .split2 5749792768 ⟨10,90⟩ ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.split2 4801961984 ⟨0,6⟩ ⟨32,0⟩ 4,
      .pair 356864 7936 295936 [(11,75759616)] ⟨6,0⟩ 4,
      .drop 4 14848 ⟨34,0⟩ 4,
      .pair 786944 13568 1031168 [(9,736362496)] ⟨12,0⟩ 4,
      .pair 121856 3584 186368 [(8,51380224)] ⟨1,0⟩ 4,
      .pair 121856 8704 174080 [(6,303038464)] ⟨2,6⟩ 4,
      .pair 207872 50176 861184 [] ⟨6,0⟩ 4])
    (.leaf [.pair 9443328 132096 10334208 [(13,31746686976)] ⟨6,0⟩ 4,
      .pair 7137280 158720 5918720 [(11,30303846400)] ⟨6,0⟩ 4,
      .pair 289773568 4996096 459640832 [(10,99843900964864)] ⟨13,32⟩ 2,
      .pair 289773568 10496 757055488 [(10,99843900964864),(8,7946054402048),(1,7946054402048)] ⟨6,10⟩ 4,
      .drop 2 7067648 ⟨9,2⟩ 4,
      .drop 4 7067648 ⟨69,2⟩ 4,
      .pair 374585344 2659328 1192030208 [(9,166842068893696)] ⟨12,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.pair 34625536 484352 37892096 [(13,426816569344)] ⟨6,0⟩ 4,
      .drop 4 772096 ⟨4,0⟩ 4,
      .pair 40921088 705536 53620736 [(9,1991124189184)] ⟨90,0⟩ 4,
      .pair 27121664 603136 22491136 [(11,437587542016)] ⟨6,0⟩ 4,
      .drop 2 800768 ⟨2,0⟩ 4,
      .pair 32831488 965632 42487808 [(7,3729780637696)] ⟨6,10⟩ 4,
      .drop 2 1497088 ⟨2,6⟩ 4])
    (.leaf [.pair 61380608 1805312 79433728 [(7,13036605669376)] ⟨10,0⟩ 4,
      .drop 4 1427456 ⟨2,0⟩ 4,
      .drop 2 34816 ⟨2,0⟩ 2,
      .pair 75655168 2225152 97906688 [(7,19805205692416)] ⟨90,10⟩ 4,
      .drop 4 1841152 ⟨4,0⟩ 4,
      .pair 97581056 1682432 127864832 [(9,11322309738496)] ⟨90,0⟩ 4,
      .pair 129058816 1805312 141234176 [(13,5929575645184)] ⟨6,10⟩ 4]))
    (.branch
    (.leaf [.drop 2 3147776 ⟨64,0⟩ 4,
      .pair 10809344 2609152 44781568 [] ⟨6,0⟩ 4,
      .pair 11210752 4616192 27226112 [] ⟨6,0⟩ 4,
      .pair 20959232 8630272 50900992 [] ⟨6,0⟩ 4,
      .pair 25833472 10637312 62738432 [] ⟨90,0⟩ 4,
      .drop 4 487424 ⟨1,2⟩ 4,
      .pair 25776128 1841152 22093824 [(5,13559362748416)] ⟨34,0⟩ 4])
    (.leaf [.pair 25776128 444416 40886272 [(10,790022324224)] ⟨1,0⟩ 4,
      .pair 34091008 444416 48799744 [(15,691372294144),(10,942929870848)] ⟨1,0⟩ 4,
      .pair 34091008 2435072 29220864 [(5,23718302580736)] ⟨34,10⟩ 4,
      .pair 82792448 41984 6214303744 [(7,23718302580736)] ⟨10,0⟩ 4,
      .drop 2 2019328 ⟨2,34⟩ 4,
      .pair 107024384 1845248 140238848 [(9,13619760726016)] ⟨2,90⟩ 4,
      .pair 107024384 59392 3226886144 [(14,4077685571584)] ⟨4,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 491053056 6868992 537378816 [(13,85843041583104)] ⟨6,0⟩ 4,
      .pair 1170972672 16379904 1281441792 [(13,488137058942976)] ⟨6,0⟩ 4,
      .drop 0 390324224 ⟨64,0⟩ 4,
      .pair 1548705792 21663744 1694810112 [(13,853858892906496)] ⟨6,10⟩ 4,
      .pair 1548705792 1170972672 1397612544 [(15,1426823099449344)] ⟨64,0⟩ 4,
      .pair 656629760 14602240 544522240 [(11,256491755929600)] ⟨6,0⟩ 4,
      .pair 1227612160 27299840 1018019840 [(11,896508991897600)] ⟨6,0⟩ 4])
    (.leaf [.drop 2 36904960 ⟨2,90⟩ 4,
      .pair 1513103360 36106240 1736458240 [(16,815052252774400),(7,5699725269401600)] ⟨10,0⟩ 4,
      .pair 1159094272 22093824 2540314624 [(15,799226372030464),(5,18708421402427392)] ⟨4,0⟩ 4,
      .pair 1159094272 19984384 1838563328 [(10,1597502415437824)] ⟨13,32⟩ 4,
      .pair 1159094272 19984384 1838563328 [(10,1597502415437824)] ⟨1,32⟩ 2,
      .drop 2 28270592 ⟨9,2⟩ 4,
      .pair 1159094272 8228864 6214303744 [(7,4648787305824256)] ⟨6,10⟩ 4]))
    (.branch
    (.leaf [.pair 1498341376 29941760 5504688128 [(16,799226372030464),(6,32964010160685056)] ⟨2,0⟩ 4,
      .pair 1498341376 29941760 117121024 [(16,799226372030464),(6,32964010160685056),(3,3506809591562240)] ⟨2,6⟩ 4,
      .pair 1498341376 44068864 2291580928 [(8,7768259097001984)] ⟨129,0⟩ 4,
      .pair 1498341376 44068864 2291580928 [(8,7768259097001984)] ⟨909,0⟩ 4,
      .pair 1800527872 25186304 1970388992 [(13,1154112003506176)] ⟨6,0⟩ 4,
      .pair 4293566464 60059648 4698619904 [(13,6562731570233344)] ⟨6,0⟩ 4,
      .drop 4 107143168 ⟨34,10⟩ 4])
    (.leaf [.pair 5678587904 88354816 5626052608 [(15,19182843892596736),(9,26162570683482112)] ⟨12,0⟩ 4,
      .drop 4 68657152 ⟨34,0⟩ 4,
      .pair 3638829056 62738432 4768120832 [(9,15744443399274496)] ⟨12,0⟩ 4,
      .pair 2495193088 55488512 2069184512 [(11,3703740955623424)] ⟨6,0⟩ 4,
      .pair 4664926208 103739392 3868475392 [(11,12945589843001344)] ⟨6,0⟩ 4,
      .pair 5749792768 4601421824 113778688 [(16,11769354530062336),(12,14149830758629376)] ⟨2,0⟩ 4,
      .pair 5749792768 169111552 7440908288 [(7,114394868079394816)] ⟨90,10⟩ 4,
      .pair 4801961984 106786816 3982114816 [(11,13717334262808576)] ⟨6,0⟩ 4]))))))

def checkPath : Bool := pass (meld original (totals budget))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
theorem arithmetic : checkPath = true := by decide +kernel

theorem scalar {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  have z := pass_sound h.pos g (meld original (totals budget)) arithmetic
  have e := totals_ok h g budget
  rw [rowVal_meld,original,tabulate_sound] at z
  have e0 : ∀ k : ℕ → ℝ, eval f k factor = 2 := by
    intro k
    simp [eval,factor,ang_nil,wave_zero,mag_one]
  rw [e0,e0] at z
  norm_num [Complex.mul_re] at z
  linarith

end BentPathFlux

namespace BentPathFlux

def par (v : Fin 18 → ℝ) : ℕ → ℝ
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
  | 59 => v 16
  | 61 => v 17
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

lemma a2 (v : Fin 18 → ℝ) : mag (par v) 2 = v 0 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a3 (v : Fin 18 → ℝ) : mag (par v) 3 = v 1 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a5 (v : Fin 18 → ℝ) : mag (par v) 5 = v 2 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a7 (v : Fin 18 → ℝ) : mag (par v) 7 = v 3 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a11 (v : Fin 18 → ℝ) : mag (par v) 11 = v 4 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a13 (v : Fin 18 → ℝ) : mag (par v) 13 = v 5 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a17 (v : Fin 18 → ℝ) : mag (par v) 17 = v 6 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a19 (v : Fin 18 → ℝ) : mag (par v) 19 = v 7 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a23 (v : Fin 18 → ℝ) : mag (par v) 23 = v 8 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a29 (v : Fin 18 → ℝ) : mag (par v) 29 = v 9 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a31 (v : Fin 18 → ℝ) : mag (par v) 31 = v 10 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a37 (v : Fin 18 → ℝ) : mag (par v) 37 = v 11 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a41 (v : Fin 18 → ℝ) : mag (par v) 41 = v 12 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a43 (v : Fin 18 → ℝ) : mag (par v) 43 = v 13 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a47 (v : Fin 18 → ℝ) : mag (par v) 47 = v 14 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a53 (v : Fin 18 → ℝ) : mag (par v) 53 = v 15 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a59 (v : Fin 18 → ℝ) : mag (par v) 59 = v 16 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a61 (v : Fin 18 → ℝ) : mag (par v) 61 = v 17 := by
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
lemma e12 (v : Fin 18 → ℝ) : mag (par v) 12 = v 0 * (v 0 * v 1) := by
  rw [show 12 = 2*(2*3) by rfl, mag_mul,mag_mul,a2,a3]
lemma e20 (v : Fin 18 → ℝ) : mag (par v) 20 = v 0 * (v 0 * v 2) := by
  rw [show 20 = 2*(2*5) by rfl, mag_mul,mag_mul,a2,a5]
lemma e28 (v : Fin 18 → ℝ) : mag (par v) 28 = v 0 * (v 0 * v 3) := by
  rw [show 28 = 2*(2*7) by rfl, mag_mul,mag_mul,a2,a7]
lemma e44 (v : Fin 18 → ℝ) : mag (par v) 44 = v 0 * (v 0 * v 4) := by
  rw [show 44 = 2*(2*11) by rfl, mag_mul,mag_mul,a2,a11]
lemma e52 (v : Fin 18 → ℝ) : mag (par v) 52 = v 0 * (v 0 * v 5) := by
  rw [show 52 = 2*(2*13) by rfl, mag_mul,mag_mul,a2,a13]
lemma e68 (v : Fin 18 → ℝ) : mag (par v) 68 = v 0 * (v 0 * v 6) := by
  rw [show 68 = 2*(2*17) by rfl, mag_mul,mag_mul,a2,a17]
lemma e76 (v : Fin 18 → ℝ) : mag (par v) 76 = v 0 * (v 0 * v 7) := by
  rw [show 76 = 2*(2*19) by rfl, mag_mul,mag_mul,a2,a19]
lemma e92 (v : Fin 18 → ℝ) : mag (par v) 92 = v 0 * (v 0 * v 8) := by
  rw [show 92 = 2*(2*23) by rfl, mag_mul,mag_mul,a2,a23]
lemma e116 (v : Fin 18 → ℝ) : mag (par v) 116 = v 0 * (v 0 * v 9) := by
  rw [show 116 = 2*(2*29) by rfl, mag_mul,mag_mul,a2,a29]
lemma e124 (v : Fin 18 → ℝ) : mag (par v) 124 = v 0 * (v 0 * v 10) := by
  rw [show 124 = 2*(2*31) by rfl, mag_mul,mag_mul,a2,a31]
lemma e148 (v : Fin 18 → ℝ) : mag (par v) 148 = v 0 * (v 0 * v 11) := by
  rw [show 148 = 2*(2*37) by rfl, mag_mul,mag_mul,a2,a37]
lemma e164 (v : Fin 18 → ℝ) : mag (par v) 164 = v 0 * (v 0 * v 12) := by
  rw [show 164 = 2*(2*41) by rfl, mag_mul,mag_mul,a2,a41]
lemma e172 (v : Fin 18 → ℝ) : mag (par v) 172 = v 0 * (v 0 * v 13) := by
  rw [show 172 = 2*(2*43) by rfl, mag_mul,mag_mul,a2,a43]
lemma e188 (v : Fin 18 → ℝ) : mag (par v) 188 = v 0 * (v 0 * v 14) := by
  rw [show 188 = 2*(2*47) by rfl, mag_mul,mag_mul,a2,a47]
lemma e212 (v : Fin 18 → ℝ) : mag (par v) 212 = v 0 * (v 0 * v 15) := by
  rw [show 212 = 2*(2*53) by rfl, mag_mul,mag_mul,a2,a53]

theorem admissible (v : Fin 18 → ℝ) (hp : ∀ i, 0 ≤ v i) (hu : ∀ i, i ≠ 0 → v i ≤ 1)
    (hs : v 12 ≤ 1/2)
    (ht : v 15 ≤ 1/2)
    (hsq1 : (v 3)^2 ≤ v 1)
    (hsq2 : (v 3)^2 ≤ v 2)
    (hsq4 : (v 6)^2 ≤ v 4)
    (hsq5 : (v 6)^2 ≤ v 5)
    (hsq7 : (v 9)^2 ≤ v 7)
    (hsq8 : (v 9)^2 ≤ v 8)
    (hsq10 : (v 12)^2 ≤ v 10)
    (hsq11 : (v 12)^2 ≤ v 11)
    (hsq13 : (v 15)^2 ≤ v 13)
    (hsq14 : (v 15)^2 ≤ v 14)
    (he : v 10 * v 11 = v 16 + (v 12)^2)
    (hf : v 13 * v 14 = v 17 + (v 15)^2)
    : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact le_rfl
  · intro i
    rcases i with _|i
    · change mag (par v) (31*37) = mag (par v) 59 + mag (par v) (41*41)
      rw [mag_mul,mag_mul,a31,a37,a41,a59,← sq,he]
    · change mag (par v) (43*47) = mag (par v) 61 + mag (par v) (53*53)
      rw [mag_mul,mag_mul,a43,a47,a53,a61,← sq,hf]
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · change ((1:ℕ):ℝ) * mag (par v) (3) ≤ mag (par v) 1
      simpa [mag_one,a3] using hu 1 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (13) ≤ mag (par v) 1
      simpa [mag_one,a13] using hu 5 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (41) ≤ mag (par v) 1
      rw [mag_one,a41]; push_cast; linarith only [hs]
    · change ((1:ℕ):ℝ) * mag (par v) (47) ≤ mag (par v) 1
      simpa [mag_one,a47] using hu 14 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (53) ≤ mag (par v) 1
      rw [mag_one,a53]; push_cast; linarith only [ht]
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (3)
      rw [mag_mul,a7,a3,Nat.cast_one,one_mul,← sq]
      exact hsq1
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (5)
      rw [mag_mul,a7,a5,Nat.cast_one,one_mul,← sq]
      exact hsq2
    · change ((1:ℕ):ℝ) * mag (par v) (17*17) ≤ mag (par v) (11)
      rw [mag_mul,a17,a11,Nat.cast_one,one_mul,← sq]
      exact hsq4
    · change ((1:ℕ):ℝ) * mag (par v) (17*17) ≤ mag (par v) (13)
      rw [mag_mul,a17,a13,Nat.cast_one,one_mul,← sq]
      exact hsq5
    · change ((1:ℕ):ℝ) * mag (par v) (29*29) ≤ mag (par v) (19)
      rw [mag_mul,a29,a19,Nat.cast_one,one_mul,← sq]
      exact hsq7
    · change ((1:ℕ):ℝ) * mag (par v) (29*29) ≤ mag (par v) (23)
      rw [mag_mul,a29,a23,Nat.cast_one,one_mul,← sq]
      exact hsq8
    · change ((1:ℕ):ℝ) * mag (par v) (41*41) ≤ mag (par v) (31)
      rw [mag_mul,a41,a31,Nat.cast_one,one_mul,← sq]
      exact hsq10
    · change ((1:ℕ):ℝ) * mag (par v) (41*41) ≤ mag (par v) (37)
      rw [mag_mul,a41,a37,Nat.cast_one,one_mul,← sq]
      exact hsq11
    · change ((1:ℕ):ℝ) * mag (par v) (53*53) ≤ mag (par v) (43)
      rw [mag_mul,a53,a43,Nat.cast_one,one_mul,← sq]
      exact hsq13
    · change ((1:ℕ):ℝ) * mag (par v) (53*53) ≤ mag (par v) (47)
      rw [mag_mul,a53,a47,Nat.cast_one,one_mul,← sq]
      exact hsq14
    · change ((1:ℕ):ℝ) * mag (par v) (41*41) ≤ mag (par v) (31*37)
      rw [mag_mul,mag_mul,a41,a31,a37,Nat.cast_one,one_mul,← sq,he]
      exact le_add_of_nonneg_left (hp 16)
    · change ((1:ℕ):ℝ) * mag (par v) (53*53) ≤ mag (par v) (43*47)
      rw [mag_mul,mag_mul,a53,a43,a47,Nat.cast_one,one_mul,← sq,hf]
      exact le_add_of_nonneg_left (hp 17)

end BentPathFlux

namespace BentPathFlux
open Matrix
open scoped Matrix

def amplitude (v : Fin 18 → ℝ) (θ : Fin 6 → ℝ) (c : ℂ) (l : List (Fin 18)) (u : List (Fin 6 × ℤ)) : ℂ :=
  let P (l:List (Fin 18)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  c*(P l:ℂ)*E (A θ u)

def originalMatrix (v : Fin 18 → ℝ) (φ : Fin 6 → ℝ) : Matrix (Fin 10) (Fin 10) ℂ :=
  let P (l:List (Fin 18)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  let M (θ:Fin 6 → ℝ):Matrix (Fin 10) (Fin 10) ℂ:= ( let I:= Complex.I
  let F (c:ℂ) (l:List (Fin 18)) (k:List (Fin 6×ℤ)):= c*(P l:ℂ)*E (A θ k)
  let u:= F 1 [] []
  let x:= I*(F 1 [0] [])
  let d i:= F 1 [0,0,i] []
  let _p i j s:= F 1 [0,0,i] [(j,s)]
  let n i j s:= F (-1) [0,0,i] [(j,s)]
  !![u,0,x,x,0,x,0,0,0,0;
    0,u,x,0,0,0,x,0,0,x;x,x,u,0,x,0,0,0,0,0;x,0,0,u,0,0,0,x,x,0;
    0,0,x,0,u+d 1+d 4,I*(n 3 0 1),I*(n 6 1 1),0,0,0;x,0,0,0,I*(n 3 0 (-1)),u+d 2+d 7,0,I*(n 9 2 1),0,0;
    0,x,0,0,I*(n 6 1 (-1)),0,u+d 5+d 10,0,0,n 12 4 1;
    0,0,0,x,0,I*(n 9 2 (-1)),0,u+d 8+d 13,n 15 5 1,0;
    0,0,0,x,0,0,0,n 15 5 (-1),u+d 14,I*(F 1 [0] [(3,1)]);
    0,x,0,0,0,0,n 12 4 (-1),0,I*(F 1 [0] [(3,-1)]),u+d 11])
  M φ

def lhs : Fin 10 → ℂ := ![1,1,Complex.I,Complex.I,1,Complex.I,Complex.I,1,1,Complex.I]
def rhs : Fin 10 → ℂ := ![1,1,(-Complex.I),(-Complex.I),1,(-Complex.I),(-Complex.I),1,1,(-Complex.I)]

lemma inverse : (diagonal lhs)*(diagonal rhs) = 1 := by
  rw [diagonal_mul_diagonal]
  suffices h : (fun i => lhs i * rhs i) = fun _ => (1:ℂ) by
    rw [h,diagonal_one]
  funext i
  fin_cases i <;> norm_num [lhs,rhs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
lemma entries (v : Fin 18 → ℝ) (θ : Fin 6 → ℝ) :
    (Matrix.of fun i j => entryVal (par v) (phaseAt θ) (pathTable i j)) =
    (diagonal lhs) * (originalMatrix v θ * diagonal rhs) := by
  ext i j : 1
  rw [of_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨12,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,1] [] + amplitude v θ 1 [0,0,4] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e12,e44]; ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨1,0⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [0,0,3] [(0,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e28,z2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨68,⟨2,0⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [0,0,6] [(1,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e68,z3]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨0,1⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [0,0,3] [(0,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e28,z2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨20,⟨0,0⟩,1⟩, ⟨76,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,2] [] + amplitude v θ 1 [0,0,7] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e20,e76]; ring_nf; simp [Complex.I_sq]; ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨116,⟨4,0⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [0,0,9] [(2,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e116,z5]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨68,⟨0,2⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [0,0,6] [(1,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e68,z3]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨52,⟨0,0⟩,1⟩, ⟨124,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,5] [] + amplitude v θ 1 [0,0,10] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e52,e124]; ring_nf; simp [Complex.I_sq]; ring
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨164,⟨10,0⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [0,0,12] [(4,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e164,z11]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨116,⟨0,4⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [0,0,9] [(2,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e116,z5]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨92,⟨0,0⟩,1⟩, ⟨172,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,8] [] + amplitude v θ 1 [0,0,13] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e92,e172]; ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨212,⟨12,0⟩,-1⟩] = 1*((amplitude v θ (-1) [0,0,15] [(5,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e212,z13]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨212,⟨0,12⟩,-1⟩] = 1*((amplitude v θ (-1) [0,0,15] [(5,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e212,z13]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨188,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,14] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e188]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨6,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [(3,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2,z7]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨164,⟨0,10⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [0,0,12] [(4,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e164,z11]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,6⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [(3,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2,z7]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,11] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e148]; ring_nf; simp [Complex.I_sq]; ring

lemma determinant (v : Fin 18 → ℝ) (θ : Fin 6 → ℝ) :
    value (par v) (phaseAt θ) target = (originalMatrix v θ).det := by
  rw [target,value_det,entries,det_mul,det_mul,mul_left_comm]
  have h := congrArg Matrix.det inverse
  rw [det_mul,det_one] at h
  rw [h,mul_one]

end BentPathFlux

open BentPathFlux

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro v φ hp hu hs ht hsq1 hsq2 hsq4 hsq5 hsq7 hsq8 hsq10 hsq11 hsq13 hsq14 he hf
  have h := scalar (admissible v hp hu hs ht hsq1 hsq2 hsq4 hsq5 hsq7 hsq8 hsq10 hsq11 hsq13 hsq14 he hf) (phaseAt φ)
  rw [← phase_zero,determinant v φ,determinant v 0] at h
  exact h
