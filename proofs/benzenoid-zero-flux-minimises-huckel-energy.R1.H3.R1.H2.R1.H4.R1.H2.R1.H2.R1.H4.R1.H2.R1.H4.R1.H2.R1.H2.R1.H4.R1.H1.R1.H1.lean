import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-
The seven-phase comparison for the five-center fork.

Credit to @nlhoahiep for the problem, the authors of the reductions,
and @damred for the normalized determinant and the gluing framework.
Proof by @bigdog69-lab with OpenAI Codex (GPT-6).

Diagonal conjugation turns the coefficients of the matrix into real
monomials times phase factors. Group the permutations before expanding
the diagonal sums. Use fourteen checks on the first two rows, then sixteen groups of
angle inequalities. Every materialized table has a proof of the
comparison it is used for. No numerical assumptions or division by a
real parameter are needed.

After the three product substitutions there are 4481 nonzero Fourier
and monomial coefficients up to reversal, including 190 negative ones.
The certificate uses 208 two-angle inequalities and 124 arithmetic-
geometric means linking different monomials. The other 211 comparisons
use direct bounds. Only H1, the scalar step, is claimed here.
-/

noncomputable section

namespace ForkFlux
open ComplexConjugate

/- We encode monomials by products of small primes. The coefficient
   and both directions of a phase are represented separately. -/
def mag (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∏ r ∈ Finset.range 100, f r ^ m.factorization r

def argF (g : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ r ∈ Finset.range 20, (p.factorization r : ℝ) * g r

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

lemma mag_prime (f : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 100) :
    mag f p = f p := by
  simp [mag,h.ne_zero,h.factorization,Finsupp.single_apply,hp]

lemma arg_one (g : ℕ → ℝ) : argF g 1 = 0 := by simp [argF]

lemma arg_mul (g : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    argF g (a*b) = argF g a + argF g b := by
  simp [argF,Nat.factorization_mul ha hb,add_mul,Finset.sum_add_distrib]

lemma arg_prime (g : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 20) :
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

end ForkFlux

namespace ForkFlux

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

end ForkFlux

namespace ForkFlux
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

end ForkFlux

namespace ForkFlux

def pathTable : Fin 12 → Fin 12 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [⟨1,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], []],
    ![[], [], [], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨67,⟨0,0⟩,1⟩], [⟨44,⟨2,0⟩,1⟩], [⟨28,⟨1,0⟩,-1⟩], [], [], [], []],
    ![[], [], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨44,⟨0,2⟩,1⟩], [⟨71,⟨0,0⟩,1⟩], [], [⟨76,⟨4,0⟩,-1⟩], [], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨28,⟨0,1⟩,-1⟩], [], [⟨73,⟨0,0⟩,1⟩], [], [⟨92,⟨6,0⟩,1⟩], [], []],
    ![[], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨76,⟨0,4⟩,-1⟩], [], [⟨79,⟨0,0⟩,1⟩], [], [⟨2,⟨10,0⟩,1⟩], []],
    ![[], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨92,⟨0,6⟩,1⟩], [], [⟨83,⟨0,0⟩,1⟩], [], [⟨148,⟨12,0⟩,-1⟩]],
    ![[], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [⟨2,⟨0,10⟩,-1⟩], [], [⟨89,⟨0,0⟩,1⟩], [⟨188,⟨16,0⟩,-1⟩]],
    ![[], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], [⟨148,⟨0,12⟩,1⟩], [⟨188,⟨0,16⟩,-1⟩], [⟨97,⟨0,0⟩,1⟩]]]

def target : Expr := unfoldDet 12 pathTable
def factor : Term := ⟨1,nilNote,2⟩
def original : List Term := tabulate target factor

end ForkFlux

namespace ForkFlux

def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (15,53,49)
  | 1 => (221,59,361)
  | _ => (1763,61,2209)

def bound : ℕ → ℕ × ℕ × ℕ
  | 0 => (7,1,2)
  | 1 => (11,1,1)
  | 2 => (13,1,1)
  | 3 => (19,1,2)
  | 4 => (23,1,1)
  | 5 => (29,1,1)
  | 6 => (41,1,1)
  | 7 => (47,1,2)
  | 8 => (49,3,1)
  | 9 => (49,5,1)
  | 10 => (361,17,1)
  | 11 => (1369,29,1)
  | 12 => (1369,31,1)
  | 13 => (2209,43,1)
  | 14 => (49,15,1)
  | 15 => (361,221,1)
  | _ => (2209,1763,1)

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

end ForkFlux

namespace ForkFlux

def diag : ℕ → List ℕ
  | 67 => [1,12,44]
  | 71 => [1,44,52]
  | 73 => [1,20,92]
  | 79 => [1,68]
  | 83 => [1,92,116]
  | 89 => [1,164]
  | 97 => [1,124,172]
  | x => [x]

/- A diagonal entry is stored as one variable until the permutations
   have been grouped. The identity below then expands its summands. -/
def cost (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | x::l => mag f x + cost f l

def law (f : ℕ → ℝ) : Prop := ∀ d, mag f d = cost f (diag d)

def products : List ℕ → ℕ
  | [] => 1
  | x::l => x * products l

def branches (xs : List ℕ) (p : ℕ → List Term) (m : ℕ) : List Term :=
  xs.foldr (fun d y => meld (p (m*d)) y) []

lemma branches_value (f g : ℕ → ℝ) (p : ℕ → List Term) (s : ℝ)
    (hp : ∀ m, rowVal f g (p m) = mag f m * s) (xs : List ℕ) (m : ℕ) :
    rowVal f g (branches xs p m) = mag f m * cost f xs * s := by
  induction xs with
  | nil => simp [branches,cost,rowVal]
  | cons x l ih =>
    change rowVal f g (meld (p (m*x)) (branches l p m)) = _
    rw [rowVal_meld,ih,hp,mag_mul,cost,mul_add,add_mul]

def distribute (w : Note) (c : ℤ) : List ℕ → ℕ → List Term
  | [], m => [⟨m,w,c⟩]
  | d::ds, m => branches (diag d) (distribute w c ds) m

lemma distribute_value {f : ℕ → ℝ} (l : law f) (g : ℕ → ℝ)
    (w : Note) (c : ℤ) (ds : List ℕ) (m : ℕ) :
    rowVal f g (distribute w c ds m) =
      mag f m * (mag f (products ds) * ((c:ℝ) * harm g w)) := by
  induction ds generalizing m with
  | nil => simp [distribute,products,rowVal,mag_one,price,mul_left_comm,mul_assoc]
  | cons d ds ih =>
    rw [distribute,branches_value _ _ _ _ ih,← l d,products,mag_mul]
    ring

structure Item where
  m : ℕ
  ds : List ℕ
  w : Note
  c : ℤ

def Item.neg (x : Item) : Term := ⟨x.m*products x.ds,x.w,-x.c⟩

inductive Batch where
  | leaf : List Item → Batch
  | node : Batch → Batch → Batch

def expose : List Item → List Term
  | [] => []
  | t::l => meld (distribute t.w t.c t.ds t.m) (expose l)
def unpacked : Batch → List Term
  | .leaf l => expose l
  | .node x y => meld (unpacked x) (unpacked y)

def charges : Batch → List Term
  | .leaf l => l.map Item.neg
  | .node x y => meld (charges x) (charges y)

lemma expose_val {f : ℕ → ℝ} (l : law f) (g : ℕ → ℝ) (ts : List Item) :
    rowVal f g (expose ts) = -rowVal f g (ts.map Item.neg) := by
  induction ts with
  | nil => simp [rowVal,expose]
  | cons t ts ih =>
    rw [expose,rowVal_meld,ih,distribute_value l,List.map_cons,rowVal]
    simp only [Item.neg,price,mag_mul,Int.cast_neg]
    ring

lemma unpacked_val {f : ℕ → ℝ} (l : law f) (g : ℕ → ℝ) (a : Batch) :
    rowVal f g (unpacked a) = -rowVal f g (charges a) := by
  induction a with
  | leaf xs => exact expose_val l g xs
  | node x y ix iy =>
    simp only [unpacked,charges,rowVal_meld,ix,iy,neg_add]

def cleared (a : Batch) (t : ProofTree) : Bool :=
  pass (meld (unpacked a) (totals t))

def good (a : Batch) : Prop :=
  ∀ {f : ℕ → ℝ}, Valid f → law f → ∀ g : ℕ → ℝ, rowVal f g (charges a) ≤ 0

theorem cleared_ok {a : Batch} {t : ProofTree} (h : cleared a t = true) : good a := by
  intro f hv hl g
  have p := pass_sound hv.pos g (meld (unpacked a) (totals t)) h
  rw [rowVal_meld,unpacked_val hl] at p
  linarith only [p,totals_ok hv g t]

theorem combine {a b : Batch} (ha : good a) (hb : good b) : good (.node a b) := by
  intro f hv hl g
  rw [charges,rowVal_meld]
  exact add_nonpos (ha hv hl g) (hb hv hl g)

end ForkFlux

namespace ForkFlux

def slice0 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨40235008,[],⟨4,0⟩,-8⟩,
     ⟨63348736,[],⟨4,0⟩,-8⟩,
     ⟨19456,[67,89],⟨4,0⟩,4⟩])
    (.leaf [⟨19456,[73,89],⟨4,0⟩,4⟩,
     ⟨19456,[67,97],⟨4,0⟩,4⟩,
     ⟨19456,[73,97],⟨4,0⟩,4⟩,
     ⟨3813376,[89],⟨4,0⟩,-4⟩]))
    (.node
    (.leaf [⟨3813376,[97],⟨4,0⟩,-4⟩,
     ⟨736215040,[],⟨4,0⟩,-8⟩,
     ⟨743063552,[],⟨4,0⟩,-8⟩,
     ⟨804700160,[],⟨4,0⟩,-8⟩])
    (.leaf [⟨15253504,[89],⟨4,0⟩,-4⟩,
     ⟨1457020928,[],⟨4,0⟩,-8⟩,
     ⟨15253504,[97],⟨4,0⟩,-4⟩,
     ⟨1773764608,[],⟨4,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨4864,[67,73,89],⟨4,0⟩,4⟩,
     ⟨4864,[67,73,97],⟨4,0⟩,4⟩,
     ⟨4864,[67,83,89],⟨4,0⟩,4⟩])
    (.leaf [⟨4864,[73,83,89],⟨4,0⟩,4⟩,
     ⟨4864,[67,83,97],⟨4,0⟩,4⟩,
     ⟨4864,[67,89,97],⟨4,0⟩,4⟩,
     ⟨4864,[73,83,97],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨4864,[73,89,97],⟨4,0⟩,4⟩,
     ⟨3078406144,[],⟨4,0⟩,-8⟩,
     ⟨41168896,[89],⟨4,0⟩,-4⟩,
     ⟨3701620736,[],⟨4,0⟩,-8⟩])
    (.leaf [⟨41168896,[97],⟨4,0⟩,-4⟩,
     ⟨4270047232,[],⟨4,0⟩,-8⟩,
     ⟨4667260928,[],⟨4,0⟩,-8⟩,
     ⟨5828083712,[],⟨4,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨953344,[83,89],⟨4,0⟩,-4⟩,
     ⟨106541056,[67],⟨4,0⟩,4⟩,
     ⟨953344,[83,97],⟨4,0⟩,-4⟩])
    (.leaf [⟨106541056,[73],⟨4,0⟩,4⟩,
     ⟨953344,[89,97],⟨4,0⟩,-4⟩,
     ⟨19456,[67,73,89],⟨4,0⟩,4⟩,
     ⟨19456,[67,73,97],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨19456,[67,83,89],⟨4,0⟩,4⟩,
     ⟨19456,[73,83,89],⟨4,0⟩,4⟩,
     ⟨19456,[67,83,97],⟨4,0⟩,4⟩,
     ⟨19456,[73,83,97],⟨4,0⟩,4⟩])
    (.leaf [⟨171913216,[67],⟨4,0⟩,-4⟩,
     ⟨171913216,[73],⟨4,0⟩,-4⟩,
     ⟨164675584,[89],⟨4,0⟩,-4⟩,
     ⟨164675584,[97],⟨4,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨20882046976,[],⟨4,0⟩,-4⟩,
     ⟨23706124288,[],⟨4,0⟩,-8⟩,
     ⟨3813376,[83,89],⟨4,0⟩,-8⟩,
     ⟨426164224,[67],⟨4,0⟩,4⟩])
    (.leaf [⟨3813376,[83,97],⟨4,0⟩,-8⟩,
     ⟨426164224,[73],⟨4,0⟩,4⟩,
     ⟨3813376,[89,97],⟨4,0⟩,-4⟩,
     ⟨33694990336,[],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨1216,[67,73,83,89],⟨4,0⟩,4⟩,
     ⟨1216,[67,73,83,97],⟨4,0⟩,4⟩,
     ⟨48829890560,[],⟨4,0⟩,-8⟩,
     ⟨1216,[67,73,89,97],⟨4,0⟩,4⟩])
    (.leaf [⟨1216,[67,83,89,97],⟨4,0⟩,4⟩,
     ⟨10292224,[67,89],⟨4,0⟩,-4⟩,
     ⟨1216,[73,83,89,97],⟨4,0⟩,4⟩,
     ⟨10292224,[67,97],⟨4,0⟩,-4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨68361846784,[],⟨4,0⟩,-8⟩,
     ⟨74032414720,[],⟨4,0⟩,-8⟩,
     ⟨83528187904,[],⟨4,0⟩,-8⟩])
    (.leaf [⟨85400944640,[],⟨4,0⟩,-8⟩,
     ⟨86195372032,[],⟨4,0⟩,-8⟩,
     ⟨10292224,[89,97],⟨4,0⟩,-4⟩,
     ⟨93345218560,[],⟨4,0⟩,-8⟩]))
    (.node
    (.leaf [⟨93756129280,[],⟨4,0⟩,-8⟩,
     ⟨103645380608,[],⟨4,0⟩,-16⟩,
     ⟨119561322496,[],⟨4,0⟩,-8⟩,
     ⟨26635264,[67,73],⟨4,0⟩,4⟩])
    (.leaf [⟨134779961344,[],⟨4,0⟩,4⟩,
     ⟨26635264,[67,89],⟨4,0⟩,4⟩,
     ⟨238336,[83,89,97],⟨4,0⟩,-4⟩,
     ⟨26635264,[73,89],⟨4,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨4864,[67,73,83,89],⟨4,0⟩,8⟩,
     ⟨4864,[67,73,83,97],⟨4,0⟩,8⟩,
     ⟨4864,[67,73,89,97],⟨4,0⟩,4⟩,
     ⟨42978304,[67,73],⟨4,0⟩,-4⟩])
    (.leaf [⟨4864,[67,83,89,97],⟨4,0⟩,8⟩,
     ⟨42978304,[67,83],⟨4,0⟩,-4⟩,
     ⟨41168896,[67,89],⟨4,0⟩,-8⟩,
     ⟨4864,[73,83,89,97],⟨4,0⟩,8⟩]))
    (.node
    (.leaf [⟨42978304,[73,83],⟨4,0⟩,-4⟩,
     ⟨41168896,[67,97],⟨4,0⟩,-8⟩,
     ⟨283213365248,[],⟨4,0⟩,-8⟩,
     ⟨41168896,[89,97],⟨4,0⟩,-8⟩])
    (.leaf [⟨363768365056,[],⟨4,0⟩,4⟩,
     ⟨392844345344,[],⟨4,0⟩,-8⟩,
     ⟨5220511744,[89],⟨4,0⟩,-4⟩,
     ⟨479359885312,[],⟨4,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨106541056,[67,73],⟨4,0⟩,8⟩,
     ⟨106541056,[67,89],⟨4,0⟩,8⟩,
     ⟨953344,[83,89,97],⟨4,0⟩,-12⟩])
    (.leaf [⟨106541056,[73,89],⟨4,0⟩,8⟩,
     ⟨8423747584,[83],⟨4,0⟩,4⟩,
     ⟨171913216,[67,73],⟨4,0⟩,-4⟩,
     ⟨171913216,[67,83],⟨4,0⟩,-8⟩]))
    (.node
    (.leaf [⟨171913216,[73,83],⟨4,0⟩,-8⟩,
     ⟨304,[67,73,83,89,97],⟨4,0⟩,4⟩,
     ⟨1455073460224,[],⟨4,0⟩,8⟩,
     ⟨2573056,[67,89,97],⟨4,0⟩,-4⟩])
    (.leaf [⟨20882046976,[89],⟨4,0⟩,-12⟩,
     ⟨1917439541248,[],⟨4,0⟩,-24⟩,
     ⟨3813376,[83,89,97],⟨4,0⟩,-4⟩,
     ⟨33694990336,[83],⟨4,0⟩,12⟩])))
    (.node
    (.node
    (.leaf [⟨6658816,[67,73,89],⟨4,0⟩,4⟩,
     ⟨1216,[67,73,83,89,97],⟨4,0⟩,12⟩,
     ⟨10744576,[67,73,83],⟨4,0⟩,-4⟩,
     ⟨10292224,[67,89,97],⟨4,0⟩,-12⟩])
    (.leaf [⟨90942091264,[67],⟨4,0⟩,4⟩,
     ⟨83528187904,[89],⟨4,0⟩,-4⟩,
     ⟨7669758164992,[],⟨4,0⟩,-8⟩,
     ⟨134779961344,[83],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨26635264,[67,73,89],⟨4,0⟩,12⟩,
     ⟨4864,[67,73,83,89,97],⟨4,0⟩,4⟩,
     ⟨42978304,[67,73,83],⟨4,0⟩,-12⟩,
     ⟨41168896,[67,89,97],⟨4,0⟩,-4⟩])
    (.leaf [⟨363768365056,[67],⟨4,0⟩,12⟩,
     ⟨106541056,[67,73,89],⟨4,0⟩,4⟩,
     ⟨171913216,[67,73,83],⟨4,0⟩,-4⟩,
     ⟨1455073460224,[67],⟨4,0⟩,4⟩]))))))

def slice1 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨93175808,[],⟨16,0⟩,-4⟩,
     ⟨48128,[67,71],⟨16,0⟩,4⟩,
     ⟨48128,[71,73],⟨16,0⟩,4⟩])
    (.leaf [⟨48128,[67,79],⟨16,0⟩,4⟩,
     ⟨270671872,[],⟨16,0⟩,-16⟩,
     ⟨48128,[73,79],⟨16,0⟩,4⟩]))
    (.node
    (.leaf [⟨9433088,[71],⟨16,0⟩,-4⟩,
     ⟨9433088,[79],⟨16,0⟩,-4⟩,
     ⟨23293952,[73],⟨16,0⟩,-4⟩])
    (.leaf [⟨23293952,[79],⟨16,0⟩,-4⟩,
     ⟨23293952,[83],⟨16,0⟩,-4⟩,
     ⟨37732352,[71],⟨16,0⟩,-4⟩,
     ⟨37732352,[79],⟨16,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨3134095360,[],⟨16,0⟩,-8⟩,
     ⟨3248062464,[],⟨16,0⟩,-8⟩,
     ⟨12032,[67,71,73],⟨16,0⟩,4⟩])
    (.leaf [⟨4387733504,[],⟨16,0⟩,-8⟩,
     ⟨12032,[67,71,79],⟨16,0⟩,4⟩,
     ⟨12032,[67,73,79],⟨16,0⟩,4⟩]))
    (.node
    (.leaf [⟨69496832,[67],⟨16,0⟩,-4⟩,
     ⟨12032,[67,71,83],⟨16,0⟩,4⟩,
     ⟨12032,[71,73,79],⟨16,0⟩,4⟩])
    (.leaf [⟨69496832,[73],⟨16,0⟩,-4⟩,
     ⟨12032,[71,73,83],⟨16,0⟩,4⟩,
     ⟨12032,[67,79,83],⟨16,0⟩,4⟩,
     ⟨5413437440,[],⟨16,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨12032,[73,79,83],⟨16,0⟩,4⟩,
     ⟨93175808,[73],⟨16,0⟩,-4⟩,
     ⟨101838848,[71],⟨16,0⟩,-4⟩])
    (.leaf [⟨93175808,[79],⟨16,0⟩,-4⟩,
     ⟨7578812416,[],⟨16,0⟩,-16⟩,
     ⟨93175808,[83],⟨16,0⟩,-4⟩]))
    (.node
    (.leaf [⟨101838848,[79],⟨16,0⟩,-4⟩,
     ⟨11909562368,[],⟨16,0⟩,-8⟩,
     ⟨2358272,[71,79],⟨16,0⟩,-4⟩])
    (.leaf [⟨13621379072,[],⟨16,0⟩,4⟩,
     ⟨2358272,[71,83],⟨16,0⟩,-4⟩,
     ⟨2358272,[79,83],⟨16,0⟩,-4⟩,
     ⟨48128,[67,71,73],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨48128,[67,71,79],⟨16,0⟩,4⟩,
     ⟨48128,[67,73,79],⟨16,0⟩,4⟩,
     ⟨277987328,[67],⟨16,0⟩,-4⟩])
    (.leaf [⟨48128,[67,71,83],⟨16,0⟩,4⟩,
     ⟨48128,[71,73,79],⟨16,0⟩,4⟩,
     ⟨277987328,[73],⟨16,0⟩,-4⟩]))
    (.node
    (.leaf [⟨48128,[71,73,83],⟨16,0⟩,4⟩,
     ⟨48128,[67,79,83],⟨16,0⟩,4⟩,
     ⟨48128,[73,79,83],⟨16,0⟩,4⟩])
    (.leaf [⟨24901812224,[],⟨16,0⟩,-8⟩,
     ⟨407355392,[71],⟨16,0⟩,-4⟩,
     ⟨407355392,[79],⟨16,0⟩,-4⟩,
     ⟨5823488,[73,79],⟨16,0⟩,-4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨5823488,[73,83],⟨16,0⟩,-4⟩,
     ⟨5823488,[79,83],⟨16,0⟩,-4⟩,
     ⟨49290002432,[],⟨16,0⟩,4⟩])
    (.leaf [⟨51114246144,[],⟨16,0⟩,-8⟩,
     ⟨9433088,[71,79],⟨16,0⟩,-8⟩,
     ⟨54485516288,[],⟨16,0⟩,8⟩]))
    (.node
    (.leaf [⟨9433088,[71,83],⟨16,0⟩,-8⟩,
     ⟨9433088,[79,83],⟨16,0⟩,-8⟩,
     ⟨3008,[67,71,73,79],⟨16,0⟩,4⟩])
    (.leaf [⟨17374208,[67,73],⟨16,0⟩,-4⟩,
     ⟨3008,[67,71,73,83],⟨16,0⟩,4⟩,
     ⟨3008,[67,71,79,83],⟨16,0⟩,4⟩,
     ⟨3008,[67,73,79,83],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨17374208,[67,83],⟨16,0⟩,-4⟩,
     ⟨3008,[71,73,79,83],⟨16,0⟩,4⟩,
     ⟨17374208,[73,83],⟨16,0⟩,-4⟩])
    (.leaf [⟨25459712,[67,71],⟨16,0⟩,-4⟩,
     ⟨23293952,[73,79],⟨16,0⟩,-8⟩,
     ⟨25459712,[67,79],⟨16,0⟩,-4⟩]))
    (.node
    (.leaf [⟨23293952,[73,83],⟨16,0⟩,-8⟩,
     ⟨25459712,[71,79],⟨16,0⟩,-4⟩,
     ⟨147055296512,[],⟨16,0⟩,4⟩])
    (.leaf [⟨23293952,[79,83],⟨16,0⟩,-8⟩,
     ⟨197160009728,[],⟨16,0⟩,8⟩,
     ⟨589568,[71,79,83],⟨16,0⟩,-4⟩,
     ⟨3405344768,[83],⟨16,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨12032,[67,71,73,79],⟨16,0⟩,8⟩,
     ⟨69496832,[67,73],⟨16,0⟩,-8⟩,
     ⟨12032,[67,71,73,83],⟨16,0⟩,8⟩])
    (.leaf [⟨12032,[67,71,79,83],⟨16,0⟩,8⟩,
     ⟨12032,[67,73,79,83],⟨16,0⟩,8⟩,
     ⟨69496832,[67,83],⟨16,0⟩,-8⟩]))
    (.node
    (.leaf [⟨12032,[71,73,79,83],⟨16,0⟩,8⟩,
     ⟨69496832,[73,83],⟨16,0⟩,-8⟩,
     ⟨101838848,[67,71],⟨16,0⟩,-8⟩])
    (.leaf [⟨101838848,[67,79],⟨16,0⟩,-8⟩,
     ⟨101838848,[71,79],⟨16,0⟩,-8⟩,
     ⟨588221186048,[],⟨16,0⟩,8⟩,
     ⟨1455872,[73,79,83],⟨16,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨12322500608,[79],⟨16,0⟩,4⟩,
     ⟨2358272,[71,79,83],⟨16,0⟩,-12⟩,
     ⟨13621379072,[83],⟨16,0⟩,12⟩])
    (.leaf [⟨752,[67,71,73,79,83],⟨16,0⟩,4⟩,
     ⟨4343552,[67,73,83],⟨16,0⟩,-4⟩,
     ⟨6364928,[67,71,79],⟨16,0⟩,-4⟩]))
    (.node
    (.leaf [⟨36763824128,[67],⟨16,0⟩,4⟩,
     ⟨5823488,[73,79,83],⟨16,0⟩,-12⟩,
     ⟨49290002432,[79],⟨16,0⟩,12⟩])
    (.leaf [⟨3008,[67,71,73,79,83],⟨16,0⟩,12⟩,
     ⟨17374208,[67,73,83],⟨16,0⟩,-12⟩,
     ⟨25459712,[67,71,79],⟨16,0⟩,-12⟩,
     ⟨147055296512,[67],⟨16,0⟩,12⟩]))))))

def slice2 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨28672,[],⟨1,0⟩,4⟩,
     ⟨7168,[71],⟨1,0⟩,4⟩,
     ⟨7168,[83],⟨1,0⟩,4⟩])
    (.leaf [⟨7168,[97],⟨1,0⟩,4⟩,
     ⟨1813504,[],⟨1,0⟩,-8⟩,
     ⟨28672,[71],⟨1,0⟩,4⟩,
     ⟨28672,[83],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨7254016,[],⟨1,0⟩,-8⟩,
     ⟨1792,[71,83],⟨1,0⟩,4⟩,
     ⟨1792,[71,97],⟨1,0⟩,4⟩])
    (.leaf [⟨1792,[83,97],⟨1,0⟩,4⟩,
     ⟨39251968,[],⟨1,0⟩,4⟩,
     ⟨7168,[71,83],⟨1,0⟩,8⟩,
     ⟨7168,[71,89],⟨1,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨7168,[71,97],⟨1,0⟩,8⟩,
     ⟨7168,[79,89],⟨1,0⟩,4⟩,
     ⟨7168,[79,97],⟨1,0⟩,4⟩])
    (.leaf [⟨7168,[83,97],⟨1,0⟩,8⟩,
     ⟨123318272,[],⟨1,0⟩,-8⟩,
     ⟨137826304,[],⟨1,0⟩,-16⟩,
     ⟨157007872,[],⟨1,0⟩,8⟩]))
    (.node
    (.leaf [⟨224874496,[],⟨1,0⟩,-8⟩,
     ⟨448,[71,83,97],⟨1,0⟩,4⟩,
     ⟨297414656,[],⟨1,0⟩,-8⟩,
     ⟨311922688,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨551305216,[],⟨1,0⟩,-8⟩,
     ⟨9812992,[71],⟨1,0⟩,4⟩,
     ⟨1792,[71,79,89],⟨1,0⟩,4⟩,
     ⟨10350592,[89],⟨1,0⟩,-4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1792,[71,83,89],⟨1,0⟩,4⟩,
     ⟨1792,[71,79,97],⟨1,0⟩,4⟩,
     ⟨10350592,[97],⟨1,0⟩,-4⟩])
    (.leaf [⟨1792,[71,83,97],⟨1,0⟩,16⟩,
     ⟨1792,[79,83,89],⟨1,0⟩,4⟩,
     ⟨1792,[71,89,97],⟨1,0⟩,4⟩,
     ⟨1792,[79,83,97],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨1792,[79,89,97],⟨1,0⟩,4⟩,
     ⟨1247690752,[],⟨1,0⟩,-8⟩,
     ⟨1363755008,[],⟨1,0⟩,-16⟩])
    (.leaf [⟨1769979904,[],⟨1,0⟩,-8⟩,
     ⟨39251968,[71],⟨1,0⟩,16⟩,
     ⟨39251968,[79],⟨1,0⟩,4⟩,
     ⟨7168,[71,79,89],⟨1,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨41402368,[89],⟨1,0⟩,-4⟩,
     ⟨7168,[71,83,89],⟨1,0⟩,4⟩,
     ⟨7168,[71,79,97],⟨1,0⟩,4⟩])
    (.leaf [⟨41402368,[97],⟨1,0⟩,-4⟩,
     ⟨7168,[71,83,97],⟨1,0⟩,8⟩,
     ⟨7168,[79,83,89],⟨1,0⟩,4⟩,
     ⟨63336448,[71],⟨1,0⟩,-4⟩]))
    (.node
    (.leaf [⟨7168,[79,83,97],⟨1,0⟩,4⟩,
     ⟨63336448,[79],⟨1,0⟩,-4⟩,
     ⟨157007872,[71],⟨1,0⟩,8⟩,
     ⟨157007872,[79],⟨1,0⟩,4⟩])
    (.leaf [⟨15291465728,[],⟨1,0⟩,-8⟩,
     ⟨17090461696,[],⟨1,0⟩,-8⟩,
     ⟨448,[71,79,83,89],⟨1,0⟩,4⟩,
     ⟨2587648,[83,89],⟨1,0⟩,-4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨20224196608,[],⟨1,0⟩,-8⟩,
     ⟨448,[71,79,83,97],⟨1,0⟩,4⟩,
     ⟨2587648,[83,97],⟨1,0⟩,-4⟩])
    (.leaf [⟨21210742784,[],⟨1,0⟩,-8⟩,
     ⟨448,[71,79,89,97],⟨1,0⟩,4⟩,
     ⟨2587648,[89,97],⟨1,0⟩,-4⟩,
     ⟨448,[71,83,89,97],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨23706124288,[],⟨1,0⟩,-8⟩,
     ⟨448,[79,83,89,97],⟨1,0⟩,4⟩,
     ⟨36879417344,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨9812992,[71,79],⟨1,0⟩,4⟩,
     ⟨56679841792,[],⟨1,0⟩,-4⟩,
     ⟨9812992,[71,89],⟨1,0⟩,4⟩,
     ⟨9812992,[79,89],⟨1,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨1792,[71,79,83,89],⟨1,0⟩,8⟩,
     ⟨10350592,[83,89],⟨1,0⟩,-8⟩,
     ⟨1792,[71,79,83,97],⟨1,0⟩,8⟩])
    (.leaf [⟨10350592,[83,97],⟨1,0⟩,-8⟩,
     ⟨1792,[71,79,89,97],⟨1,0⟩,4⟩,
     ⟨15834112,[71,79],⟨1,0⟩,-4⟩,
     ⟨10350592,[89,97],⟨1,0⟩,-4⟩]))
    (.node
    (.leaf [⟨1792,[71,83,89,97],⟨1,0⟩,8⟩,
     ⟨91457830912,[],⟨1,0⟩,4⟩,
     ⟨92735340544,[],⟨1,0⟩,-8⟩,
     ⟨15834112,[71,83],⟨1,0⟩,-4⟩])
    (.leaf [⟨1792,[79,83,89,97],⟨1,0⟩,8⟩,
     ⟨103645380608,[],⟨1,0⟩,-16⟩,
     ⟨15834112,[79,83],⟨1,0⟩,-4⟩,
     ⟨120358633472,[],⟨1,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨134518472704,[],⟨1,0⟩,-8⟩,
     ⟨39251968,[71,79],⟨1,0⟩,8⟩,
     ⟨226719367168,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨39251968,[71,89],⟨1,0⟩,8⟩,
     ⟨39251968,[79,89],⟨1,0⟩,8⟩,
     ⟨63336448,[71,79],⟨1,0⟩,-4⟩,
     ⟨365831323648,[],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨63336448,[71,83],⟨1,0⟩,-8⟩,
     ⟨63336448,[79,83],⟨1,0⟩,-8⟩,
     ⟨112,[71,79,83,89,97],⟨1,0⟩,4⟩,
     ⟨646912,[83,89,97],⟨1,0⟩,-4⟩])
    (.leaf [⟨2453248,[71,79,89],⟨1,0⟩,4⟩,
     ⟨14169960448,[89],⟨1,0⟩,-4⟩,
     ⟨448,[71,79,83,89,97],⟨1,0⟩,12⟩,
     ⟨3958528,[71,79,83],⟨1,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨2587648,[83,89,97],⟨1,0⟩,-12⟩,
     ⟨22864457728,[83],⟨1,0⟩,4⟩,
     ⟨2507800379392,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨9812992,[71,79,89],⟨1,0⟩,12⟩,
     ⟨56679841792,[89],⟨1,0⟩,-12⟩,
     ⟨6862415200256,[],⟨1,0⟩,-8⟩,
     ⟨1792,[71,79,83,89,97],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨15834112,[71,79,83],⟨1,0⟩,-12⟩,
     ⟨10350592,[83,89,97],⟨1,0⟩,-4⟩,
     ⟨91457830912,[83],⟨1,0⟩,12⟩,
     ⟨7669758164992,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨39251968,[71,79,89],⟨1,0⟩,4⟩,
     ⟨226719367168,[89],⟨1,0⟩,-4⟩,
     ⟨63336448,[71,79,83],⟨1,0⟩,-4⟩,
     ⟨365831323648,[83],⟨1,0⟩,4⟩]))))))

def slice3 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨75776,[67],⟨12,0⟩,4⟩,
     ⟨75776,[73],⟨12,0⟩,4⟩,
     ⟨14852096,[],⟨12,0⟩,-4⟩,
     ⟨20914176,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨36675584,[],⟨12,0⟩,-4⟩,
     ⟨59408384,[],⟨12,0⟩,-4⟩,
     ⟨76685312,[],⟨12,0⟩,-16⟩,
     ⟨81913856,[],⟨12,0⟩,-8⟩]))
    (.node
    (.leaf [⟨18944,[67,71],⟨12,0⟩,4⟩,
     ⟨18944,[67,73],⟨12,0⟩,4⟩,
     ⟨18944,[71,73],⟨12,0⟩,4⟩,
     ⟨146702336,[],⟨12,0⟩,-4⟩])
    (.leaf [⟨156704768,[],⟨12,0⟩,-8⟩,
     ⟨3713024,[71],⟨12,0⟩,-4⟩,
     ⟨75776,[67,71],⟨12,0⟩,4⟩,
     ⟨75776,[67,73],⟨12,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨75776,[71,73],⟨12,0⟩,4⟩,
     ⟨536797184,[],⟨12,0⟩,-8⟩,
     ⟨9168896,[73],⟨12,0⟩,-4⟩,
     ⟨920223744,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨982966272,[],⟨12,0⟩,-8⟩,
     ⟨14852096,[71],⟨12,0⟩,-8⟩,
     ⟨1087537152,[],⟨12,0⟩,-8⟩,
     ⟨4736,[67,71,73],⟨12,0⟩,4⟩]))
    (.node
    (.leaf [⟨2147188736,[],⟨12,0⟩,-16⟩,
     ⟨36675584,[73],⟨12,0⟩,-8⟩,
     ⟨36675584,[89],⟨12,0⟩,-4⟩,
     ⟨3987636224,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨4259520512,[],⟨12,0⟩,-8⟩,
     ⟨18944,[67,71,73],⟨12,0⟩,8⟩,
     ⟨18944,[67,71,89],⟨12,0⟩,4⟩,
     ⟨18944,[71,73,89],⟨12,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨18944,[67,79,89],⟨12,0⟩,4⟩,
     ⟨18944,[73,79,89],⟨12,0⟩,4⟩,
     ⟨3713024,[71,89],⟨12,0⟩,-4⟩,
     ⟨3713024,[79,89],⟨12,0⟩,-4⟩])
    (.leaf [⟨9168896,[73,89],⟨12,0⟩,-4⟩,
     ⟨9168896,[79,89],⟨12,0⟩,-4⟩,
     ⟨14852096,[71,89],⟨12,0⟩,-4⟩,
     ⟨14852096,[79,89],⟨12,0⟩,-4⟩]))
    (.node
    (.leaf [⟨4736,[67,71,73,89],⟨12,0⟩,4⟩,
     ⟨4736,[67,71,79,89],⟨12,0⟩,4⟩,
     ⟨4736,[67,73,79,89],⟨12,0⟩,4⟩,
     ⟨27355136,[67,89],⟨12,0⟩,-4⟩])
    (.leaf [⟨4736,[71,73,79,89],⟨12,0⟩,4⟩,
     ⟨27355136,[73,89],⟨12,0⟩,-4⟩,
     ⟨36675584,[73,89],⟨12,0⟩,-4⟩,
     ⟨36675584,[79,89],⟨12,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨928256,[71,79,89],⟨12,0⟩,-4⟩,
     ⟨5361606656,[89],⟨12,0⟩,4⟩,
     ⟨18944,[67,71,73,89],⟨12,0⟩,4⟩,
     ⟨18944,[67,71,79,89],⟨12,0⟩,4⟩])
    (.leaf [⟨18944,[67,73,79,89],⟨12,0⟩,4⟩,
     ⟨109420544,[67,89],⟨12,0⟩,-4⟩,
     ⟨18944,[71,73,79,89],⟨12,0⟩,4⟩,
     ⟨109420544,[73,89],⟨12,0⟩,-4⟩]))
    (.node
    (.leaf [⟨2292224,[73,79,89],⟨12,0⟩,-4⟩,
     ⟨3713024,[71,79,89],⟨12,0⟩,-8⟩,
     ⟨21446426624,[89],⟨12,0⟩,8⟩,
     ⟨1184,[67,71,73,79,89],⟨12,0⟩,4⟩])
    (.leaf [⟨6838784,[67,73,89],⟨12,0⟩,-4⟩,
     ⟨9168896,[73,79,89],⟨12,0⟩,-8⟩,
     ⟨4736,[67,71,73,79,89],⟨12,0⟩,8⟩,
     ⟨27355136,[67,73,89],⟨12,0⟩,-8⟩])))))

def slice4 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨214016,[],⟨10,0⟩,-8⟩,
     ⟨890368,[],⟨10,0⟩,-8⟩,
     ⟨1036288,[],⟨10,0⟩,-8⟩,
     ⟨1742848,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨3561472,[],⟨10,0⟩,-16⟩,
     ⟨4280320,[],⟨10,0⟩,-8⟩,
     ⟨10684416,[],⟨10,0⟩,-8⟩,
     ⟨17807360,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨19689472,[],⟨10,0⟩,-8⟩,
     ⟨24825856,[],⟨10,0⟩,-8⟩,
     ⟨26537984,[],⟨10,0⟩,-8⟩,
     ⟨36810752,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨39176192,[],⟨10,0⟩,-16⟩,
     ⟨42737664,[],⟨10,0⟩,-8⟩,
     ⟨46299136,[],⟨10,0⟩,-8⟩,
     ⟨48799744,[],⟨10,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨71229440,[],⟨10,0⟩,-8⟩,
     ⟨90628096,[],⟨10,0⟩,-8⟩,
     ⟨156704768,[],⟨10,0⟩,-16⟩,
     ⟨185196544,[],⟨10,0⟩,-16⟩])
    (.leaf [⟨327655424,[],⟨10,0⟩,-8⟩,
     ⟨393789440,[],⟨10,0⟩,-8⟩,
     ⟨470114304,[],⟨10,0⟩,-8⟩,
     ⟨496517120,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨530759680,[],⟨10,0⟩,-8⟩,
     ⟨555589632,[],⟨10,0⟩,-8⟩,
     ⟨755032064,[],⟨10,0⟩,-8⟩,
     ⟨783523840,[],⟨10,0⟩,-16⟩])
    (.leaf [⟨925982720,[],⟨10,0⟩,-8⟩,
     ⟨1880457216,[],⟨10,0⟩,-8⟩,
     ⟨2037161984,[],⟨10,0⟩,-8⟩,
     ⟨2222358528,[],⟨10,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2283978752,[],⟨10,0⟩,-8⟩,
     ⟨2441494528,[],⟨10,0⟩,-8⟩,
     ⟨2537586688,[],⟨10,0⟩,-8⟩,
     ⟨3134095360,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨3386589184,[],⟨10,0⟩,-16⟩,
     ⟨3604209664,[],⟨10,0⟩,-16⟩,
     ⟨3703930880,[],⟨10,0⟩,-8⟩,
     ⟨495616,[83,97],⟨10,0⟩,-4⟩]))
    (.node
    (.leaf [⟨4687806464,[],⟨10,0⟩,-8⟩,
     ⟨8148647936,[],⟨10,0⟩,-8⟩,
     ⟨256,[67,71,83,97],⟨10,0⟩,4⟩,
     ⟨256,[71,73,83,97],⟨10,0⟩,4⟩])
    (.leaf [⟨10855972864,[],⟨10,0⟩,-4⟩,
     ⟨14416838656,[],⟨10,0⟩,-8⟩,
     ⟨2166784,[71,97],⟨10,0⟩,-4⟩,
     ⟨17038082048,[],⟨10,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨5607424,[67,71],⟨10,0⟩,4⟩,
     ⟨50176,[71,83,97],⟨10,0⟩,-4⟩,
     ⟨5607424,[71,73],⟨10,0⟩,4⟩,
     ⟨33221410816,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨39261667328,[],⟨10,0⟩,-8⟩,
     ⟨40743239680,[],⟨10,0⟩,-8⟩,
     ⟨43250515968,[],⟨10,0⟩,-8⟩,
     ⟨61568122880,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨67731783680,[],⟨10,0⟩,-8⟩,
     ⟨123904,[73,83,97],⟨10,0⟩,-4⟩,
     ⟨1099055104,[71],⟨10,0⟩,-4⟩,
     ⟨1048723456,[97],⟨10,0⟩,4⟩])
    (.leaf [⟨64,[67,71,73,83,97],⟨10,0⟩,4⟩,
     ⟨187418902528,[],⟨10,0⟩,-8⟩,
     ⟨2713993216,[73],⟨10,0⟩,-4⟩,
     ⟨541696,[67,71,97],⟨10,0⟩,-4⟩,
     ⟨1401856,[67,71,73],⟨10,0⟩,4⟩])))))

def slice5 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨45056,[73],⟨2,0⟩,4⟩,
     ⟨19689472,[],⟨2,0⟩,-8⟩,
     ⟨29016064,[],⟨2,0⟩,-8⟩,
     ⟨11264,[73,83],⟨2,0⟩,4⟩,
     ⟨11264,[73,97],⟨2,0⟩,4⟩])
    (.node
    (.leaf [⟨95338496,[],⟨2,0⟩,-4⟩,
     ⟨178241536,[],⟨2,0⟩,-8⟩,
     ⟨493273088,[],⟨2,0⟩,-8⟩])
    (.leaf [⟨536797184,[],⟨2,0⟩,-8⟩,
     ⟨899497984,[],⟨2,0⟩,-8⟩,
     ⟨1189658624,[],⟨2,0⟩,-8⟩])))
    (.node
    (.leaf [⟨2816,[73,83,97],⟨2,0⟩,4⟩,
     ⟨23834624,[97],⟨2,0⟩,-4⟩,
     ⟨2441494528,[],⟨2,0⟩,-8⟩,
     ⟨3604209664,[],⟨2,0⟩,-8⟩,
     ⟨3701620736,[],⟨2,0⟩,-8⟩])
    (.node
    (.leaf [⟨61681664,[73],⟨2,0⟩,4⟩,
     ⟨11264,[73,79,89],⟨2,0⟩,4⟩,
     ⟨11264,[73,79,97],⟨2,0⟩,4⟩])
    (.leaf [⟨11264,[73,83,97],⟨2,0⟩,4⟩,
     ⟨95338496,[97],⟨2,0⟩,-4⟩,
     ⟨14416838656,[],⟨2,0⟩,-8⟩]))))
    (.node
    (.node
    (.leaf [⟨246726656,[73],⟨2,0⟩,4⟩,
     ⟨36502208512,[],⟨2,0⟩,-8⟩,
     ⟨100917870592,[],⟨2,0⟩,-8⟩,
     ⟨2816,[73,79,83,89],⟨2,0⟩,4⟩,
     ⟨2816,[73,79,83,97],⟨2,0⟩,4⟩])
    (.node
    (.leaf [⟨2816,[73,79,89,97],⟨2,0⟩,4⟩,
     ⟨23834624,[79,89],⟨2,0⟩,-4⟩,
     ⟨23834624,[79,97],⟨2,0⟩,-4⟩])
    (.leaf [⟨61681664,[73,79],⟨2,0⟩,4⟩,
     ⟨429388005376,[],⟨2,0⟩,-8⟩,
     ⟨431278194688,[],⟨2,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨99528704,[73,79],⟨2,0⟩,-4⟩,
     ⟨704,[73,79,83,89,97],⟨2,0⟩,4⟩,
     ⟨5958656,[79,89,97],⟨2,0⟩,-4⟩])
    (.leaf [⟨5986362195968,[],⟨2,0⟩,-8⟩,
     ⟨15420416,[73,79,89],⟨2,0⟩,4⟩,
     ⟨2816,[73,79,83,89,97],⟨2,0⟩,4⟩]))
    (.node
    (.leaf [⟨24882176,[73,79,83],⟨2,0⟩,-4⟩,
     ⟨23834624,[79,89,97],⟨2,0⟩,-4⟩,
     ⟨210602737664,[79],⟨2,0⟩,4⟩])
    (.leaf [⟨61681664,[73,79,89],⟨2,0⟩,4⟩,
     ⟨99528704,[73,79,83],⟨2,0⟩,-4⟩,
     ⟨842410950656,[79],⟨2,0⟩,4⟩])))))

def slice6 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨94208,[67],⟨6,0⟩,4⟩,
     ⟨7254016,[],⟨6,0⟩,-16⟩,
     ⟨45596672,[],⟨6,0⟩,-4⟩,
     ⟨23552,[67,71],⟨6,0⟩,4⟩,
     ⟨128499712,[],⟨6,0⟩,-8⟩])
    (.leaf [⟨23552,[67,97],⟨6,0⟩,4⟩,
     ⟨493273088,[],⟨6,0⟩,-8⟩,
     ⟨551305216,[],⟨6,0⟩,-8⟩,
     ⟨899497984,[],⟨6,0⟩,-8⟩,
     ⟨11399168,[97],⟨6,0⟩,-4⟩]))
    (.node
    (.leaf [⟨1247690752,[],⟨6,0⟩,-8⟩,
     ⟨5888,[67,71,97],⟨6,0⟩,4⟩,
     ⟨45596672,[89],⟨6,0⟩,-4⟩,
     ⟨45596672,[97],⟨6,0⟩,-4⟩,
     ⟨23552,[67,71,89],⟨6,0⟩,4⟩])
    (.leaf [⟨23552,[67,71,97],⟨6,0⟩,4⟩,
     ⟨23552,[67,79,89],⟨6,0⟩,4⟩,
     ⟨23552,[67,79,97],⟨6,0⟩,4⟩,
     ⟨61165862912,[],⟨6,0⟩,-8⟩,
     ⟨68361846784,[],⟨6,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨11399168,[79,89],⟨6,0⟩,-4⟩,
     ⟨80896786432,[],⟨6,0⟩,-8⟩,
     ⟨84842971136,[],⟨6,0⟩,-8⟩,
     ⟨11399168,[79,97],⟨6,0⟩,-4⟩,
     ⟨11399168,[89,97],⟨6,0⟩,-4⟩])
    (.leaf [⟨5888,[67,71,79,89],⟨6,0⟩,4⟩,
     ⟨34009088,[67,89],⟨6,0⟩,-4⟩,
     ⟨5888,[67,71,79,97],⟨6,0⟩,4⟩,
     ⟨34009088,[67,97],⟨6,0⟩,-4⟩,
     ⟨5888,[67,71,89,97],⟨6,0⟩,4⟩]))
    (.node
    (.leaf [⟨5888,[67,79,89,97],⟨6,0⟩,4⟩,
     ⟨402892193792,[],⟨6,0⟩,4⟩,
     ⟨208105472,[67,71],⟨6,0⟩,-4⟩,
     ⟨208105472,[67,79],⟨6,0⟩,-4⟩,
     ⟨2849792,[79,89,97],⟨6,0⟩,-4⟩])
    (.leaf [⟨1472,[67,71,79,89,97],⟨6,0⟩,4⟩,
     ⟨8502272,[67,89,97],⟨6,0⟩,-4⟩,
     ⟨100723048448,[79],⟨6,0⟩,4⟩,
     ⟨52026368,[67,71,79],⟨6,0⟩,-4⟩,
     ⟨300504301568,[67],⟨6,0⟩,4⟩]))))

def slice7 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨890368,[],⟨16,12⟩,-8⟩,
     ⟨3561472,[],⟨16,12⟩,-16⟩,
     ⟨10684416,[],⟨16,12⟩,-8⟩,
     ⟨17807360,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨39176192,[],⟨16,12⟩,-16⟩,
     ⟨42737664,[],⟨16,12⟩,-8⟩,
     ⟨46299136,[],⟨16,12⟩,-8⟩,
     ⟨67667968,[],⟨16,12⟩,-8⟩,
     ⟨71229440,[],⟨16,12⟩,-8⟩]))
    (.node
    (.leaf [⟨156704768,[],⟨16,12⟩,-24⟩,
     ⟨185196544,[],⟨16,12⟩,-16⟩,
     ⟨327655424,[],⟨16,12⟩,-8⟩,
     ⟨470114304,[],⟨16,12⟩,-8⟩,
     ⟨555589632,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨755032064,[],⟨16,12⟩,-8⟩,
     ⟨783523840,[],⟨16,12⟩,-16⟩,
     ⟨812015616,[],⟨16,12⟩,-8⟩,
     ⟨925982720,[],⟨16,12⟩,-8⟩,
     ⟨1353359360,[],⟨16,12⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨1363755008,[],⟨50,13⟩,4⟩,
     ⟨1880457216,[],⟨16,12⟩,-8⟩,
     ⟨2037161984,[],⟨16,12⟩,-8⟩,
     ⟨2222358528,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨2977390592,[],⟨16,12⟩,-8⟩,
     ⟨3134095360,[],⟨16,12⟩,-8⟩,
     ⟨3604209664,[],⟨16,12⟩,-16⟩,
     ⟨3703930880,[],⟨16,12⟩,-8⟩,
     ⟨6895009792,[],⟨16,12⟩,-4⟩]))
    (.node
    (.leaf [⟨8148647936,[],⟨16,12⟩,-8⟩,
     ⟨14416838656,[],⟨16,12⟩,-16⟩,
     ⟨3561472,[67,71],⟨16,12⟩,4⟩,
     ⟨17038082048,[],⟨16,12⟩,-8⟩,
     ⟨3561472,[71,73],⟨16,12⟩,4⟩])
    (.leaf [⟨3561472,[67,79],⟨16,12⟩,4⟩,
     ⟨3561472,[73,79],⟨16,12⟩,4⟩,
     ⟨33221410816,[],⟨16,12⟩,-8⟩,
     ⟨39261667328,[],⟨16,12⟩,-8⟩,
     ⟨40743239680,[],⟨16,12⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨43250515968,[],⟨16,12⟩,-8⟩,
     ⟨698048512,[71],⟨16,12⟩,-4⟩,
     ⟨698048512,[79],⟨16,12⟩,-4⟩,
     ⟨57382436864,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨59547811840,[],⟨16,12⟩,-8⟩,
     ⟨74705436672,[],⟨16,12⟩,-8⟩,
     ⟨92735340544,[],⟨50,13⟩,4⟩,
     ⟨1363755008,[79],⟨50,13⟩,-4⟩,
     ⟨1723752448,[73],⟨16,12⟩,-4⟩]))
    (.node
    (.leaf [⟨1723752448,[79],⟨16,12⟩,-4⟩,
     ⟨187418902528,[],⟨16,12⟩,-8⟩,
     ⟨2792194048,[71],⟨16,12⟩,-4⟩,
     ⟨2792194048,[79],⟨16,12⟩,-4⟩,
     ⟨273919934464,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨890368,[67,71,73],⟨16,12⟩,4⟩,
     ⟨890368,[67,71,79],⟨16,12⟩,4⟩,
     ⟨890368,[67,73,79],⟨16,12⟩,4⟩,
     ⟨5142765568,[67],⟨16,12⟩,-4⟩,
     ⟨890368,[71,73,79],⟨16,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨5142765568,[73],⟨16,12⟩,-4⟩,
     ⟨6895009792,[73],⟨16,12⟩,-4⟩,
     ⟨6895009792,[79],⟨16,12⟩,-4⟩,
     ⟨174512128,[71,79],⟨16,12⟩,-4⟩])
    (.leaf [⟨1007982051328,[],⟨16,12⟩,4⟩,
     ⟨3561472,[67,71,73],⟨16,12⟩,4⟩,
     ⟨3561472,[67,71,79],⟨16,12⟩,4⟩,
     ⟨3561472,[67,73,79],⟨16,12⟩,4⟩,
     ⟨20571062272,[67],⟨16,12⟩,-4⟩]))
    (.node
    (.leaf [⟨3561472,[71,73,79],⟨16,12⟩,4⟩,
     ⟨20571062272,[73],⟨16,12⟩,-4⟩,
     ⟨430938112,[73,79],⟨16,12⟩,-4⟩,
     ⟨698048512,[71,79],⟨16,12⟩,-8⟩,
     ⟨4031928205312,[],⟨16,12⟩,8⟩])
    (.leaf [⟨222592,[67,71,73,79],⟨16,12⟩,4⟩,
     ⟨1285691392,[67,73],⟨16,12⟩,-4⟩,
     ⟨1723752448,[73,79],⟨16,12⟩,-8⟩,
     ⟨890368,[67,71,73,79],⟨16,12⟩,8⟩,
     ⟨5142765568,[67,73],⟨16,12⟩,-8⟩])))))

def slice8 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨214016,[],⟨14,0⟩,-8⟩,
     ⟨1813504,[],⟨13,2⟩,4⟩,
     ⟨4280320,[],⟨14,0⟩,-8⟩,
     ⟨5992448,[],⟨14,0⟩,-8⟩])
    (.leaf [⟨7254016,[],⟨13,2⟩,12⟩,
     ⟨19689472,[],⟨14,0⟩,-8⟩,
     ⟨24825856,[],⟨14,0⟩,-8⟩,
     ⟨26537984,[],⟨14,0⟩,-8⟩]))
    (.node
    (.leaf [⟨36810752,[],⟨14,0⟩,-8⟩,
     ⟨67667968,[],⟨934,12⟩,4⟩,
     ⟨123318272,[],⟨13,2⟩,4⟩,
     ⟨137826304,[],⟨14,6⟩,-8⟩])
    (.leaf [⟨137826304,[],⟨14,13⟩,4⟩,
     ⟨224874496,[],⟨13,2⟩,4⟩,
     ⟨270671872,[],⟨934,12⟩,8⟩,
     ⟨297414656,[],⟨13,2⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨306741248,[],⟨90,2⟩,4⟩,
     ⟨311922688,[],⟨13,2⟩,4⟩,
     ⟨393789440,[],⟨14,0⟩,-8⟩,
     ⟨493273088,[],⟨13,2⟩,8⟩])
    (.leaf [⟨496517120,[],⟨14,0⟩,-8⟩,
     ⟨530759680,[],⟨14,0⟩,-8⟩,
     ⟨551305216,[],⟨14,6⟩,-16⟩,
     ⟨551305216,[],⟨14,13⟩,8⟩]))
    (.node
    (.leaf [⟨7254016,[97],⟨13,2⟩,-4⟩,
     ⟨812015616,[],⟨934,12⟩,4⟩,
     ⟨899497984,[],⟨13,2⟩,8⟩,
     ⟨1030701056,[],⟨14,0⟩,-8⟩])
    (.leaf [⟨1126580224,[],⟨2804,1⟩,4⟩,
     ⟨1189658624,[],⟨13,2⟩,4⟩,
     ⟨1247690752,[],⟨13,2⟩,8⟩,
     ⟨1266974720,[],⟨14,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1353359360,[],⟨934,12⟩,4⟩,
     ⟨1363755008,[],⟨118,2⟩,-8⟩,
     ⟨1769979904,[],⟨13,2⟩,4⟩,
     ⟨2283978752,[],⟨14,0⟩,-8⟩])
    (.leaf [⟨2441494528,[],⟨14,0⟩,-8⟩,
     ⟨2977390592,[],⟨934,12⟩,4⟩,
     ⟨3248062464,[],⟨934,12⟩,4⟩,
     ⟨3386589184,[],⟨14,0⟩,-16⟩]))
    (.node
    (.leaf [⟨4687806464,[],⟨14,0⟩,-8⟩,
     ⟨5413437440,[],⟨934,12⟩,4⟩,
     ⟨856064,[73,89],⟨14,0⟩,4⟩,
     ⟨5828083712,[],⟨14,0⟩,-8⟩])
    (.leaf [⟨856064,[73,97],⟨14,0⟩,4⟩,
     ⟨6225453056,[],⟨934,12⟩,4⟩,
     ⟨78757888,[89],⟨14,6⟩,4⟩,
     ⟨78757888,[97],⟨14,6⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨123977728,[71],⟨16,13⟩,4⟩,
     ⟨123977728,[79],⟨16,13⟩,4⟩,
     ⟨160940032,[73],⟨16,14⟩,4⟩,
     ⟨11909562368,[],⟨934,12⟩,4⟩])
    (.leaf [⟨14416838656,[],⟨90,2⟩,-8⟩,
     ⟨15291465728,[],⟨13,2⟩,4⟩,
     ⟨194822144,[79],⟨118,2⟩,4⟩,
     ⟨17090461696,[],⟨14,13⟩,4⟩]))
    (.node
    (.leaf [⟨270671872,[67],⟨934,12⟩,-4⟩,
     ⟨270671872,[73],⟨934,12⟩,-4⟩,
     ⟨20224196608,[],⟨13,2⟩,4⟩,
     ⟨21210742784,[],⟨13,2⟩,4⟩])
    (.leaf [⟨22603513856,[],⟨14,13⟩,4⟩,
     ⟨23706124288,[],⟨14,6⟩,-8⟩,
     ⟨23706124288,[],⟨14,13⟩,4⟩,
     ⟨24901812224,[],⟨934,12⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨36879417344,[],⟨13,2⟩,4⟩,
     ⟨40796585984,[],⟨14,0⟩,-8⟩,
     ⟨551305216,[89],⟨14,13⟩,-4⟩,
     ⟨7254016,[79,89],⟨13,2⟩,-4⟩])
    (.leaf [⟨53051686912,[],⟨934,12⟩,4⟩,
     ⟨551305216,[97],⟨14,13⟩,-4⟩,
     ⟨7254016,[79,97],⟨13,2⟩,-4⟩,
     ⟨57382436864,[],⟨934,12⟩,4⟩]))
    (.node
    (.leaf [⟨59547811840,[],⟨934,12⟩,4⟩,
     ⟨61165862912,[],⟨13,2⟩,4⟩,
     ⟨61568122880,[],⟨14,0⟩,-8⟩,
     ⟨67731783680,[],⟨14,0⟩,-8⟩])
    (.leaf [⟨68361846784,[],⟨14,6⟩,-8⟩,
     ⟨68361846784,[],⟨14,13⟩,4⟩,
     ⟨74705436672,[],⟨934,12⟩,4⟩,
     ⟨80896786432,[],⟨13,2⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨84842971136,[],⟨13,2⟩,4⟩,
     ⟨90414055424,[],⟨14,0⟩,-8⟩,
     ⟨90414055424,[],⟨14,13⟩,4⟩,
     ⟨1126580224,[83],⟨2804,1⟩,-4⟩])
    (.leaf [⟨94824497152,[],⟨14,6⟩,-8⟩,
     ⟨94824497152,[],⟨14,13⟩,4⟩,
     ⟨103645380608,[],⟨14,0⟩,-8⟩,
     ⟨103645380608,[],⟨16,13⟩,-8⟩]))
    (.node
    (.leaf [⟨103645380608,[],⟨2804,1⟩,4⟩,
     ⟨214016,[73,83,89],⟨14,0⟩,4⟩,
     ⟨120358633472,[],⟨13,2⟩,4⟩,
     ⟨214016,[73,83,97],⟨14,0⟩,4⟩])
    (.leaf [⟨130683305984,[],⟨2804,1⟩,4⟩,
     ⟨134518472704,[],⟨14,6⟩,-8⟩,
     ⟨134518472704,[],⟨14,13⟩,4⟩,
     ⟨214016,[73,89,97],⟨14,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1811431424,[89],⟨14,0⟩,-4⟩,
     ⟨19689472,[89,97],⟨14,6⟩,4⟩,
     ⟨30994432,[71,79],⟨16,13⟩,4⟩,
     ⟨1811431424,[97],⟨14,0⟩,-4⟩])
    (.leaf [⟨179023839232,[],⟨16,13⟩,-4⟩,
     ⟨40235008,[73,83],⟨16,14⟩,4⟩,
     ⟨273919934464,[],⟨934,12⟩,4⟩,
     ⟨67667968,[67,73],⟨934,12⟩,-4⟩]))
    (.node
    (.leaf [⟨340549107712,[],⟨16,14⟩,-4⟩,
     ⟨4687806464,[73],⟨14,0⟩,4⟩,
     ⟨76685312,[79,89],⟨90,2⟩,4⟩,
     ⟨7564181504,[73],⟨14,0⟩,-4⟩])
    (.leaf [⟨695904698368,[],⟨14,6⟩,-4⟩,
     ⟨137826304,[89,97],⟨14,13⟩,-4⟩,
     ⟨1813504,[79,89,97],⟨13,2⟩,-4⟩,
     ⟨1917439541248,[],⟨14,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨2507800379392,[],⟨13,2⟩,4⟩,
     ⟨53504,[73,83,89,97],⟨14,0⟩,4⟩,
     ⟨2802835718144,[],⟨14,0⟩,-8⟩,
     ⟨2802835718144,[],⟨14,13⟩,4⟩])
    (.leaf [⟨452857856,[89,97],⟨14,0⟩,-4⟩,
     ⟨4871332888576,[],⟨14,13⟩,4⟩,
     ⟨64096485376,[79],⟨13,2⟩,4⟩,
     ⟨6690640101376,[],⟨14,0⟩,-8⟩]))
    (.node
    (.leaf [⟨1171951616,[73,89],⟨14,0⟩,4⟩,
     ⟨214016,[73,83,89,97],⟨14,0⟩,4⟩,
     ⟨1891045376,[73,83],⟨14,0⟩,-4⟩,
     ⟨1811431424,[89,97],⟨14,0⟩,-4⟩])
    (.leaf [⟨16005808062464,[],⟨14,0⟩,4⟩,
     ⟨4687806464,[73,89],⟨14,0⟩,4⟩,
     ⟨7564181504,[73,83],⟨14,0⟩,-4⟩,
     ⟨64023232249856,[],⟨14,0⟩,4⟩]))))))

def slice9 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨214016,[],⟨164,0⟩,4⟩,
     ⟨1261568,[],⟨2,1⟩,4⟩,
     ⟨4280320,[],⟨164,0⟩,4⟩])
    (.leaf [⟨7254016,[],⟨2,1⟩,-16⟩,
     ⟨19689472,[],⟨164,0⟩,8⟩,
     ⟨24825856,[],⟨164,0⟩,4⟩]))
    (.node
    (.leaf [⟨315392,[83],⟨2,1⟩,4⟩,
     ⟨26537984,[],⟨164,0⟩,4⟩,
     ⟨315392,[97],⟨2,1⟩,4⟩])
    (.leaf [⟨36810752,[],⟨164,0⟩,4⟩,
     ⟨40235008,[],⟨560,0⟩,-8⟩,
     ⟨63348736,[],⟨32,12⟩,-8⟩,
     ⟨93356032,[],⟨32,25⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨146702336,[],⟨12,10⟩,-4⟩,
     ⟨3334144,[73],⟨32,12⟩,4⟩,
     ⟨75776,[67,71],⟨12,10⟩,4⟩])
    (.leaf [⟨75776,[71,73],⟨12,10⟩,4⟩,
     ⟨393789440,[],⟨164,0⟩,4⟩,
     ⟨493273088,[],⟨2,1⟩,-8⟩,
     ⟨496517120,[],⟨164,0⟩,4⟩]))
    (.node
    (.leaf [⟨530759680,[],⟨164,0⟩,4⟩,
     ⟨551305216,[],⟨2,1⟩,-16⟩,
     ⟨78848,[83,97],⟨2,1⟩,4⟩])
    (.leaf [⟨695123968,[],⟨2,1⟩,-8⟩,
     ⟨736215040,[],⟨164,0⟩,4⟩,
     ⟨804700160,[],⟨560,0⟩,-8⟩,
     ⟨899497984,[],⟨2,1⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨14852096,[71],⟨12,10⟩,-4⟩,
     ⟨1126580224,[],⟨2,1⟩,-8⟩,
     ⟨1247690752,[],⟨2,1⟩,-8⟩])
    (.leaf [⟨1266974720,[],⟨12,10⟩,-8⟩,
     ⟨1363755008,[],⟨50,6⟩,-8⟩,
     ⟨1727086592,[],⟨2,1⟩,4⟩,
     ⟨1773764608,[],⟨32,25⟩,-8⟩]))
    (.node
    (.leaf [⟨315392,[79,89],⟨2,1⟩,4⟩,
     ⟨2283978752,[],⟨164,0⟩,4⟩,
     ⟨315392,[79,97],⟨2,1⟩,4⟩])
    (.leaf [⟨2441494528,[],⟨164,0⟩,8⟩,
     ⟨315392,[83,97],⟨2,1⟩,4⟩,
     ⟨36675584,[73],⟨12,10⟩,-4⟩,
     ⟨3078406144,[],⟨164,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨3134095360,[],⟨32,12⟩,-8⟩,
     ⟨3386589184,[],⟨164,0⟩,8⟩,
     ⟨3604209664,[],⟨186,90⟩,-8⟩])
    (.leaf [⟨3701620736,[],⟨560,0⟩,-8⟩,
     ⟨4270047232,[],⟨164,0⟩,4⟩,
     ⟨4667260928,[],⟨560,0⟩,-8⟩,
     ⟨4687806464,[],⟨164,0⟩,4⟩]))
    (.node
    (.leaf [⟨59293696,[83],⟨560,1⟩,4⟩,
     ⟨5828083712,[],⟨12,10⟩,-8⟩,
     ⟨5828083712,[],⟨32,12⟩,-8⟩])
    (.leaf [⟨6225453056,[],⟨12,10⟩,-8⟩,
     ⟨18944,[67,71,73],⟨12,10⟩,4⟩,
     ⟨6908346368,[],⟨2,1⟩,4⟩,
     ⟨8572174336,[],⟨186,6⟩,-4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1789952,[67,89],⟨34,0⟩,4⟩,
     ⟨1789952,[67,97],⟨34,0⟩,4⟩,
     ⟨2117632,[73,83],⟨560,0⟩,4⟩])
    (.leaf [⟨14416838656,[],⟨186,90⟩,-8⟩,
     ⟨194822144,[79],⟨50,6⟩,4⟩,
     ⟨17090461696,[],⟨2,1⟩,-8⟩]))
    (.node
    (.leaf [⟨17923637248,[],⟨560,0⟩,-4⟩,
     ⟨4427776,[67,71],⟨186,6⟩,4⟩,
     ⟨22603513856,[],⟨2,1⟩,-8⟩])
    (.leaf [⟨25911345152,[],⟨186,6⟩,-8⟩,
     ⟨40796585984,[],⟨181,14⟩,4⟩,
     ⟨78848,[79,83,89],⟨2,1⟩,4⟩,
     ⟨48829890560,[],⟨164,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨78848,[79,83,97],⟨2,1⟩,4⟩,
     ⟨51114246144,[],⟨12,10⟩,-8⟩,
     ⟨78848,[79,89,97],⟨2,1⟩,4⟩])
    (.leaf [⟨61165862912,[],⟨2,1⟩,-8⟩,
     ⟨61568122880,[],⟨164,0⟩,4⟩,
     ⟨67731783680,[],⟨164,0⟩,4⟩,
     ⟨68361846784,[],⟨2,1⟩,-8⟩]))
    (.node
    (.leaf [⟨74032414720,[],⟨560,0⟩,-8⟩,
     ⟨80896786432,[],⟨2,1⟩,-8⟩,
     ⟨84842971136,[],⟨2,1⟩,-8⟩])
    (.leaf [⟨85400944640,[],⟨164,0⟩,4⟩,
     ⟨88034738176,[],⟨2,1⟩,-8⟩,
     ⟨92735340544,[],⟨50,6⟩,-8⟩,
     ⟨93345218560,[],⟨560,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨93756129280,[],⟨164,0⟩,4⟩,
     ⟨94824497152,[],⟨34,0⟩,-8⟩,
     ⟨103645380608,[],⟨560,1⟩,-8⟩])
    (.leaf [⟨214016,[73,83,97],⟨164,0⟩,-4⟩,
     ⟨130683305984,[],⟨2,1⟩,-8⟩,
     ⟨131258580992,[],⟨2,1⟩,-8⟩,
     ⟨1727086592,[79],⟨2,1⟩,4⟩]))
    (.node
    (.leaf [⟨158585225216,[],⟨186,90⟩,-4⟩,
     ⟨1811431424,[97],⟨164,0⟩,4⟩,
     ⟨2786803712,[79],⟨2,1⟩,-4⟩])
    (.leaf [⟨447488,[67,89,97],⟨34,0⟩,4⟩,
     ⟨283213365248,[],⟨164,0⟩,4⟩,
     ⟨4687806464,[73],⟨164,0⟩,-4⟩,
     ⟨81913856,[67,71],⟨186,90⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨392844345344,[],⟨164,0⟩,4⟩,
     ⟨431278194688,[],⟨164,0⟩,4⟩,
     ⟨634340900864,[],⟨186,90⟩,-4⟩])
    (.leaf [⟨15816015872,[67],⟨34,0⟩,-4⟩,
     ⟨19712,[79,83,89,97],⟨2,1⟩,4⟩,
     ⟨327655424,[67,71],⟨186,90⟩,4⟩,
     ⟨431771648,[79,89],⟨2,1⟩,4⟩]))
    (.node
    (.leaf [⟨40796585984,[89],⟨181,14⟩,-4⟩,
     ⟨78848,[79,83,89,97],⟨2,1⟩,4⟩,
     ⟨696700928,[79,83],⟨2,1⟩,-4⟩])
    (.leaf [⟨6690640101376,[],⟨181,14⟩,4⟩,
     ⟨7669758164992,[],⟨2,1⟩,-8⟩,
     ⟨1727086592,[79,89],⟨2,1⟩,4⟩,
     ⟨2786803712,[79,83],⟨2,1⟩,-4⟩]))))))

def slice10 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1036288,[],⟨6,2⟩,-8⟩,
     ⟨1813504,[],⟨6,2⟩,-8⟩,
     ⟨4145152,[],⟨6,2⟩,4⟩])
    (.leaf [⟨5992448,[],⟨164,1⟩,4⟩,
     ⟨7254016,[],⟨6,2⟩,-8⟩,
     ⟨19689472,[],⟨54,0⟩,-8⟩]))
    (.node
    (.leaf [⟨67667968,[],⟨54,0⟩,-8⟩,
     ⟨99721216,[],⟨373,12⟩,4⟩,
     ⟨1036288,[97],⟨6,2⟩,4⟩])
    (.leaf [⟨123318272,[],⟨6,2⟩,-8⟩,
     ⟨132456448,[],⟨54,0⟩,-8⟩,
     ⟨137826304,[],⟨164,13⟩,4⟩,
     ⟨161251328,[],⟨109,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨194822144,[],⟨6,2⟩,-8⟩,
     ⟨224874496,[],⟨6,2⟩,-8⟩,
     ⟨270671872,[],⟨54,12⟩,-16⟩])
    (.leaf [⟨297414656,[],⟨6,2⟩,-8⟩,
     ⟨311922688,[],⟨6,2⟩,-8⟩,
     ⟨5758976,[67],⟨54,12⟩,4⟩]))
    (.node
    (.leaf [⟨5758976,[73],⟨54,12⟩,4⟩,
     ⟨551305216,[],⟨54,0⟩,-8⟩,
     ⟨551305216,[],⟨164,1⟩,4⟩])
    (.leaf [⟨551305216,[],⟨164,13⟩,8⟩,
     ⟨695123968,[],⟨54,0⟩,-8⟩,
     ⟨695123968,[],⟨164,1⟩,4⟩,
     ⟨743063552,[],⟨164,1⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨812015616,[],⟨54,0⟩,-8⟩,
     ⟨1030701056,[],⟨164,1⟩,4⟩,
     ⟨1128759296,[],⟨54,12⟩,-4⟩])
    (.leaf [⟨1247690752,[],⟨6,2⟩,-8⟩,
     ⟨1353359360,[],⟨54,0⟩,-8⟩,
     ⟨1589477376,[],⟨54,0⟩,-8⟩]))
    (.node
    (.leaf [⟨1769979904,[],⟨6,2⟩,-8⟩,
     ⟨2441494528,[],⟨54,0⟩,-8⟩,
     ⟨2977390592,[],⟨54,0⟩,-8⟩])
    (.leaf [⟨3248062464,[],⟨54,12⟩,-8⟩,
     ⟨3708780544,[],⟨54,0⟩,-8⟩,
     ⟨7168,[71,83,97],⟨21,0⟩,4⟩,
     ⟨4387733504,[],⟨373,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨5185503232,[],⟨373,12⟩,4⟩,
     ⟨5413437440,[],⟨54,12⟩,-8⟩,
     ⟨5828083712,[],⟨6,4⟩,-8⟩])
    (.leaf [⟨1439744,[67,73],⟨54,12⟩,4⟩,
     ⟨99721216,[71],⟨25,16⟩,4⟩,
     ⟨99721216,[71],⟨373,12⟩,-4⟩]))
    (.node
    (.leaf [⟨1036288,[79,89],⟨6,2⟩,4⟩,
     ⟨7578812416,[],⟨109,12⟩,-8⟩,
     ⟨99721216,[79],⟨25,16⟩,4⟩])
    (.leaf [⟨1036288,[79,97],⟨6,2⟩,4⟩,
     ⟨19456,[67,83,97],⟨54,0⟩,4⟩,
     ⟨1789952,[67,89],⟨6,4⟩,4⟩,
     ⟨157007872,[71],⟨21,0⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨19456,[73,83,97],⟨54,0⟩,4⟩,
     ⟨1789952,[67,97],⟨6,4⟩,4⟩,
     ⟨11909562368,[],⟨54,12⟩,-8⟩])
    (.leaf [⟨137826304,[97],⟨164,13⟩,-4⟩,
     ⟨15291465728,[],⟨6,2⟩,-8⟩,
     ⟨164675584,[97],⟨54,0⟩,-4⟩]))
    (.node
    (.leaf [⟨17090461696,[],⟨6,4⟩,-8⟩,
     ⟨17090461696,[],⟨164,13⟩,4⟩,
     ⟨20224196608,[],⟨6,2⟩,-8⟩])
    (.leaf [⟨21210742784,[],⟨6,2⟩,-8⟩,
     ⟨22603513856,[],⟨6,4⟩,-8⟩,
     ⟨23706124288,[],⟨164,13⟩,4⟩,
     ⟨24901812224,[],⟨54,12⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨426164224,[67],⟨54,0⟩,4⟩,
     ⟨3813376,[83,97],⟨54,0⟩,-4⟩,
     ⟨426164224,[73],⟨54,0⟩,4⟩])
    (.leaf [⟨36879417344,[],⟨6,2⟩,-8⟩,
     ⟨5992448,[83,97],⟨164,1⟩,-4⟩,
     ⟨551305216,[97],⟨164,13⟩,-8⟩]))
    (.node
    (.leaf [⟨57382436864,[],⟨54,0⟩,-8⟩,
     ⟨59547811840,[],⟨54,0⟩,-8⟩,
     ⟨68361846784,[],⟨164,1⟩,4⟩])
    (.leaf [⟨68361846784,[],⟨164,13⟩,8⟩,
     ⟨74705436672,[],⟨54,0⟩,-8⟩,
     ⟨83528187904,[],⟨54,0⟩,-4⟩,
     ⟨86195372032,[],⟨164,1⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨94824497152,[],⟨6,4⟩,-8⟩,
     ⟨94824497152,[],⟨21,0⟩,-8⟩,
     ⟨94824497152,[],⟨164,1⟩,4⟩])
    (.leaf [⟨94824497152,[],⟨164,13⟩,8⟩,
     ⟨100917870592,[],⟨181,50⟩,4⟩,
     ⟨119561322496,[],⟨164,1⟩,4⟩]))
    (.node
    (.leaf [⟨120358633472,[],⟨6,2⟩,-8⟩,
     ⟨131258580992,[],⟨54,0⟩,-8⟩,
     ⟨24930304,[71,79],⟨25,16⟩,4⟩])
    (.leaf [⟨143997435904,[],⟨25,16⟩,-4⟩,
     ⟨2293587968,[71],⟨186,181⟩,4⟩,
     ⟨259072,[79,89,97],⟨6,2⟩,4⟩,
     ⟨4864,[67,73,83,97],⟨54,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨447488,[67,89,97],⟨6,4⟩,4⟩,
     ⟨41168896,[67,97],⟨54,0⟩,-4⟩,
     ⟨273919934464,[],⟨54,0⟩,-8⟩])
    (.leaf [⟨431278194688,[],⟨54,0⟩,-8⟩,
     ⟨106541056,[67,73],⟨54,0⟩,4⟩,
     ⟨99721216,[71,79],⟨25,16⟩,4⟩,
     ⟨575989743616,[],⟨25,16⟩,-4⟩]))
    (.node
    (.leaf [⟨9174351872,[71],⟨186,181⟩,4⟩,
     ⟨9156640768,[79],⟨6,2⟩,-4⟩,
     ⟨15816015872,[67],⟨6,4⟩,-4⟩])
    (.leaf [⟨1917439541248,[],⟨186,181⟩,-8⟩,
     ⟨2507800379392,[],⟨6,2⟩,-8⟩,
     ⟨6862415200256,[],⟨181,50⟩,4⟩,
     ⟨100917870592,[79],⟨181,50⟩,-4⟩]))))))

def slice11 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1742848,[],⟨90,10⟩,4⟩,
     ⟨2637824,[],⟨13,0⟩,4⟩,
     ⟨20914176,[],⟨90,10⟩,4⟩])
    (.leaf [⟨29016064,[],⟨13,0⟩,-8⟩,
     ⟨659456,[71],⟨13,0⟩,4⟩,
     ⟨544768,[89],⟨4,1⟩,4⟩]))
    (.node
    (.leaf [⟨48799744,[],⟨181,0⟩,-8⟩,
     ⟨544768,[97],⟨4,1⟩,4⟩,
     ⟨659456,[97],⟨13,0⟩,4⟩])
    (.leaf [⟨76685312,[],⟨90,10⟩,8⟩,
     ⟨90628096,[],⟨90,10⟩,4⟩,
     ⟨99721216,[],⟨186,25⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨161251328,[],⟨54,25⟩,4⟩,
     ⟨195198976,[],⟨181,0⟩,4⟩,
     ⟨3334144,[73],⟨38,0⟩,4⟩])
    (.leaf [⟨493273088,[],⟨13,0⟩,-8⟩,
     ⟨536797184,[],⟨181,0⟩,-8⟩,
     ⟨899497984,[],⟨13,0⟩,-8⟩]))
    (.node
    (.leaf [⟨920223744,[],⟨90,10⟩,4⟩,
     ⟨136192,[83,89],⟨4,1⟩,4⟩,
     ⟨1087537152,[],⟨90,10⟩,4⟩])
    (.leaf [⟨136192,[83,97],⟨4,1⟩,4⟩,
     ⟨164864,[71,97],⟨13,0⟩,4⟩,
     ⟨136192,[89,97],⟨4,1⟩,4⟩,
     ⟨1189658624,[],⟨13,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1363755008,[],⟨237,2⟩,4⟩,
     ⟨2147188736,[],⟨13,0⟩,-8⟩,
     ⟨2537586688,[],⟨181,0⟩,-8⟩])
    (.leaf [⟨2983149568,[],⟨4,1⟩,4⟩,
     ⟨3374153728,[],⟨90,10⟩,4⟩,
     ⟨48799744,[71],⟨181,0⟩,4⟩]))
    (.node
    (.leaf [⟨3708780544,[],⟨181,0⟩,-8⟩,
     ⟨3987636224,[],⟨90,10⟩,4⟩,
     ⟨544768,[83,89],⟨4,1⟩,4⟩])
    (.leaf [⟨659456,[71,89],⟨13,0⟩,4⟩,
     ⟨544768,[83,97],⟨4,1⟩,4⟩,
     ⟨4387733504,[],⟨186,25⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨659456,[71,97],⟨13,0⟩,4⟩,
     ⟨659456,[79,89],⟨13,0⟩,4⟩,
     ⟨4813570048,[],⟨4,1⟩,-4⟩])
    (.leaf [⟨659456,[79,97],⟨13,0⟩,4⟩,
     ⟨5185503232,[],⟨186,25⟩,4⟩,
     ⟨5828083712,[],⟨38,0⟩,-8⟩]))
    (.node
    (.leaf [⟨99721216,[71],⟨186,25⟩,-4⟩,
     ⟨7578812416,[],⟨54,25⟩,-8⟩,
     ⟨1742848,[67,71],⟨90,10⟩,-4⟩])
    (.leaf [⟨8572174336,[],⟨118,0⟩,-4⟩,
     ⟨11932598272,[],⟨4,1⟩,4⟩,
     ⟨270671872,[67],⟨84,12⟩,4⟩,
     ⟨270671872,[73],⟨84,12⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨4427776,[67,71],⟨118,0⟩,4⟩,
     ⟨4427776,[67,79],⟨118,0⟩,4⟩,
     ⟨34048,[83,89,97],⟨4,1⟩,4⟩])
    (.leaf [⟨25229467648,[],⟨560,181⟩,4⟩,
     ⟨36502208512,[],⟨181,0⟩,-8⟩,
     ⟨40796585984,[],⟨181,0⟩,-8⟩]))
    (.node
    (.leaf [⟨53051686912,[],⟨84,12⟩,-4⟩,
     ⟨745787392,[89],⟨4,1⟩,4⟩,
     ⟨164864,[71,79,89],⟨13,0⟩,4⟩])
    (.leaf [⟨952254464,[89],⟨13,0⟩,-4⟩,
     ⟨164864,[71,79,97],⟨13,0⟩,4⟩,
     ⟨90414055424,[],⟨13,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨952254464,[97],⟨13,0⟩,-4⟩,
     ⟨92735340544,[],⟨13,0⟩,-8⟩,
     ⟨92735340544,[],⟨237,2⟩,4⟩])
    (.leaf [⟨136192,[83,89,97],⟨4,1⟩,8⟩,
     ⟨1203392512,[83],⟨4,1⟩,-4⟩,
     ⟨100917870592,[],⟨560,181⟩,12⟩]))
    (.node
    (.leaf [⟨164864,[71,89,97],⟨13,0⟩,4⟩,
     ⟨1363755008,[79],⟨237,2⟩,-4⟩,
     ⟨164864,[79,89,97],⟨13,0⟩,4⟩])
    (.leaf [⟨2143043584,[79],⟨118,0⟩,-4⟩,
     ⟨212206747648,[],⟨84,12⟩,-4⟩,
     ⟨2983149568,[89],⟨4,1⟩,8⟩,
     ⟨48799744,[71,89],⟨181,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨67667968,[67,73],⟨84,12⟩,4⟩,
     ⟨48799744,[79,89],⟨181,0⟩,4⟩,
     ⟨4813570048,[83],⟨4,1⟩,-8⟩])
    (.leaf [⟨403671482368,[],⟨560,181⟩,4⟩,
     ⟨5826953216,[71],⟨13,0⟩,-4⟩,
     ⟨1106944,[67,71,79],⟨118,0⟩,4⟩]))
    (.node
    (.leaf [⟨6225453056,[67],⟨934,90⟩,4⟩,
     ⟨833536,[73,79,89],⟨38,0⟩,4⟩,
     ⟨6393708544,[67],⟨118,0⟩,-4⟩])
    (.leaf [⟨5826953216,[79],⟨13,0⟩,-4⟩,
     ⟨479359885312,[],⟨560,181⟩,-8⟩,
     ⟨270671872,[67,73],⟨84,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨24901812224,[67],⟨934,90⟩,4⟩,
     ⟨1917439541248,[],⟨560,181⟩,-24⟩,
     ⟨41216,[71,79,89,97],⟨13,0⟩,4⟩])
    (.leaf [⟨238063616,[89,97],⟨13,0⟩,-4⟩,
     ⟨2802835718144,[],⟨13,0⟩,-8⟩,
     ⟨5986362195968,[],⟨181,0⟩,-8⟩]))
    (.node
    (.leaf [⟨12199936,[71,79,89],⟨181,0⟩,4⟩,
     ⟨70466830336,[89],⟨181,0⟩,-4⟩,
     ⟨6690640101376,[],⟨181,0⟩,-8⟩])
    (.leaf [⟨7669758164992,[],⟨560,181⟩,-8⟩,
     ⟨7669758164992,[],⟨934,90⟩,-8⟩,
     ⟨1456738304,[71,79],⟨13,0⟩,-4⟩,
     ⟨8414120443904,[],⟨13,0⟩,4⟩]))))))

def slice12 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1036288,[],⟨32,6⟩,4⟩,
     ⟨2121728,[],⟨12,1⟩,4⟩,
     ⟨20914176,[],⟨10,6⟩,-8⟩,
     ⟨530432,[71],⟨12,1⟩,4⟩,
     ⟨40235008,[],⟨2804,0⟩,4⟩])
    (.node
    (.leaf [⟨48799744,[],⟨181,10⟩,4⟩,
     ⟨76685312,[],⟨10,6⟩,-16⟩,
     ⟨81913856,[],⟨186,0⟩,-8⟩])
    (.leaf [⟨99721216,[],⟨12,1⟩,-8⟩,
     ⟨99721216,[],⟨186,0⟩,-16⟩,
     ⟨1036288,[97],⟨32,6⟩,-4⟩])))
    (.node
    (.leaf [⟨128499712,[],⟨32,6⟩,4⟩,
     ⟨2121728,[71],⟨12,1⟩,4⟩,
     ⟨2121728,[71],⟨25,10⟩,4⟩,
     ⟨156704768,[],⟨186,0⟩,-8⟩,
     ⟨178241536,[],⟨10,6⟩,-8⟩])
    (.node
    (.leaf [⟨178241536,[],⟨32,6⟩,4⟩,
     ⟨194822144,[],⟨186,0⟩,-8⟩,
     ⟨536797184,[],⟨32,13⟩,-8⟩])
    (.leaf [⟨551305216,[],⟨14,1⟩,-8⟩,
     ⟨7254016,[97],⟨32,13⟩,4⟩,
     ⟨804700160,[],⟨2804,0⟩,4⟩]))))
    (.node
    (.node
    (.leaf [⟨920223744,[],⟨10,6⟩,-8⟩,
     ⟨982966272,[],⟨186,0⟩,-8⟩,
     ⟨1087537152,[],⟨10,6⟩,-8⟩,
     ⟨23969792,[89],⟨14,1⟩,4⟩,
     ⟨2147188736,[],⟨32,13⟩,-8⟩])
    (.node
    (.leaf [⟨2147188736,[],⟨181,10⟩,4⟩,
     ⟨23969792,[97],⟨14,1⟩,4⟩,
     ⟨2537586688,[],⟨181,10⟩,4⟩])
    (.leaf [⟨29016064,[97],⟨32,13⟩,4⟩,
     ⟨530432,[71,89],⟨12,1⟩,4⟩,
     ⟨48799744,[71],⟨181,10⟩,-4⟩])))
    (.node
    (.leaf [⟨3701620736,[],⟨2804,0⟩,8⟩,
     ⟨530432,[79,89],⟨12,1⟩,4⟩,
     ⟨3987636224,[],⟨10,6⟩,-8⟩,
     ⟨4259520512,[],⟨186,0⟩,-8⟩,
     ⟨4387733504,[],⟨12,1⟩,-8⟩])
    (.node
    (.leaf [⟨4387733504,[],⟨25,10⟩,-8⟩,
     ⟨4387733504,[],⟨186,0⟩,-16⟩,
     ⟨45596672,[97],⟨10,6⟩,-4⟩])
    (.leaf [⟨50118656,[89],⟨13,4⟩,4⟩,
     ⟨4667260928,[],⟨2804,0⟩,4⟩,
     ⟨50118656,[97],⟨13,4⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.leaf [⟨5185503232,[],⟨12,1⟩,-8⟩,
     ⟨5185503232,[],⟨186,0⟩,-16⟩,
     ⟨93175808,[83],⟨186,0⟩,-4⟩,
     ⟨23552,[67,71,97],⟨10,6⟩,4⟩,
     ⟨2117632,[73,79],⟨16,2⟩,4⟩])
    (.node
    (.leaf [⟨14416838656,[],⟨186,0⟩,-8⟩,
     ⟨48128,[67,71,83],⟨186,0⟩,4⟩,
     ⟨48128,[71,73,83],⟨186,0⟩,4⟩])
    (.leaf [⟨23706124288,[],⟨32,13⟩,-8⟩,
     ⟨25911345152,[],⟨14,1⟩,-8⟩,
     ⟨407355392,[71],⟨186,0⟩,-4⟩])))
    (.node
    (.leaf [⟨5992448,[83,89],⟨14,1⟩,4⟩,
     ⟨5992448,[83,97],⟨14,1⟩,4⟩,
     ⟨5992448,[89,97],⟨14,1⟩,4⟩,
     ⟨9433088,[71,83],⟨186,0⟩,-4⟩,
     ⟨132608,[71,79,89],⟨12,1⟩,4⟩])
    (.node
    (.leaf [⟨765943808,[89],⟨12,1⟩,-4⟩,
     ⟨68361846784,[],⟨14,1⟩,-8⟩,
     ⟨74032414720,[],⟨2804,0⟩,4⟩])
    (.leaf [⟨92735340544,[],⟨16,2⟩,-8⟩,
     ⟨93345218560,[],⟨2804,0⟩,4⟩,
     ⟨94824497152,[],⟨32,13⟩,-8⟩]))))
    (.node
    (.node
    (.leaf [⟨12529664,[89,97],⟨13,4⟩,4⟩,
     ⟨131258580992,[],⟨14,1⟩,4⟩,
     ⟨23293952,[73,83],⟨186,0⟩,-4⟩,
     ⟨197160009728,[],⟨186,0⟩,4⟩,
     ⟨211797082112,[],⟨14,1⟩,-4⟩])
    (.node
    (.leaf [⟨40235008,[73,83],⟨2804,0⟩,-4⟩,
     ⟨529408,[73,79,83],⟨16,2⟩,4⟩,
     ⟨530432,[71,79,89],⟨12,1⟩,4⟩])
    (.leaf [⟨3063775232,[89],⟨12,1⟩,-4⟩,
     ⟨340549107712,[],⟨2804,0⟩,4⟩,
     ⟨12032,[67,71,73,83],⟨186,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨4480909312,[79],⟨16,2⟩,-4⟩,
     ⟨429388005376,[],⟨2804,0⟩,4⟩,
     ⟨442848444416,[],⟨13,4⟩,-4⟩])
    (.leaf [⟨101838848,[67,71],⟨186,0⟩,-4⟩,
     ⟨1498112,[83,89,97],⟨14,1⟩,4⟩,
     ⟨1095679737856,[],⟨254,90⟩,4⟩]))
    (.node
    (.leaf [⟨32814645248,[89],⟨14,1⟩,4⟩,
     ⟨5992448,[83,89,97],⟨14,1⟩,4⟩,
     ⟨52949270528,[83],⟨14,1⟩,-4⟩])
    (.leaf [⟨7669758164992,[],⟨254,90⟩,-8⟩,
     ⟨131258580992,[89],⟨14,1⟩,4⟩,
     ⟨211797082112,[83],⟨14,1⟩,-4⟩]))))))

def slice13 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨2121728,[],⟨25,0⟩,4⟩,
     ⟨5992448,[],⟨10,1⟩,-8⟩,
     ⟨530432,[71],⟨25,0⟩,4⟩,
     ⟨544768,[89],⟨9,0⟩,4⟩,
     ⟨544768,[97],⟨9,0⟩,4⟩])
    (.node
    (.leaf [⟨63348736,[],⟨164,12⟩,4⟩,
     ⟨76685312,[],⟨90,32⟩,4⟩,
     ⟨99721216,[],⟨25,0⟩,-8⟩])
    (.leaf [⟨2121728,[71],⟨25,0⟩,4⟩,
     ⟨3334144,[73],⟨12,2⟩,4⟩,
     ⟨3657728,[67],⟨84,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨3657728,[73],⟨84,0⟩,4⟩,
     ⟨306741248,[],⟨90,32⟩,4⟩,
     ⟨551305216,[],⟨10,1⟩,-8⟩])
    (.leaf [⟨551305216,[],⟨54,6⟩,-8⟩,
     ⟨716914688,[],⟨84,0⟩,-4⟩,
     ⟨743063552,[],⟨32,1⟩,-8⟩]))
    (.node
    (.leaf [⟨136192,[83,89],⟨9,0⟩,4⟩,
     ⟨1030701056,[],⟨10,1⟩,-8⟩,
     ⟨136192,[83,97],⟨9,0⟩,4⟩])
    (.leaf [⟨1126580224,[],⟨934,0⟩,-8⟩,
     ⟨136192,[89,97],⟨9,0⟩,4⟩,
     ⟨1266974720,[],⟨164,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1363755008,[],⟨560,13⟩,4⟩,
     ⟨1457020928,[],⟨90,32⟩,-8⟩,
     ⟨2147188736,[],⟨12,2⟩,-8⟩])
    (.leaf [⟨2147188736,[],⟨32,1⟩,-8⟩,
     ⟨315392,[83,97],⟨32,1⟩,4⟩,
     ⟨2867658752,[],⟨84,0⟩,-4⟩]))
    (.node
    (.leaf [⟨2983149568,[],⟨9,0⟩,4⟩,
     ⟨530432,[71,89],⟨25,0⟩,4⟩,
     ⟨3701620736,[],⟨934,0⟩,-8⟩])
    (.leaf [⟨530432,[79,89],⟨25,0⟩,4⟩,
     ⟨544768,[83,89],⟨9,0⟩,4⟩,
     ⟨7168,[71,83,97],⟨10,1⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨544768,[83,97],⟨9,0⟩,4⟩,
     ⟨50118656,[89],⟨69,0⟩,4⟩,
     ⟨914432,[67,73],⟨84,0⟩,4⟩])
    (.leaf [⟨63348736,[73],⟨164,12⟩,-4⟩,
     ⟨4813570048,[],⟨9,0⟩,-4⟩,
     ⟨50118656,[97],⟨69,0⟩,4⟩]))
    (.node
    (.leaf [⟨914432,[67,83],⟨84,0⟩,4⟩,
     ⟨5185503232,[],⟨25,0⟩,-8⟩,
     ⟨5455020032,[],⟨560,13⟩,4⟩])
    (.leaf [⟨914432,[73,83],⟨84,0⟩,4⟩,
     ⟨5828083712,[],⟨90,32⟩,-8⟩,
     ⟨5828083712,[],⟨164,12⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.leaf [⟨6225453056,[],⟨84,0⟩,-8⟩,
     ⟨6908346368,[],⟨32,1⟩,4⟩,
     ⟨7739752448,[],⟨84,0⟩,-4⟩,
     ⟨157007872,[71],⟨10,1⟩,4⟩,
     ⟨1789952,[67,97],⟨54,6⟩,4⟩])
    (.node
    (.leaf [⟨11932598272,[],⟨9,0⟩,4⟩,
     ⟨14806482944,[],⟨118,14⟩,4⟩,
     ⟨179228672,[83],⟨84,0⟩,-4⟩])
    (.leaf [⟨3657728,[67,73],⟨84,0⟩,4⟩,
     ⟨3657728,[67,83],⟨84,0⟩,4⟩,
     ⟨3657728,[67,83],⟨934,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨3657728,[73,83],⟨84,0⟩,4⟩,
     ⟨3657728,[73,83],⟨934,0⟩,4⟩,
     ⟨34048,[83,89,97],⟨9,0⟩,4⟩])
    (.leaf [⟨30959009792,[],⟨84,0⟩,-4⟩,
     ⟨30959009792,[],⟨934,0⟩,-4⟩,
     ⟨716914688,[83],⟨84,0⟩,-8⟩]))
    (.node
    (.leaf [⟨716914688,[83],⟨934,0⟩,-4⟩,
     ⟨132608,[71,79,89],⟨25,0⟩,4⟩,
     ⟨745787392,[89],⟨9,0⟩,4⟩])
    (.leaf [⟨765943808,[89],⟨25,0⟩,-4⟩,
     ⟨68361846784,[],⟨10,1⟩,-8⟩,
     ⟨68361846784,[],⟨32,1⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨68361846784,[],⟨54,6⟩,-8⟩,
     ⟨86195372032,[],⟨32,1⟩,-8⟩,
     ⟨228608,[67,73,83],⟨84,0⟩,4⟩])
    (.leaf [⟨94824497152,[],⟨10,1⟩,-8⟩,
     ⟨94824497152,[],⟨32,1⟩,-8⟩,
     ⟨136192,[83,89,97],⟨9,0⟩,8⟩]))
    (.node
    (.leaf [⟨1203392512,[83],⟨9,0⟩,-4⟩,
     ⟨103645380608,[],⟨118,14⟩,-8⟩,
     ⟨103645380608,[],⟨560,13⟩,-8⟩])
    (.leaf [⟨12529664,[89,97],⟨69,0⟩,4⟩,
     ⟨119561322496,[],⟨32,1⟩,-8⟩,
     ⟨1934938112,[67],⟨84,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨130683305984,[],⟨934,0⟩,-8⟩,
     ⟨530432,[71,79,89],⟨25,0⟩,4⟩,
     ⟨2983149568,[89],⟨9,0⟩,8⟩])
    (.leaf [⟨3063775232,[89],⟨25,0⟩,-4⟩,
     ⟨914432,[67,73,83],⟨84,0⟩,8⟩,
     ⟨914432,[67,73,83],⟨934,0⟩,4⟩]))
    (.node
    (.leaf [⟨4813570048,[83],⟨9,0⟩,-8⟩,
     ⟨833536,[73,79,89],⟨12,2⟩,4⟩,
     ⟨429388005376,[],⟨934,0⟩,-8⟩])
    (.leaf [⟨442848444416,[],⟨69,0⟩,-4⟩,
     ⟨7739752448,[67],⟨84,0⟩,-8⟩,
     ⟨7739752448,[67],⟨934,0⟩,-4⟩]))))))

def slice14 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨93356032,[],⟨25,2⟩,4⟩,
     ⟨1347584,[71],⟨16,1⟩,4⟩,
     ⟨1347584,[79],⟨16,1⟩,4⟩,
     ⟨128499712,[],⟨32,0⟩,-8⟩,
     ⟨137826304,[],⟨164,6⟩,-8⟩])
    (.node
    (.leaf [⟨156704768,[],⟨32,0⟩,-8⟩,
     ⟨156704768,[],⟨560,12⟩,4⟩,
     ⟨3657728,[67],⟨16,4⟩,4⟩])
    (.leaf [⟨3657728,[73],⟨16,4⟩,4⟩,
     ⟨716914688,[],⟨16,4⟩,-4⟩,
     ⟨736215040,[],⟨32,0⟩,-8⟩])))
    (.node
    (.leaf [⟨336896,[71,79],⟨16,1⟩,4⟩,
     ⟨19689472,[97],⟨164,6⟩,4⟩,
     ⟨1945911296,[],⟨16,1⟩,-4⟩,
     ⟨336896,[71,83],⟨16,1⟩,4⟩,
     ⟨336896,[79,83],⟨16,1⟩,4⟩])
    (.node
    (.leaf [⟨2867658752,[],⟨16,4⟩,-4⟩,
     ⟨3078406144,[],⟨32,0⟩,-8⟩,
     ⟨3134095360,[],⟨560,12⟩,4⟩])
    (.leaf [⟨3701620736,[],⟨2804,6⟩,4⟩,
     ⟨4270047232,[],⟨32,0⟩,-8⟩,
     ⟨4387733504,[],⟨25,2⟩,-8⟩]))))
    (.node
    (.node
    (.leaf [⟨914432,[67,73],⟨16,4⟩,4⟩,
     ⟨914432,[67,83],⟨16,4⟩,4⟩,
     ⟨914432,[73,83],⟨16,4⟩,4⟩,
     ⟨5828083712,[],⟨164,6⟩,-8⟩,
     ⟨11264,[73,83,97],⟨32,0⟩,4⟩])
    (.node
    (.leaf [⟨1347584,[71,79],⟨16,1⟩,4⟩,
     ⟨78757888,[97],⟨164,6⟩,4⟩,
     ⟨7739752448,[],⟨16,4⟩,-4⟩])
    (.leaf [⟨7783645184,[],⟨16,1⟩,-4⟩,
     ⟨1347584,[71,83],⟨16,1⟩,4⟩,
     ⟨1439744,[67,89],⟨64,0⟩,4⟩])))
    (.node
    (.leaf [⟨1347584,[79,83],⟨16,1⟩,4⟩,
     ⟨95338496,[97],⟨32,0⟩,-4⟩,
     ⟨1439744,[73,89],⟨64,0⟩,4⟩,
     ⟨156704768,[73],⟨560,12⟩,-4⟩,
     ⟨160940032,[73],⟨254,0⟩,4⟩])
    (.node
    (.leaf [⟨14416838656,[],⟨32,0⟩,-8⟩,
     ⟨14416838656,[],⟨560,12⟩,4⟩,
     ⟨14806482944,[],⟨2804,6⟩,4⟩])
    (.leaf [⟨179228672,[83],⟨16,4⟩,-4⟩,
     ⟨17090461696,[],⟨164,6⟩,-8⟩,
     ⟨3657728,[67,73],⟨16,4⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.leaf [⟨246726656,[73],⟨32,0⟩,4⟩,
     ⟨270671872,[67],⟨64,16⟩,4⟩,
     ⟨270671872,[73],⟨64,16⟩,4⟩,
     ⟨3657728,[67,83],⟨16,4⟩,4⟩,
     ⟨3657728,[73,83],⟨16,4⟩,4⟩])
    (.node
    (.leaf [⟨282189824,[89],⟨64,0⟩,-4⟩,
     ⟨30959009792,[],⟨16,4⟩,-4⟩,
     ⟨84224,[71,79,83],⟨16,1⟩,4⟩])
    (.leaf [⟨486477824,[83],⟨16,1⟩,-4⟩,
     ⟨48829890560,[],⟨32,0⟩,-8⟩,
     ⟨53051686912,[],⟨64,16⟩,-4⟩])))
    (.node
    (.leaf [⟨716914688,[83],⟨16,4⟩,-8⟩,
     ⟨85400944640,[],⟨32,0⟩,-8⟩,
     ⟨228608,[67,73,83],⟨16,4⟩,4⟩,
     ⟨93756129280,[],⟨32,0⟩,-8⟩,
     ⟨94824497152,[],⟨164,6⟩,-8⟩])
    (.node
    (.leaf [⟨1128759296,[89],⟨64,0⟩,-4⟩,
     ⟨100917870592,[],⟨181,16⟩,-8⟩,
     ⟨103645380608,[],⟨2804,6⟩,-8⟩])
    (.leaf [⟨1934938112,[67],⟨16,4⟩,-4⟩,
     ⟨359936,[67,73,89],⟨64,0⟩,4⟩,
     ⟨336896,[71,79,83],⟨16,1⟩,8⟩]))))
    (.node
    (.node
    (.leaf [⟨1945911296,[83],⟨16,1⟩,-8⟩,
     ⟨23339008,[79,89],⟨25,2⟩,4⟩,
     ⟨212206747648,[],⟨64,16⟩,-4⟩,
     ⟨40235008,[73,83],⟨254,0⟩,4⟩,
     ⟨283213365248,[],⟨32,0⟩,-8⟩])
    (.node
    (.leaf [⟨67667968,[67,73],⟨64,16⟩,4⟩,
     ⟨340549107712,[],⟨254,0⟩,-4⟩,
     ⟨914432,[67,73,83],⟨16,4⟩,8⟩])
    (.leaf [⟨392844345344,[],⟨32,0⟩,-8⟩,
     ⟨7739752448,[67],⟨16,4⟩,-8⟩,
     ⟨1439744,[67,73,89],⟨64,0⟩,4⟩])))
    (.node
    (.leaf [⟨634340900864,[],⟨90,16⟩,-4⟩,
     ⟨9174351872,[71],⟨181,16⟩,4⟩,
     ⟨9174351872,[79],⟨181,16⟩,4⟩,
     ⟨270671872,[67,73],⟨64,16⟩,4⟩,
     ⟨327655424,[67,71],⟨90,16⟩,4⟩])
    (.node
    (.leaf [⟨327655424,[67,79],⟨90,16⟩,4⟩,
     ⟨158585225216,[79],⟨90,16⟩,-4⟩,
     ⟨2293587968,[71,79],⟨181,16⟩,4⟩])
    (.leaf [⟨13247764103168,[],⟨181,16⟩,-4⟩,
     ⟨81913856,[67,71,79],⟨90,16⟩,4⟩,
     ⟨473134432256,[67],⟨90,16⟩,-4⟩]))))))

def slice15 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨890368,[],⟨186,12⟩,4⟩,
     ⟨1742848,[],⟨90,0⟩,-8⟩,
     ⟨3561472,[],⟨186,12⟩,8⟩])
    (.leaf [⟨10684416,[],⟨186,12⟩,4⟩,
     ⟨17807360,[],⟨186,12⟩,4⟩,
     ⟨39176192,[],⟨186,12⟩,8⟩]))
    (.node
    (.leaf [⟨42737664,[],⟨186,12⟩,4⟩,
     ⟨46299136,[],⟨186,12⟩,4⟩,
     ⟨71229440,[],⟨186,12⟩,4⟩])
    (.leaf [⟨81913856,[],⟨186,12⟩,4⟩,
     ⟨90628096,[],⟨90,0⟩,-8⟩,
     ⟨1347584,[71],⟨33,0⟩,4⟩,
     ⟨1347584,[79],⟨33,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨132456448,[],⟨90,0⟩,-8⟩,
     ⟨132456448,[],⟨90,54⟩,4⟩,
     ⟨156704768,[],⟨186,12⟩,12⟩])
    (.leaf [⟨185196544,[],⟨186,12⟩,8⟩,
     ⟨327655424,[],⟨186,12⟩,4⟩,
     ⟨6971392,[67],⟨90,0⟩,4⟩]))
    (.node
    (.leaf [⟨470114304,[],⟨186,12⟩,4⟩,
     ⟨536797184,[],⟨181,2⟩,4⟩,
     ⟨555589632,[],⟨186,12⟩,4⟩])
    (.leaf [⟨755032064,[],⟨186,12⟩,4⟩,
     ⟨783523840,[],⟨186,12⟩,8⟩,
     ⟨925982720,[],⟨186,12⟩,4⟩,
     ⟨982966272,[],⟨186,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1589477376,[],⟨90,0⟩,-8⟩,
     ⟨1589477376,[],⟨90,54⟩,4⟩,
     ⟨1880457216,[],⟨186,12⟩,4⟩])
    (.leaf [⟨336896,[71,79],⟨33,0⟩,4⟩,
     ⟨1945911296,[],⟨33,0⟩,-4⟩,
     ⟨336896,[71,83],⟨33,0⟩,4⟩]))
    (.node
    (.leaf [⟨2037161984,[],⟨186,12⟩,4⟩,
     ⟨2147188736,[],⟨13,10⟩,-8⟩,
     ⟨2147188736,[],⟨90,0⟩,-8⟩])
    (.leaf [⟨336896,[79,83],⟨33,0⟩,4⟩,
     ⟨2222358528,[],⟨186,12⟩,4⟩,
     ⟨3134095360,[],⟨186,12⟩,4⟩,
     ⟨3374153728,[],⟨90,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨3604209664,[],⟨186,12⟩,8⟩,
     ⟨3703930880,[],⟨186,12⟩,4⟩,
     ⟨4259520512,[],⟨186,12⟩,4⟩])
    (.leaf [⟨659456,[71,97],⟨13,10⟩,4⟩,
     ⟨5828083712,[],⟨90,54⟩,4⟩,
     ⟨6895009792,[],⟨186,12⟩,4⟩,
     ⟨99721216,[71],⟨33,12⟩,4⟩]))
    (.node
    (.leaf [⟨1347584,[71,79],⟨33,0⟩,4⟩,
     ⟨7783645184,[],⟨33,0⟩,-4⟩,
     ⟨99721216,[79],⟨33,12⟩,4⟩])
    (.leaf [⟨1347584,[71,83],⟨33,0⟩,4⟩,
     ⟨8148647936,[],⟨186,12⟩,4⟩,
     ⟨1742848,[67,71],⟨90,0⟩,4⟩,
     ⟨8572174336,[],⟨16,6⟩,-4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1439744,[67,89],⟨12,4⟩,4⟩,
     ⟨123977728,[71],⟨237,0⟩,4⟩,
     ⟨1347584,[79,83],⟨33,0⟩,4⟩])
    (.leaf [⟨132456448,[67],⟨90,54⟩,-4⟩,
     ⟨1439744,[73,89],⟨12,4⟩,4⟩,
     ⟨123977728,[79],⟨237,0⟩,4⟩]))
    (.node
    (.leaf [⟨2117632,[73,79],⟨50,0⟩,4⟩,
     ⟨14416838656,[],⟨186,12⟩,4⟩,
     ⟨3561472,[67,71],⟨186,12⟩,-4⟩])
    (.leaf [⟨17038082048,[],⟨186,12⟩,4⟩,
     ⟨3561472,[71,73],⟨186,12⟩,-4⟩,
     ⟨4427776,[67,71],⟨16,6⟩,4⟩,
     ⟨4427776,[67,79],⟨16,6⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨282189824,[89],⟨12,4⟩,-4⟩,
     ⟨33221410816,[],⟨186,12⟩,4⟩,
     ⟨36502208512,[],⟨181,2⟩,4⟩])
    (.leaf [⟨84224,[71,79,83],⟨33,0⟩,4⟩,
     ⟨39261667328,[],⟨186,12⟩,4⟩,
     ⟨486477824,[83],⟨33,0⟩,-4⟩,
     ⟨40743239680,[],⟨186,12⟩,4⟩]))
    (.node
    (.leaf [⟨43250515968,[],⟨186,12⟩,4⟩,
     ⟨698048512,[71],⟨186,12⟩,4⟩,
     ⟨51114246144,[],⟨186,12⟩,4⟩])
    (.leaf [⟨88034738176,[],⟨90,0⟩,-8⟩,
     ⟨88034738176,[],⟨181,2⟩,4⟩,
     ⟨1128759296,[89],⟨12,4⟩,-4⟩,
     ⟨1723752448,[73],⟨186,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨24930304,[71,79],⟨33,12⟩,4⟩,
     ⟨143997435904,[],⟨33,12⟩,-4⟩,
     ⟨359936,[67,73,89],⟨12,4⟩,4⟩])
    (.leaf [⟨336896,[71,79,83],⟨33,0⟩,8⟩,
     ⟨1945911296,[83],⟨33,0⟩,-8⟩,
     ⟨2143043584,[79],⟨16,6⟩,-4⟩]))
    (.node
    (.leaf [⟨30994432,[71,79],⟨237,0⟩,4⟩,
     ⟨179023839232,[],⟨237,0⟩,-4⟩,
     ⟨187418902528,[],⟨186,12⟩,4⟩])
    (.leaf [⟨529408,[73,79,83],⟨50,0⟩,4⟩,
     ⟨3374153728,[89],⟨90,0⟩,-4⟩,
     ⟨890368,[67,71,73],⟨186,12⟩,-4⟩,
     ⟨4480909312,[79],⟨50,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨1106944,[67,71,79],⟨16,6⟩,4⟩,
     ⟨6393708544,[67],⟨16,6⟩,-4⟩,
     ⟨99721216,[71,79],⟨33,12⟩,4⟩])
    (.leaf [⟨575989743616,[],⟨33,12⟩,-4⟩,
     ⟨1439744,[67,73,89],⟨12,4⟩,4⟩,
     ⟨1742848,[67,71,89],⟨90,0⟩,4⟩,
     ⟨1742848,[67,79,89],⟨90,0⟩,4⟩]))
    (.node
    (.leaf [⟨14416838656,[79],⟨90,50⟩,4⟩,
     ⟨536797184,[79,89],⟨181,2⟩,-4⟩,
     ⟨843538432,[79,89],⟨90,0⟩,-4⟩])
    (.leaf [⟨5986362195968,[],⟨181,2⟩,4⟩,
     ⟨6862415200256,[],⟨90,50⟩,-8⟩,
     ⟨435712,[67,71,79,89],⟨90,0⟩,4⟩,
     ⟨2516672512,[67,89],⟨90,0⟩,-4⟩]))))))

end ForkFlux

namespace ForkFlux

def plan0 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 4864 ⟨4,0⟩ 4,
      .sub 0 19456 ⟨4,0⟩ 24,
      .sub 0 447488 ⟨4,0⟩ 4,
      .sub 0 564224 ⟨4,0⟩ 4])
    (.leaf [.sub 0 603136 ⟨4,0⟩ 4,
      .sub 0 797696 ⟨4,0⟩ 4,
      .sub 0 836608 ⟨4,0⟩ 4,
      .sub 0 77824 ⟨4,0⟩ 32,
      .sub 0 1789952 ⟨4,0⟩ 20]))
    (.branch
    (.leaf [.sub 0 55488512 ⟨4,0⟩ 4,
      .sub 0 73388032 ⟨4,0⟩ 4,
      .sub 0 76967936 ⟨4,0⟩ 4,
      .sub 0 2256896 ⟨4,0⟩ 20,
      .sub 0 69963776 ⟨4,0⟩ 4])
    (.leaf [.sub 0 92532736 ⟨4,0⟩ 4,
      .sub 0 97046528 ⟨4,0⟩ 4,
      .sub 0 2412544 ⟨4,0⟩ 20,
      .sub 0 98914304 ⟨4,0⟩ 4,
      .sub 0 106541056 ⟨4,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 3190784 ⟨4,0⟩ 20,
      .sub 0 137203712 ⟨4,0⟩ 4,
      .sub 0 3346432 ⟨4,0⟩ 20,
      .sub 0 171913216 ⟨4,0⟩ (-4),
      .sub 0 311296 ⟨4,0⟩ 8])
    (.leaf [.sub 0 7159808 ⟨4,0⟩ 20,
      .sub 0 221954048 ⟨4,0⟩ 16,
      .sub 0 9100115968 ⟨4,0⟩ 4,
      .sub 0 293552128 ⟨4,0⟩ 16,
      .sub 0 12622741504 ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 307871744 ⟨4,0⟩ 16,
      .sub 0 15816015872 ⟨4,0⟩ (-4),
      .sub 0 9027584 ⟨4,0⟩ 20,
      .sub 0 279855104 ⟨4,0⟩ 16,
      .sub 0 11474059264 ⟨4,0⟩ 4])
    (.leaf [.sub 0 370130944 ⟨4,0⟩ 16,
      .sub 0 15915630592 ⟨4,0⟩ 4,
      .sub 0 388186112 ⟨4,0⟩ 16,
      .sub 0 19941933056 ⟨4,0⟩ (-4),
      .sub 0 9650176 ⟨4,0⟩ 20]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 395657216 ⟨4,0⟩ 16,
      .sub 0 426164224 ⟨4,0⟩ 16,
      .sub 0 17472733184 ⟨4,0⟩ 4,
      .sub 0 12763136 ⟨4,0⟩ 20])
    (.leaf [.sub 0 548814848 ⟨4,0⟩ 16,
      .sub 0 13385728 ⟨4,0⟩ 20,
      .sub 0 687652864 ⟨4,0⟩ (-16),
      .sub 0 887816192 ⟨4,0⟩ 12,
      .sub 0 36400463872 ⟨4,0⟩ 12]))
    (.branch
    (.leaf [.sub 0 1174208512 ⟨4,0⟩ 12,
      .sub 0 50490966016 ⟨4,0⟩ 12,
      .sub 0 1231486976 ⟨4,0⟩ 12,
      .sub 0 63264063488 ⟨4,0⟩ (-12),
      .sub 0 1119420416 ⟨4,0⟩ 12])
    (.leaf [.sub 0 45896237056 ⟨4,0⟩ 12,
      .sub 0 1480523776 ⟨4,0⟩ 12,
      .sub 0 63662522368 ⟨4,0⟩ 12,
      .sub 0 1552744448 ⟨4,0⟩ 12,
      .sub 0 79767732224 ⟨4,0⟩ (-12)])))
    (.branch
    (.branch
    (.leaf [.sub 0 38600704 ⟨4,0⟩ 4,
      .sub 0 1582628864 ⟨4,0⟩ 8,
      .sub 0 1704656896 ⟨4,0⟩ 12,
      .sub 0 69890932736 ⟨4,0⟩ 12,
      .sub 0 51052544 ⟨4,0⟩ 4])
    (.leaf [.sub 0 2195259392 ⟨4,0⟩ 8,
      .sub 0 53542912 ⟨4,0⟩ 4,
      .sub 0 2750611456 ⟨4,0⟩ (-8),
      .sub 0 145601855488 ⟨4,0⟩ 4,
      .sub 0 201963864064 ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 253056253952 ⟨4,0⟩ (-4),
      .sub 0 183584948224 ⟨4,0⟩ 4,
      .sub 0 254650089472 ⟨4,0⟩ 4,
      .sub 0 319070928896 ⟨4,0⟩ (-4),
      .sub 0 279563730944 ⟨4,0⟩ 4])
    (.leaf [.sub 2 4864 ⟨4,0⟩ 4,
      .sub 2 58368 ⟨4,0⟩ 4,
      .sub 2 97280 ⟨4,0⟩ 4,
      .sub 2 214016 ⟨4,0⟩ 4,
      .sub 2 447488 ⟨4,0⟩ 8])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 2 564224 ⟨4,0⟩ 4,
      .sub 2 19456 ⟨4,0⟩ 24,
      .sub 2 5369856 ⟨4,0⟩ 8,
      .sub 2 6770688 ⟨4,0⟩ 4])
    (.leaf [.sub 2 233472 ⟨4,0⟩ 20,
      .sub 2 4280320 ⟨4,0⟩ 4,
      .sub 2 8949760 ⟨4,0⟩ 4,
      .sub 2 11284480 ⟨4,0⟩ 4,
      .sub 2 389120 ⟨4,0⟩ 20]))
    (.branch
    (.leaf [.sub 2 19689472 ⟨4,0⟩ 8,
      .sub 2 24825856 ⟨4,0⟩ 4,
      .sub 2 856064 ⟨4,0⟩ 20,
      .sub 2 51908608 ⟨4,0⟩ 4,
      .sub 2 1789952 ⟨4,0⟩ 40])
    (.leaf [.sub 2 2256896 ⟨4,0⟩ 20,
      .sub 2 77824 ⟨4,0⟩ 32,
      .sub 2 4124672 ⟨4,0⟩ 4,
      .sub 2 622903296 ⟨4,0⟩ 4,
      .sub 2 21479424 ⟨4,0⟩ 32])))
    (.branch
    (.branch
    (.leaf [.sub 2 27082752 ⟨4,0⟩ 16,
      .sub 2 933888 ⟨4,0⟩ 20,
      .sub 2 393789440 ⟨4,0⟩ 4,
      .sub 2 496517120 ⟨4,0⟩ 4,
      .sub 2 17121280 ⟨4,0⟩ 16])
    (.leaf [.sub 2 35799040 ⟨4,0⟩ 16,
      .sub 2 45137920 ⟨4,0⟩ 16,
      .sub 2 1556480 ⟨4,0⟩ 20,
      .sub 2 2283978752 ⟨4,0⟩ 4,
      .sub 2 78757888 ⟨4,0⟩ 32]))
    (.branch
    (.leaf [.sub 2 99303424 ⟨4,0⟩ 16,
      .sub 2 3424256 ⟨4,0⟩ 20,
      .sub 2 207634432 ⟨4,0⟩ 16,
      .sub 2 7159808 ⟨4,0⟩ 40,
      .sub 2 379469824 ⟨4,0⟩ 4])
    (.leaf [.sub 2 9027584 ⟨4,0⟩ 20,
      .sub 2 478461952 ⟨4,0⟩ 4,
      .sub 2 16498688 ⟨4,0⟩ 16,
      .sub 2 2491613184 ⟨4,0⟩ 12,
      .sub 2 85917696 ⟨4,0⟩ 20]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 2 108331008 ⟨4,0⟩ 12,
      .sub 2 1575157760 ⟨4,0⟩ 12,
      .sub 2 1986068480 ⟨4,0⟩ 12,
      .sub 2 68485120 ⟨4,0⟩ 8,
      .sub 2 143196160 ⟨4,0⟩ 12])
    (.leaf [.sub 2 180551680 ⟨4,0⟩ 12,
      .sub 2 9135915008 ⟨4,0⟩ 12,
      .sub 2 315031552 ⟨4,0⟩ 20,
      .sub 2 397213696 ⟨4,0⟩ 12,
      .sub 2 830537728 ⟨4,0⟩ 12]))
    (.branch
    (.leaf [.sub 2 1517879296 ⟨4,0⟩ 12,
      .sub 2 1913847808 ⟨4,0⟩ 12,
      .sub 2 65994752 ⟨4,0⟩ 8,
      .sub 2 9966452736 ⟨4,0⟩ 4,
      .sub 2 6300631040 ⟨4,0⟩ 4])
    (.leaf [.sub 2 7944273920 ⟨4,0⟩ 4,
      .sub 2 36543660032 ⟨4,0⟩ 4,
      .sub 2 6071517184 ⟨4,0⟩ 4,
      .sub 2 7655391232 ⟨4,0⟩ 4,
      .drop 7 856064 ⟨4,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 479359885312 4233236480 4420601495552 [(16,104022589246869078016),(9,3742690302902656827392)] ⟨4,0⟩ 4,
      .pair 1457020928 26954887168 78757888 [] ⟨4,0⟩ 4,
      .pair 63348736 856064 4687806464 [] ⟨4,0⟩ 4,
      .drop 7 17121280 ⟨4,0⟩ 4,
      .drop 0 3386589184 ⟨4,0⟩ 4])
    (.leaf [.drop 0 106151936 ⟨4,0⟩ 4,
      .drop 7 78757888 ⟨4,0⟩ 4,
      .drop 7 99303424 ⟨4,0⟩ 4,
      .pair 1917439541248 16932945920 17682405982208 [(16,1664361427949905248256),(9,59883044846442509238272)] ⟨4,0⟩ 12,
      .pair 1773764608 17121280 18751225856 [(9,64208997644763136)] ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.pair 5828083712 78757888 431278194688 [] ⟨4,0⟩ 4,
      .pair 74032414720 64581468160 67731783680 [(16,2481121968888217600)] ⟨4,0⟩ 4,
      .pair 93345218560 81428807680 85400944640 [(16,3944468007249510400)] ⟨4,0⟩ 4,
      .drop 0 9765978112 ⟨4,0⟩ 4,
      .pair 103645380608 64581468160 13546356736 [(16,4862999059020906496),(9,174968721245997105152)] ⟨4,0⟩ 4])
    (.leaf [.pair 103645380608 64581468160 13546356736 [(16,4862999059020906496),(9,174968721245997105152)] ⟨4,0⟩ 4,
      .drop 0 12313624576 ⟨4,0⟩ 4,
      .drop 0 17080188928 ⟨4,0⟩ 4,
      .pair 429388005376 374572515328 392844345344 [(16,83464943033399640064)] ⟨4,0⟩ 2,
      .pair 7669758164992 67731783680 70729623928832 [(16,26629782847198483972096),(9,958128717543080147812352)] ⟨4,0⟩ 4]))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check0 : cleared slice0 plan0 = true := by decide +kernel

def plan1 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 12032 ⟨16,0⟩ 4,
      .sub 0 529408 ⟨16,0⟩ 4,
      .sub 0 625664 ⟨16,0⟩ 4,
      .sub 0 818176 ⟨16,0⟩ 4,
      .sub 0 1106944 ⟨16,0⟩ 4,
      .sub 0 1395712 ⟨16,0⟩ 4,
      .sub 0 48128 ⟨16,0⟩ 24,
      .sub 0 35999744 ⟨16,0⟩ 4])
    (.leaf [.sub 0 48705536 ⟨16,0⟩ 4,
      .sub 0 61411328 ⟨16,0⟩ 4,
      .sub 0 2117632 ⟨16,0⟩ 20,
      .sub 0 42545152 ⟨16,0⟩ 4,
      .sub 0 57561088 ⟨16,0⟩ 4,
      .sub 0 72577024 ⟨16,0⟩ 4,
      .sub 0 2502656 ⟨16,0⟩ 20,
      .sub 0 75272192 ⟨16,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 94908416 ⟨16,0⟩ 4,
      .sub 0 3272704 ⟨16,0⟩ 20,
      .sub 0 69496832 ⟨16,0⟩ (-4),
      .sub 0 4427776 ⟨16,0⟩ 20,
      .sub 0 5582848 ⟨16,0⟩ 20,
      .sub 0 192512 ⟨16,0⟩ 32,
      .sub 0 3311976448 ⟨16,0⟩ 4,
      .sub 0 4175970304 ⟨16,0⟩ 4])
    (.branch
    (.leaf [.sub 0 143998976 ⟨16,0⟩ 16,
      .sub 0 194822144 ⟨16,0⟩ 16,
      .sub 0 245645312 ⟨16,0⟩ 16,
      .sub 0 8470528 ⟨16,0⟩ 20])
    (.leaf [.sub 0 3914153984 ⟨16,0⟩ 4,
      .sub 0 4935237632 ⟨16,0⟩ 4,
      .sub 0 170180608 ⟨16,0⟩ 16,
      .sub 0 230244352 ⟨16,0⟩ 16,
      .sub 0 290308096 ⟨16,0⟩ 16]))))
    (.branch
    (.branch
    (.leaf [.sub 0 10010624 ⟨16,0⟩ 20,
      .sub 0 301088768 ⟨16,0⟩ 16,
      .sub 0 379633664 ⟨16,0⟩ 16,
      .sub 0 13090816 ⟨16,0⟩ 20,
      .sub 0 6393708544 ⟨16,0⟩ (-4),
      .sub 0 8061632512 ⟨16,0⟩ (-4),
      .sub 0 277987328 ⟨16,0⟩ (-16),
      .sub 0 17711104 ⟨16,0⟩ 16])
    (.branch
    (.leaf [.sub 0 22331392 ⟨16,0⟩ 16,
      .sub 0 770048 ⟨16,0⟩ 8,
      .sub 0 13247905792 ⟨16,0⟩ 12,
      .sub 0 16703881216 ⟨16,0⟩ 12])
    (.leaf [.sub 0 575995904 ⟨16,0⟩ 8,
      .sub 0 779288576 ⟨16,0⟩ 8,
      .sub 0 982581248 ⟨16,0⟩ 8,
      .sub 0 33882112 ⟨16,0⟩ 4,
      .sub 0 15656615936 ⟨16,0⟩ 12])))
    (.branch
    (.leaf [.sub 0 19740950528 ⟨16,0⟩ 12,
      .sub 0 680722432 ⟨16,0⟩ 8,
      .sub 0 920977408 ⟨16,0⟩ 8,
      .sub 0 1161232384 ⟨16,0⟩ 8,
      .sub 0 40042496 ⟨16,0⟩ 4,
      .sub 0 1204355072 ⟨16,0⟩ 8,
      .sub 0 1518534656 ⟨16,0⟩ 8,
      .sub 0 52363264 ⟨16,0⟩ 4])
    (.branch
    (.leaf [.sub 0 25574834176 ⟨16,0⟩ (-12),
      .sub 0 32246530048 ⟨16,0⟩ (-12),
      .sub 0 1111949312 ⟨16,0⟩ (-8),
      .sub 1 12032 ⟨16,0⟩ 4])
    (.leaf [.sub 1 144384 ⟨16,0⟩ 4,
      .sub 1 240640 ⟨16,0⟩ 4,
      .sub 1 529408 ⟨16,0⟩ 4,
      .sub 1 1106944 ⟨16,0⟩ 8,
      .sub 1 1395712 ⟨16,0⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 48128 ⟨16,0⟩ 24,
      .sub 1 13283328 ⟨16,0⟩ 8,
      .sub 1 16748544 ⟨16,0⟩ 4,
      .sub 1 577536 ⟨16,0⟩ 20,
      .sub 1 10588160 ⟨16,0⟩ 4,
      .sub 1 22138880 ⟨16,0⟩ 4,
      .sub 1 27914240 ⟨16,0⟩ 4,
      .sub 1 962560 ⟨16,0⟩ 20])
    (.leaf [.sub 1 48705536 ⟨16,0⟩ 8,
      .sub 1 61411328 ⟨16,0⟩ 4,
      .sub 1 2117632 ⟨16,0⟩ 20,
      .sub 1 128405504 ⟨16,0⟩ 4,
      .sub 1 4427776 ⟨16,0⟩ 40,
      .sub 1 5582848 ⟨16,0⟩ 20,
      .sub 1 192512 ⟨16,0⟩ 32,
      .sub 1 10203136 ⟨16,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 1540866048 ⟨16,0⟩ 4,
      .sub 1 53133312 ⟨16,0⟩ 32,
      .sub 1 66994176 ⟨16,0⟩ 16,
      .sub 1 2310144 ⟨16,0⟩ 20,
      .sub 1 974110720 ⟨16,0⟩ 4,
      .sub 1 1228226560 ⟨16,0⟩ 4,
      .sub 1 42352640 ⟨16,0⟩ 16,
      .sub 1 88555520 ⟨16,0⟩ 16])
    (.branch
    (.leaf [.sub 1 111656960 ⟨16,0⟩ 16,
      .sub 1 3850240 ⟨16,0⟩ 20,
      .sub 1 5649842176 ⟨16,0⟩ 4,
      .sub 1 194822144 ⟨16,0⟩ 32])
    (.leaf [.sub 1 245645312 ⟨16,0⟩ 16,
      .sub 1 8470528 ⟨16,0⟩ 20,
      .sub 1 513622016 ⟨16,0⟩ 16,
      .sub 1 17711104 ⟨16,0⟩ 36,
      .sub 1 938688512 ⟨16,0⟩ 4]))))
    (.branch
    (.branch
    (.leaf [.sub 1 22331392 ⟨16,0⟩ 16,
      .sub 1 1183563776 ⟨16,0⟩ 4,
      .sub 1 770048 ⟨16,0⟩ 8,
      .sub 1 40812544 ⟨16,0⟩ 16,
      .sub 1 6163464192 ⟨16,0⟩ 12,
      .sub 1 212533248 ⟨16,0⟩ 16,
      .sub 1 267976704 ⟨16,0⟩ 8,
      .sub 1 9240576 ⟨16,0⟩ 4])
    (.branch
    (.leaf [.sub 1 3896442880 ⟨16,0⟩ 12,
      .sub 1 4912906240 ⟨16,0⟩ 12,
      .sub 1 169410560 ⟨16,0⟩ 8,
      .sub 1 354222080 ⟨16,0⟩ 8])
    (.leaf [.sub 1 446627840 ⟨16,0⟩ 8,
      .sub 1 15400960 ⟨16,0⟩ 4,
      .sub 1 22599368704 ⟨16,0⟩ 12,
      .sub 1 779288576 ⟨16,0⟩ 16,
      .sub 1 982581248 ⟨16,0⟩ 8])))
    (.branch
    (.leaf [.sub 1 33882112 ⟨16,0⟩ 4,
      .sub 1 2054488064 ⟨16,0⟩ 8,
      .sub 1 70844416 ⟨16,0⟩ 4,
      .sub 1 3754754048 ⟨16,0⟩ 12,
      .sub 1 4734255104 ⟨16,0⟩ 12,
      .sub 1 163250176 ⟨16,0⟩ 8,
      .pair 270671872 2502656 379633664 [(15,202945324908544),(11,32761809207296)] ⟨16,0⟩ 8,
      .pair 51114246144 20031258624 2762932224 [(11,1908448618604396544)] ⟨16,0⟩ 4])
    (.branch
    (.leaf [.pair 3248062464 39272448 3483697152 [(15,29224126786830336),(11,4717700525850624)] ⟨16,0⟩ 4,
      .pair 3134095360 42352640 4912906240 [(11,7174984459878400)] ⟨16,0⟩ 4,
      .pair 5413437440 65454080 5806161920 [(15,81178129963417600),(11,13104723682918400)] ⟨16,0⟩ 4,
      .pair 4387733504 42352640 2947743744 [(14,392902149022941184),(11,4304990675927040)] ⟨16,0⟩ 4])
    (.leaf [.pair 7578812416 50053120 4555603968 [(15,159109134728298496),(14,717614668876611584),(11,7862834209751040)] ⟨16,0⟩ 4,
      .pair 7578812416 30031872 7592673280 [(15,159109134728298496),(14,717614668876611584),(11,7862834209751040)] ⟨16,0⟩ 4,
      .pair 273919934464 96047316992 10130751488 [(15,207845236833135886336),(11,33552810328796954624)] ⟨16,0⟩ 2,
      .pair 11909562368 143998976 12773556224 [(15,392902149022941184),(11,63426862625325056)] ⟨16,0⟩ 4,
      .pair 24901812224 301088768 26708344832 [(15,1717729230025916416),(11,277295953130553344)] ⟨16,0⟩ 4]))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check1 : cleared slice1 plan1 = true := by decide +kernel

def plan2 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 1792 ⟨1,0⟩ 4,
      .sub 1 7168 ⟨1,0⟩ 24,
      .sub 1 164864 ⟨1,0⟩ 4,
      .sub 1 207872 ⟨1,0⟩ 4,
      .sub 1 222208 ⟨1,0⟩ 4,
      .sub 1 293888 ⟨1,0⟩ 4,
      .sub 1 308224 ⟨1,0⟩ 4,
      .sub 1 28672 ⟨1,0⟩ 32])
    (.branch
    (.leaf [.sub 1 659456 ⟨1,0⟩ 20,
      .sub 1 20443136 ⟨1,0⟩ 4,
      .sub 1 27037696 ⟨1,0⟩ 4,
      .sub 1 28356608 ⟨1,0⟩ 4])
    (.leaf [.sub 1 831488 ⟨1,0⟩ 20,
      .sub 1 25776128 ⟨1,0⟩ 4,
      .sub 1 34091008 ⟨1,0⟩ 4,
      .sub 1 35753984 ⟨1,0⟩ 4,
      .sub 1 888832 ⟨1,0⟩ 20])))
    (.branch
    (.branch
    (.leaf [.sub 1 36442112 ⟨1,0⟩ 4,
      .sub 1 39251968 ⟨1,0⟩ 4,
      .sub 1 1175552 ⟨1,0⟩ 20,
      .sub 1 50548736 ⟨1,0⟩ 4])
    (.leaf [.sub 1 1232896 ⟨1,0⟩ 20,
      .sub 1 63336448 ⟨1,0⟩ (-4),
      .sub 1 114688 ⟨1,0⟩ 8,
      .sub 1 2637824 ⟨1,0⟩ 20,
      .sub 1 81772544 ⟨1,0⟩ 16]))
    (.branch
    (.leaf [.sub 1 3352674304 ⟨1,0⟩ 4,
      .sub 1 108150784 ⟨1,0⟩ 16,
      .sub 1 4650483712 ⟨1,0⟩ 4,
      .sub 1 113426432 ⟨1,0⟩ 16])
    (.leaf [.sub 1 5826953216 ⟨1,0⟩ (-4),
      .sub 1 3325952 ⟨1,0⟩ 20,
      .sub 1 103104512 ⟨1,0⟩ 16,
      .sub 1 4227284992 ⟨1,0⟩ 4,
      .sub 1 136364032 ⟨1,0⟩ 16]))))
    (.branch
    (.branch
    (.leaf [.sub 1 5863653376 ⟨1,0⟩ 4,
      .sub 1 143015936 ⟨1,0⟩ 16,
      .sub 1 7347027968 ⟨1,0⟩ (-4),
      .sub 1 3555328 ⟨1,0⟩ 20,
      .sub 1 145768448 ⟨1,0⟩ 16,
      .sub 1 157007872 ⟨1,0⟩ 16,
      .sub 1 6437322752 ⟨1,0⟩ 4,
      .sub 1 4702208 ⟨1,0⟩ 20])
    (.branch
    (.leaf [.sub 1 202194944 ⟨1,0⟩ 16,
      .sub 1 4931584 ⟨1,0⟩ 20,
      .sub 1 253345792 ⟨1,0⟩ (-16),
      .sub 1 327090176 ⟨1,0⟩ 12])
    (.leaf [.sub 1 13410697216 ⟨1,0⟩ 12,
      .sub 1 432603136 ⟨1,0⟩ 12,
      .sub 1 18601934848 ⟨1,0⟩ 12,
      .sub 1 453705728 ⟨1,0⟩ 12,
      .sub 1 23307812864 ⟨1,0⟩ (-12)])))
    (.branch
    (.branch
    (.leaf [.sub 1 412418048 ⟨1,0⟩ 12,
      .sub 1 16909139968 ⟨1,0⟩ 12,
      .sub 1 545456128 ⟨1,0⟩ 12,
      .sub 1 23454613504 ⟨1,0⟩ 12])
    (.leaf [.sub 1 572063744 ⟨1,0⟩ 12,
      .sub 1 29388111872 ⟨1,0⟩ (-12),
      .sub 1 14221312 ⟨1,0⟩ 4,
      .sub 1 583073792 ⟨1,0⟩ 8,
      .sub 1 628031488 ⟨1,0⟩ 12]))
    (.branch
    (.leaf [.sub 1 25749291008 ⟨1,0⟩ 12,
      .sub 1 18808832 ⟨1,0⟩ 4,
      .sub 1 808779776 ⟨1,0⟩ 8,
      .sub 1 19726336 ⟨1,0⟩ 4])
    (.leaf [.sub 1 1013383168 ⟨1,0⟩ (-8),
      .sub 1 53642788864 ⟨1,0⟩ 4,
      .sub 1 74407739392 ⟨1,0⟩ 4,
      .sub 1 93231251456 ⟨1,0⟩ (-4),
      .sub 1 67636559872 ⟨1,0⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 93818454016 ⟨1,0⟩ 4,
      .sub 1 117552447488 ⟨1,0⟩ (-4),
      .sub 1 102997164032 ⟨1,0⟩ 4,
      .sub 2 1792 ⟨1,0⟩ 4,
      .sub 2 78848 ⟨1,0⟩ 4,
      .sub 2 93184 ⟨1,0⟩ 4,
      .sub 2 121856 ⟨1,0⟩ 4,
      .sub 2 164864 ⟨1,0⟩ 4])
    (.branch
    (.leaf [.sub 2 207872 ⟨1,0⟩ 4,
      .sub 2 7168 ⟨1,0⟩ 24,
      .sub 2 5361664 ⟨1,0⟩ 4,
      .sub 2 7254016 ⟨1,0⟩ 4])
    (.leaf [.sub 2 9146368 ⟨1,0⟩ 4,
      .sub 2 315392 ⟨1,0⟩ 20,
      .sub 2 8572928 ⟨1,0⟩ 4,
      .sub 2 10809344 ⟨1,0⟩ 4,
      .sub 2 372736 ⟨1,0⟩ 20])))
    (.branch
    (.branch
    (.leaf [.sub 2 11210752 ⟨1,0⟩ 4,
      .sub 2 14135296 ⟨1,0⟩ 4,
      .sub 2 487424 ⟨1,0⟩ 20,
      .sub 2 659456 ⟨1,0⟩ 20])
    (.leaf [.sub 2 831488 ⟨1,0⟩ 20,
      .sub 2 28672 ⟨1,0⟩ 32,
      .sub 2 1691648 ⟨1,0⟩ 4,
      .sub 2 493273088 ⟨1,0⟩ 4,
      .sub 2 621953024 ⟨1,0⟩ 4]))
    (.branch
    (.leaf [.sub 2 21446656 ⟨1,0⟩ 16,
      .sub 2 29016064 ⟨1,0⟩ 16,
      .sub 2 36585472 ⟨1,0⟩ 16,
      .sub 2 1261568 ⟨1,0⟩ 20])
    (.leaf [.sub 2 34291712 ⟨1,0⟩ 16,
      .sub 2 43237376 ⟨1,0⟩ 16,
      .sub 2 1490944 ⟨1,0⟩ 20,
      .sub 2 44843008 ⟨1,0⟩ 16,
      .sub 2 56541184 ⟨1,0⟩ 16]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 2 1949696 ⟨1,0⟩ 20,
      .sub 2 2637824 ⟨1,0⟩ 20,
      .sub 2 155631616 ⟨1,0⟩ 4,
      .sub 2 3325952 ⟨1,0⟩ 20])
    (.leaf [.sub 2 196231168 ⟨1,0⟩ 4,
      .sub 2 6766592 ⟨1,0⟩ 16,
      .sub 2 1973092352 ⟨1,0⟩ 12,
      .sub 2 2487812096 ⟨1,0⟩ 12,
      .sub 2 85786624 ⟨1,0⟩ 8]))
    (.branch
    (.leaf [.sub 2 116064256 ⟨1,0⟩ 12,
      .sub 2 146341888 ⟨1,0⟩ 12,
      .sub 2 137166848 ⟨1,0⟩ 12,
      .sub 2 172949504 ⟨1,0⟩ 12])
    (.leaf [.sub 2 179372032 ⟨1,0⟩ 12,
      .sub 2 226164736 ⟨1,0⟩ 12,
      .sub 2 622526464 ⟨1,0⟩ 12,
      .sub 2 784924672 ⟨1,0⟩ 12,
      .sub 2 27066368 ⟨1,0⟩ 8])))
    (.branch
    (.branch
    (.leaf [.sub 2 7892369408 ⟨1,0⟩ 4,
      .sub 2 9951248384 ⟨1,0⟩ 4,
      .sub 2 2490105856 ⟨1,0⟩ 4,
      .sub 2 3139698688 ⟨1,0⟩ 4])
    (.leaf [.drop 3 7254016 ⟨1,0⟩ 4,
      .drop 3 7254016 ⟨1,0⟩ 4,
      .drop 3 29016064 ⟨1,0⟩ 6,
      .drop 3 899497984 ⟨1,0⟩ 4,
      .drop 3 1247690752 ⟨1,0⟩ 4]))
    (.branch
    (.leaf [.drop 7 29016064 ⟨1,0⟩ 4,
      .drop 7 29016064 ⟨1,0⟩ 4,
      .pair 92735340544 80896786432 84842971136 [(16,3893093429520891904)] ⟨1,0⟩ 4,
      .drop 3 3597991936 ⟨1,0⟩ 4])
    (.leaf [.pair 103645380608 84842971136 4758634496 [(16,4862999059020906496),(10,23749217011229523968)] ⟨1,0⟩ 4,
      .pair 103645380608 80896786432 4990763008 [(16,4862999059020906496),(10,23749217011229523968)] ⟨1,0⟩ 4,
      .drop 3 7079919616 ⟨1,0⟩ 4,
      .pair 6862415200256 84842971136 19260469673984 [(16,21318579620056404066304),(4,1634115472615627842125824)] ⟨1,0⟩ 4,
      .pair 7669758164992 5898174464 10031201517568 [(16,26629782847198483972096),(15,130050712353492873248768),(12,20994307837926899187712),(1,59165776634157624983552)] ⟨1,0⟩ 4]))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check2 : cleared slice2 plan2 = true := by decide +kernel

def plan3 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 18944 ⟨12,0⟩ 4,
      .sub 0 833536 ⟨12,0⟩ 4,
      .sub 0 985088 ⟨12,0⟩ 4,
      .sub 0 1288192 ⟨12,0⟩ 4,
      .sub 0 75776 ⟨12,0⟩ 20])
    (.leaf [.sub 0 3106816 ⟨12,0⟩ 4,
      .sub 0 56680448 ⟨12,0⟩ 4,
      .sub 0 3334144 ⟨12,0⟩ 16,
      .sub 0 136699904 ⟨12,0⟩ 4,
      .sub 0 66985984 ⟨12,0⟩ 4,
      .sub 0 3940352 ⟨12,0⟩ 16]))
    (.branch
    (.leaf [.sub 0 161554432 ⟨12,0⟩ 4,
      .sub 0 5152768 ⟨12,0⟩ 12,
      .sub 0 211263488 ⟨12,0⟩ 4,
      .sub 0 109420544 ⟨12,0⟩ (-4),
      .sub 0 303104 ⟨12,0⟩ 20])
    (.leaf [.sub 0 12427264 ⟨12,0⟩ 16,
      .sub 0 226721792 ⟨12,0⟩ 8,
      .sub 0 9295593472 ⟨12,0⟩ 4,
      .sub 0 13336576 ⟨12,0⟩ 12,
      .sub 0 546799616 ⟨12,0⟩ 12,
      .sub 0 267943936 ⟨12,0⟩ 8])))
    (.branch
    (.branch
    (.leaf [.sub 0 10985701376 ⟨12,0⟩ 4,
      .sub 0 15761408 ⟨12,0⟩ 12,
      .sub 0 646217728 ⟨12,0⟩ 12,
      .sub 0 20611072 ⟨12,0⟩ 4,
      .sub 0 845053952 ⟨12,0⟩ 12])
    (.leaf [.sub 0 437682176 ⟨12,0⟩ (-8),
      .sub 0 17944969216 ⟨12,0⟩ (-4),
      .sub 0 1212416 ⟨12,0⟩ 4,
      .sub 0 49709056 ⟨12,0⟩ 8,
      .sub 0 37182373888 ⟨12,0⟩ 8,
      .sub 0 2187198464 ⟨12,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 43942805504 ⟨12,0⟩ 8,
      .sub 0 2584870912 ⟨12,0⟩ 4,
      .sub 0 3380215808 ⟨12,0⟩ 4,
      .sub 0 71779876864 ⟨12,0⟩ (-8),
      .sub 1 18944 ⟨12,0⟩ 4,
      .sub 1 227328 ⟨12,0⟩ 4])
    (.leaf [.sub 1 378880 ⟨12,0⟩ 4,
      .sub 1 833536 ⟨12,0⟩ 4,
      .sub 1 1742848 ⟨12,0⟩ 4,
      .sub 1 75776 ⟨12,0⟩ 16,
      .sub 1 3106816 ⟨12,0⟩ 4,
      .sub 1 20914176 ⟨12,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 909312 ⟨12,0⟩ 12,
      .sub 1 37281792 ⟨12,0⟩ 4,
      .sub 1 16670720 ⟨12,0⟩ 4,
      .sub 1 1515520 ⟨12,0⟩ 12,
      .sub 1 62136320 ⟨12,0⟩ 4])
    (.leaf [.sub 1 76685312 ⟨12,0⟩ 4,
      .sub 1 3334144 ⟨12,0⟩ 12,
      .sub 1 136699904 ⟨12,0⟩ 4,
      .sub 1 6971392 ⟨12,0⟩ 12,
      .sub 1 285827072 ⟨12,0⟩ 4,
      .sub 1 303104 ⟨12,0⟩ 8]))
    (.branch
    (.leaf [.sub 1 12427264 ⟨12,0⟩ 16,
      .sub 1 16064512 ⟨12,0⟩ 4,
      .sub 1 83656704 ⟨12,0⟩ 8,
      .sub 1 3429924864 ⟨12,0⟩ 4,
      .sub 1 3637248 ⟨12,0⟩ 4])
    (.leaf [.sub 1 149127168 ⟨12,0⟩ 12,
      .sub 1 66682880 ⟨12,0⟩ 8,
      .sub 1 2733998080 ⟨12,0⟩ 4,
      .sub 1 6062080 ⟨12,0⟩ 4,
      .sub 1 248545280 ⟨12,0⟩ 12,
      .sub 1 306741248 ⟨12,0⟩ 8])))
    (.branch
    (.branch
    (.leaf [.sub 1 12576391168 ⟨12,0⟩ 4,
      .sub 1 13336576 ⟨12,0⟩ 4,
      .sub 1 546799616 ⟨12,0⟩ 12,
      .sub 1 27885568 ⟨12,0⟩ 4,
      .sub 1 1143308288 ⟨12,0⟩ 12])
    (.leaf [.sub 1 49709056 ⟨12,0⟩ 8,
      .sub 1 2634579968 ⟨12,0⟩ 4,
      .sub 1 64258048 ⟨12,0⟩ 8,
      .sub 1 13719699456 ⟨12,0⟩ 8,
      .sub 1 596508672 ⟨12,0⟩ 4,
      .sub 1 10935992320 ⟨12,0⟩ 8]))
    (.branch
    (.leaf [.sub 1 994181120 ⟨12,0⟩ 4,
      .sub 1 50305564672 ⟨12,0⟩ 8,
      .sub 1 2187198464 ⟨12,0⟩ 4,
      .sub 1 4573233152 ⟨12,0⟩ 4,
      .sub 1 10538319872 ⟨12,0⟩ 8,
      .drop 7 1742848 ⟨12,0⟩ 4])
    (.leaf [.drop 7 20914176 ⟨12,0⟩ 4,
      .drop 0 76685312 ⟨12,0⟩ 4,
      .drop 7 3334144 ⟨12,0⟩ 4,
      .drop 7 90628096 ⟨12,0⟩ 4,
      .drop 0 306741248 ⟨12,0⟩ 4,
      .drop 0 306741248 ⟨12,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check3 : cleared slice3 plan3 = true := by decide +kernel

def plan4 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 1024 ⟨10,0⟩ 4,
      .sub 0 45056 ⟨10,0⟩ 4,
      .sub 0 53248 ⟨10,0⟩ 4,
      .sub 0 94208 ⟨10,0⟩ 4,
      .sub 0 118784 ⟨10,0⟩ 4])
    (.leaf [.sub 0 126976 ⟨10,0⟩ 4,
      .sub 0 176128 ⟨10,0⟩ 4,
      .sub 0 4145152 ⟨10,0⟩ 4,
      .sub 0 5226496 ⟨10,0⟩ 4,
      .sub 0 5586944 ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 7749632 ⟨10,0⟩ 4,
      .sub 0 4898816 ⟨10,0⟩ 4,
      .sub 0 6176768 ⟨10,0⟩ 4,
      .sub 0 6602752 ⟨10,0⟩ 4,
      .sub 0 9158656 ⟨10,0⟩ 4])
    (.leaf [.sub 0 11681792 ⟨10,0⟩ 4,
      .sub 0 16203776 ⟨10,0⟩ 4,
      .sub 0 14729216 ⟨10,0⟩ 4,
      .sub 0 20430848 ⟨10,0⟩ 4,
      .sub 0 22429696 ⟨10,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 513998848 ⟨10,0⟩ 4,
      .sub 0 712966144 ⟨10,0⟩ 4,
      .sub 0 648085504 ⟨10,0⟩ 4,
      .sub 0 898957312 ⟨10,0⟩ 4,
      .sub 0 986906624 ⟨10,0⟩ 4])
    (.leaf [.sub 0 607453184 ⟨10,0⟩ 4,
      .sub 0 842596352 ⟨10,0⟩ 4,
      .sub 0 765919232 ⟨10,0⟩ 4,
      .sub 0 1062404096 ⟨10,0⟩ 4,
      .sub 0 1166344192 ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.pair 890368 11008 1401856 [(13,358875136)] ⟨10,0⟩ 4,
      .drop 3 11264 ⟨10,0⟩ 4,
      .pair 10684416 132096 16822272 [(13,51678019584)] ⟨10,0⟩ 4,
      .pair 17807360 220160 28037120 [(13,143550054400)] ⟨10,0⟩ 4,
      .pair 39176192 484352 61681664 [(13,694782263296)] ⟨10,0⟩ 8])
    (.leaf [.pair 46299136 572416 72896512 [(13,970398367744)] ⟨10,0⟩ 4,
      .pair 1742848 23552 128970752 [] ⟨10,0⟩ 4,
      .pair 3561472 44032 5607424 [(13,5742002176)] ⟨10,0⟩ 8,
      .drop 3 225280 ⟨10,0⟩ 4,
      .drop 3 1036288 ⟨10,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.drop 3 1306624 ⟨10,0⟩ 4,
      .drop 3 1396736 ⟨10,0⟩ 4,
      .drop 3 1937408 ⟨10,0⟩ 4,
      .pair 470114304 5812224 740179968 [(13,100048645914624)] ⟨10,0⟩ 4,
      .pair 555589632 6868992 874758144 [(13,139737364955136)] ⟨10,0⟩ 4])
    (.leaf [.pair 42737664 528384 67289088 [(13,826848313344)] ⟨10,0⟩ 4,
      .pair 783523840 9687040 1233633280 [(13,277912905318400)] ⟨10,0⟩ 8,
      .pair 925982720 11448320 1457930240 [(13,388159347097600)] ⟨10,0⟩ 4,
      .pair 71229440 880640 112148480 [(13,2296800870400)] ⟨10,0⟩ 4,
      .pair 48799744 471040 1547649024 [(14,48600306417664)] ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.pair 2037161984 25186304 3207446528 [(13,1878691239952384)] ⟨10,0⟩ 4,
      .pair 3604209664 44560384 5674713088 [(13,5880637076537344)] ⟨10,0⟩ 8,
      .pair 156704768 1937408 246726656 [(13,11116516212736)] ⟨10,0⟩ 8,
      .pair 90628096 1224704 6706479104 [] ⟨10,0⟩ 4,
      .pair 185196544 2289664 291586048 [(13,15526373883904)] ⟨10,0⟩ 8])
    (.leaf [.pair 327655424 4050944 515883008 [(13,48600306417664)] ⟨10,0⟩ 4,
      .pair 755032064 9334784 1188773888 [(13,258068545798144)] ⟨10,0⟩ 4,
      .drop 3 20725760 ⟨10,0⟩ 4,
      .drop 3 26132480 ⟨10,0⟩ 4,
      .drop 3 27934720 ⟨10,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 3 120209408 ⟨10,0⟩ 4,
      .drop 3 128499712 ⟨10,0⟩ 4,
      .drop 3 178241536 ⟨10,0⟩ 8,
      .drop 3 246726656 ⟨10,0⟩ 4,
      .pair 920223744 12435456 1541996544 [(12,618562263711744)] ⟨10,0⟩ 2])
    (.leaf [.pair 43250515968 534724608 68096557056 [(13,846811739021377536)] ⟨10,0⟩ 4,
      .pair 1880457216 23248896 2960719872 [(13,1600778334633984)] ⟨10,0⟩ 4,
      .pair 2222358528 27475968 3499032576 [(13,2235797839282176)] ⟨10,0⟩ 4,
      .pair 40743239680 503726080 64148930560 [(13,751476495980953600)] ⟨10,0⟩ 4,
      .pair 3134095360 38748160 4934533120 [(13,4446606485094400)] ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.pair 3703930880 45793280 5831720960 [(13,6210549553561600)] ⟨10,0⟩ 4,
      .pair 2147188736 12435456 2569994240 [(14,94090193224597504),(12,1030937106186240)] ⟨10,0⟩ 2,
      .pair 2537586688 24494080 80477749248 [(14,131415228553363456)] ⟨10,0⟩ 4,
      .pair 187418902528 2317139968 295085080576 [(13,15901242654956978176)] ⟨10,0⟩ 4,
      .pair 8148647936 100745216 12829786112 [(13,30059059839238144)] ⟨10,0⟩ 4])
    (.leaf [.pair 14416838656 178241536 22698852352 [(13,94090193224597504)] ⟨10,0⟩ 4,
      .pair 33221410816 410730496 52306051072 [(13,499620704665206784)] ⟨10,0⟩ 4,
      .pair 17038082048 210649088 26825916416 [(13,131415228553363456)] ⟨10,0⟩ 4,
      .pair 39261667328 485408768 61816242176 [(13,697817347838181376)] ⟨10,0⟩ 4,
      .drop 3 3564830720 ⟨10,0⟩ 4,
      .drop 3 3240427520 ⟨10,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check4 : cleared slice4 plan4 = true := by decide +kernel

def plan5 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 2 11264 ⟨2,0⟩ 4,
      .sub 2 225280 ⟨2,0⟩ 4,
      .sub 2 765952 ⟨2,0⟩ 4,
      .sub 2 1036288 ⟨2,0⟩ 8,
      .sub 2 1306624 ⟨2,0⟩ 4])
    (.leaf [.sub 2 45056 ⟨2,0⟩ 8,
      .sub 2 15319040 ⟨2,0⟩ 4,
      .sub 2 20725760 ⟨2,0⟩ 4,
      .sub 2 26132480 ⟨2,0⟩ 4,
      .sub 2 901120 ⟨2,0⟩ 8,
      .sub 2 70467584 ⟨2,0⟩ 8]))
    (.branch
    (.leaf [.sub 2 88850432 ⟨2,0⟩ 4,
      .sub 2 3063808 ⟨2,0⟩ 8,
      .sub 2 120209408 ⟨2,0⟩ 4,
      .sub 2 4145152 ⟨2,0⟩ 12,
      .sub 2 5226496 ⟨2,0⟩ 4])
    (.leaf [.sub 2 1409351680 ⟨2,0⟩ 4,
      .sub 2 1777008640 ⟨2,0⟩ 4,
      .sub 2 61276160 ⟨2,0⟩ 8,
      .sub 2 82903040 ⟨2,0⟩ 4,
      .sub 2 104529920 ⟨2,0⟩ 4,
      .sub 2 8174239744 ⟨2,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 2 281870336 ⟨2,0⟩ 12,
      .sub 2 355401728 ⟨2,0⟩ 4,
      .sub 2 480837632 ⟨2,0⟩ 4,
      .sub 2 5637406720 ⟨2,0⟩ 4,
      .sub 2 7108034560 ⟨2,0⟩ 4])
    (.leaf [.sub 2 32696958976 ⟨2,0⟩ 4,
      .drop 3 1036288 ⟨2,0⟩ 4,
      .pair 536797184 1418678272 20725760 [(9,5880637076537344)] ⟨2,0⟩ 4,
      .pair 3604209664 44560384 5674713088 [(13,5880637076537344)] ⟨2,0⟩ 4,
      .drop 0 70467584 ⟨2,0⟩ 4,
      .drop 0 4145152 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.drop 0 128499712 ⟨2,0⟩ 4,
      .drop 0 169951232 ⟨2,0⟩ 4,
      .drop 0 178241536 ⟨2,0⟩ 2,
      .drop 3 128499712 ⟨2,0⟩ 4,
      .pair 3701620736 44560384 11556683776 [(16,6202804922220544),(10,30292368636772352)] ⟨2,0⟩ 4])
    (.leaf [.pair 36502208512 352337920 385880489984 [(9,27192065841908678656)] ⟨2,0⟩ 4,
      .pair 100917870592 232663236608 3564830720 [(16,4610419468005277696),(9,165881010654965399552)] ⟨2,0⟩ 4,
      .pair 14416838656 178241536 930652946432 [(16,94090193224597504)] ⟨2,0⟩ 4,
      .pair 429388005376 335143829504 20676018176 [(16,83464943033399640064),(10,407614112376408768512)] ⟨2,0⟩ 4,
      .drop 3 22698852352 ⟨2,0⟩ 4,
      .pair 5986362195968 57783418880 63284400357376 [(9,731357802883975821131776)] ⟨2,0⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check5 : cleared slice5 plan5 = true := by decide +kernel

def plan6 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 23552 ⟨6,0⟩ 4,
      .sub 1 282624 ⟨6,0⟩ 4,
      .sub 1 1036288 ⟨6,0⟩ 4,
      .sub 1 94208 ⟨6,0⟩ 8,
      .sub 1 2920448 ⟨6,0⟩ 4,
      .sub 1 3862528 ⟨6,0⟩ 4,
      .sub 1 4050944 ⟨6,0⟩ 4,
      .sub 1 1130496 ⟨6,0⟩ 8])
    (.branch
    (.leaf [.sub 1 35045376 ⟨6,0⟩ 4,
      .sub 1 46350336 ⟨6,0⟩ 4,
      .sub 1 48611328 ⟨6,0⟩ 4,
      .sub 1 4145152 ⟨6,0⟩ 8])
    (.leaf [.sub 1 128499712 ⟨6,0⟩ 4,
      .sub 1 169951232 ⟨6,0⟩ 4,
      .sub 1 178241536 ⟨6,0⟩ 4,
      .sub 1 11681792 ⟨6,0⟩ 4,
      .sub 1 478953472 ⟨6,0⟩ 4])))
    (.branch
    (.leaf [.sub 1 15450112 ⟨6,0⟩ 4,
      .sub 1 664354816 ⟨6,0⟩ 4,
      .sub 1 16203776 ⟨6,0⟩ 4,
      .sub 1 832421888 ⟨6,0⟩ (-4),
      .sub 1 140181504 ⟨6,0⟩ 4,
      .sub 1 5747441664 ⟨6,0⟩ 4,
      .sub 1 185401344 ⟨6,0⟩ 4,
      .sub 1 7972257792 ⟨6,0⟩ 4])
    (.branch
    (.leaf [.sub 1 194445312 ⟨6,0⟩ 4,
      .sub 1 9989062656 ⟨6,0⟩ (-4),
      .sub 1 513998848 ⟨6,0⟩ 4,
      .sub 1 21073952768 ⟨6,0⟩ 4])
    (.leaf [.sub 1 679804928 ⟨6,0⟩ 4,
      .sub 1 29231611904 ⟨6,0⟩ 4,
      .sub 1 712966144 ⟨6,0⟩ 4,
      .sub 1 36626563072 ⟨6,0⟩ (-4),
      .sub 2 23552 ⟨6,0⟩ 4]))))
    (.branch
    (.branch
    (.leaf [.sub 2 282624 ⟨6,0⟩ 4,
      .sub 2 1036288 ⟨6,0⟩ 8,
      .sub 2 1224704 ⟨6,0⟩ 4,
      .sub 2 1601536 ⟨6,0⟩ 4,
      .sub 2 94208 ⟨6,0⟩ 8,
      .sub 2 12435456 ⟨6,0⟩ 4,
      .sub 2 14696448 ⟨6,0⟩ 4,
      .sub 2 19218432 ⟨6,0⟩ 4])
    (.branch
    (.leaf [.sub 2 1130496 ⟨6,0⟩ 8,
      .sub 2 53886976 ⟨6,0⟩ 4,
      .sub 2 70467584 ⟨6,0⟩ 8,
      .sub 2 4145152 ⟨6,0⟩ 12])
    (.leaf [.sub 2 4898816 ⟨6,0⟩ 4,
      .sub 2 6406144 ⟨6,0⟩ 4,
      .sub 2 22233088 ⟨6,0⟩ 4,
      .sub 2 845611008 ⟨6,0⟩ 4,
      .sub 2 49741824 ⟨6,0⟩ 4])))
    (.branch
    (.leaf [.sub 2 58785792 ⟨6,0⟩ 4,
      .sub 2 76873728 ⟨6,0⟩ 4,
      .sub 2 266797056 ⟨6,0⟩ 4,
      .sub 2 215547904 ⟨6,0⟩ 4,
      .sub 2 281870336 ⟨6,0⟩ 4,
      .sub 2 978255872 ⟨6,0⟩ 4,
      .drop 0 1036288 ⟨6,0⟩ 8,
      .drop 0 70467584 ⟨6,0⟩ 4])
    (.branch
    (.leaf [.drop 3 29016064 ⟨6,0⟩ 4,
      .drop 0 4145152 ⟨6,0⟩ 2,
      .drop 0 128499712 ⟨6,0⟩ 4,
      .drop 0 178241536 ⟨6,0⟩ 4])
    (.leaf [.drop 7 4145152 ⟨6,0⟩ 2,
      .drop 0 8737980416 ⟨6,0⟩ 4,
      .drop 0 11556683776 ⟨6,0⟩ 4,
      .drop 0 12120424448 ⟨6,0⟩ 4,
      .pair 68361846784 26213941248 6681985024 [(15,12945545971521028096),(8,58387054279717289984)] ⟨6,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check6 : cleared slice6 plan6 = true := by decide +kernel

def plan7 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 3561472 ⟨12,16⟩ 4,
      .sub 0 156704768 ⟨12,16⟩ 4,
      .sub 0 185196544 ⟨12,16⟩ 4,
      .sub 0 242180096 ⟨12,16⟩ 4,
      .sub 0 14245888 ⟨12,16⟩ 16,
      .sub 0 10655924224 ⟨12,16⟩ 4])
    (.leaf [.sub 0 626819072 ⟨12,16⟩ 12,
      .sub 0 12593364992 ⟨12,16⟩ 4,
      .sub 0 740786176 ⟨12,16⟩ 12,
      .sub 0 968720384 ⟨12,16⟩ 12,
      .sub 0 20571062272 ⟨12,16⟩ (-4),
      .sub 0 56983552 ⟨12,16⟩ 8]))
    (.branch
    (.leaf [.sub 0 42623696896 ⟨12,16⟩ 8,
      .sub 0 2507276288 ⟨12,16⟩ 4,
      .sub 0 50373459968 ⟨12,16⟩ 8,
      .sub 0 2963144704 ⟨12,16⟩ 4,
      .sub 0 3874881536 ⟨12,16⟩ 4,
      .sub 0 82284249088 ⟨12,16⟩ (-8)])
    (.leaf [.sub 1 3561472 ⟨12,16⟩ 4,
      .sub 1 42737664 ⟨12,16⟩ 4,
      .sub 1 71229440 ⟨12,16⟩ 4,
      .sub 1 156704768 ⟨12,16⟩ 4,
      .sub 1 327655424 ⟨12,16⟩ 4,
      .sub 1 14245888 ⟨12,16⟩ 16,
      .sub 1 3931865088 ⟨12,16⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 1 170950656 ⟨12,16⟩ 12,
      .sub 1 3134095360 ⟨12,16⟩ 4,
      .sub 1 284917760 ⟨12,16⟩ 12,
      .sub 1 14416838656 ⟨12,16⟩ 4,
      .sub 1 626819072 ⟨12,16⟩ 12,
      .sub 1 1310621696 ⟨12,16⟩ 12])
    (.leaf [.sub 1 56983552 ⟨12,16⟩ 8,
      .sub 1 3020128256 ⟨12,16⟩ 4,
      .sub 1 15727460352 ⟨12,16⟩ 8,
      .sub 1 683802624 ⟨12,16⟩ 4,
      .sub 1 12536381440 ⟨12,16⟩ 8,
      .sub 1 1139671040 ⟨12,16⟩ 4]))
    (.branch
    (.leaf [.sub 1 57667354624 ⟨12,16⟩ 8,
      .sub 1 2507276288 ⟨12,16⟩ 4,
      .sub 1 5242486784 ⟨12,16⟩ 4,
      .sub 1 12080513024 ⟨12,16⟩ 8,
      .drop 3 3561472 ⟨12,16⟩ 4,
      .drop 3 42737664 ⟨12,16⟩ 4])
    (.leaf [.drop 3 71229440 ⟨12,16⟩ 4,
      .drop 3 156704768 ⟨12,16⟩ 4,
      .drop 3 3931865088 ⟨12,16⟩ 4,
      .drop 3 3134095360 ⟨12,16⟩ 4,
      .drop 3 14416838656 ⟨12,16⟩ 2,
      .pair 273919934464 61271564288 749675610112 [(15,207845236833135886336)] ⟨12,16⟩ 2,
      .drop 3 3020128256 ⟨12,16⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check7 : cleared slice7 plan7 = true := by decide +kernel

def plan8 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 2 856064 ⟨14,0⟩ 4,
      .sub 2 17121280 ⟨14,0⟩ 4,
      .sub 2 78757888 ⟨14,0⟩ 8,
      .sub 2 99303424 ⟨14,0⟩ 4,
      .sub 2 3424256 ⟨14,0⟩ 8])
    (.leaf [.sub 2 1575157760 ⟨14,0⟩ 4,
      .sub 2 1986068480 ⟨14,0⟩ 4,
      .sub 2 68485120 ⟨14,0⟩ 8,
      .sub 2 9135915008 ⟨14,0⟩ 4,
      .sub 2 315031552 ⟨14,0⟩ 12,
      .sub 2 397213696 ⟨14,0⟩ 4]))
    (.branch
    (.leaf [.sub 2 6300631040 ⟨14,0⟩ 4,
      .sub 2 7944273920 ⟨14,0⟩ 4,
      .sub 2 36543660032 ⟨14,0⟩ 4,
      .drop 0 856064 ⟨14,0⟩ 4,
      .drop 0 78757888 ⟨14,0⟩ 2,
      .drop 0 78757888 ⟨14,0⟩ 2])
    (.leaf [.drop 0 3229073408 ⟨14,0⟩ 2,
      .drop 0 147243008 ⟨14,0⟩ 4,
      .pair 1266974720 17121280 93756129280 [] ⟨14,0⟩ 4,
      .pair 40796585984 393789440 431278194688 [(9,33966559754079698944)] ⟨14,0⟩ 4,
      .pair 1917439541248 16932945920 17682405982208 [(16,1664361427949905248256),(9,59883044846442509238272)] ⟨14,0⟩ 4,
      .pair 5828083712 78757888 431278194688 [] ⟨14,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 0 9765978112 ⟨14,0⟩ 2,
      .drop 0 9765978112 ⟨14,0⟩ 2,
      .drop 0 400405102592 ⟨14,0⟩ 4,
      .drop 0 12916293632 ⟨14,0⟩ 4,
      .pair 103645380608 64581468160 13546356736 [(16,4862999059020906496),(9,174968721245997105152)] ⟨14,0⟩ 4])
    (.leaf [.pair 429388005376 374572515328 392844345344 [(16,83464943033399640064)] ⟨14,0⟩ 2,
      .pair 6690640101376 64581468160 70729623928832 [(9,913564591145727582797824)] ⟨14,0⟩ 4,
      .sub 2 29016064 ⟨13,2⟩ (-4),
      .sub 2 1973092352 ⟨13,2⟩ (-4),
      .sub 2 315031552 ⟨14,6⟩ 4,
      .drop 0 19689472 ⟨14,6⟩ 4]))
    (.branch
    (.leaf [.drop 0 78757888 ⟨14,6⟩ 4,
      .drop 0 78757888 ⟨14,6⟩ 4,
      .drop 0 3386589184 ⟨14,6⟩ 4,
      .drop 0 9765978112 ⟨14,6⟩ 4,
      .drop 0 13546356736 ⟨14,6⟩ 4,
      .drop 0 19216924672 ⟨14,6⟩ 4])
    (.leaf [.sub 0 1082687488 ⟨934,12⟩ (-4),
      .sub 2 2205220864 ⟨13,14⟩ (-4),
      .sub 1 495910912 ⟨13,16⟩ 4,
      .drop 3 5455020032 ⟨13,16⟩ 4,
      .drop 7 306741248 ⟨2,90⟩ 4,
      .drop 0 194822144 ⟨2,118⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check8 : cleared slice8 plan8 = true := by decide +kernel

def plan9 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 2 315392 ⟨1,2⟩ 4,
      .sub 2 21446656 ⟨1,2⟩ 4,
      .sub 2 29016064 ⟨1,2⟩ 4,
      .sub 2 36585472 ⟨1,2⟩ 4,
      .sub 2 1261568 ⟨1,2⟩ 8,
      .sub 2 1973092352 ⟨1,2⟩ 4])
    (.leaf [.sub 2 2487812096 ⟨1,2⟩ 4,
      .sub 2 85786624 ⟨1,2⟩ 8,
      .sub 2 116064256 ⟨1,2⟩ 4,
      .sub 2 146341888 ⟨1,2⟩ 4,
      .sub 2 7892369408 ⟨1,2⟩ 4,
      .sub 2 9951248384 ⟨1,2⟩ 4,
      .drop 3 29016064 ⟨1,2⟩ 2]))
    (.branch
    (.leaf [.drop 4 23969792 ⟨1,2⟩ 4,
      .drop 3 1261568 ⟨1,2⟩ 2,
      .drop 3 29016064 ⟨1,2⟩ 4,
      .drop 3 899497984 ⟨1,2⟩ 4,
      .drop 3 1189658624 ⟨1,2⟩ 4,
      .drop 3 36585472 ⟨1,2⟩ 4,
      .drop 7 23969792 ⟨1,2⟩ 4])
    (.leaf [.drop 3 1261568 ⟨1,2⟩ 2,
      .pair 88034738176 29016064 147517669376 [(12,5661150566630293504),(6,4280382135744856064)] ⟨1,2⟩ 2,
      .pair 88034738176 1189658624 283242201088 [(4,336961527205081382912)] ⟨1,2⟩ 2,
      .drop 3 3597991936 ⟨1,2⟩ 4,
      .pair 130683305984 102000295936 6292701184 [(16,7731157294209040384),(10,37756316647342211072)] ⟨1,2⟩ 4,
      .drop 3 6908346368 ⟨1,2⟩ 4,
      .pair 7669758164992 4990763008 19260469673984 [(16,26629782847198483972096),(15,130050712353492873248768),(4,1249617714353127173390336),(2,96124439565625167183872)] ⟨1,2⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 303104 ⟨10,12⟩ 4,
      .sub 0 13336576 ⟨10,12⟩ 4,
      .sub 0 15761408 ⟨10,12⟩ 4,
      .drop 7 132456448 ⟨10,12⟩ 4,
      .drop 3 6971392 ⟨10,12⟩ 2,
      .drop 7 1087537152 ⟨10,12⟩ 4])
    (.leaf [.drop 3 66682880 ⟨10,12⟩ 4,
      .drop 3 306741248 ⟨10,12⟩ 4,
      .sub 2 7159808 ⟨34,0⟩ 4,
      .sub 2 85917696 ⟨34,0⟩ 4,
      .sub 2 315031552 ⟨34,0⟩ 4,
      .drop 0 13546356736 ⟨34,0⟩ 4,
      .drop 3 2117632 ⟨560,0⟩ 4]))
    (.branch
    (.leaf [.drop 3 42352640 ⟨560,0⟩ 4,
      .drop 3 194822144 ⟨560,0⟩ 4,
      .drop 3 245645312 ⟨560,0⟩ 4,
      .drop 3 3896442880 ⟨560,0⟩ 4,
      .drop 3 4912906240 ⟨560,0⟩ 4,
      .drop 3 1363755008 ⟨6,186⟩ 4,
      .drop 0 194822144 ⟨6,186⟩ 2])
    (.leaf [.drop 3 3334144 ⟨32,12⟩ 4,
      .drop 7 66682880 ⟨32,12⟩ 4,
      .drop 3 306741248 ⟨32,12⟩ 4,
      .drop 0 194822144 ⟨50,6⟩ 4,
      .drop 0 13247905792 ⟨50,6⟩ 4,
      .drop 3 5455020032 ⟨1,560⟩ 4,
      .drop 3 93356032 ⟨25,32⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check9 : cleared slice9 plan9 = true := by decide +kernel

def plan10 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 77824 ⟨54,0⟩ 4,
      .sub 0 7159808 ⟨54,0⟩ 4,
      .sub 0 9027584 ⟨54,0⟩ 4,
      .sub 0 9650176 ⟨54,0⟩ 4,
      .sub 0 13385728 ⟨54,0⟩ 4,
      .sub 0 887816192 ⟨54,0⟩ 4,
      .sub 0 1231486976 ⟨54,0⟩ 4])
    (.leaf [.sub 0 1119420416 ⟨54,0⟩ 4,
      .sub 0 1552744448 ⟨54,0⟩ 4,
      .sub 0 1704656896 ⟨54,0⟩ 4,
      .pair 67667968 836608 106541056 [(13,2072862785536)] ⟨54,0⟩ 4,
      .pair 812015616 10039296 1278492672 [(13,298492241117184)] ⟨54,0⟩ 4,
      .pair 1353359360 16732160 2130821120 [(13,829145114214400)] ⟨54,0⟩ 4,
      .pair 2977390592 36810752 4687806464 [(13,4013062352797696)] ⟨54,0⟩ 4,
      .pair 132456448 1789952 9801777152 [] ⟨54,0⟩ 4]))
    (.branch
    (.leaf [.drop 0 78757888 ⟨54,0⟩ 4,
      .drop 0 99303424 ⟨54,0⟩ 4,
      .pair 1589477376 21479424 5113970688 [(4,109845144731123712)] ⟨54,0⟩ 4,
      .pair 74705436672 923615232 117621325824 [(13,2526438328815845376)] ⟨54,0⟩ 4,
      .pair 59547811840 736215040 93756129280 [(13,1605224941119078400)] ⟨54,0⟩ 4,
      .pair 3708780544 35799040 2663448576 [(14,280715369868427264),(12,3075771035811840)] ⟨54,0⟩ 4,
      .pair 273919934464 3386589184 431278194688 [(13,33966559754079698944)] ⟨54,0⟩ 2,
      .pair 273919934464 147243008 431278194688 [(16,33966559754079698944),(4,2603610645497500401664),(6,63502698670670741504)] ⟨54,0⟩ 2])
    (.leaf [.pair 57382436864 709443584 90346815488 [(13,1490603920530079744)] ⟨54,0⟩ 4,
      .drop 0 18751225856 ⟨54,0⟩ 4,
      .drop 1 39207108608 ⟨54,0⟩ 4,
      .drop 12 315031552 ⟨54,0⟩ 4,
      .sub 2 4145152 ⟨2,6⟩ 4,
      .sub 2 281870336 ⟨2,6⟩ 4,
      .drop 0 259072 ⟨2,6⟩ 4,
      .drop 0 17616896 ⟨2,6⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 0 1036288 ⟨2,6⟩ 4,
      .drop 0 32124928 ⟨2,6⟩ 4,
      .drop 0 42487808 ⟨2,6⟩ 4,
      .drop 0 44560384 ⟨2,6⟩ 4,
      .drop 0 2184495104 ⟨2,6⟩ 4,
      .drop 0 2889170944 ⟨2,6⟩ 4,
      .drop 0 3030106112 ⟨2,6⟩ 4,
      .drop 0 5268488192 ⟨2,6⟩ 4])
    (.leaf [.drop 0 169951232 ⟨2,6⟩ 2,
      .drop 0 178241536 ⟨2,6⟩ 4,
      .drop 0 252854272 ⟨2,6⟩ 4,
      .drop 7 4145152 ⟨2,6⟩ 4,
      .drop 0 358257197056 ⟨2,6⟩ 4,
      .drop 0 17194090496 ⟨2,6⟩ 4,
      .sub 2 7159808 ⟨4,6⟩ 4,
      .sub 2 85917696 ⟨4,6⟩ 4]))
    (.branch
    (.leaf [.sub 2 315031552 ⟨4,6⟩ 4,
      .drop 0 2441494528 ⟨4,6⟩ 4,
      .drop 0 3229073408 ⟨4,6⟩ 4,
      .pair 5828083712 78757888 9765978112 [(12,24811219688882176)] ⟨4,6⟩ 4,
      .drop 0 13546356736 ⟨4,6⟩ 4,
      .sub 0 23035904 ⟨54,12⟩ 4,
      .drop 7 5758976 ⟨54,12⟩ 8,
      .drop 7 69107712 ⟨54,12⟩ 4])
    (.leaf [.drop 7 115179520 ⟨54,12⟩ 4,
      .drop 7 253394944 ⟨54,12⟩ 4,
      .drop 7 529825792 ⟨54,12⟩ 4,
      .drop 3 4990763008 ⟨21,0⟩ 4,
      .sub 1 398884864 ⟨25,16⟩ 4,
      .sub 1 1595539456 ⟨25,16⟩ 4,
      .drop 3 100917870592 ⟨181,186⟩ 4,
      .drop 7 161251328 ⟨109,12⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check10 : cleared slice10 plan10 = true := by decide +kernel

def plan11 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 659456 ⟨13,0⟩ 4,
      .sub 1 2637824 ⟨13,0⟩ 8,
      .sub 1 81772544 ⟨13,0⟩ 4,
      .sub 1 108150784 ⟨13,0⟩ 4,
      .sub 1 113426432 ⟨13,0⟩ 4,
      .sub 1 327090176 ⟨13,0⟩ 4])
    (.leaf [.sub 1 13410697216 ⟨13,0⟩ 4,
      .sub 1 432603136 ⟨13,0⟩ 4,
      .sub 1 18601934848 ⟨13,0⟩ 4,
      .sub 1 453705728 ⟨13,0⟩ 4,
      .sub 1 23307812864 ⟨13,0⟩ (-4),
      .sub 2 659456 ⟨13,0⟩ 4]))
    (.branch
    (.leaf [.sub 2 29016064 ⟨13,0⟩ 4,
      .sub 2 34291712 ⟨13,0⟩ 4,
      .sub 2 44843008 ⟨13,0⟩ 4,
      .sub 2 2637824 ⟨13,0⟩ 8,
      .sub 2 1973092352 ⟨13,0⟩ 4,
      .sub 2 116064256 ⟨13,0⟩ 4])
    (.leaf [.sub 2 137166848 ⟨13,0⟩ 4,
      .sub 2 179372032 ⟨13,0⟩ 4,
      .sub 2 622526464 ⟨13,0⟩ 4,
      .pair 2147188736 29016064 3597991936 [(12,3367727880208384)] ⟨13,0⟩ 4,
      .pair 92735340544 80896786432 84842971136 [(16,3893093429520891904)] ⟨13,0⟩ 4,
      .drop 3 147517669376 ⟨13,0⟩ 4,
      .drop 3 4758634496 ⟨13,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 2 544768 ⟨1,4⟩ 4,
      .sub 2 50118656 ⟨1,4⟩ 4,
      .sub 2 63193088 ⟨1,4⟩ 4,
      .sub 2 2179072 ⟨1,4⟩ 12,
      .sub 2 200474624 ⟨1,4⟩ 8,
      .sub 2 252772352 ⟨1,4⟩ 8])
    (.leaf [.sub 1 195198976 ⟨181,0⟩ 4,
      .sub 1 32012632064 ⟨181,0⟩ 4,
      .drop 1 48799744 ⟨181,0⟩ 4,
      .drop 1 3318382592 ⟨181,0⟩ 4,
      .drop 3 2147188736 ⟨181,0⟩ 4,
      .drop 1 8003158016 ⟨181,0⟩ 4,
      .drop 3 195198976 ⟨181,0⟩ 4]))
    (.branch
    (.leaf [.drop 1 544214745088 ⟨181,0⟩ 4,
      .drop 3 352138952704 ⟨181,0⟩ 4,
      .sub 1 17711104 ⟨118,0⟩ 4,
      .sub 1 212533248 ⟨118,0⟩ 4,
      .sub 1 779288576 ⟨118,0⟩ 4,
      .sub 0 1082687488 ⟨84,12⟩ 4])
    (.leaf [.sub 0 4330749952 ⟨84,12⟩ 4,
      .drop 3 306741248 ⟨38,0⟩ 4,
      .drop 3 25229467648 ⟨181,560⟩ 4,
      .drop 3 100917870592 ⟨181,560⟩ 12,
      .drop 3 403671482368 ⟨181,560⟩ 4,
      .drop 0 1095679737856 ⟨934,90⟩ 4,
      .drop 7 161251328 ⟨25,54⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check11 : cleared slice11 plan11 = true := by decide +kernel

def plan12 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 192512 ⟨186,0⟩ 4,
      .sub 0 8470528 ⟨186,0⟩ 4,
      .sub 0 10010624 ⟨186,0⟩ 4,
      .sub 0 17711104 ⟨186,0⟩ 4,
      .sub 0 22331392 ⟨186,0⟩ 4,
      .sub 0 779288576 ⟨186,0⟩ 4])
    (.leaf [.sub 0 982581248 ⟨186,0⟩ 4,
      .sub 0 920977408 ⟨186,0⟩ 4,
      .sub 0 1161232384 ⟨186,0⟩ 4,
      .pair 81913856 1106944 128405504 [(11,4901300076544)] ⟨186,0⟩ 4,
      .pair 982966272 13283328 1540866048 [(11,705787211022336)] ⟨186,0⟩ 4,
      .pair 99721216 577536 111656960 [(14,202945324908544),(11,2223652208640)] ⟨186,0⟩ 4]))
    (.branch
    (.leaf [.pair 99721216 962560 66994176 [(14,202945324908544),(11,2223652208640)] ⟨186,0⟩ 4,
      .pair 156704768 2117632 245645312 [(11,17937461149696)] ⟨186,0⟩ 4,
      .pair 4259520512 57561088 6677086208 [(11,13253115406974976)] ⟨186,0⟩ 4,
      .pair 4387733504 25411584 4912906240 [(14,392902149022941184),(11,4304990675927040)] ⟨186,0⟩ 4,
      .pair 4387733504 42352640 2947743744 [(14,392902149022941184),(11,4304990675927040)] ⟨186,0⟩ 4,
      .pair 5185503232 50053120 3483697152 [(14,548764158552702976),(11,6012755572162560)] ⟨186,0⟩ 4])
    (.leaf [.pair 5185503232 30031872 5806161920 [(14,548764158552702976),(11,6012755572162560)] ⟨186,0⟩ 4,
      .pair 14416838656 194822144 22599368704 [(11,151822671171026944)] ⟨186,0⟩ 4,
      .sub 2 23969792 ⟨1,14⟩ 4,
      .sub 2 2205220864 ⟨1,14⟩ 4,
      .sub 2 2780495872 ⟨1,14⟩ 4,
      .sub 2 95879168 ⟨1,14⟩ 8])))
    (.branch
    (.branch
    (.leaf [.sub 2 8820883456 ⟨1,14⟩ 4,
      .sub 2 11121983488 ⟨1,14⟩ 4,
      .drop 4 23969792 ⟨1,14⟩ 4,
      .drop 7 551305216 ⟨1,14⟩ 4,
      .sub 1 2121728 ⟨1,12⟩ 4,
      .sub 1 8486912 ⟨1,12⟩ 4])
    (.leaf [.sub 1 347963392 ⟨1,12⟩ 4,
      .sub 1 1391853568 ⟨1,12⟩ 4,
      .drop 7 2121728 ⟨1,12⟩ 4,
      .drop 7 93356032 ⟨1,12⟩ 4,
      .drop 7 110329856 ⟨1,12⟩ 4,
      .pair 20914176 282624 35045376 [(12,319505301504)] ⟨6,10⟩ 4]))
    (.branch
    (.leaf [.pair 76685312 1036288 128499712 [(12,4295571275776)] ⟨6,10⟩ 8,
      .pair 920223744 12435456 1541996544 [(12,618562263711744)] ⟨6,10⟩ 4,
      .pair 1087537152 14696448 1822359552 [(12,863942335266816)] ⟨6,10⟩ 4,
      .pair 3987636224 53886976 6681985024 [(12,11615224729698304)] ⟨6,10⟩ 4,
      .drop 0 13247905792 ⟨2,16⟩ 4,
      .pair 536797184 7254016 899497984 [(12,210482992513024)] ⟨13,32⟩ 4])
    (.leaf [.drop 3 1247690752 ⟨13,32⟩ 4,
      .pair 2147188736 29016064 3597991936 [(12,3367727880208384)] ⟨13,32⟩ 4,
      .drop 3 4990763008 ⟨13,32⟩ 4,
      .sub 2 200474624 ⟨13,4⟩ 4,
      .drop 7 93356032 ⟨25,10⟩ 4,
      .drop 0 1095679737856 ⟨254,90⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check12 : cleared slice12 plan12 = true := by decide +kernel

def plan13 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 3657728 ⟨84,0⟩ 4,
      .sub 0 336510976 ⟨84,0⟩ 4,
      .sub 0 424296448 ⟨84,0⟩ 4,
      .sub 0 14630912 ⟨84,0⟩ 12,
      .sub 0 1346043904 ⟨84,0⟩ 8])
    (.leaf [.sub 0 1697185792 ⟨84,0⟩ 8,
      .sub 0 58523648 ⟨84,0⟩ 4,
      .pair 6225453056 21031936 39035273216 [(11,28309909242118144)] ⟨84,0⟩ 4,
      .sub 2 544768 ⟨9,0⟩ 4,
      .sub 2 50118656 ⟨9,0⟩ 4,
      .sub 2 63193088 ⟨9,0⟩ 4]))
    (.branch
    (.leaf [.sub 2 2179072 ⟨9,0⟩ 12,
      .sub 2 200474624 ⟨9,0⟩ 8,
      .sub 2 252772352 ⟨9,0⟩ 8,
      .sub 0 14630912 ⟨934,0⟩ 4,
      .sub 0 1346043904 ⟨934,0⟩ 4])
    (.leaf [.sub 0 1697185792 ⟨934,0⟩ 4,
      .drop 0 160940032 ⟨934,0⟩ 4,
      .drop 0 18669043712 ⟨934,0⟩ 4,
      .drop 5 14806482944 ⟨934,0⟩ 4,
      .sub 1 2121728 ⟨25,0⟩ 4,
      .sub 1 8486912 ⟨25,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 1 347963392 ⟨25,0⟩ 4,
      .sub 1 1391853568 ⟨25,0⟩ 4,
      .drop 7 2121728 ⟨25,0⟩ 4,
      .drop 7 110329856 ⟨25,0⟩ 4,
      .drop 3 315392 ⟨1,10⟩ 4])
    (.leaf [.drop 3 29016064 ⟨1,10⟩ 4,
      .drop 3 54247424 ⟨1,10⟩ 4,
      .drop 3 3597991936 ⟨1,10⟩ 4,
      .drop 3 4990763008 ⟨1,10⟩ 4,
      .drop 3 39108608 ⟨1,32⟩ 4,
      .pair 2147188736 29016064 6908346368 [(4,200453020348055552)] ⟨1,32⟩ 4]))
    (.branch
    (.leaf [.drop 3 3597991936 ⟨1,32⟩ 4,
      .drop 3 4990763008 ⟨1,32⟩ 4,
      .drop 3 4536598528 ⟨1,32⟩ 4,
      .drop 3 6292701184 ⟨1,32⟩ 4,
      .drop 0 306741248 ⟨2,12⟩ 4,
      .drop 0 78757888 ⟨54,6⟩ 4])
    (.leaf [.drop 0 9765978112 ⟨54,6⟩ 4,
      .sub 2 200474624 ⟨69,0⟩ 4,
      .drop 3 76685312 ⟨32,90⟩ 4,
      .drop 3 306741248 ⟨32,90⟩ 4,
      .drop 3 5455020032 ⟨13,560⟩ 4,
      .drop 0 14806482944 ⟨14,118⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check13 : cleared slice13 plan13 = true := by decide +kernel

def plan14 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 3657728 ⟨4,16⟩ 4,
      .sub 0 336510976 ⟨4,16⟩ 4,
      .sub 0 424296448 ⟨4,16⟩ 4,
      .sub 0 14630912 ⟨4,16⟩ 12,
      .sub 0 1346043904 ⟨4,16⟩ 8])
    (.leaf [.sub 0 1697185792 ⟨4,16⟩ 8,
      .sub 0 58523648 ⟨4,16⟩ 4,
      .sub 1 1347584 ⟨1,16⟩ 4,
      .sub 1 123977728 ⟨1,16⟩ 4,
      .sub 1 156319744 ⟨1,16⟩ 4]))
    (.branch
    (.leaf [.sub 1 5390336 ⟨1,16⟩ 12,
      .sub 1 495910912 ⟨1,16⟩ 8,
      .sub 1 625278976 ⟨1,16⟩ 8,
      .sub 1 21561344 ⟨1,16⟩ 4,
      .pair 156704768 1937408 246726656 [(13,11116516212736)] ⟨32,0⟩ 4])
    (.leaf [.drop 3 38748160 ⟨32,0⟩ 4,
      .drop 3 162021376 ⟨32,0⟩ 4,
      .drop 3 224739328 ⟨32,0⟩ 4,
      .pair 14416838656 178241536 22698852352 [(13,94090193224597504)] ⟨32,0⟩ 4,
      .drop 3 2569994240 ⟨32,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 3 4494786560 ⟨32,0⟩ 4,
      .drop 3 4934533120 ⟨32,0⟩ 4,
      .drop 3 14905966592 ⟨32,0⟩ 4,
      .drop 3 20676018176 ⟨32,0⟩ 4,
      .sub 0 5758976 ⟨64,0⟩ 4])
    (.leaf [.sub 0 23035904 ⟨64,0⟩ 4,
      .sub 0 944472064 ⟨64,0⟩ 4,
      .sub 0 3777888256 ⟨64,0⟩ 4,
      .sub 1 1310621696 ⟨90,16⟩ 4,
      .sub 1 15727460352 ⟨90,16⟩ 4]))
    (.branch
    (.leaf [.sub 1 57667354624 ⟨90,16⟩ 4,
      .sub 0 1082687488 ⟨64,16⟩ 4,
      .sub 0 4330749952 ⟨64,16⟩ 4,
      .drop 0 19689472 ⟨164,6⟩ 4,
      .drop 0 2441494528 ⟨164,6⟩ 4])
    (.leaf [.pair 5828083712 78757888 9765978112 [(12,24811219688882176)] ⟨164,6⟩ 4,
      .drop 0 13546356736 ⟨164,6⟩ 4,
      .sub 1 36697407488 ⟨181,16⟩ 4,
      .drop 1 9174351872 ⟨181,16⟩ 4,
      .drop 7 93356032 ⟨25,2⟩ 4,
      .drop 0 14806482944 ⟨2804,6⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check14 : cleared slice14 plan14 = true := by decide +kernel

def plan15 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 6971392 ⟨90,0⟩ 4,
      .sub 1 83656704 ⟨90,0⟩ 4,
      .sub 1 306741248 ⟨90,0⟩ 4,
      .sub 1 1143308288 ⟨90,0⟩ 4,
      .sub 1 13719699456 ⟨90,0⟩ 4,
      .sub 1 50305564672 ⟨90,0⟩ 4,
      .drop 3 6971392 ⟨90,0⟩ 4,
      .drop 3 83656704 ⟨90,0⟩ 4])
    (.leaf [.drop 0 306741248 ⟨90,0⟩ 4,
      .drop 0 12576391168 ⟨90,0⟩ 4,
      .sub 1 1347584 ⟨33,0⟩ 4,
      .sub 1 123977728 ⟨33,0⟩ 4,
      .sub 1 156319744 ⟨33,0⟩ 4,
      .sub 1 5390336 ⟨33,0⟩ 12,
      .sub 1 495910912 ⟨33,0⟩ 8,
      .sub 1 625278976 ⟨33,0⟩ 8]))
    (.branch
    (.leaf [.sub 1 21561344 ⟨33,0⟩ 4,
      .sub 0 14245888 ⟨186,12⟩ (-4),
      .sub 0 626819072 ⟨186,12⟩ (-4),
      .sub 0 740786176 ⟨186,12⟩ (-4),
      .sub 0 5758976 ⟨4,12⟩ 4,
      .sub 0 23035904 ⟨4,12⟩ 4,
      .sub 0 944472064 ⟨4,12⟩ 4,
      .sub 0 3777888256 ⟨4,12⟩ 4])
    (.branch
    (.leaf [.sub 1 17711104 ⟨6,16⟩ 4,
      .sub 1 212533248 ⟨6,16⟩ 4,
      .sub 1 779288576 ⟨6,16⟩ 4,
      .drop 0 194822144 ⟨50,0⟩ 2])
    (.leaf [.sub 1 398884864 ⟨33,12⟩ 4,
      .sub 1 1595539456 ⟨33,12⟩ 4,
      .sub 1 495910912 ⟨237,0⟩ 4,
      .pair 2147188736 29016064 3597991936 [(12,3367727880208384)] ⟨13,10⟩ 4,
      .drop 0 980345028608 ⟨50,90⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check15 : cleared slice15 plan15 = true := by decide +kernel

end ForkFlux

namespace ForkFlux

def bill : List Term → List Term
  | [] => []
  | x::xs => ⟨x.m,x.w,-x.c⟩ :: bill xs

lemma bill_value (f g : ℕ → ℝ) (l : List Term) :
    rowVal f g (bill l) = -rowVal f g l := by
  induction l with
  | nil => simp [bill,rowVal]
  | cons t l ih => simp [bill,rowVal,ih,price,add_comm]

def owns (e : Expr) (l : List Term) : Bool :=
  pass (meld (tabulate e factor) (bill l))

def collect : (n : ℕ) → (Fin n → List Term) → List Term
  | 0, _ => []
  | n+1, s => meld (s 0) (collect n (fun i => s i.succ))

lemma collect_le {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (g : ℕ → ℝ) (n : ℕ)
    (a : Fin n → Expr) (b : Fin n → List Term) (h : ∀ j, owns (a j) (b j) = true) :
    rowVal f g (collect n b) ≤ rowVal f g (tabulate (columns n a) factor) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [collect,columns,tabulate,rowVal_meld,rowVal_meld]
    apply add_le_add _ (ih _ _ (fun j => h j.succ))
    have z := pass_sound hf g (meld (tabulate (a 0) factor) (bill (b 0))) (h 0)
    rw [rowVal_meld,bill_value] at z
    exact le_of_sub_nonneg (by rw [sub_eq_add_neg]; exact z)

def pivot (j : Fin 12) : Expr :=
  expand (.scale (weight j.val) (unfoldDet 11
    (fun r s => pathTable r.succ (j.succAbove s)))) (pathTable 0 j)

def balance (b : Fin 12 → List Term) (a : Batch) (t : ProofTree) : Bool :=
  pass (meld (collect 12 b) (meld (totals t) (charges a)))

end ForkFlux

namespace ForkFlux
open Finset

def subpivot (j : Fin 12) (i : Fin 11) : Expr :=
  expand (.scale (weight j.val)
    (expand (.scale (weight i.val) (unfoldDet 10
      (fun r s => pathTable r.succ.succ (j.succAbove (i.succAbove s)))))
      (pathTable (Fin.succ (0:Fin 11)) (j.succAbove i)))) (pathTable 0 j)

lemma subpivot_sum (j : Fin 12) (f g : ℕ → ℝ) :
    value f g (pivot j) = ∑ i, value f g (subpivot j i) := by
  rw [pivot,value_expand,value,unfoldDet,value_columns]
  simp only [subpivot,value_expand,value,Finset.mul_sum]

lemma tabulated_sum {n : ℕ} (f g : ℕ → ℝ) (e : Expr) (a : Fin n → Expr)
    (he : ∀ h, value f h e = ∑ j, value f h (a j)) :
    rowVal f g (tabulate e factor) = ∑ j, rowVal f g (tabulate (a j) factor) := by
  simp only [tabulate_sound,he,Finset.mul_sum,Complex.re_sum,Finset.sum_sub_distrib]

def groups (b : Fin 12 → Fin 11 → List Term) : Fin 12 → List Term :=
  fun i => collect 11 (b i)

lemma collect_twice {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (g : ℕ → ℝ)
    (b : Fin 12 → Fin 11 → List Term)
    (h : ∀ i j, owns (subpivot i j) (b i j) = true) :
    rowVal f g (collect 12 (groups b)) ≤ rowVal f g original := by
  have hm (n : ℕ) (a : Fin n → List Term) :
      rowVal f g (collect n a) = ∑ j, rowVal f g (a j) := by
    induction n with
    | zero => simp [collect,rowVal]
    | succ n ih => rw [collect,rowVal_meld,ih,Fin.sum_univ_succ]
  have top (w : ℕ → ℝ) : value f w target = ∑ j, value f w (pivot j) := by
    exact value_columns f w 12 pivot
  rw [hm,original,tabulated_sum f g _ _ top]
  apply sum_le_sum
  intro i _
  have eq := collect_le hf g 11 (subpivot i) (b i) (h i)
  rw [tabulated_sum f g _ (subpivot i) (fun h => value_columns f h _ _)] at eq
  rw [tabulated_sum f g _ _ (subpivot_sum i f)]
  exact eq

lemma using_second {b : Fin 12 → Fin 11 → List Term} {a : Batch} {t : ProofTree}
    (ha : good a) (hp : ∀ i j, owns (subpivot i j) (b i j) = true) (h : balance (groups b) a t = true)
    {f : ℕ → ℝ} (hv : Valid f) (hl : law f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  have z := pass_sound hv.pos g (meld (collect 12 (groups b)) (meld (totals t) (charges a))) h
  rw [rowVal_meld,rowVal_meld] at z
  have eq : rowVal f g (collect 12 (groups b)) ≤ rowVal f g original :=
    collect_twice hv.pos g b hp
  have p : 0 ≤ rowVal f g original := by
    linarith only [z,totals_ok hv g t,ha hv hl g,eq]
  rw [original,tabulate_sound] at p
  have e0 : ∀ k : ℕ → ℝ, eval f k factor = 2 := by
    intro k
    simp [eval,factor,ang_nil,wave_zero,mag_one]
  rw [e0,e0] at p
  norm_num [Complex.mul_re] at p
  linarith only [p]

end ForkFlux

namespace ForkFlux

def part0b0a0 : List Term :=
  [⟨14852096,⟨12,0⟩,-4⟩,
   ⟨92655104,⟨12,0⟩,4⟩,
   ⟨263624704,⟨12,0⟩,-4⟩,
   ⟨339390464,⟨4,0⟩,-4⟩,
   ⟨369897472,⟨4,0⟩,-4⟩,
   ⟨536797184,⟨181,32⟩,-4⟩,
   ⟨669329408,⟨12,0⟩,-4⟩,
   ⟨669749248,⟨16,0⟩,-4⟩,
   ⟨703639552,⟨32,13⟩,4⟩,
   ⟨716914688,⟨16,4⟩,-4⟩,
   ⟨716914688,⟨84,0⟩,-4⟩,
   ⟨745213952,⟨16,0⟩,-4⟩,
   ⟨1363755008,⟨560,13⟩,4⟩,
   ⟨1644628096,⟨12,0⟩,4⟩,
   ⟨1700458496,⟨16,0⟩,-4⟩,
   ⟨2117294336,⟨4,0⟩,4⟩,
   ⟨2307612928,⟨4,0⟩,4⟩,
   ⟨4178244352,⟨16,0⟩,4⟩,
   ⟨4472486912,⟨16,4⟩,4⟩,
   ⟨4472486912,⟨84,0⟩,4⟩,
   ⟨4649032448,⟨16,0⟩,4⟩,
   ⟨7042352128,⟨4,0⟩,-4⟩,
   ⟨7675372544,⟨4,0⟩,-4⟩,
   ⟨8230218752,⟨4,0⟩,-4⟩,
   ⟨10199146496,⟨181,164⟩,4⟩,
   ⟨13227547648,⟨16,0⟩,-4⟩,
   ⟨13369151488,⟨164,13⟩,-4⟩,
   ⟨13621379072,⟨16,0⟩,4⟩,
   ⟨13897296896,⟨16,0⟩,-4⟩,
   ⟨14875979776,⟨16,4⟩,-4⟩,
   ⟨14875979776,⟨84,0⟩,-4⟩,
   ⟨15463189504,⟨16,0⟩,-4⟩]

def part0b0a32 : List Term :=
  [⟨20882046976,⟨4,0⟩,-4⟩,
   ⟨23462598656,⟨12,0⟩,-4⟩,
   ⟨25114894336,⟨12,4⟩,-4⟩,
   ⟨25114894336,⟨64,0⟩,-4⟩,
   ⟨25229467648,⟨560,181⟩,4⟩,
   ⟨25911345152,⟨2804,13⟩,-4⟩,
   ⟨26106271744,⟨12,0⟩,-4⟩,
   ⟨33584055296,⟨16,0⟩,-4⟩,
   ⟨33694990336,⟨4,0⟩,4⟩,
   ⟨35284513792,⟨16,0⟩,-4⟩,
   ⟨43933857472,⟨4,0⟩,4⟩,
   ⟨47882968256,⟨4,0⟩,4⟩,
   ⟨49290002432,⟨16,0⟩,4⟩,
   ⟨49561444352,⟨16,12⟩,-4⟩,
   ⟨51344387648,⟨4,0⟩,4⟩,
   ⟨53051686912,⟨64,16⟩,-4⟩,
   ⟨53051686912,⟨84,12⟩,-4⟩,
   ⟨55145832448,⟨16,12⟩,-4⟩,
   ⟨59570317312,⟨12,0⟩,-4⟩,
   ⟨61372531712,⟨4,0⟩,-4⟩,
   ⟨66889163776,⟨4,0⟩,-4⟩,
   ⟨82520325952,⟨16,0⟩,4⟩,
   ⟨84977251328,⟨16,0⟩,-4⟩,
   ⟨86698570304,⟨16,0⟩,4⟩,
   ⟨92804103424,⟨16,4⟩,4⟩,
   ⟨92804103424,⟨84,0⟩,4⟩,
   ⟨96467423296,⟨16,0⟩,4⟩,
   ⟨100917870592,⟨560,181⟩,4⟩,
   ⟨121111849984,⟨16,0⟩,-4⟩,
   ⟨125833928704,⟨16,12⟩,-4⟩,
   ⟨129640853504,⟨16,4⟩,-4⟩,
   ⟨129640853504,⟨84,0⟩,-4⟩]

def part0b0a64 : List Term :=
  [⟨130273076224,⟨4,0⟩,4⟩,
   ⟨134758255616,⟨16,0⟩,-4⟩,
   ⟨146371900544,⟨12,0⟩,4⟩,
   ⟨156679780864,⟨12,4⟩,4⟩,
   ⟨156679780864,⟨64,0⟩,4⟩,
   ⟨162864509056,⟨12,0⟩,4⟩,
   ⟨170777039104,⟨4,0⟩,-4⟩,
   ⟨210206884864,⟨4,0⟩,-4⟩,
   ⟨274471613696,⟨16,0⟩,-4⟩,
   ⟨282643615744,⟨16,0⟩,4⟩,
   ⟨309190082048,⟨16,12⟩,4⟩,
   ⟨330964031488,⟨64,16⟩,4⟩,
   ⟨330964031488,⟨84,12⟩,4⟩,
   ⟨344028401152,⟨16,12⟩,4⟩,
   ⟨463386323456,⟨12,0⟩,-4⟩,
   ⟨464625545216,⟨4,0⟩,-4⟩,
   ⟨477182992384,⟨12,0⟩,4⟩,
   ⟨479359885312,⟨2804,181⟩,-4⟩,
   ⟨683108156416,⟨4,0⟩,-4⟩,
   ⟨696869147392,⟨16,0⟩,-4⟩,
   ⟨699171049472,⟨4,0⟩,4⟩,
   ⟨973477548032,⟨16,0⟩,4⟩,
   ⟨978838525952,⟨16,12⟩,-4⟩,
   ⟨1007982051328,⟨16,12⟩,4⟩,
   ⟨1065396043696,⟨4,0⟩,4⟩,
   ⟨1176513766912,⟨12,0⟩,-4⟩,
   ⟨1488283894016,⟨4,0⟩,-4⟩,
   ⟨1712296763504,⟨16,0⟩,4⟩,
   ⟨1763277965056,⟨16,0⟩,-4⟩,
   ⟨1858502180864,⟨4,0⟩,-4⟩,
   ⟨1917439541248,⟨2804,181⟩,-4⟩,
   ⟨2391959037184,⟨16,0⟩,-4⟩]

def part0b0a96 : List Term :=
  [⟨2463176216576,⟨16,0⟩,4⟩,
   ⟨2485220091904,⟨16,12⟩,-4⟩,
   ⟨2796684197888,⟨4,0⟩,4⟩,
   ⟨2890845035744,⟨12,0⟩,4⟩,
   ⟨2898575945984,⟨4,0⟩,4⟩,
   ⟨2976915836416,⟨12,0⟩,-4⟩,
   ⟨4261584174784,⟨4,0⟩,4⟩,
   ⟨4361792860928,⟨4,0⟩,-4⟩,
   ⟨5953135576064,⟨4,0⟩,-4⟩,
   ⟨6093120114688,⟨4,0⟩,4⟩,
   ⟨6106504120448,⟨16,12⟩,4⟩,
   ⟨6288316598272,⟨16,12⟩,-4⟩,
   ⟨11594303783936,⟨4,0⟩,4⟩,
   ⟨17447171443712,⟨4,0⟩,-4⟩,
   ⟨24372480458752,⟨4,0⟩,4⟩]

def part0b0 : List Term :=
  part0b0a0 ++ part0b0a32 ++ part0b0a64 ++ part0b0a96

def part0b4a0 : List Term :=
  [⟨28672,⟨1,0⟩,2⟩,
   ⟨508928,⟨1,0⟩,2⟩,
   ⟨594944,⟨1,0⟩,2⟩,
   ⟨695296,⟨1,0⟩,2⟩,
   ⟨2121728,⟨12,1⟩,2⟩,
   ⟨2121728,⟨25,0⟩,2⟩,
   ⟨5531648,⟨12,0⟩,4⟩,
   ⟨10560256,⟨1,0⟩,2⟩,
   ⟨12341504,⟨1,0⟩,2⟩,
   ⟨14427392,⟨1,0⟩,2⟩,
   ⟨37660672,⟨12,1⟩,2⟩,
   ⟨37660672,⟨25,0⟩,2⟩,
   ⟨39251968,⟨1,0⟩,2⟩,
   ⟨45294592,⟨1,0⟩,2⟩,
   ⟨48484352,⟨4,1⟩,2⟩,
   ⟨48484352,⟨9,0⟩,2⟩,
   ⟨49366016,⟨1,0⟩,2⟩,
   ⟨50398208,⟨1,0⟩,2⟩,
   ⟨52842496,⟨4,1⟩,2⟩,
   ⟨52842496,⟨9,0⟩,2⟩,
   ⟨54928384,⟨1,0⟩,2⟩,
   ⟨57709568,⟨1,0⟩,2⟩,
   ⟨76685312,⟨90,32⟩,2⟩,
   ⟨95678464,⟨16,1⟩,2⟩,
   ⟨95678464,⟨33,0⟩,2⟩,
   ⟨98186752,⟨12,0⟩,4⟩,
   ⟨100519936,⟨32,6⟩,-2⟩,
   ⟨102416384,⟨16,9⟩,2⟩,
   ⟨102416384,⟨33,4⟩,2⟩,
   ⟨102416384,⟨84,1⟩,2⟩,
   ⟨102416384,⟨169,0⟩,2⟩,
   ⟨106459136,⟨16,1⟩,2⟩]

def part0b4a32 : List Term :=
  [⟨106459136,⟨33,0⟩,2⟩,
   ⟨126405632,⟨4,0⟩,4⟩,
   ⟨137767936,⟨4,0⟩,4⟩,
   ⟨157007872,⟨1,0⟩,2⟩,
   ⟨194822144,⟨560,6⟩,-2⟩,
   ⟨249447424,⟨16,0⟩,4⟩,
   ⟨256086208,⟨1,0⟩,2⟩,
   ⟨267014144,⟨16,4⟩,4⟩,
   ⟨267014144,⟨84,0⟩,4⟩,
   ⟨277554176,⟨16,0⟩,4⟩,
   ⟨696722432,⟨1,0⟩,2⟩,
   ⟨894568192,⟨1,0⟩,2⟩,
   ⟨921202688,⟨1,0⟩,-2⟩,
   ⟨939862784,⟨1,0⟩,2⟩,
   ⟨974978816,⟨1,0⟩,2⟩,
   ⟨1004007424,⟨1,0⟩,-2⟩,
   ⟨1006050304,⟨4,1⟩,2⟩,
   ⟨1006050304,⟨9,0⟩,2⟩,
   ⟨1024344832,⟨1,0⟩,4⟩,
   ⟨1045762816,⟨1,0⟩,2⟩,
   ⟨1096481792,⟨4,1⟩,2⟩,
   ⟨1096481792,⟨9,0⟩,2⟩,
   ⟨1098393856,⟨1,0⟩,2⟩,
   ⟨1139763968,⟨1,0⟩,2⟩,
   ⟨1175745536,⟨4,1⟩,2⟩,
   ⟨1175745536,⟨9,0⟩,2⟩,
   ⟨1222156544,⟨1,0⟩,2⟩,
   ⟨1457020928,⟨164,90⟩,-2⟩,
   ⟨1889649664,⟨16,1⟩,2⟩,
   ⟨1889649664,⟨33,0⟩,2⟩,
   ⟨1909878784,⟨164,6⟩,2⟩,
   ⟨1945911296,⟨16,1⟩,-2⟩]

def part0b4a64 : List Term :=
  [⟨1945911296,⟨33,0⟩,-2⟩,
   ⟨1985328128,⟨16,1⟩,2⟩,
   ⟨1985328128,⟨33,0⟩,2⟩,
   ⟨2125139968,⟨16,9⟩,2⟩,
   ⟨2125139968,⟨33,4⟩,2⟩,
   ⟨2125139968,⟨84,1⟩,2⟩,
   ⟨2125139968,⟨169,0⟩,2⟩,
   ⟨2209027072,⟨16,1⟩,2⟩,
   ⟨2209027072,⟨33,0⟩,2⟩,
   ⟨2622916864,⟨4,0⟩,4⟩,
   ⟨2786889728,⟨1,0⟩,4⟩,
   ⟨2858684672,⟨4,0⟩,4⟩,
   ⟨2983149568,⟨4,1⟩,2⟩,
   ⟨2983149568,⟨9,0⟩,2⟩,
   ⟨3065336576,⟨4,0⟩,4⟩,
   ⟨3100905472,⟨1,0⟩,2⟩,
   ⟨3351799808,⟨12,1⟩,2⟩,
   ⟨3351799808,⟨25,0⟩,2⟩,
   ⟨3587842048,⟨12,9⟩,2⟩,
   ⟨3587842048,⟨25,4⟩,2⟩,
   ⟨3587842048,⟨64,1⟩,2⟩,
   ⟨3587842048,⟨129,0⟩,2⟩,
   ⟨3604209664,⟨560,90⟩,-2⟩,
   ⟨3664031744,⟨4,0⟩,-4⟩,
   ⟨3701620736,⟨2804,6⟩,2⟩,
   ⟨3729467392,⟨12,1⟩,2⟩,
   ⟨3729467392,⟨25,0⟩,2⟩,
   ⟨3993382912,⟨4,0⟩,-4⟩,
   ⟨4496887808,⟨1,0⟩,-2⟩,
   ⟨4813570048,⟨4,1⟩,-2⟩,
   ⟨4813570048,⟨9,0⟩,-2⟩,
   ⟨4926586624,⟨16,0⟩,4⟩]

def part0b4a96 : List Term :=
  [⟨5003579392,⟨1,0⟩,-2⟩,
   ⟨5073268736,⟨16,0⟩,-4⟩,
   ⟨5176034048,⟨16,0⟩,4⟩,
   ⟨5540543488,⟨16,4⟩,4⟩,
   ⟨5540543488,⟨84,0⟩,4⟩,
   ⟨5759249152,⟨16,0⟩,4⟩,
   ⟨7080206336,⟨25,16⟩,2⟩,
   ⟨7080206336,⟨33,12⟩,2⟩,
   ⟨7230558208,⟨16,0⟩,-4⟩,
   ⟨7578812416,⟨64,33⟩,2⟩,
   ⟨7578812416,⟨84,25⟩,2⟩,
   ⟨7578812416,⟨129,16⟩,2⟩,
   ⟨7578812416,⟨169,12⟩,2⟩,
   ⟨7739752448,⟨16,4⟩,-4⟩,
   ⟨7739752448,⟨84,0⟩,-4⟩,
   ⟨7777497088,⟨4,0⟩,4⟩,
   ⟨7877976064,⟨25,16⟩,2⟩,
   ⟨7877976064,⟨33,12⟩,2⟩,
   ⟨8045268992,⟨16,0⟩,-4⟩,
   ⟨8738620928,⟨12,0⟩,4⟩,
   ⟨9354016768,⟨12,4⟩,4⟩,
   ⟨9354016768,⟨64,0⟩,4⟩,
   ⟨9723254272,⟨12,0⟩,4⟩,
   ⟨12549664768,⟨4,0⟩,-4⟩,
   ⟨14416838656,⟨560,90⟩,-2⟩,
   ⟨18459109376,⟨16,12⟩,4⟩,
   ⟨18562289984,⟨1,0⟩,2⟩,
   ⟨19114955776,⟨1,0⟩,-2⟩,
   ⟨19759046656,⟨64,16⟩,4⟩,
   ⟨19759046656,⟨84,12⟩,4⟩,
   ⟨20230810432,⟨1,0⟩,2⟩,
   ⟨20539009024,⟨16,12⟩,4⟩]

def part0b4a128 : List Term :=
  [⟨20833154048,⟨1,0⟩,-2⟩,
   ⟨21693278656,⟨1,0⟩,2⟩,
   ⟨22339165184,⟨1,0⟩,-2⟩,
   ⟨22791672512,⟨1,0⟩,2⟩,
   ⟨24396719872,⟨4,1⟩,2⟩,
   ⟨24396719872,⟨9,0⟩,2⟩,
   ⟨25359748288,⟨1,0⟩,2⟩,
   ⟨39210230528,⟨16,1⟩,2⟩,
   ⟨39210230528,⟨33,0⟩,2⟩,
   ⟨40377659392,⟨16,1⟩,-2⟩,
   ⟨40377659392,⟨33,0⟩,-2⟩,
   ⟨55041072128,⟨1,0⟩,2⟩,
   ⟨56679841792,⟨1,0⟩,-2⟩,
   ⟨62008296448,⟨1,0⟩,2⟩,
   ⟨63605733952,⟨4,0⟩,4⟩,
   ⟨66198046208,⟨12,1⟩,2⟩,
   ⟨66198046208,⟨25,0⟩,2⟩,
   ⟨66375077888,⟨4,1⟩,2⟩,
   ⟨66375077888,⟨9,0⟩,2⟩,
   ⟨68168998912,⟨12,1⟩,-2⟩,
   ⟨68168998912,⟨25,0⟩,-2⟩,
   ⟨68479983616,⟨2804,90⟩,2⟩,
   ⟨68995146752,⟨1,0⟩,2⟩,
   ⟨88813534208,⟨1,0⟩,-2⟩,
   ⟨88852769792,⟨4,0⟩,-4⟩,
   ⟨91166690048,⟨1,0⟩,2⟩,
   ⟨91457830912,⟨1,0⟩,2⟩,
   ⟨93310422016,⟨1,0⟩,-2⟩,
   ⟨97586879488,⟨4,1⟩,2⟩,
   ⟨97586879488,⟨9,0⟩,2⟩,
   ⟨99881578496,⟨4,1⟩,-2⟩,
   ⟨99881578496,⟨9,0⟩,-2⟩]

def part0b4a160 : List Term :=
  [⟨101438993152,⟨1,0⟩,2⟩,
   ⟨102226672448,⟨16,0⟩,4⟩,
   ⟨103824272384,⟨1,0⟩,-2⟩,
   ⟨105270326272,⟨16,0⟩,-4⟩,
   ⟨139834075136,⟨25,16⟩,2⟩,
   ⟨139834075136,⟨33,12⟩,2⟩,
   ⟨142803524608,⟨16,0⟩,-4⟩,
   ⟨143997435904,⟨25,16⟩,-2⟩,
   ⟨143997435904,⟨33,12⟩,-2⟩,
   ⟨147055296512,⟨16,0⟩,4⟩,
   ⟨172587763328,⟨12,0⟩,4⟩,
   ⟨173049310208,⟨4,0⟩,4⟩,
   ⟨177726318592,⟨12,0⟩,-4⟩,
   ⟨248033185792,⟨1,0⟩,2⟩,
   ⟨254422935808,⟨4,0⟩,4⟩,
   ⟨260405543936,⟨4,0⟩,-4⟩,
   ⟨265500311552,⟨4,1⟩,2⟩,
   ⟨265500311552,⟨9,0⟩,2⟩,
   ⟨273919934464,⟨2804,90⟩,2⟩,
   ⟨275980587008,⟨1,0⟩,2⟩,
   ⟨355411079168,⟨4,0⟩,-4⟩,
   ⟨363768365056,⟨4,0⟩,4⟩,
   ⟨364567410176,⟨16,12⟩,4⟩,
   ⟨373241688064,⟨1,0⟩,-2⟩,
   ⟨375421886464,⟨16,12⟩,-4⟩,
   ⟨399526313984,⟨4,1⟩,-2⟩,
   ⟨399526313984,⟨9,0⟩,-2⟩,
   ⟨415297089536,⟨1,0⟩,-2⟩,
   ⟨450135532112,⟨1,0⟩,2⟩,
   ⟨463537677568,⟨1,0⟩,-2⟩,
   ⟨692197240832,⟨4,0⟩,4⟩,
   ⟨1041622175744,⟨4,0⟩,-4⟩]

def part0b4a192 : List Term :=
  [⟨1224663854848,⟨1,0⟩,2⟩,
   ⟨1261126479872,⟨1,0⟩,-2⟩,
   ⟨1455073460224,⟨4,0⟩,4⟩,
   ⟨1800542128448,⟨1,0⟩,2⟩,
   ⟨1842880834816,⟨1,0⟩,-2⟩,
   ⟨1854150710272,⟨1,0⟩,-2⟩,
   ⟨1897749991424,⟨1,0⟩,2⟩,
   ⟨4898655419392,⟨1,0⟩,2⟩,
   ⟨5044505919488,⟨1,0⟩,-2⟩,
   ⟨7371523339264,⟨1,0⟩,-2⟩,
   ⟨7590999965696,⟨1,0⟩,2⟩]

def part0b4 : List Term :=
  part0b4a0 ++ part0b4a32 ++ part0b4a64 ++ part0b4a96 ++ part0b4a128 ++ part0b4a160 ++ part0b4a192

def part0b6a0 : List Term :=
  [⟨28672,⟨1,0⟩,2⟩,
   ⟨508928,⟨1,0⟩,2⟩,
   ⟨594944,⟨1,0⟩,2⟩,
   ⟨695296,⟨1,0⟩,2⟩,
   ⟨2121728,⟨12,1⟩,2⟩,
   ⟨2121728,⟨25,0⟩,2⟩,
   ⟨5076992,⟨12,0⟩,4⟩,
   ⟨10560256,⟨1,0⟩,2⟩,
   ⟨12341504,⟨1,0⟩,2⟩,
   ⟨14427392,⟨1,0⟩,2⟩,
   ⟨36675584,⟨12,0⟩,-4⟩,
   ⟨37660672,⟨12,1⟩,2⟩,
   ⟨37660672,⟨25,0⟩,2⟩,
   ⟨39251968,⟨1,0⟩,2⟩,
   ⟨45294592,⟨1,0⟩,2⟩,
   ⟨48484352,⟨4,1⟩,2⟩,
   ⟨48484352,⟨9,0⟩,2⟩,
   ⟨49366016,⟨1,0⟩,2⟩,
   ⟨50398208,⟨1,0⟩,2⟩,
   ⟨52842496,⟨4,1⟩,2⟩,
   ⟨52842496,⟨9,0⟩,2⟩,
   ⟨54928384,⟨1,0⟩,2⟩,
   ⟨57709568,⟨1,0⟩,2⟩,
   ⟨76685312,⟨90,32⟩,2⟩,
   ⟨90116608,⟨12,0⟩,4⟩,
   ⟨93175808,⟨16,0⟩,-4⟩,
   ⟨95678464,⟨16,1⟩,2⟩,
   ⟨95678464,⟨33,0⟩,2⟩,
   ⟨100519936,⟨32,6⟩,-2⟩,
   ⟨102416384,⟨16,9⟩,2⟩,
   ⟨102416384,⟨33,4⟩,2⟩,
   ⟨102416384,⟨84,1⟩,2⟩]

def part0b6a32 : List Term :=
  [⟨102416384,⟨169,0⟩,2⟩,
   ⟨106459136,⟨16,1⟩,2⟩,
   ⟨106459136,⟨33,0⟩,2⟩,
   ⟨116016128,⟨4,0⟩,4⟩,
   ⟨126444544,⟨4,0⟩,4⟩,
   ⟨157007872,⟨1,0⟩,2⟩,
   ⟨194822144,⟨560,6⟩,-2⟩,
   ⟨228944896,⟨16,0⟩,4⟩,
   ⟨245067776,⟨16,4⟩,4⟩,
   ⟨245067776,⟨84,0⟩,4⟩,
   ⟨254741504,⟨16,0⟩,4⟩,
   ⟨256086208,⟨1,0⟩,2⟩,
   ⟨696722432,⟨1,0⟩,2⟩,
   ⟨894568192,⟨1,0⟩,2⟩,
   ⟨921202688,⟨1,0⟩,-2⟩,
   ⟨939862784,⟨1,0⟩,2⟩,
   ⟨974978816,⟨1,0⟩,2⟩,
   ⟨1004007424,⟨1,0⟩,-2⟩,
   ⟨1006050304,⟨4,1⟩,2⟩,
   ⟨1006050304,⟨9,0⟩,2⟩,
   ⟨1024344832,⟨1,0⟩,4⟩,
   ⟨1045762816,⟨1,0⟩,2⟩,
   ⟨1096481792,⟨4,1⟩,2⟩,
   ⟨1096481792,⟨9,0⟩,2⟩,
   ⟨1098393856,⟨1,0⟩,2⟩,
   ⟨1139763968,⟨1,0⟩,2⟩,
   ⟨1175745536,⟨4,1⟩,2⟩,
   ⟨1175745536,⟨9,0⟩,2⟩,
   ⟨1222156544,⟨1,0⟩,2⟩,
   ⟨1457020928,⟨164,90⟩,-2⟩,
   ⟨1840222208,⟨16,0⟩,-4⟩,
   ⟨1889649664,⟨16,1⟩,2⟩]

def part0b6a64 : List Term :=
  [⟨1889649664,⟨33,0⟩,2⟩,
   ⟨1909878784,⟨164,6⟩,2⟩,
   ⟨1933398016,⟨16,0⟩,-4⟩,
   ⟨1945911296,⟨16,1⟩,-2⟩,
   ⟨1945911296,⟨33,0⟩,-2⟩,
   ⟨1985328128,⟨16,1⟩,2⟩,
   ⟨1985328128,⟨33,0⟩,2⟩,
   ⟨2125139968,⟨16,9⟩,2⟩,
   ⟨2125139968,⟨33,4⟩,2⟩,
   ⟨2125139968,⟨84,1⟩,2⟩,
   ⟨2125139968,⟨169,0⟩,2⟩,
   ⟨2209027072,⟨16,1⟩,2⟩,
   ⟨2209027072,⟨33,0⟩,2⟩,
   ⟨2407334656,⟨4,0⟩,4⟩,
   ⟨2623724288,⟨4,0⟩,4⟩,
   ⟨2786889728,⟨1,0⟩,4⟩,
   ⟨2813391104,⟨4,0⟩,4⟩,
   ⟨2983149568,⟨4,1⟩,2⟩,
   ⟨2983149568,⟨9,0⟩,2⟩,
   ⟨3100905472,⟨1,0⟩,2⟩,
   ⟨3264126976,⟨12,0⟩,-4⟩,
   ⟨3351799808,⟨12,1⟩,2⟩,
   ⟨3351799808,⟨25,0⟩,2⟩,
   ⟨3587842048,⟨12,9⟩,2⟩,
   ⟨3587842048,⟨25,4⟩,2⟩,
   ⟨3587842048,⟨64,1⟩,2⟩,
   ⟨3587842048,⟨129,0⟩,2⟩,
   ⟨3604209664,⟨560,90⟩,-2⟩,
   ⟨3701620736,⟨2804,6⟩,2⟩,
   ⟨3729467392,⟨12,1⟩,2⟩,
   ⟨3729467392,⟨25,0⟩,2⟩,
   ⟨4496887808,⟨1,0⟩,-2⟩]

def part0b6a96 : List Term :=
  [⟨4521661696,⟨16,0⟩,4⟩,
   ⟨4656287744,⟨16,0⟩,-4⟩,
   ⟨4750606592,⟨16,0⟩,4⟩,
   ⟨4813570048,⟨4,1⟩,-2⟩,
   ⟨4813570048,⟨9,0⟩,-2⟩,
   ⟨5003579392,⟨1,0⟩,-2⟩,
   ⟨5085156352,⟨16,4⟩,4⟩,
   ⟨5085156352,⟨84,0⟩,4⟩,
   ⟨5285886208,⟨16,0⟩,4⟩,
   ⟨6895009792,⟨16,12⟩,-4⟩,
   ⟨7080206336,⟨25,16⟩,2⟩,
   ⟨7080206336,⟨33,12⟩,2⟩,
   ⟨7138250752,⟨4,0⟩,4⟩,
   ⟨7578812416,⟨64,33⟩,2⟩,
   ⟨7578812416,⟨84,25⟩,2⟩,
   ⟨7578812416,⟨129,16⟩,2⟩,
   ⟨7578812416,⟨169,12⟩,2⟩,
   ⟨7877976064,⟨25,16⟩,2⟩,
   ⟨7877976064,⟨33,12⟩,2⟩,
   ⟨8020378112,⟨12,0⟩,4⟩,
   ⟨8585193472,⟨12,4⟩,4⟩,
   ⟨8585193472,⟨64,0⟩,4⟩,
   ⟨8924082688,⟨12,0⟩,4⟩,
   ⟨11518185472,⟨4,0⟩,-4⟩,
   ⟨14416838656,⟨560,90⟩,-2⟩,
   ⟨16941922304,⟨16,12⟩,4⟩,
   ⟨18135015424,⟨64,16⟩,4⟩,
   ⟨18135015424,⟨84,12⟩,4⟩,
   ⟨18562289984,⟨1,0⟩,2⟩,
   ⟨18850871296,⟨16,12⟩,4⟩,
   ⟨19114955776,⟨1,0⟩,-2⟩,
   ⟨20230810432,⟨1,0⟩,2⟩]

def part0b6a128 : List Term :=
  [⟨20833154048,⟨1,0⟩,-2⟩,
   ⟨21693278656,⟨1,0⟩,2⟩,
   ⟨22339165184,⟨1,0⟩,-2⟩,
   ⟨22791672512,⟨1,0⟩,2⟩,
   ⟨24396719872,⟨4,1⟩,2⟩,
   ⟨24396719872,⟨9,0⟩,2⟩,
   ⟨25359748288,⟨1,0⟩,2⟩,
   ⟨38184610816,⟨16,0⟩,-4⟩,
   ⟨39210230528,⟨16,1⟩,2⟩,
   ⟨39210230528,⟨33,0⟩,2⟩,
   ⟨40377659392,⟨16,1⟩,-2⟩,
   ⟨40377659392,⟨33,0⟩,-2⟩,
   ⟨55041072128,⟨1,0⟩,2⟩,
   ⟨56679841792,⟨1,0⟩,-2⟩,
   ⟨58377865408,⟨4,0⟩,4⟩,
   ⟨62008296448,⟨1,0⟩,2⟩,
   ⟨64466507776,⟨12,0⟩,-4⟩,
   ⟨66198046208,⟨12,1⟩,2⟩,
   ⟨66198046208,⟨25,0⟩,2⟩,
   ⟨66375077888,⟨4,1⟩,2⟩,
   ⟨66375077888,⟨9,0⟩,2⟩,
   ⟨68168998912,⟨12,1⟩,-2⟩,
   ⟨68168998912,⟨25,0⟩,-2⟩,
   ⟨68479983616,⟨2804,90⟩,2⟩,
   ⟨68995146752,⟨1,0⟩,2⟩,
   ⟨88813534208,⟨1,0⟩,-2⟩,
   ⟨91166690048,⟨1,0⟩,2⟩,
   ⟨91457830912,⟨1,0⟩,2⟩,
   ⟨93310422016,⟨1,0⟩,-2⟩,
   ⟨93824480192,⟨16,0⟩,4⟩,
   ⟨96617970688,⟨16,0⟩,-4⟩,
   ⟨97586879488,⟨4,1⟩,2⟩]

def part0b6a160 : List Term :=
  [⟨97586879488,⟨9,0⟩,2⟩,
   ⟨99881578496,⟨4,1⟩,-2⟩,
   ⟨99881578496,⟨9,0⟩,-2⟩,
   ⟨101438993152,⟨1,0⟩,2⟩,
   ⟨103824272384,⟨1,0⟩,-2⟩,
   ⟨136176443392,⟨16,12⟩,-4⟩,
   ⟨139834075136,⟨25,16⟩,2⟩,
   ⟨139834075136,⟨33,12⟩,2⟩,
   ⟨143997435904,⟨25,16⟩,-2⟩,
   ⟨143997435904,⟨33,12⟩,-2⟩,
   ⟨158402467712,⟨12,0⟩,4⟩,
   ⟨158826079232,⟨4,0⟩,4⟩,
   ⟨163118675968,⟨12,0⟩,-4⟩,
   ⟨233511461632,⟨4,0⟩,4⟩,
   ⟨239002348544,⟨4,0⟩,-4⟩,
   ⟨248033185792,⟨1,0⟩,2⟩,
   ⟨265500311552,⟨4,1⟩,2⟩,
   ⟨265500311552,⟨9,0⟩,2⟩,
   ⟨273919934464,⟨2804,90⟩,2⟩,
   ⟨275980587008,⟨1,0⟩,2⟩,
   ⟨334602965504,⟨16,12⟩,4⟩,
   ⟨344565293056,⟨16,12⟩,-4⟩,
   ⟨373241688064,⟨1,0⟩,-2⟩,
   ⟨399526313984,⟨4,1⟩,-2⟩,
   ⟨399526313984,⟨9,0⟩,-2⟩,
   ⟨415297089536,⟨1,0⟩,-2⟩,
   ⟨450135532112,⟨1,0⟩,2⟩,
   ⟨463537677568,⟨1,0⟩,-2⟩,
   ⟨635304316928,⟨4,0⟩,4⟩,
   ⟨956009394176,⟨4,0⟩,-4⟩,
   ⟨1224663854848,⟨1,0⟩,2⟩,
   ⟨1261126479872,⟨1,0⟩,-2⟩]

def part0b6a192 : List Term :=
  [⟨1800542128448,⟨1,0⟩,2⟩,
   ⟨1842880834816,⟨1,0⟩,-2⟩,
   ⟨1854150710272,⟨1,0⟩,-2⟩,
   ⟨1897749991424,⟨1,0⟩,2⟩,
   ⟨4898655419392,⟨1,0⟩,2⟩,
   ⟨5044505919488,⟨1,0⟩,-2⟩,
   ⟨7371523339264,⟨1,0⟩,-2⟩,
   ⟨7590999965696,⟨1,0⟩,2⟩]

def part0b6 : List Term :=
  part0b6a0 ++ part0b6a32 ++ part0b6a64 ++ part0b6a96 ++ part0b6a128 ++ part0b6a160 ++ part0b6a192

def pieces0 : Fin 11 → List Term := ![part0b0, [], [], [], part0b4, [], part0b6, [], [], [], []]

def part1b0a0 : List Term :=
  [⟨59408384,⟨12,0⟩,-4⟩,
   ⟨370620416,⟨12,0⟩,4⟩,
   ⟨1054498816,⟨12,0⟩,-4⟩,
   ⟨1357561856,⟨4,0⟩,-4⟩,
   ⟨1479589888,⟨4,0⟩,-4⟩,
   ⟨2147188736,⟨181,32⟩,-4⟩,
   ⟨2677317632,⟨12,0⟩,-4⟩,
   ⟨2678996992,⟨16,0⟩,-4⟩,
   ⟨2814558208,⟨32,13⟩,4⟩,
   ⟨2867658752,⟨16,4⟩,-4⟩,
   ⟨2867658752,⟨84,0⟩,-4⟩,
   ⟨2980855808,⟨16,0⟩,-4⟩,
   ⟨5455020032,⟨560,13⟩,4⟩,
   ⟨6578512384,⟨12,0⟩,4⟩,
   ⟨6801833984,⟨16,0⟩,-4⟩,
   ⟨8469177344,⟨4,0⟩,4⟩,
   ⟨9230451712,⟨4,0⟩,4⟩,
   ⟨16712977408,⟨16,0⟩,4⟩,
   ⟨17889947648,⟨16,4⟩,4⟩,
   ⟨17889947648,⟨84,0⟩,4⟩,
   ⟨18596129792,⟨16,0⟩,4⟩,
   ⟨28169408512,⟨4,0⟩,-4⟩,
   ⟨30701490176,⟨4,0⟩,-4⟩,
   ⟨32920875008,⟨4,0⟩,-4⟩,
   ⟨40796585984,⟨181,164⟩,4⟩,
   ⟨52910190592,⟨16,0⟩,-4⟩,
   ⟨53476605952,⟨164,13⟩,-4⟩,
   ⟨54485516288,⟨16,0⟩,4⟩,
   ⟨55589187584,⟨16,0⟩,-4⟩,
   ⟨59503919104,⟨16,4⟩,-4⟩,
   ⟨59503919104,⟨84,0⟩,-4⟩,
   ⟨61852758016,⟨16,0⟩,-4⟩]

def part1b0a32 : List Term :=
  [⟨83528187904,⟨4,0⟩,-4⟩,
   ⟨93850394624,⟨12,0⟩,-4⟩,
   ⟨100459577344,⟨12,4⟩,-4⟩,
   ⟨100459577344,⟨64,0⟩,-4⟩,
   ⟨100917870592,⟨560,181⟩,4⟩,
   ⟨103645380608,⟨2804,13⟩,-4⟩,
   ⟨104425086976,⟨12,0⟩,-4⟩,
   ⟨134336221184,⟨16,0⟩,-4⟩,
   ⟨134779961344,⟨4,0⟩,4⟩,
   ⟨141138055168,⟨16,0⟩,-4⟩,
   ⟨175735429888,⟨4,0⟩,4⟩,
   ⟨191531873024,⟨4,0⟩,4⟩,
   ⟨197160009728,⟨16,0⟩,4⟩,
   ⟨198245777408,⟨16,12⟩,-4⟩,
   ⟨205377550592,⟨4,0⟩,4⟩,
   ⟨212206747648,⟨64,16⟩,-4⟩,
   ⟨212206747648,⟨84,12⟩,-4⟩,
   ⟨220583329792,⟨16,12⟩,-4⟩,
   ⟨238281269248,⟨12,0⟩,-4⟩,
   ⟨245490126848,⟨4,0⟩,-4⟩,
   ⟨267556655104,⟨4,0⟩,-4⟩,
   ⟨330081303808,⟨16,0⟩,4⟩,
   ⟨339909005312,⟨16,0⟩,-4⟩,
   ⟨346794281216,⟨16,0⟩,4⟩,
   ⟨371216413696,⟨16,4⟩,4⟩,
   ⟨371216413696,⟨84,0⟩,4⟩,
   ⟨385869693184,⟨16,0⟩,4⟩,
   ⟨403671482368,⟨560,181⟩,4⟩,
   ⟨484447399936,⟨16,0⟩,-4⟩,
   ⟨503335714816,⟨16,12⟩,-4⟩,
   ⟨518563414016,⟨16,4⟩,-4⟩,
   ⟨518563414016,⟨84,0⟩,-4⟩]

def part1b0a64 : List Term :=
  [⟨521092304896,⟨4,0⟩,4⟩,
   ⟨539033022464,⟨16,0⟩,-4⟩,
   ⟨585487602176,⟨12,0⟩,4⟩,
   ⟨626719123456,⟨12,4⟩,4⟩,
   ⟨626719123456,⟨64,0⟩,4⟩,
   ⟨651458036224,⟨12,0⟩,4⟩,
   ⟨683108156416,⟨4,0⟩,-4⟩,
   ⟨840827539456,⟨4,0⟩,-4⟩,
   ⟨1097886454784,⟨16,0⟩,-4⟩,
   ⟨1130574462976,⟨16,0⟩,4⟩,
   ⟨1236760328192,⟨16,12⟩,4⟩,
   ⟨1323856125952,⟨64,16⟩,4⟩,
   ⟨1323856125952,⟨84,12⟩,4⟩,
   ⟨1376113604608,⟨16,12⟩,4⟩,
   ⟨1853545293824,⟨12,0⟩,-4⟩,
   ⟨1858502180864,⟨4,0⟩,-4⟩,
   ⟨1908731969536,⟨12,0⟩,4⟩,
   ⟨1917439541248,⟨2804,181⟩,-4⟩,
   ⟨2732432625664,⟨4,0⟩,-4⟩,
   ⟨2787476589568,⟨16,0⟩,-4⟩,
   ⟨2796684197888,⟨4,0⟩,4⟩,
   ⟨3893910192128,⟨16,0⟩,4⟩,
   ⟨3915354103808,⟨16,12⟩,-4⟩,
   ⟨4031928205312,⟨16,12⟩,4⟩,
   ⟨4261584174784,⟨4,0⟩,4⟩,
   ⟨4706055067648,⟨12,0⟩,-4⟩,
   ⟨5953135576064,⟨4,0⟩,-4⟩,
   ⟨6849187054016,⟨16,0⟩,4⟩,
   ⟨7053111860224,⟨16,0⟩,-4⟩,
   ⟨7434008723456,⟨4,0⟩,-4⟩,
   ⟨7669758164992,⟨2804,181⟩,-4⟩,
   ⟨9567836148736,⟨16,0⟩,-4⟩]

def part1b0a96 : List Term :=
  [⟨9852704866304,⟨16,0⟩,4⟩,
   ⟨9940880367616,⟨16,12⟩,-4⟩,
   ⟨11186736791552,⟨4,0⟩,4⟩,
   ⟨11563380142976,⟨12,0⟩,4⟩,
   ⟨11594303783936,⟨4,0⟩,4⟩,
   ⟨11907663345664,⟨12,0⟩,-4⟩,
   ⟨17046336699136,⟨4,0⟩,4⟩,
   ⟨17447171443712,⟨4,0⟩,-4⟩,
   ⟨23812542304256,⟨4,0⟩,-4⟩,
   ⟨24372480458752,⟨4,0⟩,4⟩,
   ⟨24426016481792,⟨16,12⟩,4⟩,
   ⟨25153266393088,⟨16,12⟩,-4⟩,
   ⟨46377215135744,⟨4,0⟩,4⟩,
   ⟨69788685774848,⟨4,0⟩,-4⟩,
   ⟨97489921835008,⟨4,0⟩,4⟩]

def part1b0 : List Term :=
  part1b0a0 ++ part1b0a32 ++ part1b0a64 ++ part1b0a96

def part1b4a0 : List Term :=
  [⟨2637824,⟨13,0⟩,2⟩,
   ⟨3289088,⟨2,0⟩,2⟩,
   ⟨46821376,⟨13,0⟩,2⟩,
   ⟨63967232,⟨13,0⟩,2⟩,
   ⟨68248576,⟨2,0⟩,2⟩,
   ⟨79760384,⟨2,0⟩,2⟩,
   ⟨95338496,⟨2,0⟩,-2⟩,
   ⟨195198976,⟨181,0⟩,2⟩,
   ⟨243392512,⟨12,2⟩,2⟩,
   ⟨243392512,⟨32,12⟩,2⟩,
   ⟨243392512,⟨38,0⟩,2⟩,
   ⟨1135418368,⟨13,0⟩,2⟩,
   ⟨1655027968,⟨2,0⟩,2⟩,
   ⟨2311958528,⟨2,0⟩,-2⟩,
   ⟨3464781824,⟨181,0⟩,2⟩,
   ⟨3464781824,⟨181,10⟩,-2⟩,
   ⟨3708780544,⟨181,54⟩,-2⟩,
   ⟨4167102464,⟨13,0⟩,2⟩,
   ⟨4460560384,⟨13,4⟩,2⟩,
   ⟨4460560384,⟨69,0⟩,2⟩,
   ⟨4502761472,⟨2,0⟩,2⟩,
   ⟨4541673472,⟨13,0⟩,2⟩,
   ⟨4541673472,⟨13,10⟩,2⟩,
   ⟨4624457728,⟨164,12⟩,-2⟩,
   ⟨4636635136,⟨13,0⟩,2⟩,
   ⟨4861509632,⟨13,4⟩,2⟩,
   ⟨4861509632,⟨54,13⟩,2⟩,
   ⟨4861509632,⟨69,0⟩,2⟩,
   ⟨5053411328,⟨13,0⟩,2⟩,
   ⟨5561847808,⟨14,0⟩,2⟩,
   ⟨5781394432,⟨2,0⟩,2⟩,
   ⟨6061789184,⟨14,0⟩,2⟩]

def part1b4a32 : List Term :=
  [⟨6301070336,⟨2,0⟩,2⟩,
   ⟨6620111872,⟨2,0⟩,2⟩,
   ⟨6620111872,⟨32,0⟩,2⟩,
   ⟨8802418688,⟨16,13⟩,2⟩,
   ⟨8802418688,⟨186,13⟩,2⟩,
   ⟨8802418688,⟨237,0⟩,2⟩,
   ⟨9247834112,⟨2,0⟩,-2⟩,
   ⟨9247834112,⟨32,0⟩,-2⟩,
   ⟨9422307328,⟨69,16⟩,2⟩,
   ⟨9422307328,⟨84,13⟩,2⟩,
   ⟨9422307328,⟨237,4⟩,2⟩,
   ⟨9422307328,⟨934,13⟩,2⟩,
   ⟨9422307328,⟨1189,0⟩,2⟩,
   ⟨9794240512,⟨16,13⟩,2⟩,
   ⟨9794240512,⟨237,0⟩,2⟩,
   ⟨11439448064,⟨560,12⟩,-2⟩,
   ⟨11748622336,⟨16,14⟩,2⟩,
   ⟨11748622336,⟨254,0⟩,2⟩,
   ⟨12212383744,⟨16,2⟩,2⟩,
   ⟨12212383744,⟨50,0⟩,2⟩,
   ⟨12830732288,⟨560,0⟩,2⟩,
   ⟨17923637248,⟨560,0⟩,-2⟩,
   ⟨18011045888,⟨2,0⟩,2⟩,
   ⟨18011045888,⟨32,0⟩,2⟩,
   ⟨82300273664,⟨13,0⟩,2⟩,
   ⟨84750647296,⟨13,0⟩,-2⟩,
   ⟨89698051072,⟨13,0⟩,2⟩,
   ⟨92368683008,⟨13,0⟩,-2⟩,
   ⟨101052234752,⟨13,0⟩,2⟩,
   ⟨108168589312,⟨13,4⟩,2⟩,
   ⟨108168589312,⟨69,0⟩,2⟩,
   ⟨112438402048,⟨13,0⟩,2⟩]

def part1b4a64 : List Term :=
  [⟨115408342016,⟨14,0⟩,2⟩,
   ⟨119963934464,⟨2,0⟩,2⟩,
   ⟨125782125568,⟨14,0⟩,2⟩,
   ⟨125782125568,⟨164,0⟩,-2⟩,
   ⟨130747209472,⟨2,0⟩,2⟩,
   ⟨134874809344,⟨14,0⟩,2⟩,
   ⟨140198814976,⟨2,0⟩,2⟩,
   ⟨161217396736,⟨14,0⟩,-2⟩,
   ⟨162844745728,⟨186,181⟩,2⟩,
   ⟨167581241344,⟨2,0⟩,-2⟩,
   ⟨173847769088,⟨16,13⟩,2⟩,
   ⟨173847769088,⟨237,0⟩,2⟩,
   ⟨174312685568,⟨934,181⟩,2⟩,
   ⟨175708848128,⟨14,0⟩,-2⟩,
   ⟨175708848128,⟨164,0⟩,2⟩,
   ⟨179023839232,⟨16,13⟩,-2⟩,
   ⟨179023839232,⟨237,0⟩,-2⟩,
   ⟨182644723712,⟨2,0⟩,-2⟩,
   ⟨217349513216,⟨2804,12⟩,2⟩,
   ⟨243783913472,⟨16,14⟩,2⟩,
   ⟨243783913472,⟨254,0⟩,2⟩,
   ⟨243783913472,⟨2804,0⟩,-2⟩,
   ⟨253406962688,⟨16,2⟩,2⟩,
   ⟨253406962688,⟨50,0⟩,2⟩,
   ⟨308365582336,⟨181,0⟩,2⟩,
   ⟨330081468416,⟨181,4⟩,2⟩,
   ⟨330081468416,⟨909,0⟩,2⟩,
   ⟨340549107712,⟨16,14⟩,-2⟩,
   ⟨340549107712,⟨254,0⟩,-2⟩,
   ⟨340549107712,⟨2804,0⟩,2⟩,
   ⟨342209871872,⟨14,0⟩,2⟩,
   ⟨342209871872,⟨164,0⟩,-2⟩]

def part1b4a96 : List Term :=
  [⟨343111000064,⟨181,0⟩,2⟩,
   ⟨353991835648,⟨16,2⟩,-2⟩,
   ⟨353991835648,⟨50,0⟩,-2⟩,
   ⟨355718156288,⟨2,0⟩,2⟩,
   ⟨411576737792,⟨14,12⟩,2⟩,
   ⟨411576737792,⟨194,0⟩,2⟩,
   ⟨413713678336,⟨13,0⟩,-2⟩,
   ⟨427823187968,⟨12,2⟩,2⟩,
   ⟨427823187968,⟨38,0⟩,2⟩,
   ⟨442848444416,⟨13,4⟩,-2⟩,
   ⟨442848444416,⟨69,0⟩,-2⟩,
   ⟨460329304064,⟨13,0⟩,-2⟩,
   ⟨552185249792,⟨14,0⟩,-2⟩,
   ⟨573982035968,⟨2,0⟩,-2⟩,
   ⟨651378982912,⟨181,16⟩,2⟩,
   ⟨651378982912,⟨186,181⟩,2⟩,
   ⟨697250742272,⟨181,84⟩,2⟩,
   ⟨697250742272,⟨909,16⟩,2⟩,
   ⟨697250742272,⟨934,181⟩,2⟩,
   ⟨724773797888,⟨181,16⟩,2⟩,
   ⟨869398052864,⟨194,16⟩,2⟩,
   ⟨869398052864,⟨254,12⟩,2⟩,
   ⟨903716397056,⟨38,16⟩,2⟩,
   ⟨903716397056,⟨50,12⟩,2⟩,
   ⟨1995781636352,⟨13,0⟩,2⟩,
   ⟨2055203196928,⟨13,0⟩,-2⟩,
   ⟨2798652293888,⟨14,0⟩,2⟩,
   ⟨2909125410752,⟨2,0⟩,2⟩,
   ⟨3909521870848,⟨14,0⟩,-2⟩,
   ⟨4063845102592,⟨2,0⟩,-2⟩,
   ⟨6090220251136,⟨181,0⟩,2⟩,
   ⟨6271547899904,⟨181,0⟩,-2⟩]

def part1b4a128 : List Term :=
  [⟨7614169649152,⟨14,0⟩,2⟩,
   ⟨7914728977408,⟨2,0⟩,2⟩,
   ⟨8170845147136,⟨13,0⟩,-2⟩,
   ⟨8414120443904,⟨13,0⟩,2⟩,
   ⟨11194609175552,⟨14,0⟩,2⟩,
   ⟨11457843933184,⟨14,0⟩,-2⟩,
   ⟨11636501643008,⟨2,0⟩,2⟩,
   ⟨11910127246336,⟨2,0⟩,-2⟩,
   ⟨12864734912512,⟨181,16⟩,2⟩,
   ⟨13247764103168,⟨181,16⟩,-2⟩,
   ⟨15638087483392,⟨14,0⟩,-2⟩,
   ⟨16005808062464,⟨14,0⟩,2⟩,
   ⟨16255380410368,⟨2,0⟩,-2⟩,
   ⟨16637616275456,⟨2,0⟩,2⟩,
   ⟨30456678596608,⟨14,0⟩,2⟩,
   ⟨31658915909632,⟨2,0⟩,2⟩,
   ⟨45831375732736,⟨14,0⟩,-2⟩,
   ⟨47640508985344,⟨2,0⟩,-2⟩,
   ⟨64023232249856,⟨14,0⟩,2⟩,
   ⟨66550465101824,⟨2,0⟩,2⟩]

def part1b4 : List Term :=
  part1b4a0 ++ part1b4a32 ++ part1b4a64 ++ part1b4a96 ++ part1b4a128

def part1b6a0 : List Term :=
  [⟨1261568,⟨2,1⟩,2⟩,
   ⟨6311936,⟨6,0⟩,2⟩,
   ⟨26177536,⟨2,1⟩,2⟩,
   ⟨30593024,⟨2,1⟩,2⟩,
   ⟨45596672,⟨6,0⟩,-2⟩,
   ⟨93356032,⟨25,2⟩,2⟩,
   ⟨93356032,⟨32,25⟩,2⟩,
   ⟨93356032,⟨38,1⟩,2⟩,
   ⟨112036864,⟨6,0⟩,2⟩,
   ⟨153064448,⟨6,0⟩,2⟩,
   ⟨467083264,⟨90,0⟩,2⟩,
   ⟨634805248,⟨2,1⟩,2⟩,
   ⟨1105719296,⟨6,0⟩,-2⟩,
   ⟨1727086592,⟨2,1⟩,2⟩,
   ⟨1773764608,⟨164,25⟩,-2⟩,
   ⟨2133311488,⟨14,1⟩,2⟩,
   ⟨2217521152,⟨2,1⟩,2⟩,
   ⟨2325069824,⟨14,1⟩,2⟩,
   ⟨2416848896,⟨2,1⟩,2⟩,
   ⟨2539220992,⟨2,1⟩,2⟩,
   ⟨2539220992,⟨32,1⟩,2⟩,
   ⟨2716893952,⟨6,0⟩,2⟩,
   ⟨3374153728,⟨90,0⟩,-2⟩,
   ⟨3374153728,⟨90,10⟩,2⟩,
   ⟨4058103808,⟨6,0⟩,-2⟩,
   ⟨4387733504,⟨560,25⟩,-2⟩,
   ⟨4422877184,⟨6,0⟩,-2⟩,
   ⟨4422877184,⟨10,6⟩,-2⟩,
   ⟨4506320896,⟨33,14⟩,2⟩,
   ⟨4506320896,⟨254,1⟩,2⟩,
   ⟨4684201984,⟨33,2⟩,2⟩,
   ⟨4684201984,⟨50,1⟩,2⟩]

def part1b6a32 : List Term :=
  [⟨4921376768,⟨560,1⟩,2⟩,
   ⟨6908346368,⟨2,1⟩,2⟩,
   ⟨6908346368,⟨32,1⟩,2⟩,
   ⟨8290727936,⟨90,0⟩,2⟩,
   ⟨8290727936,⟨90,10⟩,-2⟩,
   ⟨8572174336,⟨16,6⟩,-2⟩,
   ⟨8572174336,⟨118,0⟩,-2⟩,
   ⟨8572174336,⟨186,6⟩,-2⟩,
   ⟨8874582016,⟨90,54⟩,-2⟩,
   ⟨9971280896,⟨6,0⟩,2⟩,
   ⟨10673483776,⟨6,4⟩,2⟩,
   ⟨10673483776,⟨34,0⟩,2⟩,
   ⟨10867575808,⟨6,0⟩,2⟩,
   ⟨10867575808,⟨10,6⟩,2⟩,
   ⟨11094805504,⟨6,0⟩,2⟩,
   ⟨11632898048,⟨6,4⟩,2⟩,
   ⟨11632898048,⟨34,0⟩,2⟩,
   ⟨11632898048,⟨54,6⟩,2⟩,
   ⟨12092091392,⟨6,0⟩,2⟩,
   ⟨21062930432,⟨16,6⟩,2⟩,
   ⟨21062930432,⟨118,0⟩,2⟩,
   ⟨21062930432,⟨186,6⟩,2⟩,
   ⟨22546235392,⟨34,16⟩,2⟩,
   ⟨22546235392,⟨84,6⟩,2⟩,
   ⟨22546235392,⟨118,4⟩,2⟩,
   ⟨22546235392,⟨594,0⟩,2⟩,
   ⟨22546235392,⟨934,6⟩,2⟩,
   ⟨23436218368,⟨16,6⟩,2⟩,
   ⟨23436218368,⟨118,0⟩,2⟩,
   ⟨44266213376,⟨14,1⟩,2⟩,
   ⟨46013563904,⟨2,1⟩,2⟩,
   ⟨48245198848,⟨14,1⟩,2⟩]

def part1b6a64 : List Term :=
  [⟨48245198848,⟨164,1⟩,-2⟩,
   ⟨50149614592,⟨2,1⟩,2⟩,
   ⟨51732803584,⟨14,1⟩,2⟩,
   ⟨53774887936,⟨2,1⟩,2⟩,
   ⟨80147550208,⟨6,0⟩,-2⟩,
   ⟨83366936576,⟨2804,25⟩,2⟩,
   ⟨87351824384,⟨6,0⟩,-2⟩,
   ⟨93506158592,⟨33,14⟩,2⟩,
   ⟨93506158592,⟨254,1⟩,2⟩,
   ⟨93506158592,⟨2804,1⟩,-2⟩,
   ⟨97197191168,⟨33,2⟩,2⟩,
   ⟨97197191168,⟨50,1⟩,2⟩,
   ⟨98409017344,⟨6,0⟩,-2⟩,
   ⟨131258580992,⟨14,1⟩,2⟩,
   ⟨131258580992,⟨164,1⟩,-2⟩,
   ⟨136439840768,⟨2,1⟩,2⟩,
   ⟨157865050112,⟨25,14⟩,2⟩,
   ⟨157865050112,⟨194,1⟩,2⟩,
   ⟨158585225216,⟨186,90⟩,-2⟩,
   ⟨164096565248,⟨25,2⟩,2⟩,
   ⟨164096565248,⟨38,1⟩,2⟩,
   ⟨169300443136,⟨16,6⟩,-2⟩,
   ⟨169300443136,⟨118,0⟩,-2⟩,
   ⟨196932797696,⟨6,0⟩,2⟩,
   ⟨202796191744,⟨6,0⟩,-2⟩,
   ⟨211797082112,⟨14,1⟩,-2⟩,
   ⟨214634622208,⟨6,0⟩,2⟩,
   ⟨220157493248,⟨2,1⟩,-2⟩,
   ⟨221025062912,⟨6,0⟩,-2⟩,
   ⟨241803561728,⟨6,0⟩,2⟩,
   ⟨258831981568,⟨6,4⟩,2⟩,
   ⟨258831981568,⟨34,0⟩,2⟩]

def part1b6a96 : List Term :=
  [⟨269049033472,⟨6,0⟩,2⟩,
   ⟨300299681792,⟨90,0⟩,-2⟩,
   ⟨333467746304,⟨194,33⟩,2⟩,
   ⟨333467746304,⟨254,25⟩,2⟩,
   ⟨346630946816,⟨38,33⟩,2⟩,
   ⟨346630946816,⟨50,25⟩,2⟩,
   ⟨389664212992,⟨186,90⟩,2⟩,
   ⟨402892193792,⟨6,0⟩,2⟩,
   ⟨415992876032,⟨16,6⟩,2⟩,
   ⟨415992876032,⟨118,0⟩,2⟩,
   ⟨417105354752,⟨934,90⟩,2⟩,
   ⟨428378472448,⟨16,6⟩,-2⟩,
   ⟨428378472448,⟨118,0⟩,-2⟩,
   ⟨634340900864,⟨90,16⟩,-2⟩,
   ⟨634340900864,⟨186,90⟩,-2⟩,
   ⟨737874786304,⟨90,0⟩,2⟩,
   ⟨789837799424,⟨90,4⟩,2⟩,
   ⟨789837799424,⟨454,0⟩,2⟩,
   ⟨821015607296,⟨90,0⟩,2⟩,
   ⟨989957730304,⟨6,0⟩,-2⟩,
   ⟨1059673063424,⟨6,4⟩,-2⟩,
   ⟨1059673063424,⟨34,0⟩,-2⟩,
   ⟨1073455674368,⟨14,1⟩,2⟩,
   ⟨1101502263296,⟨6,0⟩,-2⟩,
   ⟨1115828924672,⟨2,1⟩,2⟩,
   ⟨1558656851968,⟨90,16⟩,2⟩,
   ⟨1558656851968,⟨186,90⟩,2⟩,
   ⟨1668421419008,⟨90,84⟩,2⟩,
   ⟨1668421419008,⟨454,16⟩,2⟩,
   ⟨1668421419008,⟨934,90⟩,2⟩,
   ⟨1734280159232,⟨90,16⟩,2⟩,
   ⟨1943578092544,⟨6,0⟩,-2⟩]

def part1b6a128 : List Term :=
  [⟨2920503427072,⟨14,1⟩,2⟩,
   ⟨3035786457088,⟨2,1⟩,2⟩,
   ⟨4293822697472,⟨14,1⟩,2⟩,
   ⟨4394789453824,⟨14,1⟩,-2⟩,
   ⟨4463315698688,⟨2,1⟩,2⟩,
   ⟨4568267984896,⟨2,1⟩,-2⟩,
   ⟨4775620344128,⟨6,0⟩,2⟩,
   ⟨4917807649792,⟨6,0⟩,-2⟩,
   ⟨5930918715392,⟨90,0⟩,-2⟩,
   ⟨7957120827392,⟨6,0⟩,2⟩,
   ⟨11682013708288,⟨14,1⟩,2⟩,
   ⟨12143145828352,⟨2,1⟩,2⟩,
   ⟨12528232792064,⟨90,16⟩,-2⟩,
   ⟨14573027029504,⟨90,0⟩,2⟩,
   ⟨15006918189056,⟨90,0⟩,-2⟩,
   ⟨17579157815296,⟨14,1⟩,-2⟩,
   ⟨18273071939584,⟨2,1⟩,-2⟩,
   ⟨19551665173504,⟨6,0⟩,-2⟩,
   ⟨20133788205056,⟨6,0⟩,2⟩,
   ⟨30783472826368,⟨90,16⟩,2⟩,
   ⟨31700006961152,⟨90,16⟩,-2⟩]

def part1b6 : List Term :=
  part1b6a0 ++ part1b6a32 ++ part1b6a64 ++ part1b6a96 ++ part1b6a128

def pieces1 : Fin 11 → List Term := ![part1b0, [], [], [], part1b4, [], part1b6, [], [], [], []]

def part2b0a0 : List Term :=
  [⟨1261568,⟨2,1⟩,2⟩,
   ⟨3289088,⟨2,0⟩,2⟩,
   ⟨26177536,⟨2,1⟩,2⟩,
   ⟨30593024,⟨2,1⟩,2⟩,
   ⟨68248576,⟨2,0⟩,2⟩,
   ⟨79760384,⟨2,0⟩,2⟩,
   ⟨93356032,⟨25,2⟩,2⟩,
   ⟨93356032,⟨38,1⟩,2⟩,
   ⟨95338496,⟨2,0⟩,-2⟩,
   ⟨243392512,⟨12,2⟩,2⟩,
   ⟨243392512,⟨38,0⟩,2⟩,
   ⟨634805248,⟨2,1⟩,2⟩,
   ⟨1655027968,⟨2,0⟩,2⟩,
   ⟨1727086592,⟨2,1⟩,2⟩,
   ⟨2133311488,⟨14,1⟩,2⟩,
   ⟨2217521152,⟨2,1⟩,2⟩,
   ⟨2311958528,⟨2,0⟩,-2⟩,
   ⟨2325069824,⟨14,1⟩,2⟩,
   ⟨2416848896,⟨2,1⟩,2⟩,
   ⟨2539220992,⟨2,1⟩,2⟩,
   ⟨3374153728,⟨90,10⟩,2⟩,
   ⟨3464781824,⟨181,10⟩,-2⟩,
   ⟨3708780544,⟨181,54⟩,-2⟩,
   ⟨4422877184,⟨10,6⟩,-2⟩,
   ⟨4502761472,⟨2,0⟩,2⟩,
   ⟨4506320896,⟨33,14⟩,2⟩,
   ⟨4506320896,⟨254,1⟩,2⟩,
   ⟨4541673472,⟨13,10⟩,2⟩,
   ⟨4684201984,⟨33,2⟩,2⟩,
   ⟨4684201984,⟨50,1⟩,2⟩,
   ⟨4861509632,⟨54,13⟩,2⟩,
   ⟨5561847808,⟨14,0⟩,2⟩]

def part2b0a32 : List Term :=
  [⟨5781394432,⟨2,0⟩,2⟩,
   ⟨6061789184,⟨14,0⟩,2⟩,
   ⟨6301070336,⟨2,0⟩,2⟩,
   ⟨6620111872,⟨2,0⟩,2⟩,
   ⟨6908346368,⟨2,1⟩,2⟩,
   ⟨8290727936,⟨90,10⟩,-2⟩,
   ⟨8572174336,⟨186,6⟩,-2⟩,
   ⟨8802418688,⟨186,13⟩,2⟩,
   ⟨8874582016,⟨90,54⟩,-2⟩,
   ⟨9247834112,⟨2,0⟩,-2⟩,
   ⟨9422307328,⟨934,13⟩,2⟩,
   ⟨10867575808,⟨10,6⟩,2⟩,
   ⟨11632898048,⟨54,6⟩,2⟩,
   ⟨11748622336,⟨16,14⟩,2⟩,
   ⟨11748622336,⟨254,0⟩,2⟩,
   ⟨12212383744,⟨16,2⟩,2⟩,
   ⟨12212383744,⟨50,0⟩,2⟩,
   ⟨18011045888,⟨2,0⟩,2⟩,
   ⟨21062930432,⟨186,6⟩,2⟩,
   ⟨22546235392,⟨934,6⟩,2⟩,
   ⟨44266213376,⟨14,1⟩,2⟩,
   ⟨46013563904,⟨2,1⟩,2⟩,
   ⟨48245198848,⟨14,1⟩,2⟩,
   ⟨50149614592,⟨2,1⟩,2⟩,
   ⟨51732803584,⟨14,1⟩,2⟩,
   ⟨53774887936,⟨2,1⟩,2⟩,
   ⟨93506158592,⟨33,14⟩,2⟩,
   ⟨93506158592,⟨254,1⟩,2⟩,
   ⟨97197191168,⟨33,2⟩,2⟩,
   ⟨97197191168,⟨50,1⟩,2⟩,
   ⟨115408342016,⟨14,0⟩,2⟩,
   ⟨119963934464,⟨2,0⟩,2⟩]

def part2b0a64 : List Term :=
  [⟨125782125568,⟨14,0⟩,2⟩,
   ⟨130747209472,⟨2,0⟩,2⟩,
   ⟨131258580992,⟨14,1⟩,2⟩,
   ⟨134874809344,⟨14,0⟩,2⟩,
   ⟨136439840768,⟨2,1⟩,2⟩,
   ⟨140198814976,⟨2,0⟩,2⟩,
   ⟨157865050112,⟨25,14⟩,2⟩,
   ⟨157865050112,⟨194,1⟩,2⟩,
   ⟨158585225216,⟨186,90⟩,-2⟩,
   ⟨161217396736,⟨14,0⟩,-2⟩,
   ⟨162844745728,⟨186,181⟩,2⟩,
   ⟨164096565248,⟨25,2⟩,2⟩,
   ⟨164096565248,⟨38,1⟩,2⟩,
   ⟨167581241344,⟨2,0⟩,-2⟩,
   ⟨174312685568,⟨934,181⟩,2⟩,
   ⟨175708848128,⟨14,0⟩,-2⟩,
   ⟨182644723712,⟨2,0⟩,-2⟩,
   ⟨211797082112,⟨14,1⟩,-2⟩,
   ⟨220157493248,⟨2,1⟩,-2⟩,
   ⟨243783913472,⟨16,14⟩,2⟩,
   ⟨243783913472,⟨254,0⟩,2⟩,
   ⟨253406962688,⟨16,2⟩,2⟩,
   ⟨253406962688,⟨50,0⟩,2⟩,
   ⟨333467746304,⟨194,33⟩,2⟩,
   ⟨333467746304,⟨254,25⟩,2⟩,
   ⟨340549107712,⟨16,14⟩,-2⟩,
   ⟨340549107712,⟨254,0⟩,-2⟩,
   ⟨342209871872,⟨14,0⟩,2⟩,
   ⟨346630946816,⟨38,33⟩,2⟩,
   ⟨346630946816,⟨50,25⟩,2⟩,
   ⟨353991835648,⟨16,2⟩,-2⟩,
   ⟨353991835648,⟨50,0⟩,-2⟩]

def part2b0a96 : List Term :=
  [⟨355718156288,⟨2,0⟩,2⟩,
   ⟨389664212992,⟨186,90⟩,2⟩,
   ⟨411576737792,⟨14,12⟩,2⟩,
   ⟨411576737792,⟨194,0⟩,2⟩,
   ⟨417105354752,⟨934,90⟩,2⟩,
   ⟨427823187968,⟨12,2⟩,2⟩,
   ⟨427823187968,⟨38,0⟩,2⟩,
   ⟨552185249792,⟨14,0⟩,-2⟩,
   ⟨573982035968,⟨2,0⟩,-2⟩,
   ⟨634340900864,⟨186,90⟩,-2⟩,
   ⟨651378982912,⟨186,181⟩,2⟩,
   ⟨697250742272,⟨934,181⟩,2⟩,
   ⟨869398052864,⟨194,16⟩,2⟩,
   ⟨869398052864,⟨254,12⟩,2⟩,
   ⟨903716397056,⟨38,16⟩,2⟩,
   ⟨903716397056,⟨50,12⟩,2⟩,
   ⟨1073455674368,⟨14,1⟩,2⟩,
   ⟨1115828924672,⟨2,1⟩,2⟩,
   ⟨1558656851968,⟨186,90⟩,2⟩,
   ⟨1668421419008,⟨934,90⟩,2⟩,
   ⟨2798652293888,⟨14,0⟩,2⟩,
   ⟨2909125410752,⟨2,0⟩,2⟩,
   ⟨2920503427072,⟨14,1⟩,2⟩,
   ⟨3035786457088,⟨2,1⟩,2⟩,
   ⟨3909521870848,⟨14,0⟩,-2⟩,
   ⟨4063845102592,⟨2,0⟩,-2⟩,
   ⟨4293822697472,⟨14,1⟩,2⟩,
   ⟨4394789453824,⟨14,1⟩,-2⟩,
   ⟨4463315698688,⟨2,1⟩,2⟩,
   ⟨4568267984896,⟨2,1⟩,-2⟩,
   ⟨7614169649152,⟨14,0⟩,2⟩,
   ⟨7914728977408,⟨2,0⟩,2⟩]

def part2b0a128 : List Term :=
  [⟨11194609175552,⟨14,0⟩,2⟩,
   ⟨11457843933184,⟨14,0⟩,-2⟩,
   ⟨11636501643008,⟨2,0⟩,2⟩,
   ⟨11682013708288,⟨14,1⟩,2⟩,
   ⟨11910127246336,⟨2,0⟩,-2⟩,
   ⟨12143145828352,⟨2,1⟩,2⟩,
   ⟨15638087483392,⟨14,0⟩,-2⟩,
   ⟨16005808062464,⟨14,0⟩,2⟩,
   ⟨16255380410368,⟨2,0⟩,-2⟩,
   ⟨16637616275456,⟨2,0⟩,2⟩,
   ⟨17579157815296,⟨14,1⟩,-2⟩,
   ⟨18273071939584,⟨2,1⟩,-2⟩,
   ⟨30456678596608,⟨14,0⟩,2⟩,
   ⟨31658915909632,⟨2,0⟩,2⟩,
   ⟨45831375732736,⟨14,0⟩,-2⟩,
   ⟨47640508985344,⟨2,0⟩,-2⟩,
   ⟨64023232249856,⟨14,0⟩,2⟩,
   ⟨66550465101824,⟨2,0⟩,2⟩]

def part2b0 : List Term :=
  part2b0a0 ++ part2b0a32 ++ part2b0a64 ++ part2b0a96 ++ part2b0a128

def part2b1a0 : List Term :=
  [⟨29016064,⟨13,2⟩,-2⟩,
   ⟨703639552,⟨13,2⟩,-2⟩,
   ⟨1054498816,⟨12,0⟩,-4⟩,
   ⟨1054498816,⟨12,10⟩,-2⟩,
   ⟨1128759296,⟨54,12⟩,-2⟩,
   ⟨2147188736,⟨181,2⟩,-2⟩,
   ⟨2677317632,⟨12,0⟩,-4⟩,
   ⟨2677317632,⟨12,10⟩,-2⟩,
   ⟨6578512384,⟨12,0⟩,4⟩,
   ⟨6578512384,⟨12,10⟩,2⟩,
   ⟨7041787904,⟨54,12⟩,2⟩,
   ⟨28681655296,⟨10,0⟩,-2⟩,
   ⟨30701490176,⟨54,0⟩,-2⟩,
   ⟨40796585984,⟨181,164⟩,4⟩,
   ⟨49066164224,⟨14,13⟩,-2⟩,
   ⟨49561444352,⟨186,12⟩,2⟩,
   ⟨51002986496,⟨13,2⟩,-2⟩,
   ⟨52910190592,⟨16,0⟩,-4⟩,
   ⟨53051686912,⟨934,12⟩,2⟩,
   ⟨53476605952,⟨14,13⟩,-2⟩,
   ⟨53476605952,⟨164,13⟩,-4⟩,
   ⟨54485516288,⟨16,0⟩,4⟩,
   ⟨55587524608,⟨13,2⟩,-2⟩,
   ⟨55589187584,⟨186,0⟩,-2⟩,
   ⟨59503919104,⟨934,0⟩,-2⟩,
   ⟨72821230592,⟨10,0⟩,-2⟩,
   ⟨78032912384,⟨10,0⟩,-2⟩,
   ⟨83528187904,⟨54,0⟩,-2⟩,
   ⟨101726175232,⟨10,0⟩,2⟩,
   ⟨103645380608,⟨237,14⟩,-2⟩,
   ⟨103645380608,⟨254,13⟩,-2⟩,
   ⟨103645380608,⟨2804,13⟩,-4⟩]

def part2b1a32 : List Term :=
  [⟨107736645632,⟨50,13⟩,-2⟩,
   ⟨107736645632,⟨237,2⟩,-2⟩,
   ⟨125833928704,⟨186,12⟩,2⟩,
   ⟨134336221184,⟨16,0⟩,-4⟩,
   ⟨141138055168,⟨186,0⟩,-2⟩,
   ⟨178931091904,⟨10,0⟩,2⟩,
   ⟨191531873024,⟨54,0⟩,2⟩,
   ⟨197160009728,⟨186,0⟩,2⟩,
   ⟨198121504768,⟨10,0⟩,-2⟩,
   ⟨249954243584,⟨10,0⟩,-2⟩,
   ⟨267556655104,⟨54,0⟩,-2⟩,
   ⟨309190082048,⟨186,12⟩,-2⟩,
   ⟨330081303808,⟨16,0⟩,4⟩,
   ⟨330964031488,⟨934,12⟩,-2⟩,
   ⟨339909005312,⟨16,0⟩,-4⟩,
   ⟨346794281216,⟨186,0⟩,2⟩,
   ⟨371216413696,⟨934,0⟩,2⟩,
   ⟨484447399936,⟨186,0⟩,-2⟩,
   ⟨486809916416,⟨10,0⟩,2⟩,
   ⟨518563414016,⟨934,0⟩,-2⟩,
   ⟨521092304896,⟨54,0⟩,2⟩,
   ⟨1097886454784,⟨16,0⟩,-4⟩,
   ⟨1130574462976,⟨16,0⟩,4⟩,
   ⟨1189854482432,⟨14,13⟩,-2⟩,
   ⟨1236822422528,⟨13,2⟩,-2⟩,
   ⟨1853545293824,⟨12,0⟩,-4⟩,
   ⟨1908731969536,⟨12,0⟩,4⟩,
   ⟨1917439541248,⟨2804,181⟩,-4⟩,
   ⟨2787476589568,⟨16,0⟩,-4⟩,
   ⟨3630896152576,⟨181,14⟩,-2⟩,
   ⟨3774221000704,⟨181,2⟩,-2⟩,
   ⟨3893910192128,⟨16,0⟩,4⟩]

def part2b1a64 : List Term :=
  [⟨3915354103808,⟨16,12⟩,-4⟩,
   ⟨4031928205312,⟨16,12⟩,4⟩,
   ⟨4706055067648,⟨12,0⟩,-4⟩,
   ⟨4871332888576,⟨14,13⟩,2⟩,
   ⟨5063622344704,⟨13,2⟩,2⟩,
   ⟨6849187054016,⟨16,0⟩,4⟩,
   ⟨7053111860224,⟨16,0⟩,-4⟩,
   ⟨7669758164992,⟨254,181⟩,-2⟩,
   ⟨7669758164992,⟨2804,181⟩,-4⟩,
   ⟨7972511776768,⟨181,50⟩,-2⟩,
   ⟨9567836148736,⟨16,0⟩,-4⟩,
   ⟨9852704866304,⟨16,0⟩,4⟩,
   ⟨9940880367616,⟨16,12⟩,-4⟩,
   ⟨11563380142976,⟨12,0⟩,4⟩,
   ⟨11907663345664,⟨12,0⟩,-4⟩,
   ⟨24426016481792,⟨16,12⟩,4⟩,
   ⟨25153266393088,⟨16,12⟩,-4⟩]

def part2b1 : List Term :=
  part2b1a0 ++ part2b1a32 ++ part2b1a64

def part2b4a0 : List Term :=
  [⟨2035712,⟨1,0⟩,2⟩,
   ⟨42241024,⟨1,0⟩,2⟩,
   ⟨49366016,⟨1,0⟩,2⟩,
   ⟨150642688,⟨12,1⟩,2⟩,
   ⟨150642688,⟨21,12⟩,2⟩,
   ⟨150642688,⟨25,0⟩,2⟩,
   ⟨161251328,⟨109,12⟩,2⟩,
   ⟨392747008,⟨12,0⟩,4⟩,
   ⟨392747008,⟨12,10⟩,2⟩,
   ⟨420405248,⟨54,12⟩,2⟩,
   ⟨1024344832,⟨1,0⟩,2⟩,
   ⟨2786889728,⟨1,0⟩,2⟩,
   ⟨3578272768,⟨1,0⟩,2⟩,
   ⟨3684810752,⟨1,0⟩,-2⟩,
   ⟨3899915264,⟨1,0⟩,2⟩,
   ⟨4016029696,⟨1,0⟩,-2⟩,
   ⟨4097379328,⟨1,0⟩,2⟩,
   ⟨4097379328,⟨21,0⟩,2⟩,
   ⟨4385927168,⟨109,0⟩,2⟩,
   ⟨5828083712,⟨164,90⟩,-2⟩,
   ⟨7080206336,⟨373,12⟩,-2⟩,
   ⟨7558598656,⟨16,1⟩,2⟩,
   ⟨7558598656,⟨33,0⟩,2⟩,
   ⟨7578812416,⟨1869,12⟩,-2⟩,
   ⟨7639515136,⟨164,6⟩,2⟩,
   ⟨7783645184,⟨16,1⟩,-2⟩,
   ⟨7783645184,⟨33,0⟩,-2⟩,
   ⟨7941312512,⟨373,0⟩,2⟩,
   ⟨8500559872,⟨1869,0⟩,2⟩,
   ⟨10682453248,⟨10,0⟩,2⟩,
   ⟨11147558912,⟨1,0⟩,2⟩,
   ⟨11147558912,⟨21,0⟩,2⟩]

def part2b4a32 : List Term :=
  [⟨11434738688,⟨54,0⟩,2⟩,
   ⟨11932598272,⟨109,0⟩,2⟩,
   ⟨14806482944,⟨2804,6⟩,2⟩,
   ⟨14922641408,⟨10,0⟩,-2⟩,
   ⟨15973531648,⟨54,0⟩,-2⟩,
   ⟨18459109376,⟨186,12⟩,-2⟩,
   ⟨19706346496,⟨16,0⟩,4⟩,
   ⟨19759046656,⟨934,12⟩,-2⟩,
   ⟨20293074944,⟨16,0⟩,-4⟩,
   ⟨20704136192,⟨186,0⟩,2⟩,
   ⟨22162173952,⟨934,0⟩,2⟩,
   ⟨28922232832,⟨186,0⟩,-2⟩,
   ⟨29063278592,⟨10,0⟩,2⟩,
   ⟨30959009792,⟨934,0⟩,-2⟩,
   ⟨31109988352,⟨54,0⟩,2⟩,
   ⟨74249159936,⟨1,0⟩,2⟩,
   ⟨76459823104,⟨1,0⟩,-2⟩,
   ⟨80923241728,⟨1,0⟩,2⟩,
   ⟨83332616192,⟨1,0⟩,-2⟩,
   ⟨86773114624,⟨1,0⟩,2⟩,
   ⟨89356660736,⟨1,0⟩,-2⟩,
   ⟨156840922112,⟨16,1⟩,2⟩,
   ⟨156840922112,⟨33,0⟩,2⟩,
   ⟨161510637568,⟨16,1⟩,-2⟩,
   ⟨161510637568,⟨33,0⟩,-2⟩,
   ⟨220164288512,⟨1,0⟩,2⟩,
   ⟨226719367168,⟨1,0⟩,-2⟩,
   ⟨264792184832,⟨12,1⟩,2⟩,
   ⟨264792184832,⟨25,0⟩,2⟩,
   ⟨272675995648,⟨12,1⟩,-2⟩,
   ⟨272675995648,⟨25,0⟩,-2⟩,
   ⟨273919934464,⟨2804,90⟩,2⟩]

def part2b4a64 : List Term :=
  [⟨355254136832,⟨1,0⟩,-2⟩,
   ⟨365831323648,⟨1,0⟩,2⟩,
   ⟨408906689792,⟨16,0⟩,4⟩,
   ⟨421081305088,⟨16,0⟩,-4⟩,
   ⟨559336300544,⟨25,16⟩,2⟩,
   ⟨559336300544,⟨33,12⟩,2⟩,
   ⟨571214098432,⟨16,0⟩,-4⟩,
   ⟨575989743616,⟨25,16⟩,-2⟩,
   ⟨575989743616,⟨33,12⟩,-2⟩,
   ⟨588221186048,⟨16,0⟩,4⟩,
   ⟨690351053312,⟨12,0⟩,4⟩,
   ⟨710905274368,⟨12,0⟩,-4⟩,
   ⟨1095679737856,⟨2804,90⟩,2⟩,
   ⟨1458269640704,⟨16,12⟩,4⟩,
   ⟨1501687545856,⟨16,12⟩,-4⟩,
   ⟨1800542128448,⟨1,0⟩,2⟩,
   ⟨1854150710272,⟨1,0⟩,-2⟩,
   ⟨4898655419392,⟨1,0⟩,2⟩,
   ⟨5044505919488,⟨1,0⟩,-2⟩,
   ⟨7202168513792,⟨1,0⟩,2⟩,
   ⟨7371523339264,⟨1,0⟩,-2⟩,
   ⟨7416602841088,⟨1,0⟩,-2⟩,
   ⟨7590999965696,⟨1,0⟩,2⟩,
   ⟨19594621677568,⟨1,0⟩,2⟩,
   ⟨20178023677952,⟨1,0⟩,-2⟩,
   ⟨29486093357056,⟨1,0⟩,-2⟩,
   ⟨30363999862784,⟨1,0⟩,2⟩]

def part2b4 : List Term :=
  part2b4a0 ++ part2b4a32 ++ part2b4a64

def part2b6a0 : List Term :=
  [⟨2035712,⟨1,0⟩,2⟩,
   ⟨4145152,⟨6,2⟩,2⟩,
   ⟨42241024,⟨1,0⟩,2⟩,
   ⟨49366016,⟨1,0⟩,2⟩,
   ⟨100519936,⟨6,2⟩,2⟩,
   ⟨146702336,⟨12,0⟩,-4⟩,
   ⟨146702336,⟨12,10⟩,-2⟩,
   ⟨150642688,⟨12,1⟩,2⟩,
   ⟨150642688,⟨25,0⟩,2⟩,
   ⟨150642688,⟨25,10⟩,2⟩,
   ⟨161251328,⟨54,25⟩,2⟩,
   ⟨306741248,⟨90,2⟩,2⟩,
   ⟨360466432,⟨12,0⟩,4⟩,
   ⟨360466432,⟨12,10⟩,2⟩,
   ⟨385851392,⟨54,12⟩,2⟩,
   ⟨1024344832,⟨1,0⟩,2⟩,
   ⟨2786889728,⟨1,0⟩,2⟩,
   ⟨3578272768,⟨1,0⟩,2⟩,
   ⟨3684810752,⟨1,0⟩,-2⟩,
   ⟨3899915264,⟨1,0⟩,2⟩,
   ⟨3990204416,⟨10,0⟩,-2⟩,
   ⟨4016029696,⟨1,0⟩,-2⟩,
   ⟨4097379328,⟨1,0⟩,2⟩,
   ⟨4097379328,⟨10,1⟩,2⟩,
   ⟨4385927168,⟨54,1⟩,2⟩,
   ⟨5828083712,⟨164,90⟩,-2⟩,
   ⟨6895009792,⟨186,12⟩,2⟩,
   ⟨7009452032,⟨14,6⟩,2⟩,
   ⟨7080206336,⟨186,25⟩,-2⟩,
   ⟨7286140928,⟨6,2⟩,2⟩,
   ⟨7360888832,⟨16,0⟩,-4⟩,
   ⟨7558598656,⟨16,1⟩,2⟩]

def part2b6a32 : List Term :=
  [⟨7558598656,⟨33,0⟩,2⟩,
   ⟨7578812416,⟨934,25⟩,-2⟩,
   ⟨7639515136,⟨14,6⟩,2⟩,
   ⟨7639515136,⟨164,6⟩,2⟩,
   ⟨7733592064,⟨186,0⟩,-2⟩,
   ⟨7783645184,⟨16,1⟩,-2⟩,
   ⟨7783645184,⟨33,0⟩,-2⟩,
   ⟨7941074944,⟨6,2⟩,2⟩,
   ⟨7941312512,⟨186,1⟩,2⟩,
   ⟨8500559872,⟨934,1⟩,2⟩,
   ⟨9804443392,⟨10,0⟩,2⟩,
   ⟨10494897152,⟨54,0⟩,2⟩,
   ⟨10855972864,⟨10,0⟩,-2⟩,
   ⟨11147558912,⟨1,0⟩,2⟩,
   ⟨11147558912,⟨10,1⟩,2⟩,
   ⟨11932598272,⟨54,1⟩,2⟩,
   ⟨14806482944,⟨118,14⟩,2⟩,
   ⟨14806482944,⟨254,6⟩,2⟩,
   ⟨14806482944,⟨2804,6⟩,2⟩,
   ⟨15390949376,⟨50,6⟩,2⟩,
   ⟨15390949376,⟨118,2⟩,2⟩,
   ⟨16941922304,⟨186,12⟩,-2⟩,
   ⟨18086646784,⟨16,0⟩,4⟩,
   ⟨18135015424,⟨934,12⟩,-2⟩,
   ⟨18625150976,⟨16,0⟩,-4⟩,
   ⟨19002426368,⟨186,0⟩,2⟩,
   ⟨20340625408,⟨934,0⟩,2⟩,
   ⟨26674515968,⟨10,0⟩,2⟩,
   ⟨28553003008,⟨54,0⟩,2⟩,
   ⟨74249159936,⟨1,0⟩,2⟩,
   ⟨76459823104,⟨1,0⟩,-2⟩,
   ⟨80923241728,⟨1,0⟩,2⟩]

def part2b6a64 : List Term :=
  [⟨83332616192,⟨1,0⟩,-2⟩,
   ⟨86773114624,⟨1,0⟩,2⟩,
   ⟨89356660736,⟨1,0⟩,-2⟩,
   ⟨152738443264,⟨16,0⟩,-4⟩,
   ⟨156840922112,⟨16,1⟩,2⟩,
   ⟨156840922112,⟨33,0⟩,2⟩,
   ⟨161510637568,⟨16,1⟩,-2⟩,
   ⟨161510637568,⟨33,0⟩,-2⟩,
   ⟨169979211776,⟨14,6⟩,2⟩,
   ⟨176688917504,⟨6,2⟩,2⟩,
   ⟨220164288512,⟨1,0⟩,2⟩,
   ⟨226719367168,⟨1,0⟩,-2⟩,
   ⟨257866031104,⟨12,0⟩,-4⟩,
   ⟨264792184832,⟨12,1⟩,2⟩,
   ⟨264792184832,⟨25,0⟩,2⟩,
   ⟨272675995648,⟨12,1⟩,-2⟩,
   ⟨272675995648,⟨25,0⟩,-2⟩,
   ⟨273919934464,⟨2804,90⟩,2⟩,
   ⟨355254136832,⟨1,0⟩,-2⟩,
   ⟨365831323648,⟨1,0⟩,2⟩,
   ⟨375297920768,⟨16,0⟩,4⟩,
   ⟨386471882752,⟨16,0⟩,-4⟩,
   ⟨518699450368,⟨90,14⟩,2⟩,
   ⟨539174428672,⟨90,2⟩,2⟩,
   ⟨544705773568,⟨16,12⟩,-4⟩,
   ⟨559336300544,⟨25,16⟩,2⟩,
   ⟨559336300544,⟨33,12⟩,2⟩,
   ⟨575989743616,⟨25,16⟩,-2⟩,
   ⟨575989743616,⟨33,12⟩,-2⟩,
   ⟨633609870848,⟨12,0⟩,4⟩,
   ⟨652474703872,⟨12,0⟩,-4⟩,
   ⟨695904698368,⟨14,6⟩,-2⟩]

def part2b6a96 : List Term :=
  [⟨723374620672,⟨6,2⟩,-2⟩,
   ⟨1095679737856,⟨254,90⟩,2⟩,
   ⟨1095679737856,⟨2804,90⟩,2⟩,
   ⟨1138930253824,⟨90,50⟩,2⟩,
   ⟨1338411862016,⟨16,12⟩,4⟩,
   ⟨1378261172224,⟨16,12⟩,-4⟩,
   ⟨1800542128448,⟨1,0⟩,2⟩,
   ⟨1854150710272,⟨1,0⟩,-2⟩,
   ⟨4898655419392,⟨1,0⟩,2⟩,
   ⟨5044505919488,⟨1,0⟩,-2⟩,
   ⟨7202168513792,⟨1,0⟩,2⟩,
   ⟨7371523339264,⟨1,0⟩,-2⟩,
   ⟨7416602841088,⟨1,0⟩,-2⟩,
   ⟨7590999965696,⟨1,0⟩,2⟩,
   ⟨19594621677568,⟨1,0⟩,2⟩,
   ⟨20178023677952,⟨1,0⟩,-2⟩,
   ⟨29486093357056,⟨1,0⟩,-2⟩,
   ⟨30363999862784,⟨1,0⟩,2⟩]

def part2b6 : List Term :=
  part2b6a0 ++ part2b6a32 ++ part2b6a64 ++ part2b6a96

def pieces2 : Fin 11 → List Term := ![part2b0, part2b1, [], [], part2b4, [], part2b6, [], [], [], []]

def part4b0a0 : List Term :=
  [⟨2637824,⟨13,0⟩,2⟩,
   ⟨6311936,⟨6,0⟩,2⟩,
   ⟨45596672,⟨6,0⟩,-2⟩,
   ⟨46821376,⟨13,0⟩,2⟩,
   ⟨63967232,⟨13,0⟩,2⟩,
   ⟨93356032,⟨32,25⟩,2⟩,
   ⟨112036864,⟨6,0⟩,2⟩,
   ⟨153064448,⟨6,0⟩,2⟩,
   ⟨195198976,⟨181,0⟩,2⟩,
   ⟨243392512,⟨32,12⟩,2⟩,
   ⟨467083264,⟨90,0⟩,2⟩,
   ⟨1105719296,⟨6,0⟩,-2⟩,
   ⟨1135418368,⟨13,0⟩,2⟩,
   ⟨1773764608,⟨164,25⟩,-2⟩,
   ⟨2539220992,⟨32,1⟩,2⟩,
   ⟨2716893952,⟨6,0⟩,2⟩,
   ⟨3374153728,⟨90,0⟩,-2⟩,
   ⟨3464781824,⟨181,0⟩,2⟩,
   ⟨4058103808,⟨6,0⟩,-2⟩,
   ⟨4167102464,⟨13,0⟩,2⟩,
   ⟨4387733504,⟨560,25⟩,-2⟩,
   ⟨4422877184,⟨6,0⟩,-2⟩,
   ⟨4460560384,⟨13,4⟩,2⟩,
   ⟨4460560384,⟨69,0⟩,2⟩,
   ⟨4541673472,⟨13,0⟩,2⟩,
   ⟨4624457728,⟨164,12⟩,-2⟩,
   ⟨4636635136,⟨13,0⟩,2⟩,
   ⟨4861509632,⟨13,4⟩,2⟩,
   ⟨4861509632,⟨69,0⟩,2⟩,
   ⟨4921376768,⟨560,1⟩,2⟩,
   ⟨5053411328,⟨13,0⟩,2⟩,
   ⟨6620111872,⟨32,0⟩,2⟩]

def part4b0a32 : List Term :=
  [⟨6908346368,⟨32,1⟩,2⟩,
   ⟨8290727936,⟨90,0⟩,2⟩,
   ⟨8572174336,⟨16,6⟩,-2⟩,
   ⟨8572174336,⟨118,0⟩,-2⟩,
   ⟨8802418688,⟨16,13⟩,2⟩,
   ⟨8802418688,⟨237,0⟩,2⟩,
   ⟨9247834112,⟨32,0⟩,-2⟩,
   ⟨9422307328,⟨69,16⟩,2⟩,
   ⟨9422307328,⟨84,13⟩,2⟩,
   ⟨9422307328,⟨237,4⟩,2⟩,
   ⟨9422307328,⟨1189,0⟩,2⟩,
   ⟨9794240512,⟨16,13⟩,2⟩,
   ⟨9794240512,⟨237,0⟩,2⟩,
   ⟨9971280896,⟨6,0⟩,2⟩,
   ⟨10673483776,⟨6,4⟩,2⟩,
   ⟨10673483776,⟨34,0⟩,2⟩,
   ⟨10867575808,⟨6,0⟩,2⟩,
   ⟨11094805504,⟨6,0⟩,2⟩,
   ⟨11439448064,⟨560,12⟩,-2⟩,
   ⟨11632898048,⟨6,4⟩,2⟩,
   ⟨11632898048,⟨34,0⟩,2⟩,
   ⟨12092091392,⟨6,0⟩,2⟩,
   ⟨12830732288,⟨560,0⟩,2⟩,
   ⟨17923637248,⟨560,0⟩,-2⟩,
   ⟨18011045888,⟨32,0⟩,2⟩,
   ⟨21062930432,⟨16,6⟩,2⟩,
   ⟨21062930432,⟨118,0⟩,2⟩,
   ⟨22546235392,⟨34,16⟩,2⟩,
   ⟨22546235392,⟨84,6⟩,2⟩,
   ⟨22546235392,⟨118,4⟩,2⟩,
   ⟨22546235392,⟨594,0⟩,2⟩,
   ⟨23436218368,⟨16,6⟩,2⟩]

def part4b0a64 : List Term :=
  [⟨23436218368,⟨118,0⟩,2⟩,
   ⟨48245198848,⟨164,1⟩,-2⟩,
   ⟨80147550208,⟨6,0⟩,-2⟩,
   ⟨82300273664,⟨13,0⟩,2⟩,
   ⟨83366936576,⟨2804,25⟩,2⟩,
   ⟨84750647296,⟨13,0⟩,-2⟩,
   ⟨87351824384,⟨6,0⟩,-2⟩,
   ⟨89698051072,⟨13,0⟩,2⟩,
   ⟨92368683008,⟨13,0⟩,-2⟩,
   ⟨93506158592,⟨2804,1⟩,-2⟩,
   ⟨98409017344,⟨6,0⟩,-2⟩,
   ⟨101052234752,⟨13,0⟩,2⟩,
   ⟨108168589312,⟨13,4⟩,2⟩,
   ⟨108168589312,⟨69,0⟩,2⟩,
   ⟨112438402048,⟨13,0⟩,2⟩,
   ⟨125782125568,⟨164,0⟩,-2⟩,
   ⟨131258580992,⟨164,1⟩,-2⟩,
   ⟨169300443136,⟨16,6⟩,-2⟩,
   ⟨169300443136,⟨118,0⟩,-2⟩,
   ⟨173847769088,⟨16,13⟩,2⟩,
   ⟨173847769088,⟨237,0⟩,2⟩,
   ⟨175708848128,⟨164,0⟩,2⟩,
   ⟨179023839232,⟨16,13⟩,-2⟩,
   ⟨179023839232,⟨237,0⟩,-2⟩,
   ⟨196932797696,⟨6,0⟩,2⟩,
   ⟨202796191744,⟨6,0⟩,-2⟩,
   ⟨214634622208,⟨6,0⟩,2⟩,
   ⟨217349513216,⟨2804,12⟩,2⟩,
   ⟨221025062912,⟨6,0⟩,-2⟩,
   ⟨241803561728,⟨6,0⟩,2⟩,
   ⟨243783913472,⟨2804,0⟩,-2⟩,
   ⟨258831981568,⟨6,4⟩,2⟩]

def part4b0a96 : List Term :=
  [⟨258831981568,⟨34,0⟩,2⟩,
   ⟨269049033472,⟨6,0⟩,2⟩,
   ⟨300299681792,⟨90,0⟩,-2⟩,
   ⟨308365582336,⟨181,0⟩,2⟩,
   ⟨330081468416,⟨181,4⟩,2⟩,
   ⟨330081468416,⟨909,0⟩,2⟩,
   ⟨340549107712,⟨2804,0⟩,2⟩,
   ⟨342209871872,⟨164,0⟩,-2⟩,
   ⟨343111000064,⟨181,0⟩,2⟩,
   ⟨402892193792,⟨6,0⟩,2⟩,
   ⟨413713678336,⟨13,0⟩,-2⟩,
   ⟨415992876032,⟨16,6⟩,2⟩,
   ⟨415992876032,⟨118,0⟩,2⟩,
   ⟨428378472448,⟨16,6⟩,-2⟩,
   ⟨428378472448,⟨118,0⟩,-2⟩,
   ⟨442848444416,⟨13,4⟩,-2⟩,
   ⟨442848444416,⟨69,0⟩,-2⟩,
   ⟨460329304064,⟨13,0⟩,-2⟩,
   ⟨634340900864,⟨90,16⟩,-2⟩,
   ⟨651378982912,⟨181,16⟩,2⟩,
   ⟨697250742272,⟨181,84⟩,2⟩,
   ⟨697250742272,⟨909,16⟩,2⟩,
   ⟨724773797888,⟨181,16⟩,2⟩,
   ⟨737874786304,⟨90,0⟩,2⟩,
   ⟨789837799424,⟨90,4⟩,2⟩,
   ⟨789837799424,⟨454,0⟩,2⟩,
   ⟨821015607296,⟨90,0⟩,2⟩,
   ⟨989957730304,⟨6,0⟩,-2⟩,
   ⟨1059673063424,⟨6,4⟩,-2⟩,
   ⟨1059673063424,⟨34,0⟩,-2⟩,
   ⟨1101502263296,⟨6,0⟩,-2⟩,
   ⟨1558656851968,⟨90,16⟩,2⟩]

def part4b0a128 : List Term :=
  [⟨1668421419008,⟨90,84⟩,2⟩,
   ⟨1668421419008,⟨454,16⟩,2⟩,
   ⟨1734280159232,⟨90,16⟩,2⟩,
   ⟨1943578092544,⟨6,0⟩,-2⟩,
   ⟨1995781636352,⟨13,0⟩,2⟩,
   ⟨2055203196928,⟨13,0⟩,-2⟩,
   ⟨4775620344128,⟨6,0⟩,2⟩,
   ⟨4917807649792,⟨6,0⟩,-2⟩,
   ⟨5930918715392,⟨90,0⟩,-2⟩,
   ⟨6090220251136,⟨181,0⟩,2⟩,
   ⟨6271547899904,⟨181,0⟩,-2⟩,
   ⟨7957120827392,⟨6,0⟩,2⟩,
   ⟨8170845147136,⟨13,0⟩,-2⟩,
   ⟨8414120443904,⟨13,0⟩,2⟩,
   ⟨12528232792064,⟨90,16⟩,-2⟩,
   ⟨12864734912512,⟨181,16⟩,2⟩,
   ⟨13247764103168,⟨181,16⟩,-2⟩,
   ⟨14573027029504,⟨90,0⟩,2⟩,
   ⟨15006918189056,⟨90,0⟩,-2⟩,
   ⟨19551665173504,⟨6,0⟩,-2⟩,
   ⟨20133788205056,⟨6,0⟩,2⟩,
   ⟨30783472826368,⟨90,16⟩,2⟩,
   ⟨31700006961152,⟨90,16⟩,-2⟩]

def part4b0 : List Term :=
  part4b0a0 ++ part4b0a32 ++ part4b0a64 ++ part4b0a96 ++ part4b0a128

def part4b1a0 : List Term :=
  [⟨29016064,⟨13,2⟩,-2⟩,
   ⟨703639552,⟨13,2⟩,-2⟩,
   ⟨1054498816,⟨12,10⟩,-2⟩,
   ⟨1128759296,⟨54,12⟩,-2⟩,
   ⟨2147188736,⟨181,2⟩,-2⟩,
   ⟨2147188736,⟨181,32⟩,-4⟩,
   ⟨2677317632,⟨12,10⟩,-2⟩,
   ⟨6578512384,⟨12,10⟩,2⟩,
   ⟨7041787904,⟨54,12⟩,2⟩,
   ⟨28169408512,⟨4,0⟩,-4⟩,
   ⟨28681655296,⟨10,0⟩,-2⟩,
   ⟨30701490176,⟨4,0⟩,-4⟩,
   ⟨30701490176,⟨54,0⟩,-2⟩,
   ⟨40796585984,⟨181,164⟩,4⟩,
   ⟨49066164224,⟨14,13⟩,-2⟩,
   ⟨49561444352,⟨186,12⟩,2⟩,
   ⟨51002986496,⟨13,2⟩,-2⟩,
   ⟨53051686912,⟨934,12⟩,2⟩,
   ⟨53476605952,⟨14,13⟩,-2⟩,
   ⟨55587524608,⟨13,2⟩,-2⟩,
   ⟨55589187584,⟨16,0⟩,-4⟩,
   ⟨55589187584,⟨186,0⟩,-2⟩,
   ⟨59503919104,⟨16,4⟩,-4⟩,
   ⟨59503919104,⟨84,0⟩,-4⟩,
   ⟨59503919104,⟨934,0⟩,-2⟩,
   ⟨61852758016,⟨16,0⟩,-4⟩,
   ⟨72821230592,⟨10,0⟩,-2⟩,
   ⟨78032912384,⟨10,0⟩,-2⟩,
   ⟨83528187904,⟨4,0⟩,-4⟩,
   ⟨83528187904,⟨54,0⟩,-2⟩,
   ⟨100917870592,⟨560,181⟩,4⟩,
   ⟨101726175232,⟨10,0⟩,2⟩]

def part4b1a32 : List Term :=
  [⟨103645380608,⟨237,14⟩,-2⟩,
   ⟨103645380608,⟨254,13⟩,-2⟩,
   ⟨107736645632,⟨50,13⟩,-2⟩,
   ⟨107736645632,⟨237,2⟩,-2⟩,
   ⟨125833928704,⟨186,12⟩,2⟩,
   ⟨141138055168,⟨16,0⟩,-4⟩,
   ⟨141138055168,⟨186,0⟩,-2⟩,
   ⟨175735429888,⟨4,0⟩,4⟩,
   ⟨178931091904,⟨10,0⟩,2⟩,
   ⟨191531873024,⟨4,0⟩,4⟩,
   ⟨191531873024,⟨54,0⟩,2⟩,
   ⟨197160009728,⟨16,0⟩,4⟩,
   ⟨197160009728,⟨186,0⟩,2⟩,
   ⟨198121504768,⟨10,0⟩,-2⟩,
   ⟨245490126848,⟨4,0⟩,-4⟩,
   ⟨249954243584,⟨10,0⟩,-2⟩,
   ⟨267556655104,⟨4,0⟩,-4⟩,
   ⟨267556655104,⟨54,0⟩,-2⟩,
   ⟨309190082048,⟨186,12⟩,-2⟩,
   ⟨330964031488,⟨934,12⟩,-2⟩,
   ⟨346794281216,⟨16,0⟩,4⟩,
   ⟨346794281216,⟨186,0⟩,2⟩,
   ⟨371216413696,⟨16,4⟩,4⟩,
   ⟨371216413696,⟨84,0⟩,4⟩,
   ⟨371216413696,⟨934,0⟩,2⟩,
   ⟨385869693184,⟨16,0⟩,4⟩,
   ⟨484447399936,⟨16,0⟩,-4⟩,
   ⟨484447399936,⟨186,0⟩,-2⟩,
   ⟨486809916416,⟨10,0⟩,2⟩,
   ⟨518563414016,⟨16,4⟩,-4⟩,
   ⟨518563414016,⟨84,0⟩,-4⟩,
   ⟨518563414016,⟨934,0⟩,-2⟩]

def part4b1a64 : List Term :=
  [⟨521092304896,⟨4,0⟩,4⟩,
   ⟨521092304896,⟨54,0⟩,2⟩,
   ⟨539033022464,⟨16,0⟩,-4⟩,
   ⟨683108156416,⟨4,0⟩,-4⟩,
   ⟨1097886454784,⟨16,0⟩,-4⟩,
   ⟨1130574462976,⟨16,0⟩,4⟩,
   ⟨1189854482432,⟨14,13⟩,-2⟩,
   ⟨1236822422528,⟨13,2⟩,-2⟩,
   ⟨1858502180864,⟨4,0⟩,-4⟩,
   ⟨1917439541248,⟨2804,181⟩,-4⟩,
   ⟨2787476589568,⟨16,0⟩,-4⟩,
   ⟨2796684197888,⟨4,0⟩,4⟩,
   ⟨3630896152576,⟨181,14⟩,-2⟩,
   ⟨3774221000704,⟨181,2⟩,-2⟩,
   ⟨3893910192128,⟨16,0⟩,4⟩,
   ⟨4261584174784,⟨4,0⟩,4⟩,
   ⟨4871332888576,⟨14,13⟩,2⟩,
   ⟨5063622344704,⟨13,2⟩,2⟩,
   ⟨5953135576064,⟨4,0⟩,-4⟩,
   ⟨6849187054016,⟨16,0⟩,4⟩,
   ⟨7053111860224,⟨16,0⟩,-4⟩,
   ⟨7669758164992,⟨254,181⟩,-2⟩,
   ⟨7972511776768,⟨181,50⟩,-2⟩,
   ⟨9567836148736,⟨16,0⟩,-4⟩,
   ⟨9852704866304,⟨16,0⟩,4⟩,
   ⟨11594303783936,⟨4,0⟩,4⟩,
   ⟨17447171443712,⟨4,0⟩,-4⟩,
   ⟨24372480458752,⟨4,0⟩,4⟩]

def part4b1 : List Term :=
  part4b1a0 ++ part4b1a32 ++ part4b1a64

def part4b4a0 : List Term :=
  [⟨2379776,⟨1,0⟩,2⟩,
   ⟨4145152,⟨6,2⟩,2⟩,
   ⟨42241024,⟨1,0⟩,2⟩,
   ⟨57709568,⟨1,0⟩,2⟩,
   ⟨100519936,⟨6,2⟩,2⟩,
   ⟨150642688,⟨25,10⟩,2⟩,
   ⟨157007872,⟨1,0⟩,2⟩,
   ⟨161251328,⟨54,25⟩,2⟩,
   ⟨306741248,⟨90,2⟩,2⟩,
   ⟨306741248,⟨90,32⟩,2⟩,
   ⟨392747008,⟨12,10⟩,2⟩,
   ⟨420405248,⟨54,12⟩,2⟩,
   ⟨1024344832,⟨1,0⟩,2⟩,
   ⟨2786889728,⟨1,0⟩,2⟩,
   ⟨3759451136,⟨1,0⟩,2⟩,
   ⟨4024201216,⟨4,1⟩,2⟩,
   ⟨4024201216,⟨9,0⟩,2⟩,
   ⟨4097379328,⟨1,0⟩,2⟩,
   ⟨4097379328,⟨10,1⟩,2⟩,
   ⟨4183051264,⟨1,0⟩,2⟩,
   ⟨4385927168,⟨4,1⟩,2⟩,
   ⟨4385927168,⟨9,0⟩,2⟩,
   ⟨4385927168,⟨54,1⟩,2⟩,
   ⟨4559055872,⟨1,0⟩,2⟩,
   ⟨5828083712,⟨164,90⟩,-2⟩,
   ⟨7009452032,⟨14,6⟩,2⟩,
   ⟨7080206336,⟨186,25⟩,-2⟩,
   ⟨7286140928,⟨6,2⟩,2⟩,
   ⟨7578812416,⟨934,25⟩,-2⟩,
   ⟨7639515136,⟨14,6⟩,2⟩,
   ⟨7941074944,⟨6,2⟩,2⟩,
   ⟨7941312512,⟨16,1⟩,2⟩]

def part4b4a32 : List Term :=
  [⟨7941312512,⟨33,0⟩,2⟩,
   ⟨7941312512,⟨186,1⟩,2⟩,
   ⟨8500559872,⟨16,9⟩,2⟩,
   ⟨8500559872,⟨33,4⟩,2⟩,
   ⟨8500559872,⟨84,1⟩,2⟩,
   ⟨8500559872,⟨169,0⟩,2⟩,
   ⟨8500559872,⟨934,1⟩,2⟩,
   ⟨8836108288,⟨16,1⟩,2⟩,
   ⟨8836108288,⟨33,0⟩,2⟩,
   ⟨10491667456,⟨4,0⟩,4⟩,
   ⟨10682453248,⟨10,0⟩,2⟩,
   ⟨11147558912,⟨1,0⟩,2⟩,
   ⟨11147558912,⟨10,1⟩,2⟩,
   ⟨11434738688,⟨4,0⟩,4⟩,
   ⟨11434738688,⟨54,0⟩,2⟩,
   ⟨11932598272,⟨4,1⟩,2⟩,
   ⟨11932598272,⟨9,0⟩,2⟩,
   ⟨11932598272,⟨54,1⟩,2⟩,
   ⟨12403621888,⟨1,0⟩,2⟩,
   ⟨14416838656,⟨560,90⟩,-2⟩,
   ⟨14656126976,⟨4,0⟩,-4⟩,
   ⟨14806482944,⟨118,14⟩,2⟩,
   ⟨14806482944,⟨254,6⟩,2⟩,
   ⟨14922641408,⟨10,0⟩,-2⟩,
   ⟨15390949376,⟨50,6⟩,2⟩,
   ⟨15390949376,⟨118,2⟩,2⟩,
   ⟨15973531648,⟨4,0⟩,-4⟩,
   ⟨15973531648,⟨54,0⟩,-2⟩,
   ⟨18459109376,⟨186,12⟩,-2⟩,
   ⟨19759046656,⟨934,12⟩,-2⟩,
   ⟨20704136192,⟨16,0⟩,4⟩,
   ⟨20704136192,⟨186,0⟩,2⟩]

def part4b4a64 : List Term :=
  [⟨22162173952,⟨16,4⟩,4⟩,
   ⟨22162173952,⟨84,0⟩,4⟩,
   ⟨22162173952,⟨934,0⟩,2⟩,
   ⟨23036996608,⟨16,0⟩,4⟩,
   ⟨28922232832,⟨16,0⟩,-4⟩,
   ⟨28922232832,⟨186,0⟩,-2⟩,
   ⟨29063278592,⟨10,0⟩,2⟩,
   ⟨30959009792,⟨16,4⟩,-4⟩,
   ⟨30959009792,⟨84,0⟩,-4⟩,
   ⟨30959009792,⟨934,0⟩,-2⟩,
   ⟨31109988352,⟨4,0⟩,4⟩,
   ⟨31109988352,⟨54,0⟩,2⟩,
   ⟨32181075968,⟨16,0⟩,-4⟩,
   ⟨74249159936,⟨1,0⟩,2⟩,
   ⟨76459823104,⟨1,0⟩,-2⟩,
   ⟨80923241728,⟨1,0⟩,2⟩,
   ⟨83332616192,⟨1,0⟩,-2⟩,
   ⟨91166690048,⟨1,0⟩,2⟩,
   ⟨97586879488,⟨4,1⟩,2⟩,
   ⟨97586879488,⟨9,0⟩,2⟩,
   ⟨101438993152,⟨1,0⟩,2⟩,
   ⟨156840922112,⟨16,1⟩,2⟩,
   ⟨156840922112,⟨33,0⟩,2⟩,
   ⟨161510637568,⟨16,1⟩,-2⟩,
   ⟨161510637568,⟨33,0⟩,-2⟩,
   ⟨169979211776,⟨14,6⟩,2⟩,
   ⟨176688917504,⟨6,2⟩,2⟩,
   ⟨220164288512,⟨1,0⟩,2⟩,
   ⟨226719367168,⟨1,0⟩,-2⟩,
   ⟨248033185792,⟨1,0⟩,2⟩,
   ⟨254422935808,⟨4,0⟩,4⟩,
   ⟨265500311552,⟨4,1⟩,2⟩]

def part4b4a96 : List Term :=
  [⟨265500311552,⟨9,0⟩,2⟩,
   ⟨273919934464,⟨2804,90⟩,2⟩,
   ⟨275980587008,⟨1,0⟩,2⟩,
   ⟨355411079168,⟨4,0⟩,-4⟩,
   ⟨373241688064,⟨1,0⟩,-2⟩,
   ⟨399526313984,⟨4,1⟩,-2⟩,
   ⟨399526313984,⟨9,0⟩,-2⟩,
   ⟨408906689792,⟨16,0⟩,4⟩,
   ⟨415297089536,⟨1,0⟩,-2⟩,
   ⟨421081305088,⟨16,0⟩,-4⟩,
   ⟨518699450368,⟨90,14⟩,2⟩,
   ⟨539174428672,⟨90,2⟩,2⟩,
   ⟨571214098432,⟨16,0⟩,-4⟩,
   ⟨588221186048,⟨16,0⟩,4⟩,
   ⟨692197240832,⟨4,0⟩,4⟩,
   ⟨695904698368,⟨14,6⟩,-2⟩,
   ⟨723374620672,⟨6,2⟩,-2⟩,
   ⟨1041622175744,⟨4,0⟩,-4⟩,
   ⟨1095679737856,⟨254,90⟩,2⟩,
   ⟨1138930253824,⟨90,50⟩,2⟩,
   ⟨1455073460224,⟨4,0⟩,4⟩,
   ⟨1800542128448,⟨1,0⟩,2⟩,
   ⟨1854150710272,⟨1,0⟩,-2⟩,
   ⟨4898655419392,⟨1,0⟩,2⟩,
   ⟨5044505919488,⟨1,0⟩,-2⟩,
   ⟨7371523339264,⟨1,0⟩,-2⟩,
   ⟨7590999965696,⟨1,0⟩,2⟩]

def part4b4 : List Term :=
  part4b4a0 ++ part4b4a32 ++ part4b4a64 ++ part4b4a96

def part4b6a0 : List Term :=
  [⟨2379776,⟨1,0⟩,2⟩,
   ⟨42241024,⟨1,0⟩,2⟩,
   ⟨57709568,⟨1,0⟩,2⟩,
   ⟨146702336,⟨12,10⟩,-2⟩,
   ⟨150642688,⟨21,12⟩,2⟩,
   ⟨157007872,⟨1,0⟩,2⟩,
   ⟨161251328,⟨109,12⟩,2⟩,
   ⟨306741248,⟨90,32⟩,2⟩,
   ⟨360466432,⟨12,10⟩,2⟩,
   ⟨385851392,⟨54,12⟩,2⟩,
   ⟨1024344832,⟨1,0⟩,2⟩,
   ⟨2786889728,⟨1,0⟩,2⟩,
   ⟨3759451136,⟨1,0⟩,2⟩,
   ⟨3990204416,⟨10,0⟩,-2⟩,
   ⟨4024201216,⟨4,1⟩,2⟩,
   ⟨4024201216,⟨9,0⟩,2⟩,
   ⟨4097379328,⟨1,0⟩,2⟩,
   ⟨4097379328,⟨21,0⟩,2⟩,
   ⟨4183051264,⟨1,0⟩,2⟩,
   ⟨4385927168,⟨4,1⟩,2⟩,
   ⟨4385927168,⟨9,0⟩,2⟩,
   ⟨4385927168,⟨109,0⟩,2⟩,
   ⟨4559055872,⟨1,0⟩,2⟩,
   ⟨5828083712,⟨164,90⟩,-2⟩,
   ⟨6895009792,⟨186,12⟩,2⟩,
   ⟨7080206336,⟨373,12⟩,-2⟩,
   ⟨7578812416,⟨1869,12⟩,-2⟩,
   ⟨7733592064,⟨16,0⟩,-4⟩,
   ⟨7733592064,⟨186,0⟩,-2⟩,
   ⟨7941312512,⟨16,1⟩,2⟩,
   ⟨7941312512,⟨33,0⟩,2⟩,
   ⟨7941312512,⟨373,0⟩,2⟩]

def part4b6a32 : List Term :=
  [⟨8500559872,⟨16,9⟩,2⟩,
   ⟨8500559872,⟨33,4⟩,2⟩,
   ⟨8500559872,⟨84,1⟩,2⟩,
   ⟨8500559872,⟨169,0⟩,2⟩,
   ⟨8500559872,⟨1869,0⟩,2⟩,
   ⟨8836108288,⟨16,1⟩,2⟩,
   ⟨8836108288,⟨33,0⟩,2⟩,
   ⟨9629338624,⟨4,0⟩,4⟩,
   ⟨9804443392,⟨10,0⟩,2⟩,
   ⟨10494897152,⟨4,0⟩,4⟩,
   ⟨10494897152,⟨54,0⟩,2⟩,
   ⟨10855972864,⟨10,0⟩,-2⟩,
   ⟨11147558912,⟨1,0⟩,2⟩,
   ⟨11147558912,⟨21,0⟩,2⟩,
   ⟨11932598272,⟨4,1⟩,2⟩,
   ⟨11932598272,⟨9,0⟩,2⟩,
   ⟨11932598272,⟨109,0⟩,2⟩,
   ⟨12403621888,⟨1,0⟩,2⟩,
   ⟨14416838656,⟨560,90⟩,-2⟩,
   ⟨16941922304,⟨186,12⟩,-2⟩,
   ⟨18135015424,⟨934,12⟩,-2⟩,
   ⟨19002426368,⟨16,0⟩,4⟩,
   ⟨19002426368,⟨186,0⟩,2⟩,
   ⟨20340625408,⟨16,4⟩,4⟩,
   ⟨20340625408,⟨84,0⟩,4⟩,
   ⟨20340625408,⟨934,0⟩,2⟩,
   ⟨21143544832,⟨16,0⟩,4⟩,
   ⟨26674515968,⟨10,0⟩,2⟩,
   ⟨28553003008,⟨4,0⟩,4⟩,
   ⟨28553003008,⟨54,0⟩,2⟩,
   ⟨74249159936,⟨1,0⟩,2⟩,
   ⟨76459823104,⟨1,0⟩,-2⟩]

def part4b6a64 : List Term :=
  [⟨80923241728,⟨1,0⟩,2⟩,
   ⟨83332616192,⟨1,0⟩,-2⟩,
   ⟨91166690048,⟨1,0⟩,2⟩,
   ⟨97586879488,⟨4,1⟩,2⟩,
   ⟨97586879488,⟨9,0⟩,2⟩,
   ⟨101438993152,⟨1,0⟩,2⟩,
   ⟨152738443264,⟨16,0⟩,-4⟩,
   ⟨156840922112,⟨16,1⟩,2⟩,
   ⟨156840922112,⟨33,0⟩,2⟩,
   ⟨161510637568,⟨16,1⟩,-2⟩,
   ⟨161510637568,⟨33,0⟩,-2⟩,
   ⟨220164288512,⟨1,0⟩,2⟩,
   ⟨226719367168,⟨1,0⟩,-2⟩,
   ⟨233511461632,⟨4,0⟩,4⟩,
   ⟨248033185792,⟨1,0⟩,2⟩,
   ⟨265500311552,⟨4,1⟩,2⟩,
   ⟨265500311552,⟨9,0⟩,2⟩,
   ⟨273919934464,⟨2804,90⟩,2⟩,
   ⟨275980587008,⟨1,0⟩,2⟩,
   ⟨373241688064,⟨1,0⟩,-2⟩,
   ⟨375297920768,⟨16,0⟩,4⟩,
   ⟨386471882752,⟨16,0⟩,-4⟩,
   ⟨399526313984,⟨4,1⟩,-2⟩,
   ⟨399526313984,⟨9,0⟩,-2⟩,
   ⟨415297089536,⟨1,0⟩,-2⟩,
   ⟨635304316928,⟨4,0⟩,4⟩,
   ⟨956009394176,⟨4,0⟩,-4⟩,
   ⟨1800542128448,⟨1,0⟩,2⟩,
   ⟨1854150710272,⟨1,0⟩,-2⟩,
   ⟨4898655419392,⟨1,0⟩,2⟩,
   ⟨5044505919488,⟨1,0⟩,-2⟩,
   ⟨7371523339264,⟨1,0⟩,-2⟩]

def part4b6a96 : List Term :=
  [⟨7590999965696,⟨1,0⟩,2⟩]

def part4b6 : List Term :=
  part4b6a0 ++ part4b6a32 ++ part4b6a64 ++ part4b6a96

def pieces4 : Fin 11 → List Term := ![part4b0, part4b1, [], [], part4b4, [], part4b6, [], [], [], []]

def pieces : Fin 12 → Fin 11 → List Term := ![pieces0, pieces1, pieces2, fun _ => [], pieces4, fun _ => [], fun _ => [], fun _ => [], fun _ => [], fun _ => [], fun _ => [], fun _ => []]

end ForkFlux

namespace ForkFlux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part0b0_ok : owns (subpivot 0 0) part0b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part0b4_ok : owns (subpivot 0 4) part0b4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part0b6_ok : owns (subpivot 0 6) part0b6 = true := by decide +kernel

lemma pieces0_ok (i : Fin 11) : owns (subpivot 0 i) (pieces0 i) = true := by
  fin_cases i
  · exact part0b0_ok
  · rfl
  · rfl
  · rfl
  · exact part0b4_ok
  · rfl
  · exact part0b6_ok
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1b0_ok : owns (subpivot 1 0) part1b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1b4_ok : owns (subpivot 1 4) part1b4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1b6_ok : owns (subpivot 1 6) part1b6 = true := by decide +kernel

lemma pieces1_ok (i : Fin 11) : owns (subpivot 1 i) (pieces1 i) = true := by
  fin_cases i
  · exact part1b0_ok
  · rfl
  · rfl
  · rfl
  · exact part1b4_ok
  · rfl
  · exact part1b6_ok
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part2b0_ok : owns (subpivot 2 0) part2b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part2b1_ok : owns (subpivot 2 1) part2b1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part2b4_ok : owns (subpivot 2 4) part2b4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part2b6_ok : owns (subpivot 2 6) part2b6 = true := by decide +kernel

lemma pieces2_ok (i : Fin 11) : owns (subpivot 2 i) (pieces2 i) = true := by
  fin_cases i
  · exact part2b0_ok
  · exact part2b1_ok
  · rfl
  · rfl
  · exact part2b4_ok
  · rfl
  · exact part2b6_ok
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part4b0_ok : owns (subpivot 4 0) part4b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part4b1_ok : owns (subpivot 4 1) part4b1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part4b4_ok : owns (subpivot 4 4) part4b4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part4b6_ok : owns (subpivot 4 6) part4b6 = true := by decide +kernel

lemma pieces4_ok (i : Fin 11) : owns (subpivot 4 i) (pieces4 i) = true := by
  fin_cases i
  · exact part4b0_ok
  · exact part4b1_ok
  · rfl
  · rfl
  · exact part4b4_ok
  · rfl
  · exact part4b6_ok
  · rfl
  · rfl
  · rfl
  · rfl

lemma pieces_ok (j : Fin 12) (i : Fin 11) : owns (subpivot j i) (pieces j i) = true := by
  fin_cases j
  · exact pieces0_ok i
  · exact pieces1_ok i
  · exact pieces2_ok i
  · rfl
  · exact pieces4_ok i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end ForkFlux

namespace ForkFlux

def chargesAll : Batch :=
  (.node (.node (.node (.node slice0 slice1) (.node slice2 slice3)) (.node (.node slice4 slice5) (.node slice6 slice7))) (.node (.node (.node slice8 slice9) (.node slice10 slice11)) (.node (.node slice12 slice13) (.node slice14 slice15))))

def chords : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 890368 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1813504 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 214016 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 10684416 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 17807360 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 39176192 ⟨16,12⟩ ⟨10,0⟩ 8])
    (.leaf [.split2 46299136 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 67667968 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 1742848 ⟨0,10⟩ ⟨90,0⟩ 4,
      .split2 81913856 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 3561472 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 4280320 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 123318272 ⟨6,2⟩ ⟨1,0⟩ 4]))
    (.branch
    (.leaf [.split2 5992448 ⟨0,14⟩ ⟨1,10⟩ 4,
      .split2 137826304 ⟨6,164⟩ ⟨1,0⟩ 4,
      .split2 137826304 ⟨6,14⟩ ⟨1,0⟩ 4,
      .split2 7254016 ⟨6,0⟩ ⟨1,2⟩ 8,
      .split2 7254016 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 224874496 ⟨6,2⟩ ⟨1,0⟩ 4])
    (.leaf [.split2 297414656 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 311922688 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 19689472 ⟨54,0⟩ ⟨2,0⟩ 4,
      .split2 19689472 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 24825856 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 26537984 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 36810752 ⟨10,0⟩ ⟨14,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 40235008 ⟨4,0⟩ ⟨560,0⟩ 4,
      .split2 1036288 ⟨10,0⟩ ⟨2,6⟩ 4,
      .split2 470114304 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 555589632 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 812015616 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 20914176 ⟨12,0⟩ ⟨6,10⟩ 4])
    (.leaf [.split2 982966272 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 42737664 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 783523840 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 925982720 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1353359360 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 71229440 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 479359885312 ⟨0,4⟩ ⟨181,560⟩ 4]))
    (.branch
    (.leaf [.split2 536797184 ⟨12,0⟩ ⟨13,32⟩ 4,
      .split2 536797184 ⟨0,2⟩ ⟨181,0⟩ 4,
      .split2 48799744 ⟨0,10⟩ ⟨181,0⟩ 4,
      .split2 99721216 ⟨0,186⟩ ⟨25,0⟩ 4,
      .split2 99721216 ⟨186,0⟩ ⟨1,12⟩ 4,
      .split2 2037161984 ⟨16,12⟩ ⟨10,0⟩ 4])
    (.leaf [.split2 1457020928 ⟨4,0⟩ ⟨32,90⟩ 4,
      .split2 63348736 ⟨4,0⟩ ⟨32,12⟩ 4,
      .split2 2977390592 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 76685312 ⟨12,0⟩ ⟨6,10⟩ 8,
      .split2 3604209664 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 3604209664 ⟨186,90⟩ ⟨2,0⟩ 4,
      .split2 156704768 ⟨16,12⟩ ⟨10,0⟩ 8]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 156704768 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 156704768 ⟨16,12⟩ ⟨32,0⟩ 4,
      .split2 90628096 ⟨0,10⟩ ⟨90,0⟩ 4,
      .split2 4259520512 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 185196544 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 132456448 ⟨0,90⟩ ⟨54,0⟩ 4])
    (.leaf [.split2 6225453056 ⟨10,12⟩ ⟨84,0⟩ 4,
      .split2 270671872 ⟨16,0⟩ ⟨54,12⟩ 8,
      .split2 327655424 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 755032064 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 393789440 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 496517120 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 530759680 ⟨10,0⟩ ⟨14,0⟩ 4]))
    (.branch
    (.leaf [.split2 736215040 ⟨4,0⟩ ⟨32,0⟩ 4,
      .split2 804700160 ⟨4,0⟩ ⟨560,0⟩ 4,
      .split2 493273088 ⟨6,0⟩ ⟨1,2⟩ 4,
      .split2 493273088 ⟨0,2⟩ ⟨13,0⟩ 4,
      .split2 15291465728 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 20224196608 ⟨6,2⟩ ⟨1,0⟩ 4])
    (.leaf [.split2 21210742784 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 551305216 ⟨0,54⟩ ⟨1,2⟩ 4,
      .split2 551305216 ⟨6,54⟩ ⟨1,2⟩ 4,
      .split2 551305216 ⟨6,14⟩ ⟨1,10⟩ 4,
      .split2 551305216 ⟨6,0⟩ ⟨1,14⟩ 4,
      .split2 551305216 ⟨6,14⟩ ⟨1,0⟩ 4,
      .split2 17090461696 ⟨6,164⟩ ⟨1,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 17090461696 ⟨6,4⟩ ⟨1,2⟩ 4,
      .split2 22603513856 ⟨6,4⟩ ⟨1,2⟩ 4,
      .split2 23706124288 ⟨0,4⟩ ⟨13,32⟩ 4,
      .split2 23706124288 ⟨6,14⟩ ⟨1,0⟩ 4,
      .split2 25911345152 ⟨6,186⟩ ⟨1,14⟩ 4,
      .split2 695123968 ⟨0,54⟩ ⟨1,2⟩ 4])
    (.leaf [.split2 743063552 ⟨0,4⟩ ⟨1,32⟩ 4,
      .split2 1030701056 ⟨0,14⟩ ⟨1,10⟩ 4,
      .split2 1126580224 ⟨0,934⟩ ⟨1,2⟩ 4,
      .split2 29016064 ⟨0,2⟩ ⟨13,0⟩ 4,
      .split2 899497984 ⟨6,0⟩ ⟨1,2⟩ 4,
      .split2 899497984 ⟨0,2⟩ ⟨13,0⟩ 4,
      .split2 36879417344 ⟨6,2⟩ ⟨1,0⟩ 4]))
    (.branch
    (.leaf [.split2 1189658624 ⟨0,2⟩ ⟨13,0⟩ 4,
      .split2 1247690752 ⟨6,0⟩ ⟨1,2⟩ 4,
      .split2 1247690752 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 1363755008 ⟨6,50⟩ ⟨1,0⟩ 4,
      .split2 1363755008 ⟨118,2⟩ ⟨1,0⟩ 4,
      .split2 1769979904 ⟨6,2⟩ ⟨1,0⟩ 4])
    (.leaf [.split2 2283978752 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 2441494528 ⟨54,0⟩ ⟨2,0⟩ 4,
      .split2 2441494528 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 3386589184 ⟨10,0⟩ ⟨14,0⟩ 8,
      .split2 3701620736 ⟨4,0⟩ ⟨560,0⟩ 4,
      .split2 3701620736 ⟨934,0⟩ ⟨2,0⟩ 4,
      .split2 3078406144 ⟨4,0⟩ ⟨32,0⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 4270047232 ⟨4,0⟩ ⟨32,0⟩ 4,
      .split2 4667260928 ⟨4,0⟩ ⟨560,0⟩ 4,
      .split2 4687806464 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 128499712 ⟨0,6⟩ ⟨32,0⟩ 4,
      .split2 178241536 ⟨10,6⟩ ⟨2,0⟩ 4,
      .split2 194822144 ⟨186,0⟩ ⟨2,6⟩ 4])
    (.leaf [.split2 920223744 ⟨12,0⟩ ⟨6,10⟩ 4,
      .split2 43250515968 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1880457216 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1087537152 ⟨12,0⟩ ⟨6,10⟩ 4,
      .split2 51114246144 ⟨16,0⟩ ⟨10,12⟩ 4,
      .split2 2222358528 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1589477376 ⟨0,90⟩ ⟨54,0⟩ 4]))
    (.branch
    (.leaf [.split2 74705436672 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 3248062464 ⟨16,0⟩ ⟨54,12⟩ 4,
      .split2 40743239680 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1266974720 ⟨10,12⟩ ⟨14,0⟩ 4,
      .split2 59547811840 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 3134095360 ⟨16,12⟩ ⟨10,0⟩ 4])
    (.leaf [.split2 3134095360 ⟨16,0⟩ ⟨32,12⟩ 4,
      .split2 3703930880 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 5413437440 ⟨16,0⟩ ⟨54,12⟩ 4,
      .split2 36502208512 ⟨0,2⟩ ⟨181,0⟩ 4,
      .split2 40796585984 ⟨0,14⟩ ⟨181,0⟩ 4,
      .split2 1917439541248 ⟨0,4⟩ ⟨181,560⟩ 12,
      .split2 1917439541248 ⟨0,14⟩ ⟨181,186⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 1773764608 ⟨0,4⟩ ⟨25,32⟩ 4,
      .split2 2147188736 ⟨12,0⟩ ⟨13,32⟩ 4,
      .split2 2147188736 ⟨90,0⟩ ⟨1,32⟩ 4,
      .split2 2147188736 ⟨12,2⟩ ⟨13,0⟩ 4,
      .split2 2147188736 ⟨12,0⟩ ⟨13,10⟩ 4,
      .split2 88034738176 ⟨90,0⟩ ⟨1,2⟩ 4])
    (.leaf [.split2 100917870592 ⟨0,2⟩ ⟨181,16⟩ 4,
      .split2 4387733504 ⟨0,186⟩ ⟨25,2⟩ 4,
      .split2 4387733504 ⟨0,16⟩ ⟨25,10⟩ 4,
      .split2 4387733504 ⟨186,0⟩ ⟨1,12⟩ 4,
      .split2 2537586688 ⟨0,10⟩ ⟨181,0⟩ 4,
      .split2 5185503232 ⟨0,186⟩ ⟨25,0⟩ 4,
      .split2 5185503232 ⟨186,0⟩ ⟨1,12⟩ 4]))
    (.branch
    (.leaf [.split2 3708780544 ⟨0,54⟩ ⟨181,0⟩ 4,
      .split2 7578812416 ⟨0,16⟩ ⟨25,54⟩ 4,
      .split2 7578812416 ⟨16,0⟩ ⟨109,12⟩ 4,
      .split2 3987636224 ⟨12,0⟩ ⟨6,10⟩ 4,
      .split2 187418902528 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 8148647936 ⟨16,12⟩ ⟨10,0⟩ 4])
    (.leaf [.split2 5828083712 ⟨0,38⟩ ⟨164,6⟩ 4,
      .split2 5828083712 ⟨4,0⟩ ⟨32,90⟩ 4,
      .split2 5828083712 ⟨4,6⟩ ⟨32,12⟩ 4,
      .split2 5828083712 ⟨10,12⟩ ⟨14,0⟩ 4,
      .split2 273919934464 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 11909562368 ⟨16,0⟩ ⟨54,12⟩ 4,
      .split2 14416838656 ⟨16,12⟩ ⟨10,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 14416838656 ⟨186,0⟩ ⟨2,90⟩ 4,
      .split2 14416838656 ⟨186,90⟩ ⟨2,0⟩ 4,
      .split2 14416838656 ⟨16,12⟩ ⟨32,0⟩ 4,
      .split2 33221410816 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 17038082048 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 39261667328 ⟨16,12⟩ ⟨10,0⟩ 4])
    (.leaf [.split2 24901812224 ⟨16,0⟩ ⟨54,12⟩ 4,
      .split2 57382436864 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 48829890560 ⟨4,0⟩ ⟨32,0⟩ 4,
      .split2 67731783680 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 74032414720 ⟨4,0⟩ ⟨560,0⟩ 4,
      .split2 61568122880 ⟨10,0⟩ ⟨14,0⟩ 4,
      .split2 85400944640 ⟨4,0⟩ ⟨32,0⟩ 4]))
    (.branch
    (.leaf [.split2 93345218560 ⟨4,0⟩ ⟨560,0⟩ 4,
      .split2 93756129280 ⟨4,0⟩ ⟨32,0⟩ 4,
      .split2 61165862912 ⟨6,0⟩ ⟨1,2⟩ 4,
      .split2 2507800379392 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 80896786432 ⟨6,0⟩ ⟨1,2⟩ 4,
      .split2 84842971136 ⟨6,0⟩ ⟨1,2⟩ 4])
    (.leaf [.split2 92735340544 ⟨6,50⟩ ⟨1,0⟩ 4,
      .split2 92735340544 ⟨16,2⟩ ⟨13,0⟩ 4,
      .split2 120358633472 ⟨6,2⟩ ⟨1,0⟩ 4,
      .split2 68361846784 ⟨0,4⟩ ⟨1,32⟩ 4,
      .split2 68361846784 ⟨6,54⟩ ⟨1,2⟩ 4,
      .split2 68361846784 ⟨6,14⟩ ⟨1,10⟩ 4,
      .split2 68361846784 ⟨6,0⟩ ⟨1,14⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 2802835718144 ⟨0,14⟩ ⟨13,0⟩ 4,
      .split2 90414055424 ⟨0,14⟩ ⟨13,0⟩ 4,
      .split2 94824497152 ⟨0,34⟩ ⟨13,32⟩ 4,
      .split2 94824497152 ⟨6,4⟩ ⟨1,32⟩ 4,
      .split2 94824497152 ⟨6,14⟩ ⟨1,10⟩ 4,
      .split2 94824497152 ⟨6,164⟩ ⟨21,0⟩ 4])
    (.leaf [.split2 103645380608 ⟨0,4⟩ ⟨1,560⟩ 4,
      .split2 103645380608 ⟨6,2804⟩ ⟨1,0⟩ 4,
      .split2 103645380608 ⟨0,4⟩ ⟨13,560⟩ 4,
      .split2 103645380608 ⟨0,14⟩ ⟨13,16⟩ 4,
      .split2 103645380608 ⟨118,14⟩ ⟨1,0⟩ 4,
      .split2 134518472704 ⟨6,14⟩ ⟨1,0⟩ 4,
      .split2 86195372032 ⟨0,4⟩ ⟨1,32⟩ 4]))
    (.branch
    (.leaf [.split2 119561322496 ⟨0,4⟩ ⟨1,32⟩ 4,
      .split2 130683305984 ⟨0,934⟩ ⟨1,2⟩ 4,
      .split2 131258580992 ⟨0,54⟩ ⟨1,2⟩ 4,
      .split2 283213365248 ⟨4,0⟩ ⟨32,0⟩ 4,
      .split2 392844345344 ⟨4,0⟩ ⟨32,0⟩ 4,
      .split2 429388005376 ⟨934,0⟩ ⟨2,0⟩ 4])
    (.leaf [.split2 431278194688 ⟨54,0⟩ ⟨2,0⟩ 4,
      .split2 5986362195968 ⟨0,2⟩ ⟨181,0⟩ 4,
      .split2 6862415200256 ⟨90,50⟩ ⟨1,0⟩ 4,
      .split2 6690640101376 ⟨0,14⟩ ⟨181,0⟩ 4,
      .split2 7669758164992 ⟨90,934⟩ ⟨1,2⟩ 4,
      .split2 7669758164992 ⟨0,4⟩ ⟨181,560⟩ 4,
      .split2 7669758164992 ⟨90,254⟩ ⟨1,0⟩ 4]))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem arithmetic : balance (groups pieces) chargesAll chords = true := by decide +kernel

end ForkFlux

namespace ForkFlux

theorem scalar {f : ℕ → ℝ} (hv : Valid f) (hl : law f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  apply using_second _ pieces_ok arithmetic hv hl g
  exact (combine (combine (combine (combine (cleared_ok check0) (cleared_ok check1)) (combine (cleared_ok check2) (cleared_ok check3))) (combine (combine (cleared_ok check4) (cleared_ok check5)) (combine (cleared_ok check6) (cleared_ok check7)))) (combine (combine (combine (cleared_ok check8) (cleared_ok check9)) (combine (cleared_ok check10) (cleared_ok check11))) (combine (combine (cleared_ok check12) (cleared_ok check13)) (combine (cleared_ok check14) (cleared_ok check15)))))

end ForkFlux

namespace ForkFlux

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
  | 67 => 1 + v 0 * (v 0 * v 1) + v 0 * (v 0 * v 4)
  | 71 => 1 + v 0 * (v 0 * v 4) + v 0 * (v 0 * v 5)
  | 73 => 1 + v 0 * (v 0 * v 2) + v 0 * (v 0 * v 8)
  | 79 => 1 + v 0 * (v 0 * v 6)
  | 83 => 1 + v 0 * (v 0 * v 8) + v 0 * (v 0 * v 9)
  | 89 => 1 + v 0 * (v 0 * v 12)
  | 97 => 1 + v 0 * (v 0 * v 10) + v 0 * (v 0 * v 13)
  | _ => 0

def phaseAt (θ : Fin 7 → ℝ) : ℕ → ℝ
  | 2 => θ 0
  | 3 => θ 1
  | 5 => θ 2
  | 7 => θ 3
  | 11 => θ 4
  | 13 => θ 5
  | 17 => θ 6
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
lemma z2 (θ : Fin 7 → ℝ) : argF (phaseAt θ) 2 = θ 0 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z3 (θ : Fin 7 → ℝ) : argF (phaseAt θ) 3 = θ 1 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z5 (θ : Fin 7 → ℝ) : argF (phaseAt θ) 5 = θ 2 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z7 (θ : Fin 7 → ℝ) : argF (phaseAt θ) 7 = θ 3 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z11 (θ : Fin 7 → ℝ) : argF (phaseAt θ) 11 = θ 4 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z13 (θ : Fin 7 → ℝ) : argF (phaseAt θ) 13 = θ 5 := by
  rw [arg_prime _ _ (by decide) (by decide)]
  rfl
lemma z17 (θ : Fin 7 → ℝ) : argF (phaseAt θ) 17 = θ 6 := by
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

theorem admissible (v : Fin 18 → ℝ) (hp : ∀ i, 0 ≤ v i) (hu : ∀ i, i ≠ 0 → v i ≤ 1)
    (hs : v 3 ≤ 1/2)
    (ht : v 7 ≤ 1/2)
    (hU : v 14 ≤ 1/2)
    (hsq1 : (v 3)^2 ≤ v 1)
    (hsq2 : (v 3)^2 ≤ v 2)
    (_hsq5 : (v 7)^2 ≤ v 5)
    (hsq6 : (v 7)^2 ≤ v 6)
    (hsq9 : (v 11)^2 ≤ v 9)
    (hsq10 : (v 11)^2 ≤ v 10)
    (_hsq12 : (v 14)^2 ≤ v 12)
    (hsq13 : (v 14)^2 ≤ v 13)
    (he : v 1 * v 2 = v 15 + (v 3)^2)
    (hf : v 5 * v 6 = v 16 + (v 7)^2)
    (hg : v 12 * v 13 = v 17 + (v 14)^2)
    : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact le_rfl | repeat' first | apply add_nonneg | apply mul_nonneg | apply hp | exact zero_le_one
  · intro i
    rcases i with _|⟨_|i⟩
    · change mag (par v) (3*5) = mag (par v) 53 + mag (par v) (7*7)
      rw [mag_mul,mag_mul,a3,a5,a7,a53,← sq,he]
    · change mag (par v) (13*17) = mag (par v) 59 + mag (par v) (19*19)
      rw [mag_mul,mag_mul,a13,a17,a19,a59,← sq,hf]
    · change mag (par v) (41*43) = mag (par v) 61 + mag (par v) (47*47)
      rw [mag_mul,mag_mul,a41,a43,a47,a61,← sq,hg]
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · change ((2:ℕ):ℝ) * mag (par v) (7) ≤ mag (par v) 1
      rw [mag_one,a7]; push_cast; linarith only [hs]
    · change ((1:ℕ):ℝ) * mag (par v) (11) ≤ mag (par v) 1
      simpa [mag_one,a11] using hu 4 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (13) ≤ mag (par v) 1
      simpa [mag_one,a13] using hu 5 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (19) ≤ mag (par v) 1
      rw [mag_one,a19]; push_cast; linarith only [ht]
    · change ((1:ℕ):ℝ) * mag (par v) (23) ≤ mag (par v) 1
      simpa [mag_one,a23] using hu 8 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (29) ≤ mag (par v) 1
      simpa [mag_one,a29] using hu 9 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (41) ≤ mag (par v) 1
      simpa [mag_one,a41] using hu 12 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (47) ≤ mag (par v) 1
      rw [mag_one,a47]; push_cast; linarith only [hU]
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (3)
      rw [mag_mul,a7,a3,Nat.cast_one,one_mul,← sq]
      exact hsq1
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (5)
      rw [mag_mul,a7,a5,Nat.cast_one,one_mul,← sq]
      exact hsq2
    · change ((1:ℕ):ℝ) * mag (par v) (19*19) ≤ mag (par v) (17)
      rw [mag_mul,a19,a17,Nat.cast_one,one_mul,← sq]
      exact hsq6
    · change ((1:ℕ):ℝ) * mag (par v) (37*37) ≤ mag (par v) (29)
      rw [mag_mul,a37,a29,Nat.cast_one,one_mul,← sq]
      exact hsq9
    · change ((1:ℕ):ℝ) * mag (par v) (37*37) ≤ mag (par v) (31)
      rw [mag_mul,a37,a31,Nat.cast_one,one_mul,← sq]
      exact hsq10
    · change ((1:ℕ):ℝ) * mag (par v) (47*47) ≤ mag (par v) (43)
      rw [mag_mul,a47,a43,Nat.cast_one,one_mul,← sq]
      exact hsq13
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (3*5)
      rw [mag_mul,mag_mul,a7,a3,a5,Nat.cast_one,one_mul,← sq,he]
      exact le_add_of_nonneg_left (hp 15)
    · change ((1:ℕ):ℝ) * mag (par v) (19*19) ≤ mag (par v) (13*17)
      rw [mag_mul,mag_mul,a19,a13,a17,Nat.cast_one,one_mul,← sq,hf]
      exact le_add_of_nonneg_left (hp 16)
    · change ((1:ℕ):ℝ) * mag (par v) (47*47) ≤ mag (par v) (41*43)
      rw [mag_mul,mag_mul,a47,a41,a43,Nat.cast_one,one_mul,← sq,hg]
      exact le_add_of_nonneg_left (hp 17)

lemma a67 (v : Fin 18 → ℝ) : mag (par v) 67 = 1 + v 0 * (v 0 * v 1) + v 0 * (v 0 * v 4) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a71 (v : Fin 18 → ℝ) : mag (par v) 71 = 1 + v 0 * (v 0 * v 4) + v 0 * (v 0 * v 5) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a73 (v : Fin 18 → ℝ) : mag (par v) 73 = 1 + v 0 * (v 0 * v 2) + v 0 * (v 0 * v 8) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a79 (v : Fin 18 → ℝ) : mag (par v) 79 = 1 + v 0 * (v 0 * v 6) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a83 (v : Fin 18 → ℝ) : mag (par v) 83 = 1 + v 0 * (v 0 * v 8) + v 0 * (v 0 * v 9) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a89 (v : Fin 18 → ℝ) : mag (par v) 89 = 1 + v 0 * (v 0 * v 12) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a97 (v : Fin 18 → ℝ) : mag (par v) 97 = 1 + v 0 * (v 0 * v 10) + v 0 * (v 0 * v 13) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma diagonal_law (v : Fin 18 → ℝ) : law (par v) := by
  intro d
  unfold diag
  split
  · simp only [cost,mag_one,a67,e12,e44,add_zero,add_assoc]
  · simp only [cost,mag_one,a71,e44,e52,add_zero,add_assoc]
  · simp only [cost,mag_one,a73,e20,e92,add_zero,add_assoc]
  · simp only [cost,mag_one,a79,e68,add_zero]
  · simp only [cost,mag_one,a83,e92,e116,add_zero,add_assoc]
  · simp only [cost,mag_one,a89,e164,add_zero]
  · simp only [cost,mag_one,a97,e124,e172,add_zero,add_assoc]
  · simp [cost]

end ForkFlux

namespace ForkFlux
open Matrix
open scoped Matrix

def originalMatrix (v : Fin 18 → ℝ) (φ : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I
  let x:=I*(v 0:ℂ)
  let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ)
  let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I)
  let p i j s:=d i*E j s
  let y j s:=x*E j s
  !![1,x,x,0,x,0,0,0,0,0,0,0;
    x,1,0,0,0,x,0,x,0,0,0,0;
    x,0,1,0,0,0,x,0,x,0,0,0;
    0,0,0,1,x,0,0,0,0,0,x,x;
    x,0,0,x,1,0,0,0,0,x,0,0;
    0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;
    0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;
    0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;
    0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;
    0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));
    0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));
    0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13])
  M φ

def lhs : Fin 12 → ℂ := ![1,Complex.I,Complex.I,1,Complex.I,1,1,1,1,1,Complex.I,Complex.I]
def rhs : Fin 12 → ℂ := ![1,(-Complex.I),(-Complex.I),1,(-Complex.I),1,1,1,1,1,(-Complex.I),(-Complex.I)]

lemma inverse : (diagonal lhs)*(diagonal rhs) = 1 := by
  rw [diagonal_mul_diagonal]
  suffices h : (fun i => lhs i * rhs i) = fun _ => (1:ℂ) by
    rw [h,diagonal_one]
  funext i
  fin_cases i <;> norm_num [lhs,rhs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
lemma entries (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) :
    (Matrix.of fun i j => entryVal (par v) (phaseAt θ) (pathTable i j)) =
    (diagonal lhs) * (originalMatrix v θ * diagonal rhs) := by
  ext i j : 1
  rw [of_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((1)*1)
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((1)*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((1)*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((1)*1)
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((1)*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨67,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 1:ℝ):ℂ) + (((v 0)^2*v 4:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a67] <;> ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨2,0⟩,1⟩] = 1*(((((v 0)^2*v 4:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e44,z3] <;> ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨1,0⟩,-1⟩] = 1*((-((((v 0)^2*v 3:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 0:ℝ):ℂ)*Complex.I)))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e28,z2] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨0,2⟩,1⟩] = 1*(((((v 0)^2*v 4:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e44,z3] <;> ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨71,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 4:ℝ):ℂ) + (((v 0)^2*v 5:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a71] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨4,0⟩,-1⟩] = 1*((-((((v 0)^2*v 7:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I)))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e76,z5] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨0,1⟩,-1⟩] = 1*((-((((v 0)^2*v 3:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 0:ℝ):ℂ)*Complex.I)))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e28,z2] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨73,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 2:ℝ):ℂ) + (((v 0)^2*v 8:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a73] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨92,⟨6,0⟩,1⟩] = 1*(((((v 0)^2*v 8:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e92,z7] <;> ring_nf
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨0,4⟩,-1⟩] = 1*((-((((v 0)^2*v 7:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I)))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e76,z5] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨79,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 6:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a79] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨10,0⟩,1⟩] = 1*(((Complex.I*(v 0:ℂ))*Complex.exp (((((1:ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2,z11] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨92,⟨0,6⟩,1⟩] = 1*(((((v 0)^2*v 8:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e92,z7] <;> ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨83,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 8:ℝ):ℂ) + (((v 0)^2*v 9:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a83] <;> ring_nf
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨12,0⟩,-1⟩] = 1*((-(Complex.I*((((v 0)^2*v 11:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e148,z13] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,10⟩,-1⟩] = Complex.I*(((Complex.I*(v 0:ℂ))*Complex.exp (((((-1:ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2,z11] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨89,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 12:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a89] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨188,⟨16,0⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 14:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e188,z17] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨0,12⟩,1⟩] = Complex.I*((-(Complex.I*((((v 0)^2*v 11:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e148,z13] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨188,⟨0,16⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 14:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e188,z17] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨97,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 10:ℝ):ℂ) + (((v 0)^2*v 13:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a97] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma determinant (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) :
    value (par v) (phaseAt θ) target = (originalMatrix v θ).det := by
  rw [target,value_det,entries,det_mul,det_mul,mul_left_comm]
  have h := congrArg Matrix.det inverse
  rw [det_mul,det_one] at h
  rw [h,mul_one]

end ForkFlux

open ForkFlux

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro v φ hp hs hcap he hf hg
  have hu (i : Fin 18) (hi : i ≠ 0) : v i ≤ 1 := by
    refine le_trans (hcap i hi) ?_
    split <;> norm_num
  have h3 : v 3 ≤ 1/2 := by
    simpa using hcap 3 (by decide)
  have h7 : v 7 ≤ 1/2 := by
    simpa using hcap 7 (by decide)
  have h14 : v 14 ≤ 1/2 := by
    simpa using hcap 14 (by decide)
  have hv := admissible v hp hu h3 h7 h14
    (hs (1,3) (by decide)) (hs (2,3) (by decide))
    (hs (5,7) (by decide)) (hs (6,7) (by decide))
    (hs (9,11) (by decide)) (hs (10,11) (by decide))
    (hs (12,14) (by decide)) (hs (13,14) (by decide)) he hf hg
  have h := scalar hv (diagonal_law v) (phaseAt φ)
  rw [← phase_zero,determinant v φ,determinant v 0] at h
  exact h
