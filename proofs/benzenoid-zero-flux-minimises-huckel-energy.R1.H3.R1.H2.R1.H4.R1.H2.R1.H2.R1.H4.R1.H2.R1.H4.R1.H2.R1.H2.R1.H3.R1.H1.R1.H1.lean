import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-
Magnetic determinant comparison for the straight four-center core.

Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
Thanks to @nlhoahiep for the problem, to @mrjohnson27 and the
preceding reduction authors, and to @damred for this H1 statement.

A diagonal similarity removes the imaginary factors from the edge
coefficients. Expand the resulting ten by ten determinant and group
opposite phases. Use the two product identities and write the real
difference in terms of 1 - cos(w). Of the 1531 resulting coefficients,
52 are negative. Use 54 two-angle inequalities and 54 arithmetic-geometric
mean bounds, allowing different powers of the radius to cover a term.
The Lean kernel checks the entire expansion and every transfer.
No division by a real parameter is needed. This proves the matrix
inequality. The graph implication H2 is a separate step.
-/

noncomputable section

namespace StraightPathFlux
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

end StraightPathFlux

namespace StraightPathFlux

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

end StraightPathFlux

namespace StraightPathFlux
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

end StraightPathFlux

namespace StraightPathFlux

def pathTable : Fin 10 → Fin 10 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [⟨2,⟨0,0⟩,1⟩], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], []],
    ![[], [], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨1,⟨0,0⟩,1⟩, ⟨12,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩], [⟨44,⟨2,0⟩,1⟩], [⟨28,⟨1,0⟩,-1⟩], [], [], []],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [⟨44,⟨0,2⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩, ⟨52,⟨0,0⟩,1⟩], [], [⟨76,⟨4,0⟩,-1⟩], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨28,⟨0,1⟩,-1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨20,⟨0,0⟩,1⟩, ⟨92,⟨0,0⟩,1⟩], [], [⟨124,⟨6,0⟩,-1⟩], []],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨76,⟨0,4⟩,1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨68,⟨0,0⟩,1⟩, ⟨164,⟨0,0⟩,1⟩], [], [⟨188,⟨12,0⟩,-1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], [⟨124,⟨0,6⟩,1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨116,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩], [⟨148,⟨10,0⟩,1⟩]],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [⟨188,⟨0,12⟩,-1⟩], [⟨148,⟨0,10⟩,1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩, ⟨172,⟨0,0⟩,1⟩]]]

def target : Expr := unfoldDet 10 pathTable
def factor : Term := ⟨1,nilNote,1⟩
def original : List Term := tabulate target factor

end StraightPathFlux

namespace StraightPathFlux

def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (15,53,49)
  | _ => (1763,59,2209)

def bound : ℕ → ℕ × ℕ × ℕ
  | 0 => (7,1,2)
  | 1 => (11,1,1)
  | 2 => (19,1,1)
  | 3 => (31,1,1)
  | 4 => (37,1,1)
  | 5 => (47,1,2)
  | 6 => (49,5,1)
  | 7 => (361,13,1)
  | 8 => (361,17,1)
  | 9 => (961,23,1)
  | 10 => (961,29,1)
  | 11 => (2209,41,1)
  | 12 => (49,15,1)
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

end StraightPathFlux

namespace StraightPathFlux

def budget : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 12032 ⟨12,0⟩ 2,
      .sub 0 9728 ⟨4,0⟩ 2,
      .sub 0 529408 ⟨12,0⟩ 2,
      .sub 0 625664 ⟨12,0⟩ 2,
      .sub 0 1395712 ⟨12,0⟩ 2,
      .sub 0 37888 ⟨10,0⟩ 2,
      .sub 0 1780736 ⟨12,0⟩ 2,
      .sub 0 48128 ⟨12,0⟩ 8])
    (.leaf [.sub 0 38912 ⟨4,0⟩ 4,
      .sub 0 1128448 ⟨4,0⟩ 2,
      .sub 0 1439744 ⟨4,0⟩ 4,
      .sub 0 1673216 ⟨4,0⟩ 2,
      .sub 0 1828864 ⟨64,0⟩ 2,
      .sub 0 61411328 ⟨12,0⟩ 2,
      .sub 0 1667072 ⟨10,0⟩ 2,
      .sub 0 78352384 ⟨12,0⟩ 2]))
    (.branch
    (.leaf [.sub 0 2117632 ⟨12,0⟩ 6,
      .sub 0 72577024 ⟨12,0⟩ 2,
      .sub 0 1970176 ⟨10,0⟩ 2,
      .sub 0 92598272 ⟨12,0⟩ 2,
      .sub 0 2502656 ⟨12,0⟩ 6,
      .sub 0 2576384 ⟨10,0⟩ 2,
      .sub 0 5582848 ⟨12,0⟩ 6,
      .sub 0 6213632 ⟨10,0⟩ 2])
    (.leaf [.sub 0 7122944 ⟨12,0⟩ 6,
      .sub 0 7122944 ⟨10,12⟩ 2,
      .sub 0 192512 ⟨12,0⟩ 4,
      .sub 0 4513792 ⟨4,0⟩ 2,
      .sub 0 167010304 ⟨4,0⟩ 2,
      .sub 0 194093056 ⟨4,0⟩ 2,
      .sub 0 212148224 ⟨64,0⟩ 2,
      .sub 0 5758976 ⟨4,10⟩ 2])))
    (.branch
    (.branch
    (.leaf [.sub 0 5758976 ⟨4,0⟩ 6,
      .sub 0 247635968 ⟨4,0⟩ 2,
      .sub 0 270671872 ⟨64,10⟩ (-2),
      .sub 0 270671872 ⟨64,0⟩ 2,
      .sub 0 6692864 ⟨4,0⟩ 4,
      .sub 0 7315456 ⟨64,0⟩ 4,
      .sub 0 113360896 ⟨10,0⟩ 2,
      .sub 0 245645312 ⟨12,0⟩ 4])
    (.leaf [.sub 0 273399808 ⟨10,0⟩ 2,
      .sub 0 313409536 ⟨12,0⟩ 4,
      .sub 0 313409536 ⟨10,12⟩ 2,
      .sub 0 133971968 ⟨10,0⟩ 2,
      .sub 0 290308096 ⟨12,0⟩ 4,
      .sub 0 323108864 ⟨10,0⟩ 2,
      .sub 0 370393088 ⟨12,0⟩ 4,
      .sub 0 370393088 ⟨10,12⟩ 2]))
    (.branch
    (.leaf [.sub 0 218841088 ⟨10,0⟩ 2,
      .sub 0 22331392 ⟨12,0⟩ 2,
      .sub 0 28491776 ⟨12,0⟩ 2,
      .sub 0 668041216 ⟨4,0⟩ 2,
      .sub 0 776372224 ⟨4,0⟩ 2,
      .sub 0 848592896 ⟨64,0⟩ 2,
      .sub 0 990543872 ⟨4,0⟩ 2,
      .sub 0 1082687488 ⟨64,0⟩ 2])
    (.branch
    (.leaf [.sub 1 1792 ⟨1,0⟩ 2,
      .sub 1 15872 ⟨6,0⟩ 2,
      .sub 1 78848 ⟨1,0⟩ 2,
      .sub 1 93184 ⟨1,0⟩ 2])
    (.leaf [.sub 1 207872 ⟨1,0⟩ 2,
      .sub 1 265216 ⟨1,0⟩ 2,
      .sub 1 7168 ⟨1,0⟩ 8,
      .sub 1 11264 ⟨2,0⟩ 2,
      .sub 1 190464 ⟨6,0⟩ 2])))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 444416 ⟨13,0⟩ 2,
      .sub 1 698368 ⟨6,0⟩ 4,
      .sub 1 825344 ⟨6,0⟩ 2,
      .sub 1 63488 ⟨6,0⟩ 4,
      .sub 1 225280 ⟨2,0⟩ 2,
      .sub 1 9146368 ⟨1,0⟩ 2,
      .sub 1 11669504 ⟨1,0⟩ 2,
      .sub 1 315392 ⟨1,2⟩ 2])
    (.leaf [.sub 1 315392 ⟨1,0⟩ 6,
      .sub 1 10809344 ⟨1,0⟩ 2,
      .sub 1 13791232 ⟨1,0⟩ 2,
      .sub 1 372736 ⟨1,0⟩ 6,
      .sub 1 831488 ⟨1,0⟩ 6,
      .sub 1 1060864 ⟨1,0⟩ 6,
      .sub 1 28672 ⟨1,0⟩ 4,
      .sub 1 1036288 ⟨2,0⟩ 2]))
    (.branch
    (.leaf [.sub 1 1306624 ⟨2,0⟩ 2,
      .sub 1 1667072 ⟨2,0⟩ 2,
      .sub 1 8380416 ⟨6,0⟩ 2,
      .sub 1 9904128 ⟨6,0⟩ 2,
      .sub 1 761856 ⟨6,0⟩ 4,
      .sub 1 19554304 ⟨13,2⟩ (-2),
      .sub 1 19554304 ⟨13,0⟩ 2,
      .sub 1 23109632 ⟨13,0⟩ 2])
    (.leaf [.sub 1 1777664 ⟨13,0⟩ 4,
      .sub 1 36315136 ⟨6,0⟩ 2,
      .sub 1 2793472 ⟨6,0⟩ 6,
      .sub 1 2793472 ⟨2,6⟩ 2,
      .sub 1 3301376 ⟨6,0⟩ 2,
      .sub 1 26132480 ⟨2,0⟩ 2,
      .sub 1 33341440 ⟨2,0⟩ 2,
      .sub 1 36585472 ⟨1,2⟩ 2])))
    (.branch
    (.branch
    (.leaf [.sub 1 36585472 ⟨1,0⟩ 4,
      .sub 1 46678016 ⟨1,2⟩ 2,
      .sub 1 46678016 ⟨1,0⟩ 4,
      .sub 1 1261568 ⟨1,0⟩ 2,
      .sub 1 43237376 ⟨1,0⟩ 4,
      .sub 1 55164928 ⟨1,0⟩ 4,
      .sub 1 1490944 ⟨1,0⟩ 2,
      .sub 1 120209408 ⟨2,0⟩ 2])
    (.leaf [.sub 1 153370624 ⟨2,0⟩ 2,
      .sub 1 173195264 ⟨2,0⟩ 2,
      .sub 1 33521664 ⟨6,0⟩ 2,
      .sub 1 39616512 ⟨6,0⟩ 2,
      .sub 1 78217216 ⟨13,0⟩ 2,
      .sub 1 92438528 ⟨13,0⟩ 2,
      .sub 1 145260544 ⟨6,0⟩ 2,
      .split2 1222144 ⟨0,2⟩ ⟨13,0⟩ 2]))
    (.branch
    (.leaf [.split2 16916992 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 203003904 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 338339840 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 83105792 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 4888576 ⟨0,2⟩ ⟨13,0⟩ 4,
      .split2 180877312 ⟨6,2⟩ ⟨1,0⟩ 2,
      .split2 200431616 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 210208768 ⟨0,2⟩ ⟨13,0⟩ 2])
    (.branch
    (.leaf [.split2 15837184 ⟨0,10⟩ ⟨14,0⟩ 2,
      .split2 744347648 ⟨12,10⟩ ⟨4,0⟩ 2,
      .split2 25839616 ⟨0,76⟩ ⟨2,0⟩ 2,
      .split2 1556363264 ⟨0,10⟩ ⟨64,0⟩ 2])
    (.leaf [.split2 67667968 ⟨0,10⟩ ⟨64,0⟩ 4,
      .split2 185765888 ⟨6,14⟩ ⟨1,0⟩ 2,
      .split2 6873337856 ⟨76,4⟩ ⟨1,2⟩ 2,
      .split2 46149554176 ⟨12,0⟩ ⟨14,76⟩ 2,
      .split2 4195414016 ⟨12,10⟩ ⟨4,6⟩ 2]))))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 18676359168 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 812015616 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 316743680 ⟨4,0⟩ ⟨2,10⟩ 2,
      .split2 14886952960 ⟨12,0⟩ ⟨4,10⟩ 2,
      .split2 1353359360 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 332423168 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 12299657216 ⟨6,2⟩ ⟨1,0⟩ 2,
      .split2 14294196224 ⟨0,2⟩ ⟨13,0⟩ 2])
    (.leaf [.split2 443441152 ⟨10,0⟩ ⟨1,14⟩ 2,
      .split2 723509248 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 29663879168 ⟨6,0⟩ ⟨1,2⟩ 2,
      .split2 801726464 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 840835072 ⟨0,2⟩ ⟨13,0⟩ 2,
      .split2 919052288 ⟨6,12⟩ ⟨1,2⟩ 2,
      .split2 919052288 ⟨90,0⟩ ⟨1,2⟩ 2,
      .split2 1153703936 ⟨0,2⟩ ⟨13,0⟩ 2]))
    (.branch
    (.leaf [.split2 1894703104 ⟨10,12⟩ ⟨1,4⟩ 2,
      .split2 1894703104 ⟨12,10⟩ ⟨9,0⟩ 2,
      .split2 1757093888 ⟨0,76⟩ ⟨2,0⟩ 2,
      .split2 1457020928 ⟨0,10⟩ ⟨14,0⟩ 2,
      .split2 68479983616 ⟨12,10⟩ ⟨4,0⟩ 2,
      .split2 2977390592 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 4237697024 ⟨0,76⟩ ⟨2,0⟩ 2,
      .split2 4857847808 ⟨12,76⟩ ⟨2,0⟩ 2])
    (.leaf [.split2 6225453056 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 14345609216 ⟨0,10⟩ ⟨64,0⟩ 2,
      .split2 50344968192 ⟨12,0⟩ ⟨4,76⟩ 2,
      .split2 27493351424 ⟨6,14⟩ ⟨1,0⟩ 2,
      .split2 27493351424 ⟨76,4⟩ ⟨1,2⟩ 2,
      .split2 27493351424 ⟨0,14⟩ ⟨153,0⟩ 2,
      .split2 31951732736 ⟨6,14⟩ ⟨1,0⟩ 2,
      .split2 34923986944 ⟨6,194⟩ ⟨1,0⟩ 2])))
    (.branch
    (.branch
    (.leaf [.split2 117471592448 ⟨0,12⟩ ⟨153,4⟩ 2,
      .split2 184598216704 ⟨12,10⟩ ⟨4,6⟩ 2,
      .split2 184598216704 ⟨12,0⟩ ⟨14,76⟩ 2,
      .split2 184598216704 ⟨0,6⟩ ⟨194,10⟩ 2,
      .pair 1222144 14080 10824704 [(6,30482366464)] ⟨2,0⟩ 2,
      .drop 1 111104 ⟨13,0⟩ 2,
      .pair 16916992 388352 13677568 [(11,129553924096)] ⟨10,0⟩ 2,
      .drop 4 457216 ⟨64,0⟩ 2])
    (.leaf [.pair 203003904 4660224 164130816 [(11,18655765069824)] ⟨10,0⟩ 2,
      .drop 4 5486592 ⟨64,0⟩ 2,
      .pair 338339840 7767040 273551360 [(11,51821569638400)] ⟨10,0⟩ 2,
      .drop 4 9144320 ⟨64,0⟩ 2,
      .pair 83105792 957440 736079872 [(6,140950462529536)] ⟨2,0⟩ 2,
      .drop 1 7555072 ⟨13,0⟩ 2,
      .pair 4888576 56320 43298816 [(6,487717863424)] ⟨2,0⟩ 4,
      .drop 1 444416 ⟨13,0⟩ 2]))
    (.branch
    (.leaf [.pair 180877312 84603904 11669504 [(10,34044330901504)] ⟨1,0⟩ 2,
      .drop 0 25839616 ⟨2,6⟩ 2,
      .pair 200431616 2309120 1775251456 [(6,819853728415744)] ⟨2,0⟩ 2,
      .drop 1 18221056 ⟨13,0⟩ 2,
      .pair 210208768 2421760 1861849088 [(6,901790329470976)] ⟨2,0⟩ 2,
      .drop 1 19109888 ⟨13,0⟩ 2,
      .pair 15837184 416768 601812992 [] ⟨10,0⟩ 2,
      .drop 5 15837184 ⟨4,0⟩ 2])
    (.branch
    (.leaf [.pair 744347648 19588096 1018580992 [(7,1534774019620864)] ⟨10,12⟩ 2,
      .pair 25839616 416768 1602056192 [] ⟨2,0⟩ 2,
      .pair 1556363264 35728384 1258336256 [(11,1096544413548544)] ⟨10,0⟩ 2,
      .drop 4 42063872 ⟨64,0⟩ 2])
    (.leaf [.pair 67667968 1553408 54710272 [(11,2072862785536)] ⟨10,0⟩ 4,
      .drop 4 1828864 ⟨64,0⟩ 2,
      .pair 185765888 78848 621953024 [(10,35909433032704),(8,2884691296256)] ⟨1,0⟩ 2,
      .drop 0 26537984 ⟨14,6⟩ 2,
      .drop 1 624848896 ⟨4,76⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.leaf [.drop 0 89264128 ⟨4,76⟩ 2,
      .drop 3 221720576 ⟨1,2⟩ 4,
      .drop 2 11669504 ⟨1,2⟩ 4,
      .drop 5 981905408 ⟨14,76⟩ 2,
      .drop 3 1488695296 ⟨12,0⟩ 4,
      .drop 2 78352384 ⟨12,0⟩ 4,
      .pair 4195414016 1780736 8519041024 [(9,18315815572996096),(7,1166935618224128)] ⟨10,12⟩ 2,
      .drop 5 89264128 ⟨4,6⟩ 2])
    (.leaf [.pair 18676359168 428740608 15100035072 [(11,157902395550990336)] ⟨10,0⟩ 2,
      .drop 4 504766464 ⟨64,0⟩ 2,
      .pair 812015616 18640896 656523264 [(11,298492241117184)] ⟨10,0⟩ 2,
      .pair 316743680 8335360 566804480 [(8,277912905318400)] ⟨2,10⟩ 2,
      .pair 14886952960 5092904960 1567047680 [(7,613909607848345600)] ⟨12,0⟩ 2,
      .drop 5 316743680 ⟨4,10⟩ 2,
      .pair 1353359360 31068160 1094205440 [(11,829145114214400)] ⟨10,0⟩ 2,
      .pair 332423168 3829760 2944319488 [(6,2255207400472576)] ⟨2,0⟩ 2]))
    (.branch
    (.leaf [.pair 12299657216 5753065472 793526272 [(10,157420986088554496)] ⟨1,0⟩ 2,
      .drop 0 1757093888 ⟨2,6⟩ 2,
      .pair 14294196224 164679680 126605737984 [(6,4169878483473793024)] ⟨2,0⟩ 2,
      .drop 1 1299472384 ⟨13,0⟩ 2,
      .pair 443441152 5001216 12036259840 [(12,4013062352797696)] ⟨10,0⟩ 2,
      .pair 723509248 8335360 6408224768 [(6,10682972080439296)] ⟨2,0⟩ 2,
      .drop 0 4237697024 ⟨6,0⟩ 2,
      .pair 29663879168 478449664 55500161024 [(10,915656323926851584)] ⟨1,2⟩ 2])
    (.branch
    (.leaf [.pair 801726464 9236480 7101005824 [(6,13117659654651904)] ⟨2,0⟩ 2,
      .pair 840835072 9687040 7447396352 [(6,14428645271535616)] ⟨2,0⟩ 2,
      .pair 919052288 13561856 1500004352 [(13,382370804924416),(10,701477345558528)] ⟨1,2⟩ 2,
      .drop 0 131293184 ⟨6,12⟩ 2])
    (.leaf [.pair 919052288 12931072 1573175296 [(13,382370804924416),(10,701477345558528)] ⟨1,2⟩ 2,
      .drop 0 131293184 ⟨90,0⟩ 2,
      .pair 1153703936 13291520 10218520576 [(6,27163934121263104)] ⟨2,0⟩ 2,
      .drop 1 104882176 ⟨13,0⟩ 2,
      .drop 5 40312832 ⟨1,4⟩ 2]))))
    (.branch
    (.branch
    (.leaf [.pair 1894703104 35614720 1111179264 [(12,73263262291984384),(7,3044179873628160)] ⟨10,12⟩ 2,
      .pair 1894703104 21368832 1851965440 [(12,73263262291984384),(7,3044179873628160)] ⟨10,12⟩ 2,
      .drop 5 40312832 ⟨9,0⟩ 2,
      .pair 1757093888 28340224 108939821056 [] ⟨2,0⟩ 2,
      .pair 1457020928 38342656 55366795264 [] ⟨10,0⟩ 2,
      .drop 5 1457020928 ⟨4,0⟩ 2,
      .pair 68479983616 1802104832 93709451264 [(7,12990327302070992896)] ⟨10,12⟩ 2,
      .pair 2977390592 68349952 2407251968 [(11,4013062352797696)] ⟨10,0⟩ 2])
    (.leaf [.pair 4237697024 68349952 6288195584 [(9,18686863753609216)] ⟨2,0⟩ 2,
      .pair 4857847808 71684096 262737215488 [(13,10682972080439296)] ⟨2,0⟩ 2,
      .pair 6225453056 142913536 5033345024 [(11,17544710616776704)] ⟨10,0⟩ 2,
      .pair 14345609216 329322496 11598577664 [(11,93162745033129984)] ⟨10,0⟩ 2,
      .drop 4 387719168 ⟨64,0⟩ 2,
      .drop 5 1071169536 ⟨4,76⟩ 2,
      .pair 50344968192 1111179264 2220048384 [(7,7021096460535988224),(4,2466871729377509376)] ⟨12,0⟩ 2,
      .pair 27493351424 793526272 1353662464 [(10,786560221148348416),(8,63186278153191424)] ⟨1,0⟩ 2]))
    (.branch
    (.leaf [.drop 0 3927621632 ⟨14,6⟩ 2,
      .drop 0 3927621632 ⟨4,76⟩ 2,
      .pair 27493351424 316743680 243512541184 [(6,15426211684154343424)] ⟨14,0⟩ 2,
      .pair 27493351424 793526272 1353662464 [(10,786560221148348416),(8,63186278153191424)] ⟨1,2⟩ 2,
      .pair 27493351424 723509248 49198628864 [(8,2093862527766102016)] ⟨153,0⟩ 2,
      .pair 31951732736 1573175296 1780301824 [(10,1062344666839515136),(1,2800726848940539904)] ⟨1,0⟩ 2,
      .drop 0 4564533248 ⟨14,6⟩ 2,
      .drop 0 4989140992 ⟨194,6⟩ 2])
    (.branch
    (.leaf [.pair 34923986944 922206208 1500004352 [(13,552143442310856704),(10,1012933286986514432),(8,81371372084789248)] ⟨1,0⟩ 2,
      .drop 5 2499395584 ⟨153,4⟩ 2,
      .pair 117471592448 1965932544 1851965440 [(12,281623980250387972096),(9,4395795737519063040),(7,280064548373790720)] ⟨12,0⟩ 2,
      .drop 5 3927621632 ⟨4,6⟩ 2])
    (.leaf [.pair 184598216704 4074323968 7208419328 [(9,35459418949320441856),(7,2259187356881911808)] ⟨10,12⟩ 2,
      .drop 5 3927621632 ⟨14,76⟩ 2,
      .pair 184598216704 4237697024 149249622016 [(11,15426211684154343424)] ⟨6,0⟩ 2,
      .pair 184598216704 2977390592 273919934464 [(9,35459418949320441856)] ⟨194,10⟩ 2,
      .pair 184598216704 4074323968 8140177408 [(7,94394741302761619456),(4,33165719917186514944)] ⟨12,0⟩ 2])))))))

def checkPath : Bool := pass (meld original (totals budget))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
theorem arithmetic : checkPath = true := by decide +kernel

theorem scalar {f : ℕ → ℝ} (h : Valid f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  have z := pass_sound h.pos g (meld original (totals budget)) arithmetic
  have e := totals_ok h g budget
  rw [rowVal_meld,original,tabulate_sound] at z
  have e0 : ∀ k : ℕ → ℝ, eval f k factor = 1 := by
    intro k
    simp [eval,factor,ang_nil,wave_zero,mag_one]
  rw [e0,e0] at z
  norm_num [Complex.mul_re] at z
  linarith

end StraightPathFlux

namespace StraightPathFlux

def par (v : Fin 17 → ℝ) : ℕ → ℝ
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

lemma a2 (v : Fin 17 → ℝ) : mag (par v) 2 = v 0 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a3 (v : Fin 17 → ℝ) : mag (par v) 3 = v 1 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a5 (v : Fin 17 → ℝ) : mag (par v) 5 = v 2 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a7 (v : Fin 17 → ℝ) : mag (par v) 7 = v 3 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a11 (v : Fin 17 → ℝ) : mag (par v) 11 = v 4 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a13 (v : Fin 17 → ℝ) : mag (par v) 13 = v 5 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a17 (v : Fin 17 → ℝ) : mag (par v) 17 = v 6 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a19 (v : Fin 17 → ℝ) : mag (par v) 19 = v 7 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a23 (v : Fin 17 → ℝ) : mag (par v) 23 = v 8 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a29 (v : Fin 17 → ℝ) : mag (par v) 29 = v 9 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a31 (v : Fin 17 → ℝ) : mag (par v) 31 = v 10 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a37 (v : Fin 17 → ℝ) : mag (par v) 37 = v 11 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a41 (v : Fin 17 → ℝ) : mag (par v) 41 = v 12 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a43 (v : Fin 17 → ℝ) : mag (par v) 43 = v 13 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a47 (v : Fin 17 → ℝ) : mag (par v) 47 = v 14 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a53 (v : Fin 17 → ℝ) : mag (par v) 53 = v 15 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a59 (v : Fin 17 → ℝ) : mag (par v) 59 = v 16 := by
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
lemma e12 (v : Fin 17 → ℝ) : mag (par v) 12 = v 0 * (v 0 * v 1) := by
  rw [show 12 = 2*(2*3) by rfl, mag_mul,mag_mul,a2,a3]
lemma e20 (v : Fin 17 → ℝ) : mag (par v) 20 = v 0 * (v 0 * v 2) := by
  rw [show 20 = 2*(2*5) by rfl, mag_mul,mag_mul,a2,a5]
lemma e28 (v : Fin 17 → ℝ) : mag (par v) 28 = v 0 * (v 0 * v 3) := by
  rw [show 28 = 2*(2*7) by rfl, mag_mul,mag_mul,a2,a7]
lemma e44 (v : Fin 17 → ℝ) : mag (par v) 44 = v 0 * (v 0 * v 4) := by
  rw [show 44 = 2*(2*11) by rfl, mag_mul,mag_mul,a2,a11]
lemma e52 (v : Fin 17 → ℝ) : mag (par v) 52 = v 0 * (v 0 * v 5) := by
  rw [show 52 = 2*(2*13) by rfl, mag_mul,mag_mul,a2,a13]
lemma e68 (v : Fin 17 → ℝ) : mag (par v) 68 = v 0 * (v 0 * v 6) := by
  rw [show 68 = 2*(2*17) by rfl, mag_mul,mag_mul,a2,a17]
lemma e76 (v : Fin 17 → ℝ) : mag (par v) 76 = v 0 * (v 0 * v 7) := by
  rw [show 76 = 2*(2*19) by rfl, mag_mul,mag_mul,a2,a19]
lemma e92 (v : Fin 17 → ℝ) : mag (par v) 92 = v 0 * (v 0 * v 8) := by
  rw [show 92 = 2*(2*23) by rfl, mag_mul,mag_mul,a2,a23]
lemma e116 (v : Fin 17 → ℝ) : mag (par v) 116 = v 0 * (v 0 * v 9) := by
  rw [show 116 = 2*(2*29) by rfl, mag_mul,mag_mul,a2,a29]
lemma e124 (v : Fin 17 → ℝ) : mag (par v) 124 = v 0 * (v 0 * v 10) := by
  rw [show 124 = 2*(2*31) by rfl, mag_mul,mag_mul,a2,a31]
lemma e148 (v : Fin 17 → ℝ) : mag (par v) 148 = v 0 * (v 0 * v 11) := by
  rw [show 148 = 2*(2*37) by rfl, mag_mul,mag_mul,a2,a37]
lemma e164 (v : Fin 17 → ℝ) : mag (par v) 164 = v 0 * (v 0 * v 12) := by
  rw [show 164 = 2*(2*41) by rfl, mag_mul,mag_mul,a2,a41]
lemma e172 (v : Fin 17 → ℝ) : mag (par v) 172 = v 0 * (v 0 * v 13) := by
  rw [show 172 = 2*(2*43) by rfl, mag_mul,mag_mul,a2,a43]
lemma e188 (v : Fin 17 → ℝ) : mag (par v) 188 = v 0 * (v 0 * v 14) := by
  rw [show 188 = 2*(2*47) by rfl, mag_mul,mag_mul,a2,a47]

theorem admissible (v : Fin 17 → ℝ) (hp : ∀ i, 0 ≤ v i) (hu : ∀ i, i ≠ 0 → v i ≤ 1)
    (hs : v 3 ≤ 1/2)
    (ht : v 14 ≤ 1/2)
    (_hsq1 : (v 3)^2 ≤ v 1)
    (hsq2 : (v 3)^2 ≤ v 2)
    (hsq5 : (v 7)^2 ≤ v 5)
    (hsq6 : (v 7)^2 ≤ v 6)
    (hsq8 : (v 10)^2 ≤ v 8)
    (hsq9 : (v 10)^2 ≤ v 9)
    (hsq12 : (v 14)^2 ≤ v 12)
    (_hsq13 : (v 14)^2 ≤ v 13)
    (he : v 1 * v 2 = v 15 + (v 3)^2)
    (hf : v 12 * v 13 = v 16 + (v 14)^2)
    : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact le_rfl
  · intro i
    rcases i with _|i
    · change mag (par v) (3*5) = mag (par v) 53 + mag (par v) (7*7)
      rw [mag_mul,mag_mul,a3,a5,a7,a53,← sq,he]
    · change mag (par v) (41*43) = mag (par v) 59 + mag (par v) (47*47)
      rw [mag_mul,mag_mul,a41,a43,a47,a59,← sq,hf]
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · change ((2:ℕ):ℝ) * mag (par v) (7) ≤ mag (par v) 1
      rw [mag_one,a7]; push_cast; linarith only [hs]
    · change ((1:ℕ):ℝ) * mag (par v) (11) ≤ mag (par v) 1
      simpa [mag_one,a11] using hu 4 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (19) ≤ mag (par v) 1
      simpa [mag_one,a19] using hu 7 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (31) ≤ mag (par v) 1
      simpa [mag_one,a31] using hu 10 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (37) ≤ mag (par v) 1
      simpa [mag_one,a37] using hu 11 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (47) ≤ mag (par v) 1
      rw [mag_one,a47]; push_cast; linarith only [ht]
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (5)
      rw [mag_mul,a7,a5,Nat.cast_one,one_mul,← sq]
      exact hsq2
    · change ((1:ℕ):ℝ) * mag (par v) (19*19) ≤ mag (par v) (13)
      rw [mag_mul,a19,a13,Nat.cast_one,one_mul,← sq]
      exact hsq5
    · change ((1:ℕ):ℝ) * mag (par v) (19*19) ≤ mag (par v) (17)
      rw [mag_mul,a19,a17,Nat.cast_one,one_mul,← sq]
      exact hsq6
    · change ((1:ℕ):ℝ) * mag (par v) (31*31) ≤ mag (par v) (23)
      rw [mag_mul,a31,a23,Nat.cast_one,one_mul,← sq]
      exact hsq8
    · change ((1:ℕ):ℝ) * mag (par v) (31*31) ≤ mag (par v) (29)
      rw [mag_mul,a31,a29,Nat.cast_one,one_mul,← sq]
      exact hsq9
    · change ((1:ℕ):ℝ) * mag (par v) (47*47) ≤ mag (par v) (41)
      rw [mag_mul,a47,a41,Nat.cast_one,one_mul,← sq]
      exact hsq12
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (3*5)
      rw [mag_mul,mag_mul,a7,a3,a5,Nat.cast_one,one_mul,← sq,he]
      exact le_add_of_nonneg_left (hp 15)
    · change ((1:ℕ):ℝ) * mag (par v) (47*47) ≤ mag (par v) (41*43)
      rw [mag_mul,mag_mul,a47,a41,a43,Nat.cast_one,one_mul,← sq,hf]
      exact le_add_of_nonneg_left (hp 16)

end StraightPathFlux

namespace StraightPathFlux
open Matrix
open scoped Matrix

def amplitude (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (c : ℂ) (l : List (Fin 17)) (u : List (Fin 6 × ℤ)) : ℂ :=
  let P (l:List (Fin 17)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  c*(P l:ℂ)*E (A θ u)

def originalMatrix (v : Fin 17 → ℝ) (φ : Fin 6 → ℝ) : Matrix (Fin 10) (Fin 10) ℂ :=
  let P (l:List (Fin 17)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  let M (θ:Fin 6 → ℝ):Matrix (Fin 10) (Fin 10) ℂ:= ( let I:= Complex.I
  let F (c:ℂ) (l:List (Fin 17)) (k:List (Fin 6×ℤ)):= c*(P l:ℂ)*E (A θ k)
  let u:= F 1 [] []
  let x:= I*(F 1 [0] [])
  let d i:= F 1 [0,0,i] []
  let p i j s:= F 1 [0,0,i] [(j,s)]
  let n i j s:= F (-1) [0,0,i] [(j,s)]
  !![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;
    0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;
    0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;
    0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;
    0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;
    0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;
    0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  M φ

def lhs : Fin 10 → ℂ := ![1,Complex.I,1,Complex.I,1,1,1,Complex.I,Complex.I,Complex.I]
def rhs : Fin 10 → ℂ := ![1,(-Complex.I),1,(-Complex.I),1,1,1,(-Complex.I),(-Complex.I),(-Complex.I)]

lemma inverse : (diagonal lhs)*(diagonal rhs) = 1 := by
  rw [diagonal_mul_diagonal]
  suffices h : (fun i => lhs i * rhs i) = fun _ => (1:ℂ) by
    rw [h,diagonal_one]
  funext i
  fin_cases i <;> norm_num [lhs,rhs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
lemma entries (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) :
    (Matrix.of fun i j => entryVal (par v) (phaseAt θ) (pathTable i j)) =
    (diagonal lhs) * (originalMatrix v θ * diagonal rhs) := by
  ext i j : 1
  rw [of_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨12,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,1] [] + amplitude v θ 1 [0,0,4] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e12,e44]; ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨2,0⟩,1⟩] = 1*((amplitude v θ 1 [0,0,4] [(1,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e44,z3]
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨1,0⟩,-1⟩] = 1*((amplitude v θ (-1) [0,0,3] [(0,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e28,z2]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨0,2⟩,1⟩] = 1*((amplitude v θ 1 [0,0,4] [(1,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e44,z3]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨44,⟨0,0⟩,1⟩, ⟨52,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,4] [] + amplitude v θ 1 [0,0,5] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e44,e52]; ring_nf
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨4,0⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [0,0,7] [(2,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e76,z5]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨0,1⟩,-1⟩] = 1*((amplitude v θ (-1) [0,0,3] [(0,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e28,z2]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨20,⟨0,0⟩,1⟩, ⟨92,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,2] [] + amplitude v θ 1 [0,0,8] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e20,e92]; ring_nf
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨6,0⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [0,0,10] [(3,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e124,z7]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨0,4⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [0,0,7] [(2,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e76,z5]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨68,⟨0,0⟩,1⟩, ⟨164,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,6] [] + amplitude v θ 1 [0,0,12] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e68,e164]; ring_nf; simp [Complex.I_sq]; ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨188,⟨12,0⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [0,0,14] [(5,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e188,z13]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨0,6⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [0,0,10] [(3,-1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e124,z7]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨116,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,9] [] + amplitude v θ 1 [0,0,11] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e116,e148]; ring_nf; simp [Complex.I_sq]; ring
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨10,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [0,0,11] [(4,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e148,z11]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2]; ring_nf; simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨188,⟨0,12⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [0,0,14] [(5,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e188,z13]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨0,10⟩,1⟩] = Complex.I*((amplitude v θ 1 [0,0,11] [(4,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,e148,z11]; ring_nf; simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨148,⟨0,0⟩,1⟩, ⟨172,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [0,0,11] [] + amplitude v θ 1 [0,0,13] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,e148,e172]; ring_nf; simp [Complex.I_sq]; ring

lemma determinant (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) :
    value (par v) (phaseAt θ) target = (originalMatrix v θ).det := by
  rw [target,value_det,entries,det_mul,det_mul,mul_left_comm]
  have h := congrArg Matrix.det inverse
  rw [det_mul,det_one] at h
  rw [h,mul_one]

end StraightPathFlux

open StraightPathFlux

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro v φ hp hu hs ht hsq1 hsq2 hsq5 hsq6 hsq8 hsq9 hsq12 hsq13 he hf
  have h := scalar (admissible v hp hu hs ht hsq1 hsq2 hsq5 hsq6 hsq8 hsq9 hsq12 hsq13 he hf) (phaseAt φ)
  rw [← phase_zero,determinant v φ,determinant v 0] at h
  exact h
