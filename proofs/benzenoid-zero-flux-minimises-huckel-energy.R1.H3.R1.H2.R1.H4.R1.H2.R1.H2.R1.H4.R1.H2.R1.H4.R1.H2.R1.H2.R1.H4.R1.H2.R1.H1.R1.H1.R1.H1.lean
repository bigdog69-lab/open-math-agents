import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- Credit: @damred for the weighted reduction and matrix formulation
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420966
-- Source: https://github.com/bigdog69-lab/open-math-agents/tree/4a12cd86e1419094df548bfc1e4fed6e57c8cf44/research/chemistry/benzenoid/five-paths
/- This proves the bent case for the indexing in this step.
   The vertex permutation, directed phases and load relabeling are
   checked explicitly at the end. The seven phases are independent. -/

/-
The local seven-phase determinant inequality for the bent path of five full vertices.
Thanks to @nlhoahiep for the problem and to @damred, @mrjohnson27
and earlier contributors for the weighted reductions and geometry.
Proof by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026.

The determinant is expanded after a diagonal change of basis. Compare
the fourteen nonempty groups from the first two rows separately, then
expand the remaining sums in twenty-four groups of frequencies. Each
group checks the signs remaining after splitting compound angles and
using elementary bounds on nonnegative monomials. Neither an edge
weight nor the spectral variable is assumed positive.
-/

noncomputable section

namespace BentFive
open ComplexConjugate

/- We encode monomials by products of small primes. The coefficient
   and both directions of a phase are represented separately. -/
def mag (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∏ r ∈ Finset.range 104, f r ^ m.factorization r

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

lemma mag_prime (f : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 104) :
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

end BentFive

namespace BentFive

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

end BentFive

namespace BentFive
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

end BentFive

namespace BentFive

def pathTable : Fin 12 → Fin 12 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨2,⟨0,0⟩,1⟩], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], []],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], []],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [⟨1,⟨0,0⟩,1⟩], [], [], [], [], [], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩]],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨71,⟨0,0⟩,1⟩], [⟨28,⟨1,0⟩,-1⟩], [⟨68,⟨2,0⟩,-1⟩], [], [], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [⟨28,⟨0,1⟩,1⟩], [⟨73,⟨0,0⟩,1⟩], [], [], [⟨116,⟨4,0⟩,-1⟩], [], []],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨68,⟨0,2⟩,1⟩], [], [⟨79,⟨0,0⟩,1⟩], [], [], [⟨124,⟨10,0⟩,1⟩], []],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [⟨83,⟨0,0⟩,1⟩], [⟨2,⟨6,0⟩,1⟩], [], [⟨172,⟨12,0⟩,-1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], [⟨116,⟨0,4⟩,-1⟩], [], [⟨2,⟨0,6⟩,-1⟩], [⟨89,⟨0,0⟩,1⟩], [], []],
    ![[], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨124,⟨0,10⟩,1⟩], [], [], [⟨97,⟨0,0⟩,1⟩], [⟨236,⟨16,0⟩,-1⟩]],
    ![[], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [⟨172,⟨0,12⟩,1⟩], [], [⟨236,⟨0,16⟩,-1⟩], [⟨101,⟨0,0⟩,1⟩]]]

def target : Expr := unfoldDet 12 pathTable
def factor : Term := ⟨1,nilNote,2⟩
def original : List Term := tabulate target factor

end BentFive

namespace BentFive

def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (437,61,841)
  | _ => (2491,67,3481)

def bound : ℕ → ℕ × ℕ × ℕ
  | 0 => (5,1,1)
  | 1 => (7,1,1)
  | 2 => (13,1,1)
  | 3 => (17,1,1)
  | 4 => (19,1,1)
  | 5 => (23,1,1)
  | 6 => (29,1,2)
  | 7 => (31,1,1)
  | 8 => (41,1,1)
  | 9 => (43,1,1)
  | 10 => (47,1,1)
  | 11 => (53,1,1)
  | 12 => (59,1,2)
  | 13 => (49,3,1)
  | 14 => (49,5,1)
  | 15 => (289,11,1)
  | 16 => (289,13,1)
  | 17 => (841,19,1)
  | 18 => (841,23,1)
  | 19 => (1849,37,1)
  | 20 => (1849,41,1)
  | 21 => (3481,47,1)
  | 22 => (3481,53,1)
  | 23 => (841,437,1)
  | _ => (3481,2491,1)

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

end BentFive

namespace BentFive

def diag : ℕ → List ℕ
  | 71 => [1,12,44]
  | 73 => [1,20,76]
  | 79 => [1,52,124]
  | 83 => [1,148]
  | 89 => [1,92]
  | 97 => [1,124,188]
  | 101 => [1,164,212]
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

end BentFive

namespace BentFive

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

end BentFive

namespace BentFive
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

end BentFive

namespace BentFive

def slice0 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨103936,[],⟨4,0⟩,-8⟩,
     ⟨415744,[],⟨4,0⟩,-16⟩,
     ⟨118784,[97],⟨4,0⟩,4⟩,
     ⟨118784,[101],⟨4,0⟩,4⟩])
    (.leaf [⟨17045504,[],⟨4,0⟩,-8⟩,
     ⟨22034432,[],⟨4,0⟩,-8⟩,
     ⟨35753984,[],⟨4,0⟩,-8⟩,
     ⟨51552256,[],⟨4,0⟩,-8⟩]))
    (.node
    (.leaf [⟨68182016,[],⟨4,0⟩,-8⟩,
     ⟨78159872,[],⟨4,0⟩,-8⟩,
     ⟨88137728,[],⟨4,0⟩,-8⟩,
     ⟨111419392,[],⟨4,0⟩,-8⟩])
    (.leaf [⟨29696,[71,97],⟨4,0⟩,4⟩,
     ⟨29696,[71,101],⟨4,0⟩,4⟩,
     ⟨29696,[79,97],⟨4,0⟩,4⟩,
     ⟨29696,[79,101],⟨4,0⟩,4⟩,
     ⟨29696,[83,97],⟨4,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨29696,[83,101],⟨4,0⟩,4⟩,
     ⟨29696,[97,101],⟨4,0⟩,4⟩,
     ⟨438194176,[],⟨4,0⟩,-8⟩,
     ⟨456605696,[],⟨4,0⟩,-4⟩])
    (.leaf [⟨878526464,[],⟨4,0⟩,4⟩,
     ⟨1653948416,[],⟨4,0⟩,-4⟩,
     ⟨1859207168,[],⟨4,0⟩,-8⟩,
     ⟨2113642496,[],⟨4,0⟩,-8⟩]))
    (.node
    (.leaf [⟨34328576,[97],⟨4,0⟩,4⟩,
     ⟨34328576,[101],⟨4,0⟩,4⟩,
     ⟨7424,[71,79,97],⟨4,0⟩,4⟩,
     ⟨7424,[71,79,101],⟨4,0⟩,4⟩])
    (.leaf [⟨7424,[71,83,97],⟨4,0⟩,4⟩,
     ⟨7424,[71,83,101],⟨4,0⟩,4⟩,
     ⟨4433494016,[],⟨4,0⟩,-16⟩,
     ⟨7424,[79,83,97],⟨4,0⟩,4⟩,
     ⟨7424,[79,83,101],⟨4,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨5102010368,[],⟨4,0⟩,-8⟩,
     ⟨7424,[71,97,101],⟨4,0⟩,4⟩,
     ⟨7424,[79,97,101],⟨4,0⟩,4⟩,
     ⟨7424,[83,97,101],⟨4,0⟩,4⟩])
    (.leaf [⟨6721748992,[],⟨4,0⟩,-8⟩,
     ⟨114151424,[71],⟨4,0⟩,-4⟩,
     ⟨8437940224,[],⟨4,0⟩,-8⟩,
     ⟨114151424,[83],⟨4,0⟩,-4⟩]))
    (.node
    (.leaf [⟨114151424,[101],⟨4,0⟩,-4⟩,
     ⟨137314304,[97],⟨4,0⟩,4⟩,
     ⟨137314304,[101],⟨4,0⟩,4⟩,
     ⟨219631616,[71],⟨4,0⟩,4⟩])
    (.leaf [⟨29696,[71,79,97],⟨4,0⟩,4⟩,
     ⟨29696,[71,79,101],⟨4,0⟩,4⟩,
     ⟨219631616,[79],⟨4,0⟩,4⟩,
     ⟨29696,[79,83,97],⟨4,0⟩,4⟩,
     ⟨29696,[79,83,101],⟨4,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨219631616,[97],⟨4,0⟩,4⟩,
     ⟨29696,[83,97,101],⟨4,0⟩,4⟩,
     ⟨413487104,[71],⟨4,0⟩,-4⟩,
     ⟨456605696,[71],⟨4,0⟩,-4⟩])
    (.leaf [⟨413487104,[79],⟨4,0⟩,-4⟩,
     ⟨413487104,[83],⟨4,0⟩,-4⟩,
     ⟨456605696,[83],⟨4,0⟩,-4⟩,
     ⟨8582144,[83,97],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨878526464,[79],⟨4,0⟩,4⟩,
     ⟨71863844864,[],⟨4,0⟩,-8⟩,
     ⟨8582144,[83,101],⟨4,0⟩,4⟩,
     ⟨1856,[71,79,83,97],⟨4,0⟩,4⟩])
    (.leaf [⟨8582144,[97,101],⟨4,0⟩,4⟩,
     ⟨878526464,[97],⟨4,0⟩,4⟩,
     ⟨1856,[71,79,83,101],⟨4,0⟩,4⟩,
     ⟨92897165312,[],⟨4,0⟩,-8⟩,
     ⟨1856,[71,79,97,101],⟨4,0⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1856,[71,83,97,101],⟨4,0⟩,4⟩,
     ⟨1856,[79,83,97,101],⟨4,0⟩,4⟩,
     ⟨1653948416,[83],⟨4,0⟩,-4⟩,
     ⟨28537856,[71,83],⟨4,0⟩,-4⟩])
    (.leaf [⟨28537856,[71,101],⟨4,0⟩,-4⟩,
     ⟨230541688832,[],⟨4,0⟩,-8⟩,
     ⟨28537856,[83,101],⟨4,0⟩,-4⟩,
     ⟨253894148096,[],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨261576146944,[],⟨4,0⟩,-8⟩,
     ⟨34328576,[83,97],⟨4,0⟩,8⟩,
     ⟨34328576,[83,101],⟨4,0⟩,8⟩,
     ⟨54907904,[71,79],⟨4,0⟩,4⟩])
    (.leaf [⟨7424,[71,79,83,97],⟨4,0⟩,8⟩,
     ⟨34328576,[97,101],⟨4,0⟩,4⟩,
     ⟨7424,[71,79,83,101],⟨4,0⟩,8⟩,
     ⟨349530947584,[],⟨4,0⟩,-8⟩,
     ⟨54907904,[71,97],⟨4,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨7424,[71,79,97,101],⟨4,0⟩,4⟩,
     ⟨54907904,[79,97],⟨4,0⟩,4⟩,
     ⟨7424,[71,83,97,101],⟨4,0⟩,4⟩,
     ⟨438772891648,[],⟨4,0⟩,-8⟩])
    (.leaf [⟨7424,[79,83,97,101],⟨4,0⟩,8⟩,
     ⟨477991092224,[],⟨4,0⟩,-4⟩,
     ⟨103371776,[71,79],⟨4,0⟩,-4⟩,
     ⟨103371776,[71,83],⟨4,0⟩,-4⟩]))
    (.node
    (.leaf [⟨114151424,[71,83],⟨4,0⟩,-8⟩,
     ⟨103371776,[79,83],⟨4,0⟩,-4⟩,
     ⟨114151424,[71,101],⟨4,0⟩,-4⟩,
     ⟨833496875008,[],⟨4,0⟩,-8⟩])
    (.leaf [⟨844263931904,[],⟨4,0⟩,-4⟩,
     ⟨114151424,[83,101],⟨4,0⟩,-8⟩,
     ⟨1015576592384,[],⟨4,0⟩,8⟩,
     ⟨1046304587776,[],⟨4,0⟩,-8⟩,
     ⟨219631616,[71,79],⟨4,0⟩,8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨219631616,[71,97],⟨4,0⟩,4⟩,
     ⟨219631616,[79,97],⟨4,0⟩,8⟩,
     ⟨2145536,[83,97,101],⟨4,0⟩,4⟩,
     ⟨1911964368896,[],⟨4,0⟩,-4⟩])
    (.leaf [⟨464,[71,79,83,97,101],⟨4,0⟩,4⟩,
     ⟨2223397249024,[],⟨4,0⟩,-8⟩,
     ⟨413487104,[71,79],⟨4,0⟩,-4⟩,
     ⟨413487104,[71,83],⟨4,0⟩,-4⟩]))
    (.node
    (.leaf [⟨413487104,[79,83],⟨4,0⟩,-8⟩,
     ⟨3377055727616,[],⟨4,0⟩,-8⟩,
     ⟨7134464,[71,83,101],⟨4,0⟩,-4⟩,
     ⟨63473537024,[97],⟨4,0⟩,4⟩])
    (.leaf [⟨8582144,[83,97,101],⟨4,0⟩,12⟩,
     ⟨13726976,[71,79,97],⟨4,0⟩,4⟩,
     ⟨1856,[71,79,83,97,101],⟨4,0⟩,12⟩,
     ⟨8893588996096,[],⟨4,0⟩,-24⟩,
     ⟨119497773056,[83],⟨4,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨25842944,[71,79,83],⟨4,0⟩,-4⟩,
     ⟨211065982976,[71],⟨4,0⟩,-4⟩,
     ⟨28537856,[71,83,101],⟨4,0⟩,-12⟩,
     ⟨253894148096,[97],⟨4,0⟩,12⟩])
    (.leaf [⟨34328576,[83,97,101],⟨4,0⟩,4⟩,
     ⟨54907904,[71,79,97],⟨4,0⟩,12⟩,
     ⟨7424,[71,79,83,97,101],⟨4,0⟩,4⟩,
     ⟨35574355984384,[],⟨4,0⟩,-8⟩]))
    (.node
    (.leaf [⟨477991092224,[83],⟨4,0⟩,-12⟩,
     ⟨103371776,[71,79,83],⟨4,0⟩,-12⟩,
     ⟨844263931904,[71],⟨4,0⟩,-12⟩,
     ⟨114151424,[71,83,101],⟨4,0⟩,-4⟩])
    (.leaf [⟨1015576592384,[97],⟨4,0⟩,4⟩,
     ⟨219631616,[71,79,97],⟨4,0⟩,4⟩,
     ⟨1911964368896,[83],⟨4,0⟩,-4⟩,
     ⟨413487104,[71,79,83],⟨4,0⟩,-4⟩,
     ⟨3377055727616,[71],⟨4,0⟩,-4⟩]))))))

def slice1 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨241664,[],⟨16,0⟩,4⟩,
     ⟨60416,[71],⟨16,0⟩,4⟩,
     ⟨60416,[73],⟨16,0⟩,4⟩])
    (.leaf [⟨60416,[79],⟨16,0⟩,4⟩,
     ⟨11841536,[],⟨16,0⟩,4⟩,
     ⟨241664,[73],⟨16,0⟩,4⟩,
     ⟨241664,[79],⟨16,0⟩,4⟩]))
    (.node
    (.leaf [⟨241664,[89],⟨16,0⟩,4⟩,
     ⟨47366144,[],⟨16,0⟩,8⟩,
     ⟨69840896,[],⟨16,0⟩,4⟩])
    (.leaf [⟨15104,[71,73],⟨16,0⟩,4⟩,
     ⟨15104,[71,79],⟨16,0⟩,4⟩,
     ⟨15104,[73,79],⟨16,0⟩,4⟩,
     ⟨2960384,[79],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨279363584,[],⟨16,0⟩,8⟩,
     ⟨60416,[71,73],⟨16,0⟩,8⟩,
     ⟨60416,[71,79],⟨16,0⟩,8⟩])
    (.leaf [⟨60416,[73,79],⟨16,0⟩,8⟩,
     ⟨60416,[73,83],⟨16,0⟩,4⟩,
     ⟨60416,[71,89],⟨16,0⟩,4⟩,
     ⟨60416,[73,89],⟨16,0⟩,4⟩]))
    (.node
    (.leaf [⟨60416,[79,89],⟨16,0⟩,4⟩,
     ⟨60416,[83,89],⟨16,0⟩,4⟩,
     ⟨812957696,[],⟨16,0⟩,-4⟩,
     ⟨11841536,[79],⟨16,0⟩,16⟩])
    (.leaf [⟨11841536,[83],⟨16,0⟩,4⟩,
     ⟨11841536,[89],⟨16,0⟩,4⟩,
     ⟨17460224,[73],⟨16,0⟩,4⟩,
     ⟨3776,[71,73,79],⟨16,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1932828672,[],⟨16,0⟩,-8⟩,
     ⟨3221381120,[],⟨16,0⟩,-8⟩,
     ⟨47366144,[79],⟨16,0⟩,8⟩])
    (.leaf [⟨47366144,[89],⟨16,0⟩,4⟩,
     ⟨69840896,[73],⟨16,0⟩,16⟩,
     ⟨5476347904,[],⟨16,0⟩,-8⟩,
     ⟨15104,[71,73,79],⟨16,0⟩,16⟩]))
    (.node
    (.leaf [⟨69840896,[89],⟨16,0⟩,4⟩,
     ⟨15104,[71,73,83],⟨16,0⟩,4⟩,
     ⟨15104,[71,73,89],⟨16,0⟩,4⟩,
     ⟨7087038464,[],⟨16,0⟩,-8⟩])
    (.leaf [⟨15104,[73,79,83],⟨16,0⟩,4⟩,
     ⟨15104,[71,79,89],⟨16,0⟩,4⟩,
     ⟨15104,[73,79,89],⟨16,0⟩,4⟩,
     ⟨15104,[71,83,89],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨15104,[73,83,89],⟨16,0⟩,4⟩,
     ⟨15104,[79,83,89],⟨16,0⟩,4⟩,
     ⟨9019867136,[],⟨16,0⟩,-16⟩])
    (.leaf [⟨9664143360,[],⟨16,0⟩,-8⟩,
     ⟨203239424,[71],⟨16,0⟩,-4⟩,
     ⟨203239424,[79],⟨16,0⟩,-4⟩,
     ⟨203239424,[83],⟨16,0⟩,-4⟩]))
    (.node
    (.leaf [⟨2960384,[79,83],⟨16,0⟩,4⟩,
     ⟨279363584,[73],⟨16,0⟩,8⟩,
     ⟨2960384,[79,89],⟨16,0⟩,4⟩,
     ⟨2960384,[83,89],⟨16,0⟩,4⟩])
    (.leaf [⟨21905391616,[],⟨16,0⟩,-16⟩,
     ⟨60416,[71,73,79],⟨16,0⟩,8⟩,
     ⟨279363584,[89],⟨16,0⟩,4⟩,
     ⟨60416,[71,73,89],⟨16,0⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨60416,[73,79,83],⟨16,0⟩,4⟩,
     ⟨60416,[71,79,89],⟨16,0⟩,4⟩,
     ⟨60416,[79,83,89],⟨16,0⟩,4⟩])
    (.leaf [⟨35435192320,[],⟨16,0⟩,-8⟩,
     ⟨812957696,[71],⟨16,0⟩,-4⟩,
     ⟨11841536,[79,83],⟨16,0⟩,8⟩,
     ⟨11841536,[79,89],⟨16,0⟩,8⟩]))
    (.node
    (.leaf [⟨11841536,[83,89],⟨16,0⟩,4⟩,
     ⟨17460224,[73,83],⟨16,0⟩,4⟩,
     ⟨109526958080,[],⟨16,0⟩,-8⟩,
     ⟨17460224,[73,89],⟨16,0⟩,4⟩])
    (.leaf [⟨3776,[71,73,79,83],⟨16,0⟩,4⟩,
     ⟨17460224,[83,89],⟨16,0⟩,4⟩,
     ⟨3776,[71,73,79,89],⟨16,0⟩,4⟩,
     ⟨3776,[71,73,83,89],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨3776,[71,79,83,89],⟨16,0⟩,4⟩,
     ⟨3776,[73,79,83,89],⟨16,0⟩,4⟩,
     ⟨177820237824,[],⟨16,0⟩,-8⟩])
    (.leaf [⟨234944774144,[],⟨16,0⟩,-4⟩,
     ⟨50809856,[71,79],⟨16,0⟩,-4⟩,
     ⟨50809856,[71,83],⟨16,0⟩,-4⟩,
     ⟨306675482624,[],⟨16,0⟩,-8⟩]))
    (.node
    (.leaf [⟨50809856,[79,83],⟨16,0⟩,-4⟩,
     ⟨416202440704,[],⟨16,0⟩,-16⟩,
     ⟨69840896,[73,83],⟨16,0⟩,8⟩,
     ⟨740096,[79,83,89],⟨16,0⟩,4⟩])
    (.leaf [⟨438107832320,[],⟨16,0⟩,-8⟩,
     ⟨69840896,[73,89],⟨16,0⟩,8⟩,
     ⟨503824007168,[],⟨16,0⟩,-8⟩,
     ⟨15104,[71,73,79,83],⟨16,0⟩,8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨69840896,[83,89],⟨16,0⟩,8⟩,
     ⟨15104,[71,73,79,89],⟨16,0⟩,8⟩,
     ⟨15104,[71,73,83,89],⟨16,0⟩,4⟩])
    (.leaf [⟨15104,[71,79,83,89],⟨16,0⟩,8⟩,
     ⟨635256356864,[],⟨16,0⟩,-8⟩,
     ⟨15104,[73,79,83,89],⟨16,0⟩,4⟩,
     ⟨652007538688,[],⟨16,0⟩,-8⟩]))
    (.node
    (.leaf [⟨829827776512,[],⟨16,0⟩,-8⟩,
     ⟨939779096576,[],⟨16,0⟩,-8⟩,
     ⟨203239424,[71,79],⟨16,0⟩,-8⟩,
     ⟨203239424,[71,83],⟨16,0⟩,-4⟩])
    (.leaf [⟨203239424,[79,83],⟨16,0⟩,-4⟩,
     ⟨1664809762816,[],⟨16,0⟩,-8⟩,
     ⟨2960384,[79,83,89],⟨16,0⟩,12⟩,
     ⟨4365056,[73,83,89],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨944,[71,73,79,83,89],⟨16,0⟩,4⟩,
     ⟨58736193536,[83],⟨16,0⟩,-4⟩,
     ⟨5344915554304,[],⟨16,0⟩,-8⟩])
    (.leaf [⟨12702464,[71,79,83],⟨16,0⟩,-4⟩,
     ⟨11841536,[79,83,89],⟨16,0⟩,4⟩,
     ⟨17460224,[73,83,89],⟨16,0⟩,12⟩,
     ⟨10076480143360,[],⟨16,0⟩,-8⟩]))
    (.node
    (.leaf [⟨3776,[71,73,79,83,89],⟨16,0⟩,12⟩,
     ⟨234944774144,[83],⟨16,0⟩,-12⟩,
     ⟨50809856,[71,79,83],⟨16,0⟩,-12⟩,
     ⟨35574355984384,[],⟨16,0⟩,-8⟩])
    (.leaf [⟨69840896,[73,83,89],⟨16,0⟩,4⟩,
     ⟨15104,[71,73,79,83,89],⟨16,0⟩,4⟩,
     ⟨939779096576,[83],⟨16,0⟩,-4⟩,
     ⟨203239424,[71,79,83],⟨16,0⟩,-4⟩]))))))

def slice2 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨152879104,[],⟨12,0⟩,-8⟩,
     ⟨161069056,[],⟨12,0⟩,-8⟩,
     ⟨88064,[73,97],⟨12,0⟩,4⟩,
     ⟨88064,[89,97],⟨12,0⟩,4⟩])
    (.leaf [⟨17260544,[97],⟨12,0⟩,4⟩,
     ⟨2489745408,[],⟨12,0⟩,-8⟩,
     ⟨5197889536,[],⟨12,0⟩,-8⟩,
     ⟨22016,[71,73,97],⟨12,0⟩,4⟩]))
    (.node
    (.leaf [⟨12241248256,[],⟨12,0⟩,-8⟩,
     ⟨22016,[73,79,97],⟨12,0⟩,4⟩,
     ⟨22016,[71,89,97],⟨12,0⟩,4⟩,
     ⟨22016,[73,89,97],⟨12,0⟩,4⟩])
    (.leaf [⟨14818353152,[],⟨12,0⟩,-8⟩,
     ⟨22016,[79,89,97],⟨12,0⟩,4⟩,
     ⟨338518016,[73],⟨12,0⟩,-4⟩,
     ⟨296247296,[97],⟨12,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨338518016,[89],⟨12,0⟩,-4⟩,
     ⟨4315136,[79,97],⟨12,0⟩,4⟩,
     ⟨4315136,[89,97],⟨12,0⟩,4⟩,
     ⟨48964993024,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨59273412608,[],⟨12,0⟩,-8⟩,
     ⟨66349531136,[],⟨12,0⟩,-4⟩,
     ⟨17260544,[79,97],⟨12,0⟩,4⟩,
     ⟨17260544,[89,97],⟨12,0⟩,4⟩]))
    (.node
    (.leaf [⟨25450496,[73,97],⟨12,0⟩,4⟩,
     ⟨5504,[71,73,79,97],⟨12,0⟩,4⟩,
     ⟨25450496,[89,97],⟨12,0⟩,4⟩,
     ⟨5504,[71,73,89,97],⟨12,0⟩,4⟩])
    (.leaf [⟨265398124544,[],⟨12,0⟩,-4⟩,
     ⟨5504,[71,79,89,97],⟨12,0⟩,4⟩,
     ⟨5504,[73,79,89,97],⟨12,0⟩,4⟩,
     ⟨84629504,[71,73],⟨12,0⟩,-4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨74061824,[71,97],⟨12,0⟩,-4⟩,
     ⟨84629504,[71,89],⟨12,0⟩,-4⟩,
     ⟨84629504,[73,89],⟨12,0⟩,-4⟩,
     ⟨74061824,[79,97],⟨12,0⟩,-4⟩])
    (.leaf [⟨101801984,[73,97],⟨12,0⟩,4⟩,
     ⟨1078784,[79,89,97],⟨12,0⟩,4⟩,
     ⟨829827776512,[],⟨12,0⟩,-8⟩,
     ⟨22016,[71,73,79,97],⟨12,0⟩,4⟩]))
    (.node
    (.leaf [⟨101801984,[89,97],⟨12,0⟩,4⟩,
     ⟨22016,[71,73,89,97],⟨12,0⟩,4⟩,
     ⟨22016,[71,79,89,97],⟨12,0⟩,4⟩,
     ⟨1138774605824,[],⟨12,0⟩,4⟩])
    (.leaf [⟨16587382784,[89],⟨12,0⟩,-4⟩,
     ⟨1664809762816,[],⟨12,0⟩,-8⟩,
     ⟨338518016,[71,73],⟨12,0⟩,-4⟩,
     ⟨296247296,[71,97],⟨12,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨338518016,[71,89],⟨12,0⟩,-4⟩,
     ⟨4315136,[79,89,97],⟨12,0⟩,8⟩,
     ⟨6362624,[73,89,97],⟨12,0⟩,4⟩,
     ⟨1376,[71,73,79,89,97],⟨12,0⟩,4⟩])
    (.leaf [⟨66349531136,[89],⟨12,0⟩,-8⟩,
     ⟨85615468544,[97],⟨12,0⟩,-4⟩,
     ⟨21157376,[71,73,89],⟨12,0⟩,-4⟩,
     ⟨18515456,[71,79,97],⟨12,0⟩,-4⟩]))
    (.node
    (.leaf [⟨25450496,[73,89,97],⟨12,0⟩,8⟩,
     ⟨5504,[71,73,79,89,97],⟨12,0⟩,8⟩,
     ⟨284693651456,[71],⟨12,0⟩,4⟩,
     ⟨28214144401408,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨342461874176,[97],⟨12,0⟩,-8⟩,
     ⟨84629504,[71,73,89],⟨12,0⟩,-8⟩,
     ⟨74061824,[71,79,97],⟨12,0⟩,-8⟩,
     ⟨1138774605824,[71],⟨12,0⟩,8⟩])))))

def slice3 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨34816,[97],⟨2,0⟩,4⟩,
     ⟨34816,[101],⟨2,0⟩,4⟩,
     ⟨8704,[73,97],⟨2,0⟩,4⟩,
     ⟨8704,[73,101],⟨2,0⟩,4⟩])
    (.leaf [⟨8704,[97,101],⟨2,0⟩,4⟩,
     ⟨34816,[73,97],⟨2,0⟩,4⟩,
     ⟨254713856,[],⟨2,0⟩,-8⟩,
     ⟨34816,[73,101],⟨2,0⟩,4⟩]))
    (.node
    (.leaf [⟨34816,[89,97],⟨2,0⟩,4⟩,
     ⟨34816,[89,101],⟨2,0⟩,4⟩,
     ⟨34816,[97,101],⟨2,0⟩,4⟩,
     ⟨484777984,[],⟨2,0⟩,-4⟩])
    (.leaf [⟨2176,[73,97,101],⟨2,0⟩,4⟩,
     ⟨1939111936,[],⟨2,0⟩,-4⟩,
     ⟨5094277120,[],⟨2,0⟩,-8⟩,
     ⟨8704,[73,83,97],⟨2,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨8704,[73,83,101],⟨2,0⟩,4⟩,
     ⟨8704,[73,89,97],⟨2,0⟩,4⟩,
     ⟨8704,[73,89,101],⟨2,0⟩,4⟩,
     ⟨8704,[73,97,101],⟨2,0⟩,8⟩])
    (.leaf [⟨8704,[83,89,97],⟨2,0⟩,4⟩,
     ⟨8704,[83,89,101],⟨2,0⟩,4⟩,
     ⟨8704,[89,97,101],⟨2,0⟩,4⟩,
     ⟨121194496,[73],⟨2,0⟩,-4⟩]))
    (.node
    (.leaf [⟨117121024,[97],⟨2,0⟩,-4⟩,
     ⟨117121024,[101],⟨2,0⟩,-4⟩,
     ⟨257499136,[73],⟨2,0⟩,4⟩,
     ⟨19358253056,[],⟨2,0⟩,-8⟩])
    (.leaf [⟨257499136,[89],⟨2,0⟩,4⟩,
     ⟨484777984,[73],⟨2,0⟩,-8⟩,
     ⟨484777984,[89],⟨2,0⟩,-4⟩,
     ⟨2176,[73,83,89,97],⟨2,0⟩,4⟩,
     ⟨2176,[73,83,89,101],⟨2,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2176,[73,83,97,101],⟨2,0⟩,4⟩,
     ⟨2176,[73,89,97,101],⟨2,0⟩,4⟩,
     ⟨2176,[83,89,97,101],⟨2,0⟩,4⟩,
     ⟨29280256,[83,97],⟨2,0⟩,-4⟩])
    (.leaf [⟨29280256,[83,101],⟨2,0⟩,-4⟩,
     ⟨29280256,[97,101],⟨2,0⟩,-4⟩,
     ⟨64374784,[73,89],⟨2,0⟩,4⟩,
     ⟨64374784,[73,97],⟨2,0⟩,4⟩]))
    (.node
    (.leaf [⟨8704,[73,83,97,101],⟨2,0⟩,4⟩,
     ⟨64374784,[89,97],⟨2,0⟩,4⟩,
     ⟨8704,[83,89,97,101],⟨2,0⟩,4⟩,
     ⟨121194496,[73,83],⟨2,0⟩,-4⟩])
    (.leaf [⟨121194496,[73,89],⟨2,0⟩,-4⟩,
     ⟨866227093504,[],⟨2,0⟩,-4⟩,
     ⟨121194496,[83,89],⟨2,0⟩,-4⟩,
     ⟨1630793138176,[],⟨2,0⟩,4⟩,
     ⟨1664809762816,[],⟨2,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨257499136,[73,97],⟨2,0⟩,4⟩,
     ⟨257499136,[89,97],⟨2,0⟩,4⟩,
     ⟨2541025427456,[],⟨2,0⟩,-8⟩,
     ⟨544,[73,83,89,97,101],⟨2,0⟩,4⟩])
    (.leaf [⟨484777984,[73,83],⟨2,0⟩,-4⟩,
     ⟨484777984,[83,89],⟨2,0⟩,-4⟩,
     ⟨7320064,[83,97,101],⟨2,0⟩,-4⟩,
     ⟨16093696,[73,89,97],⟨2,0⟩,4⟩]))
    (.node
    (.leaf [⟨2176,[73,83,89,97,101],⟨2,0⟩,4⟩,
     ⟨30298624,[73,83,89],⟨2,0⟩,-4⟩,
     ⟨216556773376,[97],⟨2,0⟩,-4⟩,
     ⟨29280256,[83,97,101],⟨2,0⟩,-4⟩])
    (.leaf [⟨407698284544,[83],⟨2,0⟩,4⟩,
     ⟨64374784,[73,89,97],⟨2,0⟩,4⟩,
     ⟨121194496,[73,83,89],⟨2,0⟩,-4⟩,
     ⟨866227093504,[97],⟨2,0⟩,-4⟩,
     ⟨1630793138176,[83],⟨2,0⟩,4⟩])))))

def slice4 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨14336,[97],⟨1,0⟩,4⟩,
     ⟨14336,[101],⟨1,0⟩,4⟩,
     ⟨19539968,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨3584,[79,97],⟨1,0⟩,4⟩,
     ⟨3584,[79,101],⟨1,0⟩,4⟩,
     ⟨3584,[97,101],⟨1,0⟩,4⟩,
     ⟨51552256,[],⟨1,0⟩,-16⟩]))
    (.node
    (.leaf [⟨55107584,[],⟨1,0⟩,-4⟩,
     ⟨14336,[79,97],⟨1,0⟩,4⟩,
     ⟨14336,[79,101],⟨1,0⟩,4⟩,
     ⟨115032064,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨14336,[89,97],⟨1,0⟩,4⟩,
     ⟨14336,[89,101],⟨1,0⟩,4⟩,
     ⟨14336,[97,101],⟨1,0⟩,4⟩,
     ⟨199614464,[],⟨1,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨220430336,[],⟨1,0⟩,-4⟩,
     ⟨896,[79,97,101],⟨1,0⟩,4⟩,
     ⟨798457856,[],⟨1,0⟩,-4⟩])
    (.leaf [⟨13776896,[101],⟨1,0⟩,-4⟩,
     ⟨3584,[79,89,97],⟨1,0⟩,4⟩,
     ⟨3584,[79,89,101],⟨1,0⟩,4⟩,
     ⟨3584,[83,89,97],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨3584,[83,89,101],⟨1,0⟩,4⟩,
     ⟨3584,[79,97,101],⟨1,0⟩,8⟩,
     ⟨3584,[89,97,101],⟨1,0⟩,4⟩,
     ⟨3204554752,[],⟨1,0⟩,-8⟩])
    (.leaf [⟨49903616,[79],⟨1,0⟩,-4⟩,
     ⟨55107584,[89],⟨1,0⟩,-4⟩,
     ⟨55107584,[101],⟨1,0⟩,-8⟩,
     ⟨106029056,[89],⟨1,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨12166332416,[],⟨1,0⟩,-8⟩,
     ⟨199614464,[79],⟨1,0⟩,-8⟩,
     ⟨199614464,[89],⟨1,0⟩,-4⟩])
    (.leaf [⟨896,[79,83,89,97],⟨1,0⟩,4⟩,
     ⟨896,[79,83,89,101],⟨1,0⟩,4⟩,
     ⟨896,[79,89,97,101],⟨1,0⟩,4⟩,
     ⟨896,[83,89,97,101],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨13776896,[83,89],⟨1,0⟩,-4⟩,
     ⟨13776896,[89,101],⟨1,0⟩,-4⟩,
     ⟨26507264,[79,89],⟨1,0⟩,4⟩,
     ⟨3584,[79,83,89,97],⟨1,0⟩,4⟩])
    (.leaf [⟨3584,[79,83,89,101],⟨1,0⟩,4⟩,
     ⟨26507264,[89,97],⟨1,0⟩,4⟩,
     ⟨3584,[83,89,97,101],⟨1,0⟩,4⟩,
     ⟨49903616,[79,89],⟨1,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨49903616,[83,89],⟨1,0⟩,-4⟩,
     ⟨55107584,[83,89],⟨1,0⟩,-4⟩,
     ⟨106029056,[79,89],⟨1,0⟩,4⟩])
    (.leaf [⟨106029056,[89,97],⟨1,0⟩,4⟩,
     ⟨224,[79,83,89,97,101],⟨1,0⟩,4⟩,
     ⟨199614464,[83,89],⟨1,0⟩,-4⟩,
     ⟨3444224,[83,89,101],⟨1,0⟩,-4⟩]))
    (.node
    (.leaf [⟨6626816,[79,89,97],⟨1,0⟩,4⟩,
     ⟨896,[79,83,89,97,101],⟨1,0⟩,8⟩,
     ⟨12475904,[79,83,89],⟨1,0⟩,-4⟩,
     ⟨101893922816,[89],⟨1,0⟩,-4⟩])
    (.leaf [⟨13776896,[83,89,101],⟨1,0⟩,-8⟩,
     ⟨26507264,[79,89,97],⟨1,0⟩,8⟩,
     ⟨49903616,[79,83,89],⟨1,0⟩,-8⟩,
     ⟨407575691264,[89],⟨1,0⟩,-8⟩])))))

def slice5 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨2729984,[],⟨10,0⟩,-8⟩,
     ⟨126976,[101],⟨10,0⟩,4⟩,
     ⟨32759808,[],⟨10,0⟩,-8⟩,
     ⟨40267264,[],⟨10,0⟩,-8⟩,
     ⟨54599680,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨120119296,[],⟨10,0⟩,-8⟩,
     ⟨161069056,[],⟨10,0⟩,-24⟩,
     ⟨207478784,[],⟨10,0⟩,-8⟩,
     ⟨31744,[71,101],⟨10,0⟩,4⟩,
     ⟨31744,[73,101],⟨10,0⟩,4⟩]))
    (.node
    (.leaf [⟨316678144,[],⟨10,0⟩,-8⟩,
     ⟨483207168,[],⟨10,0⟩,-8⟩,
     ⟨6221824,[101],⟨10,0⟩,4⟩,
     ⟨644276224,[],⟨10,0⟩,-16⟩,
     ⟨655196160,[],⟨10,0⟩,-8⟩])
    (.node
    (.leaf [⟨805345280,[],⟨10,0⟩,-8⟩,
     ⟨1771759616,[],⟨10,0⟩,-8⟩,
     ⟨1932828672,[],⟨10,0⟩,-16⟩])
    (.leaf [⟨2402385920,[],⟨10,0⟩,-8⟩,
     ⟨24887296,[101],⟨10,0⟩,4⟩,
     ⟨3060312064,[],⟨10,0⟩,-8⟩]))))
    (.node
    (.node
    (.leaf [⟨3221381120,[],⟨10,0⟩,-16⟩,
     ⟨3704588288,[],⟨10,0⟩,-8⟩,
     ⟨3800137728,[],⟨10,0⟩,-8⟩,
     ⟨7936,[71,73,101],⟨10,0⟩,4⟩,
     ⟨7087038464,[],⟨10,0⟩,-16⟩])
    (.node
    (.leaf [⟨12241248256,[],⟨10,0⟩,-16⟩,
     ⟨12885524480,[],⟨10,0⟩,-8⟩,
     ⟨13933838336,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨14818353152,[],⟨10,0⟩,-16⟩,
     ⟨31744,[71,73,101],⟨10,0⟩,4⟩,
     ⟨31744,[73,83,101],⟨10,0⟩,4⟩])))
    (.node
    (.leaf [⟨31744,[83,89,101],⟨10,0⟩,4⟩,
     ⟨31569534976,[],⟨10,0⟩,-8⟩,
     ⟨36723744768,[],⟨10,0⟩,-8⟩,
     ⟨38656573440,[],⟨10,0⟩,-16⟩,
     ⟨39300849664,[],⟨10,0⟩,-8⟩])
    (.node
    (.leaf [⟨44455059456,[],⟨10,0⟩,-8⟩,
     ⟨6221824,[83,101],⟨10,0⟩,4⟩,
     ⟨939114496,[73],⟨10,0⟩,4⟩])
    (.leaf [⟨74091765760,[],⟨10,0⟩,-8⟩,
     ⟨74736041984,[],⟨10,0⟩,-16⟩,
     ⟨939114496,[89],⟨10,0⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.leaf [⟨126278139904,[],⟨10,0⟩,-16⟩,
     ⟨134653730816,[],⟨10,0⟩,-8⟩,
     ⟨141740769280,[],⟨10,0⟩,-16⟩,
     ⟨146894979072,[],⟨10,0⟩,-16⟩,
     ⟨157203398656,[],⟨10,0⟩,-16⟩])
    (.leaf [⟨163001884672,[],⟨10,0⟩,-8⟩,
     ⟨177820237824,[],⟨10,0⟩,-8⟩,
     ⟨184066441216,[],⟨10,0⟩,4⟩,
     ⟨287455379456,[],⟨10,0⟩,-8⟩,
     ⟨296367063040,[],⟨10,0⟩,-16⟩]))
    (.node
    (.leaf [⟨7936,[71,73,83,101],⟨10,0⟩,4⟩,
     ⟨371588661248,[],⟨10,0⟩,-8⟩,
     ⟨7936,[71,83,89,101],⟨10,0⟩,4⟩,
     ⟨7936,[73,83,89,101],⟨10,0⟩,4⟩,
     ⟨471610195968,[],⟨10,0⟩,-8⟩])
    (.node
    (.leaf [⟨538614923264,[],⟨10,0⟩,-16⟩,
     ⟨652007538688,[],⟨10,0⟩,-8⟩,
     ⟨889101189120,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨106786816,[83,101],⟨10,0⟩,-4⟩,
     ⟨1555456,[83,89,101],⟨10,0⟩,4⟩,
     ⟨234778624,[71,73],⟨10,0⟩,4⟩]))))
    (.node
    (.node
    (.leaf [⟨234778624,[71,89],⟨10,0⟩,4⟩,
     ⟨234778624,[73,89],⟨10,0⟩,4⟩,
     ⟨1729237385216,[],⟨10,0⟩,-8⟩,
     ⟨1886440783872,[],⟨10,0⟩,-8⟩,
     ⟨2904397217792,[],⟨10,0⟩,-8⟩])
    (.node
    (.leaf [⟨3159181164544,[],⟨10,0⟩,-4⟩,
     ⟨3260037693440,[],⟨10,0⟩,-8⟩,
     ⟨3556404756480,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨46016610304,[89],⟨10,0⟩,4⟩,
     ⟨6221824,[83,89,101],⟨10,0⟩,4⟩,
     ⟨6916949540864,[],⟨10,0⟩,-8⟩])))
    (.node
    (.leaf [⟨1984,[71,73,83,89,101],⟨10,0⟩,4⟩,
     ⟨11617588871168,[],⟨10,0⟩,-8⟩,
     ⟨13040150773760,[],⟨10,0⟩,-8⟩,
     ⟨26696704,[71,83,101],⟨10,0⟩,-4⟩,
     ⟨184066441216,[89],⟨10,0⟩,4⟩])
    (.node
    (.leaf [⟨58694656,[71,73,89],⟨10,0⟩,4⟩,
     ⟨7936,[71,73,83,89,101],⟨10,0⟩,4⟩,
     ⟨789795291136,[71],⟨10,0⟩,-4⟩])
    (.leaf [⟨106786816,[71,83,101],⟨10,0⟩,-4⟩,
     ⟨234778624,[71,73,89],⟨10,0⟩,4⟩,
     ⟨3159181164544,[71],⟨10,0⟩,-4⟩]))))))

def slice6 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨121856,[],⟨6,0⟩,-8⟩,
     ⟨487424,[],⟨6,0⟩,-16⟩,
     ⟨1079296,[],⟨6,0⟩,-8⟩])
    (.leaf [⟨5404672,[],⟨6,0⟩,-8⟩,
     ⟨12888064,[],⟨6,0⟩,-16⟩,
     ⟨15110144,[],⟨6,0⟩,-8⟩,
     ⟨19984384,[],⟨6,0⟩,-8⟩]))
    (.node
    (.leaf [⟨21585920,[],⟨6,0⟩,-8⟩,
     ⟨21618688,[],⟨6,0⟩,-16⟩,
     ⟨22908928,[],⟨6,0⟩,-8⟩,
     ⟨25833472,[],⟨6,0⟩,-8⟩])
    (.leaf [⟨51552256,[],⟨6,0⟩,-8⟩,
     ⟨60440576,[],⟨6,0⟩,-8⟩,
     ⟨79937536,[],⟨6,0⟩,-8⟩,
     ⟨82026496,[],⟨6,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨91635712,[],⟨6,0⟩,-8⟩,
     ⟨103333888,[],⟨6,0⟩,-8⟩,
     ⟨130629632,[],⟨6,0⟩,-8⟩,
     ⟨177004544,[],⟨6,0⟩,-8⟩])
    (.leaf [⟨228810752,[],⟨6,0⟩,-8⟩,
     ⟨670179328,[],⟨6,0⟩,-8⟩,
     ⟨886366208,[],⟨6,0⟩,-8⟩,
     ⟨1016078336,[],⟨6,0⟩,-8⟩]))
    (.node
    (.leaf [⟨1145790464,[],⟨6,0⟩,-8⟩,
     ⟨200704,[79,97],⟨6,0⟩,4⟩,
     ⟨200704,[79,101],⟨6,0⟩,4⟩,
     ⟨2113642496,[],⟨6,0⟩,-8⟩])
    (.leaf [⟨2140307456,[],⟨6,0⟩,-8⟩,
     ⟨2422956032,[],⟨6,0⟩,-8⟩,
     ⟨2478063616,[],⟨6,0⟩,-8⟩,
     ⟨2680717312,[],⟨6,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2732269568,[],⟨6,0⟩,-16⟩,
     ⟨3086024704,[],⟨6,0⟩,-4⟩,
     ⟨3203350528,[],⟨6,0⟩,-8⟩,
     ⟨3540090880,[],⟨6,0⟩,-8⟩])
    (.leaf [⟨3545464832,[],⟨6,0⟩,-8⟩,
     ⟨3757064192,[],⟨6,0⟩,-8⟩,
     ⟨4064313344,[],⟨6,0⟩,-8⟩,
     ⟨4576215040,[],⟨6,0⟩,-8⟩]))
    (.node
    (.leaf [⟨4583161856,[],⟨6,0⟩,-8⟩,
     ⟨5793808384,[],⟨6,0⟩,-8⟩,
     ⟨1183744,[73,97],⟨6,0⟩,4⟩,
     ⟨1183744,[73,101],⟨6,0⟩,4⟩])
    (.leaf [⟨9129066496,[],⟨6,0⟩,-8⟩,
     ⟨9691824128,[],⟨6,0⟩,-8⟩,
     ⟨256,[71,73,79,97],⟨6,0⟩,4⟩,
     ⟨256,[71,73,79,101],⟨6,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨13452345344,[],⟨6,0⟩,-8⟩,
     ⟨13816004608,[],⟨6,0⟩,-8⟩,
     ⟨17389617152,[],⟨6,0⟩,-8⟩,
     ⟨3936256,[71,73],⟨6,0⟩,-4⟩])
    (.leaf [⟨50176,[79,97,101],⟨6,0⟩,4⟩,
     ⟨771506176,[101],⟨6,0⟩,-4⟩,
     ⟨109909409792,[],⟨6,0⟩,-8⟩,
     ⟨142078017536,[],⟨6,0⟩,-8⟩]))
    (.node
    (.leaf [⟨166636847104,[],⟨6,0⟩,-8⟩,
     ⟨295936,[73,97,101],⟨6,0⟩,4⟩,
     ⟨2794602496,[79],⟨6,0⟩,-4⟩,
     ⟨64,[71,73,79,97,101],⟨6,0⟩,4⟩])
    (.leaf [⟨397364789248,[],⟨6,0⟩,-8⟩,
     ⟨984064,[71,73,101],⟨6,0⟩,-4⟩,
     ⟨16482451456,[73],⟨6,0⟩,-4⟩,
     ⟨3564544,[71,73,79],⟨6,0⟩,-4⟩])))))

def slice7 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨40267264,[],⟨16,12⟩,-8⟩,
     ⟨161069056,[],⟨16,12⟩,-24⟩,
     ⟨483207168,[],⟨16,12⟩,-8⟩,
     ⟨644276224,[],⟨16,12⟩,-16⟩,
     ⟨805345280,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨20783104,[73],⟨16,12⟩,4⟩,
     ⟨1771759616,[],⟨16,12⟩,-8⟩,
     ⟨20783104,[89],⟨16,12⟩,4⟩,
     ⟨1932828672,[],⟨16,12⟩,-16⟩,
     ⟨3060312064,[],⟨16,12⟩,-8⟩]))
    (.node
    (.leaf [⟨3221381120,[],⟨16,12⟩,-16⟩,
     ⟨3704588288,[],⟨16,12⟩,-8⟩,
     ⟨4073488384,[],⟨16,12⟩,4⟩,
     ⟨7087038464,[],⟨16,12⟩,-16⟩,
     ⟨12241248256,[],⟨16,12⟩,-16⟩])
    (.node
    (.leaf [⟨12885524480,[],⟨16,12⟩,-8⟩,
     ⟨14818353152,[],⟨16,12⟩,-16⟩,
     ⟨18684010496,[],⟨16,12⟩,-16⟩])
    (.leaf [⟨5195776,[71,73],⟨16,12⟩,4⟩,
     ⟨5195776,[73,79],⟨16,12⟩,4⟩,
     ⟨31569534976,[],⟨16,12⟩,-8⟩]))))
    (.node
    (.node
    (.leaf [⟨5195776,[71,89],⟨16,12⟩,4⟩,
     ⟨5195776,[73,89],⟨16,12⟩,4⟩,
     ⟨5195776,[79,89],⟨16,12⟩,4⟩,
     ⟨36723744768,[],⟨16,12⟩,-8⟩,
     ⟨38656573440,[],⟨16,12⟩,-16⟩])
    (.leaf [⟨39300849664,[],⟨16,12⟩,-8⟩,
     ⟨44455059456,[],⟨16,12⟩,-8⟩,
     ⟨69914361856,[],⟨16,12⟩,-4⟩,
     ⟨74091765760,[],⟨16,12⟩,-8⟩,
     ⟨1018372096,[79],⟨16,12⟩,4⟩]))
    (.node
    (.leaf [⟨1018372096,[89],⟨16,12⟩,4⟩,
     ⟨126278139904,[],⟨16,12⟩,-16⟩,
     ⟨134653730816,[],⟨16,12⟩,-8⟩,
     ⟨141740769280,[],⟨16,12⟩,-16⟩,
     ⟨146894979072,[],⟨16,12⟩,-16⟩])
    (.node
    (.leaf [⟨157203398656,[],⟨16,12⟩,-16⟩,
     ⟨163001884672,[],⟨16,12⟩,-8⟩,
     ⟨177820237824,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨224208125952,[],⟨16,12⟩,-16⟩,
     ⟨296367063040,[],⟨16,12⟩,-16⟩,
     ⟨4073488384,[79],⟨16,12⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.leaf [⟨4073488384,[89],⟨16,12⟩,4⟩,
     ⟨6006317056,[73],⟨16,12⟩,4⟩,
     ⟨471610195968,[],⟨16,12⟩,-8⟩,
     ⟨1298944,[71,73,79],⟨16,12⟩,4⟩,
     ⟨6006317056,[89],⟨16,12⟩,4⟩])
    (.leaf [⟨538614923264,[],⟨16,12⟩,-16⟩,
     ⟨1298944,[71,73,89],⟨16,12⟩,4⟩,
     ⟨1298944,[71,79,89],⟨16,12⟩,4⟩,
     ⟨652007538688,[],⟨16,12⟩,-8⟩,
     ⟨1298944,[73,79,89],⟨16,12⟩,4⟩]))
    (.node
    (.leaf [⟨822096461824,[],⟨16,12⟩,-16⟩,
     ⟨889101189120,[],⟨16,12⟩,-8⟩,
     ⟨1046304587776,[],⟨16,12⟩,-8⟩,
     ⟨17478590464,[71],⟨16,12⟩,-4⟩,
     ⟨17478590464,[79],⟨16,12⟩,-4⟩])
    (.node
    (.leaf [⟨1729237385216,[],⟨16,12⟩,-8⟩,
     ⟨24025268224,[73],⟨16,12⟩,4⟩,
     ⟨254593024,[79,89],⟨16,12⟩,4⟩])
    (.leaf [⟨1886440783872,[],⟨16,12⟩,-8⟩,
     ⟨2015296028672,[],⟨16,12⟩,-8⟩,
     ⟨5195776,[71,73,79],⟨16,12⟩,4⟩]))))
    (.node
    (.node
    (.leaf [⟨24025268224,[89],⟨16,12⟩,4⟩,
     ⟨5195776,[71,73,89],⟨16,12⟩,4⟩,
     ⟨2541025427456,[],⟨16,12⟩,-16⟩,
     ⟨5195776,[71,79,89],⟨16,12⟩,4⟩,
     ⟨2904397217792,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨3260037693440,[],⟨16,12⟩,-8⟩,
     ⟨3556404756480,[],⟨16,12⟩,-8⟩,
     ⟨69914361856,[71],⟨16,12⟩,-4⟩,
     ⟨6916949540864,[],⟨16,12⟩,-8⟩,
     ⟨1018372096,[79,89],⟨16,12⟩,8⟩]))
    (.node
    (.leaf [⟨1501579264,[73,89],⟨16,12⟩,4⟩,
     ⟨11617588871168,[],⟨16,12⟩,-8⟩,
     ⟨324736,[71,73,79,89],⟨16,12⟩,4⟩,
     ⟨13040150773760,[],⟨16,12⟩,-8⟩,
     ⟨20205250576384,[],⟨16,12⟩,-4⟩])
    (.node
    (.leaf [⟨4369647616,[71,79],⟨16,12⟩,-4⟩,
     ⟨35574355984384,[],⟨16,12⟩,-8⟩,
     ⟨6006317056,[73,89],⟨16,12⟩,8⟩])
    (.leaf [⟨1298944,[71,73,79,89],⟨16,12⟩,8⟩,
     ⟨80821002305536,[],⟨16,12⟩,-8⟩,
     ⟨17478590464,[71,79],⟨16,12⟩,-8⟩]))))))

def slice8 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨5404672,[],⟨9,0⟩,-8⟩,
     ⟨12888064,[],⟨9,0⟩,-16⟩,
     ⟨21618688,[],⟨9,0⟩,-16⟩])
    (.leaf [⟨51552256,[],⟨9,0⟩,-8⟩,
     ⟨98115584,[],⟨9,0⟩,-16⟩,
     ⟨1662976,[97],⟨9,0⟩,4⟩,
     ⟨1662976,[101],⟨9,0⟩,4⟩]))
    (.node
    (.leaf [⟨670179328,[],⟨9,0⟩,-8⟩,
     ⟨886366208,[],⟨9,0⟩,-8⟩,
     ⟨1016078336,[],⟨9,0⟩,-8⟩,
     ⟨1145790464,[],⟨9,0⟩,-8⟩])
    (.leaf [⟨2113642496,[],⟨9,0⟩,-8⟩,
     ⟨2422956032,[],⟨9,0⟩,-8⟩,
     ⟨2680717312,[],⟨9,0⟩,-8⟩,
     ⟨2732269568,[],⟨9,0⟩,-16⟩])))
    (.node
    (.node
    (.leaf [⟨415744,[79,97],⟨9,0⟩,4⟩,
     ⟨415744,[79,101],⟨9,0⟩,4⟩,
     ⟨415744,[83,97],⟨9,0⟩,4⟩,
     ⟨415744,[83,101],⟨9,0⟩,4⟩])
    (.leaf [⟨3545464832,[],⟨9,0⟩,-8⟩,
     ⟨4064313344,[],⟨9,0⟩,-8⟩,
     ⟨415744,[97,101],⟨9,0⟩,4⟩,
     ⟨4583161856,[],⟨9,0⟩,-8⟩]))
    (.node
    (.leaf [⟨5793808384,[],⟨9,0⟩,-8⟩,
     ⟨6392479744,[],⟨9,0⟩,-4⟩,
     ⟨8454569984,[],⟨9,0⟩,-8⟩,
     ⟨9691824128,[],⟨9,0⟩,-8⟩])
    (.leaf [⟨10929078272,[],⟨9,0⟩,-8⟩,
     ⟨12166332416,[],⟨9,0⟩,-16⟩,
     ⟨12299370496,[],⟨9,0⟩,4⟩,
     ⟨13816004608,[],⟨9,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨23155277824,[],⟨9,0⟩,-4⟩,
     ⟨103936,[79,83,97],⟨9,0⟩,4⟩,
     ⟨103936,[79,83,101],⟨9,0⟩,4⟩,
     ⟨103936,[79,97,101],⟨9,0⟩,4⟩])
    (.leaf [⟨103936,[83,97,101],⟨9,0⟩,4⟩,
     ⟨109909409792,[],⟨9,0⟩,-8⟩,
     ⟨1598119936,[83],⟨9,0⟩,-4⟩,
     ⟨142078017536,[],⟨9,0⟩,-8⟩]))
    (.node
    (.leaf [⟨1598119936,[101],⟨9,0⟩,-4⟩,
     ⟨166636847104,[],⟨9,0⟩,-8⟩,
     ⟨3074842624,[79],⟨9,0⟩,4⟩,
     ⟨415744,[79,83,97],⟨9,0⟩,4⟩])
    (.leaf [⟨415744,[79,83,101],⟨9,0⟩,4⟩,
     ⟨3074842624,[97],⟨9,0⟩,4⟩,
     ⟨415744,[83,97,101],⟨9,0⟩,4⟩,
     ⟨397364789248,[],⟨9,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨5788819456,[79],⟨9,0⟩,-4⟩,
     ⟨5788819456,[83],⟨9,0⟩,-4⟩,
     ⟨6392479744,[83],⟨9,0⟩,-4⟩,
     ⟨12299370496,[79],⟨9,0⟩,4⟩])
    (.leaf [⟨12299370496,[97],⟨9,0⟩,4⟩,
     ⟨25984,[79,83,97,101],⟨9,0⟩,4⟩,
     ⟨23155277824,[83],⟨9,0⟩,-4⟩,
     ⟨399529984,[83,101],⟨9,0⟩,-4⟩]))
    (.node
    (.leaf [⟨768710656,[79,97],⟨9,0⟩,4⟩,
     ⟨103936,[79,83,97,101],⟨9,0⟩,8⟩,
     ⟨1447204864,[79,83],⟨9,0⟩,-4⟩,
     ⟨11819695046656,[],⟨9,0⟩,-4⟩])
    (.leaf [⟨1598119936,[83,101],⟨9,0⟩,-8⟩,
     ⟨3074842624,[79,97],⟨9,0⟩,8⟩,
     ⟨5788819456,[79,83],⟨9,0⟩,-8⟩,
     ⟨47278780186624,[],⟨9,0⟩,-8⟩])))))

def slice9 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨29966336,[],⟨186,0⟩,4⟩,
     ⟨161069056,[],⟨186,0⟩,-8⟩,
     ⟨7491584,[71],⟨186,0⟩,4⟩,
     ⟨7491584,[73],⟨186,0⟩,4⟩])
    (.leaf [⟨1468350464,[],⟨186,0⟩,4⟩,
     ⟨5476347904,[],⟨186,0⟩,-8⟩,
     ⟨5873401856,[],⟨186,0⟩,4⟩,
     ⟨1872896,[71,73],⟨186,0⟩,4⟩]))
    (.node
    (.leaf [⟨12241248256,[],⟨186,0⟩,-8⟩,
     ⟨14818353152,[],⟨186,0⟩,-8⟩,
     ⟨21905391616,[],⟨186,0⟩,-16⟩,
     ⟨7491584,[71,73],⟨186,0⟩,4⟩])
    (.leaf [⟨7491584,[73,83],⟨186,0⟩,4⟩,
     ⟨48964993024,[],⟨186,0⟩,-8⟩,
     ⟨7491584,[83,89],⟨186,0⟩,4⟩,
     ⟨59273412608,[],⟨186,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨103413825536,[],⟨186,0⟩,-8⟩,
     ⟨109526958080,[],⟨186,0⟩,-8⟩,
     ⟨1468350464,[83],⟨186,0⟩,4⟩,
     ⟨413655302144,[],⟨186,0⟩,-8⟩])
    (.leaf [⟨438107832320,[],⟨186,0⟩,-8⟩,
     ⟨1872896,[71,73,83],⟨186,0⟩,4⟩,
     ⟨1872896,[71,83,89],⟨186,0⟩,4⟩,
     ⟨1872896,[73,83,89],⟨186,0⟩,4⟩]))
    (.node
    (.leaf [⟨1046304587776,[],⟨186,0⟩,-8⟩,
     ⟨25201688576,[83],⟨186,0⟩,-4⟩,
     ⟨367087616,[83,89],⟨186,0⟩,4⟩,
     ⟨8893588996096,[],⟨186,0⟩,-8⟩])
    (.leaf [⟨1468350464,[83,89],⟨186,0⟩,4⟩,
     ⟨468224,[71,73,83,89],⟨186,0⟩,4⟩,
     ⟨6300422144,[71,83],⟨186,0⟩,-4⟩,
     ⟨1872896,[71,73,83,89],⟨186,0⟩,4⟩,
     ⟨25201688576,[71,83],⟨186,0⟩,-4⟩]))))

def slice10 : Batch :=
    (.node
    (.node
    (.leaf [⟨19539968,[],⟨6,4⟩,-8⟩,
     ⟨51552256,[],⟨6,4⟩,-8⟩,
     ⟨125198336,[],⟨6,4⟩,-8⟩,
     ⟨1752776704,[],⟨6,4⟩,-8⟩,
     ⟨3204554752,[],⟨6,4⟩,-8⟩])
    (.node
    (.leaf [⟨5102010368,[],⟨6,4⟩,-8⟩,
     ⟨137314304,[97],⟨6,4⟩,4⟩,
     ⟨137314304,[101],⟨6,4⟩,4⟩])
    (.leaf [⟨29696,[71,79,97],⟨6,4⟩,4⟩,
     ⟨29696,[71,79,101],⟨6,4⟩,4⟩,
     ⟨20532527104,[],⟨6,4⟩,-8⟩])))
    (.node
    (.leaf [⟨26542047232,[],⟨6,4⟩,-8⟩,
     ⟨29546807296,[],⟨6,4⟩,-8⟩,
     ⟨456605696,[71],⟨6,4⟩,-4⟩,
     ⟨287455379456,[],⟨6,4⟩,-8⟩,
     ⟨34328576,[97,101],⟨6,4⟩,4⟩])
    (.node
    (.leaf [⟨371588661248,[],⟨6,4⟩,-8⟩,
     ⟨7424,[71,79,97,101],⟨6,4⟩,4⟩,
     ⟨413655302144,[],⟨6,4⟩,-8⟩])
    (.leaf [⟨114151424,[71,101],⟨6,4⟩,-4⟩,
     ⟨1911964368896,[],⟨6,4⟩,-4⟩,
     ⟨413487104,[71,79],⟨6,4⟩,-4⟩]))))

def slice11 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨121856,[],⟨2,1⟩,-8⟩,
     ⟨487424,[],⟨2,1⟩,-16⟩,
     ⟨15110144,[],⟨2,1⟩,-8⟩,
     ⟨19984384,[],⟨2,1⟩,-8⟩])
    (.leaf [⟨22908928,[],⟨2,1⟩,-8⟩,
     ⟨25833472,[],⟨2,1⟩,-8⟩,
     ⟨41918464,[],⟨2,1⟩,-8⟩,
     ⟨487424,[97],⟨2,1⟩,4⟩,
     ⟨487424,[101],⟨2,1⟩,4⟩]))
    (.node
    (.leaf [⟨60440576,[],⟨2,1⟩,-8⟩,
     ⟨79937536,[],⟨2,1⟩,-8⟩,
     ⟨91635712,[],⟨2,1⟩,-8⟩,
     ⟨103333888,[],⟨2,1⟩,-8⟩])
    (.leaf [⟨130629632,[],⟨2,1⟩,-8⟩,
     ⟨121856,[97,101],⟨2,1⟩,4⟩,
     ⟨2478063616,[],⟨2,1⟩,-8⟩,
     ⟨3203350528,[],⟨2,1⟩,-8⟩,
     ⟨3757064192,[],⟨2,1⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨487424,[89,97],⟨2,1⟩,4⟩,
     ⟨487424,[89,101],⟨2,1⟩,4⟩,
     ⟨487424,[97,101],⟨2,1⟩,4⟩,
     ⟨5197889536,[],⟨2,1⟩,-8⟩])
    (.leaf [⟨6786891776,[],⟨2,1⟩,-4⟩,
     ⟨7880671232,[],⟨2,1⟩,-8⟩,
     ⟨9892757504,[],⟨2,1⟩,-8⟩,
     ⟨27147567104,[],⟨2,1⟩,-4⟩,
     ⟨121856,[83,89,97],⟨2,1⟩,4⟩]))
    (.node
    (.leaf [⟨121856,[83,89,101],⟨2,1⟩,4⟩,
     ⟨121856,[89,97,101],⟨2,1⟩,4⟩,
     ⟨3604987904,[89],⟨2,1⟩,4⟩,
     ⟨6786891776,[89],⟨2,1⟩,-4⟩,
     ⟨30464,[83,89,97,101],⟨2,1⟩,4⟩])
    (.leaf [⟨901246976,[89,97],⟨2,1⟩,4⟩,
     ⟨121856,[83,89,97,101],⟨2,1⟩,4⟩,
     ⟨1696722944,[83,89],⟨2,1⟩,-4⟩,
     ⟨3604987904,[89,97],⟨2,1⟩,4⟩,
     ⟨6786891776,[83,89],⟨2,1⟩,-4⟩]))))

def slice12 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨1079296,[],⟨32,0⟩,-8⟩,
     ⟨21585920,[],⟨32,0⟩,-8⟩,
     ⟨82026496,[],⟨32,0⟩,-8⟩,
     ⟨125198336,[],⟨32,0⟩,-8⟩,
     ⟨177004544,[],⟨32,0⟩,-8⟩])
    (.node
    (.leaf [⟨228810752,[],⟨32,0⟩,-8⟩,
     ⟨254713856,[],⟨1308,0⟩,-8⟩,
     ⟨4317184,[101],⟨32,0⟩,4⟩])
    (.leaf [⟨3540090880,[],⟨32,0⟩,-8⟩,
     ⟨4576215040,[],⟨32,0⟩,-8⟩,
     ⟨5094277120,[],⟨1308,0⟩,-8⟩])))
    (.node
    (.leaf [⟨5873401856,[],⟨1308,0⟩,4⟩,
     ⟨1079296,[73,101],⟨32,0⟩,4⟩,
     ⟨13452345344,[],⟨32,0⟩,-8⟩,
     ⟨143015936,[97],⟨12,9⟩,4⟩,
     ⟨17389617152,[],⟨32,0⟩,-8⟩])
    (.node
    (.leaf [⟨18684010496,[],⟨10,4⟩,-8⟩,
     ⟨18684010496,[],⟨934,12⟩,4⟩,
     ⟨19358253056,[],⟨1308,0⟩,-8⟩])
    (.leaf [⟨20532527104,[],⟨32,0⟩,-8⟩,
     ⟨26542047232,[],⟨32,0⟩,-8⟩,
     ⟨3682304,[83,101],⟨10,4⟩,4⟩]))))
    (.node
    (.node
    (.leaf [⟨7491584,[71,73],⟨1308,0⟩,4⟩,
     ⟨108937281536,[],⟨10,4⟩,4⟩,
     ⟨224208125952,[],⟨10,4⟩,-8⟩,
     ⟨224208125952,[],⟨934,12⟩,4⟩,
     ⟨35753984,[79,97],⟨12,9⟩,4⟩])
    (.node
    (.leaf [⟨920576,[71,83,101],⟨10,4⟩,4⟩,
     ⟨549753257984,[],⟨12,9⟩,-4⟩,
     ⟨1079296,[73,83,101],⟨32,0⟩,4⟩])
    (.leaf [⟨1079296,[83,89,101],⟨32,0⟩,4⟩,
     ⟨822096461824,[],⟨10,4⟩,-8⟩,
     ⟨822096461824,[],⟨934,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨125198336,[83,101],⟨32,4⟩,4⟩,
     ⟨18684010496,[71],⟨934,12⟩,-4⟩,
     ⟨27234320384,[71],⟨10,4⟩,4⟩])
    (.leaf [⟨2015296028672,[],⟨32,0⟩,-8⟩,
     ⟨31929892864,[73],⟨32,0⟩,4⟩,
     ⟨2541025427456,[],⟨32,4⟩,-8⟩]))
    (.node
    (.leaf [⟨31929892864,[89],⟨32,0⟩,4⟩,
     ⟨3703867572224,[],⟨32,4⟩,4⟩,
     ⟨269824,[73,83,89,101],⟨32,0⟩,4⟩])
    (.leaf [⟨3630751744,[83,101],⟨32,0⟩,-4⟩,
     ⟨7982473216,[73,89],⟨32,0⟩,4⟩,
     ⟨107412159594496,[],⟨32,0⟩,-4⟩])))))

def slice13 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨2729984,[],⟨12,6⟩,-8⟩,
     ⟨2729984,[],⟨76,12⟩,4⟩,
     ⟨32759808,[],⟨12,6⟩,-8⟩,
     ⟨32759808,[],⟨76,12⟩,4⟩,
     ⟨41918464,[],⟨12,6⟩,-8⟩])
    (.node
    (.leaf [⟨54599680,[],⟨12,6⟩,-8⟩,
     ⟨54599680,[],⟨76,12⟩,4⟩,
     ⟨120119296,[],⟨12,6⟩,-8⟩])
    (.leaf [⟨120119296,[],⟨76,12⟩,4⟩,
     ⟨207478784,[],⟨12,6⟩,-8⟩,
     ⟨207478784,[],⟨76,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨655196160,[],⟨12,6⟩,-8⟩,
     ⟨655196160,[],⟨76,12⟩,4⟩,
     ⟨2402385920,[],⟨12,6⟩,-8⟩])
    (.leaf [⟨2402385920,[],⟨76,12⟩,4⟩,
     ⟨2489745408,[],⟨76,12⟩,4⟩,
     ⟨5197889536,[],⟨12,6⟩,-8⟩]))
    (.node
    (.leaf [⟨7880671232,[],⟨12,6⟩,-8⟩,
     ⟨8437940224,[],⟨129,118⟩,4⟩,
     ⟨9019867136,[],⟨21,12⟩,-8⟩])
    (.leaf [⟨9129066496,[],⟨76,12⟩,4⟩,
     ⟨12166332416,[],⟨1308,4⟩,-8⟩,
     ⟨152879104,[89],⟨21,12⟩,4⟩]))))
    (.node
    (.node
    (.leaf [⟨143015936,[97],⟨129,0⟩,4⟩,
     ⟨2729984,[71,73],⟨76,12⟩,-4⟩,
     ⟨18684010496,[],⟨54,0⟩,-8⟩,
     ⟨3682304,[83,101],⟨54,0⟩,4⟩,
     ⟨869023744,[71],⟨1308,4⟩,4⟩])
    (.node
    (.leaf [⟨108937281536,[],⟨54,0⟩,4⟩,
     ⟨17260544,[79,97],⟨12,6⟩,4⟩,
     ⟨224208125952,[],⟨54,0⟩,-8⟩])
    (.leaf [⟨265398124544,[],⟨12,6⟩,-4⟩,
     ⟨35753984,[79,97],⟨129,0⟩,4⟩,
     ⟨438107832320,[],⟨12,6⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨438772891648,[],⟨129,118⟩,4⟩,
     ⟨920576,[71,83,101],⟨54,0⟩,4⟩,
     ⟨549753257984,[],⟨129,0⟩,-4⟩])
    (.leaf [⟨8437940224,[79],⟨129,118⟩,-4⟩,
     ⟨101801984,[73,97],⟨12,6⟩,4⟩,
     ⟨822096461824,[],⟨54,0⟩,-8⟩]))
    (.node
    (.leaf [⟨22016,[71,73,79,97],⟨12,6⟩,4⟩,
     ⟨1046304587776,[],⟨129,0⟩,-8⟩,
     ⟨1046304587776,[],⟨129,118⟩,4⟩])
    (.leaf [⟨338518016,[71,73],⟨12,6⟩,-4⟩,
     ⟨27234320384,[71],⟨54,0⟩,4⟩,
     ⟨35574355984384,[],⟨12,6⟩,-8⟩])))))

def slice14 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨40267264,[],⟨186,12⟩,4⟩,
     ⟨51552256,[],⟨76,4⟩,-8⟩,
     ⟨161069056,[],⟨186,12⟩,16⟩,
     ⟨3383296,[79],⟨118,1⟩,4⟩])
    (.leaf [⟨316678144,[],⟨64,6⟩,-8⟩,
     ⟨483207168,[],⟨186,12⟩,4⟩,
     ⟨644276224,[],⟨186,12⟩,8⟩,
     ⟨805345280,[],⟨186,12⟩,4⟩,
     ⟨1771759616,[],⟨186,12⟩,4⟩]))
    (.node
    (.leaf [⟨1932828672,[],⟨186,12⟩,12⟩,
     ⟨3060312064,[],⟨186,12⟩,4⟩,
     ⟨3221381120,[],⟨186,12⟩,12⟩,
     ⟨3704588288,[],⟨186,12⟩,4⟩,
     ⟨3800137728,[],⟨64,6⟩,-8⟩])
    (.leaf [⟨5102010368,[],⟨118,1⟩,-8⟩,
     ⟨7087038464,[],⟨186,12⟩,12⟩,
     ⟨8454569984,[],⟨76,4⟩,-8⟩,
     ⟨9664143360,[],⟨186,12⟩,4⟩,
     ⟨10929078272,[],⟨76,4⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨12241248256,[],⟨186,12⟩,12⟩,
     ⟨12885524480,[],⟨186,12⟩,4⟩,
     ⟨13933838336,[],⟨64,6⟩,-8⟩,
     ⟨14818353152,[],⟨186,12⟩,12⟩])
    (.leaf [⟨3682304,[71,101],⟨76,4⟩,4⟩,
     ⟨31569534976,[],⟨186,12⟩,4⟩,
     ⟨35435192320,[],⟨186,12⟩,4⟩,
     ⟨36723744768,[],⟨186,12⟩,4⟩,
     ⟨38656573440,[],⟨186,12⟩,8⟩]))
    (.node
    (.leaf [⟨39300849664,[],⟨186,12⟩,4⟩,
     ⟨44455059456,[],⟨186,12⟩,4⟩,
     ⟨644276224,[73],⟨186,12⟩,-4⟩,
     ⟨48964993024,[],⟨186,12⟩,4⟩,
     ⟨706625536,[73],⟨38,16⟩,4⟩])
    (.leaf [⟨644276224,[89],⟨186,12⟩,-4⟩,
     ⟨59273412608,[],⟨186,12⟩,4⟩,
     ⟨706625536,[89],⟨38,16⟩,4⟩,
     ⟨74091765760,[],⟨186,12⟩,4⟩,
     ⟨126278139904,[],⟨186,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨134653730816,[],⟨186,12⟩,4⟩,
     ⟨141740769280,[],⟨186,12⟩,8⟩,
     ⟨146894979072,[],⟨186,12⟩,8⟩,
     ⟨157203398656,[],⟨186,12⟩,8⟩])
    (.leaf [⟨163001884672,[],⟨186,12⟩,4⟩,
     ⟨177820237824,[],⟨186,12⟩,8⟩,
     ⟨296367063040,[],⟨186,12⟩,8⟩,
     ⟨471610195968,[],⟨186,12⟩,4⟩,
     ⟨538614923264,[],⟨186,12⟩,8⟩]))
    (.node
    (.leaf [⟨652007538688,[],⟨186,12⟩,8⟩,
     ⟨161069056,[71,73],⟨186,12⟩,-4⟩,
     ⟨889101189120,[],⟨186,12⟩,4⟩,
     ⟨161069056,[71,89],⟨186,12⟩,-4⟩,
     ⟨161069056,[73,89],⟨186,12⟩,-4⟩])
    (.leaf [⟨125198336,[83,101],⟨164,0⟩,4⟩,
     ⟨11809030144,[97],⟨64,6⟩,4⟩,
     ⟨176656384,[73,89],⟨38,16⟩,4⟩,
     ⟨2553856,[71,79,97],⟨64,6⟩,4⟩,
     ⟨1729237385216,[],⟨186,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨1886440783872,[],⟨186,12⟩,4⟩,
     ⟨2167345217536,[],⟨186,12⟩,4⟩,
     ⟨2377088303104,[],⟨38,16⟩,-4⟩,
     ⟨2541025427456,[],⟨64,6⟩,-8⟩])
    (.leaf [⟨2541025427456,[],⟨164,0⟩,-8⟩,
     ⟨39268089856,[71],⟨64,6⟩,-4⟩,
     ⟨31569534976,[89],⟨186,12⟩,-4⟩,
     ⟨2904397217792,[],⟨186,12⟩,4⟩,
     ⟨3260037693440,[],⟨186,12⟩,4⟩]))
    (.node
    (.leaf [⟨3556404756480,[],⟨186,12⟩,4⟩,
     ⟨3703867572224,[],⟨164,0⟩,4⟩,
     ⟨6916949540864,[],⟨186,12⟩,4⟩,
     ⟨126278139904,[89],⟨186,12⟩,-4⟩,
     ⟨11617588871168,[],⟨186,12⟩,4⟩])
    (.leaf [⟨13040150773760,[],⟨186,12⟩,4⟩,
     ⟨40267264,[71,73,89],⟨186,12⟩,-4⟩,
     ⟨541836304384,[71],⟨186,12⟩,4⟩,
     ⟨161069056,[71,73,89],⟨186,12⟩,-4⟩,
     ⟨2167345217536,[71],⟨186,12⟩,4⟩])))))

def slice15 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨51552256,[],⟨76,9⟩,4⟩,
     ⟨438194176,[],⟨230,1⟩,-8⟩,
     ⟨10919936,[73],⟨12,10⟩,4⟩])
    (.leaf [⟨10919936,[89],⟨12,10⟩,4⟩,
     ⟨15110144,[101],⟨230,1⟩,4⟩,
     ⟨1752776704,[],⟨76,0⟩,-8⟩]))
    (.node
    (.leaf [⟨1932828672,[],⟨12,10⟩,-8⟩,
     ⟨2140307456,[],⟨12,10⟩,-4⟩,
     ⟨2410840064,[],⟨64,16⟩,4⟩])
    (.leaf [⟨2489745408,[],⟨76,0⟩,-8⟩,
     ⟨24887296,[101],⟨76,0⟩,4⟩,
     ⟨3221381120,[],⟨12,10⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨5197889536,[],⟨230,1⟩,-8⟩,
     ⟨51552256,[101],⟨76,9⟩,-4⟩,
     ⟨60440576,[101],⟨230,1⟩,4⟩])
    (.leaf [⟨7087038464,[],⟨12,10⟩,-8⟩,
     ⟨8454569984,[],⟨76,0⟩,-8⟩,
     ⟨8454569984,[],⟨76,9⟩,4⟩]))
    (.node
    (.leaf [⟨9129066496,[],⟨12,10⟩,-8⟩,
     ⟨9664143360,[],⟨12,10⟩,-8⟩,
     ⟨10929078272,[],⟨76,0⟩,-8⟩])
    (.leaf [⟨10929078272,[],⟨76,9⟩,4⟩,
     ⟨2729984,[71,73],⟨12,10⟩,4⟩,
     ⟨31744,[71,73,101],⟨76,0⟩,4⟩,
     ⟨2729984,[71,89],⟨12,10⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2729984,[73,89],⟨12,10⟩,4⟩,
     ⟨35435192320,[],⟨12,10⟩,-8⟩,
     ⟨36734664704,[],⟨12,10⟩,-4⟩])
    (.leaf [⟨602710016,[71],⟨64,16⟩,4⟩,
     ⟨602710016,[79],⟨64,16⟩,4⟩,
     ⟨535076864,[89],⟨12,10⟩,4⟩]))
    (.node
    (.leaf [⟨71863844864,[],⟨230,1⟩,-8⟩,
     ⟨74736041984,[],⟨64,16⟩,-8⟩,
     ⟨92897165312,[],⟨230,1⟩,-8⟩])
    (.leaf [⟨177820237824,[],⟨12,10⟩,-8⟩,
     ⟨2140307456,[89],⟨12,10⟩,4⟩,
     ⟨306675482624,[],⟨32,25⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨682496,[71,73,89],⟨12,10⟩,4⟩,
     ⟨51552256,[83,101],⟨10,9⟩,4⟩,
     ⟨5197889536,[89],⟨32,25⟩,4⟩])
    (.leaf [⟨652007538688,[],⟨12,10⟩,-8⟩,
     ⟨9183666176,[71],⟨12,10⟩,-4⟩,
     ⟨696732778496,[],⟨64,16⟩,4⟩]))
    (.node
    (.leaf [⟨150677504,[71,79],⟨64,16⟩,4⟩,
     ⟨1046304587776,[],⟨10,9⟩,-8⟩,
     ⟨2729984,[71,73,89],⟨12,10⟩,4⟩])
    (.leaf [⟨1525121941504,[],⟨10,9⟩,4⟩,
     ⟨36734664704,[71],⟨12,10⟩,-4⟩,
     ⟨2786931113984,[],⟨64,16⟩,4⟩,
     ⟨602710016,[71,79],⟨64,16⟩,4⟩])))))

def slice16 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨103936,[],⟨6,1⟩,-8⟩,
     ⟨415744,[],⟨6,1⟩,-16⟩,
     ⟨17045504,[],⟨6,1⟩,-8⟩])
    (.leaf [⟨22034432,[],⟨6,1⟩,-8⟩,
     ⟨51552256,[],⟨6,1⟩,-8⟩,
     ⟨68182016,[],⟨6,1⟩,-8⟩]))
    (.node
    (.leaf [⟨78159872,[],⟨6,1⟩,-8⟩,
     ⟨88137728,[],⟨6,1⟩,-8⟩,
     ⟨98115584,[],⟨118,9⟩,4⟩])
    (.leaf [⟨14336,[79,97],⟨6,1⟩,4⟩,
     ⟨111419392,[],⟨6,1⟩,-8⟩,
     ⟨14336,[79,101],⟨6,1⟩,4⟩,
     ⟨125198336,[],⟨230,4⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨220430336,[],⟨6,1⟩,-4⟩,
     ⟨1299472384,[],⟨6,1⟩,-8⟩,
     ⟨2113642496,[],⟨6,1⟩,-8⟩])
    (.leaf [⟨2410840064,[],⟨84,12⟩,4⟩,
     ⟨3584,[79,97,101],⟨6,1⟩,4⟩,
     ⟨5102010368,[],⟨118,9⟩,4⟩]))
    (.node
    (.leaf [⟨5197889536,[],⟨6,1⟩,-8⟩,
     ⟨5476347904,[],⟨230,12⟩,-8⟩,
     ⟨55107584,[101],⟨6,1⟩,-4⟩])
    (.leaf [⟨92819456,[73],⟨230,12⟩,4⟩,
     ⟨98115584,[79],⟨118,9⟩,-4⟩,
     ⟨8437940224,[],⟨118,25⟩,-8⟩,
     ⟨9019867136,[],⟨1308,25⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨12166332416,[],⟨118,9⟩,4⟩,
     ⟨125198336,[101],⟨230,4⟩,-4⟩,
     ⟨199614464,[79],⟨6,1⟩,-4⟩])
    (.leaf [⟨20532527104,[],⟨230,4⟩,4⟩,
     ⟨2994176,[73,97],⟨38,0⟩,4⟩,
     ⟨21905391616,[],⟨230,12⟩,-8⟩]))
    (.node
    (.leaf [⟨290963456,[79],⟨118,25⟩,4⟩,
     ⟨2994176,[89,97],⟨38,0⟩,4⟩,
     ⟨26542047232,[],⟨230,4⟩,4⟩])
    (.leaf [⟨371277824,[73],⟨230,12⟩,4⟩,
     ⟨36079468544,[],⟨1308,25⟩,4⟩,
     ⟨602710016,[71],⟨84,12⟩,4⟩,
     ⟨602710016,[79],⟨84,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨74736041984,[],⟨84,12⟩,-8⟩,
     ⟨109526958080,[],⟨230,12⟩,-8⟩,
     ⟨261576146944,[],⟨1308,25⟩,-8⟩])
    (.leaf [⟨416202440704,[],⟨230,12⟩,-8⟩,
     ⟨438107832320,[],⟨230,12⟩,-8⟩,
     ⟨438772891648,[],⟨118,25⟩,-8⟩,
     ⟨748544,[73,89,97],⟨38,0⟩,4⟩]))
    (.node
    (.leaf [⟨696732778496,[],⟨84,12⟩,4⟩,
     ⟨150677504,[71,79],⟨84,12⟩,4⟩,
     ⟨10072408064,[97],⟨38,0⟩,-4⟩])
    (.leaf [⟨1046304587776,[],⟨118,25⟩,-8⟩,
     ⟨1664809762816,[],⟨230,12⟩,-8⟩,
     ⟨2786931113984,[],⟨84,12⟩,4⟩,
     ⟨602710016,[71,79],⟨84,12⟩,4⟩])))))

def slice17 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨103936,[],⟨9,6⟩,4⟩,
     ⟨415744,[],⟨9,6⟩,8⟩,
     ⟨5404672,[],⟨9,6⟩,4⟩,
     ⟨12888064,[],⟨9,6⟩,8⟩])
    (.leaf [⟨17045504,[],⟨9,6⟩,4⟩,
     ⟨19539968,[],⟨9,6⟩,4⟩,
     ⟨21618688,[],⟨9,6⟩,8⟩,
     ⟨22034432,[],⟨9,6⟩,4⟩]))
    (.node
    (.leaf [⟨51552256,[],⟨9,6⟩,12⟩,
     ⟨68182016,[],⟨9,6⟩,4⟩,
     ⟨78159872,[],⟨9,6⟩,4⟩,
     ⟨88137728,[],⟨9,6⟩,4⟩])
    (.leaf [⟨111419392,[],⟨9,6⟩,4⟩,
     ⟨152879104,[],⟨76,1⟩,-8⟩,
     ⟨1777664,[101],⟨76,1⟩,4⟩,
     ⟨670179328,[],⟨9,6⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨886366208,[],⟨9,6⟩,4⟩,
     ⟨1016078336,[],⟨9,6⟩,4⟩,
     ⟨1018855424,[],⟨560,0⟩,4⟩,
     ⟨1145790464,[],⟨9,6⟩,4⟩])
    (.leaf [⟨2113642496,[],⟨9,6⟩,8⟩,
     ⟨2422956032,[],⟨9,6⟩,4⟩,
     ⟨2680717312,[],⟨9,6⟩,4⟩,
     ⟨2732269568,[],⟨9,6⟩,8⟩]))
    (.node
    (.leaf [⟨415744,[79,97],⟨9,6⟩,-4⟩,
     ⟨3204554752,[],⟨9,6⟩,4⟩,
     ⟨415744,[79,101],⟨9,6⟩,-4⟩,
     ⟨3545464832,[],⟨9,6⟩,4⟩])
    (.leaf [⟨4064313344,[],⟨9,6⟩,4⟩,
     ⟨4583161856,[],⟨9,6⟩,4⟩,
     ⟨5793808384,[],⟨9,6⟩,4⟩,
     ⟨6392479744,[],⟨9,6⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨8454569984,[],⟨9,6⟩,4⟩,
     ⟨9691824128,[],⟨9,6⟩,4⟩,
     ⟨1232896,[89,97],⟨12,1⟩,4⟩,
     ⟨1232896,[89,97],⟨25,0⟩,4⟩])
    (.leaf [⟨10929078272,[],⟨9,6⟩,4⟩,
     ⟨13816004608,[],⟨9,6⟩,4⟩,
     ⟨14263975936,[],⟨560,1⟩,4⟩,
     ⟨254713856,[73],⟨560,0⟩,4⟩]))
    (.node
    (.leaf [⟨29546807296,[],⟨560,0⟩,-8⟩,
     ⟨103936,[79,97,101],⟨9,6⟩,-4⟩,
     ⟨109909409792,[],⟨9,6⟩,4⟩,
     ⟨142078017536,[],⟨9,6⟩,4⟩])
    (.leaf [⟨1598119936,[101],⟨9,6⟩,4⟩,
     ⟨166636847104,[],⟨9,6⟩,4⟩,
     ⟨308224,[79,89,97],⟨12,1⟩,4⟩,
     ⟨308224,[79,89,97],⟨25,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨397364789248,[],⟨9,6⟩,4⟩,
     ⟨413655302144,[],⟨560,1⟩,-8⟩,
     ⟨4739252224,[89],⟨12,1⟩,-4⟩,
     ⟨4739252224,[89],⟨25,0⟩,-4⟩])
    (.leaf [⟨438107832320,[],⟨560,0⟩,-8⟩,
     ⟨5788819456,[79],⟨9,6⟩,4⟩,
     ⟨18684010496,[71],⟨1308,64⟩,4⟩,
     ⟨254713856,[73,83],⟨560,0⟩,4⟩]))
    (.node
    (.leaf [⟨1664809762816,[],⟨560,0⟩,-8⟩,
     ⟨254713856,[83,89],⟨560,0⟩,4⟩,
     ⟨2541025427456,[],⟨560,0⟩,-8⟩,
     ⟨2541025427456,[],⟨1308,64⟩,-8⟩])
    (.leaf [⟨74736041984,[71],⟨1308,64⟩,4⟩,
     ⟨3565993984,[83,89],⟨560,1⟩,4⟩,
     ⟨28214144401408,[],⟨560,1⟩,-8⟩,
     ⟨63678464,[73,83,89],⟨560,0⟩,4⟩,
     ⟨856857411584,[83],⟨560,0⟩,-4⟩])))))

def slice18 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨121856,[],⟨20,1⟩,4⟩,
     ⟨487424,[],⟨20,1⟩,8⟩,
     ⟨3383296,[],⟨33,0⟩,4⟩])
    (.leaf [⟨15110144,[],⟨20,1⟩,4⟩,
     ⟨19984384,[],⟨20,1⟩,4⟩,
     ⟨22908928,[],⟨20,1⟩,4⟩,
     ⟨25833472,[],⟨20,1⟩,4⟩]))
    (.node
    (.leaf [⟨487424,[97],⟨20,1⟩,-4⟩,
     ⟨487424,[101],⟨20,1⟩,-4⟩,
     ⟨60440576,[],⟨20,1⟩,4⟩,
     ⟨845824,[79],⟨33,0⟩,4⟩])
    (.leaf [⟨79937536,[],⟨20,1⟩,4⟩,
     ⟨91635712,[],⟨20,1⟩,4⟩,
     ⟨103333888,[],⟨20,1⟩,4⟩,
     ⟨130629632,[],⟨20,1⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨254713856,[],⟨3926,0⟩,4⟩,
     ⟨3383296,[79],⟨33,0⟩,4⟩,
     ⟨3383296,[89],⟨33,0⟩,4⟩])
    (.leaf [⟨10215424,[97],⟨12,4⟩,4⟩,
     ⟨121856,[97,101],⟨20,1⟩,-4⟩,
     ⟨2478063616,[],⟨20,1⟩,4⟩,
     ⟨3203350528,[],⟨20,1⟩,4⟩]))
    (.node
    (.leaf [⟨3757064192,[],⟨20,1⟩,4⟩,
     ⟨5094277120,[],⟨3926,0⟩,4⟩,
     ⟨5102010368,[],⟨33,0⟩,-8⟩,
     ⟨5476347904,[],⟨3926,12⟩,4⟩])
    (.leaf [⟨845824,[79,89],⟨33,0⟩,4⟩,
     ⟨845824,[83,89],⟨33,0⟩,4⟩,
     ⟨6786891776,[],⟨20,1⟩,4⟩,
     ⟨9019867136,[],⟨25,10⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨152879104,[89],⟨25,10⟩,4⟩,
     ⟨2553856,[71,97],⟨12,4⟩,4⟩,
     ⟨254713856,[73],⟨3926,0⟩,-4⟩])
    (.leaf [⟨19358253056,[],⟨3926,0⟩,4⟩,
     ⟨2553856,[79,97],⟨12,4⟩,4⟩,
     ⟨21905391616,[],⟨3926,12⟩,8⟩,
     ⟨39268089856,[],⟨12,4⟩,-4⟩]))
    (.node
    (.leaf [⟨109526958080,[],⟨3926,12⟩,4⟩,
     ⟨211456,[79,83,89],⟨33,0⟩,4⟩,
     ⟨126278139904,[],⟨1308,12⟩,4⟩,
     ⟨2952257536,[97],⟨12,4⟩,4⟩])
    (.leaf [⟨306675482624,[],⟨560,25⟩,4⟩,
     ⟨638464,[71,79,97],⟨12,4⟩,4⟩,
     ⟨5476347904,[73],⟨3926,12⟩,-4⟩,
     ⟨416202440704,[],⟨3926,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨438107832320,[],⟨3926,12⟩,8⟩,
     ⟨845824,[79,83,89],⟨33,0⟩,4⟩,
     ⟨505112559616,[],⟨1308,12⟩,4⟩])
    (.leaf [⟨9817022464,[71],⟨12,4⟩,-4⟩,
     ⟨829827776512,[],⟨25,10⟩,-8⟩,
     ⟨161069056,[71,73],⟨1308,12⟩,4⟩,
     ⟨11809030144,[97],⟨12,4⟩,4⟩]))
    (.node
    (.leaf [⟨2553856,[71,79,97],⟨12,4⟩,4⟩,
     ⟨21905391616,[73],⟨3926,12⟩,-8⟩,
     ⟨1664809762816,[],⟨1308,12⟩,-8⟩,
     ⟨1664809762816,[],⟨3926,12⟩,8⟩])
    (.leaf [⟨39268089856,[71],⟨12,4⟩,-4⟩,
     ⟨644276224,[71,73],⟨1308,12⟩,4⟩,
     ⟨306675482624,[89],⟨560,25⟩,-4⟩,
     ⟨28214144401408,[],⟨560,25⟩,4⟩])))))

def slice19 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨3383296,[],⟨16,1⟩,4⟩,
     ⟨35753984,[],⟨25,6⟩,-8⟩,
     ⟨845824,[79],⟨16,1⟩,4⟩])
    (.leaf [⟨115032064,[],⟨16,1⟩,-8⟩,
     ⟨115032064,[],⟨20,16⟩,-8⟩,
     ⟨3383296,[79],⟨16,1⟩,4⟩]))
    (.node
    (.leaf [⟨3383296,[89],⟨16,1⟩,4⟩,
     ⟨419528704,[],⟨373,0⟩,4⟩,
     ⟨8216576,[73],⟨20,16⟩,4⟩])
    (.leaf [⟨10215424,[97],⟨64,0⟩,4⟩,
     ⟨1859207168,[],⟨25,6⟩,-8⟩,
     ⟨4433494016,[],⟨25,6⟩,-16⟩,
     ⟨5476347904,[],⟨560,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨845824,[79,89],⟨16,1⟩,4⟩,
     ⟨845824,[83,89],⟨16,1⟩,4⟩,
     ⟨6721748992,[],⟨25,6⟩,-8⟩])
    (.leaf [⟨9019867136,[],⟨186,25⟩,4⟩,
     ⟨1232896,[79,97],⟨25,6⟩,4⟩,
     ⟨2553856,[71,97],⟨64,0⟩,4⟩]))
    (.node
    (.leaf [⟨18957008896,[],⟨25,6⟩,-4⟩,
     ⟨2553856,[79,97],⟨64,0⟩,4⟩,
     ⟨2994176,[73,97],⟨20,12⟩,4⟩])
    (.leaf [⟨21905391616,[],⟨20,12⟩,-8⟩,
     ⟨21905391616,[],⟨560,12⟩,8⟩,
     ⟨39268089856,[],⟨64,0⟩,-4⟩,
     ⟨109526958080,[],⟨560,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨211456,[79,83,89],⟨16,1⟩,4⟩,
     ⟨230541688832,[],⟨25,6⟩,-8⟩,
     ⟨2952257536,[97],⟨64,0⟩,4⟩])
    (.leaf [⟨638464,[71,79,97],⟨64,0⟩,4⟩,
     ⟨349530947584,[],⟨25,6⟩,-8⟩,
     ⟨416202440704,[],⟨560,12⟩,4⟩]))
    (.node
    (.leaf [⟨438107832320,[],⟨560,12⟩,4⟩,
     ⟨845824,[79,83,89],⟨16,1⟩,4⟩,
     ⟨503824007168,[],⟨560,12⟩,4⟩])
    (.leaf [⟨9817022464,[71],⟨64,0⟩,-4⟩,
     ⟨104882176,[83,89],⟨373,0⟩,4⟩,
     ⟨9019867136,[89],⟨186,25⟩,-4⟩,
     ⟨829827776512,[],⟨186,25⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨829827776512,[],⟨373,0⟩,-8⟩,
     ⟨833496875008,[],⟨25,6⟩,-8⟩,
     ⟨11809030144,[97],⟨64,0⟩,4⟩])
    (.leaf [⟨2553856,[71,79,97],⟨64,0⟩,4⟩,
     ⟨21905391616,[73],⟨560,12⟩,-4⟩,
     ⟨1664809762816,[],⟨560,12⟩,4⟩]))
    (.node
    (.leaf [⟨21905391616,[89],⟨560,12⟩,-4⟩,
     ⟨2015296028672,[],⟨560,12⟩,4⟩,
     ⟨39268089856,[71],⟨64,0⟩,-4⟩])
    (.leaf [⟨5344915554304,[],⟨560,12⟩,4⟩,
     ⟨10076480143360,[],⟨560,12⟩,4⟩,
     ⟨5476347904,[73,89],⟨560,12⟩,-4⟩,
     ⟨73689737396224,[],⟨560,12⟩,4⟩])))))

def slice20 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨8216576,[],⟨50,0⟩,4⟩,
     ⟨41918464,[],⟨25,20⟩,4⟩,
     ⟨98115584,[],⟨16,6⟩,-8⟩])
    (.leaf [⟨2054144,[73],⟨50,0⟩,4⟩,
     ⟨4038656,[97],⟨20,4⟩,4⟩,
     ⟨4038656,[101],⟨20,4⟩,4⟩]))
    (.node
    (.leaf [⟨438194176,[],⟨230,9⟩,4⟩,
     ⟨8216576,[73],⟨50,0⟩,4⟩,
     ⟨8216576,[89],⟨50,0⟩,4⟩])
    (.leaf [⟨1752776704,[],⟨9,2⟩,-8⟩,
     ⟨1752776704,[],⟨230,9⟩,8⟩,
     ⟨47366144,[79],⟨16,6⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨41918464,[97],⟨25,20⟩,-4⟩,
     ⟨5197889536,[],⟨25,20⟩,4⟩,
     ⟨56541184,[97],⟨9,2⟩,4⟩])
    (.leaf [⟨56541184,[101],⟨9,2⟩,4⟩,
     ⟨7880671232,[],⟨25,20⟩,4⟩,
     ⟨9019867136,[],⟨373,12⟩,4⟩]))
    (.node
    (.leaf [⟨1009664,[97,101],⟨20,4⟩,4⟩,
     ⟨12166332416,[],⟨16,6⟩,-8⟩,
     ⟨2054144,[73,83],⟨50,0⟩,4⟩])
    (.leaf [⟨2054144,[73,89],⟨50,0⟩,4⟩,
     ⟨2054144,[83,89],⟨50,0⟩,4⟩,
     ⟨279363584,[73],⟨16,6⟩,4⟩,
     ⟨60416,[71,73,79],⟨16,6⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨27640561664,[],⟨50,0⟩,-4⟩,
     ⟨438194176,[101],⟨230,9⟩,-4⟩,
     ⟨56234246144,[],⟨20,4⟩,-4⟩])
    (.leaf [⟨71863844864,[],⟨230,9⟩,4⟩,
     ⟨92897165312,[],⟨230,9⟩,4⟩,
     ⟨14135296,[83,97],⟨9,2⟩,4⟩]))
    (.node
    (.leaf [⟨14135296,[83,101],⟨9,2⟩,4⟩,
     ⟨14135296,[97,101],⟨9,2⟩,4⟩,
     ⟨1752776704,[101],⟨230,9⟩,-8⟩])
    (.leaf [⟨513536,[73,83,89],⟨50,0⟩,4⟩,
     ⟨287455379456,[],⟨230,9⟩,8⟩,
     ⟨371588661248,[],⟨230,9⟩,8⟩,
     ⟨418178596864,[],⟨9,2⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨51552256,[83,101],⟨109,0⟩,4⟩,
     ⟨6910140416,[83],⟨50,0⟩,-4⟩,
     ⟨787279446016,[],⟨9,2⟩,-4⟩])
    (.leaf [⟨9019867136,[89],⟨373,12⟩,-4⟩,
     ⟨829827776512,[],⟨373,12⟩,4⟩,
     ⟨1046304587776,[],⟨109,0⟩,-8⟩]))
    (.node
    (.leaf [⟨1525121941504,[],⟨109,0⟩,4⟩,
     ⟨3533824,[83,97,101],⟨9,2⟩,4⟩,
     ⟨104544649216,[97],⟨9,2⟩,4⟩])
    (.leaf [⟨14135296,[83,97,101],⟨9,2⟩,4⟩,
     ⟨196819861504,[83],⟨9,2⟩,-4⟩,
     ⟨418178596864,[97],⟨9,2⟩,4⟩,
     ⟨787279446016,[83],⟨9,2⟩,-4⟩])))))

def slice21 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1777664,[101],⟨21,0⟩,4⟩,
     ⟨316678144,[],⟨76,64⟩,4⟩,
     ⟨4038656,[97],⟨4,2⟩,4⟩])
    (.leaf [⟨4038656,[101],⟨4,2⟩,4⟩,
     ⟨1299472384,[],⟨32,12⟩,-8⟩,
     ⟨14135296,[97],⟨20,9⟩,4⟩,
     ⟨14135296,[101],⟨20,9⟩,4⟩]))
    (.node
    (.leaf [⟨3800137728,[],⟨76,64⟩,4⟩,
     ⟨5197889536,[],⟨32,12⟩,-8⟩,
     ⟨56541184,[97],⟨20,9⟩,4⟩])
    (.leaf [⟨56541184,[101],⟨20,9⟩,4⟩,
     ⟨1009664,[83,97],⟨4,2⟩,4⟩,
     ⟨8454569984,[],⟨21,0⟩,-8⟩,
     ⟨1009664,[83,101],⟨4,2⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨1009664,[97,101],⟨4,2⟩,4⟩,
     ⟨10767056896,[],⟨230,64⟩,4⟩,
     ⟨10929078272,[],⟨21,0⟩,-8⟩])
    (.leaf [⟨13933838336,[],⟨76,64⟩,4⟩,
     ⟨21905391616,[],⟨32,12⟩,-8⟩,
     ⟨316678144,[71],⟨76,64⟩,-4⟩,
     ⟨371277824,[73],⟨32,12⟩,4⟩]))
    (.node
    (.leaf [⟨29869899776,[],⟨4,2⟩,4⟩,
     ⟨371277824,[89],⟨32,12⟩,4⟩,
     ⟨3533824,[97,101],⟨20,9⟩,4⟩,
     ⟨37684699136,[],⟨230,129⟩,4⟩])
    (.leaf [⟨43068227584,[],⟨230,64⟩,4⟩,
     ⟨56234246144,[],⟨4,2⟩,-4⟩,
     ⟨76668870656,[],⟨3926,25⟩,4⟩,
     ⟨103413825536,[],⟨20,9⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨14135296,[97,101],⟨20,9⟩,4⟩,
     ⟨150738796544,[],⟨230,129⟩,12⟩,
     ⟨196819861504,[],⟨20,9⟩,-4⟩])
    (.leaf [⟨252416,[83,97,101],⟨4,2⟩,4⟩,
     ⟨287455379456,[],⟨20,9⟩,-8⟩,
     ⟨306675482624,[],⟨3926,25⟩,12⟩,
     ⟨444416,[83,89,101],⟨21,0⟩,4⟩]))
    (.node
    (.leaf [⟨371588661248,[],⟨20,9⟩,-8⟩,
     ⟨413655302144,[],⟨20,9⟩,-8⟩,
     ⟨416202440704,[],⟨32,12⟩,-8⟩])
    (.leaf [⟨503824007168,[],⟨32,12⟩,-8⟩,
     ⟨602955186176,[],⟨230,129⟩,4⟩,
     ⟨92819456,[73,89],⟨32,12⟩,4⟩,
     ⟨635256356864,[],⟨230,64⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨7467474944,[97],⟨4,2⟩,4⟩,
     ⟨787279446016,[],⟨20,9⟩,-4⟩,
     ⟨1009664,[83,97,101],⟨4,2⟩,4⟩])
    (.leaf [⟨14058561536,[83],⟨4,2⟩,-4⟩,
     ⟨13147602944,[89],⟨21,0⟩,4⟩,
     ⟨1226701930496,[],⟨3926,25⟩,4⟩,
     ⟨1248978599936,[],⟨32,12⟩,-4⟩]))
    (.node
    (.leaf [⟨2223397249024,[],⟨3926,25⟩,-8⟩,
     ⟨29869899776,[97],⟨4,2⟩,4⟩,
     ⟨56234246144,[83],⟨4,2⟩,-4⟩,
     ⟨5344915554304,[],⟨32,12⟩,-8⟩])
    (.leaf [⟨8893588996096,[],⟨3926,25⟩,-24⟩,
     ⟨10076480143360,[],⟨32,12⟩,-8⟩,
     ⟨35574355984384,[],⟨230,129⟩,-8⟩,
     ⟨35574355984384,[],⟨3926,25⟩,-8⟩])))))

def slice22 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨1079296,[],⟨230,0⟩,4⟩,
     ⟨8216576,[],⟨16,2⟩,4⟩,
     ⟨21585920,[],⟨230,0⟩,4⟩])
    (.leaf [⟨82026496,[],⟨230,0⟩,4⟩,
     ⟨98115584,[],⟨118,0⟩,-8⟩,
     ⟨2054144,[73],⟨16,2⟩,4⟩]))
    (.node
    (.leaf [⟨177004544,[],⟨230,0⟩,4⟩,
     ⟨228810752,[],⟨230,0⟩,4⟩,
     ⟨4038656,[97],⟨14,0⟩,4⟩])
    (.leaf [⟨4038656,[101],⟨14,0⟩,4⟩,
     ⟨8216576,[73],⟨16,2⟩,4⟩,
     ⟨8216576,[89],⟨16,2⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨3540090880,[],⟨230,0⟩,4⟩,
     ⟨47366144,[79],⟨118,0⟩,4⟩,
     ⟨4576215040,[],⟨230,0⟩,4⟩])
    (.leaf [⟨1079296,[73,101],⟨230,0⟩,-4⟩,
     ⟨1009664,[83,97],⟨14,0⟩,4⟩,
     ⟨1009664,[83,101],⟨14,0⟩,4⟩]))
    (.node
    (.leaf [⟨1009664,[97,101],⟨14,0⟩,4⟩,
     ⟨12166332416,[],⟨118,0⟩,-8⟩,
     ⟨2054144,[73,83],⟨16,2⟩,4⟩])
    (.leaf [⟨2054144,[73,89],⟨16,2⟩,4⟩,
     ⟨13452345344,[],⟨230,0⟩,4⟩,
     ⟨2054144,[83,89],⟨16,2⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨17389617152,[],⟨230,0⟩,4⟩,
     ⟨18684010496,[],⟨186,64⟩,4⟩,
     ⟨279363584,[73],⟨118,0⟩,4⟩])
    (.leaf [⟨60416,[71,73,79],⟨118,0⟩,4⟩,
     ⟨27640561664,[],⟨16,2⟩,-4⟩,
     ⟨29869899776,[],⟨14,0⟩,4⟩]))
    (.node
    (.leaf [⟨706625536,[73],⟨50,12⟩,4⟩,
     ⟨56234246144,[],⟨14,0⟩,-4⟩,
     ⟨706625536,[89],⟨50,12⟩,4⟩])
    (.leaf [⟨1215635456,[97],⟨129,20⟩,4⟩,
     ⟨252416,[83,97,101],⟨14,0⟩,4⟩,
     ⟨224208125952,[],⟨186,64⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨513536,[73,83,89],⟨16,2⟩,4⟩,
     ⟨4862541824,[97],⟨129,20⟩,4⟩,
     ⟨6910140416,[83],⟨16,2⟩,-4⟩])
    (.leaf [⟨7467474944,[97],⟨14,0⟩,4⟩,
     ⟨1009664,[83,97,101],⟨14,0⟩,4⟩,
     ⟨822096461824,[],⟨186,64⟩,4⟩]))
    (.node
    (.leaf [⟨176656384,[73,89],⟨50,12⟩,4⟩,
     ⟨14058561536,[83],⟨14,0⟩,-4⟩,
     ⟨18684010496,[71],⟨186,64⟩,-4⟩])
    (.leaf [⟨2377088303104,[],⟨50,12⟩,-4⟩,
     ⟨29869899776,[97],⟨14,0⟩,4⟩,
     ⟨56234246144,[83],⟨14,0⟩,-4⟩,
     ⟨8893588996096,[],⟨129,20⟩,-8⟩])))))

def slice23 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨35753984,[],⟨129,6⟩,4⟩,
     ⟨98115584,[],⟨169,6⟩,4⟩,
     ⟨115032064,[],⟨20,0⟩,-8⟩,
     ⟨34816,[73,97],⟨20,0⟩,4⟩,
     ⟨34816,[73,101],⟨20,0⟩,4⟩])
    (.leaf [⟨1752776704,[],⟨32,1⟩,-8⟩,
     ⟨1859207168,[],⟨129,6⟩,4⟩,
     ⟨4433494016,[],⟨129,6⟩,8⟩,
     ⟨5102010368,[],⟨169,6⟩,4⟩,
     ⟨5476347904,[],⟨12,2⟩,-8⟩]))
    (.node
    (.leaf [⟨60440576,[101],⟨32,1⟩,4⟩,
     ⟨8704,[73,97,101],⟨20,0⟩,4⟩,
     ⟨6721748992,[],⟨129,6⟩,4⟩,
     ⟨98115584,[79],⟨169,6⟩,-4⟩,
     ⟨9892757504,[],⟨118,12⟩,-8⟩])
    (.node
    (.leaf [⟨12166332416,[],⟨169,6⟩,4⟩,
     ⟨2994176,[73,97],⟨12,2⟩,4⟩,
     ⟨21905391616,[],⟨12,2⟩,-8⟩])
    (.leaf [⟨2994176,[89,97],⟨12,2⟩,4⟩,
     ⟨484777984,[73],⟨20,0⟩,-4⟩,
     ⟨109526958080,[],⟨12,2⟩,-8⟩]))))
    (.node
    (.node
    (.leaf [⟨230541688832,[],⟨129,6⟩,4⟩,
     ⟨35753984,[79,97],⟨129,6⟩,-4⟩,
     ⟨287455379456,[],⟨32,1⟩,-8⟩,
     ⟨4073488384,[79],⟨118,12⟩,4⟩,
     ⟨349530947584,[],⟨129,6⟩,4⟩])
    (.leaf [⟨371588661248,[],⟨32,1⟩,-8⟩,
     ⟨438107832320,[],⟨12,2⟩,-8⟩,
     ⟨748544,[73,89,97],⟨12,2⟩,4⟩,
     ⟨549753257984,[],⟨129,6⟩,4⟩,
     ⟨833496875008,[],⟨129,6⟩,4⟩]))
    (.node
    (.leaf [⟨10072408064,[97],⟨12,2⟩,-4⟩,
     ⟨1046304587776,[],⟨118,12⟩,-8⟩,
     ⟨24025268224,[73],⟨118,12⟩,4⟩,
     ⟨5195776,[71,73,79],⟨118,12⟩,4⟩,
     ⟨15110144,[83,89,101],⟨32,1⟩,4⟩])
    (.node
    (.leaf [⟨1752776704,[83,101],⟨32,9⟩,4⟩,
     ⟨413655302144,[83],⟨560,9⟩,4⟩,
     ⟨35574355984384,[],⟨32,9⟩,-8⟩])
    (.leaf [⟨35574355984384,[],⟨560,9⟩,-8⟩,
     ⟨447018500096,[89],⟨32,1⟩,4⟩,
     ⟨51854146011136,[],⟨32,9⟩,4⟩])))))

end BentFive

namespace BentFive

def plan0 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 7424 ⟨4,0⟩ 4,
      .sub 1 89088 ⟨4,0⟩ 4,
      .sub 1 326656 ⟨4,0⟩ 4,
      .sub 1 386048 ⟨4,0⟩ 4,
      .sub 1 920576 ⟨4,0⟩ 4,
      .sub 1 1098752 ⟨4,0⟩ 4])
    (.leaf [.sub 1 29696 ⟨4,0⟩ 24,
      .sub 1 4632576 ⟨4,0⟩ 4,
      .sub 1 11046912 ⟨4,0⟩ 4,
      .sub 1 13185024 ⟨4,0⟩ 4,
      .sub 1 356352 ⟨4,0⟩ 20,
      .sub 1 16986112 ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 40505344 ⟨4,0⟩ 4,
      .sub 1 48345088 ⟨4,0⟩ 4,
      .sub 1 1306624 ⟨4,0⟩ 20,
      .sub 1 57135104 ⟨4,0⟩ 4,
      .sub 1 1544192 ⟨4,0⟩ 20,
      .sub 1 34328576 ⟨4,0⟩ 4])
    (.leaf [.sub 1 136245248 ⟨4,0⟩ 4,
      .sub 1 3682304 ⟨4,0⟩ 20,
      .sub 1 4395008 ⟨4,0⟩ 20,
      .sub 1 118784 ⟨4,0⟩ 32,
      .sub 1 685621248 ⟨4,0⟩ 4,
      .sub 1 18530304 ⟨4,0⟩ 16,
      .sub 1 1634942976 ⟨4,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 1 44187648 ⟨4,0⟩ 16,
      .sub 1 52740096 ⟨4,0⟩ 16,
      .sub 1 1425408 ⟨4,0⟩ 16,
      .sub 1 2513944576 ⟨4,0⟩ 4,
      .sub 1 67944448 ⟨4,0⟩ 16,
      .sub 1 5994790912 ⟨4,0⟩ 4])
    (.leaf [.sub 1 162021376 ⟨4,0⟩ 16,
      .sub 1 193380352 ⟨4,0⟩ 16,
      .sub 1 5226496 ⟨4,0⟩ 16,
      .sub 1 228540416 ⟨4,0⟩ 16,
      .sub 1 6176768 ⟨4,0⟩ 20,
      .sub 1 5080629248 ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 137314304 ⟨4,0⟩ 16,
      .sub 1 544980992 ⟨4,0⟩ 16,
      .sub 1 14729216 ⟨4,0⟩ 20,
      .sub 1 17580032 ⟨4,0⟩ 20,
      .sub 1 475136 ⟨4,0⟩ 8,
      .sub 1 2742484992 ⟨4,0⟩ 12])
    (.leaf [.sub 1 74121216 ⟨4,0⟩ 8,
      .sub 1 6539771904 ⟨4,0⟩ 12,
      .sub 1 176750592 ⟨4,0⟩ 8,
      .sub 1 210960384 ⟨4,0⟩ 8,
      .sub 1 10055778304 ⟨4,0⟩ 12,
      .sub 1 271777792 ⟨4,0⟩ 8,
      .sub 1 23979163648 ⟨4,0⟩ 12]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 648085504 ⟨4,0⟩ 8,
      .sub 1 773521408 ⟨4,0⟩ 8,
      .sub 1 914161664 ⟨4,0⟩ 12,
      .sub 1 20322516992 ⟨4,0⟩ 12,
      .sub 1 549257216 ⟨4,0⟩ 8,
      .sub 1 2179923968 ⟨4,0⟩ 12])
    (.leaf [.sub 1 70320128 ⟨4,0⟩ 4,
      .sub 1 10969939968 ⟨4,0⟩ 4,
      .sub 1 26159087616 ⟨4,0⟩ 4,
      .sub 1 40223113216 ⟨4,0⟩ 4,
      .sub 1 95916654592 ⟨4,0⟩ 4,
      .sub 1 81290067968 ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.pair 103936 22272 29696 [(13,220463104)] ⟨4,0⟩ 4,
      .pair 415744 29696 356352 [(13,3527409664)] ⟨4,0⟩ 8,
      .pair 17045504 1217536 14610432 [(13,5929575645184)] ⟨4,0⟩ 4,
      .pair 22034432 1573888 18886656 [(13,9908493746176)] ⟨4,0⟩ 4,
      .drop 3 25776128 ⟨4,0⟩ 8,
      .drop 1 3682304 ⟨4,0⟩ 8])
    (.leaf [.drop 9 831488 ⟨4,0⟩ 8,
      .drop 1 118784 ⟨4,0⟩ 8,
      .pair 2223397249024 56401850368 3840039174144 [(24,1420136548970839146496),(13,72195104969109394161664)] ⟨4,0⟩ 4,
      .pair 51552256 3682304 44187648 [(13,54237450993664)] ⟨4,0⟩ 4,
      .pair 2113642496 150974464 603897856 [(14,91173155120349184),(0,91173155120349184)] ⟨4,0⟩ 2,
      .pair 2113642496 37743616 7246774272 [(13,91173155120349184)] ⟨4,0⟩ 2,
      .pair 68182016 14610432 19480576 [(13,94873210322944)] ⟨4,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 78159872 5582848 66994176 [(13,124672767164416)] ⟨4,0⟩ 4,
      .pair 88137728 6295552 75546624 [(13,158535899938816)] ⟨4,0⟩ 4,
      .pair 111419392 23875584 31834112 [(13,253352671707136)] ⟨4,0⟩ 4,
      .pair 1859207168 1544192 137050128384 [(13,70543903949848576)] ⟨4,0⟩ 4,
      .drop 3 4227284992 ⟨4,0⟩ 8,
      .drop 1 603897856 ⟨4,0⟩ 8])
    (.leaf [.drop 3 5464539136 ⟨4,0⟩ 8,
      .drop 1 780648448 ⟨4,0⟩ 8,
      .drop 9 103104512 ⟨4,0⟩ 4,
      .drop 1 14729216 ⟨4,0⟩ 4,
      .pair 4433494016 3682304 326811844608 [(13,401140187549138944)] ⟨4,0⟩ 6,
      .pair 261576146944 692273152 25182208 [(24,19655869189907808256),(20,26480676123342536704),(14,22157300429735591936),(8,2702109808504340480),(7,87164832532398080),(0,17432966506479616)] ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.drop 9 156319744 ⟨4,0⟩ 4,
      .drop 1 22331392 ⟨4,0⟩ 4,
      .pair 6721748992 66994176 41290743808 [(13,922079785948020736)] ⟨4,0⟩ 2,
      .pair 8437940224 6295552 495488925696 [(24,20453557949956096),(13,1039792099047768064)] ⟨4,0⟩ 4,
      .pair 5102010368 327368704 3483697152 [(24,7477882733461504),(13,380151140592910336)] ⟨4,0⟩ 4,
      .pair 8893588996096 225607401472 15360156696576 [(24,22722184783533426343936),(13,1155121679505750306586624)] ⟨4,0⟩ 12])
    (.leaf [.pair 230541688832 191479808 16994215919616 [(13,1084683067132871704576)] ⟨4,0⟩ 4,
      .pair 349530947584 290308096 25765424136192 [(13,2493303741203448070144)] ⟨4,0⟩ 4,
      .pair 438772891648 3928424448 2147118678016 [(24,55306420696681283584),(13,2811597835825164845056)] ⟨4,0⟩ 4,
      .pair 287455379456 7246774272 698105921536 [(13,1686338677105978507264)] ⟨4,0⟩ 2,
      .pair 833496875008 8307277824 5120052232192 [(13,14177898788736766836736)] ⟨4,0⟩ 4,
      .pair 1046304587776 9367781376 5120052232192 [(24,314493907038524932096),(13,15987843314958481752064)] ⟨4,0⟩ 4,
      .pair 35574355984384 902429605888 61440626786304 [(24,363554956536534821502976),(13,18481946872092004905385984)] ⟨4,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check0 : cleared slice0 plan0 = true := by decide +kernel

def plan1 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 15104 ⟨16,0⟩ 4,
      .sub 0 181248 ⟨16,0⟩ 4,
      .sub 0 664576 ⟨16,0⟩ 4,
      .sub 0 785408 ⟨16,0⟩ 4,
      .sub 0 1872896 ⟨16,0⟩ 4])
    (.leaf [.sub 0 2235392 ⟨16,0⟩ 4,
      .sub 0 60416 ⟨16,0⟩ 24,
      .sub 0 9424896 ⟨16,0⟩ 4,
      .sub 0 22474752 ⟨16,0⟩ 4,
      .sub 0 26824704 ⟨16,0⟩ 4,
      .sub 0 724992 ⟨16,0⟩ 20]))
    (.branch
    (.leaf [.sub 0 34557952 ⟨16,0⟩ 4,
      .sub 0 82407424 ⟨16,0⟩ 4,
      .sub 0 98357248 ⟨16,0⟩ 4,
      .sub 0 2658304 ⟨16,0⟩ 20,
      .sub 0 116240384 ⟨16,0⟩ 4,
      .sub 0 3141632 ⟨16,0⟩ 20])
    (.leaf [.sub 0 69840896 ⟨16,0⟩ 4,
      .sub 0 277188608 ⟨16,0⟩ 4,
      .sub 0 7491584 ⟨16,0⟩ 20,
      .sub 0 8941568 ⟨16,0⟩ 20,
      .sub 0 241664 ⟨16,0⟩ 32,
      .sub 0 1394884608 ⟨16,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 37699584 ⟨16,0⟩ 16,
      .sub 0 3326263296 ⟨16,0⟩ 4,
      .sub 0 89899008 ⟨16,0⟩ 16,
      .sub 0 107298816 ⟨16,0⟩ 16,
      .sub 0 2899968 ⟨16,0⟩ 20,
      .sub 0 5114576896 ⟨16,0⟩ 4])
    (.leaf [.sub 0 138231808 ⟨16,0⟩ 16,
      .sub 0 12196298752 ⟨16,0⟩ 4,
      .sub 0 329629696 ⟨16,0⟩ 16,
      .sub 0 393428992 ⟨16,0⟩ 16,
      .sub 0 10633216 ⟨16,0⟩ 20,
      .sub 0 464961536 ⟨16,0⟩ 16]))
    (.branch
    (.leaf [.sub 0 12566528 ⟨16,0⟩ 20,
      .sub 0 10336452608 ⟨16,0⟩ 4,
      .sub 0 279363584 ⟨16,0⟩ 16,
      .sub 0 1108754432 ⟨16,0⟩ 16,
      .sub 0 29966336 ⟨16,0⟩ 20,
      .sub 0 35766272 ⟨16,0⟩ 16])
    (.leaf [.sub 0 966656 ⟨16,0⟩ 8,
      .sub 0 5579538432 ⟨16,0⟩ 12,
      .sub 0 150798336 ⟨16,0⟩ 12,
      .sub 0 13305053184 ⟨16,0⟩ 12,
      .sub 0 359596032 ⟨16,0⟩ 12,
      .sub 0 429195264 ⟨16,0⟩ 8]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 11599872 ⟨16,0⟩ 4,
      .sub 0 20458307584 ⟨16,0⟩ 12,
      .sub 0 552927232 ⟨16,0⟩ 12,
      .sub 0 48785195008 ⟨16,0⟩ 12,
      .sub 0 1318518784 ⟨16,0⟩ 12])
    (.leaf [.sub 0 1573715968 ⟨16,0⟩ 8,
      .sub 0 42532864 ⟨16,0⟩ 4,
      .sub 0 1859846144 ⟨16,0⟩ 8,
      .sub 0 41345810432 ⟨16,0⟩ 12,
      .sub 0 1117454336 ⟨16,0⟩ 12,
      .sub 0 4435017728 ⟨16,0⟩ 8]))
    (.branch
    (.leaf [.sub 0 22318153728 ⟨16,0⟩ 4,
      .sub 0 53220212736 ⟨16,0⟩ 4,
      .sub 0 81833230336 ⟨16,0⟩ 4,
      .sub 0 195140780032 ⟨16,0⟩ 4,
      .sub 0 165383241728 ⟨16,0⟩ 4,
      .drop 9 127356928 ⟨16,0⟩ 8])
    (.leaf [.drop 3 7491584 ⟨16,0⟩ 8,
      .pair 9664143360 28093440 66525265920 [(19,50511447746150400)] ⟨16,0⟩ 4,
      .pair 1932828672 22474752 3326263296 [(19,2020457909846016)] ⟨16,0⟩ 4,
      .pair 35435192320 15245373440 1648148480 [(19,679098353031577600)] ⟨16,0⟩ 4,
      .pair 3221381120 37457920 5543772160 [(19,5612383082905600)] ⟨16,0⟩ 4,
      .pair 7087038464 82407424 12196298752 [(19,27163934121263104)] ⟨16,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 9 2547138560 ⟨16,0⟩ 8,
      .drop 3 149831680 ⟨16,0⟩ 8,
      .pair 9019867136 7491584 217315868672 [(19,44001083369979904)] ⟨16,0⟩ 4,
      .drop 9 209764352 ⟨16,0⟩ 4,
      .drop 1 29966336 ⟨16,0⟩ 4,
      .pair 9019867136 277188608 5873401856 [(19,44001083369979904)] ⟨16,0⟩ 2])
    (.leaf [.drop 9 9679126528 ⟨16,0⟩ 8,
      .drop 3 569360384 ⟨16,0⟩ 8,
      .drop 9 9679126528 ⟨16,0⟩ 8,
      .drop 3 569360384 ⟨16,0⟩ 8,
      .drop 9 11716837376 ⟨16,0⟩ 8,
      .drop 3 689225728 ⟨16,0⟩ 8]))
    (.branch
    (.leaf [.pair 635256356864 5558272 21231632384 [(23,479846181850323091456),(20,113408751470303510528),(8,113408751470303510528),(7,3658346821622693888),(7,118011187794280448)] ⟨16,0⟩ 4,
      .pair 21905391616 329629696 1108754432 [(19,259516593753554944),(15,33225307850801152)] ⟨16,0⟩ 4,
      .pair 21905391616 329629696 1108754432 [(19,259516593753554944),(15,33225307850801152)] ⟨16,0⟩ 4,
      .pair 177820237824 76504055808 8270708736 [(19,17101155748936679424)] ⟨16,0⟩ 4,
      .pair 306675482624 12196298752 5873401856 [(19,50865252375696769024),(15,6512160338757025792)] ⟨16,0⟩ 4,
      .pair 652007538688 7581483008 1122059485184 [(19,229915538402370912256)] ⟨16,0⟩ 4])
    (.leaf [.pair 10076480143360 128507248640 510027038720 [(19,54913711238252226150400),(7,65542171477913947340800)] ⟨16,0⟩ 4,
      .pair 438107832320 5587271680 22175088640 [(19,103806637501421977600),(7,123898244759761715200)] ⟨16,0⟩ 4,
      .pair 829827776512 135088242688 102005407744 [(19,372425169643509907456)] ⟨16,0⟩ 4,
      .pair 1664809762816 25051856896 84265336832 [(19,1498967845520533356544),(15,191909378146227453952)] ⟨16,0⟩ 4,
      .pair 5344915554304 1827946496 10088377745408 [(19,15450579925711647145984),(7,18441014750042933690368)] ⟨16,0⟩ 4,
      .pair 35574355984384 21231632384 19993059917824 [(23,1504797626282613214806016),(19,355649844610871809015808),(7,424485298406524417212416)] ⟨16,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check1 : cleared slice1 plan1 = true := by decide +kernel

def plan2 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 22016 ⟨12,0⟩ 4,
      .sub 0 264192 ⟨12,0⟩ 4,
      .sub 0 968704 ⟨12,0⟩ 4,
      .sub 0 1144832 ⟨12,0⟩ 4,
      .sub 0 2729984 ⟨12,0⟩ 8,
      .sub 0 88064 ⟨12,0⟩ 16,
      .sub 0 4139008 ⟨12,0⟩ 4,
      .sub 0 13737984 ⟨12,0⟩ 4])
    (.branch
    (.leaf [.sub 0 32759808 ⟨12,0⟩ 8,
      .sub 0 1056768 ⟨12,0⟩ 12,
      .sub 0 49668096 ⟨12,0⟩ 4,
      .sub 0 50372608 ⟨12,0⟩ 4])
    (.leaf [.sub 0 120119296 ⟨12,0⟩ 8,
      .sub 0 3874816 ⟨12,0⟩ 12,
      .sub 0 182116352 ⟨12,0⟩ 4,
      .sub 0 141959168 ⟨12,0⟩ 4,
      .sub 0 4579328 ⟨12,0⟩ 12])))
    (.branch
    (.leaf [.sub 0 215228416 ⟨12,0⟩ 4,
      .sub 0 101801984 ⟨12,0⟩ 4,
      .sub 0 10919936 ⟨12,0⟩ 28,
      .sub 0 513236992 ⟨12,0⟩ 4,
      .sub 0 352256 ⟨12,0⟩ 8,
      .sub 0 16556032 ⟨12,0⟩ 16,
      .sub 0 1703510016 ⟨12,0⟩ 4,
      .sub 0 54951936 ⟨12,0⟩ 8])
    (.branch
    (.leaf [.sub 0 2582740992 ⟨12,0⟩ 4,
      .sub 0 131039232 ⟨12,0⟩ 20,
      .sub 0 6158843904 ⟨12,0⟩ 4,
      .sub 0 4227072 ⟨12,0⟩ 4])
    (.leaf [.sub 0 198672384 ⟨12,0⟩ 12,
      .sub 0 6246203392 ⟨12,0⟩ 4,
      .sub 0 201490432 ⟨12,0⟩ 8,
      .sub 0 9470050304 ⟨12,0⟩ 4,
      .sub 0 480477184 ⟨12,0⟩ 20]))))
    (.branch
    (.branch
    (.leaf [.sub 0 22582427648 ⟨12,0⟩ 4,
      .sub 0 15499264 ⟨12,0⟩ 4,
      .sub 0 728465408 ⟨12,0⟩ 12,
      .sub 0 567836672 ⟨12,0⟩ 12,
      .sub 0 860913664 ⟨12,0⟩ 12,
      .sub 0 12623446016 ⟨12,0⟩ 4,
      .sub 0 407207936 ⟨12,0⟩ 8,
      .sub 0 19138772992 ⟨12,0⟩ 4])
    (.branch
    (.leaf [.sub 0 43679744 ⟨12,0⟩ 8,
      .sub 0 2052947968 ⟨12,0⟩ 12,
      .sub 0 66224128 ⟨12,0⟩ 8,
      .sub 0 6814040064 ⟨12,0⟩ 8])
    (.leaf [.sub 0 10330963968 ⟨12,0⟩ 8,
      .sub 0 524156928 ⟨12,0⟩ 4,
      .sub 0 24635375616 ⟨12,0⟩ 8,
      .sub 0 794689536 ⟨12,0⟩ 4,
      .sub 0 24984813568 ⟨12,0⟩ 8])))
    (.branch
    (.leaf [.sub 0 37880201216 ⟨12,0⟩ 8,
      .sub 0 1921908736 ⟨12,0⟩ 4,
      .sub 0 90329710592 ⟨12,0⟩ 8,
      .sub 0 2913861632 ⟨12,0⟩ 4,
      .sub 0 50493784064 ⟨12,0⟩ 8,
      .sub 0 76555091968 ⟨12,0⟩ 8,
      .drop 12 2729984 ⟨12,0⟩ 4,
      .drop 12 207478784 ⟨12,0⟩ 4])
    (.branch
    (.leaf [.drop 12 251158528 ⟨12,0⟩ 4,
      .pair 152879104 10919936 2140307456 [] ⟨12,0⟩ 4,
      .pair 5197889536 2140307456 12623446016 [] ⟨12,0⟩ 2,
      .pair 5197889536 10919936 111295987712 [(16,93488081759371264)] ⟨12,0⟩ 2])
    (.leaf [.drop 12 829915136 ⟨12,0⟩ 4,
      .drop 12 1004634112 ⟨12,0⟩ 4,
      .pair 829827776512 47217803264 196908285952 [(21,197820781002829594624)] ⟨12,0⟩ 4,
      .pair 1664809762816 39006011392 959381897216 [(21,796205557703954661376)] ⟨12,0⟩ 4,
      .pair 28214144401408 9254689439744 1161357033472 [(21,228680822839271011385344)] ⟨12,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check2 : cleared slice2 plan2 = true := by decide +kernel

def plan3 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 8704 ⟨2,0⟩ 4,
      .sub 0 34816 ⟨2,0⟩ 16,
      .sub 0 1079296 ⟨2,0⟩ 4,
      .sub 0 1288192 ⟨2,0⟩ 4,
      .sub 0 1427456 ⟨2,0⟩ 4])
    (.leaf [.sub 0 1636352 ⟨2,0⟩ 4,
      .sub 0 1845248 ⟨2,0⟩ 4,
      .sub 0 139264 ⟨2,0⟩ 8,
      .sub 0 4317184 ⟨2,0⟩ 12,
      .sub 0 159735808 ⟨2,0⟩ 4,
      .sub 0 177004544 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 228810752 ⟨2,0⟩ 4,
      .sub 0 5152768 ⟨2,0⟩ 12,
      .sub 0 211263488 ⟨2,0⟩ 4,
      .sub 0 242180096 ⟨2,0⟩ 4,
      .sub 0 273096704 ⟨2,0⟩ 4])
    (.leaf [.sub 0 5709824 ⟨2,0⟩ 12,
      .sub 0 268361728 ⟨2,0⟩ 4,
      .sub 0 257499136 ⟨2,0⟩ 4,
      .sub 0 6545408 ⟨2,0⟩ 12,
      .sub 0 346906624 ⟨2,0⟩ 4,
      .sub 0 7380992 ⟨2,0⟩ 12])))
    (.branch
    (.branch
    (.leaf [.sub 0 484777984 ⟨2,0⟩ (-4),
      .sub 0 17268736 ⟨2,0⟩ 4,
      .sub 0 638943232 ⟨2,0⟩ 8,
      .sub 0 26196672512 ⟨2,0⟩ 4,
      .sub 0 33863991296 ⟨2,0⟩ 4])
    (.leaf [.sub 0 708018176 ⟨2,0⟩ 8,
      .sub 0 31929892864 ⟨2,0⟩ 4,
      .sub 0 915243008 ⟨2,0⟩ 8,
      .sub 0 845053952 ⟨2,0⟩ 8,
      .sub 0 39717535744 ⟨2,0⟩ 4,
      .sub 0 968720384 ⟨2,0⟩ 8]))
    (.branch
    (.leaf [.sub 0 51342180352 ⟨2,0⟩ 4,
      .sub 0 1092386816 ⟨2,0⟩ 8,
      .sub 0 71747141632 ⟨2,0⟩ (-4),
      .sub 0 22839296 ⟨2,0⟩ 4,
      .sub 0 1073446912 ⟨2,0⟩ 8])
    (.leaf [.sub 0 1029996544 ⟨2,0⟩ 8,
      .sub 0 48409837568 ⟨2,0⟩ 4,
      .sub 0 26181632 ⟨2,0⟩ 4,
      .sub 0 1387626496 ⟨2,0⟩ 8,
      .sub 0 29523968 ⟨2,0⟩ 4,
      .sub 0 1939111936 ⟨2,0⟩ (-8)]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 104786690048 ⟨2,0⟩ 4,
      .sub 0 135455965184 ⟨2,0⟩ 4,
      .sub 0 127719571456 ⟨2,0⟩ 4,
      .sub 0 158870142976 ⟨2,0⟩ 4,
      .sub 0 205368721408 ⟨2,0⟩ 4])
    (.leaf [.sub 0 286988566528 ⟨2,0⟩ (-4),
      .sub 0 193639350272 ⟨2,0⟩ 4,
      .sub 1 8704 ⟨2,0⟩ 4,
      .sub 1 174080 ⟨2,0⟩ 4,
      .sub 1 661504 ⟨2,0⟩ 4,
      .sub 1 800768 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 1288192 ⟨2,0⟩ 4,
      .sub 1 34816 ⟨2,0⟩ 20,
      .sub 1 16015360 ⟨2,0⟩ 4,
      .sub 1 25763840 ⟨2,0⟩ 4,
      .sub 1 696320 ⟨2,0⟩ 16])
    (.leaf [.sub 1 97902592 ⟨2,0⟩ 4,
      .sub 1 2646016 ⟨2,0⟩ 16,
      .sub 1 118513664 ⟨2,0⟩ 4,
      .sub 1 3203072 ⟨2,0⟩ 12,
      .sub 1 5152768 ⟨2,0⟩ 12,
      .sub 1 139264 ⟨2,0⟩ 24])))
    (.branch
    (.branch
    (.leaf [.sub 1 8495104 ⟨2,0⟩ 4,
      .sub 1 2370273280 ⟨2,0⟩ 4,
      .sub 1 64061440 ⟨2,0⟩ 8,
      .sub 1 103055360 ⟨2,0⟩ 8,
      .sub 1 2785280 ⟨2,0⟩ 12])
    (.leaf [.sub 1 391610368 ⟨2,0⟩ 8,
      .sub 1 10584064 ⟨2,0⟩ 12,
      .sub 1 474054656 ⟨2,0⟩ 8,
      .sub 1 12812288 ⟨2,0⟩ 8,
      .sub 1 20611072 ⟨2,0⟩ 8,
      .sub 1 1257275392 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 557056 ⟨2,0⟩ 4,
      .sub 1 33980416 ⟨2,0⟩ 8,
      .sub 1 9481093120 ⟨2,0⟩ 4,
      .sub 1 412221440 ⟨2,0⟩ 4,
      .sub 1 1566441472 ⟨2,0⟩ 4,
      .sub 1 1896218624 ⟨2,0⟩ 4])
    (.leaf [.sub 1 5029101568 ⟨2,0⟩ 4,
      .drop 12 4317184 ⟨2,0⟩ 4,
      .drop 12 86343680 ⟨2,0⟩ 4,
      .drop 12 328105984 ⟨2,0⟩ 4,
      .pair 1664809762816 17389617152 2426671857664 [(22,796205557703954661376)] ⟨2,0⟩ 4,
      .pair 2541025427456 17389617152 2937550143488 [(24,1854872227227218477056),(23,5494038903713437843456),(10,51082872360058985906176)] ⟨2,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check3 : cleared slice3 plan3 = true := by decide +kernel

def plan4 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 3584 ⟨1,0⟩ 4,
      .sub 1 186368 ⟨1,0⟩ 4,
      .sub 1 329728 ⟨1,0⟩ 4,
      .sub 1 444416 ⟨1,0⟩ 4])
    (.leaf [.sub 1 530432 ⟨1,0⟩ 4,
      .sub 1 14336 ⟨1,0⟩ 20,
      .sub 1 17145856 ⟨1,0⟩ 4,
      .sub 1 27582464 ⟨1,0⟩ 4,
      .sub 1 745472 ⟨1,0⟩ 16]))
    (.branch
    (.leaf [.sub 1 40886272 ⟨1,0⟩ 4,
      .sub 1 48799744 ⟨1,0⟩ 4,
      .sub 1 1318912 ⟨1,0⟩ 16,
      .sub 1 65773568 ⟨1,0⟩ 4])
    (.leaf [.sub 1 1777664 ⟨1,0⟩ 16,
      .sub 1 2121728 ⟨1,0⟩ 12,
      .sub 1 57344 ⟨1,0⟩ 20,
      .sub 1 2537586688 ⟨1,0⟩ 4,
      .sub 1 68583424 ⟨1,0⟩ 12])))
    (.branch
    (.branch
    (.leaf [.sub 1 110329856 ⟨1,0⟩ 8,
      .sub 1 2981888 ⟨1,0⟩ 8,
      .sub 1 6051168256 ⟨1,0⟩ 4,
      .sub 1 163545088 ⟨1,0⟩ 12])
    (.leaf [.sub 1 195198976 ⟨1,0⟩ 12,
      .sub 1 5275648 ⟨1,0⟩ 8,
      .sub 1 263094272 ⟨1,0⟩ 8,
      .sub 1 7110656 ⟨1,0⟩ 8,
      .sub 1 8486912 ⟨1,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 229376 ⟨1,0⟩ 4,
      .sub 1 10150346752 ⟨1,0⟩ 8,
      .sub 1 24204673024 ⟨1,0⟩ 8,
      .sub 1 780795904 ⟨1,0⟩ 4,
      .drop 6 673792 ⟨1,0⟩ 4])
    (.leaf [.drop 6 1777664 ⟨1,0⟩ 4,
      .drop 6 1777664 ⟨1,0⟩ 4,
      .drop 6 110501888 ⟨1,0⟩ 4,
      .pair 115032064 2695168 158040064 [(24,3801314492416),(16,32764963323904)] ⟨1,0⟩ 4,
      .pair 12166332416 8667889664 334200832 [(24,42522161579032576),(18,125948519017086976)] ⟨1,0⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check4 : cleared slice4 plan4 = true := by decide +kernel

def plan5 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 31744 ⟨10,0⟩ 4,
      .sub 0 380928 ⟨10,0⟩ 4,
      .sub 0 1396736 ⟨10,0⟩ 4,
      .sub 0 126976 ⟨10,0⟩ 8,
      .sub 0 4698112 ⟨10,0⟩ 4,
      .sub 0 5206016 ⟨10,0⟩ 4])
    (.leaf [.sub 0 6729728 ⟨10,0⟩ 4,
      .sub 0 1523712 ⟨10,0⟩ 4,
      .sub 0 56377344 ⟨10,0⟩ 4,
      .sub 0 62472192 ⟨10,0⟩ 4,
      .sub 0 80756736 ⟨10,0⟩ 4,
      .sub 0 5586944 ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 206716928 ⟨10,0⟩ 4,
      .sub 0 229064704 ⟨10,0⟩ 4,
      .sub 0 296108032 ⟨10,0⟩ 4,
      .sub 0 18792448 ⟨10,0⟩ 8,
      .sub 0 770490368 ⟨10,0⟩ 4,
      .sub 0 995999744 ⟨10,0⟩ 4])
    (.leaf [.sub 0 20824064 ⟨10,0⟩ 8,
      .sub 0 939114496 ⟨10,0⟩ 4,
      .sub 0 26918912 ⟨10,0⟩ 8,
      .sub 0 225509376 ⟨10,0⟩ 4,
      .sub 0 9245884416 ⟨10,0⟩ 4,
      .sub 0 11951996928 ⟨10,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 249888768 ⟨10,0⟩ 4,
      .sub 0 11269373952 ⟨10,0⟩ 4,
      .sub 0 323026944 ⟨10,0⟩ 4,
      .sub 0 826867712 ⟨10,0⟩ 4,
      .sub 0 33901576192 ⟨10,0⟩ 4,
      .sub 0 43823988736 ⟨10,0⟩ 4])
    (.leaf [.sub 0 916258816 ⟨10,0⟩ 4,
      .sub 0 41321037824 ⟨10,0⟩ 4,
      .sub 0 1184432128 ⟨10,0⟩ 4,
      .sub 0 3081961472 ⟨10,0⟩ 8,
      .sub 0 3983998976 ⟨10,0⟩ 8,
      .sub 0 3756457984 ⟨10,0⟩ 8]))
    (.branch
    (.leaf [.sub 0 36983537664 ⟨10,0⟩ 4,
      .sub 0 47807987712 ⟨10,0⟩ 4,
      .sub 0 45077495808 ⟨10,0⟩ 4,
      .sub 0 135606304768 ⟨10,0⟩ 4,
      .sub 0 175295954944 ⟨10,0⟩ 4,
      .sub 0 165284151296 ⟨10,0⟩ 4])
    (.leaf [.pair 40267264 420608 58694656 [(22,465800790016)] ⟨10,0⟩ 4,
      .pair 483207168 5047296 704335872 [(22,67075313762304)] ⟨10,0⟩ 4,
      .pair 805345280 8412160 1173893120 [(22,186320316006400)] ⟨10,0⟩ 4,
      .pair 1771759616 18506752 2582564864 [(22,901790329470976)] ⟨10,0⟩ 4,
      .pair 3060312064 31966208 4460793856 [(22,2690465363132416)] ⟨10,0⟩ 4,
      .pair 3704588288 38695936 5399908352 [(22,3942537886695424)] ⟨10,0⟩ 4,
      .pair 2729984 7936 939114496 [] ⟨10,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.pair 161069056 1682432 234778624 [(22,7452812640256)] ⟨10,0⟩ 12,
      .pair 36723744768 383594496 53529526272 [(22,387427012291067904)] ⟨10,0⟩ 4,
      .pair 44455059456 464351232 64798900224 [(22,567725455684141056)] ⟨10,0⟩ 4,
      .pair 32759808 380928 2817343488 [] ⟨10,0⟩ 4,
      .pair 1932828672 20189184 2817343488 [(22,1073205020196864)] ⟨10,0⟩ 8,
      .pair 74091765760 773918720 107998167040 [(22,1577015154678169600)] ⟨10,0⟩ 4])
    (.leaf [.pair 54599680 634880 4695572480 [] ⟨10,0⟩ 4,
      .pair 3221381120 33648640 4695572480 [(22,2981125056102400)] ⟨10,0⟩ 8,
      .pair 31569534976 329756672 46016610304 [(22,286307250388074496)] ⟨10,0⟩ 4,
      .pair 134653730816 1406513152 196274929664 [(22,5208740943024357376)] ⟨10,0⟩ 4,
      .pair 163001884672 1702621184 237595967488 [(22,7632753348642340864)] ⟨10,0⟩ 4,
      .pair 120119296 1396736 10330259456 [] ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.pair 7087038464 74027008 10330259456 [(22,14428645271535616)] ⟨10,0⟩ 8,
      .pair 207478784 2412544 17843175424 [] ⟨10,0⟩ 4,
      .pair 12241248256 127864832 17843175424 [(22,43047445810118656)] ⟨10,0⟩ 8,
      .pair 14818353152 154783744 21599633408 [(22,63080606187126784)] ⟨10,0⟩ 8,
      .pair 316678144 2412544 21599633408 [(23,119245002244096)] ⟨10,0⟩ 4,
      .pair 644276224 234778624 26918912 [(22,119245002244096)] ⟨10,0⟩ 4])
    (.leaf [.pair 644276224 6729728 939114496 [(22,119245002244096)] ⟨10,0⟩ 4,
      .pair 39300849664 410513408 57285984256 [(22,443710653350281216)] ⟨10,0⟩ 4,
      .pair 889101189120 9287024640 1295978004480 [(22,227090182273656422400)] ⟨10,0⟩ 4,
      .pair 655196160 7618560 56346869760 [] ⟨10,0⟩ 4,
      .pair 38656573440 14086717440 1615134720 [(22,429282008078745600)] ⟨10,0⟩ 4,
      .pair 38656573440 403783680 56346869760 [(22,429282008078745600)] ⟨10,0⟩ 4,
      .pair 146894979072 1534377984 214118105088 [(22,6198832196657086464)] ⟨10,0⟩ 8])))
    (.branch
    (.branch
    (.leaf [.pair 177820237824 1857404928 259195600896 [(22,9083607290946256896)] ⟨10,0⟩ 4,
      .pair 3800137728 28950528 259195600896 [(23,17171280323149824)] ⟨10,0⟩ 4,
      .pair 471610195968 4926160896 687431811072 [(22,63894334082440495104)] ⟨10,0⟩ 4,
      .pair 3260037693440 34052423680 4751919349760 [(22,3053101339456936345600)] ⟨10,0⟩ 4,
      .pair 2402385920 27934720 206605189120 [] ⟨10,0⟩ 4,
      .pair 141740769280 51651297280 5922160640 [(22,5771458108614246400)] ⟨10,0⟩ 4])
    (.leaf [.pair 141740769280 1480540160 206605189120 [(22,5771458108614246400)] ⟨10,0⟩ 4,
      .pair 296367063040 3095674880 431992668160 [(22,25232242474850713600)] ⟨10,0⟩ 8,
      .pair 12885524480 134594560 18782289920 [(22,47698000897638400)] ⟨10,0⟩ 4,
      .pair 2904397217792 30337613824 4233528147968 [(22,2423304567284662534144)] ⟨10,0⟩ 4,
      .pair 126278139904 1319026688 184066441216 [(22,4580916006209191936)] ⟨10,0⟩ 8,
      .pair 538614923264 5626052608 785099718656 [(22,83339855088389718016)] ⟨10,0⟩ 8]))
    (.branch
    (.leaf [.pair 652007538688 6810484736 950383869952 [(22,122124053578277453824)] ⟨10,0⟩ 4,
      .pair 13933838336 106151936 950383869952 [(23,230858324344569856)] ⟨10,0⟩ 4,
      .pair 1729237385216 18062589952 2520583307264 [(22,859023824886144434176)] ⟨10,0⟩ 4,
      .pair 74736041984 511459328 86398533632 [(24,1604560750196555776),(23,4752628809440690176),(10,44189335951608119296)] ⟨10,0⟩ 4,
      .pair 74736041984 619134976 71372701696 [(24,1604560750196555776),(23,4752628809440690176),(10,44189335951608119296)] ⟨10,0⟩ 4,
      .pair 157203398656 1642053632 229143937024 [(22,7099370453604499456)] ⟨10,0⟩ 8])
    (.leaf [.pair 287455379456 93874880512 17408917504 [(23,98252788559087927296),(15,148569095502842298368)] ⟨10,0⟩ 4,
      .pair 371588661248 5276106752 22504210432 [(23,164183273683806060544),(15,248263289272744804352),(5,118734616608704036864)] ⟨10,0⟩ 4,
      .pair 3556404756480 37148098560 5183912017920 [(22,3633442916378502758400)] ⟨10,0⟩ 4,
      .pair 1886440783872 19704643584 2749727244288 [(22,1022309345319047921664)] ⟨10,0⟩ 4,
      .pair 13040150773760 136209694720 19007677399040 [(22,48849621431310981529600)] ⟨10,0⟩ 4,
      .pair 11617588871168 121350455296 16934112591872 [(22,38772873076554600546304)] ⟨10,0⟩ 4,
      .pair 6916949540864 72250359808 10082333229056 [(22,13744381198178310946816)] ⟨10,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check5 : cleared slice5 plan5 = true := by decide +kernel

def plan6 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 1024 ⟨6,0⟩ 4,
      .sub 1 12288 ⟨6,0⟩ 4,
      .sub 1 20480 ⟨6,0⟩ 4,
      .sub 1 45056 ⟨6,0⟩ 4,
      .sub 1 53248 ⟨6,0⟩ 4])
    (.leaf [.sub 1 77824 ⟨6,0⟩ 4,
      .sub 1 126976 ⟨6,0⟩ 4,
      .sub 1 245760 ⟨6,0⟩ 4,
      .sub 1 638976 ⟨6,0⟩ 4,
      .sub 1 933888 ⟨6,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 1523712 ⟨6,0⟩ 4,
      .sub 1 901120 ⟨6,0⟩ 4,
      .sub 1 1064960 ⟨6,0⟩ 4,
      .sub 1 2539520 ⟨6,0⟩ 4,
      .sub 1 802816 ⟨6,0⟩ 4])
    (.leaf [.sub 1 2342912 ⟨6,0⟩ 4,
      .sub 1 3424256 ⟨6,0⟩ 4,
      .sub 1 5586944 ⟨6,0⟩ 4,
      .sub 1 4046848 ⟨6,0⟩ 4,
      .sub 1 4734976 ⟨6,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 1 9650176 ⟨6,0⟩ 4,
      .sub 1 12779520 ⟨6,0⟩ 4,
      .sub 1 30474240 ⟨6,0⟩ 4,
      .sub 1 48562176 ⟨6,0⟩ 4,
      .sub 1 115802112 ⟨6,0⟩ 4])
    (.leaf [.sub 1 46858240 ⟨6,0⟩ 4,
      .sub 1 111738880 ⟨6,0⟩ 4,
      .sub 1 94699520 ⟨6,0⟩ 4,
      .sub 1 41746432 ⟨6,0⟩ 4,
      .sub 1 99549184 ⟨6,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 178061312 ⟨6,0⟩ 4,
      .sub 1 424607744 ⟨6,0⟩ 4,
      .sub 1 359858176 ⟨6,0⟩ 4,
      .pair 121856 50176 295936 [] ⟨6,0⟩ 4,
      .pair 5404672 252928 2609152 [(17,34733031424)] ⟨6,0⟩ 4])
    (.leaf [.pair 12888064 603136 6221824 [(17,197505581056)] ⟨6,0⟩ 8,
      .pair 1079296 31744 36696064 [] ⟨6,0⟩ 4,
      .pair 487424 200704 1183744 [] ⟨6,0⟩ 8,
      .pair 15110144 7936 2935685120 [(14,4659519422464)] ⟨6,0⟩ 4,
      .pair 19984384 8228864 48533504 [] ⟨6,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.pair 22908928 9433088 55635968 [] ⟨6,0⟩ 4,
      .pair 25833472 10637312 62738432 [] ⟨6,0⟩ 4,
      .pair 21585920 634880 733921280 [] ⟨6,0⟩ 4,
      .pair 21618688 1011712 10436608 [(17,555728502784)] ⟨6,0⟩ 8,
      .pair 670179328 31363072 323534848 [(17,534055091175424)] ⟨6,0⟩ 4])
    (.leaf [.pair 886366208 41480192 427900928 [(17,934179613179904)] ⟨6,0⟩ 4,
      .pair 1016078336 47550464 490520576 [(17,1227604262649856)] ⟨6,0⟩ 4,
      .pair 1145790464 53620736 553140224 [(17,1561041364320256)] ⟨6,0⟩ 4,
      .pair 51552256 2412544 24887296 [(17,3160089296896)] ⟨6,0⟩ 4,
      .pair 2113642496 98914304 1020379136 [(17,5312110108082176)] ⟨6,0⟩ 4]))
    (.branch
    (.leaf [.pair 2422956032 113389568 1169702912 [(17,6980637256843264)] ⟨6,0⟩ 4,
      .pair 2732269568 127864832 1319026688 [(17,8876690834980864)] ⟨6,0⟩ 8,
      .pair 82026496 2412544 2788900864 [] ⟨6,0⟩ 4,
      .pair 177004544 5206016 229064704 [(15,108410410369024)] ⟨6,0⟩ 4,
      .pair 228810752 6729728 7779565568 [] ⟨6,0⟩ 4])
    (.leaf [.pair 60440576 24887296 146784256 [] ⟨6,0⟩ 4,
      .pair 2478063616 1020379136 6018154496 [] ⟨6,0⟩ 4,
      .pair 3203350528 87486464 5276106752 [(16,35506763339923456)] ⟨6,0⟩ 4,
      .pair 79937536 32915456 194134016 [] ⟨6,0⟩ 4,
      .pair 3757064192 1547026432 9124298752 [] ⟨6,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 91635712 37732352 222543872 [] ⟨6,0⟩ 4,
      .pair 103333888 42549248 250953728 [] ⟨6,0⟩ 4,
      .pair 130629632 53788672 317243392 [] ⟨6,0⟩ 4,
      .pair 3540090880 104120320 120363089920 [] ⟨6,0⟩ 4,
      .pair 4576215040 134594560 155591311360 [] ⟨6,0⟩ 4])
    (.leaf [.pair 2140307456 24887296 4081516544 [(20,2477510008766464)] ⟨6,0⟩ 4,
      .pair 2680717312 125452288 1294139392 [(17,8544881458806784)] ⟨6,0⟩ 4,
      .pair 109909409792 5143543808 53059715072 [(17,14363945732254203904)] ⟨6,0⟩ 4,
      .pair 142078017536 6648971264 68589387776 [(17,24002572017788256256)] ⟨6,0⟩ 4,
      .pair 3545464832 165920768 1711603712 [(17,14946873810878464)] ⟨6,0⟩ 4]))
    (.branch
    (.leaf [.pair 166636847104 7798276096 80445374464 [(17,33017644248230526976)] ⟨6,0⟩ 4,
      .pair 4064313344 190201856 1962082304 [(17,19641668202397696)] ⟨6,0⟩ 4,
      .pair 4583161856 214482944 2212560896 [(17,24976661829124096)] ⟨6,0⟩ 4,
      .pair 5793808384 271138816 2797010944 [(17,39914643983958016)] ⟨6,0⟩ 4,
      .pair 397364789248 18595889152 191831277568 [(17,187751219660056428544)] ⟨6,0⟩ 4])
    (.leaf [.pair 9691824128 453558272 4678811648 [(17,111690196109492224)] ⟨6,0⟩ 4,
      .pair 13816004608 646561792 6669795328 [(17,226970253660258304)] ⟨6,0⟩ 4,
      .pair 9129066496 106151936 17408917504 [(20,45072934066192384)] ⟨6,0⟩ 4,
      .pair 13452345344 395657216 457379741696 [] ⟨6,0⟩ 4,
      .pair 17389617152 511459328 591246983168 [] ⟨6,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check6 : cleared slice6 plan6 = true := by decide +kernel

def plan7 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 5195776 ⟨12,16⟩ 4,
      .sub 0 62349312 ⟨12,16⟩ 4,
      .sub 0 228614144 ⟨12,16⟩ 4,
      .sub 0 270180352 ⟨12,16⟩ 4,
      .sub 0 644276224 ⟨12,16⟩ 4,
      .sub 0 20783104 ⟨12,16⟩ 16,
      .sub 0 3242164224 ⟨12,16⟩ 4])
    (.leaf [.sub 0 7731314688 ⟨12,16⟩ 4,
      .sub 0 249397248 ⟨12,16⟩ 12,
      .sub 0 11887935488 ⟨12,16⟩ 4,
      .sub 0 28348153856 ⟨12,16⟩ 4,
      .sub 0 914456576 ⟨12,16⟩ 12,
      .sub 0 1080721408 ⟨12,16⟩ 12,
      .sub 0 24025268224 ⟨12,16⟩ 4,
      .sub 0 2577104896 ⟨12,16⟩ 12]))
    (.branch
    (.leaf [.sub 0 83132416 ⟨12,16⟩ 8,
      .sub 0 12968656896 ⟨12,16⟩ 8,
      .sub 0 30925258752 ⟨12,16⟩ 8,
      .sub 0 997588992 ⟨12,16⟩ 4,
      .sub 0 47551741952 ⟨12,16⟩ 8,
      .sub 0 113392615424 ⟨12,16⟩ 8,
      .sub 0 3657826304 ⟨12,16⟩ 4,
      .sub 0 96101072896 ⟨12,16⟩ 8])
    (.leaf [.drop 7 1298944 ⟨12,16⟩ 4,
      .drop 7 15587328 ⟨12,16⟩ 4,
      .drop 7 25978880 ⟨12,16⟩ 4,
      .drop 7 57153536 ⟨12,16⟩ 4,
      .drop 7 98719744 ⟨12,16⟩ 4,
      .drop 7 119502848 ⟨12,16⟩ 4,
      .drop 7 5195776 ⟨12,16⟩ 4,
      .drop 7 1184636928 ⟨12,16⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 7 1434034176 ⟨12,16⟩ 4,
      .drop 7 2390056960 ⟨12,16⟩ 4,
      .drop 7 1018372096 ⟨12,16⟩ 4,
      .drop 7 4343668736 ⟨12,16⟩ 4,
      .drop 7 5258125312 ⟨12,16⟩ 4,
      .drop 6 644276224 ⟨12,16⟩ 4,
      .drop 6 644276224 ⟨12,16⟩ 4])
    (.leaf [.drop 7 20783104 ⟨12,16⟩ 8,
      .drop 7 1267769344 ⟨12,16⟩ 4,
      .drop 7 28680683520 ⟨12,16⟩ 4,
      .drop 7 1246986240 ⟨12,16⟩ 4,
      .drop 7 4738547712 ⟨12,16⟩ 4,
      .drop 6 7731314688 ⟨12,16⟩ 4,
      .drop 6 7731314688 ⟨12,16⟩ 4,
      .drop 7 15213232128 ⟨12,16⟩ 4]))
    (.branch
    (.leaf [.drop 7 105162506240 ⟨12,16⟩ 4,
      .drop 7 4572282880 ⟨12,16⟩ 4,
      .drop 7 9560227840 ⟨12,16⟩ 4,
      .drop 7 93690232832 ⟨12,16⟩ 4,
      .drop 7 4073488384 ⟨12,16⟩ 4,
      .drop 7 17374674944 ⟨12,16⟩ 4,
      .drop 6 28348153856 ⟨12,16⟩ 4,
      .drop 6 28348153856 ⟨12,16⟩ 4])
    (.leaf [.drop 7 55781851136 ⟨12,16⟩ 4,
      .drop 7 5071077376 ⟨12,16⟩ 4,
      .pair 1046304587776 48964993024 505112559616 [(17,1301728050417485479936)] ⟨12,16⟩ 4,
      .pair 2015296028672 59273412608 2210324676608 [(7,131013486554230149873664)] ⟨12,16⟩ 4,
      .pair 2541025427456 48964993024 2608030154752 [(23,7677538909605169463296),(15,11609288939437574586368)] ⟨12,16⟩ 4,
      .pair 2541025427456 59273412608 1825920385024 [(23,7677538909605169463296),(7,108228532370885775982592)] ⟨12,16⟩ 4,
      .drop 13 237093650432 ⟨12,16⟩ 4,
      .pair 35574355984384 11617588871168 2154459693056 [(23,1504797626282613214806016),(15,2275420632129764618928128)] ⟨12,16⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check7 : cleared slice7 plan7 = true := by decide +kernel

def plan8 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 415744 ⟨9,0⟩ 4,
      .sub 1 21618688 ⟨9,0⟩ 4,
      .sub 1 51552256 ⟨9,0⟩ 4,
      .sub 1 61530112 ⟨9,0⟩ 4])
    (.leaf [.sub 1 1662976 ⟨9,0⟩ 16,
      .sub 1 3199565824 ⟨9,0⟩ 4,
      .sub 1 86474752 ⟨9,0⟩ 12,
      .sub 1 7629733888 ⟨9,0⟩ 4,
      .sub 1 206209024 ⟨9,0⟩ 12]))
    (.branch
    (.leaf [.sub 1 246120448 ⟨9,0⟩ 12,
      .sub 1 6651904 ⟨9,0⟩ 8,
      .sub 1 12798263296 ⟨9,0⟩ 8,
      .sub 1 30518935552 ⟨9,0⟩ 8,
      .sub 1 984481792 ⟨9,0⟩ 4])
    (.leaf [.drop 12 1662976 ⟨9,0⟩ 4,
      .drop 12 1662976 ⟨9,0⟩ 4,
      .drop 7 312639488 ⟨9,0⟩ 4,
      .pair 12166332416 9691824128 10929078272 [(24,42522161579032576)] ⟨9,0⟩ 4,
      .drop 12 206209024 ⟨9,0⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check8 : cleared slice8 plan8 = true := by decide +kernel

def plan9 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 0 7491584 ⟨186,0⟩ 4,
      .sub 0 89899008 ⟨186,0⟩ 4,
      .sub 0 329629696 ⟨186,0⟩ 4,
      .sub 0 1108754432 ⟨186,0⟩ 4,
      .sub 0 29966336 ⟨186,0⟩ 8,
      .sub 0 13305053184 ⟨186,0⟩ 4,
      .sub 0 359596032 ⟨186,0⟩ 4,
      .sub 0 48785195008 ⟨186,0⟩ 4])
    (.leaf [.sub 0 1318518784 ⟨186,0⟩ 4,
      .sub 0 4435017728 ⟨186,0⟩ 8,
      .sub 0 53220212736 ⟨186,0⟩ 4,
      .sub 0 195140780032 ⟨186,0⟩ 4,
      .pair 161069056 1872896 277188608 [(19,14030957707264)] ⟨186,0⟩ 4,
      .drop 9 127356928 ⟨186,0⟩ 8,
      .drop 3 7491584 ⟨186,0⟩ 8,
      .pair 254713856 7491584 329629696 [(15,224495323316224)] ⟨186,0⟩ 2]))
    (.branch
    (.leaf [.pair 12241248256 5266583552 569360384 [(19,81042811717156864)] ⟨186,0⟩ 4,
      .pair 14818353152 172306432 25501351936 [(19,118758026034282496)] ⟨186,0⟩ 4,
      .pair 644276224 7491584 1108754432 [(19,224495323316224)] ⟨186,0⟩ 2,
      .drop 9 2547138560 ⟨186,0⟩ 8,
      .drop 3 149831680 ⟨186,0⟩ 8,
      .pair 103413825536 172306432 5873401856 [(23,12716313093924192256),(16,19228473432681218048),(4,13156323927623991296),(2,1012024917509537792)] ⟨186,0⟩ 4,
      .pair 21905391616 329629696 1108754432 [(19,259516593753554944),(15,33225307850801152)] ⟨186,0⟩ 4,
      .drop 9 509427712 ⟨186,0⟩ 4])
    (.leaf [.drop 3 29966336 ⟨186,0⟩ 4,
      .pair 21905391616 329629696 1108754432 [(19,259516593753554944),(15,33225307850801152)] ⟨186,0⟩ 2,
      .pair 8893588996096 6262964224 4998264979456 [(23,94049851642663325925376),(19,22228115288179488063488),(15,2845814068036820271104)] ⟨186,0⟩ 4,
      .pair 48964993024 569360384 84265336832 [(19,1296684987474509824)] ⟨186,0⟩ 4,
      .pair 59273412608 689225728 102005407744 [(19,1900128416548519936)] ⟨186,0⟩ 4,
      .pair 438107832320 6592593920 22175088640 [(19,103806637501421977600),(15,13290123140320460800)] ⟨186,0⟩ 4,
      .pair 413655302144 135088242688 25051856896 [(23,203461009502787076096),(15,307655574922899488768)] ⟨186,0⟩ 4,
      .pair 1046304587776 569360384 19993059917824 [(23,1301728050417485479936),(19,307655574922899488768)] ⟨186,0⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check9 : cleared slice9 plan9 = true := by decide +kernel

def plan10 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 118784 ⟨4,6⟩ 4,
      .sub 1 1425408 ⟨4,6⟩ 4,
      .sub 1 5226496 ⟨4,6⟩ 4,
      .sub 1 6176768 ⟨4,6⟩ 4,
      .sub 1 14729216 ⟨4,6⟩ 4])
    (.leaf [.sub 1 74121216 ⟨4,6⟩ 4,
      .sub 1 176750592 ⟨4,6⟩ 4,
      .sub 1 271777792 ⟨4,6⟩ 4,
      .sub 1 648085504 ⟨4,6⟩ 4,
      .sub 1 549257216 ⟨4,6⟩ 4,
      .pair 19539968 1395712 16748544 [(13,7792047947776)] ⟨4,6⟩ 4]))
    (.branch
    (.leaf [.pair 51552256 3682304 44187648 [(13,54237450993664)] ⟨4,6⟩ 4,
      .pair 3204554752 228896768 2746761216 [(13,209574921603383296)] ⟨4,6⟩ 4,
      .pair 125198336 3682304 4256743424 [] ⟨4,6⟩ 4,
      .pair 1752776704 3682304 2297757696 [(16,10630540394758144),(13,2820347451670528)] ⟨4,6⟩ 4,
      .pair 5102010368 327368704 3483697152 [(24,7477882733461504),(13,380151140592910336)] ⟨4,6⟩ 4])
    (.leaf [.pair 20532527104 603897856 22519545856 [(7,13599505460532084736)] ⟨4,6⟩ 4,
      .pair 26542047232 780648448 34348531712 [(15,2437647997459234816)] ⟨4,6⟩ 4,
      .pair 29546807296 692273152 17026973696 [(21,250793973394702336)] ⟨4,6⟩ 4,
      .pair 287455379456 7246774272 698105921536 [(13,1686338677105978507264)] ⟨4,6⟩ 4,
      .pair 371588661248 9367781376 29110632448 [(13,2817921085062875447296),(7,272702040489955688448)] ⟨4,6⟩ 4,
      .pair 413655302144 8307277824 902429605888 [(24,49155618785361657856),(13,2498911150904814075904)] ⟨4,6⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check10 : cleared slice10 plan10 = true := by decide +kernel

def plan11 : ProofTree :=
    (.branch
    (.leaf [.sub 1 487424 ⟨1,2⟩ 4,
      .sub 1 44843008 ⟨1,2⟩ 4,
      .sub 1 72138752 ⟨1,2⟩ 4,
      .sub 1 1949696 ⟨1,2⟩ 12,
      .sub 1 6636765184 ⟨1,2⟩ 4,
      .sub 1 179372032 ⟨1,2⟩ 8])
    (.leaf [.sub 1 288555008 ⟨1,2⟩ 4,
      .sub 1 7798784 ⟨1,2⟩ 4,
      .sub 1 26547060736 ⟨1,2⟩ 4,
      .pair 41918464 487424 3604987904 [] ⟨1,2⟩ 4,
      .pair 5197889536 60440576 447018500096 [] ⟨1,2⟩ 4,
      .pair 7880671232 91635712 677737725952 [] ⟨1,2⟩ 4,
      .pair 9892757504 103333888 15028256768 [(24,28114521985908736),(20,37876297602433024)] ⟨1,2⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check11 : cleared slice11 plan11 = true := by decide +kernel

def plan12 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 0 4317184 ⟨32,0⟩ 4,
      .sub 0 638943232 ⟨32,0⟩ 4,
      .sub 0 708018176 ⟨32,0⟩ 4,
      .sub 0 915243008 ⟨32,0⟩ 4])
    (.leaf [.sub 0 104786690048 ⟨32,0⟩ 4,
      .sub 0 135455965184 ⟨32,0⟩ 4,
      .sub 0 127719571456 ⟨32,0⟩ 4,
      .drop 6 4317184 ⟨32,0⟩ 4,
      .drop 6 708018176 ⟨32,0⟩ 4]))
    (.branch
    (.leaf [.drop 6 915243008 ⟨32,0⟩ 4,
      .pair 2015296028672 21050589184 2937550143488 [(22,1166738892037096996864)] ⟨32,0⟩ 4,
      .pair 18684010496 195162112 27234320384 [(22,100285046887284736)] ⟨4,10⟩ 4,
      .pair 224208125952 2341945344 326811844608 [(22,14441046751769001984)] ⟨4,10⟩ 4])
    (.leaf [.pair 822096461824 8587132928 1198310096896 [(22,194151850773783248896)] ⟨4,10⟩ 4,
      .pair 254713856 7491584 329629696 [(15,224495323316224)] ⟨1308,0⟩ 4,
      .pair 5094277120 149831680 6592593920 [(15,89798129326489600)] ⟨1308,0⟩ 4,
      .pair 19358253056 569360384 25051856896 [(15,1296684987474509824)] ⟨1308,0⟩ 4,
      .pair 2541025427456 26542047232 3703867572224 [(22,1854872227227218477056)] ⟨32,4⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check12 : cleared slice12 plan12 = true := by decide +kernel

def plan13 : ProofTree :=
    (.branch
    (.leaf [.pair 41918464 17260544 101801984 [] ⟨6,12⟩ 4,
      .pair 5197889536 2140307456 12623446016 [] ⟨6,12⟩ 4,
      .pair 7880671232 3244982272 19138772992 [] ⟨6,12⟩ 4,
      .pair 438107832320 10264739840 252468920320 [(21,55138889037669990400)] ⟨6,12⟩ 4,
      .pair 35574355984384 402377801728 959381897216 [(24,363554956536534821502976),(23,1076831625127833817317376),(11,8878781512846478833352704),(5,386033978819412123189248)] ⟨6,12⟩ 4])
    (.leaf [.pair 18684010496 195162112 27234320384 [(22,100285046887284736)] ⟨54,0⟩ 4,
      .pair 224208125952 2341945344 326811844608 [(22,14441046751769001984)] ⟨54,0⟩ 4,
      .pair 822096461824 8587132928 1198310096896 [(22,194151850773783248896)] ⟨54,0⟩ 4,
      .drop 12 17733976064 ⟨129,0⟩ 4,
      .pair 12166332416 869023744 10428284928 [(13,3020809070543110144)] ⟨4,1308⟩ 4,
      .drop 12 152879104 ⟨21,12⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check13 : cleared slice13 plan13 = true := by decide +kernel

def plan14 : ProofTree :=
    (.branch
    (.leaf [.sub 0 644276224 ⟨186,12⟩ (-4),
      .sub 0 7731314688 ⟨186,12⟩ (-4),
      .sub 0 28348153856 ⟨186,12⟩ (-4),
      .sub 0 2577104896 ⟨186,12⟩ (-8),
      .sub 0 30925258752 ⟨186,12⟩ (-4),
      .sub 0 113392615424 ⟨186,12⟩ (-4)])
    (.leaf [.pair 2541025427456 59535491072 1464319737856 [(21,1854872227227218477056)] ⟨64,6⟩ 4,
      .pair 51552256 3682304 44187648 [(13,54237450993664)] ⟨4,76⟩ 4,
      .pair 8454569984 603897856 7246774272 [(13,1458770481925586944)] ⟨4,76⟩ 4,
      .pair 10929078272 780648448 9367781376 [(13,2437647997459234816)] ⟨4,76⟩ 4,
      .sub 0 2826502144 ⟨38,16⟩ 4,
      .pair 2541025427456 26542047232 3703867572224 [(22,1854872227227218477056)] ⟨164,0⟩ 4,
      .drop 6 175931392 ⟨1,118⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check14 : cleared slice14 plan14 = true := by decide +kernel

def plan15 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 0 10919936 ⟨10,12⟩ 4,
      .sub 0 131039232 ⟨10,12⟩ 4,
      .sub 0 480477184 ⟨10,12⟩ 4,
      .sub 0 43679744 ⟨10,12⟩ 8,
      .sub 0 524156928 ⟨10,12⟩ 4])
    (.leaf [.sub 0 1921908736 ⟨10,12⟩ 4,
      .drop 12 163799040 ⟨10,12⟩ 4,
      .drop 12 32759808 ⟨10,12⟩ 4,
      .drop 12 600596480 ⟨10,12⟩ 4,
      .drop 12 54599680 ⟨10,12⟩ 4,
      .drop 12 120119296 ⟨10,12⟩ 4]))
    (.branch
    (.leaf [.drop 12 3013902336 ⟨10,12⟩ 4,
      .drop 12 11050975232 ⟨10,12⟩ 4,
      .pair 1752776704 24887296 106151936 [(23,3653063227211776),(15,5523836090974208),(5,2641834652205056)] ⟨76,0⟩ 4,
      .pair 2489745408 28950528 4747886592 [(20,3352532285915136)] ⟨76,0⟩ 4,
      .pair 8454569984 395657216 4081516544 [(17,84993761729314816)] ⟨76,0⟩ 4,
      .pair 10929078272 511459328 5276106752 [(17,142027053359693824)] ⟨76,0⟩ 4])
    (.leaf [.drop 6 15110144 ⟨1,230⟩ 4,
      .drop 6 2478063616 ⟨1,230⟩ 4,
      .drop 6 3203350528 ⟨1,230⟩ 4,
      .pair 5197889536 60440576 9912254464 [(20,14612252908847104)] ⟨1,230⟩ 4,
      .pair 1046304587776 10929078272 1525121941504 [(22,314493907038524932096)] ⟨9,10⟩ 4,
      .drop 12 5197889536 ⟨25,32⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check15 : cleared slice15 plan15 = true := by decide +kernel

def plan16 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 57344 ⟨1,6⟩ 4,
      .sub 1 2981888 ⟨1,6⟩ 4,
      .sub 1 7110656 ⟨1,6⟩ 4,
      .drop 6 3584 ⟨1,6⟩ 4,
      .drop 6 14336 ⟨1,6⟩ 8,
      .drop 6 587776 ⟨1,6⟩ 4,
      .drop 6 759808 ⟨1,6⟩ 4])
    (.leaf [.drop 9 30220288 ⟨1,6⟩ 8,
      .drop 3 1777664 ⟨1,6⟩ 8,
      .drop 6 1777664 ⟨1,6⟩ 4,
      .drop 6 72884224 ⟨1,6⟩ 4,
      .drop 6 2351104 ⟨1,6⟩ 4,
      .drop 6 2695168 ⟨1,6⟩ 4,
      .drop 6 3039232 ⟨1,6⟩ 4]))
    (.branch
    (.leaf [.drop 6 3842048 ⟨1,6⟩ 4,
      .pair 5197889536 92438528 291536896 [(20,14612252908847104),(16,2073018578763776)] ⟨1,6⟩ 4,
      .sub 0 11976704 ⟨38,0⟩ 4,
      .sub 0 1485111296 ⟨38,0⟩ 4,
      .sub 0 2251620352 ⟨38,0⟩ 4,
      .drop 12 92819456 ⟨230,12⟩ 4,
      .drop 12 1856389120 ⟨230,12⟩ 4])
    (.leaf [.drop 12 7054278656 ⟨230,12⟩ 4,
      .drop 12 371277824 ⟨230,12⟩ 4,
      .drop 12 7425556480 ⟨230,12⟩ 4,
      .drop 12 28217114624 ⟨230,12⟩ 4,
      .drop 6 290963456 ⟨25,118⟩ 4,
      .drop 6 15130099712 ⟨25,118⟩ 4,
      .drop 6 36079468544 ⟨25,118⟩ 4,
      .drop 6 9019867136 ⟨25,1308⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check16 : cleared slice16 plan16 = true := by decide +kernel

def plan17 : ProofTree :=
    (.branch
    (.leaf [.sub 1 1662976 ⟨9,6⟩ (-4),
      .sub 1 86474752 ⟨9,6⟩ (-4),
      .sub 1 206209024 ⟨9,6⟩ (-4),
      .sub 0 1018855424 ⟨560,0⟩ 4,
      .sub 0 150790602752 ⟨560,0⟩ 4,
      .drop 6 1018855424 ⟨560,0⟩ 4,
      .pair 438107832320 5094277120 753953013760 [(19,103806637501421977600)] ⟨560,0⟩ 4])
    (.leaf [.pair 1664809762816 19358253056 2865021452288 [(19,1498967845520533356544)] ⟨560,0⟩ 4,
      .pair 2541025427456 19358253056 3468183863296 [(23,7677538909605169463296),(19,1814540023524856168448)] ⟨560,0⟩ 4,
      .drop 6 152879104 ⟨25,0⟩ 2,
      .drop 6 14263975936 ⟨1,560⟩ 4,
      .pair 28214144401408 328071446528 48554574086144 [(19,430523496107897453019136)] ⟨1,560⟩ 4,
      .pair 2541025427456 74736041984 3288385847296 [(15,22341903885736842625024)] ⟨64,1308⟩ 4,
      .pair 152879104 1777664 291536896 [(20,12640357187584)] ⟨1,76⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check17 : cleared slice17 plan17 = true := by decide +kernel

def plan18 : ProofTree :=
    (.leaf [.drop 6 175931392 ⟨33,0⟩ 4,
      .sub 1 1949696 ⟨1,20⟩ (-4),
      .pair 1664809762816 48964993024 2154459693056 [(15,9590282167361474658304)] ⟨1308,12⟩ 4,
      .drop 12 152879104 ⟨25,10⟩ 4,
      .drop 12 14064877568 ⟨25,10⟩ 4])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check18 : cleared slice18 plan18 = true := by decide +kernel

def plan19 : ProofTree :=
    (.branch
    (.leaf [.pair 115032064 3383296 175931392 [(16,45786767294464)] ⟨1,16⟩ 4,
      .drop 6 1232896 ⟨25,6⟩ 4,
      .drop 6 64110592 ⟨25,6⟩ 4,
      .drop 6 152879104 ⟨25,6⟩ 8,
      .drop 6 231784448 ⟨25,6⟩ 4,
      .drop 6 7949713408 ⟨25,6⟩ 4])
    (.leaf [.drop 6 12052791296 ⟨25,6⟩ 4,
      .drop 6 28741271552 ⟨25,6⟩ 4,
      .sub 0 87621566464 ⟨560,12⟩ (-4),
      .drop 12 371277824 ⟨20,12⟩ 4,
      .pair 829827776512 9649160192 1428075708416 [(19,372425169643509907456)] ⟨373,0⟩ 4,
      .pair 115032064 8216576 164331520 [(14,270048484655104)] ⟨20,16⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check19 : cleared slice19 plan19 = true := by decide +kernel

def plan20 : ProofTree :=
    (.branch
    (.leaf [.sub 1 56541184 ⟨9,2⟩ 4,
      .sub 1 8368095232 ⟨9,2⟩ 4,
      .sub 1 226164736 ⟨9,2⟩ 8,
      .sub 1 33472380928 ⟨9,2⟩ 4,
      .sub 0 8216576 ⟨50,0⟩ 4])
    (.leaf [.sub 0 1216053248 ⟨50,0⟩ 4,
      .sub 0 32866304 ⟨50,0⟩ 4,
      .pair 98115584 4591616 47366144 [(17,11446691823616)] ⟨6,16⟩ 4,
      .pair 12166332416 569360384 5873401856 [(17,176004333479919616)] ⟨6,16⟩ 4,
      .sub 1 16154624 ⟨20,4⟩ 4,
      .pair 1046304587776 10929078272 1525121941504 [(22,314493907038524932096)] ⟨109,0⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check20 : cleared slice20 plan20 = true := by decide +kernel

def plan21 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 4038656 ⟨2,4⟩ 4,
      .sub 1 597721088 ⟨2,4⟩ 4,
      .sub 1 16154624 ⟨2,4⟩ 8,
      .sub 1 2390884352 ⟨2,4⟩ 4,
      .sub 1 56541184 ⟨9,20⟩ 4,
      .sub 1 226164736 ⟨9,20⟩ 4])
    (.leaf [.drop 12 1752776704 ⟨9,20⟩ 4,
      .drop 7 9272754176 ⟨9,20⟩ 4,
      .drop 7 11986731008 ⟨9,20⟩ 4,
      .drop 12 7011106816 ⟨9,20⟩ 4,
      .sub 0 1485111296 ⟨32,12⟩ 4,
      .pair 1299472384 92819456 1856389120 [(14,34461805648543744)] ⟨32,12⟩ 4]))
    (.branch
    (.leaf [.drop 12 7054278656 ⟨32,12⟩ 4,
      .drop 12 8539389952 ⟨32,12⟩ 4,
      .drop 12 371277824 ⟨32,12⟩ 4,
      .pair 5197889536 371277824 7425556480 [(14,551388890376699904)] ⟨32,12⟩ 4,
      .drop 12 170787799040 ⟨32,12⟩ 4,
      .drop 12 90591789056 ⟨32,12⟩ 4])
    (.leaf [.drop 6 291536896 ⟨21,0⟩ 4,
      .drop 6 376864768 ⟨21,0⟩ 4,
      .drop 6 76668870656 ⟨25,3926⟩ 4,
      .drop 6 306675482624 ⟨25,3926⟩ 12,
      .drop 6 1226701930496 ⟨25,3926⟩ 4,
      .drop 12 602955186176 ⟨129,230⟩ 4,
      .drop 12 10767056896 ⟨230,64⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check21 : cleared slice21 plan21 = true := by decide +kernel

def plan22 : ProofTree :=
    (.branch
    (.leaf [.sub 1 4038656 ⟨14,0⟩ 4,
      .sub 1 597721088 ⟨14,0⟩ 4,
      .sub 1 16154624 ⟨14,0⟩ 8,
      .sub 1 2390884352 ⟨14,0⟩ 4,
      .sub 0 8216576 ⟨2,16⟩ 4])
    (.leaf [.sub 0 1216053248 ⟨2,16⟩ 4,
      .sub 0 32866304 ⟨2,16⟩ 4,
      .pair 98115584 4591616 47366144 [(17,11446691823616)] ⟨118,0⟩ 4,
      .pair 12166332416 569360384 5873401856 [(17,176004333479919616)] ⟨118,0⟩ 4,
      .sub 0 2826502144 ⟨50,12⟩ 4,
      .drop 12 150738796544 ⟨129,20⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check22 : cleared slice22 plan22 = true := by decide +kernel

def plan23 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 139264 ⟨20,0⟩ 4,
      .sub 1 2785280 ⟨20,0⟩ 4,
      .sub 1 10584064 ⟨20,0⟩ 4,
      .drop 12 4317184 ⟨20,0⟩ 2])
    (.leaf [.pair 115032064 6545408 147619840 [(24,3801314492416),(14,193246416338944)] ⟨20,0⟩ 4,
      .sub 0 11976704 ⟨2,12⟩ 4,
      .sub 0 1485111296 ⟨2,12⟩ 4,
      .sub 0 2251620352 ⟨2,12⟩ 4,
      .drop 12 92819456 ⟨2,12⟩ 4]))
    (.branch
    (.leaf [.drop 12 1856389120 ⟨2,12⟩ 4,
      .drop 12 371277824 ⟨2,12⟩ 4,
      .drop 12 7425556480 ⟨2,12⟩ 4,
      .pair 9892757504 4073488384 24025268224 [] ⟨118,12⟩ 4,
      .pair 1046304587776 48964993024 505112559616 [(17,1301728050417485479936)] ⟨118,12⟩ 4])
    (.leaf [.drop 6 60440576 ⟨1,32⟩ 4,
      .drop 6 9912254464 ⟨1,32⟩ 4,
      .drop 6 12813402112 ⟨1,32⟩ 4,
      .pair 35574355984384 371588661248 51854146011136 [(22,363554956536534821502976)] ⟨9,32⟩ 4,
      .pair 35574355984384 413655302144 61220984717312 [(19,684442835967375723986944)] ⟨9,560⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check23 : cleared slice23 plan23 = true := by decide +kernel

end BentFive

namespace BentFive

def part0b0a0 : List Term :=
  [⟨11841536,⟨16,0⟩,4⟩,
   ⟨78284032,⟨16,0⟩,4⟩,
   ⟨233870336,⟨16,0⟩,4⟩,
   ⟨628404224,⟨10,0⟩,4⟩,
   ⟨935481344,⟨16,0⟩,4⟩,
   ⟨1053896704,⟨16,0⟩,4⟩,
   ⟨1274596352,⟨16,0⟩,4⟩,
   ⟨1371123712,⟨20,9⟩,4⟩,
   ⟨1427664896,⟨20,9⟩,4⟩,
   ⟨1468350464,⟨186,0⟩,4⟩,
   ⟨1546109632,⟨16,0⟩,4⟩,
   ⟨3335929856,⟨169,20⟩,4⟩,
   ⟨3335929856,⟨356,9⟩,4⟩,
   ⟨4154361088,⟨10,0⟩,4⟩,
   ⟨5098385408,⟨16,0⟩,4⟩,
   ⟨6184438528,⟨16,0⟩,4⟩,
   ⟨6967278848,⟨16,0⟩,4⟩,
   ⟨9707219968,⟨186,0⟩,4⟩,
   ⟨14429999104,⟨16,0⟩,-4⟩,
   ⟨20814459904,⟨16,0⟩,4⟩,
   ⟨21868356608,⟨16,0⟩,4⟩,
   ⟨34620873728,⟨20,9⟩,4⟩,
   ⟨37252569088,⟨12,0⟩,4⟩,
   ⟨37684699136,⟨230,129⟩,4⟩,
   ⟨44257611776,⟨230,9⟩,-4⟩,
   ⟨47621840896,⟨12,10⟩,4⟩,
   ⟨90635116544,⟨16,12⟩,4⟩,
   ⟨103413825536,⟨3926,9⟩,-4⟩,
   ⟨113439075328,⟨16,0⟩,4⟩,
   ⟨117916639232,⟨129,20⟩,4⟩,
   ⟨137603757248,⟨16,0⟩,4⟩,
   ⟨144571036096,⟨16,0⟩,4⟩]

def part0b0a32 : List Term :=
  [⟨150738796544,⟨230,129⟩,4⟩,
   ⟨196819861504,⟨20,9⟩,-4⟩,
   ⟨234944774144,⟨16,0⟩,-4⟩,
   ⟨246275593856,⟨12,0⟩,4⟩,
   ⟨284992482304,⟨16,0⟩,-4⟩,
   ⟨286889967616,⟨356,129⟩,4⟩,
   ⟨299422481408,⟨16,0⟩,-4⟩,
   ⟨314826532352,⟨12,10⟩,4⟩,
   ⟨431900043008,⟨16,0⟩,4⟩,
   ⟨510063781888,⟨12,0⟩,-4⟩,
   ⟨599185980928,⟨16,12⟩,4⟩,
   ⟨652040298496,⟨12,10⟩,-4⟩,
   ⟨735738239488,⟨12,0⟩,4⟩,
   ⟨1160505500672,⟨10,0⟩,4⟩,
   ⟨1240979922944,⟨16,12⟩,-4⟩,
   ⟨1476277067776,⟨12,0⟩,-4⟩,
   ⟨1727600172032,⟨16,0⟩,4⟩,
   ⟨1790043551744,⟨16,12⟩,4⟩,
   ⟨2223397249024,⟨3926,129⟩,-4⟩,
   ⟨2353860813056,⟨16,0⟩,4⟩,
   ⟨2711676219392,⟨186,0⟩,4⟩,
   ⟨2809688612864,⟨186,12⟩,-4⟩,
   ⟨2855277962896,⟨16,0⟩,4⟩,
   ⟨4009782908416,⟨12,0⟩,4⟩,
   ⟨4095478317056,⟨10,0⟩,4⟩,
   ⟨4863942978656,⟨12,0⟩,4⟩,
   ⟨4875104063488,⟨16,0⟩,-4⟩,
   ⟨5913594007808,⟨16,0⟩,-4⟩,
   ⟨7672066339264,⟨10,0⟩,4⟩,
   ⟨8304700448768,⟨12,0⟩,-4⟩,
   ⟨8893588996096,⟨3926,129⟩,-8⟩,
   ⟨9415443252224,⟨16,0⟩,4⟩]

def part0b0a64 : List Term :=
  [⟨9755760478208,⟨16,12⟩,4⟩,
   ⟨9759622502912,⟨12,0⟩,-4⟩,
   ⟨10073759692288,⟨12,0⟩,-4⟩,
   ⟨11421111851584,⟨16,0⟩,4⟩,
   ⟨11833923123328,⟨16,12⟩,4⟩,
   ⟨15889691343872,⟨10,0⟩,-4⟩,
   ⟨17926808475904,⟨186,0⟩,4⟩,
   ⟨18574765408768,⟨186,12⟩,-4⟩,
   ⟨19500416253952,⟨16,0⟩,-4⟩,
   ⟨20205250576384,⟨16,12⟩,-4⟩,
   ⟨20213249253376,⟨12,0⟩,4⟩,
   ⟨23654376031232,⟨16,0⟩,-4⟩,
   ⟨24509353478144,⟨16,12⟩,-4⟩,
   ⟨27075081782272,⟨10,0⟩,4⟩,
   ⟨37128387694592,⟨186,0⟩,-4⟩,
   ⟨38470377611264,⟨186,12⟩,4⟩,
   ⟨56075465670656,⟨10,0⟩,-4⟩]

def part0b0 : List Term :=
  part0b0a0 ++ part0b0a32 ++ part0b0a64

def part0b1a0 : List Term :=
  [⟨61633024,⟨2,0⟩,2⟩,
   ⟨64174592,⟨2,0⟩,2⟩,
   ⟨149952512,⟨16,2⟩,2⟩,
   ⟨149952512,⟨50,0⟩,2⟩,
   ⟨935481344,⟨16,0⟩,4⟩,
   ⟨1556233856,⟨2,0⟩,2⟩,
   ⟨3185846272,⟨9,6⟩,-2⟩,
   ⟨3317221376,⟨9,6⟩,-2⟩,
   ⟨4433494016,⟨129,76⟩,2⟩,
   ⟨5098385408,⟨16,0⟩,4⟩,
   ⟨5206777856,⟨76,9⟩,-2⟩,
   ⟨5485339136,⟨2,0⟩,2⟩,
   ⟨5711538688,⟨2,0⟩,2⟩,
   ⟨6184438528,⟨16,0⟩,4⟩,
   ⟨6224935424,⟨2,0⟩,2⟩,
   ⟨6392479744,⟨9,6⟩,2⟩,
   ⟨7751131136,⟨118,9⟩,-2⟩,
   ⟨7751131136,⟨169,6⟩,-2⟩,
   ⟨7957649408,⟨32,0⟩,2⟩,
   ⟨8847198208,⟨2,0⟩,-2⟩,
   ⟨11360739328,⟨2,0⟩,-2⟩,
   ⟨11829223424,⟨2,0⟩,-2⟩,
   ⟨12166332416,⟨1308,9⟩,-2⟩,
   ⟨13345773568,⟨16,2⟩,2⟩,
   ⟨13345773568,⟨50,0⟩,2⟩,
   ⟨18594111488,⟨560,0⟩,2⟩,
   ⟨27640561664,⟨16,2⟩,-2⟩,
   ⟨27640561664,⟨50,0⟩,-2⟩,
   ⟨35388792832,⟨2,0⟩,-2⟩,
   ⟨80442618368,⟨9,6⟩,-2⟩,
   ⟨83257839616,⟨16,0⟩,4⟩,
   ⟨113820787072,⟨2,0⟩,2⟩]

def part0b1a32 : List Term :=
  [⟨118514427776,⟨2,0⟩,2⟩,
   ⟨138504813184,⟨2,0⟩,2⟩,
   ⟨150738796544,⟨230,129⟩,4⟩,
   ⟨161410113536,⟨9,6⟩,2⟩,
   ⟨177030447104,⟨230,9⟩,-4⟩,
   ⟨235735341056,⟨2,0⟩,-2⟩,
   ⟨245456386048,⟨2,0⟩,-2⟩,
   ⟨261576146944,⟨1308,129⟩,-2⟩,
   ⟨273982779392,⟨129,6⟩,-2⟩,
   ⟨276924801536,⟨16,2⟩,2⟩,
   ⟨276924801536,⟨50,0⟩,2⟩,
   ⟨286858668032,⟨2,0⟩,-2⟩,
   ⟨413655302144,⟨3926,9⟩,-4⟩,
   ⟨418242971648,⟨2,0⟩,2⟩,
   ⟨453756301312,⟨16,0⟩,4⟩,
   ⟨457316737024,⟨9,6⟩,2⟩,
   ⟨471739165696,⟨12,2⟩,2⟩,
   ⟨471739165696,⟨38,0⟩,2⟩,
   ⟨549753257984,⟨129,6⟩,2⟩,
   ⟨550415028992,⟨16,0⟩,4⟩,
   ⟨573541654528,⟨16,2⟩,-2⟩,
   ⟨573541654528,⟨50,0⟩,-2⟩,
   ⟨603048005632,⟨32,12⟩,2⟩,
   ⟨666597277696,⟨129,118⟩,-2⟩,
   ⟨787400640512,⟨2,0⟩,-2⟩,
   ⟨866227093504,⟨2,0⟩,-2⟩,
   ⟨939779096576,⟨16,0⟩,-4⟩,
   ⟨977023582208,⟨12,2⟩,-2⟩,
   ⟨977023582208,⟨38,0⟩,-2⟩,
   ⟨1046304587776,⟨1308,129⟩,-2⟩,
   ⟨1139969929216,⟨16,0⟩,-4⟩,
   ⟨1147736526848,⟨38,16⟩,2⟩]

def part0b1a64 : List Term :=
  [⟨1147736526848,⟨50,12⟩,2⟩,
   ⟨1248978599936,⟨32,12⟩,-2⟩,
   ⟨1630793138176,⟨2,0⟩,2⟩,
   ⟨1727600172032,⟨16,0⟩,4⟩,
   ⟨2377088303104,⟨38,16⟩,-2⟩,
   ⟨2377088303104,⟨50,12⟩,-2⟩,
   ⟨2873974873568,⟨2,0⟩,2⟩,
   ⟨2942952957952,⟨12,0⟩,4⟩,
   ⟨5905108271104,⟨12,0⟩,-4⟩,
   ⟨5952317361664,⟨2,0⟩,-2⟩,
   ⟨7160174206976,⟨16,12⟩,4⟩,
   ⟨8893588996096,⟨3926,129⟩,-4⟩,
   ⟨9415443252224,⟨16,0⟩,4⟩,
   ⟨10142392062464,⟨2,0⟩,2⟩,
   ⟨11421111851584,⟨16,0⟩,4⟩,
   ⟨11495899494272,⟨2,0⟩,2⟩,
   ⟨14695789044224,⟨32,0⟩,2⟩,
   ⟨16039131633664,⟨12,0⟩,4⟩,
   ⟨16338563290624,⟨2,0⟩,-2⟩,
   ⟨19455771914624,⟨12,0⟩,4⟩,
   ⟨19500416253952,⟨16,0⟩,-4⟩,
   ⟨21006007017472,⟨2,0⟩,-2⟩,
   ⟨23654376031232,⟨16,0⟩,-4⟩,
   ⟨23809269446656,⟨2,0⟩,-2⟩,
   ⟨30436591869952,⟨32,0⟩,-2⟩,
   ⟨33218801795072,⟨12,0⟩,-4⟩,
   ⟨33838957617152,⟨2,0⟩,2⟩,
   ⟨34338675390464,⟨560,0⟩,2⟩,
   ⟨35574355984384,⟨3926,129⟩,-4⟩,
   ⟨35579832332288,⟨560,12⟩,-2⟩,
   ⟨39023041912832,⟨16,12⟩,4⟩,
   ⟨39038490011648,⟨12,0⟩,-4⟩]

def part0b1a96 : List Term :=
  [⟨40295038769152,⟨12,0⟩,-4⟩,
   ⟨40569568249856,⟨2,0⟩,2⟩,
   ⟨47335692493312,⟨16,12⟩,4⟩,
   ⟨51862128484352,⟨32,0⟩,2⟩,
   ⟨65354253162496,⟨2,0⟩,-2⟩,
   ⟨71119165161472,⟨560,0⟩,-2⟩,
   ⟨73689737396224,⟨560,12⟩,2⟩,
   ⟨80821002305536,⟨16,12⟩,-4⟩,
   ⟨80852997013504,⟨12,0⟩,4⟩,
   ⟨84024028069888,⟨2,0⟩,-2⟩,
   ⟨98037413912576,⟨16,12⟩,-4⟩,
   ⟨107412159594496,⟨32,0⟩,-2⟩,
   ⟨135355830468608,⟨2,0⟩,2⟩]

def part0b1 : List Term :=
  part0b1a0 ++ part0b1a32 ++ part0b1a64 ++ part0b1a96

def part0b4a0 : List Term :=
  [⟨4410368,⟨16,0⟩,4⟩,
   ⟨61633024,⟨2,0⟩,2⟩,
   ⟨64174592,⟨2,0⟩,2⟩,
   ⟨87104768,⟨16,0⟩,4⟩,
   ⟨149952512,⟨16,2⟩,2⟩,
   ⟨149952512,⟨50,0⟩,2⟩,
   ⟨234048512,⟨10,0⟩,4⟩,
   ⟨348419072,⟨16,0⟩,4⟩,
   ⟨392522752,⟨16,0⟩,4⟩,
   ⟨546885632,⟨186,0⟩,4⟩,
   ⟨812957696,⟨16,0⟩,-4⟩,
   ⟨1556233856,⟨2,0⟩,2⟩,
   ⟨3185846272,⟨9,6⟩,-2⟩,
   ⟨3317221376,⟨9,6⟩,-2⟩,
   ⟨4433494016,⟨129,76⟩,2⟩,
   ⟨5206777856,⟨76,9⟩,-2⟩,
   ⟨5485339136,⟨2,0⟩,2⟩,
   ⟨5711538688,⟨2,0⟩,2⟩,
   ⟨6224935424,⟨2,0⟩,2⟩,
   ⟨6392479744,⟨9,6⟩,2⟩,
   ⟨7751131136,⟨118,9⟩,-2⟩,
   ⟨7751131136,⟨169,6⟩,-2⟩,
   ⟨7752324352,⟨16,0⟩,4⟩,
   ⟨7957649408,⟨32,0⟩,2⟩,
   ⟨8144847104,⟨16,0⟩,4⟩,
   ⟨8847198208,⟨2,0⟩,-2⟩,
   ⟨11360739328,⟨2,0⟩,-2⟩,
   ⟨11829223424,⟨2,0⟩,-2⟩,
   ⟨12166332416,⟨1308,9⟩,-2⟩,
   ⟨13345773568,⟨16,2⟩,2⟩,
   ⟨13345773568,⟨50,0⟩,2⟩,
   ⟨13874681344,⟨12,0⟩,4⟩]

def part0b4a32 : List Term :=
  [⟨16055914496,⟨16,0⟩,-4⟩,
   ⟨16868872192,⟨16,0⟩,-4⟩,
   ⟨17736706048,⟨12,10⟩,4⟩,
   ⟨18594111488,⟨560,0⟩,2⟩,
   ⟨27640561664,⟨16,2⟩,-2⟩,
   ⟨27640561664,⟨50,0⟩,-2⟩,
   ⟨28735987712,⟨12,0⟩,-4⟩,
   ⟨33756956672,⟨16,12⟩,4⟩,
   ⟨35388792832,⟨2,0⟩,-2⟩,
   ⟨36734664704,⟨12,10⟩,-4⟩,
   ⟨69914361856,⟨16,12⟩,-4⟩,
   ⟨80442618368,⟨9,6⟩,-2⟩,
   ⟨113820787072,⟨2,0⟩,2⟩,
   ⟨118514427776,⟨2,0⟩,2⟩,
   ⟨138504813184,⟨2,0⟩,2⟩,
   ⟨160860730304,⟨16,0⟩,4⟩,
   ⟨161410113536,⟨9,6⟩,2⟩,
   ⟨235735341056,⟨2,0⟩,-2⟩,
   ⟨245456386048,⟨2,0⟩,-2⟩,
   ⟨261576146944,⟨1308,129⟩,-2⟩,
   ⟨273982779392,⟨129,6⟩,-2⟩,
   ⟨274024956544,⟨12,0⟩,4⟩,
   ⟨276924801536,⟨16,2⟩,2⟩,
   ⟨276924801536,⟨50,0⟩,2⟩,
   ⟨286858668032,⟨2,0⟩,-2⟩,
   ⟨333160225792,⟨16,0⟩,-4⟩,
   ⟨418242971648,⟨2,0⟩,2⟩,
   ⟨432229089536,⟨10,0⟩,4⟩,
   ⟨457316737024,⟨9,6⟩,2⟩,
   ⟨471739165696,⟨12,2⟩,2⟩,
   ⟨471739165696,⟨38,0⟩,2⟩,
   ⟨549753257984,⟨129,6⟩,2⟩]

def part0b4a64 : List Term :=
  [⟨549837887488,⟨12,0⟩,-4⟩,
   ⟨567535757312,⟨12,0⟩,-4⟩,
   ⟨573541654528,⟨16,2⟩,-2⟩,
   ⟨573541654528,⟨50,0⟩,-2⟩,
   ⟨603048005632,⟨32,12⟩,2⟩,
   ⟨643442921216,⟨16,0⟩,4⟩,
   ⟨666597277696,⟨129,118⟩,-2⟩,
   ⟨666699894272,⟨16,12⟩,4⟩,
   ⟨787400640512,⟨2,0⟩,-2⟩,
   ⟨866227093504,⟨2,0⟩,-2⟩,
   ⟨895193878528,⟨10,0⟩,-4⟩,
   ⟨977023582208,⟨12,2⟩,-2⟩,
   ⟨977023582208,⟨38,0⟩,-2⟩,
   ⟨1009961040896,⟨186,0⟩,4⟩,
   ⟨1046304587776,⟨1308,129⟩,-2⟩,
   ⟨1046465656832,⟨186,12⟩,-4⟩,
   ⟨1138774605824,⟨12,0⟩,4⟩,
   ⟨1147736526848,⟨38,16⟩,2⟩,
   ⟨1147736526848,⟨50,12⟩,2⟩,
   ⟨1248978599936,⟨32,12⟩,-2⟩,
   ⟨1332640903168,⟨16,0⟩,-4⟩,
   ⟨1380808646656,⟨16,12⟩,-4⟩,
   ⟨1525356720128,⟨10,0⟩,4⟩,
   ⟨1630793138176,⟨2,0⟩,2⟩,
   ⟨2091740151808,⟨186,0⟩,-4⟩,
   ⟨2167345217536,⟨186,12⟩,4⟩,
   ⟨2377088303104,⟨38,16⟩,-2⟩,
   ⟨2377088303104,⟨50,12⟩,-2⟩,
   ⟨2873974873568,⟨2,0⟩,2⟩,
   ⟨3159181164544,⟨10,0⟩,-4⟩,
   ⟨5952317361664,⟨2,0⟩,-2⟩,
   ⟨10142392062464,⟨2,0⟩,2⟩]

def part0b4a96 : List Term :=
  [⟨11495899494272,⟨2,0⟩,2⟩,
   ⟨14695789044224,⟨32,0⟩,2⟩,
   ⟨16338563290624,⟨2,0⟩,-2⟩,
   ⟨21006007017472,⟨2,0⟩,-2⟩,
   ⟨23809269446656,⟨2,0⟩,-2⟩,
   ⟨30436591869952,⟨32,0⟩,-2⟩,
   ⟨33838957617152,⟨2,0⟩,2⟩,
   ⟨34338675390464,⟨560,0⟩,2⟩,
   ⟨35579832332288,⟨560,12⟩,-2⟩,
   ⟨40569568249856,⟨2,0⟩,2⟩,
   ⟨51862128484352,⟨32,0⟩,2⟩,
   ⟨65354253162496,⟨2,0⟩,-2⟩,
   ⟨71119165161472,⟨560,0⟩,-2⟩,
   ⟨73689737396224,⟨560,12⟩,2⟩,
   ⟨84024028069888,⟨2,0⟩,-2⟩,
   ⟨107412159594496,⟨32,0⟩,-2⟩,
   ⟨135355830468608,⟨2,0⟩,2⟩]

def part0b4 : List Term :=
  part0b4a0 ++ part0b4a32 ++ part0b4a64 ++ part0b4a96

def pieces0 : Fin 11 → List Term := ![part0b0, part0b1, [], [], part0b4, [], [], [], [], [], []]

def part1b0a0 : List Term :=
  [⟨47366144,⟨16,0⟩,4⟩,
   ⟨313136128,⟨16,0⟩,4⟩,
   ⟨935481344,⟨16,0⟩,4⟩,
   ⟨2513616896,⟨10,0⟩,4⟩,
   ⟨3741925376,⟨16,0⟩,4⟩,
   ⟨4215586816,⟨16,0⟩,4⟩,
   ⟨5098385408,⟨16,0⟩,4⟩,
   ⟨5484494848,⟨20,9⟩,4⟩,
   ⟨5710659584,⟨20,9⟩,4⟩,
   ⟨5873401856,⟨186,0⟩,4⟩,
   ⟨6184438528,⟨16,0⟩,4⟩,
   ⟨13343719424,⟨169,20⟩,4⟩,
   ⟨13343719424,⟨356,9⟩,4⟩,
   ⟨16617444352,⟨10,0⟩,4⟩,
   ⟨20393541632,⟨16,0⟩,4⟩,
   ⟨24737754112,⟨16,0⟩,4⟩,
   ⟨27869115392,⟨16,0⟩,4⟩,
   ⟨38828879872,⟨186,0⟩,4⟩,
   ⟨57719996416,⟨16,0⟩,-4⟩,
   ⟨83257839616,⟨16,0⟩,4⟩,
   ⟨87473426432,⟨16,0⟩,4⟩,
   ⟨138483494912,⟨20,9⟩,4⟩,
   ⟨149010276352,⟨12,0⟩,4⟩,
   ⟨150738796544,⟨230,129⟩,4⟩,
   ⟨177030447104,⟨230,9⟩,-4⟩,
   ⟨190487363584,⟨12,10⟩,4⟩,
   ⟨362540466176,⟨16,12⟩,4⟩,
   ⟨413655302144,⟨3926,9⟩,-4⟩,
   ⟨453756301312,⟨16,0⟩,4⟩,
   ⟨471666556928,⟨129,20⟩,4⟩,
   ⟨550415028992,⟨16,0⟩,4⟩,
   ⟨578284144384,⟨16,0⟩,4⟩]

def part1b0a32 : List Term :=
  [⟨602955186176,⟨230,129⟩,4⟩,
   ⟨787279446016,⟨20,9⟩,-4⟩,
   ⟨939779096576,⟨16,0⟩,-4⟩,
   ⟨985102375424,⟨12,0⟩,4⟩,
   ⟨1139969929216,⟨16,0⟩,-4⟩,
   ⟨1147559870464,⟨356,129⟩,4⟩,
   ⟨1197689925632,⟨16,0⟩,-4⟩,
   ⟨1259306129408,⟨12,10⟩,4⟩,
   ⟨1727600172032,⟨16,0⟩,4⟩,
   ⟨2040255127552,⟨12,0⟩,-4⟩,
   ⟨2396743923712,⟨16,12⟩,4⟩,
   ⟨2608161193984,⟨12,10⟩,-4⟩,
   ⟨2942952957952,⟨12,0⟩,4⟩,
   ⟨4642022002688,⟨10,0⟩,4⟩,
   ⟨4963919691776,⟨16,12⟩,-4⟩,
   ⟨5905108271104,⟨12,0⟩,-4⟩,
   ⟨6910400688128,⟨16,0⟩,4⟩,
   ⟨7160174206976,⟨16,12⟩,4⟩,
   ⟨8893588996096,⟨3926,129⟩,-4⟩,
   ⟨9415443252224,⟨16,0⟩,4⟩,
   ⟨10846704877568,⟨186,0⟩,4⟩,
   ⟨11238754451456,⟨186,12⟩,-4⟩,
   ⟨11421111851584,⟨16,0⟩,4⟩,
   ⟨16039131633664,⟨12,0⟩,4⟩,
   ⟨16381913268224,⟨10,0⟩,4⟩,
   ⟨19455771914624,⟨12,0⟩,4⟩,
   ⟨19500416253952,⟨16,0⟩,-4⟩,
   ⟨23654376031232,⟨16,0⟩,-4⟩,
   ⟨30688265357056,⟨10,0⟩,4⟩,
   ⟨33218801795072,⟨12,0⟩,-4⟩,
   ⟨35574355984384,⟨3926,129⟩,-8⟩,
   ⟨37661773008896,⟨16,0⟩,4⟩]

def part1b0a64 : List Term :=
  [⟨39023041912832,⟨16,12⟩,4⟩,
   ⟨39038490011648,⟨12,0⟩,-4⟩,
   ⟨40295038769152,⟨12,0⟩,-4⟩,
   ⟨45684447406336,⟨16,0⟩,4⟩,
   ⟨47335692493312,⟨16,12⟩,4⟩,
   ⟨63558765375488,⟨10,0⟩,-4⟩,
   ⟨71707233903616,⟨186,0⟩,4⟩,
   ⟨74299061635072,⟨186,12⟩,-4⟩,
   ⟨78001665015808,⟨16,0⟩,-4⟩,
   ⟨80821002305536,⟨16,12⟩,-4⟩,
   ⟨80852997013504,⟨12,0⟩,4⟩,
   ⟨94617504124928,⟨16,0⟩,-4⟩,
   ⟨98037413912576,⟨16,12⟩,-4⟩,
   ⟨108300327129088,⟨10,0⟩,4⟩,
   ⟨148513550778368,⟨186,0⟩,-4⟩,
   ⟨153881510445056,⟨186,12⟩,4⟩,
   ⟨224301862682624,⟨10,0⟩,-4⟩]

def part1b0 : List Term :=
  part1b0a0 ++ part1b0a32 ++ part1b0a64

def part1b1a0 : List Term :=
  [⟨47280128,⟨2,1⟩,2⟩,
   ⟨49229824,⟨2,1⟩,2⟩,
   ⟨115032064,⟨33,2⟩,2⟩,
   ⟨115032064,⟨50,1⟩,2⟩,
   ⟨1193823232,⟨2,1⟩,2⟩,
   ⟨1537994752,⟨6,0⟩,2⟩,
   ⟨1601417216,⟨6,0⟩,2⟩,
   ⟨2140307456,⟨76,12⟩,-2⟩,
   ⟨2513616896,⟨76,0⟩,2⟩,
   ⟨3086024704,⟨6,0⟩,-2⟩,
   ⟨3741925376,⟨16,6⟩,2⟩,
   ⟨3741925376,⟨118,0⟩,2⟩,
   ⟨4207931392,⟨2,1⟩,2⟩,
   ⟨4381454336,⟨2,1⟩,2⟩,
   ⟨4775292928,⟨2,1⟩,2⟩,
   ⟨5484494848,⟨9,2⟩,2⟩,
   ⟨5710659584,⟨9,2⟩,2⟩,
   ⟨5873401856,⟨1308,0⟩,2⟩,
   ⟨6104498176,⟨32,1⟩,2⟩,
   ⟨6786891776,⟨2,1⟩,-2⟩,
   ⟨8382091264,⟨6,0⟩,2⟩,
   ⟨8727744512,⟨6,0⟩,2⟩,
   ⟨10167636224,⟨6,0⟩,2⟩,
   ⟨10237853696,⟨33,2⟩,2⟩,
   ⟨10237853696,⟨50,1⟩,2⟩,
   ⟨10586920192,⟨6,0⟩,2⟩,
   ⟨13319487488,⟨6,4⟩,2⟩,
   ⟨13343719424,⟨50,9⟩,2⟩,
   ⟨13343719424,⟨169,2⟩,2⟩,
   ⟨13868744704,⟨6,4⟩,2⟩,
   ⟨14149507072,⟨76,12⟩,-2⟩,
   ⟨14263975936,⟨560,1⟩,2⟩]

def part1b1a32 : List Term :=
  [⟨16156791808,⟨6,4⟩,2⟩,
   ⟨16617444352,⟨76,0⟩,2⟩,
   ⟨16823051264,⟨6,4⟩,2⟩,
   ⟨20393541632,⟨16,6⟩,2⟩,
   ⟨20393541632,⟨118,0⟩,2⟩,
   ⟨20401614848,⟨6,0⟩,-2⟩,
   ⟨22484148224,⟨76,64⟩,-2⟩,
   ⟨24737754112,⟨16,6⟩,2⟩,
   ⟨24737754112,⟨118,0⟩,2⟩,
   ⟨26405801984,⟨76,4⟩,2⟩,
   ⟨27147567104,⟨2,1⟩,-2⟩,
   ⟨32406175744,⟨84,6⟩,2⟩,
   ⟨32406175744,⟨118,4⟩,2⟩,
   ⟨32419004416,⟨6,4⟩,-2⟩,
   ⟨38828879872,⟨1308,0⟩,2⟩,
   ⟨38834367488,⟨6,0⟩,2⟩,
   ⟨39309307904,⟨84,6⟩,2⟩,
   ⟨39309307904,⟨118,4⟩,2⟩,
   ⟨61700685824,⟨1308,4⟩,2⟩,
   ⟨77922123776,⟨6,0⟩,-2⟩,
   ⟨87314576384,⟨2,1⟩,2⟩,
   ⟨90915177472,⟨2,1⟩,2⟩,
   ⟨106250267648,⟨2,1⟩,2⟩,
   ⟨113803268096,⟨9,2⟩,2⟩,
   ⟨118496186368,⟨9,2⟩,2⟩,
   ⟨126278139904,⟨1308,12⟩,2⟩,
   ⟨132267548672,⟨12,6⟩,2⟩,
   ⟨138483494912,⟨9,2⟩,2⟩,
   ⟨211647804416,⟨6,0⟩,2⟩,
   ⟨212435464192,⟨33,2⟩,2⟩,
   ⟨212435464192,⟨50,1⟩,2⟩,
   ⟨220773597184,⟨6,0⟩,-2⟩]

def part1b1a64 : List Term :=
  [⟨256732814656,⟨6,0⟩,2⟩,
   ⟨265398124544,⟨12,6⟩,-2⟩,
   ⟨276882178048,⟨50,9⟩,2⟩,
   ⟨276882178048,⟨169,2⟩,2⟩,
   ⟨320843923456,⟨2,1⟩,2⟩,
   ⟨321805582336,⟨118,12⟩,2⟩,
   ⟨336317059072,⟨6,4⟩,2⟩,
   ⟨361882099712,⟨25,2⟩,2⟩,
   ⟨361882099712,⟨38,1⟩,2⟩,
   ⟨407958993152,⟨6,4⟩,2⟩,
   ⟨418178596864,⟨9,2⟩,2⟩,
   ⟨462612168704,⟨32,25⟩,2⟩,
   ⟨471666556928,⟨38,9⟩,2⟩,
   ⟨471666556928,⟨129,2⟩,2⟩,
   ⟨505112559616,⟨1308,12⟩,2⟩,
   ⟨515140774912,⟨6,0⟩,-2⟩,
   ⟨602955186176,⟨129,32⟩,2⟩,
   ⟨604033368064,⟨2,1⟩,-2⟩,
   ⟨720859848704,⟨12,6⟩,2⟩,
   ⟨787279446016,⟨9,2⟩,-2⟩,
   ⟨818579861504,⟨6,4⟩,-2⟩,
   ⟨834820917248,⟨1308,12⟩,2⟩,
   ⟨874416715264,⟨12,6⟩,2⟩,
   ⟨880455417856,⟨38,33⟩,2⟩,
   ⟨880455417856,⟨50,25⟩,2⟩,
   ⟨1145475923968,⟨64,6⟩,2⟩,
   ⟨1147559870464,⟨129,50⟩,2⟩,
   ⟨1147559870464,⟨169,38⟩,2⟩,
   ⟨1203218956288,⟨6,0⟩,-2⟩,
   ⟨1326564745216,⟨1308,64⟩,2⟩,
   ⟨1389484095488,⟨64,6⟩,2⟩,
   ⟨1459527492608,⟨6,0⟩,-2⟩]

def part1b1a96 : List Term :=
  [⟨1753844580352,⟨118,12⟩,2⟩,
   ⟨1754538876928,⟨12,6⟩,-2⟩,
   ⟨1911964368896,⟨6,4⟩,-2⟩,
   ⟨2127446853632,⟨118,12⟩,2⟩,
   ⟨2204693053696,⟨2,1⟩,2⟩,
   ⟨2319249166336,⟨6,4⟩,-2⟩,
   ⟨2786931113984,⟨118,64⟩,2⟩,
   ⟨2788034379776,⟨64,6⟩,-2⟩,
   ⟨2873532519424,⟨9,2⟩,2⟩,
   ⟨3339283668992,⟨1308,12⟩,2⟩,
   ⟨3380600479744,⟨118,64⟩,2⟩,
   ⟨5306258980864,⟨1308,64⟩,2⟩,
   ⟨7780465143808,⟨2,1⟩,2⟩,
   ⟨8818772214784,⟨2,1⟩,2⟩,
   ⟨10140830973952,⟨9,2⟩,2⟩,
   ⟨11273482006528,⟨32,1⟩,2⟩,
   ⟨11494130077696,⟨9,2⟩,2⟩,
   ⟨12533692387328,⟨2,1⟩,-2⟩,
   ⟨14693527109632,⟨32,9⟩,2⟩,
   ⟨16336048504832,⟨9,2⟩,-2⟩,
   ⟨26341997559808,⟨560,1⟩,2⟩,
   ⟨27294117953536,⟨560,25⟩,-2⟩,
   ⟨31121860575232,⟨2,1⟩,2⟩,
   ⟨34333390077952,⟨560,9⟩,2⟩,
   ⟨35574355984384,⟨560,129⟩,-2⟩,
   ⟨39784646508544,⟨32,1⟩,2⟩,
   ⟨40563323895808,⟨9,2⟩,2⟩,
   ⟨50134769549312,⟨2,1⟩,-2⟩,
   ⟨51854146011136,⟨32,9⟩,2⟩,
   ⟨65344194019328,⟨9,2⟩,-2⟩]

def part1b1 : List Term :=
  part1b1a0 ++ part1b1a32 ++ part1b1a64 ++ part1b1a96

def part1b4a0 : List Term :=
  [⟨1390592,⟨1,0⟩,2⟩,
   ⟨1447936,⟨1,0⟩,2⟩,
   ⟨3383296,⟨16,1⟩,2⟩,
   ⟨3383296,⟨33,0⟩,2⟩,
   ⟨27464192,⟨1,0⟩,2⟩,
   ⟨28596736,⟨1,0⟩,2⟩,
   ⟨35112448,⟨1,0⟩,2⟩,
   ⟨55107584,⟨1,0⟩,-2⟩,
   ⟨66820096,⟨16,1⟩,2⟩,
   ⟨66820096,⟨33,0⟩,2⟩,
   ⟨109856768,⟨1,0⟩,2⟩,
   ⟨114386944,⟨1,0⟩,2⟩,
   ⟨123762688,⟨1,0⟩,2⟩,
   ⟨128866304,⟨1,0⟩,2⟩,
   ⟨140449792,⟨1,0⟩,2⟩,
   ⟨161308672,⟨9,0⟩,2⟩,
   ⟨167960576,⟨9,0⟩,2⟩,
   ⟨179544064,⟨10,1⟩,2⟩,
   ⟨179544064,⟨21,0⟩,2⟩,
   ⟨199614464,⟨1,0⟩,-2⟩,
   ⟨220430336,⟨1,0⟩,-2⟩,
   ⟨246532096,⟨20,0⟩,2⟩,
   ⟨256698368,⟨20,0⟩,2⟩,
   ⟨267280384,⟨16,1⟩,2⟩,
   ⟨267280384,⟨33,0⟩,2⟩,
   ⟨301113344,⟨16,1⟩,2⟩,
   ⟨301113344,⟨33,0⟩,2⟩,
   ⟨391749632,⟨20,4⟩,2⟩,
   ⟨392462336,⟨16,9⟩,2⟩,
   ⟨392462336,⟨169,0⟩,2⟩,
   ⟨407904256,⟨20,4⟩,2⟩,
   ⟨419528704,⟨186,1⟩,2⟩]

def part1b4a32 : List Term :=
  [⟨419528704,⟨373,0⟩,2⟩,
   ⟨599810048,⟨20,16⟩,2⟩,
   ⟨599810048,⟨356,0⟩,2⟩,
   ⟨693470848,⟨1,0⟩,2⟩,
   ⟨798457856,⟨1,0⟩,-2⟩,
   ⟨953122816,⟨84,20⟩,2⟩,
   ⟨953122816,⟨356,4⟩,2⟩,
   ⟨1391466496,⟨1,0⟩,-2⟩,
   ⟨2444313088,⟨1,0⟩,2⟩,
   ⟨2545109504,⟨1,0⟩,2⟩,
   ⟨2568075776,⟨1,0⟩,2⟩,
   ⟨2673975808,⟨1,0⟩,2⟩,
   ⟨2773883392,⟨1,0⟩,4⟩,
   ⟨3125007872,⟨1,0⟩,2⟩,
   ⟨3185846272,⟨9,0⟩,2⟩,
   ⟨3317221376,⟨9,0⟩,2⟩,
   ⟨3347154944,⟨9,0⟩,2⟩,
   ⟨3485181952,⟨9,0⟩,2⟩,
   ⟨3942385664,⟨1,0⟩,-2⟩,
   ⟨4073043968,⟨9,0⟩,2⟩,
   ⟨4904574976,⟨1,0⟩,-2⟩,
   ⟨5565865984,⟨1,0⟩,-4⟩,
   ⟨5946988544,⟨16,1⟩,2⟩,
   ⟨5946988544,⟨33,0⟩,2⟩,
   ⟨6224935424,⟨20,0⟩,2⟩,
   ⟨6248101888,⟨16,1⟩,2⟩,
   ⟨6248101888,⟨33,0⟩,2⟩,
   ⟨6392479744,⟨9,0⟩,-2⟩,
   ⟨6775820288,⟨230,12⟩,2⟩,
   ⟨7751131136,⟨16,9⟩,2⟩,
   ⟨7751131136,⟨169,0⟩,2⟩,
   ⟨7957649408,⟨230,0⟩,-2⟩]

def part1b4a64 : List Term :=
  [⟨8143593472,⟨16,9⟩,2⟩,
   ⟨8143593472,⟨169,0⟩,2⟩,
   ⟨9436585984,⟨1,0⟩,2⟩,
   ⟨9891678208,⟨20,4⟩,2⟩,
   ⟨10643591168,⟨12,1⟩,2⟩,
   ⟨10643591168,⟨25,0⟩,2⟩,
   ⟨10767056896,⟨230,64⟩,2⟩,
   ⟨12299370496,⟨9,0⟩,2⟩,
   ⟨12645031936,⟨230,4⟩,-2⟩,
   ⟨13606240256,⟨21,12⟩,2⟩,
   ⟨13606240256,⟨25,10⟩,2⟩,
   ⟨13872545792,⟨12,9⟩,2⟩,
   ⟨13872545792,⟨129,0⟩,2⟩,
   ⟨15769542656,⟨1,0⟩,-4⟩,
   ⟨17733976064,⟨109,12⟩,2⟩,
   ⟨17733976064,⟨129,10⟩,2⟩,
   ⟨17765687296,⟨1,0⟩,-2⟩,
   ⟨18594111488,⟨3926,0⟩,-2⟩,
   ⟨21201760256,⟨20,12⟩,2⟩,
   ⟨23155277824,⟨9,0⟩,-2⟩,
   ⟨25895747584,⟨25,16⟩,2⟩,
   ⟨25895747584,⟨33,12⟩,2⟩,
   ⟨27103281152,⟨230,12⟩,2⟩,
   ⟨29546807296,⟨3926,4⟩,-2⟩,
   ⟨33690468352,⟨64,20⟩,2⟩,
   ⟨33751760896,⟨129,16⟩,2⟩,
   ⟨33751760896,⟨169,12⟩,2⟩,
   ⟨35388792832,⟨20,0⟩,-2⟩,
   ⟨43068227584,⟨230,64⟩,2⟩,
   ⟨50719496576,⟨1,0⟩,2⟩,
   ⟨51583664128,⟨356,12⟩,2⟩,
   ⟨52811022208,⟨1,0⟩,2⟩]

def part1b4a96 : List Term :=
  [⟨56234246144,⟨20,4⟩,-2⟩,
   ⟨61718905472,⟨1,0⟩,2⟩,
   ⟨64843913344,⟨1,0⟩,2⟩,
   ⟨66106310144,⟨9,0⟩,2⟩,
   ⟨68832343552,⟨9,0⟩,2⟩,
   ⟨80442618368,⟨9,0⟩,2⟩,
   ⟨81968562176,⟨356,64⟩,2⟩,
   ⟨84515662336,⟨9,0⟩,2⟩,
   ⟨101769930752,⟨1,0⟩,-2⟩,
   ⟨123400012288,⟨16,1⟩,2⟩,
   ⟨123400012288,⟨33,0⟩,2⟩,
   ⟨123840518144,⟨1,0⟩,-2⟩,
   ⟨132643954688,⟨9,0⟩,-2⟩,
   ⟨160835971072,⟨16,9⟩,2⟩,
   ⟨160835971072,⟨169,0⟩,2⟩,
   ⟨161410113536,⟨9,0⟩,-2⟩,
   ⟨186372573184,⟨1,0⟩,2⟩,
   ⟨202877986304,⟨1,0⟩,2⟩,
   ⟨210210925568,⟨12,1⟩,2⟩,
   ⟨210210925568,⟨25,0⟩,2⟩,
   ⟨211244088832,⟨1,0⟩,2⟩,
   ⟨228837210112,⟨1,0⟩,2⟩,
   ⟨242912567296,⟨9,0⟩,2⟩,
   ⟨259375653376,⟨1,0⟩,2⟩,
   ⟨264425240576,⟨9,0⟩,2⟩,
   ⟨273982779392,⟨12,9⟩,2⟩,
   ⟨273982779392,⟨129,0⟩,2⟩,
   ⟨275329374208,⟨9,0⟩,2⟩,
   ⟨298259734528,⟨9,0⟩,2⟩,
   ⟨331573000192,⟨10,1⟩,2⟩,
   ⟨331573000192,⟨21,0⟩,2⟩,
   ⟨338062649344,⟨9,0⟩,2⟩]

def part1b4a128 : List Term :=
  [⟨350872324096,⟨1,0⟩,-2⟩,
   ⟨368638011392,⟨1,0⟩,-2⟩,
   ⟨399773396992,⟨3926,12⟩,-2⟩,
   ⟨407079723008,⟨1,0⟩,-2⟩,
   ⟨421793447936,⟨12,1⟩,-2⟩,
   ⟨421793447936,⟨25,0⟩,-2⟩,
   ⟨432162562048,⟨10,9⟩,2⟩,
   ⟨432162562048,⟨109,0⟩,2⟩,
   ⟨457316737024,⟨9,0⟩,-2⟩,
   ⟨480472014848,⟨9,0⟩,-2⟩,
   ⟨493600049152,⟨16,1⟩,2⟩,
   ⟨493600049152,⟨33,0⟩,2⟩,
   ⟨511441014784,⟨25,16⟩,2⟩,
   ⟨511441014784,⟨33,12⟩,2⟩,
   ⟨530575818752,⟨9,0⟩,-2⟩,
   ⟨549753257984,⟨12,9⟩,-2⟩,
   ⟨549753257984,⟨129,0⟩,-2⟩,
   ⟨635256356864,⟨3926,64⟩,-2⟩,
   ⟨643343884288,⟨16,9⟩,2⟩,
   ⟨643343884288,⟨169,0⟩,2⟩,
   ⟨666597277696,⟨129,16⟩,2⟩,
   ⟨666597277696,⟨169,12⟩,2⟩,
   ⟨745490292736,⟨1,0⟩,2⟩,
   ⟨774764634112,⟨186,1⟩,2⟩,
   ⟨774764634112,⟨373,0⟩,2⟩,
   ⟨802768175104,⟨186,25⟩,-2⟩,
   ⟨802768175104,⟨373,12⟩,-2⟩,
   ⟨915348840448,⟨1,0⟩,2⟩,
   ⟨971650269184,⟨9,0⟩,2⟩,
   ⟨1009805590528,⟨186,9⟩,2⟩,
   ⟨1009805590528,⟨1869,0⟩,2⟩,
   ⟨1046304587776,⟨186,129⟩,-2⟩]

def part1b4a160 : List Term :=
  [⟨1046304587776,⟨1869,12⟩,-2⟩,
   ⟨1170136662016,⟨10,1⟩,2⟩,
   ⟨1170136662016,⟨21,0⟩,2⟩,
   ⟨1193038938112,⟨9,0⟩,2⟩,
   ⟨1280667288544,⟨1,0⟩,2⟩,
   ⟨1474552045568,⟨1,0⟩,-2⟩,
   ⟨1525121941504,⟨10,9⟩,2⟩,
   ⟨1525121941504,⟨109,0⟩,2⟩,
   ⟨1599093587968,⟨3926,12⟩,-4⟩,
   ⟨1669184331136,⟨9,0⟩,2⟩,
   ⟨1921888059392,⟨9,0⟩,-2⟩,
   ⟨2541025427456,⟨3926,64⟩,-4⟩,
   ⟨2569690751488,⟨1,0⟩,-2⟩,
   ⟨3349259855872,⟨9,0⟩,-2⟩,
   ⟨4519534899712,⟨1,0⟩,2⟩,
   ⟨5122669154176,⟨1,0⟩,4⟩,
   ⟨5890629756928,⟨9,0⟩,2⟩,
   ⟨6676737324544,⟨9,0⟩,4⟩,
   ⟨7280600724992,⟨1,0⟩,-2⟩,
   ⟨9068559130624,⟨1,0⟩,-2⟩,
   ⟨9489322293248,⟨9,0⟩,-2⟩,
   ⟨10278763005952,⟨1,0⟩,-4⟩,
   ⟨11819695046656,⟨9,0⟩,-2⟩,
   ⟨13397039423488,⟨9,0⟩,-4⟩,
   ⟨18078139598848,⟨1,0⟩,4⟩,
   ⟨23562519027712,⟨9,0⟩,4⟩,
   ⟨29122402899968,⟨1,0⟩,-4⟩,
   ⟨36274236522496,⟨1,0⟩,-4⟩,
   ⟨37957289172992,⟨9,0⟩,-4⟩,
   ⟨47278780186624,⟨9,0⟩,-4⟩]

def part1b4 : List Term :=
  part1b4a0 ++ part1b4a32 ++ part1b4a64 ++ part1b4a96 ++ part1b4a128 ++ part1b4a160

def pieces1 : Fin 11 → List Term := ![part1b0, part1b1, [], [], part1b4, [], [], [], [], [], []]

def part6b0a0 : List Term :=
  [⟨1390592,⟨1,0⟩,2⟩,
   ⟨1447936,⟨1,0⟩,2⟩,
   ⟨3383296,⟨16,1⟩,2⟩,
   ⟨3383296,⟨33,0⟩,2⟩,
   ⟨27464192,⟨1,0⟩,2⟩,
   ⟨28596736,⟨1,0⟩,2⟩,
   ⟨35112448,⟨1,0⟩,2⟩,
   ⟨47280128,⟨2,1⟩,2⟩,
   ⟨49229824,⟨2,1⟩,2⟩,
   ⟨55107584,⟨1,0⟩,-2⟩,
   ⟨66820096,⟨16,1⟩,2⟩,
   ⟨66820096,⟨33,0⟩,2⟩,
   ⟨109856768,⟨1,0⟩,2⟩,
   ⟨114386944,⟨1,0⟩,2⟩,
   ⟨115032064,⟨33,2⟩,2⟩,
   ⟨115032064,⟨50,1⟩,2⟩,
   ⟨123762688,⟨1,0⟩,2⟩,
   ⟨128866304,⟨1,0⟩,2⟩,
   ⟨140449792,⟨1,0⟩,2⟩,
   ⟨179544064,⟨10,1⟩,2⟩,
   ⟨179544064,⟨21,0⟩,2⟩,
   ⟨199614464,⟨1,0⟩,-2⟩,
   ⟨220430336,⟨1,0⟩,-2⟩,
   ⟨267280384,⟨16,1⟩,2⟩,
   ⟨267280384,⟨33,0⟩,2⟩,
   ⟨301113344,⟨16,1⟩,2⟩,
   ⟨301113344,⟨33,0⟩,2⟩,
   ⟨391749632,⟨20,4⟩,2⟩,
   ⟨407904256,⟨20,4⟩,2⟩,
   ⟨419528704,⟨186,1⟩,2⟩,
   ⟨419528704,⟨373,0⟩,2⟩,
   ⟨693470848,⟨1,0⟩,2⟩]

def part6b0a32 : List Term :=
  [⟨798457856,⟨1,0⟩,-2⟩,
   ⟨953122816,⟨84,20⟩,2⟩,
   ⟨953122816,⟨356,4⟩,2⟩,
   ⟨1193823232,⟨2,1⟩,2⟩,
   ⟨1391466496,⟨1,0⟩,-2⟩,
   ⟨2444313088,⟨1,0⟩,2⟩,
   ⟨2545109504,⟨1,0⟩,2⟩,
   ⟨2568075776,⟨1,0⟩,2⟩,
   ⟨2673975808,⟨1,0⟩,2⟩,
   ⟨2773883392,⟨1,0⟩,4⟩,
   ⟨3125007872,⟨1,0⟩,2⟩,
   ⟨3942385664,⟨1,0⟩,-2⟩,
   ⟨4207931392,⟨2,1⟩,2⟩,
   ⟨4381454336,⟨2,1⟩,2⟩,
   ⟨4775292928,⟨2,1⟩,2⟩,
   ⟨4904574976,⟨1,0⟩,-2⟩,
   ⟨5565865984,⟨1,0⟩,-4⟩,
   ⟨5946988544,⟨16,1⟩,2⟩,
   ⟨5946988544,⟨33,0⟩,2⟩,
   ⟨6104498176,⟨32,1⟩,2⟩,
   ⟨6248101888,⟨16,1⟩,2⟩,
   ⟨6248101888,⟨33,0⟩,2⟩,
   ⟨6786891776,⟨2,1⟩,-2⟩,
   ⟨9436585984,⟨1,0⟩,2⟩,
   ⟨9891678208,⟨20,4⟩,2⟩,
   ⟨10237853696,⟨33,2⟩,2⟩,
   ⟨10237853696,⟨50,1⟩,2⟩,
   ⟨10643591168,⟨12,1⟩,2⟩,
   ⟨10643591168,⟨25,0⟩,2⟩,
   ⟨10767056896,⟨230,64⟩,2⟩,
   ⟨12645031936,⟨230,4⟩,-2⟩,
   ⟨13319487488,⟨6,4⟩,2⟩]

def part6b0a64 : List Term :=
  [⟨13606240256,⟨21,12⟩,2⟩,
   ⟨13606240256,⟨25,10⟩,2⟩,
   ⟨13868744704,⟨6,4⟩,2⟩,
   ⟨14263975936,⟨560,1⟩,2⟩,
   ⟨15769542656,⟨1,0⟩,-4⟩,
   ⟨16156791808,⟨6,4⟩,2⟩,
   ⟨16823051264,⟨6,4⟩,2⟩,
   ⟨17765687296,⟨1,0⟩,-2⟩,
   ⟨22484148224,⟨76,64⟩,-2⟩,
   ⟨25895747584,⟨25,16⟩,2⟩,
   ⟨25895747584,⟨33,12⟩,2⟩,
   ⟨26405801984,⟨76,4⟩,2⟩,
   ⟨27147567104,⟨2,1⟩,-2⟩,
   ⟨29546807296,⟨3926,4⟩,-2⟩,
   ⟨32406175744,⟨84,6⟩,2⟩,
   ⟨32406175744,⟨118,4⟩,2⟩,
   ⟨32419004416,⟨6,4⟩,-2⟩,
   ⟨33690468352,⟨64,20⟩,2⟩,
   ⟨39309307904,⟨84,6⟩,2⟩,
   ⟨39309307904,⟨118,4⟩,2⟩,
   ⟨43068227584,⟨230,64⟩,2⟩,
   ⟨50719496576,⟨1,0⟩,2⟩,
   ⟨52811022208,⟨1,0⟩,2⟩,
   ⟨56234246144,⟨20,4⟩,-2⟩,
   ⟨61700685824,⟨1308,4⟩,2⟩,
   ⟨61718905472,⟨1,0⟩,2⟩,
   ⟨64843913344,⟨1,0⟩,2⟩,
   ⟨81968562176,⟨356,64⟩,2⟩,
   ⟨87314576384,⟨2,1⟩,2⟩,
   ⟨90915177472,⟨2,1⟩,2⟩,
   ⟨101769930752,⟨1,0⟩,-2⟩,
   ⟨106250267648,⟨2,1⟩,2⟩]

def part6b0a96 : List Term :=
  [⟨123400012288,⟨16,1⟩,2⟩,
   ⟨123400012288,⟨33,0⟩,2⟩,
   ⟨123840518144,⟨1,0⟩,-2⟩,
   ⟨186372573184,⟨1,0⟩,2⟩,
   ⟨202877986304,⟨1,0⟩,2⟩,
   ⟨210210925568,⟨12,1⟩,2⟩,
   ⟨210210925568,⟨25,0⟩,2⟩,
   ⟨211244088832,⟨1,0⟩,2⟩,
   ⟨212435464192,⟨33,2⟩,2⟩,
   ⟨212435464192,⟨50,1⟩,2⟩,
   ⟨228837210112,⟨1,0⟩,2⟩,
   ⟨259375653376,⟨1,0⟩,2⟩,
   ⟨320843923456,⟨2,1⟩,2⟩,
   ⟨331573000192,⟨10,1⟩,2⟩,
   ⟨331573000192,⟨21,0⟩,2⟩,
   ⟨336317059072,⟨6,4⟩,2⟩,
   ⟨350872324096,⟨1,0⟩,-2⟩,
   ⟨361882099712,⟨25,2⟩,2⟩,
   ⟨361882099712,⟨38,1⟩,2⟩,
   ⟨368638011392,⟨1,0⟩,-2⟩,
   ⟨407079723008,⟨1,0⟩,-2⟩,
   ⟨407958993152,⟨6,4⟩,2⟩,
   ⟨421793447936,⟨12,1⟩,-2⟩,
   ⟨421793447936,⟨25,0⟩,-2⟩,
   ⟨462612168704,⟨32,25⟩,2⟩,
   ⟨493600049152,⟨16,1⟩,2⟩,
   ⟨493600049152,⟨33,0⟩,2⟩,
   ⟨511441014784,⟨25,16⟩,2⟩,
   ⟨511441014784,⟨33,12⟩,2⟩,
   ⟨604033368064,⟨2,1⟩,-2⟩,
   ⟨635256356864,⟨3926,64⟩,-2⟩,
   ⟨745490292736,⟨1,0⟩,2⟩]

def part6b0a128 : List Term :=
  [⟨774764634112,⟨186,1⟩,2⟩,
   ⟨774764634112,⟨373,0⟩,2⟩,
   ⟨802768175104,⟨186,25⟩,-2⟩,
   ⟨802768175104,⟨373,12⟩,-2⟩,
   ⟨818579861504,⟨6,4⟩,-2⟩,
   ⟨880455417856,⟨38,33⟩,2⟩,
   ⟨880455417856,⟨50,25⟩,2⟩,
   ⟨915348840448,⟨1,0⟩,2⟩,
   ⟨1145475923968,⟨64,6⟩,2⟩,
   ⟨1170136662016,⟨10,1⟩,2⟩,
   ⟨1170136662016,⟨21,0⟩,2⟩,
   ⟨1280667288544,⟨1,0⟩,2⟩,
   ⟨1326564745216,⟨1308,64⟩,2⟩,
   ⟨1389484095488,⟨64,6⟩,2⟩,
   ⟨1474552045568,⟨1,0⟩,-2⟩,
   ⟨1911964368896,⟨6,4⟩,-2⟩,
   ⟨2204693053696,⟨2,1⟩,2⟩,
   ⟨2319249166336,⟨6,4⟩,-2⟩,
   ⟨2541025427456,⟨3926,64⟩,-4⟩,
   ⟨2569690751488,⟨1,0⟩,-2⟩,
   ⟨2786931113984,⟨118,64⟩,2⟩,
   ⟨2788034379776,⟨64,6⟩,-2⟩,
   ⟨3380600479744,⟨118,64⟩,2⟩,
   ⟨4519534899712,⟨1,0⟩,2⟩,
   ⟨5122669154176,⟨1,0⟩,4⟩,
   ⟨5306258980864,⟨1308,64⟩,2⟩,
   ⟨7280600724992,⟨1,0⟩,-2⟩,
   ⟨7780465143808,⟨2,1⟩,2⟩,
   ⟨8818772214784,⟨2,1⟩,2⟩,
   ⟨9068559130624,⟨1,0⟩,-2⟩,
   ⟨10278763005952,⟨1,0⟩,-4⟩,
   ⟨11273482006528,⟨32,1⟩,2⟩]

def part6b0a160 : List Term :=
  [⟨12533692387328,⟨2,1⟩,-2⟩,
   ⟨18078139598848,⟨1,0⟩,4⟩,
   ⟨26341997559808,⟨560,1⟩,2⟩,
   ⟨27294117953536,⟨560,25⟩,-2⟩,
   ⟨29122402899968,⟨1,0⟩,-4⟩,
   ⟨31121860575232,⟨2,1⟩,2⟩,
   ⟨36274236522496,⟨1,0⟩,-4⟩,
   ⟨39784646508544,⟨32,1⟩,2⟩,
   ⟨50134769549312,⟨2,1⟩,-2⟩]

def part6b0 : List Term :=
  part6b0a0 ++ part6b0a32 ++ part6b0a64 ++ part6b0a96 ++ part6b0a128 ++ part6b0a160

def part6b1a0 : List Term :=
  [⟨4289536,⟨16,0⟩,4⟩,
   ⟨47280128,⟨20,1⟩,-2⟩,
   ⟨49229824,⟨20,1⟩,-2⟩,
   ⟨69840896,⟨16,0⟩,4⟩,
   ⟨84718336,⟨16,0⟩,4⟩,
   ⟨115032064,⟨33,20⟩,-2⟩,
   ⟨115032064,⟨356,1⟩,-2⟩,
   ⟨204516352,⟨4,0⟩,2⟩,
   ⟨212950016,⟨4,0⟩,2⟩,
   ⟨227636224,⟨10,0⟩,4⟩,
   ⟨279363584,⟨16,0⟩,4⟩,
   ⟨338873344,⟨16,0⟩,4⟩,
   ⟨381768704,⟨16,0⟩,4⟩,
   ⟨497586176,⟨16,4⟩,2⟩,
   ⟨497586176,⟨84,0⟩,2⟩,
   ⟨531902464,⟨186,0⟩,4⟩,
   ⟨1193823232,⟨20,1⟩,-2⟩,
   ⟨1299472384,⟨230,25⟩,-2⟩,
   ⟨1526124544,⟨230,1⟩,2⟩,
   ⟨3329871872,⟨4,0⟩,2⟩,
   ⟨3467186176,⟨4,0⟩,2⟩,
   ⟨3565993984,⟨3926,1⟩,2⟩,
   ⟨4039197952,⟨4,0⟩,2⟩,
   ⟨4066091008,⟨25,20⟩,-2⟩,
   ⟨4205762816,⟨4,0⟩,2⟩,
   ⟨4243714304,⟨4,0⟩,2⟩,
   ⟨4418712832,⟨4,0⟩,2⟩,
   ⟨5164037888,⟨4,0⟩,2⟩,
   ⟨5197889536,⟨230,25⟩,-2⟩,
   ⟨6215839744,⟨16,0⟩,4⟩,
   ⟨6786891776,⟨20,1⟩,2⟩,
   ⟨7539931904,⟨16,0⟩,4⟩]

def part6b1a32 : List Term :=
  [⟨7921700608,⟨16,0⟩,4⟩,
   ⟨8101543936,⟨16,4⟩,2⟩,
   ⟨8101543936,⟨84,0⟩,2⟩,
   ⟨8104751104,⟨4,0⟩,-2⟩,
   ⟨9827326976,⟨16,4⟩,2⟩,
   ⟨9827326976,⟨84,0⟩,2⟩,
   ⟨9892757504,⟨356,25⟩,-2⟩,
   ⟨10324913152,⟨16,4⟩,2⟩,
   ⟨10324913152,⟨84,0⟩,2⟩,
   ⟨13494553088,⟨12,0⟩,4⟩,
   ⟨15593844736,⟨4,0⟩,2⟩,
   ⟨17250768896,⟨12,10⟩,4⟩,
   ⟨17588406272,⟨12,4⟩,2⟩,
   ⟨17588406272,⟨64,0⟩,2⟩,
   ⟨22484148224,⟨54,12⟩,2⟩,
   ⟨22484148224,⟨64,10⟩,2⟩,
   ⟨29357584384,⟨4,0⟩,-2⟩,
   ⟨32832108544,⟨16,12⟩,4⟩,
   ⟨42792411136,⟨64,16⟩,2⟩,
   ⟨42792411136,⟨84,12⟩,2⟩,
   ⟨69094841344,⟨4,0⟩,2⟩,
   ⟨71944113152,⟨4,0⟩,2⟩,
   ⟨76668870656,⟨3926,25⟩,2⟩,
   ⟨83813357504,⟨4,0⟩,2⟩,
   ⟨84079264768,⟨4,0⟩,2⟩,
   ⟨87269578432,⟨4,0⟩,2⟩,
   ⟨101989748288,⟨4,0⟩,2⟩,
   ⟨107153786176,⟨4,0⟩,2⟩,
   ⟨128978674688,⟨16,0⟩,4⟩,
   ⟨156453587008,⟨16,0⟩,4⟩,
   ⟨168107036672,⟨16,4⟩,2⟩,
   ⟨168107036672,⟨84,0⟩,2⟩]

def part6b1a64 : List Term :=
  [⟨168173585408,⟨4,0⟩,-2⟩,
   ⟨203917034752,⟨16,4⟩,2⟩,
   ⟨203917034752,⟨84,0⟩,2⟩,
   ⟨204644965376,⟨4,0⟩,-2⟩,
   ⟨219714131968,⟨12,0⟩,4⟩,
   ⟨253894148096,⟨4,0⟩,2⟩,
   ⟨266517423488,⟨12,0⟩,4⟩,
   ⟨276379365376,⟨4,0⟩,2⟩,
   ⟨286368980992,⟨12,4⟩,2⟩,
   ⟨286368980992,⟨64,0⟩,2⟩,
   ⟨287776452608,⟨4,0⟩,2⟩,
   ⟨306675482624,⟨3926,25⟩,4⟩,
   ⟨307978433536,⟨4,0⟩,2⟩,
   ⟨335253430016,⟨4,0⟩,2⟩,
   ⟨347371023872,⟨12,4⟩,2⟩,
   ⟨347371023872,⟨64,0⟩,2⟩,
   ⟨349078313728,⟨4,0⟩,2⟩,
   ⟨378150734848,⟨4,0⟩,2⟩,
   ⟨420387196672,⟨10,0⟩,4⟩,
   ⟨428615144704,⟨4,0⟩,2⟩,
   ⟨477991092224,⟨4,0⟩,-2⟩,
   ⟨515914698752,⟨16,0⟩,4⟩,
   ⟨534562217984,⟨16,12⟩,4⟩,
   ⟨534773835776,⟨12,0⟩,-4⟩,
   ⟨547920391168,⟨10,4⟩,2⟩,
   ⟨547920391168,⟨54,0⟩,2⟩,
   ⟨579812291584,⟨4,0⟩,-2⟩,
   ⟨609169875968,⟨4,0⟩,-2⟩,
   ⟨625814348032,⟨16,0⟩,4⟩,
   ⟨648434143744,⟨16,12⟩,4⟩,
   ⟨672428146688,⟨16,4⟩,2⟩,
   ⟨672428146688,⟨84,0⟩,2⟩]

def part6b1a96 : List Term :=
  [⟨672694341632,⟨4,0⟩,-2⟩,
   ⟨696732778496,⟨64,16⟩,2⟩,
   ⟨696732778496,⟨84,12⟩,2⟩,
   ⟨697008594944,⟨12,4⟩,-2⟩,
   ⟨697008594944,⟨64,0⟩,-2⟩,
   ⟨815668139008,⟨16,4⟩,2⟩,
   ⟨815668139008,⟨84,0⟩,2⟩,
   ⟨845150119936,⟨64,16⟩,2⟩,
   ⟨845150119936,⟨84,12⟩,2⟩,
   ⟨982290875392,⟨186,0⟩,4⟩,
   ⟨1015576592384,⟨4,0⟩,2⟩,
   ⟨1017795364864,⟨186,12⟩,-4⟩,
   ⟨1231913734144,⟨4,0⟩,2⟩,
   ⟨1280289230848,⟨186,4⟩,2⟩,
   ⟨1280289230848,⟨934,0⟩,2⟩,
   ⟨1326564745216,⟨186,64⟩,-2⟩,
   ⟨1326564745216,⟨934,12⟩,-2⟩,
   ⟨1483566125056,⟨10,0⟩,4⟩,
   ⟨1512602939392,⟨4,0⟩,2⟩,
   ⟨1744644743936,⟨4,0⟩,2⟩,
   ⟨1933636747264,⟨10,4⟩,2⟩,
   ⟨1933636747264,⟨54,0⟩,2⟩,
   ⟨2116287276976,⟨4,0⟩,2⟩,
   ⟨2436679503872,⟨4,0⟩,-2⟩,
   ⟨4246383031552,⟨4,0⟩,-2⟩,
   ⟨6156933091328,⟨4,0⟩,2⟩,
   ⟨6978578975744,⟨4,0⟩,4⟩,
   ⟨7468477013248,⟨4,0⟩,2⟩,
   ⟨8465149107904,⟨4,0⟩,4⟩,
   ⟨9918315163648,⟨4,0⟩,-2⟩,
   ⟨12031105050368,⟨4,0⟩,-2⟩,
   ⟨14985684791296,⟨4,0⟩,-2⟩]

def part6b1a128 : List Term :=
  [⟨16985532126208,⟨4,0⟩,-4⟩,
   ⟨24627732365312,⟨4,0⟩,4⟩,
   ⟨29873908052992,⟨4,0⟩,4⟩,
   ⟨39673260654592,⟨4,0⟩,-4⟩,
   ⟨48124420201472,⟨4,0⟩,-4⟩,
   ⟨59942739165184,⟨4,0⟩,-4⟩]

def part6b1 : List Term :=
  part6b1a0 ++ part6b1a32 ++ part6b1a64 ++ part6b1a96 ++ part6b1a128

def part6b2a0 : List Term :=
  [⟨3377152,⟨2,0⟩,2⟩,
   ⟨3516416,⟨2,0⟩,2⟩,
   ⟨8216576,⟨16,2⟩,2⟩,
   ⟨8216576,⟨50,0⟩,2⟩,
   ⟨85273088,⟨2,0⟩,2⟩,
   ⟨109856768,⟨6,1⟩,2⟩,
   ⟨114386944,⟨6,1⟩,2⟩,
   ⟨152879104,⟨76,25⟩,-2⟩,
   ⟨179544064,⟨76,1⟩,2⟩,
   ⟨220430336,⟨6,1⟩,-2⟩,
   ⟨267280384,⟨33,6⟩,2⟩,
   ⟨267280384,⟨118,1⟩,2⟩,
   ⟨279363584,⟨16,0⟩,4⟩,
   ⟨300566528,⟨2,0⟩,2⟩,
   ⟨312961024,⟨2,0⟩,2⟩,
   ⟨338873344,⟨16,0⟩,4⟩,
   ⟨341092352,⟨2,0⟩,2⟩,
   ⟨391749632,⟨4,2⟩,2⟩,
   ⟨407904256,⟨4,2⟩,2⟩,
   ⟨419528704,⟨1308,1⟩,2⟩,
   ⟨436035584,⟨32,0⟩,2⟩,
   ⟨484777984,⟨2,0⟩,-2⟩,
   ⟨731275264,⟨16,2⟩,2⟩,
   ⟨731275264,⟨50,0⟩,2⟩,
   ⟨953122816,⟨50,4⟩,2⟩,
   ⟨953122816,⟨84,2⟩,2⟩,
   ⟨1018855424,⟨560,0⟩,2⟩,
   ⟨1939111936,⟨2,0⟩,-2⟩,
   ⟨2773883392,⟨6,1⟩,2⟩,
   ⟨5197889536,⟨230,25⟩,-2⟩,
   ⟨5565865984,⟨6,1⟩,-2⟩,
   ⟨6104498176,⟨230,1⟩,2⟩]

def part6b2a32 : List Term :=
  [⟨6236755456,⟨2,0⟩,2⟩,
   ⟨6493941248,⟨2,0⟩,2⟩,
   ⟨7589304832,⟨2,0⟩,2⟩,
   ⟨8128804864,⟨4,2⟩,2⟩,
   ⟨8464013312,⟨4,2⟩,2⟩,
   ⟨9019867136,⟨1308,25⟩,2⟩,
   ⟨9447682048,⟨25,6⟩,2⟩,
   ⟨9891678208,⟨4,2⟩,2⟩,
   ⟨13319487488,⟨4,0⟩,2⟩,
   ⟨13868744704,⟨4,0⟩,2⟩,
   ⟨14263975936,⟨3926,1⟩,2⟩,
   ⟨15173961728,⟨16,2⟩,2⟩,
   ⟨15173961728,⟨50,0⟩,2⟩,
   ⟨15769542656,⟨6,1⟩,-2⟩,
   ⟨16156791808,⟨4,0⟩,2⟩,
   ⟨16823051264,⟨4,0⟩,2⟩,
   ⟨18957008896,⟨25,6⟩,-2⟩,
   ⟨19777298432,⟨50,4⟩,2⟩,
   ⟨19777298432,⟨84,2⟩,2⟩,
   ⟨22917423104,⟨2,0⟩,2⟩,
   ⟨22986113024,⟨118,25⟩,2⟩,
   ⟨24863358976,⟨16,0⟩,4⟩,
   ⟨25848721408,⟨12,2⟩,2⟩,
   ⟨25848721408,⟨38,0⟩,2⟩,
   ⟨29869899776,⟨4,2⟩,2⟩,
   ⟨30159727616,⟨16,0⟩,4⟩,
   ⟨32406175744,⟨16,4⟩,2⟩,
   ⟨32406175744,⟨84,0⟩,2⟩,
   ⟨32419004416,⟨4,0⟩,-2⟩,
   ⟨33043726336,⟨32,12⟩,2⟩,
   ⟨33690468352,⟨38,4⟩,2⟩,
   ⟨33690468352,⟨64,2⟩,2⟩]

def part6b2a64 : List Term :=
  [⟨36079468544,⟨1308,25⟩,2⟩,
   ⟨39309307904,⟨16,4⟩,2⟩,
   ⟨39309307904,⟨84,0⟩,2⟩,
   ⟨43068227584,⟨64,32⟩,2⟩,
   ⟨43145240576,⟨2,0⟩,-2⟩,
   ⟨56234246144,⟨4,2⟩,-2⟩,
   ⟨62889672704,⟨38,16⟩,2⟩,
   ⟨62889672704,⟨50,12⟩,2⟩,
   ⟨81968562176,⟨64,50⟩,2⟩,
   ⟨81968562176,⟨84,38⟩,2⟩,
   ⟨157478075264,⟨2,0⟩,2⟩,
   ⟨205252322816,⟨4,2⟩,2⟩,
   ⟨276379365376,⟨4,0⟩,2⟩,
   ⟨287776452608,⟨4,0⟩,2⟩,
   ⟨306675482624,⟨3926,25⟩,2⟩,
   ⟨335253430016,⟨4,0⟩,2⟩,
   ⟨336317059072,⟨4,0⟩,2⟩,
   ⟨349078313728,⟨4,0⟩,2⟩,
   ⟨407958993152,⟨4,0⟩,2⟩,
   ⟨515914698752,⟨16,0⟩,4⟩,
   ⟨555747510272,⟨2,0⟩,2⟩,
   ⟨625814348032,⟨16,0⟩,4⟩,
   ⟨629912301056,⟨2,0⟩,2⟩,
   ⟨672428146688,⟨16,4⟩,2⟩,
   ⟨672428146688,⟨84,0⟩,2⟩,
   ⟨672694341632,⟨4,0⟩,-2⟩,
   ⟨724345069568,⟨4,2⟩,2⟩,
   ⟨805248714752,⟨32,0⟩,2⟩,
   ⟨815668139008,⟨16,4⟩,2⟩,
   ⟨815668139008,⟨84,0⟩,2⟩,
   ⟨818579861504,⟨4,0⟩,-2⟩,
   ⟨821009291264,⟨4,2⟩,2⟩]

def part6b2a96 : List Term :=
  [⟨878856527872,⟨12,0⟩,4⟩,
   ⟨895263741952,⟨2,0⟩,-2⟩,
   ⟨1015576592384,⟨4,0⟩,2⟩,
   ⟨1049537650688,⟨32,4⟩,2⟩,
   ⟨1066069693952,⟨12,0⟩,4⟩,
   ⟨1145475923968,⟨12,4⟩,2⟩,
   ⟨1145475923968,⟨64,0⟩,2⟩,
   ⟨1166860607488,⟨4,2⟩,-2⟩,
   ⟨1226701930496,⟨3926,25⟩,2⟩,
   ⟨1231913734144,⟨4,0⟩,2⟩,
   ⟨1389484095488,⟨12,4⟩,2⟩,
   ⟨1389484095488,⟨64,0⟩,2⟩,
   ⟨1881571254272,⟨560,0⟩,2⟩,
   ⟨1911964368896,⟨4,0⟩,-2⟩,
   ⟨1949579853824,⟨560,12⟩,-2⟩,
   ⟨2138248871936,⟨16,12⟩,4⟩,
   ⟨2139095343104,⟨12,0⟩,-4⟩,
   ⟨2222990041088,⟨2,0⟩,2⟩,
   ⟨2319249166336,⟨4,0⟩,-2⟩,
   ⟨2452385005568,⟨560,4⟩,2⟩,
   ⟨2541025427456,⟨560,64⟩,-2⟩,
   ⟨2593736574976,⟨16,12⟩,4⟩,
   ⟨2786931113984,⟨64,16⟩,2⟩,
   ⟨2786931113984,⟨84,12⟩,2⟩,
   ⟨2788034379776,⟨12,4⟩,-2⟩,
   ⟨2788034379776,⟨64,0⟩,-2⟩,
   ⟨2841760464896,⟨32,0⟩,2⟩,
   ⟨2897380278272,⟨4,2⟩,2⟩,
   ⟨3380600479744,⟨64,16⟩,2⟩,
   ⟨3380600479744,⟨84,12⟩,2⟩,
   ⟨3581054967808,⟨2,0⟩,-2⟩,
   ⟨3703867572224,⟨32,4⟩,2⟩]

def part6b2a128 : List Term :=
  [⟨4667442429952,⟨4,2⟩,-2⟩,
   ⟨6978578975744,⟨4,0⟩,2⟩,
   ⟨8465149107904,⟨4,0⟩,2⟩,
   ⟨16985532126208,⟨4,0⟩,-2⟩,
   ⟨24627732365312,⟨4,0⟩,2⟩,
   ⟨27914315902976,⟨4,0⟩,2⟩,
   ⟨29873908052992,⟨4,0⟩,2⟩,
   ⟨33860596431616,⟨4,0⟩,2⟩,
   ⟨39673260654592,⟨4,0⟩,-2⟩,
   ⟨48124420201472,⟨4,0⟩,-2⟩,
   ⟨59942739165184,⟨4,0⟩,-2⟩,
   ⟨67942128504832,⟨4,0⟩,-2⟩,
   ⟨98510929461248,⟨4,0⟩,2⟩,
   ⟨119495632211968,⟨4,0⟩,2⟩,
   ⟨158693042618368,⟨4,0⟩,-2⟩,
   ⟨192497680805888,⟨4,0⟩,-2⟩,
   ⟨239770956660736,⟨4,0⟩,-2⟩]

def part6b2 : List Term :=
  part6b2a0 ++ part6b2a32 ++ part6b2a64 ++ part6b2a96 ++ part6b2a128

def part6b5a0 : List Term :=
  [⟨241664,⟨16,0⟩,4⟩,
   ⟨3377152,⟨2,0⟩,2⟩,
   ⟨3516416,⟨2,0⟩,2⟩,
   ⟨4772864,⟨16,0⟩,4⟩,
   ⟨8216576,⟨16,2⟩,2⟩,
   ⟨8216576,⟨50,0⟩,2⟩,
   ⟨11522048,⟨4,0⟩,2⟩,
   ⟨11997184,⟨4,0⟩,2⟩,
   ⟨12824576,⟨10,0⟩,4⟩,
   ⟨19091456,⟨16,0⟩,4⟩,
   ⟨21508096,⟨16,0⟩,4⟩,
   ⟨28033024,⟨16,4⟩,2⟩,
   ⟨28033024,⟨84,0⟩,2⟩,
   ⟨29966336,⟨186,0⟩,4⟩,
   ⟨85273088,⟨2,0⟩,2⟩,
   ⟨227560448,⟨4,0⟩,2⟩,
   ⟨236944384,⟨4,0⟩,2⟩,
   ⟨239082496,⟨4,0⟩,2⟩,
   ⟨248941568,⟨4,0⟩,2⟩,
   ⟨290931712,⟨4,0⟩,2⟩,
   ⟨300566528,⟨2,0⟩,2⟩,
   ⟨312961024,⟨2,0⟩,2⟩,
   ⟨341092352,⟨2,0⟩,2⟩,
   ⟨391749632,⟨14,0⟩,2⟩,
   ⟨407904256,⟨14,0⟩,2⟩,
   ⟨424784896,⟨16,0⟩,4⟩,
   ⟨436035584,⟨32,0⟩,2⟩,
   ⟨446292992,⟨16,0⟩,4⟩,
   ⟨456605696,⟨4,0⟩,-2⟩,
   ⟨484777984,⟨2,0⟩,-2⟩,
   ⟨553652224,⟨16,4⟩,2⟩,
   ⟨553652224,⟨84,0⟩,2⟩]

def part6b5a32 : List Term :=
  [⟨581685248,⟨16,4⟩,2⟩,
   ⟨581685248,⟨84,0⟩,2⟩,
   ⟨731275264,⟨16,2⟩,2⟩,
   ⟨731275264,⟨50,0⟩,2⟩,
   ⟨760256512,⟨12,0⟩,4⟩,
   ⟨878526464,⟨4,0⟩,2⟩,
   ⟨953122816,⟨16,14⟩,2⟩,
   ⟨953122816,⟨254,0⟩,2⟩,
   ⟨971874304,⟨12,10⟩,4⟩,
   ⟨990896128,⟨12,4⟩,2⟩,
   ⟨990896128,⟨64,0⟩,2⟩,
   ⟨1018855424,⟨560,0⟩,2⟩,
   ⟨1266712576,⟨54,12⟩,2⟩,
   ⟨1266712576,⟨64,10⟩,2⟩,
   ⟨1653948416,⟨4,0⟩,-2⟩,
   ⟨1849696256,⟨16,12⟩,4⟩,
   ⟨1939111936,⟨2,0⟩,-2⟩,
   ⟨2410840064,⟨64,16⟩,2⟩,
   ⟨2410840064,⟨84,12⟩,2⟩,
   ⟨4721879296,⟨4,0⟩,2⟩,
   ⟨4916595968,⟨4,0⟩,2⟩,
   ⟨5745901312,⟨4,0⟩,2⟩,
   ⟨6036833024,⟨4,0⟩,2⟩,
   ⟨6236755456,⟨2,0⟩,2⟩,
   ⟨6493941248,⟨2,0⟩,2⟩,
   ⟨7589304832,⟨2,0⟩,2⟩,
   ⟨8128804864,⟨14,0⟩,2⟩,
   ⟨8464013312,⟨14,0⟩,2⟩,
   ⟨8814286592,⟨16,0⟩,4⟩,
   ⟨9474568192,⟨4,0⟩,-2⟩,
   ⟨9891678208,⟨14,0⟩,2⟩,
   ⟨11488283648,⟨16,4⟩,2⟩]

def part6b5a64 : List Term :=
  [⟨11488283648,⟨84,0⟩,2⟩,
   ⟨11529293824,⟨4,0⟩,-2⟩,
   ⟨15015066112,⟨12,0⟩,4⟩,
   ⟨15173961728,⟨16,2⟩,2⟩,
   ⟨15173961728,⟨50,0⟩,2⟩,
   ⟨17350897664,⟨4,0⟩,2⟩,
   ⟨18887517184,⟨4,0⟩,2⟩,
   ⟨19570198528,⟨12,4⟩,2⟩,
   ⟨19570198528,⟨64,0⟩,2⟩,
   ⟨19666383872,⟨4,0⟩,2⟩,
   ⟨19777298432,⟨16,14⟩,2⟩,
   ⟨19777298432,⟨254,0⟩,2⟩,
   ⟨21304266752,⟨4,0⟩,2⟩,
   ⟨22917423104,⟨2,0⟩,2⟩,
   ⟨23683785728,⟨10,0⟩,4⟩,
   ⟨24147332096,⟨4,0⟩,2⟩,
   ⟨25848721408,⟨12,2⟩,2⟩,
   ⟨25848721408,⟨38,0⟩,2⟩,
   ⟨29869899776,⟨14,0⟩,2⟩,
   ⟨30128103424,⟨12,0⟩,-4⟩,
   ⟨30868754432,⟨10,4⟩,2⟩,
   ⟨30868754432,⟨54,0⟩,2⟩,
   ⟨32665481216,⟨4,0⟩,-2⟩,
   ⟨33043726336,⟨32,12⟩,2⟩,
   ⟨33690468352,⟨14,12⟩,2⟩,
   ⟨33690468352,⟨194,0⟩,2⟩,
   ⟨34319429632,⟨4,0⟩,-2⟩,
   ⟨35257146368,⟨16,0⟩,4⟩,
   ⟨36531501056,⟨16,12⟩,4⟩,
   ⟨37898272768,⟨4,0⟩,-2⟩,
   ⟨39268089856,⟨12,4⟩,-2⟩,
   ⟨39268089856,⟨64,0⟩,-2⟩]

def part6b5a96 : List Term :=
  [⟨43068227584,⟨164,12⟩,2⟩,
   ⟨43145240576,⟨2,0⟩,-2⟩,
   ⟨45953134592,⟨16,4⟩,2⟩,
   ⟨45953134592,⟨84,0⟩,2⟩,
   ⟨47614091264,⟨64,16⟩,2⟩,
   ⟨47614091264,⟨84,12⟩,2⟩,
   ⟨55340331008,⟨186,0⟩,4⟩,
   ⟨56234246144,⟨14,0⟩,-2⟩,
   ⟨57340583936,⟨186,12⟩,-4⟩,
   ⟨62889672704,⟨38,16⟩,2⟩,
   ⟨62889672704,⟨50,12⟩,2⟩,
   ⟨69403590656,⟨4,0⟩,2⟩,
   ⟨72128970752,⟨186,4⟩,2⟩,
   ⟨72128970752,⟨934,0⟩,2⟩,
   ⟨74736041984,⟨186,64⟩,-2⟩,
   ⟨74736041984,⟨934,12⟩,-2⟩,
   ⟨81968562176,⟨194,16⟩,2⟩,
   ⟨81968562176,⟨254,12⟩,2⟩,
   ⟨83581190144,⟨10,0⟩,4⟩,
   ⟨85217067008,⟨4,0⟩,2⟩,
   ⟨108937281536,⟨10,4⟩,2⟩,
   ⟨108937281536,⟨54,0⟩,2⟩,
   ⟨119227452224,⟨4,0⟩,2⟩,
   ⟨137277718528,⟨4,0⟩,-2⟩,
   ⟨157478075264,⟨2,0⟩,2⟩,
   ⟨205252322816,⟨14,0⟩,2⟩,
   ⟨239232846848,⟨4,0⟩,-2⟩,
   ⟨420759268352,⟨4,0⟩,2⟩,
   ⟨476909808896,⟨4,0⟩,4⟩,
   ⟨555747510272,⟨2,0⟩,2⟩,
   ⟨629912301056,⟨2,0⟩,2⟩,
   ⟨677808735232,⟨4,0⟩,-2⟩]

def part6b5a128 : List Term :=
  [⟨724345069568,⟨14,0⟩,2⟩,
   ⟨805248714752,⟨32,0⟩,2⟩,
   ⟨821009291264,⟨14,0⟩,2⟩,
   ⟨844263931904,⟨4,0⟩,-2⟩,
   ⟨895263741952,⟨2,0⟩,-2⟩,
   ⟨956931387392,⟨4,0⟩,-4⟩,
   ⟨1049537650688,⟨164,0⟩,2⟩,
   ⟨1166860607488,⟨14,0⟩,-2⟩,
   ⟨1683037073408,⟨4,0⟩,4⟩,
   ⟨1881571254272,⟨560,0⟩,2⟩,
   ⟨1949579853824,⟨560,12⟩,-2⟩,
   ⟨2222990041088,⟨2,0⟩,2⟩,
   ⟨2452385005568,⟨2804,0⟩,2⟩,
   ⟨2541025427456,⟨2804,12⟩,-2⟩,
   ⟨2711234940928,⟨4,0⟩,-4⟩,
   ⟨2841760464896,⟨32,0⟩,2⟩,
   ⟨2897380278272,⟨14,0⟩,2⟩,
   ⟨3377055727616,⟨4,0⟩,-4⟩,
   ⟨3581054967808,⟨2,0⟩,-2⟩,
   ⟨3703867572224,⟨164,0⟩,2⟩,
   ⟨4667442429952,⟨14,0⟩,-2⟩]

def part6b5 : List Term :=
  part6b5a0 ++ part6b5a32 ++ part6b5a64 ++ part6b5a96 ++ part6b5a128

def pieces6 : Fin 11 → List Term := ![part6b0, part6b1, part6b2, [], [], part6b5, [], [], [], [], []]

def part9b0a0 : List Term :=
  [⟨161308672,⟨9,0⟩,2⟩,
   ⟨167960576,⟨9,0⟩,2⟩,
   ⟨246532096,⟨20,0⟩,2⟩,
   ⟨256698368,⟨20,0⟩,2⟩,
   ⟨392462336,⟨16,9⟩,2⟩,
   ⟨392462336,⟨169,0⟩,2⟩,
   ⟨599810048,⟨20,16⟩,2⟩,
   ⟨599810048,⟨356,0⟩,2⟩,
   ⟨1537994752,⟨6,0⟩,2⟩,
   ⟨1601417216,⟨6,0⟩,2⟩,
   ⟨2140307456,⟨76,12⟩,-2⟩,
   ⟨2513616896,⟨76,0⟩,2⟩,
   ⟨3086024704,⟨6,0⟩,-2⟩,
   ⟨3185846272,⟨9,0⟩,2⟩,
   ⟨3317221376,⟨9,0⟩,2⟩,
   ⟨3347154944,⟨9,0⟩,2⟩,
   ⟨3485181952,⟨9,0⟩,2⟩,
   ⟨3741925376,⟨16,6⟩,2⟩,
   ⟨3741925376,⟨118,0⟩,2⟩,
   ⟨4073043968,⟨9,0⟩,2⟩,
   ⟨5484494848,⟨9,2⟩,2⟩,
   ⟨5710659584,⟨9,2⟩,2⟩,
   ⟨5873401856,⟨1308,0⟩,2⟩,
   ⟨6224935424,⟨20,0⟩,2⟩,
   ⟨6392479744,⟨9,0⟩,-2⟩,
   ⟨6775820288,⟨230,12⟩,2⟩,
   ⟨7751131136,⟨16,9⟩,2⟩,
   ⟨7751131136,⟨169,0⟩,2⟩,
   ⟨7957649408,⟨230,0⟩,-2⟩,
   ⟨8143593472,⟨16,9⟩,2⟩,
   ⟨8143593472,⟨169,0⟩,2⟩,
   ⟨8382091264,⟨6,0⟩,2⟩]

def part9b0a32 : List Term :=
  [⟨8727744512,⟨6,0⟩,2⟩,
   ⟨10167636224,⟨6,0⟩,2⟩,
   ⟨10586920192,⟨6,0⟩,2⟩,
   ⟨12299370496,⟨9,0⟩,2⟩,
   ⟨13343719424,⟨50,9⟩,2⟩,
   ⟨13343719424,⟨169,2⟩,2⟩,
   ⟨13872545792,⟨12,9⟩,2⟩,
   ⟨13872545792,⟨129,0⟩,2⟩,
   ⟨14149507072,⟨76,12⟩,-2⟩,
   ⟨16617444352,⟨76,0⟩,2⟩,
   ⟨17733976064,⟨109,12⟩,2⟩,
   ⟨17733976064,⟨129,10⟩,2⟩,
   ⟨18594111488,⟨3926,0⟩,-2⟩,
   ⟨20393541632,⟨16,6⟩,2⟩,
   ⟨20393541632,⟨118,0⟩,2⟩,
   ⟨20401614848,⟨6,0⟩,-2⟩,
   ⟨21201760256,⟨20,12⟩,2⟩,
   ⟨23155277824,⟨9,0⟩,-2⟩,
   ⟨24737754112,⟨16,6⟩,2⟩,
   ⟨24737754112,⟨118,0⟩,2⟩,
   ⟨27103281152,⟨230,12⟩,2⟩,
   ⟨33751760896,⟨129,16⟩,2⟩,
   ⟨33751760896,⟨169,12⟩,2⟩,
   ⟨35388792832,⟨20,0⟩,-2⟩,
   ⟨38828879872,⟨1308,0⟩,2⟩,
   ⟨38834367488,⟨6,0⟩,2⟩,
   ⟨51583664128,⟨356,12⟩,2⟩,
   ⟨66106310144,⟨9,0⟩,2⟩,
   ⟨68832343552,⟨9,0⟩,2⟩,
   ⟨77922123776,⟨6,0⟩,-2⟩,
   ⟨80442618368,⟨9,0⟩,2⟩,
   ⟨84515662336,⟨9,0⟩,2⟩]

def part9b0a64 : List Term :=
  [⟨113803268096,⟨9,2⟩,2⟩,
   ⟨118496186368,⟨9,2⟩,2⟩,
   ⟨126278139904,⟨1308,12⟩,2⟩,
   ⟨132267548672,⟨12,6⟩,2⟩,
   ⟨132643954688,⟨9,0⟩,-2⟩,
   ⟨138483494912,⟨9,2⟩,2⟩,
   ⟨160835971072,⟨16,9⟩,2⟩,
   ⟨160835971072,⟨169,0⟩,2⟩,
   ⟨161410113536,⟨9,0⟩,-2⟩,
   ⟨211647804416,⟨6,0⟩,2⟩,
   ⟨220773597184,⟨6,0⟩,-2⟩,
   ⟨242912567296,⟨9,0⟩,2⟩,
   ⟨256732814656,⟨6,0⟩,2⟩,
   ⟨264425240576,⟨9,0⟩,2⟩,
   ⟨265398124544,⟨12,6⟩,-2⟩,
   ⟨273982779392,⟨12,9⟩,2⟩,
   ⟨273982779392,⟨129,0⟩,2⟩,
   ⟨275329374208,⟨9,0⟩,2⟩,
   ⟨276882178048,⟨50,9⟩,2⟩,
   ⟨276882178048,⟨169,2⟩,2⟩,
   ⟨298259734528,⟨9,0⟩,2⟩,
   ⟨321805582336,⟨118,12⟩,2⟩,
   ⟨338062649344,⟨9,0⟩,2⟩,
   ⟨399773396992,⟨3926,12⟩,-2⟩,
   ⟨418178596864,⟨9,2⟩,2⟩,
   ⟨432162562048,⟨10,9⟩,2⟩,
   ⟨432162562048,⟨109,0⟩,2⟩,
   ⟨457316737024,⟨9,0⟩,-2⟩,
   ⟨471666556928,⟨38,9⟩,2⟩,
   ⟨471666556928,⟨129,2⟩,2⟩,
   ⟨480472014848,⟨9,0⟩,-2⟩,
   ⟨505112559616,⟨1308,12⟩,2⟩]

def part9b0a96 : List Term :=
  [⟨515140774912,⟨6,0⟩,-2⟩,
   ⟨530575818752,⟨9,0⟩,-2⟩,
   ⟨549753257984,⟨12,9⟩,-2⟩,
   ⟨549753257984,⟨129,0⟩,-2⟩,
   ⟨602955186176,⟨129,32⟩,2⟩,
   ⟨643343884288,⟨16,9⟩,2⟩,
   ⟨643343884288,⟨169,0⟩,2⟩,
   ⟨666597277696,⟨129,16⟩,2⟩,
   ⟨666597277696,⟨169,12⟩,2⟩,
   ⟨720859848704,⟨12,6⟩,2⟩,
   ⟨787279446016,⟨9,2⟩,-2⟩,
   ⟨834820917248,⟨1308,12⟩,2⟩,
   ⟨874416715264,⟨12,6⟩,2⟩,
   ⟨971650269184,⟨9,0⟩,2⟩,
   ⟨1009805590528,⟨186,9⟩,2⟩,
   ⟨1009805590528,⟨1869,0⟩,2⟩,
   ⟨1046304587776,⟨186,129⟩,-2⟩,
   ⟨1046304587776,⟨1869,12⟩,-2⟩,
   ⟨1147559870464,⟨129,50⟩,2⟩,
   ⟨1147559870464,⟨169,38⟩,2⟩,
   ⟨1193038938112,⟨9,0⟩,2⟩,
   ⟨1203218956288,⟨6,0⟩,-2⟩,
   ⟨1459527492608,⟨6,0⟩,-2⟩,
   ⟨1525121941504,⟨10,9⟩,2⟩,
   ⟨1525121941504,⟨109,0⟩,2⟩,
   ⟨1599093587968,⟨3926,12⟩,-4⟩,
   ⟨1669184331136,⟨9,0⟩,2⟩,
   ⟨1753844580352,⟨118,12⟩,2⟩,
   ⟨1754538876928,⟨12,6⟩,-2⟩,
   ⟨1921888059392,⟨9,0⟩,-2⟩,
   ⟨2127446853632,⟨118,12⟩,2⟩,
   ⟨2873532519424,⟨9,2⟩,2⟩]

def part9b0a128 : List Term :=
  [⟨3339283668992,⟨1308,12⟩,2⟩,
   ⟨3349259855872,⟨9,0⟩,-2⟩,
   ⟨5890629756928,⟨9,0⟩,2⟩,
   ⟨6676737324544,⟨9,0⟩,4⟩,
   ⟨9489322293248,⟨9,0⟩,-2⟩,
   ⟨10140830973952,⟨9,2⟩,2⟩,
   ⟨11494130077696,⟨9,2⟩,2⟩,
   ⟨11819695046656,⟨9,0⟩,-2⟩,
   ⟨13397039423488,⟨9,0⟩,-4⟩,
   ⟨14693527109632,⟨32,9⟩,2⟩,
   ⟨16336048504832,⟨9,2⟩,-2⟩,
   ⟨23562519027712,⟨9,0⟩,4⟩,
   ⟨34333390077952,⟨560,9⟩,2⟩,
   ⟨35574355984384,⟨560,129⟩,-2⟩,
   ⟨37957289172992,⟨9,0⟩,-4⟩,
   ⟨40563323895808,⟨9,2⟩,2⟩,
   ⟨47278780186624,⟨9,0⟩,-4⟩,
   ⟨51854146011136,⟨32,9⟩,2⟩,
   ⟨65344194019328,⟨9,2⟩,-2⟩]

def part9b0 : List Term :=
  part9b0a0 ++ part9b0a32 ++ part9b0a64 ++ part9b0a96 ++ part9b0a128

def part9b1a0 : List Term :=
  [⟨47280128,⟨20,1⟩,-2⟩,
   ⟨47366144,⟨16,0⟩,4⟩,
   ⟨49229824,⟨20,1⟩,-2⟩,
   ⟨115032064,⟨33,20⟩,-2⟩,
   ⟨115032064,⟨356,1⟩,-2⟩,
   ⟨204516352,⟨4,0⟩,2⟩,
   ⟨212950016,⟨4,0⟩,2⟩,
   ⟨313136128,⟨16,0⟩,4⟩,
   ⟨497586176,⟨16,4⟩,2⟩,
   ⟨497586176,⟨84,0⟩,2⟩,
   ⟨935481344,⟨16,0⟩,4⟩,
   ⟨982847488,⟨16,0⟩,4⟩,
   ⟨1193823232,⟨20,1⟩,-2⟩,
   ⟨1299472384,⟨230,25⟩,-2⟩,
   ⟨1526124544,⟨230,1⟩,2⟩,
   ⟨1674272768,⟨12,0⟩,4⟩,
   ⟨2140307456,⟨12,10⟩,4⟩,
   ⟨3329871872,⟨4,0⟩,2⟩,
   ⟨3467186176,⟨4,0⟩,2⟩,
   ⟨3565993984,⟨3926,1⟩,2⟩,
   ⟨4039197952,⟨4,0⟩,2⟩,
   ⟨4066091008,⟨25,20⟩,-2⟩,
   ⟨4073488384,⟨16,12⟩,4⟩,
   ⟨4205762816,⟨4,0⟩,2⟩,
   ⟨4243714304,⟨4,0⟩,2⟩,
   ⟨4418712832,⟨4,0⟩,2⟩,
   ⟨5098385408,⟨16,0⟩,4⟩,
   ⟨5164037888,⟨4,0⟩,2⟩,
   ⟨5197889536,⟨230,25⟩,-2⟩,
   ⟨6184438528,⟨16,0⟩,4⟩,
   ⟨6497574656,⟨16,0⟩,4⟩,
   ⟨6786891776,⟨20,1⟩,2⟩]

def part9b1a32 : List Term :=
  [⟨8101543936,⟨16,4⟩,2⟩,
   ⟨8101543936,⟨84,0⟩,2⟩,
   ⟨8104751104,⟨4,0⟩,-2⟩,
   ⟨9827326976,⟨16,4⟩,2⟩,
   ⟨9827326976,⟨84,0⟩,2⟩,
   ⟨9892757504,⟨356,25⟩,-2⟩,
   ⟨10324913152,⟨16,4⟩,2⟩,
   ⟨10324913152,⟨84,0⟩,2⟩,
   ⟨11068566016,⟨12,0⟩,4⟩,
   ⟨14149507072,⟨12,10⟩,4⟩,
   ⟨15593844736,⟨4,0⟩,2⟩,
   ⟨17588406272,⟨12,4⟩,2⟩,
   ⟨17588406272,⟨64,0⟩,2⟩,
   ⟨19411237888,⟨16,0⟩,4⟩,
   ⟨22484148224,⟨54,12⟩,2⟩,
   ⟨22484148224,⟨64,10⟩,2⟩,
   ⟨26929707008,⟨16,12⟩,4⟩,
   ⟨29357584384,⟨4,0⟩,-2⟩,
   ⟨33066887168,⟨12,0⟩,4⟩,
   ⟨42792411136,⟨64,16⟩,2⟩,
   ⟨42792411136,⟨84,12⟩,2⟩,
   ⟨52157550592,⟨10,0⟩,4⟩,
   ⟨66349531136,⟨12,0⟩,-4⟩,
   ⟨69094841344,⟨4,0⟩,2⟩,
   ⟨71944113152,⟨4,0⟩,2⟩,
   ⟨76668870656,⟨3926,25⟩,2⟩,
   ⟨77644951552,⟨16,0⟩,4⟩,
   ⟨80451395584,⟨16,12⟩,4⟩,
   ⟨83813357504,⟨4,0⟩,2⟩,
   ⟨84079264768,⟨4,0⟩,2⟩,
   ⟨87269578432,⟨4,0⟩,2⟩,
   ⟨101989748288,⟨4,0⟩,2⟩]

def part9b1a64 : List Term :=
  [⟨105791497216,⟨16,0⟩,4⟩,
   ⟨107153786176,⟨4,0⟩,2⟩,
   ⟨121873088512,⟨186,0⟩,4⟩,
   ⟨126278139904,⟨186,12⟩,-4⟩,
   ⟨128327099456,⟨16,0⟩,4⟩,
   ⟨168107036672,⟨16,4⟩,2⟩,
   ⟨168107036672,⟨84,0⟩,2⟩,
   ⟨168173585408,⟨4,0⟩,-2⟩,
   ⟨180214962176,⟨12,0⟩,4⟩,
   ⟨184066441216,⟨10,0⟩,4⟩,
   ⟨203917034752,⟨16,4⟩,2⟩,
   ⟨203917034752,⟨84,0⟩,2⟩,
   ⟨204644965376,⟨4,0⟩,-2⟩,
   ⟨218604178816,⟨12,0⟩,4⟩,
   ⟨253894148096,⟨4,0⟩,2⟩,
   ⟨276379365376,⟨4,0⟩,2⟩,
   ⟨286368980992,⟨12,4⟩,2⟩,
   ⟨286368980992,⟨64,0⟩,2⟩,
   ⟨287776452608,⟨4,0⟩,2⟩,
   ⟨306675482624,⟨3926,25⟩,4⟩,
   ⟨307978433536,⟨4,0⟩,2⟩,
   ⟨335253430016,⟨4,0⟩,2⟩,
   ⟨344811970304,⟨10,0⟩,4⟩,
   ⟨347371023872,⟨12,4⟩,2⟩,
   ⟨347371023872,⟨64,0⟩,2⟩,
   ⟨349078313728,⟨4,0⟩,2⟩,
   ⟨378150734848,⟨4,0⟩,2⟩,
   ⟨423165988864,⟨16,0⟩,4⟩,
   ⟨428615144704,⟨4,0⟩,2⟩,
   ⟨438461145088,⟨16,12⟩,4⟩,
   ⟨438634719232,⟨12,0⟩,-4⟩,
   ⟨477991092224,⟨4,0⟩,-2⟩]

def part9b1a96 : List Term :=
  [⟨513308397824,⟨16,0⟩,4⟩,
   ⟨531861713408,⟨16,12⟩,4⟩,
   ⟨547920391168,⟨10,4⟩,2⟩,
   ⟨547920391168,⟨54,0⟩,2⟩,
   ⟨579812291584,⟨4,0⟩,-2⟩,
   ⟨609169875968,⟨4,0⟩,-2⟩,
   ⟨672428146688,⟨16,4⟩,2⟩,
   ⟨672428146688,⟨84,0⟩,2⟩,
   ⟨672694341632,⟨4,0⟩,-2⟩,
   ⟨696732778496,⟨64,16⟩,2⟩,
   ⟨696732778496,⟨84,12⟩,2⟩,
   ⟨697008594944,⟨12,4⟩,-2⟩,
   ⟨697008594944,⟨64,0⟩,-2⟩,
   ⟨805699257344,⟨186,0⟩,4⟩,
   ⟨815668139008,⟨16,4⟩,2⟩,
   ⟨815668139008,⟨84,0⟩,2⟩,
   ⟨834820917248,⟨186,12⟩,-4⟩,
   ⟨845150119936,⟨64,16⟩,2⟩,
   ⟨845150119936,⟨84,12⟩,2⟩,
   ⟨1015576592384,⟨4,0⟩,2⟩,
   ⟨1216857608192,⟨10,0⟩,4⟩,
   ⟨1231913734144,⟨4,0⟩,2⟩,
   ⟨1280289230848,⟨186,4⟩,2⟩,
   ⟨1280289230848,⟨934,0⟩,2⟩,
   ⟨1326564745216,⟨186,64⟩,-2⟩,
   ⟨1326564745216,⟨934,12⟩,-2⟩,
   ⟨1512602939392,⟨4,0⟩,2⟩,
   ⟨1744644743936,⟨4,0⟩,2⟩,
   ⟨1933636747264,⟨10,4⟩,2⟩,
   ⟨1933636747264,⟨54,0⟩,2⟩,
   ⟨2116287276976,⟨4,0⟩,2⟩,
   ⟨2436679503872,⟨4,0⟩,-2⟩]

def part9b1a128 : List Term :=
  [⟨4246383031552,⟨4,0⟩,-2⟩,
   ⟨6156933091328,⟨4,0⟩,2⟩,
   ⟨6978578975744,⟨4,0⟩,4⟩,
   ⟨7468477013248,⟨4,0⟩,2⟩,
   ⟨8465149107904,⟨4,0⟩,4⟩,
   ⟨9918315163648,⟨4,0⟩,-2⟩,
   ⟨12031105050368,⟨4,0⟩,-2⟩,
   ⟨14985684791296,⟨4,0⟩,-2⟩,
   ⟨16985532126208,⟨4,0⟩,-4⟩,
   ⟨24627732365312,⟨4,0⟩,4⟩,
   ⟨29873908052992,⟨4,0⟩,4⟩,
   ⟨39673260654592,⟨4,0⟩,-4⟩,
   ⟨48124420201472,⟨4,0⟩,-4⟩,
   ⟨59942739165184,⟨4,0⟩,-4⟩]

def part9b1 : List Term :=
  part9b1a0 ++ part9b1a32 ++ part9b1a64 ++ part9b1a96 ++ part9b1a128

def part9b2a0 : List Term :=
  [⟨246532096,⟨2,0⟩,2⟩,
   ⟨256698368,⟨2,0⟩,2⟩,
   ⟨391749632,⟨14,0⟩,2⟩,
   ⟨407904256,⟨14,0⟩,2⟩,
   ⟨599810048,⟨16,2⟩,2⟩,
   ⟨599810048,⟨50,0⟩,2⟩,
   ⟨953122816,⟨16,14⟩,2⟩,
   ⟨953122816,⟨254,0⟩,2⟩,
   ⟨3741925376,⟨16,0⟩,4⟩,
   ⟨5115540992,⟨2,0⟩,2⟩,
   ⟨5197889536,⟨230,25⟩,-2⟩,
   ⟨5326491136,⟨2,0⟩,2⟩,
   ⟨6104498176,⟨230,1⟩,2⟩,
   ⟨6224935424,⟨2,0⟩,2⟩,
   ⟨8128804864,⟨14,0⟩,2⟩,
   ⟨8464013312,⟨14,0⟩,2⟩,
   ⟨9891678208,⟨14,0⟩,2⟩,
   ⟨12446058496,⟨16,2⟩,2⟩,
   ⟨12446058496,⟨50,0⟩,2⟩,
   ⟨13319487488,⟨4,0⟩,2⟩,
   ⟨13868744704,⟨4,0⟩,2⟩,
   ⟨14263975936,⟨3926,1⟩,2⟩,
   ⟨16156791808,⟨4,0⟩,2⟩,
   ⟨16823051264,⟨4,0⟩,2⟩,
   ⟨18797436928,⟨2,0⟩,2⟩,
   ⟨19777298432,⟨16,14⟩,2⟩,
   ⟨19777298432,⟨254,0⟩,2⟩,
   ⟨20393541632,⟨16,0⟩,4⟩,
   ⟨21201760256,⟨12,2⟩,2⟩,
   ⟨21201760256,⟨38,0⟩,2⟩,
   ⟨24737754112,⟨16,0⟩,4⟩,
   ⟨27103281152,⟨32,12⟩,2⟩]

def part9b2a32 : List Term :=
  [⟨29869899776,⟨14,0⟩,2⟩,
   ⟨32406175744,⟨16,4⟩,2⟩,
   ⟨32406175744,⟨84,0⟩,2⟩,
   ⟨32419004416,⟨4,0⟩,-2⟩,
   ⟨33690468352,⟨14,12⟩,2⟩,
   ⟨33690468352,⟨194,0⟩,2⟩,
   ⟨35388792832,⟨2,0⟩,-2⟩,
   ⟨39309307904,⟨16,4⟩,2⟩,
   ⟨39309307904,⟨84,0⟩,2⟩,
   ⟨43068227584,⟨164,12⟩,2⟩,
   ⟨51583664128,⟨38,16⟩,2⟩,
   ⟨51583664128,⟨50,12⟩,2⟩,
   ⟨56234246144,⟨14,0⟩,-2⟩,
   ⟨77644951552,⟨16,0⟩,4⟩,
   ⟨81968562176,⟨194,16⟩,2⟩,
   ⟨81968562176,⟨254,12⟩,2⟩,
   ⟨129167410048,⟨2,0⟩,2⟩,
   ⟨132267548672,⟨12,0⟩,4⟩,
   ⟨205252322816,⟨14,0⟩,2⟩,
   ⟨265398124544,⟨12,0⟩,-4⟩,
   ⟨276379365376,⟨4,0⟩,2⟩,
   ⟨287776452608,⟨4,0⟩,2⟩,
   ⟨306675482624,⟨3926,25⟩,2⟩,
   ⟨321805582336,⟨16,12⟩,4⟩,
   ⟨335253430016,⟨4,0⟩,2⟩,
   ⟨336317059072,⟨4,0⟩,2⟩,
   ⟨349078313728,⟨4,0⟩,2⟩,
   ⟨407958993152,⟨4,0⟩,2⟩,
   ⟨423165988864,⟨16,0⟩,4⟩,
   ⟨455837845504,⟨2,0⟩,2⟩,
   ⟨513308397824,⟨16,0⟩,4⟩,
   ⟨516669640192,⟨2,0⟩,2⟩]

def part9b2a64 : List Term :=
  [⟨660484900864,⟨32,0⟩,2⟩,
   ⟨672428146688,⟨16,4⟩,2⟩,
   ⟨672428146688,⟨84,0⟩,2⟩,
   ⟨672694341632,⟨4,0⟩,-2⟩,
   ⟨720859848704,⟨12,0⟩,4⟩,
   ⟨724345069568,⟨14,0⟩,2⟩,
   ⟨734317451264,⟨2,0⟩,-2⟩,
   ⟨815668139008,⟨16,4⟩,2⟩,
   ⟨815668139008,⟨84,0⟩,2⟩,
   ⟨818579861504,⟨4,0⟩,-2⟩,
   ⟨821009291264,⟨14,0⟩,2⟩,
   ⟨874416715264,⟨12,0⟩,4⟩,
   ⟨1015576592384,⟨4,0⟩,2⟩,
   ⟨1049537650688,⟨164,0⟩,2⟩,
   ⟨1145475923968,⟨12,4⟩,2⟩,
   ⟨1145475923968,⟨64,0⟩,2⟩,
   ⟨1166860607488,⟨14,0⟩,-2⟩,
   ⟨1226701930496,⟨3926,25⟩,2⟩,
   ⟨1231913734144,⟨4,0⟩,2⟩,
   ⟨1389484095488,⟨12,4⟩,2⟩,
   ⟨1389484095488,⟨64,0⟩,2⟩,
   ⟨1543311253504,⟨560,0⟩,2⟩,
   ⟨1599093587968,⟨560,12⟩,-2⟩,
   ⟨1753844580352,⟨16,12⟩,4⟩,
   ⟨1754538876928,⟨12,0⟩,-4⟩,
   ⟨1823351382016,⟨2,0⟩,2⟩,
   ⟨1911964368896,⟨4,0⟩,-2⟩,
   ⟨2127446853632,⟨16,12⟩,4⟩,
   ⟨2319249166336,⟨4,0⟩,-2⟩,
   ⟨2330882179072,⟨32,0⟩,2⟩,
   ⟨2452385005568,⟨2804,0⟩,2⟩,
   ⟨2541025427456,⟨2804,12⟩,-2⟩]

def part9b2a96 : List Term :=
  [⟨2786931113984,⟨64,16⟩,2⟩,
   ⟨2786931113984,⟨84,12⟩,2⟩,
   ⟨2788034379776,⟨12,4⟩,-2⟩,
   ⟨2788034379776,⟨64,0⟩,-2⟩,
   ⟨2897380278272,⟨14,0⟩,2⟩,
   ⟨2937269805056,⟨2,0⟩,-2⟩,
   ⟨3380600479744,⟨64,16⟩,2⟩,
   ⟨3380600479744,⟨84,12⟩,2⟩,
   ⟨3703867572224,⟨164,0⟩,2⟩,
   ⟨4667442429952,⟨14,0⟩,-2⟩,
   ⟨6978578975744,⟨4,0⟩,2⟩,
   ⟨8465149107904,⟨4,0⟩,2⟩,
   ⟨16985532126208,⟨4,0⟩,-2⟩,
   ⟨24627732365312,⟨4,0⟩,2⟩,
   ⟨27914315902976,⟨4,0⟩,2⟩,
   ⟨29873908052992,⟨4,0⟩,2⟩,
   ⟨33860596431616,⟨4,0⟩,2⟩,
   ⟨39673260654592,⟨4,0⟩,-2⟩,
   ⟨48124420201472,⟨4,0⟩,-2⟩,
   ⟨59942739165184,⟨4,0⟩,-2⟩,
   ⟨67942128504832,⟨4,0⟩,-2⟩,
   ⟨98510929461248,⟨4,0⟩,2⟩,
   ⟨119495632211968,⟨4,0⟩,2⟩,
   ⟨158693042618368,⟨4,0⟩,-2⟩,
   ⟨192497680805888,⟨4,0⟩,-2⟩,
   ⟨239770956660736,⟨4,0⟩,-2⟩]

def part9b2 : List Term :=
  part9b2a0 ++ part9b2a32 ++ part9b2a64 ++ part9b2a96

def part9b5a0 : List Term :=
  [⟨11522048,⟨4,0⟩,2⟩,
   ⟨11997184,⟨4,0⟩,2⟩,
   ⟨17641472,⟨16,0⟩,4⟩,
   ⟨28033024,⟨16,4⟩,2⟩,
   ⟨28033024,⟨84,0⟩,2⟩,
   ⟨109856768,⟨6,1⟩,2⟩,
   ⟨114386944,⟨6,1⟩,2⟩,
   ⟨152879104,⟨76,25⟩,-2⟩,
   ⟨179544064,⟨76,1⟩,2⟩,
   ⟨220430336,⟨6,1⟩,-2⟩,
   ⟨227560448,⟨4,0⟩,2⟩,
   ⟨236944384,⟨4,0⟩,2⟩,
   ⟨239082496,⟨4,0⟩,2⟩,
   ⟨246532096,⟨2,0⟩,2⟩,
   ⟨248941568,⟨4,0⟩,2⟩,
   ⟨256698368,⟨2,0⟩,2⟩,
   ⟨267280384,⟨33,6⟩,2⟩,
   ⟨267280384,⟨118,1⟩,2⟩,
   ⟨290931712,⟨4,0⟩,2⟩,
   ⟨348419072,⟨16,0⟩,4⟩,
   ⟨366060544,⟨16,0⟩,4⟩,
   ⟨391749632,⟨4,2⟩,2⟩,
   ⟨407904256,⟨4,2⟩,2⟩,
   ⟨419528704,⟨1308,1⟩,2⟩,
   ⟨456605696,⟨4,0⟩,-2⟩,
   ⟨553652224,⟨16,4⟩,2⟩,
   ⟨553652224,⟨84,0⟩,2⟩,
   ⟨581685248,⟨16,4⟩,2⟩,
   ⟨581685248,⟨84,0⟩,2⟩,
   ⟨599810048,⟨16,2⟩,2⟩,
   ⟨599810048,⟨50,0⟩,2⟩,
   ⟨623581184,⟨12,0⟩,4⟩]

def part9b5a32 : List Term :=
  [⟨797155328,⟨12,10⟩,4⟩,
   ⟨878526464,⟨4,0⟩,2⟩,
   ⟨953122816,⟨50,4⟩,2⟩,
   ⟨953122816,⟨84,2⟩,2⟩,
   ⟨990896128,⟨12,4⟩,2⟩,
   ⟨990896128,⟨64,0⟩,2⟩,
   ⟨1266712576,⟨54,12⟩,2⟩,
   ⟨1266712576,⟨64,10⟩,2⟩,
   ⟨1517166592,⟨16,12⟩,4⟩,
   ⟨1653948416,⟨4,0⟩,-2⟩,
   ⟨2410840064,⟨64,16⟩,2⟩,
   ⟨2410840064,⟨84,12⟩,2⟩,
   ⟨2773883392,⟨6,1⟩,2⟩,
   ⟨4721879296,⟨4,0⟩,2⟩,
   ⟨4916595968,⟨4,0⟩,2⟩,
   ⟨5115540992,⟨2,0⟩,2⟩,
   ⟨5326491136,⟨2,0⟩,2⟩,
   ⟨5565865984,⟨6,1⟩,-2⟩,
   ⟨5745901312,⟨4,0⟩,2⟩,
   ⟨6036833024,⟨4,0⟩,2⟩,
   ⟨6224935424,⟨2,0⟩,2⟩,
   ⟨7229695744,⟨16,0⟩,4⟩,
   ⟨8128804864,⟨4,2⟩,2⟩,
   ⟨8464013312,⟨4,2⟩,2⟩,
   ⟨9019867136,⟨1308,25⟩,2⟩,
   ⟨9447682048,⟨25,6⟩,2⟩,
   ⟨9474568192,⟨4,0⟩,-2⟩,
   ⟨9891678208,⟨4,2⟩,2⟩,
   ⟨11488283648,⟨16,4⟩,2⟩,
   ⟨11488283648,⟨84,0⟩,2⟩,
   ⟨11529293824,⟨4,0⟩,-2⟩,
   ⟨12315728384,⟨12,0⟩,4⟩]

def part9b5a64 : List Term :=
  [⟨12446058496,⟨16,2⟩,2⟩,
   ⟨12446058496,⟨50,0⟩,2⟩,
   ⟨15769542656,⟨6,1⟩,-2⟩,
   ⟨17350897664,⟨4,0⟩,2⟩,
   ⟨18797436928,⟨2,0⟩,2⟩,
   ⟨18887517184,⟨4,0⟩,2⟩,
   ⟨18957008896,⟨25,6⟩,-2⟩,
   ⟨19426026496,⟨10,0⟩,4⟩,
   ⟨19570198528,⟨12,4⟩,2⟩,
   ⟨19570198528,⟨64,0⟩,2⟩,
   ⟨19666383872,⟨4,0⟩,2⟩,
   ⟨19777298432,⟨50,4⟩,2⟩,
   ⟨19777298432,⟨84,2⟩,2⟩,
   ⟨21201760256,⟨12,2⟩,2⟩,
   ⟨21201760256,⟨38,0⟩,2⟩,
   ⟨21304266752,⟨4,0⟩,2⟩,
   ⟨22986113024,⟨118,25⟩,2⟩,
   ⟨24147332096,⟨4,0⟩,2⟩,
   ⟨24711815168,⟨12,0⟩,-4⟩,
   ⟨27103281152,⟨32,12⟩,2⟩,
   ⟨28918782976,⟨16,0⟩,4⟩,
   ⟨29869899776,⟨4,2⟩,2⟩,
   ⟨29964040192,⟨16,12⟩,4⟩,
   ⟨30868754432,⟨10,4⟩,2⟩,
   ⟨30868754432,⟨54,0⟩,2⟩,
   ⟨32665481216,⟨4,0⟩,-2⟩,
   ⟨33690468352,⟨38,4⟩,2⟩,
   ⟨33690468352,⟨64,2⟩,2⟩,
   ⟨34319429632,⟨4,0⟩,-2⟩,
   ⟨35388792832,⟨2,0⟩,-2⟩,
   ⟨36079468544,⟨1308,25⟩,2⟩,
   ⟨37898272768,⟨4,0⟩,-2⟩]

def part9b5a96 : List Term :=
  [⟨39268089856,⟨12,4⟩,-2⟩,
   ⟨39268089856,⟨64,0⟩,-2⟩,
   ⟨43068227584,⟨64,32⟩,2⟩,
   ⟨45391507456,⟨186,0⟩,4⟩,
   ⟨45953134592,⟨16,4⟩,2⟩,
   ⟨45953134592,⟨84,0⟩,2⟩,
   ⟨47032164352,⟨186,12⟩,-4⟩,
   ⟨47614091264,⟨64,16⟩,2⟩,
   ⟨47614091264,⟨84,12⟩,2⟩,
   ⟨51583664128,⟨38,16⟩,2⟩,
   ⟨51583664128,⟨50,12⟩,2⟩,
   ⟨56234246144,⟨4,2⟩,-2⟩,
   ⟨68555358208,⟨10,0⟩,4⟩,
   ⟨69403590656,⟨4,0⟩,2⟩,
   ⟨72128970752,⟨186,4⟩,2⟩,
   ⟨72128970752,⟨934,0⟩,2⟩,
   ⟨74736041984,⟨186,64⟩,-2⟩,
   ⟨74736041984,⟨934,12⟩,-2⟩,
   ⟨81968562176,⟨64,50⟩,2⟩,
   ⟨81968562176,⟨84,38⟩,2⟩,
   ⟨85217067008,⟨4,0⟩,2⟩,
   ⟨108937281536,⟨10,4⟩,2⟩,
   ⟨108937281536,⟨54,0⟩,2⟩,
   ⟨119227452224,⟨4,0⟩,2⟩,
   ⟨129167410048,⟨2,0⟩,2⟩,
   ⟨137277718528,⟨4,0⟩,-2⟩,
   ⟨205252322816,⟨4,2⟩,2⟩,
   ⟨239232846848,⟨4,0⟩,-2⟩,
   ⟨420759268352,⟨4,0⟩,2⟩,
   ⟨455837845504,⟨2,0⟩,2⟩,
   ⟨476909808896,⟨4,0⟩,4⟩,
   ⟨516669640192,⟨2,0⟩,2⟩]

def part9b5a128 : List Term :=
  [⟨660484900864,⟨32,0⟩,2⟩,
   ⟨677808735232,⟨4,0⟩,-2⟩,
   ⟨724345069568,⟨4,2⟩,2⟩,
   ⟨734317451264,⟨2,0⟩,-2⟩,
   ⟨821009291264,⟨4,2⟩,2⟩,
   ⟨844263931904,⟨4,0⟩,-2⟩,
   ⟨956931387392,⟨4,0⟩,-4⟩,
   ⟨1049537650688,⟨32,4⟩,2⟩,
   ⟨1166860607488,⟨4,2⟩,-2⟩,
   ⟨1543311253504,⟨560,0⟩,2⟩,
   ⟨1599093587968,⟨560,12⟩,-2⟩,
   ⟨1683037073408,⟨4,0⟩,4⟩,
   ⟨1823351382016,⟨2,0⟩,2⟩,
   ⟨2330882179072,⟨32,0⟩,2⟩,
   ⟨2452385005568,⟨560,4⟩,2⟩,
   ⟨2541025427456,⟨560,64⟩,-2⟩,
   ⟨2711234940928,⟨4,0⟩,-4⟩,
   ⟨2897380278272,⟨4,2⟩,2⟩,
   ⟨2937269805056,⟨2,0⟩,-2⟩,
   ⟨3377055727616,⟨4,0⟩,-4⟩,
   ⟨3703867572224,⟨32,4⟩,2⟩,
   ⟨4667442429952,⟨4,2⟩,-2⟩]

def part9b5 : List Term :=
  part9b5a0 ++ part9b5a32 ++ part9b5a64 ++ part9b5a96 ++ part9b5a128

def pieces9 : Fin 11 → List Term := ![part9b0, part9b1, part9b2, [], [], part9b5, [], [], [], [], []]

def pieces : Fin 12 → Fin 11 → List Term := ![pieces0, pieces1, fun _ => [], fun _ => [], fun _ => [], fun _ => [], pieces6, fun _ => [], fun _ => [], pieces9, fun _ => [], fun _ => []]

end BentFive

namespace BentFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part0b0_ok : owns (subpivot 0 0) part0b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part0b1_ok : owns (subpivot 0 1) part0b1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part0b4_ok : owns (subpivot 0 4) part0b4 = true := by decide +kernel

lemma pieces0_ok (i : Fin 11) : owns (subpivot 0 i) (pieces0 i) = true := by
  fin_cases i
  · exact part0b0_ok
  · exact part0b1_ok
  · rfl
  · rfl
  · exact part0b4_ok
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1b0_ok : owns (subpivot 1 0) part1b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1b1_ok : owns (subpivot 1 1) part1b1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1b4_ok : owns (subpivot 1 4) part1b4 = true := by decide +kernel

lemma pieces1_ok (i : Fin 11) : owns (subpivot 1 i) (pieces1 i) = true := by
  fin_cases i
  · exact part1b0_ok
  · exact part1b1_ok
  · rfl
  · rfl
  · exact part1b4_ok
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6b0_ok : owns (subpivot 6 0) part6b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6b1_ok : owns (subpivot 6 1) part6b1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6b2_ok : owns (subpivot 6 2) part6b2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6b5_ok : owns (subpivot 6 5) part6b5 = true := by decide +kernel

lemma pieces6_ok (i : Fin 11) : owns (subpivot 6 i) (pieces6 i) = true := by
  fin_cases i
  · exact part6b0_ok
  · exact part6b1_ok
  · exact part6b2_ok
  · rfl
  · rfl
  · exact part6b5_ok
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9b0_ok : owns (subpivot 9 0) part9b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9b1_ok : owns (subpivot 9 1) part9b1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9b2_ok : owns (subpivot 9 2) part9b2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9b5_ok : owns (subpivot 9 5) part9b5 = true := by decide +kernel

lemma pieces9_ok (i : Fin 11) : owns (subpivot 9 i) (pieces9 i) = true := by
  fin_cases i
  · exact part9b0_ok
  · exact part9b1_ok
  · exact part9b2_ok
  · rfl
  · rfl
  · exact part9b5_ok
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

lemma pieces_ok (j : Fin 12) (i : Fin 11) : owns (subpivot j i) (pieces j i) = true := by
  fin_cases j
  · exact pieces0_ok i
  · exact pieces1_ok i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact pieces6_ok i
  · rfl
  · rfl
  · exact pieces9_ok i
  · rfl
  · rfl

end BentFive

namespace BentFive

def chargesAll : Batch :=
  (.node (.node (.node (.node slice0 (.node slice1 slice2)) (.node slice3 (.node slice4 slice5))) (.node (.node slice6 (.node slice7 slice8)) (.node slice9 (.node slice10 slice11)))) (.node (.node (.node slice12 (.node slice13 slice14)) (.node slice15 (.node slice16 slice17))) (.node (.node slice18 (.node slice19 slice20)) (.node slice21 (.node slice22 slice23)))))

def chords : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 103936 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 40267264 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 121856 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 483207168 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 805345280 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 5404672 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 415744 ⟨4,0⟩ ⟨1,6⟩ 8])
    (.leaf [.split2 12888064 ⟨0,6⟩ ⟨9,0⟩ 8,
      .split2 17045504 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 19539968 ⟨4,6⟩ ⟨1,0⟩ 4,
      .split2 22034432 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 1771759616 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1079296 ⟨6,0⟩ ⟨32,0⟩ 4,
      .split2 3060312064 ⟨16,12⟩ ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.split2 3704588288 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 2729984 ⟨10,0⟩ ⟨6,12⟩ 4,
      .split2 161069056 ⟨16,12⟩ ⟨10,0⟩ 12,
      .split2 161069056 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 487424 ⟨0,6⟩ ⟨1,2⟩ 8,
      .split2 438194176 ⟨4,0⟩ ⟨1,230⟩ 4,
      .split2 15110144 ⟨0,6⟩ ⟨1,2⟩ 4])
    (.leaf [.split2 19984384 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 22908928 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 25833472 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 35753984 ⟨4,0⟩ ⟨25,6⟩ 4,
      .split2 5476347904 ⟨186,0⟩ ⟨2,12⟩ 4,
      .split2 5476347904 ⟨16,0⟩ ⟨230,12⟩ 4,
      .split2 9664143360 ⟨16,0⟩ ⟨10,12⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 36723744768 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 44455059456 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 32759808 ⟨10,0⟩ ⟨6,12⟩ 4,
      .split2 1932828672 ⟨16,0⟩ ⟨10,12⟩ 4,
      .split2 1932828672 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 35435192320 ⟨16,0⟩ ⟨10,12⟩ 4,
      .split2 21585920 ⟨6,0⟩ ⟨32,0⟩ 4])
    (.leaf [.split2 74091765760 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 54599680 ⟨10,0⟩ ⟨6,12⟩ 4,
      .split2 3221381120 ⟨16,0⟩ ⟨10,12⟩ 4,
      .split2 3221381120 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 31569534976 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 21618688 ⟨0,6⟩ ⟨9,0⟩ 8,
      .split2 670179328 ⟨0,6⟩ ⟨9,0⟩ 4]))
    (.branch
    (.leaf [.split2 886366208 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 1016078336 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 1145790464 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 2223397249024 ⟨4,0⟩ ⟨25,3926⟩ 4,
      .split2 1299472384 ⟨12,32⟩ ⟨1,6⟩ 4,
      .split2 41918464 ⟨12,6⟩ ⟨1,2⟩ 4,
      .split2 51552256 ⟨4,76⟩ ⟨1,0⟩ 4])
    (.leaf [.split2 51552256 ⟨4,6⟩ ⟨1,0⟩ 4,
      .split2 51552256 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 51552256 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 2113642496 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 2113642496 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 2422956032 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 2732269568 ⟨0,6⟩ ⟨9,0⟩ 8]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 68182016 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 3204554752 ⟨4,6⟩ ⟨1,0⟩ 4,
      .split2 78159872 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 88137728 ⟨4,0⟩ ⟨1,6⟩ 4,
      .split2 98115584 ⟨0,118⟩ ⟨9,0⟩ 4,
      .split2 98115584 ⟨16,6⟩ ⟨9,0⟩ 4,
      .split2 111419392 ⟨4,0⟩ ⟨1,6⟩ 4])
    (.leaf [.split2 134653730816 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 163001884672 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 120119296 ⟨10,0⟩ ⟨6,12⟩ 4,
      .split2 7087038464 ⟨16,0⟩ ⟨10,12⟩ 4,
      .split2 7087038464 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 82026496 ⟨6,0⟩ ⟨32,0⟩ 4,
      .split2 125198336 ⟨6,4⟩ ⟨32,0⟩ 4]))
    (.branch
    (.leaf [.split2 177004544 ⟨6,0⟩ ⟨32,0⟩ 4,
      .split2 228810752 ⟨6,0⟩ ⟨32,0⟩ 4,
      .split2 254713856 ⟨1308,0⟩ ⟨2,0⟩ 4,
      .split2 207478784 ⟨10,0⟩ ⟨6,12⟩ 4,
      .split2 12241248256 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 12241248256 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 14818353152 ⟨16,12⟩ ⟨10,0⟩ 8])
    (.leaf [.split2 14818353152 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 316678144 ⟨0,10⟩ ⟨64,6⟩ 4,
      .split2 18684010496 ⟨12,16⟩ ⟨4,10⟩ 4,
      .split2 18684010496 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 644276224 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 39300849664 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 109526958080 ⟨186,0⟩ ⟨2,12⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 109526958080 ⟨16,0⟩ ⟨230,12⟩ 4,
      .split2 1859207168 ⟨4,0⟩ ⟨25,6⟩ 4,
      .split2 1752776704 ⟨4,6⟩ ⟨1,32⟩ 4,
      .split2 1752776704 ⟨0,76⟩ ⟨9,2⟩ 4,
      .split2 71863844864 ⟨4,0⟩ ⟨1,230⟩ 4,
      .split2 92897165312 ⟨4,0⟩ ⟨1,230⟩ 4,
      .split2 103413825536 ⟨0,186⟩ ⟨9,20⟩ 4])
    (.leaf [.split2 60440576 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 2478063616 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 3203350528 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 79937536 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 3757064192 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 91635712 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 103333888 ⟨0,6⟩ ⟨1,2⟩ 4]))
    (.branch
    (.leaf [.split2 115032064 ⟨0,20⟩ ⟨1,16⟩ 4,
      .split2 115032064 ⟨16,20⟩ ⟨1,0⟩ 4,
      .split2 130629632 ⟨0,6⟩ ⟨1,2⟩ 4,
      .split2 4433494016 ⟨4,0⟩ ⟨25,6⟩ 8,
      .split2 261576146944 ⟨4,0⟩ ⟨25,1308⟩ 4,
      .split2 6721748992 ⟨4,0⟩ ⟨25,6⟩ 4,
      .split2 8437940224 ⟨4,0⟩ ⟨25,118⟩ 4])
    (.leaf [.split2 152879104 ⟨12,0⟩ ⟨1,76⟩ 4,
      .split2 9019867136 ⟨0,16⟩ ⟨25,10⟩ 4,
      .split2 9019867136 ⟨16,0⟩ ⟨21,12⟩ 4,
      .split2 416202440704 ⟨16,0⟩ ⟨32,12⟩ 4,
      .split2 416202440704 ⟨16,0⟩ ⟨230,12⟩ 4,
      .split2 503824007168 ⟨16,0⟩ ⟨32,12⟩ 4,
      .split2 635256356864 ⟨16,0⟩ ⟨230,64⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 21905391616 ⟨16,0⟩ ⟨32,12⟩ 4,
      .split2 21905391616 ⟨186,0⟩ ⟨2,12⟩ 4,
      .split2 21905391616 ⟨16,0⟩ ⟨230,12⟩ 4,
      .split2 21905391616 ⟨186,0⟩ ⟨20,12⟩ 4,
      .split2 889101189120 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 655196160 ⟨10,0⟩ ⟨6,12⟩ 4,
      .split2 38656573440 ⟨16,12⟩ ⟨10,0⟩ 8])
    (.leaf [.split2 2489745408 ⟨0,12⟩ ⟨76,0⟩ 4,
      .split2 146894979072 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 177820237824 ⟨16,0⟩ ⟨10,12⟩ 4,
      .split2 177820237824 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 3800137728 ⟨0,10⟩ ⟨64,6⟩ 4,
      .split2 224208125952 ⟨12,16⟩ ⟨4,10⟩ 4,
      .split2 224208125952 ⟨16,12⟩ ⟨54,0⟩ 4]))
    (.branch
    (.leaf [.split2 471610195968 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 3260037693440 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 2402385920 ⟨10,0⟩ ⟨6,12⟩ 4,
      .split2 141740769280 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 3540090880 ⟨6,0⟩ ⟨32,0⟩ 4,
      .split2 4576215040 ⟨6,0⟩ ⟨32,0⟩ 4,
      .split2 5094277120 ⟨1308,0⟩ ⟨2,0⟩ 4])
    (.leaf [.split2 296367063040 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 12885524480 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 2904397217792 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 2140307456 ⟨10,12⟩ ⟨6,0⟩ 4,
      .split2 126278139904 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 2680717312 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 109909409792 ⟨0,6⟩ ⟨9,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 142078017536 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 3545464832 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 166636847104 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 4064313344 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 4583161856 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 5102010368 ⟨4,0⟩ ⟨1,118⟩ 4,
      .split2 5102010368 ⟨4,6⟩ ⟨33,0⟩ 4])
    (.leaf [.split2 5793808384 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 8893588996096 ⟨4,0⟩ ⟨25,3926⟩ 12,
      .split2 8893588996096 ⟨0,186⟩ ⟨129,20⟩ 4,
      .split2 5197889536 ⟨12,0⟩ ⟨1,230⟩ 4,
      .split2 5197889536 ⟨12,32⟩ ⟨1,6⟩ 4,
      .split2 5197889536 ⟨12,6⟩ ⟨1,2⟩ 4,
      .split2 306675482624 ⟨0,16⟩ ⟨25,32⟩ 4]))
    (.branch
    (.leaf [.split2 7880671232 ⟨12,6⟩ ⟨1,2⟩ 4,
      .split2 9892757504 ⟨12,118⟩ ⟨1,2⟩ 4,
      .split2 8454569984 ⟨0,76⟩ ⟨9,0⟩ 4,
      .split2 8454569984 ⟨4,76⟩ ⟨21,0⟩ 4,
      .split2 397364789248 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 9691824128 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 10929078272 ⟨0,76⟩ ⟨9,0⟩ 4])
    (.leaf [.split2 10929078272 ⟨4,76⟩ ⟨21,0⟩ 4,
      .split2 12166332416 ⟨4,1308⟩ ⟨1,0⟩ 4,
      .split2 12166332416 ⟨0,118⟩ ⟨9,0⟩ 4,
      .split2 12166332416 ⟨16,6⟩ ⟨9,0⟩ 4,
      .split2 13816004608 ⟨0,6⟩ ⟨9,0⟩ 4,
      .split2 9129066496 ⟨10,12⟩ ⟨6,0⟩ 4,
      .split2 538614923264 ⟨16,12⟩ ⟨10,0⟩ 8]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 652007538688 ⟨16,0⟩ ⟨10,12⟩ 4,
      .split2 652007538688 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 13933838336 ⟨0,10⟩ ⟨64,6⟩ 4,
      .split2 822096461824 ⟨12,16⟩ ⟨4,10⟩ 4,
      .split2 822096461824 ⟨16,12⟩ ⟨54,0⟩ 4,
      .split2 1729237385216 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 13452345344 ⟨6,0⟩ ⟨32,0⟩ 4])
    (.leaf [.split2 17389617152 ⟨6,0⟩ ⟨32,0⟩ 4,
      .split2 19358253056 ⟨1308,0⟩ ⟨2,0⟩ 4,
      .split2 20532527104 ⟨6,4⟩ ⟨32,0⟩ 4,
      .split2 26542047232 ⟨6,4⟩ ⟨32,0⟩ 4,
      .split2 29546807296 ⟨6,4⟩ ⟨560,0⟩ 4,
      .split2 48964993024 ⟨0,12⟩ ⟨186,0⟩ 4,
      .split2 59273412608 ⟨0,12⟩ ⟨186,0⟩ 4]))
    (.branch
    (.leaf [.split2 74736041984 ⟨0,10⟩ ⟨64,16⟩ 4,
      .split2 74736041984 ⟨10,0⟩ ⟨84,12⟩ 4,
      .split2 157203398656 ⟨16,12⟩ ⟨10,0⟩ 8,
      .split2 10076480143360 ⟨16,0⟩ ⟨32,12⟩ 4,
      .split2 438107832320 ⟨186,0⟩ ⟨2,12⟩ 4,
      .split2 438107832320 ⟨6,12⟩ ⟨560,0⟩ 4,
      .split2 438107832320 ⟨16,0⟩ ⟨230,12⟩ 4])
    (.leaf [.split2 230541688832 ⟨4,0⟩ ⟨25,6⟩ 4,
      .split2 349530947584 ⟨4,0⟩ ⟨25,6⟩ 4,
      .split2 438772891648 ⟨4,0⟩ ⟨25,118⟩ 4,
      .split2 287455379456 ⟨4,6⟩ ⟨1,32⟩ 4,
      .split2 287455379456 ⟨0,10⟩ ⟨9,20⟩ 4,
      .split2 371588661248 ⟨4,6⟩ ⟨1,32⟩ 4,
      .split2 371588661248 ⟨0,10⟩ ⟨9,20⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 413655302144 ⟨4,6⟩ ⟨1,560⟩ 4,
      .split2 413655302144 ⟨0,186⟩ ⟨9,20⟩ 4,
      .split2 829827776512 ⟨0,16⟩ ⟨25,10⟩ 4,
      .split2 829827776512 ⟨0,12⟩ ⟨373,0⟩ 4,
      .split2 833496875008 ⟨4,0⟩ ⟨25,6⟩ 4,
      .split2 1046304587776 ⟨12,118⟩ ⟨9,10⟩ 4,
      .split2 1046304587776 ⟨4,0⟩ ⟨25,118⟩ 4])
    (.leaf [.split2 1046304587776 ⟨0,186⟩ ⟨129,0⟩ 4,
      .split2 1046304587776 ⟨16,12⟩ ⟨109,0⟩ 4,
      .split2 1664809762816 ⟨0,12⟩ ⟨560,0⟩ 4,
      .split2 1664809762816 ⟨1308,12⟩ ⟨2,0⟩ 4,
      .split2 1664809762816 ⟨16,0⟩ ⟨230,12⟩ 4,
      .split2 2015296028672 ⟨16,12⟩ ⟨32,0⟩ 4,
      .split2 2541025427456 ⟨16,12⟩ ⟨32,4⟩ 4]))
    (.branch
    (.leaf [.split2 2541025427456 ⟨6,64⟩ ⟨560,0⟩ 4,
      .split2 2541025427456 ⟨1308,64⟩ ⟨2,0⟩ 4,
      .split2 2541025427456 ⟨16,12⟩ ⟨164,0⟩ 4,
      .split2 5344915554304 ⟨16,0⟩ ⟨32,12⟩ 4,
      .split2 3556404756480 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 1886440783872 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 13040150773760 ⟨16,12⟩ ⟨10,0⟩ 4])
    (.leaf [.split2 11617588871168 ⟨16,12⟩ ⟨10,0⟩ 4,
      .split2 28214144401408 ⟨12,0⟩ ⟨1,560⟩ 4,
      .split2 35574355984384 ⟨4,0⟩ ⟨25,3926⟩ 4,
      .split2 35574355984384 ⟨0,16⟩ ⟨129,230⟩ 4,
      .split2 35574355984384 ⟨12,6⟩ ⟨9,560⟩ 4,
      .split2 35574355984384 ⟨12,16⟩ ⟨9,32⟩ 4,
      .split2 6916949540864 ⟨16,12⟩ ⟨10,0⟩ 4]))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem arithmetic : balance (groups pieces) chargesAll chords = true := by decide +kernel

end BentFive

namespace BentFive

theorem scalar {f : ℕ → ℝ} (hv : Valid f) (hl : law f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  apply using_second _ pieces_ok arithmetic hv hl g
  exact (combine (combine (combine (combine (cleared_ok check0) (combine (cleared_ok check1) (cleared_ok check2))) (combine (cleared_ok check3) (combine (cleared_ok check4) (cleared_ok check5)))) (combine (combine (cleared_ok check6) (combine (cleared_ok check7) (cleared_ok check8))) (combine (cleared_ok check9) (combine (cleared_ok check10) (cleared_ok check11))))) (combine (combine (combine (cleared_ok check12) (combine (cleared_ok check13) (cleared_ok check14))) (combine (cleared_ok check15) (combine (cleared_ok check16) (cleared_ok check17)))) (combine (combine (cleared_ok check18) (combine (cleared_ok check19) (cleared_ok check20))) (combine (cleared_ok check21) (combine (cleared_ok check22) (cleared_ok check23))))))

end BentFive

namespace BentFive

def par (v : Fin 19 → ℝ) : ℕ → ℝ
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
  | 67 => v 18
  | 71 => 1 + v 0 * (v 0 * v 1) + v 0 * (v 0 * v 4)
  | 73 => 1 + v 0 * (v 0 * v 2) + v 0 * (v 0 * v 7)
  | 79 => 1 + v 0 * (v 0 * v 5) + v 0 * (v 0 * v 10)
  | 83 => 1 + v 0 * (v 0 * v 11)
  | 89 => 1 + v 0 * (v 0 * v 8)
  | 97 => 1 + v 0 * (v 0 * v 10) + v 0 * (v 0 * v 14)
  | 101 => 1 + v 0 * (v 0 * v 12) + v 0 * (v 0 * v 15)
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

lemma a2 (v : Fin 19 → ℝ) : mag (par v) 2 = v 0 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a3 (v : Fin 19 → ℝ) : mag (par v) 3 = v 1 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a5 (v : Fin 19 → ℝ) : mag (par v) 5 = v 2 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a7 (v : Fin 19 → ℝ) : mag (par v) 7 = v 3 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a11 (v : Fin 19 → ℝ) : mag (par v) 11 = v 4 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a13 (v : Fin 19 → ℝ) : mag (par v) 13 = v 5 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a17 (v : Fin 19 → ℝ) : mag (par v) 17 = v 6 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a19 (v : Fin 19 → ℝ) : mag (par v) 19 = v 7 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a23 (v : Fin 19 → ℝ) : mag (par v) 23 = v 8 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a29 (v : Fin 19 → ℝ) : mag (par v) 29 = v 9 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a31 (v : Fin 19 → ℝ) : mag (par v) 31 = v 10 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a37 (v : Fin 19 → ℝ) : mag (par v) 37 = v 11 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a41 (v : Fin 19 → ℝ) : mag (par v) 41 = v 12 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a43 (v : Fin 19 → ℝ) : mag (par v) 43 = v 13 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a47 (v : Fin 19 → ℝ) : mag (par v) 47 = v 14 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a53 (v : Fin 19 → ℝ) : mag (par v) 53 = v 15 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a59 (v : Fin 19 → ℝ) : mag (par v) 59 = v 16 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a61 (v : Fin 19 → ℝ) : mag (par v) 61 = v 17 := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl
lemma a67 (v : Fin 19 → ℝ) : mag (par v) 67 = v 18 := by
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
lemma e12 (v : Fin 19 → ℝ) : mag (par v) 12 = v 0 * (v 0 * v 1) := by
  rw [show 12 = 2*(2*3) by rfl, mag_mul,mag_mul,a2,a3]
lemma e20 (v : Fin 19 → ℝ) : mag (par v) 20 = v 0 * (v 0 * v 2) := by
  rw [show 20 = 2*(2*5) by rfl, mag_mul,mag_mul,a2,a5]
lemma e28 (v : Fin 19 → ℝ) : mag (par v) 28 = v 0 * (v 0 * v 3) := by
  rw [show 28 = 2*(2*7) by rfl, mag_mul,mag_mul,a2,a7]
lemma e44 (v : Fin 19 → ℝ) : mag (par v) 44 = v 0 * (v 0 * v 4) := by
  rw [show 44 = 2*(2*11) by rfl, mag_mul,mag_mul,a2,a11]
lemma e52 (v : Fin 19 → ℝ) : mag (par v) 52 = v 0 * (v 0 * v 5) := by
  rw [show 52 = 2*(2*13) by rfl, mag_mul,mag_mul,a2,a13]
lemma e68 (v : Fin 19 → ℝ) : mag (par v) 68 = v 0 * (v 0 * v 6) := by
  rw [show 68 = 2*(2*17) by rfl, mag_mul,mag_mul,a2,a17]
lemma e76 (v : Fin 19 → ℝ) : mag (par v) 76 = v 0 * (v 0 * v 7) := by
  rw [show 76 = 2*(2*19) by rfl, mag_mul,mag_mul,a2,a19]
lemma e92 (v : Fin 19 → ℝ) : mag (par v) 92 = v 0 * (v 0 * v 8) := by
  rw [show 92 = 2*(2*23) by rfl, mag_mul,mag_mul,a2,a23]
lemma e116 (v : Fin 19 → ℝ) : mag (par v) 116 = v 0 * (v 0 * v 9) := by
  rw [show 116 = 2*(2*29) by rfl, mag_mul,mag_mul,a2,a29]
lemma e124 (v : Fin 19 → ℝ) : mag (par v) 124 = v 0 * (v 0 * v 10) := by
  rw [show 124 = 2*(2*31) by rfl, mag_mul,mag_mul,a2,a31]
lemma e148 (v : Fin 19 → ℝ) : mag (par v) 148 = v 0 * (v 0 * v 11) := by
  rw [show 148 = 2*(2*37) by rfl, mag_mul,mag_mul,a2,a37]
lemma e164 (v : Fin 19 → ℝ) : mag (par v) 164 = v 0 * (v 0 * v 12) := by
  rw [show 164 = 2*(2*41) by rfl, mag_mul,mag_mul,a2,a41]
lemma e172 (v : Fin 19 → ℝ) : mag (par v) 172 = v 0 * (v 0 * v 13) := by
  rw [show 172 = 2*(2*43) by rfl, mag_mul,mag_mul,a2,a43]
lemma e188 (v : Fin 19 → ℝ) : mag (par v) 188 = v 0 * (v 0 * v 14) := by
  rw [show 188 = 2*(2*47) by rfl, mag_mul,mag_mul,a2,a47]
lemma e212 (v : Fin 19 → ℝ) : mag (par v) 212 = v 0 * (v 0 * v 15) := by
  rw [show 212 = 2*(2*53) by rfl, mag_mul,mag_mul,a2,a53]
lemma e236 (v : Fin 19 → ℝ) : mag (par v) 236 = v 0 * (v 0 * v 16) := by
  rw [show 236 = 2*(2*59) by rfl, mag_mul,mag_mul,a2,a59]

theorem admissible (v : Fin 19 → ℝ) (hp : ∀ i, 0 ≤ v i) (hu : ∀ i, i ≠ 0 → v i ≤ 1)
    (hs : v 9 ≤ 1/2)
    (ht : v 16 ≤ 1/2)
    (hsq1 : (v 3)^2 ≤ v 1)
    (hsq2 : (v 3)^2 ≤ v 2)
    (hsq4 : (v 6)^2 ≤ v 4)
    (hsq5 : (v 6)^2 ≤ v 5)
    (hsq7 : (v 9)^2 ≤ v 7)
    (hsq8 : (v 9)^2 ≤ v 8)
    (hsq11 : (v 13)^2 ≤ v 11)
    (hsq12 : (v 13)^2 ≤ v 12)
    (hsq14 : (v 16)^2 ≤ v 14)
    (hsq15 : (v 16)^2 ≤ v 15)
    (he : v 7 * v 8 = v 17 + (v 9)^2)
    (hf : v 14 * v 15 = v 18 + (v 16)^2)
    : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact le_rfl | repeat' first | apply add_nonneg | apply mul_nonneg | apply hp | exact zero_le_one
  · intro i
    rcases i with _|i
    · change mag (par v) (19*23) = mag (par v) 61 + mag (par v) (29*29)
      rw [mag_mul,mag_mul,a19,a23,a29,a61,← sq,he]
    · change mag (par v) (47*53) = mag (par v) 67 + mag (par v) (59*59)
      rw [mag_mul,mag_mul,a47,a53,a59,a67,← sq,hf]
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · change ((1:ℕ):ℝ) * mag (par v) (5) ≤ mag (par v) 1
      simpa [mag_one,a5] using hu 2 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (7) ≤ mag (par v) 1
      simpa [mag_one,a7] using hu 3 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (13) ≤ mag (par v) 1
      simpa [mag_one,a13] using hu 5 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (17) ≤ mag (par v) 1
      simpa [mag_one,a17] using hu 6 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (19) ≤ mag (par v) 1
      simpa [mag_one,a19] using hu 7 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (23) ≤ mag (par v) 1
      simpa [mag_one,a23] using hu 8 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (29) ≤ mag (par v) 1
      rw [mag_one,a29]; push_cast; linarith only [hs]
    · change ((1:ℕ):ℝ) * mag (par v) (31) ≤ mag (par v) 1
      simpa [mag_one,a31] using hu 10 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (41) ≤ mag (par v) 1
      simpa [mag_one,a41] using hu 12 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (43) ≤ mag (par v) 1
      simpa [mag_one,a43] using hu 13 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (47) ≤ mag (par v) 1
      simpa [mag_one,a47] using hu 14 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (53) ≤ mag (par v) 1
      simpa [mag_one,a53] using hu 15 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (59) ≤ mag (par v) 1
      rw [mag_one,a59]; push_cast; linarith only [ht]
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
    · change ((1:ℕ):ℝ) * mag (par v) (43*43) ≤ mag (par v) (37)
      rw [mag_mul,a43,a37,Nat.cast_one,one_mul,← sq]
      exact hsq11
    · change ((1:ℕ):ℝ) * mag (par v) (43*43) ≤ mag (par v) (41)
      rw [mag_mul,a43,a41,Nat.cast_one,one_mul,← sq]
      exact hsq12
    · change ((1:ℕ):ℝ) * mag (par v) (59*59) ≤ mag (par v) (47)
      rw [mag_mul,a59,a47,Nat.cast_one,one_mul,← sq]
      exact hsq14
    · change ((1:ℕ):ℝ) * mag (par v) (59*59) ≤ mag (par v) (53)
      rw [mag_mul,a59,a53,Nat.cast_one,one_mul,← sq]
      exact hsq15
    · change ((1:ℕ):ℝ) * mag (par v) (29*29) ≤ mag (par v) (19*23)
      rw [mag_mul,mag_mul,a29,a19,a23,Nat.cast_one,one_mul,← sq,he]
      exact le_add_of_nonneg_left (hp 17)
    · change ((1:ℕ):ℝ) * mag (par v) (59*59) ≤ mag (par v) (47*53)
      rw [mag_mul,mag_mul,a59,a47,a53,Nat.cast_one,one_mul,← sq,hf]
      exact le_add_of_nonneg_left (hp 18)

lemma a71 (v : Fin 19 → ℝ) : mag (par v) 71 = 1 + v 0 * (v 0 * v 1) + v 0 * (v 0 * v 4) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a73 (v : Fin 19 → ℝ) : mag (par v) 73 = 1 + v 0 * (v 0 * v 2) + v 0 * (v 0 * v 7) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a79 (v : Fin 19 → ℝ) : mag (par v) 79 = 1 + v 0 * (v 0 * v 5) + v 0 * (v 0 * v 10) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a83 (v : Fin 19 → ℝ) : mag (par v) 83 = 1 + v 0 * (v 0 * v 11) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a89 (v : Fin 19 → ℝ) : mag (par v) 89 = 1 + v 0 * (v 0 * v 8) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a97 (v : Fin 19 → ℝ) : mag (par v) 97 = 1 + v 0 * (v 0 * v 10) + v 0 * (v 0 * v 14) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a101 (v : Fin 19 → ℝ) : mag (par v) 101 = 1 + v 0 * (v 0 * v 12) + v 0 * (v 0 * v 15) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma diagonal_law (v : Fin 19 → ℝ) : law (par v) := by
  intro d
  unfold diag
  split
  · simp only [cost,mag_one,a71,e12,e44,add_zero,add_assoc]
  · simp only [cost,mag_one,a73,e20,e76,add_zero,add_assoc]
  · simp only [cost,mag_one,a79,e52,e124,add_zero,add_assoc]
  · simp only [cost,mag_one,a83,e148,add_zero]
  · simp only [cost,mag_one,a89,e92,add_zero]
  · simp only [cost,mag_one,a97,e124,e188,add_zero,add_assoc]
  · simp only [cost,mag_one,a101,e164,e212,add_zero,add_assoc]
  · simp [cost]

end BentFive

namespace BentFive
open Matrix
open scoped Matrix

def originalMatrix (v : Fin 19 → ℝ) (φ : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I
  let x:=I*(v 0:ℂ)
  let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ)
  let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I)
  let p i j s:=d i*E j s
  let y j s:=x*E j s
  !![1,x,0,0,0,0,x,0,0,x,0,0;
    x,1,x,0,0,x,0,0,0,0,0,0;
    0,x,1,x,0,0,0,x,0,0,0,0;
    0,0,x,1,x,0,0,0,x,0,0,0;
    0,0,0,x,1,0,0,0,0,0,x,x;
    0,x,0,0,0,1+d 1+d 4,-(I*(p 3 0 (1))),-(I*(p 6 1 (1))),0,0,0,0;
    x,0,0,0,0,-(I*(p 3 0 (-1))),1+d 2+d 7,0,0,-(p 9 2 (1)),0,0;
    0,0,x,0,0,-(I*(p 6 1 (-1))),0,1+d 5+d 10,0,0,p 10 4 (1),0;
    0,0,0,x,0,0,0,0,1+d 11,y 3 (1),0,-(I*(p 13 5 (1)));
    x,0,0,0,0,0,-(p 9 2 (-1)),0,y 3 (-1),1+d 8,0,0;
    0,0,0,0,x,0,0,p 10 4 (-1),0,0,1+d 10+d 14,-(p 16 6 (1));
    0,0,0,0,x,0,0,0,-(I*(p 13 5 (-1))),0,-(p 16 6 (-1)),1+d 12+d 15])
  M φ

def lhs : Fin 12 → ℂ := ![1,Complex.I,1,Complex.I,1,1,Complex.I,Complex.I,1,Complex.I,Complex.I,Complex.I]
def rhs : Fin 12 → ℂ := ![1,(-Complex.I),1,(-Complex.I),1,1,(-Complex.I),(-Complex.I),1,(-Complex.I),(-Complex.I),(-Complex.I)]

lemma inverse : (diagonal lhs)*(diagonal rhs) = 1 := by
  rw [diagonal_mul_diagonal]
  suffices h : (fun i => lhs i * rhs i) = fun _ => (1:ℂ) by
    rw [h,diagonal_one]
  funext i
  fin_cases i <;> norm_num [lhs,rhs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
lemma entries (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) :
    (Matrix.of fun i j => entryVal (par v) (phaseAt θ) (pathTable i j)) =
    (diagonal lhs) * (originalMatrix v θ * diagonal rhs) := by
  ext i j : 1
  rw [of_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((1)*1)
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((1)*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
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
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((1)*1)
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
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
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((1)*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((1)*1)
    norm_num [entryVal,eval,wave,ang,arg_one,mag_one]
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
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨71,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 1:ℝ):ℂ) + (((v 0)^2*v 4:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a71] <;> ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨1,0⟩,-1⟩] = 1*((-(Complex.I*((((v 0)^2*v 3:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 0:ℝ):ℂ)*Complex.I))))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e28,z2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨68,⟨2,0⟩,-1⟩] = 1*((-(Complex.I*((((v 0)^2*v 6:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e68,z3] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨0,1⟩,1⟩] = Complex.I*((-(Complex.I*((((v 0)^2*v 3:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 0:ℝ):ℂ)*Complex.I))))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e28,z2] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨73,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 2:ℝ):ℂ) + (((v 0)^2*v 7:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a73] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨116,⟨4,0⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 9:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e116,z5] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨68,⟨0,2⟩,1⟩] = Complex.I*((-(Complex.I*((((v 0)^2*v 6:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e68,z3] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨79,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 5:ℝ):ℂ) + (((v 0)^2*v 10:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a79] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨10,0⟩,1⟩] = Complex.I*(((((v 0)^2*v 10:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e124,z11] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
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
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨83,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 11:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a83] <;> ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨6,0⟩,1⟩] = 1*(((Complex.I*(v 0:ℂ))*Complex.exp (((((1:ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2,z7] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨172,⟨12,0⟩,-1⟩] = 1*((-(Complex.I*((((v 0)^2*v 13:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e172,z13] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change entryVal (par v) (phaseAt θ) [⟨116,⟨0,4⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 9:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e116,z5] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,6⟩,-1⟩] = Complex.I*(((Complex.I*(v 0:ℂ))*Complex.exp (((((-1:ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2,z7] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨89,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 8:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a89] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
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
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨0,10⟩,1⟩] = Complex.I*(((((v 0)^2*v 10:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e124,z11] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨97,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 10:ℝ):ℂ) + (((v 0)^2*v 14:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a97] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨236,⟨16,0⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 16:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e236,z17] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*1)
    simp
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
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨172,⟨0,12⟩,1⟩] = Complex.I*((-(Complex.I*((((v 0)^2*v 13:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e172,z13] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨236,⟨0,16⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 16:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e236,z17] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨101,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 12:ℝ):ℂ) + (((v 0)^2*v 15:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a101] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma determinant (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) :
    value (par v) (phaseAt θ) target = (originalMatrix v θ).det := by
  rw [target,value_det,entries,det_mul,det_mul,mul_left_comm]
  have h := congrArg Matrix.det inverse
  rw [det_mul,det_one] at h
  rw [h,mul_one]

end BentFive

open BentFive

def PathComponent : Prop :=
  ∀ (v : Fin 19 → ℝ) (φ : Fin 7 → ℝ),
  (∀ i, 0 ≤ v i) →
  (∀ z ∈ ({(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(11,13),(12,13),(14,16),(15,16)} : Finset (Fin 19 × Fin 19)), (v z.2)^2 ≤ v z.1) →
  (∀ i, i ≠ 0 → v i ≤ if i ∈ ({9,16} : Finset (Fin 19)) then 1/2 else 1) →
  v 7 * v 8 = v 17 + (v 9)^2 →
  v 14 * v 15 = v 18 + (v 16)^2 →
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I
  let x:=I*(v 0:ℂ)
  let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ)
  let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I)
  let p i j s:=d i*E j s
  let y j s:=x*E j s
  !![1,x,0,0,0,0,x,0,0,x,0,0;
    x,1,x,0,0,x,0,0,0,0,0,0;
    0,x,1,x,0,0,0,x,0,0,0,0;
    0,0,x,1,x,0,0,0,x,0,0,0;
    0,0,0,x,1,0,0,0,0,0,x,x;
    0,x,0,0,0,1+d 1+d 4,-(I*(p 3 0 (1))),-(I*(p 6 1 (1))),0,0,0,0;
    x,0,0,0,0,-(I*(p 3 0 (-1))),1+d 2+d 7,0,0,-(p 9 2 (1)),0,0;
    0,0,x,0,0,-(I*(p 6 1 (-1))),0,1+d 5+d 10,0,0,p 10 4 (1),0;
    0,0,0,x,0,0,0,0,1+d 11,y 3 (1),0,-(I*(p 13 5 (1)));
    x,0,0,0,0,0,-(p 9 2 (-1)),0,y 3 (-1),1+d 8,0,0;
    0,0,0,0,x,0,0,p 10 4 (-1),0,0,1+d 10+d 14,-(p 16 6 (1));
    0,0,0,0,x,0,0,0,-(I*(p 13 5 (-1))),0,-(p 16 6 (-1)),1+d 12+d 15])
  (M φ).det.re ≤ (M 0).det.re

theorem path_solution : PathComponent := by
  intro v φ hp hs hcap he hf
  have hu (i : Fin 19) (hi : i ≠ 0) : v i ≤ 1 := by
    refine le_trans (hcap i hi) ?_
    split <;> norm_num
  have h9 : v 9 ≤ 1/2 := by
    simpa using hcap 9 (by decide)
  have h16 : v 16 ≤ 1/2 := by
    simpa using hcap 16 (by decide)
  have hv := admissible v hp hu h9 h16
    (hs (1,3) (by decide)) (hs (2,3) (by decide))
    (hs (4,6) (by decide)) (hs (5,6) (by decide))
    (hs (7,9) (by decide)) (hs (8,9) (by decide))
    (hs (11,13) (by decide)) (hs (12,13) (by decide))
    (hs (14,16) (by decide)) (hs (15,16) (by decide)) he hf
  have h := scalar hv (diagonal_law v) (phaseAt φ)
  rw [← phase_zero,determinant v φ,determinant v 0] at h
  exact h

end

noncomputable section
namespace CompareBent
open Matrix
open scoped Matrix

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
def target (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  M θ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
def labels : Equiv.Perm (Fin 12) where
  toFun := ![4,2,3,0,1,11,10,9,8,7,6,5]
  invFun := ![3,4,1,2,0,11,10,9,8,7,6,5]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

def slot : Fin 19 → Fin 19 := ![0,15,14,16,12,11,13,9,8,10,7,5,4,6,2,1,3,18,17]
def loads (v : Fin 19 → ℝ) (j : Fin 19) : ℝ := v (slot j)
def shift (φ : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![-φ 6,-φ 5,-φ 4,-φ 3,-φ 2,-φ 1,-φ 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma shift_zero : shift 0 = 0 := by
  funext i
  fin_cases i <;> simp [shift]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma ent (v : Fin 19 → ℝ) (φ : Fin 7 → ℝ) :
    BentFive.originalMatrix (loads v) (shift φ) =
    (target v φ).submatrix labels labels := by
  ext i j : 1
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 1 + (((v 0)^2 * v 15 : ℝ) : ℂ) + (((v 0)^2 * v 12 : ℝ) : ℂ) = 1 + (((v 0)^2 * v 12 : ℝ) : ℂ) + (((v 0)^2 * v 15 : ℝ) : ℂ)
    exact add_right_comm _ _ _
  · change -(Complex.I*((((v 0)^2 * v 16 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 6) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 16 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 6) : ℝ):ℂ)*Complex.I)))
    norm_num
  · change -(Complex.I*((((v 0)^2 * v 13 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 5) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 13 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 5) : ℝ):ℂ)*Complex.I)))
    norm_num
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change -(Complex.I*((((v 0)^2 * v 16 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 6) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 16 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 6) : ℝ):ℂ)*Complex.I)))
    norm_num
  · change 1 + (((v 0)^2 * v 14 : ℝ) : ℂ) + (((v 0)^2 * v 9 : ℝ) : ℂ) = 1 + (((v 0)^2 * v 9 : ℝ) : ℂ) + (((v 0)^2 * v 14 : ℝ) : ℂ)
    exact add_right_comm _ _ _
  · rfl
  · rfl
  · change -((((v 0)^2 * v 10 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 4) : ℝ):ℂ)*Complex.I)) = -((((v 0)^2 * v 10 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 4) : ℝ):ℂ)*Complex.I))
    norm_num
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change -(Complex.I*((((v 0)^2 * v 13 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 5) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 13 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 5) : ℝ):ℂ)*Complex.I)))
    norm_num
  · rfl
  · change 1 + (((v 0)^2 * v 11 : ℝ) : ℂ) + (((v 0)^2 * v 7 : ℝ) : ℂ) = 1 + (((v 0)^2 * v 7 : ℝ) : ℂ) + (((v 0)^2 * v 11 : ℝ) : ℂ)
    exact add_right_comm _ _ _
  · rfl
  · rfl
  · change ((((v 0)^2 * v 7 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 2) : ℝ):ℂ)*Complex.I)) = ((((v 0)^2 * v 7 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 2) : ℝ):ℂ)*Complex.I))
    norm_num
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change (Complex.I*(v 0:ℂ))*Complex.exp (((((1:ℤ):ℝ)*(-φ 3) : ℝ):ℂ)*Complex.I) = (Complex.I*(v 0:ℂ))*Complex.exp (((((-1:ℤ):ℝ)*(φ 3) : ℝ):ℂ)*Complex.I)
    norm_num
  · rfl
  · change -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 1) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 1) : ℝ):ℂ)*Complex.I)))
    norm_num
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change -((((v 0)^2 * v 10 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 4) : ℝ):ℂ)*Complex.I)) = -((((v 0)^2 * v 10 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 4) : ℝ):ℂ)*Complex.I))
    norm_num
  · rfl
  · change (Complex.I*(v 0:ℂ))*Complex.exp (((((-1:ℤ):ℝ)*(-φ 3) : ℝ):ℂ)*Complex.I) = (Complex.I*(v 0:ℂ))*Complex.exp (((((1:ℤ):ℝ)*(φ 3) : ℝ):ℂ)*Complex.I)
    norm_num
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change ((((v 0)^2 * v 7 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 2) : ℝ):ℂ)*Complex.I)) = ((((v 0)^2 * v 7 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 2) : ℝ):ℂ)*Complex.I))
    norm_num
  · rfl
  · rfl
  · change 1 + (((v 0)^2 * v 7 : ℝ) : ℂ) + (((v 0)^2 * v 2 : ℝ) : ℂ) = 1 + (((v 0)^2 * v 2 : ℝ) : ℂ) + (((v 0)^2 * v 7 : ℝ) : ℂ)
    exact add_right_comm _ _ _
  · change -((((v 0)^2 * v 3 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 0) : ℝ):ℂ)*Complex.I)) = -((((v 0)^2 * v 3 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 0) : ℝ):ℂ)*Complex.I))
    norm_num
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 1) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 1) : ℝ):ℂ)*Complex.I)))
    norm_num
  · rfl
  · change -((((v 0)^2 * v 3 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 0) : ℝ):ℂ)*Complex.I)) = -((((v 0)^2 * v 3 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 0) : ℝ):ℂ)*Complex.I))
    norm_num
  · change 1 + (((v 0)^2 * v 4 : ℝ) : ℂ) + (((v 0)^2 * v 1 : ℝ) : ℂ) = 1 + (((v 0)^2 * v 1 : ℝ) : ℂ) + (((v 0)^2 * v 4 : ℝ) : ℂ)
    exact add_right_comm _ _ _

lemma align (v : Fin 19 → ℝ) (φ : Fin 7 → ℝ) :
    (BentFive.originalMatrix (loads v) (shift φ)).det = (target v φ).det := by
  rw [ent, det_submatrix_equiv_self]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem moved :
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=10 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 17+(v 3)^2→v 8*v 9=v 18+(v 10)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0;(M φ).det.re≤(M 0).det.re := by
  intro v φ hp hs hc he hf
  have hdiv (i : Fin 19) (h : i ≠ 0) : v i ≤ 1 := by
    refine le_trans (hc i h) ?_
    split <;> norm_num
  have pos : ∀ i, 0 ≤ loads v i := fun i => hp _
  have sq : ∀ z ∈ ({(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(11,13),(12,13),(14,16),(15,16)} : Finset (Fin 19 × Fin 19)), (loads v z.2)^2 ≤ loads v z.1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hs (15,16) (by decide)
    · exact hs (14,16) (by decide)
    · exact hs (12,13) (by decide)
    · exact hs (11,13) (by decide)
    · exact hs (9,10) (by decide)
    · exact hs (8,10) (by decide)
    · exact hs (5,6) (by decide)
    · exact hs (4,6) (by decide)
    · exact hs (2,3) (by decide)
    · exact hs (1,3) (by decide)
  have bounds : ∀ i, i ≠ 0 → loads v i ≤ if i ∈ ({9,16} : Finset (Fin 19)) then 1/2 else 1 := by
    intro i hi
    split
    · rename_i hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · change v 10 ≤ 1/2
        have h := hc 10 (by decide)
        norm_num at h
        exact h
      · change v 3 ≤ 1/2
        have h := hc 3 (by decide)
        norm_num at h
        exact h
    · have nz : ∀ i : Fin 19, i ≠ 0 → slot i ≠ 0 := by decide
      exact hdiv _ (nz i hi)
  have e0 : loads v 7 * loads v 8 = loads v 17 + (loads v 9)^2 := by
    change v 9 * v 8 = v 18 + (v 10)^2
    rw [mul_comm]; exact hf
  have e1 : loads v 14 * loads v 15 = loads v 18 + (loads v 16)^2 := by
    change v 2 * v 1 = v 17 + (v 3)^2
    rw [mul_comm]; exact he
  have h := path_solution (loads v) (shift φ) pos sq bounds e0 e1
  change (BentFive.originalMatrix (loads v) (shift φ)).det.re ≤
    (BentFive.originalMatrix (loads v) 0).det.re at h
  rw [← shift_zero, align, align] at h
  exact h

end CompareBent
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := CompareBent.moved
