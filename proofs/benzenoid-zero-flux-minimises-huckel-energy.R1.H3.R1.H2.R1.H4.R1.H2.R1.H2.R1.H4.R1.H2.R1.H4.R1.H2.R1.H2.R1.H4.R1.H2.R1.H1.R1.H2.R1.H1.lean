import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- Credit: @damred for the weighted reduction and matrix formulation
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420968
-- Source: https://github.com/bigdog69-lab/open-math-agents/tree/4a12cd86e1419094df548bfc1e4fed6e57c8cf44/research/chemistry/benzenoid/five-paths
/- This proves the straight case for the indexing in this step.
   The vertex permutation, directed phases and load relabeling are
   checked explicitly at the end. The seven phases are independent. -/

namespace StraightDetProof

/-
The local seven-phase determinant inequality for the straight path of five full vertices.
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

namespace StraightFive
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

end StraightFive

namespace StraightFive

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

end StraightFive

namespace StraightFive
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

end StraightFive

namespace StraightFive

def pathTable : Fin 12 → Fin 12 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], []],
    ![[], [⟨2,⟨0,0⟩,1⟩], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], [], [], [], [], [⟨2,⟨0,0⟩,1⟩], []],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,-1⟩], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], []],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [⟨1,⟨0,0⟩,1⟩], [], [], [], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨2,⟨0,0⟩,1⟩]],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [], [⟨71,⟨0,0⟩,1⟩], [⟨44,⟨2,0⟩,1⟩], [⟨28,⟨1,0⟩,-1⟩], [], [], [], []],
    ![[], [], [], [⟨2,⟨0,0⟩,1⟩], [], [⟨44,⟨0,2⟩,1⟩], [⟨73,⟨0,0⟩,1⟩], [], [⟨76,⟨4,0⟩,-1⟩], [], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [⟨28,⟨0,1⟩,1⟩], [], [⟨79,⟨0,0⟩,1⟩], [], [⟨124,⟨6,0⟩,-1⟩], [], []],
    ![[], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [⟨76,⟨0,4⟩,1⟩], [], [⟨83,⟨0,0⟩,1⟩], [], [], [⟨212,⟨16,0⟩,-1⟩]],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], [], [⟨124,⟨0,6⟩,-1⟩], [], [⟨89,⟨0,0⟩,1⟩], [⟨148,⟨10,0⟩,1⟩], []],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [], [], [⟨148,⟨0,10⟩,1⟩], [⟨97,⟨0,0⟩,1⟩], [⟨164,⟨12,0⟩,1⟩]],
    ![[], [], [], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [⟨212,⟨0,16⟩,-1⟩], [], [⟨164,⟨0,12⟩,1⟩], [⟨101,⟨0,0⟩,1⟩]]]

def target : Expr := unfoldDet 12 pathTable
def factor : Term := ⟨1,nilNote,2⟩
def original : List Term := tabulate target factor

end StraightFive

namespace StraightFive

def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (667,59,961)
  | _ => (2021,61,2809)

def bound : ℕ → ℕ × ℕ × ℕ
  | 0 => (7,1,1)
  | 1 => (11,1,1)
  | 2 => (13,1,1)
  | 3 => (19,1,1)
  | 4 => (23,1,1)
  | 5 => (29,1,1)
  | 6 => (31,1,2)
  | 7 => (37,1,1)
  | 8 => (41,1,1)
  | 9 => (43,1,1)
  | 10 => (47,1,1)
  | 11 => (53,1,2)
  | 12 => (49,3,1)
  | 13 => (49,5,1)
  | 14 => (361,13,1)
  | 15 => (361,17,1)
  | 16 => (961,23,1)
  | 17 => (961,29,1)
  | 18 => (2809,43,1)
  | 19 => (961,667,1)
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

end StraightFive

namespace StraightFive

def diag : ℕ → List ℕ
  | 71 => [1,12,44]
  | 73 => [1,44,52]
  | 79 => [1,20,92]
  | 83 => [1,68,172]
  | 89 => [1,116,148]
  | 97 => [1,148,164]
  | 101 => [1,164,188]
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

end StraightFive

namespace StraightFive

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

end StraightFive

namespace StraightFive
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

end StraightFive

namespace StraightFive

def slice0 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨126976,[83],⟨6,0⟩,4⟩,
     ⟨126976,[101],⟨6,0⟩,4⟩,
     ⟨180877312,[],⟨6,0⟩,-8⟩,
     ⟨183353344,[],⟨6,0⟩,4⟩])
    (.leaf [⟨31744,[71,83],⟨6,0⟩,4⟩,
     ⟨31744,[73,83],⟨6,0⟩,4⟩,
     ⟨31744,[71,101],⟨6,0⟩,4⟩,
     ⟨31744,[73,101],⟨6,0⟩,4⟩]))
    (.node
    (.leaf [⟨31744,[83,97],⟨6,0⟩,4⟩,
     ⟨31744,[83,101],⟨6,0⟩,4⟩,
     ⟨31744,[97,101],⟨6,0⟩,4⟩,
     ⟨723509248,[],⟨6,0⟩,-24⟩])
    (.leaf [⟨853786624,[],⟨6,0⟩,-4⟩,
     ⟨855056384,[],⟨6,0⟩,-8⟩,
     ⟨1118150656,[],⟨6,0⟩,-8⟩,
     ⟨15364096,[83],⟨6,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨1426702336,[],⟨6,0⟩,-4⟩,
     ⟨15364096,[101],⟨6,0⟩,-4⟩,
     ⟨2696716288,[],⟨6,0⟩,-8⟩,
     ⟨45838336,[71],⟨6,0⟩,4⟩])
    (.leaf [⟨7936,[71,73,83],⟨6,0⟩,4⟩,
     ⟨7936,[71,73,101],⟨6,0⟩,4⟩,
     ⟨45838336,[97],⟨6,0⟩,4⟩,
     ⟨7936,[71,83,97],⟨6,0⟩,4⟩]))
    (.node
    (.leaf [⟨45838336,[101],⟨6,0⟩,4⟩,
     ⟨7936,[73,83,97],⟨6,0⟩,4⟩,
     ⟨7936,[71,83,101],⟨6,0⟩,4⟩,
     ⟨7936,[73,83,101],⟨6,0⟩,4⟩])
    (.leaf [⟨7936,[71,97,101],⟨6,0⟩,4⟩,
     ⟨7936,[73,97,101],⟨6,0⟩,4⟩,
     ⟨7936,[83,97,101],⟨6,0⟩,4⟩,
     ⟨12299657216,[],⟨6,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨12365430784,[],⟨6,0⟩,-8⟩,
     ⟨213446656,[71],⟨6,0⟩,-4⟩,
     ⟨213446656,[73],⟨6,0⟩,-4⟩,
     ⟨213446656,[83],⟨6,0⟩,-4⟩])
    (.leaf [⟨183353344,[97],⟨6,0⟩,4⟩,
     ⟨31744,[71,83,97],⟨6,0⟩,4⟩,
     ⟨183353344,[101],⟨6,0⟩,4⟩,
     ⟨31744,[73,83,97],⟨6,0⟩,4⟩]))
    (.node
    (.leaf [⟨31744,[73,83,101],⟨6,0⟩,4⟩,
     ⟨31744,[71,97,101],⟨6,0⟩,4⟩,
     ⟨31744,[73,97,101],⟨6,0⟩,4⟩,
     ⟨356675584,[71],⟨6,0⟩,-4⟩])
    (.leaf [⟨356675584,[73],⟨6,0⟩,-4⟩,
     ⟨3841024,[83,97],⟨6,0⟩,-4⟩,
     ⟨31110897664,[],⟨6,0⟩,-8⟩,
     ⟨3841024,[83,101],⟨6,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨34004934656,[],⟨6,0⟩,-8⟩,
     ⟨356675584,[97],⟨6,0⟩,-4⟩,
     ⟨3841024,[97,101],⟨6,0⟩,-4⟩,
     ⟨853786624,[71],⟨6,0⟩,-4⟩])
    (.leaf [⟨853786624,[73],⟨6,0⟩,-4⟩,
     ⟨11459584,[71,97],⟨6,0⟩,4⟩,
     ⟨11459584,[71,101],⟨6,0⟩,4⟩,
     ⟨1984,[71,73,83,97],⟨6,0⟩,4⟩]))
    (.node
    (.leaf [⟨1984,[71,73,83,101],⟨6,0⟩,4⟩,
     ⟨94977032192,[],⟨6,0⟩,-8⟩,
     ⟨1984,[71,73,97,101],⟨6,0⟩,4⟩,
     ⟨103308181504,[],⟨6,0⟩,4⟩])
    (.leaf [⟨1426702336,[73],⟨6,0⟩,-4⟩,
     ⟨11459584,[97,101],⟨6,0⟩,4⟩,
     ⟨1984,[71,83,97,101],⟨6,0⟩,4⟩,
     ⟨1984,[73,83,97,101],⟨6,0⟩,4⟩,
     ⟨118655516672,[],⟨6,0⟩,-8⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨15364096,[83,97],⟨6,0⟩,-8⟩,
     ⟨15364096,[83,101],⟨6,0⟩,-4⟩,
     ⟨140229246976,[],⟨6,0⟩,-8⟩,
     ⟨15364096,[97,101],⟨6,0⟩,-8⟩])
    (.leaf [⟨172630982656,[],⟨6,0⟩,4⟩,
     ⟨176536256512,[],⟨6,0⟩,-8⟩,
     ⟨53361664,[71,73],⟨6,0⟩,-4⟩,
     ⟨308216971264,[],⟨6,0⟩,-4⟩]))
    (.node
    (.leaf [⟨53361664,[71,83],⟨6,0⟩,-4⟩,
     ⟨45838336,[71,97],⟨6,0⟩,8⟩,
     ⟨53361664,[73,83],⟨6,0⟩,-4⟩,
     ⟨45838336,[71,101],⟨6,0⟩,4⟩])
    (.leaf [⟨7936,[71,73,83,97],⟨6,0⟩,8⟩,
     ⟨7936,[71,73,83,101],⟨6,0⟩,4⟩,
     ⟨7936,[71,73,97,101],⟨6,0⟩,8⟩,
     ⟨409900875776,[],⟨6,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨413232726016,[],⟨6,0⟩,8⟩,
     ⟨45838336,[97,101],⟨6,0⟩,8⟩,
     ⟨7936,[71,83,97,101],⟨6,0⟩,4⟩,
     ⟨89168896,[71,73],⟨6,0⟩,-4⟩])
    (.leaf [⟨463835201536,[],⟨6,0⟩,-8⟩,
     ⟨7936,[73,83,97,101],⟨6,0⟩,8⟩,
     ⟨529871863808,[],⟨6,0⟩,-16⟩,
     ⟨89168896,[71,97],⟨6,0⟩,-4⟩]))
    (.node
    (.leaf [⟨89168896,[73,97],⟨6,0⟩,-4⟩,
     ⟨690523930624,[],⟨6,0⟩,4⟩,
     ⟨960256,[83,97,101],⟨6,0⟩,-4⟩,
     ⟨213446656,[71,73],⟨6,0⟩,-8⟩])
    (.leaf [⟨1232867885056,[],⟨6,0⟩,-8⟩,
     ⟨213446656,[71,83],⟨6,0⟩,-4⟩,
     ⟨213446656,[73,83],⟨6,0⟩,-8⟩,
     ⟨356675584,[71,73],⟨6,0⟩,-4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2864896,[71,97,101],⟨6,0⟩,4⟩,
     ⟨496,[71,73,83,97,101],⟨6,0⟩,4⟩,
     ⟨25827045376,[83],⟨6,0⟩,4⟩,
     ⟨2312335556608,[],⟨6,0⟩,-8⟩])
    (.leaf [⟨356675584,[71,97],⟨6,0⟩,-4⟩,
     ⟨356675584,[73,97],⟨6,0⟩,-8⟩,
     ⟨3841024,[83,97,101],⟨6,0⟩,-12⟩,
     ⟨43157745664,[97],⟨6,0⟩,4⟩]))
    (.node
    (.leaf [⟨5102187216896,[],⟨6,0⟩,-8⟩,
     ⟨77054242816,[71],⟨6,0⟩,-4⟩,
     ⟨13340416,[71,73,83],⟨6,0⟩,-4⟩,
     ⟨11459584,[71,97,101],⟨6,0⟩,12⟩])
    (.leaf [⟨1984,[71,73,83,97,101],⟨6,0⟩,12⟩,
     ⟨103308181504,[83],⟨6,0⟩,12⟩,
     ⟨9535588794368,[],⟨6,0⟩,-8⟩,
     ⟨22292224,[71,73,97],⟨6,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨15364096,[83,97,101],⟨6,0⟩,-4⟩,
     ⟨15576233279488,[],⟨6,0⟩,-8⟩,
     ⟨172630982656,[97],⟨6,0⟩,12⟩,
     ⟨308216971264,[71],⟨6,0⟩,-12⟩])
    (.leaf [⟨53361664,[71,73,83],⟨6,0⟩,-12⟩,
     ⟨24119430479872,[],⟨6,0⟩,-8⟩,
     ⟨45838336,[71,97,101],⟨6,0⟩,4⟩,
     ⟨7936,[71,73,83,97,101],⟨6,0⟩,4⟩]))
    (.node
    (.leaf [⟨413232726016,[83],⟨6,0⟩,4⟩,
     ⟨89168896,[71,73,97],⟨6,0⟩,-12⟩,
     ⟨59743052644352,[],⟨6,0⟩,-8⟩,
     ⟨690523930624,[97],⟨6,0⟩,4⟩])
    (.leaf [⟨1232867885056,[71],⟨6,0⟩,-4⟩,
     ⟨213446656,[71,73,83],⟨6,0⟩,-4⟩,
     ⟨356675584,[71,73,97],⟨6,0⟩,-4⟩,
     ⟨238972210577408,[],⟨6,0⟩,-8⟩,
     ⟨955888842309632,[],⟨6,0⟩,-8⟩]))))))

def slice1 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨217088,[79],⟨16,0⟩,4⟩,
     ⟨217088,[89],⟨16,0⟩,4⟩,
     ⟨42549248,[],⟨16,0⟩,4⟩])
    (.leaf [⟨54272,[71,79],⟨16,0⟩,4⟩,
     ⟨54272,[73,79],⟨16,0⟩,4⟩,
     ⟨338223104,[],⟨16,0⟩,-8⟩,
     ⟨54272,[71,89],⟨16,0⟩,4⟩]))
    (.node
    (.leaf [⟨54272,[73,89],⟨16,0⟩,4⟩,
     ⟨54272,[79,89],⟨16,0⟩,4⟩,
     ⟨54272,[79,97],⟨16,0⟩,4⟩,
     ⟨54272,[89,97],⟨16,0⟩,4⟩])
    (.leaf [⟨10637312,[73],⟨16,0⟩,4⟩,
     ⟨834486272,[],⟨16,0⟩,-4⟩,
     ⟨10637312,[89],⟨16,0⟩,4⟩,
     ⟨1014669312,[],⟨16,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨10637312,[97],⟨16,0⟩,4⟩,
     ⟨1188773888,[],⟨16,0⟩,-4⟩,
     ⟨26267648,[79],⟨16,0⟩,-4⟩])
    (.leaf [⟨26267648,[89],⟨16,0⟩,-4⟩,
     ⟨42549248,[89],⟨16,0⟩,4⟩,
     ⟨42549248,[97],⟨16,0⟩,4⟩,
     ⟨13568,[71,73,79],⟨16,0⟩,4⟩]))
    (.node
    (.leaf [⟨13568,[71,73,89],⟨16,0⟩,4⟩,
     ⟨13568,[71,79,89],⟨16,0⟩,4⟩,
     ⟨13568,[73,79,89],⟨16,0⟩,4⟩,
     ⟨13568,[71,79,97],⟨16,0⟩,4⟩])
    (.leaf [⟨13568,[73,79,97],⟨16,0⟩,4⟩,
     ⟨7779131392,[],⟨16,0⟩,-8⟩,
     ⟨13568,[71,89,97],⟨16,0⟩,4⟩,
     ⟨13568,[73,89,97],⟨16,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨13568,[79,89,97],⟨16,0⟩,4⟩,
     ⟨12514254848,[],⟨16,0⟩,-16⟩,
     ⟨208621568,[71],⟨16,0⟩,-4⟩])
    (.leaf [⟨208621568,[73],⟨16,0⟩,-4⟩,
     ⟨2659328,[73,89],⟨16,0⟩,4⟩,
     ⟨18602270720,[],⟨16,0⟩,-8⟩,
     ⟨2659328,[73,97],⟨16,0⟩,4⟩]))
    (.node
    (.leaf [⟨208621568,[97],⟨16,0⟩,-4⟩,
     ⟨297193472,[71],⟨16,0⟩,-4⟩,
     ⟨297193472,[73],⟨16,0⟩,-4⟩,
     ⟨2659328,[89,97],⟨16,0⟩,4⟩])
    (.leaf [⟨297193472,[79],⟨16,0⟩,-4⟩,
     ⟨54272,[71,79,89],⟨16,0⟩,4⟩,
     ⟨54272,[71,79,97],⟨16,0⟩,4⟩,
     ⟨54272,[73,79,97],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨54272,[71,89,97],⟨16,0⟩,4⟩,
     ⟨54272,[73,89,97],⟨16,0⟩,4⟩,
     ⟨41939664896,[],⟨16,0⟩,-8⟩,
     ⟨6566912,[79,89],⟨16,0⟩,-4⟩])
    (.leaf [⟨6566912,[79,97],⟨16,0⟩,-4⟩,
     ⟨6566912,[89,97],⟨16,0⟩,-4⟩,
     ⟨58249920512,[],⟨16,0⟩,-4⟩,
     ⟨834486272,[71],⟨16,0⟩,-4⟩]))
    (.node
    (.leaf [⟨10637312,[73,89],⟨16,0⟩,4⟩,
     ⟨10637312,[73,97],⟨16,0⟩,8⟩,
     ⟨1188773888,[71],⟨16,0⟩,-4⟩,
     ⟨1188773888,[73],⟨16,0⟩,-4⟩])
    (.leaf [⟨10637312,[89,97],⟨16,0⟩,8⟩,
     ⟨100972838912,[],⟨16,0⟩,4⟩,
     ⟨3392,[71,73,79,89],⟨16,0⟩,4⟩,
     ⟨3392,[71,73,79,97],⟨16,0⟩,4⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨143841640448,[],⟨16,0⟩,4⟩,
     ⟨3392,[71,73,89,97],⟨16,0⟩,4⟩,
     ⟨3392,[71,79,89,97],⟨16,0⟩,4⟩])
    (.leaf [⟨3392,[73,79,89,97],⟨16,0⟩,4⟩,
     ⟨26267648,[79,89],⟨16,0⟩,-4⟩,
     ⟨26267648,[79,97],⟨16,0⟩,-8⟩,
     ⟨26267648,[89,97],⟨16,0⟩,-8⟩]))
    (.node
    (.leaf [⟨232999682048,[],⟨16,0⟩,-8⟩,
     ⟨250285096960,[],⟨16,0⟩,-8⟩,
     ⟨52155392,[71,73],⟨16,0⟩,-4⟩,
     ⟨52155392,[71,97],⟨16,0⟩,-4⟩])
    (.leaf [⟨52155392,[73,97],⟨16,0⟩,-4⟩,
     ⟨74298368,[71,73],⟨16,0⟩,-4⟩,
     ⟨403891355648,[],⟨16,0⟩,4⟩,
     ⟨74298368,[71,79],⟨16,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨664832,[73,89,97],⟨16,0⟩,4⟩,
     ⟨74298368,[73,79],⟨16,0⟩,-4⟩,
     ⟨13568,[71,73,79,89],⟨16,0⟩,4⟩,
     ⟨13568,[71,73,79,97],⟨16,0⟩,8⟩])
    (.leaf [⟨549274320896,[],⟨16,0⟩,-8⟩,
     ⟨550627213312,[],⟨16,0⟩,-16⟩,
     ⟨575366561792,[],⟨16,0⟩,8⟩,
     ⟨587155308544,[],⟨16,0⟩,-8⟩]))
    (.node
    (.leaf [⟨13568,[71,73,89,97],⟨16,0⟩,8⟩,
     ⟨13568,[71,79,89,97],⟨16,0⟩,8⟩,
     ⟨13568,[73,79,89,97],⟨16,0⟩,4⟩,
     ⟨700798271488,[],⟨16,0⟩,-8⟩])
    (.leaf [⟨878027177984,[],⟨16,0⟩,-8⟩,
     ⟨14562480128,[73],⟨16,0⟩,-4⟩,
     ⟨208621568,[71,73],⟨16,0⟩,-4⟩,
     ⟨1641728,[79,89,97],⟨16,0⟩,-4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨208621568,[71,97],⟨16,0⟩,-8⟩,
     ⟨208621568,[73,97],⟨16,0⟩,-4⟩,
     ⟨297193472,[71,73],⟨16,0⟩,-8⟩])
    (.leaf [⟨297193472,[71,79],⟨16,0⟩,-8⟩,
     ⟨2659328,[73,89,97],⟨16,0⟩,12⟩,
     ⟨297193472,[73,79],⟨16,0⟩,-4⟩,
     ⟨2157863403520,[],⟨16,0⟩,-8⟩]))
    (.node
    (.leaf [⟨25243209728,[97],⟨16,0⟩,4⟩,
     ⟨35960410112,[79],⟨16,0⟩,4⟩,
     ⟨848,[71,73,79,89,97],⟨16,0⟩,4⟩,
     ⟨3003421163520,[],⟨16,0⟩,-8⟩])
    (.leaf [⟨58249920512,[73],⟨16,0⟩,-12⟩,
     ⟨6566912,[79,89,97],⟨16,0⟩,-12⟩,
     ⟨13038848,[71,73,97],⟨16,0⟩,-4⟩,
     ⟨10637312,[73,89,97],⟨16,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨18574592,[71,73,79],⟨16,0⟩,-4⟩,
     ⟨100972838912,[97],⟨16,0⟩,12⟩,
     ⟨11012544266240,[],⟨16,0⟩,-8⟩,
     ⟨143841640448,[79],⟨16,0⟩,12⟩])
    (.leaf [⟨3392,[71,73,79,89,97],⟨16,0⟩,12⟩,
     ⟨232999682048,[73],⟨16,0⟩,-4⟩,
     ⟨26267648,[79,89,97],⟨16,0⟩,-4⟩,
     ⟨52155392,[71,73,97],⟨16,0⟩,-12⟩]))
    (.node
    (.leaf [⟨74298368,[71,73,79],⟨16,0⟩,-12⟩,
     ⟨403891355648,[97],⟨16,0⟩,4⟩,
     ⟨575366561792,[79],⟨16,0⟩,4⟩,
     ⟨13568,[71,73,79,89,97],⟨16,0⟩,4⟩])
    (.leaf [⟨208621568,[71,73,97],⟨16,0⟩,-4⟩,
     ⟨297193472,[71,73,79],⟨16,0⟩,-4⟩,
     ⟨238972210577408,[],⟨16,0⟩,-16⟩,
     ⟨955888842309632,[],⟨16,0⟩,-8⟩]))))))

def slice2 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨70197248,[],⟨4,0⟩,-16⟩,
     ⟨38912,[79,101],⟨4,0⟩,4⟩,
     ⟨38912,[89,101],⟨4,0⟩,4⟩,
     ⟨7626752,[101],⟨4,0⟩,4⟩])
    (.leaf [⟨930113536,[],⟨4,0⟩,-8⟩,
     ⟨1691115520,[],⟨4,0⟩,-8⟩,
     ⟨9728,[71,79,101],⟨4,0⟩,4⟩,
     ⟨9728,[71,89,101],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨9728,[79,89,101],⟨4,0⟩,4⟩,
     ⟨9728,[79,97,101],⟨4,0⟩,4⟩,
     ⟨9728,[89,97,101],⟨4,0⟩,4⟩,
     ⟨149577728,[101],⟨4,0⟩,-4⟩])
    (.leaf [⟨1906688,[89,101],⟨4,0⟩,4⟩,
     ⟨1906688,[97,101],⟨4,0⟩,4⟩,
     ⟨261644288,[79],⟨4,0⟩,-4⟩,
     ⟨213082112,[101],⟨4,0⟩,-4⟩,
     ⟨261644288,[89],⟨4,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨50057019392,[],⟨4,0⟩,-8⟩,
     ⟨51282280448,[],⟨4,0⟩,-4⟩,
     ⟨66291728384,[],⟨4,0⟩,-8⟩,
     ⟨7626752,[89,101],⟨4,0⟩,4⟩])
    (.leaf [⟨74409082880,[],⟨4,0⟩,-8⟩,
     ⟨7626752,[97,101],⟨4,0⟩,4⟩,
     ⟨85570445312,[],⟨4,0⟩,-8⟩,
     ⟨107893170176,[],⟨4,0⟩,-8⟩]))
    (.node
    (.leaf [⟨2432,[71,79,89,101],⟨4,0⟩,4⟩,
     ⟨2432,[71,79,97,101],⟨4,0⟩,4⟩,
     ⟨137656803328,[],⟨4,0⟩,-8⟩,
     ⟨150171058176,[],⟨4,0⟩,-8⟩])
    (.leaf [⟨2432,[71,89,97,101],⟨4,0⟩,4⟩,
     ⟨2432,[79,89,97,101],⟨4,0⟩,4⟩,
     ⟨205129121792,[],⟨4,0⟩,-4⟩,
     ⟨37394432,[71,101],⟨4,0⟩,-4⟩,
     ⟨342281781248,[],⟨4,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨37394432,[97,101],⟨4,0⟩,-4⟩,
     ⟨65411072,[71,79],⟨4,0⟩,-4⟩,
     ⟨53270528,[71,101],⟨4,0⟩,-4⟩,
     ⟨65411072,[71,89],⟨4,0⟩,-4⟩])
    (.leaf [⟨476672,[89,97,101],⟨4,0⟩,4⟩,
     ⟨53270528,[79,101],⟨4,0⟩,-4⟩,
     ⟨65411072,[79,89],⟨4,0⟩,-4⟩,
     ⟨9728,[71,79,89,101],⟨4,0⟩,4⟩]))
    (.node
    (.leaf [⟨9728,[71,79,97,101],⟨4,0⟩,4⟩,
     ⟨9728,[71,89,97,101],⟨4,0⟩,4⟩,
     ⟨1005760643072,[],⟨4,0⟩,4⟩,
     ⟨10441023488,[101],⟨4,0⟩,-4⟩])
    (.leaf [⟨149577728,[71,101],⟨4,0⟩,-4⟩,
     ⟨12820570112,[89],⟨4,0⟩,-4⟩,
     ⟨1151311446016,[],⟨4,0⟩,-8⟩,
     ⟨261644288,[71,79],⟨4,0⟩,-4⟩,
     ⟨213082112,[71,101],⟨4,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨261644288,[71,89],⟨4,0⟩,-4⟩,
     ⟨1906688,[89,97,101],⟨4,0⟩,8⟩,
     ⟨608,[71,79,89,97,101],⟨4,0⟩,4⟩,
     ⟨41764093952,[101],⟨4,0⟩,-8⟩])
    (.leaf [⟨51282280448,[89],⟨4,0⟩,-8⟩,
     ⟨9348608,[71,97,101],⟨4,0⟩,-4⟩,
     ⟨13317632,[71,79,101],⟨4,0⟩,-4⟩,
     ⟨16352768,[71,79,89],⟨4,0⟩,-4⟩]))
    (.node
    (.leaf [⟨9811175800832,[],⟨4,0⟩,-8⟩,
     ⟨2432,[71,79,89,97,101],⟨4,0⟩,8⟩,
     ⟨12664425906176,[],⟨4,0⟩,-8⟩,
     ⟨251440160768,[71],⟨4,0⟩,4⟩])
    (.leaf [⟨37394432,[71,97,101],⟨4,0⟩,-8⟩,
     ⟨53270528,[71,79,101],⟨4,0⟩,-8⟩,
     ⟨65411072,[71,79,89],⟨4,0⟩,-8⟩,
     ⟨50657703624704,[],⟨4,0⟩,-8⟩,
     ⟨1005760643072,[71],⟨4,0⟩,8⟩])))))

def slice3 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨65773568,[],⟨1,0⟩,-8⟩,
     ⟨14336,[83,89],⟨1,0⟩,4⟩,
     ⟨14336,[89,101],⟨1,0⟩,4⟩,
     ⟨20701184,[89],⟨1,0⟩,4⟩])
    (.leaf [⟨3584,[73,83,89],⟨1,0⟩,4⟩,
     ⟨3584,[73,89,101],⟨1,0⟩,4⟩,
     ⟨3584,[83,89,97],⟨1,0⟩,4⟩,
     ⟨3584,[83,89,101],⟨1,0⟩,4⟩]))
    (.node
    (.leaf [⟨3584,[89,97,101],⟨1,0⟩,4⟩,
     ⟨78503936,[83],⟨1,0⟩,-4⟩,
     ⟨78503936,[101],⟨1,0⟩,-4⟩,
     ⟨96395264,[89],⟨1,0⟩,-4⟩])
    (.leaf [⟨11313053696,[],⟨1,0⟩,-8⟩,
     ⟨161079296,[89],⟨1,0⟩,-4⟩,
     ⟨29663879168,[],⟨1,0⟩,-8⟩,
     ⟨36362174464,[],⟨1,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨5175296,[89,97],⟨1,0⟩,4⟩,
     ⟨5175296,[89,101],⟨1,0⟩,4⟩,
     ⟨896,[73,83,89,97],⟨1,0⟩,4⟩,
     ⟨896,[73,83,89,101],⟨1,0⟩,4⟩])
    (.leaf [⟨49198628864,[],⟨1,0⟩,-8⟩,
     ⟨896,[73,89,97,101],⟨1,0⟩,4⟩,
     ⟨896,[83,89,97,101],⟨1,0⟩,4⟩,
     ⟨113359683584,[],⟨1,0⟩,-4⟩]))
    (.node
    (.leaf [⟨118655516672,[],⟨1,0⟩,-8⟩,
     ⟨19625984,[73,83],⟨1,0⟩,-4⟩,
     ⟨124443590656,[],⟨1,0⟩,-8⟩,
     ⟨19625984,[73,101],⟨1,0⟩,-4⟩])
    (.leaf [⟨145448697856,[],⟨1,0⟩,-8⟩,
     ⟨24098816,[73,89],⟨1,0⟩,-4⟩,
     ⟨19625984,[83,101],⟨1,0⟩,-4⟩,
     ⟨24098816,[83,89],⟨1,0⟩,-4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨20701184,[89,97],⟨1,0⟩,4⟩,
     ⟨183376707584,[],⟨1,0⟩,-8⟩,
     ⟨20701184,[89,101],⟨1,0⟩,4⟩,
     ⟨3584,[73,83,89,97],⟨1,0⟩,4⟩])
    (.leaf [⟨3584,[73,83,89,101],⟨1,0⟩,4⟩,
     ⟨3584,[73,89,97,101],⟨1,0⟩,4⟩,
     ⟨40269824,[73,89],⟨1,0⟩,-4⟩,
     ⟨40269824,[89,97],⟨1,0⟩,-4⟩]))
    (.node
    (.leaf [⟨453438734336,[],⟨1,0⟩,-4⟩,
     ⟨463835201536,[],⟨1,0⟩,-8⟩,
     ⟨78503936,[73,83],⟨1,0⟩,-4⟩,
     ⟨78503936,[73,101],⟨1,0⟩,-4⟩])
    (.leaf [⟨96395264,[73,89],⟨1,0⟩,-4⟩,
     ⟨882070224896,[],⟨1,0⟩,4⟩,
     ⟨161079296,[73,89],⟨1,0⟩,-4⟩,
     ⟨1293824,[89,97,101],⟨1,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨224,[73,83,89,97,101],⟨1,0⟩,4⟩,
     ⟨28339920896,[101],⟨1,0⟩,-4⟩,
     ⟨4906496,[73,83,101],⟨1,0⟩,-4⟩,
     ⟨34798690304,[89],⟨1,0⟩,-4⟩])
    (.leaf [⟨6024704,[73,83,89],⟨1,0⟩,-4⟩,
     ⟨5175296,[89,97,101],⟨1,0⟩,8⟩,
     ⟨896,[73,83,89,97,101],⟨1,0⟩,8⟩,
     ⟨10067456,[73,89,97],⟨1,0⟩,-4⟩]))
    (.node
    (.leaf [⟨113359683584,[101],⟨1,0⟩,-8⟩,
     ⟨19625984,[73,83,101],⟨1,0⟩,-8⟩,
     ⟨139194761216,[89],⟨1,0⟩,-8⟩,
     ⟨24098816,[73,83,89],⟨1,0⟩,-8⟩])
    (.leaf [⟨220517556224,[73],⟨1,0⟩,4⟩,
     ⟨20408748867584,[],⟨1,0⟩,-8⟩,
     ⟨40269824,[73,89,97],⟨1,0⟩,-8⟩,
     ⟨882070224896,[73],⟨1,0⟩,8⟩])))))

def slice4 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨4110848,[],⟨10,0⟩,-8⟩,
     ⟨5834752,[],⟨10,0⟩,-8⟩,
     ⟨16443392,[],⟨10,0⟩,-32⟩])
    (.leaf [⟨23339008,[],⟨10,0⟩,-16⟩,
     ⟨65773568,[],⟨10,0⟩,-8⟩,
     ⟨213764096,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨279537664,[],⟨10,0⟩,-8⟩,
     ⟨396763136,[],⟨10,0⟩,-8⟩,
     ⟨674179072,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨707065856,[],⟨10,0⟩,-8⟩,
     ⟨772839424,[],⟨10,0⟩,-8⟩,
     ⟨855056384,[],⟨10,0⟩,-16⟩,
     ⟨886882304,[],⟨10,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨956899328,[],⟨10,0⟩,-8⟩,
     ⟨1003577344,[],⟨10,0⟩,-8⟩,
     ⟨1096933376,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨1118150656,[],⟨10,0⟩,-16⟩,
     ⟨1587052544,[],⟨10,0⟩,-8⟩,
     ⟨29704192,[83],⟨10,0⟩,4⟩,
     ⟨2499395584,[],⟨10,0⟩,-16⟩]))
    (.node
    (.leaf [⟨2696716288,[],⟨10,0⟩,-16⟩,
     ⟨2828263424,[],⟨10,0⟩,-24⟩,
     ⟨29704192,[101],⟨10,0⟩,4⟩])
    (.leaf [⟨3091357696,[],⟨10,0⟩,-24⟩,
     ⟨3827597312,[],⟨10,0⟩,-8⟩,
     ⟨4012187648,[],⟨10,0⟩,-8⟩,
     ⟨4472602624,[],⟨10,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨4947869696,[],⟨10,0⟩,-8⟩,
     ⟨5694717952,[],⟨10,0⟩,-8⟩,
     ⟨10786865152,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨13943996416,[],⟨10,0⟩,-16⟩,
     ⟨14535958528,[],⟨10,0⟩,-8⟩,
     ⟨16048750592,[],⟨10,0⟩,-16⟩,
     ⟨37888,[71,79,83],⟨10,0⟩,4⟩]))
    (.node
    (.leaf [⟨37888,[71,79,101],⟨10,0⟩,4⟩,
     ⟨23744258048,[],⟨10,0⟩,-8⟩,
     ⟨35057311744,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨36767424512,[],⟨10,0⟩,-8⟩,
     ⟨40187650048,[],⟨10,0⟩,-8⟩,
     ⟨42892853248,[],⟨10,0⟩,4⟩,
     ⟨7426048,[73,83],⟨10,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨45844176896,[],⟨10,0⟩,-8⟩,
     ⟨49198628864,[],⟨10,0⟩,-8⟩,
     ⟨52553080832,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨7426048,[73,101],⟨10,0⟩,4⟩,
     ⟨58143834112,[],⟨10,0⟩,-16⟩,
     ⟨7426048,[83,101],⟨10,0⟩,4⟩,
     ⟨65069154304,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨74591469568,[],⟨10,0⟩,-8⟩,
     ⟨94977032192,[],⟨10,0⟩,-8⟩,
     ⟨115958800384,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨118655516672,[],⟨10,0⟩,-8⟩,
     ⟨18337792,[79,83],⟨10,0⟩,-4⟩,
     ⟨124443590656,[],⟨10,0⟩,-8⟩,
     ⟨136019738624,[],⟨10,0⟩,-8⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨137656803328,[],⟨10,0⟩,-8⟩,
     ⟨140229246976,[],⟨10,0⟩,-8⟩,
     ⟨18337792,[79,101],⟨10,0⟩,-4⟩])
    (.leaf [⟨147069698048,[],⟨10,0⟩,-16⟩,
     ⟨160750600192,[],⟨10,0⟩,-16⟩,
     ⟨164586684416,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨166733873152,[],⟨10,0⟩,-8⟩,
     ⟨183376707584,[],⟨10,0⟩,-16⟩,
     ⟨188019048448,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨208633757696,[],⟨10,0⟩,-8⟩,
     ⟨210212323328,[],⟨10,0⟩,-16⟩,
     ⟨235123834880,[],⟨10,0⟩,-8⟩,
     ⟨54710272,[71,79],⟨10,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨9472,[71,73,79,83],⟨10,0⟩,4⟩,
     ⟨333756301312,[],⟨10,0⟩,-4⟩,
     ⟨9472,[71,73,79,101],⟨10,0⟩,4⟩])
    (.leaf [⟨9472,[71,79,83,101],⟨10,0⟩,4⟩,
     ⟨463835201536,[],⟨10,0⟩,-8⟩,
     ⟨550627213312,[],⟨10,0⟩,-8⟩,
     ⟨706145026048,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨834535030784,[],⟨10,0⟩,-8⟩,
     ⟨1081569640448,[],⟨10,0⟩,-8⟩,
     ⟨10723213312,[101],⟨10,0⟩,4⟩])
    (.leaf [⟨1856512,[73,83,101],⟨10,0⟩,4⟩,
     ⟨2017143783424,[],⟨10,0⟩,-8⟩,
     ⟨2383897198592,[],⟨10,0⟩,-8⟩,
     ⟨425709568,[71,79],⟨10,0⟩,-4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2732760203264,[],⟨10,0⟩,-8⟩,
     ⟨2753136066560,[],⟨10,0⟩,-8⟩,
     ⟨4584448,[79,83,101],⟨10,0⟩,-4⟩])
    (.leaf [⟨3894058319872,[],⟨10,0⟩,-8⟩,
     ⟨42892853248,[101],⟨10,0⟩,4⟩,
     ⟨4463920513024,[],⟨10,0⟩,-8⟩,
     ⟨7426048,[73,83,101],⟨10,0⟩,4⟩]))
    (.node
    (.leaf [⟨6029857619968,[],⟨10,0⟩,-8⟩,
     ⟨83439075328,[73],⟨10,0⟩,-4⟩,
     ⟨13677568,[71,79,101],⟨10,0⟩,4⟩])
    (.leaf [⟨2368,[71,73,79,83,101],⟨10,0⟩,4⟩,
     ⟨9249342226432,[],⟨10,0⟩,-8⟩,
     ⟨10931040813056,[],⟨10,0⟩,-8⟩,
     ⟨11012544266240,[],⟨10,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨18337792,[79,83,101],⟨10,0⟩,-4⟩,
     ⟨12664425906176,[],⟨10,0⟩,-8⟩,
     ⟨15576233279488,[],⟨10,0⟩,-8⟩])
    (.leaf [⟨206043430912,[79],⟨10,0⟩,4⟩,
     ⟨17855682052096,[],⟨10,0⟩,-8⟩,
     ⟨20408748867584,[],⟨10,0⟩,-8⟩,
     ⟨24119430479872,[],⟨10,0⟩,-8⟩]))
    (.node
    (.leaf [⟨333756301312,[73],⟨10,0⟩,-4⟩,
     ⟨54710272,[71,79,101],⟨10,0⟩,4⟩,
     ⟨9472,[71,73,79,83,101],⟨10,0⟩,4⟩])
    (.leaf [⟨106427392,[71,73,79],⟨10,0⟩,-4⟩,
     ⟨50657703624704,[],⟨10,0⟩,-8⟩,
     ⟨824173723648,[79],⟨10,0⟩,4⟩,
     ⟨425709568,[71,73,79],⟨10,0⟩,-4⟩]))))))

def slice5 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨17549312,[],⟨12,0⟩,-8⟩,
     ⟨21138944,[],⟨12,0⟩,-8⟩,
     ⟨84555776,[],⟨12,0⟩,-32⟩])
    (.leaf [⟨253667328,[],⟨12,0⟩,-8⟩,
     ⟨338223104,[],⟨12,0⟩,-8⟩,
     ⟨350986240,[],⟨12,0⟩,-8⟩]))
    (.node
    (.leaf [⟨422778880,[],⟨12,0⟩,-8⟩,
     ⟨982761472,[],⟨12,0⟩,-8⟩,
     ⟨1014669312,[],⟨12,0⟩,-16⟩])
    (.leaf [⟨1403944960,[],⟨12,0⟩,-8⟩,
     ⟨1614536704,[],⟨12,0⟩,-8⟩,
     ⟨1691115520,[],⟨12,0⟩,-16⟩,
     ⟨1944782848,[],⟨12,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨2035720192,[],⟨12,0⟩,-8⟩,
     ⟨2452117504,[],⟨12,0⟩,-8⟩,
     ⟨2597298176,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨3128563712,[],⟨12,0⟩,-8⟩,
     ⟨3720454144,[],⟨12,0⟩,-16⟩,
     ⟨4735123456,[],⟨12,0⟩,-16⟩,
     ⟨5073346560,[],⟨12,0⟩,-8⟩]))
    (.node
    (.leaf [⟨6764462080,[],⟨12,0⟩,-8⟩,
     ⟨7779131392,[],⟨12,0⟩,-16⟩,
     ⟨8704458752,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨9808470016,[],⟨12,0⟩,-24⟩,
     ⟨10389192704,[],⟨12,0⟩,-8⟩,
     ⟨12514254848,[],⟨12,0⟩,-8⟩,
     ⟨16566550528,[],⟨12,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨16572932096,[],⟨12,0⟩,-8⟩,
     ⟨242499584,[79],⟨12,0⟩,4⟩,
     ⟨19955163136,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨41984,[73,79,83],⟨12,0⟩,4⟩,
     ⟨20293386240,[],⟨12,0⟩,-16⟩,
     ⟨242499584,[89],⟨12,0⟩,4⟩]))
    (.node
    (.leaf [⟨41984,[73,83,89],⟨12,0⟩,4⟩,
     ⟨23337394176,[],⟨12,0⟩,-8⟩,
     ⟨29425410048,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨29663879168,[],⟨12,0⟩,-8⟩,
     ⟨31116525568,[],⟨12,0⟩,-8⟩,
     ⟨37542764544,[],⟨12,0⟩,-8⟩,
     ⟨39233880064,[],⟨12,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨40714403840,[],⟨12,0⟩,-8⟩,
     ⟨47529918464,[],⟨12,0⟩,4⟩,
     ⟨49042350080,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨8228864,[73,83],⟨12,0⟩,4⟩,
     ⟨51945963520,[],⟨12,0⟩,-8⟩,
     ⟨62571274240,[],⟨12,0⟩,-8⟩,
     ⟨66291728384,[],⟨12,0⟩,-8⟩]))
    (.node
    (.leaf [⟨74409082880,[],⟨12,0⟩,-8⟩,
     ⟨79820652544,[],⟨12,0⟩,-16⟩,
     ⟨93349576704,[],⟨12,0⟩,-16⟩])
    (.leaf [⟨114000330752,[],⟨12,0⟩,-8⟩,
     ⟨117701640192,[],⟨12,0⟩,-16⟩,
     ⟨118655516672,[],⟨12,0⟩,-8⟩,
     ⟨121862422528,[],⟨12,0⟩,-8⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨20320256,[79,83],⟨12,0⟩,-4⟩,
     ⟨20320256,[83,89],⟨12,0⟩,-4⟩,
     ⟨150171058176,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨196169400320,[],⟨12,0⟩,-16⟩,
     ⟨238951432192,[],⟨12,0⟩,-8⟩,
     ⟨239461957632,[],⟨12,0⟩,-8⟩]))
    (.node
    (.leaf [⟨250285096960,[],⟨12,0⟩,-8⟩,
     ⟨287827861504,[],⟨12,0⟩,-8⟩,
     ⟨60624896,[71,79],⟨12,0⟩,4⟩])
    (.leaf [⟨342281781248,[],⟨12,0⟩,-8⟩,
     ⟨10496,[71,73,79,83],⟨12,0⟩,4⟩,
     ⟨60624896,[71,89],⟨12,0⟩,4⟩,
     ⟨10496,[71,73,83,89],⟨12,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨60624896,[79,89],⟨12,0⟩,4⟩,
     ⟨427597299712,[],⟨12,0⟩,-8⟩,
     ⟨431572680704,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨10496,[73,79,83,89],⟨12,0⟩,4⟩,
     ⟨550627213312,[],⟨12,0⟩,-8⟩,
     ⟨588508200960,[],⟨12,0⟩,-8⟩,
     ⟨700798271488,[],⟨12,0⟩,-16⟩]))
    (.node
    (.leaf [⟨750855290880,[],⟨12,0⟩,-8⟩,
     ⟨932168400896,[],⟨12,0⟩,-4⟩,
     ⟨957847830528,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨161386496,[73,83],⟨12,0⟩,-4⟩,
     ⟨11882479616,[89],⟨12,0⟩,4⟩,
     ⟨2057216,[73,83,89],⟨12,0⟩,4⟩,
     ⟨1151311446016,[],⟨12,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1922460123136,[],⟨12,0⟩,-8⟩,
     ⟨2017143783424,[],⟨12,0⟩,-8⟩,
     ⟨2354032803840,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨2452793950208,[],⟨12,0⟩,-8⟩,
     ⟨2753136066560,[],⟨12,0⟩,-8⟩,
     ⟨5080064,[79,83,89],⟨12,0⟩,-4⟩]))
    (.node
    (.leaf [⟨3453934338048,[],⟨12,0⟩,-8⟩,
     ⟨3512108711936,[],⟨12,0⟩,-8⟩,
     ⟨47529918464,[89],⟨12,0⟩,4⟩])
    (.leaf [⟨8228864,[73,83,89],⟨12,0⟩,4⟩,
     ⟨5102187216896,[],⟨12,0⟩,-8⟩,
     ⟨78111064064,[83],⟨12,0⟩,4⟩,
     ⟨15156224,[71,79,89],⟨12,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨7689840492544,[],⟨12,0⟩,-8⟩,
     ⟨2624,[71,73,79,83,89],⟨12,0⟩,4⟩,
     ⟨8068575133696,[],⟨12,0⟩,-8⟩])
    (.leaf [⟨8631453614080,[],⟨12,0⟩,-8⟩,
     ⟨20320256,[79,83,89],⟨12,0⟩,-4⟩,
     ⟨233042100224,[71],⟨12,0⟩,-4⟩,
     ⟨40346624,[71,73,83],⟨12,0⟩,-4⟩]))
    (.node
    (.leaf [⟨20408748867584,[],⟨12,0⟩,-8⟩,
     ⟨312444256256,[83],⟨12,0⟩,4⟩,
     ⟨60624896,[71,79,89],⟨12,0⟩,4⟩])
    (.leaf [⟨10496,[71,73,79,83,89],⟨12,0⟩,4⟩,
     ⟨50657703624704,[],⟨12,0⟩,-8⟩,
     ⟨932168400896,[71],⟨12,0⟩,-4⟩,
     ⟨161386496,[71,73,83],⟨12,0⟩,-4⟩]))))))

def slice6 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨68349952,[],⟨2,0⟩,-8⟩,
     ⟨1366999040,[],⟨2,0⟩,-8⟩,
     ⟨3720454144,[],⟨2,0⟩,-8⟩,
     ⟨4014309376,[],⟨2,0⟩,-8⟩,
     ⟨4387733504,[],⟨2,0⟩,-8⟩])
    (.node
    (.leaf [⟨4647796736,[],⟨2,0⟩,-8⟩,
     ⟨6288195584,[],⟨2,0⟩,-8⟩,
     ⟨6458146816,[],⟨2,0⟩,-8⟩])
    (.leaf [⟨11264,[79,83,97],⟨2,0⟩,4⟩,
     ⟨11264,[83,89,97],⟨2,0⟩,4⟩,
     ⟨8142880768,[],⟨2,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨11264,[79,97,101],⟨2,0⟩,4⟩,
     ⟨11264,[89,97,101],⟨2,0⟩,4⟩,
     ⟨11756191744,[],⟨2,0⟩,-8⟩])
    (.leaf [⟨14490189824,[],⟨2,0⟩,-8⟩,
     ⟨246726656,[83],⟨2,0⟩,-4⟩,
     ⟨302956544,[79],⟨2,0⟩,-4⟩]))
    (.node
    (.leaf [⟨246726656,[101],⟨2,0⟩,-4⟩,
     ⟨302956544,[89],⟨2,0⟩,-4⟩,
     ⟨92955934720,[],⟨2,0⟩,-8⟩])
    (.leaf [⟨136019738624,[],⟨2,0⟩,-8⟩,
     ⟨2816,[79,83,89,97],⟨2,0⟩,4⟩,
     ⟨2816,[79,83,97,101],⟨2,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2816,[79,89,97,101],⟨2,0⟩,4⟩,
     ⟨2816,[83,89,97,101],⟨2,0⟩,4⟩,
     ⟨289803796480,[],⟨2,0⟩,-8⟩])
    (.leaf [⟨43298816,[83,97],⟨2,0⟩,-4⟩,
     ⟨61681664,[79,83],⟨2,0⟩,-4⟩,
     ⟨43298816,[97,101],⟨2,0⟩,-4⟩]))
    (.node
    (.leaf [⟨431572680704,[],⟨2,0⟩,-8⟩,
     ⟨61681664,[79,101],⟨2,0⟩,-4⟩,
     ⟨75739136,[79,83],⟨2,0⟩,-4⟩])
    (.leaf [⟨61681664,[83,101],⟨2,0⟩,-4⟩,
     ⟨75739136,[79,89],⟨2,0⟩,-4⟩,
     ⟨75739136,[83,89],⟨2,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨126562304,[79,97],⟨2,0⟩,-4⟩,
     ⟨126562304,[89,97],⟨2,0⟩,-4⟩,
     ⟨1164564955136,[],⟨2,0⟩,4⟩])
    (.leaf [⟨2772220706816,[],⟨2,0⟩,4⟩,
     ⟨704,[79,83,89,97,101],⟨2,0⟩,4⟩,
     ⟨10824704,[83,97,101],⟨2,0⟩,-4⟩]))
    (.node
    (.leaf [⟨15420416,[79,83,101],⟨2,0⟩,-4⟩,
     ⟨18934784,[79,83,89],⟨2,0⟩,-4⟩,
     ⟨31640576,[79,89,97],⟨2,0⟩,-4⟩])
    (.leaf [⟨291141238784,[83],⟨2,0⟩,4⟩,
     ⟨486505496576,[97],⟨2,0⟩,4⟩,
     ⟨693055176704,[79],⟨2,0⟩,4⟩])))))

def slice7 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨4110848,[],⟨13,0⟩,-8⟩,
     ⟨16443392,[],⟨13,0⟩,-32⟩,
     ⟨65773568,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨1777664,[83],⟨13,0⟩,4⟩,
     ⟨1777664,[101],⟨13,0⟩,4⟩,
     ⟨213764096,[],⟨13,0⟩,-8⟩]))
    (.node
    (.leaf [⟨279537664,[],⟨13,0⟩,-8⟩,
     ⟨674179072,[],⟨13,0⟩,-8⟩,
     ⟨707065856,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨772839424,[],⟨13,0⟩,-8⟩,
     ⟨855056384,[],⟨13,0⟩,-16⟩,
     ⟨1118150656,[],⟨13,0⟩,-16⟩])))
    (.node
    (.node
    (.leaf [⟨2566946816,[],⟨13,0⟩,4⟩,
     ⟨444416,[73,83],⟨13,0⟩,4⟩,
     ⟨2696716288,[],⟨13,0⟩,-16⟩])
    (.leaf [⟨2828263424,[],⟨13,0⟩,-24⟩,
     ⟨3091357696,[],⟨13,0⟩,-24⟩,
     ⟨444416,[73,101],⟨13,0⟩,4⟩]))
    (.node
    (.leaf [⟨3485999104,[],⟨13,0⟩,-16⟩,
     ⟨444416,[83,97],⟨13,0⟩,4⟩,
     ⟨444416,[83,101],⟨13,0⟩,4⟩])
    (.leaf [⟨4012187648,[],⟨13,0⟩,-8⟩,
     ⟨444416,[97,101],⟨13,0⟩,4⟩,
     ⟨4472602624,[],⟨13,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨10786865152,[],⟨13,0⟩,-8⟩,
     ⟨11953012736,[],⟨13,0⟩,-4⟩,
     ⟨14535958528,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨16048750592,[],⟨13,0⟩,-16⟩,
     ⟨19973832704,[],⟨13,0⟩,-4⟩,
     ⟨23744258048,[],⟨13,0⟩,-8⟩]))
    (.node
    (.leaf [⟨35057311744,[],⟨13,0⟩,-8⟩,
     ⟨36767424512,[],⟨13,0⟩,-8⟩,
     ⟨40187650048,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨45844176896,[],⟨13,0⟩,-8⟩,
     ⟨49198628864,[],⟨13,0⟩,-8⟩,
     ⟨52553080832,[],⟨13,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨58143834112,[],⟨13,0⟩,-16⟩,
     ⟨641736704,[97],⟨13,0⟩,4⟩,
     ⟨641736704,[101],⟨13,0⟩,4⟩])
    (.leaf [⟨111104,[73,83,97],⟨13,0⟩,4⟩,
     ⟨111104,[73,83,101],⟨13,0⟩,4⟩,
     ⟨111104,[73,97,101],⟨13,0⟩,4⟩]))
    (.node
    (.leaf [⟨111104,[83,97,101],⟨13,0⟩,4⟩,
     ⟨94977032192,[],⟨13,0⟩,-8⟩,
     ⟨115958800384,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨118655516672,[],⟨13,0⟩,-8⟩,
     ⟨124443590656,[],⟨13,0⟩,-8⟩,
     ⟨136019738624,[],⟨13,0⟩,-8⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨140229246976,[],⟨13,0⟩,-16⟩,
     ⟨147069698048,[],⟨13,0⟩,-16⟩,
     ⟨153383960576,[],⟨13,0⟩,-16⟩])
    (.leaf [⟨160750600192,[],⟨13,0⟩,-16⟩,
     ⟨181271953408,[],⟨13,0⟩,-16⟩,
     ⟨183376707584,[],⟨13,0⟩,-16⟩]))
    (.node
    (.leaf [⟨208633757696,[],⟨13,0⟩,-8⟩,
     ⟨210212323328,[],⟨13,0⟩,-16⟩,
     ⟨2988253184,[73],⟨13,0⟩,-4⟩])
    (.leaf [⟨2988253184,[83],⟨13,0⟩,-4⟩,
     ⟨2566946816,[97],⟨13,0⟩,4⟩,
     ⟨2566946816,[101],⟨13,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨444416,[73,83,97],⟨13,0⟩,4⟩,
     ⟨444416,[73,83,101],⟨13,0⟩,4⟩,
     ⟨444416,[73,97,101],⟨13,0⟩,4⟩])
    (.leaf [⟨4993458176,[73],⟨13,0⟩,-4⟩,
     ⟨463835201536,[],⟨13,0⟩,-8⟩,
     ⟨4993458176,[97],⟨13,0⟩,-4⟩]))
    (.node
    (.leaf [⟨571703853056,[],⟨13,0⟩,-8⟩,
     ⟨706145026048,[],⟨13,0⟩,-8⟩,
     ⟨834535030784,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨11953012736,[73],⟨13,0⟩,-4⟩,
     ⟨19973832704,[73],⟨13,0⟩,-4⟩,
     ⟨160434176,[97,101],⟨13,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨27776,[73,83,97,101],⟨13,0⟩,4⟩,
     ⟨2017143783424,[],⟨13,0⟩,-8⟩,
     ⟨2383897198592,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨2732760203264,[],⟨13,0⟩,-8⟩,
     ⟨3894058319872,[],⟨13,0⟩,-8⟩,
     ⟨4315037597696,[],⟨13,0⟩,-4⟩]))
    (.node
    (.leaf [⟨4463920513024,[],⟨13,0⟩,-8⟩,
     ⟨747063296,[73,83],⟨13,0⟩,-4⟩,
     ⟨6029857619968,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨641736704,[97,101],⟨13,0⟩,8⟩,
     ⟨111104,[73,83,97,101],⟨13,0⟩,8⟩,
     ⟨8068575133696,[],⟨13,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨1248364544,[73,97],⟨13,0⟩,-4⟩,
     ⟨9249342226432,[],⟨13,0⟩,-8⟩,
     ⟨9535588794368,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨10931040813056,[],⟨13,0⟩,-8⟩,
     ⟨15576233279488,[],⟨13,0⟩,-8⟩,
     ⟨17260150390784,[],⟨13,0⟩,-8⟩]))
    (.node
    (.leaf [⟨17855682052096,[],⟨13,0⟩,-8⟩,
     ⟨2988253184,[73,83],⟨13,0⟩,-8⟩,
     ⟨20408748867584,[],⟨13,0⟩,-8⟩])
    (.leaf [⟨24119430479872,[],⟨13,0⟩,-8⟩,
     ⟨25154969534464,[],⟨13,0⟩,-8⟩,
     ⟨29728600358912,[],⟨13,0⟩,-8⟩,
     ⟨4993458176,[73,97],⟨13,0⟩,-8⟩]))))))

def slice8 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨21138944,[],⟨84,0⟩,-8⟩,
     ⟨84555776,[],⟨84,0⟩,-32⟩,
     ⟨253667328,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨338223104,[],⟨84,0⟩,-8⟩,
     ⟨422778880,[],⟨84,0⟩,-8⟩,
     ⟨8249344,[79],⟨84,0⟩,4⟩]))
    (.node
    (.leaf [⟨8249344,[89],⟨84,0⟩,4⟩,
     ⟨1014669312,[],⟨84,0⟩,-16⟩,
     ⟨1616871424,[],⟨84,0⟩,4⟩])
    (.leaf [⟨1691115520,[],⟨84,0⟩,-16⟩,
     ⟨1944782848,[],⟨84,0⟩,-8⟩,
     ⟨2452117504,[],⟨84,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨3128563712,[],⟨84,0⟩,-8⟩,
     ⟨3720454144,[],⟨84,0⟩,-16⟩,
     ⟨5073346560,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨6764462080,[],⟨84,0⟩,-8⟩,
     ⟨7779131392,[],⟨84,0⟩,-16⟩,
     ⟨9808470016,[],⟨84,0⟩,-24⟩]))
    (.node
    (.leaf [⟨10484916224,[],⟨84,0⟩,-16⟩,
     ⟨2062336,[71,79],⟨84,0⟩,4⟩,
     ⟨12514254848,[],⟨84,0⟩,-16⟩])
    (.leaf [⟨2062336,[71,89],⟨84,0⟩,4⟩,
     ⟨2062336,[79,89],⟨84,0⟩,4⟩,
     ⟨2062336,[79,97],⟨84,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨16572932096,[],⟨84,0⟩,-8⟩,
     ⟨2062336,[89,97],⟨84,0⟩,4⟩,
     ⟨19955163136,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨20293386240,[],⟨84,0⟩,-16⟩,
     ⟨23337394176,[],⟨84,0⟩,-8⟩,
     ⟨29425410048,[],⟨84,0⟩,-8⟩]))
    (.node
    (.leaf [⟨31116525568,[],⟨84,0⟩,-8⟩,
     ⟨31710478336,[],⟨84,0⟩,-4⟩,
     ⟨404217856,[89],⟨84,0⟩,4⟩])
    (.leaf [⟨37542764544,[],⟨84,0⟩,-8⟩,
     ⟨404217856,[97],⟨84,0⟩,4⟩,
     ⟨39233880064,[],⟨84,0⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨45173407744,[],⟨84,0⟩,-4⟩,
     ⟨49042350080,[],⟨84,0⟩,-8⟩,
     ⟨62571274240,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨66291728384,[],⟨84,0⟩,-8⟩,
     ⟨74409082880,[],⟨84,0⟩,-8⟩,
     ⟨79820652544,[],⟨84,0⟩,-16⟩]))
    (.node
    (.leaf [⟨93349576704,[],⟨84,0⟩,-16⟩,
     ⟨117701640192,[],⟨84,0⟩,-16⟩,
     ⟨125818994688,[],⟨84,0⟩,-16⟩])
    (.leaf [⟨1616871424,[89],⟨84,0⟩,4⟩,
     ⟨150171058176,[],⟨84,0⟩,-16⟩,
     ⟨1616871424,[97],⟨84,0⟩,4⟩,
     ⟨196169400320,[],⟨84,0⟩,-16⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨239461957632,[],⟨84,0⟩,-8⟩,
     ⟨250285096960,[],⟨84,0⟩,-16⟩,
     ⟨515584,[71,79,89],⟨84,0⟩,4⟩])
    (.leaf [⟨515584,[71,79,97],⟨84,0⟩,4⟩,
     ⟨287827861504,[],⟨84,0⟩,-8⟩,
     ⟨515584,[71,89,97],⟨84,0⟩,4⟩]))
    (.node
    (.leaf [⟨342281781248,[],⟨84,0⟩,-8⟩,
     ⟨515584,[79,89,97],⟨84,0⟩,4⟩,
     ⟨431572680704,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨461336313856,[],⟨84,0⟩,-16⟩,
     ⟨550627213312,[],⟨84,0⟩,-8⟩,
     ⟨7927619584,[71],⟨84,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨588508200960,[],⟨84,0⟩,-8⟩,
     ⟨750855290880,[],⟨84,0⟩,-8⟩,
     ⟨7927619584,[97],⟨84,0⟩,-4⟩])
    (.leaf [⟨11293351936,[71],⟨84,0⟩,-4⟩,
     ⟨101054464,[89,97],⟨84,0⟩,4⟩,
     ⟨11293351936,[79],⟨84,0⟩,-4⟩]))
    (.node
    (.leaf [⟨957847830528,[],⟨84,0⟩,-8⟩,
     ⟨2062336,[71,79,89],⟨84,0⟩,4⟩,
     ⟨2062336,[71,79,97],⟨84,0⟩,4⟩])
    (.leaf [⟨1151311446016,[],⟨84,0⟩,-16⟩,
     ⟨2062336,[71,89,97],⟨84,0⟩,4⟩,
     ⟨1551767601152,[],⟨84,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1922460123136,[],⟨84,0⟩,-8⟩,
     ⟨2213496979456,[],⟨84,0⟩,-4⟩,
     ⟨31710478336,[71],⟨84,0⟩,-4⟩])
    (.leaf [⟨2354032803840,[],⟨84,0⟩,-8⟩,
     ⟨2452793950208,[],⟨84,0⟩,-8⟩,
     ⟨2753136066560,[],⟨84,0⟩,-8⟩]))
    (.node
    (.leaf [⟨3003421163520,[],⟨84,0⟩,-8⟩,
     ⟨45173407744,[71],⟨84,0⟩,-4⟩,
     ⟨3453934338048,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨404217856,[89,97],⟨84,0⟩,8⟩,
     ⟨3512108711936,[],⟨84,0⟩,-8⟩,
     ⟨128896,[71,79,89,97],⟨84,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨7689840492544,[],⟨84,0⟩,-8⟩,
     ⟨8631453614080,[],⟨84,0⟩,-8⟩,
     ⟨8853987917824,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨9811175800832,[],⟨84,0⟩,-8⟩,
     ⟨11012544266240,[],⟨84,0⟩,-8⟩,
     ⟨1981904896,[71,97],⟨84,0⟩,-4⟩]))
    (.node
    (.leaf [⟨13815737352192,[],⟨84,0⟩,-8⟩,
     ⟨2823337984,[71,79],⟨84,0⟩,-4⟩,
     ⟨18621211213824,[],⟨84,0⟩,-8⟩])
    (.leaf [⟨515584,[71,79,89,97],⟨84,0⟩,8⟩,
     ⟨50657703624704,[],⟨84,0⟩,-8⟩,
     ⟨7927619584,[71,97],⟨84,0⟩,-8⟩,
     ⟨11293351936,[71,79],⟨84,0⟩,-8⟩]))))))

def slice9 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨930113536,[],⟨16,12⟩,-8⟩,
     ⟨1691115520,[],⟨16,12⟩,-8⟩,
     ⟨41939664896,[],⟨16,12⟩,-8⟩,
     ⟨50057019392,[],⟨16,12⟩,-8⟩,
     ⟨8900608,[73,79],⟨16,12⟩,4⟩])
    (.leaf [⟨8900608,[73,89],⟨16,12⟩,4⟩,
     ⟨66291728384,[],⟨16,12⟩,-8⟩,
     ⟨74409082880,[],⟨16,12⟩,-8⟩,
     ⟨85570445312,[],⟨16,12⟩,-8⟩,
     ⟨107893170176,[],⟨16,12⟩,-8⟩]))
    (.node
    (.leaf [⟨1744519168,[73],⟨16,12⟩,4⟩,
     ⟨137656803328,[],⟨16,12⟩,-8⟩,
     ⟨150171058176,[],⟨16,12⟩,-8⟩,
     ⟨4307894272,[79],⟨16,12⟩,-4⟩,
     ⟨342281781248,[],⟨16,12⟩,-8⟩])
    (.node
    (.leaf [⟨4307894272,[89],⟨16,12⟩,-4⟩,
     ⟨549274320896,[],⟨16,12⟩,-8⟩,
     ⟨550627213312,[],⟨16,12⟩,-8⟩])
    (.leaf [⟨587155308544,[],⟨16,12⟩,-8⟩,
     ⟨2225152,[71,73,79],⟨16,12⟩,4⟩,
     ⟨2225152,[71,73,89],⟨16,12⟩,4⟩]))))
    (.node
    (.node
    (.leaf [⟨2225152,[73,79,89],⟨16,12⟩,4⟩,
     ⟨1151311446016,[],⟨16,12⟩,-8⟩,
     ⟨1333097463808,[],⟨16,12⟩,-8⟩,
     ⟨1796783538176,[],⟨16,12⟩,-8⟩,
     ⟨34213937152,[73],⟨16,12⟩,-4⟩])
    (.leaf [⟨436129792,[73,89],⟨16,12⟩,4⟩,
     ⟨6288742383616,[],⟨16,12⟩,-8⟩,
     ⟨1076973568,[79,89],⟨16,12⟩,-4⟩,
     ⟨9811175800832,[],⟨16,12⟩,-8⟩,
     ⟨11012544266240,[],⟨16,12⟩,-8⟩]))
    (.node
    (.leaf [⟨1744519168,[73,89],⟨16,12⟩,4⟩,
     ⟨12664425906176,[],⟨16,12⟩,-8⟩,
     ⟨16559545581568,[],⟨16,12⟩,4⟩,
     ⟨556288,[71,73,79,89],⟨16,12⟩,4⟩,
     ⟨25154969534464,[],⟨16,12⟩,-8⟩])
    (.node
    (.leaf [⟨4307894272,[79,89],⟨16,12⟩,-4⟩,
     ⟨8553484288,[71,73],⟨16,12⟩,-4⟩,
     ⟨66238182326272,[],⟨16,12⟩,4⟩])
    (.leaf [⟨68277774450688,[],⟨16,12⟩,-8⟩,
     ⟨2225152,[71,73,79,89],⟨16,12⟩,4⟩,
     ⟨34213937152,[71,73],⟨16,12⟩,-4⟩])))))

def slice10 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨65773568,[],⟨76,0⟩,-8⟩,
     ⟨8475394048,[],⟨76,0⟩,-8⟩,
     ⟨11313053696,[],⟨76,0⟩,-8⟩,
     ⟨4698112,[71,83],⟨76,0⟩,4⟩])
    (.leaf [⟨29663879168,[],⟨76,0⟩,-8⟩,
     ⟨4698112,[71,101],⟨76,0⟩,4⟩,
     ⟨49198628864,[],⟨76,0⟩,-8⟩,
     ⟨118655516672,[],⟨76,0⟩,-8⟩,
     ⟨124443590656,[],⟨76,0⟩,-8⟩]))
    (.node
    (.leaf [⟨2273886208,[83],⟨76,0⟩,-4⟩,
     ⟨2273886208,[101],⟨76,0⟩,-4⟩,
     ⟨409900875776,[],⟨76,0⟩,-16⟩,
     ⟨463835201536,[],⟨76,0⟩,-8⟩])
    (.leaf [⟨469886369792,[],⟨76,0⟩,-16⟩,
     ⟨6784073728,[71],⟨76,0⟩,4⟩,
     ⟨1174528,[71,73,83],⟨76,0⟩,4⟩,
     ⟨576326795264,[],⟨76,0⟩,-8⟩,
     ⟨1174528,[71,73,101],⟨76,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨1174528,[71,83,101],⟨76,0⟩,4⟩,
     ⟨1457767776256,[],⟨76,0⟩,-8⟩,
     ⟨52787986432,[71],⟨76,0⟩,-4⟩,
     ⟨568471552,[83,101],⟨76,0⟩,-4⟩])
    (.leaf [⟨8068575133696,[],⟨76,0⟩,-8⟩,
     ⟨1696018432,[71,101],⟨76,0⟩,4⟩,
     ⟨293632,[71,73,83,101],⟨76,0⟩,4⟩,
     ⟨17069443612672,[],⟨76,0⟩,-8⟩,
     ⟨2273886208,[83,101],⟨76,0⟩,-4⟩]))
    (.node
    (.leaf [⟨25549385433088,[],⟨76,0⟩,4⟩,
     ⟨6784073728,[71,101],⟨76,0⟩,4⟩,
     ⟨1174528,[71,73,83,101],⟨76,0⟩,4⟩,
     ⟨68277774450688,[],⟨76,0⟩,-8⟩])
    (.leaf [⟨13196996608,[71,73],⟨76,0⟩,-4⟩,
     ⟨102197541732352,[],⟨76,0⟩,4⟩,
     ⟨238972210577408,[],⟨76,0⟩,-8⟩,
     ⟨52787986432,[71,73],⟨76,0⟩,-4⟩,
     ⟨955888842309632,[],⟨76,0⟩,-8⟩]))))

def slice11 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨5834752,[],⟨2,1⟩,-8⟩,
     ⟨23339008,[],⟨2,1⟩,-16⟩,
     ⟨396763136,[],⟨2,1⟩,-8⟩,
     ⟨791314432,[],⟨34,12⟩,4⟩,
     ⟨886882304,[],⟨14,1⟩,-8⟩])
    (.node
    (.leaf [⟨956899328,[],⟨2,1⟩,-8⟩,
     ⟨982761472,[],⟨14,1⟩,-8⟩,
     ⟨1003577344,[],⟨2,1⟩,-8⟩])
    (.leaf [⟨1096933376,[],⟨2,1⟩,-8⟩,
     ⟨1587052544,[],⟨2,1⟩,-8⟩,
     ⟨3827597312,[],⟨2,1⟩,-8⟩])))
    (.node
    (.leaf [⟨5694717952,[],⟨2,1⟩,-8⟩,
     ⟨13222608896,[],⟨285,4⟩,4⟩,
     ⟨197828608,[71],⟨34,12⟩,4⟩,
     ⟨41939664896,[],⟨34,12⟩,-8⟩,
     ⟨65069154304,[],⟨2,1⟩,-8⟩])
    (.node
    (.leaf [⟨74591469568,[],⟨2,1⟩,-8⟩,
     ⟨157696,[83,89,97],⟨2,1⟩,4⟩,
     ⟨114000330752,[],⟨14,1⟩,-8⟩])
    (.leaf [⟨157696,[89,97,101],⟨2,1⟩,4⟩,
     ⟨145448697856,[],⟨2,1⟩,-8⟩,
     ⟨145448697856,[],⟨14,1⟩,-8⟩]))))
    (.node
    (.node
    (.leaf [⟨164586684416,[],⟨2,1⟩,-8⟩,
     ⟨166733873152,[],⟨14,1⟩,-8⟩,
     ⟨3454173184,[83],⟨2,1⟩,-4⟩,
     ⟨3454173184,[101],⟨2,1⟩,-4⟩,
     ⟨4241391616,[89],⟨2,1⟩,-4⟩])
    (.node
    (.leaf [⟨700798271488,[],⟨285,4⟩,-8⟩,
     ⟨39424,[83,89,97,101],⟨2,1⟩,4⟩,
     ⟨52086358016,[89],⟨254,25⟩,4⟩])
    (.leaf [⟨5992448,[89,97,101],⟨14,1⟩,4⟩,
     ⟨863543296,[83,101],⟨2,1⟩,-4⟩,
     ⟨1060347904,[83,89],⟨2,1⟩,-4⟩])))
    (.node
    (.leaf [⟨131258580992,[101],⟨14,1⟩,-4⟩,
     ⟨161172881408,[89],⟨14,1⟩,-4⟩,
     ⟨1771872256,[89,97],⟨2,1⟩,-4⟩,
     ⟨208345432064,[89],⟨254,25⟩,4⟩,
     ⟨25154969534464,[],⟨2,1⟩,-8⟩])
    (.node
    (.leaf [⟨25154969534464,[],⟨1000,16⟩,-8⟩,
     ⟨38811089895424,[],⟨2,1⟩,4⟩,
     ⟨79058475679744,[],⟨1000,16⟩,-4⟩])
    (.leaf [⟨40835989504,[71,73],⟨1000,16⟩,4⟩,
     ⟨238972210577408,[],⟨254,25⟩,-8⟩,
     ⟨955888842309632,[],⟨254,25⟩,-8⟩])))))

def slice12 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨17549312,[],⟨14,0⟩,-8⟩,
     ⟨350986240,[],⟨14,0⟩,-8⟩,
     ⟨982761472,[],⟨25,14⟩,4⟩,
     ⟨1403944960,[],⟨14,0⟩,-8⟩])
    (.leaf [⟨1614536704,[],⟨14,0⟩,-8⟩,
     ⟨2035720192,[],⟨14,0⟩,-8⟩,
     ⟨2597298176,[],⟨14,0⟩,-8⟩,
     ⟨544768,[89,101],⟨4,1⟩,4⟩,
     ⟨4947869696,[],⟨33,2⟩,-8⟩]))
    (.node
    (.leaf [⟨10389192704,[],⟨14,0⟩,-8⟩,
     ⟨16566550528,[],⟨14,0⟩,-8⟩,
     ⟨40714403840,[],⟨14,0⟩,-8⟩,
     ⟨51945963520,[],⟨14,0⟩,-8⟩])
    (.leaf [⟨982761472,[89],⟨25,14⟩,-4⟩,
     ⟨114000330752,[],⟨25,14⟩,4⟩,
     ⟨136192,[89,97,101],⟨4,1⟩,4⟩,
     ⟨145448697856,[],⟨14,0⟩,-8⟩,
     ⟨145448697856,[],⟨25,14⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨185116524544,[],⟨142,4⟩,4⟩,
     ⟨238951432192,[],⟨14,0⟩,-8⟩,
     ⟨33431552,[89,97],⟨33,2⟩,4⟩,
     ⟨2983149568,[101],⟨4,1⟩,-4⟩])
    (.leaf [⟨3663020032,[89],⟨4,1⟩,-4⟩,
     ⟨428032,[79,97,101],⟨14,0⟩,4⟩,
     ⟨428032,[89,97,101],⟨14,0⟩,4⟩,
     ⟨469886369792,[],⟨4,1⟩,-8⟩,
     ⟨550627213312,[],⟨142,4⟩,-8⟩]))
    (.node
    (.leaf [⟨732284715008,[],⟨33,2⟩,-4⟩,
     ⟨11512348672,[79],⟨14,0⟩,-4⟩,
     ⟨9375612928,[101],⟨14,0⟩,-4⟩,
     ⟨11512348672,[89],⟨14,0⟩,-4⟩,
     ⟨236118016,[71,79],⟨142,4⟩,4⟩])
    (.leaf [⟨107008,[79,89,97,101],⟨14,0⟩,4⟩,
     ⟨1645355008,[97,101],⟨14,0⟩,-4⟩,
     ⟨2343903232,[79,101],⟨14,0⟩,-4⟩,
     ⟨2878087168,[79,89],⟨14,0⟩,-4⟩,
     ⟨44253468295168,[],⟨14,0⟩,4⟩]))))

def slice13 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨21138944,[],⟨84,12⟩,4⟩,
     ⟨84555776,[],⟨84,12⟩,16⟩,
     ⟨253667328,[],⟨84,12⟩,4⟩])
    (.leaf [⟨338223104,[],⟨84,12⟩,8⟩,
     ⟨422778880,[],⟨84,12⟩,4⟩,
     ⟨930113536,[],⟨84,12⟩,4⟩]))
    (.node
    (.leaf [⟨1014669312,[],⟨84,12⟩,12⟩,
     ⟨1691115520,[],⟨84,12⟩,12⟩,
     ⟨1944782848,[],⟨84,12⟩,4⟩])
    (.leaf [⟨2452117504,[],⟨84,12⟩,4⟩,
     ⟨3128563712,[],⟨84,12⟩,4⟩,
     ⟨3720454144,[],⟨84,12⟩,12⟩])))
    (.node
    (.node
    (.leaf [⟨4735123456,[],⟨84,1⟩,-8⟩,
     ⟨5073346560,[],⟨84,12⟩,4⟩,
     ⟨6764462080,[],⟨84,12⟩,4⟩])
    (.leaf [⟨7779131392,[],⟨84,12⟩,12⟩,
     ⟨8475394048,[],⟨1000,2⟩,4⟩,
     ⟨9808470016,[],⟨84,12⟩,12⟩]))
    (.node
    (.leaf [⟨115490816,[89],⟨84,1⟩,4⟩,
     ⟨10484916224,[],⟨12,6⟩,-8⟩,
     ⟨12514254848,[],⟨84,12⟩,12⟩])
    (.leaf [⟨16572932096,[],⟨84,12⟩,4⟩,
     ⟨18602270720,[],⟨84,12⟩,4⟩,
     ⟨19955163136,[],⟨84,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨20293386240,[],⟨84,12⟩,8⟩,
     ⟨23337394176,[],⟨84,12⟩,4⟩,
     ⟨338223104,[79],⟨84,12⟩,-4⟩])
    (.leaf [⟨29425410048,[],⟨84,12⟩,4⟩,
     ⟨30069948416,[],⟨12,6⟩,4⟩,
     ⟨338223104,[89],⟨84,12⟩,-4⟩]))
    (.node
    (.leaf [⟨31116525568,[],⟨84,12⟩,4⟩,
     ⟨5206016,[73,83],⟨12,6⟩,4⟩,
     ⟨37542764544,[],⟨84,12⟩,4⟩])
    (.leaf [⟨39233880064,[],⟨84,12⟩,4⟩,
     ⟨49042350080,[],⟨84,12⟩,4⟩,
     ⟨50057019392,[],⟨84,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨62571274240,[],⟨84,12⟩,4⟩,
     ⟨66291728384,[],⟨84,12⟩,4⟩,
     ⟨995999744,[71],⟨1308,0⟩,4⟩])
    (.leaf [⟨74409082880,[],⟨84,12⟩,8⟩,
     ⟨79820652544,[],⟨84,12⟩,8⟩,
     ⟨85570445312,[],⟨84,12⟩,4⟩]))
    (.node
    (.leaf [⟨93349576704,[],⟨84,12⟩,8⟩,
     ⟨107893170176,[],⟨84,12⟩,4⟩,
     ⟨117701640192,[],⟨84,12⟩,8⟩])
    (.leaf [⟨125818994688,[],⟨12,6⟩,-8⟩,
     ⟨137656803328,[],⟨84,12⟩,4⟩,
     ⟨150171058176,[],⟨84,12⟩,8⟩,
     ⟨196169400320,[],⟨84,12⟩,8⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨2519711744,[83],⟨12,6⟩,-4⟩,
     ⟨239461957632,[],⟨84,12⟩,4⟩,
     ⟨28872704,[89,97],⟨84,1⟩,4⟩])
    (.leaf [⟨250285096960,[],⟨84,12⟩,8⟩,
     ⟨287827861504,[],⟨84,12⟩,4⟩,
     ⟨33431552,[89,97],⟨50,1⟩,4⟩]))
    (.node
    (.leaf [⟨342281781248,[],⟨84,12⟩,8⟩,
     ⟨431572680704,[],⟨84,12⟩,8⟩,
     ⟨461336313856,[],⟨12,6⟩,-8⟩])
    (.leaf [⟨84555776,[71,79],⟨84,12⟩,-4⟩,
     ⟨482063876096,[],⟨1308,0⟩,-4⟩,
     ⟨7517487104,[71],⟨12,6⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨84555776,[71,89],⟨84,12⟩,-4⟩,
     ⟨550627213312,[],⟨84,12⟩,8⟩,
     ⟨1301504,[71,73,83],⟨12,6⟩,4⟩])
    (.leaf [⟨576326795264,[],⟨1000,2⟩,4⟩,
     ⟨588508200960,[],⟨84,12⟩,4⟩,
     ⟨84555776,[79,89],⟨84,12⟩,-4⟩]))
    (.node
    (.leaf [⟨632427708416,[],⟨84,1⟩,-4⟩,
     ⟨700798271488,[],⟨84,1⟩,-8⟩,
     ⟨8475394048,[83],⟨1000,2⟩,-4⟩])
    (.leaf [⟨732284715008,[],⟨50,1⟩,-4⟩,
     ⟨750855290880,[],⟨84,12⟩,4⟩,
     ⟨878027177984,[],⟨84,12⟩,4⟩,
     ⟨957847830528,[],⟨84,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1151311446016,[],⟨84,12⟩,8⟩,
     ⟨248999936,[71,73],⟨1308,0⟩,4⟩,
     ⟨1300129611776,[],⟨84,12⟩,4⟩])
    (.leaf [⟨1457767776256,[],⟨1000,2⟩,4⟩,
     ⟨16572932096,[89],⟨84,12⟩,-4⟩,
     ⟨1922460123136,[],⟨84,12⟩,4⟩]))
    (.node
    (.leaf [⟨2157863403520,[],⟨84,12⟩,4⟩,
     ⟨2354032803840,[],⟨84,12⟩,4⟩,
     ⟨2452793950208,[],⟨84,12⟩,4⟩])
    (.leaf [⟨2753136066560,[],⟨84,12⟩,4⟩,
     ⟨3003421163520,[],⟨84,12⟩,4⟩,
     ⟨3453934338048,[],⟨84,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨3512108711936,[],⟨84,12⟩,4⟩,
     ⟨66291728384,[89],⟨84,12⟩,-4⟩,
     ⟨7689840492544,[],⟨84,12⟩,4⟩])
    (.leaf [⟨8631453614080,[],⟨84,12⟩,4⟩,
     ⟨9811175800832,[],⟨84,12⟩,4⟩,
     ⟨21138944,[71,79,89],⟨84,12⟩,-4⟩]))
    (.node
    (.leaf [⟨11012544266240,[],⟨84,12⟩,4⟩,
     ⟨12664425906176,[],⟨84,12⟩,4⟩,
     ⟨13815737352192,[],⟨84,12⟩,4⟩])
    (.leaf [⟨325032402944,[71],⟨84,12⟩,4⟩,
     ⟨84555776,[71,79,89],⟨84,12⟩,-4⟩,
     ⟨50657703624704,[],⟨84,12⟩,4⟩,
     ⟨1300129611776,[71],⟨84,12⟩,4⟩]))))))

def slice14 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨4110848,[],⟨153,0⟩,4⟩,
     ⟨16443392,[],⟨153,0⟩,16⟩,
     ⟨65773568,[],⟨153,0⟩,8⟩])
    (.leaf [⟨180877312,[],⟨153,0⟩,4⟩,
     ⟨213764096,[],⟨153,0⟩,4⟩,
     ⟨279537664,[],⟨153,0⟩,4⟩]))
    (.node
    (.leaf [⟨674179072,[],⟨153,0⟩,4⟩,
     ⟨707065856,[],⟨153,0⟩,4⟩,
     ⟨723509248,[],⟨153,0⟩,12⟩])
    (.leaf [⟨772839424,[],⟨153,0⟩,4⟩,
     ⟨855056384,[],⟨153,0⟩,12⟩,
     ⟨1118150656,[],⟨153,0⟩,12⟩])))
    (.node
    (.node
    (.leaf [⟨2696716288,[],⟨153,0⟩,12⟩,
     ⟨2828263424,[],⟨153,0⟩,12⟩,
     ⟨3091357696,[],⟨153,0⟩,12⟩])
    (.leaf [⟨4012187648,[],⟨153,0⟩,4⟩,
     ⟨4472602624,[],⟨153,0⟩,4⟩,
     ⟨4735123456,[],⟨169,0⟩,-8⟩]))
    (.node
    (.leaf [⟨4735123456,[],⟨169,12⟩,4⟩,
     ⟨65773568,[83],⟨153,0⟩,-4⟩,
     ⟨65773568,[101],⟨153,0⟩,-4⟩])
    (.leaf [⟨115490816,[89],⟨169,0⟩,4⟩,
     ⟨10484916224,[],⟨90,0⟩,-8⟩,
     ⟨10786865152,[],⟨153,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨11313053696,[],⟨153,0⟩,4⟩,
     ⟨12299657216,[],⟨153,0⟩,4⟩,
     ⟨12365430784,[],⟨153,0⟩,4⟩])
    (.leaf [⟨14535958528,[],⟨153,0⟩,4⟩,
     ⟨16048750592,[],⟨153,0⟩,8⟩,
     ⟨23744258048,[],⟨153,0⟩,4⟩]))
    (.node
    (.leaf [⟨29663879168,[],⟨153,0⟩,4⟩,
     ⟨30069948416,[],⟨90,0⟩,4⟩,
     ⟨31110897664,[],⟨153,0⟩,4⟩])
    (.leaf [⟨5206016,[73,83],⟨90,0⟩,4⟩,
     ⟨34004934656,[],⟨153,0⟩,4⟩,
     ⟨35057311744,[],⟨153,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨36767424512,[],⟨153,0⟩,4⟩,
     ⟨40187650048,[],⟨153,0⟩,4⟩,
     ⟨45844176896,[],⟨153,0⟩,4⟩])
    (.leaf [⟨49198628864,[],⟨153,0⟩,8⟩,
     ⟨52553080832,[],⟨153,0⟩,4⟩,
     ⟨58143834112,[],⟨153,0⟩,8⟩]))
    (.node
    (.leaf [⟨1103675392,[73],⟨118,12⟩,4⟩,
     ⟨94977032192,[],⟨153,0⟩,4⟩,
     ⟨16443392,[73,83],⟨153,0⟩,-4⟩])
    (.leaf [⟨115958800384,[],⟨153,0⟩,4⟩,
     ⟨118655516672,[],⟨153,0⟩,8⟩,
     ⟨16443392,[73,101],⟨153,0⟩,-4⟩,
     ⟨124443590656,[],⟨153,0⟩,8⟩])))))
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨125818994688,[],⟨90,0⟩,-8⟩,
     ⟨136019738624,[],⟨153,0⟩,8⟩,
     ⟨16443392,[83,101],⟨153,0⟩,-4⟩])
    (.leaf [⟨140229246976,[],⟨153,0⟩,8⟩,
     ⟨147069698048,[],⟨153,0⟩,8⟩,
     ⟨160750600192,[],⟨153,0⟩,8⟩]))
    (.node
    (.leaf [⟨176536256512,[],⟨153,0⟩,4⟩,
     ⟨183376707584,[],⟨153,0⟩,8⟩,
     ⟨208633757696,[],⟨153,0⟩,4⟩])
    (.leaf [⟨2519711744,[83],⟨90,0⟩,-4⟩,
     ⟨210212323328,[],⟨153,0⟩,8⟩,
     ⟨28872704,[89,97],⟨169,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨4735123456,[89],⟨169,12⟩,-4⟩,
     ⟨461336313856,[],⟨90,0⟩,-8⟩,
     ⟨463835201536,[],⟨153,0⟩,8⟩])
    (.leaf [⟨53075968,[97,101],⟨104,0⟩,4⟩,
     ⟨7517487104,[71],⟨90,0⟩,4⟩,
     ⟨534178889728,[],⟨118,12⟩,-4⟩]))
    (.node
    (.leaf [⟨549274320896,[],⟨169,12⟩,4⟩,
     ⟨1301504,[71,73,83],⟨90,0⟩,4⟩,
     ⟨632427708416,[],⟨169,0⟩,-4⟩])
    (.leaf [⟨700798271488,[],⟨169,0⟩,-8⟩,
     ⟨700798271488,[],⟨169,12⟩,4⟩,
     ⟨706145026048,[],⟨153,0⟩,4⟩,
     ⟨739031810048,[],⟨153,0⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨834535030784,[],⟨153,0⟩,4⟩,
     ⟨1427531235328,[],⟨104,0⟩,-4⟩,
     ⟨275918848,[71,73],⟨118,12⟩,4⟩])
    (.leaf [⟨2017143783424,[],⟨153,0⟩,4⟩,
     ⟨2312335556608,[],⟨153,0⟩,4⟩,
     ⟨2383897198592,[],⟨153,0⟩,4⟩]))
    (.node
    (.leaf [⟨23744258048,[101],⟨153,0⟩,-4⟩,
     ⟨4110848,[73,83,101],⟨153,0⟩,-4⟩,
     ⟨2732760203264,[],⟨153,0⟩,4⟩])
    (.leaf [⟨3894058319872,[],⟨153,0⟩,4⟩,
     ⟨4463920513024,[],⟨153,0⟩,4⟩,
     ⟨5102187216896,[],⟨153,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨6029857619968,[],⟨153,0⟩,4⟩,
     ⟨8068575133696,[],⟨153,0⟩,4⟩,
     ⟨9249342226432,[],⟨153,0⟩,4⟩])
    (.leaf [⟨9535588794368,[],⟨153,0⟩,4⟩,
     ⟨94977032192,[101],⟨153,0⟩,-4⟩,
     ⟨16443392,[73,83,101],⟨153,0⟩,-4⟩]))
    (.node
    (.leaf [⟨10931040813056,[],⟨153,0⟩,4⟩,
     ⟨184757952512,[73],⟨153,0⟩,4⟩,
     ⟨15576233279488,[],⟨153,0⟩,4⟩])
    (.leaf [⟨17855682052096,[],⟨153,0⟩,4⟩,
     ⟨20408748867584,[],⟨153,0⟩,4⟩,
     ⟨24119430479872,[],⟨153,0⟩,4⟩,
     ⟨739031810048,[73],⟨153,0⟩,4⟩]))))))

def slice15 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨2121728,[83],⟨21,0⟩,4⟩,
     ⟨180877312,[],⟨21,0⟩,-8⟩,
     ⟨2121728,[101],⟨21,0⟩,4⟩])
    (.leaf [⟨723509248,[],⟨21,0⟩,-24⟩,
     ⟨855056384,[],⟨21,0⟩,-8⟩,
     ⟨1118150656,[],⟨21,0⟩,-8⟩,
     ⟨2696716288,[],⟨285,0⟩,-8⟩]))
    (.node
    (.leaf [⟨3063775232,[],⟨21,0⟩,4⟩,
     ⟨530432,[73,83],⟨21,0⟩,4⟩,
     ⟨3485999104,[],⟨186,0⟩,-8⟩])
    (.leaf [⟨530432,[73,101],⟨21,0⟩,4⟩,
     ⟨4014309376,[],⟨21,0⟩,-8⟩,
     ⟨4387733504,[],⟨21,0⟩,-8⟩,
     ⟨530432,[83,101],⟨21,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨6297288704,[],⟨186,0⟩,4⟩,
     ⟨10484916224,[],⟨594,12⟩,4⟩,
     ⟨12299657216,[],⟨21,0⟩,-8⟩])
    (.leaf [⟨12365430784,[],⟨21,0⟩,-8⟩,
     ⟨23839735808,[],⟨21,0⟩,-4⟩,
     ⟨391626752,[79],⟨50,12⟩,4⟩,
     ⟨31110897664,[],⟨21,0⟩,-8⟩]))
    (.node
    (.leaf [⟨34004934656,[],⟨21,0⟩,-8⟩,
     ⟨391626752,[89],⟨50,12⟩,4⟩,
     ⟨8032256,[71,79],⟨186,0⟩,4⟩,
     ⟨765943808,[101],⟨21,0⟩,4⟩])
    (.leaf [⟨132608,[73,83,101],⟨21,0⟩,4⟩,
     ⟨94977032192,[],⟨21,0⟩,-8⟩,
     ⟨1574322176,[73],⟨186,0⟩,4⟩,
     ⟨118655516672,[],⟨21,0⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨125818994688,[],⟨594,12⟩,4⟩,
     ⟨140229246976,[],⟨21,0⟩,-8⟩,
     ⟨145448697856,[],⟨21,0⟩,-8⟩])
    (.leaf [⟨153383960576,[],⟨186,0⟩,-8⟩,
     ⟨176536256512,[],⟨21,0⟩,-8⟩,
     ⟨181271953408,[],⟨186,0⟩,-8⟩,
     ⟨3887611904,[79],⟨186,0⟩,-4⟩]))
    (.node
    (.leaf [⟨3063775232,[101],⟨21,0⟩,4⟩,
     ⟨530432,[73,83,101],⟨21,0⟩,4⟩,
     ⟨5959933952,[73],⟨21,0⟩,-4⟩,
     ⟨461336313856,[],⟨594,12⟩,4⟩])
    (.leaf [⟨463835201536,[],⟨285,0⟩,-8⟩,
     ⟨502459138048,[],⟨285,0⟩,4⟩,
     ⟨86990848,[73,83],⟨285,0⟩,4⟩,
     ⟨571703853056,[],⟨2001,16⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨97906688,[79,89],⟨50,12⟩,4⟩,
     ⟨10484916224,[71],⟨594,12⟩,-4⟩,
     ⟨2008064,[71,73,79],⟨186,0⟩,4⟩])
    (.leaf [⟨178528256,[71,101],⟨76,4⟩,4⟩,
     ⟨1505413234688,[],⟨50,12⟩,-4⟩,
     ⟨23839735808,[73],⟨21,0⟩,-4⟩,
     ⟨2312335556608,[],⟨21,0⟩,-8⟩]))
    (.node
    (.leaf [⟨5102187216896,[],⟨21,0⟩,-8⟩,
     ⟨9535588794368,[],⟨21,0⟩,-8⟩,
     ⟨15576233279488,[],⟨285,0⟩,-8⟩,
     ⟨24119430479872,[],⟨285,0⟩,-8⟩])
    (.leaf [⟨25154969534464,[],⟨2001,16⟩,4⟩,
     ⟨29728600358912,[],⟨2001,16⟩,4⟩,
     ⟨571703853056,[73],⟨2001,16⟩,-4⟩,
     ⟨68277774450688,[],⟨76,4⟩,-8⟩])))))

def slice16 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨68349952,[],⟨142,0⟩,-8⟩,
     ⟨376864768,[],⟨16,13⟩,4⟩,
     ⟨1366999040,[],⟨142,0⟩,-8⟩])
    (.leaf [⟨2499395584,[],⟨69,0⟩,-8⟩,
     ⟨2696716288,[],⟨1000,0⟩,-8⟩,
     ⟨4647796736,[],⟨142,0⟩,-8⟩,
     ⟨6288195584,[],⟨142,0⟩,-8⟩]))
    (.node
    (.leaf [⟨67551232,[101],⟨69,0⟩,4⟩,
     ⟨94216192,[73],⟨16,13⟩,4⟩,
     ⟨94216192,[97],⟨16,13⟩,4⟩])
    (.leaf [⟨11756191744,[],⟨142,0⟩,-8⟩,
     ⟨12514254848,[],⟨142,0⟩,-8⟩,
     ⟨13943996416,[],⟨16,13⟩,-8⟩,
     ⟨17092640768,[],⟨1869,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨92955934720,[],⟨142,0⟩,-8⟩,
     ⟨118655516672,[],⟨1000,0⟩,-8⟩,
     ⟨140229246976,[],⟨142,0⟩,-8⟩])
    (.leaf [⟨145448697856,[],⟨142,0⟩,-8⟩,
     ⟨150171058176,[],⟨142,0⟩,-8⟩,
     ⟨16887808,[97,101],⟨69,0⟩,4⟩,
     ⟨23554048,[73,97],⟨16,13⟩,4⟩]))
    (.node
    (.leaf [⟨183376707584,[],⟨1000,0⟩,-8⟩,
     ⟨250285096960,[],⟨142,0⟩,-8⟩,
     ⟨454214483968,[],⟨69,0⟩,-4⟩,
     ⟨529871863808,[],⟨1869,0⟩,-8⟩])
    (.leaf [⟨94216192,[73,97],⟨16,13⟩,4⟩,
     ⟨1151311446016,[],⟨142,0⟩,-8⟩,
     ⟨1551767601152,[],⟨1000,0⟩,-8⟩,
     ⟨1551767601152,[],⟨1000,84⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨1927195246592,[],⟨285,254⟩,4⟩,
     ⟨3003421163520,[],⟨142,0⟩,-8⟩,
     ⟨7034427932672,[],⟨142,0⟩,4⟩])
    (.leaf [⟨1217871872,[73,83],⟨142,0⟩,4⟩,
     ⟨7708780986368,[],⟨285,254⟩,12⟩,
     ⟨8068575133696,[],⟨142,0⟩,-8⟩,
     ⟨8068575133696,[],⟨1000,0⟩,-8⟩]))
    (.node
    (.leaf [⟨9535588794368,[],⟨142,0⟩,-8⟩,
     ⟨9811175800832,[],⟨142,0⟩,-8⟩,
     ⟨11012544266240,[],⟨142,0⟩,-8⟩])
    (.leaf [⟨13815737352192,[],⟨142,0⟩,-8⟩,
     ⟨18621211213824,[],⟨1000,0⟩,-8⟩,
     ⟨18621211213824,[],⟨1000,84⟩,4⟩,
     ⟨3007397888,[79,83],⟨142,0⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨20408748867584,[],⟨142,0⟩,-8⟩,
     ⟨20408748867584,[],⟨1000,0⟩,-8⟩,
     ⟨30835123945472,[],⟨285,254⟩,4⟩])
    (.leaf [⟨372917338112,[83],⟨1000,0⟩,-4⟩,
     ⟨8972484608,[71,79],⟨142,0⟩,4⟩,
     ⟨50657703624704,[],⟨142,0⟩,-8⟩,
     ⟨1553408,[71,73,79,83],⟨142,0⟩,4⟩]))
    (.node
    (.leaf [⟨59743052644352,[],⟨285,254⟩,-8⟩,
     ⟨68277774450688,[],⟨1000,0⟩,-8⟩,
     ⟨68277774450688,[],⟨1000,84⟩,4⟩,
     ⟨1112588091392,[71],⟨1000,0⟩,4⟩])
    (.leaf [⟨192622592,[71,73,83],⟨1000,0⟩,4⟩,
     ⟨1551767601152,[71],⟨1000,84⟩,-4⟩,
     ⟨238972210577408,[],⟨285,254⟩,-8⟩,
     ⟨955888842309632,[],⟨285,254⟩,-8⟩])))))

def slice17 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨5834752,[],⟨21,2⟩,4⟩,
     ⟨23339008,[],⟨21,2⟩,8⟩,
     ⟨338223104,[],⟨12,4⟩,-8⟩,
     ⟨396763136,[],⟨21,2⟩,4⟩])
    (.leaf [⟨6381568,[79],⟨12,4⟩,4⟩,
     ⟨6381568,[89],⟨12,4⟩,4⟩,
     ⟨886882304,[],⟨21,14⟩,4⟩,
     ⟨956899328,[],⟨21,2⟩,4⟩]))
    (.node
    (.leaf [⟨1003577344,[],⟨21,2⟩,4⟩,
     ⟨1014669312,[],⟨12,4⟩,-8⟩,
     ⟨1096933376,[],⟨21,2⟩,4⟩,
     ⟨1250787328,[],⟨12,4⟩,4⟩])
    (.leaf [⟨1587052544,[],⟨21,2⟩,4⟩,
     ⟨23339008,[83],⟨21,2⟩,-4⟩,
     ⟨23339008,[101],⟨21,2⟩,-4⟩,
     ⟨3485999104,[],⟨153,16⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨3827597312,[],⟨21,2⟩,4⟩,
     ⟨4014309376,[],⟨21,2⟩,4⟩,
     ⟨4387733504,[],⟨21,2⟩,4⟩,
     ⟨5694717952,[],⟨21,2⟩,4⟩])
    (.leaf [⟨6458146816,[],⟨12,4⟩,-8⟩,
     ⟨7779131392,[],⟨12,4⟩,-8⟩,
     ⟨8142880768,[],⟨12,4⟩,-8⟩,
     ⟨1595392,[71,79],⟨12,4⟩,4⟩]))
    (.node
    (.leaf [⟨1595392,[71,89],⟨12,4⟩,4⟩,
     ⟨1595392,[79,89],⟨12,4⟩,4⟩,
     ⟨1396736,[83,97],⟨20,0⟩,4⟩,
     ⟨12514254848,[],⟨12,4⟩,-16⟩])
    (.leaf [⟨1396736,[97,101],⟨20,0⟩,4⟩,
     ⟨18602270720,[],⟨12,4⟩,-8⟩,
     ⟨24530747392,[],⟨12,4⟩,-4⟩,
     ⟨312696832,[89],⟨12,4⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨37566611456,[],⟨20,0⟩,-4⟩,
     ⟨5834752,[83,101],⟨21,2⟩,-4⟩,
     ⟨65069154304,[],⟨21,2⟩,4⟩,
     ⟨74591469568,[],⟨21,2⟩,4⟩])
    (.leaf [⟨886882304,[101],⟨21,14⟩,-4⟩,
     ⟨1250787328,[89],⟨12,4⟩,4⟩,
     ⟨121862422528,[],⟨14,13⟩,-8⟩,
     ⟨145448697856,[],⟨12,4⟩,-8⟩]))
    (.node
    (.leaf [⟨145448697856,[],⟨21,14⟩,4⟩,
     ⟨153383960576,[],⟨153,16⟩,4⟩,
     ⟨164586684416,[],⟨21,2⟩,4⟩,
     ⟨166733873152,[],⟨21,14⟩,4⟩])
    (.leaf [⟨181271953408,[],⟨153,16⟩,4⟩,
     ⟨398848,[71,79,89],⟨12,4⟩,4⟩,
     ⟨250285096960,[],⟨12,4⟩,-8⟩,
     ⟨3485999104,[73],⟨153,16⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨262237093888,[],⟨21,2⟩,4⟩,
     ⟨349184,[83,97,101],⟨20,0⟩,4⟩,
     ⟨6132686848,[71],⟨12,4⟩,-4⟩,
     ⟨63348736,[79,101],⟨14,10⟩,4⟩])
    (.leaf [⟨550627213312,[],⟨12,4⟩,-8⟩,
     ⟨550627213312,[],⟨14,10⟩,-8⟩,
     ⟨9391652864,[83],⟨20,0⟩,-4⟩,
     ⟨1595392,[71,79,89],⟨12,4⟩,4⟩]))
    (.node
    (.leaf [⟨878027177984,[],⟨12,4⟩,-8⟩,
     ⟨15693725696,[97],⟨20,0⟩,-4⟩,
     ⟨24530747392,[71],⟨12,4⟩,-4⟩,
     ⟨2157863403520,[],⟨12,4⟩,-8⟩])
    (.leaf [⟨3003421163520,[],⟨12,4⟩,-8⟩,
     ⟨743063552,[97,101],⟨14,13⟩,4⟩,
     ⟨11012544266240,[],⟨12,4⟩,-8⟩,
     ⟨11012544266240,[],⟨14,10⟩,-8⟩,
     ⟨19985437294592,[],⟨14,13⟩,-4⟩])))))

def slice18 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨26918912,[],⟨118,0⟩,4⟩,
     ⟨6729728,[71],⟨118,0⟩,4⟩,
     ⟨6729728,[73],⟨118,0⟩,4⟩])
    (.leaf [⟨6729728,[97],⟨118,0⟩,4⟩,
     ⟨2499395584,[],⟨13,4⟩,-8⟩,
     ⟨3257188352,[],⟨118,0⟩,-4⟩]))
    (.node
    (.leaf [⟨4735123456,[],⟨84,25⟩,4⟩,
     ⟨544768,[89,101],⟨9,0⟩,4⟩,
     ⟨67551232,[101],⟨13,4⟩,4⟩])
    (.leaf [⟨8704458752,[],⟨14,6⟩,-8⟩,
     ⟨1682432,[71,73],⟨118,0⟩,4⟩,
     ⟨1682432,[71,97],⟨118,0⟩,4⟩,
     ⟨1682432,[73,97],⟨118,0⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨29663879168,[],⟨153,2⟩,-8⟩,
     ⟨6729728,[71,97],⟨118,0⟩,4⟩,
     ⟨6729728,[73,97],⟨118,0⟩,4⟩])
    (.leaf [⟨723509248,[83],⟨153,2⟩,4⟩,
     ⟨995999744,[71],⟨76,16⟩,4⟩,
     ⟨723509248,[101],⟨153,2⟩,4⟩]))
    (.node
    (.leaf [⟨814297088,[97],⟨118,0⟩,-4⟩,
     ⟨118655516672,[],⟨153,2⟩,-8⟩,
     ⟨136192,[89,97,101],⟨9,0⟩,4⟩])
    (.leaf [⟨136019738624,[],⟨153,2⟩,-8⟩,
     ⟨16887808,[97,101],⟨13,4⟩,4⟩,
     ⟨420608,[71,73,97],⟨118,0⟩,4⟩,
     ⟨2894036992,[83],⟨153,2⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2894036992,[101],⟨153,2⟩,4⟩,
     ⟨2983149568,[101],⟨9,0⟩,-4⟩,
     ⟨3257188352,[97],⟨118,0⟩,-8⟩])
    (.leaf [⟨3663020032,[89],⟨9,0⟩,-4⟩,
     ⟨409900875776,[],⟨9,0⟩,-8⟩,
     ⟨4735123456,[89],⟨84,25⟩,-4⟩]))
    (.node
    (.leaf [⟨454214483968,[],⟨13,4⟩,-4⟩,
     ⟨469886369792,[],⟨9,0⟩,-8⟩,
     ⟨482063876096,[],⟨76,16⟩,-4⟩])
    (.leaf [⟨53075968,[97,101],⟨14,6⟩,4⟩,
     ⟨549274320896,[],⟨9,0⟩,-8⟩,
     ⟨549274320896,[],⟨84,25⟩,4⟩,
     ⟨587155308544,[],⟨13,4⟩,-8⟩])))
    (.node
    (.node
    (.leaf [⟨700798271488,[],⟨84,25⟩,4⟩,
     ⟨1682432,[71,73,97],⟨118,0⟩,8⟩,
     ⟨248999936,[71,73],⟨76,16⟩,4⟩])
    (.leaf [⟨1427531235328,[],⟨14,6⟩,-4⟩,
     ⟨180877312,[83,101],⟨153,2⟩,4⟩,
     ⟨2017143783424,[],⟨153,2⟩,-8⟩,
     ⟨5102187216896,[],⟨153,2⟩,-8⟩]))
    (.node
    (.leaf [⟨723509248,[83,101],⟨153,2⟩,4⟩,
     ⟨6288742383616,[],⟨153,2⟩,-8⟩,
     ⟨8068575133696,[],⟨153,2⟩,-8⟩])
    (.leaf [⟨8129349910528,[],⟨153,2⟩,-4⟩,
     ⟨20408748867584,[],⟨153,2⟩,-8⟩,
     ⟨25154969534464,[],⟨153,2⟩,-8⟩,
     ⟨32517399642112,[],⟨153,2⟩,-4⟩])))))

def slice19 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨26918912,[],⟨16,6⟩,4⟩,
     ⟨6729728,[71],⟨16,6⟩,4⟩,
     ⟨6729728,[73],⟨16,6⟩,4⟩])
    (.leaf [⟨6729728,[97],⟨16,6⟩,4⟩,
     ⟨3257188352,[],⟨16,6⟩,-4⟩,
     ⟨1682432,[71,73],⟨16,6⟩,4⟩]))
    (.node
    (.leaf [⟨1682432,[71,97],⟨16,6⟩,4⟩,
     ⟨1682432,[73,97],⟨16,6⟩,4⟩,
     ⟨14490189824,[],⟨142,16⟩,-8⟩])
    (.leaf [⟨14490189824,[],⟨142,50⟩,4⟩,
     ⟨206716928,[83],⟨76,2⟩,4⟩,
     ⟨206716928,[101],⟨76,2⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨6729728,[71,97],⟨16,6⟩,4⟩,
     ⟨6729728,[73,97],⟨16,6⟩,4⟩,
     ⟨814297088,[97],⟨16,6⟩,-4⟩])
    (.leaf [⟨1103675392,[73],⟨90,16⟩,4⟩,
     ⟨19554304,[83,97],⟨13,2⟩,4⟩,
     ⟨19554304,[97,101],⟨13,2⟩,4⟩]))
    (.node
    (.leaf [⟨420608,[71,73,97],⟨16,6⟩,4⟩,
     ⟨289803796480,[],⟨142,16⟩,-8⟩,
     ⟨289803796480,[],⟨142,50⟩,4⟩])
    (.leaf [⟨3257188352,[97],⟨16,6⟩,-8⟩,
     ⟨51679232,[83,101],⟨76,2⟩,4⟩,
     ⟨525932560384,[],⟨13,2⟩,-4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨534178889728,[],⟨90,16⟩,-4⟩,
     ⟨571703853056,[],⟨142,16⟩,-8⟩,
     ⟨1682432,[71,73,97],⟨16,6⟩,8⟩])
    (.leaf [⟨1127227408384,[],⟨2001,14⟩,4⟩,
     ⟨14490189824,[79],⟨142,50⟩,-4⟩,
     ⟨1333097463808,[],⟨142,50⟩,4⟩]))
    (.node
    (.leaf [⟨275918848,[71,73],⟨90,16⟩,4⟩,
     ⟨1796783538176,[],⟨76,2⟩,-8⟩,
     ⟨2322671403008,[],⟨76,2⟩,-4⟩])
    (.leaf [⟨4888576,[83,97,101],⟨13,2⟩,4⟩,
     ⟨4508909633536,[],⟨2001,14⟩,12⟩,
     ⟨131483140096,[83],⟨13,2⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨13815737352192,[],⟨142,16⟩,-8⟩,
     ⟨18035638534144,[],⟨2001,14⟩,4⟩,
     ⟨258188836864,[73],⟨142,16⟩,4⟩])
    (.leaf [⟨20408748867584,[],⟨13,2⟩,-8⟩,
     ⟨219712159744,[97],⟨13,2⟩,-4⟩,
     ⟨25154969534464,[],⟨142,16⟩,-8⟩]))
    (.node
    (.leaf [⟨29728600358912,[],⟨142,16⟩,-8⟩,
     ⟨637568352256,[79],⟨142,16⟩,-4⟩,
     ⟨50657703624704,[],⟨142,16⟩,-8⟩])
    (.leaf [⟨329322496,[71,73,79],⟨142,16⟩,4⟩,
     ⟨238972210577408,[],⟨2001,14⟩,-16⟩,
     ⟨955888842309632,[],⟨2001,14⟩,-8⟩])))))

def slice20 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨68349952,[],⟨142,2⟩,4⟩,
     ⟨4825088,[101],⟨6,4⟩,4⟩,
     ⟨1366999040,[],⟨142,2⟩,4⟩])
    (.leaf [⟨3485999104,[],⟨2617,0⟩,4⟩,
     ⟨3720454144,[],⟨254,12⟩,-8⟩,
     ⟨4647796736,[],⟨142,2⟩,4⟩,
     ⟨6288195584,[],⟨142,2⟩,4⟩]))
    (.node
    (.leaf [⟨1206272,[71,101],⟨6,4⟩,4⟩,
     ⟨10484916224,[],⟨90,84⟩,4⟩,
     ⟨11756191744,[],⟨142,2⟩,4⟩])
    (.leaf [⟨1206272,[97,101],⟨6,4⟩,4⟩,
     ⟨2387968,[79,97],⟨50,0⟩,4⟩,
     ⟨2387968,[89,97],⟨50,0⟩,4⟩,
     ⟨32443891712,[],⟨6,4⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨41939664896,[],⟨6,4⟩,-8⟩,
     ⟨52306051072,[],⟨50,0⟩,-4⟩,
     ⟨92955934720,[],⟨142,2⟩,4⟩])
    (.leaf [⟨1128759296,[101],⟨54,0⟩,4⟩,
     ⟨125818994688,[],⟨90,84⟩,4⟩,
     ⟨137656803328,[],⟨254,12⟩,-8⟩,
     ⟨153383960576,[],⟨2617,0⟩,4⟩]))
    (.node
    (.leaf [⟨181271953408,[],⟨2617,0⟩,4⟩,
     ⟨188019048448,[],⟨254,1⟩,-8⟩,
     ⟨301568,[71,97,101],⟨6,4⟩,4⟩])
    (.leaf [⟨235123834880,[],⟨142,2⟩,4⟩,
     ⟨3485999104,[73],⟨2617,0⟩,-4⟩,
     ⟨3720454144,[79],⟨254,12⟩,4⟩,
     ⟨3720454144,[89],⟨254,12⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨596992,[79,89,97],⟨50,0⟩,4⟩,
     ⟨427597299712,[],⟨142,2⟩,4⟩,
     ⟨431572680704,[],⟨254,12⟩,-8⟩])
    (.leaf [⟨68349952,[79,83],⟨142,2⟩,-4⟩,
     ⟨461336313856,[],⟨90,84⟩,4⟩,
     ⟨550627213312,[],⟨254,12⟩,-8⟩,
     ⟨8110972928,[71],⟨6,4⟩,-4⟩]))
    (.node
    (.leaf [⟨10484916224,[71],⟨90,84⟩,-4⟩,
     ⟨1439744,[71,79,101],⟨54,0⟩,4⟩,
     ⟨1206272,[71,97,101],⟨6,4⟩,4⟩])
    (.leaf [⟨9179348992,[97],⟨50,0⟩,-4⟩,
     ⟨13076512768,[79],⟨50,0⟩,-4⟩,
     ⟨1081569640448,[],⟨142,2⟩,4⟩,
     ⟨14881816576,[79],⟨254,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨14881816576,[89],⟨254,12⟩,4⟩,
     ⟨32443891712,[71],⟨6,4⟩,-4⟩,
     ⟨2753136066560,[],⟨254,12⟩,-8⟩])
    (.leaf [⟨930113536,[79,89],⟨254,12⟩,4⟩,
     ⟨1270398976,[89,97],⟨254,1⟩,4⟩,
     ⟨11012544266240,[],⟨254,12⟩,-8⟩,
     ⟨12664425906176,[],⟨254,12⟩,-8⟩]))
    (.node
    (.leaf [⟨13815737352192,[],⟨54,0⟩,-8⟩,
     ⟨14301425729536,[],⟨254,12⟩,-4⟩,
     ⟨17069443612672,[],⟨254,12⟩,-8⟩,
     ⟨3720454144,[79,89],⟨254,12⟩,4⟩])
    (.leaf [⟨27826819170304,[],⟨254,1⟩,-4⟩,
     ⟨50657703624704,[],⟨254,12⟩,-8⟩,
     ⟨57205702918144,[],⟨254,12⟩,-4⟩,
     ⟨68277774450688,[],⟨254,12⟩,-8⟩])))))

def slice21 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨17549312,[],⟨14,12⟩,4⟩,
     ⟨70197248,[],⟨14,12⟩,8⟩,
     ⟨3039232,[89],⟨16,1⟩,4⟩,
     ⟨350986240,[],⟨14,12⟩,4⟩])
    (.leaf [⟨1403944960,[],⟨14,12⟩,4⟩,
     ⟨1614536704,[],⟨14,12⟩,4⟩,
     ⟨2035720192,[],⟨14,12⟩,4⟩,
     ⟨2499395584,[],⟨769,0⟩,4⟩]))
    (.node
    (.leaf [⟨2597298176,[],⟨14,12⟩,4⟩,
     ⟨759808,[73,89],⟨16,1⟩,4⟩,
     ⟨4947869696,[],⟨16,1⟩,-8⟩,
     ⟨70197248,[79],⟨14,12⟩,-4⟩])
    (.leaf [⟨70197248,[89],⟨14,12⟩,-4⟩,
     ⟨6458146816,[],⟨14,12⟩,4⟩,
     ⟨759808,[89,97],⟨16,1⟩,4⟩,
     ⟨8142880768,[],⟨14,12⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨80625664,[101],⟨21,4⟩,4⟩,
     ⟨10389192704,[],⟨14,12⟩,4⟩,
     ⟨1396736,[83,97],⟨6,2⟩,4⟩,
     ⟨12514254848,[],⟨142,84⟩,4⟩])
    (.leaf [⟨1396736,[97,101],⟨6,2⟩,4⟩,
     ⟨16566550528,[],⟨14,12⟩,4⟩,
     ⟨16642834432,[],⟨16,1⟩,-4⟩,
     ⟨37566611456,[],⟨6,2⟩,-4⟩]))
    (.node
    (.leaf [⟨40714403840,[],⟨14,12⟩,4⟩,
     ⟨51945963520,[],⟨14,12⟩,4⟩,
     ⟨189952,[73,89,97],⟨16,1⟩,4⟩,
     ⟨17549312,[79,89],⟨14,12⟩,-4⟩])
    (.leaf [⟨137656803328,[],⟨254,142⟩,4⟩,
     ⟨150171058176,[],⟨142,84⟩,4⟩,
     ⟨238951432192,[],⟨14,12⟩,4⟩,
     ⟨250285096960,[],⟨142,84⟩,4⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨2499395584,[101],⟨769,0⟩,-4⟩,
     ⟨269838221312,[],⟨14,12⟩,4⟩,
     ⟨349184,[83,97,101],⟨6,2⟩,4⟩,
     ⟨4160708608,[73],⟨16,1⟩,-4⟩])
    (.leaf [⟨409900875776,[],⟨21,4⟩,-8⟩,
     ⟨409900875776,[],⟨769,0⟩,4⟩,
     ⟨469886369792,[],⟨769,0⟩,4⟩,
     ⟨759808,[73,89,97],⟨16,1⟩,4⟩]))
    (.node
    (.leaf [⟨550627213312,[],⟨142,84⟩,4⟩,
     ⟨550627213312,[],⟨254,142⟩,8⟩,
     ⟨90742784,[79,97],⟨254,0⟩,4⟩,
     ⟨9391652864,[83],⟨6,2⟩,-4⟩])
    (.leaf [⟨90742784,[89,97],⟨254,0⟩,4⟩,
     ⟨1151311446016,[],⟨142,84⟩,4⟩,
     ⟨16642834432,[73],⟨16,1⟩,-4⟩,
     ⟨15693725696,[97],⟨6,2⟩,-4⟩])))
    (.node
    (.node
    (.leaf [⟨1987629940736,[],⟨254,0⟩,-4⟩,
     ⟨2753136066560,[],⟨254,142⟩,4⟩,
     ⟨3003421163520,[],⟨142,84⟩,4⟩,
     ⟨137656803328,[79],⟨254,142⟩,-4⟩])
    (.leaf [⟨11012544266240,[],⟨142,84⟩,4⟩,
     ⟨11012544266240,[],⟨254,142⟩,8⟩,
     ⟨12664425906176,[],⟨254,142⟩,4⟩,
     ⟨13815737352192,[],⟨142,84⟩,4⟩]))
    (.node
    (.leaf [⟨22685696,[79,89,97],⟨254,0⟩,4⟩,
     ⟨348815261696,[97],⟨254,0⟩,-4⟩,
     ⟨496907485184,[79],⟨254,0⟩,-4⟩,
     ⟨550627213312,[79],⟨254,142⟩,-8⟩])
    (.leaf [⟨50657703624704,[],⟨142,84⟩,4⟩,
     ⟨50657703624704,[],⟨254,0⟩,-8⟩,
     ⟨50657703624704,[],⟨254,142⟩,8⟩,
     ⟨68277774450688,[],⟨254,0⟩,-8⟩,
     ⟨12514254848,[71,79],⟨142,84⟩,-4⟩])))))

def slice22 : Batch :=
    (.node
    (.node
    (.node
    (.leaf [⟨4825088,[101],⟨34,0⟩,4⟩,
     ⟨2499395584,[],⟨153,4⟩,4⟩,
     ⟨2696716288,[],⟨12,1⟩,-8⟩,
     ⟨4947869696,[],⟨10,2⟩,-8⟩])
    (.leaf [⟨1206272,[71,101],⟨34,0⟩,4⟩,
     ⟨8704458752,[],⟨34,0⟩,-8⟩,
     ⟨1667072,[79,83],⟨10,2⟩,4⟩,
     ⟨11078402048,[],⟨69,12⟩,4⟩,
     ⟨1206272,[97,101],⟨34,0⟩,4⟩]))
    (.node
    (.leaf [⟨1667072,[79,101],⟨10,2⟩,4⟩,
     ⟨2387968,[79,97],⟨16,2⟩,4⟩,
     ⟨2387968,[89,97],⟨16,2⟩,4⟩,
     ⟨32443891712,[],⟨34,0⟩,-4⟩,
     ⟨36362174464,[],⟨142,14⟩,-8⟩])
    (.leaf [⟨52306051072,[],⟨16,2⟩,-4⟩,
     ⟨118655516672,[],⟨25,2⟩,-8⟩,
     ⟨145448697856,[],⟨142,14⟩,-8⟩,
     ⟨25862144,[83,89],⟨25,2⟩,4⟩,
     ⟨2597298176,[79],⟨142,14⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨301568,[71,97,101],⟨34,0⟩,4⟩,
     ⟨2499395584,[101],⟨153,4⟩,-4⟩,
     ⟨416768,[79,83,101],⟨10,2⟩,4⟩,
     ⟨3394994176,[89],⟨12,1⟩,4⟩,
     ⟨587776,[73,83,89],⟨12,1⟩,4⟩])
    (.leaf [⟨596992,[79,89,97],⟨16,2⟩,4⟩,
     ⟨409900875776,[],⟨153,4⟩,4⟩,
     ⟨427597299712,[],⟨10,2⟩,-8⟩,
     ⟨469886369792,[],⟨153,4⟩,4⟩,
     ⟨8110972928,[71],⟨34,0⟩,-4⟩]))
    (.node
    (.leaf [⟨587155308544,[],⟨69,12⟩,-8⟩,
     ⟨10389192704,[79],⟨142,14⟩,4⟩,
     ⟨1206272,[71,97,101],⟨34,0⟩,4⟩,
     ⟨9179348992,[97],⟨16,2⟩,-4⟩,
     ⟨13076512768,[79],⟨16,2⟩,-4⟩])
    (.leaf [⟨1333097463808,[],⟨10,2⟩,-8⟩,
     ⟨18731220992,[79],⟨10,2⟩,-4⟩,
     ⟨32443891712,[71],⟨34,0⟩,-4⟩,
     ⟨8068575133696,[],⟨12,1⟩,-8⟩,
     ⟨8068575133696,[],⟨25,2⟩,-8⟩]))))

def slice23 : Batch :=
    (.node
    (.node
    (.node
    (.node
    (.leaf [⟨70197248,[],⟨12,2⟩,-16⟩,
     ⟨3039232,[89],⟨33,0⟩,4⟩,
     ⟨376864768,[],⟨237,0⟩,4⟩])
    (.leaf [⟨2696716288,[],⟨2001,0⟩,4⟩,
     ⟨3485999104,[],⟨16,10⟩,-8⟩,
     ⟨759808,[73,89],⟨33,0⟩,4⟩,
     ⟨6297288704,[],⟨16,10⟩,4⟩]))
    (.node
    (.leaf [⟨759808,[89,97],⟨33,0⟩,4⟩,
     ⟨94216192,[73],⟨237,0⟩,4⟩,
     ⟨89341952,[89],⟨25,4⟩,4⟩])
    (.leaf [⟨8475394048,[],⟨12,2⟩,-8⟩,
     ⟨8704458752,[],⟨12,2⟩,-8⟩,
     ⟨94216192,[97],⟨237,0⟩,4⟩,
     ⟨1847296,[79,83],⟨12,2⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨1847296,[83,89],⟨12,2⟩,4⟩,
     ⟨13943996416,[],⟨237,0⟩,-8⟩,
     ⟨16642834432,[],⟨33,0⟩,-4⟩])
    (.leaf [⟨17092640768,[],⟨84,21⟩,4⟩,
     ⟨29663879168,[],⟨2001,2⟩,4⟩,
     ⟨8032256,[71,79],⟨16,10⟩,4⟩,
     ⟨1574322176,[73],⟨16,10⟩,4⟩]))
    (.node
    (.leaf [⟨118655516672,[],⟨2001,0⟩,4⟩,
     ⟨118655516672,[],⟨2001,2⟩,8⟩,
     ⟨189952,[73,89,97],⟨33,0⟩,4⟩])
    (.leaf [⟨140229246976,[],⟨2001,0⟩,4⟩,
     ⟨153383960576,[],⟨16,10⟩,-8⟩,
     ⟨23554048,[73,97],⟨237,0⟩,4⟩,
     ⟨181271953408,[],⟨16,10⟩,-8⟩]))))
    (.node
    (.node
    (.node
    (.leaf [⟨183376707584,[],⟨2001,0⟩,4⟩,
     ⟨235123834880,[],⟨12,2⟩,-8⟩,
     ⟨461824,[79,83,89],⟨12,2⟩,4⟩])
    (.leaf [⟨4160708608,[73],⟨33,0⟩,-4⟩,
     ⟨3887611904,[79],⟨16,10⟩,-4⟩,
     ⟨409900875776,[],⟨25,4⟩,-8⟩,
     ⟨463835201536,[],⟨2001,0⟩,4⟩]))
    (.node
    (.leaf [⟨759808,[73,89,97],⟨33,0⟩,4⟩,
     ⟨529871863808,[],⟨84,21⟩,-8⟩,
     ⟨549274320896,[],⟨25,4⟩,-8⟩])
    (.leaf [⟨576326795264,[],⟨12,2⟩,-8⟩,
     ⟨7101005824,[83],⟨12,2⟩,-4⟩,
     ⟨94216192,[73,97],⟨237,0⟩,4⟩,
     ⟨2008064,[71,73,79],⟨16,10⟩,4⟩])))
    (.node
    (.node
    (.leaf [⟨1081569640448,[],⟨12,2⟩,-8⟩,
     ⟨16642834432,[73],⟨33,0⟩,-4⟩,
     ⟨1457767776256,[],⟨12,2⟩,-8⟩])
    (.leaf [⟨2017143783424,[],⟨2001,2⟩,4⟩,
     ⟨29663879168,[83],⟨2001,2⟩,-4⟩,
     ⟨5102187216896,[],⟨2001,2⟩,4⟩,
     ⟨8068575133696,[],⟨2001,0⟩,4⟩]))
    (.node
    (.leaf [⟨8068575133696,[],⟨2001,2⟩,8⟩,
     ⟨9535588794368,[],⟨2001,0⟩,4⟩,
     ⟨118655516672,[83],⟨2001,2⟩,-8⟩])
    (.leaf [⟨2696716288,[73,83],⟨2001,0⟩,-4⟩,
     ⟨20408748867584,[],⟨2001,0⟩,4⟩,
     ⟨20408748867584,[],⟨2001,2⟩,8⟩,
     ⟨24119430479872,[],⟨2001,0⟩,4⟩])))))

end StraightFive

namespace StraightFive

def plan0 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 7936 ⟨6,0⟩ 4,
      .sub 1 95232 ⟨6,0⟩ 4,
      .sub 1 349184 ⟨6,0⟩ 8,
      .sub 1 412672 ⟨6,0⟩ 4,
      .sub 1 1174528 ⟨6,0⟩ 4])
    (.leaf [.sub 1 1301504 ⟨6,0⟩ 4,
      .sub 1 31744 ⟨6,0⟩ 24,
      .sub 1 4190208 ⟨6,0⟩ 4,
      .sub 1 4952064 ⟨6,0⟩ 4,
      .sub 1 14094336 ⟨6,0⟩ 4,
      .sub 1 15618048 ⟨6,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 380928 ⟨6,0⟩ 20,
      .sub 1 18157568 ⟨6,0⟩ 4,
      .sub 1 51679232 ⟨6,0⟩ 8,
      .sub 1 57266176 ⟨6,0⟩ 8,
      .sub 1 1396736 ⟨6,0⟩ 40,
      .sub 1 61075456 ⟨6,0⟩ 4])
    (.leaf [.sub 1 67678208 ⟨6,0⟩ 4,
      .sub 1 1650688 ⟨6,0⟩ 20,
      .sub 1 4698112 ⟨6,0⟩ 20,
      .sub 1 5206016 ⟨6,0⟩ 20,
      .sub 1 126976 ⟨6,0⟩ 32,
      .sub 1 620150784 ⟨6,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 1 687194112 ⟨6,0⟩ 4,
      .sub 1 16760832 ⟨6,0⟩ 16,
      .sub 1 732905472 ⟨6,0⟩ 4,
      .sub 1 812138496 ⟨6,0⟩ 4,
      .sub 1 19808256 ⟨6,0⟩ 16,
      .sub 1 56377344 ⟨6,0⟩ 16])
    (.leaf [.sub 1 62472192 ⟨6,0⟩ 16,
      .sub 1 1523712 ⟨6,0⟩ 16,
      .sub 1 2687320064 ⟨6,0⟩ 4,
      .sub 1 2977841152 ⟨6,0⟩ 4,
      .sub 1 72630272 ⟨6,0⟩ 16,
      .sub 1 206716928 ⟨6,0⟩ 32]))
    (.branch
    (.leaf [.sub 1 229064704 ⟨6,0⟩ 32,
      .sub 1 5586944 ⟨6,0⟩ 36,
      .sub 1 244301824 ⟨6,0⟩ 16,
      .sub 1 270712832 ⟨6,0⟩ 16,
      .sub 1 6602752 ⟨6,0⟩ 20,
      .sub 1 18792448 ⟨6,0⟩ 20])
    (.leaf [.sub 1 20824064 ⟨6,0⟩ 20,
      .sub 1 507904 ⟨6,0⟩ 8,
      .sub 1 2480603136 ⟨6,0⟩ 12,
      .sub 1 2748776448 ⟨6,0⟩ 12,
      .sub 1 67043328 ⟨6,0⟩ 8,
      .sub 1 2931621888 ⟨6,0⟩ 12]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 3248553984 ⟨6,0⟩ 12,
      .sub 1 79233024 ⟨6,0⟩ 8,
      .sub 1 225509376 ⟨6,0⟩ 8,
      .sub 1 249888768 ⟨6,0⟩ 8,
      .sub 1 10749280256 ⟨6,0⟩ 12,
      .sub 1 11911364608 ⟨6,0⟩ 12])
    (.leaf [.sub 1 290521088 ⟨6,0⟩ 8,
      .sub 1 826867712 ⟨6,0⟩ 20,
      .sub 1 916258816 ⟨6,0⟩ 20,
      .sub 1 22347776 ⟨6,0⟩ 4,
      .sub 1 977207296 ⟨6,0⟩ 12,
      .sub 1 1082851328 ⟨6,0⟩ 12]))
    (.branch
    (.leaf [.sub 1 26411008 ⟨6,0⟩ 4,
      .sub 1 9922412544 ⟨6,0⟩ 4,
      .sub 1 10995105792 ⟨6,0⟩ 4,
      .sub 1 11726487552 ⟨6,0⟩ 4,
      .sub 1 12994215936 ⟨6,0⟩ 4,
      .sub 1 42997121024 ⟨6,0⟩ 4])
    (.leaf [.sub 1 47645458432 ⟨6,0⟩ 4,
      .pair 180877312 3229952 620150784 [(12,667685755027456)] ⟨6,0⟩ 4,
      .pair 12299657216 219636736 42170253312 [(12,3087378931246956544)] ⟨6,0⟩ 4,
      .pair 723509248 51679232 620150784 [(12,10682972080439296)] ⟨6,0⟩ 12,
      .pair 31110897664 555551744 106665934848 [(12,19752815376732258304)] ⟨6,0⟩ 4,
      .pair 34004934656 607230976 116588347392 [(12,23598685325690404864)] ⟨6,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 855056384 183226368 244301824 [(12,14920845302431744)] ⟨6,0⟩ 4,
      .pair 1118150656 239603712 319471616 [(12,25515528357412864)] ⟨6,0⟩ 4,
      .pair 2696716288 192622592 2311471104 [(12,148413851795193856)] ⟨6,0⟩ 4,
      .drop 11 1127227408384 ⟨6,0⟩ 4,
      .drop 3 59327758336 ⟨6,0⟩ 4,
      .drop 0 8475394048 ⟨6,0⟩ 4])
    (.leaf [.pair 2312335556608 41291706368 7928007622656 [(12,109120320945992432091136)] ⟨6,0⟩ 4,
      .pair 118655516672 25426182144 33901576192 [(12,287329217075495305216)] ⟨6,0⟩ 4,
      .pair 5102187216896 1093325832192 1457767776256 [(12,531271722372590819344384)] ⟨6,0⟩ 4,
      .pair 176536256512 3152433152 605267165184 [(12,636021425781033926656)] ⟨6,0⟩ 4,
      .pair 140229246976 30049124352 40065499136 [(12,401311055254204186624)] ⟨6,0⟩ 4,
      .pair 94977032192 20352221184 27136294912 [(12,184094625387759271936)] ⟨6,0⟩ 4]))
    (.branch
    (.leaf [.pair 463835201536 33131085824 397573029888 [(12,4390675391509015035904)] ⟨6,0⟩ 4,
      .pair 12365430784 883245056 10598940672 [(12,3120487315793772544)] ⟨6,0⟩ 4,
      .drop 11 4508909633536 ⟨6,0⟩ 4,
      .drop 3 237311033344 ⟨6,0⟩ 4,
      .drop 0 33901576192 ⟨6,0⟩ 4,
      .pair 409900875776 9245884416 1112588091392 [(12,3428953631876158849024)] ⟨6,0⟩ 4])
    (.leaf [.pair 529871863808 808075264 15304870330368 [(20,99951652565099216896),(12,4122495710899296272384)] ⟨6,0⟩ 4,
      .pair 529871863808 9696903168 1275405860864 [(20,99951652565099216896),(12,4122495710899296272384)] ⟨6,0⟩ 4,
      .pair 9535588794368 681113485312 8173361823744 [(12,1855662319495440158949376)] ⟨6,0⟩ 4,
      .pair 24119430479872 1722816462848 20673797554176 [(12,11872386258640376657084416)] ⟨6,0⟩ 4,
      .pair 15576233279488 1112588091392 13351057096704 [(12,4951409044429173377990656)] ⟨6,0⟩ 4,
      .pair 955888842309632 17493213315072 48953876021248 [(20,325284257334299933053812736),(12,13416316001482044177586847744),(10,856360595839279415590649856)] ⟨6,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check0 : cleared slice0 plan0 = true := by decide +kernel

def plan1 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 13568 ⟨16,0⟩ 4,
      .sub 0 162816 ⟨16,0⟩ 4,
      .sub 0 596992 ⟨16,0⟩ 8,
      .sub 0 705536 ⟨16,0⟩ 4,
      .sub 0 2008064 ⟨16,0⟩ 4])
    (.leaf [.sub 0 2225152 ⟨16,0⟩ 4,
      .sub 0 54272 ⟨16,0⟩ 24,
      .sub 0 7163904 ⟨16,0⟩ 4,
      .sub 0 8466432 ⟨16,0⟩ 4,
      .sub 0 24096768 ⟨16,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 26701824 ⟨16,0⟩ 4,
      .sub 0 651264 ⟨16,0⟩ 20,
      .sub 0 31043584 ⟨16,0⟩ 4,
      .sub 0 88354816 ⟨16,0⟩ 8,
      .sub 0 97906688 ⟨16,0⟩ 8])
    (.leaf [.sub 0 2387968 ⟨16,0⟩ 40,
      .sub 0 104419328 ⟨16,0⟩ 4,
      .sub 0 115707904 ⟨16,0⟩ 4,
      .sub 0 2822144 ⟨16,0⟩ 20,
      .sub 0 8032256 ⟨16,0⟩ 20,
      .sub 0 8900608 ⟨16,0⟩ 20])))
    (.branch
    (.branch
    (.leaf [.sub 0 217088 ⟨16,0⟩ 32,
      .sub 0 1060257792 ⟨16,0⟩ 4,
      .sub 0 1174880256 ⟨16,0⟩ 4,
      .sub 0 28655616 ⟨16,0⟩ 16,
      .sub 0 1253031936 ⟨16,0⟩ 4])
    (.leaf [.sub 0 1388494848 ⟨16,0⟩ 4,
      .sub 0 33865728 ⟨16,0⟩ 16,
      .sub 0 96387072 ⟨16,0⟩ 16,
      .sub 0 106807296 ⟨16,0⟩ 16,
      .sub 0 2605056 ⟨16,0⟩ 20,
      .sub 0 4594450432 ⟨16,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 5091147776 ⟨16,0⟩ 4,
      .sub 0 124174336 ⟨16,0⟩ 16,
      .sub 0 353419264 ⟨16,0⟩ 32,
      .sub 0 391626752 ⟨16,0⟩ 32,
      .sub 0 9551872 ⟨16,0⟩ 36])
    (.leaf [.sub 0 417677312 ⟨16,0⟩ 16,
      .sub 0 462831616 ⟨16,0⟩ 16,
      .sub 0 11288576 ⟨16,0⟩ 16,
      .sub 0 32129024 ⟨16,0⟩ 20,
      .sub 0 35602432 ⟨16,0⟩ 20,
      .sub 0 868352 ⟨16,0⟩ 8]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 4241031168 ⟨16,0⟩ 12,
      .sub 0 4699521024 ⟨16,0⟩ 12,
      .sub 0 114622464 ⟨16,0⟩ 8,
      .sub 0 5012127744 ⟨16,0⟩ 12,
      .sub 0 5553979392 ⟨16,0⟩ 12])
    (.leaf [.sub 0 135462912 ⟨16,0⟩ 8,
      .sub 0 385548288 ⟨16,0⟩ 12,
      .sub 0 427229184 ⟨16,0⟩ 12,
      .sub 0 10420224 ⟨16,0⟩ 4,
      .sub 0 18377801728 ⟨16,0⟩ 12]))
    (.branch
    (.leaf [.sub 0 20364591104 ⟨16,0⟩ 12,
      .sub 0 496697344 ⟨16,0⟩ 8,
      .sub 0 1413677056 ⟨16,0⟩ 20,
      .sub 0 1566507008 ⟨16,0⟩ 20,
      .sub 0 38207488 ⟨16,0⟩ 4])
    (.leaf [.sub 0 1670709248 ⟨16,0⟩ 8,
      .sub 0 1851326464 ⟨16,0⟩ 8,
      .sub 0 16964124672 ⟨16,0⟩ 4,
      .sub 0 18798084096 ⟨16,0⟩ 4,
      .sub 0 20048510976 ⟨16,0⟩ 4,
      .sub 0 22215917568 ⟨16,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 73511206912 ⟨16,0⟩ 4,
      .sub 0 81458364416 ⟨16,0⟩ 4,
      .pair 1014669312 26701824 1388494848 [(14,2851949619707904)] ⟨16,0⟩ 4,
      .pair 18602270720 6363934720 1958133760 [(14,958571955512934400)] ⟨16,0⟩ 4,
      .pair 7779131392 204713984 10645127168 [(14,167631260980609024)] ⟨16,0⟩ 4])
    (.leaf [.pair 12514254848 329322496 17124769792 [(14,433813225486680064)] ⟨16,0⟩ 8,
      .pair 338223104 8900608 462831616 [(14,316883291078656)] ⟨16,0⟩ 4,
      .pair 2157863403520 14196469760 11811462840320 [(14,12898544233382045286400)] ⟨16,0⟩ 4,
      .pair 250285096960 6586449920 342495395840 [(14,173525290194672025600)] ⟨16,0⟩ 4,
      .pair 550627213312 14490189824 753489870848 [(14,839862404542212603904)] ⟨16,0⟩ 4,
      .pair 550627213312 14490189824 753489870848 [(14,839862404542212603904)] ⟨16,0⟩ 4]))
    (.branch
    (.leaf [.pair 878027177984 300377718784 92423913472 [(14,2135544945369935773696)] ⟨16,0⟩ 4,
      .pair 41939664896 818855936 53688467456 [(19,1830317889270317056),(14,3381778482391416832)] ⟨16,0⟩ 4,
      .drop 6 7708780986368 ⟨16,0⟩ 8,
      .drop 3 405725315072 ⟨16,0⟩ 8,
      .drop 0 57960759296 ⟨16,0⟩ 8])
    (.leaf [.pair 549274320896 1032470528 10522939621376 [(14,835740386691861446656)] ⟨16,0⟩ 4,
      .pair 587155308544 202364223488 42580508672 [(19,358742306296982142976),(14,662828582548717699072)] ⟨16,0⟩ 4,
      .pair 700798271488 258188836864 68499079168 [(14,1360438275126228680704)] ⟨16,0⟩ 4,
      .pair 3003421163520 79037399040 4109944750080 [(14,24987641788032771686400)] ⟨16,0⟩ 4,
      .pair 11012544266240 289803796480 15069797416960 [(14,335944961816885041561600)] ⟨16,0⟩ 4,
      .pair 955888842309632 11360308822016 69321068118016 [(19,950804868732620720029302784),(14,1756750269929800610137243648),(5,787508741692669239027040256)] ⟨16,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check1 : cleared slice1 plan1 = true := by decide +kernel

def plan2 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 9728 ⟨4,0⟩ 4,
      .sub 0 116736 ⟨4,0⟩ 4,
      .sub 0 428032 ⟨4,0⟩ 4,
      .sub 0 38912 ⟨4,0⟩ 16,
      .sub 0 1439744 ⟨4,0⟩ 4,
      .sub 0 1595392 ⟨4,0⟩ 8,
      .sub 0 1828864 ⟨4,0⟩ 4,
      .sub 0 466944 ⟨4,0⟩ 12])
    (.leaf [.sub 0 17276928 ⟨4,0⟩ 4,
      .sub 0 19144704 ⟨4,0⟩ 8,
      .sub 0 21946368 ⟨4,0⟩ 4,
      .sub 0 1712128 ⟨4,0⟩ 12,
      .sub 0 63348736 ⟨4,0⟩ 4,
      .sub 0 70197248 ⟨4,0⟩ 8,
      .sub 0 80470016 ⟨4,0⟩ 4,
      .sub 0 155648 ⟨4,0⟩ 8]))
    (.branch
    (.leaf [.sub 0 5758976 ⟨4,0⟩ 12,
      .sub 0 236118016 ⟨4,0⟩ 4,
      .sub 0 270671872 ⟨4,0⟩ 4,
      .sub 0 6381568 ⟨4,0⟩ 28,
      .sub 0 299933696 ⟨4,0⟩ 4,
      .sub 0 7315456 ⟨4,0⟩ 16,
      .sub 0 1867776 ⟨4,0⟩ 4,
      .sub 0 69107712 ⟨4,0⟩ 8])
    (.leaf [.sub 0 2833416192 ⟨4,0⟩ 4,
      .sub 0 3248062464 ⟨4,0⟩ 4,
      .sub 0 76578816 ⟨4,0⟩ 20,
      .sub 0 3599204352 ⟨4,0⟩ 4,
      .sub 0 87785472 ⟨4,0⟩ 12,
      .sub 0 6848512 ⟨4,0⟩ 4,
      .sub 0 253394944 ⟨4,0⟩ 8,
      .sub 0 10389192704 ⟨4,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 11909562368 ⟨4,0⟩ 4,
      .sub 0 280788992 ⟨4,0⟩ 20,
      .sub 0 13197082624 ⟨4,0⟩ 4,
      .sub 0 321880064 ⟨4,0⟩ 12,
      .sub 0 944472064 ⟨4,0⟩ 12,
      .sub 0 1082687488 ⟨4,0⟩ 12,
      .sub 0 25526272 ⟨4,0⟩ 8,
      .sub 0 1199734784 ⟨4,0⟩ 12])
    (.leaf [.sub 0 29261824 ⟨4,0⟩ 8,
      .sub 0 11333664768 ⟨4,0⟩ 8,
      .sub 0 12992249856 ⟨4,0⟩ 8,
      .sub 0 306315264 ⟨4,0⟩ 4,
      .sub 0 14396817408 ⟨4,0⟩ 8,
      .sub 0 351141888 ⟨4,0⟩ 4,
      .sub 0 41556770816 ⟨4,0⟩ 8,
      .sub 0 47638249472 ⟨4,0⟩ 8]))
    (.branch
    (.leaf [.sub 0 1123155968 ⟨4,0⟩ 4,
      .sub 0 52788330496 ⟨4,0⟩ 8,
      .sub 0 1287520256 ⟨4,0⟩ 4,
      .drop 11 17549312 ⟨4,0⟩ 4,
      .drop 11 31907840 ⟨4,0⟩ 4,
      .drop 11 1614536704 ⟨4,0⟩ 4,
      .drop 11 2035720192 ⟨4,0⟩ 4,
      .drop 11 2597298176 ⟨4,0⟩ 4])
    (.branch
    (.leaf [.drop 11 2833416192 ⟨4,0⟩ 4,
      .drop 11 1403944960 ⟨4,0⟩ 4,
      .drop 11 1250787328 ⟨4,0⟩ 4,
      .drop 11 238951432192 ⟨4,0⟩ 4])
    (.leaf [.drop 11 6458146816 ⟨4,0⟩ 4,
      .drop 11 21722857472 ⟨4,0⟩ 6,
      .drop 11 944472064 ⟨4,0⟩ 4,
      .drop 11 185116524544 ⟨4,0⟩ 4,
      .drop 11 955805728768 ⟨4,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check2 : cleared slice2 plan2 = true := by decide +kernel

def plan3 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 3584 ⟨1,0⟩ 4,
      .sub 1 157696 ⟨1,0⟩ 4,
      .sub 1 186368 ⟨1,0⟩ 4,
      .sub 1 415744 ⟨1,0⟩ 4,
      .sub 1 530432 ⟨1,0⟩ 8,
      .sub 1 587776 ⟨1,0⟩ 4,
      .sub 1 14336 ⟨1,0⟩ 16,
      .sub 1 18292736 ⟨1,0⟩ 4])
    (.leaf [.sub 1 23339008 ⟨1,0⟩ 8,
      .sub 1 25862144 ⟨1,0⟩ 4,
      .sub 1 630784 ⟨1,0⟩ 12,
      .sub 1 21618688 ⟨1,0⟩ 4,
      .sub 1 27582464 ⟨1,0⟩ 8,
      .sub 1 30564352 ⟨1,0⟩ 4,
      .sub 1 745472 ⟨1,0⟩ 12,
      .sub 1 61530112 ⟨1,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 68182016 ⟨1,0⟩ 4,
      .sub 1 1662976 ⟨1,0⟩ 16,
      .sub 1 86990848 ⟨1,0⟩ 4,
      .sub 1 2121728 ⟨1,0⟩ 28,
      .sub 1 2351104 ⟨1,0⟩ 12,
      .sub 1 57344 ⟨1,0⟩ 8,
      .sub 1 2707324928 ⟨1,0⟩ 4,
      .sub 1 3000008704 ⟨1,0⟩ 4])
    (.leaf [.sub 1 73170944 ⟨1,0⟩ 12,
      .sub 1 3827597312 ⟨1,0⟩ 4,
      .sub 1 93356032 ⟨1,0⟩ 20,
      .sub 1 103448576 ⟨1,0⟩ 8,
      .sub 1 2523136 ⟨1,0⟩ 4,
      .sub 1 3199565824 ⟨1,0⟩ 4,
      .sub 1 3545464832 ⟨1,0⟩ 4,
      .sub 1 86474752 ⟨1,0⟩ 12])))
    (.branch
    (.branch
    (.leaf [.sub 1 4523524096 ⟨1,0⟩ 4,
      .sub 1 110329856 ⟨1,0⟩ 20,
      .sub 1 122257408 ⟨1,0⟩ 8,
      .sub 1 2981888 ⟨1,0⟩ 4,
      .sub 1 246120448 ⟨1,0⟩ 12,
      .sub 1 272728064 ⟨1,0⟩ 12,
      .sub 1 6651904 ⟨1,0⟩ 8,
      .sub 1 347963392 ⟨1,0⟩ 12])
    (.leaf [.sub 1 8486912 ⟨1,0⟩ 8,
      .sub 1 10829299712 ⟨1,0⟩ 8,
      .sub 1 12000034816 ⟨1,0⟩ 8,
      .sub 1 292683776 ⟨1,0⟩ 4,
      .sub 1 15310389248 ⟨1,0⟩ 8,
      .sub 1 373424128 ⟨1,0⟩ 4,
      .sub 1 12798263296 ⟨1,0⟩ 8,
      .sub 1 14181859328 ⟨1,0⟩ 8]))
    (.branch
    (.leaf [.sub 1 345899008 ⟨1,0⟩ 4,
      .sub 1 18094096384 ⟨1,0⟩ 8,
      .sub 1 441319424 ⟨1,0⟩ 4,
      .drop 6 956899328 ⟨1,0⟩ 4,
      .drop 6 2121728 ⟨1,0⟩ 4,
      .pair 36362174464 956899328 125614784512 [(1,120200702886397607936)] ⟨1,0⟩ 4,
      .drop 6 1587052544 ⟨1,0⟩ 4,
      .drop 6 3827597312 ⟨1,0⟩ 4])
    (.leaf [.drop 6 4014309376 ⟨1,0⟩ 4,
      .drop 6 5915377664 ⟨1,0⟩ 4,
      .drop 6 14962425856 ⟨1,0⟩ 2,
      .drop 9 10786865152 ⟨1,0⟩ 4,
      .drop 6 347963392 ⟨1,0⟩ 2,
      .drop 6 364937216 ⟨1,0⟩ 4,
      .pair 145448697856 3827597312 260276617216 [(15,58602004731318501376)] ⟨1,0⟩ 4,
      .drop 6 658346737664 ⟨1,0⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check3 : cleared slice3 plan3 = true := by decide +kernel

def plan4 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 37888 ⟨10,0⟩ 4,
      .sub 1 454656 ⟨10,0⟩ 4,
      .sub 1 757760 ⟨10,0⟩ 4,
      .sub 1 1667072 ⟨10,0⟩ 8,
      .sub 1 1970176 ⟨10,0⟩ 4,
      .sub 1 3485696 ⟨10,0⟩ 4,
      .sub 1 151552 ⟨10,0⟩ 8])
    (.leaf [.sub 1 9093120 ⟨10,0⟩ 4,
      .sub 1 20004864 ⟨10,0⟩ 4,
      .sub 1 23642112 ⟨10,0⟩ 4,
      .sub 1 41828352 ⟨10,0⟩ 4,
      .sub 1 1818624 ⟨10,0⟩ 8,
      .sub 1 33341440 ⟨10,0⟩ 8,
      .sub 1 39403520 ⟨10,0⟩ 4,
      .sub 1 3031040 ⟨10,0⟩ 8]))
    (.branch
    (.leaf [.sub 1 29704192 ⟨10,0⟩ 4,
      .sub 1 86687744 ⟨10,0⟩ 4,
      .sub 1 153370624 ⟨10,0⟩ 8,
      .sub 1 6668288 ⟨10,0⟩ 12,
      .sub 1 181256192 ⟨10,0⟩ 4,
      .sub 1 7880704 ⟨10,0⟩ 4,
      .sub 1 13942784 ⟨10,0⟩ 8,
      .sub 1 400097280 ⟨10,0⟩ 4])
    (.leaf [.sub 1 472842240 ⟨10,0⟩ 4,
      .sub 1 36372480 ⟨10,0⟩ 8,
      .sub 1 1840447488 ⟨10,0⟩ 4,
      .sub 1 80019456 ⟨10,0⟩ 4,
      .sub 1 2175074304 ⟨10,0⟩ 4,
      .sub 1 94568448 ⟨10,0⟩ 4,
      .sub 1 167313408 ⟨10,0⟩ 8,
      .sub 1 1733754880 ⟨10,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 1 133365760 ⟨10,0⟩ 12,
      .sub 1 157614080 ⟨10,0⟩ 4,
      .sub 1 1306984448 ⟨10,0⟩ 4,
      .sub 1 1544617984 ⟨10,0⟩ 4,
      .sub 1 118816768 ⟨10,0⟩ 8,
      .sub 1 7975272448 ⟨10,0⟩ 4,
      .sub 1 346750976 ⟨10,0⟩ 4,
      .sub 1 613482496 ⟨10,0⟩ 12])
    (.leaf [.sub 1 725024768 ⟨10,0⟩ 4,
      .sub 1 1600389120 ⟨10,0⟩ 4,
      .sub 1 1891368960 ⟨10,0⟩ 4,
      .sub 1 7361789952 ⟨10,0⟩ 4,
      .sub 1 8700297216 ⟨10,0⟩ 4,
      .sub 1 6935019520 ⟨10,0⟩ 4,
      .sub 1 5227937792 ⟨10,0⟩ 4,
      .sub 1 6178471936 ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 31901089792 ⟨10,0⟩ 4,
      .pair 4110848 217856 1856512 [(16,17584881664)] ⟨10,0⟩ 4,
      .pair 5834752 416768 81686528 [] ⟨10,0⟩ 4,
      .pair 213764096 11328512 96538624 [(16,47549520019456)] ⟨10,0⟩ 4,
      .pair 279537664 14814208 126242816 [(16,81312492814336)] ⟨10,0⟩ 4,
      .pair 16443392 871424 7426048 [(16,281358106624)] ⟨10,0⟩ 16,
      .pair 674179072 35728384 304467968 [(16,472962977234944)] ⟨10,0⟩ 4,
      .pair 707065856 37471232 319320064 [(16,520231139147776)] ⟨10,0⟩ 4])
    (.leaf [.pair 772839424 40956928 349024256 [(16,621520057532416)] ⟨10,0⟩ 4,
      .pair 396763136 28340224 5554683904 [] ⟨10,0⟩ 4,
      .pair 23339008 1667072 326746112 [] ⟨10,0⟩ 8,
      .pair 956899328 17087488 53586362368 [] ⟨10,0⟩ 4,
      .pair 1003577344 71684096 14050082816 [] ⟨10,0⟩ 4,
      .pair 1096933376 78352384 15357067264 [] ⟨10,0⟩ 4,
      .pair 14535958528 770338816 6564626432 [(16,219868980569964544)] ⟨10,0⟩ 4,
      .pair 855056384 45314048 386154496 [(16,760792320311296)] ⟨10,0⟩ 8]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.pair 35057311744 1857875968 15832334336 [(16,1278891890443288576)] ⟨10,0⟩ 4,
      .pair 36767424512 1948504064 16604643328 [(16,1406705000255586304)] ⟨10,0⟩ 4,
      .pair 40187650048 2129760256 18149261312 [(16,1680590235567652864)] ⟨10,0⟩ 4,
      .pair 1118150656 59256832 504971264 [(16,1300999885029376)] ⟨10,0⟩ 8,
      .pair 45844176896 2429530112 20703821824 [(16,2186980806734381056)] ⟨10,0⟩ 4,
      .pair 52553080832 2785071104 23733649408 [(16,2873908746029891584)] ⟨10,0⟩ 4,
      .pair 23744258048 1258336256 10723213312 [(16,586669917013540864)] ⟨10,0⟩ 4,
      .pair 65773568 3485696 29704192 [(16,4501729705984)] ⟨10,0⟩ 4])
    (.leaf [.pair 2696716288 142913536 1217871872 [(16,7567407635759104)] ⟨10,0⟩ 8,
      .pair 115958800384 6145282048 52368490496 [(16,13992136718518583296)] ⟨10,0⟩ 4,
      .pair 2828263424 149884928 1277280256 [(16,8323698226364416)] ⟨10,0⟩ 12,
      .pair 3091357696 163827712 1396097024 [(16,9944320920518656)] ⟨10,0⟩ 12,
      .pair 4012187648 212627456 1811955712 [(16,16750936235966464)] ⟨10,0⟩ 4,
      .pair 137656803328 2939047936 98697330688 [(18,6745957815052926976)] ⟨10,0⟩ 4,
      .pair 886882304 326746112 2407251968 [] ⟨10,0⟩ 4,
      .pair 2499395584 29704192 5033345024 [(16,6500497695440896)] ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.pair 2499395584 3485696 42892853248 [(16,6500497695440896)] ⟨10,0⟩ 4,
      .pair 2753136066560 58780958720 1973946613760 [(18,2698383126021170790400)] ⟨10,0⟩ 4,
      .pair 49198628864 2607300608 22218735616 [(16,2518735777416871936)] ⟨10,0⟩ 4,
      .pair 2017143783424 106899324928 910968160256 [(16,4233994841837761724416)] ⟨10,0⟩ 4,
      .pair 1587052544 113360896 22218735616 [] ⟨10,0⟩ 4,
      .pair 65069154304 1161949184 3643872641024 [] ⟨10,0⟩ 4,
      .pair 74591469568 5327962112 1044280573952 [] ⟨10,0⟩ 4,
      .pair 118655516672 13396590592 25152782336 [(16,14650501182829625344)] ⟨10,0⟩ 4])
    (.leaf [.pair 124443590656 6594936832 56200331264 [(16,16114679766241509376)] ⟨10,0⟩ 4,
      .pair 136019738624 7208419328 61428269056 [(16,19252205302124118016)] ⟨10,0⟩ 4,
      .pair 3827597312 273399808 53586362368 [] ⟨10,0⟩ 4,
      .pair 164586684416 11756191744 2304213581824 [] ⟨10,0⟩ 4,
      .pair 4947869696 286736384 61428269056 [(20,8715348710785024)] ⟨10,0⟩ 4,
      .pair 5694717952 406765568 79726051328 [] ⟨10,0⟩ 4,
      .pair 58143834112 3081355264 26258505728 [(16,3517903689119432704)] ⟨10,0⟩ 8,
      .pair 2383897198592 126335565824 1076598734848 [(16,5913596101409766375424)] ⟨10,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 2732760203264 144823697408 1234149769216 [(16,7771049249264826843136)] ⟨10,0⟩ 4,
      .pair 140229246976 7431503872 63329337344 [(16,20462270247092617216)] ⟨10,0⟩ 4,
      .pair 6029857619968 319554666496 2723161505792 [(16,37834737686874249232384)] ⟨10,0⟩ 4,
      .pair 147069698048 7794016256 66418573312 [(16,22507280004089380864)] ⟨10,0⟩ 8,
      .pair 160750600192 8519041024 72597045248 [(16,26889443769082445824)] ⟨10,0⟩ 8,
      .pair 208633757696 11056627712 94221697024 [(16,45294531582053318656)] ⟨10,0⟩ 4,
      .pair 4472602624 237027328 2019885056 [(16,20815998160470016)] ⟨10,0⟩ 4,
      .pair 183376707584 9718120448 82815287296 [(16,34991692907750096896)] ⟨10,0⟩ 8])
    (.leaf [.pair 210212323328 11140284416 94934597632 [(16,45982539936478265344)] ⟨10,0⟩ 8,
      .pair 94977032192 5033345024 42892853248 [(16,9386718672216653824)] ⟨10,0⟩ 4,
      .pair 3894058319872 206367145984 1758606983168 [(16,15779074087996195078144)] ⟨10,0⟩ 4,
      .pair 4463920513024 236567216128 2015964102656 [(16,20735261546926588297216)] ⟨10,0⟩ 4,
      .pair 10786865152 571654144 4871487488 [(16,121078522172145664)] ⟨10,0⟩ 4,
      .pair 463835201536 24581128192 209473961984 [(16,223874187496297332736)] ⟨10,0⟩ 6,
      .pair 13943996416 655310848 5109121024 [(20,69218595959209984),(16,145567931772698624)] ⟨10,0⟩ 4,
      .pair 13943996416 599539712 5584388096 [(20,69218595959209984),(16,145567931772698624)] ⟨10,0⟩ 4]))
    (.branch
    (.leaf [.pair 16048750592 850509824 7247822848 [(16,268014979775463424)] ⟨10,0⟩ 8,
      .pair 12664425906176 270392410112 9080154423296 [(18,57097786946607973924864)] ⟨10,0⟩ 4,
      .pair 550627213312 11756191744 394789322752 [(18,107935325040846831616)] ⟨10,0⟩ 4,
      .pair 166733873152 313409536 9051267399680 [(13,567350703189127069696)] ⟨10,0⟩ 4,
      .pair 188019048448 56200331264 452563369984 [(20,12584963538373574656)] ⟨10,0⟩ 4,
      .drop 8 26379747328 ⟨10,0⟩ 4,
      .pair 11012544266240 235123834880 7895786455040 [(18,43174130016338732646400)] ⟨10,0⟩ 4,
      .pair 9249342226432 490172514304 4177122295808 [(16,89022197317021921705984)] ⟨10,0⟩ 4])
    (.leaf [.pair 20408748867584 1081569640448 9216854327296 [(16,433420426992831636176896)] ⟨10,0⟩ 4,
      .pair 706145026048 37422432256 318904205312 [(16,518877000845297188864)] ⟨10,0⟩ 4,
      .pair 10931040813056 579294789632 4936599076864 [(16,124336787988237229490176)] ⟨10,0⟩ 4,
      .pair 24119430479872 1278218665984 10892646023168 [(16,605355802989987987718144)] ⟨10,0⟩ 4,
      .pair 834535030784 44226510848 376886788096 [(16,724712505312853098496)] ⟨10,0⟩ 4,
      .pair 15576233279488 825468583936 7034427932672 [(16,252465185407939121250304)] ⟨10,0⟩ 4,
      .pair 17855682052096 946268864512 8063856410624 [(16,331764184750825412755456)] ⟨10,0⟩ 4,
      .pair 50657703624704 1081569640448 36320617693184 [(18,913564591145727582797824)] ⟨10,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check4 : cleared slice4 plan4 = true := by decide +kernel

def plan5 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 41984 ⟨12,0⟩ 4,
      .sub 0 503808 ⟨12,0⟩ 4,
      .sub 0 1847296 ⟨12,0⟩ 8,
      .sub 0 2183168 ⟨12,0⟩ 4,
      .sub 0 2854912 ⟨12,0⟩ 4,
      .sub 0 167936 ⟨12,0⟩ 8,
      .sub 0 7221248 ⟨12,0⟩ 4])
    (.leaf [.sub 0 22167552 ⟨12,0⟩ 4,
      .sub 0 26198016 ⟨12,0⟩ 4,
      .sub 0 34258944 ⟨12,0⟩ 4,
      .sub 0 2015232 ⟨12,0⟩ 4,
      .sub 0 86654976 ⟨12,0⟩ 4,
      .sub 0 96059392 ⟨12,0⟩ 4,
      .sub 0 125616128 ⟨12,0⟩ 8,
      .sub 0 7389184 ⟨12,0⟩ 12]))
    (.branch
    (.leaf [.sub 0 317734912 ⟨12,0⟩ 8,
      .sub 0 148455424 ⟨12,0⟩ 4,
      .sub 0 8732672 ⟨12,0⟩ 8,
      .sub 0 375504896 ⟨12,0⟩ 4,
      .sub 0 11419648 ⟨12,0⟩ 8,
      .sub 0 242499584 ⟨12,0⟩ 4,
      .sub 0 28884992 ⟨12,0⟩ 8,
      .sub 0 1507393536 ⟨12,0⟩ 4])
    (.leaf [.sub 0 88670208 ⟨12,0⟩ 4,
      .sub 0 3812818944 ⟨12,0⟩ 4,
      .sub 0 1781465088 ⟨12,0⟩ 4,
      .sub 0 104792064 ⟨12,0⟩ 4,
      .sub 0 4506058752 ⟨12,0⟩ 4,
      .sub 0 137035776 ⟨12,0⟩ 4,
      .sub 0 2909995008 ⟨12,0⟩ 4,
      .sub 0 346619904 ⟨12,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 6532038656 ⟨12,0⟩ 4,
      .sub 0 384237568 ⟨12,0⟩ 4,
      .sub 0 16522215424 ⟨12,0⟩ 4,
      .sub 0 502464512 ⟨12,0⟩ 12,
      .sub 0 10669981696 ⟨12,0⟩ 4,
      .sub 0 1270939648 ⟨12,0⟩ 12,
      .sub 0 593821696 ⟨12,0⟩ 8])
    (.leaf [.sub 0 1502019584 ⟨12,0⟩ 8,
      .sub 0 969998336 ⟨12,0⟩ 8,
      .sub 0 6029574144 ⟨12,0⟩ 4,
      .sub 0 15251275776 ⟨12,0⟩ 4,
      .sub 0 7125860352 ⟨12,0⟩ 4,
      .sub 0 18024235008 ⟨12,0⟩ 4,
      .sub 0 11639980032 ⟨12,0⟩ 4,
      .sub 0 26128154624 ⟨12,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 66088861696 ⟨12,0⟩ 4,
      .sub 0 42679926784 ⟨12,0⟩ 4,
      .pair 21138944 451328 15156224 [(18,159079727104)] ⟨12,0⟩ 4,
      .pair 253667328 5415936 181874688 [(18,22907480702976)] ⟨12,0⟩ 4,
      .pair 422778880 9026560 303124480 [(18,63631890841600)] ⟨12,0⟩ 4,
      .pair 17549312 461824 666873856 [] ⟨12,0⟩ 4,
      .pair 1944782848 41522176 1394372608 [(18,1346450810208256)] ⟨12,0⟩ 4,
      .pair 2452117504 52354048 1758121984 [(18,2140576807911424)] ⟨12,0⟩ 4])
    (.leaf [.pair 3128563712 66796544 2243121152 [(18,3484482342486016)] ⟨12,0⟩ 4,
      .pair 84555776 1805312 60624896 [(18,2545275633664)] ⟨12,0⟩ 16,
      .pair 5073346560 108318720 3637493760 [(18,9162992281190400)] ⟨12,0⟩ 4,
      .pair 23337394176 498266112 16732471296 [(18,193888916669988864)] ⟨12,0⟩ 4,
      .pair 29425410048 628248576 21097463808 [(18,308243060339245056)] ⟨12,0⟩ 4,
      .pair 37542764544 801558528 26917453824 [(18,501765457317986304)] ⟨12,0⟩ 4,
      .pair 1014669312 21663744 727498752 [(18,366519691247616)] ⟨12,0⟩ 8,
      .pair 350986240 9236480 13337477120 [] ⟨12,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.pair 49042350080 1047080960 35162439680 [(18,856230723164569600)] ⟨12,0⟩ 4,
      .pair 62571274240 1335930880 44862423040 [(18,1393792936994406400)] ⟨12,0⟩ 4,
      .pair 1691115520 36106240 1212497920 [(18,1018110253465600)] ⟨12,0⟩ 8,
      .pair 16572932096 353841152 11882479616 [(18,97779308742836224)] ⟨12,0⟩ 4,
      .pair 29663879168 1572048896 13396590592 [(16,915656323926851584)] ⟨12,0⟩ 4,
      .pair 1614536704 42487808 61352394752 [] ⟨12,0⟩ 4,
      .pair 2035720192 13392896 309429469184 [] ⟨12,0⟩ 4])
    (.leaf [.pair 2597298176 17087488 394789322752 [] ⟨12,0⟩ 4,
      .pair 3720454144 79433728 2667495424 [(18,4927653626773504)] ⟨12,0⟩ 8,
      .pair 287827861504 6145282048 206367145984 [(18,29492658546801639424)] ⟨12,0⟩ 4,
      .pair 7779131392 166088704 5577490432 [(18,21543212963332096)] ⟨12,0⟩ 8,
      .pair 9808470016 209416192 7032487936 [(18,34249228926582784)] ⟨12,0⟩ 12,
      .pair 12514254848 267186176 8972484608 [(18,55751717479776256)] ⟨12,0⟩ 4,
      .pair 338223104 7221248 242499584 [(18,40724410138624)] ⟨12,0⟩ 4,
      .pair 19955163136 426053632 14307475456 [(18,141761671692550144)] ⟨12,0⟩ 4]))
    (.branch
    (.leaf [.pair 982761472 362070016 2667495424 [] ⟨12,0⟩ 4,
      .pair 4735123456 7221248 47529918464 [(18,7981984387170304)] ⟨12,0⟩ 4,
      .pair 4735123456 1415364608 242499584 [(18,7981984387170304)] ⟨12,0⟩ 4,
      .pair 588508200960 12564971520 421949276160 [(18,123297224135698022400)] ⟨12,0⟩ 4,
      .pair 750855290880 16031170560 538349076480 [(18,200706182927194521600)] ⟨12,0⟩ 4,
      .pair 20293386240 433274880 14549975040 [(18,146607876499046400)] ⟨12,0⟩ 8,
      .pair 3453934338048 73743384576 2476405751808 [(18,4246942830739436077056)] ⟨12,0⟩ 4,
      .pair 93349576704 1993064448 66929885184 [(18,3102222666719821824)] ⟨12,0⟩ 8])
    (.leaf [.pair 117701640192 2512994304 84389855232 [(18,4931888965427920896)] ⟨12,0⟩ 8,
      .pair 150171058176 3206234112 107669815296 [(18,8028247317087780864)] ⟨12,0⟩ 4,
      .pair 239461957632 5112643584 171689705472 [(18,20413680723727220736)] ⟨12,0⟩ 4,
      .pair 40714403840 1071431680 1547147345920 [] ⟨12,0⟩ 4,
      .pair 51945963520 341749760 7895786455040 [] ⟨12,0⟩ 4,
      .pair 2753136066560 58780958720 1973946613760 [(18,2698383126021170790400)] ⟨12,0⟩ 4,
      .pair 1403944960 36945920 53349908480 [] ⟨12,0⟩ 4,
      .pair 74409082880 1588674560 53349908480 [(18,1971061450709401600)] ⟨12,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 196169400320 4188323840 140649758720 [(18,13699691570633113600)] ⟨12,0⟩ 8,
      .pair 250285096960 5343723520 179449692160 [(18,22300686991910502400)] ⟨12,0⟩ 4,
      .pair 6764462080 144424960 4849991680 [(18,16289764055449600)] ⟨12,0⟩ 4,
      .pair 1922460123136 41045573632 1378367635456 [(18,1315718378443604230144)] ⟨12,0⟩ 4,
      .pair 2452793950208 52368490496 1758606983168 [(18,2141757978703084650496)] ⟨12,0⟩ 4,
      .pair 66291728384 1415364608 47529918464 [(18,1564468939885379584)] ⟨12,0⟩ 4,
      .pair 2017143783424 106899324928 910968160256 [(16,4233994841837761724416)] ⟨12,0⟩ 4,
      .pair 118655516672 6288195584 53586362368 [(16,14650501182829625344)] ⟨12,0⟩ 4])
    (.leaf [.pair 5102187216896 270392410112 2304213581824 [(16,27088776687051977261056)] ⟨12,0⟩ 4,
      .pair 238951432192 6288195584 9080154423296 [] ⟨12,0⟩ 4,
      .pair 342281781248 7307902976 245409579008 [(18,41707660297010937856)] ⟨12,0⟩ 4,
      .pair 431572680704 77357367296 36857249792 [(18,66306507201864269824)] ⟨12,0⟩ 4,
      .pair 8704458752 214286336 245409579008 [(19,78842458028376064)] ⟨12,0⟩ 4,
      .pair 10389192704 273399808 394789322752 [] ⟨12,0⟩ 4,
      .pair 550627213312 98697330688 47024766976 [(18,107935325040846831616)] ⟨12,0⟩ 4,
      .pair 16566550528 435961856 629528920064 [] ⟨12,0⟩ 4]))
    (.branch
    (.leaf [.pair 1151311446016 24581128192 825468583936 [(18,471882536748826230784)] ⟨12,0⟩ 4,
      .pair 31116525568 664354816 22309961728 [(18,344691407413313536)] ⟨12,0⟩ 4,
      .pair 39233880064 837664768 28129951744 [(18,547987662825324544)] ⟨12,0⟩ 4,
      .pair 79820652544 1704214528 57229901824 [(18,2268186747080802304)] ⟨12,0⟩ 8,
      .pair 114000330752 42000121856 309429469184 [] ⟨12,0⟩ 4,
      .pair 121862422528 169951232 2856008286208 [(19,15453121773561708544),(15,28551889814309306368)] ⟨12,0⟩ 4,
      .pair 700798271488 1068744704 7034427932672 [(18,174837386016578338816)] ⟨12,0⟩ 4,
      .pair 700798271488 209473961984 35889938432 [(18,174837386016578338816)] ⟨12,0⟩ 4])
    (.leaf [.pair 2354032803840 50259886080 1687797104640 [(18,1972755586171168358400)] ⟨12,0⟩ 4,
      .pair 957847830528 20450574336 686758821888 [(18,326618891579635531776)] ⟨12,0⟩ 4,
      .pair 8631453614080 184286248960 6188589383680 [(18,26522602880745707929600)] ⟨12,0⟩ 4,
      .pair 7689840492544 164182294528 5513470541824 [(18,21051494055097667682304)] ⟨12,0⟩ 4,
      .pair 8068575133696 427597299712 3643872641024 [(16,67743917469404187590656)] ⟨12,0⟩ 4,
      .pair 20408748867584 1081569640448 9216854327296 [(16,433420426992831636176896)] ⟨12,0⟩ 4,
      .pair 50657703624704 1081569640448 36320617693184 [(18,913564591145727582797824)] ⟨12,0⟩ 4,
      .pair 3512108711936 74985439232 2518115680256 [(18,4391209542348433260544)] ⟨12,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check5 : cleared slice5 plan5 = true := by decide +kernel

def plan6 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 11264 ⟨2,0⟩ 4,
      .sub 0 765952 ⟨2,0⟩ 4,
      .sub 0 45056 ⟨2,0⟩ 8,
      .sub 0 1667072 ⟨2,0⟩ 4,
      .sub 0 1847296 ⟨2,0⟩ 8])
    (.leaf [.sub 0 1937408 ⟨2,0⟩ 4,
      .sub 0 2117632 ⟨2,0⟩ 4,
      .sub 0 3063808 ⟨2,0⟩ 4,
      .sub 0 113360896 ⟨2,0⟩ 4,
      .sub 0 125616128 ⟨2,0⟩ 8]))
    (.branch
    (.leaf [.sub 0 143998976 ⟨2,0⟩ 4,
      .sub 0 6668288 ⟨2,0⟩ 8,
      .sub 0 273399808 ⟨2,0⟩ 4,
      .sub 0 286736384 ⟨2,0⟩ 4,
      .sub 0 313409536 ⟨2,0⟩ 4])
    (.leaf [.sub 0 7389184 ⟨2,0⟩ 12,
      .sub 0 317734912 ⟨2,0⟩ 8,
      .sub 0 347291648 ⟨2,0⟩ 4,
      .sub 0 7749632 ⟨2,0⟩ 4,
      .sub 0 364232704 ⟨2,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 0 8470528 ⟨2,0⟩ 4,
      .sub 0 506249216 ⟨2,0⟩ (-4),
      .sub 0 453443584 ⟨2,0⟩ 4,
      .sub 0 18591186944 ⟨2,0⟩ 4,
      .sub 0 21311848448 ⟨2,0⟩ 4])
    (.leaf [.sub 0 502464512 ⟨2,0⟩ 4,
      .sub 0 23615832064 ⟨2,0⟩ 4,
      .sub 0 1093599232 ⟨2,0⟩ 4,
      .sub 0 47024766976 ⟨2,0⟩ 4,
      .sub 0 1146945536 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.sub 0 53906440192 ⟨2,0⟩ 4,
      .sub 0 1253638144 ⟨2,0⟩ 4,
      .sub 0 74924883968 ⟨2,0⟩ (-4),
      .sub 0 1270939648 ⟨2,0⟩ 4,
      .sub 0 59734163456 ⟨2,0⟩ 4])
    (.leaf [.sub 0 1389166592 ⟨2,0⟩ 4,
      .sub 0 83024871424 ⟨2,0⟩ (-4),
      .sub 1 11264 ⟨2,0⟩ 4,
      .sub 1 225280 ⟨2,0⟩ 4,
      .sub 1 1036288 ⟨2,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 1306624 ⟨2,0⟩ 4,
      .sub 1 1667072 ⟨2,0⟩ 8,
      .sub 1 1847296 ⟨2,0⟩ 4,
      .sub 1 45056 ⟨2,0⟩ 8,
      .sub 1 26132480 ⟨2,0⟩ 4])
    (.leaf [.sub 1 33341440 ⟨2,0⟩ 8,
      .sub 1 36945920 ⟨2,0⟩ 4,
      .sub 1 901120 ⟨2,0⟩ 4,
      .sub 1 153370624 ⟨2,0⟩ 8,
      .sub 1 169951232 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 4145152 ⟨2,0⟩ 4,
      .sub 1 193380352 ⟨2,0⟩ 4,
      .sub 1 214286336 ⟨2,0⟩ 4,
      .sub 1 5226496 ⟨2,0⟩ 4,
      .sub 1 273399808 ⟨2,0⟩ 4])
    (.leaf [.sub 1 6668288 ⟨2,0⟩ 12,
      .sub 1 7389184 ⟨2,0⟩ 8,
      .sub 1 10633216 ⟨2,0⟩ 4,
      .sub 1 3867607040 ⟨2,0⟩ 4,
      .sub 1 4285726720 ⟨2,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.sub 1 5467996160 ⟨2,0⟩ 4,
      .sub 1 133365760 ⟨2,0⟩ 4,
      .sub 1 147783680 ⟨2,0⟩ 4,
      .sub 1 25152782336 ⟨2,0⟩ 4,
      .sub 1 613482496 ⟨2,0⟩ 4])
    (.leaf [.sub 1 679804928 ⟨2,0⟩ 4,
      .sub 1 773521408 ⟨2,0⟩ 4,
      .sub 1 857145344 ⟨2,0⟩ 4,
      .sub 1 1093599232 ⟨2,0⟩ 4,
      .sub 1 1573715968 ⟨2,0⟩ 4]))
    (.branch
    (.leaf [.sub 1 1743847424 ⟨2,0⟩ 4,
      .pair 3720454144 1475989504 317734912 [(20,4927653626773504),(15,27586670303903744)] ⟨2,0⟩ 4,
      .drop 11 273399808 ⟨2,0⟩ 4,
      .pair 136019738624 45444382720 28833677312 [(19,19252205302124118016),(13,262065733398301769728)] ⟨2,0⟩ 4,
      .pair 4014309376 286736384 5734727680 [(13,328871015637581824)] ⟨2,0⟩ 4])
    (.leaf [.pair 4387733504 313409536 6268190720 [(13,392902149022941184)] ⟨2,0⟩ 4,
      .pair 6458146816 169951232 11556683776 [(15,115533685033271296)] ⟨2,0⟩ 4,
      .pair 8142880768 214286336 14571470848 [(15,183674535185219584)] ⟨2,0⟩ 4,
      .pair 431572680704 9214312448 684859129856 [(20,66306507201864269824),(15,371206235609328779264)] ⟨2,0⟩ 4,
      .drop 11 5467996160 ⟨2,0⟩ 4])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check6 : cleared slice6 plan6 = true := by decide +kernel

def plan7 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 1 444416 ⟨13,0⟩ 4,
      .sub 1 19554304 ⟨13,0⟩ 4,
      .sub 1 23109632 ⟨13,0⟩ 4,
      .sub 1 65773568 ⟨13,0⟩ 4,
      .sub 1 72884224 ⟨13,0⟩ 4,
      .sub 1 1777664 ⟨13,0⟩ 16,
      .sub 1 2894036992 ⟨13,0⟩ 4])
    (.leaf [.sub 1 3206905856 ⟨13,0⟩ 4,
      .sub 1 78217216 ⟨13,0⟩ 12,
      .sub 1 3420225536 ⟨13,0⟩ 4,
      .sub 1 3789979648 ⟨13,0⟩ 4,
      .sub 1 92438528 ⟨13,0⟩ 12,
      .sub 1 263094272 ⟨13,0⟩ 12,
      .sub 1 291536896 ⟨13,0⟩ 12,
      .sub 1 7110656 ⟨13,0⟩ 8]))
    (.branch
    (.leaf [.sub 1 11576147968 ⟨13,0⟩ 8,
      .sub 1 12827623424 ⟨13,0⟩ 8,
      .sub 1 312868864 ⟨13,0⟩ 4,
      .sub 1 13680902144 ⟨13,0⟩ 8,
      .sub 1 15159918592 ⟨13,0⟩ 8,
      .sub 1 369754112 ⟨13,0⟩ 4,
      .drop 7 111104 ⟨13,0⟩ 4,
      .drop 7 5777408 ⟨13,0⟩ 4])
    (.leaf [.drop 7 7555072 ⟨13,0⟩ 4,
      .drop 7 444416 ⟨13,0⟩ 12,
      .drop 7 18221056 ⟨13,0⟩ 4,
      .drop 7 19109888 ⟨13,0⟩ 4,
      .drop 7 20887552 ⟨13,0⟩ 4,
      .drop 7 392863744 ⟨13,0⟩ 4,
      .drop 7 947494912 ⟨13,0⟩ 4,
      .drop 7 993714176 ⟨13,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 7 1086152704 ⟨13,0⟩ 4,
      .drop 7 1239031808 ⟨13,0⟩ 4,
      .drop 7 1420353536 ⟨13,0⟩ 4,
      .drop 7 641736704 ⟨13,0⟩ 4,
      .drop 7 3134021632 ⟨13,0⟩ 4,
      .drop 7 76439552 ⟨13,0⟩ 8,
      .drop 7 83550208 ⟨13,0⟩ 8,
      .drop 11 65773568 ⟨13,0⟩ 4])
    (.leaf [.drop 11 65773568 ⟨13,0⟩ 4,
      .drop 7 108437504 ⟨13,0⟩ 4,
      .drop 8 49198628864 ⟨13,0⟩ 4,
      .drop 11 2894036992 ⟨13,0⟩ 4,
      .drop 11 2894036992 ⟨13,0⟩ 4,
      .drop 7 1571454976 ⟨13,0⟩ 4,
      .drop 7 64429654016 ⟨13,0⟩ 4,
      .drop 7 73858383872 ⟨13,0⟩ 4]))
    (.branch
    (.leaf [.drop 7 3789979648 ⟨13,0⟩ 4,
      .drop 7 162969124864 ⟨13,0⟩ 4,
      .drop 7 3974856704 ⟨13,0⟩ 4,
      .drop 2 12365430784 ⟨13,0⟩ 4,
      .drop 11 3420225536 ⟨13,0⟩ 4,
      .drop 11 3420225536 ⟨13,0⟩ 4,
      .drop 7 5638750208 ⟨13,0⟩ 4,
      .drop 7 4956127232 ⟨13,0⟩ 4])
    (.leaf [.drop 7 5681414144 ⟨13,0⟩ 4,
      .drop 7 105244819456 ⟨13,0⟩ 4,
      .drop 7 120646500352 ⟨13,0⟩ 4,
      .drop 7 291536896 ⟨13,0⟩ 4,
      .drop 11 10786865152 ⟨13,0⟩ 4,
      .drop 7 433750016 ⟨13,0⟩ 4,
      .drop 11 474622066688 ⟨13,0⟩ 4,
      .drop 11 560916987904 ⟨13,0⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check7 : cleared slice7 plan7 = true := by decide +kernel

def plan8 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 2062336 ⟨84,0⟩ 4,
      .sub 0 24748032 ⟨84,0⟩ 4,
      .sub 0 90742784 ⟨84,0⟩ 4,
      .sub 0 305225728 ⟨84,0⟩ 4,
      .sub 0 338223104 ⟨84,0⟩ 4,
      .sub 0 8249344 ⟨84,0⟩ 16,
      .sub 0 3662708736 ⟨84,0⟩ 4])
    (.leaf [.sub 0 4058677248 ⟨84,0⟩ 4,
      .sub 0 98992128 ⟨84,0⟩ 12,
      .sub 0 13429932032 ⟨84,0⟩ 4,
      .sub 0 14881816576 ⟨84,0⟩ 4,
      .sub 0 362971136 ⟨84,0⟩ 12,
      .sub 0 1220902912 ⟨84,0⟩ 12,
      .sub 0 1352892416 ⟨84,0⟩ 12,
      .sub 0 32997376 ⟨84,0⟩ 8]))
    (.branch
    (.leaf [.sub 0 14650834944 ⟨84,0⟩ 8,
      .sub 0 16234708992 ⟨84,0⟩ 8,
      .sub 0 395968512 ⟨84,0⟩ 4,
      .sub 0 53719728128 ⟨84,0⟩ 8,
      .sub 0 59527266304 ⟨84,0⟩ 8,
      .sub 0 1451884544 ⟨84,0⟩ 4,
      .drop 8 515584 ⟨84,0⟩ 4])
    (.leaf [.drop 8 6187008 ⟨84,0⟩ 4,
      .drop 8 10311680 ⟨84,0⟩ 4,
      .drop 8 47433728 ⟨84,0⟩ 4,
      .drop 8 59807744 ⟨84,0⟩ 4,
      .drop 8 76306432 ⟨84,0⟩ 4,
      .drop 8 2062336 ⟨84,0⟩ 12,
      .drop 8 123740160 ⟨84,0⟩ 4,
      .drop 8 569204736 ⟨84,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.drop 8 717692928 ⟨84,0⟩ 4,
      .drop 8 915677184 ⟨84,0⟩ 4,
      .drop 8 1196154880 ⟨84,0⟩ 4,
      .drop 8 1526128640 ⟨84,0⟩ 4,
      .drop 8 404217856 ⟨84,0⟩ 4,
      .drop 8 7020191744 ⟨84,0⟩ 4,
      .drop 8 239230976 ⟨84,0⟩ 8])
    (.leaf [.drop 6 338223104 ⟨84,0⟩ 4,
      .drop 6 338223104 ⟨84,0⟩ 4,
      .drop 8 486711296 ⟨84,0⟩ 4,
      .drop 8 14353858560 ⟨84,0⟩ 4,
      .drop 8 18313543680 ⟨84,0⟩ 4,
      .drop 8 494960640 ⟨84,0⟩ 4,
      .drop 8 84242300928 ⟨84,0⟩ 4,
      .drop 8 2276818944 ⟨84,0⟩ 4]))
    (.branch
    (.leaf [.drop 8 2870771712 ⟨84,0⟩ 4,
      .drop 6 4058677248 ⟨84,0⟩ 4,
      .drop 6 4058677248 ⟨84,0⟩ 4,
      .drop 8 3662708736 ⟨84,0⟩ 4,
      .drop 8 5840535552 ⟨84,0⟩ 4,
      .drop 7 74409082880 ⟨84,0⟩ 4,
      .drop 8 4784619520 ⟨84,0⟩ 4,
      .drop 8 6104514560 ⟨84,0⟩ 4])
    (.leaf [.drop 5 66291728384 ⟨84,0⟩ 4,
      .drop 8 59824242688 ⟨84,0⟩ 4,
      .drop 6 14881816576 ⟨84,0⟩ 4,
      .drop 6 14881816576 ⟨84,0⟩ 4,
      .drop 4 50057019392 ⟨84,0⟩ 4,
      .drop 6 50057019392 ⟨84,0⟩ 4,
      .drop 8 1946845184 ⟨84,0⟩ 4,
      .drop 6 600684232704 ⟨84,0⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check8 : cleared slice8 plan8 = true := by decide +kernel

def plan9 : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 8900608 ⟨12,16⟩ 4,
      .sub 0 106807296 ⟨12,16⟩ 4,
      .sub 0 391626752 ⟨12,16⟩ 8,
      .sub 0 462831616 ⟨12,16⟩ 4])
    (.leaf [.sub 0 35602432 ⟨12,16⟩ 8,
      .sub 0 4699521024 ⟨12,16⟩ 4,
      .sub 0 5553979392 ⟨12,16⟩ 4,
      .sub 0 427229184 ⟨12,16⟩ 4,
      .sub 0 20364591104 ⟨12,16⟩ 4]))
    (.branch
    (.leaf [.sub 0 1566507008 ⟨12,16⟩ 12,
      .sub 0 1851326464 ⟨12,16⟩ 8,
      .sub 0 18798084096 ⟨12,16⟩ 4,
      .sub 0 22215917568 ⟨12,16⟩ 4])
    (.leaf [.sub 0 81458364416 ⟨12,16⟩ 4,
      .pair 930113536 24476672 1272786944 [(14,2396429888782336)] ⟨12,16⟩ 4,
      .pair 1691115520 11125760 9256632320 [(14,7922082276966400)] ⟨12,16⟩ 4,
      .pair 85570445312 2251853824 117096398848 [(14,20283382578653691904)] ⟨12,16⟩ 4,
      .pair 107893170176 2839293952 147643285504 [(14,32246360583455113216)] ⟨12,16⟩ 4])))
    (.branch
    (.branch
    (.leaf [.pair 137656803328 3622547456 188372467712 [(14,52491400283888287744)] ⟨12,16⟩ 4,
      .pair 150171058176 3951869952 205497237504 [(14,62469104470081929216)] ⟨12,16⟩ 4,
      .pair 74409082880 1958133760 101822955520 [(14,15337151288206950400)] ⟨12,16⟩ 4,
      .pair 66291728384 1744519168 90714996736 [(14,12173388510077648896)] ⟨12,16⟩ 4])
    (.leaf [.pair 6288742383616 333274365952 2840077205504 [(16,41153257822568417591296)] ⟨12,16⟩ 4,
      .pair 12664425906176 333274365952 17330267029504 [(14,444287212002830467465216)] ⟨12,16⟩ 4,
      .pair 342281781248 9007415296 468385595392 [(14,324534121258459070464)] ⟨12,16⟩ 4,
      .pair 550627213312 14490189824 753489870848 [(14,839862404542212603904)] ⟨12,16⟩ 4,
      .pair 1151311446016 30297669632 1575478820864 [(14,3671795140519260061696)] ⟨12,16⟩ 6]))
    (.branch
    (.leaf [.pair 41939664896 1032470528 42580508672 [(19,1830317889270317056),(14,3381778482391416832)] ⟨12,16⟩ 4,
      .pair 50057019392 1317289984 68499079168 [(14,6941011607786881024)] ⟨12,16⟩ 4,
      .pair 549274320896 202364223488 53688467456 [(14,835740386691861446656)] ⟨12,16⟩ 4,
      .pair 587155308544 818855936 10522939621376 [(19,358742306296982142976),(14,662828582548717699072)] ⟨12,16⟩ 4])
    (.leaf [.drop 6 57960759296 ⟨12,16⟩ 4,
      .pair 11012544266240 289803796480 15069797416960 [(14,335944961816885041561600)] ⟨12,16⟩ 4,
      .pair 9811175800832 258188836864 13425819516928 [(14,266645901924740821417984)] ⟨12,16⟩ 4,
      .pair 25154969534464 1333097463808 11360308822016 [(16,658452125161094681460736)] ⟨12,16⟩ 4,
      .pair 68277774450688 45428703232 69321068118016 [(19,4851045248635820000149504),(14,8963011581274492908863488),(7,3149166231258605616627712)] ⟨12,16⟩ 4]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check9 : cleared slice9 plan9 = true := by decide +kernel

def plan10 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 4698112 ⟨76,0⟩ 4,
      .sub 1 56377344 ⟨76,0⟩ 4,
      .sub 1 206716928 ⟨76,0⟩ 8,
      .sub 1 244301824 ⟨76,0⟩ 4,
      .sub 1 18792448 ⟨76,0⟩ 8,
      .sub 1 2480603136 ⟨76,0⟩ 4,
      .sub 1 2931621888 ⟨76,0⟩ 4,
      .sub 1 225509376 ⟨76,0⟩ 8])
    (.leaf [.sub 1 10749280256 ⟨76,0⟩ 4,
      .sub 1 826867712 ⟨76,0⟩ 12,
      .sub 1 977207296 ⟨76,0⟩ 4,
      .sub 1 9922412544 ⟨76,0⟩ 4,
      .sub 1 11726487552 ⟨76,0⟩ 4,
      .sub 1 42997121024 ⟨76,0⟩ 4,
      .pair 29663879168 2118848512 25426182144 [(12,17958076067218456576)] ⟨76,0⟩ 4,
      .pair 65773568 4698112 56377344 [(12,88289025458176)] ⟨76,0⟩ 4]))
    (.branch
    (.leaf [.pair 49198628864 10542563328 14056751104 [(12,49398062899951304704)] ⟨76,0⟩ 4,
      .pair 118655516672 8475394048 101704728576 [(12,287329217075495305216)] ⟨76,0⟩ 4,
      .pair 124443590656 8888827904 106665934848 [(12,316045046027716132864)] ⟨76,0⟩ 4,
      .pair 463835201536 33131085824 397573029888 [(12,4390675391509015035904)] ⟨76,0⟩ 4,
      .pair 11313053696 808075264 9696903168 [(12,2611942529154678784)] ⟨76,0⟩ 4,
      .pair 17069443612672 364441944064 12238469005312 [(18,103725847364253805182976)] ⟨76,0⟩ 4,
      .drop 11 4508909633536 ⟨76,0⟩ 4,
      .drop 3 237311033344 ⟨76,0⟩ 4])
    (.leaf [.drop 0 33901576192 ⟨76,0⟩ 4,
      .pair 409900875776 9245884416 1112588091392 [(12,3428953631876158849024)] ⟨76,0⟩ 4,
      .pair 409900875776 770490368 13351057096704 [(12,3428953631876158849024)] ⟨76,0⟩ 4,
      .pair 469886369792 10598940672 1275405860864 [(12,4505983684006207553536)] ⟨76,0⟩ 4,
      .pair 469886369792 883245056 15304870330368 [(12,4505983684006207553536)] ⟨76,0⟩ 4,
      .pair 8068575133696 576326795264 6915921543168 [(12,1328610299757090291318784)] ⟨76,0⟩ 4,
      .pair 68277774450688 1457767776256 48953876021248 [(18,1659613557828060882927616)] ⟨76,0⟩ 4,
      .pair 955888842309632 17493213315072 56117857878016 [(20,325284257334299933053812736),(12,13416316001482044177586847744),(8,981681658645027622750257152)] ⟨76,0⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check10 : cleared slice10 plan10 = true := by decide +kernel

def plan11 : ProofTree :=
    (.branch
    (.leaf [.sub 1 630784 ⟨1,2⟩ 4,
      .sub 1 73170944 ⟨1,2⟩ 4,
      .sub 1 93356032 ⟨1,2⟩ 8,
      .sub 1 103448576 ⟨1,2⟩ 4,
      .sub 1 10829299712 ⟨1,2⟩ 4,
      .sub 1 12000034816 ⟨1,2⟩ 4,
      .sub 1 15310389248 ⟨1,2⟩ 4])
    (.leaf [.pair 145448697856 3827597312 260276617216 [(15,58602004731318501376)] ⟨1,2⟩ 4,
      .pair 25154969534464 19092055392256 719588294656 [(20,225266106187188319289344),(17,473738606247978765123584)] ⟨1,2⟩ 4,
      .pair 25154969534464 1796783538176 21561402458112 [(12,12913724332241060997627904)] ⟨1000,16⟩ 4,
      .drop 6 7708780986368 ⟨25,254⟩ 4,
      .drop 6 30835123945472 ⟨25,254⟩ 4,
      .drop 11 791314432 ⟨34,12⟩ 4,
      .drop 11 13222608896 ⟨285,4⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check11 : cleared slice11 plan11 = true := by decide +kernel

def plan12 : ProofTree :=
    (.branch
    (.leaf [.sub 0 1712128 ⟨14,0⟩ 4,
      .sub 0 253394944 ⟨14,0⟩ 4,
      .sub 0 280788992 ⟨14,0⟩ 8,
      .sub 0 321880064 ⟨14,0⟩ 4,
      .sub 0 41556770816 ⟨14,0⟩ 4])
    (.leaf [.sub 0 47638249472 ⟨14,0⟩ 4,
      .sub 0 52788330496 ⟨14,0⟩ 4,
      .pair 145448697856 10389192704 207783854080 [(13,431741300163387326464)] ⟨14,0⟩ 4,
      .drop 6 15157624832 ⟨1,4⟩ 4,
      .drop 11 10389192704 ⟨4,142⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check12 : cleared slice12 plan12 = true := by decide +kernel

def plan13 : ProofTree :=
    (.branch
    (.leaf [.sub 0 338223104 ⟨84,12⟩ (-4),
      .sub 0 4058677248 ⟨84,12⟩ (-4),
      .sub 0 14881816576 ⟨84,12⟩ (-4),
      .sub 0 1352892416 ⟨84,12⟩ (-8),
      .sub 0 16234708992 ⟨84,12⟩ (-4)])
    (.leaf [.sub 0 59527266304 ⟨84,12⟩ (-4),
      .pair 10484916224 223858688 7517487104 [(18,39136158143217664)] ⟨6,12⟩ 4,
      .pair 125818994688 2686304256 90209845248 [(18,5635606772623343616)] ⟨6,12⟩ 4,
      .pair 461336313856 9849782272 330769432576 [(18,75767602165269397504)] ⟨6,12⟩ 4,
      .drop 8 115490816 ⟨1,84⟩ 4,
      .drop 8 17092640768 ⟨1,84⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check13 : cleared slice13 plan13 = true := by decide +kernel

def plan14 : ProofTree :=
    (.branch
    (.leaf [.sub 1 65773568 ⟨153,0⟩ (-4),
      .sub 1 2894036992 ⟨153,0⟩ (-4),
      .sub 1 3420225536 ⟨153,0⟩ (-4),
      .sub 1 263094272 ⟨153,0⟩ (-8),
      .sub 1 11576147968 ⟨153,0⟩ (-4)])
    (.leaf [.sub 1 13680902144 ⟨153,0⟩ (-4),
      .pair 10484916224 223858688 7517487104 [(18,39136158143217664)] ⟨90,0⟩ 4,
      .pair 125818994688 2686304256 90209845248 [(18,5635606772623343616)] ⟨90,0⟩ 4,
      .pair 461336313856 9849782272 330769432576 [(18,75767602165269397504)] ⟨90,0⟩ 4,
      .drop 8 115490816 ⟨169,0⟩ 4,
      .drop 8 17092640768 ⟨169,0⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check14 : cleared slice14 plan14 = true := by decide +kernel

def plan15 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 1 2121728 ⟨21,0⟩ 4,
      .sub 1 93356032 ⟨21,0⟩ 4,
      .sub 1 110329856 ⟨21,0⟩ 4,
      .sub 1 8486912 ⟨21,0⟩ 8,
      .sub 1 373424128 ⟨21,0⟩ 4,
      .sub 1 441319424 ⟨21,0⟩ 4,
      .drop 6 5834752 ⟨21,0⟩ 4])
    (.leaf [.drop 6 396763136 ⟨21,0⟩ 4,
      .drop 6 23339008 ⟨21,0⟩ 12,
      .drop 6 1003577344 ⟨21,0⟩ 4,
      .drop 6 1096933376 ⟨21,0⟩ 4,
      .drop 6 27582464 ⟨21,0⟩ 4,
      .drop 6 36069376 ⟨21,0⟩ 4,
      .drop 6 74591469568 ⟨21,0⟩ 4,
      .drop 6 3827597312 ⟨21,0⟩ 4]))
    (.branch
    (.leaf [.drop 6 164586684416 ⟨21,0⟩ 4,
      .drop 6 5694717952 ⟨21,0⟩ 4,
      .drop 6 4523524096 ⟨21,0⟩ 4,
      .drop 6 3063775232 ⟨21,0⟩ 4,
      .drop 6 398884864 ⟨21,0⟩ 4,
      .pair 145448697856 3827597312 502459138048 [(1,1923211246182361726976)] ⟨21,0⟩ 4,
      .drop 6 307599638528 ⟨21,0⟩ 4,
      .pair 3485999104 184741888 1574322176 [(16,12645358744109056)] ⟨186,0⟩ 4])
    (.leaf [.pair 153383960576 8128643072 69270175744 [(16,24481414528595132416)] ⟨186,0⟩ 4,
      .pair 181271953408 9606578176 81864753152 [(16,34193050044070887424)] ⟨186,0⟩ 4,
      .drop 6 86990848 ⟨285,0⟩ 4,
      .drop 6 14962425856 ⟨285,0⟩ 4,
      .drop 6 778046144512 ⟨285,0⟩ 4,
      .drop 6 502459138048 ⟨285,0⟩ 4,
      .sub 0 1566507008 ⟨50,12⟩ 4,
      .drop 11 1288259895296 ⟨4,76⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check15 : cleared slice15 plan15 = true := by decide +kernel

def plan16 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.pair 12514254848 267186176 8972484608 [(18,55751717479776256)] ⟨142,0⟩ 4,
      .pair 150171058176 3206234112 107669815296 [(18,8028247317087780864)] ⟨142,0⟩ 4,
      .pair 250285096960 5343723520 179449692160 [(18,22300686991910502400)] ⟨142,0⟩ 4,
      .pair 140229246976 7431503872 63329337344 [(16,20462270247092617216)] ⟨142,0⟩ 4,
      .pair 1151311446016 24581128192 825468583936 [(18,471882536748826230784)] ⟨142,0⟩ 4,
      .pair 145448697856 53586362368 394789322752 [] ⟨142,0⟩ 4])
    (.leaf [.pair 3003421163520 64124682240 2153396305920 [(18,3211298926835112345600)] ⟨142,0⟩ 4,
      .pair 13815737352192 294973538304 9905623007232 [(18,67951085291830977232896)] ⟨142,0⟩ 4,
      .pair 11012544266240 235123834880 7895786455040 [(18,43174130016338732646400)] ⟨142,0⟩ 4,
      .pair 9811175800832 209473961984 7034427932672 [(18,34268127659249354407936)] ⟨142,0⟩ 4,
      .pair 8068575133696 427597299712 3643872641024 [(16,67743917469404187590656)] ⟨142,0⟩ 4,
      .pair 20408748867584 1081569640448 9216854327296 [(16,433420426992831636176896)] ⟨142,0⟩ 4,
      .pair 9535588794368 505342263296 4306394939392 [(16,94617537622556262006784)] ⟨142,0⟩ 4]))
    (.branch
    (.leaf [.pair 50657703624704 1081569640448 36320617693184 [(18,913564591145727582797824)] ⟨142,0⟩ 4,
      .pair 2696716288 192622592 2311471104 [(12,148413851795193856)] ⟨1000,0⟩ 4,
      .pair 118655516672 8475394048 101704728576 [(12,287329217075495305216)] ⟨1000,0⟩ 4,
      .pair 183376707584 13098336256 157180035072 [(12,686265650700976390144)] ⟨1000,0⟩ 4,
      .pair 1551767601152 33131085824 1112588091392 [(18,857238407969039712256)] ⟨1000,0⟩ 4,
      .pair 18621211213824 397573029888 13351057096704 [(18,123442330747541718564864)] ⟨1000,0⟩ 4,
      .pair 8068575133696 576326795264 6915921543168 [(12,1328610299757090291318784)] ⟨1000,0⟩ 4])
    (.leaf [.pair 20408748867584 1457767776256 17493213315072 [(12,8500347557961453109510144)] ⟨1000,0⟩ 4,
      .pair 68277774450688 1457767776256 48953876021248 [(18,1659613557828060882927616)] ⟨1000,0⟩ 4,
      .drop 7 67551232 ⟨69,0⟩ 4,
      .drop 6 1927195246592 ⟨285,254⟩ 4,
      .drop 6 7708780986368 ⟨285,254⟩ 4,
      .drop 6 30835123945472 ⟨285,254⟩ 4,
      .drop 6 17092640768 ⟨1869,0⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check16 : cleared slice16 plan16 = true := by decide +kernel

def plan17 : ProofTree :=
    (.branch
    (.branch
    (.leaf [.sub 0 6381568 ⟨4,12⟩ 4,
      .sub 0 76578816 ⟨4,12⟩ 4,
      .sub 0 280788992 ⟨4,12⟩ 4,
      .sub 0 25526272 ⟨4,12⟩ 8,
      .sub 0 306315264 ⟨4,12⟩ 4,
      .sub 0 1123155968 ⟨4,12⟩ 4])
    (.leaf [.drop 11 19144704 ⟨4,12⟩ 4,
      .drop 11 350986240 ⟨4,12⟩ 4,
      .drop 11 146776064 ⟨4,12⟩ 4,
      .drop 11 236118016 ⟨4,12⟩ 8,
      .drop 11 6381568 ⟨4,12⟩ 4,
      .drop 11 40714403840 ⟨4,12⟩ 4]))
    (.branch
    (.leaf [.drop 11 4722360320 ⟨4,12⟩ 4,
      .drop 11 10389192704 ⟨4,12⟩ 4,
      .drop 11 16566550528 ⟨4,12⟩ 4,
      .pair 145448697856 10389192704 185116524544 [(1,1923211246182361726976)] ⟨4,12⟩ 4,
      .drop 11 56668323840 ⟨4,12⟩ 4,
      .drop 11 207783854080 ⟨4,12⟩ 4])
    (.leaf [.sub 1 5586944 ⟨20,0⟩ 4,
      .sub 1 826867712 ⟨20,0⟩ 4,
      .sub 1 916258816 ⟨20,0⟩ 4,
      .sub 1 93356032 ⟨21,2⟩ (-4),
      .drop 11 10389192704 ⟨14,10⟩ 4,
      .drop 11 207783854080 ⟨14,10⟩ 4])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check17 : cleared slice17 plan17 = true := by decide +kernel

def plan18 : ProofTree :=
    (.branch
    (.leaf [.sub 1 2894036992 ⟨153,2⟩ 4,
      .sub 1 11576147968 ⟨153,2⟩ 4,
      .drop 8 723509248 ⟨153,2⟩ 4,
      .drop 8 49198628864 ⟨153,2⟩ 4,
      .drop 8 2894036992 ⟨153,2⟩ 4,
      .drop 8 124443590656 ⟨153,2⟩ 4,
      .drop 11 118655516672 ⟨153,2⟩ 4])
    (.leaf [.drop 8 196794515456 ⟨153,2⟩ 4,
      .drop 8 497774362624 ⟨153,2⟩ 4,
      .drop 11 474622066688 ⟨153,2⟩ 4,
      .drop 11 10363666432 ⟨9,0⟩ 4,
      .drop 6 13222608896 ⟨9,0⟩ 4,
      .drop 6 15157624832 ⟨9,0⟩ 4,
      .drop 7 67551232 ⟨13,4⟩ 4,
      .drop 11 11078402048 ⟨13,4⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check18 : cleared slice18 plan18 = true := by decide +kernel

def plan19 : ProofTree :=
    (.branch
    (.leaf [.sub 1 78217216 ⟨13,2⟩ 4,
      .sub 1 11576147968 ⟨13,2⟩ 4,
      .sub 1 12827623424 ⟨13,2⟩ 4,
      .drop 7 551587807232 ⟨13,2⟩ 4,
      .pair 571703853056 30297669632 258188836864 [(16,340109568781557170176)] ⟨142,16⟩ 4,
      .pair 13815737352192 363572035584 18905745850368 [(14,528738500234773448884224)] ⟨142,16⟩ 4])
    (.leaf [.pair 25154969534464 1333097463808 11360308822016 [(16,658452125161094681460736)] ⟨142,16⟩ 4,
      .pair 29728600358912 1575478820864 13425819516928 [(16,919656273985330588155904)] ⟨142,16⟩ 4,
      .pair 50657703624704 1333097463808 69321068118016 [(14,7108595392045287479443456)] ⟨142,16⟩ 4,
      .sub 1 826867712 ⟨2,76⟩ 4,
      .drop 11 33901576192 ⟨2,76⟩ 4,
      .drop 11 4508909633536 ⟨2001,14⟩ 8,
      .drop 11 18035638534144 ⟨2001,14⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check19 : cleared slice19 plan19 = true := by decide +kernel

def plan20 : ProofTree :=
    (.branch
    (.leaf [.drop 11 791314432 ⟨4,6⟩ 4,
      .sub 0 14881816576 ⟨254,12⟩ 4,
      .sub 0 59527266304 ⟨254,12⟩ 4,
      .drop 7 3720454144 ⟨254,12⟩ 4,
      .drop 7 74409082880 ⟨254,12⟩ 4,
      .drop 7 342281781248 ⟨254,12⟩ 4,
      .drop 6 550627213312 ⟨254,12⟩ 4])
    (.leaf [.drop 7 14881816576 ⟨254,12⟩ 4,
      .drop 7 297636331520 ⟨254,12⟩ 4,
      .drop 7 1369127124992 ⟨254,12⟩ 4,
      .drop 6 2202508853248 ⟨254,12⟩ 4,
      .sub 0 9551872 ⟨50,0⟩ 4,
      .sub 0 1413677056 ⟨50,0⟩ 4,
      .sub 0 1566507008 ⟨50,0⟩ 4,
      .drop 11 260674289664 ⟨54,0⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check20 : cleared slice20 plan20 = true := by decide +kernel

def plan21 : ProofTree :=
    (.branch
    (.leaf [.sub 0 362971136 ⟨254,0⟩ 4,
      .sub 0 53719728128 ⟨254,0⟩ 4,
      .sub 0 59527266304 ⟨254,0⟩ 4,
      .drop 7 1369127124992 ⟨254,0⟩ 4,
      .drop 6 2202508853248 ⟨254,0⟩ 4])
    (.leaf [.sub 1 5586944 ⟨2,6⟩ 4,
      .sub 1 826867712 ⟨2,6⟩ 4,
      .sub 1 916258816 ⟨2,6⟩ 4,
      .sub 0 280788992 ⟨14,12⟩ (-4),
      .drop 6 13222608896 ⟨21,4⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check21 : cleared slice21 plan21 = true := by decide +kernel

def plan22 : ProofTree :=
    (.branch
    (.leaf [.sub 1 6668288 ⟨2,10⟩ 4,
      .sub 1 133365760 ⟨2,10⟩ 4,
      .sub 1 613482496 ⟨2,10⟩ 4,
      .pair 4947869696 313409536 5734727680 [(20,8715348710785024),(13,359463668255031296)] ⟨2,10⟩ 4,
      .drop 8 10429202432 ⟨2,10⟩ 4,
      .drop 11 25152782336 ⟨2,10⟩ 4,
      .sub 0 9551872 ⟨2,16⟩ 4,
      .sub 0 1413677056 ⟨2,16⟩ 4])
    (.leaf [.sub 0 1566507008 ⟨2,16⟩ 4,
      .drop 6 86990848 ⟨1,12⟩ 4,
      .drop 6 260276617216 ⟨1,12⟩ 4,
      .drop 6 3827597312 ⟨25,2⟩ 4,
      .drop 6 260276617216 ⟨25,2⟩ 4,
      .pair 36362174464 2597298176 51945963520 [(13,26983831260211707904)] ⟨14,142⟩ 4,
      .pair 145448697856 10389192704 207783854080 [(13,431741300163387326464)] ⟨14,142⟩ 4,
      .drop 11 11078402048 ⟨69,12⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check22 : cleared slice22 plan22 = true := by decide +kernel

def plan23 : ProofTree :=
    (.branch
    (.leaf [.sub 0 7389184 ⟨2,12⟩ 4,
      .sub 0 502464512 ⟨2,12⟩ 4,
      .sub 0 1270939648 ⟨2,12⟩ 4,
      .pair 70197248 1847296 125616128 [(15,13650010046464)] ⟨2,12⟩ 8,
      .drop 6 273399808 ⟨2,12⟩ 4,
      .pair 8704458752 214286336 11556683776 [(19,78842458028376064),(15,145672907215863808)] ⟨2,12⟩ 4,
      .drop 7 6354698240 ⟨2,12⟩ 4,
      .drop 6 18591186944 ⟨2,12⟩ 4])
    (.leaf [.drop 7 29231611904 ⟨2,12⟩ 4,
      .drop 6 47024766976 ⟨2,12⟩ 4,
      .pair 3485999104 184741888 1574322176 [(16,12645358744109056)] ⟨10,16⟩ 4,
      .pair 153383960576 8128643072 69270175744 [(16,24481414528595132416)] ⟨10,16⟩ 4,
      .pair 181271953408 9606578176 81864753152 [(16,34193050044070887424)] ⟨10,16⟩ 4,
      .drop 11 10363666432 ⟨25,4⟩ 4,
      .drop 6 13222608896 ⟨25,4⟩ 4,
      .drop 6 17092640768 ⟨21,84⟩ 4]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check23 : cleared slice23 plan23 = true := by decide +kernel

end StraightFive

namespace StraightFive

def part0b0a0 : List Term :=
  [⟨946720768,⟨16,0⟩,4⟩,
   ⟨6773159168,⟨16,0⟩,4⟩,
   ⟨14812131328,⟨16,0⟩,-4⟩,
   ⟨17139218432,⟨4,0⟩,4⟩,
   ⟨17277654016,⟨16,0⟩,4⟩,
   ⟨22957978624,⟨16,0⟩,4⟩,
   ⟨27830018048,⟨12,4⟩,4⟩,
   ⟨35975389184,⟨84,0⟩,4⟩,
   ⟨46171958272,⟨16,0⟩,-4⟩,
   ⟨58249920512,⟨16,0⟩,-4⟩,
   ⟨60051267584,⟨153,2⟩,4⟩,
   ⟨73074434048,⟨153,2⟩,4⟩,
   ⟨100972838912,⟨16,0⟩,4⟩,
   ⟨122619740032,⟨4,0⟩,4⟩,
   ⟨123610154816,⟨16,0⟩,4⟩,
   ⟨153383960576,⟨153,50⟩,4⟩,
   ⟨153383960576,⟨2617,2⟩,4⟩,
   ⟨164249109824,⟨16,0⟩,4⟩,
   ⟨199105320448,⟨12,4⟩,4⟩,
   ⟨257380048384,⟨84,0⟩,4⟩,
   ⟨268155471872,⟨4,0⟩,-4⟩,
   ⟨270321396736,⟨16,0⟩,-4⟩,
   ⟨359194184704,⟨16,0⟩,-4⟩,
   ⟨415626046976,⟨4,0⟩,4⟩,
   ⟨416739546112,⟨16,0⟩,-4⟩,
   ⟨418983109888,⟨16,0⟩,4⟩,
   ⟨435420766208,⟨12,4⟩,-4⟩,
   ⟨562860990464,⟨84,0⟩,-4⟩,
   ⟨872403187712,⟨84,0⟩,4⟩,
   ⟨1054543372288,⟨4,0⟩,-4⟩,
   ⟨1057540685824,⟨12,0⟩,4⟩,
   ⟨1063061049344,⟨16,0⟩,-4⟩]

def part0b0a32 : List Term :=
  [⟨1109355785216,⟨12,0⟩,4⟩,
   ⟨1119669988096,⟨16,0⟩,-4⟩,
   ⟨1127227408384,⟨2001,14⟩,4⟩,
   ⟨1141030739968,⟨4,0⟩,-4⟩,
   ⟨1474990956544,⟨84,12⟩,-4⟩,
   ⟨1516294506496,⟨153,2⟩,4⟩,
   ⟨1675932439552,⟨16,0⟩,4⟩,
   ⟨2213496979456,⟨84,0⟩,-4⟩,
   ⟨2448591343616,⟨16,0⟩,4⟩,
   ⟨2462101970944,⟨2001,2⟩,-4⟩,
   ⟨2776828493824,⟨153,14⟩,4⟩,
   ⟨2833535258624,⟨16,12⟩,4⟩,
   ⟨2840872398848,⟨16,0⟩,4⟩,
   ⟨2964588188672,⟨12,0⟩,-4⟩,
   ⟨2973528695776,⟨4,0⟩,4⟩,
   ⟨2997546254288,⟨16,0⟩,4⟩,
   ⟨4252244197376,⟨16,0⟩,-4⟩,
   ⟨4478679952384,⟨16,0⟩,-4⟩,
   ⟨4508909633536,⟨2001,14⟩,4⟩,
   ⟨5828590501888,⟨254,153⟩,4⟩,
   ⟨6241466173312,⟨84,0⟩,4⟩,
   ⟨6288742383616,⟨2001,50⟩,-4⟩,
   ⟨6483218317312,⟨12,0⟩,4⟩,
   ⟨6502770192896,⟨4,0⟩,-4⟩,
   ⟨6555293870848,⟨16,0⟩,-4⟩,
   ⟨7544558386688,⟨4,0⟩,-4⟩,
   ⟨7566002177024,⟨12,0⟩,4⟩,
   ⟨7572201156608,⟨16,12⟩,-4⟩,
   ⟨7605496716544,⟨16,0⟩,-4⟩,
   ⟨7936704846016,⟨12,0⟩,4⟩,
   ⟨8129349910528,⟨153,2⟩,-4⟩,
   ⟨8163318138368,⟨4,0⟩,-4⟩]

def part0b0a64 : List Term :=
  [⟨9794365374464,⟨16,0⟩,4⟩,
   ⟨10552581983744,⟨84,12⟩,-4⟩,
   ⟨11363489595392,⟨16,0⟩,4⟩,
   ⟨11990185017152,⟨16,0⟩,4⟩,
   ⟨13649379018752,⟨84,0⟩,-4⟩,
   ⟨15836102752256,⟨84,0⟩,-4⟩,
   ⟨16545989115904,⟨12,0⟩,-4⟩,
   ⟨16559545581568,⟨16,12⟩,4⟩,
   ⟨17356673831936,⟨12,0⟩,-4⟩,
   ⟨17852251414528,⟨4,0⟩,4⟩,
   ⟨20272065389824,⟨16,12⟩,4⟩,
   ⟨23077300609024,⟨84,12⟩,4⟩,
   ⟨26221175483392,⟨16,0⟩,-4⟩,
   ⟨30421986866176,⟨16,0⟩,-4⟩,
   ⟨44332709064704,⟨16,12⟩,-4⟩,
   ⟨59743052644352,⟨2001,254⟩,-4⟩,
   ⟨238972210577408,⟨2001,254⟩,-8⟩]

def part0b0 : List Term :=
  part0b0a0 ++ part0b0a32 ++ part0b0a64

def part0b1a0 : List Term :=
  [⟨5459206144,⟨153,0⟩,-2⟩,
   ⟨6643130368,⟨153,0⟩,-2⟩,
   ⟨13943996416,⟨153,16⟩,-2⟩,
   ⟨13943996416,⟨2617,0⟩,-2⟩,
   ⟨91831914496,⟨16,0⟩,4⟩,
   ⟨94977032192,⟨153,0⟩,-2⟩,
   ⟨99630512128,⟨153,0⟩,-2⟩,
   ⟨121237129216,⟨153,0⟩,-2⟩,
   ⟨123389212672,⟨14,12⟩,-2⟩,
   ⟨137844955136,⟨153,0⟩,-2⟩,
   ⟨159404132096,⟨2,0⟩,2⟩,
   ⟨193973702912,⟨2,0⟩,2⟩,
   ⟨232999682048,⟨16,0⟩,-4⟩,
   ⟨252438953984,⟨153,4⟩,-2⟩,
   ⟨252438953984,⟨769,0⟩,-2⟩,
   ⟨254477934592,⟨153,16⟩,-2⟩,
   ⟨254477934592,⟨2617,0⟩,-2⟩,
   ⟨269508017152,⟨12,2⟩,2⟩,
   ⟨269838221312,⟨14,12⟩,2⟩,
   ⟨348598767616,⟨2,0⟩,-2⟩,
   ⟨404446670848,⟨2,0⟩,-2⟩,
   ⟨407152722944,⟨16,2⟩,2⟩,
   ⟨407152722944,⟨50,0⟩,2⟩,
   ⟨409900875776,⟨2001,4⟩,-2⟩,
   ⟨424198500352,⟨2,0⟩,-2⟩,
   ⟨492157997056,⟨2,0⟩,-2⟩,
   ⟨529871863808,⟨153,84⟩,-2⟩,
   ⟨529871863808,⟨13089,0⟩,-2⟩,
   ⟨532521865216,⟨2,0⟩,-2⟩,
   ⟨589383483392,⟨12,2⟩,-2⟩,
   ⟨656996439296,⟨16,0⟩,4⟩,
   ⟨688381923328,⟨50,12⟩,2⟩]

def part0b1a32 : List Term :=
  [⟨739031810048,⟨153,0⟩,2⟩,
   ⟨890396852224,⟨16,2⟩,-2⟩,
   ⟨890396852224,⟨50,0⟩,-2⟩,
   ⟨1033044508672,⟨16,2⟩,-2⟩,
   ⟨1033044508672,⟨50,0⟩,-2⟩,
   ⟨1164564955136,⟨2,0⟩,2⟩,
   ⟨1436776738816,⟨16,0⟩,-4⟩,
   ⟨1505413234688,⟨50,12⟩,-2⟩,
   ⟨1662504187904,⟨4,0⟩,4⟩,
   ⟨1666958184448,⟨16,0⟩,-4⟩,
   ⟨1675932439552,⟨16,0⟩,4⟩,
   ⟨2398170062848,⟨153,0⟩,-2⟩,
   ⟨2515670431232,⟨153,0⟩,-2⟩,
   ⟨3489612750848,⟨84,0⟩,4⟩,
   ⟨4024954335424,⟨2,0⟩,2⟩,
   ⟨4218173489152,⟨4,0⟩,-4⟩,
   ⟨4252244197376,⟨16,0⟩,-4⟩,
   ⟨4478679952384,⟨16,0⟩,-4⟩,
   ⟨4508909633536,⟨2001,14⟩,4⟩,
   ⟨4564122959872,⟨4,0⟩,-4⟩,
   ⟨6539628271616,⟨254,12⟩,2⟩,
   ⟨7371000710656,⟨14,0⟩,2⟩,
   ⟨8802118882304,⟨2,0⟩,-2⟩,
   ⟨8853987917824,⟨84,0⟩,-4⟩,
   ⟨9592680251392,⟨153,0⟩,-2⟩,
   ⟨9794365374464,⟨16,0⟩,4⟩,
   ⟨9848407883776,⟨2001,2⟩,-4⟩,
   ⟨10062681724928,⟨153,0⟩,-2⟩,
   ⟨10212278438912,⟨2,0⟩,-2⟩,
   ⟨11049828703232,⟨2,0⟩,-2⟩,
   ⟨11363489595392,⟨16,0⟩,4⟩,
   ⟨11894114783104,⟨4,0⟩,4⟩]

def part0b1a64 : List Term :=
  [⟨11990185017152,⟨16,0⟩,4⟩,
   ⟨13487330533376,⟨153,0⟩,2⟩,
   ⟨14301425729536,⟨254,12⟩,-2⟩,
   ⟨15471803471872,⟨254,0⟩,2⟩,
   ⟨15576233279488,⟨2001,0⟩,-2⟩,
   ⟨16119543013376,⟨14,0⟩,-2⟩,
   ⟨16339403988992,⟨2001,0⟩,-2⟩,
   ⟨18702003888128,⟨14,0⟩,-2⟩,
   ⟨20235830878208,⟨14,0⟩,-2⟩,
   ⟨21579094316032,⟨2,0⟩,-2⟩,
   ⟨21724746416128,⟨2001,84⟩,2⟩,
   ⟨24164722819072,⟨2,0⟩,2⟩,
   ⟨24965864693248,⟨84,0⟩,4⟩,
   ⟨25154969534464,⟨2001,50⟩,-4⟩,
   ⟨26011080771584,⟨4,0⟩,-4⟩,
   ⟨26158513086464,⟨254,12⟩,2⟩,
   ⟨26221175483392,⟨16,0⟩,-4⟩,
   ⟨30178233546752,⟨4,0⟩,-4⟩,
   ⟨30421986866176,⟨16,0⟩,-4⟩,
   ⟨32653272553472,⟨4,0⟩,-4⟩,
   ⟨33835080384512,⟨254,0⟩,-2⟩,
   ⟨39255691329536,⟨254,0⟩,-2⟩,
   ⟨41734381273088,⟨2001,16⟩,-2⟩,
   ⟨44253468295168,⟨14,0⟩,2⟩,
   ⟨47191033167872,⟨2,0⟩,2⟩,
   ⟨53949322133504,⟨153,0⟩,2⟩,
   ⟨54597516075008,⟨84,0⟩,-4⟩,
   ⟨54751358959616,⟨2,0⟩,2⟩,
   ⟨57205702918144,⟨254,12⟩,-2⟩,
   ⟨63344411009024,⟨84,0⟩,-4⟩,
   ⟨71409005658112,⟨4,0⟩,4⟩,
   ⟨238972210577408,⟨2001,254⟩,-4⟩]

def part0b1a96 : List Term :=
  [⟨955888842309632,⟨2001,254⟩,-4⟩]

def part0b1 : List Term :=
  part0b1a0 ++ part0b1a32 ++ part0b1a64 ++ part0b1a96

def part0b4a0 : List Term :=
  [⟨381586432,⟨16,0⟩,4⟩,
   ⟨834486272,⟨16,0⟩,-4⟩,
   ⟨5459206144,⟨153,0⟩,-2⟩,
   ⟨6643130368,⟨153,0⟩,-2⟩,
   ⟨6908154368,⟨4,0⟩,4⟩,
   ⟨6963952384,⟨16,0⟩,4⟩,
   ⟨9253470976,⟨16,0⟩,4⟩,
   ⟨11217201152,⟨12,4⟩,4⟩,
   ⟨13943996416,⟨153,16⟩,-2⟩,
   ⟨13943996416,⟨2617,0⟩,-2⟩,
   ⟨14500284416,⟨84,0⟩,4⟩,
   ⟨15107350528,⟨4,0⟩,-4⟩,
   ⟨15229374464,⟨16,0⟩,-4⟩,
   ⟨20236292096,⟨16,0⟩,-4⟩,
   ⟨23478284288,⟨16,0⟩,-4⟩,
   ⟨24530747392,⟨12,4⟩,-4⟩,
   ⟨31710478336,⟨84,0⟩,-4⟩,
   ⟨94977032192,⟨153,0⟩,-2⟩,
   ⟨99630512128,⟨153,0⟩,-2⟩,
   ⟨121237129216,⟨153,0⟩,-2⟩,
   ⟨123389212672,⟨14,12⟩,-2⟩,
   ⟨137844955136,⟨153,0⟩,-2⟩,
   ⟨159404132096,⟨2,0⟩,2⟩,
   ⟨167522743424,⟨4,0⟩,4⟩,
   ⟨168875845312,⟨16,0⟩,4⟩,
   ⟨193973702912,⟨2,0⟩,2⟩,
   ⟨252438953984,⟨153,4⟩,-2⟩,
   ⟨252438953984,⟨769,0⟩,-2⟩,
   ⟨254477934592,⟨153,16⟩,-2⟩,
   ⟨254477934592,⟨2617,0⟩,-2⟩,
   ⟨269508017152,⟨12,2⟩,2⟩,
   ⟨269838221312,⟨14,12⟩,2⟩]

def part0b4a32 : List Term :=
  [⟨348598767616,⟨2,0⟩,-2⟩,
   ⟨351631897088,⟨84,0⟩,4⟩,
   ⟨366353250304,⟨4,0⟩,-4⟩,
   ⟨369312330752,⟨16,0⟩,-4⟩,
   ⟨404446670848,⟨2,0⟩,-2⟩,
   ⟨407152722944,⟨16,2⟩,2⟩,
   ⟨407152722944,⟨50,0⟩,2⟩,
   ⟨409900875776,⟨2001,4⟩,-2⟩,
   ⟨424198500352,⟨2,0⟩,-2⟩,
   ⟨425045542912,⟨4,0⟩,-4⟩,
   ⟨426253643776,⟨12,0⟩,4⟩,
   ⟨428478688256,⟨16,0⟩,-4⟩,
   ⟨447138301184,⟨12,0⟩,4⟩,
   ⟨459905247232,⟨4,0⟩,-4⟩,
   ⟨492157997056,⟨2,0⟩,-2⟩,
   ⟨529871863808,⟨153,84⟩,-2⟩,
   ⟨529871863808,⟨13089,0⟩,-2⟩,
   ⟨532521865216,⟨2,0⟩,-2⟩,
   ⟨589383483392,⟨12,2⟩,-2⟩,
   ⟨594511661056,⟨84,12⟩,-4⟩,
   ⟨675503381248,⟨16,0⟩,4⟩,
   ⟨688381923328,⟨50,12⟩,2⟩,
   ⟨739031810048,⟨153,0⟩,2⟩,
   ⟨768979099648,⟨84,0⟩,-4⟩,
   ⟨890396852224,⟨16,2⟩,-2⟩,
   ⟨890396852224,⟨50,0⟩,-2⟩,
   ⟨892174802944,⟨84,0⟩,-4⟩,
   ⟨932168400896,⟨12,0⟩,-4⟩,
   ⟨977840779264,⟨12,0⟩,-4⟩,
   ⟨1005760643072,⟨4,0⟩,4⟩,
   ⟨1033044508672,⟨16,2⟩,-2⟩,
   ⟨1033044508672,⟨50,0⟩,-2⟩]

def part0b4a64 : List Term :=
  [⟨1142088190976,⟨16,12⟩,4⟩,
   ⟨1164564955136,⟨2,0⟩,2⟩,
   ⟨1300129611776,⟨84,12⟩,4⟩,
   ⟨1477249323008,⟨16,0⟩,-4⟩,
   ⟨1505413234688,⟨50,12⟩,-2⟩,
   ⟨1713914753024,⟨16,0⟩,-4⟩,
   ⟨2398170062848,⟨153,0⟩,-2⟩,
   ⟨2497617412096,⟨16,12⟩,-4⟩,
   ⟨2515670431232,⟨153,0⟩,-2⟩,
   ⟨4024954335424,⟨2,0⟩,2⟩,
   ⟨6539628271616,⟨254,12⟩,2⟩,
   ⟨7371000710656,⟨14,0⟩,2⟩,
   ⟨8802118882304,⟨2,0⟩,-2⟩,
   ⟨9592680251392,⟨153,0⟩,-2⟩,
   ⟨10062681724928,⟨153,0⟩,-2⟩,
   ⟨10212278438912,⟨2,0⟩,-2⟩,
   ⟨11049828703232,⟨2,0⟩,-2⟩,
   ⟨13487330533376,⟨153,0⟩,2⟩,
   ⟨14301425729536,⟨254,12⟩,-2⟩,
   ⟨15471803471872,⟨254,0⟩,2⟩,
   ⟨15576233279488,⟨2001,0⟩,-2⟩,
   ⟨16119543013376,⟨14,0⟩,-2⟩,
   ⟨16339403988992,⟨2001,0⟩,-2⟩,
   ⟨18702003888128,⟨14,0⟩,-2⟩,
   ⟨20235830878208,⟨14,0⟩,-2⟩,
   ⟨21579094316032,⟨2,0⟩,-2⟩,
   ⟨21724746416128,⟨2001,84⟩,2⟩,
   ⟨24164722819072,⟨2,0⟩,2⟩,
   ⟨26158513086464,⟨254,12⟩,2⟩,
   ⟨33835080384512,⟨254,0⟩,-2⟩,
   ⟨39255691329536,⟨254,0⟩,-2⟩,
   ⟨41734381273088,⟨2001,16⟩,-2⟩]

def part0b4a96 : List Term :=
  [⟨44253468295168,⟨14,0⟩,2⟩,
   ⟨47191033167872,⟨2,0⟩,2⟩,
   ⟨53949322133504,⟨153,0⟩,2⟩,
   ⟨54751358959616,⟨2,0⟩,2⟩,
   ⟨57205702918144,⟨254,12⟩,-2⟩]

def part0b4 : List Term :=
  part0b4a0 ++ part0b4a32 ++ part0b4a64 ++ part0b4a96

def pieces0 : Fin 11 → List Term := ![part0b0, part0b1, [], [], part0b4, [], [], [], [], [], []]

def part1b0a0 : List Term :=
  [⟨3786883072,⟨16,0⟩,4⟩,
   ⟨27092636672,⟨16,0⟩,4⟩,
   ⟨59248525312,⟨16,0⟩,-4⟩,
   ⟨68556873728,⟨4,0⟩,4⟩,
   ⟨69110616064,⟨16,0⟩,4⟩,
   ⟨91831914496,⟨16,0⟩,4⟩,
   ⟨111320072192,⟨12,4⟩,4⟩,
   ⟨143901556736,⟨84,0⟩,4⟩,
   ⟨184687833088,⟨16,0⟩,-4⟩,
   ⟨232999682048,⟨16,0⟩,-4⟩,
   ⟨240205070336,⟨153,2⟩,4⟩,
   ⟨292297736192,⟨153,2⟩,4⟩,
   ⟨403891355648,⟨16,0⟩,4⟩,
   ⟨490478960128,⟨4,0⟩,4⟩,
   ⟨494440619264,⟨16,0⟩,4⟩,
   ⟨613535842304,⟨153,50⟩,4⟩,
   ⟨613535842304,⟨2617,2⟩,4⟩,
   ⟨656996439296,⟨16,0⟩,4⟩,
   ⟨796421281792,⟨12,4⟩,4⟩,
   ⟨1029520193536,⟨84,0⟩,4⟩,
   ⟨1072621887488,⟨4,0⟩,-4⟩,
   ⟨1081285586944,⟨16,0⟩,-4⟩,
   ⟨1436776738816,⟨16,0⟩,-4⟩,
   ⟨1662504187904,⟨4,0⟩,4⟩,
   ⟨1666958184448,⟨16,0⟩,-4⟩,
   ⟨1675932439552,⟨16,0⟩,4⟩,
   ⟨1741683064832,⟨12,4⟩,-4⟩,
   ⟨2251443961856,⟨84,0⟩,-4⟩,
   ⟨3489612750848,⟨84,0⟩,4⟩,
   ⟨4218173489152,⟨4,0⟩,-4⟩,
   ⟨4230162743296,⟨12,0⟩,4⟩,
   ⟨4252244197376,⟨16,0⟩,-4⟩]

def part1b0a32 : List Term :=
  [⟨4437423140864,⟨12,0⟩,4⟩,
   ⟨4478679952384,⟨16,0⟩,-4⟩,
   ⟨4508909633536,⟨2001,14⟩,4⟩,
   ⟨4564122959872,⟨4,0⟩,-4⟩,
   ⟨5899963826176,⟨84,12⟩,-4⟩,
   ⟨6065178025984,⟨153,2⟩,4⟩,
   ⟨6703729758208,⟨16,0⟩,4⟩,
   ⟨8853987917824,⟨84,0⟩,-4⟩,
   ⟨9794365374464,⟨16,0⟩,4⟩,
   ⟨9848407883776,⟨2001,2⟩,-4⟩,
   ⟨11107313975296,⟨153,14⟩,4⟩,
   ⟨11334141034496,⟨16,12⟩,4⟩,
   ⟨11363489595392,⟨16,0⟩,4⟩,
   ⟨11858352754688,⟨12,0⟩,-4⟩,
   ⟨11894114783104,⟨4,0⟩,4⟩,
   ⟨11990185017152,⟨16,0⟩,4⟩,
   ⟨17008976789504,⟨16,0⟩,-4⟩,
   ⟨17914719809536,⟨16,0⟩,-4⟩,
   ⟨18035638534144,⟨2001,14⟩,4⟩,
   ⟨23314362007552,⟨254,153⟩,4⟩,
   ⟨24965864693248,⟨84,0⟩,4⟩,
   ⟨25154969534464,⟨2001,50⟩,-4⟩,
   ⟨25932873269248,⟨12,0⟩,4⟩,
   ⟨26011080771584,⟨4,0⟩,-4⟩,
   ⟨26221175483392,⟨16,0⟩,-4⟩,
   ⟨30178233546752,⟨4,0⟩,-4⟩,
   ⟨30264008708096,⟨12,0⟩,4⟩,
   ⟨30288804626432,⟨16,12⟩,-4⟩,
   ⟨30421986866176,⟨16,0⟩,-4⟩,
   ⟨31746819384064,⟨12,0⟩,4⟩,
   ⟨32517399642112,⟨153,2⟩,-4⟩,
   ⟨32653272553472,⟨4,0⟩,-4⟩]

def part1b0a64 : List Term :=
  [⟨39177461497856,⟨16,0⟩,4⟩,
   ⟨42210327934976,⟨84,12⟩,-4⟩,
   ⟨45453958381568,⟨16,0⟩,4⟩,
   ⟨47960740068608,⟨16,0⟩,4⟩,
   ⟨54597516075008,⟨84,0⟩,-4⟩,
   ⟨63344411009024,⟨84,0⟩,-4⟩,
   ⟨66183956463616,⟨12,0⟩,-4⟩,
   ⟨66238182326272,⟨16,12⟩,4⟩,
   ⟨69426695327744,⟨12,0⟩,-4⟩,
   ⟨71409005658112,⟨4,0⟩,4⟩,
   ⟨81088261559296,⟨16,12⟩,4⟩,
   ⟨92309202436096,⟨84,12⟩,4⟩,
   ⟨104884701933568,⟨16,0⟩,-4⟩,
   ⟨121687947464704,⟨16,0⟩,-4⟩,
   ⟨177330836258816,⟨16,12⟩,-4⟩,
   ⟨238972210577408,⟨2001,254⟩,-4⟩,
   ⟨955888842309632,⟨2001,254⟩,-8⟩]

def part1b0 : List Term :=
  part1b0a0 ++ part1b0a32 ++ part1b0a64

def part1b1a0 : List Term :=
  [⟨2465447936,⟨10,0⟩,2⟩,
   ⟨3000123392,⟨10,0⟩,2⟩,
   ⟨6297288704,⟨16,10⟩,2⟩,
   ⟨6297288704,⟨186,0⟩,2⟩,
   ⟨17638644736,⟨10,0⟩,2⟩,
   ⟨21463892992,⟨10,0⟩,2⟩,
   ⟨27685974016,⟨76,0⟩,2⟩,
   ⟨33690161152,⟨76,0⟩,2⟩,
   ⟨42892853248,⟨10,0⟩,2⟩,
   ⟨44994424832,⟨10,0⟩,2⟩,
   ⟨45052923904,⟨16,10⟩,2⟩,
   ⟨45052923904,⟨186,0⟩,2⟩,
   ⟨54752251904,⟨10,0⟩,2⟩,
   ⟨62252560384,⟨10,0⟩,2⟩,
   ⟨70715981824,⟨76,16⟩,2⟩,
   ⟨70715981824,⟨1308,0⟩,2⟩,
   ⟨87465771008,⟨25,14⟩,-2⟩,
   ⟨112995334144,⟨2,1⟩,2⟩,
   ⟨114004688896,⟨10,4⟩,2⟩,
   ⟨114004688896,⟨54,0⟩,2⟩,
   ⟨114925518848,⟨16,10⟩,2⟩,
   ⟨114925518848,⟨186,0⟩,2⟩,
   ⟨120240902144,⟨10,0⟩,-2⟩,
   ⟨121862422528,⟨181,14⟩,-2⟩,
   ⟨137500346368,⟨2,1⟩,2⟩,
   ⟨146317242368,⟨10,0⟩,-2⟩,
   ⟨157431701504,⟨13,2⟩,2⟩,
   ⟨185116524544,⟨142,4⟩,2⟩,
   ⟨188732555264,⟨76,0⟩,-2⟩,
   ⟨191043657728,⟨25,2⟩,2⟩,
   ⟨191573516288,⟨13,2⟩,2⟩,
   ⟨229662507008,⟨76,0⟩,-2⟩]

def part1b1a32 : List Term :=
  [⟨239296970752,⟨84,10⟩,2⟩,
   ⟨239296970752,⟨934,0⟩,2⟩,
   ⟨266173186048,⟨181,2⟩,2⟩,
   ⟨286696374272,⟨2,1⟩,-2⟩,
   ⟨288614588416,⟨33,2⟩,2⟩,
   ⟨288614588416,⟨50,1⟩,2⟩,
   ⟨306869915648,⟨10,0⟩,2⟩,
   ⟨307121340416,⟨16,10⟩,-2⟩,
   ⟨307121340416,⟨186,0⟩,-2⟩,
   ⟨321905266432,⟨10,0⟩,2⟩,
   ⟨333756301312,⟨10,0⟩,-2⟩,
   ⟨348871491584,⟨2,1⟩,-2⟩,
   ⟨377483853824,⟨2,1⟩,-2⟩,
   ⟨391716047104,⟨10,0⟩,2⟩,
   ⟨402114707456,⟨50,13⟩,2⟩,
   ⟨402114707456,⟨237,2⟩,2⟩,
   ⟨445375779584,⟨10,0⟩,2⟩,
   ⟨481669234688,⟨76,0⟩,2⟩,
   ⟨482063876096,⟨76,16⟩,-2⟩,
   ⟨482063876096,⟨1308,0⟩,-2⟩,
   ⟨487966932992,⟨50,25⟩,2⟩,
   ⟨505269025792,⟨76,0⟩,2⟩,
   ⟨525932560384,⟨13,2⟩,-2⟩,
   ⟨614845441024,⟨76,0⟩,2⟩,
   ⟨679864041472,⟨181,50⟩,2⟩,
   ⟨699070843904,⟨76,0⟩,2⟩,
   ⟨732284715008,⟨33,2⟩,-2⟩,
   ⟨732284715008,⟨50,1⟩,-2⟩,
   ⟨815627933696,⟨10,4⟩,2⟩,
   ⟨815627933696,⟨54,0⟩,2⟩,
   ⟨822215861248,⟨16,10⟩,2⟩,
   ⟨822215861248,⟨186,0⟩,2⟩]

def part1b1a64 : List Term :=
  [⟨1083044544512,⟨10,0⟩,2⟩,
   ⟨1136109227008,⟨10,0⟩,2⟩,
   ⟨1280226123776,⟨76,4⟩,2⟩,
   ⟨1280226123776,⟨384,0⟩,2⟩,
   ⟨1290566668288,⟨76,16⟩,2⟩,
   ⟨1290566668288,⟨1308,0⟩,2⟩,
   ⟨1324385951744,⟨142,4⟩,2⟩,
   ⟨1712011108352,⟨84,10⟩,2⟩,
   ⟨1712011108352,⟨934,0⟩,2⟩,
   ⟨2078783012864,⟨1000,4⟩,2⟩,
   ⟨2387804966912,⟨10,0⟩,-2⟩,
   ⟨2687207309312,⟨84,76⟩,2⟩,
   ⟨2687207309312,⟨6544,0⟩,2⟩,
   ⟨2853132187136,⟨2,1⟩,2⟩,
   ⟨3036082779136,⟨10,0⟩,-2⟩,
   ⟨3747947036672,⟨76,0⟩,-2⟩,
   ⟨3975150462976,⟨13,2⟩,2⟩,
   ⟨4332178178048,⟨10,0⟩,2⟩,
   ⟨4544436908032,⟨10,0⟩,2⟩,
   ⟨4635685863424,⟨254,25⟩,2⟩,
   ⟨4765497020416,⟨76,0⟩,-2⟩,
   ⟨5225013161984,⟨14,1⟩,2⟩,
   ⟨6091052498944,⟨10,0⟩,-2⟩,
   ⟨6458708393984,⟨254,181⟩,2⟩,
   ⟨7034427932672,⟨142,0⟩,2⟩,
   ⟨7239083450368,⟨2,1⟩,-2⟩,
   ⟨7279793618944,⟨14,13⟩,2⟩,
   ⟨7379085672448,⟨142,0⟩,2⟩,
   ⟨7748465370112,⟨10,0⟩,2⟩,
   ⟨7832789966848,⟨2,1⟩,-2⟩,
   ⟨8128107977408,⟨10,0⟩,2⟩,
   ⟨9811175800832,⟨142,84⟩,-2⟩]

def part1b1a96 : List Term :=
  [⟨10913100627968,⟨13,2⟩,-2⟩,
   ⟨10967354359808,⟨254,1⟩,2⟩,
   ⟨12144331116544,⟨10,0⟩,-2⟩,
   ⟨12162148175872,⟨76,0⟩,2⟩,
   ⟨12758042901248,⟨76,0⟩,2⟩,
   ⟨13257116680192,⟨14,1⟩,-2⟩,
   ⟨14344386445312,⟨14,1⟩,-2⟩,
   ⟨15280358883328,⟨254,13⟩,2⟩,
   ⟨15296573186048,⟨2,1⟩,-2⟩,
   ⟨16277431042048,⟨10,0⟩,2⟩,
   ⟨18542743453696,⟨254,25⟩,2⟩,
   ⟨18847785091072,⟨142,16⟩,2⟩,
   ⟨19061988081664,⟨76,0⟩,-2⟩,
   ⟨19719507951616,⟨142,0⟩,-2⟩,
   ⟨19985437294592,⟨14,13⟩,-2⟩,
   ⟨21312079495168,⟨13,2⟩,-2⟩,
   ⟨24364209995776,⟨10,0⟩,-2⟩,
   ⟨25549385433088,⟨76,0⟩,2⟩,
   ⟨25834833575936,⟨254,181⟩,2⟩,
   ⟨27826819170304,⟨254,1⟩,-2⟩,
   ⟨30952139063296,⟨1000,0⟩,-2⟩,
   ⟨30993861480448,⟨10,0⟩,2⟩,
   ⟨32512431909632,⟨10,0⟩,2⟩,
   ⟨38811089895424,⟨2,1⟩,2⟩,
   ⟨43577440646144,⟨10,0⟩,-2⟩,
   ⟨48648592703488,⟨76,0⟩,2⟩,
   ⟨50326666166272,⟨142,0⟩,2⟩,
   ⟨50367899828224,⟨142,16⟩,-2⟩,
   ⟨51032171604992,⟨76,0⟩,2⟩,
   ⟨52792463694848,⟨142,0⟩,2⟩,
   ⟨65109724168192,⟨10,0⟩,2⟩,
   ⟨68400033419264,⟨76,0⟩,-2⟩]

def part1b1a128 : List Term :=
  [⟨70192455442432,⟨142,84⟩,-2⟩,
   ⟨78993754488832,⟨1000,0⟩,2⟩,
   ⟨79058475679744,⟨1000,16⟩,-2⟩,
   ⟨82864120229888,⟨1000,0⟩,2⟩,
   ⟨102197541732352,⟨76,0⟩,2⟩,
   ⟨110175499681792,⟨1000,84⟩,-2⟩,
   ⟨134843401244672,⟨142,16⟩,2⟩,
   ⟨174309762584576,⟨10,0⟩,-2⟩,
   ⟨211652933599232,⟨1000,16⟩,2⟩,
   ⟨273600133677056,⟨76,0⟩,-2⟩]

def part1b1 : List Term :=
  part1b1a0 ++ part1b1a32 ++ part1b1a64 ++ part1b1a96 ++ part1b1a128

def part1b4a0 : List Term :=
  [⟨105900032,⟨1,0⟩,2⟩,
   ⟨128866304,⟨1,0⟩,2⟩,
   ⟨147546112,⟨13,0⟩,2⟩,
   ⟨179544064,⟨13,0⟩,2⟩,
   ⟨270491648,⟨16,1⟩,2⟩,
   ⟨270491648,⟨33,0⟩,2⟩,
   ⟨376864768,⟨16,13⟩,2⟩,
   ⟨376864768,⟨237,0⟩,2⟩,
   ⟨1842405376,⟨1,0⟩,2⟩,
   ⟨1932675584,⟨1,0⟩,2⟩,
   ⟨2351810048,⟨1,0⟩,2⟩,
   ⟨2566946816,⟨13,0⟩,2⟩,
   ⟨2568075776,⟨1,0⟩,2⟩,
   ⟨2673975808,⟨1,0⟩,2⟩,
   ⟨2692716544,⟨13,0⟩,2⟩,
   ⟨3125007872,⟨1,0⟩,2⟩,
   ⟨3276679168,⟨13,0⟩,2⟩,
   ⟨3577993216,⟨13,0⟩,2⟩,
   ⟨3725539328,⟨13,0⟩,2⟩,
   ⟨4353943552,⟨13,0⟩,2⟩,
   ⟨4896919552,⟨4,1⟩,2⟩,
   ⟨4896919552,⟨9,0⟩,2⟩,
   ⟨4936472576,⟨16,1⟩,2⟩,
   ⟨4936472576,⟨33,0⟩,2⟩,
   ⟨6515826688,⟨1,0⟩,-2⟩,
   ⟨6559422464,⟨16,1⟩,2⟩,
   ⟨6559422464,⟨33,0⟩,2⟩,
   ⟨6822674432,⟨13,4⟩,2⟩,
   ⟨6822674432,⟨69,0⟩,2⟩,
   ⟨6877782016,⟨16,13⟩,2⟩,
   ⟨6877782016,⟨237,0⟩,2⟩,
   ⟨7928897536,⟨1,0⟩,-2⟩]

def part1b4a32 : List Term :=
  [⟨7951433728,⟨12,9⟩,2⟩,
   ⟨7951433728,⟨25,4⟩,2⟩,
   ⟨8579178496,⟨1,0⟩,-2⟩,
   ⟨9138970624,⟨16,13⟩,2⟩,
   ⟨9138970624,⟨237,0⟩,2⟩,
   ⟨10278682624,⟨84,1⟩,2⟩,
   ⟨10278682624,⟨169,0⟩,2⟩,
   ⟨10930991104,⟨10,2⟩,2⟩,
   ⟨11078402048,⟨69,12⟩,2⟩,
   ⟨11078402048,⟨181,4⟩,2⟩,
   ⟨11953012736,⟨13,0⟩,-2⟩,
   ⟨13301567488,⟨10,2⟩,2⟩,
   ⟨14320861184,⟨84,13⟩,2⟩,
   ⟨14320861184,⟨1189,0⟩,2⟩,
   ⟨14336057344,⟨1,0⟩,-2⟩,
   ⟨16642834432,⟨16,1⟩,-2⟩,
   ⟨16642834432,⟨33,0⟩,-2⟩,
   ⟨17157505024,⟨76,2⟩,2⟩,
   ⟨19973832704,⟨13,0⟩,-2⟩,
   ⟨20878409728,⟨76,2⟩,2⟩,
   ⟨27920121856,⟨50,10⟩,2⟩,
   ⟨27920121856,⟨186,2⟩,2⟩,
   ⟨43823988736,⟨76,50⟩,2⟩,
   ⟨43823988736,⟨1308,2⟩,2⟩,
   ⟨44678330368,⟨1,0⟩,2⟩,
   ⟨46520735744,⟨1,0⟩,2⟩,
   ⟨46867382912,⟨1,0⟩,2⟩,
   ⟨48800058496,⟨1,0⟩,2⟩,
   ⟨57031393664,⟨1,0⟩,2⟩,
   ⟨62248460288,⟨13,0⟩,2⟩,
   ⟨64815407104,⟨13,0⟩,2⟩,
   ⟨64843913344,⟨1,0⟩,2⟩]

def part1b4a64 : List Term :=
  [⟨65298376192,⟨13,0⟩,2⟩,
   ⟨67991092736,⟨13,0⟩,2⟩,
   ⟨79459469824,⟨13,0⟩,2⟩,
   ⟨90344328704,⟨13,0⟩,2⟩,
   ⟨113359683584,⟨1,0⟩,-2⟩,
   ⟨118750299136,⟨4,1⟩,2⟩,
   ⟨118750299136,⟨9,0⟩,2⟩,
   ⟨118913837056,⟨1,0⟩,-2⟩,
   ⟨119709459968,⟨16,1⟩,2⟩,
   ⟨119709459968,⟨33,0⟩,2⟩,
   ⟨144702380032,⟨1,0⟩,-2⟩,
   ⟨156570007552,⟨1,0⟩,-2⟩,
   ⟨164524623872,⟨1,0⟩,-2⟩,
   ⟨165449854976,⟨13,4⟩,2⟩,
   ⟨165449854976,⟨69,0⟩,2⟩,
   ⟨166786213888,⟨16,13⟩,2⟩,
   ⟨166786213888,⟨237,0⟩,2⟩,
   ⟨178017953792,⟨1,0⟩,-2⟩,
   ⟨178713321472,⟨1,0⟩,2⟩,
   ⟨186082942976,⟨1,0⟩,2⟩,
   ⟨187469531648,⟨1,0⟩,2⟩,
   ⟨195200233984,⟨1,0⟩,2⟩,
   ⟨205186555904,⟨142,14⟩,2⟩,
   ⟨218142482432,⟨13,0⟩,-2⟩,
   ⟨228125574656,⟨1,0⟩,2⟩,
   ⟨248025014272,⟨13,0⟩,-2⟩,
   ⟨248993841152,⟨13,0⟩,2⟩,
   ⟨249258053632,⟨84,1⟩,2⟩,
   ⟨249258053632,⟨169,0⟩,2⟩,
   ⟨259261628416,⟨13,0⟩,2⟩,
   ⟨261193504768,⟨13,0⟩,2⟩,
   ⟨261633046528,⟨1,0⟩,-2⟩]

def part1b4a96 : List Term :=
  [⟨271964370944,⟨13,0⟩,2⟩,
   ⟨276007525376,⟨10,2⟩,2⟩,
   ⟨301298106368,⟨4,1⟩,-2⟩,
   ⟨301298106368,⟨9,0⟩,-2⟩,
   ⟨302154481664,⟨12,1⟩,2⟩,
   ⟨302154481664,⟨25,0⟩,2⟩,
   ⟨303731728384,⟨16,1⟩,-2⟩,
   ⟨303731728384,⟨33,0⟩,-2⟩,
   ⟨316958795776,⟨12,1⟩,2⟩,
   ⟨316958795776,⟨25,0⟩,2⟩,
   ⟨317837879296,⟨13,0⟩,2⟩,
   ⟨322064973824,⟨1000,14⟩,2⟩,
   ⟨326008782848,⟨4,1⟩,-2⟩,
   ⟨326008782848,⟨9,0⟩,-2⟩,
   ⟨347280883712,⟨84,13⟩,2⟩,
   ⟨347280883712,⟨1189,0⟩,2⟩,
   ⟨347649390592,⟨1,0⟩,-2⟩,
   ⟨364522446848,⟨13,0⟩,-2⟩,
   ⟨420979277824,⟨13,12⟩,2⟩,
   ⟨420979277824,⟨181,0⟩,2⟩,
   ⟨421425987584,⟨84,25⟩,-2⟩,
   ⟨421425987584,⟨169,12⟩,-2⟩,
   ⟨433227001856,⟨76,2⟩,2⟩,
   ⟨441605513216,⟨13,12⟩,2⟩,
   ⟨441605513216,⟨181,0⟩,2⟩,
   ⟨448170635264,⟨142,2⟩,-2⟩,
   ⟨453438734336,⟨1,0⟩,-2⟩,
   ⟨454214483968,⟨13,4⟩,-2⟩,
   ⟨454214483968,⟨69,0⟩,-2⟩,
   ⟨475655348224,⟨1,0⟩,-2⟩,
   ⟨478837839872,⟨16,1⟩,2⟩,
   ⟨478837839872,⟨33,0⟩,2⟩]

def part1b4a128 : List Term :=
  [⟨484365443072,⟨13,0⟩,-2⟩,
   ⟨505459564544,⟨14,10⟩,2⟩,
   ⟨578809520128,⟨1,0⟩,-2⟩,
   ⟨587155308544,⟨181,84⟩,-2⟩,
   ⟨587155308544,⟨1189,12⟩,-2⟩,
   ⟨626280030208,⟨1,0⟩,-2⟩,
   ⟨632427708416,⟨84,1⟩,-2⟩,
   ⟨632427708416,⟨169,0⟩,-2⟩,
   ⟨667144855552,⟨16,13⟩,2⟩,
   ⟨667144855552,⟨237,0⟩,2⟩,
   ⟨703457705984,⟨1000,2⟩,-2⟩,
   ⟨793379569664,⟨76,14⟩,2⟩,
   ⟨809581502464,⟨25,16⟩,2⟩,
   ⟨809581502464,⟨33,12⟩,2⟩,
   ⟨820746223616,⟨142,14⟩,2⟩,
   ⟨872569929728,⟨13,0⟩,-2⟩,
   ⟨882070224896,⟨1,0⟩,2⟩,
   ⟨1046532186112,⟨1,0⟩,-2⟩,
   ⟨1060964630528,⟨254,10⟩,2⟩,
   ⟨1127956250624,⟨181,16⟩,2⟩,
   ⟨1127956250624,⟨237,12⟩,2⟩,
   ⟨1128127841792,⟨1,0⟩,2⟩,
   ⟨1144724996096,⟨142,50⟩,-2⟩,
   ⟨1183401418528,⟨1,0⟩,2⟩,
   ⟨1214926913536,⟨16,1⟩,-2⟩,
   ⟨1214926913536,⟨33,0⟩,-2⟩,
   ⟨1288259895296,⟨1000,14⟩,2⟩,
   ⟨1458089787392,⟨13,0⟩,-2⟩,
   ⟨1479766458368,⟨10,2⟩,-2⟩,
   ⟨1571773622272,⟨13,0⟩,2⟩,
   ⟨1648783998848,⟨13,0⟩,2⟩,
   ⟨1665311571968,⟨254,76⟩,2⟩]

def part1b4a160 : List Term :=
  [⟨1796783538176,⟨1000,50⟩,-2⟩,
   ⟨2322671403008,⟨76,2⟩,-2⟩,
   ⟨2862332010496,⟨1,0⟩,-2⟩,
   ⟨3002574385664,⟨1,0⟩,-2⟩,
   ⟨3097083437056,⟨1,0⟩,-2⟩,
   ⟨3248827656704,⟨1,0⟩,-2⟩,
   ⟨4315037597696,⟨13,0⟩,-2⟩,
   ⟨4512511367168,⟨1,0⟩,4⟩,
   ⟨4526456510464,⟨13,0⟩,-2⟩,
   ⟨4733605674112,⟨1,0⟩,4⟩,
   ⟨6287094489088,⟨13,0⟩,4⟩,
   ⟨6344601378304,⟨1,0⟩,-2⟩,
   ⟨6595135995392,⟨13,0⟩,4⟩,
   ⟨8839669336064,⟨13,0⟩,-2⟩,
   ⟨10874887462912,⟨254,142⟩,-2⟩,
   ⟨11449328041984,⟨1,0⟩,-4⟩,
   ⟨12010297542656,⟨1,0⟩,-4⟩,
   ⟨12388333748224,⟨1,0⟩,-4⟩,
   ⟨12995310626816,⟨1,0⟩,-4⟩,
   ⟨16097781604352,⟨1,0⟩,2⟩,
   ⟨17069443612672,⟨1000,254⟩,-2⟩,
   ⟨17260150390784,⟨13,0⟩,-4⟩,
   ⟨18105826041856,⟨13,0⟩,-4⟩,
   ⟨25378405513216,⟨1,0⟩,-4⟩,
   ⟨35358677344256,⟨13,0⟩,-4⟩,
   ⟨43499549851648,⟨254,142⟩,-4⟩,
   ⟨64391126417408,⟨1,0⟩,4⟩,
   ⟨68277774450688,⟨1000,254⟩,-4⟩]

def part1b4 : List Term :=
  part1b4a0 ++ part1b4a32 ++ part1b4a64 ++ part1b4a96 ++ part1b4a128 ++ part1b4a160

def pieces1 : Fin 11 → List Term := ![part1b0, part1b1, [], [], part1b4, [], [], [], [], [], []]

def part7b0a0 : List Term :=
  [⟨105900032,⟨1,0⟩,2⟩,
   ⟨128866304,⟨1,0⟩,2⟩,
   ⟨270491648,⟨16,1⟩,2⟩,
   ⟨270491648,⟨33,0⟩,2⟩,
   ⟨1842405376,⟨1,0⟩,2⟩,
   ⟨1932675584,⟨1,0⟩,2⟩,
   ⟨2351810048,⟨1,0⟩,2⟩,
   ⟨2568075776,⟨1,0⟩,2⟩,
   ⟨2673975808,⟨1,0⟩,2⟩,
   ⟨3125007872,⟨1,0⟩,2⟩,
   ⟨4896919552,⟨4,1⟩,2⟩,
   ⟨4896919552,⟨9,0⟩,2⟩,
   ⟨4936472576,⟨16,1⟩,2⟩,
   ⟨4936472576,⟨33,0⟩,2⟩,
   ⟨6515826688,⟨1,0⟩,-2⟩,
   ⟨6559422464,⟨16,1⟩,2⟩,
   ⟨6559422464,⟨33,0⟩,2⟩,
   ⟨7928897536,⟨1,0⟩,-2⟩,
   ⟨7951433728,⟨12,9⟩,2⟩,
   ⟨7951433728,⟨25,4⟩,2⟩,
   ⟨8579178496,⟨1,0⟩,-2⟩,
   ⟨10278682624,⟨84,1⟩,2⟩,
   ⟨10278682624,⟨169,0⟩,2⟩,
   ⟨14336057344,⟨1,0⟩,-2⟩,
   ⟨16642834432,⟨16,1⟩,-2⟩,
   ⟨16642834432,⟨33,0⟩,-2⟩,
   ⟨17157505024,⟨76,2⟩,2⟩,
   ⟨20878409728,⟨76,2⟩,2⟩,
   ⟨27685974016,⟨76,0⟩,2⟩,
   ⟨33690161152,⟨76,0⟩,2⟩,
   ⟨43823988736,⟨76,50⟩,2⟩,
   ⟨43823988736,⟨1308,2⟩,2⟩]

def part7b0a32 : List Term :=
  [⟨44678330368,⟨1,0⟩,2⟩,
   ⟨46520735744,⟨1,0⟩,2⟩,
   ⟨46867382912,⟨1,0⟩,2⟩,
   ⟨48800058496,⟨1,0⟩,2⟩,
   ⟨57031393664,⟨1,0⟩,2⟩,
   ⟨64843913344,⟨1,0⟩,2⟩,
   ⟨70715981824,⟨76,16⟩,2⟩,
   ⟨70715981824,⟨1308,0⟩,2⟩,
   ⟨87465771008,⟨25,14⟩,-2⟩,
   ⟨112995334144,⟨2,1⟩,2⟩,
   ⟨113359683584,⟨1,0⟩,-2⟩,
   ⟨118750299136,⟨4,1⟩,2⟩,
   ⟨118750299136,⟨9,0⟩,2⟩,
   ⟨118913837056,⟨1,0⟩,-2⟩,
   ⟨119709459968,⟨16,1⟩,2⟩,
   ⟨119709459968,⟨33,0⟩,2⟩,
   ⟨137500346368,⟨2,1⟩,2⟩,
   ⟨144702380032,⟨1,0⟩,-2⟩,
   ⟨156570007552,⟨1,0⟩,-2⟩,
   ⟨164524623872,⟨1,0⟩,-2⟩,
   ⟨178017953792,⟨1,0⟩,-2⟩,
   ⟨178713321472,⟨1,0⟩,2⟩,
   ⟨186082942976,⟨1,0⟩,2⟩,
   ⟨187469531648,⟨1,0⟩,2⟩,
   ⟨188732555264,⟨76,0⟩,-2⟩,
   ⟨191043657728,⟨25,2⟩,2⟩,
   ⟨195200233984,⟨1,0⟩,2⟩,
   ⟨228125574656,⟨1,0⟩,2⟩,
   ⟨229662507008,⟨76,0⟩,-2⟩,
   ⟨249258053632,⟨84,1⟩,2⟩,
   ⟨249258053632,⟨169,0⟩,2⟩,
   ⟨261633046528,⟨1,0⟩,-2⟩]

def part7b0a64 : List Term :=
  [⟨286696374272,⟨2,1⟩,-2⟩,
   ⟨288614588416,⟨33,2⟩,2⟩,
   ⟨288614588416,⟨50,1⟩,2⟩,
   ⟨301298106368,⟨4,1⟩,-2⟩,
   ⟨301298106368,⟨9,0⟩,-2⟩,
   ⟨302154481664,⟨12,1⟩,2⟩,
   ⟨302154481664,⟨25,0⟩,2⟩,
   ⟨303731728384,⟨16,1⟩,-2⟩,
   ⟨303731728384,⟨33,0⟩,-2⟩,
   ⟨316958795776,⟨12,1⟩,2⟩,
   ⟨316958795776,⟨25,0⟩,2⟩,
   ⟨322064973824,⟨1000,14⟩,2⟩,
   ⟨326008782848,⟨4,1⟩,-2⟩,
   ⟨326008782848,⟨9,0⟩,-2⟩,
   ⟨347649390592,⟨1,0⟩,-2⟩,
   ⟨348871491584,⟨2,1⟩,-2⟩,
   ⟨377483853824,⟨2,1⟩,-2⟩,
   ⟨421425987584,⟨84,25⟩,-2⟩,
   ⟨421425987584,⟨169,12⟩,-2⟩,
   ⟨433227001856,⟨76,2⟩,2⟩,
   ⟨453438734336,⟨1,0⟩,-2⟩,
   ⟨475655348224,⟨1,0⟩,-2⟩,
   ⟨478837839872,⟨16,1⟩,2⟩,
   ⟨478837839872,⟨33,0⟩,2⟩,
   ⟨481669234688,⟨76,0⟩,2⟩,
   ⟨482063876096,⟨76,16⟩,-2⟩,
   ⟨482063876096,⟨1308,0⟩,-2⟩,
   ⟨487966932992,⟨50,25⟩,2⟩,
   ⟨505269025792,⟨76,0⟩,2⟩,
   ⟨578809520128,⟨1,0⟩,-2⟩,
   ⟨614845441024,⟨76,0⟩,2⟩,
   ⟨626280030208,⟨1,0⟩,-2⟩]

def part7b0a96 : List Term :=
  [⟨632427708416,⟨84,1⟩,-2⟩,
   ⟨632427708416,⟨169,0⟩,-2⟩,
   ⟨699070843904,⟨76,0⟩,2⟩,
   ⟨703457705984,⟨1000,2⟩,-2⟩,
   ⟨732284715008,⟨33,2⟩,-2⟩,
   ⟨732284715008,⟨50,1⟩,-2⟩,
   ⟨793379569664,⟨76,14⟩,2⟩,
   ⟨809581502464,⟨25,16⟩,2⟩,
   ⟨809581502464,⟨33,12⟩,2⟩,
   ⟨882070224896,⟨1,0⟩,2⟩,
   ⟨1046532186112,⟨1,0⟩,-2⟩,
   ⟨1128127841792,⟨1,0⟩,2⟩,
   ⟨1183401418528,⟨1,0⟩,2⟩,
   ⟨1214926913536,⟨16,1⟩,-2⟩,
   ⟨1214926913536,⟨33,0⟩,-2⟩,
   ⟨1280226123776,⟨76,4⟩,2⟩,
   ⟨1280226123776,⟨384,0⟩,2⟩,
   ⟨1288259895296,⟨1000,14⟩,2⟩,
   ⟨1290566668288,⟨76,16⟩,2⟩,
   ⟨1290566668288,⟨1308,0⟩,2⟩,
   ⟨1665311571968,⟨254,76⟩,2⟩,
   ⟨1796783538176,⟨1000,50⟩,-2⟩,
   ⟨2078783012864,⟨1000,4⟩,2⟩,
   ⟨2322671403008,⟨76,2⟩,-2⟩,
   ⟨2687207309312,⟨84,76⟩,2⟩,
   ⟨2687207309312,⟨6544,0⟩,2⟩,
   ⟨2853132187136,⟨2,1⟩,2⟩,
   ⟨2862332010496,⟨1,0⟩,-2⟩,
   ⟨3002574385664,⟨1,0⟩,-2⟩,
   ⟨3097083437056,⟨1,0⟩,-2⟩,
   ⟨3248827656704,⟨1,0⟩,-2⟩,
   ⟨3747947036672,⟨76,0⟩,-2⟩]

def part7b0a128 : List Term :=
  [⟨4512511367168,⟨1,0⟩,4⟩,
   ⟨4635685863424,⟨254,25⟩,2⟩,
   ⟨4733605674112,⟨1,0⟩,4⟩,
   ⟨4765497020416,⟨76,0⟩,-2⟩,
   ⟨5225013161984,⟨14,1⟩,2⟩,
   ⟨6344601378304,⟨1,0⟩,-2⟩,
   ⟨7239083450368,⟨2,1⟩,-2⟩,
   ⟨7832789966848,⟨2,1⟩,-2⟩,
   ⟨10967354359808,⟨254,1⟩,2⟩,
   ⟨11449328041984,⟨1,0⟩,-4⟩,
   ⟨12010297542656,⟨1,0⟩,-4⟩,
   ⟨12162148175872,⟨76,0⟩,2⟩,
   ⟨12388333748224,⟨1,0⟩,-4⟩,
   ⟨12758042901248,⟨76,0⟩,2⟩,
   ⟨12995310626816,⟨1,0⟩,-4⟩,
   ⟨13257116680192,⟨14,1⟩,-2⟩,
   ⟨14344386445312,⟨14,1⟩,-2⟩,
   ⟨15296573186048,⟨2,1⟩,-2⟩,
   ⟨16097781604352,⟨1,0⟩,2⟩,
   ⟨17069443612672,⟨1000,254⟩,-2⟩,
   ⟨18542743453696,⟨254,25⟩,2⟩,
   ⟨19061988081664,⟨76,0⟩,-2⟩,
   ⟨25378405513216,⟨1,0⟩,-4⟩,
   ⟨25549385433088,⟨76,0⟩,2⟩,
   ⟨27826819170304,⟨254,1⟩,-2⟩,
   ⟨30952139063296,⟨1000,0⟩,-2⟩,
   ⟨38811089895424,⟨2,1⟩,2⟩,
   ⟨48648592703488,⟨76,0⟩,2⟩,
   ⟨51032171604992,⟨76,0⟩,2⟩,
   ⟨64391126417408,⟨1,0⟩,4⟩,
   ⟨68277774450688,⟨1000,254⟩,-4⟩,
   ⟨68400033419264,⟨76,0⟩,-2⟩]

def part7b0a160 : List Term :=
  [⟨78993754488832,⟨1000,0⟩,2⟩,
   ⟨79058475679744,⟨1000,16⟩,-2⟩,
   ⟨82864120229888,⟨1000,0⟩,2⟩,
   ⟨102197541732352,⟨76,0⟩,2⟩,
   ⟨110175499681792,⟨1000,84⟩,-2⟩,
   ⟨211652933599232,⟨1000,16⟩,2⟩,
   ⟨273600133677056,⟨76,0⟩,-2⟩]

def part7b0 : List Term :=
  part7b0a0 ++ part7b0a32 ++ part7b0a64 ++ part7b0a96 ++ part7b0a128 ++ part7b0a160

def part7b1a0 : List Term :=
  [⟨187067392,⟨6,0⟩,2⟩,
   ⟨227636224,⟨6,0⟩,2⟩,
   ⟨342944768,⟨16,0⟩,4⟩,
   ⟨477810688,⟨16,6⟩,2⟩,
   ⟨477810688,⟨118,0⟩,2⟩,
   ⟨1275219968,⟨6,0⟩,-2⟩,
   ⟨1551773696,⟨6,0⟩,-2⟩,
   ⟨1937137664,⟨21,2⟩,-2⟩,
   ⟨2337820672,⟨16,0⟩,-4⟩,
   ⟨2357239808,⟨21,2⟩,-2⟩,
   ⟨3254521856,⟨6,0⟩,2⟩,
   ⟨3257188352,⟨16,6⟩,-2⟩,
   ⟨3257188352,⟨118,0⟩,-2⟩,
   ⟨3413979904,⟨6,0⟩,2⟩,
   ⟨4154361088,⟨6,0⟩,2⟩,
   ⟨4536384256,⟨6,0⟩,2⟩,
   ⟨4723451648,⟨6,0⟩,2⟩,
   ⟨4947869696,⟨50,21⟩,-2⟩,
   ⟨4947869696,⟨373,2⟩,-2⟩,
   ⟨5520178432,⟨6,0⟩,2⟩,
   ⟨6208594432,⟨4,0⟩,4⟩,
   ⟨6258742016,⟨16,0⟩,4⟩,
   ⟨8316410624,⟨16,0⟩,4⟩,
   ⟨8650176512,⟨6,4⟩,2⟩,
   ⟨8650176512,⟨34,0⟩,2⟩,
   ⟨8720045056,⟨16,6⟩,2⟩,
   ⟨8720045056,⟨118,0⟩,2⟩,
   ⟨10081282048,⟨12,4⟩,4⟩,
   ⟨11586909184,⟨16,6⟩,2⟩,
   ⟨11586909184,⟨118,0⟩,2⟩,
   ⟨13031901184,⟨84,0⟩,4⟩,
   ⟨14045831168,⟨34,12⟩,2⟩]

def part7b1a32 : List Term :=
  [⟨14045831168,⟨90,4⟩,2⟩,
   ⟨15154712576,⟨6,0⟩,-2⟩,
   ⟨18156806144,⟨84,6⟩,2⟩,
   ⟨18156806144,⟨594,0⟩,2⟩,
   ⟨21100736512,⟨16,0⟩,-4⟩,
   ⟨25323966464,⟨6,0⟩,-2⟩,
   ⟨30924084224,⟨6,0⟩,-2⟩,
   ⟨32199304192,⟨6,0⟩,-2⟩,
   ⟨36362174464,⟨285,14⟩,-2⟩,
   ⟨37630512128,⟨6,0⟩,-2⟩,
   ⟨48912726016,⟨21,2⟩,-2⟩,
   ⟨56692151296,⟨16,0⟩,-4⟩,
   ⟨78922155008,⟨6,0⟩,2⟩,
   ⟨78986817536,⟨16,6⟩,-2⟩,
   ⟨78986817536,⟨118,0⟩,-2⟩,
   ⟨79422644224,⟨285,2⟩,2⟩,
   ⟨82176676864,⟨6,0⟩,2⟩,
   ⟨82789012672,⟨6,0⟩,2⟩,
   ⟨86202992576,⟨6,0⟩,2⟩,
   ⟨89575112704,⟨21,14⟩,-2⟩,
   ⟨100743256384,⟨6,0⟩,2⟩,
   ⟨103308181504,⟨6,0⟩,2⟩,
   ⟨114543702464,⟨6,0⟩,2⟩,
   ⟨123696336896,⟨6,0⟩,-2⟩,
   ⟨128797216768,⟨6,0⟩,-2⟩,
   ⟨143841640448,⟨16,0⟩,4⟩,
   ⟨145448697856,⟨285,14⟩,-2⟩,
   ⟨150105731072,⟨12,0⟩,-4⟩,
   ⟨150522048512,⟨6,0⟩,-2⟩,
   ⟨150558414976,⟨4,0⟩,4⟩,
   ⟨151774493888,⟨16,0⟩,4⟩,
   ⟨172630982656,⟨6,0⟩,2⟩]

def part7b1a64 : List Term :=
  [⟨188019048448,⟨254,21⟩,-2⟩,
   ⟨202862657536,⟨285,50⟩,2⟩,
   ⟨209136074752,⟨12,6⟩,-2⟩,
   ⟨209136074752,⟨90,0⟩,-2⟩,
   ⟨209766780416,⟨6,4⟩,2⟩,
   ⟨209766780416,⟨34,0⟩,2⟩,
   ⟨211461092608,⟨16,6⟩,2⟩,
   ⟨211461092608,⟨118,0⟩,2⟩,
   ⟨226768605184,⟨16,0⟩,-4⟩,
   ⟨262237093888,⟨21,2⟩,2⟩,
   ⟨276573504512,⟨6,0⟩,-2⟩,
   ⟨314460285952,⟨6,0⟩,-2⟩,
   ⟨315688620032,⟨6,0⟩,2⟩,
   ⟨315947270144,⟨16,6⟩,-2⟩,
   ⟨315947270144,⟨118,0⟩,-2⟩,
   ⟨316023603712,⟨84,0⟩,4⟩,
   ⟨328706707456,⟨6,0⟩,2⟩,
   ⟨331156050688,⟨6,0⟩,2⟩,
   ⟨344811970304,⟨6,0⟩,2⟩,
   ⟨382002956288,⟨4,0⟩,-4⟩,
   ⟨383088717824,⟨12,0⟩,4⟩,
   ⟨383402590208,⟨16,12⟩,-4⟩,
   ⟨385088441344,⟨16,0⟩,-4⟩,
   ⟨401858473216,⟨12,0⟩,4⟩,
   ⟨402973025536,⟨6,0⟩,2⟩,
   ⟨413232726016,⟨6,0⟩,2⟩,
   ⟨413332563968,⟨4,0⟩,-4⟩,
   ⟨440302548992,⟨84,6⟩,2⟩,
   ⟨440302548992,⟨594,0⟩,2⟩,
   ⟨462162387968,⟨6,0⟩,-2⟩,
   ⟨533741584384,⟨12,6⟩,2⟩,
   ⟨533741584384,⟨90,0⟩,2⟩]

def part7b1a96 : List Term :=
  [⟨534178889728,⟨90,16⟩,-2⟩,
   ⟨534178889728,⟨118,12⟩,-2⟩,
   ⟨534307948544,⟨84,12⟩,-4⟩,
   ⟨559892704256,⟨12,6⟩,2⟩,
   ⟨559892704256,⟨90,0⟩,2⟩,
   ⟨575366561792,⟨16,0⟩,4⟩,
   ⟨575879077888,⟨6,4⟩,-2⟩,
   ⟨575879077888,⟨34,0⟩,-2⟩,
   ⟨607097975552,⟨16,0⟩,4⟩,
   ⟨614106186752,⟨6,0⟩,-2⟩,
   ⟨690523930624,⟨6,0⟩,2⟩,
   ⟨744429051904,⟨90,84⟩,-2⟩,
   ⟨744429051904,⟨594,12⟩,-2⟩,
   ⟨780833126656,⟨6,0⟩,-2⟩,
   ⟨801827987456,⟨84,0⟩,-4⟩,
   ⟨845844370432,⟨16,6⟩,2⟩,
   ⟨845844370432,⟨118,0⟩,2⟩,
   ⟨1026433690624,⟨16,12⟩,4⟩,
   ⟨1106294018048,⟨6,0⟩,-2⟩,
   ⟨1430087389184,⟨90,16⟩,2⟩,
   ⟨1430087389184,⟨118,12⟩,2⟩,
   ⟨1540353765376,⟨16,0⟩,-4⟩,
   ⟨1848649551872,⟨6,0⟩,-2⟩,
   ⟨1927195246592,⟨285,254⟩,2⟩,
   ⟨1992784413952,⟨6,0⟩,2⟩,
   ⟨2090422569968,⟨6,0⟩,2⟩,
   ⟨2143644766208,⟨6,0⟩,2⟩,
   ⟨3123332506624,⟨6,0⟩,-4⟩,
   ⟨4186301329408,⟨6,0⟩,2⟩,
   ⟨5470851239936,⟨6,0⟩,-2⟩,
   ⟨5738900218624,⟨6,0⟩,-2⟩,
   ⟨7708780986368,⟨285,254⟩,4⟩]

def part7b1a128 : List Term :=
  [⟨7971137655808,⟨6,0⟩,4⟩,
   ⟨8361690279872,⟨6,0⟩,4⟩,
   ⟨8574579064832,⟨6,0⟩,4⟩,
   ⟨11207437908224,⟨6,0⟩,-2⟩,
   ⟨16745205317632,⟨6,0⟩,4⟩,
   ⟨21883404959744,⟨6,0⟩,-4⟩,
   ⟨22955600874496,⟨6,0⟩,-4⟩,
   ⟨44829751632896,⟨6,0⟩,-4⟩]

def part7b1 : List Term :=
  part7b1a0 ++ part7b1a32 ++ part7b1a64 ++ part7b1a96 ++ part7b1a128

def part7b2a0 : List Term :=
  [⟨176103424,⟨21,0⟩,2⟩,
   ⟨214294528,⟨21,0⟩,2⟩,
   ⟨449806336,⟨21,16⟩,2⟩,
   ⟨449806336,⟨373,0⟩,2⟩,
   ⟨3063775232,⟨21,0⟩,2⟩,
   ⟨3213887488,⟨21,0⟩,2⟩,
   ⟨3910875136,⟨21,0⟩,2⟩,
   ⟨4446611456,⟨21,0⟩,2⟩,
   ⟨6247555072,⟨14,12⟩,-2⟩,
   ⟨8071095296,⟨2,0⟩,2⟩,
   ⟨8143192064,⟨21,4⟩,2⟩,
   ⟨8143192064,⟨109,0⟩,2⟩,
   ⟨8208965632,⟨21,16⟩,2⟩,
   ⟨8208965632,⟨373,0⟩,2⟩,
   ⟨8704458752,⟨90,14⟩,-2⟩,
   ⟨9821453312,⟨2,0⟩,2⟩,
   ⟨11245121536,⟨6,2⟩,2⟩,
   ⟨13222608896,⟨285,4⟩,2⟩,
   ⟨13645975552,⟨12,2⟩,2⟩,
   ⟨13683822592,⟨6,2⟩,2⟩,
   ⟨17092640768,⟨84,21⟩,2⟩,
   ⟨17092640768,⟨1869,0⟩,2⟩,
   ⟨18145537024,⟨6,0⟩,2⟩,
   ⟨19012370432,⟨90,2⟩,2⟩,
   ⟨20478312448,⟨2,0⟩,-2⟩,
   ⟨20615327744,⟨16,2⟩,2⟩,
   ⟨20615327744,⟨50,0⟩,2⟩,
   ⟨22080713728,⟨6,0⟩,2⟩,
   ⟨23839735808,⟨21,0⟩,-2⟩,
   ⟨24919392256,⟨2,0⟩,-2⟩,
   ⟨26963132416,⟨2,0⟩,-2⟩,
   ⟨28722479104,⟨50,6⟩,2⟩]

def part7b2a32 : List Term :=
  [⟨28722479104,⟨118,2⟩,2⟩,
   ⟨33265642496,⟨16,0⟩,4⟩,
   ⟨34854780928,⟨50,12⟩,2⟩,
   ⟨37566611456,⟨6,2⟩,-2⟩,
   ⟨46347636736,⟨16,6⟩,2⟩,
   ⟨46347636736,⟨118,0⟩,2⟩,
   ⟨48561717248,⟨90,50⟩,2⟩,
   ⟨52306051072,⟨16,2⟩,-2⟩,
   ⟨52306051072,⟨50,0⟩,-2⟩,
   ⟨60618850304,⟨6,0⟩,-2⟩,
   ⟨77360324608,⟨21,0⟩,2⟩,
   ⟨81150659072,⟨21,0⟩,2⟩,
   ⟨84402946048,⟨16,0⟩,-4⟩,
   ⟨123696336896,⟨6,0⟩,-2⟩,
   ⟨145448697856,⟨285,14⟩,-2⟩,
   ⟨150522048512,⟨6,0⟩,-2⟩,
   ⟨203795156224,⟨2,0⟩,2⟩,
   ⟨226768605184,⟨16,0⟩,-4⟩,
   ⟨283939318784,⟨6,2⟩,2⟩,
   ⟨309441298432,⟨21,0⟩,2⟩,
   ⟨315688620032,⟨6,0⟩,2⟩,
   ⟨315947270144,⟨16,6⟩,-2⟩,
   ⟨315947270144,⟨118,0⟩,-2⟩,
   ⟨317690576896,⟨285,2⟩,2⟩,
   ⟨324602636288,⟨21,0⟩,2⟩,
   ⟨331120418816,⟨254,12⟩,2⟩,
   ⟨331156050688,⟨6,0⟩,2⟩,
   ⟨373215225856,⟨14,0⟩,2⟩,
   ⟨402973025536,⟨6,0⟩,2⟩,
   ⟨413232726016,⟨6,0⟩,2⟩,
   ⟨435075178496,⟨21,0⟩,-2⟩,
   ⟨458174809856,⟨6,0⟩,2⟩]

def part7b2a64 : List Term :=
  [⟨461336313856,⟨254,90⟩,2⟩,
   ⟨502459138048,⟨285,0⟩,2⟩,
   ⟨517077389312,⟨2,0⟩,-2⟩,
   ⟨519985258496,⟨14,6⟩,2⟩,
   ⟨527077548032,⟨285,0⟩,2⟩,
   ⟨559484997632,⟨2,0⟩,-2⟩,
   ⟨575366561792,⟨16,0⟩,4⟩,
   ⟨602233659904,⟨4,0⟩,4⟩,
   ⟨607097975552,⟨16,0⟩,4⟩,
   ⟨700798271488,⟨285,84⟩,-2⟩,
   ⟨779507187712,⟨6,2⟩,-2⟩,
   ⟨783382454272,⟨254,0⟩,2⟩,
   ⟨811450630144,⟨285,50⟩,2⟩,
   ⟨839067121664,⟨6,4⟩,2⟩,
   ⟨839067121664,⟨34,0⟩,2⟩,
   ⟨845844370432,⟨16,6⟩,2⟩,
   ⟨845844370432,⟨118,0⟩,2⟩,
   ⟨946936905728,⟨14,0⟩,-2⟩,
   ⟨1024599031808,⟨14,0⟩,-2⟩,
   ⟨1091454205952,⟨254,6⟩,2⟩,
   ⟨1092612370432,⟨2,0⟩,-2⟩,
   ⟨1106294018048,⟨6,0⟩,-2⟩,
   ⟨1257841143808,⟨6,0⟩,-2⟩,
   ⟨1264094414848,⟨84,0⟩,4⟩,
   ⟨1324481675264,⟨254,12⟩,2⟩,
   ⟨1346270363648,⟨285,16⟩,2⟩,
   ⟨1427531235328,⟨14,6⟩,-2⟩,
   ⟨1522291392512,⟨6,2⟩,-2⟩,
   ⟨1528011825152,⟨4,0⟩,-4⟩,
   ⟨1540353765376,⟨16,0⟩,-4⟩,
   ⟨1653330255872,⟨4,0⟩,-4⟩,
   ⟨1740300713984,⟨21,0⟩,-2⟩]

def part7b2a96 : List Term :=
  [⟨1761210195968,⟨84,6⟩,2⟩,
   ⟨1761210195968,⟨594,0⟩,2⟩,
   ⟨1845345255424,⟨254,90⟩,2⟩,
   ⟨1987629940736,⟨254,0⟩,-2⟩,
   ⟨2303516311552,⟨6,4⟩,-2⟩,
   ⟨2303516311552,⟨34,0⟩,-2⟩,
   ⟨2456424747008,⟨6,0⟩,-2⟩,
   ⟨2772220706816,⟨2,0⟩,2⟩,
   ⟨3123332506624,⟨6,0⟩,-2⟩,
   ⟨3207311949824,⟨84,0⟩,-4⟩,
   ⟨7708780986368,⟨285,254⟩,2⟩,
   ⟨7971137655808,⟨6,0⟩,2⟩,
   ⟨8361690279872,⟨6,0⟩,2⟩,
   ⟨8574579064832,⟨6,0⟩,2⟩,
   ⟨12493330026496,⟨6,0⟩,-2⟩,
   ⟨16745205317632,⟨6,0⟩,2⟩,
   ⟨21883404959744,⟨6,0⟩,-2⟩,
   ⟨22955600874496,⟨6,0⟩,-2⟩,
   ⟨30835123945472,⟨285,254⟩,2⟩,
   ⟨31884550623232,⟨6,0⟩,2⟩,
   ⟨33446761119488,⟨6,0⟩,2⟩,
   ⟨34298316259328,⟨6,0⟩,2⟩,
   ⟨44829751632896,⟨6,0⟩,-2⟩,
   ⟨66980821270528,⟨6,0⟩,2⟩,
   ⟨87533619838976,⟨6,0⟩,-2⟩,
   ⟨91822403497984,⟨6,0⟩,-2⟩,
   ⟨179319006531584,⟨6,0⟩,-2⟩]

def part7b2 : List Term :=
  part7b2a0 ++ part7b2a32 ++ part7b2a64 ++ part7b2a96

def part7b5a0 : List Term :=
  [⟨10539008,⟨6,0⟩,2⟩,
   ⟨12824576,⟨6,0⟩,2⟩,
   ⟨19320832,⟨16,0⟩,4⟩,
   ⟨26918912,⟨16,6⟩,2⟩,
   ⟨26918912,⟨118,0⟩,2⟩,
   ⟨183353344,⟨6,0⟩,2⟩,
   ⟨192336896,⟨6,0⟩,2⟩,
   ⟨234048512,⟨6,0⟩,2⟩,
   ⟨255570944,⟨6,0⟩,2⟩,
   ⟨266109952,⟨6,0⟩,2⟩,
   ⟨310995968,⟨6,0⟩,2⟩,
   ⟨349779968,⟨4,0⟩,4⟩,
   ⟨352605184,⟨16,0⟩,4⟩,
   ⟨468530176,⟨16,0⟩,4⟩,
   ⟨487333888,⟨6,4⟩,2⟩,
   ⟨487333888,⟨34,0⟩,2⟩,
   ⟨491270144,⟨16,6⟩,2⟩,
   ⟨491270144,⟨118,0⟩,2⟩,
   ⟨567959552,⟨12,4⟩,4⟩,
   ⟨652783616,⟨16,6⟩,2⟩,
   ⟨652783616,⟨118,0⟩,2⟩,
   ⟨734191616,⟨84,0⟩,4⟩,
   ⟨791314432,⟨34,12⟩,2⟩,
   ⟨791314432,⟨90,4⟩,2⟩,
   ⟨853786624,⟨6,0⟩,-2⟩,
   ⟨1022918656,⟨84,6⟩,2⟩,
   ⟨1022918656,⟨594,0⟩,2⟩,
   ⟨1188773888,⟨16,0⟩,-4⟩,
   ⟨1426702336,⟨6,0⟩,-2⟩,
   ⟨4446318592,⟨6,0⟩,2⟩,
   ⟨4629671936,⟨6,0⟩,2⟩,
   ⟨4664169728,⟨6,0⟩,2⟩]

def part7b5a32 : List Term :=
  [⟨4856506624,⟨6,0⟩,2⟩,
   ⟨5675676416,⟨6,0⟩,2⟩,
   ⟨6247555072,⟨14,12⟩,-2⟩,
   ⟨6453166336,⟨6,0⟩,2⟩,
   ⟨8071095296,⟨2,0⟩,2⟩,
   ⟨8482164224,⟨4,0⟩,4⟩,
   ⟨8550675712,⟨16,0⟩,4⟩,
   ⟨8704458752,⟨104,12⟩,-2⟩,
   ⟨9821453312,⟨2,0⟩,2⟩,
   ⟨11245121536,⟨20,0⟩,2⟩,
   ⟨11817846784,⟨6,4⟩,2⟩,
   ⟨11817846784,⟨34,0⟩,2⟩,
   ⟨11913300992,⟨16,6⟩,2⟩,
   ⟨11913300992,⟨118,0⟩,2⟩,
   ⟨13645975552,⟨12,2⟩,2⟩,
   ⟨13683822592,⟨20,0⟩,2⟩,
   ⟨15581605888,⟨6,0⟩,-2⟩,
   ⟨17716072448,⟨6,0⟩,-2⟩,
   ⟨17785274368,⟨6,0⟩,2⟩,
   ⟨17804146688,⟨84,0⟩,4⟩,
   ⟨18518687744,⟨6,0⟩,2⟩,
   ⟨18656678912,⟨6,0⟩,2⟩,
   ⟨19012370432,⟨20,12⟩,2⟩,
   ⟨19426026496,⟨6,0⟩,2⟩,
   ⟨20478312448,⟨2,0⟩,-2⟩,
   ⟨20615327744,⟨16,2⟩,2⟩,
   ⟨20615327744,⟨50,0⟩,2⟩,
   ⟨21521293312,⟨4,0⟩,-4⟩,
   ⟨21582462976,⟨12,0⟩,4⟩,
   ⟨21695123456,⟨16,0⟩,-4⟩,
   ⟨22639913984,⟨12,0⟩,4⟩,
   ⟨22702705664,⟨6,0⟩,2⟩]

def part7b5a64 : List Term :=
  [⟨23286341632,⟨4,0⟩,-4⟩,
   ⟨24805777408,⟨84,6⟩,2⟩,
   ⟨24805777408,⟨594,0⟩,2⟩,
   ⟨24919392256,⟨2,0⟩,-2⟩,
   ⟨26037317632,⟨6,0⟩,-2⟩,
   ⟨26963132416,⟨2,0⟩,-2⟩,
   ⟨28722479104,⟨20,16⟩,2⟩,
   ⟨28722479104,⟨356,0⟩,2⟩,
   ⟨30069948416,⟨12,6⟩,2⟩,
   ⟨30069948416,⟨90,0⟩,2⟩,
   ⟨30101856256,⟨84,12⟩,-4⟩,
   ⟨31543250944,⟨12,6⟩,2⟩,
   ⟨31543250944,⟨90,0⟩,2⟩,
   ⟨32443891712,⟨6,4⟩,-2⟩,
   ⟨32443891712,⟨34,0⟩,-2⟩,
   ⟨34202702848,⟨16,0⟩,4⟩,
   ⟨34597531648,⟨6,0⟩,-2⟩,
   ⟨34854780928,⟨50,12⟩,2⟩,
   ⟨37566611456,⟨20,0⟩,-2⟩,
   ⟨41939664896,⟨90,84⟩,-2⟩,
   ⟨41939664896,⟨594,12⟩,-2⟩,
   ⟨45173407744,⟨84,0⟩,-4⟩,
   ⟨47653203968,⟨16,6⟩,2⟩,
   ⟨47653203968,⟨118,0⟩,2⟩,
   ⟨48561717248,⟨356,12⟩,2⟩,
   ⟨52306051072,⟨16,2⟩,-2⟩,
   ⟨52306051072,⟨50,0⟩,-2⟩,
   ⟨57827250176,⟨16,12⟩,4⟩,
   ⟨62326423552,⟨6,0⟩,-2⟩,
   ⟨80568303616,⟨90,16⟩,2⟩,
   ⟨80568303616,⟨118,12⟩,2⟩,
   ⟨86780493824,⟨16,0⟩,-4⟩]

def part7b5a96 : List Term :=
  [⟨104149270528,⟨6,0⟩,-2⟩,
   ⟨112269544448,⟨6,0⟩,2⟩,
   ⟨117770285632,⟨6,0⟩,2⟩,
   ⟨203795156224,⟨2,0⟩,2⟩,
   ⟨283939318784,⟨20,0⟩,2⟩,
   ⟨308216971264,⟨6,0⟩,-2⟩,
   ⟨323318322176,⟨6,0⟩,-2⟩,
   ⟨331120418816,⟨254,12⟩,2⟩,
   ⟨373215225856,⟨14,0⟩,2⟩,
   ⟨449078177792,⟨6,0⟩,4⟩,
   ⟨461336313856,⟨1784,12⟩,2⟩,
   ⟨471081142528,⟨6,0⟩,4⟩,
   ⟨517077389312,⟨2,0⟩,-2⟩,
   ⟨519985258496,⟨104,0⟩,2⟩,
   ⟨559484997632,⟨2,0⟩,-2⟩,
   ⟨631404952576,⟨6,0⟩,-2⟩,
   ⟨779507187712,⟨20,0⟩,-2⟩,
   ⟨783382454272,⟨254,0⟩,2⟩,
   ⟨946936905728,⟨14,0⟩,-2⟩,
   ⟨1024599031808,⟨14,0⟩,-2⟩,
   ⟨1091454205952,⟨1784,0⟩,2⟩,
   ⟨1092612370432,⟨2,0⟩,-2⟩,
   ⟨1232867885056,⟨6,0⟩,-4⟩,
   ⟨1293273288704,⟨6,0⟩,-4⟩,
   ⟨1324481675264,⟨254,12⟩,2⟩,
   ⟨1427531235328,⟨104,0⟩,-2⟩,
   ⟨1522291392512,⟨20,0⟩,-2⟩,
   ⟨1845345255424,⟨1784,12⟩,2⟩,
   ⟨1987629940736,⟨254,0⟩,-2⟩,
   ⟨2525619810304,⟨6,0⟩,-4⟩,
   ⟨2772220706816,⟨2,0⟩,2⟩]

def part7b5 : List Term :=
  part7b5a0 ++ part7b5a32 ++ part7b5a64 ++ part7b5a96

def pieces7 : Fin 11 → List Term := ![part7b0, part7b1, part7b2, [], [], part7b5, [], [], [], [], []]

def part9b0a0 : List Term :=
  [⟨147546112,⟨13,0⟩,2⟩,
   ⟨179544064,⟨13,0⟩,2⟩,
   ⟨376864768,⟨16,13⟩,2⟩,
   ⟨376864768,⟨237,0⟩,2⟩,
   ⟨2465447936,⟨10,0⟩,2⟩,
   ⟨2566946816,⟨13,0⟩,2⟩,
   ⟨2692716544,⟨13,0⟩,2⟩,
   ⟨3000123392,⟨10,0⟩,2⟩,
   ⟨3276679168,⟨13,0⟩,2⟩,
   ⟨3577993216,⟨13,0⟩,2⟩,
   ⟨3725539328,⟨13,0⟩,2⟩,
   ⟨4353943552,⟨13,0⟩,2⟩,
   ⟨6297288704,⟨16,10⟩,2⟩,
   ⟨6297288704,⟨186,0⟩,2⟩,
   ⟨6822674432,⟨13,4⟩,2⟩,
   ⟨6822674432,⟨69,0⟩,2⟩,
   ⟨6877782016,⟨16,13⟩,2⟩,
   ⟨6877782016,⟨237,0⟩,2⟩,
   ⟨9138970624,⟨16,13⟩,2⟩,
   ⟨9138970624,⟨237,0⟩,2⟩,
   ⟨10930991104,⟨10,2⟩,2⟩,
   ⟨11078402048,⟨69,12⟩,2⟩,
   ⟨11078402048,⟨181,4⟩,2⟩,
   ⟨11953012736,⟨13,0⟩,-2⟩,
   ⟨13301567488,⟨10,2⟩,2⟩,
   ⟨14320861184,⟨84,13⟩,2⟩,
   ⟨14320861184,⟨1189,0⟩,2⟩,
   ⟨17638644736,⟨10,0⟩,2⟩,
   ⟨19973832704,⟨13,0⟩,-2⟩,
   ⟨21463892992,⟨10,0⟩,2⟩,
   ⟨27920121856,⟨50,10⟩,2⟩,
   ⟨27920121856,⟨186,2⟩,2⟩]

def part9b0a32 : List Term :=
  [⟨42892853248,⟨10,0⟩,2⟩,
   ⟨44994424832,⟨10,0⟩,2⟩,
   ⟨45052923904,⟨16,10⟩,2⟩,
   ⟨45052923904,⟨186,0⟩,2⟩,
   ⟨54752251904,⟨10,0⟩,2⟩,
   ⟨62248460288,⟨13,0⟩,2⟩,
   ⟨62252560384,⟨10,0⟩,2⟩,
   ⟨64815407104,⟨13,0⟩,2⟩,
   ⟨65298376192,⟨13,0⟩,2⟩,
   ⟨67991092736,⟨13,0⟩,2⟩,
   ⟨79459469824,⟨13,0⟩,2⟩,
   ⟨90344328704,⟨13,0⟩,2⟩,
   ⟨114004688896,⟨10,4⟩,2⟩,
   ⟨114004688896,⟨54,0⟩,2⟩,
   ⟨114925518848,⟨16,10⟩,2⟩,
   ⟨114925518848,⟨186,0⟩,2⟩,
   ⟨120240902144,⟨10,0⟩,-2⟩,
   ⟨121862422528,⟨181,14⟩,-2⟩,
   ⟨146317242368,⟨10,0⟩,-2⟩,
   ⟨157431701504,⟨13,2⟩,2⟩,
   ⟨165449854976,⟨13,4⟩,2⟩,
   ⟨165449854976,⟨69,0⟩,2⟩,
   ⟨166786213888,⟨16,13⟩,2⟩,
   ⟨166786213888,⟨237,0⟩,2⟩,
   ⟨185116524544,⟨142,4⟩,2⟩,
   ⟨191573516288,⟨13,2⟩,2⟩,
   ⟨205186555904,⟨142,14⟩,2⟩,
   ⟨218142482432,⟨13,0⟩,-2⟩,
   ⟨239296970752,⟨84,10⟩,2⟩,
   ⟨239296970752,⟨934,0⟩,2⟩,
   ⟨248025014272,⟨13,0⟩,-2⟩,
   ⟨248993841152,⟨13,0⟩,2⟩]

def part9b0a64 : List Term :=
  [⟨259261628416,⟨13,0⟩,2⟩,
   ⟨261193504768,⟨13,0⟩,2⟩,
   ⟨266173186048,⟨181,2⟩,2⟩,
   ⟨271964370944,⟨13,0⟩,2⟩,
   ⟨276007525376,⟨10,2⟩,2⟩,
   ⟨306869915648,⟨10,0⟩,2⟩,
   ⟨307121340416,⟨16,10⟩,-2⟩,
   ⟨307121340416,⟨186,0⟩,-2⟩,
   ⟨317837879296,⟨13,0⟩,2⟩,
   ⟨321905266432,⟨10,0⟩,2⟩,
   ⟨333756301312,⟨10,0⟩,-2⟩,
   ⟨347280883712,⟨84,13⟩,2⟩,
   ⟨347280883712,⟨1189,0⟩,2⟩,
   ⟨364522446848,⟨13,0⟩,-2⟩,
   ⟨391716047104,⟨10,0⟩,2⟩,
   ⟨402114707456,⟨50,13⟩,2⟩,
   ⟨402114707456,⟨237,2⟩,2⟩,
   ⟨420979277824,⟨13,12⟩,2⟩,
   ⟨420979277824,⟨181,0⟩,2⟩,
   ⟨441605513216,⟨13,12⟩,2⟩,
   ⟨441605513216,⟨181,0⟩,2⟩,
   ⟨445375779584,⟨10,0⟩,2⟩,
   ⟨448170635264,⟨142,2⟩,-2⟩,
   ⟨454214483968,⟨13,4⟩,-2⟩,
   ⟨454214483968,⟨69,0⟩,-2⟩,
   ⟨484365443072,⟨13,0⟩,-2⟩,
   ⟨505459564544,⟨14,10⟩,2⟩,
   ⟨525932560384,⟨13,2⟩,-2⟩,
   ⟨587155308544,⟨181,84⟩,-2⟩,
   ⟨587155308544,⟨1189,12⟩,-2⟩,
   ⟨667144855552,⟨16,13⟩,2⟩,
   ⟨667144855552,⟨237,0⟩,2⟩]

def part9b0a96 : List Term :=
  [⟨679864041472,⟨181,50⟩,2⟩,
   ⟨815627933696,⟨10,4⟩,2⟩,
   ⟨815627933696,⟨54,0⟩,2⟩,
   ⟨820746223616,⟨142,14⟩,2⟩,
   ⟨822215861248,⟨16,10⟩,2⟩,
   ⟨822215861248,⟨186,0⟩,2⟩,
   ⟨872569929728,⟨13,0⟩,-2⟩,
   ⟨1060964630528,⟨254,10⟩,2⟩,
   ⟨1083044544512,⟨10,0⟩,2⟩,
   ⟨1127956250624,⟨181,16⟩,2⟩,
   ⟨1127956250624,⟨237,12⟩,2⟩,
   ⟨1136109227008,⟨10,0⟩,2⟩,
   ⟨1144724996096,⟨142,50⟩,-2⟩,
   ⟨1324385951744,⟨142,4⟩,2⟩,
   ⟨1458089787392,⟨13,0⟩,-2⟩,
   ⟨1479766458368,⟨10,2⟩,-2⟩,
   ⟨1571773622272,⟨13,0⟩,2⟩,
   ⟨1648783998848,⟨13,0⟩,2⟩,
   ⟨1712011108352,⟨84,10⟩,2⟩,
   ⟨1712011108352,⟨934,0⟩,2⟩,
   ⟨2387804966912,⟨10,0⟩,-2⟩,
   ⟨3036082779136,⟨10,0⟩,-2⟩,
   ⟨3975150462976,⟨13,2⟩,2⟩,
   ⟨4315037597696,⟨13,0⟩,-2⟩,
   ⟨4332178178048,⟨10,0⟩,2⟩,
   ⟨4526456510464,⟨13,0⟩,-2⟩,
   ⟨4544436908032,⟨10,0⟩,2⟩,
   ⟨6091052498944,⟨10,0⟩,-2⟩,
   ⟨6287094489088,⟨13,0⟩,4⟩,
   ⟨6458708393984,⟨254,181⟩,2⟩,
   ⟨6595135995392,⟨13,0⟩,4⟩,
   ⟨7034427932672,⟨142,0⟩,2⟩]

def part9b0a128 : List Term :=
  [⟨7279793618944,⟨14,13⟩,2⟩,
   ⟨7379085672448,⟨142,0⟩,2⟩,
   ⟨7748465370112,⟨10,0⟩,2⟩,
   ⟨8128107977408,⟨10,0⟩,2⟩,
   ⟨8839669336064,⟨13,0⟩,-2⟩,
   ⟨9811175800832,⟨142,84⟩,-2⟩,
   ⟨10874887462912,⟨254,142⟩,-2⟩,
   ⟨10913100627968,⟨13,2⟩,-2⟩,
   ⟨12144331116544,⟨10,0⟩,-2⟩,
   ⟨15280358883328,⟨254,13⟩,2⟩,
   ⟨16277431042048,⟨10,0⟩,2⟩,
   ⟨17260150390784,⟨13,0⟩,-4⟩,
   ⟨18105826041856,⟨13,0⟩,-4⟩,
   ⟨18847785091072,⟨142,16⟩,2⟩,
   ⟨19719507951616,⟨142,0⟩,-2⟩,
   ⟨19985437294592,⟨14,13⟩,-2⟩,
   ⟨21312079495168,⟨13,2⟩,-2⟩,
   ⟨24364209995776,⟨10,0⟩,-2⟩,
   ⟨25834833575936,⟨254,181⟩,2⟩,
   ⟨30993861480448,⟨10,0⟩,2⟩,
   ⟨32512431909632,⟨10,0⟩,2⟩,
   ⟨35358677344256,⟨13,0⟩,-4⟩,
   ⟨43499549851648,⟨254,142⟩,-4⟩,
   ⟨43577440646144,⟨10,0⟩,-2⟩,
   ⟨50326666166272,⟨142,0⟩,2⟩,
   ⟨50367899828224,⟨142,16⟩,-2⟩,
   ⟨52792463694848,⟨142,0⟩,2⟩,
   ⟨65109724168192,⟨10,0⟩,2⟩,
   ⟨70192455442432,⟨142,84⟩,-2⟩,
   ⟨134843401244672,⟨142,16⟩,2⟩,
   ⟨174309762584576,⟨10,0⟩,-2⟩]

def part9b0 : List Term :=
  part9b0a0 ++ part9b0a32 ++ part9b0a64 ++ part9b0a96 ++ part9b0a128

def part9b1a0 : List Term :=
  [⟨42549248,⟨16,0⟩,4⟩,
   ⟨187067392,⟨6,0⟩,2⟩,
   ⟨227636224,⟨6,0⟩,2⟩,
   ⟨304411648,⟨16,0⟩,4⟩,
   ⟨477810688,⟨16,6⟩,2⟩,
   ⟨477810688,⟨118,0⟩,2⟩,
   ⟨770301952,⟨4,0⟩,4⟩,
   ⟨776523776,⟨16,0⟩,4⟩,
   ⟨1031819264,⟨16,0⟩,4⟩,
   ⟨1250787328,⟨12,4⟩,4⟩,
   ⟨1275219968,⟨6,0⟩,-2⟩,
   ⟨1551773696,⟨6,0⟩,-2⟩,
   ⟨1616871424,⟨84,0⟩,4⟩,
   ⟨1937137664,⟨21,2⟩,-2⟩,
   ⟨2075144192,⟨16,0⟩,-4⟩,
   ⟨2357239808,⟨21,2⟩,-2⟩,
   ⟨3254521856,⟨6,0⟩,2⟩,
   ⟨3257188352,⟨16,6⟩,-2⟩,
   ⟨3257188352,⟨118,0⟩,-2⟩,
   ⟨3413979904,⟨6,0⟩,2⟩,
   ⟨4154361088,⟨6,0⟩,2⟩,
   ⟨4536384256,⟨6,0⟩,2⟩,
   ⟨4723451648,⟨6,0⟩,2⟩,
   ⟨4947869696,⟨50,21⟩,-2⟩,
   ⟨4947869696,⟨373,2⟩,-2⟩,
   ⟨5510999552,⟨4,0⟩,4⟩,
   ⟨5520178432,⟨6,0⟩,2⟩,
   ⟨5555512576,⟨16,0⟩,4⟩,
   ⟨7381982464,⟨16,0⟩,4⟩,
   ⟨8650176512,⟨6,4⟩,2⟩,
   ⟨8650176512,⟨34,0⟩,2⟩,
   ⟨8720045056,⟨16,6⟩,2⟩]

def part9b1a32 : List Term :=
  [⟨8720045056,⟨118,0⟩,2⟩,
   ⟨8948553728,⟨12,4⟩,4⟩,
   ⟨11567642624,⟨84,0⟩,4⟩,
   ⟨11586909184,⟨16,6⟩,2⟩,
   ⟨11586909184,⟨118,0⟩,2⟩,
   ⟨14045831168,⟨34,12⟩,2⟩,
   ⟨14045831168,⟨90,4⟩,2⟩,
   ⟨15154712576,⟨6,0⟩,-2⟩,
   ⟨18156806144,⟨84,6⟩,2⟩,
   ⟨18156806144,⟨594,0⟩,2⟩,
   ⟨18679822336,⟨4,0⟩,4⟩,
   ⟨18830701568,⟨16,0⟩,4⟩,
   ⟨25323966464,⟨6,0⟩,-2⟩,
   ⟨30924084224,⟨6,0⟩,-2⟩,
   ⟨32199304192,⟨6,0⟩,-2⟩,
   ⟨36362174464,⟨285,14⟩,-2⟩,
   ⟨37630512128,⟨6,0⟩,-2⟩,
   ⟨39209132032,⟨84,0⟩,4⟩,
   ⟨47529918464,⟨12,0⟩,4⟩,
   ⟨48912726016,⟨21,2⟩,-2⟩,
   ⟨49858686976,⟨12,0⟩,4⟩,
   ⟨50322246656,⟨16,0⟩,-4⟩,
   ⟨51282280448,⟨4,0⟩,-4⟩,
   ⟨66291728384,⟨84,12⟩,-4⟩,
   ⟨75322806272,⟨16,0⟩,4⟩,
   ⟨78922155008,⟨6,0⟩,2⟩,
   ⟨78986817536,⟨16,6⟩,-2⟩,
   ⟨78986817536,⟨118,0⟩,-2⟩,
   ⟨79422644224,⟨285,2⟩,2⟩,
   ⟨82176676864,⟨6,0⟩,2⟩,
   ⟨82789012672,⟨6,0⟩,2⟩,
   ⟨86202992576,⟨6,0⟩,2⟩]

def part9b1a64 : List Term :=
  [⟨89575112704,⟨21,14⟩,-2⟩,
   ⟨100743256384,⟨6,0⟩,2⟩,
   ⟨103308181504,⟨6,0⟩,2⟩,
   ⟨114543702464,⟨6,0⟩,2⟩,
   ⟨123696336896,⟨6,0⟩,-2⟩,
   ⟨127349899264,⟨16,12⟩,4⟩,
   ⟨128797216768,⟨6,0⟩,-2⟩,
   ⟨133239918592,⟨12,0⟩,-4⟩,
   ⟨133641739136,⟨4,0⟩,4⟩,
   ⟨134721179968,⟨16,0⟩,4⟩,
   ⟨145448697856,⟨285,14⟩,-2⟩,
   ⟨150522048512,⟨6,0⟩,-2⟩,
   ⟨172630982656,⟨6,0⟩,2⟩,
   ⟨188019048448,⟨254,21⟩,-2⟩,
   ⟨201288986624,⟨16,0⟩,-4⟩,
   ⟨202862657536,⟨285,50⟩,2⟩,
   ⟨209136074752,⟨12,6⟩,-2⟩,
   ⟨209136074752,⟨90,0⟩,-2⟩,
   ⟨209766780416,⟨6,4⟩,2⟩,
   ⟨209766780416,⟨34,0⟩,2⟩,
   ⟨211461092608,⟨16,6⟩,2⟩,
   ⟨211461092608,⟨118,0⟩,2⟩,
   ⟨262237093888,⟨21,2⟩,2⟩,
   ⟨276573504512,⟨6,0⟩,-2⟩,
   ⟨280515333632,⟨84,0⟩,4⟩,
   ⟨314460285952,⟨6,0⟩,-2⟩,
   ⟨315688620032,⟨6,0⟩,2⟩,
   ⟨315947270144,⟨16,6⟩,-2⟩,
   ⟨315947270144,⟨118,0⟩,-2⟩,
   ⟨328706707456,⟨6,0⟩,2⟩,
   ⟨331156050688,⟨6,0⟩,2⟩,
   ⟨340045041664,⟨12,0⟩,4⟩]

def part9b1a96 : List Term :=
  [⟨340323647488,⟨16,12⟩,-4⟩,
   ⟨344811970304,⟨6,0⟩,2⟩,
   ⟨356705835776,⟨12,0⟩,4⟩,
   ⟨366890702848,⟨4,0⟩,-4⟩,
   ⟨402973025536,⟨6,0⟩,2⟩,
   ⟨413232726016,⟨6,0⟩,2⟩,
   ⟨440302548992,⟨84,6⟩,2⟩,
   ⟨440302548992,⟨594,0⟩,2⟩,
   ⟨462162387968,⟨6,0⟩,-2⟩,
   ⟨474273347584,⟨84,12⟩,-4⟩,
   ⟨533741584384,⟨12,6⟩,2⟩,
   ⟨533741584384,⟨90,0⟩,2⟩,
   ⟨534178889728,⟨90,16⟩,-2⟩,
   ⟨534178889728,⟨118,12⟩,-2⟩,
   ⟨538884719872,⟨16,0⟩,4⟩,
   ⟨559892704256,⟨12,6⟩,2⟩,
   ⟨559892704256,⟨90,0⟩,2⟩,
   ⟨575879077888,⟨6,4⟩,-2⟩,
   ⟨575879077888,⟨34,0⟩,-2⟩,
   ⟨614106186752,⟨6,0⟩,-2⟩,
   ⟨690523930624,⟨6,0⟩,2⟩,
   ⟨744429051904,⟨90,84⟩,-2⟩,
   ⟨744429051904,⟨594,12⟩,-2⟩,
   ⟨780833126656,⟨6,0⟩,-2⟩,
   ⟨845844370432,⟨16,6⟩,2⟩,
   ⟨845844370432,⟨118,0⟩,2⟩,
   ⟨911104062464,⟨16,12⟩,4⟩,
   ⟨1106294018048,⟨6,0⟩,-2⟩,
   ⟨1430087389184,⟨90,16⟩,2⟩,
   ⟨1430087389184,⟨118,12⟩,2⟩,
   ⟨1848649551872,⟨6,0⟩,-2⟩,
   ⟨1927195246592,⟨285,254⟩,2⟩]

def part9b1a128 : List Term :=
  [⟨1992784413952,⟨6,0⟩,2⟩,
   ⟨2090422569968,⟨6,0⟩,2⟩,
   ⟨2143644766208,⟨6,0⟩,2⟩,
   ⟨3123332506624,⟨6,0⟩,-4⟩,
   ⟨4186301329408,⟨6,0⟩,2⟩,
   ⟨5470851239936,⟨6,0⟩,-2⟩,
   ⟨5738900218624,⟨6,0⟩,-2⟩,
   ⟨7708780986368,⟨285,254⟩,4⟩,
   ⟨7971137655808,⟨6,0⟩,4⟩,
   ⟨8361690279872,⟨6,0⟩,4⟩,
   ⟨8574579064832,⟨6,0⟩,4⟩,
   ⟨11207437908224,⟨6,0⟩,-2⟩,
   ⟨16745205317632,⟨6,0⟩,4⟩,
   ⟨21883404959744,⟨6,0⟩,-4⟩,
   ⟨22955600874496,⟨6,0⟩,-4⟩,
   ⟨44829751632896,⟨6,0⟩,-4⟩]

def part9b1 : List Term :=
  part9b1a0 ++ part9b1a32 ++ part9b1a64 ++ part9b1a96 ++ part9b1a128

def part9b2a0 : List Term :=
  [⟨4127277056,⟨16,0⟩,4⟩,
   ⟨5545582592,⟨14,12⟩,-2⟩,
   ⟨7164230656,⟨2,0⟩,2⟩,
   ⟨8704458752,⟨104,12⟩,-2⟩,
   ⟨8717919232,⟨2,0⟩,2⟩,
   ⟨11245121536,⟨20,0⟩,2⟩,
   ⟨12112719872,⟨12,2⟩,2⟩,
   ⟨13683822592,⟨20,0⟩,2⟩,
   ⟨18145537024,⟨6,0⟩,2⟩,
   ⟨18298998784,⟨16,2⟩,2⟩,
   ⟨18298998784,⟨50,0⟩,2⟩,
   ⟨19012370432,⟨20,12⟩,2⟩,
   ⟨22080713728,⟨6,0⟩,2⟩,
   ⟨23933566976,⟨2,0⟩,-2⟩,
   ⟨28722479104,⟨20,16⟩,2⟩,
   ⟨28722479104,⟨356,0⟩,2⟩,
   ⟨29527929856,⟨16,0⟩,4⟩,
   ⟨30938513408,⟨50,12⟩,2⟩,
   ⟨37566611456,⟨20,0⟩,-2⟩,
   ⟨46347636736,⟨16,6⟩,2⟩,
   ⟨46347636736,⟨118,0⟩,2⟩,
   ⟨48561717248,⟨356,12⟩,2⟩,
   ⟨60618850304,⟨6,0⟩,-2⟩,
   ⟨74719289344,⟨4,0⟩,4⟩,
   ⟨75322806272,⟨16,0⟩,4⟩,
   ⟨123696336896,⟨6,0⟩,-2⟩,
   ⟨145448697856,⟨285,14⟩,-2⟩,
   ⟨150522048512,⟨6,0⟩,-2⟩,
   ⟨156836528128,⟨84,0⟩,4⟩,
   ⟨180896824064,⟨2,0⟩,2⟩,
   ⟨201288986624,⟨16,0⟩,-4⟩,
   ⟨205129121792,⟨4,0⟩,-4⟩]

def part9b2a32 : List Term :=
  [⟨283939318784,⟨20,0⟩,2⟩,
   ⟨293915877376,⟨254,12⟩,2⟩,
   ⟨315688620032,⟨6,0⟩,2⟩,
   ⟨315947270144,⟨16,6⟩,-2⟩,
   ⟨315947270144,⟨118,0⟩,-2⟩,
   ⟨317690576896,⟨285,2⟩,2⟩,
   ⟨331156050688,⟨6,0⟩,2⟩,
   ⟨331280930816,⟨14,0⟩,2⟩,
   ⟨402973025536,⟨6,0⟩,2⟩,
   ⟨413232726016,⟨6,0⟩,2⟩,
   ⟨458174809856,⟨6,0⟩,2⟩,
   ⟨461336313856,⟨1784,12⟩,2⟩,
   ⟨496621514752,⟨2,0⟩,-2⟩,
   ⟨519985258496,⟨104,0⟩,2⟩,
   ⟨534566956544,⟨4,0⟩,4⟩,
   ⟨538884719872,⟨16,0⟩,4⟩,
   ⟨695361953792,⟨254,0⟩,2⟩,
   ⟨779507187712,⟨20,0⟩,-2⟩,
   ⟨811450630144,⟨285,50⟩,2⟩,
   ⟨839067121664,⟨6,4⟩,2⟩,
   ⟨839067121664,⟨34,0⟩,2⟩,
   ⟨845844370432,⟨16,6⟩,2⟩,
   ⟨845844370432,⟨118,0⟩,2⟩,
   ⟨909475545088,⟨14,0⟩,-2⟩,
   ⟨969846935552,⟨2,0⟩,-2⟩,
   ⟨1091454205952,⟨1784,0⟩,2⟩,
   ⟨1106294018048,⟨6,0⟩,-2⟩,
   ⟨1122061334528,⟨84,0⟩,4⟩,
   ⟨1175663509504,⟨254,12⟩,2⟩,
   ⟨1257841143808,⟨6,0⟩,-2⟩,
   ⟨1427531235328,⟨104,0⟩,-2⟩,
   ⟨1467562811392,⟨4,0⟩,-4⟩]

def part9b2a64 : List Term :=
  [⟨1522291392512,⟨20,0⟩,-2⟩,
   ⟨1761210195968,⟨84,6⟩,2⟩,
   ⟨1761210195968,⟨594,0⟩,2⟩,
   ⟨1845345255424,⟨1784,12⟩,2⟩,
   ⟨2303516311552,⟨6,4⟩,-2⟩,
   ⟨2303516311552,⟨34,0⟩,-2⟩,
   ⟨2456424747008,⟨6,0⟩,-2⟩,
   ⟨3123332506624,⟨6,0⟩,-2⟩,
   ⟨7708780986368,⟨285,254⟩,2⟩,
   ⟨7971137655808,⟨6,0⟩,2⟩,
   ⟨8361690279872,⟨6,0⟩,2⟩,
   ⟨8574579064832,⟨6,0⟩,2⟩,
   ⟨12493330026496,⟨6,0⟩,-2⟩,
   ⟨16745205317632,⟨6,0⟩,2⟩,
   ⟨21883404959744,⟨6,0⟩,-2⟩,
   ⟨22955600874496,⟨6,0⟩,-2⟩,
   ⟨30835123945472,⟨285,254⟩,2⟩,
   ⟨31884550623232,⟨6,0⟩,2⟩,
   ⟨33446761119488,⟨6,0⟩,2⟩,
   ⟨34298316259328,⟨6,0⟩,2⟩,
   ⟨44829751632896,⟨6,0⟩,-2⟩,
   ⟨66980821270528,⟨6,0⟩,2⟩,
   ⟨87533619838976,⟨6,0⟩,-2⟩,
   ⟨91822403497984,⟨6,0⟩,-2⟩,
   ⟨179319006531584,⟨6,0⟩,-2⟩]

def part9b2 : List Term :=
  part9b2a0 ++ part9b2a32 ++ part9b2a64

def part9b5a0 : List Term :=
  [⟨10539008,⟨6,0⟩,2⟩,
   ⟨12824576,⟨6,0⟩,2⟩,
   ⟨17149952,⟨16,0⟩,4⟩,
   ⟨26918912,⟨16,6⟩,2⟩,
   ⟨26918912,⟨118,0⟩,2⟩,
   ⟨176103424,⟨21,0⟩,2⟩,
   ⟨183353344,⟨6,0⟩,2⟩,
   ⟨192336896,⟨6,0⟩,2⟩,
   ⟨214294528,⟨21,0⟩,2⟩,
   ⟨234048512,⟨6,0⟩,2⟩,
   ⟨255570944,⟨6,0⟩,2⟩,
   ⟨266109952,⟨6,0⟩,2⟩,
   ⟨310478848,⟨4,0⟩,4⟩,
   ⟨310995968,⟨6,0⟩,2⟩,
   ⟨312986624,⟨16,0⟩,4⟩,
   ⟨415886336,⟨16,0⟩,4⟩,
   ⟨449806336,⟨21,16⟩,2⟩,
   ⟨449806336,⟨373,0⟩,2⟩,
   ⟨487333888,⟨6,4⟩,2⟩,
   ⟨487333888,⟨34,0⟩,2⟩,
   ⟨491270144,⟨16,6⟩,2⟩,
   ⟨491270144,⟨118,0⟩,2⟩,
   ⟨504143872,⟨12,4⟩,4⟩,
   ⟨651698176,⟨84,0⟩,4⟩,
   ⟨652783616,⟨16,6⟩,2⟩,
   ⟨652783616,⟨118,0⟩,2⟩,
   ⟨791314432,⟨34,12⟩,2⟩,
   ⟨791314432,⟨90,4⟩,2⟩,
   ⟨853786624,⟨6,0⟩,-2⟩,
   ⟨1022918656,⟨84,6⟩,2⟩,
   ⟨1022918656,⟨594,0⟩,2⟩,
   ⟨1426702336,⟨6,0⟩,-2⟩]

def part9b5a32 : List Term :=
  [⟨3063775232,⟨21,0⟩,2⟩,
   ⟨3213887488,⟨21,0⟩,2⟩,
   ⟨3910875136,⟨21,0⟩,2⟩,
   ⟨4446318592,⟨6,0⟩,2⟩,
   ⟨4446611456,⟨21,0⟩,2⟩,
   ⟨4629671936,⟨6,0⟩,2⟩,
   ⟨4664169728,⟨6,0⟩,2⟩,
   ⟨4856506624,⟨6,0⟩,2⟩,
   ⟨5545582592,⟨14,12⟩,-2⟩,
   ⟨5675676416,⟨6,0⟩,2⟩,
   ⟨6453166336,⟨6,0⟩,2⟩,
   ⟨7164230656,⟨2,0⟩,2⟩,
   ⟨7529112064,⟨4,0⟩,4⟩,
   ⟨7589925632,⟨16,0⟩,4⟩,
   ⟨8143192064,⟨21,4⟩,2⟩,
   ⟨8143192064,⟨109,0⟩,2⟩,
   ⟨8208965632,⟨21,16⟩,2⟩,
   ⟨8208965632,⟨373,0⟩,2⟩,
   ⟨8704458752,⟨90,14⟩,-2⟩,
   ⟨8717919232,⟨2,0⟩,2⟩,
   ⟨11245121536,⟨6,2⟩,2⟩,
   ⟨11817846784,⟨6,4⟩,2⟩,
   ⟨11817846784,⟨34,0⟩,2⟩,
   ⟨11913300992,⟨16,6⟩,2⟩,
   ⟨11913300992,⟨118,0⟩,2⟩,
   ⟨12112719872,⟨12,2⟩,2⟩,
   ⟨13222608896,⟨285,4⟩,2⟩,
   ⟨13683822592,⟨6,2⟩,2⟩,
   ⟨15581605888,⟨6,0⟩,-2⟩,
   ⟨15803680768,⟨84,0⟩,4⟩,
   ⟨17092640768,⟨84,21⟩,2⟩,
   ⟨17092640768,⟨1869,0⟩,2⟩]

def part9b5a64 : List Term :=
  [⟨17716072448,⟨6,0⟩,-2⟩,
   ⟨17785274368,⟨6,0⟩,2⟩,
   ⟨18298998784,⟨16,2⟩,2⟩,
   ⟨18298998784,⟨50,0⟩,2⟩,
   ⟨18518687744,⟨6,0⟩,2⟩,
   ⟨18656678912,⟨6,0⟩,2⟩,
   ⟨19012370432,⟨90,2⟩,2⟩,
   ⟨19157467136,⟨12,0⟩,4⟩,
   ⟨19426026496,⟨6,0⟩,2⟩,
   ⟨20096103424,⟨12,0⟩,4⟩,
   ⟨20669898752,⟨4,0⟩,-4⟩,
   ⟨22702705664,⟨6,0⟩,2⟩,
   ⟨23839735808,⟨21,0⟩,-2⟩,
   ⟨23933566976,⟨2,0⟩,-2⟩,
   ⟨24805777408,⟨84,6⟩,2⟩,
   ⟨24805777408,⟨594,0⟩,2⟩,
   ⟨26037317632,⟨6,0⟩,-2⟩,
   ⟨26719625216,⟨84,12⟩,-4⟩,
   ⟨28722479104,⟨50,6⟩,2⟩,
   ⟨28722479104,⟨118,2⟩,2⟩,
   ⟨30069948416,⟨12,6⟩,2⟩,
   ⟨30069948416,⟨90,0⟩,2⟩,
   ⟨30359702528,⟨16,0⟩,4⟩,
   ⟨30938513408,⟨50,12⟩,2⟩,
   ⟨31543250944,⟨12,6⟩,2⟩,
   ⟨31543250944,⟨90,0⟩,2⟩,
   ⟨32443891712,⟨6,4⟩,-2⟩,
   ⟨32443891712,⟨34,0⟩,-2⟩,
   ⟨34597531648,⟨6,0⟩,-2⟩,
   ⟨37566611456,⟨6,2⟩,-2⟩,
   ⟨41939664896,⟨90,84⟩,-2⟩,
   ⟨41939664896,⟨594,12⟩,-2⟩]

def part9b5a96 : List Term :=
  [⟨47653203968,⟨16,6⟩,2⟩,
   ⟨47653203968,⟨118,0⟩,2⟩,
   ⟨48561717248,⟨90,50⟩,2⟩,
   ⟨51329806336,⟨16,12⟩,4⟩,
   ⟨62326423552,⟨6,0⟩,-2⟩,
   ⟨77360324608,⟨21,0⟩,2⟩,
   ⟨80568303616,⟨90,16⟩,2⟩,
   ⟨80568303616,⟨118,12⟩,2⟩,
   ⟨81150659072,⟨21,0⟩,2⟩,
   ⟨104149270528,⟨6,0⟩,-2⟩,
   ⟨112269544448,⟨6,0⟩,2⟩,
   ⟨117770285632,⟨6,0⟩,2⟩,
   ⟨180896824064,⟨2,0⟩,2⟩,
   ⟨283939318784,⟨6,2⟩,2⟩,
   ⟨293915877376,⟨254,12⟩,2⟩,
   ⟨308216971264,⟨6,0⟩,-2⟩,
   ⟨309441298432,⟨21,0⟩,2⟩,
   ⟨323318322176,⟨6,0⟩,-2⟩,
   ⟨324602636288,⟨21,0⟩,2⟩,
   ⟨331280930816,⟨14,0⟩,2⟩,
   ⟨435075178496,⟨21,0⟩,-2⟩,
   ⟨449078177792,⟨6,0⟩,4⟩,
   ⟨461336313856,⟨254,90⟩,2⟩,
   ⟨471081142528,⟨6,0⟩,4⟩,
   ⟨496621514752,⟨2,0⟩,-2⟩,
   ⟨502459138048,⟨285,0⟩,2⟩,
   ⟨519985258496,⟨14,6⟩,2⟩,
   ⟨527077548032,⟨285,0⟩,2⟩,
   ⟨631404952576,⟨6,0⟩,-2⟩,
   ⟨695361953792,⟨254,0⟩,2⟩,
   ⟨700798271488,⟨285,84⟩,-2⟩,
   ⟨779507187712,⟨6,2⟩,-2⟩]

def part9b5a128 : List Term :=
  [⟨909475545088,⟨14,0⟩,-2⟩,
   ⟨969846935552,⟨2,0⟩,-2⟩,
   ⟨1091454205952,⟨254,6⟩,2⟩,
   ⟨1175663509504,⟨254,12⟩,2⟩,
   ⟨1232867885056,⟨6,0⟩,-4⟩,
   ⟨1293273288704,⟨6,0⟩,-4⟩,
   ⟨1346270363648,⟨285,16⟩,2⟩,
   ⟨1427531235328,⟨14,6⟩,-2⟩,
   ⟨1522291392512,⟨6,2⟩,-2⟩,
   ⟨1740300713984,⟨21,0⟩,-2⟩,
   ⟨1845345255424,⟨254,90⟩,2⟩,
   ⟨2525619810304,⟨6,0⟩,-4⟩]

def part9b5 : List Term :=
  part9b5a0 ++ part9b5a32 ++ part9b5a64 ++ part9b5a96 ++ part9b5a128

def pieces9 : Fin 11 → List Term := ![part9b0, part9b1, part9b2, [], [], part9b5, [], [], [], [], []]

def pieces : Fin 12 → Fin 11 → List Term := ![pieces0, pieces1, fun _ => [], fun _ => [], fun _ => [], fun _ => [], fun _ => [], pieces7, fun _ => [], pieces9, fun _ => [], fun _ => []]

end StraightFive

namespace StraightFive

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
lemma part7b0_ok : owns (subpivot 7 0) part7b0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part7b1_ok : owns (subpivot 7 1) part7b1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part7b2_ok : owns (subpivot 7 2) part7b2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part7b5_ok : owns (subpivot 7 5) part7b5 = true := by decide +kernel

lemma pieces7_ok (i : Fin 11) : owns (subpivot 7 i) (pieces7 i) = true := by
  fin_cases i
  · exact part7b0_ok
  · exact part7b1_ok
  · exact part7b2_ok
  · rfl
  · rfl
  · exact part7b5_ok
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
  · rfl
  · exact pieces7_ok i
  · rfl
  · exact pieces9_ok i
  · rfl
  · rfl

end StraightFive

namespace StraightFive

def chargesAll : Batch :=
  (.node (.node (.node (.node slice0 (.node slice1 slice2)) (.node slice3 (.node slice4 slice5))) (.node (.node slice6 (.node slice7 slice8)) (.node slice9 (.node slice10 slice11)))) (.node (.node (.node slice12 (.node slice13 slice14)) (.node slice15 (.node slice16 slice17))) (.node (.node slice18 (.node slice19 slice20)) (.node slice21 (.node slice22 slice23)))))

def chords : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 4110848 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 21138944 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 253667328 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 422778880 ⟨0,12⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 180877312 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 5834752 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 213764096 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 279537664 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 16443392 ⟨10,0⟩ ⟨13,0⟩ 16]))
    (.branch
    (.leaf [.split2 674179072 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 707065856 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 772839424 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 17549312 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 930113536 ⟨16,12⟩ ⟨4,0⟩ 4])
    (.leaf [.split2 1944782848 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 2452117504 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 3128563712 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 84555776 ⟨0,12⟩ ⟨84,0⟩ 16,
      .split2 68349952 ⟨0,142⟩ ⟨2,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 5073346560 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 23337394176 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 29425410048 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 37542764544 ⟨0,12⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 1014669312 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 1014669312 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 350986240 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 18602270720 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 49042350080 ⟨0,12⟩ ⟨84,0⟩ 4]))
    (.branch
    (.leaf [.split2 62571274240 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 1691115520 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 1691115520 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 16572932096 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 12299657216 ⟨6,0⟩ ⟨21,0⟩ 4])
    (.leaf [.split2 396763136 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 723509248 ⟨6,0⟩ ⟨21,0⟩ 12,
      .split2 29663879168 ⟨12,0⟩ ⟨153,2⟩ 4,
      .split2 29663879168 ⟨76,0⟩ ⟨1,0⟩ 4,
      .split2 31110897664 ⟨6,0⟩ ⟨21,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 34004934656 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 23339008 ⟨10,0⟩ ⟨1,2⟩ 8,
      .split2 956899328 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 1003577344 ⟨10,0⟩ ⟨1,2⟩ 4])
    (.leaf [.split2 1096933376 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 14535958528 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 855056384 ⟨10,0⟩ ⟨13,0⟩ 8,
      .split2 855056384 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 35057311744 ⟨10,0⟩ ⟨13,0⟩ 4]))
    (.branch
    (.leaf [.split2 36767424512 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 40187650048 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 1118150656 ⟨10,0⟩ ⟨13,0⟩ 8,
      .split2 1118150656 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 45844176896 ⟨10,0⟩ ⟨13,0⟩ 4])
    (.leaf [.split2 52553080832 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 23744258048 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 65773568 ⟨76,0⟩ ⟨1,0⟩ 4,
      .split2 65773568 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 2696716288 ⟨1000,0⟩ ⟨1,12⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 2696716288 ⟨10,0⟩ ⟨13,0⟩ 8,
      .split2 2696716288 ⟨6,0⟩ ⟨285,0⟩ 4,
      .split2 115958800384 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 2828263424 ⟨10,0⟩ ⟨13,0⟩ 12])
    (.leaf [.split2 3091357696 ⟨10,0⟩ ⟨13,0⟩ 12,
      .split2 3485999104 ⟨10,16⟩ ⟨13,0⟩ 4,
      .split2 3485999104 ⟨186,0⟩ ⟨13,0⟩ 4,
      .split2 4012187648 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 1614536704 ⟨0,12⟩ ⟨14,0⟩ 4]))
    (.branch
    (.leaf [.split2 85570445312 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 2035720192 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 107893170176 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 2597298176 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 137656803328 ⟨16,12⟩ ⟨4,0⟩ 4])
    (.leaf [.split2 137656803328 ⟨0,10⟩ ⟨254,12⟩ 4,
      .split2 70197248 ⟨4,0⟩ ⟨2,12⟩ 8,
      .split2 3720454144 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 3720454144 ⟨0,2⟩ ⟨254,12⟩ 4,
      .split2 287827861504 ⟨0,12⟩ ⟨84,0⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 7779131392 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 7779131392 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 9808470016 ⟨0,12⟩ ⟨84,0⟩ 12,
      .split2 10484916224 ⟨0,90⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 10484916224 ⟨6,12⟩ ⟨84,0⟩ 4,
      .split2 12514254848 ⟨0,142⟩ ⟨84,0⟩ 4,
      .split2 12514254848 ⟨16,0⟩ ⟨4,12⟩ 8,
      .split2 12514254848 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 338223104 ⟨16,0⟩ ⟨4,12⟩ 4]))
    (.branch
    (.leaf [.split2 338223104 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 19955163136 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 1366999040 ⟨0,142⟩ ⟨2,0⟩ 4,
      .split2 59743052644352 ⟨6,0⟩ ⟨285,254⟩ 4,
      .split2 886882304 ⟨10,0⟩ ⟨1,14⟩ 4])
    (.leaf [.split2 36362174464 ⟨142,14⟩ ⟨1,0⟩ 4,
      .split2 982761472 ⟨12,0⟩ ⟨1,14⟩ 4,
      .split2 2499395584 ⟨10,0⟩ ⟨13,4⟩ 4,
      .split2 2499395584 ⟨10,0⟩ ⟨69,0⟩ 4,
      .split2 4735123456 ⟨12,0⟩ ⟨1,84⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 4735123456 ⟨0,12⟩ ⟨169,0⟩ 4,
      .split2 4647796736 ⟨0,142⟩ ⟨2,0⟩ 4,
      .split2 6288195584 ⟨0,142⟩ ⟨2,0⟩ 4,
      .split2 8475394048 ⟨0,76⟩ ⟨2,12⟩ 4])
    (.leaf [.split2 11756191744 ⟨0,142⟩ ⟨2,0⟩ 4,
      .split2 14490189824 ⟨16,142⟩ ⟨2,0⟩ 4,
      .split2 588508200960 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 750855290880 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 20293386240 ⟨0,12⟩ ⟨84,0⟩ 8]))
    (.branch
    (.leaf [.split2 3453934338048 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 93349576704 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 117701640192 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 125818994688 ⟨0,90⟩ ⟨84,0⟩ 4,
      .split2 125818994688 ⟨6,12⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 150171058176 ⟨0,142⟩ ⟨84,0⟩ 4,
      .split2 150171058176 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 150171058176 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 239461957632 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 40714403840 ⟨0,12⟩ ⟨14,0⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 2157863403520 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 51945963520 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 2753136066560 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 2753136066560 ⟨0,10⟩ ⟨254,12⟩ 4])
    (.leaf [.split2 1403944960 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 74409082880 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 74409082880 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 196169400320 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 250285096960 ⟨0,142⟩ ⟨84,0⟩ 4]))
    (.branch
    (.leaf [.split2 250285096960 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 250285096960 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 6764462080 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 1922460123136 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 2452793950208 ⟨0,12⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 66291728384 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 66291728384 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 49198628864 ⟨76,0⟩ ⟨1,0⟩ 4,
      .split2 49198628864 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 2017143783424 ⟨12,0⟩ ⟨153,2⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 2017143783424 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 2312335556608 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 1587052544 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 65069154304 ⟨10,0⟩ ⟨1,2⟩ 4])
    (.leaf [.split2 74591469568 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 118655516672 ⟨12,0⟩ ⟨153,2⟩ 4,
      .split2 118655516672 ⟨76,0⟩ ⟨25,2⟩ 4,
      .split2 118655516672 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 118655516672 ⟨6,0⟩ ⟨21,0⟩ 4]))
    (.branch
    (.leaf [.split2 118655516672 ⟨1000,0⟩ ⟨1,0⟩ 4,
      .split2 5102187216896 ⟨12,0⟩ ⟨153,2⟩ 4,
      .split2 5102187216896 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 6288742383616 ⟨12,16⟩ ⟨153,2⟩ 4,
      .split2 124443590656 ⟨76,0⟩ ⟨1,0⟩ 4])
    (.leaf [.split2 124443590656 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 136019738624 ⟨2,0⟩ ⟨153,2⟩ 4,
      .split2 136019738624 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 153383960576 ⟨10,16⟩ ⟨13,0⟩ 4,
      .split2 153383960576 ⟨186,0⟩ ⟨13,0⟩ 4]))))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 176536256512 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 3827597312 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 164586684416 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 4014309376 ⟨0,2⟩ ⟨21,0⟩ 4])
    (.leaf [.split2 4387733504 ⟨0,2⟩ ⟨21,0⟩ 4,
      .split2 4947869696 ⟨10,2⟩ ⟨1,16⟩ 4,
      .split2 4947869696 ⟨10,0⟩ ⟨33,2⟩ 4,
      .split2 5694717952 ⟨10,0⟩ ⟨1,2⟩ 4,
      .split2 58143834112 ⟨10,0⟩ ⟨13,0⟩ 8]))
    (.branch
    (.leaf [.split2 2383897198592 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 2732760203264 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 140229246976 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 140229246976 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 140229246976 ⟨142,0⟩ ⟨13,0⟩ 4])
    (.leaf [.split2 6029857619968 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 147069698048 ⟨10,0⟩ ⟨13,0⟩ 8,
      .split2 160750600192 ⟨10,0⟩ ⟨13,0⟩ 8,
      .split2 181271953408 ⟨10,16⟩ ⟨13,0⟩ 4,
      .split2 181271953408 ⟨186,0⟩ ⟨13,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 208633757696 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 4472602624 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 183376707584 ⟨10,0⟩ ⟨13,0⟩ 8,
      .split2 183376707584 ⟨1000,0⟩ ⟨1,0⟩ 4])
    (.leaf [.split2 210212323328 ⟨10,0⟩ ⟨13,0⟩ 8,
      .split2 94977032192 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 94977032192 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 3894058319872 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 4463920513024 ⟨10,0⟩ ⟨13,0⟩ 4]))
    (.branch
    (.leaf [.split2 10786865152 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 463835201536 ⟨76,0⟩ ⟨1,0⟩ 4,
      .split2 463835201536 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 463835201536 ⟨6,0⟩ ⟨285,0⟩ 4,
      .split2 571703853056 ⟨142,16⟩ ⟨13,0⟩ 4])
    (.leaf [.split2 11313053696 ⟨76,0⟩ ⟨1,0⟩ 4,
      .split2 12365430784 ⟨6,0⟩ ⟨21,0⟩ 4,
      .split2 13943996416 ⟨10,0⟩ ⟨13,16⟩ 4,
      .split2 13943996416 ⟨10,0⟩ ⟨237,0⟩ 4,
      .split2 16048750592 ⟨10,0⟩ ⟨13,0⟩ 8]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 238951432192 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 12664425906176 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 12664425906176 ⟨0,10⟩ ⟨254,12⟩ 4,
      .split2 6458146816 ⟨4,12⟩ ⟨2,0⟩ 4])
    (.leaf [.split2 342281781248 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 342281781248 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 8142880768 ⟨4,12⟩ ⟨2,0⟩ 4,
      .split2 431572680704 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 431572680704 ⟨0,2⟩ ⟨254,12⟩ 4]))
    (.branch
    (.leaf [.split2 17069443612672 ⟨0,76⟩ ⟨254,12⟩ 4,
      .split2 8704458752 ⟨0,12⟩ ⟨14,6⟩ 4,
      .split2 8704458752 ⟨34,0⟩ ⟨2,12⟩ 4,
      .split2 461336313856 ⟨0,90⟩ ⟨84,0⟩ 4,
      .split2 461336313856 ⟨6,12⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 10389192704 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 550627213312 ⟨16,0⟩ ⟨4,142⟩ 4,
      .split2 550627213312 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 550627213312 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 550627213312 ⟨16,12⟩ ⟨14,10⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 550627213312 ⟨0,10⟩ ⟨254,12⟩ 4,
      .split2 878027177984 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 16566550528 ⟨0,12⟩ ⟨14,0⟩ 4,
      .split2 1151311446016 ⟨0,142⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 1151311446016 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 1151311446016 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 31116525568 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 39233880064 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 1551767601152 ⟨0,1000⟩ ⟨84,0⟩ 4]))
    (.branch
    (.leaf [.split2 41939664896 ⟨16,12⟩ ⟨4,6⟩ 4,
      .split2 41939664896 ⟨16,0⟩ ⟨34,12⟩ 4,
      .split2 50057019392 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 79820652544 ⟨0,12⟩ ⟨84,0⟩ 8,
      .split2 92955934720 ⟨0,142⟩ ⟨2,0⟩ 4])
    (.leaf [.split2 235123834880 ⟨0,10⟩ ⟨2,12⟩ 4,
      .split2 289803796480 ⟨16,142⟩ ⟨2,0⟩ 4,
      .split2 114000330752 ⟨12,0⟩ ⟨1,14⟩ 4,
      .split2 238972210577408 ⟨76,0⟩ ⟨25,254⟩ 4,
      .split2 238972210577408 ⟨6,0⟩ ⟨285,254⟩ 4])))))
    (.branch
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 238972210577408 ⟨0,16⟩ ⟨2001,14⟩ 8,
      .split2 121862422528 ⟨12,0⟩ ⟨13,14⟩ 4,
      .split2 145448697856 ⟨12,4⟩ ⟨1,2⟩ 4,
      .split2 145448697856 ⟨0,14⟩ ⟨21,0⟩ 4])
    (.leaf [.split2 145448697856 ⟨142,0⟩ ⟨1,14⟩ 4,
      .split2 145448697856 ⟨142,14⟩ ⟨1,0⟩ 4,
      .split2 166733873152 ⟨10,0⟩ ⟨1,14⟩ 4,
      .split2 188019048448 ⟨10,0⟩ ⟨1,254⟩ 4,
      .split2 549274320896 ⟨0,16⟩ ⟨25,4⟩ 4]))
    (.branch
    (.leaf [.split2 549274320896 ⟨16,12⟩ ⟨9,0⟩ 4,
      .split2 409900875776 ⟨6,0⟩ ⟨21,4⟩ 4,
      .split2 409900875776 ⟨76,0⟩ ⟨25,4⟩ 4,
      .split2 409900875776 ⟨76,0⟩ ⟨9,0⟩ 4,
      .split2 469886369792 ⟨76,0⟩ ⟨1,4⟩ 4])
    (.leaf [.split2 469886369792 ⟨76,0⟩ ⟨9,0⟩ 4,
      .split2 529871863808 ⟨6,0⟩ ⟨21,84⟩ 4,
      .split2 529871863808 ⟨6,0⟩ ⟨1869,0⟩ 4,
      .split2 587155308544 ⟨12,16⟩ ⟨13,4⟩ 4,
      .split2 587155308544 ⟨16,0⟩ ⟨69,12⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 700798271488 ⟨12,0⟩ ⟨1,84⟩ 4,
      .split2 700798271488 ⟨0,16⟩ ⟨285,4⟩ 4,
      .split2 700798271488 ⟨0,12⟩ ⟨169,0⟩ 4,
      .split2 427597299712 ⟨0,12⟩ ⟨2,10⟩ 4])
    (.leaf [.split2 576326795264 ⟨0,76⟩ ⟨2,12⟩ 4,
      .split2 1081569640448 ⟨0,10⟩ ⟨2,12⟩ 4,
      .split2 1333097463808 ⟨16,12⟩ ⟨2,10⟩ 4,
      .split2 1457767776256 ⟨0,76⟩ ⟨2,12⟩ 4,
      .split2 1796783538176 ⟨16,12⟩ ⟨2,76⟩ 4]))
    (.branch
    (.leaf [.split2 2354032803840 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 3003421163520 ⟨0,142⟩ ⟨84,0⟩ 4,
      .split2 3003421163520 ⟨16,0⟩ ⟨4,12⟩ 4,
      .split2 13815737352192 ⟨0,142⟩ ⟨84,0⟩ 4,
      .split2 13815737352192 ⟨16,142⟩ ⟨54,0⟩ 4])
    (.leaf [.split2 18621211213824 ⟨0,1000⟩ ⟨84,0⟩ 4,
      .split2 957847830528 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 8631453614080 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 11012544266240 ⟨0,142⟩ ⟨84,0⟩ 4,
      .split2 11012544266240 ⟨16,0⟩ ⟨4,12⟩ 4]))))
    (.branch
    (.branch
    (.branch
    (.leaf [.split2 11012544266240 ⟨16,12⟩ ⟨14,10⟩ 4,
      .split2 11012544266240 ⟨0,10⟩ ⟨254,12⟩ 4,
      .split2 7689840492544 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 9811175800832 ⟨0,142⟩ ⟨84,0⟩ 4])
    (.leaf [.split2 9811175800832 ⟨16,12⟩ ⟨4,0⟩ 4,
      .split2 8068575133696 ⟨12,0⟩ ⟨153,2⟩ 4,
      .split2 8068575133696 ⟨76,0⟩ ⟨25,2⟩ 4,
      .split2 8068575133696 ⟨1000,0⟩ ⟨1,12⟩ 4,
      .split2 8068575133696 ⟨142,0⟩ ⟨13,0⟩ 4]))
    (.branch
    (.leaf [.split2 9249342226432 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 20408748867584 ⟨12,0⟩ ⟨153,2⟩ 4,
      .split2 20408748867584 ⟨142,0⟩ ⟨13,2⟩ 4,
      .split2 20408748867584 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 20408748867584 ⟨1000,0⟩ ⟨1,0⟩ 4])
    (.leaf [.split2 25154969534464 ⟨12,16⟩ ⟨153,2⟩ 4,
      .split2 25154969534464 ⟨1000,16⟩ ⟨1,2⟩ 4,
      .split2 25154969534464 ⟨142,16⟩ ⟨13,0⟩ 4,
      .split2 706145026048 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 9535588794368 ⟨6,0⟩ ⟨21,0⟩ 4])))
    (.branch
    (.branch
    (.leaf [.split2 9535588794368 ⟨142,0⟩ ⟨13,0⟩ 4,
      .split2 10931040813056 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 24119430479872 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 24119430479872 ⟨6,0⟩ ⟨285,0⟩ 4,
      .split2 29728600358912 ⟨142,16⟩ ⟨13,0⟩ 4])
    (.leaf [.split2 834535030784 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 15576233279488 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 15576233279488 ⟨6,0⟩ ⟨285,0⟩ 4,
      .split2 17855682052096 ⟨10,0⟩ ⟨13,0⟩ 4,
      .split2 50657703624704 ⟨16,142⟩ ⟨4,0⟩ 4]))
    (.branch
    (.leaf [.split2 50657703624704 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 50657703624704 ⟨0,142⟩ ⟨254,0⟩ 4,
      .split2 50657703624704 ⟨0,10⟩ ⟨254,12⟩ 4,
      .split2 68277774450688 ⟨16,12⟩ ⟨4,76⟩ 4,
      .split2 68277774450688 ⟨0,1000⟩ ⟨254,0⟩ 4])
    (.leaf [.split2 68277774450688 ⟨0,76⟩ ⟨254,12⟩ 4,
      .split2 3512108711936 ⟨0,12⟩ ⟨84,0⟩ 4,
      .split2 955888842309632 ⟨76,0⟩ ⟨25,254⟩ 4,
      .split2 955888842309632 ⟨6,0⟩ ⟨285,254⟩ 4,
      .split2 955888842309632 ⟨0,16⟩ ⟨2001,14⟩ 4])))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem arithmetic : balance (groups pieces) chargesAll chords = true := by decide +kernel

end StraightFive

namespace StraightFive

theorem scalar {f : ℕ → ℝ} (hv : Valid f) (hl : law f) (g : ℕ → ℝ) :
    (value f g target).re ≤ (value f 0 target).re := by
  apply using_second _ pieces_ok arithmetic hv hl g
  exact (combine (combine (combine (combine (cleared_ok check0) (combine (cleared_ok check1) (cleared_ok check2))) (combine (cleared_ok check3) (combine (cleared_ok check4) (cleared_ok check5)))) (combine (combine (cleared_ok check6) (combine (cleared_ok check7) (cleared_ok check8))) (combine (cleared_ok check9) (combine (cleared_ok check10) (cleared_ok check11))))) (combine (combine (combine (cleared_ok check12) (combine (cleared_ok check13) (cleared_ok check14))) (combine (cleared_ok check15) (combine (cleared_ok check16) (cleared_ok check17)))) (combine (combine (cleared_ok check18) (combine (cleared_ok check19) (cleared_ok check20))) (combine (cleared_ok check21) (combine (cleared_ok check22) (cleared_ok check23))))))

end StraightFive

namespace StraightFive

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
  | 71 => 1 + v 0 * (v 0 * v 1) + v 0 * (v 0 * v 4)
  | 73 => 1 + v 0 * (v 0 * v 4) + v 0 * (v 0 * v 5)
  | 79 => 1 + v 0 * (v 0 * v 2) + v 0 * (v 0 * v 8)
  | 83 => 1 + v 0 * (v 0 * v 6) + v 0 * (v 0 * v 13)
  | 89 => 1 + v 0 * (v 0 * v 9) + v 0 * (v 0 * v 11)
  | 97 => 1 + v 0 * (v 0 * v 11) + v 0 * (v 0 * v 12)
  | 101 => 1 + v 0 * (v 0 * v 12) + v 0 * (v 0 * v 14)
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
lemma e212 (v : Fin 18 → ℝ) : mag (par v) 212 = v 0 * (v 0 * v 15) := by
  rw [show 212 = 2*(2*53) by rfl, mag_mul,mag_mul,a2,a53]

theorem admissible (v : Fin 18 → ℝ) (hp : ∀ i, 0 ≤ v i) (hu : ∀ i, i ≠ 0 → v i ≤ 1)
    (hs : v 10 ≤ 1/2)
    (ht : v 15 ≤ 1/2)
    (hsq1 : (v 3)^2 ≤ v 1)
    (hsq2 : (v 3)^2 ≤ v 2)
    (hsq5 : (v 7)^2 ≤ v 5)
    (hsq6 : (v 7)^2 ≤ v 6)
    (hsq8 : (v 10)^2 ≤ v 8)
    (hsq9 : (v 10)^2 ≤ v 9)
    (hsq13 : (v 15)^2 ≤ v 13)
    (_hsq14 : (v 15)^2 ≤ v 14)
    (he : v 8 * v 9 = v 16 + (v 10)^2)
    (hf : v 13 * v 14 = v 17 + (v 15)^2)
    : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact le_rfl | repeat' first | apply add_nonneg | apply mul_nonneg | apply hp | exact zero_le_one
  · intro i
    rcases i with _|i
    · change mag (par v) (23*29) = mag (par v) 59 + mag (par v) (31*31)
      rw [mag_mul,mag_mul,a23,a29,a31,a59,← sq,he]
    · change mag (par v) (43*47) = mag (par v) 61 + mag (par v) (53*53)
      rw [mag_mul,mag_mul,a43,a47,a53,a61,← sq,hf]
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · change ((1:ℕ):ℝ) * mag (par v) (7) ≤ mag (par v) 1
      simpa [mag_one,a7] using hu 3 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (11) ≤ mag (par v) 1
      simpa [mag_one,a11] using hu 4 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (13) ≤ mag (par v) 1
      simpa [mag_one,a13] using hu 5 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (19) ≤ mag (par v) 1
      simpa [mag_one,a19] using hu 7 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (23) ≤ mag (par v) 1
      simpa [mag_one,a23] using hu 8 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (29) ≤ mag (par v) 1
      simpa [mag_one,a29] using hu 9 (by decide)
    · change ((2:ℕ):ℝ) * mag (par v) (31) ≤ mag (par v) 1
      rw [mag_one,a31]; push_cast; linarith only [hs]
    · change ((1:ℕ):ℝ) * mag (par v) (37) ≤ mag (par v) 1
      simpa [mag_one,a37] using hu 11 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (41) ≤ mag (par v) 1
      simpa [mag_one,a41] using hu 12 (by decide)
    · change ((1:ℕ):ℝ) * mag (par v) (43) ≤ mag (par v) 1
      simpa [mag_one,a43] using hu 13 (by decide)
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
    · change ((1:ℕ):ℝ) * mag (par v) (53*53) ≤ mag (par v) (43)
      rw [mag_mul,a53,a43,Nat.cast_one,one_mul,← sq]
      exact hsq13
    · change ((1:ℕ):ℝ) * mag (par v) (31*31) ≤ mag (par v) (23*29)
      rw [mag_mul,mag_mul,a31,a23,a29,Nat.cast_one,one_mul,← sq,he]
      exact le_add_of_nonneg_left (hp 16)
    · change ((1:ℕ):ℝ) * mag (par v) (53*53) ≤ mag (par v) (43*47)
      rw [mag_mul,mag_mul,a53,a43,a47,Nat.cast_one,one_mul,← sq,hf]
      exact le_add_of_nonneg_left (hp 17)

lemma a71 (v : Fin 18 → ℝ) : mag (par v) 71 = 1 + v 0 * (v 0 * v 1) + v 0 * (v 0 * v 4) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a73 (v : Fin 18 → ℝ) : mag (par v) 73 = 1 + v 0 * (v 0 * v 4) + v 0 * (v 0 * v 5) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a79 (v : Fin 18 → ℝ) : mag (par v) 79 = 1 + v 0 * (v 0 * v 2) + v 0 * (v 0 * v 8) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a83 (v : Fin 18 → ℝ) : mag (par v) 83 = 1 + v 0 * (v 0 * v 6) + v 0 * (v 0 * v 13) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a89 (v : Fin 18 → ℝ) : mag (par v) 89 = 1 + v 0 * (v 0 * v 9) + v 0 * (v 0 * v 11) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a97 (v : Fin 18 → ℝ) : mag (par v) 97 = 1 + v 0 * (v 0 * v 11) + v 0 * (v 0 * v 12) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma a101 (v : Fin 18 → ℝ) : mag (par v) 101 = 1 + v 0 * (v 0 * v 12) + v 0 * (v 0 * v 14) := by
  rw [mag_prime _ _ (by decide) (by decide)]
  rfl

lemma diagonal_law (v : Fin 18 → ℝ) : law (par v) := by
  intro d
  unfold diag
  split
  · simp only [cost,mag_one,a71,e12,e44,add_zero,add_assoc]
  · simp only [cost,mag_one,a73,e44,e52,add_zero,add_assoc]
  · simp only [cost,mag_one,a79,e20,e92,add_zero,add_assoc]
  · simp only [cost,mag_one,a83,e68,e172,add_zero,add_assoc]
  · simp only [cost,mag_one,a89,e116,e148,add_zero,add_assoc]
  · simp only [cost,mag_one,a97,e148,e164,add_zero,add_assoc]
  · simp only [cost,mag_one,a101,e164,e188,add_zero,add_assoc]
  · simp [cost]

end StraightFive

namespace StraightFive
open Matrix
open scoped Matrix

def originalMatrix (v : Fin 18 → ℝ) (φ : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I
  let x:=I*(v 0:ℂ)
  let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ)
  let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I)
  let p i j s:=d i*E j s
  !![1,x,0,0,0,0,0,x,0,x,0,0;
    x,1,x,0,0,x,0,0,0,0,0,0;
    0,x,1,x,0,0,0,0,0,0,x,0;
    0,0,x,1,x,0,x,0,0,0,0,0;
    0,0,0,x,1,0,0,0,x,0,0,x;
    0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(I*(p 3 0 (1))),0,0,0,0;
    0,0,0,x,0,p 4 1 (-1),1+d 4+d 5,0,-(I*(p 7 2 (1))),0,0,0;
    x,0,0,0,0,-(I*(p 3 0 (-1))),0,1+d 2+d 8,0,-(p 10 3 (1)),0,0;
    0,0,0,0,x,0,-(I*(p 7 2 (-1))),0,1+d 6+d 13,0,0,-(p 15 6 (1));
    x,0,0,0,0,0,0,-(p 10 3 (-1)),0,1+d 9+d 11,p 11 4 (1),0;
    0,0,x,0,0,0,0,0,0,p 11 4 (-1),1+d 11+d 12,p 12 5 (1);
    0,0,0,0,x,0,0,0,-(p 15 6 (-1)),0,p 12 5 (-1),1+d 12+d 14])
  M φ

def lhs : Fin 12 → ℂ := ![1,Complex.I,1,Complex.I,1,1,1,Complex.I,Complex.I,Complex.I,Complex.I,Complex.I]
def rhs : Fin 12 → ℂ := ![1,(-Complex.I),1,(-Complex.I),1,1,1,(-Complex.I),(-Complex.I),(-Complex.I),(-Complex.I),(-Complex.I)]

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
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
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
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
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
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I*(v 0:ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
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
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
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
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨2,0⟩,1⟩] = 1*(((((v 0)^2*v 4:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e44,z3] <;> ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨28,⟨1,0⟩,-1⟩] = 1*((-(Complex.I*((((v 0)^2*v 3:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 0:ℝ):ℂ)*Complex.I))))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e28,z2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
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
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I*(v 0:ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨44,⟨0,2⟩,1⟩] = 1*(((((v 0)^2*v 4:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e44,z3] <;> ring_nf
  · change entryVal (par v) (phaseAt θ) [⟨73,⟨0,0⟩,1⟩] = 1*((1 + (((v 0)^2*v 4:ℝ):ℂ) + (((v 0)^2*v 5:ℝ):ℂ))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,a73] <;> ring_nf
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨4,0⟩,-1⟩] = 1*((-(Complex.I*((((v 0)^2*v 7:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I))))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e76,z5] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨79,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 2:ℝ):ℂ) + (((v 0)^2*v 8:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a79] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨6,0⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 10:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e124,z7] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change entryVal (par v) (phaseAt θ) [⟨76,⟨0,4⟩,1⟩] = Complex.I*((-(Complex.I*((((v 0)^2*v 7:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I))))*1)
    norm_num [entryVal,eval,wave,ang,arg_one,e76,z5] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨83,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 6:ℝ):ℂ) + (((v 0)^2*v 13:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a83] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨212,⟨16,0⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 15:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e212,z17] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨124,⟨0,6⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 10:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e124,z7] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨89,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 9:ℝ):ℂ) + (((v 0)^2*v 11:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a89] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨10,0⟩,1⟩] = Complex.I*(((((v 0)^2*v 11:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e148,z11] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨148,⟨0,10⟩,1⟩] = Complex.I*(((((v 0)^2*v 11:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e148,z11] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨97,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 11:ℝ):ℂ) + (((v 0)^2*v 12:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a97] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨164,⟨12,0⟩,1⟩] = Complex.I*(((((v 0)^2*v 12:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e164,z13] <;> ring_nf <;> simp [Complex.I_sq]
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
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨212,⟨0,16⟩,-1⟩] = Complex.I*((-((((v 0)^2*v 15:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I)))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e212,z17] <;> ring_nf <;> simp [Complex.I_sq]
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨164,⟨0,12⟩,1⟩] = Complex.I*(((((v 0)^2*v 12:ℝ):ℂ)*Complex.exp (((((-1:ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,e164,z13] <;> ring_nf <;> simp [Complex.I_sq]
  · change entryVal (par v) (phaseAt θ) [⟨101,⟨0,0⟩,1⟩] = Complex.I*((1 + (((v 0)^2*v 12:ℝ):ℂ) + (((v 0)^2*v 14:ℝ):ℂ))*(-Complex.I))
    norm_num [entryVal,eval,wave,ang,arg_one,a101] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma determinant (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) :
    value (par v) (phaseAt θ) target = (originalMatrix v θ).det := by
  rw [target,value_det,entries,det_mul,det_mul,mul_left_comm]
  have h := congrArg Matrix.det inverse
  rw [det_mul,det_one] at h
  rw [h,mul_one]

end StraightFive

open StraightFive

def PathComponent : Prop :=
  ∀ (v : Fin 18 → ℝ) (φ : Fin 7 → ℝ),
  (∀ i, 0 ≤ v i) →
  (∀ z ∈ ({(1,3),(2,3),(5,7),(6,7),(8,10),(9,10),(13,15),(14,15)} : Finset (Fin 18 × Fin 18)), (v z.2)^2 ≤ v z.1) →
  (∀ i, i ≠ 0 → v i ≤ if i ∈ ({10,15} : Finset (Fin 18)) then 1/2 else 1) →
  v 8 * v 9 = v 16 + (v 10)^2 →
  v 13 * v 14 = v 17 + (v 15)^2 →
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I
  let x:=I*(v 0:ℂ)
  let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ)
  let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I)
  let p i j s:=d i*E j s
  !![1,x,0,0,0,0,0,x,0,x,0,0;
    x,1,x,0,0,x,0,0,0,0,0,0;
    0,x,1,x,0,0,0,0,0,0,x,0;
    0,0,x,1,x,0,x,0,0,0,0,0;
    0,0,0,x,1,0,0,0,x,0,0,x;
    0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(I*(p 3 0 (1))),0,0,0,0;
    0,0,0,x,0,p 4 1 (-1),1+d 4+d 5,0,-(I*(p 7 2 (1))),0,0,0;
    x,0,0,0,0,-(I*(p 3 0 (-1))),0,1+d 2+d 8,0,-(p 10 3 (1)),0,0;
    0,0,0,0,x,0,-(I*(p 7 2 (-1))),0,1+d 6+d 13,0,0,-(p 15 6 (1));
    x,0,0,0,0,0,0,-(p 10 3 (-1)),0,1+d 9+d 11,p 11 4 (1),0;
    0,0,x,0,0,0,0,0,0,p 11 4 (-1),1+d 11+d 12,p 12 5 (1);
    0,0,0,0,x,0,0,0,-(p 15 6 (-1)),0,p 12 5 (-1),1+d 12+d 14])
  (M φ).det.re ≤ (M 0).det.re

theorem path_solution : PathComponent := by
  intro v φ hp hs hcap he hf
  have hu (i : Fin 18) (hi : i ≠ 0) : v i ≤ 1 := by
    refine le_trans (hcap i hi) ?_
    split <;> norm_num
  have h10 : v 10 ≤ 1/2 := by
    simpa using hcap 10 (by decide)
  have h15 : v 15 ≤ 1/2 := by
    simpa using hcap 15 (by decide)
  have hv := admissible v hp hu h10 h15
    (hs (1,3) (by decide)) (hs (2,3) (by decide))
    (hs (5,7) (by decide)) (hs (6,7) (by decide))
    (hs (8,10) (by decide)) (hs (9,10) (by decide))
    (hs (13,15) (by decide)) (hs (14,15) (by decide)) he hf
  have h := scalar hv (diagonal_law v) (phaseAt φ)
  rw [← phase_zero,determinant v φ,determinant v 0] at h
  exact h

end

end StraightDetProof

noncomputable section
namespace CompareStraight
open Matrix
open scoped Matrix

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
def target (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  M θ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
def labels : Equiv.Perm (Fin 12) where
  toFun := ![1,0,3,2,4,7,9,5,11,6,8,10]
  invFun := ![1,0,3,2,4,7,9,5,10,6,11,8]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

def slot : Fin 18 → Fin 18 := ![0,5,4,6,8,10,11,12,1,2,3,7,9,14,13,15,16,17]
def loads (v : Fin 18 → ℝ) (j : Fin 18) : ℝ := v (slot j)
def shift (φ : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![-φ 1,φ 3,φ 5,φ 0,φ 2,φ 4,-φ 6]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma shift_zero : shift 0 = 0 := by
  funext i
  fin_cases i <;> simp [shift]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma ent (v : Fin 18 → ℝ) (φ : Fin 7 → ℝ) :
    StraightDetProof.StraightFive.originalMatrix (loads v) (shift φ) =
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
  · rfl
  · rfl
  · change -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 1) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 1) : ℝ):ℂ)*Complex.I)))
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
  · change -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 1) : ℝ):ℂ)*Complex.I))) = -(Complex.I*((((v 0)^2 * v 6 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 1) : ℝ):ℂ)*Complex.I)))
    norm_num
  · rfl
  · change 1 + (((v 0)^2 * v 4 : ℝ) : ℂ) + (((v 0)^2 * v 1 : ℝ) : ℂ) = 1 + (((v 0)^2 * v 1 : ℝ) : ℂ) + (((v 0)^2 * v 4 : ℝ) : ℂ)
    exact add_right_comm _ _ _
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
  · change -((((v 0)^2 * v 15 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(-φ 6) : ℝ):ℂ)*Complex.I)) = -((((v 0)^2 * v 15 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(φ 6) : ℝ):ℂ)*Complex.I))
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
  · change -((((v 0)^2 * v 15 : ℝ) : ℂ)*Complex.exp (((((-1:ℤ):ℝ)*(-φ 6) : ℝ):ℂ)*Complex.I)) = -((((v 0)^2 * v 15 : ℝ) : ℂ)*Complex.exp (((((1:ℤ):ℝ)*(φ 6) : ℝ):ℂ)*Complex.I))
    norm_num
  · rfl
  · rfl
  · rfl

lemma align (v : Fin 18 → ℝ) (φ : Fin 7 → ℝ) :
    (StraightDetProof.StraightFive.originalMatrix (loads v) (shift φ)).det = (target v φ).det := by
  rw [ent, det_submatrix_equiv_self]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem moved :
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=15 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 16+(v 3)^2→v 13*v 14=v 17+(v 15)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0;(M φ).det.re≤(M 0).det.re := by
  intro v φ hp hs hc he hf
  have hdiv (i : Fin 18) (h : i ≠ 0) : v i ≤ 1 := by
    refine le_trans (hc i h) ?_
    split <;> norm_num
  have pos : ∀ i, 0 ≤ loads v i := fun i => hp _
  have sq : ∀ z ∈ ({(1,3),(2,3),(5,7),(6,7),(8,10),(9,10),(13,15),(14,15)} : Finset (Fin 18 × Fin 18)), (loads v z.2)^2 ≤ loads v z.1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hs (5,6) (by decide)
    · exact hs (4,6) (by decide)
    · exact hs (10,12) (by decide)
    · exact hs (11,12) (by decide)
    · exact hs (1,3) (by decide)
    · exact hs (2,3) (by decide)
    · exact hs (14,15) (by decide)
    · exact hs (13,15) (by decide)
  have bounds : ∀ i, i ≠ 0 → loads v i ≤ if i ∈ ({10,15} : Finset (Fin 18)) then 1/2 else 1 := by
    intro i hi
    split
    · rename_i hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · change v 3 ≤ 1/2
        have h := hc 3 (by decide)
        norm_num at h
        exact h
      · change v 15 ≤ 1/2
        have h := hc 15 (by decide)
        norm_num at h
        exact h
    · have nz : ∀ i : Fin 18, i ≠ 0 → slot i ≠ 0 := by decide
      exact hdiv _ (nz i hi)
  have e0 : loads v 8 * loads v 9 = loads v 16 + (loads v 10)^2 := by
    change v 1 * v 2 = v 16 + (v 3)^2
    exact he
  have e1 : loads v 13 * loads v 14 = loads v 17 + (loads v 15)^2 := by
    change v 14 * v 13 = v 17 + (v 15)^2
    rw [mul_comm]; exact hf
  have h := StraightDetProof.path_solution (loads v) (shift φ) pos sq bounds e0 e1
  change (StraightDetProof.StraightFive.originalMatrix (loads v) (shift φ)).det.re ≤
    (StraightDetProof.StraightFive.originalMatrix (loads v) 0).det.re at h
  rw [← shift_zero, align, align] at h
  exact h

end CompareStraight
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := CompareStraight.moved
