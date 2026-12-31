import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/- The original attribution follows. The module name keeps each proof separate. -/
namespace ClusterBaseC

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1
-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- Credit: @damred (weighted geometry and elimination of small components)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78200143bb8699ca0e429bc10816680c728a3820/proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78200143bb8699ca0e429bc10816680c728a3820/proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.lean
-- Source: https://github.com/bigdog69-lab/open-math-agents/commit/398e16f62944aa135d31fe44a80a14882f472c6c
/-!
# Weighted comparison when no simple four-center path occurs

A component with a center of degree three must be a closed star.
If no such center remains, every path on three distinct centers is
itself closed. The proof works for any number of these components,
with the original edge and vertex weights on the smaller regions.

The three-center phase estimate below uses the eight-vertex matrix
before the central block is eliminated. The real determinant gap has
361 signed coefficients after removing the three products of diagonal
loads. Twelve angle splittings and seventeen arithmetic-geometric mean
inequalities, with seven direct comparisons, cover its eleven negative
coefficients. The exact expansion and every comparison are checked in
Lean. The Schur identity cancels the positive factor 1 + 2 t^2.
For a four-center star we use our seven-vertex bordered determinant
argument. Neither phase estimate requires division by an edge weight.

The two first sources supply the lattice, sector arguments and
induction on the number of cells (Git blobs
38c8b47a1810f38e2f13ef4d4a46d6d2f85d5f2f and
1184d4882fa0db50b07b066cbe9a123797182a92). Names of common lemmas
follow the first file, including its numbered abbreviations. The
three-center determinant calculation replaces the expanded Fourier
calculation. The star comparison and the assembly use the scalar
proof in the third source. We thank @mrjohnson27 for earlier
reductions. Earlier credits follow.

Credit: @nlhoahiep (problem), the merged reduction authors, @SirMacke's
public alternate source for identifying the earlier Lieb–Loss result and
two elementary Hermitian connection lemmas, @yhay81 for the previously
merged four-cell analytic framework, @damred (geometry and earlier comparison proofs).
The genuine merged catacondensed proof da5a685f45c503ac9cbaecb17279c101bb1cbfee
supplies explicitly credited triangular-grid and finite Coulson helpers.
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

/- Each nonempty entry in the first row gives one or more smaller
   determinant expansions. We compare every coefficient of each branch
   in Lean before merging the branches. Each integer in a list decodes
   to a monomial index, two phase indices and a signed coefficient. -/
def readTerm (x : ℕ) : Term :=
  ⟨x / 8796093022208, ⟨x / 134217728 % 65536,x / 2048 % 65536⟩, (x % 2048 : ℕ) - (1024 : ℤ)⟩
def rowsEqual : List Term → List Term → Bool
  | [], [] => true
  | x::xs, y::ys =>
    (matchKey x y && x.c == y.c) && rowsEqual xs ys
  | _, _ => false
lemma same_rows {xs ys : List Term} (h : rowsEqual xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [rowsEqual]
  | cons x xs ih =>
    cases ys with
    | nil => simp [rowsEqual] at h
    | cons y ys =>
      rcases x with ⟨m,⟨p,q⟩,c⟩
      rcases y with ⟨r,⟨a,b⟩,d⟩
      simp only [rowsEqual,matchKey,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hl⟩ := h
      rw [ih hl]

lemma joinParts {x y : Expr} {u v : List Term}
    (hx : tabulate x factor = u) (hy : tabulate y factor = v) :
    tabulate (.add x y) factor = meld u v := by
  rw [tabulate,hx,hy]

lemma emptyPart : tabulate .empty factor = [] := rfl

def rowExpr (j : Fin 7) (e : Term) : Expr :=
  .scale e (.scale (weight j.val) (unfoldDet 6 (fun r s => starTable r.succ (j.succAbove s))))

def r0p0 : Expr := rowExpr 0 ⟨1,⟨0,0⟩,1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p0r0 : List Term := List.map readTerm
  [809241094915096,1020348132754456,1618481652958328,2040694923330680,2181431337944088,
   2603644339880984,3236962769044600,4081388504482936,4362862407451696,5207287874454552,
   6473925001217024,8092406117303320,8162775666787328,8725724546466816,10203469247939608,
   10414574943601664,12947849465562112,14284856410244120,16184811697734752,16325549991396352,
   17451448824497152,20406937153700960,20829149081895936,21040255045993496,22447630734853144,
   26036436151043096,27514179510338584,28569711478309984,32369622858597424,36451010289337368,
   40813872965223472,42080509555115104,44895260127528032,47991483797603352,50172915135546392,
   52072871496778752,55028358483805280,56717208075633688,57139421614441544,59883801832064024,
   63261502357898288,64739245180322816,66357726296409112,72902019773367320,74168656631694360,
   75505663844811800,81627744588268544,84161018573358152,88523880980808728,89790518912877640,
   93871906075190296,93871911980762136,95982967326770224,100345829734220896,100345831076398104,
   104145742188250112,110056716430738504,113434415882830872,114278841886704640,119767603127256160,
   119767607153787928,126523003373618368,132715452055946336,142848552022836248,145804038741427200,
   148337312994952216,151011326347445344,151011335205815320,161425899411997744,161425899948868656,
   168322036609844224,177047761156310040,178877347968058392,179581036483576832,187743810808194096,
   187743816713765936,191965934385103872,200691658931569712,200691660273746992,210402545628087320,
   213498770640339992,220113432324604928,224476295268926488,226868831497225216,239535205717640264,
   239535209744172056,253046005405058168,253046005405062168,253046008357848088,265430903575020616,
   275141790271538200,285697102703494216,296674625721467904,302022651352712264,302022660211082264,
   314266812839625752,322851798555558984,322851799092429848,322851800971478040,354095521507312640,
   357754695667680280,364510095645606936,375487620274201600,375487626179773440,401383317326267392,
   401383318668444672,420805090719302728,426997540475372568,448952589195674696,479070410898408448,
   479070414924940288,506092009467937792,506092009467941888,506092012420727808,530861806613169152,
   550283580006204488,571394204064810008,598838013488792600,604045301363246080,604045310221616128,
   628533624337073224,632615011499377688,645703596842681344,645703597379552256,645703599258600448,
   663577258132243480,715368653847004184,715509391066924032,729020190485906432,755056626368513048,
   841610180901733400,853995080145437696,885238802560320536,885661015562257432,897905177049170968,
   938719048672224280,938719054577796120,1057079276379046936,1100567159475536920,1197676026440713288,
   1197676030467245080,1239334323262325784,1247778572026774552,1257067247331968024,1265230021656577096,
   1304495780102407192,1327154515727615048,1391753023688016944,1430737307157136456,1510113251394847816,
   1510113260253217816,1614258992240919576,1631710440260109336,1705879096891802648,1725300870284837912,
   1770477604315333632,1771322029782336584,1877438096002262040,1877438101907833880,1928385065713140760,
   2036049244573402136,2114158551415915592,2114158560274285592,2134987699155633176,2159053810201265128,
   2259962588815164440,2395352052344554520,2395352056371086336,2478668645719344152,2495557143785112600,
   2530460041970975768,2608991559667942472,2608991561010119704,2654309030918358040,2722285237793981416,
   2783506046033855632,2861474613777400856,2988982778495763480,3020226501447517208,3020226510305887232,
   3142668116316652568,3228517983676531712,3263420880251782168,3411758193246733384,3411758194588910616,
   3450601740032803912,3542644058222494744,3551369781426783256,3712795680838779928,3856770131157844992,
   3922213064316814336,3935301649660118040,4072098488609932360,4072098492636464152,4114178997628175384,
   4197073378001028120,4228317101489652760,4228317110348022808,4269975397505958912,4318107619060351928,
   4519925176825021440,4650811040458605592,4681351076505453616,4910471706742621208,5217983118799012888,
   5217983120141190168,5444570475051090872,5488480571149517872,5488480571686388784,5567012090725532720,
   5567012090725536792,5567012093678322712,5820058094788420632,5820058100693992472,5977965556186219544,
   6285336231291126832,6823516385956594712,6823516387298771992,6901203479528735768,6946521001781888024,
   7102739562585130008,7153686533638194200,7338334118091949032,7425591361140687944,7425591362482865176,
   7425591365167219736,7425591374562460648,7844426127291450368,7870603299051799576,8144196976682992664,
   8144196980709524504,8228357994719478856,8228357996061656088,8394146755733619736,8636215236778525672,
   9301622080648774656,9362702151668728976,9362702160527098928,9820943412948370504,9820943416974902296,
   10008405747706102784,10570792751710864408,10889140949565309928,10976961142030599192,10976961142567470104,
   10976961144446518296,11640116188234654744,11640116188771537944,11640116194140226584,11640116208904176664,
   11945516536891966464,12393343225375491096,13236923730040456240,13236923730577327152,13893041952024167448,
   13917530224800564248,14307373066739516464,14676668235915461632,14851182721744503832,14851182723086681112,
   14851182725771035648,14851182735166276608,15688852253240722432,16456715988902085656,16456715990244262936,
   17253008698016531480,18725404301995279408,18725404301995283480,18725404304948069400,18725404310853649432,
   18725404331523179544,19484542314183918616,19641886825359868952,19641886829386400792,20016811494606898176,
   20360492440902173720,21141585502079550512,21141585510937920536,21590538089933046760,23891033073515496448,
   26473847459812475928,26473847460349346840,26473847462228395032,27222852373107966952,27835060448258950192,
   29889827777709868056,34506017395496191024,38969084627025658928,40720984881267475504,40720984885294007320,
   42424471440051930136,43181076178523915216,44352856505765069848,46813510752974930968,49104717062594364440,
   54445704745679061968,54884805709616120856,65538915053628032024,69465209553962402840,76838727993140446232,
   86288687386784171008,88705713010993267760,88705713012335445016,93627021504607683632,93627021513466053656,
   98209434124651856944,98209434128678388760,102317842884452156440,106968653924910760984,120746572559652226072,
   126235053130801742872,131077830105913885744,131077830114772255768,132369237298525504536,133861336150605562856,
   142700494843176551448,161443350592385713128,168781684710477661160,172577374772226163712,185316932217613583384,
   213937307849284650032,213937307850626827288,252470106261066613808,252470106262408791064,252470106265093145624,
   252470106274488386536,267722672299868947408,290243766661465244672,291212322055252870168,304449245785293325336,
   337563369420418450384,337563369421760627688,340285795395432350720,344160016974340949016,406147562245468455936,
   430684298966560932888,430684299069908583400,543036724719208367080,580487533321588311040,580487533330446681088,
   608898491570049778736,608898491571391955992,608898491574076310552,608898491583471551464,820689271246670529536,
   979532356003397895168]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r0p0_eq : tabulate r0p0 factor = p0r0 :=
  same_rows (by decide +kernel)

def r0p1 : Expr := rowExpr 0 ⟨2,⟨0,0⟩,1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p0r1 : List Term := List.map readTerm
  [1618481652958232,2040694923330584,3236962769044600,4081388504482936,4362862407451672,
   5207287874454552,6473925001217144,8162775666787448,8725724546466864,10414574943601688,
   12947849465562112,16184811697734680,16325549991396352,17451448824497152,20406937153700888,
   20829149081895936,25895698394252288,28569711478309912,32369622858597472,32651098640614400,
   34902897380557824,40813872965223520,41658297358484480,42080509555115032,44895260127527960,
   52072871496778776,55028358483805208,57139421614441568,64739245180322864,72902019773367320,
   81627744588268592,84161018573358176,89790518912877664,95982967326770200,100345829734220824,
   104145742188250112,110056716430738528,113434415882830872,114278841886704712,119767603127256088,
   126523003373618224,129478489823773696,132715452055946264,145804038741427224,148337312994952216,
   151011326347445272,163255487834358784,168322036609844296,177047761156310040,179581036483576904,
   187743810808194072,187743816713765912,191965934385103920,200691658931569760,200691660273746968,
   208291483571192832,220113432324605000,226868831497225240,228557682431230976,239535205717640288,
   239535209744172056,253046005405058240,265430903575020640,285697102703494168,291608076677547008,
   296674625721467928,302022651352712288,302022660211082264,322851798555558960,322851799092429872,
   336644072682816512,354095521507312664,357754695667680280,359162071624975360,375487620274201648,
   375487626179773488,383931868501771264,401383317326267440,401383318668444720,420805090719302680,
   426997540475372568,440226864112337920,448952589195674648,453737662726013952,479070410898408520,
   479070414924940312,506092009467937912,506092009467941912,506092012420727832,530861806613169224,
   550283580006204440,571394204064810056,593349251174499328,604045301363246152,604045310221616152,
   628533624337073176,645703596842681416,645703597379552280,645703599258600472,708191042209317888,
   715509391066924056,729020190485906456,750975239206216704,750975245111788544,802766634115662848,
   802766635457840128,841610180901733448,853995080145437720,897905177049171016,958140821259944960,
   958140825286476800,1012184017593697280,1012184017593701376,1012184020546487296,1061723612689466368,
   1100567159475536968,1142788406787441688,1197676026440713240,1208090601384313856,1208090610242683904,
   1257067247331968072,1265230021656577048,1291407193416926208,1291407193953797120,1291407195832845312,
   1327154515727615000,1430737307157136408,1431018781865411584,1458040380166505472,1510113251394847768,
   1683220361266594840,1707990159485568000,1770477604315333656,1771322029782336536,1795810352756163608,
   1877438096002262040,1877438101907833880,2114158551415915544,2201134318414201880,2395352052344554568,
   2395352056371086360,2478668645719344152,2495557143785112600,2514134493321757720,2530460041970975816,
   2608991559667942424,2654309030918358088,2783506046033855536,2861474613777400904,3020226501447517256,
   3020226510305887256,3228517983676531736,3263420880251782168,3411758193246733336,3450601740032803864,
   3540955207825359872,3542644058222494792,3754876190662337560,3754876196567909400,3856770131157845016,
   4072098488609932312,4228317101489652808,4228317110348022808,4269975397505958936,4318107619060351976,
   4519925176825021464,4790704104152237080,4790704108178768896,4957337290633380888,4991114287301788696,
   5060920082599773208,5217983118799012936,5217983120141190168,5308618061299844120,5444570475051090920,
   5567012090725532816,5722949227017929752,5977965556186219544,6040453001552856088,6040453010411226112,
   6285336231291126808,6457035966547756032,6526841760235127832,6823516385956594760,6823516387298771992,
   6901203479528735816,7085288115102811160,7102739562585130008,7425591361140687896,7713540262047253504,
   7844426127291450368,7870603299051799576,8144196976682992712,8144196980709524504,8228357994719478808,
   8394146755733619736,8456634201637127192,8456634210495497240,8539950794206610432,8636215236778525624,
   9039850352844735488,9301622080648774680,9362702151668728880,9820943412948370456,10435966237061153816,
   10435966238403331096,10889140949565309880,10976961142030599216,10976961142567470128,11134024180108887088,
   11134024180108891160,11134024183061677080,11640116188234654744,11640116194140226584,11955931111567131672,
   12570672461240075312,13647032771376317464,13647032772718494744,13802406958520599576,13893041952024167448,
   14205479124901823512,14307373066739516440,14676668235915461608,14851182721744503880,14851182723086681112,
   14851182725771035672,14851182735166276584,15688852253240722432,15741206597835162648,16288393952829113368,
   16288393956855645208,16456715988902085704,16456715990244262936,16788293511198802968,17272430472214873064,
   18603244161029112832,18725404301995279504,18725404310853649456,19641886825359869000,19641886829386400792,
   20016811494606898176,21141585502079550488,21778281898593747944,21953922283792761880,21953922284329632792,
   21953922286208680984,23280232375127122968,23280232375664006168,23280232381032694808,23280232395796644888,
   23891033073515496448,24786686449945674776,26473847459812475952,26473847460349346864,27786083852508726296,
   27835060448258950168,28614746132942160944,29353336471562486784,29702365442952135704,29702365444294312984,
   29702365446978667520,29702365456373908480,31377704505139266560,32913431977267299352,32913431978609476632,
   34506017395496191000,37450808602648380464,37450808602648384536,37450808605601170456,37450808611506750488,
   37450808632176280600,38969084627025658904,39283773650182865944,39283773654209397784,40033622988408488960,
   40720984881267475480,42283171002816922672,42283171011675292696,43181076178523915240,47782066146762556416,
   52947694919356515352,52947694919893386264,52947694921772434456,54445704745679061992,55670120895175722032,
   59779655554614428696,69012034790455510064,77938169252709139504,81441969761998079024,81441969766024610840,
   84848942879835423768,86362152355705652176,88705713010993267736,93627021504607683608,98209434124651856920,
   108891409490821252048,109769611418426934296,131077830105913885720,138930419056385197080,153677455985475585048,
   172577374772226163712,177411426021449663536,177411426022791840792,187254043007873188912,187254043016731558936,
   196418868248766841904,196418868252793373720,204635685768635876376,213937307849284650008,241493145119036015640,
   252470106261066613784,262155660210485593136,262155660219343963160,264738474596245701656,267722672299868947432,
   285400989686084666392,322886701184502989800,337563369420418450408,345154749543110149120,370633864434421859352,
   427874615698032428080,427874615699374605336,504940212521596355632,504940212522938532888,504940212525622887448,
   504940212535018128360,535445344598395716560,580487533321588311040,582424644110237303832,608898491570049778712,
   675126738840300028880,675126738841642206184,680571590790059394048,688320033948413461528,812295124490668475392,
   861368597881582257176,861368597984929907688,1086073449438148297704,1160975066641834443776,1160975066650692813824,
   1217796983139562685488,1217796983140904862744,1217796983143589217304,1217796983152984458216,1641378542492535751680,
   1959064712006527353856]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r0p1_eq : tabulate r0p1 factor = p0r1 :=
  same_rows (by decide +kernel)

def r0p2 : Expr := rowExpr 0 ⟨6,⟨0,0⟩,1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p0r2 : List Term := List.map readTerm
  [4855443885130776,6122082085635096,9710887233389688,12244162829091960,13088586685482008,
   15621862012748824,19421773929907320,24488324316005496,26177173102527536,31243723220190232,
   38843547322942464,48554434019460120,48976647289832448,52354345936618496,61220808776746008,
   62487445635073024,77687094109012992,85709131750573080,97108867502048352,97953293237486592,
   104708691604800512,122441616211313760,124974890464838656,126241527591601176,134685777698227224,
   156218612879721496,165085074377671704,171418262158967904,194217734467224624,218706057709487128,
   244883231080449072,252483054646330464,269371554054276192,287948901443437592,301037488128918552,
   312437224954135552,330170148218471520,340303247111619608,342836522975757384,359302808308024344,
   379569007436497968,388435468397577216,398146355094094872,437412114613666840,445011938447983640,
   453033976357979160,489766460818719744,504966108755788872,531143281858315288,538743106766373960,
   563231429740209176,563231435645781016,575897802618438704,602074975720965216,602074977063142424,
   624874449102963712,660340295900070984,680606493954802712,685673044609336320,718605616079176800,
   718605620105708568,759138013530817728,796292709651317856,857091305426125848,874824228422026240,
   890023876627530776,906067951373780064,906067960232150040,968555395129803824,968555395666674736,
   1009932216974705664,1062286562911323160,1073264086466167832,1077486212190569472,1126462858138231856,
   1126462864043803696,1151795604968440832,1204149950905058352,1204149952247235632,1262415271084164120,
   1280992619815502872,1320680591263269888,1346857764902667288,1361212987641168896,1437211231621481544,
   1437211235648013336,1518276025719456888,1518276025719460888,1518276028672246808,1592585418765763656,
   1650850738944869400,1714182609510073416,1780047752986625024,1812135901405381704,1812135910263751704,
   1885600870326862872,1937110789991171144,1937110790528042008,1937110792407090200,2124573125017338880,
   2146528172663899160,2187060569847104536,2252925714934277120,2252925720839848960,2408299901273244672,
   2408299902615421952,2524830541631456328,2561985238825698328,2693715528463156296,2874422462706091008,
   2874422466732622848,3036552050096735232,3036552050096739328,3036552053049525248,3185170836994655232,
   3301701477352866888,3428365217677968408,3593028078248395800,3624271801468584960,3624271810326955008,
   3771201739311547464,3795690062285374488,3874221579713905664,3874221580250776576,3874221582129824768,
   3981463546109101080,4292211920397665304,4293056345059361792,4374121138888901632,4530339751500186648,
   5049661082726040600,5123970476846089216,5311432811335386136,5313966086662652952,5387431055584134168,
   5632314285322413080,5632314291227984920,6342475651563389976,6603402954168861720,7186056155959919688,
   7186056159986451480,7436005935547417624,7486671430818464792,7542403477280916504,7591380123228570696,
   7826974677930083352,7962927091681330248,8350518135417209904,8584423840258458696,9060679501658195016,
   9060679510516565016,9685553949418980376,9790262640218473496,10235274578666456088,10351805219024667672,
   10622865621865464832,10627932171983127624,11264628569302639640,11264628575208211480,11570310392936662040,
   12216295464756053016,12684951301784601672,12684951310642971672,12809926190907261976,12954322854496699368,
   13559775528864449560,14372112311382967320,14372112315409499136,14872011870289527832,14973342861368493080,
   15182760245114962968,15653949355323294792,15653949356665472024,15925854182825788440,16333711424079528936,
   16701036269492241552,17168847679980045336,17933896666948043800,18121359001974211608,18121359010832581632,
   18856008691189023768,19371107898032653312,19580525280168510488,20470549156796040264,20470549158138217496,
   20703610437512463432,21255864342624076824,21308218687218517016,22276774082348319768,23140620785604887552,
   23533278379189994496,23611809896618525720,24432590928975234120,24432590933001765912,24685073983084692504,
   25182440266663986200,25369902602227024920,25369902611085394968,25619852381009216512,25908645707651220408,
   27119551056923591680,27904866241409451032,28088106452321829936,29462830237771367448,31307898710109717528,
   31307898711451894808,32667422847622185912,32930883425554924592,32930883426091795504,33402072537642304560,
   33402072537642308632,33402072540595094552,34920348562019591192,34920348567925163032,35867793333090780184,
   37712017381035869232,40941098313055208472,40941098314397385752,41407220874488054808,41679125752993285144,
   42616437374168597528,42922119199144805400,44030004707209511912,44553548164159767624,44553548165501944856,
   44553548168186299416,44553548177581540328,47066556757037810688,47223619792968614936,48865181857413596184,
   48865181861440128024,49370147965632513096,49370147966974690328,50364880533059535896,51817291413960262632,
   55809732482550465536,56176212903301481616,56176212912159851568,58925660475005862984,58925660479032394776,
   60050434482210079744,63424756503554294808,65334845694707500008,65861766850841412632,65861766851378283544,
   65861766853257331736,69840697122696995864,69840697123233879064,69840697128602567704,69840697143366517784,
   71673099220009616384,74360059348226409496,79421542378900554800,79421542379437425712,83358251454446961688,
   83505181342092493848,85844238397752738864,88060009414150587392,89107096327782663192,89107096329124840472,
   89107096331809195008,89107096341204435968,94133113512733443072,98740295930728154136,98740295932070331416,
   103518052185414829080,112352425805260784688,112352425805260788760,112352425808213574680,112352425814119154712,
   112352425834788684824,116907253878392620056,117851320949474853912,117851320953501385752,120100868963614852096,
   122162954642728682520,126849513005766411312,126849513014624781336,129543228532887389160,143346198439750796288,
   158843084757532673048,158843084758069543960,158843084759948592152,163337114235963442152,167010362682842809392,
   179338966662232671256,207036104370292786224,233814507755443061808,244325909284920493104,244325909288947024920,
   254546828638969398296,259086457064432600016,266117139031906059288,280881064511138694168,294628302372881826840,
   326674228471390012368,329308834253670188056,393233490315057300504,416791257066076374040,461032367954816140312,
   517732124313994134528,532234278063275246640,532234278064617423896,561762129020935210032,561762129029793580056,
   589256604745226781744,589256604749253313560,613907057305370756120,641811923546780206104,724479435356571173912,
   757410318782126097432,786466980628772422704,786466980637630792728,794215423787126490136,803168016896922485736,
   856202969057717126168,968660103552972096488,1012690108260181607400,1035464248626646090752,1111901593301654963224,
   1283623847093023540272,1283623847094365717528,1514820637563715322928,1514820637565057500184,1514820637567741854744,
   1514820637577137095656,1606336033792502793168,1741462599962080576512,1747273932330175038488,1826695474709075592216,
   2025380216519826342864,2025380216521168520168,2041714772368567567360,2064960101844703511576,2436885373471468553216,
   2584105793541667554328,2584105793645015204840,3258220348313908020200,3482925199922818974720,3482925199931677344768,
   3653390949417614312496,3653390949418956489752,3653390949421640844312,3653390949431036085224,4924135627475996640256,
   5877194136019045188608]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r0p2_eq : tabulate r0p2 factor = p0r2 :=
  same_rows (by decide +kernel)

def r0p3 : Expr := rowExpr 0 ⟨82,⟨0,0⟩,1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p0r3 : List Term := List.map readTerm
  [66357726296409112,83668438169420824,132715452055946360,167336874996663416,178877347968058392,
   213498770640339992,265430903575020664,334673748651148408,357754695667680304,426997540475372568,
   530861806613169152,663577258132243480,669347495960118272,715509391066924032,836684369614603288,
   853995080145437696,1061723612689466368,1171358116923573272,1327154515727615072,1338694990578058240,
   1431018781865411584,1673368737887028320,1707990159485568000,1725300870284837912,1840705611541513240,
   2134987699155633176,2256162676361135128,2342716232504968288,2654309030918358064,2988982778495763480,
   3346737474431878192,3450601740032803936,3681411221740848224,3935301649660118040,4114178997628175384,
   4269975397505958912,4512325352185398368,4650811040458605592,4685432463667758152,4910471706742621208,
   5187443084631213104,5308618061299844096,5441333512818918424,5977965556186219544,6081829822055580696,
   6191464326558123032,6693474947521577984,6901203479528735816,7258958175196415000,7362822442139518024,
   7697496189448496152,7697496195354067992,7870603299051799600,8228357994719478880,8228357996061656088,
   8539950794206610432,9024650703833924680,9301622080648774680,9370864925993337856,9820943412948370528,
   9820943416974902296,10374886167920248000,10882667025100964960,11713581157156127768,11955931111567131648,
   12163659643842724888,12382928651774067808,12382928660632437784,13236923730040456240,13236923730577327152,
   13802406958520599552,14517916349587522584,14667942511637431320,14725644882936857600,15394992377554805808,
   15394992383460377648,15741206597835162624,16456715988902085680,16456715990244262960,17253008698016531480,
   17506899127277978648,18049301407130977280,18407056103335527448,18603244161029112832,19641886825359869000,
   19641886829386400792,20749772334498317432,20749772334498321432,20749772337451107352,21765334049665057864,
   22561626758779503640,23427162312970077256,24327319287417013248,24765857302205957192,24765857311064327192,
   25769878544132867096,26473847459812475976,26473847460349346840,26473847462228395032,29035832698369737728,
   29335885023006426136,29889827777709868056,30789984753767425024,30789984759672996864,32913431977267299328,
   32913431978609476608,34506017395496191048,35013798253750649880,36814112205328876616,39283773650182865920,
   39283773654209397760,41499544667654456320,41499544667654460416,41499544670607246336,43530668098793243648,
   45123253517022135368,46854324624597976088,49104717062594364440,49531714603069735936,49531714611928105984,
   51539757086923555912,51874430834232525848,52947694919356515328,52947694919893386240,52947694921772434432,
   54413335123357336600,58660229571967714328,58671770045744415744,59779655554614428672,61914643253501625368,
   69012034790455510040,70027596506695992320,72589581744716383256,72624203167388664856,73628224409315574808,
   76974961882405282840,76974961888310854680,86680500554365404184,90246507033507398680,98209434124651856968,
   98209434128678388760,101625414442280813592,102317842884452156440,103079514172504933400,103748861667122873416,
   106968653924910760984,108826670246177801288,114123747833700942896,117320459143398556744,123829286505661072456,
   123829286514519442456,132369237298525504536,133800256079585608728,139882085901641188376,141474671319870080024,
   145179163488627459072,145248406333435151432,153949923763468379160,153949923769373951000,158127575366734185496,
   166956038011532346392,173361001107388630088,173361001116247000088,175068991265532019736,177042412327787299816,
   185316932217613583384,196418868248766841880,196418868252793373696,203250828883756319768,204635685768635876376,
   207497723332903568408,213937307849284650056,213937307850626827288,217653340491818730520,223227389455619851240,
   228247495666059707536,234640918286260241432,245096587771422704664,247658573009979966488,247658573018838336512,
   257698785429249066008,264738474596245701632,267600512158902780952,279764171802745504840,279764171804087682072,
   282949342639203288136,290496812665528124440,291212322055252870168,304449245785293325336,316255150733199934464,
   321621471165262332928,322694735250386322456,333912076022527820872,333912076026554352664,337362677762023752728,
   344160016974340949016,346722002213435081752,346722002222293451800,350137982530258732032,354084824654232421304,
   370633864434421859328,381366505295862301720,383870788164730750000,402658679909408310296,427874615698032428056,
   427874615699374605336,446454778910702830520,450055406812517106736,450055406813053977648,456494991330777236528,
   456494991330777240600,456494991333730026520,477244763663933383704,477244763669838955544,490193175542040101912,
   515397570857155953712,559528343604954137624,559528343606296314904,565898685277869704216,569614717971406521368,
   582424644110237303832,586602295714845295640,601743397661796467688,608898491570049778760,608898491571391955992,
   608898491574076310552,608898491583471551464,643242942329182487552,645389470500504208408,667824152044518769688,
   667824152048545301528,674725355523510633544,674725355524852810776,688320033948413461528,708169649307122664424,
   762733010591456166912,767741576328119321744,767741576336977691696,805317359818279748680,805317359822306280472,
   820689271246670529536,866805005531574436888,892909557820868789224,900110813624765776920,900110813625302647832,
   900110813627181696024,954489527326524580888,954489527327061464088,954489527332430152728,954489527347194102808,
   979532356003397895168,1016254144415560369176,1085427745841574052912,1085427745842110923824,1139229435891273434136,
   1141237478324929823768,1173204591429153719344,1203486795323324498944,1217796983139562685464,1217796983140904862744,
   1217796983143589217280,1217796983152984458240,1286485884657022796800,1349450711046484395032,1349450711047826572312,
   1414746713193868952600,1535483152654896464944,1535483152654896469016,1535483152657849254936,1535483152663754834968,
   1535483152684424365080,1597732469654364881944,1610634719636022625304,1610634719640049157144,1641378542492535751680,
   1669560380110491616280,1733610011061806695472,1733610011070665065496,1770424123265793393640,1959064712006527353856,
   2170855491682879669272,2170855491683416540184,2170855491685295588376,2232273894551366665192,2282474956648517469232,
   2450965877706979279896,2829493426387201033264,3195464939307387585584,3339120760220446360624,3339120760224472892440,
   3478806658062514914328,3540848246530244608976,3636934233429249098776,3838707881635227894808,4026586799089251255320,
   4464547789102196458448,4500554068123292009496,5374191034288782181400,5696147179250208736280,6300775695372286690328,
   7075672365607585580032,7273868466857961325616,7273868466859303502872,7677415763269113611312,7677415763277971981336,
   8053173598177965638704,8053173598181992170520,8390063116503333471256,8771429621799195771928,9901218949869739181080,
   10351274356682256286744,10748382068576222184496,10748382068585080554520,10854277458413861471256,10976629564240939713512,
   11701440577118733861912,13238354748553885123560,13840098146215681590248,14151344731213828981760,15195988441779083936792,
   17542859243597854671920,17542859243599196849176,20702548713363975701552,20702548713365317878808,20702548713368002233368,
   20702548713377397474280,21953259128480537248720,23799988866131433620480,23879410408508991996952,24964838154350566048792,
   27680196292430826308560,27680196292432168485864,27903435222360222860288,28221121391874214462488,33304100104106670031872,
   35316112511083288200216,35316112511186635850728,44529011426953342747624,47599977732261525062656,47599977732270383432704,
   49929676308700595225648,49929676308701937402904,49929676308704621757464,49929676308714016998376,67296520242161753523200,
   80321653192256884048896]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r0p3_eq : tabulate r0p3 factor = p0r3 :=
  same_rows (by decide +kernel)

def r1p0 : Expr := rowExpr 1 ⟨2,⟨0,0⟩,1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p1r0 : List Term := List.map readTerm
  [668503203906572,1337006273594452,2674012412970128,3236962769044456,4081388504482792,
   4362862407451636,5348024691721264,5770238633182196,6473925001216952,8162775666787256,
   8725724546466792,9359043109848076,10414574943601640,10696049249223680,11540475655750632,
   12947849465562112,14707067667350540,16325549991396352,17381079946101772,17451448824497152,
   18718086085477448,20829149081895936,21392098364228608,22729104503604236,23080949700887552,
   25895698394252288,29414135200482376,32651098640614400,34762159757984840,34902897380557824,
   37436172036736096,41447190454862860,41658297358484480,45458208872989768,46161897791161344,
   49469227291116568,54817251848619020,57139421614441448,58828270266745952,61502282948152332,
   61502283619238924,69524319381750880,74872343939253272,77546357425966092,77546358902359052,
   80783319926572020,82894380775507016,84161018573358056,89790518912877544,90916417611760736,
   95982967326770164,98938454448014480,109634503563019336,110056716430738408,113434415882830836,
   114278841886704592,117656540399272984,123004565359430704,123004566030517296,126945216107119604,
   139048638629282840,145804038741427176,148337312994952180,149744687744287744,150026164197393396,
   155092713509751856,155092714986144816,161566638242530292,165788761416795232,168322036609844176,
   179581036483576784,181832835089302552,191965934385103848,197876908761810112,197876909432900620,
   197876910372422668,200691660273746932,205898945598063628,219269006991819872,220113432324604880,
   226868831497225204,228557682431230976,235313080664327168,239535205717640168,243335117500580876,
   246009130181987352,246009130853073944,253046005405058024,253890430603625460,265430903575020520,
   278097277124346880,291608076677547008,296674625721467892,300052326784173032,302022651352712168,
   310185425677323288,310185427153716248,318207461305615372,322851798555558888,323133274874446848,
   331577522699371544,334673766367888372,336644072682816512,354095521507312616,357754695667680244,
   357754697009857524,357754700499518476,359162071624975360,363665670044386304,375487620274201576,
   375487626179773416,382383755995644940,383931868501771264,395753817389401136,395753818060491776,
   395753819000013824,401383318668444648,411797891061908540,426997541280678888,438538013849420824,
   440226864112337920,453737662726013952,479070410898408400,479070414924940264,486670234866943036,
   492018259827100672,492018260498187264,500040296260699148,506092009467937744,506092009467941876,
   506092012420727796,507780859596637184,530861806613169104,530861807686919156,530861814666232820,
   590956713738241036,593349251174499328,600104651957732352,604045301363246032,604045310221616104,
   620370850012466176,620370851488859136,636414922477012028,645703596842681308,645703597379552232,
   645703599258600436,663155045264524288,669347513676858344,692569180330787864,708191042209317888,
   715509391066924020,715509392409101300,715509395898762240,750975239206216704,750975245111788544,
   764767511857071164,767441524135822348,791507634644583424,791507635315674112,791507636255196160,
   802766635457840128,823595781989598256,853995080145437672,853995080950744028,853995091419726836,
   877076027564622848,911838187188388876,958140821259944960,958140825286476800,973340469599667260,
   1000080592387179580,1012184017593697280,1012184017593701376,1012184020546487296,1061723612689466368,
   1061723613763216384,1061723620742530048,1077626948470965260,1085648986515180556,1085648987991573516,
   1088322997585970188,1181913427342263356,1205979537851024396,1208090601384313856,1208090610242683904,
   1257067247331967976,1272829844819805244,1286199906213561356,1291407193416926208,1291407193953797120,
   1291407195832845312,1338695008294798336,1385138360527357048,1409204471036118028,1414552495593620468,
   1425248544708625420,1431018781865411584,1431018783207588864,1431018786697249792,1529535023579923516,
   1534883048137425980,1599059343230110732,1599059343901197324,1647191563844977664,1681953723468743704,
   1706019835185466380,1706019836661859340,1707990159485568000,1707990160290874368,1707990170759857152,
   1777233004561695732,1823676374242559036,1946680939065115660,2000161184640140348,2091077602520337420,
   2091077603191424012,2100366277825528820,2155253896807711804,2171297971688180772,2171297973164573732,
   2176645995037721660,2248844326564004852,2363826854550307888,2411959075567830076,2495557143785112564,
   2514134493321757672,2545659689505391628,2572399812292903996,2770276720920495212,2770276721591585804,
   2770276722531107852,2818408941938017340,2829104991053022148,2850497089283032124,2861474613777400808,
   3059070047025628172,3067092083861881880,3069766096140633148,3198118685923347492,3198118686594434084,
   3263420880251782132,3300575578519766004,3363907446803268728,3398669606427034636,3412039669028752420,
   3412039670505145380,3554466007512777728,3647352748350899248,3660722809744655360,3856770131157844980,
   4000322369146061836,4056476626999837720,4182155204503800868,4182155205174887460,4200732554040443892,
   4228317101489652712,4310507793481204796,4342595942034181132,4342595943510574092,4353291989941224508,
   4497688652993790916,4551168898971470860,4551168899642557452,4685432481384498164,4727653708966396928,
   4807874078536895500,4807874080013288460,4823918151001441340,4957337290633380840,4991114287301788660,
   5043187158261697548,5043187158932784140,5144799624451589180,5217983120141190132,5353372582194185228,
   5540553441706771468,5540553442377862144,5540553443317384192,5567012090725532648,5636817883741815868,
   5658209981971825616,5700994178431845424,5722949227017929704,5738430351542324236,5738430353018717196,
   5977965556991525864,6134184167589545080,6139532192147047436,6396237371309820940,6396237371980907532,
   6526841760235127796,6601151155428918260,6727814893472318572,6727814894143409164,6727814895082931212,
   6797339212719850556,6823516387298771956,6824079336715324428,6824079338191717388,6901203479528735720,
   7000564145904944140,7102739562585129972,7134264761050483724,7134264762526868492,7134264766956047372,
   7134264774338020364,7294705496567579648,7321445619355091968,7362822459856258036,7713540262047253504,
   7870603299051799540,7870603300393976820,7870603303883637772,8112953253865456760,8144196976682992616,
   8273393990590530572,8364310408470727692,8364310409141814284,8394146755733619700,8456634201637127144,
   8456634210495497192,8621015586828190732,8636215236778525720,8706583979748230156,8995377305853363152,
   9102337797406067748,9102337798077154340,9102337801432599564,9102337806130217996,9301622080648774644,
   9301622081990951924,9301622085480612876,9370864943710077940,9393945874352047092,9615748155731610660,
   9615748157208003620,9647836301868663820,10086374315986521124,10086374316657607716,10289599248768959500,
   10435966238403331060,10706745164254151728,10889140949565309976,10976961142030599144,11101936033032307700,
   11134024180108887016,11134024180108891124,11134024183061677044,11273635767349412876,11316419963809432576,
   11401988356729472000,11476860701742468132,11476860703218861092,11476860710600838156,11476860720935601164,
   11955931111567131624,11955931112372438004,11955931122841420788,12209821541365449740,12268368335044871276,
   12268368335715961868,12268368336655483916,13001047699422708748,13455629786810418188,13455629787481508864,
   13455629788421030912,13594678425305482300,13647032772718494708,13802406958520599528,13802406959594349556,
   13802406966573663220,14001128291675669552,14205479124901823476,14268529520758770700,14268529522235155468,
   14268529526664334348,14268529534046307340,14642891238575965184,14676668235915461644,14725644900653597684,
   14851182723086681076,14851182735166276620,15236521964458738700,15741206597835162612,15741206599177339904,
   15741206602667000832,16225906507596694636,16225906508267785228,16225906509207307276,16288393952829113320,
   16288393956855645160,16456715990244262900,16456716014403453964,16546787981046842416,16788293511198802932,
   16883713528169497612,17272430472214873112,17990754611572507648,18006798685245015052,18204675594275261452,
   18204675594946348044,18204675598301793280,18204675602999411712,18603244161029112832,18603244162371290100,
   18603244165860951040,18725404301995279336,18787891747093480436,19231496310121040908,19231496311597433868,
   19641886825359868904,19953479624175911948,20172748631436168204,20172748632107254796,20749772352215057396,
   20749772390601327628,21413490328374084632,21778281898593747992,21953922283792761844,21953922284329632744,
   21953922286208680948,22203872064454001652,22953721402142755852,22953721403619148812,22953721411001125888,
   22953721421335888896,23280232375664006132,23280232395796644852,23547352126817567768,23707792863542641676,
   23884277675148184588,23884277676624577548,23891033073515496448,24419643081120285696,24536736669955523596,
   24536736670626614272,24536736671566136320,24765857319922697204,24765857435081507852,26002095398711198768,
   26473847459812475880,26473847461154653160,26473847464644314136,26473847496051262452,27189356850476745740,
   27786083852508726248,28002256583217120280,29285782477017711616,29353336471562486784,29702365444294312948,
   29702365456373908480,30473043928783258672,30789984771484165108,30789984848256697332,31002498359976002572,
   31355467980771165196,31483820570151224308,31597817937195435008,32451813015059170316,32451813015730260992,
   32451813016669783040,32913431978609476596,32913432002768667648,33093575961959466008,33767427056204776496,
   36013597370355811376,36639316243583599628,36778364882078663668,37002981913493767180,37450808602648380392,
   37450808602648384500,37450808605601170420,37450808611506750440,37450808632176280564,39283773650182865896,
   39283773651256615924,39283773654209397736,39283773658235929588,39283773710580843508,39906959248217605168,
   41499544685371196404,41499544723757466624,43730796806831866892,46208058078338745332,47094704253500916832,
   47415585726951064624,47768555348954188824,47768555350430581784,47782066146762556416,48094784845753877492,
   49474575181589513204,49531714620786476020,49531714735945286656,51250119334680331264,52004190797288178712,
   52947694919356515316,52947694919893386216,52947694920698692596,52947694921772434420,52947694924188353536,
   52947694931167675380,52947694955595301876,54368017652106923020,54368017652778009612,56790672776252883992,
   60946087857432298520,62004996719817786416,62710935961408111664,62967641140168229840,63195635872780256256,
   67476025842142807052,67534854112275334168,72027194740577403928,73278632487032980528,73556729764023108560,
   74005963826853315632,74770731338576167948,79744394177053459468,79813918496300991512,80338024904144194572,
   80338024905620587532,84848942879835423732,87461593613529515056,88365409763747431436,89242485791177835532,
   94189408506867614768,94189408507538705420,94189408508478227468,94831171453767910424,96189569691373536208,
   98949150363044807632,102500238669226443776,103079514190221673460,104281130846874764312,104676884664129946612,
   105468392298640311308,105773229699625913356,105773229701102306316,108736035303676972056,108736035304348058648,
   113581345552371549280,115993304627805160436,124009993439501354008,124464575526889063424,125421871922682004504,
   125935282280202241000,131122866101382286348,131122866102053372940,131515242219990680564,134952051684151395376,
   139428348238780957684,146557264973931742232,147113459527911998440,148011927653572412440,149541462677018117168,
   154739742547313167372,154739742547984253964,155427104441514329076,159488788353972700208,160676049806946208792,
   160676049808422601752,160676049815804578828,160676049826139341836,164088089474632780788,164088089476109173748,
   166414480155938391028,174923187226924811288,176730819527360644144,177411426022791840756,178484971582221452336,
   182014667790173078540,192379139382612853736,197898300725955396584,204635685768635876340,204635685769978053620,
   204635685773467714572,205000477338318668800,206893678032077196276,206893678032748282868,208562261693615309920,
   209353769328125674448,210936784597146403888,211546459397909646360,211546459399386039320,226964814195981288448,
   227162691104608879664,227162691105279970316,227162691106219492364,231986609255476102096,241493145119036015604,
   248929151053643908096,251501550865802593304,262245732202227698712,262245732202898785304,269904103368168571928,
   278856696477427696592,285400989686084666356,299082925353902015512,300179270388190020608,309479485094089460760,
   309479485094760547352,309479485098115992588,309479485102813611020,317455360035236348940,318977576707811181592,
   322886701184502989836,328176178947923381224,328176178949399774184,332828960311742563280,346722002231151821812,
   346722002346310632460,353461639054587069464,355782681713751100428,355782681715227493388,356969943164308685848,
   364029335580211938340,373195849672173816844,373195849672844903436,413787356063617518568,413787356064288605160,
   417124523387096400944,417124523387767491596,417124523388707013644,418707538656117130216,421873569194158588952,
   427874615699374605300,427874615723533796364,438976551729051468812,442369451099798111232,453929628391828358144,
   456494991348493976564,456494991386880246796,463973218510817985512,497858302107153597440,503003101731470967904,
   504940212522938532852,504940212535018128396,518041746787167896588,527935592269952846860,527935592321626670092,
   557713392954721174504,582424644110237303796,582424644111579481076,582424644115069142028,600358540776245822464,
   608898491752585888780,612231155293901292556,665657920623350907880,675126738841642206220,688320033948413461492,
   688320033949755638772,688320033953245299724,692644052540508341236,708169649324839404556,711565363426160020504,
   711565363427636413464,711565363435018390540,711565363445353153548,746391699343810759704,746391699344481846296,
   746391699347837291532,746391699352534909964,767741576729698763788,806064957356020597772,812295124490668475392,
   861368597984929907724,877953103457968718884,903526793943468475404,907859256783522497536,954489527612945204236,
   1006006203462807716912,1006006203463478807564,1006006203464418329612,1036083493574201574436,1086073449438148297740,
   1139229436511359337484,1200717081552357426176,1217796983140904862708,1217796983152984458252,1217796983165064053772,
   1217796983322098795544,1224462310587668366372,1249394801074744853516,1250464405986245346292,1385288105080882463708,
   1476557492179219514380,1535483152672613204980,1535483152710999475212,1535483152787772015628,1535483153056475907096,
   1612129914711906976804,1742504057374702044160,1944039014799624897548,1959064712006527353856,1959064712007869531136,
   1959064712011359192064,2294184878628426220556,2329802722181392630772,2498789602149355488292,2500928811972356473820,
   2711309402015388402700,2953114984358304810020,3015825920319578702836,3067423661250362475508,3485008114749269869568,
   3559014078575988966388,3888078029599115576356,4202509785432915444736,4588369757256718222372,4659605444362651042780,
   4758554594725561631756,5422618804030642586660,5533034119044838458380,6031651840639023186908,6134847322500590732252,
   6539040322507511956492,7118028157151843714012,7716803682658934588416,8405019570865696670720,8583504542447783904244,
   9517109189450989044772,10317697769659992900596,11066068238089542698020,13078080645014889694244,15433607365317734958080,
   17167009084895433589724,17658056257531019265012,18611114764059593933824,20635395539319851582428,35316112513046893560796,
   37222229528119053648896]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r1p0_eq : tabulate r1p0 factor = p1r0 :=
  same_rows (by decide +kernel)

def r1p1 : Expr := rowExpr 1 ⟨38,⟨1,0⟩,-1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p1r1 : List Term := List.map readTerm
  [668503203906572,1337006273594440,2674012412970080,5348024691721216,9359043109848076,
   10696049249223680,14707067667350540,17381079946101772,18718086085477436,21392098364228608,
   22729104503604236,29414135200482364,34762159757984828,37436172036736060,41447190454862860,
   45458208872989756,49469227291116568,54817251848619020,58828270266745916,61502282948152332,
   61502283619238924,69524319381750844,74872343939253248,77546357425966092,77546358902359052,
   82894380775507004,82894381312377868,90916417611760700,98938454448014456,109634503563019324,
   109634506784244748,117656540399272960,123004565359430692,123004566030517284,139048638629282816,
   149744687744287744,155092713509751844,155092714986144804,165788761416795196,165788761953666072,
   181832835089302528,197876908761810040,197876909432900620,197876910372422668,205898945598063628,
   219269006991819836,219269010213045272,235313080664327168,243335117500580876,246009130181987328,
   246009130853073920,278097277124346880,310185425677323264,310185427153716224,318207461305615372,
   331577522699371520,331577523236242432,363665670044386304,382383755995644940,395753817389401088,
   395753818060491776,395753819000013824,411797891061908528,438538013849420800,438538017070646272,
   486670234866943024,492018259827100672,492018260498187264,500040296260699148,590956713738241036,
   620370850012466176,620370851488859136,636414922477012016,663155045264524288,663155045801395200,
   692569180330787864,764767511857071152,767441524135822348,791507634644583424,791507635315674112,
   791507636255196160,823595781989598232,877076027564622848,877076030785848320,911838187188388876,
   973340469599667236,1000080592387179568,1077626948470965260,1085648986515180556,1085648987991573516,
   1088322997585970188,1168543366351160296,1181913427342263344,1205979537851024396,1272829844819805220,
   1286199906213561356,1385138360527357024,1409204471036118028,1414552495593620468,1425248544708625420,
   1473380766934107112,1529535023579923492,1534883048137425968,1534883051358651404,1599059343230110732,
   1599059343901197324,1647191563844977664,1681953723468743704,1706019835185466380,1706019836661859340,
   1823676374242559024,1823676374779429900,1946680939065115648,2000161184640140324,2091077602520337420,
   2091077603191424012,2155253896807711792,2155253897344582668,2171297971688180760,2171297973164573720,
   2176645995037721648,2248844326564004852,2337086732165448608,2363826854550307864,2411959075567830064,
   2411959078789055500,2545659689505391616,2572399812292903984,2770276720920495164,2770276721591585804,
   2770276722531107852,2818408941938017328,2818408942474888204,2829104991053022160,2850497089283032112,
   2850497092504257548,2946761532526035872,3059070047025628160,3067092083861881880,3069766096140633124,
   3069766099361858572,3198118685923347480,3198118686594434072,3363907446803268704,3398669606427034636,
   3412039669028752408,3412039670505145368,3647352748350899224,3647352748887770136,3660722809744655360,
   3759661264729539560,3813141513391571980,4000322369146061824,4056476626999837720,4182155204503800856,
   4182155205174887448,4310507793481204772,4310507794018075660,4342595942034181120,4342595943510574080,
   4353291989941224484,4497688652993790928,4551168898971470860,4551168899642557452,4674173463794025424,
   4727653708966396928,4807874078536895500,4807874080013288460,4823918151001441316,4823918154222666764,
   5043187158261697548,5043187158932784140,5144799624451589156,5353372582194185228,5540553441706771456,
   5540553442377862144,5540553443317384192,5636817883741815844,5636817884278686732,5658209981971825640,
   5700994178431845400,5700994181653070872,5738430351542324236,5738430353018717196,5893523063709893584,
   6134184167589545056,6134184168126415896,6139532192147047424,6139532195368272896,6358801237122483212,
   6396237371309820928,6396237371980907520,6727814893472318524,6727814894143409164,6727814895082931212,
   6797339212719850544,6797339213256721420,6797339215941075980,6797339222920397812,6824079336715324416,
   6824079338191717376,7000564145904944140,7134264761050483724,7134264762526868492,7134264766956047372,
   7134264774338020364,7294705496567579648,7294705497104450560,7321445619355091968,7519322528653771776,
   7626283022890828824,8112953253865456736,8112953257086682136,8273393990590530572,8364310408470727680,
   8364310409141814272,8621015586828190720,8621015587365061632,8706583979748230144,8995377305853363176,
   9102337797406067736,9102337798077154328,9102337801432599564,9102337806130217996,9348346927051179008,
   9615748155731610648,9615748155731618828,9615748157208003608,9615748163113583628,9647836301868663808,
   9647836305089889280,10086374315986521112,10086374316657607704,10086374318805099532,10086374332763735052,
   10289599248768959488,10706745164254151716,11273635767349412864,11273635767886283776,11316419963809432576,
   11401988356729472000,11401988359950697472,11476860701742468120,11476860703218861080,11476860710600838156,
   11476860720935601164,11787046126077608960,12268368335044871228,12268368335581742116,12268368335715961868,
   12268368336655483916,12268368340413580300,12717602435992912920,13001047699422708748,13455629786810418176,
   13455629787481508864,13455629788421030912,13594678425305482276,13594678425842353164,13594678428526707724,
   13594678435506029568,14001128291675669540,14268529520758770688,14268529522235155456,14268529526664334336,
   14268529534046307328,14642891238575965184,15038645056502236160,15236521964458738700,15252566041889342464,
   16225906507596694588,16225906508267785228,16225906509207307276,16225906510817920036,16225906531755885580,
   16546787981046842404,16883713528169497612,17990754611572507648,18006798685245015052,18204675594275261440,
   18204675594946348032,18204675598301793280,18204675602999411712,19231496310121040896,19231496310121049088,
   19231496311597433856,19231496317503013888,19953479624175911948,20172748631436168192,20172748632107254784,
   20172748634254746624,20172748648213382144,20627330719629181928,21413490328374084620,22953721402142755840,
   22953721403619148800,22953721411001125888,22953721421335888896,23547352126817567768,23707792863542641676,
   23884277675148184588,23884277676624577548,24536736669955523584,24536736670492394496,24536736670626614272,
   24536736671566136320,24536736675324232704,25435204833733772288,26002095398711198756,27189356850476745728,
   27189356851013616640,27189356853697971200,27189356860677293056,28002256583217120268,29285782477017711616,
   30382127511708369896,30473043928783258660,31002498359976002572,31355467980771165196,31483820570151224308,
   32414376844364612584,32451813015059170304,32451813015730260992,32451813016669783040,32451813018280395776,
   32451813039218361344,33093575961959465996,33767427056204776484,33767427059426001932,36013597370355811364,
   36639316243583599628,36778364882078663668,37002981913493767180,39730474438222676968,39906959248217605156,
   39906959251438830604,41254661437916185528,43730796806831866892,47094704253500916808,47415585726951064612,
   47415585727487935500,47768555348954188812,47768555350430581772,48094784845753877492,49474575181589513204,
   51250119334680331264,52004190797288178700,52635257695744558056,54368017652106923020,54368017652778009612,
   56790672776252883992,60764255022879867832,60946087857432298508,62004996719817786404,62004996720354657292,
   62710935961408111652,62710935964629337100,62967641140168229852,64828753687387046840,67476025842142807052,
   67534854112275334156,67534854115496559616,72027194740577403916,73278632487032980516,73278632487569851404,
   73556729764023108572,74005963826853315620,74770731338576167948,79460948875908481976,79744394177053459468,
   79813918496300991500,79813918499522216972,80338024904144194572,80338024905620587532,82509322874490192872,
   86472209070794212328,87461593613529515044,88365409763747431436,89023216822438069260,89242485791177835532,
   91349607468041765864,94189408506867614744,94189408507538705420,94189408508478227468,94831171453767910412,
   94831171454304781324,95820555997308519400,96189569691373536220,98949150363044807644,99141679250872992780,
   102500238669226443776,104281130846874764312,104676884664129946612,105270515390683808768,105468392298640311308,
   105773229699625913356,105773229701102306316,108736035303676972044,108736035304348058636,109030176655144911848,
   113581345552371549256,113581345555592774680,115993304627805160436,121528510045222863848,124009993439501353996,
   124009993440038224908,124464575526889063424,125421871922682004492,125421871925903229964,125935282280202241012,
   127828482974229201896,129646811326867047436,129657507373431915496,131122866101382286348,131122866102053372940,
   134952051684151395364,134952051684688266252,135551030435799639016,135551030441705210856,139428348238780957684,
   139893626413401506828,146557264973931742220,146557264974468613120,147113459527911998452,148011927653572412428,
   149541462677018117156,149541462677554988044,149541462680239342604,149541462687218664436,154739742547313167372,
   154739742547984253964,158921897751280092136,159488788353972700196,159488788354509571084,160676049806946208780,
   160676049808422601740,160676049815804578828,160676049826139341836,164088089474632780788,164088089476109173748,
   166414480155938391028,172944418141051552696,172944418145078084584,174923187226924811276,176730819527360644132,
   176730819527897515020,176730819530581869580,176730819537561191412,178046433606624085004,178484971582221452324,
   178484971585442677772,182014667790173078540,182699214934741353400,191641111994080166840,192379139382612853748,
   197898300725955396596,198283358497853670412,205000477338318668800,206893678032077196276,206893678032748282868,
   208562261693615309896,208562261694152180760,209353769328125674460,210936784597146403876,210936784600367629324,
   211546459397909646348,211546459397909654540,211546459399386039308,211546459405291619340,218060353308947645368,
   218060353317806015464,226964814195981288448,227162691104608879640,227162691105279970316,227162691106219492364,
   227162691107830105100,227162691128768070668,231986609255476102108,231986609258697327604,233098998364107703272,
   248929151053643908096,251501550865802593304,255656965947653096448,259293622649841779724,262245732202227698700,
   262245732202898785292,262245732205046277132,262245732219004912652,269904103368168571916,269904103368705442828,
   271102060870257091560,271102060876162663400,278856696477427696604,278856696477964567540,279787252788550960140,
   282172471706837320716,282172471730996511732,299082925353902015500,299082925354438886412,299082925357123240960,
   299082925364102562816,300179270388190020608,308292223642592347112,309479485094089460748,309479485094760547340,
   309479485098115992588,309479485102813611020,312677603782831375372,312677603831149757428,318977576707811181580,
   318977576708348052492,328176178947923381236,328176178949399774196,332828960311742563292,345888836281566233576,
   345888836285592765440,353461639054587069452,353461639055123940352,353461639057808294924,353461639064787616768,
   355782681713751100428,355782681715227493388,356969943164308685836,356969943167529911308,364029335580211938328,
   365398429868140528616,373195849672173816844,373195849672844903436,383282223987623461864,394245674368218694668,
   394245674444991235060,413787356063617518580,413787356064288605172,417124523387096400920,417124523387633271820,
   417124523387767491596,417124523388707013644,417124523392465110028,418707538656117130228,421873569194158588940,
   421873569197379814412,436120706616553112552,436120706625411482624,438976551729051468812,442324415105806128140,
   442324415146071426060,453801275803656258536,453929628391828358144,453929628392365229056,463973218510817985524,
   463973218514039211008,466197996727410099200,470551288754663851020,470551288984981472244,497858302107153597440,
   503003101731470967880,503003101732007838744,503003101734692193304,503003101741671515112,503003101804485411852,
   518041746787167896588,527935592269952846860,527935592321626670092,557713392954721174516,557713392955258045440,
   564344943409782326284,564344943433941517312,585009710334331593740,585009710487876666380,600358540776245822464,
   600358540779467047936,612231155293901292556,616584447284379386880,625355207561770435596,625355207610088817664,
   665657920623350907892,692644052540508341236,711565363426160020492,711565363426160028684,711565363427636413452,
   711565363433541993484,711565363435018390540,711565363445353153548,711565363486692213772,746391699343810759692,
   746391699344481846284,746391699346629338124,746391699347837291532,746391699352534909964,746391699360587973644,
   746391699465277801484,788491348698185335820,788491348774957876224,806064957356020597772,877953103457968718872,
   877953103461189944332,907602551605970338768,907859256783522497536,907859256784059368448,941102577471075648524,
   941102577701393269760,1006006203462807716888,1006006203463344587788,1006006203463478807564,1006006203464418329612,
   1006006203466028942348,1006006203468176425996,1006006203473008264192,1006006203486966907916,1006006203535822160908,
   1032992335380367803368,1036083493574201574424,1200717081552357426176,1200717081555578651648,1224462310587668366360,
   1249394801074744853516,1250464405986245346292,1385288105080882463720,1476557492179219514380,1526422473154580448232,
   1612129914711906976792,1612129914712443847692,1742504057374702044160,1789598761628739830760,1944039014799624897548,
   1958510769290344399884,2009691364268733105128,2065984670760198734800,2294184878628426220556,2329802722181392630772,
   2491334455916599706600,2498789602149355488280,2498789602152576713740,2500928811972356473832,2711309402015388402700,
   2940055108389286446056,2953114984358304810008,2953114984361526035468,3015825920319578702836,3052844946307818718160,
   3052844946316677088232,3067423661250362475508,3117673699993863586840,3370817094401235354636,3485008114749269869568,
   3559014078575988966388,3888078029599115576344,3888078029599652447244,3888078029602336801804,3888078029609316123636,
   3930979882599802995736,4019382728536124031952,4202509785432915444736,4316091130985823863784,4588369757256718222360,
   4588369757257255093260,4659605444362651042792,4758554594725561631756,4982668911832662541264,5422618804030642586648,
   5422618804031179457548,5533034119044838458380,5880110216778036020176,5880110216782062552040,6031651840639023186920,
   6031651840642244412404,6134847322500590732264,6134847322501127603188,6235347399986384995376,6539040322507511956492,
   6587718042068017218572,6587718042298334839796,6759870952537111659496,7090721143761638786024,7118028157151843714024,
   7716803682658934588416,7861959765199069119536,7925365944353086768104,8129617698256307880972,8129617698304626263028,
   8405019570865696670720,8405019570868917896192,8583504542447783904244,8673404835297518158860,8673404835374290699252,
   9517109189450989044760,9593864037904022504460,9593864037928181695476,10030776252201391096808,10317697769659992900596,
   11066068238089542698008,11066068238090079568908,11066068238092763923468,11066068238099743245300,11569071340187025409012,
   12827408037959392297972,13078080645014889694232,13078080645015426565132,13078080645018110919692,13078080645025090241524,
   13455223336848081290228,13519741905072881140688,13519741905081739510760,14181442287522740700112,14181442287526767231976,
   14587089951014743180276,15433607365317734958080,15433607365318271828992,16366003359080719057908,17167009084895433589736,
   17167009084898654815220,18135301019754125329396,18611114764059593933824,19114117865791601771496,20635395539319851582440,
   20635395539320388453364,21645359282298327925748,23138142679645382771724,23138142679669541962740,23138142679693701153780,
   23138142680007770637288,29174179900455783498764,29174179900532556039156,29174179900686101119988,29174179901223508902888,
   37222229528119053648896,37222229528119590519808,37222229528122274874368,37222229528129254196224,335503068858832035775500,
   671006137713633647395876]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r1p1_eq : tabulate r1p1 factor = p1r1 :=
  same_rows (by decide +kernel)

def r5p0 : Expr := rowExpr 5 ⟨82,⟨0,12⟩,1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p5r0 : List Term := List.map readTerm
  [2885120121897996,5770238633182232,11540475655750656,23080949700887552,28851186723456012,
   40391660768592908,46161897791161344,57702371836298264,63472608858866700,75013082904003596,
   80783319926572044,109634506784244748,115404742061982720,126945216107119628,150026164197393432,
   161566638242530304,167336892713403404,178877349310235672,213498771445646360,219269010213045272,
   230809482513351680,253890430603625472,265430904648770572,265430911628084236,300052326784173056,
   323133274874446848,334673766367888408,357754697009857572,357754700499518476,403916593190405132,
   426997541280678948,426997551749661708,438538017070646272,507780859596637184,530861807686919168,
   530861814666232832,600104651957732352,634726074093143052,669347513676858368,715509392409101312,
   715509395898762240,750130814544512012,807833184770196492,853995080950744064,853995091419726848,
   877076030785848320,888616503086154764,1050183139718071308,1061723613763216384,1061723620742530048,
   1269452146575672332,1338695008294798336,1431018783207588864,1431018786697249792,1500261627478410264,
   1534883051358651404,1615666367929779200,1650287790065189900,1673368755603768332,1707990160290874368,
   1707990170759857152,1777233004561695744,1788773478606832652,2100366277825528844,2134987699960939544,
   2342716250221708300,2411959078789055500,2504282869405320204,2538904291540730880,2654309031992108044,
   2654309038971421708,2850497092504257548,2988982779301069848,3000523253346206720,3069766099361858572,
   3300575578519766028,3346737492148618264,3554466007512777728,3577546955603051532,3681411239457588236,
   3935301651002295320,4200732554040443904,4269975398311265316,4269975408780248076,4650811041800782872,
   4685432481384498188,4696972937981330444,4823918154222666764,5008565737200026636,5308618062373594112,
   5308618069352907776,5441333512818918376,5550968017321460748,5700994181653070872,5977965556991525900,
   5977965567460508684,6104910771488031732,6139532195368272896,6358801237122483212,6601151155428918272,
   6693474965238318080,6797339215941075980,6797339222920397812,6901203480602485772,6901203487581799436,
   7155093909595489280,7362822459856258060,7870603300393976844,7870603303883637772,8112953257086682136,
   8539950795011916800,8539950805480899584,8886165016366023692,9301622081990951972,9301622085480612876,
   9370864943710077952,9393945874352047116,9647836305089889280,10017131472789439488,10086374318805099532,
   10086374332763735052,10374886185636987928,10501831382685189132,10882667025100964768,11090395558987170816,
   11101936033032307724,11401988359950697472,11955931112372438016,11955931122841420800,12209821541365449728,
   12382928669490807820,12382928784649618420,12717602435992912920,13236923731382633520,13594678428526707724,
   13594678435506029568,13802406959594349568,13802406966573663232,14667942511637431272,14725644900653597696,
   15394992395271545868,15394992472044078092,15741206599177339904,15741206602667000832,15798908969403024384,
   16225906510817920036,16225906531755885580,16456715989975835660,16456715996955149324,16456716014403453964,
   16502877886156375052,17506899127277978600,17772330031121433600,18603244162371290112,18603244165860951040,
   18787891747093480448,19641886826433618956,19641886833412932620,19641886885757846540,20172748634254746624,
   20172748648213382144,20749772352215057444,20749772390601327628,21003662763759764492,21765334049665057720,
   22180791116363727872,22203872064454001664,23104029039974679564,23427162330686817292,24419643081120285696,
   24765857319922697228,24765857435081507840,25435204833733772288,26473847461154653232,26473847464644314136,
   26473847471623635992,26473847496051262452,27189356853697971200,27189356860677293056,29335885023006426088,
   29889827778515174424,30789984771484165120,30789984848256697344,31597817937195435008,32451813018280395776,
   32451813039218361344,32913431978341049344,32913431985320363008,32913432002768667648,33005755770702136332,
   33767427059426001932,35013798253750649832,36814112223045616652,39283773651256615936,39283773658235929600,
   39283773710580843520,39353016495527429132,39906959251438830604,41499544685371196416,41499544723757466624,
   43530668098793243648,44361582231116841984,46208058078338745344,46508110403512304652,46854324642314716172,
   46969729365317780492,49531714620786476032,49531714735945286656,51539757104640295948,52947694920698692608,
   52947694924188353536,52947694931167675392,52947694955595301888,54413335123357336552,55094223093094155276,
   55509680158719083532,58671770045744415744,59779655555419735052,59779655565888717836,61049107700384793588,
   62710935964629337100,63195635872780256256,65111354564272981004,65757621110800647180,67534854115496559616,
   69012034791529260044,69012034798508573708,70027596506695992320,73628224427032314892,77713552221562471436,
   78706032989444244480,79813918499522216972,89023216822438069260,93016220805413995532,93939458729024947212,
   102317842885794333720,103079514190221673472,103748861684839613452,108826670246177801144,110188446184577696768,
   111019360315827553292,113581345555592774680,122098215399158973440,123829286523377812492,123829286638536623092,
   125421871925903229964,130222709126935348236,131515242219990680576,132369237299330810904,139893626413401506828,
   141474671319870079976,145248406351151891468,149541462680239342604,149541462687218664436,153949923781185119244,
   153949923857957651468,155427104441514329088,157989089679534720000,158727680018423481332,173361001125105370124,
   173361001240264180724,175068991265532019688,176730819530581869580,176730819537561191412,178046433606624085004,
   178484971585442677772,185316932218418889752,196418868249840591884,196418868256819905548,196418868309164819468,
   204635685769978053644,204635685773467714572,207497723350620308492,210936784600367629324,217653340491818730472,
   221184725550704362496,227162691107830105100,227162691128768070668,228247495683776447512,231040290385251271692,
   231986609258697327604,243988702263894868992,245096587771422704616,247658573027696706572,247658573142855517184,
   262245732205046277132,262245732219004912652,264738474597051008012,264738474607519990796,279787252788550960140,
   282949342639203287992,288350284493401097216,290496812683244864524,291212322056595047448,299082925357123240960,
   299082925364102562816,312677603831149757428,315978179357458826240,317455360035236348928,322694735250386322408,
   337362677762023752680,344160016975683126296,346722002231151821824,346722002346310632448,350137982530258732032,
   353461639057808294924,353461639064787616768,354084824671949161460,356969943167529911308,370633864435227165708,
   370633864445696148492,378504467734010528756,381366505295862301672,394245674368218694668,394245674444991235060,
   402658679909408310248,421873569197379814412,427874615699106178060,427874615706085491724,427874615723533796364,
   442369451099798111232,451763396972539544564,456494991348493976588,456494991386880246796,463973218514039211008,
   470551288754663851020,470551288984981472244,487977404526179124224,490193175542040101864,503003101734692193304,
   503003101741671515112,503003101804485411852,515397570874872693772,565898685277869704168,569614718591492424692,
   576700568985191580672,582424644111579481100,582424644115069142028,585009710334331593740,585009710487876666380,
   600358540779467047936,608898491752585888780,625355207610088817664,643242942346899227648,645389470500504208360,
   657576211093510947852,674725355523510633400,674725355524852810728,688320033949755638796,688320033953245299724,
   708169649324839404544,746391699346629338124,746391699360587973644,746391699465277801484,757008935466410443776,
   762733010591456166912,767741576345836061720,767741576460994872296,767741576729698763788,777135522201129190412,
   788491348698185335820,788491348774957876224,805317359818279748536,805317359822306280424,820689271247475835904,
   877953103461189944332,903526793943468475392,941102577471075648524,941102577701393269760,954489527344241320972,
   954489527421013853196,954489527612945204236,979532356004740072448,1006006203466028942348,1006006203473008264192,
   1006006203486966907916,1006006203535822160908,1023178428843447813132,1085427745841574052816,1085427745842110923728,
   1139229436511359337472,1200717081555578651648,1217796983140636435468,1217796983147615749132,1217796983165064053772,
   1217796983199960663052,1217796983322098795532,1286485884674739536896,1349450711046484394984,1349450711047826572264,
   1414746713193868952552,1432449800380182692876,1535483152672613205004,1535483152710999475212,1535483152787772015616,
   1535483153056475907084,1587276800169739289588,1610634719636022625256,1610634719640049157096,1641378542493341058048,
   1641378542503810040832,1733610011079523435532,1733610011194682246132,1958510769290344399884,1959064712007869531136,
   1959064712011359192064,2170855491682879669224,2170855491683416540136,2170855491685295588328,2211847255492548101120,
   2282474956666234209292,2450965877706979279848,2498789602152576713740,2829493426387201033168,2912123220551454950412,
   2953114984361526035468,3195464939325104325644,3441600169742335738892,3540848246547961349108,3888078029602336801804,
   3888078029609316123636,4026586799089251255272,4076972508771392685068,4517633969710899921908,4818240237638625788940,
   5696147179870294639604,6031651840642244412404,6343706258821001249792,6587718042068017218572,6587718042298334839796,
   7677415763286830351372,7677415763401989161972,8053173598177965638608,8053173598181992170472,8129617698304626263028,
   8390063116503333471208,8405019570868917896192,8673404835297518158860,8673404835374290699252,8771429621799195771880,
   9795323560032905200640,9841116161044008403956,10748382068593938924556,10748382068709097735156,10854277458413861471208,
   11066068238092763923468,11066068238099743245300,11569071340187025409012,13078080645018110919692,13078080645025090241524,
   13455223336848081290228,13713452984045423035392,14151344731231545721856,14587089951014743180276,15195988441779083936744,
   17167009084898654815220,17542859243597854671824,17542859243599196849128,17658056257531019265012,18055163967410645500928,
   18135301019754125329396,21337921052394106389504,21645359282298327925748,21953259128498253988852,23138142679693701153780,
   23138142680007770637288,23879410408508991996904,24964838154350566048744,28009330612199204324340,28221121391874214462440,
   29174179900455783498764,29174179900532556039156,29174179900686101119988,29174179901223508902888,35316112511703374103540,
   35316112513046893560808,37222229528122274874368,37222229528129254196224,47599977732279241802752,47599977732394400613376,
   49929676308700595225552,49929676308701937402856,49929676308704621757416,49929676308714016998424,60731006072195637052416,
   67296520242161753523200,80321653192256884048896,335503068858832035775500,671006137713633647395876]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r5p0_eq : tabulate r5p0 factor = p5r0 :=
  same_rows (by decide +kernel)

def r6p0 : Expr := rowExpr 6 ⟨2,⟨0,0⟩,1⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def p6r0 : List Term := List.map readTerm
  [1337006273594356,2674012412969936,2885120121897996,3236962769044456,4081388504482792,
   4362862407451636,5348024691721168,5770238633182244,6473925001216976,8162775666787280,
   8725724546466792,10696049249223680,11540475655750680,12947849465562112,16325549991396352,
   17451448824497152,18718086085477364,21392098364228608,23080949700887552,25895698394252288,
   28851186723456012,29414135200482292,32369622858597352,32651098640614400,34762159757984756,
   34902897380557824,37436172036735964,40391660768592908,40813872965223400,45458208872989684,
   46161897791161344,57139421614441448,57702371836298264,58828270266745820,63472608858866700,
   64739245180322768,69524319381750748,74872343939253224,75013082904003596,80783319926572056,
   81627744588268496,82894380775506932,82894381312377868,84161018573358056,89790518912877544,
   90916417611760604,95982967326770164,98938454448014312,109634503563019252,110056716430738408,
   113434415882830836,114278841886704616,115404742061982720,117656540399272936,123004565359430644,
   123004566030517236,126945216107119640,129478489823773696,139048638629282792,148337312994952180,
   149744687744287744,150026164197393444,155092713509751796,155092714986144756,161566638242530316,
   163255487834358784,165788761416795100,165788761953666072,167336892713403404,168322036609844200,
   178877349310235672,179581036483576808,181832835089302504,191965934385103848,197876908761809848,
   200691658931569640,200691660273746932,213498771445646360,219269006991819740,220113432324604904,
   226868831497225204,228557682431230976,230809482513351680,235313080664327168,239535205717640168,
   246009130181987304,246009130853073896,253046005405058000,253890430603625484,265430903575020520,
   265430904648770572,265430911628084236,278097277124346880,296674625721467892,300052326784173080,
   302022651352712168,310185425677323240,310185427153716200,322851798555558888,323133274874446848,
   331577522699371496,331577523236242432,334673766367888420,336644072682816512,357754695667680244,
   357754697009857584,359162071624975360,363665670044386304,375487620274201576,375487626179773416,
   383931868501771264,395753817389401040,401383317326267344,401383318668444648,403916593190405132,
   411797891061908468,426997541280678972,426997551749661708,438538013849420776,440226864112337920,
   453737662726013952,479070410898408424,486670234866942964,492018259827100672,492018260498187264,
   506092009467937720,506092009467941876,506092012420727796,507780859596637184,530861806613169128,
   530861807686919180,530861814666232844,571394204064809960,593349251174499328,600104651957732352,
   604045301363246056,620370850012466176,620370851488859136,634726074093143052,636414922477011956,
   645703596842681308,645703599258600436,663155045264524288,663155045801395200,669347513676858392,
   715509391066924020,715509392409101324,750130814544512012,750975239206216704,750975245111788544,
   764767511857071092,791507634644583424,802766634115662848,802766635457840128,807833184770196492,
   823595781989598184,841610180901733352,853995080950744100,853995091419726860,877076027564622848,
   888616503086154764,897905177049170920,958140821259944960,973340469599667176,1000080592387179508,
   1012184017593697280,1012184017593701376,1012184020546487296,1050183139718071308,1061723612689466368,
   1061723613763216384,1061723620742530048,1100567159475536872,1142788406787441640,1181913427342263284,
   1208090601384313856,1257067247331967976,1269452146575672332,1272829844819805160,1291407193416926208,
   1291407195832845312,1338695008294798336,1385138360527356904,1431018781865411584,1431018783207588864,
   1500261627478410264,1529535023579923432,1534883048137425908,1615666367929779200,1647191563844977664,
   1650287790065189900,1673368755603768332,1683220361266594792,1707990160290874368,1707990170759857152,
   1777233004561695756,1788773478606832652,1795810352756163560,1823676374242558964,1823676374779429900,
   1946680939065115636,2000161184640140264,2100366277825528856,2134987699960939544,2155253896807711732,
   2155253897344582668,2171297971688180724,2171297973164573684,2176645995037721588,2201134318414201832,
   2342716250221708300,2363826854550307816,2395352052344554472,2411959075567830004,2495557143785112564,
   2504282869405320204,2514134493321757696,2530460041970975720,2538904291540730880,2545659689505391604,
   2572399812292903924,2654309030918357992,2654309031992108044,2654309038971421708,2770276720920495056,
   2818408941938017268,2818408942474888204,2829104991053022220,2850497089283032052,2861474613777400808,
   2988982779301069848,3000523253346206720,3020226501447517160,3059070047025628148,3069766096140633064,
   3198118685923347444,3198118686594434036,3263420880251782132,3300575578519766040,3346737492148618264,
   3363907446803268584,3412039669028752372,3412039670505145332,3542644058222494696,3554466007512777728,
   3577546955603051532,3647352748350899176,3647352748887770136,3681411239457588236,3754876190662337512,
   3754876196567909352,3813141513391571980,3856770131157844980,3935301651002295320,4000322369146061812,
   4182155204503800820,4182155205174887412,4200732554040443916,4228317101489652712,4269975398311265316,
   4269975408780248076,4310507793481204712,4310507794018075660,4342595942034181108,4342595943510574068,
   4353291989941224424,4497688652993790988,4650811041800782872,4685432481384498200,4696972937981330444,
   4727653708966396928,4790704104152237032,4823918151001441256,4991114287301788660,5008565737200026636,
   5060920082599773160,5144799624451589096,5217983118799012840,5217983120141190132,5308618061299844072,
   5308618062373594112,5308618069352907776,5540553441706771444,5550968017321460748,5567012090725532624,
   5636817883741815784,5636817884278686732,5658209981971825688,5700994178431845352,5722949227017929728,
   5977965556991525924,5977965567460508684,6040453001552856040,6104910771488031732,6134184167589544936,
   6134184168126415896,6139532192147047412,6396237371309820916,6396237371980907508,6526841760235127796,
   6601151155428918284,6693474965238318080,6727814893472318416,6797339212719850484,6797339213256721420,
   6823516385956594664,6823516387298771956,6824079336715324404,6824079338191717364,6901203479528735720,
   6901203480602485772,6901203487581799436,7085288115102811112,7102739562585129972,7155093909595489280,
   7294705496567579648,7294705497104450560,7321445619355091968,7362822459856258072,7626283022890828824,
   7713540262047253504,7870603299051799540,7870603300393976856,8112953253865456616,8144196976682992616,
   8364310408470727668,8364310409141814260,8394146755733619700,8456634201637127168,8539950795011916800,
   8539950805480899584,8621015586828190708,8621015587365061632,8636215236778525720,8706583979748230132,
   8886165016366023692,8995377305853363224,9102337797406067700,9102337798077154292,9301622080648774644,
   9301622081990951984,9370864943710077964,9393945874352047128,9615748155731610612,9615748155731618828,
   9615748157208003572,9615748163113583628,9647836301868663796,10017131472789439488,10086374315986521076,
   10086374316657607668,10289599248768959476,10374886185636987928,10435966237061153768,10435966238403331060,
   10501831382685189132,10706745164254151668,10889140949565309976,10976961142030599144,11090395558987170816,
   11101936033032307736,11134024180108887016,11134024180108891124,11134024183061677044,11273635767349412852,
   11273635767886283776,11316419963809432576,11401988356729472000,11476860701742468084,11476860703218861044,
   11955931112372438028,11955931122841420812,12209821541365449716,12268368335044871120,12268368335581742116,
   12268368340413580300,12382928669490807820,12382928784649618420,12570672461240075240,13236923731382633520,
   13455629786810418164,13594678425305482216,13594678425842353164,13647032771376317416,13647032772718494708,
   13802406958520599552,13802406959594349580,13802406966573663244,14001128291675669492,14205479124901823476,
   14268529520758770676,14268529522235155444,14268529526664334324,14268529534046307316,14642891238575965184,
   14676668235915461644,14725644900653597708,14851182721744503784,14851182723086681076,14851182735166276620,
   15252566041889342464,15394992395271545868,15394992472044078092,15688852253240722432,15741206597835162612,
   15741206599177339904,15798908969403024384,16225906507596694480,16288393952829113344,16456715988902085608,
   16456715989975835660,16456715990244262900,16456715996955149324,16502877886156375052,16546787981046842356,
   16788293511198802932,17272430472214873088,17772330031121433600,17990754611572507648,18204675594275261428,
   18204675594946348020,18603244161029112832,18603244162371290124,18725404301995279312,18787891747093480460,
   19231496310121040884,19231496310121049088,19231496311597433844,19231496317503013888,19641886825359868904,
   19641886826433618956,19641886833412932620,19641886885757846540,20172748631436168180,20172748632107254772,
   20749772352215057456,21003662763759764492,21413490328374084596,21778281898593747968,21953922283792761844,
   21953922286208680948,22180791116363727872,22203872064454001676,22953721402142755828,22953721403619148788,
   23104029039974679564,23280232375127122920,23280232375664006132,23280232381032694760,23280232395796644852,
   23427162330686817292,23891033073515496448,24419643081120285696,24536736669955523572,24536736670492394496,
   24536736675324232704,24765857319922697240,24765857435081507828,26002095398711198708,26473847459812475880,
   26473847461154653256,26473847471623635992,27189356850476745716,27189356851013616640,28002256583217120244,
   28614746132942160872,29285782477017711616,29353336471562486784,29702365442952135656,29702365444294312948,
   29702365456373908480,29889827778515174424,30473043928783258612,30789984771484165132,30789984848256697356,
   31377704505139266560,31597817937195435008,32451813015059170292,32913431977267299304,32913431978341049344,
   32913431978609476596,32913431985320363008,33005755770702136332,33093575961959465972,33767427056204776436,
   36013597370355811316,36814112223045616652,37450808602648380392,37450808602648384500,37450808605601170420,
   37450808632176280564,39283773650182865920,39283773651256615948,39283773658235929612,39283773710580843532,
   39353016495527429132,39906959248217605108,41499544685371196428,42283171002816922600,44361582231116841984,
   46208058078338745356,46508110403512304652,46854324642314716172,46969729365317780492,47094704253500916712,
   47415585726951064564,47415585727487935500,47768555348954188788,47768555350430581748,47782066146762556416,
   49531714620786476044,49531714735945286656,51539757104640295948,52004190797288178676,52947694919356515316,
   52947694920698692620,52947694921772434420,52947694931167675404,52947694955595301900,55094223093094155276,
   55509680158719083532,55670120895175721960,59779655555419735052,59779655565888717836,60946087857432298484,
   61049107700384793588,62004996719817786356,62004996720354657292,62710935961408111604,62967641140168229900,
   63195635872780256256,65111354564272981004,65757621110800647180,67534854112275334132,69012034790455509992,
   69012034791529260044,69012034798508573708,72027194740577403892,73278632487032980468,73278632487569851404,
   73556729764023108620,73628224427032314892,74005963826853315572,77713552221562471436,77938169252709139432,
   78706032989444244480,79813918496300991476,81441969761998078952,84848942879835423732,86362152355705652248,
   87461593613529514996,93016220805413995532,93939458729024947212,94189408506867614696,94831171453767910388,
   94831171454304781324,96189569691373536268,98949150363044807692,99141679250872992780,102317842885794333720,
   102500238669226443776,103079514190221673484,103748861684839613452,108736035303676972020,108736035304348058612,
   108891409490821252120,110188446184577696768,111019360315827553292,113581345552371549160,122098215399158973440,
   123829286523377812492,123829286638536623092,124009993439501353972,124009993440038224908,125421871922682004468,
   125935282280202241036,129646811326867047436,130222709126935348236,131515242219990680588,132369237299330810904,
   134952051684151395316,134952051684688266252,145248406351151891468,146557264973931742196,146557264974468613120,
   147113459527911998476,148011927653572412404,149541462677018117108,149541462677554988044,153949923781185119244,
   153949923857957651468,155427104441514329100,157989089679534720000,158727680018423481332,159488788353972700148,
   159488788354509571084,160676049806946208756,160676049808422601716,173361001125105370124,173361001240264180724,
   174923187226924811252,176730819527360644084,176730819527897515020,177411426021449663464,177411426022791840756,
   178484971582221452276,185316932218418889752,187254043007873188840,192379139382612853772,196418868248766841832,
   196418868249840591884,196418868256819905548,196418868309164819468,197898300725955396620,198283358497853670412,
   204635685768635876340,204635685769978053656,205000477338318668800,207497723350620308492,208562261693615309800,
   208562261694152180760,209353769328125674508,210936784597146403828,211546459397909646324,211546459397909654540,
   211546459399386039284,211546459405291619340,221184725550704362496,227162691104608879592,228247495683776447512,
   231040290385251271692,231986609255476102156,241493145119036015604,243988702263894868992,247658573027696706572,
   247658573142855517184,248929151053643908096,259293622649841779724,262155660210485593064,262245732202227698676,
   262245732202898785268,264738474597051008012,264738474607519990796,269904103368168571892,269904103368705442828,
   278856696477427696652,278856696477964567540,282172471706837320716,282172471730996511732,285400989686084666356,
   288350284493401097216,290496812683244864524,291212322056595047448,299082925353902015476,299082925354438886412,
   309479485094089460724,309479485094760547316,312677603782831375372,315978179357458826240,317455360035236348916,
   318977576707811181556,318977576708348052492,322886701184502989836,328176178947923381260,328176178949399774220,
   332828960311742563340,344160016975683126296,345154749543110149120,346722002231151821836,346722002346310632436,
   353461639054587069428,353461639055123940352,354084824671949161460,356969943164308685812,364029335580211938292,
   370633864435227165708,370633864445696148492,378504467734010528756,413787356063617518604,413787356064288605196,
   417124523387096400872,417124523387633271820,417124523392465110028,418707538656117130252,421873569194158588916,
   427874615698032428008,427874615699106178060,427874615699374605300,427874615706085491724,442324415105806128140,
   442324415146071426060,442369451099798111232,451763396972539544564,453929628391828358144,453929628392365229056,
   456494991348493976600,463973218510817985548,487977404526179124224,497858302107153597440,503003101731470967784,
   503003101732007838744,504940212521596355560,504940212522938532852,504940212535018128396,515397570874872693772,
   535445344598395716632,557713392954721174540,557713392955258045440,564344943409782326284,564344943433941517312,
   569614718591492424692,576700568985191580672,582424644110237303796,582424644111579481112,600358540776245822464,
   625355207561770435596,643242942346899227648,657576211093510947852,665657920623350907916,675126738840300028952,
   675126738841642206220,688320033948413461492,688320033949755638808,708169649324839404532,711565363426160020468,
   711565363426160028684,711565363427636413428,711565363433541993484,711565363486692213772,746391699343810759668,
   746391699344481846260,757008935466410443776,767741576345836061720,767741576460994872296,777135522201129190412,
   812295124490668475392,820689271247475835904,861368597984929907724,877953103457968718836,903526793943468475380,
   907859256783522497536,907859256784059368448,954489527344241320972,954489527421013853196,979532356004740072448,
   1006006203462807716840,1006006203463344587788,1006006203468176425996,1023178428843447813132,1036083493574201574388,
   1086073449438148297740,1139229436511359337460,1160975066641834443776,1200717081552357426176,1217796983139562685416,
   1217796983140636435468,1217796983140904862708,1217796983147615749132,1217796983152984458252,1217796983199960663052,
   1217796983322098795508,1224462310587668366324,1286485884674739536896,1385288105080882463756,1432449800380182692876,
   1535483152672613205016,1535483152787772015604,1535483153056475907060,1587276800169739289588,1612129914711906976756,
   1612129914712443847692,1641378542493341058048,1641378542503810040832,1733610011079523435532,1733610011194682246132,
   1959064712006527353856,1959064712007869531136,2211847255492548101120,2282474956666234209292,2498789602149355488244,
   2500928811972356473868,2912123220551454950412,2953114984358304809972,3195464939325104325644,3370817094401235354636,
   3441600169742335738892,3485008114749269869568,3540848246547961349108,3888078029599115576308,3888078029599652447244,
   4076972508771392685068,4517633969710899921908,4588369757256718222324,4588369757257255093260,4659605444362651042828,
   4818240237638625788940,5422618804030642586612,5422618804031179457548,5696147179870294639604,6031651840639023186956,
   6134847322500590732300,6134847322501127603188,6343706258821001249792,7118028157151843714060,7677415763286830351372,
   7677415763401989161972,8129617698256307880972,8405019570865696670720,9517109189450989044724,9593864037904022504460,
   9593864037928181695476,9795323560032905200640,9841116161044008403956,10748382068593938924556,10748382068709097735156,
   11066068238089542697972,11066068238090079568908,12827408037959392297972,13078080645014889694196,13078080645015426565132,
   13713452984045423035392,14151344731231545721856,15433607365317734958080,15433607365318271828992,16366003359080719057908,
   17167009084895433589772,18055163967410645500928,20635395539319851582476,20635395539320388453364,21337921052394106389504,
   21953259128498253988852,23138142679645382771724,23138142679669541962740,28009330612199204324340,35316112511703374103540,
   35316112513046893560844,37222229528119053648896,37222229528119590519808,47599977732279241802752,47599977732394400613376,
   60731006072195637052416]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem r6p0_eq : tabulate r6p0 factor = p6r0 :=
  same_rows (by decide +kernel)

def checkedRows : List Term := (meld (meld p0r0 (meld p0r1 (meld p0r2 (meld p0r3 [])))) (meld (meld p1r0 (meld p1r1 [])) (meld [] (meld [] (meld [] (meld (meld p5r0 []) (meld (meld p6r0 []) [])))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma openRow : target = (.add (.add r0p0 (.add r0p1 (.add r0p2 (.add r0p3 .empty)))) (.add (.add r1p0 (.add r1p1 .empty)) (.add .empty (.add .empty (.add .empty (.add (.add r5p0 .empty) (.add (.add r6p0 .empty) .empty))))))) := by rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma entriesChecked : original = checkedRows := by
  have h : tabulate (.add (.add r0p0 (.add r0p1 (.add r0p2 (.add r0p3 .empty)))) (.add (.add r1p0 (.add r1p1 .empty)) (.add .empty (.add .empty (.add .empty (.add (.add r5p0 .empty) (.add (.add r6p0 .empty) .empty))))))) factor = (meld (meld p0r0 (meld p0r1 (meld p0r2 (meld p0r3 [])))) (meld (meld p1r0 (meld p1r1 [])) (meld [] (meld [] (meld [] (meld (meld p5r0 []) (meld (meld p6r0 []) []))))))) := (joinParts (joinParts r0p0_eq (joinParts r0p1_eq (joinParts r0p2_eq (joinParts r0p3_eq emptyPart)))) (joinParts (joinParts r1p0_eq (joinParts r1p1_eq emptyPart)) (joinParts emptyPart (joinParts emptyPart (joinParts emptyPart (joinParts (joinParts r5p0_eq emptyPart) (joinParts (joinParts r6p0_eq emptyPart) emptyPart)))))))
  rw [← openRow] at h
  exact h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkRest : pass (meld checkedRows (totals budget)) = true := by decide +kernel

theorem arithmetic : checkStar = true :=
  (congrArg (fun l => pass (meld l (totals budget))) entriesChecked).trans checkRest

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

end

noncomputable section

namespace ThreeFlux
open ComplexConjugate

/- We encode monomials by products of small primes. The coefficient
   and both directions of a phase are represented separately. -/
def mag (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∏ r ∈ Finset.range 68, f r ^ m.factorization r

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

lemma mag_prime (f : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) (hp : p < 68) :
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

end ThreeFlux

namespace ThreeFlux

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

end ThreeFlux

namespace ThreeFlux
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

end ThreeFlux

namespace ThreeFlux

def rule : ℕ → ℕ × ℕ × ℕ
  | 0 => (15,59,49)
  | 1 => (143,61,289)
  | _ => (437,67,841)

def bound : ℕ → ℕ × ℕ × ℕ
  | 0 => (7,4,2)
  | 1 => (29,4,2)
  | 2 => (49,12,1)
  | 3 => (49,20,1)
  | 4 => (289,44,1)
  | 5 => (289,52,1)
  | 6 => (841,76,1)
  | 7 => (841,92,1)
  | 8 => (1681,148,1)
  | 9 => (2809,188,1)
  | 10 => (49,15,1)
  | 11 => (289,143,1)
  | _ => (841,437,1)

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

end ThreeFlux

namespace ThreeFlux

def pathTable : Fin 8 → Fin 8 → List Term :=
  ![![[⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], [], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,-1⟩], [], [], [], [], [⟨2,⟨0,0⟩,-1⟩]],
    ![[], [⟨2,⟨0,0⟩,1⟩], [⟨1,⟨0,0⟩,1⟩], [], [], [⟨2,⟨0,0⟩,1⟩], [⟨2,⟨0,0⟩,1⟩], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [⟨1,⟨0,0⟩,1⟩, ⟨3,⟨0,0⟩,1⟩, ⟨11,⟨0,0⟩,1⟩], [⟨7,⟨1,0⟩,-1⟩], [⟨17,⟨2,0⟩,1⟩], [], []],
    ![[⟨2,⟨0,0⟩,-1⟩], [], [], [⟨7,⟨0,1⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨5,⟨0,0⟩,1⟩, ⟨43,⟨0,0⟩,1⟩], [], [], [⟨53,⟨10,0⟩,1⟩]],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [⟨17,⟨0,2⟩,1⟩], [], [⟨1,⟨0,0⟩,1⟩, ⟨13,⟨0,0⟩,1⟩, ⟨19,⟨0,0⟩,1⟩], [⟨29,⟨4,0⟩,-1⟩], []],
    ![[], [], [⟨2,⟨0,0⟩,-1⟩], [], [], [⟨29,⟨0,4⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨23,⟨0,0⟩,1⟩, ⟨31,⟨0,0⟩,1⟩], [⟨41,⟨6,0⟩,1⟩]],
    ![[], [⟨2,⟨0,0⟩,1⟩], [], [], [⟨53,⟨0,10⟩,-1⟩], [], [⟨41,⟨0,6⟩,-1⟩], [⟨1,⟨0,0⟩,1⟩, ⟨37,⟨0,0⟩,1⟩, ⟨47,⟨0,0⟩,1⟩]]]

def target : Expr := unfoldDet 8 pathTable
def factor : Term := ⟨1,nilNote,1⟩
def original : List Term := tabulate target factor

end ThreeFlux

namespace ThreeFlux

def budget : ProofTree :=
    (.branch
    (.branch
    (.branch
    (.leaf [.sub 0 116 ⟨4,0⟩ 2,
      .sub 0 328 ⟨6,0⟩ 2,
      .sub 0 464 ⟨4,0⟩ 4,
      .sub 0 4292 ⟨4,0⟩ 2,
      .sub 0 5452 ⟨4,0⟩ 2,
      .sub 0 4264 ⟨6,0⟩ 2,
      .sub 0 6232 ⟨6,0⟩ 2,
      .sub 0 9512 ⟨34,0⟩ 2])
    (.leaf [.sub 0 17168 ⟨4,0⟩ 2,
      .sub 0 21808 ⟨4,0⟩ 2,
      .sub 1 328 ⟨6,0⟩ 2,
      .sub 1 424 ⟨10,0⟩ 2,
      .sub 1 1640 ⟨6,0⟩ 2,
      .sub 1 9752 ⟨10,0⟩ 2,
      .sub 1 13144 ⟨10,0⟩ 2,
      .sub 1 1312 ⟨6,0⟩ 2]))
    (.branch
    (.leaf [.sub 1 14104 ⟨6,0⟩ 2,
      .sub 1 1696 ⟨10,0⟩ 2,
      .sub 1 34768 ⟨6,10⟩ 2,
      .sub 2 28 ⟨1,0⟩ 2,
      .sub 2 424 ⟨10,0⟩ 2,
      .sub 2 112 ⟨1,0⟩ 4,
      .sub 2 1036 ⟨1,0⟩ 2,
      .sub 2 1316 ⟨1,0⟩ 2])
    (.leaf [.sub 2 1272 ⟨10,0⟩ 2,
      .sub 2 2968 ⟨21,0⟩ 2,
      .sub 2 4664 ⟨10,0⟩ 2,
      .sub 2 4144 ⟨1,0⟩ 2,
      .sub 2 5264 ⟨1,0⟩ 2,
      .split2 50456 ⟨10,2⟩ ⟨1,0⟩ 2,
      .split2 161704 ⟨4,0⟩ ⟨20,0⟩ 2,
      .split2 7499023 ⟨10,104⟩ ⟨1,0⟩ 2])))
    (.branch
    (.branch
    (.leaf [.split2 591056 ⟨6,10⟩ ⟨2,0⟩ 2,
      .split2 808520 ⟨6,0⟩ ⟨14,0⟩ 2,
      .split2 1160488 ⟨0,2⟩ ⟨21,0⟩ 2,
      .split2 1131928 ⟨0,34⟩ ⟨1,2⟩ 2,
      .split2 1463224 ⟨10,0⟩ ⟨1,14⟩ 2,
      .split2 1564136 ⟨10,2⟩ ⟨1,0⟩ 2,
      .split2 6953272 ⟨4,0⟩ ⟨20,0⟩ 2,
      .split2 29996092 ⟨10,104⟩ ⟨1,0⟩ 2])
    (.leaf [.split2 29996092 ⟨0,4⟩ ⟨21,20⟩ 2,
      .pair 50456 448 68432 [(9,906304),(5,589568)] ⟨1,0⟩ 2,
      .drop 0 7208 ⟨2,10⟩ 2,
      .pair 161704 1856 188848 [(8,15555136),(4,7965952)] ⟨4,0⟩ 2,
      .drop 1 5576 ⟨20,0⟩ 2,
      .pair 7499023 393484 894292 [(12,66867236569),(9,10402628117),(5,6767107564)] ⟨1,0⟩ 2,
      .drop 0 1071289 ⟨104,10⟩ 2,
      .pair 591056 457232 764048 [] ⟨2,0⟩ 2]))
    (.branch
    (.leaf [.pair 591056 382448 451984 [(11,1208813824)] ⟨6,10⟩ 2,
      .pair 808520 85280 124640 [(6,777294400),(5,204409600)] ⟨6,0⟩ 2,
      .pair 808520 39440 1459280 [(8,388878400)] ⟨14,0⟩ 2,
      .pair 1160488 31280 17573104 [(3,27484334656)] ⟨2,0⟩ 2,
      .pair 1160488 887432 273056 [(5,4659973696)] ⟨21,0⟩ 2,
      .pair 1131928 114144 418528 [(4,4433429056),(2,3981038336)] ⟨34,0⟩ 2,
      .pair 1131928 43792 3200624 [(7,1523497024)] ⟨1,2⟩ 2,
      .pair 1463224 55216 2595152 [(9,762201664)] ⟨1,14⟩ 2])
    (.branch
    (.leaf [.pair 1463224 96672 429088 [(12,2545807936),(4,3849543488),(2,3456732928)] ⟨10,0⟩ 2,
      .pair 1564136 13888 2121392 [(9,870958144),(5,566574848)] ⟨1,0⟩ 2,
      .drop 0 223448 ⟨2,10⟩ 2,
      .pair 6953272 79808 8120464 [(8,28761446464),(4,14729045248)] ⟨4,0⟩ 2])
    (.leaf [.drop 1 239768 ⟨20,0⟩ 2,
      .pair 29996092 3910128 944240 [(10,18362561944336),(8,163853913840),(4,83911346880)] ⟨4,0⟩ 2,
      .drop 0 4285156 ⟨104,10⟩ 2,
      .pair 29996092 1573936 3577168 [(12,1069875785104),(9,166442049872),(5,108273721024)] ⟨1,0⟩ 2,
      .drop 1 1034348 ⟨21,20⟩ 2])))))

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

end ThreeFlux

namespace ThreeFlux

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

theorem admissible (v : Fin 19 → ℝ) (hp : ∀ i, 0 ≤ v i)
    (h3 : 2 * v 3 ≤ (v 0)^2)
    (h9 : 2 * v 9 ≤ (v 0)^2)
    (hsq1 : (v 3)^2 ≤ (v 0)^2 * v 1)
    (hsq2 : (v 3)^2 ≤ (v 0)^2 * v 2)
    (hsq4 : (v 6)^2 ≤ (v 0)^2 * v 4)
    (hsq5 : (v 6)^2 ≤ (v 0)^2 * v 5)
    (hsq7 : (v 9)^2 ≤ (v 0)^2 * v 7)
    (hsq8 : (v 9)^2 ≤ (v 0)^2 * v 8)
    (hsq11 : (v 12)^2 ≤ (v 0)^2 * v 11)
    (hsq14 : (v 15)^2 ≤ (v 0)^2 * v 14)
    (he : v 1 * v 2 = v 16 + (v 3)^2)
    (hf : v 4 * v 5 = v 17 + (v 6)^2)
    (hg : v 7 * v 8 = v 18 + (v 9)^2)
    : Valid (par v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold par
    split <;> first | apply hp | exact le_rfl
  · intro i
    rcases i with _|⟨_|i⟩
    · change mag (par v) (3*5) = mag (par v) 59 + mag (par v) (7*7)
      rw [mag_mul,mag_mul,a3,a5,a7,a59,← sq,he]
    · change mag (par v) (11*13) = mag (par v) 61 + mag (par v) (17*17)
      rw [mag_mul,mag_mul,a11,a13,a17,a61,← sq,hf]
    · change mag (par v) (19*23) = mag (par v) 67 + mag (par v) (29*29)
      rw [mag_mul,mag_mul,a19,a23,a29,a67,← sq,hg]
  · intro i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · change ((2:ℕ):ℝ) * mag (par v) (7) ≤ mag (par v) (2*2)
      rw [mag_mul,a2,a7,← sq]; push_cast; exact h3
    · change ((2:ℕ):ℝ) * mag (par v) (29) ≤ mag (par v) (2*2)
      rw [mag_mul,a2,a29,← sq]; push_cast; exact h9
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) ((2*2)*3)
      rw [mag_mul,mag_mul,mag_mul,a7,a3,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq1
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) ((2*2)*5)
      rw [mag_mul,mag_mul,mag_mul,a7,a5,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq2
    · change ((1:ℕ):ℝ) * mag (par v) (17*17) ≤ mag (par v) ((2*2)*11)
      rw [mag_mul,mag_mul,mag_mul,a17,a11,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq4
    · change ((1:ℕ):ℝ) * mag (par v) (17*17) ≤ mag (par v) ((2*2)*13)
      rw [mag_mul,mag_mul,mag_mul,a17,a13,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq5
    · change ((1:ℕ):ℝ) * mag (par v) (29*29) ≤ mag (par v) ((2*2)*19)
      rw [mag_mul,mag_mul,mag_mul,a29,a19,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq7
    · change ((1:ℕ):ℝ) * mag (par v) (29*29) ≤ mag (par v) ((2*2)*23)
      rw [mag_mul,mag_mul,mag_mul,a29,a23,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq8
    · change ((1:ℕ):ℝ) * mag (par v) (41*41) ≤ mag (par v) ((2*2)*37)
      rw [mag_mul,mag_mul,mag_mul,a41,a37,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq11
    · change ((1:ℕ):ℝ) * mag (par v) (53*53) ≤ mag (par v) ((2*2)*47)
      rw [mag_mul,mag_mul,mag_mul,a53,a47,a2,Nat.cast_one,one_mul,← sq,← sq]
      exact hsq14
    · change ((1:ℕ):ℝ) * mag (par v) (7*7) ≤ mag (par v) (3*5)
      rw [mag_mul,mag_mul,a7,a3,a5,Nat.cast_one,one_mul,← sq,he]
      exact le_add_of_nonneg_left (hp 16)
    · change ((1:ℕ):ℝ) * mag (par v) (17*17) ≤ mag (par v) (11*13)
      rw [mag_mul,mag_mul,a17,a11,a13,Nat.cast_one,one_mul,← sq,hf]
      exact le_add_of_nonneg_left (hp 17)
    · change ((1:ℕ):ℝ) * mag (par v) (29*29) ≤ mag (par v) (19*23)
      rw [mag_mul,mag_mul,a29,a19,a23,Nat.cast_one,one_mul,← sq,hg]
      exact le_add_of_nonneg_left (hp 18)

end ThreeFlux

namespace ThreeFlux
open Matrix
open scoped Matrix

def amplitude (v : Fin 19 → ℝ) (θ : Fin 6 → ℝ) (c : ℂ) (l : List (Fin 19)) (u : List (Fin 6 × ℤ)) : ℂ :=
  let P (l:List (Fin 19)):= l.foldr (fun i r => v i*r) 1
  let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
  let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I)
  c*(P l:ℂ)*E (A θ u)

def originalMatrix (v : Fin 19 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![(amplitude v θ 1 [] []), (Complex.I * amplitude v θ 1 [0] []), 0, (Complex.I * amplitude v θ 1 [0] []), (Complex.I * amplitude v θ 1 [0] []), 0, 0, 0;
    (Complex.I * amplitude v θ 1 [0] []), (amplitude v θ 1 [] []), (Complex.I * amplitude v θ 1 [0] []), 0, 0, 0, 0, (Complex.I * amplitude v θ 1 [0] []);
    0, (Complex.I * amplitude v θ 1 [0] []), (amplitude v θ 1 [] []), 0, 0, (Complex.I * amplitude v θ 1 [0] []), (Complex.I * amplitude v θ 1 [0] []), 0;
    (Complex.I * amplitude v θ 1 [0] []), 0, 0, (amplitude v θ 1 [] [] + amplitude v θ 1 [1] [] + amplitude v θ 1 [4] []), (amplitude v θ (-1) [3] [(0,1)]), (amplitude v θ 1 [6] [(1,1)]), 0, 0;
    (Complex.I * amplitude v θ 1 [0] []), 0, 0, (amplitude v θ (-1) [3] [(0,-1)]), (amplitude v θ 1 [] [] + amplitude v θ 1 [2] [] + amplitude v θ 1 [13] []), 0, 0, (Complex.I * amplitude v θ (-1) [15] [(4,1)]);
    0, 0, (Complex.I * amplitude v θ 1 [0] []), (amplitude v θ 1 [6] [(1,-1)]), 0, (amplitude v θ 1 [] [] + amplitude v θ 1 [5] [] + amplitude v θ 1 [7] []), (amplitude v θ (-1) [9] [(2,1)]), 0;
    0, 0, (Complex.I * amplitude v θ 1 [0] []), 0, 0, (amplitude v θ (-1) [9] [(2,-1)]), (amplitude v θ 1 [] [] + amplitude v θ 1 [8] [] + amplitude v θ 1 [10] []), (Complex.I * amplitude v θ (-1) [12] [(3,1)]);
    0, (Complex.I * amplitude v θ 1 [0] []), 0, 0, (Complex.I * amplitude v θ (-1) [15] [(4,-1)]), 0, (Complex.I * amplitude v θ (-1) [12] [(3,-1)]), (amplitude v θ 1 [] [] + amplitude v θ 1 [11] [] + amplitude v θ 1 [14] [])]

def lhs : Fin 8 → ℂ := ![1,Complex.I,1,Complex.I,Complex.I,Complex.I,Complex.I,1]
def rhs : Fin 8 → ℂ := ![1,(-Complex.I),1,(-Complex.I),(-Complex.I),(-Complex.I),(-Complex.I),1]

lemma inverse : (diagonal lhs)*(diagonal rhs) = 1 := by
  rw [diagonal_mul_diagonal]
  suffices h : (fun i => lhs i * rhs i) = fun _ => (1:ℂ) by
    rw [h,diagonal_one]
  funext i
  fin_cases i <;> norm_num [lhs,rhs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
lemma entries (v : Fin 19 → ℝ) (θ : Fin 6 → ℝ) :
    (Matrix.of fun i j => entryVal (par v) (phaseAt θ) (pathTable i j)) =
    (diagonal lhs) * (originalMatrix v θ * diagonal rhs) := by
  ext i j : 1
  rw [of_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨3,⟨0,0⟩,1⟩, ⟨11,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [1] [] + amplitude v θ 1 [4] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,a3,a11] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨7,⟨1,0⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [3] [(0,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a7,z2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨17,⟨2,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [6] [(1,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a17,z3] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨7,⟨0,1⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [3] [(0,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a7,z2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨5,⟨0,0⟩,1⟩, ⟨43,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [2] [] + amplitude v θ 1 [13] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,a5,a43] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨53,⟨10,0⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [15] [(4,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a53,z11] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨17,⟨0,2⟩,1⟩] = Complex.I*((amplitude v θ 1 [6] [(1,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a17,z3] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨13,⟨0,0⟩,1⟩, ⟨19,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [5] [] + amplitude v θ 1 [7] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,a13,a19] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨29,⟨4,0⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [9] [(2,1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a29,z5] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*1)
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,-1⟩] = Complex.I*((Complex.I * amplitude v θ 1 [0] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change (0:ℂ) = Complex.I*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨29,⟨0,4⟩,-1⟩] = Complex.I*((amplitude v θ (-1) [9] [(2,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a29,z5] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨23,⟨0,0⟩,1⟩, ⟨31,⟨0,0⟩,1⟩] = Complex.I*((amplitude v θ 1 [] [] + amplitude v θ 1 [8] [] + amplitude v θ 1 [10] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,a23,a31] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨41,⟨6,0⟩,1⟩] = Complex.I*((Complex.I * amplitude v θ (-1) [12] [(3,1)])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a41,z7] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*1)
    simp
  · change entryVal (par v) (phaseAt θ) [⟨2,⟨0,0⟩,1⟩] = 1*((Complex.I * amplitude v θ 1 [0] [])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*1)
    simp
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨53,⟨0,10⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [15] [(4,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a53,z11] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change (0:ℂ) = 1*(0*(-Complex.I))
    simp
  · change entryVal (par v) (phaseAt θ) [⟨41,⟨0,6⟩,-1⟩] = 1*((Complex.I * amplitude v θ (-1) [12] [(3,-1)])*(-Complex.I))
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,a41,z7] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · change entryVal (par v) (phaseAt θ) [⟨1,⟨0,0⟩,1⟩, ⟨37,⟨0,0⟩,1⟩, ⟨47,⟨0,0⟩,1⟩] = 1*((amplitude v θ 1 [] [] + amplitude v θ 1 [11] [] + amplitude v θ 1 [14] [])*1)
    norm_num [amplitude,List.foldr,entryVal,eval,wave,ang,arg_one,mag_one,a37,a47] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma determinant (v : Fin 19 → ℝ) (θ : Fin 6 → ℝ) :
    value (par v) (phaseAt θ) target = (originalMatrix v θ).det := by
  rw [target,value_det,entries,det_mul,det_mul,mul_left_comm]
  have h := congrArg Matrix.det inverse
  rw [det_mul,det_one] at h
  rw [h,mul_one]

end ThreeFlux

end

end ClusterBaseC
