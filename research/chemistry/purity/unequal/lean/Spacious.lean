import Complete

namespace FermionOffset.Spacious
open private AquilaGeneral.V AquilaGeneral.R AquilaDense.eval AquilaDense.add
  AquilaDense.mul AquilaDense.scale AquilaDense.sumP AquilaDense.good
  AquilaDense.neg AquilaDense.fall from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open AquilaDense

/-- Sum of the absolute values of the coefficients, including zero padding. -/
def budget : Poly → ℕ
 | [] => 0
 | u::p => u.natAbs + budget p

abbrev C := ℤ × ℕ

def radix : ℕ := 1 <<< 832

def code (p : Poly) : C := (AquilaDense.eval radix p, budget p)
def plus (v w : C) : C := (v.1+w.1, v.2+w.2)
def times (v w : C) : C := (v.1*w.1, v.2*w.2)
def byInt (a : ℤ) (w : C) : C := (a*w.1, a.natAbs*w.2)
def total : List C → C
 | [] => (0,0)
 | p::q => plus p (total q)
def fcode (n : ℕ) : ℕ → C
 | 0 => (1,1)
 | j+1 =>
   let a := (n:ℤ)-j
   times (fcode n j) (a+radix, a.natAbs+1)

def kcode (k a c i b : ℕ) : C :=
  total ((List.range (k+1)).map fun r =>
    if r ≤ b ∧ r ≤ i ∧ b-r ≤ k-i then
      byInt (((k.factorial / r.factorial : ℕ) : ℤ) * (-1:ℤ)^r *
          (i.choose r : ℤ) * ((k-i).choose (b-r) : ℤ)) (fcode (a-c+i) r)
    else (0,0))

def bcode (k a : ℕ) (D : Poly) (T : List Poly) (c i : ℕ) : C :=
  plus (byInt ((k.factorial : ℤ) *
      ((if c=0 then 1 else 0) - (if c=k ∧ i=k then 1 else 0))) (code D))
    (total ((List.range (k+1)).map fun b => times (code (entry T c b)) (kcode k a c i b)))

def digits : ℕ → ℤ → Bool
 | 0, z => decide (z=0)
 | j+1, z => decide (2*(z % radix) < (radix:ℤ)) && digits j (z / radix)

def packedRow (k a : ℕ) (D : Poly) (T : List Poly) (c : ℕ) : Bool :=
  (List.range (k+1)).all fun i =>
    let z := bcode k a D T c i
    decide (2*z.2 < radix) && digits 128 z.1


lemma budget_add (p q : Poly) : budget (AquilaDense.add p q) ≤ budget p + budget q := by
  induction p generalizing q with
  | nil => simp [AquilaDense.add,budget]
  | cons x p ih =>
    cases q with
    | nil => simp [AquilaDense.add,budget]
    | cons y q =>
      have h := Int.natAbs_add_le x y
      have g := ih q
      simp only [AquilaDense.add,budget]
      omega

lemma budget_scale (u : ℤ) (p : Poly) : budget (AquilaDense.scale u p) = u.natAbs * budget p := by
  induction p with
  | nil => simp [AquilaDense.scale,budget]
  | cons x p ih =>
    change (u*x).natAbs + budget (AquilaDense.scale u p) = u.natAbs * (x.natAbs + budget p)
    rw [ih,Int.natAbs_mul,Nat.mul_add]

lemma budget_mul (p q : Poly) : budget (AquilaDense.mul p q) ≤ budget p * budget q := by
  induction p with
  | nil => simp [AquilaDense.mul,budget]
  | cons x p ih =>
    apply le_trans (budget_add (AquilaDense.scale x q) (0::AquilaDense.mul p q))
    rw [budget_scale,budget, budget, Nat.add_mul]
    simpa using Nat.add_le_add_left ih (x.natAbs * budget q)

/-- Evaluation at the radix, together with a bound on every coefficient. -/
def Covers (w : C) (p : Poly) : Prop :=
  w.1 = AquilaDense.eval radix p ∧ budget p ≤ w.2

lemma Covers.plus_two {w v : C} {p q : Poly} (h : Covers w p) (j : Covers v q) :
    Covers (plus w v) (AquilaDense.add p q) := by
  exact ⟨by simp only [plus, eval_add, h.1, j.1],
    (budget_add p q).trans (Nat.add_le_add h.2 j.2)⟩

lemma Covers.times_two {w v : C} {p q : Poly} (h : Covers w p) (j : Covers v q) :
    Covers (times w v) (AquilaDense.mul p q) := by
  exact ⟨by simp only [times, eval_mul, h.1, j.1],
    (budget_mul p q).trans (Nat.mul_le_mul h.2 j.2)⟩

lemma Covers.multiple {w : C} {p : Poly} (h : Covers w p) (a : ℤ) :
    Covers (byInt a w) (AquilaDense.scale a p) := by
  exact ⟨by simp only [byInt, eval_scale, h.1],
    (budget_scale a p).le.trans (Nat.mul_le_mul_left _ h.2)⟩

lemma covers_code (p : Poly) : Covers (code p) p := ⟨rfl, le_rfl⟩

lemma covers_total (l : List ℕ) (g : ℕ → C) (f : ℕ → Poly)
    (h : ∀ i, Covers (g i) (f i)) : Covers (total (l.map g)) (AquilaDense.sumP (l.map f)) := by
  induction l with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons i l ih => exact (h i).plus_two ih

lemma covers_fcode (n j : ℕ) : Covers (fcode n j) (AquilaDense.fall n j) := by
  induction j with
  | zero => simp [Covers, fcode, AquilaDense.fall, AquilaDense.eval, budget]
  | succ j ih =>
    refine Covers.times_two ih ?_
    simp [Covers, AquilaDense.eval, budget]

lemma covers_kcode (k a c i b : ℕ) :
    Covers (kcode k a c i b) (kernelP k a c i b) := by
  unfold kcode kernelP
  apply covers_total
  intro r
  split
  · exact (covers_fcode _ _).multiple _
  · exact ⟨rfl,le_rfl⟩

lemma covers_bcode (k a : ℕ) (D : Poly) (T : List Poly) (c i : ℕ) :
    Covers (bcode k a D T c i) (balance k a D T c i) := by
  unfold bcode balance
  refine ((covers_code _).multiple _).plus_two ?_
  apply covers_total
  intro b
  exact (covers_code _).times_two (covers_kcode _ _ _ _ _)


/-- If every coefficient has absolute value below half a radix, a short
    nonnegative digit identifies the coefficient without a carry. -/
lemma short_digit {b a q : ℤ} (hb : 0 < b) (ha : 2*|a| < b)
    (hd : 2*((a+b*q)%b) < b) :
    0 ≤ a ∧ (a+b*q)/b = q := by
  have hu := le_abs_self a
  have hl := neg_le_abs a
  rw [Int.add_mul_emod_self_left] at hd
  have hnn : 0 ≤ a := by
    by_contra! hneg
    have he : a%b=a+b := by
      calc
        a%b = (a+b)%b := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have ha0 := Int.ediv_eq_zero_of_lt hnn (show a < b by omega)
  exact ⟨hnn, by rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb), ha0, zero_add]⟩

lemma digits_good (p : Poly) (m : ℕ) (hp : 2*budget p < radix)
    (hd : digits m (AquilaDense.eval radix p) = true) : AquilaDense.good p = true := by
  induction p generalizing m with
  | nil => rfl
  | cons a p ih =>
    have hb : 0 < (radix:ℤ) := by exact_mod_cast (show 0 < radix by decide +kernel)
    rw [budget] at hp
    have ha : 2*|a| < (radix:ℤ) := by
      rw [← Int.natCast_natAbs]
      omega
    rw [AquilaDense.eval] at hd
    have hpair : 2*((a+radix*AquilaDense.eval radix p) % radix) < (radix:ℤ) ∧
        digits (m-1) ((a+radix*AquilaDense.eval radix p) / radix) = true := by
      cases m with
      | zero =>
        have e : a+radix*AquilaDense.eval radix p = 0 := of_decide_eq_true hd
        simp [e,digits,show 0 < radix by decide +kernel]
      | succ m => simpa [digits] using hd
    obtain ⟨ha0,hq⟩ := short_digit hb ha hpair.1
    have ht := hpair.2
    rw [hq] at ht
    have hh := ih _ (by omega) ht
    simpa [AquilaDense.good,ha0] using hh

theorem packed_sound (k a : ℕ) (D : Poly) (T : List Poly) (c : ℕ)
    (h : packedRow k a D T c = true) : row k a D T false c = true := by
  rw [packedRow, List.all_eq_true] at h
  rw [row,List.all_eq_true]
  intro i hi
  have he := Bool.and_eq_true_iff.mp (h i hi)
  have hb : 2*(bcode k a D T c i).2 < radix := of_decide_eq_true he.1
  have hc := covers_bcode k a D T c i
  exact digits_good _ 128 ((Nat.mul_le_mul_left _ hc.2).trans_lt hb)
    (hc.1 ▸ he.2)



end FermionOffset.Spacious
