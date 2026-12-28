import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Sqrt

/-!
# Two exclusion lemmas for the crystalline kernel problem

By @bigdog69-lab with OpenAI Codex (GPT-6).
For the geometry and the interpretation of the scalar constraints, see the
accompanying paper. Only the interval exclusions are asserted in this file.
The target statements are at the end, and the assumptions are in the definitions
of Pass, Extra, rowData, and dataOK. All finite checks are kernel reductions.
-/

namespace CrystalSites

/-- The cosine of a short turn of a regular pentagon. -/
def shortCos (c : ℝ) := 309/1000 ≤ c ∧ 4*c^2+2*c-1 = 0

end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep

/-- Endpoints in units of 10⁻⁸, always rounded outwards. -/
structure Box where
  lo : ℤ
  hi : ℤ

def res : ℤ := 100000000
def pin (z : ℤ) : Box := ⟨z,z⟩
def unit : Box := pin res
def two : Box := pin 200000000
def add (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi⟩
def neg (x : Box) : Box := ⟨-x.hi,-x.lo⟩
def sub (x y : Box) : Box := ⟨x.lo-y.hi,x.hi-y.lo⟩
def mul (x y : Box) : Box :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / res, -((-max (max a b) (max c d))/res)⟩

instance : Add Box := ⟨add⟩
instance : Neg Box := ⟨neg⟩
instance : Sub Box := ⟨sub⟩
instance : Mul Box := ⟨mul⟩

def Box.double (x : Box) : Box := ⟨2*x.lo,2*x.hi⟩

def Box.sq (x : Box) : Box :=
  let u := max 0 (max x.lo (-x.hi))
  let v := max x.hi (-x.lo)
  ⟨u*u/res,-((-v*v)/res)⟩

def Box.root (x : Box) : Box :=
  ⟨(Nat.sqrt (x.lo*res).toNat : ℤ),(Nat.sqrt (x.hi*res).toNat : ℤ)+1⟩

def Box.mid (x : Box) : ℤ := (x.lo+x.hi)/2
def Box.left (x : Box) : Box := ⟨x.lo,x.mid⟩
def Box.right (x : Box) : Box := ⟨x.mid,x.hi⟩
def Box.len (x : Box) : ℤ := x.hi-x.lo
def cost : Box := ⟨30901699,30901700⟩
def gap : Box := unit - cost
def sn : Box := unit - cost.sq

def across (w x : Box) (cap : ℤ) : ℤ :=
  let m := w-x.sq
  if 0 < m.lo ∧ m.hi < 72300000 then min cap w.hi else cap

def checkCut (D P Q b k : Box) (top : ℤ) : Bool :=
  let h := pin 275000000 + pin 49000000 * pin (138200000-D.hi) +
    pin 97000000 * pin (138200000-top)
  let S := pin 400010000 - h
  let J := cost + gap*k.sq
  let F := (h-two)*b
  decide ((0 < h.lo ∧ ((P-F).sq - h*(D-S)).hi < 0) ∨
    ((0 < k.lo ∨ k.hi < 0 ∨ b.hi < 30000000) ∧
      0 < (h-unit+J.sq).lo ∧
      0 < ((h-unit+J.sq)*(Q.sq+pin 72300000-S) - (F+Q*J).sq).lo))

def scanRow (hidden : Bool) (a b k D base prod g : Box) : Bool :=
  let P := gap*(a*k-b)+g
  let Q := gap*(a*k-b)-g
  let w := base+(prod+gap*(b-a)*g).double
  let v := base+(gap*(b+a)*g-prod).double
  let h := a+gap*k*P
  let j := sn*(k*a-b)-gap*g
  let top := across w (h+j) (across v (h-j) D.hi)
  decide ((D-P.sq).hi < 72300000 ∨ w.hi < 99900000 ∨ v.hi < 99900000) ||
    if hidden then checkCut D P Q b k top else decide (top < D.lo)

def checkRegion (hidden : Bool) (a b k : Box) : Bool :=
  let D := (gap*(unit-a.sq)).double
  let F := k-a*b
  let G2 := sn*((unit-a.sq)*(unit-b.sq)-F.sq)
  let base := unit+(gap.sq*(unit-a.sq-b.sq+a*b*k)).double
  let prod := sn*F
  let a1 := scanRow hidden a b k D base prod G2.root
  let a2 := scanRow hidden a b k D base prod (-G2.root)
  decide (G2.hi < 0) || (if hidden then a1 && a2 else a1 || a2)

def checkTile (hidden : Bool) : ℕ → Box → Box → Box → Bool
  | 0, a, b, k => checkRegion hidden a b k
  | d+1, a, b, k =>
    checkRegion hidden a b k ||
      if b.len ≤ a.len ∧ k.len ≤ a.len then
        checkTile hidden d a.left b k && checkTile hidden d a.right b k
      else if k.len ≤ b.len then
        checkTile hidden d a b.left k && checkTile hidden d a b.right k
      else
        checkTile hidden d a b k.left && checkTile hidden d a b k.right

end Sweep

end
end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep

def Contains (A : Box) (x : ℝ) : Prop := (A.lo : ℝ) ≤ x*res ∧ x*res ≤ (A.hi : ℝ)

variable {A B : Box} {x y : ℝ}

lemma res_pos : 0 < (res : ℝ) := by norm_num [res]

lemma self_pin (a : ℤ) : Contains (pin a) ((a : ℝ)/res) := by
  rw [Contains,div_mul_cancel₀ _ res_pos.ne']
  exact ⟨le_rfl,le_rfl⟩

lemma unit_in : Contains unit 1 := by norm_num [Contains,unit,pin,res]
lemma two_in : Contains two 2 := by norm_num [Contains,two,pin,res]

lemma Contains.neg (h : Contains A x) : Contains (-A) (-x) := by
  change ((-A.hi : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((-A.lo : ℤ) : ℝ)
  rw [Int.cast_neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

lemma Contains.add (h : Contains A x) (g : Contains B y) : Contains (A+B) (x+y) := by
  change ((A.lo+B.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((A.hi+B.hi : ℤ) : ℝ)
  rw [Int.cast_add,Int.cast_add,add_mul]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

lemma Contains.sub (h : Contains A x) (g : Contains B y) : Contains (A-B) (x-y) := by
  change ((A.lo-B.hi : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((A.hi-B.lo : ℤ) : ℝ)
  rw [Int.cast_sub,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub h.1 g.2,sub_le_sub h.2 g.1⟩

lemma Contains.double (h : Contains A x) : Contains A.double (2*x) := by
  rw [Contains,Box.double]
  push_cast
  rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by norm_num),mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩

lemma round_down (z : ℤ) : ((z/res : ℤ) : ℝ) * res ≤ z := by
  exact_mod_cast Int.ediv_mul_le z (show res ≠ 0 by decide)

lemma round_out {l u : ℤ}
    (h : (l : ℝ) ≤ x*res*res) (g : x*res*res ≤ (u : ℝ)) :
    Contains ⟨l/res,-((-u)/res)⟩ x := by
  refine ⟨le_of_mul_le_mul_right ((round_down _).trans h) res_pos,?_⟩
  apply le_of_mul_le_mul_right _ res_pos
  have e := round_down (-u)
  rw [Int.cast_neg] at e
  change _ ≤ ((-((-u)/res) : ℤ) : ℝ) * res
  rw [Int.cast_neg,neg_mul]
  linarith only [g,e]

lemma product_low {l u p q x y : ℝ} (h : l ≤ x) (g : x ≤ u) (f : p ≤ y) (k : y ≤ q) :
    min (min (l*p) (l*q)) (min (u*p) (u*q)) ≤ x*y := by
  rcases le_total 0 y with yy|yy
  · apply le_trans _ (mul_le_mul_of_nonneg_right h yy)
    apply min_le_of_left_le
    rcases le_total 0 l with t|t
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left f t)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_left k t)
  apply le_trans _ (mul_le_mul_of_nonpos_right g yy)
  apply min_le_of_right_le
  rcases le_total 0 u with t|t
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left f t)
  exact min_le_of_right_le (mul_le_mul_of_nonpos_left k t)

lemma product_high {l u p q x y : ℝ} (h : l ≤ x) (g : x ≤ u) (f : p ≤ y) (k : y ≤ q) :
    x*y ≤ max (max (l*p) (l*q)) (max (u*p) (u*q)) := by
  rcases le_total 0 y with yy|yy
  · apply le_trans (mul_le_mul_of_nonneg_right g yy)
    apply le_max_of_le_right
    rcases le_total 0 u with t|t
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left k t)
    exact le_max_of_le_left (mul_le_mul_of_nonpos_left f t)
  apply le_trans (mul_le_mul_of_nonpos_right h yy)
  apply le_max_of_le_left
  rcases le_total 0 l with t|t
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left k t)
  exact le_max_of_le_left (mul_le_mul_of_nonpos_left f t)

lemma Contains.mul (h : Contains A x) (g : Contains B y) : Contains (A*B) (x*y) := by
  change Contains (Sweep.mul A B) _
  unfold Sweep.mul
  apply round_out <;> push_cast <;>
    rw [show x*y*res*res = x*res*(y*res) by ring]
  · exact product_low h.1 h.2 g.1 g.2
  exact product_high h.1 h.2 g.1 g.2

lemma Contains.sq (h : Contains A x) : Contains A.sq (x^2) := by
  simp only [Box.sq,neg_mul]
  apply round_out <;> push_cast <;> rw [show x^2*res*res = (x*res)^2 by ring,←pow_two]
  · rw [←sq_abs (x*(res:ℝ))]
    apply (sq_le_sq₀ (le_max_left _ _) (abs_nonneg _)).mpr
    exact max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
      ((neg_le_neg h.2).trans (neg_le_abs _)))
  exact sq_le_sq' (neg_le.mp (le_max_of_le_right (neg_le_neg h.1))) (le_max_of_le_left h.2)

lemma lower_root (z : ℤ) (h : (z : ℝ) ≤ x^2) :
    (Nat.sqrt z.toNat : ℝ)^2 ≤ x^2 := by
  have d : ((z.toNat : ℤ) : ℝ) = max (z : ℝ) 0 := by
    rw [Int.toNat_eq_max,Int.cast_max,Int.cast_zero]
  have a := max_le h (sq_nonneg _)
  rw [← d,Int.cast_natCast] at a
  exact le_trans (by exact_mod_cast Nat.sqrt_le' z.toNat) a

lemma upper_root (z : ℤ) (h : x^2 ≤ (z : ℝ)) :
    x^2 ≤ ((Nat.sqrt z.toNat : ℝ)+1)^2 := by
  have t : (z : ℝ) ≤ (z.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat z
  exact (h.trans t).trans (by exact_mod_cast (Nat.lt_succ_sqrt' z.toNat).le)

lemma Contains.root (h : Contains A (x^2)) (e : 0 ≤ x) : Contains A.root x := by
  have n := mul_nonneg e res_pos.le
  have l : ((A.lo*res : ℤ) : ℝ) ≤ (x*res)^2 := by
    rw [Int.cast_mul,mul_pow,pow_two (res : ℝ),←mul_assoc]
    exact mul_le_mul_of_nonneg_right h.1 res_pos.le
  have g : (x*res)^2 ≤ ((A.hi*res : ℤ) : ℝ) := by
    rw [Int.cast_mul,mul_pow,pow_two (res : ℝ),←mul_assoc]
    exact mul_le_mul_of_nonneg_right h.2 res_pos.le
  rw [Contains,Box.root]
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_one]
  exact ⟨(sq_le_sq₀ (by positivity) n).mp (lower_root _ l),
    (sq_le_sq₀ n (by positivity)).mp (upper_root _ g)⟩

lemma Contains.split (h : Contains A x) : Contains A.left x ∨ Contains A.right x := by
  rcases le_total (x*res) (A.mid : ℝ) with d|d
  · exact Or.inl ⟨h.1,d⟩
  exact Or.inr ⟨d,h.2⟩

end Sweep

end
end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep

/-- A contact visible at squared range l is axial or has a definite radial component. -/
def Pass (l w x : ℝ) : Prop :=
  999/1000 ≤ w ∧ (w ≤ l → w-x^2 = 0 ∨ 723/1000 ≤ w-x^2)

def slope (d l : ℝ) := 275/100 + 49/100*(1382/1000-d) + 97/100*(1382/1000-l)

/-- The overlap constraint from a point covering the bisector. -/
def Extra (d p q b k c l : ℝ) : Prop :=
  ∃ t : ℝ, (∀ h : ℝ, h ≤ slope d l →
    h*t^2 - 2*(p-(h-2)*b)*t + (d-(40001/10000-h)) ≤ 0) ∧
    ((k = 0 ∧ 3/10 ≤ b) ∨ 723/1000 ≤ d+t^2-2*p*t-(q+(c+(1-c)*k^2)*t)^2)

variable {A B : Box} {x y z c d p q b k w l : ℝ}

lemma pos_of_lo (h : Contains A x) (g : 0 < A.lo) : 0 < x := by
  have t : 0 < (A.lo : ℝ) := by exact_mod_cast g
  exact pos_of_mul_pos_left (t.trans_le h.1) res_pos.le

lemma neg_of_hi (h : Contains A x) (g : A.hi < 0) : x < 0 := by
  have t : (A.hi : ℝ) < 0 := by exact_mod_cast g
  by_contra! m
  exact t.not_ge ((mul_nonneg m res_pos.le).trans h.2)

lemma below (h : Contains A x) (g : A.hi < 72300000) : x < 723/1000 := by
  have t : (A.hi : ℝ) < 72300000 := by exact_mod_cast g
  have a := h.2.trans_lt t
  norm_num [res] at a
  linarith only [a]

lemma below_short (h : Contains A x) (g : A.hi < 99900000) : x < 999/1000 := by
  have t : (A.hi : ℝ) < 99900000 := by exact_mod_cast g
  have a := h.2.trans_lt t
  norm_num [res] at a
  linarith only [a]

lemma across_bound (hw : Contains A w) (hx : Contains B x) (hp : Pass l w x)
    {u : ℤ} (hl : l*res ≤ (u : ℝ)) : l*res ≤ (across A B u : ℝ) := by
  dsimp only [across]
  split
  · rename_i e
    rw [Int.cast_min]
    refine le_min hl ?_
    suffices r : l ≤ w from (mul_le_mul_of_nonneg_right r res_pos.le).trans hw.2
    by_contra! i
    have m := hw.sub hx.sq
    rcases hp.2 i.le with f|f
    · exact (pos_of_lo m e.1).ne' f
    exact (below m e.2).not_ge f
  exact hl

lemma cost_in (hc : shortCos c) : Contains cost c := by
  rcases hc with ⟨h,t⟩
  rw [Contains,cost]
  norm_num [res]
  constructor
  · nlinarith only [t,h]
  · nlinarith only [t,h]

lemma disc_nonneg (h : 0 < x) (u : x*w^2-2*y*w+z ≤ 0) : 0 ≤ y^2-x*z := by
  nlinarith only [sq_nonneg (x*w-y),mul_nonpos_of_nonneg_of_nonpos h.le u]

lemma extra_disc (t e : ℝ)
    (u : e*t^2 - 2*(p-(e-2)*b)*t + (d-(40001/10000-e)) ≤ 0)
    (v : 723/1000 ≤ d+t^2-2*p*t-(q+(c+(1-c)*k^2)*t)^2)
    (h : 0 < e-1+(c+(1-c)*k^2)^2) :
    (e-1+(c+(1-c)*k^2)^2)*(q^2+723/1000-(40001/10000-e)) -
      ((e-2)*b + q*(c+(1-c)*k^2))^2 ≤ 0 := by
  let J := c+(1-c)*k^2
  have m : (e-1+J^2)*t^2-2*(-((e-2)*b+q*J))*t +
      (q^2+723/1000-(40001/10000-e)) ≤ 0 := by
    dsimp only [J]
    linarith only [u,v]
  have r := disc_nonneg h m
  dsimp only [J] at r
  linarith only [r]

lemma slope_in (D : Box) (u : ℤ) :
    Contains (pin 275000000 + pin 49000000 * pin (138200000-D.hi) +
      pin 97000000 * pin (138200000-u))
      (slope ((D.hi : ℝ)/res) ((u : ℝ)/res)) := by
  have r := ((self_pin 275000000).add
    ((self_pin 49000000).mul (self_pin (138200000-D.hi)))).add
    ((self_pin 97000000).mul (self_pin (138200000-u)))
  unfold slope
  norm_num [Int.cast_sub,res,sub_div] at r ⊢
  exact r

lemma checkCut_sound {D P Q B K : Box} {u : ℤ} (hd : Contains D d)
    (hp : Contains P p) (hq : Contains Q q) (hb : Contains B b) (hk : Contains K k)
    (hc : shortCos c) (ul : l*res ≤ (u : ℝ)) (r : Extra d p q b k c l) :
    checkCut D P Q B K u = false := by
  let e := slope ((D.hi : ℝ)/res) ((u : ℝ)/res)
  have high : e ≤ slope d l := by
    have hv := (le_div_iff₀ res_pos).mpr hd.2
    have ht := (le_div_iff₀ res_pos).mpr ul
    unfold e slope
    linarith only [hv,ht]
  obtain ⟨t,g,s⟩ := r
  have f := g e high
  have m := slope_in D u
  have a : Contains (pin 400010000) (40001/10000) := by norm_num [Contains,pin,res]
  have w : Contains (pin 72300000) (723/1000) := by norm_num [Contains,pin,res]
  have j := (cost_in hc).add ((unit_in.sub (cost_in hc)).mul hk.sq)
  have h := (m.sub two_in).mul hb
  have z := ((hp.sub h).sq).sub (m.mul (hd.sub (a.sub m)))
  have n := ((m.sub unit_in).add j.sq)
  have g2 := (n.mul ((hq.sq.add w).sub (a.sub m))).sub (h.add (hq.mul j)).sq
  dsimp only [checkCut]
  rw [decide_eq_false_iff_not]
  rintro (⟨t1,t2⟩|⟨t1,t2,t3⟩)
  · exact (neg_of_hi z t2).not_ge (disc_nonneg (pos_of_lo m t1) f)
  rcases s with ⟨k0,b0⟩|s
  · rcases t1 with t1|t1|t1
    · exact (pos_of_lo hk t1).ne' k0
    · exact (neg_of_hi hk t1).ne k0
    have d1 : (B.hi : ℝ) < 30000000 := by exact_mod_cast t1
    have d2 := hb.2.trans_lt d1
    norm_num [res] at d2
    linarith only [d2,b0]
  exact (pos_of_lo g2 t3).not_ge (extra_disc t e f s (pos_of_lo n t2))

end Sweep

end
end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep

def rowData (hid : Bool) (a b k c d f u g : ℝ) : Prop :=
  let p := (1-c)*(a*k-b)+g
  let q := (1-c)*(a*k-b)-g
  let h := a+(1-c)*k*p
  let j := (1-c^2)*(k*a-b)-(1-c)*g
  723/1000 ≤ d-p^2 ∧ ∃ l : ℝ, l ≤ d ∧
    Pass l (f+2*(u+(1-c)*(b-a)*g)) (h+j) ∧
    Pass l (f+2*((1-c)*(b+a)*g-u)) (h-j) ∧
    (if hid then Extra d p q b k c l else d ≤ l)

def dataOK (hid : Bool) (a b k c g : ℝ) : Prop :=
  let d := 2*((1-c)*(1-a^2))
  let f := 1+2*((1-c)^2*(1-a^2-b^2+a*b*k))
  let u := (1-c^2)*(k-a*b)
  let pos := rowData hid a b k c d f u g
  let neg := rowData hid a b k c d f u (-g)
  shortCos c ∧ g^2 = (1-c^2)*((1-a^2)*(1-b^2)-(k-a*b)^2) ∧
    (if hid then pos ∨ neg else pos ∧ neg)

variable {A B K D F U G : Box} {a b k c d f u g : ℝ} {hid : Bool}

lemma row_good (ha : Contains A a) (hb : Contains B b) (hk : Contains K k)
    (hd : Contains D d) (hf : Contains F f) (hu : Contains U u) (hg : Contains G g)
    (hc : shortCos c) (r : rowData hid a b k c d f u g) :
    scanRow hid A B K D F U G = false := by
  obtain ⟨size,l,ld,p,q,v⟩ := r
  have t := unit_in.sub (cost_in hc)
  have s := unit_in.sub (cost_in hc).sq
  have pp := (t.mul ((ha.mul hk).sub hb)).add hg
  have qq := (t.mul ((ha.mul hk).sub hb)).sub hg
  have x := ha.add ((t.mul hk).mul pp)
  have y := (s.mul ((hk.mul ha).sub hb)).sub (t.mul hg)
  have w1 := hf.add (hu.add ((t.mul (hb.sub ha)).mul hg)).double
  have w2 := hf.add ((((t.mul (hb.add ha)).mul hg).sub hu).double)
  have e := across_bound w1 (x.add y) p (across_bound w2 (x.sub y) q
      ((mul_le_mul_of_nonneg_right ld res_pos.le).trans hd.2))
  dsimp only [scanRow]
  rw [Bool.or_eq_false_iff,decide_eq_false_iff_not]
  constructor
  · rintro (n|n|n)
    · exact (below (hd.sub pp.sq) n).not_ge size
    · exact (below_short w1 n).not_ge p.1
    exact (below_short w2 n).not_ge q.1
  split
  · rename_i hv
    rw [if_pos hv] at v
    exact checkCut_sound hd pp qq hb hk hc e v
  rename_i hv
  rw [if_neg hv] at v
  rw [decide_eq_false_iff_not,not_lt]
  exact Int.cast_le (R:=ℝ) |>.mp (hd.1.trans ((mul_le_mul_of_nonneg_right v res_pos.le).trans e))

lemma region_good (ha : Contains A a) (hb : Contains B b) (hk : Contains K k)
    (r : dataOK hid a b k c g) : checkRegion hid A B K = false := by
  obtain ⟨hc,area,spec⟩ := r
  have t := unit_in.sub (cost_in hc)
  have s := unit_in.sub (cost_in hc).sq
  have aa := unit_in.sub ha.sq
  have bb := unit_in.sub hb.sq
  have d0 := (t.mul aa).double
  have f0 := hk.sub (ha.mul hb)
  have e := s.mul ((aa.mul bb).sub f0.sq)
  rw [← area] at e
  have f1 := unit_in.add (t.sq.mul ((aa.sub hb.sq).add ((ha.mul hb).mul hk))).double
  have u := s.mul f0
  dsimp only [checkRegion]
  rw [Bool.or_eq_false_iff,decide_eq_false_iff_not]
  refine ⟨fun n => (neg_of_hi e n).not_ge (sq_nonneg _),?_⟩
  rcases le_total 0 g with pos|neg
  · have g0 := e.root pos
    split
    · rename_i h
      rw [if_pos h] at spec
      rcases spec with p|p
      · exact Bool.and_eq_false_iff.mpr (Or.inl (row_good ha hb hk d0 f1 u g0 hc p))
      exact Bool.and_eq_false_iff.mpr (Or.inr (row_good ha hb hk d0 f1 u g0.neg hc p))
    rename_i h
    rw [if_neg h] at spec
    exact Bool.or_eq_false_iff.mpr ⟨row_good ha hb hk d0 f1 u g0 hc spec.1,
      row_good ha hb hk d0 f1 u g0.neg hc spec.2⟩
  have e' := e
  rw [← neg_sq] at e'
  have g0 := e'.root (neg_nonneg.mpr neg)
  have g1 := g0.neg
  rw [neg_neg] at g1
  split
  · rename_i h
    rw [if_pos h] at spec
    rcases spec with p|p
    · exact Bool.and_eq_false_iff.mpr (Or.inr (row_good ha hb hk d0 f1 u g1 hc p))
    exact Bool.and_eq_false_iff.mpr (Or.inl (row_good ha hb hk d0 f1 u g0 hc p))
  rename_i h
  rw [if_neg h] at spec
  exact Bool.or_eq_false_iff.mpr ⟨row_good ha hb hk d0 f1 u g0 hc spec.2,
    row_good ha hb hk d0 f1 u g1 hc spec.1⟩

end Sweep

end
end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep

variable {a b k c g : ℝ} {A B K : Box} {hid : Bool}

lemma tile_good (n : ℕ) (ha : Contains A a) (hb : Contains B b) (hk : Contains K k)
    (r : dataOK hid a b k c g) : checkTile hid n A B K = false := by
  induction n generalizing A B K with
  | zero => exact region_good ha hb hk r
  | succ n ih =>
    rw [checkTile,Bool.or_eq_false_iff]
    refine ⟨region_good ha hb hk r,?_⟩
    split
    · rw [Bool.and_eq_false_iff]
      exact ha.split.imp (fun t => ih t hb hk) (fun t => ih t hb hk)
    split
    · rw [Bool.and_eq_false_iff]
      exact hb.split.imp (fun t => ih ha t hk) (fun t => ih ha t hk)
    rw [Bool.and_eq_false_iff]
    exact hk.split.imp (fun t => ih ha hb t) (fun t => ih ha hb t)

lemma box_a (s : 0 ≤ a) (t : a ≤ 526/1000) : Contains ⟨0,52600000⟩ a := by
  norm_num [Contains,res]
  constructor <;> linarith only [s,t]

lemma box_hidden (s : 0 ≤ a) (t : a ≤ 345/1000) : Contains ⟨0,34500000⟩ a := by
  norm_num [Contains,res]
  constructor <;> linarith only [s,t]

lemma box_k (s : -1 ≤ k) (t : k ≤ 1) : Contains ⟨-100000000,100000000⟩ k := by
  norm_num [Contains,res]
  constructor <;> linarith only [s,t]

lemma contradiction_at {n : ℕ} (cert : checkTile hid n A B K = true)
    (ha : Contains A a) (hb : Contains B b) (hk : Contains K k)
    (h : dataOK hid a b k c g) : False :=
  Bool.false_ne_true ((tile_good n ha hb hk h).symm.trans cert)

end Sweep

end
end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep

variable {d : ℕ} {a b k : Box}

lemma joinA (t : b.len ≤ a.len ∧ k.len ≤ a.len)
    (h : checkTile true d a.left b k = true) (g : checkTile true d a.right b k = true) :
    checkTile true (d+1) a b k = true := by
  rw [checkTile,if_pos t,h,g]
  simp

lemma joinB (t : ¬(b.len ≤ a.len ∧ k.len ≤ a.len)) (p : k.len ≤ b.len)
    (h : checkTile true d a b.left k = true) (g : checkTile true d a b.right k = true) :
    checkTile true (d+1) a b k = true := by
  rw [checkTile,if_neg t,if_pos p,h,g]
  simp

lemma joinK (t : ¬(b.len ≤ a.len ∧ k.len ≤ a.len)) (p : ¬k.len ≤ b.len)
    (h : checkTile true d a b k.left = true) (g : checkTile true d a b k.right = true) :
    checkTile true (d+1) a b k = true := by
  rw [checkTile,if_neg t,if_neg p,h,g]
  simp

end Sweep

end
end CrystalSites

namespace CrystalSites
noncomputable section

open Sweep
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma vis : checkTile false 14 ⟨0,52600000⟩ ⟨0,52600000⟩ ⟨-100000000,100000000⟩ = true := by decide +kernel

end
end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert0 : checkTile true 21 ⟨0,34500000⟩ ⟨0,26300000⟩ ⟨-100000000,-50000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert1 : checkTile true 21 ⟨0,34500000⟩ ⟨26300000,52600000⟩ ⟨-100000000,-50000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert2 : checkTile true 22 ⟨0,34500000⟩ ⟨0,52600000⟩ ⟨-100000000,-50000000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert0 hiddenCert1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert3 : checkTile true 22 ⟨0,34500000⟩ ⟨0,52600000⟩ ⟨-50000000,0⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert4 : checkTile true 23 ⟨0,34500000⟩ ⟨0,52600000⟩ ⟨-100000000,0⟩ = true :=
  joinK (by decide) (by decide) hiddenCert2 hiddenCert3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert5 : checkTile true 22 ⟨0,34500000⟩ ⟨0,52600000⟩ ⟨0,50000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert6 : checkTile true 16 ⟨0,8625000⟩ ⟨0,13150000⟩ ⟨50000000,62500000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert7 : checkTile true 16 ⟨8625000,17250000⟩ ⟨0,13150000⟩ ⟨50000000,62500000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert8 : checkTile true 17 ⟨0,17250000⟩ ⟨0,13150000⟩ ⟨50000000,62500000⟩ = true :=
  joinA (by decide) hiddenCert6 hiddenCert7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert9 : checkTile true 16 ⟨0,8625000⟩ ⟨0,13150000⟩ ⟨62500000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert10 : checkTile true 15 ⟨8625000,17250000⟩ ⟨0,6575000⟩ ⟨62500000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert11 : checkTile true 13 ⟨8625000,12937500⟩ ⟨6575000,13150000⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert12 : checkTile true 13 ⟨12937500,17250000⟩ ⟨6575000,13150000⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert13 : checkTile true 14 ⟨8625000,17250000⟩ ⟨6575000,13150000⟩ ⟨62500000,68750000⟩ = true :=
  joinA (by decide) hiddenCert11 hiddenCert12

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert14 : checkTile true 14 ⟨8625000,17250000⟩ ⟨6575000,13150000⟩ ⟨68750000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert15 : checkTile true 15 ⟨8625000,17250000⟩ ⟨6575000,13150000⟩ ⟨62500000,75000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert13 hiddenCert14

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert16 : checkTile true 16 ⟨8625000,17250000⟩ ⟨0,13150000⟩ ⟨62500000,75000000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert10 hiddenCert15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert17 : checkTile true 17 ⟨0,17250000⟩ ⟨0,13150000⟩ ⟨62500000,75000000⟩ = true :=
  joinA (by decide) hiddenCert9 hiddenCert16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert18 : checkTile true 18 ⟨0,17250000⟩ ⟨0,13150000⟩ ⟨50000000,75000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert8 hiddenCert17

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert19 : checkTile true 18 ⟨0,17250000⟩ ⟨13150000,26300000⟩ ⟨50000000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert20 : checkTile true 19 ⟨0,17250000⟩ ⟨0,26300000⟩ ⟨50000000,75000000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert18 hiddenCert19

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert21 : checkTile true 15 ⟨17250000,25875000⟩ ⟨0,6575000⟩ ⟨50000000,62500000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert22 : checkTile true 15 ⟨17250000,25875000⟩ ⟨6575000,13150000⟩ ⟨50000000,62500000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert23 : checkTile true 16 ⟨17250000,25875000⟩ ⟨0,13150000⟩ ⟨50000000,62500000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert21 hiddenCert22

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert24 : checkTile true 16 ⟨25875000,34500000⟩ ⟨0,13150000⟩ ⟨50000000,62500000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert25 : checkTile true 17 ⟨17250000,34500000⟩ ⟨0,13150000⟩ ⟨50000000,62500000⟩ = true :=
  joinA (by decide) hiddenCert23 hiddenCert24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert26 : checkTile true 13 ⟨17250000,21562500⟩ ⟨0,6575000⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert27 : checkTile true 12 ⟨21562500,25875000⟩ ⟨0,3287500⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert28 : checkTile true 12 ⟨21562500,25875000⟩ ⟨3287500,6575000⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert29 : checkTile true 13 ⟨21562500,25875000⟩ ⟨0,6575000⟩ ⟨62500000,68750000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert27 hiddenCert28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert30 : checkTile true 14 ⟨17250000,25875000⟩ ⟨0,6575000⟩ ⟨62500000,68750000⟩ = true :=
  joinA (by decide) hiddenCert26 hiddenCert29

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert31 : checkTile true 14 ⟨17250000,25875000⟩ ⟨0,6575000⟩ ⟨68750000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert32 : checkTile true 15 ⟨17250000,25875000⟩ ⟨0,6575000⟩ ⟨62500000,75000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert30 hiddenCert31

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert33 : checkTile true 12 ⟨17250000,21562500⟩ ⟨6575000,9862500⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert34 : checkTile true 12 ⟨17250000,21562500⟩ ⟨9862500,13150000⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert35 : checkTile true 13 ⟨17250000,21562500⟩ ⟨6575000,13150000⟩ ⟨62500000,68750000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert33 hiddenCert34

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert36 : checkTile true 11 ⟨21562500,25875000⟩ ⟨6575000,9862500⟩ ⟨62500000,65625000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert37 : checkTile true 11 ⟨21562500,25875000⟩ ⟨6575000,9862500⟩ ⟨65625000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert38 : checkTile true 12 ⟨21562500,25875000⟩ ⟨6575000,9862500⟩ ⟨62500000,68750000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert36 hiddenCert37

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert39 : checkTile true 12 ⟨21562500,25875000⟩ ⟨9862500,13150000⟩ ⟨62500000,68750000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert40 : checkTile true 13 ⟨21562500,25875000⟩ ⟨6575000,13150000⟩ ⟨62500000,68750000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert38 hiddenCert39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert41 : checkTile true 14 ⟨17250000,25875000⟩ ⟨6575000,13150000⟩ ⟨62500000,68750000⟩ = true :=
  joinA (by decide) hiddenCert35 hiddenCert40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert42 : checkTile true 14 ⟨17250000,25875000⟩ ⟨6575000,13150000⟩ ⟨68750000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert43 : checkTile true 15 ⟨17250000,25875000⟩ ⟨6575000,13150000⟩ ⟨62500000,75000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert41 hiddenCert42

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert44 : checkTile true 16 ⟨17250000,25875000⟩ ⟨0,13150000⟩ ⟨62500000,75000000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert32 hiddenCert43

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert45 : checkTile true 15 ⟨25875000,34500000⟩ ⟨0,6575000⟩ ⟨62500000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert46 : checkTile true 15 ⟨25875000,34500000⟩ ⟨6575000,13150000⟩ ⟨62500000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert47 : checkTile true 16 ⟨25875000,34500000⟩ ⟨0,13150000⟩ ⟨62500000,75000000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert45 hiddenCert46

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert48 : checkTile true 17 ⟨17250000,34500000⟩ ⟨0,13150000⟩ ⟨62500000,75000000⟩ = true :=
  joinA (by decide) hiddenCert44 hiddenCert47

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert49 : checkTile true 18 ⟨17250000,34500000⟩ ⟨0,13150000⟩ ⟨50000000,75000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert25 hiddenCert48

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert50 : checkTile true 18 ⟨17250000,34500000⟩ ⟨13150000,26300000⟩ ⟨50000000,75000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert51 : checkTile true 19 ⟨17250000,34500000⟩ ⟨0,26300000⟩ ⟨50000000,75000000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert49 hiddenCert50

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert52 : checkTile true 20 ⟨0,34500000⟩ ⟨0,26300000⟩ ⟨50000000,75000000⟩ = true :=
  joinA (by decide) hiddenCert20 hiddenCert51

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert53 : checkTile true 20 ⟨0,34500000⟩ ⟨0,26300000⟩ ⟨75000000,100000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert54 : checkTile true 21 ⟨0,34500000⟩ ⟨0,26300000⟩ ⟨50000000,100000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert52 hiddenCert53

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert55 : checkTile true 21 ⟨0,34500000⟩ ⟨26300000,52600000⟩ ⟨50000000,100000000⟩ = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert56 : checkTile true 22 ⟨0,34500000⟩ ⟨0,52600000⟩ ⟨50000000,100000000⟩ = true :=
  joinB (by decide) (by decide) hiddenCert54 hiddenCert55

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert57 : checkTile true 23 ⟨0,34500000⟩ ⟨0,52600000⟩ ⟨0,100000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert5 hiddenCert56

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma hiddenCert58 : checkTile true 24 ⟨0,34500000⟩ ⟨0,52600000⟩ ⟨-100000000,100000000⟩ = true :=
  joinK (by decide) (by decide) hiddenCert4 hiddenCert57
end Sweep

end
end CrystalSites

namespace CrystalSites
noncomputable section

namespace Sweep

variable {a b k c g : ℝ}

/-- The inequalities from a satellite on one side of a hidden chord
have no simultaneous solution. The geometric reduction to these inequalities
is a distinct assertion. -/
theorem hidden_impossible (ha : 0 ≤ a) (sa : a ≤ 345/1000)
    (hb : 0 ≤ b) (sb : b ≤ 526/1000) (hk : -1 ≤ k) (sk : k ≤ 1) :
    ¬ dataOK true a b k c g :=
  contradiction_at hiddenCert58 (box_hidden ha sa) (box_a hb sb) (box_k hk sk)

/-- Once the two neighboring sites are visible, the two nonaxial rows
cannot both pass the short-contact and radial tests. -/
theorem visible_impossible (ha : 0 ≤ a) (sa : a ≤ 526/1000)
    (hb : 0 ≤ b) (sb : b ≤ 526/1000) (hk : -1 ≤ k) (sk : k ≤ 1) :
    ¬ dataOK false a b k c g :=
  contradiction_at vis (box_a ha sa) (box_a hb sb) (box_k hk sk)

end Sweep

end
end CrystalSites

#print axioms CrystalSites.Sweep.hidden_impossible
#print axioms CrystalSites.Sweep.visible_impossible
