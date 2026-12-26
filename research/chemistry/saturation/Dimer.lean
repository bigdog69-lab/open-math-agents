import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/- Project definitions by @nlhoahiep, copied without the open problem. -/
namespace OMA.S_fullerene_saturation_number_constant

open BigOperators

/-- The face map on darts: after the dart `(u, v)` comes `(v, rot v u)`. -/
def faceMap {n : ℕ} (rot : Fin n → Fin n → Fin n) (d : Fin n × Fin n) : Fin n × Fin n :=
  (d.2, rot d.2 d.1)

/-- `G` with the rotation system `rot` is a fullerene graph. -/
def IsFullerene {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n) : Prop :=
  -- cubic
  (∀ v, G.degree v = 3) ∧
  -- 3-connected
  4 ≤ n ∧ (∀ a b : Fin n, (G.induce ({a, b} : Set (Fin n))ᶜ).Connected) ∧
  -- `rot v` is a cyclic order on the neighbours of `v`
  (∀ v u, G.Adj v u → G.Adj v (rot v u) ∧ rot v u ≠ u ∧ rot v (rot v (rot v u)) = u) ∧
  -- faces are pentagons and hexagons
  (∀ u v, G.Adj u v →
    Function.minimalPeriod (faceMap rot) (u, v) = 5 ∨
      Function.minimalPeriod (faceMap rot) (u, v) = 6) ∧
  -- Euler's formula `V - E + F = 2`
  ((n : ℚ) - (3 * n / 2 : ℚ) +
      ∑ d ∈ (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2),
        (1 / (Function.minimalPeriod (faceMap rot) d : ℚ)) = 2)

/-- `M` is a maximal matching of `G`. -/
def IsMaximalMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v, v ∈ e → v ∉ e') ∧
  ∀ e ∈ G.edgeSet, ∃ e' ∈ M, ∃ v, v ∈ e ∧ v ∈ e'

end OMA.S_fullerene_saturation_number_constant

/-! # Local charges on matching patterns
Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
The discharging argument is based on Andova, Kardoš and Škrekovski, arXiv 1405.2197.
We retain the exact defect instead of bounding it at the end.
-/

namespace Dimer
inductive Letter | w | x | l | r deriving DecidableEq, Repr
open Letter

def val (p : Bool) : ℤ := if p then 1 else 0
def ok (a b : Letter) : Bool := ((a == r) == (b == l)) && !((a == w) && (b == w))
def paid (a b c : Letter) : Bool := b == w && (a == x || c == x)
def unit (a b c : Letter) : ℤ := val (b == x) - val (paid a b c)
def cost5 (a b c d e : Letter) : ℤ :=
  unit e a b + unit a b c + unit b c d + unit c d e + unit d e a
def cost6 (a b c d e f : Letter) : ℤ :=
  unit f a b + unit a b c + unit b c d + unit c d e + unit d e f + unit e f a

def every (p : Letter → Bool) := p w && p x && p l && p r
theorem every_use {p : Letter → Bool} (h : every p) (t : Letter) : p t := by
  simp only [every, Bool.and_eq_true] at h
  cases t
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem table5 : every fun a => every fun b => every fun c => every fun d =>
    every fun e => !(ok a b && ok b c && ok c d && ok d e && ok e a) ||
      decide (-1 ≤ cost5 a b c d e ∧ cost5 a b c d e ≤ 5) := by
  decide +kernel

private theorem table6 : every fun a => every fun b => every fun c => every fun d =>
    every fun e => every fun f =>
    !(ok a b && ok b c && ok c d && ok d e && ok e f && ok f a) ||
      decide (0 ≤ cost6 a b c d e f ∧ cost6 a b c d e f ≤ 6) := by
  decide +kernel

theorem bounds5 {a b c d e : Letter} (h1 : ok a b) (h2 : ok b c) (h3 : ok c d)
    (h4 : ok d e) (h5 : ok e a) :
    -1 ≤ cost5 a b c d e ∧ cost5 a b c d e ≤ 5 := by
  have h := every_use (every_use (every_use (every_use (every_use table5 a) b) c) d) e
  simpa only [h1,h2,h3,h4,h5,Bool.and_self,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using h

theorem bounds6 {a b c d e f : Letter} (h1 : ok a b) (h2 : ok b c) (h3 : ok c d)
    (h4 : ok d e) (h5 : ok e f) (h6 : ok f a) :
    0 ≤ cost6 a b c d e f ∧ cost6 a b c d e f ≤ 6 := by
  have h := every_use (every_use (every_use (every_use (every_use (every_use table6 a) b) c) d) e) f
  simpa only [h1,h2,h3,h4,h5,h6,Bool.and_self,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using h

end Dimer

/-! # Darts of a fullerene, with the project's rotation and Euler conventions -/

namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph
abbrev Arc (n : ℕ) := Fin n × Fin n
abbrev RingOrder (n : ℕ) := Fin n → Fin n → Fin n
abbrev Matching (n : ℕ) := Finset (Sym2 (Fin n))
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n}

def arcs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Arc n) :=
  univ.filter fun a => G.Adj a.1 a.2

def turn (r : RingOrder n) (d : Arc n) : Arc n := (d.1, r d.1 d.2)
def back (r : RingOrder n) (d : Arc n) : Arc n := (turn r (turn r d)).swap

@[simp] theorem arc_iff : d ∈ arcs G ↔ G.Adj d.1 d.2 := by simp [arcs]

theorem turnArc (h : IsFullerene G r) (hd : d ∈ arcs G) : turn r d ∈ arcs G :=
  arc_iff.mpr (h.2.2.2.1 _ _ (arc_iff.mp hd)).1

theorem revArc (hd : d ∈ arcs G) : d.swap ∈ arcs G :=
  arc_iff.mpr (arc_iff.mp hd).symm

theorem faceArc (h : IsFullerene G r) (hd : d ∈ arcs G) : faceMap r d ∈ arcs G :=
  turnArc h (revArc hd)

theorem backArc (h : IsFullerene G r) (hd : d ∈ arcs G) : back r d ∈ arcs G :=
  revArc (turnArc h (turnArc h hd))

theorem turn3 (h : IsFullerene G r) (hd : d ∈ arcs G) :
    turn r (turn r (turn r d)) = d :=
  Prod.ext rfl (h.2.2.2.1 _ _ (arc_iff.mp hd)).2.2

theorem backFace (h : IsFullerene G r) (hd : d ∈ arcs G) :
    back r (faceMap r d) = d := by
  change (turn r (turn r (turn r d.swap))).swap = d
  rw [turn3 h (revArc hd)]
  rfl

theorem faceBack (h : IsFullerene G r) (hd : d ∈ arcs G) :
    faceMap r (back r d) = d := turn3 h hd

theorem length_choices (h : IsFullerene G r) (hd : d ∈ arcs G) :
    minimalPeriod (faceMap r) d = 5 ∨ minimalPeriod (faceMap r) d = 6 :=
  h.2.2.2.2.1 _ _ (arc_iff.mp hd)

theorem period_face (h : IsFullerene G r) (hd : d ∈ arcs G) :
    minimalPeriod (faceMap r) (faceMap r d) = minimalPeriod (faceMap r) d := by
  apply minimalPeriod_apply
  refine ⟨minimalPeriod (faceMap r) d, ?_, isPeriodicPt_minimalPeriod _ _⟩
  rcases length_choices h hd with v | v <;> omega

theorem sum_turn (h : IsFullerene G r) (f : Arc n → ℤ) :
    ∑ d ∈ arcs G, f (turn r d) = ∑ d ∈ arcs G, f d :=
  sum_nbij' (turn r) (fun d => turn r (turn r d))
    (fun _ hd => turnArc h hd) (fun _ hd => turnArc h (turnArc h hd))
    (fun _ hd => turn3 h hd) (fun _ hd => turn3 h hd) (fun _ _ => rfl)

theorem sum_face (h : IsFullerene G r) (f : Arc n → ℤ) :
    ∑ d ∈ arcs G, f (faceMap r d) = ∑ d ∈ arcs G, f d :=
  sum_nbij' (faceMap r) (back r) (fun _ hd => faceArc h hd) (fun _ hd => backArc h hd)
    (fun _ hd => backFace h hd) (fun _ hd => faceBack h hd) (fun _ _ => rfl)

theorem card_arcs (h : IsFullerene G r) : #(arcs G) = 3 * n := by
  calc
    _ = ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then (1 : ℕ) else 0 := by
      rw [sum_boole]; rfl
    _ = ∑ _i : Fin n, 3 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_boole]
      have a : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
      rw [a, card_neighborFinset_eq_degree, h.1 i]
      rfl
    _ = _ := by simp [mul_comm]

noncomputable def fives (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : RingOrder n) :=
  (arcs G).filter fun d => minimalPeriod (faceMap r) d = 5

theorem card_fives (h : IsFullerene G r) : #(fives G r) = 60 := by
  have e := h.2.2.2.2.2
  have v :
      (∑ d ∈ arcs G, 1 / (minimalPeriod (faceMap r) d : ℚ)) =
      (∑ _d ∈ arcs G, (1:ℚ) / 6) +
      ∑ d ∈ arcs G, if minimalPeriod (faceMap r) d = 5 then (1:ℚ) / 30 else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    rcases length_choices h hd with q|q <;> norm_num [q]
  rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_arcs h, Nat.cast_mul, Nat.cast_ofNat] at v
  change (n : ℚ) - (3*n/2:ℚ) + ∑ d ∈ arcs G, 1 / (minimalPeriod (faceMap r) d : ℚ) = 2 at e
  unfold fives
  rw [v] at e
  have q : ((#((arcs G).filter fun d => minimalPeriod (faceMap r) d = 5) : ℕ) : ℚ) = 60 := by
    linarith
  exact_mod_cast q
end Dimer

/-! # Reading a maximal matching as a cyclic word on each face -/
namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph Letter
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n} {M : Matching n}

def bond (M : Matching n) (d : Arc n) : Bool := decide (s(d.1,d.2) ∈ M)

def code (r : RingOrder n) (M : Matching n) (d : Arc n) : Letter :=
  if bond M d then Letter.r else if bond M (turn r d) then x
    else if bond M (turn r (turn r d)) then l else w

theorem revBond (M : Matching n) (d : Arc n) :
    bond M d.swap = bond M d := by
  simp only [bond, Prod.fst_swap, Prod.snd_swap]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [Sym2.eq_swap]

theorem apart (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G)
    (a : bond M d) : bond M (turn r d) = false := by
  have ha := (h.2.2.2.1 _ _ (arc_iff.mp hd)).2.1
  simp only [bond, decide_eq_true_eq] at a
  apply Bool.eq_false_iff.mpr
  intro b
  simp only [bond, decide_eq_true_eq] at b
  have e : s(d.1,d.2) = s((turn r d).1,(turn r d).2) := by
    by_contra hn
    exact m.2.1 _ a _ b hn d.1 (by simp) (by simp [turn])
  rcases Sym2.eq_iff.mp e with t | t
  · exact ha t.2.symm
  · exact (arc_iff.mp hd).ne t.2.symm

theorem apart2 (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G)
    (a : bond M d) : bond M (turn r (turn r d)) = false := by
  apply Bool.eq_false_iff.mpr
  intro b
  have hb := apart h m (turnArc h (turnArc h hd)) b
  rw [turn3 h hd, a] at hb
  contradiction

theorem rightCode : code r M d = Letter.r ↔ bond M d := by
  unfold code
  split_ifs <;> simp_all

theorem leftCode (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    code r M (faceMap r d) = l ↔ bond M d := by
  change code r M (turn r d.swap) = l ↔ _
  unfold code
  rw [turn3 h (revArc hd), revBond]
  constructor
  · intro hl
    split at hl
    · contradiction
    split at hl
    · contradiction
    split at hl
    · assumption
    contradiction
  · intro hb
    have e : bond M d.swap := (revBond _ _).trans hb
    simp [apart h m (revArc hd) e, apart2 h m (revArc hd) e, hb]

theorem neighbours (h : IsFullerene G r) (hd : d ∈ arcs G) :
    G.neighborFinset d.1 = {d.2,(turn r d).2,(turn r (turn r d)).2} := by
  have p := turnArc h hd
  have q := turnArc h p
  have e1 : (turn r d).2 ≠ d.2 := (h.2.2.2.1 _ _ (arc_iff.mp hd)).2.1
  have e2 : (turn r (turn r d)).2 ≠ (turn r d).2 := (h.2.2.2.1 _ _ (arc_iff.mp p)).2.1
  have e3 : d.2 ≠ (turn r (turn r d)).2 := by
    have a : (turn r (turn r (turn r d))).2 ≠ (turn r (turn r d)).2 :=
      (h.2.2.2.1 _ _ (arc_iff.mp q)).2.1
    rwa [turn3 h hd] at a
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    rw [mem_insert,mem_insert,mem_singleton] at hi
    rw [mem_neighborFinset]
    rcases hi with rfl|rfl|rfl
    · exact arc_iff.mp hd
    · exact arc_iff.mp p
    · exact arc_iff.mp q
  · simp [card_neighborFinset_eq_degree, h.1, e1.symm,e3,e2.symm]

theorem white (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    code r M d = w ↔ ∀ e ∈ M, d.1 ∉ e := by
  have nb := neighbours h hd
  constructor
  · intro c e he hi
    induction e using Sym2.inductionOn with
    | _ u v =>
      have uv := G.mem_edgeSet.mp (m.1 _ he)
      have ep : ∃ y, G.Adj d.1 y ∧ s(u,v) = s(d.1,y) := by
        rcases Sym2.mem_iff.mp hi with hu|hv
        · subst u; exact ⟨v,uv,rfl⟩
        · subst v; exact ⟨u,uv.symm,Sym2.eq_swap⟩
      obtain ⟨y,hy,ee⟩ := ep
      rw [ee] at he
      have hh := (G.mem_neighborFinset d.1 y).mpr hy
      rw [nb,mem_insert,mem_insert,mem_singleton] at hh
      unfold code at c
      split_ifs at c with h1 h2 h3
      try contradiction
      simp only [bond, decide_eq_true_eq] at h1 h2 h3
      rcases hh with rfl|rfl|rfl
      · exact h1 he
      · exact h2 he
      · exact h3 he
  · intro u
    have v (e : Arc n) (a : e.1 = d.1) : bond M e = false := by
      simp only [bond,decide_eq_false_iff_not]
      exact fun hm => u _ hm (by simp [a])
    simp [code,v d rfl,v (turn r d) rfl,v (turn r (turn r d)) rfl]

theorem valid (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    ok (code r M d) (code r M (faceMap r d)) := by
  have e : (code r M d == Letter.r) = (code r M (faceMap r d) == l) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, rightCode,leftCode h m hd]
  have q : ¬(code r M d = w ∧ code r M (faceMap r d) = w) := by
    rintro ⟨a,b⟩
    obtain ⟨f,hf,v,hv,hvf⟩ := m.2.2 _ (G.mem_edgeSet.mpr (arc_iff.mp hd))
    rcases Sym2.mem_iff.mp hv with hv|hv
    · subst v; exact (white h m hd).mp a _ hf hvf
    · subst v; exact (white h m (faceArc h hd)).mp b _ hf hvf
  unfold ok
  rw [e]
  simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact not_and_or.mp q

end Dimer

/-! # Charge at a vertex and the exact contribution from white vertices -/
namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph Letter
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n} {M : Matching n}

def W (r : RingOrder n) (M : Matching n) (d : Arc n) : Bool := code r M d == w
def X (r : RingOrder n) (M : Matching n) (d : Arc n) : Bool := code r M d == x
def claim (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  val (W r M d && (X r M (back r d) || X r M (faceMap r d)))

def surplus (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  claim r M d + claim r M (turn r d) + claim r M (turn r (turn r d)) -
    2 * val (W r M d)

def net (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  val (X r M d) - claim r M d

theorem turnWhite (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    W r M (turn r d) = W r M d := by
  apply Bool.eq_iff_iff.mpr
  simp only [W, beq_iff_eq, white h m hd, white h m (turnArc h hd)]
  rfl

theorem isX (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    X r M d = bond M (turn r d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [X, beq_iff_eq]
  constructor
  · intro hc
    unfold code at hc
    split_ifs at hc
    assumption
  · intro b
    have a : bond M d = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      rw [apart h m hd hb] at b
      contradiction
    simp [code, a,b]

theorem one_entry (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    val (W r M d) + val (bond M d) + val (bond M (turn r d)) +
      val (bond M (turn r (turn r d))) = 1 := by
  by_cases a : bond M d = true
  · simp [W, code, val,a,apart h m hd a,apart2 h m hd a]
  by_cases b : bond M (turn r d) = true
  · simp [W, code, val,a,b,apart h m (turnArc h hd) b]
  cases c : bond M (turn r (turn r d)) <;> simp [W, code, val,a,b,c]

theorem edge_choice (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G)
    (hw : W r M d) : X r M (faceMap r d) = !X r M d.swap := by
  have ha := (white h m hd).mp (beq_iff_eq.mp hw)
  have nb : bond M d = false := by
    apply Bool.eq_false_iff.mpr
    exact fun hp => ha _ (of_decide_eq_true hp) (by simp)
  have nw : W r M d.swap = false := by
    apply Bool.eq_false_iff.mpr
    intro b
    have hb := (white h m (revArc hd)).mp (beq_iff_eq.mp b)
    obtain ⟨e,he,i,hi,hi'⟩ := m.2.2 _ (G.mem_edgeSet.mpr (arc_iff.mp hd))
    rcases Sym2.mem_iff.mp hi with t|t
    · subst i; exact ha _ he hi'
    · subst i; exact hb _ he hi'
  have u := one_entry h m (revArc hd)
  rw [nw, revBond, nb] at u
  rw [isX h m (faceArc h hd), isX h m (revArc hd)]
  change bond M (turn r (turn r d.swap)) = _
  cases a : bond M (turn r d.swap) <;> cases b : bond M (turn r (turn r d.swap)) <;>
    first | rfl | norm_num [val,a,b] at u

theorem back_turn (h : IsFullerene G r) (hd : d ∈ arcs G) :
    back r (turn r d) = d.swap := by unfold back; rw [turn3 h hd]

theorem surplus_bounds (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    0 ≤ surplus r M d ∧ surplus r M d ≤ 1 := by
  have hd1 := turnArc h hd
  have hd2 := turnArc h hd1
  have ht := turnWhite h m hd
  have ht2 := (turnWhite h m hd1).trans ht
  unfold surplus claim
  rw [ht,ht2]
  by_cases hw : W r M d = true
  · rw [edge_choice h m hd hw,edge_choice h m hd1 (ht.trans hw),
      edge_choice h m hd2 (ht2.trans hw),back_turn h hd,back_turn h hd1]
    unfold back
    cases a : X r M d.swap <;> cases b : X r M (turn r d).swap <;>
      cases c : X r M (turn r (turn r d)).swap <;> norm_num [val,hw,a,b,c]
  · simp [hw,val]

end Dimer

/-! # Face charges and their sum over darts -/
namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph Letter
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n} {M : Matching n}

def scan (r : RingOrder n) (f : Arc n → ℤ) : ℕ → Arc n → ℤ
  | 0, _ => 0
  | k+1, d => f d + scan r f k (faceMap r d)

theorem next_net (h : IsFullerene G r) (hd : d ∈ arcs G) (M : Matching n) :
    net r M (faceMap r d) =
      unit (code r M d) (code r M (faceMap r d)) (code r M (faceMap r (faceMap r d))) := by
  unfold net claim
  rw [backFace h hd]
  rfl

theorem bound5 (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G)
    (hp : minimalPeriod (faceMap r) d = 5) :
    -1 ≤ scan r (net r M) 5 (faceMap r d) ∧ scan r (net r M) 5 (faceMap r d) ≤ 5 := by
  have a0 := hd
  have a1 := faceArc h a0
  have a2 := faceArc h a1
  have a3 := faceArc h a2
  have a4 := faceArc h a3
  have z : (faceMap r (faceMap r (faceMap r (faceMap r (faceMap r d))))) = d := by
    have z := iterate_minimalPeriod (f := faceMap r) (x := d)
    rw [hp] at z
    exact z
  have last := valid h m a4
  rw [z] at last
  have q := bounds5
    (valid h m a1) (valid h m a2) (valid h m a3)
    last (valid h m a0)
  simp only [scan,add_zero]
  rw [next_net h a4 M]
  rw [next_net h a3 M]
  rw [next_net h a2 M]
  rw [next_net h a1 M]
  rw [next_net h a0 M]
  simp only [z]
  simpa only [cost5,add_assoc] using q

theorem bound6 (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G)
    (hp : minimalPeriod (faceMap r) d = 6) :
    0 ≤ scan r (net r M) 6 (faceMap r d) ∧ scan r (net r M) 6 (faceMap r d) ≤ 6 := by
  have a0 := hd
  have a1 := faceArc h a0
  have a2 := faceArc h a1
  have a3 := faceArc h a2
  have a4 := faceArc h a3
  have a5 := faceArc h a4
  have z : (faceMap r (faceMap r (faceMap r (faceMap r (faceMap r (faceMap r d)))))) = d := by
    have z := iterate_minimalPeriod (f := faceMap r) (x := d)
    rw [hp] at z
    exact z
  have last := valid h m a5
  rw [z] at last
  have q := bounds6
    (valid h m a1) (valid h m a2) (valid h m a3) (valid h m a4)
    last (valid h m a0)
  simp only [scan,add_zero]
  rw [next_net h a5 M]
  rw [next_net h a4 M]
  rw [next_net h a3 M]
  rw [next_net h a2 M]
  rw [next_net h a1 M]
  rw [next_net h a0 M]
  simp only [z]
  simpa only [cost6,add_assoc] using q

noncomputable def mask (r : RingOrder n) (p : ℕ) (f : Arc n → ℤ) (d : Arc n) : ℤ :=
  if minimalPeriod (faceMap r) d = p then f d else 0

theorem sum_mask_face (h : IsFullerene G r) (p : ℕ) (f : Arc n → ℤ) :
    ∑ d ∈ arcs G, mask r p (fun a => f (faceMap r a)) d =
      ∑ d ∈ arcs G, mask r p f d := by
  rw [← sum_face h (mask r p f)]
  refine sum_congr rfl fun a ha => ?_
  simp only [mask,period_face h ha]

theorem sum_scan (h : IsFullerene G r) (p k : ℕ) (f : Arc n → ℤ) :
    ∑ d ∈ arcs G, mask r p (scan r f k) d =
      (k:ℤ) * ∑ d ∈ arcs G, mask r p f d := by
  induction k with
  | zero => simp [mask,scan]
  | succ k ih =>
    have e : (fun d => mask r p (scan r f (k+1)) d) =
        fun d => mask r p f d + mask r p (fun a => scan r f k (faceMap r a)) d := by
      funext d
      unfold mask
      split <;> simp only [scan,add_zero]
    rw [e,sum_add_distrib,sum_mask_face h p (scan r f k),ih]
    push_cast
    ring

noncomputable def faceCharge (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  6 * mask r 5 (fun a => scan r (net r M) 5 (faceMap r a) + 1) d +
  5 * mask r 6 (fun a => scan r (net r M) 6 (faceMap r a)) d

theorem face_bounds (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    0 ≤ faceCharge r M d ∧ faceCharge r M d ≤ 36 := by
  unfold faceCharge mask
  rcases length_choices h hd with hp | hp
  · have e := bound5 h m hd hp
    rw [hp]
    norm_num
    omega
  · have e := bound6 h m hd hp
    rw [hp]
    norm_num
    omega

theorem sum_faces (h : IsFullerene G r) (M : Matching n) :
    ∑ d ∈ arcs G, faceCharge r M d =
      30 * (∑ d ∈ arcs G, net r M d) + 360 := by
  have add (d : Arc n) : mask r 5 (fun a => scan r (net r M) 5 (faceMap r a) + 1) d =
      mask r 5 (fun a => scan r (net r M) 5 (faceMap r a)) d +
      (if minimalPeriod (faceMap r) d = 5 then 1 else 0) := by
    unfold mask
    split <;> simp
  have parts : ∑ d ∈ arcs G, mask r 5 (net r M) d + ∑ d ∈ arcs G, mask r 6 (net r M) d =
      ∑ d ∈ arcs G, net r M d := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rcases length_choices h ha with g|g <;> norm_num [mask,g]
  simp only [faceCharge, add, sum_add_distrib, ← mul_sum]
  rw [sum_mask_face h 5 (scan r (net r M) 5),sum_mask_face h 6 (scan r (net r M) 6),
    sum_scan h, sum_scan h, sum_boole]
  have p : #((arcs G).filter fun d => minimalPeriod (faceMap r) d = 5) = 60 := card_fives h
  rw [p]
  push_cast
  linarith

end Dimer

/-! # Exact defect formula for maximal matchings -/
namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph Letter
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n} {M : Matching n}

def edge (d : Arc n) : Sym2 (Fin n) := s(d.1,d.2)

theorem count_ends (m : IsMaximalMatching G M) {e : Sym2 (Fin n)} (he : e ∈ M) :
    #((arcs G).filter fun d => edge d = e) = 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ab := G.mem_edgeSet.mp (m.1 _ he)
    have t : ((arcs G).filter fun d => edge d = s(a,b)) = {(a,b),(b,a)} := by
      ext ⟨u,v⟩
      simp only [mem_filter, arc_iff, edge, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · exact And.right
      · intro k
        refine ⟨?_, k⟩
        rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ab
        · exact ab.symm
    rw [t]
    simp [ab.ne]

theorem sum_bond (m : IsMaximalMatching G M) :
    ∑ d ∈ arcs G, val (bond M d) = 2 * (#M : ℤ) := by
  have z : #((arcs G).filter fun d => edge d ∈ M) = 2 * #M := by
    rw [← sum_card_fiberwise_eq_card_filter]
    calc
      _ = ∑ _ ∈ M, 2 := sum_congr rfl fun _ he => count_ends m he
      _ = _ := by simp [mul_comm]
  simp only [val,bond,decide_eq_true_eq,sum_boole]
  unfold edge at z
  exact_mod_cast z

theorem white_count (h : IsFullerene G r) (m : IsMaximalMatching G M) :
    ∑ d ∈ arcs G, val (W r M d) = 3 * (n : ℤ) - 6 * (#M : ℤ) := by
  let f := fun d => val (bond M d)
  have z := sum_congr (s₁ := arcs G) (s₂ := arcs G) rfl (fun _ hd => one_entry h m hd)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, card_arcs h] at z
  have a := sum_turn h f
  have b := sum_turn h (fun d => f (turn r d))
  have c := sum_bond m
  unfold f at a b
  push_cast at z
  linarith

theorem sum_X (h : IsFullerene G r) (m : IsMaximalMatching G M) :
    ∑ d ∈ arcs G, val (X r M d) = 2 * (#M : ℤ) := by
  rw [← sum_bond m, ← sum_turn h (fun d => val (bond M d))]
  exact sum_congr rfl fun _ hd => congrArg val (isX h m hd)

theorem sum_surplus (h : IsFullerene G r) (m : IsMaximalMatching G M) :
    ∑ d ∈ arcs G, surplus r M d =
    3 * (∑ d ∈ arcs G, claim r M d) - 6 * (n : ℤ) + 12 * (#M : ℤ) := by
  simp only [surplus, sum_sub_distrib,sum_add_distrib,← mul_sum]
  have b := sum_turn h (fun d => claim r M (turn r d))
  rw [b, sum_turn h, white_count h m]
  ring

noncomputable def defect (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  faceCharge r M d + 10 * surplus r M d

theorem defect_bounds (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    0 ≤ defect r M d ∧ defect r M d ≤ 46 := by
  have a := face_bounds h m hd
  have b := surplus_bounds h m hd
  unfold defect
  omega

theorem defect_identity (h : IsFullerene G r) (m : IsMaximalMatching G M) :
    ∑ d ∈ arcs G, defect r M d = 180 * (#M : ℤ) - 60 * n + 360 := by
  simp only [defect, sum_add_distrib, ← mul_sum]
  rw [sum_faces h, sum_surplus h m]
  simp only [net, sum_sub_distrib]
  rw [sum_X h m]
  ring

theorem saturation_lower_bound (h : IsFullerene G r) (m : IsMaximalMatching G M) :
    (n : ℝ) / 3 - 2 ≤ (#M : ℝ) := by
  have q : (0 : ℤ) ≤ ∑ d ∈ arcs G, defect r M d :=
    sum_nonneg fun _ hd => (defect_bounds h m hd).1
  rw [defect_identity h m] at q
  have p : (n : ℝ) ≤ 3 * #M + 6 := by exact_mod_cast (show n ≤ 3 * #M + 6 by omega)
  linarith

end Dimer

/-! # The bounded defect characterization and a sufficient condition on hexagons -/
namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph Letter
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n} {M : Matching n}

noncomputable def bad (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : RingOrder n) (M : Matching n) : Finset (Arc n) :=
  (arcs G).filter fun d => 0 < defect r M d

theorem bad_bounds (h : IsFullerene G r) (m : IsMaximalMatching G M) :
    (#(bad G r M) : ℤ) ≤ 180 * (#M : ℤ) - 60 * n + 360 ∧
    180 * (#M : ℤ) - 60 * n + 360 ≤ 46 * #(bad G r M) := by
  have a : (#(bad G r M) : ℤ) =
      ∑ d ∈ arcs G, if 0 < defect r M d then (1:ℤ) else 0 := by
    rw [sum_boole]
    rfl
  rw [a,← defect_identity h m,mul_sum]
  constructor
  · refine sum_le_sum fun d hd => ?_
    have z := defect_bounds h m hd
    split <;> omega
  · refine sum_le_sum fun d hd => ?_
    have z := defect_bounds h m hd
    split <;> omega

def BoundedDefects : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : RingOrder n), IsFullerene G r →
      ∃ M : Matching n, IsMaximalMatching G M ∧ #(bad G r M) ≤ K

theorem bounded_defect_iff : BoundedDefects ↔
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (r : Fin n → Fin n → Fin n), IsFullerene G r →
        ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C := by
  constructor
  · rintro ⟨K, q⟩
    refine ⟨46 * (K:ℝ) / 180 - 2, ?_⟩
    intro n G _ r h
    obtain ⟨M,m,hm⟩ := q n G r h
    refine ⟨M,m,?_⟩
    have t := (bad_bounds h m).2
    have b : 180 * (#M : ℝ) - 60 * n + 360 ≤ 46 * K :=
      by exact_mod_cast (show 180 * (#M : ℤ) - 60 * n + 360 ≤ 46 * K by omega)
    linarith
  · rintro ⟨C,q⟩
    obtain ⟨K,hK⟩ := exists_nat_gt (180*C + 360)
    refine ⟨K, ?_⟩
    intro n G _ r h
    obtain ⟨M,m,hm⟩ := q n G r h
    refine ⟨M,m,?_⟩
    have z : (#(bad G r M) : ℝ) ≤ 180 * (#M : ℝ) - 60 * n + 360 := by
      exact_mod_cast (bad_bounds h m).1
    have b : (#(bad G r M) : ℝ) ≤ K := by linarith
    exact_mod_cast b

def Interior (r : RingOrder n) (d : Arc n) : Prop :=
  minimalPeriod (faceMap r) d = 6 ∧
  minimalPeriod (faceMap r) (turn r d) = 6 ∧
  minimalPeriod (faceMap r) (turn r (turn r d)) = 6

def Clean (r : RingOrder n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : Matching n) : Prop :=
  ∀ d ∈ arcs G,
    (minimalPeriod (faceMap r) d = 6 → scan r (net r M) 6 (faceMap r d) = 0) ∧
    (Interior r d → surplus r M d = 0)

noncomputable def anchor (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  mask r 5 (fun a => val (W r M a)) d

private theorem white_surplus (h : IsFullerene G r) (m : IsMaximalMatching G M)
    (hd : d ∈ arcs G) : surplus r M d ≤ val (W r M d) := by
  by_cases p : W r M d = true
  · simpa [p,val] using (surplus_bounds h m hd).2
  · have a := turnWhite h m hd
    have b := turnWhite h m (turnArc h hd)
    simp [surplus,claim,b,a,p,val]

private theorem ancbound (h : IsFullerene G r) (m : IsMaximalMatching G M)
    (c : Clean r G M) (hd : d ∈ arcs G) :
    surplus r M d ≤ anchor r M d + anchor r M (turn r d) +
      anchor r M (turn r (turn r d)) := by
  have a := turnArc h hd
  have b := turnArc h a
  have w := white_surplus h m hd
  have u : 0 ≤ val (W r M d) := by unfold val; split <;> norm_num
  have v := (c d hd).2
  simp only [anchor,mask,turnWhite h m a,turnWhite h m hd]
  rcases length_choices h hd with p|p <;>
    rcases length_choices h a with q|q <;>
    rcases length_choices h b with s|s <;>
    simp [Interior,p,q,s] at v ⊢ <;> omega

private theorem hex_zero (h : IsFullerene G r) (c : Clean r G M) :
    ∑ d ∈ arcs G, mask r 6 (net r M) d = 0 := by
  have z : ∑ d ∈ arcs G, mask r 6 (fun a => scan r (net r M) 6 (faceMap r a)) d = 0 := by
    refine sum_eq_zero fun d hd => ?_
    unfold mask
    split
    · exact (c d hd).1 (by assumption)
    · rfl
  rw [sum_mask_face h 6 (scan r (net r M) 6),sum_scan h] at z
  omega

theorem clean_bound (h : IsFullerene G r) (m : IsMaximalMatching G M)
    (c : Clean r G M) : (#M:ℝ) ≤ (n:ℝ) / 3 + 10 := by
  have w : ∑ d ∈ arcs G, surplus r M d ≤ 3 * ∑ d ∈ arcs G, anchor r M d := by
    have a := sum_le_sum (s := arcs G) (fun _ hd => ancbound h m c hd)
    rw [sum_add_distrib,sum_add_distrib,sum_turn h (fun d => anchor r M (turn r d)),
      sum_turn h] at a
    linarith
  have z : (∑ d ∈ arcs G, net r M d) + (∑ d ∈ arcs G, anchor r M d) ≤ 60 := by
    calc
      _ ≤ (∑ d ∈ arcs G, mask r 6 (net r M) d) +
          ∑ d ∈ arcs G, if minimalPeriod (faceMap r) d = 5 then (1:ℤ) else 0 := by
        rw [← sum_add_distrib,← sum_add_distrib]
        refine sum_le_sum fun d hd => ?_
        rcases length_choices h hd with hp|hp
        · have e : 0 ≤ claim r M d := by unfold claim val; split <;> norm_num
          have t : val (X r M d) + val (W r M d) ≤ 1 := by
            unfold X W
            cases code r M d <;> decide
          simp only [anchor,mask,hp,net]
          split_ifs <;> omega
        · simp [anchor,mask,hp]
      _ = _ := by
        rw [hex_zero h c,sum_boole,zero_add]
        exact_mod_cast card_fives h
  have p := defect_identity h m
  simp only [defect,sum_add_distrib,← mul_sum,sum_faces h] at p
  have a : 3 * #M ≤ n + 30 := by omega
  have b : 3 * (#M:ℝ) ≤ n + 30 := by exact_mod_cast a
  linarith

end Dimer

/-! # From two local tests to an explicit bound on matching size -/

namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph Letter
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n} {M : Matching n}

def rawW (r : RingOrder n) (M : Matching n) (d : Arc n) : Bool :=
  !(bond M d || bond M (turn r d) || bond M (turn r (turn r d)))

def rawClaim (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  val (rawW r M d && (bond M (turn r (back r d)) || bond M (turn r (faceMap r d))))

def rawNet (r : RingOrder n) (M : Matching n) (d : Arc n) : ℤ :=
  val (bond M (turn r d)) - rawClaim r M d

def Tests (r : RingOrder n) (M : Matching n) (d : Arc n) : Prop :=
  minimalPeriod (faceMap r) d = 6 ∧
  rawClaim r M d + rawClaim r M (turn r d) + rawClaim r M (turn r (turn r d)) =
    2 * val (rawW r M d) ∧
  (∑ i ∈ Finset.range 6, rawNet r M ((faceMap r)^[i] d)) = 0

theorem w_eq (r : RingOrder n) (M : Matching n) (d : Arc n) :
    W r M d = rawW r M d := by
  unfold W code rawW
  cases bond M d <;> cases bond M (turn r d) <;>
    cases bond M (turn r (turn r d)) <;> decide

theorem claim_eq (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    claim r M d = rawClaim r M d := by
  unfold claim rawClaim
  rw [w_eq,isX h m (backArc h hd),isX h m (faceArc h hd)]

theorem net_eq (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    net r M d = rawNet r M d := by
  unfold net rawNet
  rw [isX h m hd,claim_eq h m hd]

theorem face_scan_eq (h : IsFullerene G r) (m : IsMaximalMatching G M)
    (hd : d ∈ arcs G) (hp : minimalPeriod (faceMap r) d = 6) :
    scan r (net r M) 6 (faceMap r d) =
      ∑ i ∈ Finset.range 6, rawNet r M ((faceMap r)^[i] d) := by
  have h1 := faceArc h hd
  have h2 := faceArc h h1
  have h3 := faceArc h h2
  have h4 := faceArc h h3
  have h5 := faceArc h h4
  have e : faceMap r (faceMap r (faceMap r (faceMap r (faceMap r (faceMap r d))))) = d := by
    have t := iterate_minimalPeriod (f := faceMap r) (x := d)
    rw [hp] at t
    exact t
  simp only [scan,e,net_eq h m hd,net_eq h m h1,net_eq h m h2,net_eq h m h3,
    net_eq h m h4,net_eq h m h5,sum_range_succ,sum_range_zero,iterate_zero_apply,
    iterate_succ_apply']
  ring

theorem tests_zero (h : IsFullerene G r) (m : IsMaximalMatching G M)
    (hd : d ∈ arcs G) (t : Tests r M d) : defect r M d = 0 := by
  rcases t with ⟨hp,p,z⟩
  have v : surplus r M d = 0 := by
    unfold surplus
    rw [claim_eq h m hd,claim_eq h m (turnArc h hd),claim_eq h m (turnArc h (turnArc h hd)),
      w_eq,p,sub_self]
  unfold defect faceCharge mask
  simp only [v,face_scan_eq h m hd hp,z,hp]
  norm_num

theorem test_bound (h : IsFullerene G r) (m : IsMaximalMatching G M)
    (E : Finset (Arc n))
    (c : ∀ d : Arc n, G.Adj d.1 d.2 → d ∉ E → Tests r M d) :
    180 * M.card + 360 ≤ 60 * n + 46 * E.card := by
  have sub : bad G r M ⊆ E := by
    intro d hd
    obtain ⟨ha,hu⟩ := mem_filter.mp hd
    by_contra hn
    rw [tests_zero h m ha (c d (arc_iff.mp ha) hn)] at hu
    exact lt_irrefl _ hu
  have b := (bad_bounds h m).2
  have v := card_le_card sub
  omega

end Dimer

/-! # The bounded-exception tiling problem is equivalent to the saturation conjecture -/

namespace Dimer
open OMA.S_fullerene_saturation_number_constant Finset Function SimpleGraph Letter
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {r : RingOrder n} {d : Arc n} {M : Matching n}

theorem tests_iff (h : IsFullerene G r) (m : IsMaximalMatching G M) (hd : d ∈ arcs G) :
    Tests r M d ↔ minimalPeriod (faceMap r) d = 6 ∧ defect r M d = 0 := by
  constructor
  · intro t
    exact ⟨t.1,tests_zero h m hd t⟩
  rintro ⟨hp,hz⟩
  have a := (face_bounds h m hd).1
  have b := (surplus_bounds h m hd).1
  unfold defect at hz
  have v : surplus r M d = 0 := by omega
  have f : faceCharge r M d = 0 := by omega
  refine ⟨hp,?_,?_⟩
  · unfold surplus at v
    rw [claim_eq h m hd,claim_eq h m (turnArc h hd),claim_eq h m (turnArc h (turnArc h hd)),
      w_eq] at v
    exact sub_eq_zero.mp v
  · unfold faceCharge mask at f
    simp only [hp,face_scan_eq h m hd hp] at f
    norm_num at f
    omega

def BoundedExceptions : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : RingOrder n),
    IsFullerene G r → ∃ M : Matching n, IsMaximalMatching G M ∧ ∃ E : Finset (Arc n),
      E.card ≤ K ∧ ∀ d : Arc n, G.Adj d.1 d.2 → d ∉ E → Tests r M d

theorem bounded_exceptions_iff_defects : BoundedExceptions ↔ BoundedDefects := by
  constructor
  · rintro ⟨K,q⟩
    refine ⟨K,?_⟩
    intro n G _ r h
    obtain ⟨M,m,E,e,c⟩ := q n G r h
    refine ⟨M,m,le_trans (card_le_card ?_) e⟩
    intro d hd
    obtain ⟨ha,hu⟩ := mem_filter.mp hd
    by_contra hn
    rw [tests_zero h m ha (c d (arc_iff.mp ha) hn)] at hu
    exact lt_irrefl _ hu
  · rintro ⟨K,q⟩
    refine ⟨K+60,?_⟩
    intro n G _ r h
    obtain ⟨M,m,hm⟩ := q n G r h
    let P := (arcs G).filter fun d => minimalPeriod (faceMap r) d = 5
    have p : #P = 60 := card_fives h
    refine ⟨M,m,bad G r M ∪ P,le_trans (card_union_le _ _) (by omega),?_⟩
    intro d adj ne
    have ha := arc_iff.mpr adj
    apply (tests_iff h m ha).mpr
    constructor
    · rcases length_choices h ha with h5|h6
      · exact False.elim (ne (mem_union_right _ (mem_filter.mpr ⟨ha,h5⟩)))
      · exact h6
    · have hn : ¬ 0 < defect r M d := fun x => ne (mem_union_left _ (mem_filter.mpr ⟨ha,x⟩))
      exact le_antisymm (not_lt.mp hn) (defect_bounds h m ha).1

theorem bounded_exceptions_iff : BoundedExceptions ↔
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (r : Fin n → Fin n → Fin n), IsFullerene G r →
        ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C :=
  bounded_exceptions_iff_defects.trans bounded_defect_iff

end Dimer

namespace Dimer
open OMA.S_fullerene_saturation_number_constant

def ProjectH1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n), IsFullerene G rot →
    ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧
      ∃ E : Finset (Fin n × Fin n), E.card ≤ K ∧
        let turn := fun d : Fin n × Fin n => (d.1, rot d.1 d.2)
        let next := faceMap rot
        let prev := fun d => (turn (turn d)).swap
        let bond := fun d : Fin n × Fin n => decide (s(d.1, d.2) ∈ M)
        let W := fun d => !(bond d || bond (turn d) || bond (turn (turn d)))
        let X := fun d => bond (turn d)
        let val := fun b : Bool => if b then (1 : ℤ) else 0
        let q := fun d => val (W d && (X (prev d) || X (next d)))
        let z := fun d => val (X d) - q d
        ∀ d : Fin n × Fin n, G.Adj d.1 d.2 → d ∉ E →
          Function.minimalPeriod next d = 6 ∧
          q d + q (turn d) + q (turn (turn d)) = 2 * val (W d) ∧
          (∑ i ∈ Finset.range 6, z (next^[i] d)) = 0


theorem comparison : ProjectH1 = BoundedExceptions := rfl

theorem project_h1_iff : ProjectH1 ↔
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (r : Fin n → Fin n → Fin n), IsFullerene G r →
        ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C :=
  bounded_exceptions_iff

end Dimer
