import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# No mixing across edges for sparse adjacency inverses
Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
For any graph of maximum degree at most five, the zero diagonal
pattern of the adjacency inverse is constant across edges provided
the inverse is nonzero on edges and zero on distance-two pairs.
See Conduct.propagate_insulation below.
-/
namespace Conduct
open Matrix SimpleGraph
variable {V : Type}
abbrev Mat (V : Type) := Matrix V V ℚ
abbrev Ad (G : SimpleGraph V) [DecidableRel G.Adj] : Mat V := G.adjMatrix ℚ

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure LocalPattern (B : Mat V) : Prop where
  symm : B.IsSymm
  eq : Ad G * B = 1
  edge : ∀ i j, G.Adj i j → B i j ≠ 0
  two : ∀ i j z, i ≠ j → G.Adj i z → G.Adj j z → ¬ G.Adj i j → B i j = 0

end Conduct

namespace Conduct
open Matrix SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {B : Mat V} {i j : V}
namespace LocalPattern
variable (h : LocalPattern G B)
include h

theorem total (i : V) : ∑ x ∈ G.neighborFinset i, B x i = 1 := by
  rw [← adjMatrix_mul_apply,show G.adjMatrix ℚ * B = 1 from h.eq,one_apply_eq]

theorem balance (e : G.Adj i j) :
    B i i + ∑ x ∈ G.neighborFinset i, (if G.Adj j x then B x i else 0) = 0 := by
  have hh : ∑ x ∈ G.neighborFinset j, ((if x=i then B i i else 0) +
      (if G.Adj i x then B x i else 0)) = ∑ x ∈ G.neighborFinset j, B x i := by
    apply sum_congr rfl
    intro x hx
    by_cases hxi : x = i
    · subst x; simp
    rw [if_neg hxi,zero_add]
    by_cases ix : G.Adj i x
    · rw [if_pos ix]
    have xj := (G.mem_neighborFinset j x).mp hx
    rw [if_neg ix,h.two x i j hxi xj.symm e (fun a => ix a.symm)]
  have he : (G.neighborFinset j).filter (G.Adj i) = (G.neighborFinset i).filter (G.Adj j) := by
    ext x
    simp [and_comm]
  rw [sum_add_distrib,sum_ite_eq',if_pos ((G.mem_neighborFinset _ _).mpr e.symm),
    ← sum_filter,he,sum_filter,← adjMatrix_mul_apply,show G.adjMatrix ℚ * B = 1 from h.eq,
    one_apply_ne e.ne.symm] at hh
  exact hh

theorem triangle (e : G.Adj i j) (hj : B j j ≠ 0) :
    ∃ x, G.Adj i x ∧ G.Adj j x := by
  by_contra! no
  have h0 := h.balance e.symm
  have h1 : ∑ x ∈ G.neighborFinset j, (if G.Adj i x then B x j else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    refine if_neg ?_
    exact fun he => no x he ((G.mem_neighborFinset _ _).mp hx)
  rw [h1,add_zero] at h0
  exact hj h0

end LocalPattern
end Conduct

namespace Conduct
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {s : Finset V} {w : V → ℚ}

omit [DecidableEq V] in
theorem both_signs {x y : V} (h : ∑ u ∈ s, (if G.Adj x u then w u else 0) = 0)
    (hy : y ∈ s) (xy : G.Adj x y) (ny : w y ≠ 0) :
    (∃ a ∈ s, G.Adj x a ∧ 0 < w a) ∧ (∃ b ∈ s, G.Adj x b ∧ w b < 0) := by
  let f (i : V) := if G.Adj x i then w i else 0
  have ne : f y ≠ 0 := by simp [f,xy,ny]
  obtain ⟨a,ha,pa⟩ := exists_pos_of_sum_zero_of_exists_nonzero f h ⟨y,hy,ne⟩
  obtain ⟨b,hb,pb⟩ := exists_pos_of_sum_zero_of_exists_nonzero (fun i => -f i)
    (s:=s) (by rw [sum_neg_distrib,show ∑ i ∈ s, f i = 0 from h,neg_zero])
    ⟨y,hy,neg_ne_zero.mpr ne⟩
  constructor
  · refine ⟨a,ha,?_⟩
    by_cases e : G.Adj x a
    · exact ⟨e,by simpa [f,e] using pa⟩
    simp [f,e] at pa
  · refine ⟨b,hb,?_⟩
    by_cases e : G.Adj x b
    · exact ⟨e,by simpa [f,e] using pb⟩
    simp [f,e] at pb

theorem five (tot : ∑ x ∈ s, w x = 1)
    (ne : ∀ x ∈ s, w x ≠ 0)
    (ker : ∀ x ∈ s, ∑ y ∈ s, (if G.Adj x y then w y else 0) = 0)
    (edge : ∃ i ∈ s, ∃ j ∈ s, G.Adj i j) : 5 ≤ s.card := by
  by_contra! h
  obtain ⟨i,hi,j,hj,ij⟩ := edge
  obtain ⟨c,hc,ic,nc⟩ := (both_signs (ker i hi) hj ij (ne j hj)).2
  obtain ⟨⟨a,ha,ca,pa⟩,⟨d,hd,cd,nd⟩⟩ := both_signs (ker c hc) hi ic.symm (ne i hi)
  obtain ⟨b,hb,ab,pb⟩ := (both_signs (ker a ha) hc ca.symm (ne c hc)).1
  have ac : a ≠ c := fun e => (lt_asymm pa) (e.symm ▸ nc)
  have ad : a ≠ d := fun e => (lt_asymm pa) (e.symm ▸ nd)
  have bc : b ≠ c := fun e => (lt_asymm pb) (e.symm ▸ nc)
  have bd : b ≠ d := fun e => (lt_asymm pb) (e.symm ▸ nd)
  have sub : ({a,b,c,d} : Finset V) ⊆ s := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have e : ({a,b,c,d} : Finset V) = s := by
    apply eq_of_subset_of_card_le sub
    have sz : ({a,b,c,d} : Finset V).card = 4 := by simp [ac,ad,bc,bd,ab.ne,cd.ne]
    omega
  have cover : G.Adj c b ∨ G.Adj d b := by
    obtain ⟨x,hx,bx,nx⟩ := (both_signs (ker b hb) ha ab.symm (ne a ha)).2
    rw [← e] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (lt_asymm pa nx).elim
    · exact (lt_asymm pb nx).elim
    · exact Or.inl bx.symm
    · exact Or.inr bx.symm
  have bound : ∑ x ∈ s, w x ≤
      ∑ x ∈ s, ((if G.Adj c x then w x else 0) + (if G.Adj d x then w x else 0)) := by
    apply sum_le_sum
    intro x hx
    rw [← e] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [if_pos ca]; split <;> linarith
    · rcases cover with cb|db
      · rw [if_pos cb]; split <;> linarith
      · rw [if_pos db]; split <;> linarith
    · simp [cd.symm]
    · simp [cd]
  rw [tot,sum_add_distrib,ker c hc,ker d hd] at bound
  linarith

end Conduct

namespace Conduct
open SimpleGraph Finset

set_option maxHeartbeats 6500000 in
theorem five_pattern (ad bc bd ae be ce de : Prop)
    [Decidable ad] [Decidable bc] [Decidable bd] [Decidable ae]
    [Decidable be] [Decidable ce] [Decidable de]
    (a b c d e : ℚ) (pa : 0 < a) (pb : 0 < b) (nc : c < 0) (nd : d < 0)
    (_ne : e ≠ 0) (total : a + b + c + d + e = 1)
    (ha : b + c + (if ad then d else 0) + (if ae then e else 0) = 0)
    (hb : a + (if bc then c else 0) + (if bd then d else 0) + (if be then e else 0) = 0)
    (hc : a + (if bc then b else 0) + d + (if ce then e else 0) = 0)
    (hd : (if ad then a else 0) + (if bd then b else 0) + c + (if de then e else 0) = 0)
    (he : (if ae then a else 0) + (if be then b else 0) +
      (if ce then c else 0) + (if de then d else 0) = 0) :
    ¬ ad ∧ ¬ bc ∧ bd ∧ ¬ ae ∧ ¬ be ∧ ¬ ce ∧ ¬ de := by
  split_ifs at ha hb hc hd he <;> first | linarith | exact ⟨by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption⟩

end Conduct

namespace Conduct
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {s : Finset V} {w : V → ℚ}

/-- A four-cycle a,b,d,c with an isolated vertex e. -/
structure Square (G : SimpleGraph V) (s : Finset V) (a b c d e : V) : Prop where
  shape : s = {a,b,c,d,e}
  ad : a ≠ d
  bc : b ≠ c
  ab : G.Adj a b
  ac : G.Adj a c
  bd : G.Adj b d
  cd : G.Adj c d
  nad : ¬G.Adj a d
  nbc : ¬G.Adj b c
  nae : ¬G.Adj a e
  nbe : ¬G.Adj b e
  nce : ¬G.Adj c e
  nde : ¬G.Adj d e

theorem small_kernel (tot : ∑ x ∈ s, w x = 1)
    (ne : ∀ x ∈ s, w x ≠ 0)
    (ker : ∀ x ∈ s, ∑ y ∈ s, (if G.Adj x y then w y else 0) = 0)
    (edge : ∃ i ∈ s, ∃ j ∈ s, G.Adj i j) (sz : s.card ≤ 5) :
    ∃ a b c d e, Square G s a b c d e ∧ w c < 0 ∧ w d < 0 := by
  have eq5 := le_antisymm sz (five tot ne ker edge)
  obtain ⟨i,hi,j,hj,ij⟩ := edge
  obtain ⟨c,hc,ic,nc⟩ := (both_signs (ker i hi) hj ij (ne j hj)).2
  obtain ⟨⟨a,ha,ca,pa⟩,⟨d,hd,cd,nd⟩⟩ := both_signs (ker c hc) hi ic.symm (ne i hi)
  obtain ⟨b,hb,ab,pb⟩ := (both_signs (ker a ha) hc ca.symm (ne c hc)).1
  have ad : a ≠ d := fun e => (lt_asymm pa) (e.symm ▸ nd)
  have bc : b ≠ c := fun e => (lt_asymm pb) (e.symm ▸ nc)
  have bd : b ≠ d := fun e => (lt_asymm pb) (e.symm ▸ nd)
  have sub : ({a,b,c,d} : Finset V) ⊆ s := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have eq4 : ({a,b,c,d} : Finset V).card = 4 := by simp [ca.ne.symm,ad,bc,bd,ab.ne,cd.ne]
  obtain ⟨e,ee⟩ := card_eq_one.mp (show (s \ {a,b,c,d}).card = 1 by
    rw [card_sdiff_of_subset sub,eq4,eq5])
  obtain ⟨ae,be,ce,de,hem⟩ : a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧ e ∈ s := by
    have h := (mem_sdiff.mp (show e ∈ s \ {a,b,c,d} from ee.symm ▸ mem_singleton_self e))
    simp only [mem_insert,mem_singleton,not_or] at h
    exact ⟨Ne.symm h.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2.1,Ne.symm h.2.2.2.2,h.1⟩
  have ss : s = {a,b,c,d,e} := by
    symm
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption
    rw [eq5]
    simp [ca.ne.symm,ad,bc,bd,ab.ne,cd.ne,ae,be,ce,de]
  have expand (f : V → ℚ) :
      ∑ x ∈ s, f x = f a + f b + f c + f d + f e := by
    rw [ss]
    simp [ca.ne.symm,ad,bc,bd,ab.ne,cd.ne,ae,be,ce,de,add_assoc]
  have f (y : V) (hy : y ∈ s) := (expand fun z => if G.Adj y z then w z else 0).symm.trans (ker y hy)
  have hh := five_pattern (G.Adj a d) (G.Adj b c) (G.Adj b d)
    (G.Adj a e) (G.Adj b e) (G.Adj c e) (G.Adj d e) (w a) (w b) (w c) (w d) (w e)
    pa pb nc nd (ne e hem) ((expand w).symm.trans tot)
    (by simpa [ab,ca.symm] using f a ha)
    (by simpa [ab.symm] using f b hb)
    (by simpa [ca,cd,show G.Adj c b ↔ G.Adj b c from G.adj_comm _ _] using f c hc)
    (by simpa [cd.symm,show G.Adj d a ↔ G.Adj a d from G.adj_comm _ _,
      show G.Adj d b ↔ G.Adj b d from G.adj_comm _ _] using f d hd)
    (by simpa [show G.Adj e a ↔ G.Adj a e from G.adj_comm _ _,
      show G.Adj e b ↔ G.Adj b e from G.adj_comm _ _,show G.Adj e c ↔ G.Adj c e from G.adj_comm _ _,
      show G.Adj e d ↔ G.Adj d e from G.adj_comm _ _] using f e hem)
  obtain ⟨nad,nbc,bd',nae,nbe,nce,nde⟩ := hh
  exact ⟨a,b,c,d,e,⟨ss,ad,bc,ab,ca.symm,bd',cd,nad,nbc,nae,nbe,nce,nde⟩,nc,nd⟩
end Conduct

namespace Conduct
open SimpleGraph Finset Matrix
/-! # The two spare neighbours of a negative corner -/
set_option maxHeartbeats 1500000 in
theorem corner_algebra (ax ay bx' by' xy : Prop)
    [Decidable ax] [Decidable ay] [Decidable bx'] [Decidable by'] [Decidable xy]
    (p a b x y t : ℚ) (pn : p < 0) (an : a ≠ 0) (xn : x ≠ 0) (yn : y ≠ 0)
    (total : p + a + b + x + y = 1) (he : a + b = t)
    (ha : p + (if ax then x else 0) + (if ay then y else 0) = t)
    (hb : p + (if bx' then x else 0) + (if by' then y else 0) = t)
    (hx : (if ax then a else 0) + (if bx' then b else 0) + (if xy then y else 0) = t)
    (hy : (if ay then a else 0) + (if by' then b else 0) + (if xy then x else 0) = t) :
    (ax ∨ ay) ∧ (ax ↔ bx') ∧ (ay ↔ by') := by
  split_ifs at ha hb hx hy <;>
    first | linarith | exact (an (by linarith)).elim | exact (xn (by linarith)).elim
          | exact (yn (by linarith)).elim | exact ⟨by tauto,by tauto,by tauto⟩

end Conduct

namespace Conduct
open SimpleGraph Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   [DecidableRel G.Adj] {B : Mat V} {i j : V} {s : Finset V}
namespace LocalPattern
variable (h : LocalPattern G B)
include h

theorem row (x k : V) :
    ∑ u ∈ G.neighborFinset x, B u k = if x=k then 1 else 0 := by
  rw [← adjMatrix_mul_apply,show G.adjMatrix ℚ * B = 1 from h.eq,one_apply]

theorem twins (eq : G.neighborFinset i = G.neighborFinset j) : i = j := by
  by_contra ne
  have e := h.total i
  rw [eq,h.row,if_neg (Ne.symm ne)] at e
  exact zero_ne_one e

theorem no_leaf {e y z : V} (he : G.neighborFinset e = {y}) (hy : G.Adj y z) (ne : e ≠ z) :
    False := by
  have eq := h.row e z
  rw [he,sum_singleton,if_neg ne] at eq
  exact h.edge _ _ hy eq

theorem no_one_extra {x y z : V} (hxy : x ≠ y) (hz : z ∉ G.neighborFinset x)
    (e : G.neighborFinset y = insert z (G.neighborFinset x)) : False := by
  have hv : G.neighborFinset z = {y} := by
    ext k
    rw [mem_neighborFinset,mem_singleton]
    constructor
    · intro zk
      by_contra hky
      have hkx : k ≠ x := by rintro rfl; exact hz ((G.mem_neighborFinset _ _).mpr zk.symm)
      have hh := h.row y k
      rw [e,sum_insert hz,h.row,if_neg hkx.symm,if_neg (Ne.symm hky),add_zero] at hh
      exact h.edge _ _ zk hh
    · rintro rfl
      exact ((G.mem_neighborFinset _ _).mp (e.symm ▸ mem_insert_self _ _)).symm
  have ex : (G.neighborFinset x).Nonempty := by
    by_contra! hh
    have ht := h.total x
    rw [hh,sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨u,hu⟩ := ex
  have hyu : G.Adj y u := (G.mem_neighborFinset _ _).mp (e.symm ▸ mem_insert_of_mem hu)
  exact h.no_leaf hv hyu (by rintro rfl; contradiction)

theorem private_neighbour (cap : ∀ x, G.degree x ≤ 5)
    (ne : i ≠ j) (sz : s.card = 4) (hi : s ⊆ G.neighborFinset i)
    (hj : s ⊆ G.neighborFinset j) :
    ∃ z, z ∉ s ∧ G.neighborFinset i = insert z s ∧ z ∉ G.neighborFinset j := by
  have one (x : V) (hx : s ⊆ G.neighborFinset x) :
      G.neighborFinset x = s ∨ ∃ z, z ∉ s ∧ G.neighborFinset x = insert z s := by
    by_cases e : (G.neighborFinset x).card ≤ s.card
    · exact Or.inl (eq_of_subset_of_card_le hx e).symm
    have hu : (G.neighborFinset x \ s).card = 1 := by
      rw [card_sdiff_of_subset hx,card_neighborFinset_eq_degree]
      rw [card_neighborFinset_eq_degree] at e
      have := cap x
      omega
    obtain ⟨z,hz⟩ := card_eq_one.mp hu
    have hn := (mem_sdiff.mp (show z ∈ G.neighborFinset x \ s from hz.symm ▸ mem_singleton_self z)).2
    exact Or.inr ⟨z,hn,by rw [← sdiff_union_of_subset hx,hz,singleton_union]⟩
  rcases one i hi with ei|⟨z,hz,ei⟩
  · rcases one j hj with ej|⟨y,hy,ej⟩
    · exact (ne (h.twins (ei.trans ej.symm))).elim
    · rw [← ei] at ej hy
      exact (h.no_one_extra ne hy ej).elim
  refine ⟨z,hz,ei,?_⟩
  intro hzy
  have hsub : G.neighborFinset i ⊆ G.neighborFinset j := ei.symm ▸ insert_subset hzy hj
  apply ne
  apply h.twins
  apply eq_of_subset_of_card_le hsub
  rw [ei,card_insert_of_notMem hz,sz,card_neighborFinset_eq_degree]
  exact cap j

end LocalPattern
end Conduct

namespace Conduct
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s : Finset V} {w : V → ℚ} {t : ℚ} {p a b : V}

set_option maxHeartbeats 650000 in
theorem negative_corner (tot : ∑ x ∈ s, w x = 1) (sz : s.card ≤ 5)
    (ne : ∀ x ∈ s, w x ≠ 0)
    (ker : ∀ x ∈ s, ∑ y ∈ s, (if G.Adj x y then w y else 0) = t)
    (hp : p ∈ s) (ha : a ∈ s) (hb : b ∈ s) (ab : a ≠ b)
    (na : ¬ G.Adj a b) (np : w p < 0)
    (star : ∀ x ∈ s, G.Adj p x ↔ x=a ∨ x=b) :
    (∃ y ∈ s, y ≠ p ∧ G.Adj a y ∧ G.Adj b y) ∧
    ∀ x ∈ s, G.Adj a x ↔ G.Adj b x := by
  let E := s \ {p,a,b}
  have sub : ({p,a,b} : Finset V) ⊆ s := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have pa := (star a ha).mpr (Or.inl rfl)
  have pb := (star b hb).mpr (Or.inr rfl)
  have hsz : E.card ≤ 2 := by
    have e : ({p,a,b} : Finset V).card = 3 := by simp [pa.ne,pb.ne,ab]
    rw [show E = s \ {p,a,b} from rfl,card_sdiff_of_subset sub,e]
    omega
  have extra (x : V) (hx : x ∈ E) : x ∈ s ∧ x ≠ p ∧ ¬G.Adj p x := by
    obtain ⟨inS,out⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton,not_or] at out
    exact ⟨inS,out.1,fun h => (star x inS).mp h |>.elim out.2.1 out.2.2⟩
  have exp (f : V → ℚ) : ∑ x ∈ s, f x = f p + f a + f b + ∑ x ∈ E, f x := by
    rw [← sdiff_union_of_subset sub,sum_union sdiff_disjoint,add_comm]
    simp [pa.ne,pb.ne,ab,E,add_assoc]
  have one (x : V) (hx : x ∈ s) :=
    (exp fun y => if G.Adj x y then w y else 0).symm.trans (ker x hx)
  have he : w a + w b = t := by
    have ze : ∑ x ∈ E, (if G.Adj p x then w x else 0) = 0 :=
      sum_eq_zero fun x hx => if_neg (extra x hx).2.2
    simpa [pa,pb,ze] using one p hp
  have na' : ¬ G.Adj b a := fun h => na h.symm
  have h₁ := one a ha
  have h₂ := one b hb
  simp [pa.symm,na] at h₁
  simp [pb.symm,na'] at h₂
  have reduce (all : ∀ y ∈ E, G.Adj a y ↔ G.Adj b y) :
      ∀ y ∈ s, G.Adj a y ↔ G.Adj b y := by
    intro y hy
    by_cases h : y ∈ ({p,a,b} : Finset V)
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact iff_of_true pa.symm pb.symm
      · simp [na']
      · simp [na]
    exact all y (mem_sdiff.mpr ⟨hy,h⟩)
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with h0|h1|h2
  · rw [card_eq_zero.mp h0,sum_empty,add_zero] at h₁
    rw [exp,card_eq_zero.mp h0,sum_empty] at tot
    exfalso
    linarith
  · obtain ⟨x,hx⟩ := card_eq_one.mp h1
    obtain ⟨xs,xp,px⟩ := extra x (hx.symm ▸ mem_singleton_self _)
    rw [hx,sum_singleton] at h₁ h₂
    have ex := one x xs
    simp [hx,show ¬ G.Adj x p from fun h => px h.symm,G.adj_comm x a,G.adj_comm x b] at ex
    have nx := ne x xs
    have both : G.Adj a x ∧ G.Adj b x := by
      split_ifs at h₁ h₂ ex <;> first | exact ⟨by assumption,by assumption⟩ | linarith | exact (nx (by linarith)).elim
    exact ⟨⟨x,xs,xp,both⟩,reduce (by rw [hx];simp [both])⟩
  · obtain ⟨x,y,xy,hxy⟩ := card_eq_two.mp h2
    obtain ⟨xs,xp,px⟩ := extra x (hxy.symm ▸ mem_insert_self _ _)
    obtain ⟨ys,yp,py⟩ := extra y (by rw [hxy]; simp)
    have r := corner_algebra (G.Adj a x) (G.Adj a y) (G.Adj b x) (G.Adj b y) (G.Adj x y)
      (w p) (w a) (w b) (w x) (w y) t np (ne a ha) (ne x xs) (ne y ys)
      (by rw [exp,hxy] at tot; simpa [xy,add_assoc] using tot) he
      (by simpa [hxy,xy,add_assoc] using h₁)
      (by simpa [hxy,xy,add_assoc] using h₂)
      (by simpa [hxy,xy,show ¬G.Adj x p from fun h => px h.symm,G.adj_comm x a,G.adj_comm x b] using one x xs)
      (by simpa [hxy,xy,show ¬G.Adj y p from fun h => py h.symm,G.adj_comm y a,G.adj_comm y b,G.adj_comm y x] using one y ys)
    refine ⟨?_,reduce ?_⟩
    · rcases r.1 with h|h
      · exact ⟨x,xs,xp,h,r.2.1.mp h⟩
      exact ⟨y,ys,yp,h,r.2.2.mp h⟩
    · rw [hxy]
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact r.2.1
      exact r.2.2
end Conduct

namespace Conduct
open SimpleGraph Finset
variable {V : Type}

/-- The opposite pairs are x,y and a,b and c,d. -/
structure Oct (G : SimpleGraph V) (x y a b c d : V) : Prop where
  xy : x ≠ y
  ab : a ≠ b
  cd : c ≠ d
  nxy : ¬ G.Adj x y
  nab : ¬ G.Adj a b
  ncd : ¬ G.Adj c d
  xa : G.Adj x a
  xb : G.Adj x b
  xc : G.Adj x c
  xd : G.Adj x d
  ya : G.Adj y a
  yb : G.Adj y b
  yc : G.Adj y c
  yd : G.Adj y d
  ac : G.Adj a c
  ad : G.Adj a d
  bc : G.Adj b c
  bd : G.Adj b d

namespace Oct
variable {G : SimpleGraph V} {x y a b c d z : V}
variable (o : Oct G x y a b c d)
include o

theorem flip : Oct G y x a b c d :=
  ⟨o.xy.symm,o.ab,o.cd,fun h => o.nxy h.symm,o.nab,o.ncd,
    o.ya,o.yb,o.yc,o.yd,o.xa,o.xb,o.xc,o.xd,o.ac,o.ad,o.bc,o.bd⟩

theorem axis : Oct G a b x y c d :=
  ⟨o.ab,o.xy,o.cd,o.nab,o.nxy,o.ncd,o.xa.symm,o.ya.symm,o.ac,o.ad,
    o.xb.symm,o.yb.symm,o.bc,o.bd,o.xc,o.xd,o.yc,o.yd⟩

theorem turn : Oct G x y c d a b :=
  ⟨o.xy,o.cd,o.ab,o.nxy,o.ncd,o.nab,o.xc,o.xd,o.xa,o.xb,o.yc,o.yd,o.ya,o.yb,
    o.ac.symm,o.bc.symm,o.ad.symm,o.bd.symm⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {B : Mat V}
variable (h : LocalPattern G B) (cap : ∀ u, G.degree u ≤ 5)

theorem sub : ({a,b,c,d} : Finset V) ⊆ G.neighborFinset x := by
  intro i hi
  rw [mem_neighborFinset]
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact o.xa
  · exact o.xb
  · exact o.xc
  exact o.xd

include h cap

theorem spare : ∃ z, z ∉ ({a,b,c,d} : Finset V) ∧
    G.neighborFinset x = insert z {a,b,c,d} ∧ z ∉ G.neighborFinset y :=
  h.private_neighbour cap o.xy (by simp [o.ab,o.cd,o.ac.ne,o.ad.ne,o.bc.ne,o.bd.ne])
    o.sub o.flip.sub

theorem no_common_extra (nz : z ∉ ({x,y,c,d} : Finset V))
    (az : G.Adj a z) (bz : G.Adj b z) : False := by
  obtain ⟨u,_,hu,nu⟩ := o.axis.spare h cap
  have hz := (G.mem_neighborFinset _ _).mpr az
  rw [hu] at hz
  have e := (mem_insert.mp hz).resolve_right nz
  exact nu (e ▸ (G.mem_neighborFinset _ _).mpr bz)

/-- A fifth neighbour cannot be adjacent to any of the four in the
octahedron. The two opposite rows have the same contribution from
the four, so their incidences to the extra neighbour must agree. -/
theorem no_extra_edges (nz : z ∉ ({a,b,c,d} : Finset V))
    (hz : G.neighborFinset x = insert z {a,b,c,d}) : ¬ G.Adj a z ∧ ¬ G.Adj b z := by
  have xz : G.Adj x z := (G.mem_neighborFinset _ _).mp (hz.symm ▸ mem_insert_self _ _)
  have zy : z ≠ y := by rintro rfl; exact o.nxy xz
  have sub' : z ∉ ({x,y,c,d} : Finset V) := by
    simp only [mem_insert,mem_singleton,not_or] at nz ⊢
    exact ⟨xz.ne.symm,zy,nz.2.2⟩
  have ha := h.balance o.xa
  have hb := h.balance o.xb
  rw [hz,sum_insert nz] at ha hb
  have nba : ¬ G.Adj b a := fun e => o.nab e.symm
  simp [o.ab,o.cd,o.ac.ne,o.ad.ne,o.bc.ne,o.bd.ne,o.nab,o.ac,o.ad] at ha
  simp [o.ab,o.cd,o.ac.ne,o.ad.ne,o.bc.ne,o.bd.ne,nba,o.bc,o.bd] at hb
  have ne := h.edge _ _ xz.symm
  by_cases az : G.Adj a z
  · by_cases bz : G.Adj b z
    · exact (o.no_common_extra h cap sub' az bz).elim
    rw [if_pos az] at ha
    rw [if_neg bz] at hb
    exact (ne (by linarith)).elim
  by_cases bz : G.Adj b z
  · rw [if_neg az] at ha
    rw [if_pos bz] at hb
    exact (ne (by linarith)).elim
  exact ⟨az,bz⟩

theorem zero : B x x = 0 := by
  obtain ⟨z,nz,hz,_⟩ := o.spare h cap
  obtain ⟨naz,nbz⟩ := o.no_extra_edges h cap nz hz
  have sw : ({a,b,c,d} : Finset V) = {c,d,a,b} := by ext; simp; tauto
  obtain ⟨ncz,ndz⟩ := o.turn.no_extra_edges h cap (sw ▸ nz) (by rw [hz,sw])
  have xz : G.Adj x z := (G.mem_neighborFinset _ _).mp (hz.symm ▸ mem_insert_self _ _)
  have he := h.balance xz
  suffices h0 : ∑ u ∈ G.neighborFinset x, (if G.Adj z u then B u x else 0) = 0 by
    rwa [h0,add_zero] at he
  apply sum_eq_zero
  intro u hu
  rw [hz] at hu
  simp only [mem_insert,mem_singleton] at hu
  apply if_neg
  intro zu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact zu.ne rfl
  · exact naz zu.symm
  · exact nbz zu.symm
  · exact ncz zu.symm
  exact ndz zu.symm
end Oct
end Conduct

namespace Conduct
open SimpleGraph Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B : Mat V} {i a b c d e : V}

theorem LocalPattern.negative (h : LocalPattern G B) (cap : ∀ x, G.degree x ≤ 5)
    (ic : G.Adj i c) (ca : G.Adj c a) (cd : G.Adj c d)
    (ad : a ≠ d) (nad : ¬ G.Adj a d) (neg : B c i < 0)
    (star : ∀ x, G.Adj c x → (G.Adj i x ↔ x=a ∨ x=d)) :
    (∃ z, G.Adj c z ∧ z ≠ i ∧ G.Adj a z ∧ G.Adj d z) ∧
    ∀ z, G.Adj c z → (G.Adj a z ↔ G.Adj d z) := by
  have kernel (x : V) (hx : x ∈ G.neighborFinset c) :
      ∑ y ∈ G.neighborFinset c, (if G.Adj x y then B y c else 0) = -B c c :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm];exact h.balance ((G.mem_neighborFinset _ _).mp hx))
  have sym : B i c = B c i := congrFun (congrFun h.symm.eq c) i
  have r := negative_corner (h.total c) (by rw [card_neighborFinset_eq_degree];exact cap c)
    (fun x hx => h.edge x c ((G.mem_neighborFinset _ _).mp hx).symm) kernel
    ((G.mem_neighborFinset _ _).mpr ic.symm) ((G.mem_neighborFinset _ _).mpr ca)
    ((G.mem_neighborFinset _ _).mpr cd) ad nad (by rwa [sym])
    (fun x hx => star x ((G.mem_neighborFinset _ _).mp hx))
  simpa only [mem_neighborFinset] using r

theorem Square.force (s : Square G (G.neighborFinset i) a b c d e)
    (h : LocalPattern G B) (cap : ∀ x, G.degree x ≤ 5)
    (nc : B c i < 0) (nd : B d i < 0) :
    ∃ z, Oct G i z a d b c := by
  have all (x : V) : G.Adj i x ↔ x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e := by
    rw [← mem_neighborFinset,s.shape]
    simp only [mem_insert,mem_singleton]
  have ia := (all a).mpr (by tauto)
  have ib := (all b).mpr (by tauto)
  have ic := (all c).mpr (by tauto)
  have id := (all d).mpr (by tauto)
  have cs (x : V) (cx : G.Adj c x) : G.Adj i x ↔ x=a ∨ x=d := by
    refine ⟨fun ix => ?_,fun hx => ?_⟩
    · rcases (all x).mp ix with rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact (s.nbc cx.symm).elim
      · exact (cx.ne rfl).elim
      · exact Or.inr rfl
      exact (s.nce cx).elim
    · rcases hx with rfl|rfl <;> assumption
  have ds (x : V) (dx : G.Adj d x) : G.Adj i x ↔ x=b ∨ x=c := by
    refine ⟨fun ix => ?_,fun hx => ?_⟩
    · rcases (all x).mp ix with rfl|rfl|rfl|rfl|rfl
      · exact (s.nad dx.symm).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (dx.ne rfl).elim
      exact (s.nde dx).elim
    · rcases hx with rfl|rfl <;> assumption
  obtain ⟨⟨z,cz,zi,az,dz⟩,_⟩ := h.negative cap ic s.ac.symm s.cd s.ad s.nad nc cs
  have bz := ((h.negative cap id s.bd.symm s.cd.symm s.bc s.nbc nd ds).2 z dz).mpr cz
  have niz : ¬G.Adj i z := by
    intro iz
    rcases (cs z cz).mp iz with rfl|rfl
    · exact az.ne rfl
    exact dz.ne rfl
  exact ⟨z,zi.symm,s.ad,s.bc,niz,s.nad,s.nbc,ia,id,ib,ic,
    az.symm,dz.symm,bz.symm,cz.symm,s.ab,s.ac,s.bd.symm,s.cd.symm⟩

/-- A zero diagonal entry forces the same at every neighbour. -/
theorem propagate_insulation (h : LocalPattern G B) (cap : ∀ x, G.degree x ≤ 5)
    {i j : V} (ij : G.Adj i j) (ii : B i i = 0) : B j j = 0 := by
  by_contra jj
  obtain ⟨y,iy,jy⟩ := h.triangle ij jj
  have mem (x : V) := G.mem_neighborFinset i x
  have ker (x : V) (hx : x ∈ G.neighborFinset i) :
      ∑ y ∈ G.neighborFinset i, (if G.Adj x y then B y i else 0) = 0 := by
    have eq := h.balance ((mem x).mp hx)
    rwa [ii,zero_add] at eq
  obtain ⟨a,b,c,d,t,s,hc,hd⟩ := small_kernel (h.total i)
    (fun x hx => h.edge x i ((mem x).mp hx).symm) ker
    ⟨j,(mem _).mpr ij,y,(mem _).mpr iy,jy⟩ (by rw [card_neighborFinset_eq_degree]; exact cap i)
  obtain ⟨z,o⟩ := s.force h cap hc hd
  have inside (x : V) (ix : G.Adj i x) : x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=t := by
    simpa only [mem_insert,mem_singleton] using (show x ∈ ({a,b,c,d,t} : Finset V)
      from s.shape ▸ (mem x).mpr ix)
  apply jj
  rcases inside j ij with rfl|rfl|rfl|rfl|rfl
  · exact o.axis.zero h cap
  · exact o.turn.axis.zero h cap
  · exact o.turn.axis.flip.zero h cap
  · exact o.axis.flip.zero h cap
  exfalso
  rcases inside y iy with rfl|rfl|rfl|rfl|rfl
  · exact s.nae jy.symm
  · exact s.nbe jy.symm
  · exact s.nce jy.symm
  · exact s.nde jy.symm
  exact jy.ne rfl

end Conduct
