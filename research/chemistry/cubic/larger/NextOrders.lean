import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

import Mathlib.Algebra.BigOperators.ModEq

-- Definitions of the cubic Wiener problem by @vmancier.
namespace OMA.S_minimum_wiener_cubic_diameter_plus_one

/-- The Wiener index: the sum of the distances over all unordered pairs of vertices (half the sum over
ordered pairs). -/
noncomputable def wiener {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- A connected graph with all degrees equal to 3. -/
def ConnCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ ∀ v, G.degree v = 3

/-- `D(n)`: the smallest diameter of a connected cubic graph on `n` vertices. -/
noncomputable def D (n : ℕ) : ℕ := sInf {d | ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam = d}

end OMA.S_minimum_wiener_cubic_diameter_plus_one

-- Credit: @bigdog69-lab
-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a433612d07e579d90a9c704e6513c38dd1e215e8/reductions/minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @drdedge for the ball estimates, layer and pole calculations,
-- and packed adjacency checker in the preceding reduction.

namespace NextOrders
open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Explicit small-diameter upper bounds at the indicated orders. -/
def H1 : Prop :=
  ∀ n w : ℕ,
    ((n = 46 ∧ w = 3453) ∨
     (n = 48 ∧ w = 3813) ∨
     (n = 52 ∧ w = 4628) ∨
     (n = 54 ∧ w = 5068) ∨
     (n = 56 ∧ w = 5527) ∨
     (n = 64 ∧ w = 7592) ∨
     (n = 66 ∧ w = 8159) ∨
     (n = 68 ∧ w = 8743) ∨
     (n = 72 ∧ w = 9998) ∨
     (n = 74 ∧ w = 10640) ∨
     (n = 76 ∧ w = 11315)) →
    ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ C.diam ≤ 6 ∧ wiener C ≤ w

lemma predecessor (h : G.Connected) (v x : Fin n) {k : ℕ}
    (hx : G.dist v x = k + 1) : ∃ y, G.Adj x y ∧ G.dist v y = k := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist x v
  rw [SimpleGraph.dist_comm, hx] at hp
  cases p with
  | nil => simp at hp
  | @cons x y v e q =>
    refine ⟨y, e, ?_⟩
    rw [Walk.length_cons] at hp
    have hl := dist_le q
    rw [SimpleGraph.dist_comm] at hl
    have hu := h.dist_triangle (u := v) (v := y) (w := x)
    rw [dist_eq_one_iff_adj.mpr e.symm] at hu
    omega

/-- After the first step each vertex has at most two forward neighbours.
Summing two successive shell bounds controls the growth of a closed ball. -/
lemma ball_growth (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r+1} + 2 ≤ 2 * (#{w | G.dist v w ≤ r} + 2) ∧
    #{w | G.dist v w ≤ r+1+1} + 2 * #{w | G.dist v w ≤ r} ≤
      3 * #{w | G.dist v w ≤ r+1} := by
  classical
  let B := fun i => univ.filter fun w => G.dist v w ≤ i
  let S := fun i => univ.filter fun w => G.dist v w = i
  have decomp (i : ℕ) : #(B i) + #(S (i+1)) = #(B (i+1)) := by
    have he := card_filter_add_card_filter_not (s := B (i+1)) (fun w => G.dist v w ≤ i)
    have h₁ : (B (i+1)).filter (fun w => G.dist v w ≤ i) = B i := by
      ext w
      simp only [B, mem_filter, mem_univ, true_and]
      omega
    have h₂ : (B (i+1)).filter (fun w => ¬G.dist v w ≤ i) = S (i+1) := by
      ext w
      simp only [B, S, mem_filter, mem_univ, true_and]
      omega
    rw [h₁, h₂] at he
    exact he
  have grow (k : ℕ) : #(S (k+1+1)) ≤ 2 * #(S (k+1)) := by
    let F := fun x => (G.neighborFinset x).filter fun y => G.dist v y = k+1+1
    have sub : S (k+1+1) ⊆ (S (k+1)).biUnion F := by
      intro y hy
      have dy := (mem_filter.mp hy).2
      obtain ⟨x, e, hx⟩ := predecessor h.1 v y dy
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr e.symm, dy⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _x ∈ S (k+1), 2 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨z, e, hz⟩ := predecessor h.1 v x (mem_filter.mp hx).2
        have strict : F x ⊂ G.neighborFinset x := by
          refine (ssubset_iff_of_subset (filter_subset _ _)).mpr
            ⟨z, (G.mem_neighborFinset x z).mpr e, ?_⟩
          intro hmem
          have := (mem_filter.mp hmem).2
          omega
        have ht := card_lt_card strict
        rw [card_neighborFinset_eq_degree, h.2] at ht
        exact Nat.le_of_lt_succ ht
      _ = _ := by simp [Nat.mul_comm]
  have step (i : ℕ) : #(B (i+1+1)) + 2 * #(B i) ≤ 3 * #(B (i+1)) := by
    have h₁ := decomp i
    have h₂ := decomp (i+1)
    have h₃ := grow i
    omega
  refine ⟨?_, step r⟩
  change #(B (r+1)) + 2 ≤ 2 * (#(B r) + 2)
  induction r with
  | zero =>
    have hb : B 0 = {v} := by ext w; simp [B, h.1.dist_eq_zero_iff, eq_comm]
    have hs : S 1 = G.neighborFinset v := by ext w; simp [S, dist_eq_one_iff_adj]
    rw [← decomp, hb, hs, card_neighborFinset_eq_degree, h.2, card_singleton]
  | succ r ih =>
    have := step r
    omega

lemma ball_step (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r+1} + 2 ≤ 2 * (#{w | G.dist v w ≤ r} + 2) :=
  (ball_growth h v r).1

lemma ball_cap (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r} + 2 ≤ 3 * 2^r := by
  induction r with
  | zero =>
    have he : (univ.filter fun w => G.dist v w ≤ 0) = {v} := by
      ext w
      simp [h.1.dist_eq_zero_iff, eq_comm]
    rw [he, card_singleton]
    exact le_rfl
  | succ r ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact (ball_step h v r).trans (by omega)


/-- Truncate distances at r. A pair contributes to the ball count once
for each unused step below r, and to the final term for each step above r. -/
lemma layers (G : SimpleGraph (Fin n)) (r : ℕ) :
    (∑ u, ∑ v, G.dist u v) +
      (∑ u, ∑ k ∈ range r, #{v | G.dist u v ≤ k}) =
    n * (n * r) + ∑ u, ∑ v, (G.dist u v - r) := by
  have point (d : ℕ) : d + (∑ k ∈ range r, if d ≤ k then 1 else 0) = r + (d - r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      split <;> omega
  have row (u : Fin n) : (∑ v, G.dist u v) + (∑ k ∈ range r, #{v | G.dist u v ≤ k}) =
      n * r + ∑ v, (G.dist u v - r) := by
    have card (k : ℕ) : #{v | G.dist u v ≤ k} =
        ∑ v, if G.dist u v ≤ k then 1 else 0 := by simp
    simp_rw [card]
    rw [sum_comm (s := range r), ← sum_add_distrib]
    simp_rw [point]
    simp [sum_add_distrib]
  rw [← sum_add_distrib]
  simp_rw [row]
  simp [sum_add_distrib]


/-- Count the rectangle between two disjoint sets and their rectangles
to the exterior, in both orientations. -/
lemma rectangles (f : Fin n → Fin n → ℕ) (sym : ∀ i j, f i j = f j i)
    (U V : Finset (Fin n)) (h : Disjoint U V) :
    let Z := (U ∪ V)ᶜ
    2 * (∑ i ∈ U, ∑ j ∈ V, f i j) +
      2 * ((∑ i ∈ U, ∑ j ∈ Z, f i j) + (∑ i ∈ V, ∑ j ∈ Z, f i j)) ≤
      ∑ i, ∑ j, f i j := by
  intro Z
  have rev (A B : Finset (Fin n)) :
      (∑ i ∈ A, ∑ j ∈ B, f i j) = ∑ i ∈ B, ∑ j ∈ A, f i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sym _ _
  have part (A B C : Finset (Fin n)) (hd : Disjoint B C) :
      (∑ i ∈ A, ∑ j ∈ B, f i j) + (∑ i ∈ A, ∑ j ∈ C, f i j) ≤
        ∑ i ∈ A, ∑ j, f i j := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_union hd]
    exact sum_le_sum_of_subset (subset_univ _)
  have h₁ := part U V Z (disjoint_compl_right.mono_left subset_union_right)
  have h₂ := part V U Z (disjoint_compl_right.mono_left subset_union_left)
  have h₃ := part Z U V h
  rw [rev V U] at h₂
  rw [rev Z U, rev Z V] at h₃
  have total : (∑ i ∈ U, ∑ j, f i j) + (∑ i ∈ V, ∑ j, f i j) +
      (∑ i ∈ Z, ∑ j, f i j) = ∑ i, ∑ j, f i j := by
    rw [← sum_union h]
    exact sum_add_sum_compl _ _
  omega

/-- Across the two closed one-step neighbourhoods of distant poles,
the poles themselves have one extra step of separation. Counting both
orientations gives an ordered-distance penalty of 16 + 32b. -/
lemma pole_penalty (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (u v : Fin n) (huv : r + 2 + b ≤ G.dist u v) :
    let B := fun x => insert x (G.neighborFinset x)
    let Z := (B u ∪ B v)ᶜ
    16 + 32*b + 2 * ((∑ i ∈ B u, ∑ j ∈ Z, (G.dist i j-r)) +
      ∑ i ∈ B v, ∑ j ∈ Z, (G.dist i j-r)) ≤
      ∑ i, ∑ j, (G.dist i j - r) := by
  intro B Z
  have self (x : Fin n) : x ∈ B x := mem_insert_self _ _
  have card (x : Fin n) : #(B x) = 4 := by
    rw [show B x = insert x (G.neighborFinset x) from rfl,
      card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have near (x i : Fin n) (hi : i ∈ B x) :
      G.dist x i + (if i = x then 1 else 0) = 1 := by
    rcases mem_insert.mp hi with rfl | he
    · simp
    · have he' := (G.mem_neighborFinset x i).mp he
      rw [dist_eq_one_iff_adj.mpr he', if_neg he'.ne.symm]
  have cross (x y : Fin n) (hxy : G.dist x y = G.dist u v) :
      8 + 16 * b ≤ ∑ i ∈ B x, ∑ j ∈ B y, (G.dist i j - r) := by
    calc
      _ = ∑ i ∈ B x, ∑ j ∈ B y,
          (b + (if i = x then 1 else 0) + (if j = y then 1 else 0)) := by
        simp [sum_add_distrib, card, self, mul_add]
        omega
      _ ≤ _ := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have ht := h.1.dist_triangle (u := x) (v := i) (w := y)
        have hs := h.1.dist_triangle (u := i) (v := j) (w := y)
        rw [SimpleGraph.dist_comm (u := j) (v := y)] at hs
        have hx := near x i hi
        have hy := near y j hj
        omega
  have disj : Disjoint (B u) (B v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ht := h.1.dist_triangle (u := u) (v := i) (w := v)
    rw [SimpleGraph.dist_comm (u := i) (v := v)] at ht
    have hu := near u i hi
    have hv := near v i hj
    omega
  have total := rectangles (fun i j => G.dist i j - r)
    (fun i j => by rw [SimpleGraph.dist_comm]) (B u) (B v) disj
  refine le_trans (Nat.add_le_add_right ?_ _) total
  have := cross u v rfl
  omega

lemma distant_penalty (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (hd : r + 2 + b ≤ G.diam) :
    16 + 32 * b ≤ ∑ i, ∑ j, (G.dist i j - r) := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨u,v,he⟩ := G.exists_dist_eq_diam
  exact (Nat.le_add_right _ _).trans (pole_penalty h r b hr u v (hd.trans_eq he.symm))

lemma mass_bound (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (hd : r + 2 + b ≤ G.diam) :
    n * (n * r) + (16 + 32 * b) ≤
      (∑ i, ∑ j, G.dist i j) + n * (∑ k ∈ range r, (3 * 2^k - 2)) := by
  have row (i : Fin n) : (∑ k ∈ range r, #{v | G.dist i v ≤ k}) ≤
      ∑ k ∈ range r, (3 * 2^k - 2) := by
    refine sum_le_sum fun k _ => ?_
    exact Nat.le_sub_of_add_le (ball_cap h i k)
  have hb := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hb
  refine (Nat.add_le_add_left (distant_penalty h r b hr hd) _).trans ?_
  rw [← layers]
  exact Nat.add_le_add_left hb _

lemma distant_balls (h : G.Connected) (x y : Fin n) (r s : ℕ)
    (hd : r+s < G.dist x y) :
    #{v | G.dist x v ≤ r} + #{v | G.dist y v ≤ s} ≤ n := by
  have hdis : Disjoint (univ.filter fun v => G.dist x v ≤ r)
      (univ.filter fun v => G.dist y v ≤ s) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    have hu := (mem_filter.mp h₁).2
    have hv := (mem_filter.mp h₂).2
    have ht := h.dist_triangle (u := x) (v := v) (w := y)
    rw [SimpleGraph.dist_comm (u := v) (v := y)] at ht
    omega
  rw [← card_union_of_disjoint hdis]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

lemma two_terms (s : Fin n → ℕ) {x y : Fin n} (h : x ≠ y) :
    s x + s y ≤ ∑ v, s v := by
  have sub : ({x,y} : Finset (Fin n)) ⊆ univ := subset_univ _
  have t := sum_le_sum_of_subset (f := s) sub
  simpa [h] using t


/-- Account for vertices within two of the opposite pole, apart from the
four already counted in its closed neighborhood. -/
lemma remote_two (h : ConnCubic G) (U : Finset (Fin n)) (x y : Fin n)
    (r : ℕ) (d : r + 3 ≤ G.dist x y) (hu : ∀ j ∈ U, G.dist x j ≤ r) :
    let V := insert y (G.neighborFinset y)
    (#{j | G.dist y j ≤ 2}) ≤ 4 + ∑ j ∈ (U ∪ V)ᶜ, (G.dist x j - r) := by
  intro V
  have hv : #V = 4 := by
    unfold V
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have pt (j : Fin n) :
      (if G.dist y j ≤ 2 then 1 else 0) ≤
        (if j ∈ V then 1 else 0) +
        (if j ∈ (U ∪ V)ᶜ then G.dist x j - r else 0) := by
    by_cases e : G.dist y j ≤ 2
    · have := h.1.dist_triangle (u := x) (v := j) (w := y)
      rw [SimpleGraph.dist_comm (u := j) (v := y)] at this
      have ne : j ∉ U := fun hj => by have := hu j hj; omega
      simp only [mem_compl, mem_union, ne, false_or]
      split_ifs <;> omega
    · simp [e]
  have t := sum_le_sum (s := univ) fun j _ => pt j
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter] at t
  have eq (s : Finset (Fin n)) : (univ.filter fun j => j ∈ s) = s := by ext j; simp
  rw [eq V, eq (U ∪ V)ᶜ] at t
  simpa [hv] using t

lemma row_five (h : ConnCubic G) (x y : Fin n) (r : ℕ) (hr : 1 ≤ r)
    (d : r + 3 ≤ G.dist x y) :
    let U := insert x (G.neighborFinset x)
    let V := insert y (G.neighborFinset y)
    (#{j | G.dist y j ≤ 2}) ≤
      4 + ∑ i ∈ U, ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - r) := by
  intro U V
  have near (j : Fin n) (hj : j ∈ U) : G.dist x j ≤ r := by
    rcases mem_insert.mp hj with rfl | e
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp e)).le.trans hr
  refine (remote_two h U x y r d near).trans (Nat.add_le_add_left ?_ _)
  exact single_le_sum (f := fun i => ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - r))
    (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

/-- In addition to the second neighborhood of y, the pole x has one
unit for each vertex past distance four, excluding the neighborhood of y. -/
lemma row_four (h : ConnCubic G) (x y : Fin n) (d : 8 ≤ G.dist x y) :
    let U := insert x (G.neighborFinset x)
    let V := insert y (G.neighborFinset y)
    4 * #{j | G.dist y j ≤ 2} + n ≤
      20 + #{j | G.dist x j ≤ 4} +
        ∑ i ∈ U, ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4) := by
  intro U V
  have near (j : Fin n) (hj : j ∈ U) : G.dist x j ≤ 1 := by
    rcases mem_insert.mp hj with rfl | e
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp e)).le
  have pt (j : Fin n) : 1 + (if j ∈ (U ∪ V)ᶜ then G.dist x j - 5 else 0) ≤
      ((if G.dist x j ≤ 4 then 1 else 0) + (if j ∈ V then 1 else 0)) +
      (if j ∈ (U ∪ V)ᶜ then G.dist x j - 4 else 0) := by
    simp only [mem_compl, mem_union]
    by_cases e : j ∈ U
    · have := near j e
      split_ifs <;> omega
    · simp only [e, false_or]
      split_ifs <;> omega
  have hv : #V = 4 := by
    unfold V
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have t := sum_le_sum (s := univ) fun j _ => pt j
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter] at t
  have eq (s : Finset (Fin n)) : (univ.filter fun j => j ∈ s) = s := by ext j; simp
  rw [eq V, eq (U ∪ V)ᶜ] at t
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin, hv] at t
  have p := remote_two h U x y 5 d (fun j hj => (near j hj).trans (by decide))
  have other (i : Fin n) (hi : i ∈ G.neighborFinset x) :
      #{j | G.dist y j ≤ 2} ≤ 4 + ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4) := by
    have e := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hi)
    refine remote_two h U i y 4 ?_ ?_
    · have := h.1.dist_triangle (u := x) (v := i) (w := y)
      omega
    · intro j hj
      have h1 := near j hj
      have := h.1.dist_triangle (u := i) (v := x) (w := j)
      rw [SimpleGraph.dist_comm (u := i) (v := x)] at this
      omega
  have a := sum_le_sum other
  rw [sum_const, sum_add_distrib, sum_const, card_neighborFinset_eq_degree, h.2,
    smul_eq_mul, smul_eq_mul] at a
  have split (f : Fin n → ℕ) : ∑ i ∈ U, f i = f x + ∑ i ∈ G.neighborFinset x, f i := by
    unfold U
    rw [sum_insert (by simp)]
  rw [split]
  change _ ≤ 4 + ∑ j ∈ (U ∪ V)ᶜ, (G.dist x j - 5) at p
  omega

lemma prefix_credit (h : ConnCubic G) (i : Fin n) (r : ℕ) (hr : 4 ≤ r) :
    (∑ k ∈ range r, #{v | G.dist i v ≤ k}) +
      (32 - (#{v | G.dist i v ≤ 2} + #{v | G.dist i v ≤ 3})) ≤
        ∑ k ∈ range r, (3 * 2^k - 2) := by
  induction r, hr using Nat.le_induction with
  | base =>
    have a := ball_cap h i 0
    have b := ball_cap h i 1
    have c := ball_cap h i 2
    have d := ball_cap h i 3
    norm_num [sum_range_succ] at a b c d ⊢
    omega
  | succ k _ ih =>
    rw [sum_range_succ, sum_range_succ]
    have := ball_cap h i k
    omega

lemma balance (h : ConnCubic G) (x y : Fin n) (ne : x ≠ y) (r : ℕ) (hr : 4 ≤ r) :
    n * (n * r) + (∑ i, ∑ j, (G.dist i j - r)) + 64 ≤
      (∑ i, ∑ j, G.dist i j) + n * (∑ k ∈ range r, (3 * 2^k - 2)) +
      #{v | G.dist x v ≤ 2} + #{v | G.dist x v ≤ 3} +
      #{v | G.dist y v ≤ 2} + #{v | G.dist y v ≤ 3} := by
  let w := fun i => 32 - (#{v | G.dist i v ≤ 2} + #{v | G.dist i v ≤ 3})
  have hw := two_terms w ne
  have cap := sum_le_sum (s := univ) fun i _ => prefix_credit h i r hr
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at cap
  have mass := layers G r
  unfold w at hw
  omega

/-- At diameter r+3 we can charge all second neighbors against the
opposite pole. Shortfalls in the second ball are already paid for
in the second and third layers. -/
lemma sharper (h : ConnCubic G) (r b : ℕ) (hr : 4 ≤ r)
    (hd : r + 3 + b ≤ G.diam) :
    n * (n * r) + (72 + 32*b) ≤
      (∑ i, ∑ j, G.dist i j) + n * (∑ k ∈ range r, (3 * 2^k - 2)) := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨x,y,he⟩ := G.exists_dist_eq_diam
  have dxy : r + 3 ≤ G.dist x y := by omega
  have dyx : r + 3 ≤ G.dist y x := dxy.trans_eq G.dist_comm
  have ne : x ≠ y := by rintro rfl; simp at dxy
  have hx := row_five h x y r (by omega) dxy
  have hy := row_five h y x r (by omega) dyx
  dsimp only at hx hy
  rw [union_comm] at hy
  have tail := pole_penalty h r (b+1) (by omega) x y (by omega)
  dsimp only at tail
  have h1 := ball_step h x 2
  have h2 := ball_step h y 2
  have h3 := ball_cap h x 2
  have h4 := ball_cap h y 2
  norm_num at h1 h2 h3 h4
  have := balance h x y ne r hr
  omega

/-- A second bound, useful at orders 46 and 48. Account also for
the part of each pole-neighborhood's distance above four and apply
disjointness of the fourth ball and the opposite third ball. -/
lemma eight (h : ConnCubic G) (hd : 8 ≤ G.diam) :
    n * (n * 4) + 3*n + 44 ≤ (∑ i, ∑ j, G.dist i j) + n * 37 := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨x,y,he⟩ := G.exists_dist_eq_diam
  have dxy : 8 ≤ G.dist x y := hd.trans_eq he.symm
  have dyx : 8 ≤ G.dist y x := dxy.trans_eq G.dist_comm
  have ne : x ≠ y := by rintro rfl; simp at dxy
  have hx := row_four h x y dxy
  have hy := row_four h y x dyx
  dsimp only at hx hy
  rw [union_comm] at hy
  have tail := pole_penalty h 4 2 (by decide) x y dxy
  dsimp only at tail
  have h1 := ball_step h x 2
  have h2 := ball_step h y 2
  have h3 := ball_step h x 3
  have h4 := ball_step h y 3
  have h5 := distant_balls h.1 x y 4 3 dxy
  have h6 := distant_balls h.1 y x 4 3 dyx
  have t := balance h x y ne 4 (by decide)
  norm_num [sum_range_succ] at t h1 h2 h3 h4
  omega

/-- Among all Wiener minimizers choose one of least diameter. -/
lemma best_pair (H : SimpleGraph (Fin n)) (hh : ConnCubic H) :
    ∃ M : SimpleGraph (Fin n), ConnCubic M ∧
      (∀ C : SimpleGraph (Fin n), ConnCubic C → wiener M ≤ wiener C) ∧
      (∀ C : SimpleGraph (Fin n), ConnCubic C → wiener C = wiener M → M.diam ≤ C.diam) := by
  let W := {w | ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ wiener C = w}
  obtain ⟨A,hA,ha⟩ := Nat.sInf_mem (s := W) ⟨_,H,hh,rfl⟩
  let E := {d | ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ wiener C = sInf W ∧ C.diam = d}
  obtain ⟨M,hM,hw,hd⟩ := Nat.sInf_mem (s := E) ⟨_,A,hA,ha,rfl⟩
  exact ⟨M,hM,fun C hc => hw.le.trans (Nat.sInf_le (s := W) ⟨C,hc,rfl⟩),
    fun C hc h => hd.le.trans (Nat.sInf_le (s := E) ⟨C,hc,h.trans hw,rfl⟩)⟩

lemma cutoff (h : ConnCubic G) (w : ℕ)
    (t : (n = 46 ∧ w = 3453) ∨
     (n = 48 ∧ w = 3813) ∨
     (n = 52 ∧ w = 4628) ∨
     (n = 54 ∧ w = 5068) ∨
     (n = 56 ∧ w = 5527) ∨
     (n = 64 ∧ w = 7592) ∨
     (n = 66 ∧ w = 8159) ∨
     (n = 68 ∧ w = 8743) ∨
     (n = 72 ∧ w = 9998) ∨
     (n = 74 ∧ w = 10640) ∨
     (n = 76 ∧ w = 11315)) (d : 8 ≤ G.diam) :
    w ≤ wiener G := by
  have a := eight h d
  have b := sharper h 5 0 (by decide) d
  norm_num [sum_range_succ] at b
  unfold wiener
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

lemma close_three (h : ConnCubic G) (w : ℕ)
    (t : (n = 64 ∧ w = 7592) ∨
     (n = 66 ∧ w = 8159) ∨
     (n = 68 ∧ w = 8743)) (d : 7 ≤ G.diam) :
    w ≤ wiener G := by
  have b := mass_bound h 5 0 (by decide) d
  norm_num [sum_range_succ] at b
  unfold wiener
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega


/-- A reachable vertex j is marked by the bit at position 7j.
Modulo 127 each mark contributes one since 2^7 = 128. Thus the remainder
is a certified lower bound for the size of the marked set. -/
lemma count_marks (m : ℕ) (s : Finset (Fin n))
    (h : ∀ i, m.testBit i → ∃ v ∈ s, 7 * v.val = i) : m % 127 ≤ #s := by
  have sub : m.bitIndices.toFinset ⊆ s.image (fun v => 7 * v.val) := by
    intro i hi
    exact mem_image.mpr (h i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)))
  have hm : (∑ i ∈ m.bitIndices.toFinset, 2 ^ i) ≡
      (∑ _i ∈ m.bitIndices.toFinset, 1) [MOD 127] := by
    apply Nat.ModEq.sum
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp (sub hi)
    rw [pow_mul]
    simpa only [one_pow] using (show (2 : ℕ)^7 ≡ 1 [MOD 127] by decide).pow v.val
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices] at hm
  simp only [sum_const, smul_eq_mul, mul_one] at hm
  exact le_trans (le_of_eq hm) ((Nat.mod_le _ _).trans ((card_le_card sub).trans card_image_le))

/-- In base 100, the three successive digits for vertex i are the
labels of its neighbours in increasing order. Read from left to right
starting at vertex zero. The underscores separate vertices.
Starting at a vertex, form the bit mask of its ball from those of its
neighbours. The final masks certify connectivity. The earlier ones bound
the total distance by the layer formula. -/
lemma table [NeZero n] (r W data : ℕ) (valid :
    let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
    let a := fun i => Fin.ofNat n (row i / 10_000)
    let b := fun i => Fin.ofNat n (row i / 100 % 100)
    let c := fun i => Fin.ofNat n (row i % 100)
    (∀ i, a i < b i ∧ b i < c i ∧ i ≠ a i ∧ i ≠ b i ∧ i ≠ c i ∧
      (i = a (a i) ∨ i = b (a i) ∨ i = c (a i)) ∧
      (i = a (b i) ∨ i = b (b i) ∨ i = c (b i)) ∧
      (i = a (c i) ∨ i = b (c i) ∨ i = c (c i))) ∧
    (let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j+1))) i.val
    let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (atIndex fun v => 2 ^ (7 * v.val))
      (fun _ prev => atIndex fun v =>
        2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
    (∀ u, n ≤ mark r u % 127) ∧
    n * (n * r) ≤ W + ∑ u, ∑ k ∈ range r, mark k u % 127)) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ r ∧ (∑ i, ∑ j, G.dist i j) ≤ W := by
  let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
  let a := fun i => Fin.ofNat n (row i / 10_000)
  let b := fun i => Fin.ofNat n (row i / 100 % 100)
  let c := fun i => Fin.ofNat n (row i % 100)
  obtain ⟨rows,check⟩ := valid
  let K : SimpleGraph (Fin n) := {
    Adj i j := j = a i ∨ j = b i ∨ j = c i
    symm := ⟨by
      intro i j hij
      obtain ⟨_, _, _, _, _, ha, hb, hc⟩ := rows i
      rcases hij with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc⟩
    loopless := ⟨by
      intro i h
      obtain ⟨_, _, ha, hb, hc, _⟩ := rows i
      exact h.elim ha (Or.rec hb hc)⟩ }
  let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
    Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j+1))) i.val
  let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
    (atIndex fun v => 2 ^ (7 * v.val))
    (fun _ prev => atIndex fun v =>
      2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
  -- Force the index first so routes to the same vertex share kernel reductions.
  have idx (f : Fin n → ℕ) (i : Fin n) : atIndex f i = f i := by
    obtain ⟨_ | i, h⟩ := i
    · rfl
    change f (Fin.ofNat n (i+1)) = f ⟨i+1,h⟩
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt h)
  have seen (k : ℕ) (i : Fin n) (l : ℕ) (hl : (mark k i).testBit l) :
      ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k) ∧ 7 * j.val = l := by
    induction k generalizing i with
    | zero =>
      have eq : mark 0 i = 2 ^ (7 * i.val) := idx (fun v => 2 ^ (7 * v.val)) i
      rw [eq] at hl
      rw [Nat.testBit_two_pow] at hl
      exact ⟨i, ⟨.refl i, (SimpleGraph.dist_self).le⟩, of_decide_eq_true hl⟩
    | succ k ih =>
      have via (t : Fin n) (e : K.Adj i t) (ht : (mark k t).testBit l) :
          ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k+1) ∧ 7 * j.val = l := by
        obtain ⟨j, ⟨p, h⟩, eq⟩ := ih t ht
        refine ⟨j, ⟨e.reachable.trans p, ?_⟩, eq⟩
        exact (e.reachable.dist_triangle_left j).trans (by rw [dist_eq_one_iff_adj.mpr e]; omega)
      have eq : mark (k+1) i = 2 ^ (7 * i.val) ||| mark k (a i) ||| mark k (b i) |||
          mark k (c i) := idx (fun v => 2 ^ (7 * v.val) |||
            mark k (a v) ||| mark k (b v) ||| mark k (c v)) i
      rw [eq] at hl
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
      rcases hl with ((eq | ha) | hb) | hc
      · exact ⟨i, ⟨.refl i, by simp⟩, eq⟩
      · exact via _ (.inl rfl) ha
      · exact via _ (.inr (.inl rfl)) hb
      · exact via _ (.inr (.inr rfl)) hc
  have cover (i j : Fin n) : K.Reachable i j ∧ K.dist i j ≤ r := by
    let s := univ.filter fun v => K.Reachable i v ∧ K.dist i v ≤ r
    have sub : n ≤ #s := by
      refine (check.1 i).trans (count_marks _ _ ?_)
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen r i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, eq⟩
    have full : s = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa using sub)
    exact (mem_filter.mp (show j ∈ s from full.symm ▸ mem_univ j)).2
  refine ⟨K, ⟨⟨fun i j => (cover i j).1⟩, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨hab, hbc, _⟩ := rows i
    change a i < b i at hab
    change b i < c i at hbc
    rw [← card_neighborFinset_eq_degree]
    trans #({a i, b i, c i} : Finset (Fin n))
    · congr 1
      ext j
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      rfl
    · simp [hab.ne, hbc.ne, (hab.trans hbc).ne]
  · obtain ⟨u,v,h⟩ := K.exists_dist_eq_diam
    exact h ▸ (cover u v).2
  · have bound : (∑ i, ∑ k ∈ range r, mark k i % 127) ≤
        ∑ i, ∑ k ∈ range r, #{j | K.dist i j ≤ k} := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => count_marks _ _ ?_
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen k i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv.2⟩, eq⟩
    have zero : (∑ i, ∑ j, (K.dist i j - r)) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (cover i j).2
    have eq := layers K r
    rw [zero, add_zero] at eq
    exact Nat.le_of_add_le_add_right (eq.trans_le (check.2.trans (Nat.add_le_add_left bound W)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness46 :
    ∃ G : SimpleGraph (Fin 46), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 6906 := by
  exact table 6 6906
    (((014044_004145_030723_020622_051034_041135_033243_023342_162833_172932_041945_051844 * 1_000_000^12 +
      142137_152036_122325_132224_081938_091839_111724_101625_132740_122641_031545_021444) * 1_000_000^12 +
      151828_141929_213543_203442_082437_092536_323437_333536_060930_070831_042730_052631) * 1_000_000^10 +
      132931_122830_164043_174142_002038_012139_072739_062638_001123_011022)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness48 :
    ∃ G : SimpleGraph (Fin 48), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 7626 := by
  exact table 6 7626
    (((073536_174345_052944_092547_061926_021532_042238_001014_323847_032728_072038_334247 * 1_000_000^12 +
      143940_163243_071224_052124_133036_011925_344042_041721_103345_151946_062334_222830) * 1_000_000^12 +
      141528_031735_043139_093739_092324_023745_162331_263033_050813_112031_182244_002544) * 1_000_000^12 +
      001641_272941_060810_122627_121843_363746_111846_011340_023435_012029_214142_030811)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness52 :
    ∃ G : SimpleGraph (Fin 52), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 9256 := by
  exact table 6 9256
    ((((324048_032326_284951_012125_111823_111329_071630_061436_193436_162233_142043_040545 * 1_000_000^12 +
      333845_054249_071025_182435_060917_162937_041530_083844_103241_034247_093941_010439) * 1_000_000^12 +
      154650_031427_012837_253135_022632_051731_061840_272948_002028_091251_083948_152751) * 1_000_000^12 +
      070849_172644_121947_222334_003047_202246_132146_104550_193750_111243_244142_213840) * 1_000_000^4 +
      003134_021336_244344_023335)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness54 :
    ∃ G : SimpleGraph (Fin 54), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 10136 := by
  exact table 6 10136
    ((((092936_081018_395053_132335_050835_041245_144344_161940_010416_002845_011541_313448 * 1_000_000^12 +
      052630_031746_061733_102551_070821_131422_012932_072838_303942_164448_173151_033438) * 1_000_000^12 +
      414246_152749_123347_253644_091952_001839_122049_112245_183334_142632_112332_030453) * 1_000_000^12 +
      002737_364647_192349_022029_074750_102452_202448_065253_062127_050931_132437_263740) * 1_000_000^6 +
      112142_253038_024051_152250_284143_023543)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness56 :
    ∃ G : SimpleGraph (Fin 56), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 11054 := by
  exact table 6 11054
    ((((152332_244146_043948_044044_020335_233339_133137_123234_183448_222639_222847_252955 * 1_000_000^12 +
      074243_064749_162750_002840_142049_324649_083031_343653_162630_243338_091053_000545) * 1_000_000^12 +
      012151_114648_092043_142954_101529_112728_182051_061845_000717_052150_070819_044254) * 1_000_000^12 +
      194450_064455_214247_020509_031551_015253_123538_122655_033637_233152_011725_101338) * 1_000_000^8 +
      020825_131617_143336_243040_414554_192241_273552_113743)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness64 :
    ∃ G : SimpleGraph (Fin 64), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 15184 := by
  exact table 6 15184
    (((((223235_214260_175153_272938_242836_152452_084454_133040_061550_305361_121655_223457 * 1_000_000^12 +
      104758_071621_203762_050821_101329_025559_253258_485163_143360_011315_001163_273644) * 1_000_000^12 +
      040558_183846_414557_032356_043740_031639_070935_333952_001842_203143_113754_003043) * 1_000_000^12 +
      042345_142834_032562_293157_072848_265061_013259_333544_062343_263659_254850_124961) * 1_000_000^12 +
      194046_475660_084146_021952_053151_020962_063455_101754_274963_112639_121824_174245) * 1_000_000^4 +
      012049_094147_143853_192256)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness66 :
    ∃ G : SimpleGraph (Fin 66), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 16318 := by
  exact table 6 16318
    (((((525364_031126_162359_012838_050914_042742_143152_183056_194048_042263_435460_012344 * 1_000_000^12 +
      313647_305964_040641_182634_025065_265360_071535_082049_194355_344648_093365_021137) * 1_000_000^12 +
      293952_454651_011517_053740_035563_244449_071357_061238_363761_224760_152141_183961) * 1_000_000^12 +
      123246_232732_033158_243565_082753_143462_055456_102062_112945_254454_212536_123357) * 1_000_000^12 +
      082150_192957_164858_256364_000624_001740_104245_202861_074258_304749_385056_021362) * 1_000_000^6 +
      101733_323555_414359_092851_001351_162239)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness68 :
    ∃ G : SimpleGraph (Fin 68), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 17486 := by
  exact table 6 17486
    (((((213459_293842_274052_071259_195458_444863_093543_032464_286266_061130_333945_094562 * 1_000_000^12 +
      031467_464765_123038_273248_182667_525360_163955_043649_343757_003552_253444_373849) * 1_000_000^12 +
      074054_222958_164466_021531_083740_012531_091448_272939_154661_106063_002022_062141) * 1_000_000^12 +
      195661_202328_011423_101831_022428_354256_014147_065455_052226_101150_133257_134264) * 1_000_000^12 +
      051530_192360_455961_586265_021721_176567_042443_184357_364166_204655_042551_000350) * 1_000_000^8 +
      173349_323650_081151_053364_074763_135153_082656_121653)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness72 :
    ∃ G : SimpleGraph (Fin 72), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 19996 := by
  exact table 6 19996
    (((((495269_354367_404556_305962_274071_394771_315870_214455_515263_122442_214864_173239 * 1_000_000^12 +
      091644_183134_496165_164669_121532_112950_132660_225465_234163_071030_192459_204647) * 1_000_000^12 +
      092235_405869_183353_044260_294270_172868_032171_061367_111636_265059_134461_012452) * 1_000_000^12 +
      323757_363862_374561_051167_020425_206270_092728_014566_071234_023843_152353_052365) * 1_000_000^12 +
      105457_001468_173356_085760_000835_264666_194858_075663_025055_364851_062554_032233) * 1_000_000^12 +
      182751_143438_033741_082055_106668_141947_435364_013139_294964_001525_062841_040530)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness74 :
    ∃ G : SimpleGraph (Fin 74), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 21280 := by
  exact table 6 21280
    ((((((022152_253346_001725_287071_253151_152732_105672_124870_184063_244467_063857_414569 * 1_000_000^12 +
      075357_223239_202866_053138_244965_024858_083342_233660_144773_005668_132667_193065) * 1_000_000^12 +
      091651_010204_223446_053559_031431_535462_233452_041528_051363_011837_263066_274149) * 1_000_000^12 +
      193843_334155_101536_135862_086570_113537_184473_364445_094243_114348_012657_205872) * 1_000_000^12 +
      071745_163572_535973_042454_003059_122950_295161_376071_062164_101246_173947_275052) * 1_000_000^12 +
      195562_546469_293960_083264_566163_162340_143469_092268_216771_116166_030740_035568) * 1_000_000^2 +
      064749_204250)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness76 :
    ∃ G : SimpleGraph (Fin 76), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 22630 := by
  exact table 6 22630
    ((((((282930_031464_051928_014656_060744_026375_046266_041430_215460_244475_213169_131864 * 1_000_000^12 +
      424366_114359_010723_263967_264573_213053_114775_023846_415260_081017_444871_143740) * 1_000_000^12 +
      096769_425471_151650_293536_000273_002732_000717_106574_295159_526170_376173_274255) * 1_000_000^12 +
      275667_233449_196668_155768_235558_205962_122535_121349_040922_166265_031974_187072) * 1_000_000^12 +
      225174_374369_265464_324857_203356_176870_082550_354072_033652_395158_405763_133241) * 1_000_000^12 +
      082063_333471_064145_055860_011150_314572_061238_152436_383953_102449_334753_222561) * 1_000_000^4 +
      475565_162834_314648_050918)
    (by decide +kernel)

theorem examples : H1 := by
  intro n w t
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness46
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness48
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness52
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness54
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness56
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness64
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness66
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness68
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness72
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness74
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness76
    exact ⟨C,hc,hd,by unfold wiener; omega⟩

lemma covered (h : ConnCubic G) (v : Fin n) (r : ℕ) (hd : G.diam ≤ r) :
    #{w | G.dist v w ≤ r} = n := by
  have : Nonempty (Fin n) := h.1.nonempty
  have hball (w : Fin n) : G.dist v w ≤ r :=
    (G.dist_le_diam (connected_iff_ediam_ne_top.mp h.1)).trans hd
  simp [hball]

lemma diameter_floor (h : ConnCubic G) (hn : 47 ≤ n) : 5 ≤ D n := by
  obtain ⟨A,ha,hA⟩ := Nat.sInf_mem
    (s := {d | ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = d}) ⟨_,G,h,rfl⟩
  obtain ⟨v⟩ := ha.1.nonempty
  change A.diam = D n at hA
  by_contra! e
  have t := ball_cap ha v 4
  rw [covered ha v 4 (by omega)] at t
  norm_num at t
  omega

/-- An unconditional version of Question 7.1 for three more orders. -/
theorem question_7_1 (n : ℕ) (he : Even n) (l : 64 ≤ n) (u : n ≤ 68) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ D n + 1 := by
  obtain ⟨w,t⟩ : ∃ w : ℕ, (n = 64 ∧ w = 7592) ∨
     (n = 66 ∧ w = 8159) ∨
     (n = 68 ∧ w = 8743) := by
    obtain ⟨i,hi⟩ := he
    have h : n = 64 ∨ n = 66 ∨ n = 68 := by omega
    rcases h with rfl | rfl | rfl
    · exact ⟨7592,by decide⟩
    · exact ⟨8159,by decide⟩
    · exact ⟨8743,by decide⟩
  obtain ⟨C,hc,hd,hw⟩ := examples n w (by
    rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide)
  have hl := diameter_floor hc (by omega)
  obtain ⟨M,hm,hbest,_⟩ := best_pair C hc
  by_cases small : M.diam ≤ 6
  · exact ⟨M,hm,hbest,by omega⟩
  have le := close_three hm w t (by omega)
  exact ⟨C,hc,fun H h => hw.trans (le.trans (hbest H h)),by omega⟩

/-- The 68-vertex comparison is strict. -/
theorem all68 (G : SimpleGraph (Fin 68)) (h : ConnCubic G)
    (m : ∀ H : SimpleGraph (Fin 68), ConnCubic H → wiener G ≤ wiener H) :
    G.diam ≤ 6 := by
  obtain ⟨C,hc,_,hw⟩ := examples 68 8743 (by decide)
  have hu := (m C hc).trans hw
  by_contra! e
  have a := mass_bound h 5 0 (by decide) e
  norm_num [sum_range_succ] at a
  unfold wiener at hu
  omega

lemma strict_cutoff (h : ConnCubic G) (w : ℕ)
    (t : (n = 46 ∧ w = 3453) ∨
     (n = 48 ∧ w = 3813) ∨
     (n = 52 ∧ w = 4628) ∨
     (n = 54 ∧ w = 5068) ∨
     (n = 56 ∧ w = 5527) ∨
     (n = 64 ∧ w = 7592) ∨
     (n = 66 ∧ w = 8159) ∨
     (n = 68 ∧ w = 8743) ∨
     (n = 72 ∧ w = 9998) ∨
     (n = 74 ∧ w = 10640) ∨
     (n = 76 ∧ w = 11315)) (d : 8 ≤ G.diam) :
    w < wiener G := by
  have a := eight h d
  have b := sharper h 5 0 (by decide) d
  norm_num [sum_range_succ] at b
  unfold wiener
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem all_eleven (h : ConnCubic G)
    (t : n = 46 ∨ n = 48 ∨ n = 52 ∨ n = 54 ∨ n = 56 ∨ n = 64 ∨ n = 66 ∨ n = 68 ∨ n = 72 ∨ n = 74 ∨ n = 76)
    (m : ∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) :
    G.diam ≤ 7 := by
  obtain ⟨w,p⟩ : ∃ w : ℕ, (n = 46 ∧ w = 3453) ∨
     (n = 48 ∧ w = 3813) ∨
     (n = 52 ∧ w = 4628) ∨
     (n = 54 ∧ w = 5068) ∨
     (n = 56 ∧ w = 5527) ∨
     (n = 64 ∧ w = 7592) ∨
     (n = 66 ∧ w = 8159) ∨
     (n = 68 ∧ w = 8743) ∨
     (n = 72 ∧ w = 9998) ∨
     (n = 74 ∧ w = 10640) ∨
     (n = 76 ∧ w = 11315) := by
    rcases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3453,by decide⟩
    · exact ⟨3813,by decide⟩
    · exact ⟨4628,by decide⟩
    · exact ⟨5068,by decide⟩
    · exact ⟨5527,by decide⟩
    · exact ⟨7592,by decide⟩
    · exact ⟨8159,by decide⟩
    · exact ⟨8743,by decide⟩
    · exact ⟨9998,by decide⟩
    · exact ⟨10640,by decide⟩
    · exact ⟨11315,by decide⟩
  obtain ⟨C,hc,_,hw⟩ := examples n w p
  by_contra! e
  exact not_lt_of_ge ((m C hc).trans hw) (strict_cutoff h w p e)

end NextOrders

#print axioms NextOrders.sharper
#print axioms NextOrders.eight
#print axioms NextOrders.examples
#print axioms NextOrders.question_7_1
#print axioms NextOrders.all68
#print axioms NextOrders.all_eleven
