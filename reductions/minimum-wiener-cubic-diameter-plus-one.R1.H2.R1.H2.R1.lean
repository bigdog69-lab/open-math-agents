import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1

-- Credit: @bigdog69-lab
-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a433612d07e579d90a9c704e6513c38dd1e215e8/reductions/minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @drdedge for the ball estimates, layer and pole calculations,
-- and packed adjacency checker in the preceding reduction.

/-!
# Comparison at orders through 76 and descent at larger orders

At distance at least r+3 the opposite second neighbors contribute
additional mass. If there are too few, the second and third levels
supply the missing credit. At orders 46 and 48 we count the distances
above four separately for the two closed neighborhoods. Together with
the explicit examples in H1 this settles 64, 66 and 68, and leaves
only diameter seven at the other listed orders. In both remaining
steps any strict improvement in index suffices, irrespective of
diameter. For equal index a strict decrease in diameter suffices.
-/

namespace OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R1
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

/-- Only diameter seven remains at these orders, and only below
the indicated cutoffs if a graph of diameter at most five exists.
A strict index improvement may have *any* diameter. -/
def H2 : Prop :=
  ∀ n w : ℕ,
    ((n = 46 ∧ w = 3453) ∨
     (n = 48 ∧ w = 3813) ∨
     (n = 52 ∧ w = 4628) ∨
     (n = 54 ∧ w = 5068) ∨
     (n = 56 ∧ w = 5527) ∨
     (n = 72 ∧ w = 9998) ∨
     (n = 74 ∧ w = 10640) ∨
     (n = 76 ∧ w = 11315)) →
    D n ≤ 5 →
    ∀ G : SimpleGraph (Fin n), ConnCubic G → G.diam = 7 → wiener G < w →
      ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
        (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

/-- At larger orders it also suffices to make one step of descent.
An index tie requires only *some* decrease in diameter. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 78 ≤ n →
    ∀ G : SimpleGraph (Fin n), ConnCubic G → D n + 1 < G.diam →
      ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
        (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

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

set_option maxHeartbeats 2000000 in
lemma chain (hw : H1) (hs : H2) (hl : H3)
    (he : Even n) (hn : 46 ≤ n) (u : n ≠ 50) (v : n ≠ 58)
    (a : n ≠ 60) (b : n ≠ 62) (c : n ≠ 70)
    (H : SimpleGraph (Fin n)) (hh : ConnCubic H) (hd : 5 ≤ H.diam)
    (G : SimpleGraph (Fin n)) (hg : ConnCubic G) :
    ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ C.diam ≤ H.diam + 1 ∧ wiener C ≤ wiener G := by
  obtain ⟨M,hm,hbest,hdiam⟩ := best_pair G hg
  by_cases ok : M.diam ≤ H.diam + 1
  · exact ⟨M,hm,ok,hbest G hg⟩
  have impossible (t : ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
      (wiener C < wiener M ∨ (wiener C = wiener M ∧ C.diam < M.diam))) : False := by
    obtain ⟨C,hc,q | ⟨q,e⟩⟩ := t
    · exact not_lt_of_ge (hbest C hc) q
    · exact not_lt_of_ge (hdiam C hc q) e
  have small : D n ≤ H.diam :=
    Nat.sInf_le (s := {d | ∃ A : SimpleGraph (Fin n), ConnCubic A ∧ A.diam = d}) ⟨H,hh,rfl⟩
  by_cases big : 78 ≤ n
  · exact False.elim (impossible (hl n he big M hm (by omega)))
  have some : ∃ w : ℕ, (n = 46 ∧ w = 3453) ∨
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
    obtain ⟨i,hi⟩ := he
    have cases : n = 46 ∨ n = 48 ∨ n = 52 ∨ n = 54 ∨ n = 56 ∨ n = 64 ∨ n = 66 ∨ n = 68 ∨ n = 72 ∨ n = 74 ∨ n = 76 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3453, by decide⟩
    · exact ⟨3813, by decide⟩
    · exact ⟨4628, by decide⟩
    · exact ⟨5068, by decide⟩
    · exact ⟨5527, by decide⟩
    · exact ⟨7592, by decide⟩
    · exact ⟨8159, by decide⟩
    · exact ⟨8743, by decide⟩
    · exact ⟨9998, by decide⟩
    · exact ⟨10640, by decide⟩
    · exact ⟨11315, by decide⟩
  obtain ⟨w,t⟩ := some
  obtain ⟨C,hc,hcd,hcw⟩ := hw n w t
  by_cases le : w ≤ wiener M
  · exact ⟨C,hc,by omega,hcw.trans (le.trans (hbest G hg))⟩
  have seven : M.diam = 7 := by
    by_contra q
    exact le (cutoff hm w t (by omega))
  have left : ((n = 64 ∧ w = 7592) ∨
     (n = 66 ∧ w = 8159) ∨
     (n = 68 ∧ w = 8743)) ∨
      ((n = 46 ∧ w = 3453) ∨
     (n = 48 ∧ w = 3813) ∨
     (n = 52 ∧ w = 4628) ∨
     (n = 54 ∧ w = 5068) ∨
     (n = 56 ∧ w = 5527) ∨
     (n = 72 ∧ w = 9998) ∨
     (n = 74 ∧ w = 10640) ∨
     (n = 76 ∧ w = 11315)) := by
    rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  clear t
  rcases left with q | q
  · exact False.elim (le (close_three hm w q (by omega)))
  · exact False.elim (impossible (hs n w q (by omega) M hm seven (by omega)))

theorem main : H1 → H2 → H3 → OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1.H2 := by
  intro hw hs hl n he hn u v a b c H hh hd G hg _
  exact chain hw hs hl he hn u v a b c H hh hd G hg

end OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R1
