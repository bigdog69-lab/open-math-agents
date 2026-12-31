import Lattice

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section PopulationPart

/-! Exact counts by two finite differences. -/

namespace FCC
open Finset

private def prim (u : ℤ) : ℤ := if 0 ≤ u then u*(u-1) else -(u*(u-1))

private theorem prim_step (u : ℤ) : prim (u+1) - prim u = 2*|u| := by
  by_cases h : 0 ≤ u
  · rw [prim, prim, if_pos (by omega), if_pos h, abs_of_nonneg h]
    ring
  · rw [prim, prim, if_neg h, abs_of_neg (by omega)]
    split
    · have hu : u = -1 := by omega
      subst u
      norm_num
    · ring

private theorem abs_sum (a b z : ℤ) (ha : a ≤ z) (hb : z ≤ b) :
    2 * ∑ u ∈ Icc a b, |u-z| = (b-z)*(b-z+1) + (z-a)*(z-a+1) := by
  let N := (b-a+1).toNat
  have hn : (N : ℤ) = b-a+1 := by dsimp [N]; omega
  have e : ∑ i ∈ range N, |a+(i:ℤ)-z| = ∑ u ∈ Icc a b, |u-z| := by
    apply sum_bij (fun (i : ℕ) _ => a+(i:ℤ))
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Icc]; omega
    · intro i _ j _ hij
      omega
    · intro u hu
      rw [mem_Icc] at hu
      refine ⟨(u-a).toNat, mem_range.mpr (by omega), by omega⟩
    · intros; rfl
  let f := fun i : ℕ => prim (a+(i:ℤ)-z)
  have hd (i : ℕ) : 2*|a+(i:ℤ)-z| = f (i+1) - f i := by
    dsimp [f]
    rw [← prim_step,
        show a + ((i : ℤ) + 1) - z = a + i - z + 1 by ring]
  rw [← e, mul_sum, sum_congr rfl (fun i _ => hd i), sum_range_sub]
  dsimp [f]
  rw [hn, add_zero, prim, prim, if_pos (by omega)]
  split
  · have h : a = z := by omega
    subst a; ring
  · ring

theorem layer_size {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t < 3*m) :
    let r := max ((m : ℤ)-t) 0
    let w := 3 * (m : ℤ) - r + 1
    let p := 3 * (m : ℤ) - t - 2*r
    let q := (t : ℤ) + r
    2 * ((layer m t).card : ℤ) = 2*w^2 - p*(p+1) - q*(q+1) := by
  intro r w p q
  let b := 3*(m : ℤ)
  let z := b-t-r
  have ha : r ≤ z := by dsimp [z,b,r]; omega
  have hb : z ≤ b := by dsimp [z,b,r]; omega
  have hc : ((Icc r b).card : ℤ) = w := by
    rw [Int.card_Icc]
    dsimp [w,b,r]; omega
  have hmap : (↑(layer m t) : Set Site).MapsTo (fun x => x 1) (↑(Icc r b)) := by
    intro x hx
    exact mem_Icc.mpr ((mem_layer.mp hx).2.2 1 (by decide))
  have rows : ((layer m t).card : ℤ) = ∑ u ∈ Icc r b, (w - |u-z|) := by
    rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
    apply sum_congr rfl
    intro u hu
    exact row_count hm ht (mem_Icc.mp hu).1 (mem_Icc.mp hu).2
  rw [rows, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, mul_sub, abs_sum r b z ha hb]
  dsimp [p,q,z,b,w]
  ring

end FCC

end PopulationPart


section FamiliesPart

namespace FCC
open Finset

/-- The nominal crystal is cut between its middle two layers. -/
def twinScale (k : ℕ) := 2*k+1
def seam (k : ℕ) := 3*k+1
noncomputable def family (k : ℕ) :=
  twins (stack (twinScale k) (seam k)) (layer (twinScale k) (seam k))
noncomputable def size (k : ℕ) : ℕ := (family k).card

private def lowerSum (m t : ℤ) :=
  6*(6*m^2 + 6*m + 2)*t + 3*(6*m+3)*t*(t-1) + t*(t-1)*(2*t-1)

private def upperSum (m t : ℤ) :=
  6*(13*m^2+9*m+2)*t + 6*m*t*(t-1) - 2*t*(t-1)*(2*t-1)

private theorem lower_step {m t : ℕ} (ht : t < m) :
    12*((layer m t).card : ℤ) = lowerSum m (t+1) - lowerSum m t := by
  have h := layer_size (m := m) (t := t) (by omega) (by omega)
  dsimp only at h
  rw [max_eq_left (by omega)] at h
  unfold lowerSum
  linear_combination 6*h

private theorem upper_step {m t : ℕ} (ht : 2*t < m) :
    12*((layer m (m+t)).card : ℤ) = upperSum m (t+1) - upperSum m t := by
  have h := layer_size (m := m) (t := m+t) (by omega) (by omega)
  dsimp only at h
  rw [Nat.cast_add, max_eq_right (by omega)] at h
  unfold upperSum
  linear_combination 6*h

private theorem half_card (k : ℕ) :
    12 * ((stack (twinScale k) (seam k)).card : ℤ) =
      lowerSum (twinScale k) (twinScale k) + upperSum (twinScale k) ((k : ℤ)+1) := by
  have e : seam k + 1 = twinScale k + (k+1) := by unfold twinScale seam; omega
  rw [card_stack, e, sum_range_add, Nat.cast_add, mul_add, Nat.cast_sum, Nat.cast_sum,
    mul_sum, mul_sum]
  have hl (t : ℕ) (ht : t ∈ range (twinScale k)) :
      12*((layer (twinScale k) t).card : ℤ) =
      (fun i : ℕ => lowerSum (twinScale k) i) (t+1) - lowerSum (twinScale k) t := by
    simpa using lower_step (mem_range.mp ht)
  have hu (t : ℕ) (ht : t ∈ range (k+1)) :
      12*((layer (twinScale k) (twinScale k+t)).card : ℤ) =
      (fun i : ℕ => upperSum (twinScale k) i) (t+1) - upperSum (twinScale k) t := by
    rw [mem_range] at ht
    simpa using upper_step (m := twinScale k) (t := t) (by unfold twinScale; omega)
  rw [sum_congr rfl hl, sum_congr rfl hu, sum_range_sub (fun i => lowerSum (twinScale k) i),
      sum_range_sub (fun i => upperSum (twinScale k) i)]
  simp [lowerSum, upperSum]

theorem seam_card (k : ℕ) :
    (layer (twinScale k) (seam k)).card = 3*(3*k+2)^2 := by
  have h := upper_step (m := twinScale k) (t := k) (by unfold twinScale; omega)
  rw [show twinScale k + k = seam k by unfold twinScale seam; omega] at h
  suffices h' : ((layer (twinScale k) (seam k)).card : ℤ) = 3*(3*(k:ℤ)+2)^2 by
    exact_mod_cast h'
  unfold upperSum twinScale at *
  push_cast at h ⊢
  linarith only [h]

theorem size_eq (k : ℕ) :
    (size k : ℝ) = 16*(twinScale k : ℝ)^3 + 15*(twinScale k : ℝ)^2 + 6*(twinScale k : ℝ) + 1 -
      3*(3*(twinScale k : ℝ)+1)^2/4 := by
  have hh := half_card k
  have h : size k + (layer (twinScale k) (seam k)).card =
      2 * (stack (twinScale k) (seam k)).card := card_twins _ _ (layer_subset_stack le_rfl)
  rw [seam_card] at h
  have hi : 4*(size k : ℤ) = 4*(16*(twinScale k : ℤ)^3 + 15*(twinScale k : ℤ)^2 +
      6*(twinScale k : ℤ) + 1) - 3*(3*(twinScale k : ℤ)+1)^2 := by
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    unfold lowerSum upperSum at hh
    unfold twinScale at hh h' ⊢
    push_cast at hh h' ⊢
    linarith only [hh,h']
  have hr := congrArg (Int.cast : ℤ → ℝ) hi
  push_cast at hr
  linarith only [hr]

theorem size_unbounded (k : ℕ) : k ≤ size k := by
  suffices (k : ℝ) ≤ size k by exact_mod_cast this
  rw [size_eq]
  unfold twinScale
  push_cast
  linarith only [show (0:ℝ) ≤ k by positivity, sq_nonneg (k:ℝ),
    show (0:ℝ) ≤ (k:ℝ)^3 by positivity]

end FCC

end FamiliesPart


section StackPart

/-!
# Reflected stacks

A contact across the boundary of a stack always comes from its top layer.
Adding layers one by one therefore reduces the exact contact count to two
families of finite counts, within a layer and between adjacent layers.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC

private theorem stack_level {m a : ℕ} {x : Site} (hx : x ∈ stack m a) :
    level x = 6 * (m : ℤ) := by
  obtain ⟨_,_,ht⟩ := mem_stack.mp hx
  exact (mem_layer.mp ht).1

private theorem stack_coord_bound {m a : ℕ} {x : Site} (hx : x ∈ stack m a) :
    x 0 ≤ (a : ℤ) := by
  obtain ⟨t,h,ht⟩ := mem_stack.mp hx
  rw [(mem_layer.mp ht).2.1]
  exact_mod_cast h

private theorem stack_strict {m a : ℕ} {x : Site}
    (hx : x ∈ stack m a) (hp : x ∉ layer m a) :
    x 0 < (a : ℤ) := by
  obtain ⟨t,h,ht⟩ := mem_stack.mp hx
  have hne : t ≠ a := by rintro rfl; exact hp ht
  rw [(mem_layer.mp ht).2.1]
  exact_mod_cast h.lt_of_ne hne

private theorem stack_succ_eq (m a : ℕ) :
    stack m (a+1) = stack m a ∪ layer m (a+1) := by
  ext x
  rw [mem_stack, Finset.mem_union, mem_stack]
  constructor
  · rintro ⟨t, ht, hx⟩
    rcases ht.eq_or_lt with h | h
    · exact Or.inr (h ▸ hx)
    · exact Or.inl ⟨t, Nat.le_of_lt_succ h, hx⟩
  · rintro (⟨t, ht, hx⟩ | hx)
    · exact ⟨t, ht.trans (Nat.le_succ a), hx⟩
    · exact ⟨a+1, le_rfl, hx⟩

private theorem disjoint_next (m a : ℕ) :
    Disjoint (stack m a) (layer m (a+1)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have := stack_coord_bound hx
  have := (mem_layer.mp hy).2.1
  omega

theorem between_stack (m a : ℕ) :
    between (stack m a) (layer m (a+1)) embed =
      between (layer m a) (layer m (a+1)) embed := by
  unfold between
  congr 1
  ext ⟨x,y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx,hy⟩,hd⟩
    refine ⟨⟨?_,hy⟩,hd⟩
    by_contra h
    have hx' := stack_strict hx h
    have hy' := (mem_layer.mp hy).2.1
    have he := (embed_contact ((stack_level hx).trans (mem_layer.mp hy).1.symm)).mp hd
    have hgap : x 0 - y 0 ≤ -2 := by omega
    unfold normSq at he
    nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  · rintro ⟨⟨hx,hy⟩,hd⟩
    exact ⟨⟨layer_subset_stack le_rfl hx,hy⟩,hd⟩

theorem oriented_stack (m a : ℕ) :
    oriented (stack m a) embed =
      (∑ t ∈ Finset.range (a+1), oriented (layer m t) embed) +
        2 * (∑ t ∈ Finset.range a, between (layer m t) (layer m (t+1)) embed) := by
  induction a with
  | zero =>
    have hz : stack m 0 = layer m 0 := by ext; simp [mem_stack]
    simp [hz]
  | succ a ih =>
    rw [stack_succ_eq, oriented_disjoint _ _ _ (disjoint_next m a),
      between_stack, ih, Finset.sum_range_succ _ (a+1),
      Finset.sum_range_succ (fun t => between (layer m t) (layer m (t+1)) embed) a]
    ring

theorem valid_stack {m a : ℕ} {p : Site × Bool}
    (hp : p ∈ twins (stack m a) (layer m a)) :
    Valid (a : ℤ) p ∧ level p.1 = 6 * (m : ℤ) := by
  rcases p with ⟨x,b⟩
  obtain ⟨hx,hb⟩ := mem_twins.mp hp
  refine ⟨⟨stack_coord_bound hx, ?_⟩, stack_level hx⟩
  intro h
  exact stack_strict hx (hb.resolve_left (by simp [show b = true from h]))

theorem stack_packing (m a : ℕ) :
    ∀ p ∈ twins (stack m a) (layer m a), ∀ q ∈ twins (stack m a) (layer m a),
      p ≠ q → 1 ≤ sqDist (realize a p) (realize a q) := by
  intro p hp q hq
  obtain ⟨hpv,hpl⟩ := valid_stack hp
  obtain ⟨hqv,hql⟩ := valid_stack hq
  exact realize_sep hpv hqv (hpl.trans hql.symm)

theorem oriented_reflection (m a : ℕ) :
    oriented (twins (stack m a) (layer m a)) (realize a) + oriented (layer m a) embed =
      2 * oriented (stack m a) embed := by
  apply oriented_twins _ _ _ _ (layer_subset_stack le_rfl)
  · intro i _ j _
    rw [realize_same (p := (i,false)) (q := (j,false)) (Or.inl rfl)]
  · intro i _ j _
    have h : decide (i ∉ layer m a) = decide (j ∉ layer m a) ∨
        i 0 = (a : ℤ) ∨ j 0 = (a : ℤ) := by
      by_cases hi : i ∈ layer m a
      · exact Or.inr (Or.inl (mem_layer.mp hi).2.1)
      by_cases hj : j ∈ layer m a
      · exact Or.inr (Or.inr (mem_layer.mp hj).2.1)
      exact Or.inl (by simp [hi, hj])
    rw [realize_same h]
  · intro i hi j hj hip hjp
    have h := realize_across (p := (i,false)) (q := (j,true)) (t := (a : ℤ))
      (by simp) (stack_strict hi hip) (stack_strict hj hjp)
    linarith

theorem stack_lower (m a : ℕ) :
    2 * oriented (stack m a) embed ≤
      2 * c (twins (stack m a) (layer m a)).card + oriented (layer m a) embed := by
  rw [← oriented_reflection]
  exact Nat.add_le_add_right (oriented_le_twice_c _ _ (stack_packing m a)) _

end FCC

end StackPart


section ContactsBoundPart

/-!
# The contact deficit of the reflected packing

A layer contributes two kinds of losses, the line ends within the layer and
the sites with a zero free coordinate facing the next layer. Their combined
sum is quadratic. The common top layer is handled separately by reflection.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC

/-- Six times the summed losses for layers strictly below the top. -/
private def losses (m a : ℕ) : ℕ :=
  12*m*a + 3*a*(a+1) + 6*(a-m)*(m+1)

private theorem losses_step (m t : ℕ) :
    losses m (t+1) = losses m t + 6*(3*m+1-(m-t)) + 6*(if t < m then 0 else t+1) := by
  unfold losses
  by_cases h : t < m
  · rw [if_pos h, Nat.sub_eq_zero_of_le (show t+1 ≤ m by omega),
      Nat.sub_eq_zero_of_le (show t ≤ m by omega),
      show 3*m+1-(m-t) = 2*m+t+1 by omega]
    ring
  · rw [if_neg h, Nat.sub_eq_zero_of_le (show m ≤ t by omega),
      show t+1-m = (t-m)+1 by omega, Nat.sub_zero]
    ring

/-- Carrying the last layer's contribution separately avoids subtracting in ℕ. -/
private theorem stack_accounting (m a : ℕ) (ha : 2*a < 3*m)
    (hin : ∀ t : ℕ, 2*t < 3*m →
      oriented (layer m t) embed + 6 * (3*m+1-(m-t)) = 6*(layer m t).card)
    (hout : ∀ t : ℕ, 2*(t+1) < 3*m →
      between (layer m t) (layer m (t+1)) embed +
        3 * (if t < m then 0 else t+1) = 3*(layer m t).card) :
    oriented (stack m a) embed + 6*(layer m a).card +
      6*(3*m+1-(m-a)) + losses m a = 12*(stack m a).card := by
  induction a with
  | zero =>
    rw [oriented_stack, card_stack]
    simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero, mul_zero, add_zero,
      losses, Nat.zero_sub]
    have h := hin 0 ha
    omega
  | succ a ih =>
    specialize ih (by omega)
    have hi := hin (a+1) ha
    have ho := hout a ha
    rw [oriented_stack, card_stack] at ih ⊢
    rw [losses_step, Finset.sum_range_succ _ (a+1),
      Finset.sum_range_succ (fun t => between (layer m t) (layer m (t+1)) embed) a,
      Finset.sum_range_succ (fun t => (layer m t).card) (a+1)]
    omega

private theorem stack_bound_of_top (m a : ℕ) (hm : 1 ≤ m) (ha : 2*a+1 = 3*m)
    (hin : ∀ t : ℕ, 2*t < 3*m →
      oriented (layer m t) embed + 6 * (3*m+1-(m-t)) = 6*(layer m t).card)
    (hout : ∀ t : ℕ, 2*(t+1) < 3*m →
      between (layer m t) (layer m (t+1)) embed +
        3 * (if t < m then 0 else t+1) = 3*(layer m t).card)
    (htop : 4*((layer m a).card : ℝ) = 3*(3*(m:ℝ)+1)^2) :
    let n := (twins (stack m a) (layer m a)).card
    6*(n:ℝ) - c n ≤ 48*(m:ℝ)^2 + 30*(m:ℝ) + 6 - 9*(3*(m:ℝ)+1)/2 := by
  intro n
  have hm' : m ≤ a := by omega
  have bound : 6*n ≤ c n + 3*(layer m a).card + losses m a + 3*(3*m+1) := by
    have hsize := card_twins (stack m a) (layer m a) (layer_subset_stack le_rfl)
    have hlo := stack_lower m a
    have he := stack_accounting m a (by omega) hin hout
    have hi := hin a (by omega)
    dsimp [n]
    omega
  have b : 6*(n:ℝ) ≤ c n + 3*((layer m a).card:ℝ) + (losses m a:ℝ) + 3*(3*(m:ℝ)+1) := by
    exact_mod_cast bound
  have he : (a:ℝ) = (3*(m:ℝ)-1)/2 := by
    have he' : 2*(a:ℝ)+1 = 3*(m:ℝ) := by exact_mod_cast ha
    linarith
  unfold losses at b
  push_cast [Nat.cast_sub hm'] at b
  rw [he] at b
  linarith only [b, htop]

/-- The middle layer's exact size when the two central layers are paired. -/
theorem middle_population (m a : ℕ) (hm : 1 ≤ m) (ha : 2*a+1 = 3*m) :
    4*((layer m a).card : ℝ) = 3*(3*(m:ℝ)+1)^2 := by
  have e := layer_size (t := a) hm (by omega)
  dsimp only at e
  rw [max_eq_right (show (m:ℤ)-a ≤ 0 by omega)] at e
  have ha' : 2*(a:ℤ)+1 = 3*(m:ℤ) := by exact_mod_cast ha
  have h : 4*((layer m a).card : ℤ) = 3*(3*(m:ℤ)+1)^2 := by
    rw [← ha'] at e ⊢
    linarith only [e]
  exact_mod_cast h

theorem stack_bound (m a : ℕ) (hm : 1 ≤ m) (ha : 2*a+1 = 3*m)
    (hin : ∀ t : ℕ, 2*t < 3*m →
      oriented (layer m t) embed + 6 * (3*m+1-(m-t)) = 6*(layer m t).card)
    (hout : ∀ t : ℕ, 2*(t+1) < 3*m →
      between (layer m t) (layer m (t+1)) embed +
        3 * (if t < m then 0 else t+1) = 3*(layer m t).card) :
    let n := (twins (stack m a) (layer m a)).card
    6*(n:ℝ) - c n ≤ 48*(m:ℝ)^2 + 30*(m:ℝ) + 6 - 9*(3*(m:ℝ)+1)/2 :=
  stack_bound_of_top m a hm ha hin hout (middle_population m a hm ha)


theorem stack_exact (m a : ℕ) (hm : 1 ≤ m) (ha : 2*a+1 = 3*m)
    (hin : ∀ t : ℕ, 2*t < 3*m →
      oriented (layer m t) embed + 6 * (3*m+1-(m-t)) = 6*(layer m t).card)
    (hout : ∀ t : ℕ, 2*(t+1) < 3*m →
      between (layer m t) (layer m (t+1)) embed +
        3 * (if t < m then 0 else t+1) = 3*(layer m t).card) :
    let s := twins (stack m a) (layer m a)
    6*(s.card:ℝ) - (oriented s (realize a):ℝ)/2 =
      48*(m:ℝ)^2 + 30*(m:ℝ) + 6 - 9*(3*(m:ℝ)+1)/2 := by
  intro s
  have hm' : m ≤ a := by omega
  have htop := middle_population m a hm ha
  have b : 12*s.card = oriented s (realize a) +
      6*(layer m a).card + 2*losses m a + 6*(3*m+1) := by
    have hsize := card_twins (stack m a) (layer m a) (layer_subset_stack le_rfl)
    have hlo := oriented_reflection m a
    have he := stack_accounting m a (by omega) hin hout
    have hi := hin a (by omega)
    dsimp [s]
    omega
  have h := congrArg (Nat.cast : ℕ → ℝ) b
  have he : (a:ℝ) = (3*(m:ℝ)-1)/2 := by
    have he' : 2*(a:ℝ)+1 = 3*(m:ℝ) := by exact_mod_cast ha
    linarith
  unfold losses at h
  push_cast [Nat.cast_sub hm'] at h
  rw [he] at h
  linarith only [h, htop]

end FCC

end ContactsBoundPart

