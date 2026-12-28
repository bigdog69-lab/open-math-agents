import OMAReductions.R_molecular_graph_global_rigidity_conjecture_R1
import Mathlib

-- Step molecular-graph-global-rigidity-conjecture.R1.H1: hypothesis H1 of reduction molecular-graph-global-rigidity-conjecture.R1
-- Credit: @bigdog69-lab
-- Source: https://arxiv.org/abs/0710.0926
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395351 (via LTS Wiki)

/-!
# Necessity of a maximum rank equilibrium stress in dimension three

This proves H1 of @Katsurado's reduction. The result is Theorem 1.14 of
Gortler, Healy and Thurston, Characterizing Generic Global Rigidity,
specialized to dimension three. We use the generic placement, frame and
derivation lemmas of R1. H2, concerning squares of molecular graphs, is
a separate hypothesis.

* The parity argument is implemented by finite cubical cochains. At the
  start of the homotopy exactly one cell counts. Other faces avoid zero
  or contribute in pairs. Compactness permits one sufficiently fine grid.
* To get a square map, split the differential on its image and use
  auxiliary homogeneous quadratics on the remaining directions.
* Choose a stress of maximum rank. A rank bound on pencils, combined
  with field derivations, puts the squared lengths of all placements in
  its kernel in the image of the restricted differential.
* Remove translations and rotations using a triangular frame. If nullity
  exceeds four, each column has a free coordinate besides its pivot.
  The paired faces then give a second placement with the same edge
  lengths and nonnegative pivots. Its full distance table cannot agree
  with the original one, by the triangular frame and Gram identities.
-/

open Set Function Filter Topology
noncomputable section
namespace StressRank

section

/-!
## A cubical count modulo two

A cube has a center and a set of active coordinate directions. A face
fixes one active coordinate at its lower or upper endpoint.
-/

abbrev Cochain (I : Type) := Finset I → (I → ℝ) → ZMod 2
variable {I : Type} [DecidableEq I]

def shift (x : I → ℝ) (i : I) (t : ℝ) := x + Pi.single i t

@[simp] lemma shift_here (x : I → ℝ) (i : I) (t : ℝ) :
    shift x i t i = x i + t := by simp [shift]

lemma shift_there (x : I → ℝ) {i j : I} (hne : j ≠ i) (t : ℝ) :
    shift x i t j = x j := by simp [shift,hne]

lemma shift_comm (x : I → ℝ) (i j : I) (u v : ℝ) :
    shift (shift x i u) j v = shift (shift x j v) i u := add_right_comm _ _ _

def cob (h : ℝ) (f : Cochain I) : Cochain I :=
  fun s x => ∑ i ∈ s, (f (s.erase i) (shift x i (-h)) + f (s.erase i) (shift x i h))

lemma offdiag_cancel (s : Finset I) (f : I → I → ZMod 2) (hs : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = 0 := by
  let t := (s ×ˢ s).filter fun ij => ij.1 ≠ ij.2
  have he : (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = ∑ p ∈ t, f p.1 p.2 := by
    rw [Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_erase]
    tauto
  rw [he]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    rw [Prod.fst_swap,Prod.snd_swap,hs,CharTwo.add_self_eq_zero]
  · intro p hp _ h
    exact (Finset.mem_filter.mp hp).2 (congrArg Prod.snd h)
  · intro p hp
    obtain ⟨hm,hne⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_product] at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hm.symm, Ne.symm hne⟩
  · intro p _
    rfl

lemma cob_sq (h : ℝ) (f : Cochain I) (s : Finset I) (x : I → ℝ) :
    cob h (cob h f) s x = 0 := by
  simp only [cob,← Finset.sum_add_distrib]
  refine offdiag_cancel s _ ?_
  intro i j
  rw [Finset.erase_right_comm,shift_comm x i j,shift_comm x i j,
    shift_comm x i j,shift_comm x i j]
  ac_rfl

end

section

variable {D I : Type} [DecidableEq D]

def box (h : ℝ) (s : Finset D) (x : D → ℝ) : Set (D → ℝ) :=
  {y | (∀ j, |y j - x j| ≤ h) ∧ ∀ j, j ∉ s → y j = x j}

omit [DecidableEq D] in
lemma center_mem {h : ℝ} (hh : 0 ≤ h) (s : Finset D) (x : D → ℝ) :
    x ∈ box h s x :=
  ⟨fun j => by simpa using hh, fun _ _ => rfl⟩

lemma box_face {h a : ℝ} (ha : |a| ≤ h) {s : Finset D} {i : D} (hi : i ∈ s)
    (x : D → ℝ) :
    box h (s.erase i) (shift x i a) ⊆ box h s x := by
  rintro y ⟨hy,hf⟩
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [hf i (Finset.notMem_erase i s),shift_here,add_sub_cancel_left] using
        (show |shift x i a i - x i| ≤ h by simpa using ha)
    · simpa only [shift_there x e a] using hy j
  intro j hj
  have e : j ≠ i := fun h => hj (h.symm ▸ hi)
  rw [hf j (fun k => hj (Finset.mem_of_mem_erase k)),shift_there _ e]

/-- Successively intersect the mod-two counts with the positive half
of the next coordinate, then take the coboundary. -/
def wt (h : ℝ) (H : (D → ℝ) → I → ℝ) : List I → Cochain D
  | [] => fun _ _ => 1
  | i :: l => cob h (fun s x => if 0 < H x i then wt h H l s x else 0)

lemma wt_closed (h : ℝ) (H : (D → ℝ) → I → ℝ) (l : List I) (s : Finset D) (x : D → ℝ) :
    cob h (wt h H l) s x = 0 := by
  cases l with
  | nil => simp [cob,wt,CharTwo.add_self_eq_zero]
  | cons => exact cob_sq h _ _ _

variable {h : ℝ} {H : (D → ℝ) → I → ℝ}

lemma wt_constant (hh : 0 ≤ h) {l : List I} {s : Finset D} {x : D → ℝ}
    {k : I} (hk : k ∈ l) (p : Prop)
    (hp : ∀ y ∈ box h s x, 0 < H y k ↔ p) : wt h H l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hk
  | cons i l ih =>
    rw [wt,cob]
    have hm (j : D) (hj : j ∈ s) (a : ℝ) (ha : |a| ≤ h) :
        shift x j a ∈ box h s x := box_face ha hj x (center_mem hh _ _)
    rcases List.mem_cons.mp hk with rfl|hk
    · by_cases hq : p
      · rw [← wt_closed h H l s x,cob]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos ((hp _ (hm j hj _ (by simp [abs_of_nonneg hh]))).mpr hq),
            if_pos ((hp _ (hm j hj _ (abs_le.mpr ⟨by linarith,le_rfl⟩))).mpr hq)]
      apply Finset.sum_eq_zero
      intro j hj
      have k (a : ℝ) (ha : |a| ≤ h) := mt (hp _ (hm j hj a ha)).mp hq
      simp only [if_neg (k (-h) (by simp [abs_of_nonneg hh])),
        if_neg (k h (abs_of_nonneg hh).le),add_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have k (a : ℝ) (ha : |a| ≤ h) :
        wt h H l (s.erase j) (shift x j a) = 0 :=
      ih hk (fun y hy => hp y (box_face ha hj x hy))
    simp [k (-h) (by simp [abs_of_nonneg hh]),k h (abs_of_nonneg hh).le]

end

section

variable {D I : Type} [DecidableEq D]

def reflectAxes (a : D → Bool) (x : D → ℝ) (j : D) : ℝ := if a j then -x j else x j

lemma reflect_shift (a : D → Bool) (x : D → ℝ) (i : D) (t : ℝ) :
    reflectAxes a (shift x i t) =
      shift (reflectAxes a x) i (if a i then -t else t) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [shift_here]
    unfold reflectAxes
    split <;> simp [shift_here,add_comm]
  simp [reflectAxes,shift_there _ h]

lemma wt_mirror {h : ℝ} (hh : 0 ≤ h) (H : (D → ℝ) → I → ℝ) (l : List I)
    (a : D → Bool) (s : Finset D) (x : D → ℝ)
    (hs : ∀ y ∈ box h s x, H (reflectAxes a y) = H y) :
    wt h H l s (reflectAxes a x) = wt h H l s x := by
  induction l generalizing s x with
  | nil => rfl
  | cons i l ih =>
    rw [wt,cob,cob]
    refine Finset.sum_congr rfl fun j hj => ?_
    let f := fun u => if 0 < H u i then wt h H l (s.erase j) u else 0
    have eqn (t : ℝ) (ht : |t| ≤ h) :
        f (shift (reflectAxes a x) j (if a j then -t else t)) = f (shift x j t) := by
      rw [← reflect_shift]
      have sub := box_face ht hj x
      unfold f
      rw [hs _ (sub (center_mem hh _ _)), ih _ _ (fun y hy => hs y (sub hy))]
    change f _ + f _ = f _ + f _
    have hp := eqn h (abs_of_nonneg hh).le
    have hn := eqn (-h) (by simp [abs_of_nonneg hh])
    cases ha : a j <;> simp only [ha,Bool.false_eq_true,if_false,if_true,neg_neg] at hp hn
    · rw [hp,hn]
    rw [hp,hn,add_comm]

end

section

variable {I : Type} [DecidableEq I] {h : ℝ}

def Crosses (p : I → ℝ) (h : ℝ) (s : Finset (Option I)) (x : Option I → ℝ) (i : I) : Prop :=
  some i ∈ s ∧ x (some i) - h ≤ p i ∧ p i < x (some i) + h

lemma cross_shift (p : I → ℝ) (h : ℝ) (s : Finset (Option I)) (x : Option I → ℝ)
    (j : Option I) (t : ℝ) (i : I) :
    Crosses p h (s.erase j) (shift x j t) i ↔ some i ≠ j ∧ Crosses p h s x i := by
  by_cases e : some i = j
  · subst j
    simp [Crosses]
  simp [Crosses,shift_there _ e,e]

open scoped Classical in
lemma wt_bottom (hh : 0 ≤ h) (H : (Option I → ℝ) → I → ℝ) (p : I → ℝ)
    (hsign : ∀ x : Option I → ℝ, x none = -1 → ∀ i, 0 < H x i ↔ p i < x (some i))
    (l : List I) (hl : l.Nodup) (s : Finset (Option I)) (hs : none ∉ s)
    (x : Option I → ℝ) (hx : x none = -1) :
    wt h H l s x = if ∀ i ∈ l, Crosses p h s x i then 1 else 0 := by
  induction l generalizing s x with
  | nil => simp [wt]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let f := fun (j : Option I) (t : ℝ) =>
      if 0 < H (shift x j t) i then wt h H l (s.erase j) (shift x j t) else 0
    have he (j : Option I) (hj : j ∈ s) (t : ℝ) :
        f j t = if p i < shift x j t (some i) then
          if ∀ k ∈ l, some k ≠ j ∧ Crosses p h s x k then 1 else 0
          else 0 := by
      have hn : none ≠ j := fun e => hs (e.symm ▸ hj)
      have hbot : shift x j t none = -1 := (shift_there x hn _).trans hx
      simp only [f,hsign _ hbot,ih hl _ (fun a => hs (Finset.mem_of_mem_erase a)) _ hbot,
        cross_shift]
    rw [wt,cob]
    change (∑ j ∈ s, (f j (-h) + f j h)) = _
    by_cases hi' : some i ∈ s
    · rw [Finset.sum_eq_single_of_mem (some i) hi']
      · have htail : (∀ k ∈ l, some k ≠ some i ∧ Crosses p h s x k) ↔
            ∀ k ∈ l, Crosses p h s x k := by
          exact ⟨fun a k hk => (a k hk).2, fun a k hk =>
            ⟨fun e => hi (Option.some.inj e ▸ hk),a k hk⟩⟩
        rw [he _ hi',he _ hi',shift_here,shift_here, ← sub_eq_add_neg]
        simp only [htail,List.forall_mem_cons]
        unfold Crosses
        by_cases h1 : p i < x (some i) - h
        · have h2 : p i < x (some i) + h := by linarith
          simp [h1,h2,not_le.mpr h1,CharTwo.add_self_eq_zero]
        have h2 : x (some i) - h ≤ p i := le_of_not_gt h1
        by_cases h3 : p i < x (some i) + h <;> simp [h1,h2,h3,hi']
      · intro j hj hji
        rw [he j hj,he j hj,shift_there x (Ne.symm hji),shift_there x (Ne.symm hji)]
        exact CharTwo.add_self_eq_zero _
    rw [if_neg (fun k => hi' (k i List.mem_cons_self).1)]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : some i ≠ j := fun e => hi' (e.symm ▸ hj)
    rw [he j hj,he j hj,shift_there x hji,shift_there x hji]
    exact CharTwo.add_self_eq_zero _

end

/-! ## An even grid and its boundary -/

section

/- The subdivision has an even number of intervals. No interval
is fixed by reflection about zero, and zero is never an interior point. -/
def mesh (n : ℕ) : ℝ := (2 * (n:ℝ))⁻¹
def mid (n : ℕ) (k : Fin (2*n)) : ℝ := (2 * (k.val:ℝ) + 1) * mesh n - 1

variable {n : ℕ}

lemma mesh_pos (hn : 0 < n) : 0 < mesh n := by unfold mesh; positivity
lemma mesh_mul (hn : 0 < n) : 2 * (n:ℝ) * mesh n = 1 :=
  mul_inv_cancel₀ (by positivity)

lemma mid_bounds (hn : 0 < n) (k : Fin (2*n)) :
    -1 + mesh n ≤ mid n k ∧ mid n k ≤ 1 - mesh n := by
  have h : (k.val:ℝ) + 1 ≤ 2 * (n:ℝ) := by exact_mod_cast k.isLt
  have hm := mesh_pos hn
  unfold mid
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.val) hm.le]
  linarith [mul_le_mul_of_nonneg_right h hm.le,mesh_mul hn]

lemma mid_sign (hn : 0 < n) (k : Fin (2*n)) :
    mid n k ≤ -mesh n ∨ mesh n ≤ mid n k := by
  have hm := mesh_pos hn
  unfold mid
  rcases lt_or_ge k.val n with e|e
  · have h : (k.val:ℝ)+1 ≤ n := by exact_mod_cast e
    left
    linarith [mul_le_mul_of_nonneg_right h hm.le,mesh_mul hn]
  · have h : (n:ℝ) ≤ k.val := by exact_mod_cast e
    right
    linarith [mul_le_mul_of_nonneg_right h hm.le,mesh_mul hn]

lemma mid_rev (hn : 0 < n) (k : Fin (2*n)) : mid n k.rev = -mid n k := by
  have e : k.rev.val + k.val + 1 = 2*n := by
    change 2*n - (k.val+1) + k.val + 1 = _
    omega
  have h : (k.rev.val:ℝ)+k.val+1 = 2*(n:ℝ) := by exact_mod_cast e
  unfold mid
  linarith [congrArg (fun a => a * mesh n) h,mesh_mul hn]

lemma one_cross (hn : 0 < n) (p : ℝ) (hp : -1 < p) (hp' : p < 1) :
    ∃! k : Fin (2*n), mid n k - mesh n ≤ p ∧ p < mid n k + mesh n := by
  let r := (p+1) * n
  have hr : 0 ≤ r := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have e (k : Fin (2*n)) :
      (mid n k - mesh n ≤ p ∧ p < mid n k + mesh n) ↔ ⌊r⌋₊ = k.val := by
    rw [Nat.floor_eq_iff hr,mid,mesh]
    dsimp [r]
    have h : 0 < (n:ℝ) := by exact_mod_cast hn
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;>
      field_simp at a b ⊢ <;> linarith
  have h : ⌊r⌋₊ < 2*n := by
    rw [Nat.floor_lt hr]
    unfold r
    push_cast
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  exact ⟨⟨_,h⟩,(e _).mpr rfl,fun k hk => Fin.ext ((e k).mp hk).symm⟩

end

section

variable {D : Type} [DecidableEq D] {n : ℕ}

abbrev Slice (n : ℕ) (i : D) := {j // j ≠ i} → Fin (2*n)

def side (i : D) (r : Slice n i) (a : ℝ) (j : D) :=
  if e : j = i then a else mid n (r ⟨j,e⟩)

def center (r : D → Fin (2*n)) (j : D) := mid n (r j)

@[simp] lemma side_eq (i : D) (r : Slice n i) (a : ℝ) : side i r a i = a := by simp [side]

lemma side_ne {i j : D} (r : Slice n i) (a : ℝ) (e : j ≠ i) :
    side i r a j = mid n (r ⟨j,e⟩) := by simp [side,e]

lemma telescope (hn : 0 < n) (g : ℝ → ZMod 2) :
    (∑ k : Fin (2*n), (g (mid n k + -mesh n) + g (mid n k + mesh n))) =
    g (-1) + g 1 := by
  let V (i : ℕ) := g (2 * (i:ℝ) * mesh n - 1)
  have h (k : Fin (2*n)) :
      g (mid n k + -mesh n) + g (mid n k + mesh n) = V k.val - V (k.val+1) := by
    rw [sub_eq_add_neg, CharTwo.neg_eq (V (k.val+1))]
    dsimp [mid,V]
    push_cast
    congr 2 <;> ring
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun k => V k - V (k+1)),Finset.sum_range_sub']
  have e : V (2*n) = g 1 := by
    unfold V
    push_cast
    congr 1
    linarith [mesh_mul hn]
  simp [e,sub_eq_add_neg,CharTwo.neg_eq, show V 0 = g (-1) by simp [V]]

lemma axis_total [Fintype D] (hn : 0 < n) (i : D) (f : (D → ℝ) → ZMod 2) :
    (∑ r : D → Fin (2*n), (f (shift (center r) i (-mesh n)) +
      f (shift (center r) i (mesh n)))) =
    ∑ r : Slice n i, (f (side i r (-1)) + f (side i r 1)) := by
  let e := Equiv.piSplitAt i (fun _ => Fin (2*n))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← telescope hn (fun a => f (side i r a))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he (a : ℝ) : shift (center (e.symm (k,r))) i a = side i r (mid n k + a) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [center,e,Equiv.piSplitAt_symm_apply]
    rw [shift_there _ hj, side_ne _ _ hj]
    simp [center,e,Equiv.piSplitAt_symm_apply,hj]
  rw [he,he]

def faces [Fintype D] (n : ℕ) (f : Cochain D) (i : D) (a : ℝ) :=
  ∑ r : Slice n i, f (Finset.univ.erase i) (side i r a)

lemma face_sum [Fintype D] {I : Type} (hn : 0 < n)
    (H : (D → ℝ) → I → ℝ) (l : List I) :
    (∑ i, (faces n (wt (mesh n) H l) i (-1) + faces n (wt (mesh n) H l) i 1)) = 0 := by
  have h := Finset.sum_eq_zero (s := Finset.univ) (fun (r : D → Fin (2*n)) _ =>
    wt_closed (mesh n) H l Finset.univ (center r))
  unfold cob at h
  rw [Finset.sum_comm] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [axis_total hn i,Finset.sum_add_distrib]
  rfl

end

section

variable {D I : Type} [DecidableEq D] [Fintype D] [Fintype I]

lemma vanish_on_compact (H : (D → ℝ) → I → ℝ) (hc : Continuous H)
    {K : Set (D → ℝ)} (hk : IsCompact K) (hne : ∀ x ∈ K, H x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ K, ∀ s, wt (mesh n) H Finset.univ.toList s x = 0 := by
  classical
  let U : I × Bool → Set (D → ℝ) := fun ib =>
    if ib.2 then {y | 0 < H y ib.1} else {y | H y ib.1 < 0}
  have ho : ∀ ib, IsOpen (U ib) := by
    rintro ⟨i,b⟩
    have h := (continuous_apply i).comp hc
    cases b
    · exact isOpen_lt h continuous_const
    exact isOpen_lt continuous_const h
  have hcover : K ⊆ ⋃ ib, U ib := by
    intro x hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hne x hx)
    rcases lt_or_gt_of_ne hi with h|h
    · exact Set.mem_iUnion.mpr ⟨(i,false),h⟩
    exact Set.mem_iUnion.mpr ⟨(i,true),h⟩
  obtain ⟨δ,hδ,hu⟩ := lebesgue_number_lemma_of_metric hk ho hcover
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  have hn : 0 < m+1 := by omega
  have hh := mesh_pos hn
  have hlt : mesh (m+1) < δ := by
    apply lt_of_le_of_lt _ hm
    unfold mesh
    rw [← one_div,Nat.cast_add,Nat.cast_one]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨m+1,hn,?_⟩
  intro x hx s
  obtain ⟨⟨i,b⟩,hi⟩ := hu x hx
  have hsub : box (mesh (m+1)) s x ⊆ U (i,b) := by
    intro y hy
    apply hi
    apply lt_of_le_of_lt _ hlt
    rw [dist_pi_le_iff hh.le]
    simpa only [Real.dist_eq] using hy.1
  refine wt_constant hh.le (k := i) (by simp) (b = true) ?_
  intro y hy
  have h := hsub hy
  cases b with
  | false =>
    change H y i < 0 at h
    simp [not_lt.mpr h.le]
  | true =>
    change 0 < H y i at h
    simp [h]

end

section

variable {D : Type} [DecidableEq D] {n : ℕ} {i : D}

def turn (a : D → Bool) (r : Slice n i) : Slice n i :=
  fun j => if a j.val then (r j).rev else r j

omit [DecidableEq D] in
lemma turn_twice (a : D → Bool) (r : Slice n i) : turn a (turn a r) = r := by
  funext j
  by_cases hj : a j.val <;> simp [turn,hj]

omit [DecidableEq D] in
lemma turn_free (hn : 0 < n) {a : D → Bool} (hi : a i = false)
    (he : ∃ j, a j = true) (r : Slice n i) : turn a r ≠ r := by
  obtain ⟨j,hj⟩ := he
  have hji : j ≠ i := by rintro rfl; simp [hi] at hj
  let k : {j // j ≠ i} := ⟨j,hji⟩
  intro h
  have hrev : (r k).rev = r k := by
    have e : a k.val = true := hj
    simpa only [turn,e,if_true] using congrFun h k
  have hw := mid_rev hn (r k)
  rw [hrev] at hw
  rcases mid_sign hn (r k) with h1 | h1 <;> linarith [mesh_pos hn]

lemma side_turn (hn : 0 < n) {a : D → Bool} (hi : a i = false) (r : Slice n i)
    (u : ℝ) : side i (turn a r) u = reflectAxes a (side i r u) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [reflectAxes,hi]
  simp only [reflectAxes,side_ne _ _ hj,turn]
  split <;> simp [mid_rev hn]

variable {I : Type} [DecidableEq I] [Fintype I]

def liftFlip (a : I → Bool) : Option I → Bool
  | none => false
  | some i => a i

lemma paired_sum (hn : 0 < n) (H : (Option I → ℝ) → I → ℝ) (i : I)
    (a : I → Bool) (hi : a i = false) (he : ∃ j, a j = true)
    (hflip : ∀ x : Option I → ℝ, x (some i) = -1 → 0 ≤ x none →
      H (reflectAxes (liftFlip a) x) = H x)
    (hz : ∀ r : Slice n (some i), side (some i) r (-1) none ≤ 0 →
      wt (mesh n) H Finset.univ.toList (Finset.univ.erase (some i)) (side (some i) r (-1)) = 0) :
    faces n (wt (mesh n) H Finset.univ.toList) (some i) (-1) = 0 := by
  let b := liftFlip a
  have hb : b (some i) = false := hi
  have hh := mesh_pos hn
  unfold faces
  refine Finset.sum_involution (fun r _ => turn b r) ?_
    (fun r _ _ => turn_free hn hb (by obtain ⟨j,hj⟩ := he; exact ⟨some j,hj⟩) r)
    (fun r _ => Finset.mem_univ _) (fun r _ => turn_twice b r)
  intro r _
  let x := side (some i) r (-1)
  have hcases : x none ≤ -mesh n ∨ mesh n ≤ x none := by
    dsimp only [x]
    rw [side_ne _ _ (by simp : (none : Option I) ≠ some i)]
    exact mid_sign hn _
  rcases hcases with h|h
  · have ht : side (some i) (turn b r) (-1) none = x none := by
      rw [side_turn hn hb]
      rfl
    rw [hz r (by change x none ≤ 0; linarith),hz (turn b r) (by rw [ht];linarith),add_zero]
  have hs (y) (hy : y ∈ box (mesh n) (Finset.univ.erase (some i)) x) :
      H (reflectAxes b y) = H y := by
    apply hflip
    · rw [hy.2 (some i) (by simp)]
      exact side_eq _ _ _
    · linarith [(abs_le.mp (hy.1 none)).1]
  rw [side_turn hn hb,wt_mirror hh.le H _ b _ x hs,CharTwo.add_self_eq_zero]

end

section

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}

lemma bottom_sum (hn : 0 < n) (H : (Option I → ℝ) → I → ℝ) (p : I → ℝ)
    (hp : ∀ i, -1 < p i ∧ p i < 1)
    (hsign : ∀ x : Option I → ℝ, x none = -1 → ∀ i, 0 < H x i ↔ p i < x (some i)) :
    faces n (wt (mesh n) H Finset.univ.toList) none (-1) = 1 := by
  classical
  have hchoice (i : I) : ∃ k : Fin (2*n),
      (mid n k - mesh n ≤ p i ∧ p i < mid n k + mesh n) ∧
      ∀ j, (mid n j - mesh n ≤ p i ∧ p i < mid n j + mesh n) → j = k :=
    one_cross hn (p i) (hp i).1 (hp i).2
  choose k hk huniq using hchoice
  let r : Slice n (none : Option I) := fun j => k (Option.get j.val (by
    cases j with
    | mk j hj => cases j <;> simp at hj ⊢))
  let s := (Finset.univ : Finset (Option I)).erase none
  have h (q : Slice n (none : Option I)) :
      (∀ i ∈ (Finset.univ : Finset I).toList, Crosses p (mesh n) s (side none q (-1)) i)
      ↔ q = r := by
    constructor
    · intro hh
      funext j
      rcases j with ⟨_|i,hj⟩
      · exact (hj rfl).elim
      have a := (hh i (by simp)).2
      rw [side_ne _ _ (show some i ≠ none by simp)] at a
      exact huniq i _ a
    · rintro rfl i _
      exact ⟨by simp [s],by simpa [r,side] using hk i⟩
  have hx (q : Slice n (none : Option I)) :
      wt (mesh n) H Finset.univ.toList s (side none q (-1)) = if q = r then 1 else 0 := by
    rw [wt_bottom (mesh_pos hn).le H p hsign _
      (Finset.nodup_toList _) s (by simp [s]) _ (side_eq _ _ _)]
    simp only [h]
  change (∑ q : Slice n (none : Option I),
    wt (mesh n) H Finset.univ.toList s (side none q (-1))) = 1
  simp [hx]

end

section

variable {I : Type} [DecidableEq I] [Fintype I]

def unitBox (D : Type) := Set.Icc (fun _ : D => (-1:ℝ)) (fun _ => (1:ℝ))

def rim (A : I → Prop) : Set (Option I → ℝ) :=
  unitBox (Option I) ∩ ({x | x none = 1} ∪
    ⋃ i, {x | x (some i) = 1 ∨ x (some i) = -1 ∧ (¬ A i ∨ x none ≤ 0)})

omit [DecidableEq I] in
lemma compact_rim (A : I → Prop) : IsCompact (rim A) := by
  unfold rim unitBox
  refine isCompact_Icc.inter_right (IsClosed.union
    (isClosed_eq (continuous_apply none) continuous_const) (isClosed_iUnion_of_finite ?_))
  intro i
  exact (isClosed_eq (continuous_apply (some i)) continuous_const).union
    ((isClosed_eq (continuous_apply (some i)) continuous_const).inter
      (isClosed_const.union (isClosed_le (continuous_apply none) continuous_const)))

lemma side_box {D : Type} [DecidableEq D] {n : ℕ} (hn : 0 < n) (j : D) (r : Slice n j)
    {a : ℝ} (ha : -1 ≤ a) (hb : a ≤ 1) : side j r a ∈ unitBox D := by
  suffices ∀ i, -1 ≤ side j r a i ∧ side j r a i ≤ 1 from
    ⟨fun i => (this i).1,fun i => (this i).2⟩
  intro i
  by_cases e : i = j
  · subst i; simpa using And.intro ha hb
  rw [side_ne _ _ e]
  obtain ⟨h,k⟩ := mid_bounds hn (r ⟨i,e⟩)
  constructor <;> linarith [mesh_pos hn]

/-- The bottom has odd count. Every other face either avoids zero or
contributes in pairs. The upper half of each designated face has its
own reflection, independent of the other faces. -/
theorem cubical_obstruction (H : (Option I → ℝ) → I → ℝ) (hc : Continuous H)
    (p : I → ℝ) (hp : ∀ i, -1 < p i ∧ p i < 1)
    (hb : ∀ x : Option I → ℝ, x none = -1 → ∀ i, 0 < H x i ↔ p i < x (some i))
    (A : I → Prop) (hnz : ∀ x ∈ rim A, H x ≠ 0)
    (hm : ∀ i, A i → ∃ a : I → Bool, a i = false ∧ (∃ j, a j = true) ∧
      ∀ x : Option I → ℝ, x (some i) = -1 → 0 ≤ x none → H (reflectAxes (liftFlip a) x) = H x) :
    False := by
  obtain ⟨n,hn,hz⟩ := vanish_on_compact H hc (compact_rim A) hnz
  let f := wt (mesh n) H Finset.univ.toList
  have ht (i : Option I) : faces n f i 1 = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    apply hz
    refine ⟨side_box hn i r (by norm_num) le_rfl,?_⟩
    cases i with
    | none => exact Or.inl (side_eq _ _ _)
    | some i => exact Or.inr (Set.mem_iUnion.mpr ⟨i,Or.inl (side_eq _ _ _)⟩)
  have hl (i : I) : faces n f (some i) (-1) = 0 := by
    have h0 (r : Slice n (some i))
        (q : ¬ A i ∨ side (some i) r (-1) none ≤ 0) :
        f (Finset.univ.erase (some i)) (side (some i) r (-1)) = 0 := by
      apply hz
      exact ⟨side_box hn _ _ le_rfl (by norm_num),
        Or.inr (Set.mem_iUnion.mpr ⟨i,Or.inr ⟨side_eq _ _ _,q⟩⟩)⟩
    by_cases e : A i
    · obtain ⟨a,hi,he,hflip⟩ := hm i e
      exact paired_sum hn H i a hi he hflip (fun r h => h0 r (Or.inr h))
    exact Finset.sum_eq_zero fun r _ => h0 r (Or.inl e)
  have h := face_sum hn H Finset.univ.toList
  have h1 : faces n f none (-1) = 1 := bottom_sum hn H p hp hb
  change (∑ i, (faces n f i (-1) + faces n f i 1)) = 0 at h
  simp [Fintype.sum_option,ht,hl,h1] at h

end

/-! ## The quadratic map and its second preimage -/

section

variable {I : Type} [Fintype I]

lemma quad_far (Q : (I → ℝ) → ℝ) (hc : Continuous Q)
    (hh : ∀ (t : ℝ) x, Q (t • x) = t ^ 2 * Q x)
    (hp : ∀ x, x ≠ 0 → 0 < Q x) {p : I → ℝ} (hne : p ≠ 0) :
    ∃ R : ℝ, ‖p‖ < R ∧ ∀ x, R ≤ ‖x‖ → Q p < Q x := by
  have unit (x : I → ℝ) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : I → ℝ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0 : I → ℝ) 1).exists_isMinOn
    ⟨_,unit p hne⟩ hc.continuousOn
  have hy' := hp y (by intro e; simp [e] at hy)
  let R := max ‖p‖ (Real.sqrt (Q p / Q y)) + 1
  refine ⟨R,by unfold R; linarith [le_max_left ‖p‖ (Real.sqrt (Q p / Q y))],?_⟩
  intro x hx
  have hgt : Real.sqrt (Q p / Q y) < ‖x‖ := by
    unfold R at hx
    linarith [le_max_right ‖p‖ (Real.sqrt (Q p / Q y))]
  have hnx := (Real.sqrt_nonneg _).trans_lt hgt
  have hm' : Q y ≤ Q (‖x‖⁻¹ • x) := hm (unit x (norm_ne_zero_iff.mp hnx.ne'))
  rw [hh,inv_pow,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hnx)] at hm'
  have h := (Real.sqrt_lt' hnx).mp hgt
  linarith [(div_lt_iff₀ hy').mp h]

end

section

variable {I : Type} {A : I → Prop} [DecidablePred A]

def plot (A : I → Prop) [DecidablePred A] (R : ℝ) (x : Option I → ℝ) (i : I) :=
  R * (x (some i) + if A i then 1 else 0)

def normalized (A : I → Prop) [DecidablePred A] (R : ℝ) (p : I → ℝ) (i : I) :=
  p i / R - if A i then 1 else 0

lemma plot_cont (A : I → Prop) [DecidablePred A] (R : ℝ) : Continuous (plot A R) := by
  unfold plot
  fun_prop

lemma plot_nn {R : ℝ} (hR : 0 < R) {x : Option I → ℝ} (hx : x ∈ unitBox (Option I))
    (i : I) (hi : A i) : 0 ≤ plot A R x i := by
  have h : -1 ≤ x (some i) := hx.1 _
  rw [plot,if_pos hi]
  exact mul_nonneg hR.le (by linarith)

lemma plot_low {R : ℝ} {x : Option I → ℝ} {i : I} (hi : A i) (hx : x (some i) = -1) :
    plot A R x i = 0 := by simp [plot,hi,hx]

lemma norm_plot [Fintype I] {R : ℝ} (hR : 0 < R) (x : Option I → ℝ) (i : I)
    (hi : x (some i) = 1 ∨ x (some i) = -1 ∧ ¬ A i) : R ≤ ‖plot A R x‖ := by
  apply le_trans _ (norm_le_pi_norm _ i)
  rw [Real.norm_eq_abs,plot,abs_mul,abs_of_pos hR]
  rcases hi with e | ⟨e,h⟩
  · rw [e]
    split <;> norm_num
    linarith
  simp [e,h]

lemma normed_interior [Fintype I] {R : ℝ} {p : I → ℝ} (hR : ‖p‖ < R)
    (hp : ∀ i, A i → 0 < p i) (i : I) :
    -1 < normalized A R p i ∧ normalized A R p i < 1 := by
  have h0 := (norm_nonneg _).trans_lt hR
  have h := abs_lt.mp (show |p i| < R by simpa using (norm_le_pi_norm p i).trans_lt hR)
  rw [normalized]
  by_cases ha : A i
  · rw [if_pos ha]
    constructor <;> linarith [div_pos (hp i ha) h0,(div_lt_one h0).mpr h.2]
  rw [if_neg ha,sub_zero]
  exact ⟨(lt_div_iff₀ h0).mpr (by linarith),(div_lt_one h0).mpr h.2⟩

lemma plot_sign {R : ℝ} (hR : 0 < R) (p : I → ℝ) (x : Option I → ℝ) (i : I) :
    0 < (plot A R x - p) i ↔ normalized A R p i < x (some i) := by
  rw [Pi.sub_apply,plot,normalized,sub_pos,sub_lt_iff_lt_add,div_lt_iff₀ hR,mul_comm]

def offPivot [DecidableEq I] (b : I → Bool) (i j : I) : Bool :=
  if j = i then false else b j

lemma plot_flip [DecidableEq I] (R : ℝ) (b : I → Bool) (i : I) (hi : A i)
    (ha : ∀ j, A j → b j = true → j = i)
    {x : Option I → ℝ} (hx : x (some i) = -1) :
    plot A R (reflectAxes (liftFlip (offPivot b i)) x) = reflectAxes b (plot A R x) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [plot,reflectAxes,liftFlip,offPivot,hx,hi]
  by_cases hb : b j = true
  · have hj : ¬ A j := fun h => e (ha j h hb)
    simp [plot,reflectAxes,liftFlip,offPivot,hj,e,hb]
  simp [plot,reflectAxes,liftFlip,offPivot,e,hb]

end

section

/- Start at the affine linearization, grow to the quadratic map,
then move the requested value past zero. -/
variable {I : Type}

def sweep (F : (I → ℝ) → I → ℝ) (p z : I → ℝ) (t : ℝ) :=
  (z-p) + (1 + min t 0) • F (z-p) + (2 * max t 0) • F p

lemma sweep_start (F : (I → ℝ) → I → ℝ) (p z : I → ℝ) :
    sweep F p z (-1) = z - p := by norm_num [sweep]

lemma sweep_end {F : (I → ℝ) → I → ℝ} {p : I → ℝ}
    (hex : ∀ x, F (p+x) = F p + x + F x) (z : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sweep F p z t = F z - F p + (2 * t) • F p := by
  have h := hex (z-p)
  rw [add_sub_cancel] at h
  rw [sweep,min_eq_right ht,max_eq_left ht,add_zero,one_smul,h]
  abel

lemma sweep_first {F : (I → ℝ) → I → ℝ} {p z : I → ℝ}
    (hh : ∀ (t : ℝ) x, F (t • x) = t ^ 2 • F x)
    (hex : ∀ x, F (p+x) = F p + x + F x)
    {A : I → Prop} (hp : ∀ i, A i → 0 < p i)
    (huniq : ∀ x, (∀ i, A i → 0 ≤ x i) → F x = F p → x = p)
    (hz : ∀ i, A i → 0 ≤ z i) (hne : z ≠ p) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 0) :
    sweep F p z t ≠ 0 := by
  intro he
  rw [sweep,min_eq_left ht',max_eq_right ht',mul_zero,zero_smul,add_zero] at he
  have eqn : F (p+(1+t) • (z-p)) = F p := by
    rw [hex,hh,pow_two,mul_smul,add_assoc,← smul_add,he,smul_zero,add_zero]
  have hpos (i) (hi : A i) : 0 ≤ (p+(1+t) • (z-p)) i := by
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    nlinarith [mul_nonneg (neg_nonneg.mpr ht') (hp i hi).le,
      mul_nonneg (by linarith : 0 ≤ 1 + t) (hz i hi)]
  have eq := huniq _ hpos eqn
  have e : (1+t) • (z-p) = 0 := add_left_cancel (eq.trans (add_zero p).symm)
  rcases smul_eq_zero.mp e with h|h
  · rw [h,zero_smul,add_zero] at he
    exact hne (sub_eq_zero.mp he)
  exact hne (sub_eq_zero.mp h)

lemma sweep_second {F : (I → ℝ) → I → ℝ} {p : I → ℝ}
    (hex : ∀ x, F (p+x) = F p + x + F x)
    (c : (I → ℝ) →ₗ[ℝ] ℝ) (hc : ∀ x, x ≠ 0 → 0 < c (F x))
    (h0 : F 0 = 0) (hp : p ≠ 0) (z : I → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hout : t = 1 ∨ c (F p) < c (F z)) : sweep F p z t ≠ 0 := by
  intro he
  have h := congrArg c he
  rw [sweep_end hex _ ht,map_add,map_sub,map_smul,smul_eq_mul,map_zero] at h
  have hzp : 0 ≤ c (F z) := by
    by_cases hz : z = 0
    · simp [hz,h0]
    exact (hc z hz).le
  cases hout <;> nlinarith [hc p hp,mul_nonneg ht (hc p hp).le]

end

section

variable {I : Type} [Fintype I]

/-- A second solution for a quadratic map, triangularly normalized at p.
Each pivot may be reflected together with its own nonempty set of
nonpivot coordinates. We constrain only the signs of the pivots. -/
theorem quadratic_twin (F : (I → ℝ) → I → ℝ)
    (hc : Continuous F) (hh : ∀ (t : ℝ) x, F (t • x) = t ^ 2 • F x)
    (p : I → ℝ) (hne : p ≠ 0) (hex : ∀ x, F (p+x) = F p + x + F x)
    (c : (I → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ x, x ≠ 0 → 0 < c (F x))
    (A : I → Prop) (hp : ∀ i, A i → 0 < p i)
    (hs : ∀ i, A i → ∃ b : I → Bool, (∀ j, A j → b j = true → j = i) ∧
      (∃ j, j ≠ i ∧ b j = true) ∧ ∀ z, F (reflectAxes b z) = F z) :
    ∃ z, (∀ i, A i → 0 ≤ z i) ∧ F z = F p ∧ z ≠ p := by
  classical
  by_contra! hu
  have h0 : F 0 = 0 := by simpa using hh 0 p
  obtain ⟨R,hR,hout⟩ := quad_far (fun z => c (F z))
    (c.continuous_of_finiteDimensional.comp hc)
    (by intro t x; rw [hh,map_smul,smul_eq_mul]) hpos hne
  have hr := (norm_nonneg _).trans_lt hR
  let H : (Option I → ℝ) → I → ℝ := fun x => sweep F p (plot A R x) (x none)
  have hcH : Continuous H := by
    have he := plot_cont A R
    unfold H sweep
    fun_prop
  refine cubical_obstruction H hcH (normalized A R p) (normed_interior hR hp) ?_ A ?_ ?_
  · intro x hx i
    dsimp only [H]
    rw [hx,sweep_start]
    exact plot_sign hr _ _ _
  · rintro x ⟨hx,hd⟩
    have ht : -1 ≤ x none := hx.1 _
    have hsmall (i : I) (hi : x (some i) = 1 ∨ x (some i) = -1 ∧ ¬ A i) :
        H x ≠ 0 := by
      have h := norm_plot hr x i hi
      rcases le_total (x none) 0 with h'|h'
      · apply sweep_first hh hex hp hu (plot_nn hr hx) _ ht h'
        exact fun e => (hR.trans_le h).ne (congrArg norm e.symm)
      exact sweep_second hex c hpos h0 hne _ h' (Or.inr (hout _ h))
    rcases hd with hd|hd
    · have e : x none = 1 := hd
      exact sweep_second hex c hpos h0 hne _ (by linarith) (Or.inl e)
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
    rcases hi with hi | ⟨hi,h'⟩
    · exact hsmall i (Or.inl hi)
    by_cases ha : A i
    · have ht' := h'.resolve_left (not_not.mpr ha)
      apply sweep_first hh hex hp hu (plot_nn hr hx) _ ht ht'
      intro e
      exact (hp i ha).ne ((plot_low ha hi (R := R)).symm.trans (congrFun e i))
    exact hsmall i (Or.inr ⟨hi,ha⟩)
  intro i hi
  obtain ⟨b,ha,⟨j,hji,hj⟩,hflip⟩ := hs i hi
  refine ⟨offPivot b i,by simp [offPivot],⟨j,by simp [offPivot,hji,hj]⟩,?_⟩
  intro x hx ht
  change sweep F p (plot A R (reflectAxes (liftFlip (offPivot b i)) x)) (x none) =
    sweep F p (plot A R x) (x none)
  rw [sweep_end hex _ ht,sweep_end hex _ ht,plot_flip R b i hi ha hx,hflip]

end

section

lemma section_on_range {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (L : U →ₗ[ℝ] V) :
    ∃ S : V →ₗ[ℝ] U, ∀ v ∈ LinearMap.range L, L (S v) = v := by
  obtain ⟨f,hf⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g,fun v hv => ?_⟩
  have he : g v = f ⟨v,hv⟩ := LinearMap.congr_fun hg ⟨v,hv⟩
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hf ⟨v,hv⟩)

variable {I E : Type} [Fintype I] [Fintype E]

/-- Complete the target to a square map using an auxiliary quadratic
with identity derivative. This avoids any need to assume the derivative
of the measurements is injective. -/
theorem measurement_twin (L : (I → ℝ) → E → ℝ) (D : (I → ℝ) →ₗ[ℝ] E → ℝ)
    (p : I → ℝ) (hne : p ≠ 0)
    (lc : Continuous L) (lh : ∀ (t : ℝ) x, L (t • x) = t ^ 2 • L x)
    (ld : ∀ x, L (p+x) = L p + D x + L x)
    (lr : ∀ x, L x ∈ LinearMap.range D)
    (lp : ∀ x, x ≠ 0 → 0 < ∑ e, L x e)
    (Q : (I → ℝ) → I → ℝ) (qc : Continuous Q) (qh : ∀ (t : ℝ) x, Q (t • x) = t ^ 2 • Q x)
    (qd : ∀ x, Q (p+x) = Q p + x + Q x)
    (A : I → Prop) (hp : ∀ i, A i → 0 < p i)
    (hs : ∀ i, A i → ∃ b : I → Bool, (∀ j, A j → b j = true → j = i) ∧
      (∃ j, j ≠ i ∧ b j = true) ∧
      (∀ z, L (reflectAxes b z) = L z) ∧ ∀ z, Q (reflectAxes b z) = Q z) :
    ∃ z, (∀ i, A i → 0 ≤ z i) ∧ L z = L p ∧ z ≠ p := by
  obtain ⟨S,hS⟩ := section_on_range D
  let F (x : I → ℝ) := Q x + S (L x - D (Q x))
  have proj (x) : D (F x) = L x := by
    have h := hS _ ((LinearMap.range D).sub_mem (lr x) (LinearMap.mem_range_self D (Q x)))
    unfold F
    rw [map_add,h,add_sub_cancel]
  have fc : Continuous F := by
    have := S.continuous_of_finiteDimensional
    have := D.continuous_of_finiteDimensional
    unfold F
    fun_prop
  have fh (t : ℝ) (x) : F (t • x) = t^2 • F x := by
    unfold F
    rw [qh,lh,map_smul,← smul_sub,map_smul,smul_add]
  have fd (x) : F (p+x) = F p + x + F x := by
    unfold F
    rw [qd,ld,map_add,map_add]
    simp only [map_sub,map_add]
    abel
  let c : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ e, D x e
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have cp (x) (hx : x ≠ 0) : 0 < c (F x) := by
    change 0 < ∑ e, D (F x) e
    rw [proj]
    exact lp x hx
  have fs (i) (hi : A i) :
      ∃ b : I → Bool, (∀ j, A j → b j = true → j = i) ∧
        (∃ j, j ≠ i ∧ b j = true) ∧ ∀ z, F (reflectAxes b z) = F z := by
    obtain ⟨b,h1,h2,h3,h4⟩ := hs i hi
    exact ⟨b,h1,h2,fun z => by unfold F; rw [h3,h4]⟩
  obtain ⟨z,hz,e,k⟩ := quadratic_twin F fc fh p hne fd c cp A hp fs
  exact ⟨z,hz,by rw [← proj,← proj p,e],k⟩

end

/-! ## Rank, duality and equilibrium -/

section

open Module

/-- The direction of a rank-bounded matrix pencil must send the
original kernel into the original image. Otherwise one extra independent
column survives for all sufficiently small nonzero parameters. -/
lemma pencil_range {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (W A : V →ₗ[ℝ] V)
    (hmax : ∀ t : ℝ, finrank ℝ (LinearMap.range (W+t • A)) ≤ finrank ℝ (LinearMap.range W))
    (x : V) (hx : W x = 0) : A x ∈ LinearMap.range W := by
  by_contra hn
  let U := LinearMap.range W
  let J := Fin (finrank ℝ U)
  let b := Module.finBasis ℝ U
  choose u hu using fun j : J => (b j).property
  let F (t : ℝ) (o : Option J) : V := o.elim (A x) (fun j => W (u j) + t • A (u j))
  have e : F 0 ∘ some = U.subtype ∘ b := by
    funext j
    simp [F,hu]
  have h0 : LinearIndependent ℝ (F 0) := by
    rw [linearIndependent_option,e]
    refine ⟨b.linearIndependent.map' _ U.ker_subtype,?_⟩
    have hle : Submodule.span ℝ (Set.range (U.subtype ∘ b)) ≤ U :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact (b j).property)
    exact fun h => hn (hle h)
  have hc : Continuous F := by
    apply continuous_pi
    intro o
    cases o
    · exact continuous_const
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hl : ∀ᶠ t in 𝓝[≠] (0:ℝ), LinearIndependent ℝ (F t) :=
    (hc.continuousAt.continuousWithinAt :
      ContinuousWithinAt F {0}ᶜ 0).eventually
      (isOpen_setOfPred_linearIndependent.eventually_mem h0)
  have hnz : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,hi⟩ := (hnz.and hl).exists
  have ht0 : t ≠ 0 := ht
  let P := W + t • A
  have hP (o : Option J) : F t o ∈ LinearMap.range P := by
    cases o with
    | none =>
      refine ⟨t⁻¹ • x,?_⟩
      simp [P,F,hx,smul_smul,ht0]
    | some j => exact ⟨u j,rfl⟩
  let v (o : Option J) : LinearMap.range P := ⟨_,hP o⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp (LinearMap.range P).subtype hi
  have hk := hv.fintype_card_le_finrank.trans (hmax t)
  simp [J,U] at hk

end

section

open scoped Matrix
open Module
variable {n : ℕ} {E : Type} (s t : E → Fin n)

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Columns (n : ℕ) := Fin 3 → V n

def gap (x : V n) (e : E) := x (s e) - x (t e)

def inc : Matrix E (Fin n) ℝ := Matrix.of fun e i =>
  (if s e = i then 1 else 0) - (if t e = i then 1 else 0)

lemma inc_apply (x : V n) (e : E) : (inc s t *ᵥ x) e = gap s t x e := by
  simp [inc, Matrix.mulVec_apply_eq_sum, gap,sub_mul,ite_mul,Finset.sum_sub_distrib]

variable [Fintype E] [DecidableEq E]

def lap (w : E → ℝ) : V n →ₗ[ℝ] V n :=
  ((inc s t)ᵀ * Matrix.diagonal w * inc s t).mulVecLin

lemma lap_entry (w : E → ℝ) (x : V n) (i : Fin n) :
    lap s t w x i = ∑ e, inc s t e i * (w e * gap s t x e) := by
  rw [lap,Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.transpose_apply,Matrix.mulVec_diagonal,inc_apply]

lemma lap_const (w : E → ℝ) : lap s t w (1 : V n) = 0 := by
  funext i
  simp [lap_entry,gap]

lemma lap_zero : lap s t 0 = 0 := by
  ext x i
  simp [lap_entry]

lemma lap_add_smul (w a : E → ℝ) (r : ℝ) :
    lap s t (w + r • a) = lap s t w + r • lap s t a := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    lap_entry,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma lap_sub (w a : E → ℝ) :
    lap s t (w-a) = lap s t w - lap s t a := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [LinearMap.sub_apply,Pi.sub_apply,lap_entry,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma lap_pair (w : E → ℝ) (x y : V n) :
    y ⬝ᵥ lap s t w x = ∑ e, w e * gap s t x e * gap s t y e := by
  rw [lap,Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  exact Finset.sum_congr rfl fun e _ => by
    rw [Matrix.mulVec_diagonal,inc_apply,inc_apply,mul_comm]

lemma lap_symm (w : E → ℝ) (x y : V n) :
    y ⬝ᵥ lap s t w x = x ⬝ᵥ lap s t w y := by
  rw [lap_pair, lap_pair]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

section

open scoped Matrix
variable {E : Type} [Fintype E]

lemma dot_sep (U : Submodule ℝ (E → ℝ)) (v : E → ℝ)
    (h : ∀ a : E → ℝ, (∀ u ∈ U, a ⬝ᵥ u = 0) → a ⬝ᵥ v = 0) : v ∈ U := by
  classical
  by_contra hv
  obtain ⟨f,hf,hv'⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[ℝ] ℝ) hv 1
  let a := fun i => f (Pi.single i 1)
  have ha (u) : a ⬝ᵥ u = f u := by
    have hu : ∑ i, u i • Pi.single i (1 : ℝ) = u := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← hu]
    simp only [map_sum,map_smul,smul_eq_mul,dotProduct,a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e := h a fun u hu => (ha u).trans (LinearMap.congr_fun hf ⟨u,hu⟩)
  rw [ha,hv'] at e
  exact one_ne_zero e

lemma range_symm {W : (E → ℝ) →ₗ[ℝ] E → ℝ}
    (sym : ∀ x y, y ⬝ᵥ W x = x ⬝ᵥ W y)
    (v : E → ℝ) (h : ∀ x, W x = 0 → x ⬝ᵥ v = 0) : v ∈ LinearMap.range W := by
  apply dot_sep
  intro a ha
  apply h
  apply dotProduct_self_eq_zero.mp
  rw [← sym]
  exact ha _ (LinearMap.mem_range_self _ _)

end

section

open scoped Matrix
open Module
variable {n : ℕ} {E : Type} (s t : E → Fin n)
variable [Fintype E] [DecidableEq E]

/-- A stress is in equilibrium on all three coordinate columns. -/
def balances (P : Columns n) (w : E → ℝ) := ∀ j, lap s t w (P j) = 0

def maximal (P : Columns n) (w : E → ℝ) :=
  balances s t P w ∧ ∀ a, balances s t P a →
    finrank ℝ (LinearMap.range (lap s t a)) ≤ finrank ℝ (LinearMap.range (lap s t w))

lemma choose_stress (P : Columns n) : ∃ w, maximal s t P w := by
  classical
  let r (w : E → ℝ) := finrank ℝ (LinearMap.range (lap s t w))
  let S := r '' {w | balances s t P w}
  have hs : S.Finite := by
    refine (finite_Iic (finrank ℝ (V n))).subset ?_
    rintro _ ⟨w,_,rfl⟩
    exact (lap s t w).finrank_range_le
  have he : S.Nonempty := ⟨_,0,fun _ => by simp [lap_zero],rfl⟩
  obtain ⟨_,⟨w,hw,rfl⟩,ht⟩ := S.exists_max_image id hs he
  exact ⟨w,hw,fun a ha => ht _ ⟨a,ha,rfl⟩⟩

lemma stress_range {P : Columns n} {w a : E → ℝ}
    (hm : maximal s t P w) (ha : balances s t P a)
    (x : V n) (hx : lap s t w x = 0) :
    lap s t a x ∈ LinearMap.range (lap s t w) := by
  apply pencil_range _ _ _ x hx
  intro r
  rw [← lap_add_smul]
  exact hm.2 _ fun j => by simp [lap_add_smul,hm.1 j,ha j]

lemma lap_differentiate (d : Derivation ℚ ℝ ℝ) (w : E → ℝ) (x : V n) :
    d ∘ (lap s t w x) = lap s t (d ∘ w) x + lap s t w (d ∘ x) := by
  funext i
  simp only [Function.comp_apply,Pi.add_apply,lap_entry,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hb : d (inc s t e i) = 0 := by
    simp only [inc,Matrix.of_apply,map_sub,apply_ite d]
    simp
  rw [Derivation.leibniz,hb,Derivation.leibniz]
  simp only [gap,map_sub,Function.comp_apply,smul_eq_mul]
  ring

lemma lap_differentiate_ker (d : Derivation ℚ ℝ ℝ) {w : E → ℝ} {x : V n}
    (h : lap s t w x = 0) : lap s t (d ∘ w) x = -lap s t w (d ∘ x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← lap_differentiate,h]
  funext i
  simp

end

/-! ## The range of the differential -/

section

open scoped Matrix
open Module
variable {n : ℕ} {E : Type} (s t : E → Fin n)

def lengths (Z : Columns n) : E → ℝ := fun e => ∑ j, (gap s t (Z j) e)^2

def tangent (P : Columns n) : Columns n →ₗ[ℝ] E → ℝ where
  toFun v e := 2 * ∑ j, gap s t (P j) e * gap s t (v j) e
  map_add' v u := by
    funext e
    simp only [Pi.add_apply,gap,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' r v := by
    funext e
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,gap,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma lengths_cont [Fintype E] : Continuous (lengths s t) := by
  unfold lengths gap
  fun_prop

lemma lengths_hom (r : ℝ) (Z : Columns n) :
    lengths s t (r • Z) = r^2 • lengths s t Z := by
  funext e
  simp only [lengths,Pi.smul_apply,gap,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma lengths_expansion (P Z : Columns n) :
    lengths s t (P + Z) = lengths s t P + tangent s t P Z + lengths s t Z := by
  funext e
  change ∑ j, gap s t ((P+Z) j) e ^ 2 =
    (∑ j, gap s t (P j) e ^ 2) + 2 * (∑ j, gap s t (P j) e * gap s t (Z j) e) +
      ∑ j, gap s t (Z j) e ^ 2
  simp only [Pi.add_apply,gap,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype E] [DecidableEq E]

lemma lengths_pair (Z : Columns n) (a : E → ℝ) :
    a ⬝ᵥ lengths s t Z = ∑ j, Z j ⬝ᵥ lap s t a (Z j) := by
  change (∑ e, a e * ∑ j, gap s t (Z j) e ^ 2) = _
  simp only [lap_pair,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma tangent_pair (P u : Columns n) (a : E → ℝ) :
    a ⬝ᵥ tangent s t P u = 2 * ∑ j, u j ⬝ᵥ lap s t a (P j) := by
  change (∑ e, a e * (2 * ∑ j, gap s t (P j) e * gap s t (u j) e)) = _
  simp only [lap_pair,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

section

open scoped Matrix
open Module
variable {n : ℕ} {E : Type} (s t : E → Fin n)
variable [Fintype E] [DecidableEq E]

lemma lift_annihilator (P : Columns n) (w a : E → ℝ)
    (ha : ∀ u : Columns n, (∀ j, lap s t w (u j) = 0) → a ⬝ᵥ tangent s t P u = 0) :
    ∃ u : Columns n, ∀ j, lap s t w (u j) = -lap s t a (P j) := by
  suffices h : ∀ j, -lap s t a (P j) ∈ LinearMap.range (lap s t w) by
    choose u hu using h
    exact ⟨u,hu⟩
  intro j
  apply range_symm (lap_symm s t w)
  intro x hx
  have h := ha (fun k => if k = j then x else 0) (by
    intro k
    split
    · exact hx
    exact map_zero _)
  rw [tangent_pair,Finset.sum_eq_single j] at h
  · rw [dotProduct_neg]
    simp at h
    exact neg_eq_zero.mpr h
  · intro k _ hne
    simp [hne]
  · simp

/-- An annihilator of the infinitesimal measurements on the kernel acts
like a stress there, even if it does not balance the original framework. -/
lemma annihilator_in_range {P : Columns n} {w : E → ℝ}
    (hm : maximal s t P w)
    (hd : ∀ u : Columns n, ∃ d : Derivation ℚ ℝ ℝ, ∀ j, d ∘ P j = u j)
    (a : E → ℝ)
    (ha : ∀ u : Columns n, (∀ j, lap s t w (u j) = 0) → a ⬝ᵥ tangent s t P u = 0)
    (x : V n) (hx : lap s t w x = 0) :
    lap s t a x ∈ LinearMap.range (lap s t w) := by
  obtain ⟨u,hu⟩ := lift_annihilator s t P w a ha
  obtain ⟨d,h⟩ := hd u
  have hb : balances s t P (a - d ∘ w) := by
    intro j
    rw [lap_sub,LinearMap.sub_apply,lap_differentiate_ker s t d (hm.1 j),h,hu,
      neg_neg,sub_self]
  have hr := stress_range s t hm hb x hx
  rw [lap_sub,LinearMap.sub_apply,lap_differentiate_ker s t d hx,sub_neg_eq_add] at hr
  simpa only [add_sub_cancel_right] using
    (LinearMap.range (lap s t w)).sub_mem hr (LinearMap.mem_range_self _ (d ∘ x))

lemma lengths_mem {P : Columns n} {w : E → ℝ}
    (hm : maximal s t P w)
    (hd : ∀ u : Columns n, ∃ d : Derivation ℚ ℝ ℝ, ∀ j, d ∘ P j = u j)
    (U : Submodule ℝ (E → ℝ))
    (hU : ∀ u : Columns n, (∀ j, lap s t w (u j) = 0) → tangent s t P u ∈ U)
    (Z : Columns n) (hZ : ∀ j, lap s t w (Z j) = 0) :
    lengths s t Z ∈ U := by
  apply dot_sep
  intro a ha
  rw [lengths_pair]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨v,hv⟩ := annihilator_in_range s t hm hd a
    (fun u hu => ha _ (hU u hu)) (Z j) (hZ j)
  rw [← hv,lap_symm,hZ,dotProduct_zero]

end

/-! ## Triangular coordinates for the stress kernel -/

section

variable {n : ℕ}

/-- An affine coordinate frame, extended to the whole column space.
The three generic columns and the constant column are its dual vectors. -/
structure Frame (P : Columns n) where
  project : V n →ₗ[ℝ] Option (Fin 3) → ℝ
  one : project 1 = Pi.single none 1
  col : ∀ j, project (P j) = Pi.single (some j) 1

variable {P : Columns n} (C : Frame P)

def orig := (LinearMap.proj none).comp C.project
def row (i : Fin 3) := (LinearMap.proj (some i)).comp C.project

@[simp] lemma orig_one : orig C 1 = 1 := by
  change C.project 1 none = _
  simp [C.one]
@[simp] lemma row_one (i : Fin 3) : row C i 1 = 0 := by
  change C.project 1 (some i) = _
  simp [C.one]
@[simp] lemma orig_col (j : Fin 3) : orig C (P j) = 0 := by
  change C.project (P j) none = _
  simp [C.col]
@[simp] lemma row_col (i j : Fin 3) : row C i (P j) = if i = j then 1 else 0 := by
  change C.project (P j) (some i) = _
  simp [C.col,Pi.single_apply]

def embedFrame (Y : Columns n) : (Option (Fin 3) → ℝ) →ₗ[ℝ] V n where
  toFun c i := c none + ∑ k, c (some k) * Y k i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_assoc]

lemma make_frame (Y : Columns n) (h : LinearMap.ker (embedFrame Y) = ⊥) :
    Nonempty (Frame Y) := by
  obtain ⟨C,hC⟩ := (embedFrame Y).exists_leftInverse_of_injective h
  have he (q) : C (embedFrame Y q) = q := LinearMap.congr_fun hC q
  refine ⟨⟨C,?_,fun j => ?_⟩⟩
  · rw [← he (Pi.single none 1)]
    congr 1
    funext i
    simp [embedFrame]
  · rw [← he (Pi.single (some j) 1)]
    congr 1
    funext i
    simp [embedFrame,Pi.single_apply,ite_mul]

end

section

open OMA.S_molecular_graph_global_rigidity_conjecture
open OMA.R_molecular_graph_global_rigidity_conjecture_R1
open scoped Matrix
variable {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)}

def cols (p : Fin n → EuclideanSpace ℝ (Fin 3)) : Columns n := fun j i => p i j

lemma generic_frame (hn : 5 ≤ n) (hp : IsGeneric p) : Nonempty (Frame (cols p)) := by
  let a : Fin n := ⟨0,by omega⟩
  let b (i : Fin 3) : Fin n := ⟨i.val+1,by omega⟩
  have hb : Function.Injective b := by
    intro i j eq
    have h := congrArg Fin.val eq
    exact Fin.ext (Nat.add_right_cancel h)
  have ha : ∀ i, b i ≠ a := fun i e => Nat.succ_ne_zero _ (congrArg Fin.val e)
  have hg := (frame_gram p p hp a b hb ha (fun _ => rfl) (fun _ _ => rfl)).1
  apply make_frame
  rw [LinearMap.ker_eq_bot']
  intro c hc
  have h (i) : c none + ∑ k, c (some k) * p i k = 0 := congrFun hc i
  have hz : c ∘ some = 0 := by
    apply hg
    rw [Matrix.mulVec_zero]
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    change (∑ j, (p (b i) j - p a j) * c (some j)) = 0
    simp only [mul_comm _ (c (some _)),mul_sub,Finset.sum_sub_distrib]
    linarith [h (b i),h a]
  have h' (k) : c (some k) = 0 := congrFun hz k
  funext o
  cases o
  · simpa [h'] using h a
  exact h' _

lemma columns_derivation (hp : IsGeneric p) (u : Columns n) :
    ∃ d : Derivation ℚ ℝ ℝ, ∀ j, d ∘ cols p j = u j := by
  obtain ⟨d,hd⟩ := prescribe_derivation (x := fun c : Fin n × Fin 3 => p c.1 c.2)
    hp (fun c => u c.2 c.1)
  exact ⟨d,fun j => funext fun i => hd (i,j)⟩

end

section

variable {n : ℕ} {P : Columns n} (C : Frame P)

open Module
variable (K : Submodule ℝ (V n))

def pinned (j : Fin 3) (x : V n) : Prop :=
  x ∈ K ∧ orig C x = 0 ∧ ∀ i, i < j → row C i x = 0

/-- Directions left in the j-th column after also fixing the pivot. -/
def freeCol (j : Fin 3) : Submodule ℝ (V n) where
  carrier := {x | pinned C K j x ∧ row C j x = 0}
  zero_mem' := ⟨⟨K.zero_mem,map_zero _,fun _ _ => map_zero _⟩,map_zero _⟩
  add_mem' := by
    rintro a b ⟨⟨ha,oa,ra⟩,da⟩ ⟨⟨hb,ob,rb⟩,db⟩
    exact ⟨⟨K.add_mem ha hb,by simp [oa,ob],fun i hi => by simp [ra i hi,rb i hi]⟩,
      by simp [da,db]⟩
  smul_mem' := by
    rintro r a ⟨⟨ha,oa,ra⟩,da⟩
    exact ⟨⟨K.smul_mem r ha,by simp [oa],fun i hi => by simp [ra i hi]⟩,by simp [da]⟩

lemma free_mem (j : Fin 3) (x : freeCol C K j) :
    pinned C K j x ∧ row C j x = 0 := x.property

lemma free_pos (h : 5 ≤ finrank ℝ K) (j : Fin 3) : 0 < finrank ℝ (freeCol C K j) := by
  let f := C.project.comp K.subtype
  have hn : ¬ Function.Injective f := by
    intro he
    have h' := LinearMap.finrank_le_finrank_of_injective he
    simp at h'
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  have e : C.project (x : V n) = 0 := hx
  have ho : orig C x = 0 := congrFun e none
  have hr (i) : row C i x = 0 := congrFun e (some i)
  have hf : (x : V n) ∈ freeCol C K j :=
    ⟨⟨x.property,ho,fun i _ => hr i⟩,hr j⟩
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨x,hf⟩,fun he => hne (Subtype.ext (congrArg (fun y : freeCol C K j => (y : V n)) he))⟩

end

section

abbrev Axis (m : Fin 3 → ℕ) := Σ j, Option (Fin (m j))

def pivot {m : Fin 3 → ℕ} (j : Fin 3) : Axis m := ⟨j,none⟩

def seed (m : Fin 3 → ℕ) : Axis m → ℝ := fun i => if i.2 = none then 1 else 0

@[simp] lemma seed_pivot (m : Fin 3 → ℕ) (j) : seed m (pivot j) = 1 := by
  simp [seed,pivot]

variable {n : ℕ} {P : Columns n} (C : Frame P)
variable (K : Submodule ℝ (V n))
open Module

def size (j : Fin 3) := finrank ℝ (freeCol C K j)

def place (j : Fin 3) : (Fin (size C K j) → ℝ) ≃ₗ[ℝ] freeCol C K j :=
  (Module.finBasis ℝ (freeCol C K j)).equivFun.symm

def tailCol {m : Fin 3 → ℕ} (x : Axis m → ℝ) (j : Fin 3) :=
  fun k : Fin (m j) => x ⟨j,some k⟩

def chart : (Axis (size C K) → ℝ) →ₗ[ℝ] Columns n where
  toFun x j := x (pivot j) • P j + (place C K j (tailCol x j) : V n)
  map_add' x y := by
    funext j
    have h : tailCol (x+y) j = tailCol x j + tailCol y j := rfl
    rw [Pi.add_apply,Pi.add_apply,add_smul,h,map_add,Submodule.coe_add]
    abel
  map_smul' r x := by
    funext j
    have h : tailCol (r • x) j = r • tailCol x j := rfl
    rw [RingHom.id_apply,Pi.smul_apply,Pi.smul_apply,h,map_smul,Submodule.coe_smul,
      smul_add,smul_smul,smul_eq_mul]

lemma chart_apply (x) (j) : chart C K x j =
    x (pivot j) • P j + (place C K j (tailCol x j) : V n) := rfl

lemma chart_seed : chart C K (seed (size C K)) = P := by
  funext j
  have h : tailCol (seed (size C K)) j = 0 := by
    funext k
    simp [tailCol,seed]
  simp [chart_apply,h]

lemma chart_pivot (x) (j) : row C j (chart C K x j) = x (pivot j) := by
  rw [chart_apply,map_add,(free_mem C K j _).2]
  simp

lemma chart_pinned (hk : ∀ j, P j ∈ K) (x) (j) : pinned C K j (chart C K x j) := by
  rw [chart_apply]
  have h := (free_mem C K j (place C K j (tailCol x j))).1
  refine ⟨K.add_mem (K.smul_mem _ (hk j)) h.1,by simp [h.2.1],?_⟩
  exact fun i hij => by simp [h.2.2 i hij,ne_of_lt hij]

lemma chart_injective : Function.Injective (chart C K) := by
  intro x y he
  have hp (j) : x (pivot j) = y (pivot j) := by rw [← chart_pivot C K x j,he,chart_pivot]
  funext i
  rcases i with ⟨j,_ | k⟩
  · exact hp j
  have h := congrFun he j
  rw [chart_apply,chart_apply,hp] at h
  have ht : tailCol x j = tailCol y j :=
    (place C K j).injective (Subtype.ext (add_left_cancel h))
  exact congrFun ht k

end

/-! ## Removing motions and pairing coordinate faces -/

section

variable {n : ℕ} {P : Columns n} (C : Frame P)
variable (K : Submodule ℝ (V n))
open Module

variable {E : Type} (s t : E → Fin n)

def motion (u : Columns n) (R : Fin 3 → Fin 3 → ℝ) : Columns n :=
  fun j => orig C (u j) • (1 : V n) + ∑ k, R j k • P k

lemma motion_gap (u : Columns n) (R : Fin 3 → Fin 3 → ℝ) (j) (e : E) :
    gap s t (motion C u R j) e = ∑ k, R j k * gap s t (P k) e := by
  simp [motion,gap,Finset.sum_apply,mul_sub,Finset.sum_sub_distrib]

lemma motion_tangent (u : Columns n) (R : Fin 3 → Fin 3 → ℝ)
    (hr : ∀ j k, R j k = -R k j) :
    tangent s t P (motion C u R) = 0 := by
  funext e
  let f (j k : Fin 3) := gap s t (P j) e * (R j k * gap s t (P k) e)
  have h : ∑ j, ∑ k, f j k = - ∑ j, ∑ k, f j k := by
    conv => lhs; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold f
    rw [hr k j]
    ring
  change 2 * ∑ j, gap s t (P j) e * gap s t (motion C u R j) e = 0
  simp only [motion_gap, Finset.mul_sum]
  change (∑ j, ∑ k, 2 * f j k) = 0
  simp only [← Finset.mul_sum]
  linarith

lemma remove_motion (hk : ∀ j, P j ∈ K) (ho : (1 : V n) ∈ K)
    (u : Columns n) (hu : ∀ j, u j ∈ K) :
    ∃ v, (∀ j, pinned C K j (v j)) ∧ tangent s t P v = tangent s t P u := by
  let R := fun j k : Fin 3 =>
    if k < j then row C k (u j) else if j < k then -row C j (u k) else 0
  have hr : ∀ j k, R j k = -R k j := by
    intro j k
    rcases lt_trichotomy j k with h|h|h
    · simp [R,h,not_lt_of_ge h.le]
    · subst k
      simp [R]
    · simp [R,h,not_lt_of_ge h.le]
  refine ⟨u-motion C u R,fun j => ?_,by rw [map_sub,motion_tangent C s t u R hr,sub_zero]⟩
  rw [Pi.sub_apply]
  refine ⟨K.sub_mem (hu j) (K.add_mem (K.smul_mem _ ho)
    (K.sum_mem fun k _ => K.smul_mem _ (hk k))),?_,?_⟩
  · simp [motion]
  intro i hij
  simp [motion,mul_ite]
  simp [R,hij]

end

section

variable {n : ℕ} {P : Columns n} (C : Frame P)
variable (K : Submodule ℝ (V n))
open Module

lemma chart_covers (hk : ∀ j, P j ∈ K)
    (u : Columns n) (hu : ∀ j, pinned C K j (u j)) :
    u ∈ LinearMap.range (chart C K) := by
  let r j := row C j (u j)
  have hf (j : Fin 3) : u j - r j • P j ∈ freeCol C K j := by
    obtain ⟨h,o,w⟩ := hu j
    refine ⟨⟨K.sub_mem h (K.smul_mem _ (hk j)),by simp [o],?_⟩,by simp [r]⟩
    exact fun i hij => by simp [w i hij,ne_of_lt hij]
  let z (j) : freeCol C K j := ⟨_,hf j⟩
  let x (i : Axis (size C K)) := i.2.elim (r i.1) ((place C K i.1).symm (z i.1))
  refine ⟨x,?_⟩
  funext j
  have hp : x (pivot j) = r j := rfl
  have ht : tailCol x j = (place C K j).symm (z j) := rfl
  rw [chart_apply,hp,ht,LinearEquiv.apply_symm_apply]
  exact add_sub_cancel _ _

end

section

variable {m : Fin 3 → ℕ}

def toggle (j : Fin 3) (i : Axis m) := decide (i.1 = j)

def fill (x : Axis m → ℝ) (i : Axis m) :=
  x i * x (pivot i.1) - seed m i * (x (pivot i.1))^2 / 2

lemma fill_cont : Continuous (fill (m := m)) := by
  unfold fill
  fun_prop

lemma fill_hom (r : ℝ) (x : Axis m → ℝ) : fill (r • x) = r^2 • fill x := by
  funext i
  simp only [fill,Pi.smul_apply,smul_eq_mul]
  ring

lemma fill_at (x : Axis m → ℝ) : fill (seed m + x) = fill (seed m) + x + fill x := by
  funext i
  simp only [Pi.add_apply,fill,seed_pivot]
  ring

lemma fill_flip (j) (z : Axis m → ℝ) : fill (reflectAxes (toggle j) z) = fill z := by
  funext i
  by_cases h : i.1 = j <;> simp [fill,reflectAxes,toggle,pivot,h]

lemma other_axis (hm : ∀ j, 0 < m j) (j) :
    ∃ i : Axis m, i ≠ pivot j ∧ toggle j i = true := by
  exact ⟨⟨j,some ⟨0,hm j⟩⟩, by simp [pivot], by simp [toggle]⟩

variable {n : ℕ} {P : Columns n} (C : Frame P)
variable (K : Submodule ℝ (V n))
open Module

lemma chart_flip (j : Fin 3) (z : Axis (size C K) → ℝ) (k) :
    chart C K (reflectAxes (toggle j) z) k =
    if k = j then -chart C K z k else chart C K z k := by
  by_cases h : k = j
  · have ht : tailCol (reflectAxes (toggle j) z) k = -tailCol z k := by
      funext i
      simp [reflectAxes,toggle,h,tailCol]
    rw [if_pos h,chart_apply,chart_apply,ht,map_neg,Submodule.coe_neg]
    have hp : reflectAxes (toggle j) z (pivot k) = -z (pivot k) := by
      simp [reflectAxes,toggle,pivot,h]
    rw [hp,neg_smul,neg_add]
  have ht : tailCol (reflectAxes (toggle j) z) k = tailCol z k := by
    funext i
    simp [reflectAxes,toggle,h,tailCol]
  rw [if_neg h,chart_apply,chart_apply,ht]
  have hp : reflectAxes (toggle j) z (pivot k) = z (pivot k) := by
    simp [reflectAxes,toggle,pivot,h]
  rw [hp]

lemma lengths_flip {E : Type} (s t : E → Fin n) (j) (z : Axis (size C K) → ℝ) :
    lengths s t (chart C K (reflectAxes (toggle j) z)) = lengths s t (chart C K z) := by
  funext e
  unfold lengths
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chart_flip]
  split
  · simp only [gap,Pi.neg_apply]
    ring
  rfl

end

/-! ## Recovery from the distance table -/

section

variable {n : ℕ}

def pairSq (Y : Columns n) (i k : Fin n) := ∑ j, (Y j i - Y j k)^2

lemma gram_eval (Z : Columns n) (a b : V n →ₗ[ℝ] ℝ) (ha : a 1 = 0) (hb : b 1 = 0) :
    a (fun i => b (pairSq Z i)) = -2 * ∑ j, a (Z j) * b (Z j) := by
  have eq (i) : pairSq Z i = ∑ j,
      ((Z j i)^2 • (1 : V n) + (Z j)^2 - (2 * Z j i) • Z j) := by
    funext k
    simp only [pairSq,Finset.sum_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      Pi.one_apply,Pi.pow_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ev : (fun i => b (pairSq Z i)) = ∑ j,
      (b ((Z j)^2) • (1 : V n) - (2 * b (Z j)) • Z j) := by
    funext i
    simp only [eq,map_sum,map_sub,map_add,map_smul,hb,Finset.sum_apply,Pi.sub_apply,
      Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [ev,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_sub,map_smul,map_smul,ha,smul_eq_mul,smul_eq_mul]
    ring

def congruent (P Z : Columns n) := pairSq Z = pairSq P

lemma gram {P Z : Columns n} (h : congruent P Z) (a b : V n →ₗ[ℝ] ℝ)
    (ha : a 1 = 0) (hb : b 1 = 0) :
    ∑ j, a (Z j) * b (Z j) = ∑ j, a (P j) * b (P j) := by
  apply mul_left_cancel₀ (show (-2:ℝ) ≠ 0 by norm_num)
  rw [← gram_eval Z a b ha hb,← gram_eval P a b ha hb,h]

end

section

variable {n : ℕ} {P : Columns n} (C : Frame P)
variable (K : Submodule ℝ (V n))
open Module

/-- A lower triangular system with nonnegative pivots fixes the
orthogonal freedom. Work modulo translations until the last step. -/
lemma congruent_rows {Z : Columns n} (hZ : ∀ j, pinned C K j (Z j))
    (hd : ∀ j, 0 ≤ row C j (Z j)) (h : congruent P Z) (i : Fin 3) :
    ∀ a : V n →ₗ[ℝ] ℝ, a 1 = 0 → a (Z i) = a (P i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have defl (j) (hne : j ≠ i) : row C i (Z j) = 0 := by
      rcases lt_or_gt_of_ne hne with he|he
      · rw [ih j he _ (row_one C i),row_col,if_neg hne.symm]
      exact (hZ j).2.2 i he
    have key (a : V n →ₗ[ℝ] ℝ) (ha : a 1 = 0) :
        row C i (Z i) * a (Z i) = a (P i) := by
      have e := gram h (row C i) a (row_one C i) ha
      rw [Finset.sum_eq_single i] at e
      · simpa [ite_mul] using e
      · exact fun j _ hne => by rw [defl j hne,zero_mul]
      · simp
    have hh := key _ (row_one C i)
    simp only [row_col,if_true] at hh
    have hi : row C i (Z i) = 1 := by nlinarith [hd i]
    intro a ha
    simpa only [hi,one_mul] using key a ha

lemma congruent_unique {Z : Columns n} (hZ : ∀ j, pinned C K j (Z j))
    (hd : ∀ j, 0 ≤ row C j (Z j)) (h : congruent P Z) : Z = P := by
  funext j i
  have e := congruent_rows C K hZ hd h j (LinearMap.proj i - orig C)
    (by simp)
  simpa [LinearMap.sub_apply,(hZ j).2.1] using e

end

section

variable {n : ℕ} {E : Type} (s t : E → Fin n) {P : Columns n}

def determined (P : Columns n) : Prop := ∀ Z, lengths s t Z = lengths s t P → congruent P Z

lemma congruent_add_sub {Z : Columns n} (h : congruent P (P+Z))
    (k : congruent P (P-Z)) (a : V n →ₗ[ℝ] ℝ) (ha : a 1 = 0) (j) : a (Z j) = 0 := by
  have e : (∑ i, a ((P+Z) i) * a ((P+Z) i)) +
      (∑ i, a ((P-Z) i) * a ((P-Z) i)) =
      2 * (∑ i, a (P i) * a (P i)) + 2 * ∑ i, a (Z i) ^ 2 := by
    simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [gram h a a ha ha,gram k a a ha ha] at e
  have hn : a (Z j)^2 ≤ ∑ i, a (Z i)^2 :=
    Finset.single_le_sum (f := fun i => a (Z i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith

lemma positive_measurements [Fintype E] (C : Frame P) (h : determined s t P)
    (Z : Columns n) (ho : ∀ j, orig C (Z j) = 0) (hne : Z ≠ 0) :
    0 < ∑ e, lengths s t Z e := by
  by_contra! he
  have hs (e : E) (j : Fin 3) : gap s t (Z j) e = 0 := by
    have h1 : gap s t (Z j) e ^ 2 ≤ lengths s t Z e :=
      Finset.single_le_sum (f := fun k => gap s t (Z k) e ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h2 : lengths s t Z e ≤ ∑ f, lengths s t Z f :=
      Finset.single_le_sum (f := lengths s t Z)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ e)
    nlinarith
  have hp : congruent P (P+Z) := by
    apply h
    funext e
    unfold lengths
    refine Finset.sum_congr rfl fun j _ => ?_
    have ez := sub_eq_zero.mp (hs e j)
    simp [gap,ez]
  have hm : congruent P (P-Z) := by
    apply h
    funext e
    unfold lengths
    refine Finset.sum_congr rfl fun j _ => ?_
    have ez := sub_eq_zero.mp (hs e j)
    simp [gap,ez]
  apply hne
  funext j i
  have e := congruent_add_sub hp hm (LinearMap.proj i - orig C) (by simp) j
  simpa [ho] using e

end

/-! ## The nullity bound and the graph statement -/

section

open scoped Matrix
open Module
variable {n : ℕ} {E : Type} (s t : E → Fin n)
variable [Fintype E] [DecidableEq E]

lemma kernel_bound {P : Columns n} {w : E → ℝ}
    (hm : maximal s t P w) (C : Frame P)
    (hd : ∀ u : Columns n, ∃ d : Derivation ℚ ℝ ℝ, ∀ j, d ∘ P j = u j)
    (hg : determined s t P) :
    finrank ℝ (LinearMap.ker (lap s t w)) ≤ 4 := by
  let K := LinearMap.ker (lap s t w)
  have hk : ∀ j, P j ∈ K := hm.1
  have ho : (1 : V n) ∈ K := lap_const s t w
  by_contra! he
  let m := size C K
  have mpos : ∀ j, 0 < m j := free_pos C K he
  let p := seed m
  let Z := chart C K
  let L := lengths s t ∘ Z
  let D := (tangent s t P).comp Z
  have hu (u : Columns n) (h : ∀ j, u j ∈ K) :
      tangent s t P u ∈ LinearMap.range D := by
    obtain ⟨v,hv,hv'⟩ := remove_motion C K s t hk ho u h
    obtain ⟨x,hx⟩ := chart_covers C K hk v hv
    exact ⟨x,show tangent s t P (chart C K x) = _ by rw [hx,hv']⟩
  have hZ (x j) : pinned C K j (Z x j) := chart_pinned C K hk x j
  have hr (x) : L x ∈ LinearMap.range D :=
    lengths_mem s t hm hd _ hu (Z x) (fun j => (hZ x j).1)
  have hp : Z p = P := chart_seed C K
  have hl (x) : L (p+x) = L p + D x + L x := by
    simp only [L,D,Function.comp_apply,map_add,hp,LinearMap.comp_apply,lengths_expansion]
  have hz (x) (hx : x ≠ 0) : 0 < ∑ e, L x e := by
    apply positive_measurements s t C hg (Z x) (fun j => (hZ x j).2.1)
    exact fun h => hx (chart_injective C K (h.trans (map_zero Z).symm))
  have hn : p ≠ 0 := by
    intro h
    have hh : p (pivot 0) = 0 := congrFun h (pivot 0)
    exact one_ne_zero ((seed_pivot m 0).symm.trans hh)
  have hc : Continuous L := (lengths_cont s t).comp Z.continuous_of_finiteDimensional
  have hh (r : ℝ) (x) : L (r • x) = r^2 • L x := by
    simp only [L,Function.comp_apply,map_smul,lengths_hom]
  let A (i : Axis m) := i.2 = none
  have ha (i) (hi : A i) : 0 < p i := by
    unfold A at hi
    simp [p,seed,hi]
  obtain ⟨x,hx,heq,hne⟩ := measurement_twin L D p hn hc hh hl hr hz
    fill fill_cont fill_hom fill_at A ha (by
      rintro ⟨j,_ | k⟩ hi
      · refine ⟨toggle j,?_,other_axis mpos j,lengths_flip C K s t j,fill_flip j⟩
        rintro ⟨l,_ | k⟩ h1 h2
        · simp [toggle] at h2
          subst l
          rfl
        simp [A] at h1
      simp [A] at hi)
  have eq : congruent P (Z x) := by
    apply hg
    change lengths s t (Z x) = lengths s t (Z p) at heq
    rwa [hp] at heq
  have pos (j) : 0 ≤ row C j (Z x j) := by
    rw [show row C j (Z x j) = x (pivot j) from chart_pivot C K x j]
    exact hx (pivot j) rfl
  exact hne (chart_injective C K ((congruent_unique C K (hZ x) pos eq).trans hp.symm))

lemma rank_bound {P : Columns n} {w : E → ℝ}
    (hm : maximal s t P w) (C : Frame P)
    (hd : ∀ u : Columns n, ∃ d : Derivation ℚ ℝ ℝ, ∀ j, d ∘ P j = u j)
    (hg : determined s t P) :
    n - 4 ≤ finrank ℝ (LinearMap.range (lap s t w)) := by
  have h := kernel_bound s t hm C hd hg
  have e := (lap s t w).finrank_range_add_finrank_ker
  rw [show finrank ℝ (V n) = n by simp [V]] at e
  omega

end

section

open OMA.S_molecular_graph_global_rigidity_conjecture
open OMA.R_molecular_graph_global_rigidity_conjecture_R1
open scoped Matrix
variable {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)}

def realization (Z : Columns n) (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => Z j i

lemma dist_to_pair (q : Fin n → EuclideanSpace ℝ (Fin 3)) (i k) :
    dist (q i) (q k)^2 = pairSq (cols q) i k := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  rfl

lemma graph_determines {F : SimpleGraph (Fin n)} (hp : IsGeneric p)
    (hg : IsGloballyRigid F) :
    determined (fun e : {e : Fin n × Fin n // F.Adj e.1 e.2} => e.val.1)
      (fun e => e.val.2) (cols p) := by
  intro Z h
  have hc : ∀ i k, dist (realization Z i) (realization Z k) = dist (p i) (p k) := by
    apply hg p (realization Z) hp
    intro i k hik
    have e : dist (realization Z i) (realization Z k) ^ 2 = dist (p i) (p k) ^ 2 := by
      rw [dist_to_pair,dist_to_pair]
      exact congrFun h ⟨(i,k),hik⟩
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e
  unfold congruent
  funext i k
  change pairSq (cols (realization Z)) i k = _
  rw [← dist_to_pair,← dist_to_pair,hc]

lemma equilibrium {E : Type} [Fintype E] [DecidableEq E] (s t : E → Fin n)
    {w : E → ℝ} (hw : balances s t (cols p) w) :
    (Matrix.of fun (e : E) (u : Fin n × Fin 3) =>
      inc s t e u.1 * (p (s e) u.2 - p (t e) u.2))ᵀ *ᵥ w = 0 := by
  funext u
  have h := congrFun (hw u.2) u.1
  rw [lap_entry] at h
  rw [Matrix.mulVec_apply_eq_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.transpose_apply,Matrix.of_apply]
  unfold gap cols
  ring

theorem necessity : OMA.R_molecular_graph_global_rigidity_conjecture_R1.H1 := by
  classical
  intro n F hn hg
  let E := {e : Fin n × Fin n // F.Adj e.1 e.2}
  let s (e : E) := e.val.1
  let t (e : E) := e.val.2
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨C⟩ := generic_frame hn hp
  obtain ⟨w,hw⟩ := choose_stress s t (cols p)
  exact ⟨p,w,hp,equilibrium s t hw.1,
    rank_bound s t hw C (columns_derivation hp) (graph_determines hp hg)⟩

end

end StressRank
end

theorem OMA.solution : OMA.R_molecular_graph_global_rigidity_conjecture_R1.H1 := by
  exact StressRank.necessity
