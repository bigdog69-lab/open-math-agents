import CapGeometry
import ContactCount

-- Credit: @bigdog69-lab
-- The integer assertion on the original, unordered variables with no cyclic
-- ordering or canonical representative assumed. The argument is extracted
-- from Counting.main and uses the same four closed case proofs.
namespace CapGeometry
open scoped RealInnerProductSpace

theorem gridExclusion (x a : Fin 11 → ℕ) (h : fits 1774 x a) :
    ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1162 ≤ x (I j) := by
  revert h
  revert a x
  let ordered {n : ℕ} (a : Fin n → ℕ) : Prop :=
    Monotone a ∧ ∀ i, a i ≤ 131072
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  have roll_injective {n : ℕ} (p : Fin n) : Function.Injective (roll p) := by
    intro i j eq
    have e := congrArg Fin.val eq
    simp only [roll] at e
    split at e <;> split at e <;> omega
  let spin {n : ℕ} (p : Fin n) (a : Fin n → ℕ) (i : Fin n) : ℕ :=
    a (roll p i) + (if p.val+i.val < n then 0 else 131072) - a p
  have spin_range {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p i : Fin n) :
      spin p a i ≤ 131072 := by
    have h := ha.2 (roll p i)
    unfold spin
    split
    · omega
    · have h0 : roll p i ≤ p := by
        show (roll p i).val ≤ p.val
        simp only [roll]
        split <;> omega
      have h1 := ha.1 h0
      omega
  have spin_ordered {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p : Fin n) :
      ordered (spin p a) := by
    refine ⟨?_,spin_range ha p⟩
    intro i j h
    have h1 := ha.2 (roll p i)
    have h2 : ∀ (_ : roll p i ≤ roll p j), a (roll p i) ≤ a (roll p j) := fun he => ha.1 he
    unfold spin
    split <;> split
    · have h' : roll p i ≤ roll p j := by
        show (roll p i).val ≤ (roll p j).val
        simp only [roll]
        split_ifs
        omega
      have := h2 h'
      omega
    · omega
    · omega
    · have h' : roll p i ≤ roll p j := by
        show (roll p i).val ≤ (roll p j).val
        simp only [roll]
        split_ifs
        omega
      have := h2 h'
      omega
  have arc_le_aux {x y : ℕ} (h : x ≤ y) :
      arc x y = min (y-x) (131072-(y-x)) := by
    unfold arc
    rw [Nat.sub_eq_zero_of_le h,Nat.add_zero]
  have arc_symm (x y : ℕ) : arc x y = arc y x := by
    unfold arc
    rw [add_comm (y-x)]
  have arc_diff {x y u v : ℕ} (h : u+y=v+x) : arc u v = arc x y := by
    unfold arc
    rw [show v-u=y-x by omega,show u-v=x-y by omega]
  have arc_cross {x y z : ℕ} (hy : y ≤ z) (hz : z ≤ x) (hx : x ≤ 131072) :
      arc (x+0-z) (y+131072-z) = arc x y := by
    rw [arc_le_aux (by omega : x+0-z ≤ y+131072-z),arc_symm x y,arc_le_aux (hy.trans hz)]
    rw [show y+131072-z-(x+0-z)=131072-(x-y) by omega, min_comm, Nat.sub_sub_self (by omega)]
  have arc_spin {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p i j : Fin n) :
      arc (spin p a i) (spin p a j) = arc (a (roll p i)) (a (roll p j)) := by
    have hi := ha.2 (roll p i)
    have hj := ha.2 (roll p j)
    have hp := ha.2 p
    have high (k : Fin n) (h : p.val + k.val < n) : a p ≤ a (roll p k) := by
      apply ha.1
      show p.val ≤ (roll p k).val
      simp only [roll,if_pos h]
      omega
    have low (k : Fin n) (h : ¬p.val + k.val < n) : a (roll p k) ≤ a p := by
      apply ha.1
      show (roll p k).val ≤ p.val
      simp only [roll,if_neg h]
      omega
    unfold spin
    split <;> split
    · have := high i (by assumption)
      have := high j (by assumption)
      apply arc_diff
      omega
    · exact arc_cross (low j (by assumption)) (high i (by assumption)) hi
    · have h := arc_cross (low i (by assumption)) (high j (by assumption)) hj
      exact ((arc_symm _ _).trans h).trans (arc_symm _ _)
    · apply arc_diff
      omega
  have reverse_ordered {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) :
      ordered (fun i : Fin n => 131072 - a i.rev) := by
    refine ⟨?_,fun _ => Nat.sub_le _ _⟩
    intro i j hij
    exact Nat.sub_le_sub_left (ha.1 (Fin.rev_le_rev.mpr hij)) _
  have arc_reverse {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (i j : Fin n) :
      arc (131072-a i.rev) (131072-a j.rev) = arc (a i.rev) (a j.rev) := by
    have := ha.2 i.rev
    have := ha.2 j.rev
    rw [arc_symm (a i.rev)]
    apply arc_diff
    omega
  have choose_order {n B : ℕ} {x a : Fin n → ℕ} (h : fits B x a)
      (score : (Fin n → ℕ) → ℕ) :
      ∃ (σ : Fin n → Fin n) (b : Fin n → ℕ), Function.Injective σ ∧ ordered b ∧
        (∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) ∧
        (∀ p : Fin n, score (x ∘ σ) ≤ score ((x ∘ σ) ∘ roll p) ∧
          score (x ∘ σ) ≤ score (fun i => (x ∘ σ) (roll p i.rev))) := by
    classical
    let P := fun v : ℕ => ∃ (σ : Fin n → Fin n) (b : Fin n → ℕ),
      Function.Injective σ ∧ ordered b ∧
      (∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) ∧ score (x ∘ σ) = v
    have init : ∃ v, P v := by
      let σ := Tuple.sort a
      exact ⟨_,σ,a ∘ σ,σ.injective,⟨Tuple.monotone_sort a,fun i => (h.1 (σ i)).2.le⟩,
        fun i j => rfl,rfl⟩
    obtain ⟨σ,b,hσ,hb,hc,hm⟩ := Nat.find_spec init
    refine ⟨σ,b,hσ,hb,hc,fun p => ?_⟩
    rw [hm]
    have hr (i j : Fin n) :
        arc (spin p b i) (spin p b j) = arc (a (σ (roll p i))) (a (σ (roll p j))) :=
      (arc_spin hb p i j).trans (hc _ _)
    constructor
    · exact Nat.find_min' init ⟨σ ∘ roll p,spin p b,hσ.comp (roll_injective p),
        spin_ordered hb p,hr,rfl⟩
    · have hrev : Function.Injective (fun i : Fin n => i.rev) := Fin.revPerm.injective
      exact Nat.find_min' init ⟨fun i => σ (roll p i.rev),fun i => 131072-spin p b i.rev,
        (hσ.comp (roll_injective p)).comp hrev,reverse_ordered (spin_ordered hb p),
        fun i j => (arc_reverse (spin_ordered hb p) i j).trans (hr _ _),rfl⟩
  have bound_decreasing : Antitone bound := by
    have hs : Monotone step := by
      intro a b h
      exact Nat.div_le_div_right (Nat.pow_le_pow_left
        (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h) _) 2)
    have h0 : Antitone start := by
      intro a b h
      apply Nat.sub_le_sub_left
      exact Nat.add_le_add_right (Nat.div_le_div_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) _
    intro a b h
    exact Nat.sub_le_sub_right ((hs.iterate 10) (h0 h)) _
  have sep_of_allowed {x y w : ℕ} (h : allowed x y w) :
      sep 1024 x y (2*(w:ℝ)/281474976710656-1) := by
    unfold allowed at h
    have hi : (281474976710656:ℝ)*(1024^4+(x:ℝ)^2*(y:ℝ)^2)+16*1024^2*x*y*w ≤
        281474976710656*(3*1024^2*((x:ℝ)^2+(y:ℝ)^2)+8*1024^2*x*y) := by
      exact_mod_cast h
    unfold sep
    linarith only [hi]
  have window {x y l r s t w v : ℕ} (h : allowed x y w)
      (hl : l ≤ x) (hr : x ≤ r) (hs : s ≤ y) (ht : y ≤ t) (hv : v ≤ w) :
      (allowed l s v ∨ allowed l t v) ∨ (allowed r s v ∨ allowed r t v) := by
    have ha : allowed x y v := by
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _).trans h
    have h1 := corners (Nat.cast_nonneg l) (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hr)
      (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) (Nat.cast_le.mpr ht) (sep_of_allowed ha)
    have h2 : 2*(v:ℝ) ≤ 281474976710656*(1+(2*(v:ℝ)/281474976710656-1)) := by
      linarith
    exact h1.imp (Or.imp (allowed_of_sep h2) (allowed_of_sep h2))
      (Or.imp (allowed_of_sep h2) (allowed_of_sep h2))
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  have certified_gap {x y a b l r s t k : ℕ} (h : boxes x y a b)
      (hl : l ≤ x) (hr : x < r) (hs : s ≤ y) (ht : y < t)
      (hc : certify l r s t k) : k ≤ arc a b := by
    by_contra! halt
    have hv := bound_decreasing (Nat.le_sub_one_of_lt halt)
    apply hc.resolve_left (by omega)
    rcases h with (h|h)|(h|h)
    · exact window h hl hr.le hs ht.le hv
    · exact window h hl hr.le (by omega) ht hv
    · exact window h (by omega) hr hs ht.le hv
    · exact window h (by omega) hr (by omega) ht hv
  let directed {n : ℕ} (x b : Fin n → ℕ) : Prop :=
    ∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
      l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
        b i + k ≤ b j + (if j < i then 131072 else 0)
  have arc_le {n : ℕ} {b : Fin n → ℕ} (hb : ordered b) (i j : Fin n) :
      b i + arc (b i) (b j) ≤ b j + (if j < i then 131072 else 0) := by
    unfold arc
    split
    · rename_i h
      have h1 := hb.1 h.le
      have h2 := hb.2 i
      have h3 := min_le_right ((b j - b i) + (b i - b j))
        (131072-((b j - b i) + (b i - b j)))
      omega
    · rename_i h
      have h1 := hb.1 (le_of_not_gt h)
      have h2 := min_le_left ((b j-b i)+(b i-b j)) (131072-((b j-b i)+(b i-b j)))
      omega
  have get_directed {n B : ℕ} {x a : Fin n → ℕ} (h : fits B x a)
      {σ : Fin n → Fin n} {b : Fin n → ℕ} (hσ : Function.Injective σ) (hb : ordered b)
      (hc : ∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) :
      directed (x ∘ σ) b := by
    intro i j hij l r s t k _ _ _ hl hr hs ht hv
    have h1 := certified_gap (h.2 (σ i) (σ j) (hσ.ne hij)) hl hr hs ht hv
    rw [← hc] at h1
    exact (Nat.add_le_add_left h1 _).trans (arc_le hb i j)
  let root {n : ℕ} (cap quota : ℕ) (score : (Fin n → ℕ) → ℕ) (x b : Fin n → ℕ) : Prop :=
    (∀ i, x i < cap) ∧ (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ quota ∧
    (∀ p : Fin n, score x ≤ score (x ∘ roll p) ∧
      score x ≤ score (fun i => x (roll p i.rev))) ∧
    ordered b ∧ directed x b
  have count_root (score : (Fin 11 → ℕ) → ℕ)
      (h0 : ∀ x b, root 1774 3 score x b → False) :
      ∀ x a : Fin 11 → ℕ, fits 1774 x a →
         ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1162 ≤ x (I j) := by
    intro x a h
    obtain ⟨σ,b,hσ,hb,hc,hm⟩ := choose_order h score
    let P := fun i => 1162 ≤ (x ∘ σ) i
    have hq : 4 ≤ (Finset.univ.filter P).card := by
      by_contra! hh
      exact h0 (x ∘ σ) b ⟨fun i => (h.1 (σ i)).1,by exact Nat.le_of_lt_succ hh,hm,hb,
        get_directed h hσ hb hc⟩
    have hcard : Fintype.card (Fin 4) ≤ Fintype.card {i // P i} := by
      rw [Fintype.card_fin,Fintype.card_subtype]
      exact hq
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨fun j => σ (f j).val,hσ.comp (Subtype.val_injective.comp f.injective),fun j =>
      (f j).property⟩
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1162 then 2 else 3
  let score (x : Fin 11 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  refine count_root score ?_
  intro x b h
  obtain ⟨hx,hq,hm,hb,hd⟩ := h
  rcases lt_or_ge (score x / 4^7) 28 with h1|h1
  · exact PairCertificate.atomA1 x b hx hq hm hb hd h1
  rcases lt_or_ge (score x / 4^7) 39 with h2|h2
  · exact PairCertificate.atomA2 x b hx hq hm hb hd h1 h2
  rcases lt_or_ge (score x / 4^7) 46 with h3|h3
  · exact PairCertificate.atomA3 x b hx hq hm hb hd h2 h3
  exact PairCertificate.atomA4 x b hx hq hm hb hd h3

#print axioms gridExclusion

end CapGeometry
