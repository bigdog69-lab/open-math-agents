import Targets

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section BasePart

namespace FCC

abbrev Site := Fin 4 → ℤ

def level (x : Site) : ℤ := x 0 + x 1 + x 2 + x 3

end FCC

end BasePart


section GeometryPart

/-!
Geometric realization of the sum-level lattice and its reflected half.
All squared distances use the coordinates and scaling from the problem.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC

def normSq (x y : Site) : ℤ :=
  (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2 + (x 3 - y 3)^2

private noncomputable def xyz (a b c : ℝ) : Fin 3 → ℝ :=
  ![a / Real.sqrt 2, b / Real.sqrt 2, c / Real.sqrt 2]

private theorem sqDist_xyz (a b c d e f : ℝ) :
    sqDist (xyz a b c) (xyz d e f) = ((a - d)^2 + (b - e)^2 + (c - f)^2) / 2 := by
  simp only [sqDist, Fin.sum_univ_succ]
  change (a / Real.sqrt 2 - d / Real.sqrt 2)^2 +
      ((b / Real.sqrt 2 - e / Real.sqrt 2)^2 +
      ((c / Real.sqrt 2 - f / Real.sqrt 2)^2 + 0)) = _
  simp only [← sub_div, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

/-- Pair sums give the physical coordinates. The fourth coordinate is fixed by the level. -/
noncomputable def embed (x : Site) : Fin 3 → ℝ :=
  xyz (x 0 + (x 1 : ℝ)) (x 0 + (x 2 : ℝ)) (x 1 + (x 2 : ℝ))

theorem embed_mem (x : Site) : embed x ∈ A := by
  refine ⟨![x 0 + x 1, x 0 + x 2, x 1 + x 2], ?_, ?_⟩
  · refine ⟨x 0 + x 1 + x 2, ?_⟩
    change (x 0 + x 1) + (x 0 + x 2) + (x 1 + x 2) = _
    ring
  · intro i
    fin_cases i <;> simp [embed, xyz]

theorem embed_surj (r : ℤ) {z : Fin 3 → ℝ} (hz : z ∈ A) :
    ∃ x : Site, level x = r ∧ embed x = z := by
  obtain ⟨v, ⟨k, hk⟩, hv⟩ := hz
  refine ⟨![k - v 2, k - v 1, k - v 0, r - k], ?_, ?_⟩
  · change (k - v 2) + (k - v 1) + (k - v 0) + (r - k) = r
    omega
  · have hk' : (v 0 : ℝ) + v 1 + v 2 = k + (k : ℝ) := by exact_mod_cast hk
    funext i
    rw [hv i]
    fin_cases i <;> simp [embed, xyz] <;> linarith

theorem sqDist_embed {x y : Site} (h : level x = level y) :
    sqDist (embed x) (embed y) = (normSq x y : ℝ) / 2 := by
  unfold level at h
  have h' : (x 0 : ℝ) + x 1 + x 2 + x 3 = (y 0 : ℝ) + y 1 + y 2 + y 3 := by
    exact_mod_cast h
  have h3 : (x 3 : ℝ) = (y 0 : ℝ) + y 1 + y 2 + y 3 - x 0 - x 1 - x 2 := by
    linarith
  simp only [embed, sqDist_xyz, normSq]
  push_cast
  rw [h3]
  ring

private theorem int_sq_bounds (d : ℤ) : d ≤ d^2 ∧ -d ≤ d^2 := by
  rcases lt_trichotomy d 0 with h | h | h
  · have h' : d ≤ -1 := by omega
    constructor <;> nlinarith
  · subst d
    norm_num
  · have h' : 1 ≤ d := by omega
    constructor <;> nlinarith

/-- If an integral vector sums to zero, a nonzero component requires an
opposite contribution elsewhere. Together they cost at least two squared units. -/
theorem normSq_ge_two {x y : Site} (h : level x = level y) (hne : x ≠ y) :
    2 ≤ normSq x y := by
  by_contra hlt
  unfold level at h
  unfold normSq at hlt
  have h0 := int_sq_bounds (x 0 - y 0)
  have h1 := int_sq_bounds (x 1 - y 1)
  have h2 := int_sq_bounds (x 2 - y 2)
  have h3 := int_sq_bounds (x 3 - y 3)
  apply hne
  funext i
  fin_cases i <;> simp <;> omega

theorem embed_sep {x y : Site} (h : level x = level y) (hne : x ≠ y) :
    1 ≤ sqDist (embed x) (embed y) := by
  rw [sqDist_embed h]
  have h' : (2 : ℝ) ≤ normSq x y := by exact_mod_cast normSq_ge_two h hne
  linarith

theorem embed_contact {x y : Site} (h : level x = level y) :
    sqDist (embed x) (embed y) = 1 ↔ normSq x y = 2 := by
  rw [sqDist_embed h]
  constructor
  · intro he
    have he' : (normSq x y : ℝ) = 2 := by linarith
    exact_mod_cast he'
  · intro he
    rw [he]
    norm_num

/-- The normal to the layer is (1,1,-1) in physical coordinates.
Before division by √2 the layer has equation X + Y - Z = 2t. -/
private noncomputable def mirror (t : ℤ) (x : Site) : Fin 3 → ℝ :=
  let d := 4 * ((t : ℝ) - x 0) / 3
  xyz (x 0 + (x 1 : ℝ) + d) (x 0 + (x 2 : ℝ) + d) (x 1 + (x 2 : ℝ) - d)

/-- Original points have tag false. Only the strict half has a second copy. -/
def Valid (t : ℤ) (p : Site × Bool) : Prop :=
  p.1 0 ≤ t ∧ (p.2 = true → p.1 0 < t)

noncomputable def realize (t : ℤ) (p : Site × Bool) : Fin 3 → ℝ :=
  if p.2 = true then mirror t p.1 else embed p.1

theorem sqDist_realize (t : ℤ) (p q : Site × Bool) :
    sqDist (realize t p) (realize t q) = sqDist (embed p.1) (embed q.1) +
      (if p.2 = q.2 then 0 else
        8 / 3 * ((t : ℝ) - p.1 0) * ((t : ℝ) - q.1 0)) := by
  rcases p with ⟨x, _ | _⟩ <;> rcases q with ⟨y, _ | _⟩ <;>
    simp [realize, mirror, embed, sqDist_xyz] <;> ring

theorem realize_same {t : ℤ} {p q : Site × Bool}
    (hs : p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t) :
    sqDist (realize t p) (realize t q) = sqDist (embed p.1) (embed q.1) := by
  rw [sqDist_realize]
  rcases hs with he | he | he <;> simp [he]

theorem realize_across {t : ℤ} {p q : Site × Bool}
    (hs : p.2 ≠ q.2) (hp : p.1 0 < t) (hq : q.1 0 < t) :
    8 / 3 ≤ sqDist (realize t p) (realize t q) := by
  have hp' : 1 ≤ (t : ℝ) - p.1 0 := by
    exact_mod_cast (show 1 ≤ t - p.1 0 by omega)
  have hq' : 1 ≤ (t : ℝ) - q.1 0 := by
    exact_mod_cast (show 1 ≤ t - q.1 0 by omega)
  have hm := one_le_mul_of_one_le_of_one_le hp' hq'
  have hd : 0 ≤ sqDist (embed p.1) (embed q.1) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [sqDist_realize, if_neg hs]
  linarith

private theorem plane_false {t : ℤ} {p : Site × Bool}
    (hp : Valid t p) (he : p.1 0 = t) : p.2 = false := by
  cases h : p.2 with
  | false => rfl
  | true => exact False.elim ((hp.2 h).ne he)

theorem realize_sep {t : ℤ} {p q : Site × Bool} (hp : Valid t p) (hq : Valid t q)
    (h : level p.1 = level q.1) (hne : p ≠ q) :
    1 ≤ sqDist (realize t p) (realize t q) := by
  by_cases hs : p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t
  · rw [realize_same hs]
    apply embed_sep h
    intro he
    apply hne
    refine Prod.ext he ?_
    rcases hs with hs | hs | hs
    · exact hs
    · rw [plane_false hp hs, plane_false hq (he ▸ hs)]
    · rw [plane_false hq hs, plane_false hp (he.symm ▸ hs)]
  · push Not at hs
    have hb := realize_across hs.1 (lt_of_le_of_ne hp.1 hs.2.1) (lt_of_le_of_ne hq.1 hs.2.2)
    linarith

theorem realize_contact {t : ℤ} {p q : Site × Bool} (hp : Valid t p) (hq : Valid t q)
    (h : level p.1 = level q.1) :
    sqDist (realize t p) (realize t q) = 1 ↔
      normSq p.1 q.1 = 2 ∧ (p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t) := by
  by_cases hs : p.2 = q.2 ∨ p.1 0 = t ∨ q.1 0 = t
  · rw [realize_same hs, embed_contact h, and_iff_left hs]
  · rw [iff_false_intro hs, and_false, iff_false]
    push Not at hs
    have hb := realize_across hs.1 (lt_of_le_of_ne hp.1 hs.2.1) (lt_of_le_of_ne hq.1 hs.2.2)
    linarith

theorem realize_packing {n : ℕ} {r t : ℤ} {f : Fin n → Site × Bool}
    (hf : Function.Injective f) (hv : ∀ i, Valid t (f i))
    (hr : ∀ i, level (f i).1 = r) : Packing (fun i => realize t (f i)) := by
  intro i j hij
  exact realize_sep (hv i) (hv j) ((hr i).trans (hr j).symm) (hf.ne hij)

end FCC

end GeometryPart


section CountPart

/-!
# Counting contacts before and after reflection

The problem counts contacts in increasing index order. Counting both orientations
makes the choice of indexing irrelevant. Reflection preserves contacts within
each copy and the inclusion-exclusion identity counts the common plane once.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n

namespace FCC

variable {α β : Type*}

theorem dist_comm_sq (x y : Fin 3 → ℝ) : sqDist x y = sqDist y x := by
  unfold sqDist
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dist_self_sq (x : Fin 3 → ℝ) : sqDist x x = 0 := by
  simp [sqDist]

noncomputable def arrows (s : Finset α) (f : α → Fin 3 → ℝ) : Finset (α × α) :=
  (s ×ˢ s).filter fun p => sqDist (f p.1) (f p.2) = 1

@[simp] theorem mem_arrows {s : Finset α} {f : α → Fin 3 → ℝ} {a b : α} :
    (a,b) ∈ arrows s f ↔ a ∈ s ∧ b ∈ s ∧ sqDist (f a) (f b) = 1 := by
  simp [arrows, and_assoc]

noncomputable def oriented (s : Finset α) (f : α → Fin 3 → ℝ) : ℕ :=
  (arrows s f).card

/-- Transport the oriented count through a contact-preserving bijection. -/
theorem oriented_congr (s : Finset α) (t : Finset β)
    (f : α → Fin 3 → ℝ) (g : β → Fin 3 → ℝ) (φ : α → β)
    (hmap : ∀ i ∈ s, φ i ∈ t)
    (hinj : Function.Injective φ)
    (hsur : ∀ j ∈ t, ∃ i ∈ s, φ i = j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (φ i)) (g (φ j)) = 1 ↔ sqDist (f i) (f j) = 1) :
    oriented s f = oriented t g := by
  unfold oriented
  apply Finset.card_bij (fun z _ => (φ z.1, φ z.2))
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,h⟩ := mem_arrows.mp hij
    exact mem_arrows.mpr ⟨hmap i hi, hmap j hj, (hd i hi j hj).mpr h⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,h⟩ := mem_arrows.mp hij
    obtain ⟨a,ha,rfl⟩ := hsur i hi
    obtain ⟨b,hb,rfl⟩ := hsur j hj
    exact ⟨(a,b), mem_arrows.mpr ⟨ha, hb, (hd a ha b hb).mp h⟩, rfl⟩

/-- A contact gives exactly two oriented contacts, even for the empty packing. -/
theorem oriented_univ {n : ℕ} (x : Fin n → Fin 3 → ℝ) :
    oriented Finset.univ x = 2 * contacts x := by
  let u := (arrows Finset.univ x).filter (fun p => p.1 < p.2)
  let v := (arrows Finset.univ x).filter (fun p => p.2 < p.1)
  have hu : ∀ a b : Fin n, (a,b) ∈ u ↔ sqDist (x a) (x b) = 1 ∧ a < b := by
    simp [u]
  have hv : ∀ a b : Fin n, (a,b) ∈ v ↔ sqDist (x a) (x b) = 1 ∧ b < a := by
    simp [v]
  have hcnt : contacts x = u.card := by
    have hs : {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1} =
        (↑u : Set (Fin n × Fin n)) := by
      ext ⟨a,b⟩
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, hu, and_comm]
    unfold contacts
    rw [hs, Set.ncard_coe_finset]
  have hcard : u.card = v.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · rintro ⟨a,b⟩ h
      obtain ⟨hd,hab⟩ := (hu a b).mp h
      exact (hv b a).mpr ⟨(dist_comm_sq _ _).trans hd, hab⟩
    · intro a _ b _ h
      simpa using congrArg Prod.swap h
    · rintro ⟨a,b⟩ h
      obtain ⟨hd,hba⟩ := (hv a b).mp h
      exact ⟨(b,a), (hu b a).mpr ⟨(dist_comm_sq _ _).trans hd, hba⟩, rfl⟩
  have hd : Disjoint u v := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    exact lt_asymm ((hu i j).mp hi).2 ((hv i j).mp hj).2
  have he : arrows Finset.univ x = u ∪ v := by
    ext ⟨i,j⟩
    simp only [mem_arrows, Finset.mem_univ, true_and, Finset.mem_union, hu, hv]
    constructor
    · intro h
      rcases lt_trichotomy i j with hij|rfl|hji
      · exact Or.inl ⟨h, hij⟩
      · simp [dist_self_sq] at h
      · exact Or.inr ⟨h, hji⟩
    · rintro (h|h) <;> exact h.1
  unfold oriented
  rw [he, Finset.card_union_of_disjoint hd, hcnt, hcard, two_mul]

/-- Finite-set packings give lower bounds for the actual supremum in the question. -/
theorem oriented_le_twice_c (s : Finset α) (f : α → Fin 3 → ℝ)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ sqDist (f i) (f j)) :
    oriented s f ≤ 2 * c s.card := by
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let φ : Fin s.card → α := fun i => (e i).val
  let x : Fin s.card → Fin 3 → ℝ := fun i => f (φ i)
  have hinj : Function.Injective φ := fun _ _ h => e.injective (Subtype.ext h)
  have hp' : Packing x := by
    intro i j hij
    exact hp _ (e i).property _ (e j).property (hinj.ne hij)
  have hsur : ∀ j ∈ s, ∃ i ∈ Finset.univ, φ i = j := by
    intro j hj
    exact ⟨e.symm ⟨j,hj⟩, Finset.mem_univ _, by simp [φ]⟩
  have he := oriented_congr Finset.univ s x f φ (fun i _ => (e i).property)
    hinj hsur (fun _ _ _ _ => Iff.rfl)
  rw [← he, oriented_univ]
  apply Nat.mul_le_mul_left
  unfold c
  apply le_csSup _ (show contacts x ∈ {m | ∃ y : Fin s.card → Fin 3 → ℝ,
    Packing y ∧ contacts y = m} from ⟨x,hp',rfl⟩)
  refine ⟨Nat.card (Fin s.card × Fin s.card), ?_⟩
  rintro _ ⟨y,_,rfl⟩
  unfold contacts
  exact Set.ncard_le_card _

section Glue

variable [DecidableEq α]

/-- No new contacts appear when the open sides are strictly separated. -/
theorem oriented_union (s t : Finset α) (f : α → Fin 3 → ℝ)
    (hc : ∀ i ∈ s, ∀ j ∈ t, i ∉ t → j ∉ s → sqDist (f i) (f j) ≠ 1) :
    oriented (s ∪ t) f + oriented (s ∩ t) f = oriented s f + oriented t f := by
  have hu : arrows (s ∪ t) f = arrows s f ∪ arrows t f := by
    ext ⟨i,j⟩
    simp only [mem_arrows, Finset.mem_union]
    constructor
    · rintro ⟨hi,hj,h⟩
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Or.inl ⟨hi,hj,h⟩
      · by_cases hit : i ∈ t
        · exact Or.inr ⟨hit,hj,h⟩
        by_cases hjs : j ∈ s
        · exact Or.inl ⟨hi,hjs,h⟩
        exact False.elim (hc i hi j hj hit hjs h)
      · by_cases his : i ∈ s
        · exact Or.inl ⟨his,hj,h⟩
        by_cases hjt : j ∈ t
        · exact Or.inr ⟨hi,hjt,h⟩
        exact False.elim (hc j hj i hi hjt his ((dist_comm_sq _ _).trans h))
      · exact Or.inr ⟨hi,hj,h⟩
    · rintro (⟨hi,hj,h⟩ | ⟨hi,hj,h⟩)
      · exact ⟨Or.inl hi, Or.inl hj, h⟩
      · exact ⟨Or.inr hi, Or.inr hj, h⟩
  have hi : arrows (s ∩ t) f = arrows s f ∩ arrows t f := by
    ext ⟨i,j⟩
    simp only [mem_arrows, Finset.mem_inter]
    tauto
  unfold oriented
  rw [hu, hi, Finset.card_union_add_card_inter]

private def fixedCopy (s : Finset α) : Finset (α × Bool) :=
  s.image (fun i => (i,false))

private def flippedCopy (s p : Finset α) : Finset (α × Bool) :=
  s.image (fun i => (i,decide (i ∉ p)))

/-- Label the original points by false and the new reflected points by true.
The plane belongs to both copies, with false as the common label. -/
def twins (s p : Finset α) : Finset (α × Bool) :=
  fixedCopy s ∪ flippedCopy s p

private theorem mem_fixedCopy {s : Finset α} {i : α} {b : Bool} :
    (i,b) ∈ fixedCopy s ↔ i ∈ s ∧ b = false := by
  simp [fixedCopy, eq_comm]

private theorem mem_flippedCopy {s p : Finset α} {i : α} {b : Bool} :
    (i,b) ∈ flippedCopy s p ↔ i ∈ s ∧ b = decide (i ∉ p) := by
  simp [flippedCopy, eq_comm]

@[simp] theorem mem_twins {s p : Finset α} {a : α} {b : Bool} :
    (a,b) ∈ twins s p ↔ a ∈ s ∧ (b = false ∨ a ∉ p) := by
  cases b <;> by_cases h : a ∈ p <;>
    simp [twins, mem_fixedCopy, mem_flippedCopy, h]

private theorem copy_inter (s p : Finset α) (hp : p ⊆ s) :
    fixedCopy s ∩ flippedCopy s p = fixedCopy p := by
  ext ⟨a,b⟩
  rw [Finset.mem_inter, mem_fixedCopy, mem_flippedCopy, mem_fixedCopy]
  by_cases h : a ∈ p
  · simp [h, hp h]
  · cases b <;> simp [h]

theorem card_twins (s p : Finset α) (hp : p ⊆ s) :
    (twins s p).card + p.card = 2 * s.card := by
  have hf (t : Finset α) : (fixedCopy t).card = t.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hr : (flippedCopy s p).card = s.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have h := Finset.card_union_add_card_inter (fixedCopy s) (flippedCopy s p)
  rw [copy_inter s p hp, hf, hf, hr, ← two_mul] at h
  exact h

private theorem oriented_copy (s : Finset α) (b : α → Bool)
    (f : α → Fin 3 → ℝ) (g : α × Bool → Fin 3 → ℝ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (i,b i)) (g (j,b j)) = 1 ↔ sqDist (f i) (f j) = 1) :
    oriented (s.image (fun i => (i,b i))) g = oriented s f := by
  symm
  apply oriented_congr s _ f g (fun i => (i,b i))
  · exact fun _ h => Finset.mem_image_of_mem _ h
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun _ h => Finset.mem_image.mp h
  · exact hd

/-- Exact contact identity for a half and its reflection, counting the plane only once. -/
theorem oriented_twins (s p : Finset α)
    (f : α → Fin 3 → ℝ) (g : α × Bool → Fin 3 → ℝ)
    (hp : p ⊆ s)
    (hf : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (i,false)) (g (j,false)) = 1 ↔ sqDist (f i) (f j) = 1)
    (ht : ∀ i ∈ s, ∀ j ∈ s, sqDist (g (i,decide (i ∉ p))) (g (j,decide (j ∉ p))) = 1 ↔
      sqDist (f i) (f j) = 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ∉ p → j ∉ p → sqDist (g (i,false)) (g (j,true)) ≠ 1) :
    oriented (twins s p) g + oriented p f = 2 * oriented s f := by
  have hfix : oriented (fixedCopy s) g = oriented s f :=
    oriented_copy s (fun _ => false) f g hf
  have hflip : oriented (flippedCopy s p) g = oriented s f :=
    oriented_copy s (fun i => decide (i ∉ p)) f g ht
  have hplane : oriented (fixedCopy p) g = oriented p f :=
    oriented_copy p (fun _ => false) f g (fun i hi j hj => hf i (hp hi) j (hp hj))
  unfold twins
  rw [← hplane, ← copy_inter s p hp, oriented_union, hfix, hflip, two_mul]
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj hi' hj'
  obtain ⟨his,rfl⟩ := mem_fixedCopy.mp hi
  obtain ⟨hjs,rfl⟩ := mem_flippedCopy.mp hj
  have hip : i ∉ p := by
    intro h
    exact hi' (mem_flippedCopy.mpr ⟨his, by simp [h]⟩)
  have hjp : j ∉ p := by
    intro h
    exact hj' (mem_fixedCopy.mpr ⟨hjs, by simp [h]⟩)
  simpa [hjp] using hc i his j hjs hip hjp

end Glue

noncomputable def between (s t : Finset α) (f : α → Fin 3 → ℝ) : ℕ :=
  ((s ×ˢ t).filter (fun p => sqDist (f p.1) (f p.2) = 1)).card

theorem between_comm (s t : Finset α) (f : α → Fin 3 → ℝ) :
    between s t f = between t s f := by
  unfold between
  apply Finset.card_bij (fun p _ => p.swap)
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk] at h ⊢
    exact ⟨⟨h.1.2,h.1.1⟩, (dist_comm_sq _ _).trans h.2⟩
  · intro i _ j _ h
    simpa using congrArg Prod.swap h
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h
    refine ⟨(j,i), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2,h.1.1⟩,
      (dist_comm_sq _ _).trans h.2⟩

theorem between_union [DecidableEq α] (s t u : Finset α) (f : α → Fin 3 → ℝ)
    (hd : Disjoint s t) :
    between (s ∪ t) u f = between s u f + between t u f := by
  unfold between
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro z ha hb
  exact Finset.disjoint_left.mp hd
    (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1

theorem oriented_disjoint [DecidableEq α] (s t : Finset α) (f : α → Fin 3 → ℝ)
    (hd : Disjoint s t) :
    oriented (s ∪ t) f = oriented s f + oriented t f + 2 * between s t f := by
  change between (s ∪ t) (s ∪ t) f = between s s f + between t t f + 2 * between s t f
  rw [between_union _ _ _ _ hd, between_comm s (s ∪ t), between_comm t (s ∪ t),
    between_union _ _ _ _ hd, between_union _ _ _ _ hd, between_comm t s]
  omega

end FCC

end CountPart


section LayersPart

/-!
The closed half is a stack of triangular-lattice slices. Fixing another
coordinate cuts such a slice into integer intervals, so the slice cardinality
can be computed without any limiting or volume argument.
-/

namespace FCC
open Finset

noncomputable def layer (m t : ℕ) : Finset Site :=
  (Icc (fun _ : Fin 4 => (0 : ℤ)) (fun _ => (t : ℤ) + 3 * m)).filter
    (fun x => level x = 6 * (m : ℤ) ∧ x 0 = (t : ℤ) ∧
      ∀ i : Fin 4, i ≠ 0 → max ((m : ℤ) - t) 0 ≤ x i ∧ x i ≤ 3 * (m : ℤ))

theorem mem_layer {m t : ℕ} {x : Site} :
    x ∈ layer m t ↔ level x = 6 * (m : ℤ) ∧ x 0 = (t : ℤ) ∧
      ∀ i : Fin 4, i ≠ 0 → max ((m : ℤ) - t) 0 ≤ x i ∧ x i ≤ 3 * (m : ℤ) := by
  rw [layer, mem_filter, mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · intro i
    change 0 ≤ x i
    by_cases hi : i = 0
    · rw [hi, h.2.1]; omega
    · have := h.2.2 i hi
      omega
  · intro i
    change x i ≤ (t : ℤ) + 3 * m
    by_cases hi : i = 0
    · rw [hi, h.2.1]; omega
    · have := h.2.2 i hi
      omega

noncomputable def stack (m a : ℕ) := (range (a+1)).biUnion (layer m)

theorem mem_stack {m a : ℕ} {x : Site} :
    x ∈ stack m a ↔ ∃ t ≤ a, x ∈ layer m t := by
  simp [stack]

theorem layer_subset_stack {m a t : ℕ} (ht : t ≤ a) : layer m t ⊆ stack m a :=
  fun _ hx => mem_stack.mpr ⟨t, ht, hx⟩

theorem layers_disjoint {m t u : ℕ} (h : t ≠ u) : Disjoint (layer m t) (layer m u) := by
  rw [disjoint_left]
  intro x ht hu
  exact h (by exact_mod_cast ((mem_layer.mp ht).2.1.symm.trans (mem_layer.mp hu).2.1))

theorem card_stack (m a : ℕ) :
    (stack m a).card = ∑ t ∈ range (a+1), (layer m t).card := by
  unfold stack
  exact card_biUnion (fun _ _ _ _ h => layers_disjoint h)

private theorem row_interval {m t : ℕ} {u : ℤ}
    (hu : max ((m : ℤ)-t) 0 ≤ u) (hv : u ≤ 3 * (m : ℤ)) :
    ((layer m t).filter (fun x => x 1 = u)).card =
      (Icc (max (max ((m : ℤ)-t) 0) (3 * (m : ℤ)-t-u))
        (min (3 * (m : ℤ)) (6 * (m : ℤ)-t-u-max ((m : ℤ)-t) 0))).card := by
  apply card_bij (fun x _ => x 2)
  · intro x hx
    obtain ⟨⟨hs, h0, he⟩, h1⟩ := (mem_filter.trans (and_congr_left' mem_layer)).mp hx
    have h2 := he 2 (by decide)
    have h3 := he 3 (by decide)
    unfold level at hs
    rw [mem_Icc]
    omega
  · intro x hx y hy hxy
    simp only [mem_filter, mem_layer, level] at hx hy
    funext i
    fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega
  · intro v hv'
    rw [mem_Icc] at hv'
    refine ⟨![(t : ℤ), u, v, 6*(m : ℤ)-t-u-v], ?_, rfl⟩
    rw [mem_filter, mem_layer]
    refine ⟨⟨?_, rfl, ?_⟩, rfl⟩
    · simp [level]
    · intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact ⟨hu,hv⟩
      · change max ((m : ℤ)-t) 0 ≤ v ∧ v ≤ 3*(m : ℤ)
        omega
      · change max ((m : ℤ)-t) 0 ≤ 6*(m : ℤ)-t-u-v ∧ 6*(m : ℤ)-t-u-v ≤ 3*(m : ℤ)
        omega

theorem row_count {m t : ℕ} {u : ℤ} (_hm : 1 ≤ m) (ht : 2*t < 3*m)
    (hu : max ((m : ℤ)-t) 0 ≤ u) (hv : u ≤ 3 * (m : ℤ)) :
    (((layer m t).filter (fun x => x 1 = u)).card : ℤ) =
      3 * (m : ℤ) - max ((m : ℤ)-t) 0 + 1 - |u - (3 * (m : ℤ) - t - max ((m : ℤ)-t) 0)| := by
  rw [row_interval hu hv, Int.card_Icc, abs_eq_max_neg]
  omega

theorem row_nonempty {m t : ℕ} {u : ℤ} (hm : 1 ≤ m) (ht : 2*t < 3*m)
    (hu : max ((m : ℤ)-t) 0 ≤ u) (hv : u ≤ 3 * (m : ℤ)) :
    ∃ x ∈ layer m t, x 1 = u := by
  have h := row_count hm ht hu hv
  rw [abs_eq_max_neg] at h
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((layer m t).filter (fun x => x 1 = u)).card by omega)
  exact ⟨x, mem_filter.mp hx⟩

end FCC

end LayersPart


section NeighborsPart

/-!
# Contacts inside a layer and between consecutive layers
The three free coordinates are cyclically symmetric. In a single layer
every oriented contact fixes precisely one free coordinate. Between adjacent
layers it changes precisely one free coordinate.
-/

open OMA.S_fcc_clusters_have_most_contacts_large_n Finset

namespace FCC
namespace Neighbor

def rot (x : Site) : Site := ![x 0, x 2, x 3, x 1]

def turn (p : Site × Site) : Site × Site := (rot p.1, rot p.2)

theorem rot_cube (x : Site) : rot (rot (rot x)) = x := by
  funext i
  fin_cases i <;> rfl

theorem turn_cube (p : Site × Site) : turn (turn (turn p)) = p := by
  simp [turn, rot_cube]

theorem same_card (s : Finset (Site × Site)) (hs : ∀ p ∈ s, turn p ∈ s)
    (P : Site × Site → Prop) [DecidablePred P] :
    (s.filter fun p => P (turn p)).card = (s.filter P).card := by
  apply card_bij (fun p _ => turn p)
  · intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs _ h, h'⟩
  · intro p _ q _ h
    simpa only [turn_cube] using congrArg (fun r => turn (turn r)) h
  · intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    refine ⟨turn (turn p), mem_filter.mpr ⟨hs _ (hs _ h), ?_⟩, turn_cube p⟩
    simpa only [turn_cube] using h'

theorem triple (s : Finset (Site × Site)) (hs : ∀ p ∈ s, turn p ∈ s)
    (P : Site × Site → Prop) [DecidablePred P]
    (h : ∀ p ∈ s, (if P p then 1 else 0) + (if P (turn p) then 1 else 0) +
      (if P (turn (turn p)) then 1 else 0) = (1 : ℕ)) :
    s.card = 3 * (s.filter P).card := by
  calc
    s.card = ∑ _p ∈ s, (1 : ℕ) := by simp
    _ = (s.filter P).card + (s.filter fun p => P (turn p)).card +
        (s.filter fun p => P (turn (turn p))).card := by
      simp only [card_filter, ← sum_add_distrib]
      apply sum_congr rfl
      exact fun p hp => (h p hp).symm
    _ = 3 * (s.filter P).card := by
      have ht := same_card s hs (fun p => P (turn p))
      rw [ht, same_card s hs P]
      omega

theorem lower_mem {m t : ℕ} {x : Site} :
    x ∈ layer m t ↔ x 0 + x 1 + x 2 + x 3 = 6 * (m : ℤ) ∧ x 0 = (t : ℤ) ∧
      (max ((m : ℤ) - t) 0 ≤ x 1 ∧ x 1 ≤ 3 * (m : ℤ)) ∧
      (max ((m : ℤ) - t) 0 ≤ x 2 ∧ x 2 ≤ 3 * (m : ℤ)) ∧
      (max ((m : ℤ) - t) 0 ≤ x 3 ∧ x 3 ≤ 3 * (m : ℤ)) := by
  rw [mem_layer]
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2 1 (by decide), h.2.2 2 (by decide),
    h.2.2 3 (by decide)⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  intro i hi
  fin_cases i
  · exact False.elim (hi rfl)
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem rot_mem {m t : ℕ} {x : Site} (hx : x ∈ layer m t) : rot x ∈ layer m t := by
  rw [lower_mem] at hx ⊢
  simp [rot]
  omega

noncomputable def edges (m t u : ℕ) : Finset (Site × Site) :=
  ((layer m t) ×ˢ (layer m u)).filter (fun p => sqDist (embed p.1) (embed p.2) = 1)

theorem mem_edges {m t u : ℕ} {x y : Site} :
    (x,y) ∈ edges m t u ↔ x ∈ layer m t ∧ y ∈ layer m u ∧ normSq x y = 2 := by
  rw [edges, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    exact ⟨hx, hy, (embed_contact ((mem_layer.mp hx).1.trans (mem_layer.mp hy).1.symm)).mp h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨hx, hy⟩, (embed_contact ((mem_layer.mp hx).1.trans (mem_layer.mp hy).1.symm)).mpr h⟩

theorem turn_edges {m t u : ℕ} : ∀ p ∈ edges m t u, turn p ∈ edges m t u := by
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,h⟩ := mem_edges.mp hp
  refine mem_edges.mpr ⟨rot_mem hx, rot_mem hy, ?_⟩
  unfold normSq at h
  simp [normSq, rot]
  linarith

theorem sq_values {a b : ℤ} (h : (a - b)^2 ≤ 2) :
    (a = b ∧ (a - b)^2 = 0) ∨ (a ≠ b ∧ (a - b)^2 = 1) := by
  have hl : -1 ≤ a - b := by
    by_contra hlt
    have : a - b ≤ -2 := by omega
    nlinarith
  have hu : a - b ≤ 1 := by
    by_contra hlt
    have : 2 ≤ a - b := by omega
    nlinarith
  rcases (show a - b = -1 ∨ a - b = 0 ∨ a - b = 1 by omega) with he | he | he <;>
    rw [he] <;> norm_num <;> omega

theorem sq_split (a b c d e f : ℤ)
    (h : (a-b)^2 + (c-d)^2 + (e-f)^2 = 2 ∨ (a-b)^2 + (c-d)^2 + (e-f)^2 = 1) :
    ((a = b ∧ (a-b)^2 = 0) ∨ (a ≠ b ∧ (a-b)^2 = 1)) ∧
    ((c = d ∧ (c-d)^2 = 0) ∨ (c ≠ d ∧ (c-d)^2 = 1)) ∧
    ((e = f ∧ (e-f)^2 = 0) ∨ (e ≠ f ∧ (e-f)^2 = 1)) := by
  have ha := sq_nonneg (a-b)
  have hc := sq_nonneg (c-d)
  have he := sq_nonneg (e-f)
  exact ⟨sq_values (by omega), sq_values (by omega), sq_values (by omega)⟩

theorem same_sum {m t : ℕ} {x y : Site} (h : (x,y) ∈ edges m t t) :
    (x 1-y 1)^2 + (x 2-y 2)^2 + (x 3-y 3)^2 = 2 := by
  obtain ⟨hx,hy,h⟩ := mem_edges.mp h
  simpa [normSq, (mem_layer.mp hx).2.1, (mem_layer.mp hy).2.1] using h

theorem next_sum {m t : ℕ} {x y : Site} (h : (x,y) ∈ edges m t (t+1)) :
    (x 1-y 1)^2 + (x 2-y 2)^2 + (x 3-y 3)^2 = 1 := by
  obtain ⟨hx,hy,h⟩ := mem_edges.mp h
  simp only [normSq, (mem_layer.mp hx).2.1, (mem_layer.mp hy).2.1, Nat.cast_add,
    Nat.cast_one] at h
  linarith

theorem same_third (m t : ℕ) :
    (edges m t t).card = 3 * ((edges m t t).filter fun p => p.1 1 = p.2 1).card := by
  apply triple _ turn_edges
  rintro ⟨x,y⟩ hp
  have h := same_sum hp
  have h' := sq_split _ _ _ _ _ _ (Or.inl h)
  change (if x 1 = y 1 then 1 else 0) + (if x 2 = y 2 then 1 else 0) +
    (if x 3 = y 3 then 1 else 0) = (1 : ℕ)
  split_ifs <;> omega

theorem next_third (m t : ℕ) :
    (edges m t (t+1)).card =
      3 * ((edges m t (t+1)).filter fun p => p.1 1 ≠ p.2 1).card := by
  apply triple _ turn_edges
  rintro ⟨x,y⟩ hp
  have h := next_sum hp
  have h' := sq_split _ _ _ _ _ _ (Or.inr h)
  change (if x 1 ≠ y 1 then 1 else 0) + (if x 2 ≠ y 2 then 1 else 0) +
    (if x 3 ≠ y 3 then 1 else 0) = (1 : ℕ)
  split_ifs <;> omega

/-- Every forward contact changing the first free coordinate must transfer
one unit from that coordinate to the layer coordinate. -/
theorem forward_unique {m t : ℕ} {x y : Site} (hp : (x,y) ∈ edges m t (t+1))
    (h : x 1 ≠ y 1) : y = ![x 0 + 1, x 1 - 1, x 2, x 3] := by
  have h' := next_sum hp
  have hi := sq_split _ _ _ _ _ _ (Or.inr h')
  obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
  rw [lower_mem] at hx hy
  have h2 : x 2 = y 2 := by omega
  have h3 : x 3 = y 3 := by omega
  funext i
  fin_cases i <;> simp <;> omega

theorem forward_card (m t : ℕ) :
    ((edges m t (t+1)).filter fun p => p.1 1 ≠ p.2 1).card =
      ((layer m t).filter fun x => ¬ x 1 = 0).card := by
  apply card_bij (fun p _ => p.1)
  · rintro ⟨x,y⟩ hp
    change (x,y) ∈ _ at hp
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    have he := forward_unique hp hne
    obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
    refine mem_filter.mpr ⟨hx, ?_⟩
    have h1 := (lower_mem.mp hy).2.2.1.1
    rw [he] at h1
    change max ((m : ℤ) - ↑(t+1)) 0 ≤ x 1 - 1 at h1
    change x 1 ≠ 0
    omega
  · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq hx
    change x = z at hx
    subst z
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    obtain ⟨hq,hne'⟩ := mem_filter.mp hq
    rw [forward_unique hp hne, forward_unique hq hne']
  · intro x hx
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    let y : Site := ![x 0 + 1, x 1 - 1, x 2, x 3]
    refine ⟨(x,y), mem_filter.mpr ⟨mem_edges.mpr ⟨hx, ?_, ?_⟩, ?_⟩, rfl⟩
    · rw [lower_mem] at hx ⊢
      simp [y]
      omega
    · simp [normSq, y]
    · change x 1 ≠ x 1 - 1
      omega

theorem zero_row {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t < 3*m) :
    ((layer m t).filter fun x => x 1 = 0).card = if t < m then 0 else t+1 := by
  split_ifs with h
  · rw [card_filter_eq_zero_iff]
    intro x hx
    have h1 := (lower_mem.mp hx).2.2.1
    omega
  · have h0 := row_count (m := m) (t := t) (u := 0) hm ht (by omega) (by omega)
    rw [abs_eq_max_neg] at h0
    omega

/-- Terminal sites have no successor in the (0,0,1,-1) direction. -/
def terminal (m t : ℕ) (x : Site) : Prop :=
  x 2 = 3 * (m : ℤ) ∨ x 3 = max ((m : ℤ)-t) 0

instance (m t : ℕ) : DecidablePred (terminal m t) := by
  intro x
  unfold terminal
  infer_instance

theorem terminal_card {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t < 3*m) :
    ((layer m t).filter (terminal m t)).card = 3*m + 1 - (m-t) := by
  let r := max ((m : ℤ)-t) 0
  have hw : (Icc r (3*(m : ℤ))).card = 3*m + 1 - (m-t) := by
    rw [Int.card_Icc]
    unfold r
    omega
  rw [← hw]
  apply card_bij (fun x _ => x 1)
  · intro x hx
    exact mem_Icc.mpr (lower_mem.mp (mem_filter.mp hx).1).2.2.1
  · intro x hx y hy he
    simp only [mem_filter, lower_mem, terminal] at hx hy
    funext i
    fin_cases i <;> simp <;> omega
  · intro u hu
    obtain ⟨hl,hh⟩ := mem_Icc.mp hu
    obtain ⟨x,hx,h1⟩ := row_nonempty hm ht hl hh
    rw [lower_mem] at hx
    let a := min (3*(m : ℤ)-x 2) (x 3 - r)
    refine ⟨![x 0,x 1,x 2+a,x 3-a], mem_filter.mpr ⟨?_,?_⟩, h1⟩
    · rw [lower_mem]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp
      unfold a r
      omega
    · simp [terminal]
      unfold a r
      omega

noncomputable def rowEdges (m t : ℕ) :=
  (edges m t t).filter fun p => p.1 1 = p.2 1

theorem row_swap {m t : ℕ} {x y : Site} (h : (x,y) ∈ rowEdges m t) :
    (y,x) ∈ rowEdges m t := by
  obtain ⟨hp,he⟩ := mem_filter.mp h
  obtain ⟨hx,hy,hp⟩ := mem_edges.mp hp
  refine mem_filter.mpr ⟨mem_edges.mpr ⟨hy,hx,?_⟩, Eq.symm he⟩
  unfold normSq at hp ⊢
  linarith

theorem row_distinct {m t : ℕ} {x y : Site} (h : (x,y) ∈ rowEdges m t) :
    x 2 ≠ y 2 := by
  obtain ⟨hp,he⟩ := mem_filter.mp h
  change x 1 = y 1 at he
  have h' := same_sum hp
  have hi := sq_split _ _ _ _ _ _ (Or.inl h')
  omega

theorem row_split (m t : ℕ) :
    (rowEdges m t).card = 2 * ((rowEdges m t).filter fun p => p.1 2 < p.2 2).card := by
  let P := fun p : Site × Site => p.1 2 < p.2 2
  have h : ((rowEdges m t).filter P).card = ((rowEdges m t).filter fun p => ¬ P p).card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨row_swap hp, lt_asymm (show x 2 < y 2 from he)⟩
    · intro p _ q _ he
      simpa using congrArg Prod.swap he
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have he' := row_distinct hp
      change ¬ x 2 < y 2 at he
      exact ⟨(y,x), mem_filter.mpr ⟨row_swap hp, (show y 2 < x 2 by omega)⟩, rfl⟩
  have hc := card_filter_add_card_filter_not (s := rowEdges m t) P
  rw [← h] at hc
  rw [two_mul]
  exact hc.symm

theorem row_unique {m t : ℕ} {x y : Site} (hp : (x,y) ∈ rowEdges m t)
    (h : x 2 < y 2) : y = ![x 0, x 1, x 2 + 1, x 3 - 1] := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  change x 1 = y 1 at he
  have h' := same_sum hp
  have h2 : y 2 = x 2 + 1 := by
    by_contra he'
    have : x 2 + 2 ≤ y 2 := by omega
    nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 3 - y 3)]
  obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
  rw [lower_mem] at hx hy
  funext i
  fin_cases i <;> simp <;> omega

theorem row_card (m t : ℕ) :
    ((rowEdges m t).filter fun p => p.1 2 < p.2 2).card =
      ((layer m t).filter fun x => ¬ terminal m t x).card := by
  apply card_bij (fun p _ => p.1)
  · rintro ⟨x,y⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hu := row_unique hp he
    obtain ⟨hx,hy,_⟩ := mem_edges.mp (mem_filter.mp hp).1
    refine mem_filter.mpr ⟨hx, ?_⟩
    rw [hu,lower_mem] at hy
    simp at hy
    change ¬ terminal m t x
    unfold terminal
    omega
  · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq hx
    change x = z at hx
    subst z
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hq,he'⟩ := mem_filter.mp hq
    rw [row_unique hp he, row_unique hq he']
  · intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    unfold terminal at hne
    let y : Site := ![x 0, x 1, x 2 + 1, x 3 - 1]
    refine ⟨(x,y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges.mpr ⟨hx, ?_, ?_⟩, rfl⟩,
      ?_⟩, rfl⟩
    · rw [lower_mem] at hx ⊢
      simp [y]
      omega
    · simp [normSq, y]
    · change x 2 < x 2 + 1
      omega

end Neighbor
open Neighbor

/-- Each of the three families of rows loses one forward edge per row.
The factor two counts the two orientations of every remaining edge. -/
theorem oriented_layer {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t < 3*m) :
    oriented (layer m t) embed + 6 * (3*m+1-(m-t)) = 6*(layer m t).card := by
  change (edges m t t).card + _ = _
  rw [same_third]
  change 3 * (rowEdges m t).card + _ = _
  rw [row_split, row_card]
  have hc := card_filter_add_card_filter_not (s := layer m t) (terminal m t)
  rw [terminal_card hm ht] at hc
  omega

/-- Each source has three possible forward transfers. A zero coordinate
prevents precisely its own transfer, with t+1 such sources per coordinate
once the layer reaches the central band. -/
theorem between_layers {m t : ℕ} (hm : 1 ≤ m) (ht : 2*(t+1) < 3*m) :
    between (layer m t) (layer m (t+1)) embed + 3 * (if t < m then 0 else t+1) =
      3*(layer m t).card := by
  change (edges m t (t+1)).card + _ = _
  rw [next_third, forward_card]
  have hc := card_filter_add_card_filter_not (s := layer m t) (fun x => x 1 = 0)
  rw [zero_row hm (by omega)] at hc
  omega

end FCC

end NeighborsPart
