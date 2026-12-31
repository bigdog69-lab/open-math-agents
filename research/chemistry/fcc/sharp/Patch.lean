import Twin

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6).
-- The original twin and its metric are due to @JB-EE.
-- Add a one-layer patch to one of its two outer hexagons.

namespace FCC.Patch
open Finset OMA.S_fcc_clusters_have_most_contacts_large_n

abbrev Point := Site × Bool
abbrev Grid := ℤ × ℤ

noncomputable def square (w : ℕ) : Finset Grid := Icc 1 (w:ℤ) ×ˢ Icc 1 (w:ℤ)
noncomputable def core (w : ℕ) : Finset Grid := Icc 2 ((w:ℤ)-1) ×ˢ Icc 2 ((w:ℤ)-1)

theorem card_square (w : ℕ) : (square w).card = w^2 := by
  simp [square,Int.card_Icc,pow_two]

theorem card_core (w : ℕ) : (core w).card = (w-2)^2 := by
  rw [core,card_product,Int.card_Icc,pow_two]
  congr 1 <;> omega

theorem patch {q : ℕ} : ∃ s, square q.sqrt ⊆ s ∧ s ⊆ square (q.sqrt+1) ∧ s.card = q := by
  apply exists_subsuperset_card_eq
  · intro p hp
    simp [square] at hp ⊢
    omega
  · rw [card_square,pow_two]
    exact Nat.sqrt_le _
  · rw [card_square,pow_two]
    exact (Nat.lt_succ_sqrt _).le

def site (m : ℕ) (p : Grid) : Point :=
  (![-1, 2*(m:ℤ)+p.1, 2*(m:ℤ)+p.2, 2*(m:ℤ)+1-p.1-p.2],false)

theorem injective (m : ℕ) : Function.Injective (site m) := by
  intro a b he
  have h1 := congrArg (fun p : Point => p.1 1) he
  have h2 := congrArg (fun p : Point => p.1 2) he
  simp [site] at h1 h2
  exact Prod.ext h1 h2

theorem site_valid (m a : ℕ) (p : Grid) :
    Valid a (site m p) ∧ level (site m p).1 = 6*(m:ℤ) := by
  simp [site,Valid,level]
  all_goals omega

def dir : Fin 6 → Grid := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

theorem dir_inj : Function.Injective dir := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [dir] at h ⊢

theorem shifted {w : ℕ} {p : Grid} (hp : p ∈ core w) (i : Fin 6) :
    p ∈ square w ∧ p+dir i ∈ square w := by
  simp [core] at hp
  fin_cases i <;> simp [dir,square] <;> omega

theorem side (m a : ℕ) (p : Grid) (i : Fin 6) :
    sqDist (realize a (site m p)) (realize a (site m (p+dir i))) = 1 := by
  rw [realize_same (p:=site m p) (q:=site m (p+dir i)) (Or.inl rfl)]
  apply (embed_contact ((site_valid m a p).2.trans (site_valid m a _).2.symm)).mpr
  fin_cases i <;> simp [site,normSq,dir] <;> ring

theorem internal {w : ℕ} {s : Finset Grid} (h : square w ⊆ s) (m a : ℕ) :
    6 * (w-2)^2 ≤ oriented (s.image (site m)) (realize a) := by
  have hc : ((core w) ×ˢ (univ : Finset (Fin 6))).card = 6*(w-2)^2 := by
    rw [card_product,card_core,card_univ,Fintype.card_fin,mul_comm]
  rw [← hc]
  unfold oriented
  apply card_le_card_of_injOn (fun x : Grid × Fin 6 =>
    (site m x.1,site m (x.1+dir x.2)))
  · rintro ⟨p,i⟩ hp
    obtain ⟨h1,h2⟩ := shifted (mem_product.mp hp).1 i
    exact mem_arrows.mpr ⟨mem_image_of_mem _ (h h1),mem_image_of_mem _ (h h2),side m a p i⟩
  · rintro ⟨p,i⟩ _ ⟨q,j⟩ _ he
    have h1 : p=q := injective m (congrArg Prod.fst he)
    subst q
    have h2 : p+dir i=p+dir j := injective m (congrArg Prod.snd he)
    rw [dir_inj (add_left_cancel h2)]

/-- Each patch site lies above a triangular hole of the old face. -/
def foot (m : ℕ) (p : Grid) (i : Fin 3) : Site :=
  ![0, 2*(m:ℤ)+p.1 - (if i=0 then 1 else 0),
    2*(m:ℤ)+p.2 - (if i=1 then 1 else 0),
    2*(m:ℤ)+1-p.1-p.2 - (if i=2 then 1 else 0)]

theorem foot_inj (m : ℕ) (p : Grid) : Function.Injective (foot m p) := by
  intro i j h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases i <;> fin_cases j <;> simp [foot] at h1 h2 ⊢ <;> omega

theorem bottom {w m : ℕ} {p : Grid} (hw : 4*(w+1) ≤ m) (hp : p ∈ square (w+1))
    (i : Fin 3) : foot m p i ∈ layer m 0 := by
  simp [square] at hp
  apply mem_layer.mpr
  refine ⟨?_,rfl,?_⟩
  · fin_cases i <;> simp [foot,level] <;> omega
  · intro j hj
    fin_cases i <;> fin_cases j <;> simp [foot] at hj ⊢ <;> omega

theorem down {w m : ℕ} {p : Grid} (hw : 4*(w+1) ≤ m) (hp : p ∈ square (w+1))
    (a : ℕ) (i : Fin 3) :
    sqDist (realize a (site m p)) (realize a (foot m p i,false)) = 1 := by
  rw [realize_same (p:=site m p) (q:=(foot m p i,false)) (Or.inl rfl)]
  apply (embed_contact ((site_valid m a p).2.trans (mem_layer.mp (bottom hw hp i)).1.symm)).mpr
  fin_cases i <;> simp [foot,site,normSq]

theorem crossing {w m : ℕ} {s : Finset Grid} (hw : 4*(w+1) ≤ m)
    (h : s ⊆ square (w+1)) (a : ℕ) :
    3*s.card ≤ between (s.image (site m)) (twins (stack m a) (layer m a)) (realize a) := by
  have hc : (s ×ˢ (univ : Finset (Fin 3))).card = 3*s.card := by
    rw [card_product,card_univ,Fintype.card_fin,mul_comm]
  rw [← hc]
  unfold between
  apply card_le_card_of_injOn (fun x : Grid × Fin 3 => (site m x.1,(foot m x.1 x.2,false)))
  · rintro ⟨p,i⟩ hp
    have hs : p ∈ s := (mem_product.mp hp).1
    have hft : foot m p i ∈ stack m a := mem_stack.mpr ⟨0,Nat.zero_le _,bottom hw (h hs) i⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hs, mem_twins.mpr
      ⟨hft, Or.inl rfl⟩⟩,down hw (h hs) a i⟩
  · rintro ⟨p,i⟩ _ ⟨q,j⟩ _ he
    have h1 : p=q := injective m (congrArg Prod.fst he)
    subst q
    have h2 : foot m p i = foot m p j := congrArg (fun z => z.2.1) he
    rw [foot_inj m p h2]

theorem separated (m a : ℕ) (s : Finset Grid) :
    Disjoint (s.image (site m)) (twins (stack m a) (layer m a)) := by
  apply disjoint_left.mpr
  intro p hp hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  obtain ⟨t,_,ht⟩ := mem_stack.mp (mem_twins.mp hs).1
  have he := (mem_layer.mp ht).2.1
  change (-1:ℤ) = t at he
  omega

theorem valid {m a : ℕ} {s : Finset Grid} {p : Point}
    (hp : p ∈ s.image (site m) ∪ twins (stack m a) (layer m a)) :
    Valid a p ∧ level p.1 = 6*(m:ℤ) := by
  rcases mem_union.mp hp with h|h
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact site_valid m a x
  · exact valid_stack h

theorem extended {q m a : ℕ} (hw : 4*(q.sqrt+1) ≤ m) :
    let b := twins (stack m a) (layer m a)
    oriented b (realize a) + 6*(q.sqrt-2)^2 + 6*q ≤ 2*c (b.card+q) := by
  intro b
  obtain ⟨s,h1,h2,hq⟩ := patch (q:=q)
  let B := s.image (site m) ∪ b
  have hd := separated m a s
  have hb : B.card = b.card+q := by
    rw [show B = s.image (site m) ∪ b from rfl,card_union_of_disjoint hd,
      card_image_of_injective _ (injective _),hq,add_comm]
  have hl : oriented B (realize a) ≤ 2*c B.card := by
    apply oriented_le_twice_c
    intro x hx y hy hne
    obtain ⟨hvx,hx'⟩ := valid hx
    obtain ⟨hvy,hy'⟩ := valid hy
    exact realize_sep hvx hvy (hx'.trans hy'.symm) hne
  have hi := internal h1 m a
  have hc := crossing hw h2 a
  rw [hb] at hl
  dsimp [B,b] at hl ⊢
  rw [oriented_disjoint _ _ _ hd] at hl
  omega

theorem waste (q : ℕ) : q ≤ (q.sqrt-2)^2 + 6*(q.sqrt+1) := by
  have hh := Nat.lt_succ_sqrt q
  by_cases h : 2 ≤ q.sqrt
  · have hq : q.sqrt = q.sqrt-2+2 := by omega
    rw [hq] at hh
    rw [Nat.succ_eq_add_one] at hh
    generalize q.sqrt-2 = w at hh hq ⊢
    nlinarith
  · have hu : q.sqrt.succ ≤ 2 := by omega
    have hb := Nat.mul_le_mul hu hu
    omega

/-- A thick interval of sizes can be reached with cost at most
eighteen times the width of the patch plus 18 contacts. -/
theorem extension {k q : ℕ} (hw : 4*(q.sqrt+1) ≤ twinScale k) :
    6 * ((size k + q:ℕ):ℝ) - c (size k + q) ≤
      48*(twinScale k:ℝ)^2 + 33*(twinScale k:ℝ)/2 + 3/2 + 18*((q.sqrt:ℝ)+1) := by
  have hm : 1 ≤ twinScale k := by omega
  have ha : 2*seam k + 1 = 3*twinScale k := by unfold twinScale seam; omega
  have hs := stack_exact _ _ hm ha (fun _ ht => oriented_layer hm ht)
    (fun _ ht => between_layers hm ht)
  have he : oriented (family k) (realize (seam k)) + 12*q ≤
      2*c (size k + q) + 36*(q.sqrt+1) := by
    have hb := extended (a:=seam k) hw
    dsimp [size,family]
    dsimp at hb
    have h := waste q
    omega
  have he' : (oriented (family k) (realize (seam k)):ℝ) + 12*q ≤
      2*(c (size k + q):ℝ) + 36*(q.sqrt+1:ℝ) := by exact_mod_cast he
  dsimp [family,size] at he' ⊢
  dsimp at hs
  push_cast
  linarith only [hs, he']

end FCC.Patch
