import Remainder

-- Adapted 31 December 2026 by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Based on @JB-EE, proofs/fcc-clusters-have-most-contacts-large-n.lean
-- of lefttosolve2/open-math-agents, PR #422164. See NOTICE for changes.

section LocalPart

namespace FCC
open Finset Holes

theorem dense_holes {m : ℕ} {p q : Site} {r : Fin 6 → ℤ} {s : Finset Site}
    (hm : 10000 ≤ m) (hp : Narrow m p) (hq : Narrow m q) (hr : Narrow m r)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s)
    (hd : DenseInside m p q r s) (hcore : Core m s) :
    10*(m:ℝ)*((J (poly m p q r):ℝ)-J (s ∩ poly m p q r)) ≤
      17*((poly m p q r \ s).card:ℝ) := by
  apply incidence
  · intro i z hz
    exact long_strip hm hp hq hr (mem_sdiff.mp hz).1
  intro i z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp hz).1
  by_cases ha : Inner m (x (A i))
  · by_cases he : Inner m (x (B i))
    · have ht : ¬Middle m (peelPair x i) :=
        fun h => absent hm hp hq hr hs hb hz (hcore i x ha he h)
      exact pair_cross hm hp hq hr hs hb ho hd hx ht
    · exact single_cross hm hp hq hr hs hb ho hd hx (Or.inr ⟨rfl,rfl⟩) he
  · exact single_cross hm hp hq hr hs hb ho hd hx (Or.inl ⟨rfl,rfl⟩) ha

theorem local_estimates {m : ℕ} {s : Finset Site} (hm : 10000 ≤ m)
    (hs : ∀ x ∈ s, level x = 6*(m:ℤ)) (hb : Balanced s) (ho : Outer m s)
    (hcore : Core m s) :
    ∃ (p q : Site) (r : Fin 6 → ℤ), Tight m p ∧ Tight m q ∧ Tight m r ∧
      LineCosts m s (poly m p q r) := by
  obtain ⟨p,q,r,hp,hq,hr,ht,hd,h₁,h₂,h₃⟩ := fit_levels hm hs hb ho
  exact ⟨p,q,r,hp,hq,hr,peel_cost (by omega) hs ht,
    dense_holes hm h₁ h₂ h₃ hs hb ho hd hcore⟩


end FCC

end LocalPart


section CorePart

/-!
# From a small deficit to an occupied core

An absent site well inside the reference polytope forces a box of
absences. Transfer independently from a smallest coordinate to each
of the other three. Reversing any positive transfer is a balancing
reflection, so all of these new sites must be absent too.
-/

namespace FCC.Holes
open Finset

variable {m : ℕ} {x : Site} {s : Finset Site} {a b c d : Fin 4}

private def deep (m : ℕ) (x : Site) : Prop :=
  level x = 6*(m:ℤ) ∧ (∀ j, Inner m (x j)) ∧ ∀ i, Middle m (peelPair x i)

private def push (a d : Fin 4) (n : ℕ) (x : Site) : Site :=
  fun k => if k = a then x a + n else if k = d then x d - n else x k

private theorem push_missing (hb : Balanced s) (hx : x ∉ s) (had : a ≠ d)
    (hle : x d ≤ x a) (n : ℕ) : push a d n x ∉ s := by
  by_cases hn : n = 0
  · have he : push a d n x = x := by
      funext k
      unfold push
      split
      · subst k; simp [hn]
      · split
        · subst k; simp [hn]
        · rfl
    rwa [he]
  intro hy
  have he : flipAt a d (x a - x d + n) (push a d n x) = x := by
    funext k
    simp only [flipAt, push, if_true, if_false, had.symm]
    split
    · subst k; omega
    · split
      · subst k; omega
      · rfl
  apply hx
  rw [← he]
  exact hb _ hy a d had _ (by omega) (by simp [push, had.symm]; omega)

private theorem push_bound (a d : Fin 4) (n : ℕ) (x : Site) (k : Fin 4) :
    -(n:ℤ) ≤ push a d n x k - x k ∧ push a d n x k - x k ≤ (n:ℤ) := by
  unfold push
  split
  · subst k; omega
  · split
    · subst k; omega
    · omega

private def spread (a b c d : Fin 4) (x : Site) (t : ℕ × ℕ × ℕ) : Site :=
  push c d t.2.2 (push b d t.2.1 (push a d t.1 x))

private theorem others (d : Fin 4) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Line.Order4 a b c d := by
  fin_cases d
  · exact ⟨1,2,3,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; unfold level; ring!⟩
  · exact ⟨0,2,3,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; unfold level; ring!⟩
  · exact ⟨0,1,3,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; unfold level; ring!⟩
  · exact ⟨0,1,2,by decide, by decide, by decide, by decide, by decide, by decide,
      by intro y; rfl⟩

private theorem spread_inside (hx : deep m x) (t : ℕ × ℕ × ℕ)
    (ha : t.1 ≤ m/1000000) (hb : t.2.1 ≤ m/1000000) (hc : t.2.2 ≤ m/1000000)
    (hl : level (spread a b c d x t) = level x) :
    spread a b c d x t ∈ poly m 0 0 0 := by
  let y := spread a b c d x t
  have he (k : Fin 4) :
      -(3*(m:ℤ)) ≤ 1000000*(y k - x k) ∧ 1000000*(y k - x k) ≤ 3*(m:ℤ) := by
    have h1 := push_bound a d t.1 x k
    have h2 := push_bound b d t.2.1 (push a d t.1 x) k
    have h3 := push_bound c d t.2.2 (push b d t.2.1 (push a d t.1 x)) k
    unfold y spread
    omega
  change y ∈ poly m 0 0 0
  refine mem_all.mpr ⟨hl.trans hx.1, ?_, ?_⟩
  · intro k
    have hu := hx.2.1 k
    unfold Inner at hu
    have := he k
    simp only [Pi.zero_apply, neg_zero, add_zero]
    omega
  · intro i
    have hv := (hx.2.2 i).2
    rw [pair_eq] at hv ⊢
    have h1 := he (A i)
    have h2 := he (B i)
    simp only [Pi.zero_apply, add_zero]
    omega

private theorem deep_mem (hb : Balanced s)
    (hc : 10^24 * (poly m 0 0 0 \ s).card ≤ m^3) (hx : deep m x) : x ∈ s := by
  by_contra hn
  obtain ⟨d, _, hd⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨a, b, c, hab, hac, had, hbc, hbd, hcd, ho⟩ := others d
  let N := m/1000000 + 1
  let T := range N ×ˢ (range N ×ˢ range N)
  have hbox : T.card ≤ (poly m 0 0 0 \ s).card := by
    apply card_le_card_of_injOn (spread a b c d x)
    · intro t ht
      change t ∈ T at ht
      simp only [T, mem_product, mem_range, N] at ht
      apply mem_sdiff.mpr
      constructor
      · apply spread_inside hx t (by omega) (by omega) (by omega)
        rw [ho, ho x]
        simp [spread, push, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
          hbc.symm, hbd.symm, hcd.symm]
        omega
      · have h1 := push_missing hb hn had (hd a (mem_univ _)) t.1
        have h2 := push_missing hb h1 hbd (by
          have := hd b (mem_univ _)
          simp [push, had.symm, hab.symm, hbd]
          omega) t.2.1
        exact push_missing hb h2 hcd (by
          have := hd c (mem_univ _)
          simp [push, had.symm, hbd.symm, hac.symm, hbc.symm, hcd]
          omega) t.2.2
    · intro t _ u _ he
      have ha := congrFun he a
      have hb' := congrFun he b
      have hc' := congrFun he c
      simp [spread, push, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, hbc.symm] at ha hb' hc'
      exact Prod.ext ha (Prod.ext hb' hc')
  have hN : m < 10^8*N := by unfold N; omega
  have hlt := Nat.pow_lt_pow_left hN (show 3 ≠ 0 by decide)
  rw [mul_pow, ← pow_mul] at hlt
  have he : T.card = N^3 := by simp [T, pow_succ, mul_assoc]
  rw [he] at hbox
  exact hlt.not_ge ((Nat.mul_le_mul_left (10^24) hbox).trans hc)

private theorem deep_iff (u v z w : ℤ) :
    deep m ![u,v,z,w] ↔ u+v+z+w = 6*(m:ℤ) ∧
      Inner m u ∧ Inner m v ∧ Inner m z ∧ Inner m w ∧
      Middle m (u+v) ∧ Middle m (u+z) ∧ Middle m (u+w) ∧
      Middle m (v+z) ∧ Middle m (v+w) ∧ Middle m (z+w) := by
  simp [deep, level, Fin.forall_fin_succ, peelPair, and_assoc]

/-- Keep the two specified coordinates and split the remaining sum as
evenly as possible. All six pair sums stay in the interior. -/
private theorem deep_completion (hm : 100000000 ≤ m) (i : Fin 6)
    (hu : Inner m (x (A i))) (hv : Inner m (x (B i))) (hs : Middle m (peelPair x i)) :
    ∃ y, deep m y ∧ key i y = key i x := by
  rw [pair_eq] at hs
  rw [key_eq i x]
  generalize x (A i) = u at hu hs ⊢
  generalize x (B i) = v at hv hs ⊢
  let z := (6*(m:ℤ)-u-v)/2
  let w := 6*(m:ℤ)-u-v-z
  have hsum : u+v+z+w = 6*(m:ℤ) := by unfold w; omega
  have hzw : z ≤ w ∧ w ≤ z+1 := by unfold w z; omega
  have h : Inner m z ∧ Inner m w ∧ Middle m (z+w) ∧ Middle m (u+z) ∧
      Middle m (u+w) ∧ Middle m (v+z) ∧ Middle m (v+w) := by
    unfold Inner Middle at *
    omega
  obtain ⟨hz, hw, hzw', huz, huw, hvz, hvw⟩ := h
  fin_cases i
  · exact ⟨![u,v,z,w], (deep_iff ..).mpr
      ⟨hsum, hu, hv, hz, hw, hs, huz, huw, hvz, hvw, hzw'⟩, rfl⟩
  · exact ⟨![u,z,v,w], (deep_iff ..).mpr
      ⟨by omega, hu, hz, hv, hw, huz, hs, huw, add_comm v z ▸ hvz, hzw', hvw⟩, rfl⟩
  · exact ⟨![u,z,w,v], (deep_iff ..).mpr
      ⟨by omega, hu, hz, hw, hv, huz, huw, hs, hzw', add_comm v z ▸ hvz,
        add_comm v w ▸ hvw⟩, rfl⟩
  · exact ⟨![z,u,v,w], (deep_iff ..).mpr
      ⟨by omega, hz, hu, hv, hw, add_comm u z ▸ huz, add_comm v z ▸ hvz, hzw',
        hs, huw, hvw⟩, rfl⟩
  · exact ⟨![z,u,w,v], (deep_iff ..).mpr
      ⟨by omega, hz, hu, hw, hv, add_comm u z ▸ huz, hzw', add_comm v z ▸ hvz,
        huw, hs, add_comm v w ▸ hvw⟩, rfl⟩
  · exact ⟨![z,w,u,v], (deep_iff ..).mpr
      ⟨by omega, hz, hw, hu, hv, hzw', add_comm u z ▸ huz, add_comm v z ▸ hvz,
        add_comm u w ▸ huw, add_comm v w ▸ hvw, hs⟩, rfl⟩

theorem core_of_close (hm : 100000000 ≤ m) (hs : ∀ x ∈ s, level x = 6*(m:ℤ))
    (hb : Balanced s) (hc : 10^24 * (poly m 0 0 0 \ s).card ≤ m^3) : Core m s := by
  -- The estimate also holds for balanced sets spanning several levels.
  have _ := hs
  intro i x hu hv hs
  obtain ⟨y, hy, he⟩ := deep_completion hm i hu hv hs
  exact mem_image.mpr ⟨y, deep_mem hb hc hy, he⟩

end FCC.Holes

end CorePart


section EnvelopePart

namespace FCC
open Finset Holes Fit

/-- The nominal polytope with every facet relaxed by the same amount. -/
noncomputable def expanded (m u : ℕ) :=
  poly m (fun _ => u) (fun _ => u) (fun _ => u)

theorem expanded_count {m u : ℕ} (hm : 100 ≤ m) (hu : 100*u ≤ m) :
    ((expanded m u).card : ℝ) =
      16*(m:ℝ)^3+15*(m:ℝ)^2+6*(m:ℝ)+1+
      30*(m:ℝ)^2*u+ 18*(m:ℝ)*u^2+ 10*(u:ℝ)^3/3+ 18*(m:ℝ)*u+5*(u:ℝ)^2+11*(u:ℝ)/3 := by
  have hh {n : ℕ} : Small m (fun _ : Fin n => u) := by
    intro i
    rw [abs_of_nonneg (by positivity : 0 ≤ (u:ℤ))]
    omega
  rw [expanded, exact_population hm hh hh hh]
  simp [exactSize,reals,pairSum,oppositeSum,Fin.sum_univ_six]
  ring

theorem nominal_card {m : ℕ} (hm : 100 ≤ m) :
    ((poly m 0 0 0).card : ℝ) = 16*(m:ℝ)^3+15*(m:ℝ)^2+6*(m:ℝ)+1 := by
  simpa [expanded,show (fun _ : Fin 4 => (0:ℤ)) = 0 from rfl,
    show (fun _ : Fin 6 => (0:ℤ)) = 0 from rfl] using expanded_count (u := 0) hm (by omega)

private theorem numeric_close {m u : ℝ} (hm : 1 ≤ m) (hu : 0 ≤ u)
    (hu' : 10^28*(u+1) ≤ m) :
    10^24 * (15*m^2+6*m+1+30*m^2*u+18*m*u^2+10*u^3/3+18*m*u+5*u^2+11*u/3) ≤ m^3 := by
  have h := mul_le_mul_of_nonneg_right hu' (sq_nonneg m)
  have h₁ : m ≤ m^2 := by nlinarith
  have h₂ : u ≤ m := by linarith
  have h₃ : u^2 ≤ m^2 := by nlinarith
  linarith only [h,h₁,h₃,hm,h₂,mul_le_mul_of_nonneg_right h₃ hu,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m by linarith),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (show 0 ≤ m by linarith) hu),
    mul_nonneg (sq_nonneg m) hu]

theorem close_of_subset {k : ℕ} {s : Finset Site} {u : ℕ}
    (hm : 10^30 ≤ scale k) (hu : 10^30*u ≤ scale k)
    (hn : 16 * (scale k:ℝ)^3 ≤ s.card) (hs : s ⊆ expanded (scale k) u) :
    10^24 * (poly (scale k) 0 0 0 \ s).card ≤ (scale k)^3 := by
  have hm' : 1 ≤ (scale k:ℝ) := by exact_mod_cast (show 1 ≤ scale k by omega)
  have hs' : poly (scale k) 0 0 0 ⊆ expanded (scale k) u := by
    intro x hx
    rw [mem_all] at hx
    refine mem_all.mpr ⟨hx.1,?_,?_⟩
    · intro i
      have h := hx.2.1 i
      simp only [Pi.zero_apply] at h
      omega
    · intro j
      have h := hx.2.2 j
      simp only [Pi.zero_apply] at h
      omega
  have h := (card_le_card (sdiff_subset_sdiff hs' (Subset.refl s)))
  have hw : ((poly (scale k) 0 0 0 \ s).card:ℝ) + s.card ≤ (expanded (scale k) u).card := by
    exact_mod_cast (Nat.add_le_add_right h s.card).trans_eq (card_sdiff_add_card_eq_card hs)
  rw [expanded_count (by omega) (by omega)] at hw
  have hc := numeric_close (u := u) hm' (by positivity)
    (by exact_mod_cast (show 10^28*(u+1) ≤ scale k by omega))
  suffices (10:ℝ)^24 * (poly (scale k) 0 0 0 \ s).card ≤ (scale k:ℝ)^3 by exact_mod_cast this
  linarith only [hw,hn,hc,hm',sq_nonneg (scale k:ℝ)]

end FCC

end EnvelopePart


section GainPart

namespace FCC.Transport
open Finset

noncomputable def transportF (s t : Finset Site) (f : Site → ℤ) (L : ℝ) (z : ℤ) :=
  L * endpoint s t f z

theorem point_deficit {A : Axes} {s t : Finset Site} {x : Site} {L : ℝ}
    (hs : A.Regular s) (ht : A.Regular t) (ht' : t.Nonempty) (hx : x ∈ s)
    (hg : A.Good s t x) (hL : 0 ≤ L) (hp : 1 ≤ L^3 * (t.card / (s.card : ℝ))) :
    10^120 * dropAt (transportF s t A.a L) (A.a x) ≤
      1 + 10^240 * (L * A.gain s t x - 3) := by
  let a := rate s t A.a (A.a x)
  let b := rate (A.src2 s x) (A.tgt2 s t x) A.b (A.b x)
  let c := rate (A.src3 s x) (A.tgt3 s t x) A.c (A.c x)
  have hprod : 1 ≤ (L*a)*(L*b)*(L*c) := by
    have e : a*b*c = (t.card:ℝ) / s.card := A.rate_product hs ht ht' hx
    rw [← e] at hp
    linarith only [hp]
  have h := amgm_deficit (mul_nonneg hL (rate_nonneg _ _ _ _))
    (mul_nonneg hL (rate_nonneg _ _ _ _)) (mul_nonneg hL (rate_nonneg _ _ _ _)) hprod
  have h1 : a ≤ Axes.increment s t A.a (A.a x) := rate_le ht' hg.1
  have h2 : b ≤ Axes.increment (A.src2 s x) (A.tgt2 s t x) A.b (A.b x) :=
    rate_le (A.tgt2_nonempty ht' s x) hg.2.1
  have h3 : c ≤ Axes.increment (A.src3 s x) (A.tgt3 s t x) A.c (A.c x) :=
    rate_le (A.tgt3_nonempty ht' s x) hg.2.2
  have hu : dropAt (transportF s t A.a L) (A.a x) ≤ max 0 (1-L*a) := by
    unfold dropAt transportF
    rw [← mul_sub]
    exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left h1 hL) 1)
  have he : L*a + L*b + L*c ≤ L * A.gain s t x := by
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hL
  exact (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 10^120)).trans
    (h.trans (by linarith only [he]))

theorem total_deficit {A : Axes} {s t u : Finset Site} {L : ℝ}
    (hs : A.Regular s) (ht : A.Regular t) (ht' : t.Nonempty) (hu : u ⊆ s)
    (hg : ∀ x ∈ u, A.Good s t x) (hL : 0 ≤ L) (hp : 1 ≤ L^3 * (t.card / (s.card : ℝ))) :
    10^120 * (∑ x ∈ s, dropAt (transportF s t A.a L) (A.a x)) ≤
      u.card + 10^240 * (L * (∑ x ∈ u, A.gain s t x) - 3*u.card) +
      10^120 * ((s.card:ℝ)-u.card) := by
  let F := transportF s t A.a L
  let D := fun x => dropAt F (A.a x)
  have h₁ : 10^120 * (∑ x ∈ u, D x) ≤
      u.card + 10^240 * (L * (∑ x ∈ u, A.gain s t x) - 3*u.card) := by
    have e := sum_le_sum (s := u) (fun x hx => point_deficit hs ht ht' (hu hx) (hg x hx) hL hp)
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (u.card:ℝ) 3] at e
    exact e
  have h₂ : (∑ x ∈ s \ u, D x) ≤ (s.card:ℝ)-u.card := by
    have e (x : Site) (_hx : x ∈ s \ u) : D x ≤ 1 := by
      have hmono : Monotone F := (endpoint_mono ht' s A.a).const_mul hL
      exact max_le zero_le_one (sub_le_self _ (sub_nonneg.mpr (hmono (by omega))))
    have hh := sum_le_sum e
    rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at hh
    exact hh
  change 10^120 * (∑ x ∈ s, D x) ≤ _
  rw [← sum_sdiff hu]
  linarith only [h₁,h₂]

end FCC.Transport

end GainPart


