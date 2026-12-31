import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Collisions of quadratic transmission profiles

The graph argument in Tubes.pdf constructs profiles with these coefficients.
This file verifies the integer collision argument for abstract profiles.
-/

namespace Tube

open Finset

def profile (m b c z : ℤ) := m*z*z + b*z + c

def reverseSeparate {n : ℕ} (m b : ℤ) (c : Fin n → ℤ) : Prop :=
  ∀ (i j : Fin n) (z : ℤ), profile m b (c i) z = profile m b (c j) (-z) → i = j

def parallelSeparate {n k : ℕ} (m b b' : ℤ) (c : Fin n → ℤ) (e : Fin k → ℤ) : Prop :=
  ∀ (i : Fin n) (j : Fin k) (z : ℤ), profile m b (c i) z ≠ profile m b' (e j) z

private def band (d : ℕ) : Finset ℤ := (range d).image (fun i : ℕ => (i : ℤ))

private theorem bandSize (d : ℕ) : (band d).card = d := by
  unfold band
  rw [card_image_of_injective _ (by intro a b h; exact Int.ofNat_inj.mp h), card_range]

private theorem inside (d : ℕ) (hd : 0 < d) (a : ℤ) : a % (d : ℤ) ∈ band d := by
  have p : 0 < (d : ℤ) := by omega
  have p1 := Int.emod_nonneg a p.ne'
  have p2 := Int.emod_lt_of_pos a p
  apply mem_image.mpr
  exact ⟨(a % (d : ℤ)).toNat, mem_range.mpr (by omega), by omega⟩

private def residues {n : ℕ} (d : ℕ) (c : Fin n → ℤ) : Finset ℤ :=
  univ.image (fun i => c i % (d : ℤ))

private theorem within {n : ℕ} (d : ℕ) (hd : 0 < d) (c : Fin n → ℤ) :
    residues d c ⊆ band d := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  exact inside d hd _

private theorem sameMod {n : ℕ} {c : Fin n → ℤ} {m b : ℤ}
    (hs : reverseSeparate m b c) :
    Function.Injective (fun i => c i % (2*b)) := by
  intro i j h
  change c i % (2*b) = c j % (2*b) at h
  exact hs i j (c j / (2*b) - c i / (2*b)) (by
    unfold profile
    linear_combination h - Int.emod_add_ediv_mul (c i) (2*b) +
      Int.emod_add_ediv_mul (c j) (2*b))

private theorem crossMod {n k : ℕ} {c : Fin n → ℤ} {e : Fin k → ℤ} {m b b' : ℤ}
    (hs : parallelSeparate m b b' c e) (i : Fin n) (j : Fin k) :
    c i % (b'-b) ≠ e j % (b'-b) := by
  intro h
  exact hs i j (c i / (b'-b) - e j / (b'-b)) (by
    unfold profile
    linear_combination h - Int.emod_add_ediv_mul (c i) (b'-b) +
      Int.emod_add_ediv_mul (e j) (b'-b))

private theorem small {n : ℕ} {c : Fin n → ℤ} {m : ℤ} {b : ℕ}
    (hb : 0 < b) (hs : reverseSeparate m b c) : n ≤ 2*b := by
  have h := card_le_card (within (2*b) (by omega) c)
  have inj : Function.Injective (fun i => c i % ((2*b : ℕ) : ℤ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sameMod hs
  rw [bandSize, residues, card_image_of_injective _ inj, card_univ, Fintype.card_fin] at h
  exact h

private theorem splitRem (d k x : ℤ) :
    x % (d*k) = (x % d + x / d % k * d) % (d*k) := by
  have t : x % d + x / d % k * d + (x / d / k) * (d*k) = x := by
    linear_combination Int.emod_add_ediv_mul x d + d * Int.emod_add_ediv_mul (x/d) k
  conv => lhs; arg 1; rw [← t]
  rw [Int.add_mul_emod_self_right]

private theorem capacity {n : ℕ} {c : Fin n → ℤ} {m : ℤ} {b d k : ℕ}
    (hs : reverseSeparate m b c) (_hd : 0 < d) (hk : 0 < k) (h : 2*b=d*k) :
    n ≤ (residues d c).card * k := by
  let code (i : Fin n) := (c i % (d : ℤ), c i / (d : ℤ) % (k : ℤ))
  have hi : Function.Injective code := by
    intro i j hij
    have a : c i % (d : ℤ) = c j % (d : ℤ) := congrArg Prod.fst hij
    have v : c i / (d : ℤ) % (k : ℤ) = c j / (d : ℤ) % (k : ℤ) := congrArg Prod.snd hij
    apply sameMod hs
    have hh : 2*(b : ℤ) = (d : ℤ)*k := by exact_mod_cast h
    change c i % (2*(b : ℤ)) = c j % (2*(b : ℤ))
    rw [hh, splitRem _ _ (c i), splitRem _ _ (c j), a, v]
  have sub : univ.image code ⊆ residues d c ×ˢ band k := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,inside k hk _⟩
  have z := card_le_card sub
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, card_product, bandSize] at z
  exact z

private theorem splitSize {n k : ℕ} {c : Fin n → ℤ} {e : Fin k → ℤ}
    {m : ℤ} {b b' d : ℕ} (hs : parallelSeparate m b b' c e)
    (hd : 0 < d) (eqn : b' = b + d) :
    (residues d c).card + (residues d e).card ≤ d := by
  have apart : Disjoint (residues d c) (residues d e) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    have z := crossMod hs i j
    rw [show (b' : ℤ) - b = d by omega] at z
    exact z hj.symm
  have sub : residues d c ∪ residues d e ⊆ band d :=
    union_subset (within d hd c) (within d hd e)
  have z := card_le_card sub
  rw [card_union_of_disjoint apart, bandSize] at z
  exact z

/-- Distinct reflected profiles at a common slope require two residue
classes per unit of slope. -/
theorem thin_slope {n b : ℕ} {m : ℤ} {c : Fin n → ℤ} (hb : 0 < b)
    (lt : 2*b < n) (hs : reverseSeparate m b c) : False := by
  exact Nat.not_le.mpr lt (small hb hs)

/-- At the half-period phase, compare the two groups of slopes ±h after reversing
the negatively oriented ones. A single profile of slope 3h suffices. -/
theorem half_period {h : ℕ} {m : ℤ} {c : Fin (2*h) → ℤ} {e : Fin 1 → ℤ}
    (hh : 0 < h) (hs : reverseSeparate m h c)
    (hp : parallelSeparate m h ((3*h : ℕ) : ℤ) c e) : False := by
  have hc := capacity (d := 2*h) (k := 1) hs (by omega) (by decide) (by omega)
  have he := splitSize (d := 2*h) hp (by omega) (by omega)
  have pos : 0 < (residues (2*h) e).card := card_pos.mpr
    ⟨e 0 % ((2*h : ℕ) : ℤ), mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  omega

/-- Suppose h = (s+1)v and b = sv. Then h-b divides h. Two groups of h
profiles with slopes b and b+2v cannot avoid both kinds of collision. -/
theorem divisor {s v h b b' : ℕ} {m : ℤ} {c e : Fin h → ℤ}
    (hs : 0 < s) (hv : 0 < v)
    (hh : h = (s+1)*v) (hb : b = s*v) (hb' : b' = (s+2)*v)
    (ha : reverseSeparate m b c) (hz : reverseSeparate m b' e)
    (hp : parallelSeparate m b b' c e) : False := by
  let A := (residues (2*v) c).card
  let B := (residues (2*v) e).card
  have x : h ≤ A*s :=
    capacity ha (by omega) hs (by rw [hb]; ring)
  have y : h ≤ B*(s+2) :=
    capacity hz (by omega) (by omega) (by rw [hb']; ring)
  have w : A+B ≤ 2*v := splitSize hp (by omega) (by rw [hb,hb']; ring)
  have bound : h*(s+2) + h*s ≤ (2*v)*(s*(s+2)) := by
    calc
      _ ≤ A*s*(s+2) + B*(s+2)*s := Nat.add_le_add (Nat.mul_le_mul_right _ x) (Nat.mul_le_mul_right _ y)
      _ = (A+B)*(s*(s+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ w
  rw [hh] at bound
  nlinarith

/-- Vertical-edge differences increasing by 2m give a quadratic profile,
in both directions on the integer line. -/
theorem quadratic (m b c : ℤ) (T : ℤ → ℤ) (zero : T 0 = c)
    (diff : ∀ j : ℤ, T (j+1) - T j = m * (2*j+1) + b) (j : ℤ) :
    T j = profile m b c j := by
  induction j using Int.induction_on with
  | zero => rw [zero]; unfold profile; ring
  | succ n ih =>
    unfold profile at *
    linear_combination diff n + ih
  | pred n ih =>
    unfold profile at *
    have a := diff (-↑n-1)
    rw [show -(n : ℤ)-1+1 = -↑n by omega] at a
    linear_combination ih - a

/-- All the small multiplicities in the note pass the divisibility test
whenever the short-slope or half-period test does not already apply. -/
theorem small_multiplicity {h b : ℕ} (hh : h ≤ 4 ∨ h = 6 ∨ h = 8 ∨ h = 12)
    (be : 2 ∣ (h-b)) (bh : b < h) (nh : h ≤ 2*b) :
    ∃ s : ℕ, 0 < s ∧ b = s * (h - b) := by
  have hdis : b = 1 * (h - b) ∨ b = 2 * (h - b) ∨ b = 3 * (h - b) ∨
      b = 5 * (h - b) := by omega
  rcases hdis with e|e|e|e
  · exact ⟨1, by decide, e⟩
  · exact ⟨2, by decide, e⟩
  · exact ⟨3, by decide, e⟩
  · exact ⟨5, by decide, e⟩

theorem phase_zero (m c : ℤ) : profile m 0 c (-1) = profile m 0 c 1 := by
  unfold profile
  ring

theorem phase_axis (m c : ℤ) : profile m m c (-1) = profile m m c 0 := by
  unfold profile
  ring

#print axioms phase_zero
#print axioms phase_axis
#print axioms small_multiplicity
#print axioms quadratic
#print axioms thin_slope
#print axioms half_period
#print axioms divisor

end Tube
