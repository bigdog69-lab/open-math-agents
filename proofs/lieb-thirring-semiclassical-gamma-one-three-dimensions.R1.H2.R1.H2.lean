import OMAReductions.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H2_R1

-- Proof by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Original problem formalized by @nlhoahiep.

/- Split each cell into shares x³ and y³ with x³+y³=1. The calibrated
prices of orbital i and its complement are then b x and b y. With
the 21/20 singleton assumption, the pointwise comparison

    3 x³ - 103 x³ y³ ≤ 3 (21 x⁵ + 20 y⁵ - 20)

bounds the loss on deletion. We first sum over cells for each orbital.
Then we sum over orbitals and use the strict failure again. This
improves the necessary average shared fraction from 3/103 to 1/21.
The construction includes cells of zero mass and zero volume. -/

namespace OrbitalDeletion

open OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1 OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H2_R1

/-- Cubes x³ and y³ split a unit of mass. -/
lemma share_poly {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^3+y^3=1) :
    3*x^3 - 103*x^3*y^3 ≤ 3*(21*x^5 + 20*y^5 - 20) := by
  have piece : ∀ a b : ℝ, 0 ≤ a → a^3+b^3=1 →
      3*a^3 - a^3*b^3*(3-a^3) ≤ 3*a^5 := by
    intro a b ha hab
    rw [show b^3 = 1-a^3 by linarith only [hab]]
    have p : 0 ≤ a^5*(a-1)^2*(a^2+2*a+3) := by positivity
    linarith only [p]
  have a := piece x y hx hs
  have b := piece y x hy (by rwa [add_comm])
  have c := congrArg (fun z : ℝ => x^3*y^3*z) hs
  have e : 0 ≤ x^6*y^3 := by positivity
  linarith only [a,b,c,e,hs]

lemma share_roots {m u : ℝ} (hm : 0 ≤ m) (h : m ≤ u) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^3 + y^3 = 1 ∧ x^3 = m/u ∧ u*x^3 = m := by
  have hu := hm.trans h
  have lo := div_nonneg hm hu
  have hi : m/u ≤ 1 := by
    rcases hu.eq_or_lt with he|hp
    · simp [← he]
    · exact (div_le_iff₀ hp).mpr (by simpa)
  obtain ⟨x,hx,ex⟩ := cell_cubic (d := 1) (w := 1) zero_lt_one zero_le_one lo (by simp)
  obtain ⟨y,hy,ey⟩ := cell_cubic (d := 1) (w := 1) zero_lt_one zero_le_one
    (sub_nonneg.mpr hi) (by simp)
  simp only [one_mul] at ex ey
  refine ⟨x,y,hx,hy,by linarith only [ex,ey],ex,?_⟩
  rw [ex]
  rcases hu.eq_or_lt with he|hp
  · rw [le_antisymm (h.trans_eq he.symm) hm]
    simp
  · exact mul_div_cancel₀ _ hp.ne'

/-- One orbital and its deletion, calibrated at the same cells. -/
lemma split_orbital {n : ℕ} {J : Finset ℝ} {w : ℝ → ℝ} {m : ℝ → Fin n → ℝ}
    {d : ℝ} {S : Finset (Fin n)} {b : ℝ → ℝ} {i : Fin n} (hi : i ∈ S)
    (hm : ∀ k ∈ J, ∀ j, 0 ≤ m k j)
    (hc : ∀ k ∈ J, w k*b k^3 = d*(∑ j ∈ S, m k j)) :
    ∃ x y : ℝ → ℝ, ∀ k ∈ J, 0 ≤ x k ∧ 0 ≤ y k ∧ x k^3 + y k^3 = 1 ∧
      x k^3 = m k i/(∑ j ∈ S, m k j) ∧
      w k*(b k*x k)^3 = d*m k i ∧
      w k*(b k*y k)^3 = d*(∑ j ∈ S.erase i, m k j) := by
  have hss := fun k (hk : k ∈ J) => share_roots (hm k hk i)
    (Finset.single_le_sum (f := m k) (fun j _ => hm k hk j) hi)
  choose! x y hx hy hs he ha using hss
  refine ⟨x,y,fun k hk => ⟨hx k hk,hy k hk,hs k hk,he k hk,?_,?_⟩⟩
  · rw [mul_pow, ← mul_assoc, hc k hk, mul_assoc, ha k hk]
  · rw [mul_pow, ← mul_assoc, hc k hk, mul_assoc]
    congr 1
    rw [show y k^3 = 1-x k^3 by linarith only [hs k hk],
      mul_sub, mul_one, ha k hk]
    exact sub_eq_of_eq_add (Finset.sum_erase_add S (m k) hi).symm

/-- The price lost on deletion controls the mass shared with the other
orbitals. The second inequality uses the square of the mass fraction. -/
lemma price_point {d w m b u x y : ℝ}
    (hw : 0 ≤ w) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x^3+y^3=1) (hf : x^3=m/u) (h : w*(b*x)^3=d*m) :
    d*(3*(b^2*m)-103*(b^2*m*(1-m/u))) ≤
      3*(21*(w*(b*x)^5)+20*(w*(b*y)^5)-20*(w*b^5)) ∧
    d*(b^2*m-b^2*m*(1-m/u)) ≤ w*(b*x)^5 := by
  have hq : d*(b^2*m) = w*b^5*x^3 := by
    calc
      _ = d*m*b^2 := by ring
      _ = _ := by rw [← h]; ring
  have hp : 0 ≤ w*b^5 := by positivity
  rw [← hf, show 1-x^3=y^3 by linarith only [hs]]
  constructor
  · have a := mul_le_mul_of_nonneg_left (share_poly hx hy hs) hp
    rw [mul_sub, mul_left_comm d 3, mul_left_comm d 103, ← mul_assoc d (b^2*m), hq]
    linarith only [a]
  · have h3 : x^3 ≤ 1^3 := by
      rw [one_pow]
      linarith only [hs,show 0 ≤ y^3 by positivity]
    have h1 : x ≤ 1 := le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num) h3
    calc
      _ = w*b^5*x^5*x := by
        rw [mul_sub, ← mul_assoc d (b^2*m), hq, show y^3=1-x^3 by linarith only [hs]]
        ring
      _ ≤ w*b^5*x^5 := mul_le_of_le_one_right (by positivity) h1
      _ = _ := by rw [mul_pow, mul_assoc]

/-- Combine the two prices before summing over orbitals. -/
lemma one_orbital {n : ℕ} (J : Finset ℝ) (w : ℝ → ℝ) (m : ℝ → Fin n → ℝ)
    (T : Fin n → ℝ) (d : ℝ) (S : Finset (Fin n)) (b : ℝ → ℝ)
    (hd : 0 < d) (hw : ∀ k ∈ J, 0 ≤ w k) (hm : ∀ k ∈ J, ∀ i, 0 ≤ m k i)
    (hb : ∀ k ∈ J, 0 ≤ b k) (hc : ∀ k ∈ J, w k*b k^3 = d*(∑ i ∈ S, m k i))
    (i : Fin n) (hi : i ∈ S)
    (single : ∀ a : ℝ → ℝ, (∀ k ∈ J, 0 ≤ a k) →
      (∀ k ∈ J, w k*a k^3 = d*m k i) →
      21*(3*(∑ k ∈ J, w k*a k^5)) ≤ 20*(5*d*T i))
    (rest : ∀ c : ℝ → ℝ, (∀ k ∈ J, 0 ≤ c k) →
      (∀ k ∈ J, w k*c k^3 = d*(∑ j ∈ S.erase i, m k j)) →
      3*(∑ k ∈ J, w k*c k^5) ≤ 5*d*∑ j ∈ S.erase i, T j)
    (fail : 5*d*(∑ j ∈ S, T j) < 3*(∑ k ∈ J, w k*b k^5)) :
    3*(∑ k ∈ J, b k^2*m k i) <
      103*(∑ k ∈ J, b k^2*m k i*(1-m k i/(∑ j ∈ S, m k j))) ∧
    63*d*((∑ k ∈ J, b k^2*m k i) -
      (∑ k ∈ J, b k^2*m k i*(1-m k i/(∑ j ∈ S, m k j)))) ≤ 20*(5*d*T i) := by
  obtain ⟨x,y,h⟩ := split_orbital hi hm hc
  have sa := single (fun k => b k*x k)
    (fun k hk => mul_nonneg (hb k hk) (h k hk).1) (fun k hk => (h k hk).2.2.2.2.1)
  have sc := rest (fun k => b k*y k)
    (fun k hk => mul_nonneg (hb k hk) (h k hk).2.1) (fun k hk => (h k hk).2.2.2.2.2)
  rw [← Finset.sum_erase_add S T hi, mul_add] at fail
  have pt := fun k (hk : k ∈ J) => price_point (hw k hk) (hb k hk)
    (h k hk).1 (h k hk).2.1 (h k hk).2.2.1 (h k hk).2.2.2.1 (h k hk).2.2.2.2.1
  constructor
  · have hp := Finset.sum_le_sum (s := J) fun k hk => (pt k hk).1
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hp
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [hp,sa,sc,fail]
  · have hp := Finset.sum_le_sum (s := J) fun k hk => (pt k hk).2
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hp
    linarith only [hp,sa]

theorem spread : OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H2_R1.H2 := by
  intro n J w m T d S b hd hw hm hb hc single rest fail
  have z := fun i (hi : i ∈ S) => one_orbital J w m T d S b hd hw hm hb hc
    i hi (single i hi) (rest i hi) fail
  refine ⟨fun i hi => (z i hi).1, ?_⟩
  have hp := Finset.sum_le_sum (s := S) fun i hi => (z i hi).2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hp
  have eq : (∑ k ∈ J, w k*b k^5) = d*(∑ i ∈ S, ∑ k ∈ J, b k^2*m k i) := by
    rw [Finset.sum_comm (s := S), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_sum]
    calc
      _ = b k^2*(w k*b k^3) := by ring
      _ = _ := by rw [hc k hk]; ring
  rw [eq] at fail
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hp,fail]

end OrbitalDeletion

theorem OMA.solution : OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H2_R1.H2 :=
  OrbitalDeletion.spread
