import OMAStatements.S_lennard_jones_cluster_minimal_pair_distance

-- Credit: @bigdog69-lab
/-!
A closest-pair cut for Kiessling and Wales, arXiv 2511.15008, equation (12).

For fixed i and j, z is the signed coordinate along the line from i to j,
measured from their midpoint. Translate the positive side of this plane
in the positive direction. A crossing pair at distance r contributes
6 (r^6 - 2) (z b - z a) / r^14 to the first variation.
R sums these terms divided by six, omitting the chosen pair.
The force equation for that pair is R d^13 = 2 - d^6.

For a cut with m and n particles on the two sides, F(r) = (r^6 - 2) / r^13
peaks below 1/10 at r^6 = 26/7. At most eleven other pairs cross for N ≤ 7.
If d is minimal and a crossing pair shares one endpoint with the chosen
pair, its direction cosine t satisfies 2drt ≤ r² by the cosine law.
Thus d F(r) t ≤ 1/16 since r F(r)/2 = 1/16 - (r^(-6) - 1/4)^2
when F is positive, and t is nonnegative. There are N - 2 such pairs.
The remaining (m - 1)(n - 1) terms are bounded by 1/10 each, at most
six terms for N ≤ 7. Hence R ≤ 5/(16·0.99) + 6/10 < 249/250 when d ≥ 0.99.
The estimate and the first variation are separate proof obligations.
For larger clusters the comparison step may use all pair cuts.
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R2
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open scoped BigOperators
open Classical

private theorem incompatible {d R : ℝ} (hd : 0 ≤ d) (hs : d < 1)
    (balance : R * d ^ 13 = 2 - d ^ 6)
    (bound : R ≤ 11/10 ∧ (99/100 ≤ d → R ≤ 249/250)) : False := by
  have h6 : d ^ 6 ≤ 1 := by simpa using pow_le_pow_left₀ hd hs.le 6
  have hlow : 1 ≤ R * d ^ 13 := by linarith only [balance, h6]
  rcases le_or_gt (99/100 : ℝ) d with h | h
  · have hu : d ^ 13 ≤ 1 := by simpa using pow_le_pow_left₀ hd hs.le 13
    have hb : R * d ^ 13 ≤ 249/250 * 1 :=
      mul_le_mul (bound.2 h) hu (pow_nonneg hd 13) (by norm_num)
    exact (not_lt_of_ge hlow) (lt_of_le_of_lt hb (by norm_num))
  · have hu := pow_le_pow_left₀ hd h.le 13
    have hb : R * d ^ 13 ≤ 11/10 * (99/100 : ℝ) ^ 13 :=
      mul_le_mul bound.1 hu (pow_nonneg hd 13) (by norm_num)
    exact (not_lt_of_ge hlow) (lt_of_le_of_lt hb (by norm_num))

/-- Stationarity under the translations across each bisecting plane. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ i j : Fin N, i ≠ j →
      let d := dist (x i) (x j)
      let z := fun a : Fin N => (dist (x i) (x a) ^ 2 - dist (x j) (x a) ^ 2) / (2 * d)
      let R := ∑ a : Fin N, ∑ b : Fin N,
        if z a ≤ 0 ∧ 0 < z b ∧ (a ≠ i ∨ b ≠ j) then
          let r := dist (x a) (x b)
          (r ^ 6 - 2) * (z b - z a) / r ^ 14
        else 0
      R * d ^ 13 = 2 - d ^ 6

/-- A purely geometric estimate, with no assumption of stationarity. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → N ≤ 7 → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
    Function.Injective x → ∀ i j : Fin N, i ≠ j →
    (∀ a b : Fin N, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) →
    let d := dist (x i) (x j)
    let z := fun a : Fin N => (dist (x i) (x a) ^ 2 - dist (x j) (x a) ^ 2) / (2 * d)
    let R := ∑ a : Fin N, ∑ b : Fin N,
      if z a ≤ 0 ∧ 0 < z b ∧ (a ≠ i ∨ b ≠ j) then
        let r := dist (x a) (x b)
        (r ^ 6 - 2) * (z b - z a) / r ^ 14
      else 0
    R ≤ 11/10 ∧ (99/100 ≤ d → R ≤ 249/250)

/-- Seek an energy-decreasing competitor only for the larger configurations
passing every cut test and having a pair below the required distance. -/
def H3 : Prop :=
  ∀ N : ℕ, 8 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
    Function.Injective x →
    (∀ i j : Fin N, i ≠ j →
        let d := dist (x i) (x j)
        let z := fun a : Fin N => (dist (x i) (x a) ^ 2 - dist (x j) (x a) ^ 2) / (2 * d)
        let R := ∑ a : Fin N, ∑ b : Fin N,
          if z a ≤ 0 ∧ 0 < z b ∧ (a ≠ i ∨ b ≠ j) then
            let r := dist (x a) (x b)
            (r ^ 6 - 2) * (z b - z a) / r ^ 14
          else 0
        R * d ^ 13 = 2 - d ^ 6) →
    (∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < 1) →
    ∃ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y < energy x

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_lennard_jones_cluster_minimal_pair_distance.main := by
  intro balance bound improve N hn x hx i j hij
  apply Classical.byContradiction
  intro h
  have hs : dist (x i) (x j) < 1 := lt_of_not_ge h
  have hb := balance N hn x hx
  rcases le_or_gt 8 N with hl | hl
  · obtain ⟨y, hy, hlt⟩ := improve N hl x hx.1 hb ⟨i, j, hij, hs⟩
    exact (not_lt_of_ge (hx.2 y hy)) hlt
  · let P := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
    have hmem : (i, j) ∈ P := by simp [P, hij]
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image P
      (fun q => dist (x q.1) (x q.2)) ⟨(i, j), hmem⟩
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hsmall : dist (x p.1) (x p.2) < 1 := lt_of_le_of_lt (hmin (i, j) hmem) hs
    have hnear : ∀ a b : Fin N, a ≠ b → dist (x p.1) (x p.2) ≤ dist (x a) (x b) := by
      intro a b hab
      exact hmin (a, b) (by simp [P, hab])
    have hcap := bound N hn (by omega) x hx.1 p.1 p.2 hpne hnear
    exact incompatible dist_nonneg hsmall (hb p.1 p.2 hpne) hcap

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R2
