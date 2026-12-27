import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1
-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8259ec092c35fed91c64e17534becb7416e26e5c/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean (via LTS Wiki)
-- Credit: @sturdy4days for the original single-frequency argument through twelve and its Lean machinery.

/-!
# The thirteen-particle shell and the remaining orders

A rounded, centred regular icosahedron gives the trial score in H1.
H2 uses only that score and vanishing first variation. Its proof combines
two spherical frequencies, 3 and 39/10, with separate shifted charges.
The shell is special here because its score is high relative to the number
of sites. H1 and H2 together give strict separation for optimal clusters
of order thirteen. H3 asks for a better competitor at all larger orders
whenever a stationary cluster contains a short pair.
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R2
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open scoped RealInnerProductSpace

/-- A trial configuration suffices. No optimality of the trial is required. -/
def H1 : Prop :=
  ∀ x : Fin 13 → EuclideanSpace ℝ (Fin 3), IsOptimal x → 4432/100 ≤ -4 * energy x

/-- A quantitative exclusion for stationary clusters, including ones
that need not be global minima. -/
def H2 : Prop :=
  ∀ x : Fin 13 → EuclideanSpace ℝ (Fin 3), Function.Injective x →
    (∀ u : Fin 13 → EuclideanSpace ℝ (Fin 3),
      (∑ i, ∑ j ∈ Finset.Ioi i,
        (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0) →
    4432/100 ≤ -4 * energy x →
    ∀ i j : Fin 13, i ≠ j → 1 < dist (x i) (x j)

/-- Larger orders. A competitor can depend on the entire configuration. -/
def H3 : Prop :=
  ∀ n : ℕ, 14 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective x →
    (∀ u : Fin n → EuclideanSpace ℝ (Fin 3),
      (∑ i, ∑ j ∈ Finset.Ioi i,
        (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0) →
    (∃ i j : Fin n, i ≠ j ∧ dist (x i) (x j) < 1) →
    ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y < energy x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/proofs/lennard-jones-cluster-minimal-pair-distance.R2.H1.lean (via LTS Wiki)
-- Credit: @bigdog69-lab
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L79-L165
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371363
-- uses note #3163129
open Filter Topology
/-- Derivative of one interaction under arbitrary velocities at both endpoints.
Computing with the squared distance avoids differentiating the square root. -/
theorem pair_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b u v : E) (hab : a ≠ b) :
    HasDerivAt (fun t : ℝ => pairEnergy (dist (a + t • u) (b + t • v)))
      (6 * ((dist a b ^ 6 - 2) * ⟪a - b, u - v⟫ / dist a b ^ 14)) 0 := by
  have hr : 0 < dist a b := dist_pos.mpr hab
  have hdiff : HasDerivAt (fun t : ℝ => a - b + t • (u - v)) (u - v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u - v)).const_add (a - b)
  let s := fun t : ℝ => dist (a + t • u) (b + t • v) ^ 2
  have hs : HasDerivAt s (2 * ⟪a - b, u - v⟫) 0 := by
    simpa only [s, dist_eq_norm, add_sub_add_comm, ← smul_sub, zero_smul, add_zero] using hdiff.norm_sq
  have hz : s 0 = dist a b ^ 2 := by simp only [s, zero_smul, add_zero]
  have hp : 0 < s 0 := hz.symm ▸ pow_pos hr 2
  have h6 := (hs.fun_pow 6).fun_inv (pow_pos hp _).ne'
  have h3 := (hs.fun_pow 3).fun_inv (pow_pos hp _).ne'
  have h := h6.sub h3
  have hfunc : (fun t : ℝ => pairEnergy (dist (a + t • u) (b + t • v))) =
      fun t => (s t ^ 6)⁻¹ - (s t ^ 3)⁻¹ := by
    funext t
    simp only [s, pairEnergy, ← pow_mul]
  rw [hfunc]
  convert h using 1 <;> try rfl
  rw [hz]
  norm_num
  field_simp
  ring

/-- For finitely many distinct sites, assigning any velocities keeps
the sites distinct on some open time interval about zero. -/
theorem injective_near_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x u : Fin N → E)
    (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun i => x i + t • u i) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≠ j → x i + t • u i ≠ x j + t • u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hc : ContinuousAt (fun t : ℝ => (x i + t • u i) - (x j + t • u j)) 0 := by
      fun_prop
    have h0 : (x i + (0 : ℝ) • u i) - (x j + (0 : ℝ) • u j) ≠ 0 := by
      simpa only [zero_smul, add_zero, sub_ne_zero] using hx.ne hij
    filter_upwards [hc.eventually_ne h0] with t ht _
    exact sub_ne_zero.mp ht
  filter_upwards [he] with t ht
  intro i j h
  exact Classical.byContradiction fun hne => ht i j hne h

/-- The first variation vanishes for every velocity field. -/
theorem directional_force {N : ℕ} (x u : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
      (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0 := by
  let f := fun t : ℝ => energy (fun i => x i + t • u i)
  have hl : IsLocalMin f 0 := by
    filter_upwards [injective_near_zero x u hx.1] with t ht
    simpa only [f, zero_smul, add_zero] using hx.2 _ ht
  have hd : HasDerivAt f
      (6 * ∑ i, ∑ j ∈ Finset.Ioi i,
        (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) 0 := by
    simp only [f, energy, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
    exact pair_deriv _ _ _ _ (hx.1.ne (Finset.mem_Ioi.mp hj).ne)
  exact (mul_eq_zero.mp (hl.hasDerivAt_eq_zero hd)).resolve_left (by norm_num)

theorem main : H1 → H2 → H3 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R1.H2 := by
  intro htrial h13 hmore n hn x hx i j hij
  rcases eq_or_lt_of_le hn with e | h
  · subst n
    exact (h13 x hx.1 (fun u => directional_force x u hx) (htrial x hx) i j hij).le
  · by_contra! hshort
    obtain ⟨y,hy,hlt⟩ := hmore n h x hx.1 (fun u => directional_force x u hx)
      ⟨i,j,hij,hshort⟩
    exact (not_lt_of_ge (hx.2 y hy)) hlt

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R2
