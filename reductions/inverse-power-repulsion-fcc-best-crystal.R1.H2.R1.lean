import OMAReductions.R_inverse_power_repulsion_fcc_best_crystal_R1

-- Reduction by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Statement contributed by @nlhoahiep. Parent reduction by @remuonageru.
-- See Blanc and Lewin, arXiv:1504.01153, section 2.4 and equation (28).

/- A finite free-boundary test for crystallization.

Use a half-open cube of side k and mesh 1/k. For each fixed k, the
test ranges over subsets of k^3 points out of k^6 possible sites.
Only interactions inside this cube enter the lower bound. We need this
bound along some sufficiently divisible sizes for each reference sum.
No minimization over shapes of cells, boundary images or translations
of an infinite lattice occurs in H2.

H1 is the independent counting problem for a rational periodic set.
Each orbit contributes exactly c sites, counted by an integer index.
Consequently discarding boundary interactions weights all central
sites equally. Combining the two estimates and exhausting the reference
crystal proves the finite comparison requested in the parent step. -/

open OMA.S_inverse_power_repulsion_fcc_best_crystal
open Matrix

namespace OMA.R_inverse_power_repulsion_fcc_best_crystal_R1_H2_R1

/-- Each rational translate contributes the same number of sites in
every sufficiently divisible half-open cube, all on the reciprocal grid. -/
def H1 : Prop :=
  ∀ (m : ℕ) (B : Matrix (Fin 3) (Fin 3) ℚ) (w : Fin m → Fin 3 → ℚ),
    let g := B.map (Rat.cast : ℚ → ℝ)
    let x := fun i j => (w i j : ℝ)
    2 ≤ m → g.det ≠ 0 → (m : ℝ) / |g.det| = 1 →
    ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, 0 < k → D ∣ k →
      ∃ c : ℕ, 0 < c ∧ m * c = k ^ 3 ∧
      ∃ t : Fin m → Fin c → Fin 3 → ℤ, (∀ i, Function.Injective (t i)) ∧
        ∀ i r a, ∃ u : ℕ, u < k ^ 2 ∧
          (x i + latticePoint g (t i r)) a = (u : ℝ) / k

/-- Free clusters in a finite grid. There are no boundary images, variable
period matrices, or infinite sums in this lower-bound problem. -/
def H2 : Prop :=
  ∀ (a : ℚ), 3 < a → ∀ N D : ℕ, 0 < D →
    ∃ k : ℕ, 0 < k ∧ D ∣ k ∧
      ∀ y : Fin (k ^ 3) → Fin 3 → ℝ, Function.Injective y →
      (∀ i j, ∃ u : ℕ, u < k ^ 2 ∧ y i j = (u : ℝ) / k) →
      let P := Finset.Icc (fun _ : Fin 3 => -(N : ℤ)) (fun _ => (N : ℤ))
      (k : ℝ) ^ 3 * (∑ v ∈ P, if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
        else len (fun j => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v j : ℝ)) ^ (-(a : ℝ))) ≤
      ∑ i, ∑ j, if y j = y i then 0 else len (y i - y j) ^ (-(a : ℝ))

lemma shift_diff (g : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℤ) :
    latticePoint g (u - v) = latticePoint g u - latticePoint g v := by
  simp [latticePoint]
  exact Matrix.mulVec_sub g (fun i => (u i : ℝ)) (fun i => (v i : ℝ))

lemma sites_inj {m c : ℕ} {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.det ≠ 0)
    {x : Fin m → Fin 3 → ℝ}
    (hx : ∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v)
    {t : Fin m → Fin c → Fin 3 → ℤ} (ht : ∀ i, Function.Injective (t i)) :
    Function.Injective (fun u : Fin m × Fin c => x u.1 + latticePoint g (t u.1 u.2)) := by
  rintro ⟨i,r⟩ ⟨j,p⟩ h
  dsimp only at h
  have hij : i = j := by
    by_contra hne
    refine hx i j hne (t j p - t i r) ?_
    rw [shift_diff, ← add_sub_assoc, ← h, add_sub_cancel_right]
  subst j
  have h0 := add_left_cancel h
  have h1 : (fun a => (t i r a : ℝ)) = fun a => (t i p a : ℝ) :=
    Matrix.mulVec_injective_of_det_ne_zero hg h0
  have h2 : t i r = t i p := by
    funext a
    exact_mod_cast congrFun h1 a
  rw [ht i h2]

/-- Discard every interaction leaving a finite piece of the periodic set.
The change of variables subtracts the lattice index of the central site. -/
lemma free_sum_le {m c : ℕ} {s : ℝ} (hs : 3 < s)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.det ≠ 0) (x : Fin m → Fin 3 → ℝ)
    {t : Fin m → Fin c → Fin 3 → ℤ} (ht : ∀ i, Function.Injective (t i)) :
    let y := fun u : Fin m × Fin c => x u.1 + latticePoint g (t u.1 u.2)
    (∑ u, ∑ v, if y v = y u then 0 else len (y u - y v) ^ (-s)) ≤
    (c : ℝ) * ∑ i, ∑' q : Fin m × (Fin 3 → ℤ),
      if x q.1 + latticePoint g q.2 = x i then 0
      else len (x i - (x q.1 + latticePoint g q.2)) ^ (-s) := by
  classical
  intro y
  let f (i : Fin m) (q : Fin m × (Fin 3 → ℤ)) :=
    if x q.1 + latticePoint g q.2 = x i then (0 : ℝ)
    else len (x i - (x q.1 + latticePoint g q.2)) ^ (-s)
  have per (u : Fin m × Fin c) :
      (∑ v, if y v = y u then 0 else len (y u - y v) ^ (-s)) ≤
        ∑' q, f u.1 q := by
    let a := t u.1 u.2
    let p := fun v : Fin m × Fin c => (v.1, t v.1 v.2 - a)
    have hp : Function.Injective p := by
      rintro ⟨i,r⟩ ⟨j,b⟩ h
      have eq := congrArg Prod.fst h
      change i = j at eq
      subst j
      have ht' : t i r - a = t i b - a := congrArg Prod.snd h
      rw [ht i (sub_left_inj.mp ht')]
    have hf : Summable (f u.1) := OMA.R_inverse_power_repulsion_fcc_best_crystal_R1.summable_site hs g hg x u.1
    apply le_trans _ (hf.sum_le_tsum (Finset.univ.image p) (fun q _ => ?_))
    · rw [Finset.sum_image hp.injOn]
      apply le_of_eq
      refine Finset.sum_congr rfl fun v _ => ?_
      have e : y v = y u ↔ x v.1 + latticePoint g (t v.1 v.2 - a) = x u.1 := by
        rw [shift_diff, ← add_sub_assoc, sub_eq_iff_eq_add]
      have d : y u - y v = x u.1 - (x v.1 + latticePoint g (t v.1 v.2 - a)) := by
        rw [shift_diff]
        change x u.1 + latticePoint g a - (x v.1 + latticePoint g (t v.1 v.2)) = _
        abel
      simp only [f, p, e, d]
    · simp only [f]
      split
      · exact le_rfl
      · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  refine le_trans (Finset.sum_le_sum fun u _ => per u) ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp [f])

open Filter

/-- The partial sums of the reference crystal exhaust its energy.
Use the cofinality argument of the parent reduction by @remuonageru. -/
lemma cube_limit :
    Tendsto (fun N : ℕ => Finset.Icc (fun _ : Fin 3 => -(N : ℤ)) (fun _ => (N : ℤ)))
      atTop atTop := by
  refine tendsto_atTop.mpr fun P => ?_
  change ∀ᶠ n : ℕ in atTop, ∀ z ∈ P,
    z ∈ Finset.Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ))
  refine (eventually_all_finset P).mpr fun z _ => ?_
  have h : ∀ᶠ n : ℕ in atTop, ∀ j, (z j).natAbs ≤ n :=
    eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [h] with n hn
  exact Finset.mem_Icc.mpr ⟨fun j => show -(n : ℤ) ≤ z j by have := hn j; omega,
    fun j => show z j ≤ (n : ℤ) by have := hn j; omega⟩

theorem main : H1 → H2 → OMA.R_inverse_power_repulsion_fcc_best_crystal_R1.H2 := by
  classical
  intro hgrid hfree a ha m B w g x hm hg hx hd
  have hs : 3 < (a : ℝ) := by exact_mod_cast ha
  refine (OMA.R_inverse_power_repulsion_fcc_best_crystal_R1.finite_iff hs g hg x).mp ?_
  apply le_of_tendsto' ((OMA.R_inverse_power_repulsion_fcc_best_crystal_R1.summable_fcc hs).hasSum.comp cube_limit)
  intro N
  let P := Finset.Icc (fun _ : Fin 3 => -(N : ℤ)) (fun _ => (N : ℤ))
  let E : ℝ := ∑ v ∈ P, if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
    else len (fun j => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v j : ℝ)) ^ (-(a : ℝ))
  obtain ⟨D, hD, grid⟩ := hgrid m B w hm hg hd
  obtain ⟨k, hk, hdvd, hbound⟩ := hfree a ha N D hD
  obtain ⟨c, hc, hmc, t, ht, hu⟩ := grid k hk hdvd
  let e : Fin (k ^ 3) ≃ Fin m × Fin c :=
    Fintype.equivOfCardEq (by simp [hmc])
  let z (u : Fin m × Fin c) := x u.1 + latticePoint g (t u.1 u.2)
  have hz : Function.Injective z := sites_inj hg hx ht
  have h := hbound (z ∘ e) (hz.comp e.injective) (fun i r => hu (e i).1 (e i).2 r)
  let W (u v : Fin m × Fin c) := if z v = z u then 0 else len (z u - z v) ^ (-(a : ℝ))
  change (k : ℝ) ^ 3 * E ≤ ∑ i, ∑ j, W (e i) (e j) at h
  have hsum : (∑ i, ∑ j, W (e i) (e j)) = ∑ u, ∑ v, W u v := by
    exact Fintype.sum_equiv e _ _ fun i => Equiv.sum_comp e (W (e i))
  rw [hsum] at h
  have htot := h.trans (free_sum_le hs hg x ht)
  have hmc' : (k : ℝ) ^ 3 = (m : ℝ) * c := by exact_mod_cast hmc.symm
  rw [hmc', mul_comm (m : ℝ), mul_assoc] at htot
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  change E ≤ energy (a : ℝ) g x
  rw [energy, le_inv_mul_iff₀ hm']
  exact le_of_mul_le_mul_left htot (by exact_mod_cast hc)

end OMA.R_inverse_power_repulsion_fcc_best_crystal_R1_H2_R1
