import OMAReductions.R_inverse_power_repulsion_fcc_best_crystal_R1_H2_R1

-- Proof by @bigdog69-lab with OpenAI Codex (GPT-6).
-- Original statement by @nlhoahiep. Rational comparison by @remuonageru.

/- The rational cell basis B is commensurable with a cubic period k I.
Clear the denominators of the inverse basis to write k I = B A over
the integers. Then m times the index of the image of A equals k^3.

Reducing one representative in each coset to the half-open physical
cube works for every motif shift. Clearing the site denominators puts
all the representatives on a common grid of mesh 1/k. -/

open Matrix
open OMA.S_inverse_power_repulsion_fcc_best_crystal

namespace CubicIndex

/-- One common denominator that also works at every multiple. -/
lemma common {α : Type} [Fintype α] (f : α → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, D ∣ k → ∀ a, ∃ z : ℤ, (k : ℝ) * (f a : ℝ) = z := by
  classical
  refine ⟨∏ a, (f a).den, Finset.prod_pos fun i _ => (f i).den_pos, ?_⟩
  intro k hk a
  have hd : (f a).den ∣ k :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ a)) hk
  obtain ⟨l, rfl⟩ := hd
  refine ⟨(l : ℤ) * (f a).num, ?_⟩
  have h := congrArg (fun z : ℚ => (z : ℝ)) (f a).num_div_den
  push_cast at h ⊢
  have he : (0 : ℝ) < (f a).den := by exact_mod_cast (f a).den_pos
  rw [← h]
  field_simp

lemma clear_basis (B : Matrix (Fin 3) (Fin 3) ℚ)
    (hg : (B.map (Rat.cast : ℚ → ℝ)).det ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, D ∣ k →
      ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
        B.map (Rat.cast : ℚ → ℝ) * A.map (Int.cast : ℤ → ℝ) = (k : ℝ) • 1 := by
  have hdet : B.det ≠ 0 := by
    intro h
    apply hg
    change ((Rat.castHom ℝ).mapMatrix B).det = 0
    rw [← RingHom.map_det, h, map_zero]
  have hinv : B.map (Rat.cast : ℚ → ℝ) * (B⁻¹).map (Rat.cast : ℚ → ℝ) = 1 := by
    change (Rat.castHom ℝ).mapMatrix B * (Rat.castHom ℝ).mapMatrix B⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), map_one]
  obtain ⟨D,hD,h⟩ := common (fun p : Fin 3 × Fin 3 => (B⁻¹) p.1 p.2)
  refine ⟨D,hD,?_⟩
  intro k hk
  choose f hf using h k hk
  let A := Matrix.of (fun i j => f (i,j))
  have ha : A.map (Int.cast : ℤ → ℝ) = (k : ℝ) • (B⁻¹).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    exact (hf (i,j)).symm
  refine ⟨A,?_⟩
  rw [ha, Matrix.mul_smul, hinv]

lemma clear_sites {m : ℕ} (B : Matrix (Fin 3) (Fin 3) ℚ) (w : Fin m → Fin 3 → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, D ∣ k → ∀ i (v : Fin 3 → ℤ) a,
      ∃ z : ℤ, (k : ℝ) * ((w i a : ℝ) + latticePoint (B.map (Rat.cast : ℚ → ℝ)) v a) = z := by
  obtain ⟨b,hb,hB⟩ := common (fun p : Fin 3 × Fin 3 => B p.1 p.2)
  obtain ⟨d,hd,hw⟩ := common (fun p : Fin m × Fin 3 => w p.1 p.2)
  refine ⟨b*d, mul_pos hb hd, ?_⟩
  intro k hk i v a
  choose u hu using hB k (dvd_trans (dvd_mul_right b d) hk)
  obtain ⟨r,hr⟩ := hw k (dvd_trans (dvd_mul_left d b) hk) (i,a)
  refine ⟨r + ∑ j, u (a,j) * v j, ?_⟩
  change (k : ℝ) * ((w i a : ℝ) + ∑ j, (B a j : ℝ) * (v j : ℝ)) = _
  rw [mul_add, Finset.mul_sum, Int.cast_add, Int.cast_sum]
  refine congrArg₂ (· + ·) hr (Finset.sum_congr rfl fun j _ => ?_)
  rw [Int.cast_mul, ← mul_assoc]
  exact congrArg (fun z : ℝ => z * v j) (hu (a,j))

lemma count_index {m k : ℕ} (hk : 0 < k)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.det ≠ 0) (hd : (m : ℝ) / |g.det| = 1)
    {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : g * A.map (Int.cast : ℤ → ℝ) = (k : ℝ) • 1) :
    m * Nat.card ((Fin 3 → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)) = k ^ 3 := by
  have hm : (m : ℝ) = |g.det| := (div_eq_one_iff_eq (abs_ne_zero.mpr hg)).mp hd
  have hd' : g.det * (A.det : ℝ) = (k : ℝ) ^ 3 := by
    have ht : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    simpa only [Matrix.det_mul, ht, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] using congrArg Matrix.det hA
  have hn : A.det ≠ 0 := by
    intro he
    have hp : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    rw [he, Int.cast_zero, mul_zero] at hd'
    exact hp.ne hd'
  let L := Matrix.toLin' A
  let N := LinearMap.range L
  have hi : Function.Injective L := Matrix.mulVec_injective_of_det_ne_zero hn
  let e : (Fin 3 → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective L hi
  have hcard : A.det.natAbs = Nat.card ((Fin 3 → ℤ) ⧸ N) := by
    rw [← LinearMap.det_toLin']
    exact N.natAbs_det_equiv e
  change m * Nat.card ((Fin 3 → ℤ) ⧸ N) = k ^ 3
  rw [← hcard]
  have he : (A.det.natAbs : ℝ) = |(A.det : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have ht : (m : ℝ) * (A.det.natAbs : ℝ) = (k : ℝ) ^ 3 := by
    rw [hm, he, ← abs_mul, hd', abs_of_nonneg (by positivity)]
  exact_mod_cast ht

/-- The integer basis transports every lattice translation to a cube shift. -/
lemma transport {k : ℕ} {g : Matrix (Fin 3) (Fin 3) ℝ} {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : g * A.map (Int.cast : ℤ → ℝ) = (k : ℝ) • 1) (v : Fin 3 → ℤ) :
    latticePoint g (Matrix.toLin' A v) = (k : ℝ) • fun i => (v i : ℝ) := by
  have he : (fun i => (Matrix.toLin' A v i : ℝ)) =
      A.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (v i : ℝ)) := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [latticePoint, he, Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Pull a representative into the cube by subtracting its componentwise
integer part in the cubic period basis. The coset is unchanged. -/
lemma box_rep {k : ℕ} (hk : 0 < k) (x : Fin 3 → ℝ)
    {g : Matrix (Fin 3) (Fin 3) ℝ} {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : g * A.map (Int.cast : ℤ → ℝ) = (k : ℝ) • 1)
    (q : (Fin 3 → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)) :
    ∃ v : Fin 3 → ℤ, Submodule.Quotient.mk v = q ∧
      ∀ a, 0 ≤ (x + latticePoint g v) a ∧ (x + latticePoint g v) a < (k : ℝ) := by
  let N := LinearMap.range (Matrix.toLin' A)
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective N q
  let y := x + latticePoint g u
  let z : Fin 3 → ℤ := fun j => ⌊y j / (k : ℝ)⌋
  refine ⟨u - Matrix.toLin' A z, ?_, ?_⟩
  · apply (Submodule.Quotient.eq N).mpr
    refine ⟨-z, ?_⟩
    rw [map_neg]
    abel
  · intro a
    rw [OMA.R_inverse_power_repulsion_fcc_best_crystal_R1_H2_R1.shift_diff, transport hA, ← add_sub_assoc]
    change 0 ≤ y a - (k : ℝ) * (z a : ℝ) ∧ y a - (k : ℝ) * (z a : ℝ) < (k : ℝ)
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    have lo : (z a : ℝ) * k ≤ y a := (le_div_iff₀ hp).mp (Int.floor_le _)
    have hi : y a < ((z a : ℝ) + 1) * k := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    constructor <;> linarith

lemma mesh {k : ℕ} (hk : 0 < k) {y : ℝ}
    (hy : 0 ≤ y ∧ y < (k : ℝ)) (hz : ∃ z : ℤ, (k : ℝ) * y = z) :
    ∃ r : ℕ, r < k ^ 2 ∧ y = (r : ℝ) / k := by
  obtain ⟨z,hz⟩ := hz
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ z := hz ▸ mul_nonneg hp.le hy.1
  have hz' : (z.toNat : ℝ) = z := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hn)]
  refine ⟨z.toNat, ?_, (eq_div_iff hp.ne').mpr ?_⟩
  · have hb : (z.toNat : ℝ) < (k : ℝ) ^ 2 := by
      rw [hz', ← hz, sq]
      exact mul_lt_mul_of_pos_left hy.2 hp
    exact_mod_cast hb
  · rw [hz', ← hz, mul_comm]

lemma exact_count : OMA.R_inverse_power_repulsion_fcc_best_crystal_R1_H2_R1.H1 := by
  classical
  intro m B w g x _ hg hd
  obtain ⟨b,hb,hB⟩ := clear_basis B hg
  obtain ⟨d,hd',hw⟩ := clear_sites B w
  refine ⟨b * d, mul_pos hb hd', ?_⟩
  intro k hk hdiv
  obtain ⟨A, hA⟩ := hB k (dvd_trans (dvd_mul_right b d) hdiv)
  let Q := (Fin 3 → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)
  have hc : m * Nat.card Q = k ^ 3 := count_index hk hg hd hA
  have hpos : 0 < Nat.card Q := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    rw [he, mul_zero] at hc
    exact (pow_pos hk 3).ne hc
  let : Finite Q := Nat.finite_of_card_ne_zero hpos.ne'
  let e := (Finite.equivFin Q).symm
  choose t ht hbnd using
    (fun (i : Fin m) (r : Fin (Nat.card Q)) => box_rep hk (x i) hA (e r))
  refine ⟨Nat.card Q, hpos, hc, t, ?_, ?_⟩
  · intro i u v huv
    apply e.injective
    rw [← ht i u, ← ht i v, huv]
  · intro i r a
    exact mesh hk (hbnd i r a) (hw k (dvd_trans (dvd_mul_left d b) hdiv) i (t i r) a)

end CubicIndex

theorem OMA.solution : OMA.R_inverse_power_repulsion_fcc_best_crystal_R1_H2_R1.H1 :=
  CubicIndex.exact_count
