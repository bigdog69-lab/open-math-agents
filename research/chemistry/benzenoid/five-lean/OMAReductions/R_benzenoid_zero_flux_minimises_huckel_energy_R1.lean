import OMAStatements.S_benzenoid_zero_flux_minimises_huckel_energy
import Mathlib

/-!
Reduction of `benzenoid-zero-flux-minimises-huckel-energy` by establishing
gauge invariance of the magnetic Hückel energy `traceAbs (hamiltonian H θ)`
and reducing the phase function `θ` to `[-π, π]` via `2π`-periodicity, then
splitting benzenoids into their three standard structural classes:
* `H1`: single hexagon (`H.card = 1`, benzene);
* `H2`: catacondensed benzenoids (`2 ≤ H.card`, no vertex lies on three
  hexagons of `H`, so the dual graph is acyclic);
* `H3`: pericondensed benzenoids (some vertex lies on three hexagons of `H`).
-/

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators

/-- Gauge invariance: shifting phases by a vertex potential `φ u - φ v` conjugates
the Hamiltonian by a diagonal unitary matrix and preserves `traceAbs`. -/
theorem traceAbs_gauge (H : Finset (ℤ × ℤ))
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (φ : ℤ × ℤ × Bool → ℝ) :
    traceAbs (hamiltonian H fun u v => θ u v + φ u - φ v) = traceAbs (hamiltonian H θ) := by
  classical
  let D : (Matrix (verts H) (verts H) ℂ)ˣ := {
    val := Matrix.diagonal fun u => Complex.exp (Complex.I * φ u.1)
    inv := Matrix.diagonal fun u => Complex.exp (-(Complex.I * φ u.1))
    val_inv := by
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun u : verts H => Complex.exp (Complex.I * φ u.1) * Complex.exp (-(Complex.I * φ u.1))) =
          fun _ => 1 := by
        funext u; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [this, Matrix.diagonal_one]
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun u : verts H => Complex.exp (-(Complex.I * φ u.1)) * Complex.exp (Complex.I * φ u.1)) =
          fun _ => 1 := by
        funext u; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      rw [this, Matrix.diagonal_one]
  }
  have hconj : (D : Matrix (verts H) (verts H) ℂ) * hamiltonian H θ * (D⁻¹ : (Matrix (verts H) (verts H) ℂ)ˣ) =
      hamiltonian H fun u v => θ u v + φ u - φ v := by
    ext u v
    simp only [D, Units.val_mk, Units.inv_mk, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hamiltonian]
    split_ifs with he
    · rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp
  unfold traceAbs
  rw [← hconj, Matrix.charpoly_mul_comm, ← mul_assoc, D.inv_mul, one_mul]

private def siteLt (u v : ℤ × ℤ × Bool) : Bool :=
  if u.1 < v.1 then true
  else if u.1 > v.1 then false
  else if u.2.1 < v.2.1 then true
  else if u.2.1 > v.2.1 then false
  else (!u.2.2 && v.2.2)

private lemma phase_reduce (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    ∃ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) ∧
      (∀ u v, -Real.pi ≤ θ' u v ∧ θ' u v ≤ Real.pi) ∧
      ∀ u v, Complex.exp (Complex.I * θ' u v) = Complex.exp (Complex.I * θ u v) := by
  let twoPi : ℝ := 2 * Real.pi
  have htp : 0 < twoPi := by dsimp only [twoPi]; linarith [Real.pi_pos]
  let k : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℤ := fun u v =>
    if siteLt u v then ⌊θ u v / twoPi + 1 / 2⌋
    else if siteLt v u then -⌊θ v u / twoPi + 1 / 2⌋
    else 0
  let θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ := fun u v => θ u v - (k u v : ℝ) * twoPi
  have htri : ∀ u v : ℤ × ℤ × Bool,
      (siteLt u v = true ∧ siteLt v u = false) ∨
      (siteLt u v = false ∧ siteLt v u = true) ∨
      u = v := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    unfold siteLt
    by_cases ha : a1 < a2
    · left; simp [ha, show ¬ a2 < a1 by omega]
    · by_cases ha' : a2 < a1
      · right; left; simp [ha, ha']
      · have hae : a1 = a2 := by omega
        subst hae
        by_cases hb : b1 < b2
        · left; simp [hb, show ¬ b2 < b1 by omega]
        · by_cases hb' : b2 < b1
          · right; left; simp [hb, hb']
          · have hbe : b1 = b2 := by omega
            subst hbe
            cases c1 <;> cases c2 <;> simp
  have hkskew : ∀ u v, k v u = -k u v := by
    intro u v
    dsimp only [k]
    rcases htri u v with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · simp [h1, h2]
    · simp [h1, h2]
    · have hs : siteLt u u = false := by
        rcases u with ⟨a, b, c⟩; cases c <;> simp [siteLt]
      simp [hs]
  refine ⟨θ', ?_, ?_, ?_⟩
  · intro u v
    dsimp only [θ']
    rw [hskew u v, hkskew u v]
    push_cast; ring
  · intro u v
    dsimp only [θ']
    have htp_ne : (2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
    rcases htri u v with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · have hk : k u v = ⌊θ u v / twoPi + 1 / 2⌋ := by simp [k, h1]
      rw [hk]
      have hlo : (⌊θ u v / twoPi + 1 / 2⌋ : ℝ) ≤ θ u v / twoPi + 1 / 2 := Int.floor_le _
      have hhi : θ u v / twoPi + 1 / 2 < (⌊θ u v / twoPi + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := mul_le_mul_of_nonneg_right hlo htp.le
      have hm2 := mul_lt_mul_of_pos_right hhi htp
      dsimp only [twoPi] at hm1 hm2 ⊢
      rw [add_mul, div_mul_cancel₀ _ htp_ne] at hm1 hm2
      constructor <;> linarith
    · have hk : k u v = -⌊θ v u / twoPi + 1 / 2⌋ := by simp [k, h1, h2]
      rw [hk, show θ u v = -θ v u by have := hskew v u; linarith]
      push_cast
      have hlo : (⌊θ v u / twoPi + 1 / 2⌋ : ℝ) ≤ θ v u / twoPi + 1 / 2 := Int.floor_le _
      have hhi : θ v u / twoPi + 1 / 2 < (⌊θ v u / twoPi + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := mul_le_mul_of_nonneg_right hlo htp.le
      have hm2 := mul_lt_mul_of_pos_right hhi htp
      dsimp only [twoPi] at hm1 hm2 ⊢
      rw [add_mul, div_mul_cancel₀ _ htp_ne] at hm1 hm2
      constructor <;> linarith
    · have h0 : θ u u = 0 := by have := hskew u u; linarith
      have hs : siteLt u u = false := by
        rcases u with ⟨a, b, c⟩; cases c <;> simp [siteLt]
      simp [k, hs, h0, Real.pi_pos.le]
  · intro u v
    dsimp only [θ', twoPi]
    have hsub : Complex.I * ((θ u v - (k u v : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (θ u v : ℂ) + (-(k u v) : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsub, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- Single hexagon (`H.card = 1`, benzene) with reduced skew-symmetric phases in `[-π, π]`. -/
def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 1 →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

/-- Catacondensed benzenoids (`2 ≤ H.card`, every vertex lies in at most two hexagons of `H`)
with reduced skew-symmetric phases in `[-π, π]`. -/
def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 2 ≤ H.card →
    (∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

/-- Pericondensed benzenoids (some vertex lies in all three surrounding hexagons of `H`)
with reduced skew-symmetric phases in `[-π, π]`. -/
def H3 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H →
    (∃ v ∈ verts H, (cellsOf v ∩ H).card = 3) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

/- Modified 2026-12-31. Insert the open target type verbatim in place of type_of%. -/
theorem main : H1 → H2 → H3 → (
    ∀ H : Finset (ℤ × ℤ), IsBenzenoid H →
      ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) →
        traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)) := by
  intro h1 h2 h3 H hB θ hskew
  obtain ⟨θ', hskew', hbd', hexp⟩ := phase_reduce θ hskew
  have hmat : hamiltonian H θ = hamiltonian H θ' := by
    ext u v
    simp only [hamiltonian]
    split_ifs
    · exact (hexp u v).symm
    · rfl
  rw [hmat]
  have hcard1 : 1 ≤ H.card := Finset.card_pos.mpr hB.1
  by_cases hc1 : H.card = 1
  · exact h1 H hB hc1 θ' hskew' hbd'
  · have hc2 : 2 ≤ H.card := by omega
    by_cases hperi : ∃ v ∈ verts H, (cellsOf v ∩ H).card = 3
    · exact h3 H hB hperi θ' hskew' hbd'
    · push Not at hperi
      have hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2 := by
        intro v hv
        have hle3 : (cellsOf v ∩ H).card ≤ 3 := by
          calc (cellsOf v ∩ H).card ≤ (cellsOf v).card := Finset.card_le_card Finset.inter_subset_left
            _ = 3 := by
              rcases v with ⟨a, b, s⟩
              cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega)
        have hne3 := hperi v hv
        omega
      exact h2 H hB hc2 hcata θ' hskew' hbd'

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
