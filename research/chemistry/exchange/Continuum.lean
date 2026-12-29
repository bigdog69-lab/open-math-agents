import ExchangeTwo
import Sobolev

-- The final integral transfer is adapted from @Katsurado, PR #397110.
-- Changes by @bigdog69-lab with Codex (GPT-6): specialize to two
-- electrons and discharge both hypotheses, using lattice_two below
-- and the independent Sobolev proof by @djinyus, PR #397928.
-- This file is standalone research, separate from a desk submission.

namespace OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1

open OMA.S_exchange_only_lieb_oxford_constant MeasureTheory Filter Topology
open OMA.R_exchange_only_lieb_oxford_constant_R1
open Metric
open scoped ENNReal ComplexOrder

theorem two_electrons (φ : Fin 2 → Fin 2 → E3 → ℂ) (hφ : Admissible φ) :
    (1 / 2 : ℝ) * (∑ σ, ∑ τ, ∫ x, ∫ y, ‖gamma φ x σ y τ‖ ^ 2 / dist x y) ≤
        C₁ * ∫ x, density φ x ^ (4 / 3 : ℝ) := by
  have hf : OMA.R_exchange_only_lieb_oxford_constant_R1.H1 := OMA.solution
  let G := fun x => Matrix.of fun i j => ∑ σ, star (φ i σ x) * φ j σ x
  let F := fun z : E3 × E3 => ∑ σ, ∑ τ, ‖gamma φ z.1 σ z.2 τ‖ ^ 2
  obtain ⟨hi, hp, ho⟩ := gram_data φ hφ
  obtain ⟨hF, hd, he⟩ := spin_sums hf φ hφ
  have hB : 0 ≤ 2 * C₁ := mul_nonneg (by norm_num) constant_nonneg
  have hb : (∫ z, F z / dist z.1 z.2 ∂volume.prod volume) ≤
      2 * C₁ * ∫ x, density φ x ^ (4 / 3 : ℝ) := by
    refine lattice_transfer F (density φ) (2 * C₁) hB (density_nonneg φ)
      (density_mass φ hφ) (density_power_integrable hf φ hφ) (fun _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hF hd ?_
    intro c W a ha S C
    let g := fun x : E3 => fun j => ⌊a * x j⌋
    let A := fun i => Matrix.of fun k l => ∫ x in C i, G x k l
    have hc (i) : MeasurableSet (C i) := (cube_measure a ha i).1
    have ha₁ (i) : (A i).PosSemidef := psd_integral G hi hp _
    have ha₂ : (1 - ∑ i ∈ S, A i).PosSemidef := cell_contraction G hi hp ho g hc S
    have ht (i) : (A i).trace.re = ∫ x in C i, density φ x := by
      refine (trace_integral G hi (C i)).trans ?_
      exact integral_congr_ae (Eventually.of_forall (gram_trace φ))
    have hs (i j) : (∫ z in C i ×ˢ C j, F z ∂volume.prod volume) =
        (Matrix.trace (A i * A j)).re := by
      refine Eq.trans ?_ (pair_integral G hi (C i) (C j))
      exact integral_congr_ae (Eventually.of_forall fun z => exchange_trace φ z.1 z.2)
    have hcomp : (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
        (2 * C₁) * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) := by
      have hscl := (scalar_sharp _ hB).2 le_rfl
      by_cases hcomm : ∀ i ∈ S, ∀ j ∈ S, A i * A j = A j * A i
      · exact commuting_test W _ hB hscl S A (fun i _ => ha₁ i) ha₂ hcomm
      · push Not at hcomm
        have hw (i j) : 0 ≤ W i j := by
          unfold W
          split <;> positivity
        exact complete_weights W hw _ (N := 2)
          (fun T P hp hm _ => lattice_two _ hB hscl T P hp hm)
          S A (fun i _ => ha₁ i) ha₂ hcomm
    simp only [ht] at hcomp
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg (W i j * ·) (hs i j))) hcomp
  rw [← he]
  change 1 / 2 * (∫ z, F z / dist z.1 z.2 ∂volume.prod volume) ≤ _
  linarith only [hb]

#print axioms li_six_powers
#print axioms soft_coulomb
#print axioms cp_comparison
#print axioms qubit_comparison
#print axioms lattice_two
#print axioms two_electrons

end OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1
