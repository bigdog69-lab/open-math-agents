import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R2_H3_R1

-- Credit: @bigdog69-lab
/- First variations, adapted from wiki contribution 211e70a7d48c4d81dafa. -/
namespace LJVariation
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

/-- Replace each undirected contribution by its two ordered parts. -/
theorem orderedSum {ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]
    (F : ι → ι → ℝ) (hd : ∀ a, F a a = 0) :
    (∑ a, ∑ b ∈ Ioi a, (F a b + F b a)) = ∑ a, ∑ b, F a b := by
  have su (a : ι) : Ioi a = univ.filter (fun b => a < b) := by
    ext b
    simp
  simp_rw [su, sum_add_distrib, sum_filter]
  rw [sum_comm (f := fun a b => if a < b then F b a else 0), ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst b
    simp [hd]
  · simp [h, not_lt_of_ge h.le]

variable {E : Type} [NormedAddCommGroup E]
variable {N : ℕ}

variable [InnerProductSpace ℝ E]

/-- For a cut with velocity field v, each squared distance follows an exact quadratic. -/
theorem sqDerivative (x v : Fin N → E) (a b : Fin N) :
    HasDerivAt (fun t : ℝ => dist (x a + t • v a) (x b + t • v b) ^ 2)
      (2 * ⟪v a - v b, x a - x b⟫_ℝ) 0 := by
  let y := x a - x b
  let u := v a - v b
  have he : (fun t : ℝ => dist (x a + t • v a) (x b + t • v b) ^ 2) =
      (fun t : ℝ => ‖y‖^2 + t*(2*⟪u,y⟫_ℝ) + t^2 * ‖u‖^2) := by
    funext t
    have h : (x a + t • v a) - (x b + t • v b) = t • u + y := by
      dsimp [u,y]
      rw [smul_sub,add_sub_add_comm,add_comm]
    rw [dist_eq_norm,h,norm_add_sq_real,real_inner_smul_left]
    rw [← real_inner_self_eq_norm_sq (t • u),real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  rw [he]
  have ht := hasDerivAt_id' (0:ℝ)
  have hc := hasDerivAt_const (0:ℝ) (‖y‖^2)
  have hlin := ht.mul_const (2*⟪u,y⟫_ℝ)
  have hsq := (ht.fun_pow 2).mul_const (‖u‖^2)
  simpa only [Nat.cast_ofNat, one_mul, zero_add, zero_mul, add_zero,
    show 2-1=1 from rfl,pow_one,mul_zero] using! (hc.add hlin).add hsq

/-- Distinct tuples remain distinct for small variations, by finiteness. -/
theorem stillDistinct (x v : Fin N → E) (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun a => x a + t • v a) := by
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b, a ≠ b →
      dist (x a + t • v a) (x b + t • v b) ^ 2 ≠ 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    have hne : dist (x a + (0:ℝ) • v a) (x b + (0:ℝ) • v b) ^ 2 ≠ 0 := by
      simpa only [zero_smul,add_zero] using pow_ne_zero 2 (dist_pos.mpr (hx.ne h)).ne'
    exact ((sqDerivative x v a b).continuousAt.eventually_ne hne).mono fun _ h' _ => h'
  refine good.mono fun t ht a b he => ?_
  by_contra e
  apply ht a b e
  change x a + t • v a = x b + t • v b at he
  simp [he]

def clusterEnergy (x : Fin N → E) :=
  ∑ a, ∑ b ∈ Ioi a, OMA.S_lennard_jones_cluster_minimal_pair_distance.pairEnergy (dist (x a) (x b))

end
end LJVariation
namespace LJCertificate
open scoped InnerProductSpace Topology
open Filter Finset
noncomputable section

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def force (r s : ℝ) := (r ^ 6 - 2) * s / r ^ 14

def cost (x v : Fin N → E) (a b : Fin N) : ℝ :=
  force (dist (x a) (x b)) ⟪v a - v b, x a - x b⟫_ℝ

theorem costSymm (x v : Fin N → E) (a b : Fin N) : cost x v b a = cost x v a b := by
  unfold cost
  rw [dist_comm (x b), ← neg_sub (v a), ← neg_sub (x a), inner_neg_left, inner_neg_right, neg_neg]

theorem costSelf (x v : Fin N → E) (a : Fin N) : cost x v a a = 0 := by
  simp [cost,force]

open OMA.S_lennard_jones_cluster_minimal_pair_distance
theorem derivativeV (g : ℝ → ℝ) (s : ℝ) (h : 0 < g 0)
    (hg : HasDerivAt (fun t => g t ^ 2) (2 * s) 0) :
    HasDerivAt (fun t => pairEnergy (g t)) (6 * force (g 0) s) 0 := by
  have h6 := (hg.fun_pow 6).fun_inv (by change (g 0 ^ 2) ^ 6 ≠ 0; positivity)
  have h3 := (hg.fun_pow 3).fun_inv (by change (g 0 ^ 2) ^ 3 ≠ 0; positivity)
  have he : (fun t => pairEnergy (g t)) =
      (fun t => ((g t ^ 2)^6)⁻¹ - ((g t ^ 2)^3)⁻¹) := by
    funext t
    simp only [pairEnergy,← pow_mul]
  rw [he]
  convert! h6.sub h3 using 1
  norm_num [force]
  field_simp
  ring

/-- The first variation vanishes for an arbitrary velocity field. -/
theorem stationary (x v : Fin N → E) (hx : Function.Injective x)
    (hmin : ∀ y : Fin N → E, Function.Injective y → LJVariation.clusterEnergy x ≤ LJVariation.clusterEnergy y) :
    (∑ a, ∑ b, cost x v a b) = 0 := by
  let y := fun (t : ℝ) (a : Fin N) => x a + t • v a
  have hy : y 0 = x := by funext a; simp [y]
  have station : IsLocalMin (fun t => LJVariation.clusterEnergy (y t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), LJVariation.clusterEnergy (y 0) ≤ LJVariation.clusterEnergy (y t)
    rw [hy]
    exact (LJVariation.stillDistinct x v hx).mono fun t ht => hmin (y t) ht
  have hd : HasDerivAt (fun t : ℝ => LJVariation.clusterEnergy (y t))
      (∑ a, ∑ b ∈ Ioi a, 3 * (cost x v a b + cost x v b a)) 0 := by
    unfold LJVariation.clusterEnergy
    refine HasDerivAt.fun_sum (A := fun a t => ∑ b ∈ Ioi a, pairEnergy (dist (y t a) (y t b))) ?_
    intro a _
    refine HasDerivAt.fun_sum (A := fun b t => pairEnergy (dist (y t a) (y t b))) ?_
    intro b hb
    have hn : 0 < dist (y 0 a) (y 0 b) := by
      rw [hy]
      exact dist_pos.mpr (hx.ne (mem_Ioi.mp hb).ne)
    have hv := derivativeV (fun t => dist (y t a) (y t b)) _ hn (LJVariation.sqDerivative x v a b)
    rw [hy] at hv
    rw [costSymm x v a b,show 3 * (cost x v a b + cost x v a b) = 6 * cost x v a b by ring]
    exact hv
  have eq := station.hasDerivAt_eq_zero hd
  simp_rw [← mul_sum] at eq
  rw [LJVariation.orderedSum _ (costSelf x v)] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

end
end LJCertificate

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R2_H3_R1.H1 := by
  intro N x hx v
  exact LJCertificate.stationary x v hx.1 hx.2
