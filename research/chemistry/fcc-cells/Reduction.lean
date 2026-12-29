import OMAStatements.S_least_surface_cells_around_unit_spheres_fcc

-- Credit to @bigdog69-lab with Codex (GPT-6).
-- Statement formalized by @nlhoahiep.

/- A compact range for the FCC comparison

   Choose a basis minimizing the sum of lengths. Sort it and orient
   the last two columns toward the first. With squared lengths A ≤ B ≤ C,
   determinant d, each column is shortest modulo the other two. The three
   two-column changes and one three-column change bound the Gram entries.
   A scalar inequality then gives

       4 d² ≥ 4 A B C - A² C - A B² ≥ 4 (12 C - 16).

   This proves the lattice packing bound d² ≥ 32. At equality all
   lengths are two and the reduced Gram matrix has only six patterns.
   After a change of basis each is the FCC Gram matrix. Transporting
   the fundamental domain, the ball and the test fields by a linear
   isometry settles the whole equality case for the given perimeter.

   H1 and H2 are separate analytic and geometric estimates. Together
   they discard all d² ≥ 96 √2 / π. In what remains, every reduced
   column has squared length less than 5. A determinant estimate then
   puts every contact vector in the coefficient cube {-1,0,1}³, so the
   first column realizes the shortest length.

   H3 is the remaining cell comparison. No tiling by convex polyhedra
   or existence of a perimeter minimizer is assumed. -/

namespace OMA.R_least_surface_cells_around_unit_spheres_fcc_R1

open OMA.S_least_surface_cells_around_unit_spheres_fcc
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

lemma basis_of_det {b : Fin 3 → E3} (hb : det b ≠ 0) :
    ∃ B : Module.Basis (Fin 3) ℝ E3, ⇑B = b := by
  have hl : LinearIndependent ℝ b := by
    apply LinearIndependent.of_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearEquiv.toLinearMap
    exact Matrix.linearIndependent_cols_of_det_ne_zero
      (A := Matrix.of fun i j : Fin 3 => b j i) hb
  have hn : Fintype.card (Fin 3) = Module.finrank ℝ E3 := finrank_euclideanSpace.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hl hn,
    coe_basisOfLinearIndependentOfCardEqFinrank hl hn⟩

lemma domain_volume {b : Fin 3 → E3} (hb : det b ≠ 0) {D : Set E3}
    (hD : IsAddFundamentalDomain (lattice b) D volume) :
    volume D = ENNReal.ofReal |det b| := by
  obtain ⟨B, rfl⟩ := basis_of_det hb
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet : e.toBasis.det B = det B := by
    rw [Module.Basis.det_apply]
    rfl
  have hunit : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    exact e.volume_parallelepiped
  have : Countable (lattice B) := by unfold lattice; infer_instance
  have : VAddInvariantMeasure (lattice B) E3 volume :=
    inferInstanceAs (VAddInvariantMeasure (lattice B).toAddSubgroup E3 volume)
  have hB : IsAddFundamentalDomain (lattice B) (ZSpan.fundamentalDomain B) volume :=
    ZSpan.isAddFundamentalDomain B volume
  rw [hD.measure_eq hB, ZSpan.measure_fundamentalDomain B volume e.toBasis, hunit,
    hdet, mul_one]

lemma lattice_closed {b : Fin 3 → E3} (hb : det b ≠ 0) :
    IsClosed (lattice b : Set E3) := by
  obtain ⟨B, rfl⟩ := basis_of_det hb
  unfold lattice
  exact AddSubgroup.isClosed_of_discrete
    (H := (Submodule.span ℤ (range B)).toAddSubgroup)



lemma rho_pos : 0 < (Real.sqrt 2) := by positivity

lemma rho_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

lemma fcc_det : det fcc = -4 * (Real.sqrt 2) := by
  have h : det fcc = -2 * (Real.sqrt 2)^2 * (Real.sqrt 2) := by
    simp [det, Matrix.det_fin_three, fcc]
    ring
  rw [h, rho_sq]
  ring

lemma fcc_volume : |det fcc| = 4 * (Real.sqrt 2) := by
  rw [fcc_det, abs_of_neg (by have := rho_pos; linarith)]
  ring

lemma fcc_regular : det fcc ≠ 0 := abs_pos.mp (by rw [fcc_volume]; positivity)

lemma column_mem (b : Fin 3 → E3) (i : Fin 3) : b i ∈ lattice b :=
  Submodule.subset_span (mem_range_self _)

lemma reduced_basis {b : Fin 3 → E3} (hb : det b ≠ 0) :
    ∃ u : Fin 3 → E3, lattice u = lattice b ∧ |det u| = |det b| ∧
    Monotone (fun i => ‖u i‖) ∧ ∀ v : Fin 3 → E3, lattice v = lattice b →
      |det v| = |det b| → ∑ i, ‖u i‖ ≤ ∑ i, ‖v i‖ := by
  let F := fun v : Fin 3 → E3 => ∑ i, ‖v i‖
  let T := {v : Fin 3 → E3 | lattice v = lattice b ∧ |det v| = |det b| ∧ F v ≤ F b}
  let L := Metric.closedBall (0 : E3) (F b) ∩ (lattice b : Set E3)
  have hd : IsDiscrete (lattice b : Set E3) := by
    obtain ⟨B,rfl⟩ := basis_of_det hb
    rw [isDiscrete_iff_discreteTopology]
    exact inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range B)))
  have hL : L.Finite := Metric.finite_isBounded_inter_isClosed hd
    Metric.isBounded_closedBall (lattice_closed hb)
  have ht : T.Finite := by
    apply (Set.Finite.pi' (fun _ : Fin 3 => hL)).subset
    intro v hv i
    refine ⟨?_,show v i ∈ lattice b from hv.1 ▸ column_mem v i⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_trans (Finset.single_le_sum (f := fun j => ‖v j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)) hv.2.2
  obtain ⟨u,hu,hmin⟩ := ht.isCompact.exists_isMinOn (show T.Nonempty from
    ⟨b,rfl,rfl,le_rfl⟩) (show ContinuousOn F T by unfold F; fun_prop)
  let σ := Tuple.sort (fun i => ‖u i‖)
  refine ⟨u ∘ σ, ?_, ?_, Tuple.monotone_sort (fun i => ‖u i‖), ?_⟩
  · unfold lattice
    rw [σ.surjective.range_comp]
    exact hu.1
  · exact (Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin 3)) σ
      (Matrix.of fun i j => u j i)).trans hu.2.1
  · intro v hv hdv
    change (∑ i, ‖u (σ i)‖) ≤ F v
    rw [Equiv.sum_comp σ (fun i => ‖u i‖)]
    rcases le_total (F v) (F b) with h|h
    · exact hmin (show v ∈ T from ⟨hv,hdv,h⟩)
    · exact hu.2.2.trans h

lemma replace_det (u : Fin 3 → E3) (j : Fin 3) (z : Fin 3 → ℤ) :
    det (Function.update u j (∑ i, z i • u i)) = (z j : ℝ) * det u := by
  let M := Matrix.of fun i k => u k i
  have e : (Matrix.of fun i k => Function.update u j (∑ l, z l • u l) k i) =
      M.updateCol j (fun i => ∑ k, (z k : ℝ) • M i k) := by
    ext i k
    rw [Matrix.updateCol_apply,Matrix.of_apply]
    by_cases hk : k = j
    · subst k
      simp only [Function.update_self,if_true,Fin.sum_univ_three,PiLp.add_apply,M,
        Matrix.of_apply,Int.cast_smul_eq_zsmul]
      simp
    · rw [Function.update_of_ne hk,if_neg hk]
      rfl
  unfold det
  rw [e,Matrix.det_updateCol_sum]
  rfl

lemma replace_lattice (u : Fin 3 → E3) (j : Fin 3) (z : Fin 3 → ℤ) (hz : z j = 1) :
    lattice (Function.update u j (∑ i, z i • u i)) = lattice u := by
  let v := Function.update u j (∑ i, z i • u i)
  have h (i) (hi : i ≠ j) : v i = u i := Function.update_of_ne hi _ _
  have h₀ (i) (hi : i ≠ j) : u i ∈ lattice v := (h i hi) ▸ column_mem v i
  change lattice v = lattice u
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = j
    · subst i
      unfold v
      rw [Function.update_self]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (column_mem u k)
    rw [h i hi]
    exact column_mem u i
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i = j
  · subst i
    have h1 : (∑ k, z k • u k) ∈ lattice v := by
      have ht := column_mem v j
      rw [show v j = _ from Function.update_self _ _ _] at ht
      exact ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),hz,one_smul] at h1
    have he : (∑ k ∈ Finset.univ.erase j, z k • u k) ∈ lattice v :=
      Submodule.sum_mem _ fun k hk =>
        Submodule.smul_mem _ _ (h₀ k (Finset.mem_erase.mp hk).1)
    exact ((lattice v).add_mem_iff_left he).mp h1
  exact h₀ i hi

lemma replace_min {u b : Fin 3 → E3} (hl : lattice u = lattice b) (hd : |det u| = |det b|)
    (hm : ∀ v : Fin 3 → E3, lattice v = lattice b →
      |det v| = |det b| → ∑ i, ‖u i‖ ≤ ∑ i, ‖v i‖) (j : Fin 3)
    (z : Fin 3 → ℤ) (hz : z j = 1) : ‖u j‖ ≤ ‖∑ i, z i • u i‖ := by
  let v := Function.update u j (∑ i, z i • u i)
  have he : |det v| = |det b| := by
    unfold v
    rw [replace_det,hz,Int.cast_one,one_mul,hd]
  have hh := hm v ((replace_lattice u j z hz).trans hl) he
  have hs : (∑ k ∈ Finset.univ.erase j, ‖v k‖) =
      ∑ k ∈ Finset.univ.erase j, ‖u k‖ := by
    apply Finset.sum_congr rfl
    intro k hk
    unfold v
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i => ‖v i‖) (Finset.mem_univ j),hs] at hh
  have h := le_of_add_le_add_right hh
  unfold v at h
  rwa [Function.update_self] at h

lemma gram_formula (v : Fin 3 → E3) :
    (det v)^2 =
    ‖v 0‖^2 * ‖v 1‖^2 * ‖v 2‖^2
    - ‖v 0‖^2 * (inner ℝ (v 1) (v 2))^2
    - ‖v 1‖^2 * (inner ℝ (v 0) (v 2))^2
    - ‖v 2‖^2 * (inner ℝ (v 0) (v 1))^2
    + 2*inner ℝ (v 0) (v 1)*inner ℝ (v 0) (v 2)*inner ℝ (v 1) (v 2) := by
  let M := Matrix.of fun i j : Fin 3 => v j i
  have he : M.transpose * M = Matrix.of fun i j : Fin 3 => inner ℝ (v i) (v j) := by
    ext i j
    rw [Matrix.of_apply,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.mul_apply, dotProduct, M]
  have hdet : (det v)^2 = (M.transpose * M).det := by
    rw [Matrix.det_mul,Matrix.det_transpose,sq]
    rfl
  rw [hdet,he,Matrix.det_fin_three]
  simp only [Matrix.of_apply,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (v 0) (v 1),real_inner_comm (v 1) (v 2),real_inner_comm (v 0) (v 2)]
  ring

lemma gram_upper (v : Fin 3 → E3) (h : 0 < ‖v 0‖) :
    (det v)^2 ≤ ‖v 0‖^2 * ‖v 1‖^2 * ‖v 2‖^2 := by
  let A := ‖v 0‖^2
  let B := ‖v 1‖^2
  let C := ‖v 2‖^2
  let X := inner ℝ (v 0) (v 1)
  let Y := inner ℝ (v 0) (v 2)
  let Z := inner ℝ (v 1) (v 2)
  have h₁ : X^2 ≤ A*B := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v 0) (v 1)) 2
    rwa [sq_abs,mul_pow] at h'
  have ha : 0 < A := by unfold A; positivity
  rw [gram_formula]
  change A*B*C-A*Z^2-B*Y^2-C*X^2+2*X*Y*Z ≤ A*B*C
  apply le_of_mul_le_mul_left _ ha
  have hc : 0 ≤ C := sq_nonneg _
  linarith [sq_nonneg (A*Z-X*Y),mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg Y),
    show 0 ≤ A*C*X^2 by positivity]

lemma flip_col (x y : E3) : ∃ z : E3, (z = y ∨ z = -y) ∧ 0 ≤ inner ℝ x z := by
  rcases le_total 0 (inner ℝ x y) with h|h
  · exact ⟨y,Or.inl rfl,h⟩
  exact ⟨-y,Or.inr rfl,by rwa [inner_neg_right,neg_nonneg]⟩

lemma signed_lattice {u v : Fin 3 → E3} (h : ∀ i, v i = u i ∨ v i = -u i) :
    lattice v = lattice u := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases h i with he|he <;> rw [he]
    · exact column_mem u i
    · exact (lattice u).neg_mem (column_mem u i)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi := column_mem v i
  rcases h i with he|he <;> rw [he] at hi
  · exact hi
  · exact (lattice v).neg_mem_iff.mp hi

lemma oriented {b : Fin 3 → E3} (hb : det b ≠ 0) :
    ∃ u : Fin 3 → E3, lattice u = lattice b ∧ |det u| = |det b| ∧
      Monotone (fun i => ‖u i‖) ∧ 0 ≤ inner ℝ (u 0) (u 1) ∧
      0 ≤ inner ℝ (u 0) (u 2) ∧ ∀ j : Fin 3, ∀ z : Fin 3 → ℤ,
        z j = 1 → ‖u j‖ ≤ ‖∑ i, z i • u i‖ := by
  obtain ⟨u,hl,hd,ho,hm⟩ := reduced_basis hb
  obtain ⟨y,hy,py⟩ := flip_col (u 0) (u 1)
  obtain ⟨z,hz,pz⟩ := flip_col (u 0) (u 2)
  let v : Fin 3 → E3 := ![u 0,y,z]
  have he (i) : v i = u i ∨ v i = -u i := by
    fin_cases i
    · exact Or.inl rfl
    · exact hy
    · exact hz
  have hq : (fun i => ‖v i‖) = fun i => ‖u i‖ := by
    funext i
    rcases he i with h|h <;> simp [h]
  have hv := (signed_lattice he).trans hl
  have ht : |det v| = |det b| := by
    rw [← hd]
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs,gram_formula,gram_formula]
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
      simp [v,inner_neg_left,inner_neg_right]
  refine ⟨v,hv,ht,hq.symm ▸ ho,py,pz,replace_min hv ht ?_⟩
  intro w hw ha
  rw [hq]
  exact hm w hw ha

/-- A scalar form of three-dimensional reduction. Here x,y,z are the
twice-normalized upper off-diagonal entries of the Gram matrix. -/
lemma scalar_reduction {A B x y z : ℝ} (ha : 0 < A) (hab : A ≤ B)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1)
    (hh : A*(x+y-1) ≤ B*(1+z)) :
    A*(x^2 + y^2 - x*y*z) + B*z^2 ≤ A+B := by
  have hb := ha.trans_le hab
  have h₀ : 0 ≤ 2+z := by linarith [hz.1]
  have h₁ : z^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  by_cases he : x + y ≤ 1
  · have hp : x^2 + y^2 - x*y*z ≤ 1 := by
      nlinarith [mul_nonneg (mul_nonneg hx.1 hy.1) h₀, hx.1,hy.1]
    exact add_le_add (mul_le_of_le_one_right ha.le hp) (mul_le_of_le_one_right hb.le h₁)
  let v := x+y-1
  have hv : 0 ≤ v := by unfold v; linarith
  have hv' : v ≤ 1 := by unfold v; linarith [hx.2,hy.2]
  have hu : v ≤ x*y := by unfold v; nlinarith [hx.2,hy.2]
  have hp : x^2+y^2-x*y*z ≤ 1+v^2-z*v := by
    have h := mul_le_mul_of_nonneg_right hu h₀
    unfold v at *
    linarith
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hp ha.le) (le_refl (B*z^2)))
  have hv₂ : v^2 ≤ v := by nlinarith
  rcases le_total 0 z with h|h
  · have h₂ : v^2-z*v ≤ 1-z := by
      nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr hz.2) hv']
    have he' := (mul_le_mul_of_nonneg_left h₂ ha.le).trans
      (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hz.2))
    linarith [mul_le_mul_of_nonneg_left (show z^2 ≤ z by nlinarith [hz.2]) hb.le]
  · have h₂ : A*v-B*z ≤ B := by change A*v ≤ B*(1+z) at hh; linarith
    have he' := mul_le_mul_of_nonneg_left h₂ (neg_nonneg.mpr h)
    linarith [mul_le_mul_of_nonneg_left hv₂ ha.le]

lemma volume_poly {A B C X Y Z : ℝ} (ha : 0 < A) (hab : A ≤ B) (hbc : B ≤ C)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (h1 : 2*X ≤ A) (h2 : 2*Y ≤ A)
    (h3 : -B ≤ 2*Z) (h4 : 2*Z ≤ B) (h5 : 2*X+2*Y-A ≤ B+2*Z) :
    4*A*B*C - A^2*C - A*B^2 ≤ 4*(A*B*C-A*Z^2-B*Y^2-C*X^2+2*X*Y*Z) := by
  have hb := ha.trans_le hab
  let x := 2*X/A
  let y := 2*Y/A
  let z := 2*Z/B
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨by unfold x; positivity,(div_le_one ha).mpr h1⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨by unfold y; positivity,(div_le_one ha).mpr h2⟩
  have hz' : z ∈ Icc (-1:ℝ) 1 :=
    ⟨(le_div_iff₀ hb).mpr (by simpa using h3),(div_le_one hb).mpr h4⟩
  have hxq : A*x = 2*X := mul_div_cancel₀ _ ha.ne'
  have hyq : A*y = 2*Y := mul_div_cancel₀ _ ha.ne'
  have hzq : B*z = 2*Z := mul_div_cancel₀ _ hb.ne'
  have hm := scalar_reduction ha hab hx' hy' hz' (by linarith)
  have hX : X = A*x/2 := by linarith
  have hY : Y = A*y/2 := by linarith
  have hZ : Z = B*z/2 := by linarith
  rw [hX,hY,hZ]
  have hxx : x^2 ≤ 1 := by nlinarith [hx'.1,hx'.2]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ A*B by positivity),
    mul_nonneg (show 0 ≤ A^2*(C-B) from mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hbc))
      (sub_nonneg.mpr hxx)]

lemma volume_floor {A B C : ℝ} (ha : 4 ≤ A) (hab : A ≤ B) (hbc : B ≤ C) :
    4 * (12*C-16) ≤ 4*A*B*C - A^2*C - A*B^2 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hp : 0 ≤ (4*B-A-4)*C-B^2 := by
    have hh : 2*B ≤ 4*B-A-4 := by linarith
    nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr ha) hp,
    mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 4*C-B-4 by linarith)]

lemma pair_bounds {u : Fin 3 → E3} (hm : ∀ j : Fin 3, ∀ z : Fin 3 → ℤ,
    z j = 1 → ‖u j‖ ≤ ‖∑ i, z i • u i‖) :
    2*inner ℝ (u 0) (u 1) ≤ ‖u 0‖^2 ∧ 2*inner ℝ (u 0) (u 2) ≤ ‖u 0‖^2 ∧
    -(‖u 1‖^2) ≤ 2*inner ℝ (u 1) (u 2) ∧ 2*inner ℝ (u 1) (u 2) ≤ ‖u 1‖^2 ∧
    2*inner ℝ (u 0) (u 1) + 2*inner ℝ (u 0) (u 2) - ‖u 0‖^2 ≤
      ‖u 1‖^2 + 2*inner ℝ (u 1) (u 2) := by
  have h (j) (z : Fin 3 → ℤ) (hz : z j = 1) := pow_le_pow_left₀ (norm_nonneg _) (hm j z hz) 2
  have h₁ := h 1 ![-1,1,0] rfl
  have h₂ := h 2 ![-1,0,1] rfl
  have h₃ := h 2 ![0,1,1] rfl
  have h₄ := h 2 ![0,-1,1] rfl
  have h₅ := h 2 ![-1,1,1] rfl
  simp [Fin.sum_univ_three,norm_add_sq_real,inner_neg_left,inner_add_left] at h₁ h₂ h₃ h₄ h₅
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma norm_floor {u : Fin 3 → E3} (hd : det u ≠ 0)
    (h : ∀ v ∈ lattice u, v ≠ 0 → 2 ≤ ‖v‖) (i : Fin 3) : 2 ≤ ‖u i‖ := by
  obtain ⟨B,rfl⟩ := basis_of_det hd
  exact h _ (column_mem B i) (B.ne_zero i)

lemma reduced_floor {u : Fin 3 → E3} (ho : Monotone (fun i => ‖u i‖))
    (hx : 0 ≤ inner ℝ (u 0) (u 1)) (hy : 0 ≤ inner ℝ (u 0) (u 2))
    (hm : ∀ j : Fin 3, ∀ z : Fin 3 → ℤ,
      z j = 1 → ‖u j‖ ≤ ‖∑ i, z i • u i‖) (h : 2 ≤ ‖u 0‖) :
    12*‖u 2‖^2 - 16 ≤ (det u)^2 ∧ 32 ≤ (det u)^2 := by
  have h₀ : 4 ≤ ‖u 0‖^2 := by nlinarith
  have h₁ : ‖u 0‖^2 ≤ ‖u 1‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ho (by decide : (0 : Fin 3) ≤ 1)) _
  have h₂ : ‖u 1‖^2 ≤ ‖u 2‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ho (by decide : (1 : Fin 3) ≤ 2)) _
  obtain ⟨p,q,r,s,t⟩ := pair_bounds hm
  have hf := (volume_floor h₀ h₁ h₂).trans
    (volume_poly (by linarith) h₁ h₂ hx hy p q r s t)
  rw [gram_formula]
  constructor <;> linarith

lemma det_small_column {u : Fin 3 → E3} (hu : ∀ i, 0 < ‖u i‖)
    (hc : ∀ i, ‖u i‖^2 ≤ 5) (j : Fin 3) {v : E3} (hv : ‖v‖ = 2) :
    (det (Function.update u j v))^2 ≤ 100 := by
  let w := Function.update u j v
  have hp (i) : 0 < ‖w i‖ := by
    unfold w
    by_cases hi : i = j
    · rw [hi,Function.update_self,hv]; norm_num
    rw [Function.update_of_ne hi]
    exact hu i
  have h (i) : ‖w i‖^2 ≤ 5 := by
    unfold w
    by_cases hi : i = j
    · rw [hi,Function.update_self,hv]; norm_num
    rw [Function.update_of_ne hi]
    exact hc i
  have he : ‖w j‖^2 ≤ 4 := by unfold w; rw [Function.update_self,hv]; norm_num
  apply (gram_upper w (hp 0)).trans
  have hmul (A B C : ℝ) (a : ‖w 0‖^2 ≤ A) (b : ‖w 1‖^2 ≤ B) (c : ‖w 2‖^2 ≤ C)
      (hab : 0 ≤ A) (hb : 0 ≤ B) (he' : A*B*C = 100) :
      ‖w 0‖^2 * ‖w 1‖^2 * ‖w 2‖^2 ≤ 100 :=
    (mul_le_mul (mul_le_mul a b (sq_nonneg _) hab) c (sq_nonneg _)
      (mul_nonneg hab hb)).trans_eq he'
  fin_cases j
  · exact hmul 4 5 5 he (h 1) (h 2) (by norm_num) (by norm_num) (by norm_num)
  · exact hmul 5 4 5 (h 0) he (h 2) (by norm_num) (by norm_num) (by norm_num)
  · exact hmul 5 5 4 (h 0) (h 1) he (by norm_num) (by norm_num) (by norm_num)

lemma realizes_shortest {u : Fin 3 → E3} (ho : Monotone (fun i => ‖u i‖))
    (hm : ∀ j : Fin 3, ∀ z : Fin 3 → ℤ, z j = 1 → ‖u j‖ ≤ ‖∑ i, z i • u i‖)
    (h : 2 ≤ ‖u 0‖) (hc : ‖u 2‖^2 ≤ 5) (hd : 32 ≤ (det u)^2)
    (ht : ∃ v ∈ lattice u, ‖v‖ = 2) : ‖u 0‖ = 2 := by
  have hp (i) : 0 < ‖u i‖ := (by norm_num : (0:ℝ)<2).trans_le
    (h.trans (ho (Fin.zero_le i)))
  have he (i : Fin 3) : ‖u i‖^2 ≤ 5 :=
    le_trans (pow_le_pow_left₀ (hp i).le (ho (show i ≤ 2 by omega)) 2) hc
  obtain ⟨v,hv,hv'⟩ := ht
  obtain ⟨z,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  have hh : ∃ j, z j ≠ 0 := by
    by_contra! h'
    simp [h'] at hv'
  obtain ⟨j,hj⟩ := hh
  have hl := det_small_column hp he j hv'
  rw [replace_det,mul_pow] at hl
  have hq : (z j : ℝ)^2 < 4 := by
    by_contra! h'
    linarith [mul_le_mul h' hd (by norm_num : (0:ℝ) ≤ 32) (sq_nonneg (z j : ℝ))]
  have hj' : z j ^ 2 < 4 := by exact_mod_cast hq
  have hpm : z j = 1 ∨ z j = -1 := by
    have h₁ : -2 < z j := by nlinarith
    have h₂ : z j < 2 := by nlinarith
    omega
  refine le_antisymm (le_trans (ho (Fin.zero_le j)) ?_) h
  rcases hpm with h'|h'
  · exact (hm j z h').trans_eq hv'
  have h'' := hm j (fun k => -z k) (by simp [h'])
  simpa only [neg_smul,Finset.sum_neg_distrib,norm_neg,hv'] using h''

lemma endpoint_negative {x y u : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (h : x+y+u ≤ 2) (he : x^2+y^2+u^2+x*y*u = 2) : x = 0 ∨ x = 1 := by
  by_contra! h'
  have hx₀ := hx.1.lt_of_ne h'.1.symm
  have hx₁ := hx.2.lt_of_ne h'.2
  have h₁ : y*u < 1 := by
    have h₂ := mul_le_of_le_one_right hy.1 hu.2
    have h₃ := mul_le_of_le_one_left hu.1 hy.2
    linarith
  have hp : x*y*u < x := by nlinarith [mul_lt_mul_of_pos_left h₁ hx₀]
  have hq : x*y*u ≤ y :=
    (mul_le_of_le_one_right (mul_nonneg hx.1 hy.1) hu.2).trans (mul_le_of_le_one_left hy.1 hx.2)
  have hr : x*y*u ≤ u := mul_le_of_le_one_left hu.1
    ((mul_le_of_le_one_right hx.1 hy.2).trans hx.2)
  have h0 : 0 ≤ x*y*u := mul_nonneg (mul_nonneg hx.1 hy.1) hu.1
  linarith [mul_lt_mul_of_pos_right hp (sub_pos.mpr hx₁),
    mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hy.2),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu.2),
    mul_nonneg h0 (sub_nonneg.mpr h)]

lemma endpoint_positive {x y z : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (he : x^2+y^2+z^2-x*y*z = 2) : x = 0 ∨ x = 1 := by
  by_contra! h'
  have hx₀ := hx.1.lt_of_ne h'.1.symm
  have hx₁ := hx.2.lt_of_ne h'.2
  have hp := mul_pos hx₀ (sub_pos.mpr hx₁)
  have hq := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  have hr := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have hs := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  have ht := mul_nonneg (sub_nonneg.mpr hz.2)
    (sub_nonneg.mpr ((mul_le_of_le_one_right hx.1 hy.2).trans hx.2))
  linarith

lemma contact_pattern {x y z : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1)
    (h : x+y ≤ 2+z) (he : x^2+y^2+z^2-x*y*z = 2) :
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 0) ∨
    (x = 0 ∧ y = 1 ∧ z = 1) ∨ (x = 0 ∧ y = 1 ∧ z = -1) ∨
    (x = 1 ∧ y = 0 ∧ z = 1) ∨ (x = 1 ∧ y = 0 ∧ z = -1) := by
  rcases le_total 0 z with h₀|h₀
  · have hz' : z ∈ Icc (0:ℝ) 1 := ⟨h₀,hz.2⟩
    have h₁ := endpoint_positive hx hy hz' he
    have h₂ := endpoint_positive hy hx hz' (by linarith)
    have h₃ := endpoint_positive hz' hx hy (by linarith)
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> rcases h₃ with rfl|rfl <;>
      (solve | norm_num | linarith)
  have hz' : -z ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hz.1]⟩
  have h₁ := endpoint_negative hx hy hz' (by linarith) (by linarith)
  have h₂ := endpoint_negative hy hx hz' (by linarith) (by linarith)
  have h₃ := endpoint_negative hz' hx hy (by linarith) (by linarith)
  have h₄ : z = 0 ∨ z = -1 := by rcases h₃ with t|t <;> [left;right] <;> linarith
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> rcases h₄ with rfl|rfl <;>
    (solve | norm_num | linarith)

lemma gram_equiv {u v : Fin 3 → E3} (hu : det u ≠ 0) (hv : det v ≠ 0)
    (hg : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (u i) (u j)) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∀ i, e (u i) = v i := by
  obtain ⟨B,rfl⟩ := basis_of_det hu
  obtain ⟨C,rfl⟩ := basis_of_det hv
  let f := B.equiv C (Equiv.refl (Fin 3))
  have he (i : Fin 3) : f (B i) = C i := B.equiv_apply i C (Equiv.refl _)
  have hf (x y) : inner ℝ (f x) (f y) = inner ℝ x y := by
    rw [← B.sum_repr x,← B.sum_repr y]
    simp only [map_sum,map_smul,he,inner_sum,sum_inner,real_inner_smul_left,
      real_inner_smul_right,hg]
  exact ⟨f.isometryOfInner hf,he⟩

lemma map_span {u v : Fin 3 → E3} {e : E3 ≃ₗᵢ[ℝ] E3} (he : ∀ i, e (u i) = v i)
    (x : E3) : x ∈ lattice u ↔ e x ∈ lattice v := by
  unfold lattice
  rw [Submodule.mem_span_range_iff_exists_fun ℤ,Submodule.mem_span_range_iff_exists_fun ℤ]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,by simp [he]⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,e.injective ?_⟩
    simpa [he] using hz

lemma fcc_gram (i j : Fin 3) :
    inner ℝ (fcc i) (fcc j) = if i=j then (4:ℝ) else 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [fcc,Real.mul_self_sqrt] <;> norm_num

lemma fcc_congruent {v : Fin 3 → E3}
    (hn : ∀ i, ‖v i‖^2 = 4) (h1 : inner ℝ (v 0) (v 1) = 2)
    (h2 : inner ℝ (v 0) (v 2) = 2) (h3 : inner ℝ (v 1) (v 2) = 2) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∀ x, x ∈ lattice fcc ↔ e x ∈ lattice v := by
  have hd : det v ≠ 0 := by
    have h := gram_formula v
    simp only [hn,h1,h2,h3] at h
    intro hz
    rw [hz] at h
    norm_num at h
  have he (i j : Fin 3) : inner ℝ (v i) (v j) = inner ℝ (fcc i) (fcc j) := by
    rw [fcc_gram]
    have p := (real_inner_comm (v 1) (v 0)).symm.trans h1
    have q := (real_inner_comm (v 2) (v 0)).symm.trans h2
    have r := (real_inner_comm (v 2) (v 1)).symm.trans h3
    fin_cases i <;> fin_cases j <;> norm_num [real_inner_self_eq_norm_sq,hn] <;> assumption
  obtain ⟨e,h⟩ := gram_equiv fcc_regular hd he
  exact ⟨e,map_span h⟩

lemma lattice_triple (a b c : E3) :
    lattice ![a,b,c] = Submodule.span ℤ ({a,b,c} : Set E3) := by
  unfold lattice
  congr 1
  ext x
  simp [eq_comm]
  tauto

lemma third_shift (a b c : E3) : lattice ![a,b,a+c] = lattice ![a,b,c] := by
  have A := column_mem ![a,b,c] 0
  have B := column_mem ![a,b,c] 1
  have C := column_mem ![a,b,c] 2
  have U := column_mem ![a,b,a+c] 0
  have V := column_mem ![a,b,a+c] 1
  have W := column_mem ![a,b,a+c] 2
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact A
    · exact B
    · exact Submodule.add_mem _ A C
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact U
  · exact V
  · have h : c ∈ lattice ![a,b,a+c] :=
      ((lattice ![a,b,a+c]).add_mem_iff_right (show a ∈ lattice ![a,b,a+c] from U)).mp W
    exact h

lemma third_flip (a b c : E3) : lattice ![a,b,-c] = lattice ![a,b,c] := by
  apply signed_lattice
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fcc_path {a b c : E3} (ha : ‖a‖^2 = 4) (hb : ‖b‖^2 = 4)
    (hc : ‖c‖^2 = 4) (hp : inner ℝ a b = 2) (hq : inner ℝ b c = 0)
    (hs : inner ℝ a c = 2 ∨ inner ℝ a c = -2) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∀ x, x ∈ lattice fcc ↔ e x ∈ lattice ![a,b,c] := by
  have hx : ∃ d, ‖d‖^2 = 4 ∧ inner ℝ a d = -2 ∧ inner ℝ b d = 0 ∧
      lattice ![a,b,d] = lattice ![a,b,c] := by
    rcases hs with h|h
    · exact ⟨-c,by simpa using hc,by rw [inner_neg_right,h],
        by rw [inner_neg_right,hq,neg_zero],third_flip a b c⟩
    exact ⟨c,hc,h,hq,rfl⟩
  obtain ⟨d,hd,had,hbd,hl⟩ := hx
  rw [← hl,← third_shift a b d]
  apply fcc_congruent
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · change ‖a+d‖^2 = 4
      rw [norm_add_sq_real,ha,hd,had]
      norm_num
  · exact hp
  · change inner ℝ a (a+d) = 2
    rw [inner_add_right,real_inner_self_eq_norm_sq,ha,had]
    norm_num
  · change inner ℝ b (a+d) = 2
    rw [inner_add_right,real_inner_comm a b,hp,hbd,add_zero]

lemma minimum_congruent {u : Fin 3 → E3} (hn : ∀ i, ‖u i‖^2 = 4)
    (hx : 0 ≤ inner ℝ (u 0) (u 1)) (hy : 0 ≤ inner ℝ (u 0) (u 2))
    (hm : ∀ j : Fin 3, ∀ z : Fin 3 → ℤ, z j = 1 → ‖u j‖ ≤ ‖∑ i, z i • u i‖)
    (hd : (det u)^2 = 32) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∀ x, x ∈ lattice fcc ↔ e x ∈ lattice u := by
  obtain ⟨p,q,r,s,t⟩ := pair_bounds hm
  have h := gram_formula u
  simp only [hn,hd] at p q r s t h
  let x := inner ℝ (u 0) (u 1)/2
  let y := inner ℝ (u 0) (u 2)/2
  let z := inner ℝ (u 1) (u 2)/2
  have hp : x ∈ Icc (0:ℝ) 1 := by unfold x; constructor <;> linarith
  have hq : y ∈ Icc (0:ℝ) 1 := by unfold y; constructor <;> linarith
  have hr : z ∈ Icc (-1:ℝ) 1 := by unfold z; constructor <;> linarith
  have ht := contact_pattern hp hq hr (by unfold x y z; linarith)
    (by unfold x y z; linarith)
  have he : u = ![u 0,u 1,u 2] := by funext i; fin_cases i <;> rfl
  have hu : lattice u = Submodule.span ℤ ({u 0,u 1,u 2} : Set E3) := by
    rw [← lattice_triple,← he]
  have h01 : inner ℝ (u 1) (u 0) = 2*x := by unfold x; rw [real_inner_comm]; ring
  have h02 : inner ℝ (u 2) (u 0) = 2*y := by unfold y; rw [real_inner_comm]; ring
  have h12 : inner ℝ (u 2) (u 1) = 2*z := by unfold z; rw [real_inner_comm]; ring
  have t1 : inner ℝ (u 0) (u 1) = 2*x := by unfold x; ring
  have t2 : inner ℝ (u 0) (u 2) = 2*y := by unfold y; ring
  have t3 : inner ℝ (u 1) (u 2) = 2*z := by unfold z; ring
  have h₁ : lattice u = lattice ![u 2,u 0,u 1] := by
    rw [hu,lattice_triple]
    congr 1
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have h₂ : lattice u = lattice ![u 1,u 0,u 2] := by
    rw [hu,lattice_triple]
    congr 1
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rcases ht with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact fcc_congruent hn (by linarith) (by linarith) (by linarith)
  · rw [hu,← lattice_triple]
    exact fcc_path (hn 0) (hn 1) (hn 2) (by linarith) (by linarith) (Or.inl (by linarith))
  · rw [h₁]
    exact fcc_path (hn 2) (hn 0) (hn 1) (by linarith) (by linarith) (Or.inl (by linarith))
  · rw [h₁]
    exact fcc_path (hn 2) (hn 0) (hn 1) (by linarith) (by linarith) (Or.inr (by linarith))
  · rw [h₂]
    exact fcc_path (hn 1) (hn 0) (hn 2) (by linarith) (by linarith) (Or.inl (by linarith))
  · rw [h₂]
    exact fcc_path (hn 1) (hn 0) (hn 2) (by linarith) (by linarith) (Or.inr (by linarith))

lemma divergence_trace (φ : E3 → E3) (x : E3) :
    divergence φ x = LinearMap.trace ℝ E3 (fderiv ℝ φ x).toLinearMap := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
  unfold divergence
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [e]

lemma divergence_turn (e : E3 ≃ₗᵢ[ℝ] E3) {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ)
    (x : E3) : divergence (e ∘ φ ∘ e.symm) (e x) = divergence φ x := by
  have h := (hφ.differentiable one_ne_zero (e.symm (e x))).hasFDerivAt
  have dh := e.hasFDerivAt.comp (e x) (h.comp (e x) e.symm.hasFDerivAt)
  rw [divergence_trace,divergence_trace,dh.fderiv,e.symm_apply_apply]
  exact LinearMap.trace_conj' (fderiv ℝ φ x).toLinearMap e.toLinearEquiv

lemma perimeter_pullback (e : E3 ≃ₗᵢ[ℝ] E3) (D : Set E3) :
    perimeter (e ⁻¹' D) ≤ perimeter D := by
  refine iSup_le fun φ => iSup_le fun h => ?_
  let ψ := e ∘ φ ∘ e.symm
  have hψ : ContDiff ℝ 1 ψ := e.contDiff.comp (h.1.comp e.symm.contDiff)
  have cψ : HasCompactSupport ψ :=
    (h.2.1.comp_homeomorph e.symm.toHomeomorph).comp_left (map_zero e)
  have bψ (x) : ‖ψ x‖ ≤ 1 := by
    simpa [ψ] using h.2.2 (e.symm x)
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hi := (e.measurePreserving.restrict_preimage_emb he D).integral_comp he (divergence ψ)
  have hdiv (x) : divergence ψ (e x) = divergence φ x := divergence_turn e h.1 x
  simp_rw [hdiv] at hi
  rw [hi]
  exact le_iSup_of_le ψ (le_iSup_of_le ⟨hψ,cψ,bψ⟩ le_rfl)

lemma pull_domain {u v : Fin 3 → E3} {e : E3 ≃ₗᵢ[ℝ] E3}
    (he : ∀ x, x ∈ lattice u ↔ e x ∈ lattice v)
    {D : Set E3} (hD : IsAddFundamentalDomain (lattice v) D volume) :
    IsAddFundamentalDomain (lattice u) (e ⁻¹' D) volume := by
  have hp := e.measurePreserving.quasiMeasurePreserving
  refine ⟨hD.nullMeasurableSet.preimage hp,?_,?_⟩
  · filter_upwards [hp.ae hD.ae_covers] with x hx
    obtain ⟨g,hg⟩ := hx
    have hu : e.symm g ∈ lattice u := (he _).mpr (by rw [e.apply_symm_apply]; exact g.property)
    refine ⟨⟨e.symm g,hu⟩,?_⟩
    change e (e.symm g + x) ∈ D
    rw [map_add, e.apply_symm_apply]
    exact hg
  intro a b hne
  let A : lattice v := ⟨e a,(he a).mp a.property⟩
  let B : lattice v := ⟨e b,(he b).mp b.property⟩
  have hab : A ≠ B := fun h => hne (Subtype.ext (e.injective (congrArg Subtype.val h)))
  have hd : volume (e ⁻¹' ((A +ᵥ D) ∩ (B +ᵥ D))) = 0 := by
    rw [e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]
    exact hD.aedisjoint hab
  change volume ((a +ᵥ e ⁻¹' D) ∩ (b +ᵥ e ⁻¹' D)) = 0
  refine measure_mono_null ?_ hd
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_vadd_set.mp hx.1
  obtain ⟨z,hz,hxz⟩ := mem_vadd_set.mp hx.2
  change (a:E3) + y = x at hxy
  change (b:E3) + z = x at hxz
  exact ⟨mem_vadd_set.mpr ⟨e y,hy,(map_add e (a:E3) y).symm.trans (congrArg e hxy)⟩,
    mem_vadd_set.mpr ⟨e z,hz,(map_add e (b:E3) z).symm.trans (congrArg e hxz)⟩⟩

lemma transport_cell {u v : Fin 3 → E3} {e : E3 ≃ₗᵢ[ℝ] E3}
    (he : ∀ x, x ∈ lattice u ↔ e x ∈ lattice v)
    {D : Set E3} (hD : IsAddFundamentalDomain (lattice v) D volume)
    (hc : ∃ c : E3, volume (Metric.ball c 1 \ D) = 0) :
    leastArea u ≤ perimeter D := by
  obtain ⟨c,hc⟩ := hc
  have hm : volume (Metric.ball (e.symm c) 1 \ (e ⁻¹' D)) = 0 := by
    rw [← e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding] at hc
    refine measure_mono_null ?_ hc
    rintro x ⟨hx,hx'⟩
    refine ⟨?_,hx'⟩
    rw [Metric.mem_ball,← e.symm.isometry.dist_eq,e.symm_apply_apply]
    exact hx
  exact iInf_le_of_le (e ⁻¹' D)
    (iInf_le_of_le ⟨pull_domain he hD, e.symm c,hm⟩ (perimeter_pullback e D))

/-- Sharp three-dimensional isoperimetry, for the exact variational perimeter. -/
def H1 : Prop :=
  ∀ D : Set E3, NullMeasurableSet D volume → volume D ≠ ∞ → perimeter D ≠ ∞ →
    36 * Real.pi * (volume.real D)^2 ≤ (perimeter D).toReal^3

/-- Reference bound. An admissible competitor suffices. -/
def H2 : Prop :=
  leastArea fcc ≤ ENNReal.ofReal (12 * Real.sqrt 2)

/-- The residual comparison in a bounded, reduced set of bases. The minimum-volume
case, including every rotation and reflection of FCC, has been removed. The
competitor can be disconnected, unbounded and nonconvex. -/
def H3 : Prop :=
  ∀ u : Fin 3 → E3, ‖u 0‖ = 2 → Monotone (fun i => ‖u i‖) →
    0 ≤ inner ℝ (u 0) (u 1) → 0 ≤ inner ℝ (u 0) (u 2) →
    (∀ j : Fin 3, ∀ z : Fin 3 → ℤ, z j = 1 → ‖u j‖ ≤ ‖∑ i, z i • u i‖) →
    (∀ v ∈ lattice u, v ≠ 0 → 2 ≤ ‖v‖) →
    32 < (det u)^2 → Real.pi * (det u)^2 < 96 * Real.sqrt 2 →
    12 * ‖u 2‖^2 - 16 ≤ (det u)^2 → ‖u 2‖^2 < 5 →
    ∀ D : Set E3, IsAddFundamentalDomain (lattice u) D volume →
      (∃ c : E3, volume (Metric.ball c 1 \ D) = 0) →
      36 * Real.pi * (det u)^2 ≤ (perimeter D).toReal^3 →
      perimeter D < ENNReal.ofReal (12 * Real.sqrt 2) → leastArea fcc ≤ perimeter D

theorem main : H1 → H2 → H3 → type_of% @OMA.S_least_surface_cells_around_unit_spheres_fcc.main := by
  intro iso ref compare b hb hs ht
  obtain ⟨u,hl,hu,ho,hx,hy,hm⟩ := oriented hb
  have hd : det u ≠ 0 := abs_pos.mp (hu.symm ▸ abs_pos.mpr hb)
  rw [← hl] at hs ht
  have h := norm_floor hd hs 0
  obtain ⟨hf,hd'⟩ := reduced_floor ho hx hy hm h
  unfold leastArea
  rw [← hl]
  refine le_iInf fun D => le_iInf fun hD => ?_
  rcases hd'.eq_or_lt with eq|lt
  · have hn (i : Fin 3) : ‖u i‖^2 = 4 := by
      have hlo := norm_floor hd hs i
      have hhi : ‖u i‖^2 ≤ ‖u 2‖^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ho (by omega)) 2
      nlinarith
    obtain ⟨e,he⟩ := minimum_congruent hn hx hy hm eq.symm
    exact transport_cell he hD.1 hD.2
  by_cases hp : perimeter D < ENNReal.ofReal (12 * Real.sqrt 2)
  · have hV := domain_volume hd hD.1
    have hfin : volume D ≠ ∞ := by rw [hV]; exact ENNReal.ofReal_ne_top
    have hP := iso D hD.1.nullMeasurableSet hfin (hp.trans_le le_top).ne
    rw [measureReal_def,hV,ENNReal.toReal_ofReal (abs_nonneg _),sq_abs] at hP
    have ht' := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hp
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 12 * Real.sqrt 2)] at ht'
    have hq := pow_lt_pow_left₀ ht' ENNReal.toReal_nonneg (by decide : (3:ℕ) ≠ 0)
    have heq : (12 * Real.sqrt 2)^3 = 36 * (96 * Real.sqrt 2) := by
      linarith [congrArg (fun a => a * Real.sqrt 2) rho_sq]
    have hvol : Real.pi * (det u)^2 < 96 * Real.sqrt 2 := by linarith
    have hr : Real.sqrt 2 < 10/7 := by nlinarith [rho_sq]
    have hi : (det u)^2 < 44 := by
      linarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_d2.le) (sq_nonneg (det u))]
    have hc : ‖u 2‖^2 < 5 := by linarith
    exact compare u (realizes_shortest ho hm h hc.le hd' ht) ho hx hy hm hs
      lt hvol hf hc D hD.1 hD.2 hP hp
  exact le_trans ref (le_of_not_gt hp)

end OMA.R_least_surface_cells_around_unit_spheres_fcc_R1
