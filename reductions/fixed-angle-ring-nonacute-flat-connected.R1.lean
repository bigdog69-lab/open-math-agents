import OMAStatements.S_fixed_angle_ring_nonacute_flat_connected

-- Credit: @bigdog69-lab
-- Source: https://erikdemaine.org/papers/Flat2Flat_ISAAC2002/paper.pdf
-- Aloupis et al., Table 1, closed chains with nonacute angles.
-- The pairs discussed in the project desk notes motivated this approach.
-- In particular @brownjasonlee gave the mixed-angle octagon and described
-- the limitations of flips preserving a common projection.

/-!
# Flat rings by a moving projection

A pair of placements can be written as X + p A and X + q B, where X is
a drawing in a common plane and p,q are signed heights at the vertices.
Choose the placements up to congruence. The bar tests apply to the edges
and the short diagonals joining neighbors of each vertex. They are the
vanishing of one quadratic coefficient per bar. We connect the two
placements whenever these tests hold and the heights at any two points
of the drawing with the same projection have consistent weak order.
The order is checked on whole segments.

The remaining cases separate failure of all such metric representations
from the problem of avoiding a collision in a metric-compatible motion.
Neither hypothesis is claimed here. The construction works even without
the restriction on the angles. Translation and orientation choices are
justified by connectedness of each congruence class of flat rings.
-/

namespace OMA.R_fixed_angle_ring_nonacute_flat_connected_R1

open OMA.S_fixed_angle_ring_nonacute_flat_connected EuclideanGeometry
open scoped RealInnerProductSpace

section
variable {m : ℕ} {l a : Fin m → ℝ}

lemma match_angles {v w : Fin m → E3} (ml : ∀ i, 0 < l i)
    (hv : v ∈ configurations l a)
    (len : ∀ i, dist (w i) (w (finRotate m i)) = l i)
    (chord : ∀ i, dist (w ((finRotate m).symm i)) (w (finRotate m i)) =
      dist (v ((finRotate m).symm i)) (v (finRotate m i))) (i : Fin m) :
    angle (w ((finRotate m).symm i)) (w i) (w (finRotate m i)) = a i := by
  let j := (finRotate m).symm i
  let k := finRotate m i
  have wj : dist (w j) (w i) = l j := by simpa only [j,Equiv.apply_symm_apply] using len j
  have vj : dist (v j) (v i) = l j := by simpa only [j,Equiv.apply_symm_apply] using hv.1 j
  have a₁ := law_cos (w j) (w i) (w k)
  have a₂ := law_cos (v j) (v i) (v k)
  rw [show dist (w j) (w k) = dist (v j) (v k) from chord i, wj,dist_comm (w k),len i] at a₁
  rw [vj,dist_comm (v k),hv.1 i] at a₂
  rw [← hv.2.1 i]
  apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  have g : 0 < 2 * l j * l i := mul_pos (mul_pos (by norm_num) (ml j)) (ml i)
  apply mul_left_cancel₀ g.ne'
  change 2 * l j * l i * Real.cos (angle (w j) (w i) (w k)) =
    2 * l j * l i * Real.cos (angle (v j) (v i) (v k))
  linarith only [a₁,a₂]

lemma chords_equal {v w : Fin m → E3}
    (hv : v ∈ configurations l a) (hw : w ∈ configurations l a) (i : Fin m) :
    dist (w ((finRotate m).symm i)) (w (finRotate m i)) =
    dist (v ((finRotate m).symm i)) (v (finRotate m i)) := by
  let j := (finRotate m).symm i
  let k := finRotate m i
  have wj : dist (w j) (w i) = l j := by simpa only [j,Equiv.apply_symm_apply] using hw.1 j
  have vj : dist (v j) (v i) = l j := by simpa only [j,Equiv.apply_symm_apply] using hv.1 j
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [sq,sq,law_cos (w j) (w i) (w k),law_cos (v j) (v i) (v k),wj,vj,dist_comm (w k),dist_comm (v k),
    hw.1 i,hv.1 i,hw.2.1 i,hv.2.1 i]
end

section
open Submodule
variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

lemma distance_move (R : E3 ≃ₗᵢ[ℝ] E3) (p q x y : E3) :
    dist (R (x-p) + q) (R (y-p) + q) = dist x y := by
  rw [dist_add_right, R.isometry.dist_eq, dist_sub_right]

lemma rigid_preimage (R : E3 ≃ₗᵢ[ℝ] E3) (p q x y z : E3)
    (h : z ∈ segment ℝ (R (x-p) + q) (R (y-p) + q)) :
    ∃ u ∈ segment ℝ x y, R (u-p) + q = z := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨_,⟨t,ht,rfl⟩,?_⟩
  rw [add_sub_right_comm, map_add,R.map_smul,
    add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right,add_right_comm]

lemma move_all (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (R : E3 ≃ₗᵢ[ℝ] E3) (p q : E3) :
    (fun i => R (v i-p)+q) ∈ configurations l a := by
  have k (i : Fin m) :
      dist (R (v i-p)+q) (R (v (finRotate m i)-p)+q) = l i :=
    (distance_move _ _ _ _ _).trans (hv.1 i)
  have inj {x y : E3} (h : R (x-p)+q = R (y-p)+q) : x = y :=
    sub_left_inj.mp (R.injective (add_right_cancel h))
  refine ⟨k,match_angles (w:=fun i => R (v i-p)+q) ml hv k (fun i => distance_move R p q (v ((finRotate m).symm i)) (v (finRotate m i))),?_,?_⟩
  · intro i j e z hz
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i) (v (finRotate m i)) _ hz.1
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j) (v (finRotate m j)) _ hz.2
    have r := inj (b.trans c.symm)
    subst y
    have ex : x = v j := hv.2.2.1 i j e ⟨u,t⟩
    exact Set.mem_singleton_iff.mpr (by rw [← b,ex])
  · intro i j n l₁ l₂
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i) (v (finRotate m i)) _ hz
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j) (v (finRotate m j)) _ hz'
    have r := inj (b.trans c.symm)
    subst y
    exact Set.disjoint_left.mp (hv.2.2.2 i j n l₁ l₂) u t

lemma get_normal (h : IsFlat v) :
    ∃ n : E3, n ≠ 0 ∧ ∀ i j, ⟪v i-v j,n⟫ = 0 := by
  have bad : (vectorSpan ℝ (Set.range v))ᗮ ≠ ⊥ := by
    intro e
    unfold IsFlat at h
    rw [orthogonal_eq_bot_iff.mp e] at h
    simp [E3] at h
  obtain ⟨n,hn,t⟩ := exists_mem_ne_zero_of_ne_bot bad
  exact ⟨n,t,fun i j => (mem_orthogonal _ _).mp hn _
    (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j))⟩

lemma mirror_moves (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    {n : E3} (hn : n ≠ 0) (perp : ∀ i j, ⟪v i-v j,n⟫ = 0)
    (i : Fin m) {d : E3} (hd : d ≠ 0) (q : E3) :
    JoinedIn (configurations l a) v (fun j => (ℝ ∙ d)ᗮ.reflection (v j-v i)+q) := by
  have dim : 1 < Module.rank ℝ E3 := Module.one_lt_rank_of_one_lt_finrank (by simp [E3])
  have con := isPathConnected_compl_singleton_of_one_lt_rank dim (0:E3)
  obtain ⟨γ,g⟩ := con.joinedIn n (Set.mem_compl_singleton_iff.mpr hn)
    d (Set.mem_compl_singleton_iff.mpr hd)
  let path := fun t : unitInterval => fun j =>
    (ℝ ∙ γ t)ᗮ.reflection (v j-v i) + (v i + (t:ℝ) • (q-v i))
  have a0 : path 0 = v := by
    funext j
    dsimp only [path]
    rw [γ.source,Submodule.reflection_eq_self_iff _ |>.mpr
      (mem_orthogonal_singleton_iff_inner_left.mpr (perp j i))]
    simp
  have a1 : path 1 = fun j => (ℝ ∙ d)ᗮ.reflection (v j-v i)+q := by
    funext j
    simp [path]
  have cont : Continuous path := by
    apply continuous_pi_iff.mpr
    intro j
    have cn : ∀ t, ‖γ t‖ ^ 2 ≠ (0:ℝ) := fun t =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp (g t)))
    simp only [path,reflection_orthogonal_apply,reflection_singleton_apply,RCLike.ofReal_real_eq_id,
      id_eq]
    fun_prop (disch := exact cn _)
  exact ⟨⟨⟨path,cont⟩,a0,a1⟩,fun _ => move_all ml hv _ _ _⟩
end

section
variable {m : ℕ} {l a : Fin m → ℝ} {v w : Fin m → E3}

/-- Composing reflections is enough. Fix a prescribed list of vertices
one at a time, moving the whole ring by an isometry at every instant. -/
lemma placements (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (flat : IsFlat v)
    (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) (S : Finset (Fin m)) :
    ∃ (u : Fin m → E3) (n : E3), JoinedIn (configurations l a) v u ∧
      n ≠ 0 ∧ (∀ i j, ⟪u i-u j,n⟫ = 0) ∧ (∀ i j, dist (u i) (u j) = dist (w i) (w j)) ∧
      ∀ i ∈ S, u i = w i := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨n,hn,t⟩ := get_normal flat
    exact ⟨v,n,JoinedIn.refl hv,hn,t,eq,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨u,n,j,hn,perp,metric,fixed⟩ := ih
    by_cases hi : u i = w i
    · refine ⟨u,n,j,hn,perp,metric,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact hi
      exact fixed k h
    let d := w i-u i
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
    let R := (ℝ ∙ d)ᗮ.reflection
    let y := fun k => R (u k-u i) + w i
    have go : JoinedIn (configurations l a) u y :=
      mirror_moves ml j.target_mem hn perp i hd (w i)
    have t : R n ≠ 0 := fun e => hn (R.injective (e.trans (map_zero R).symm))
    refine ⟨y,R n,j.trans go,t,?_,?_,?_⟩
    · intro k l'
      dsimp only [y]
      rw [add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right,R.inner_map_map]
      exact perp k l'
    · intro k r
      exact (distance_move _ _ _ _ _).trans (metric k r)
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · simp [y]
    have e := metric k i
    rw [← fixed k h,dist_eq_norm,dist_eq_norm] at e
    have a := Submodule.reflection_sub e
    rw [sub_sub_sub_cancel_left] at a
    change (ℝ ∙ (w i-u i))ᗮ.reflection (u k-u i)+w i = w k
    rw [a,sub_add_cancel,fixed k h]

theorem congruent_path (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a)
    (flat : IsFlat v) (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    JoinedIn (configurations l a) v w := by
  obtain ⟨u,_,j,_,_,_,e⟩ := placements ml hv flat eq Finset.univ
  rw [← show u = w from funext fun i => e i (Finset.mem_univ i)]
  exact j
end

/-- No pair of congruent placements admits the two direction vectors
and the local bar identities. Only the geometry of the vertices enters. -/
def H1 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → (∀ i, 0 < l i) →
  (∀ i, Real.pi/2 ≤ a i ∧ a i ≤ Real.pi) →
  ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
  (¬ ∃ (n A B : E3) (X : Fin m → E3) (p q : Fin m → ℝ),
    ‖n‖ = 1 ∧ A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧
    ⟪A,n⟫ = 0 ∧ ⟪B,n⟫ = 0 ∧ (∀ i, ⟪X i,n⟫ = 0) ∧
    (let P := fun i => X i + p i • A
     let Q := fun i => X i + q i • B
     let bar := fun i j =>
       ‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
       ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫
     (∀ i j, dist (v i) (v j) = dist (P i) (P j)) ∧
     (∀ i j, dist (w i) (w j) = dist (Q i) (Q j)) ∧
     ∀ i, bar i (finRotate m i) ∧ bar ((finRotate m).symm i) (finRotate m i))) →
   JoinedIn (configurations l a) v w

/-- Metric-compatible data for which the order of two points over
the same projected point is reversed. Seek a way around that collision. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → (∀ i, 0 < l i) →
  (∀ i, Real.pi/2 ≤ a i ∧ a i ≤ Real.pi) →
  ∀ (n A B : E3) (X : Fin m → E3) (p q : Fin m → ℝ),
    ‖n‖ = 1 → A ≠ 0 → B ≠ 0 → A ≠ B →
    ⟪A,n⟫ = 0 → ⟪B,n⟫ = 0 → (∀ i, ⟪X i,n⟫ = 0) →
    let P := fun i => X i + p i • A
    let Q := fun i => X i + q i • B
    let bar := fun i j =>
      ‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
      ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫
    let r := fun i => (X i,p i,q i)
    let lines := fun i => segment ℝ (r i) (r (finRotate m i))
    P ∈ configurations l a → Q ∈ configurations l a →
    (∀ i, bar i (finRotate m i) ∧ bar ((finRotate m).symm i) (finRotate m i)) →
    (∃ i j, ∃ u ∈ lines i, ∃ v ∈ lines j, u.1 = v.1 ∧ (u.2.1-v.2.1)*(u.2.2-v.2.2) < 0) →
    JoinedIn (configurations l a) P Q

section
variable {m : ℕ} {l a : Fin m → ℝ}
variable {A B n : E3} {t : ℝ}

/-- The added square-root term makes the squared length affine,
while keeping the component off the plane positive in the interior. -/
lemma direction (unit : ‖n‖ = 1) (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n‖^2 =
      (1-t)*‖A‖^2 + t*‖B‖^2 := by
  have g := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg ‖A-B‖)
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, an, bn,
    norm_smul,Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt g, unit]
  rw [norm_sub_sq_real]
  ring

lemma charge (x y : E3) (p : ℝ) :
    ‖x+p • y‖^2 = ‖x‖^2 + p*(‖y‖^2*p+2*⟪x,y⟫) := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma numeric {a b r s p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : p*(a*p+2*r)=q*(b*q+2*s))
    (bar : a*p=b*q ∨ a*p+2*r=b*q+2*s) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let u := (1-t)*a*p+t*b*q
    let k := (1-t)*a+t*b
    u/k * (k*(u/k) + 2*((1-t)*r+t*s)) = p*(a*p+2*r) := by
  intro u k
  have hk : 0 < k := by
    rcases ht.1.eq_or_lt with z|z
    · unfold k
      rw [← z];simpa
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos z hb)
  have g := hk.ne'
  rw [mul_div_cancel₀ _ g, div_mul_eq_mul_div,div_eq_iff g]
  have z : (a*p-b*q)*(a*p+2*r-(b*q+2*s)) = 0 :=
    bar.elim (fun h => mul_eq_zero.mpr (.inl (sub_eq_zero.mpr h)))
      (fun h => mul_eq_zero.mpr (.inr (sub_eq_zero.mpr h)))
  unfold u k
  linear_combination -t*b*e - t*(1-t)*z

lemma keep_length {x : E3} {p q : ℝ}
    (unit : ‖n‖ = 1) (ha : A ≠ 0) (hb : B ≠ 0)
    (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0) (xn : ⟪x,n⟫ = 0)
    (e : ‖x+p • A‖ = ‖x+q • B‖)
    (bar : ‖A‖^2*p = ‖B‖^2*q ∨ ‖A‖^2*p+2*⟪x,A⟫ = ‖B‖^2*q+2*⟪x,B⟫)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let u := (1-t)*‖A‖^2*p + t*‖B‖^2*q
    let d := (1-t)*‖A‖^2 + t*‖B‖^2
    let N := (1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n
    ‖x+(u/d) • N‖ = ‖x+p • A‖ := by
  have g := congrArg (fun d : ℝ => d^2) e
  dsimp only at g ⊢
  rw [charge,charge] at g
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [charge,charge x A p,direction unit an bn ht]
  simp only [inner_add_right,real_inner_smul_right,xn,mul_zero,add_zero]
  exact congrArg (fun d => ‖x‖^2+d) (numeric
    (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_pos_of_pos (norm_pos_iff.mpr hb))
    (add_left_cancel g) bar ht)
end

section
variable {m : ℕ} {l a : Fin m → ℝ}
variable {A B n N : E3} {d r s : ℝ}

/-- Map an edge of the labelled polygon onto its swept image. -/
lemma lift_to_wire (u v : E3 × ℝ × ℝ) (N : E3) (r s d : ℝ) :
    let F := fun x : E3 × ℝ × ℝ => x.1 + ((r*x.2.1+s*x.2.2)/d) • N
    ∀ z ∈ segment ℝ (F u) (F v), ∃ x ∈ segment ℝ u v, F x = z := by
  intro F z h
  rw [segment_eq_image'] at h
  obtain ⟨t,ht,rfl⟩ := h
  rw [segment_eq_image']
  refine ⟨_,⟨t,ht,rfl⟩,?_⟩
  change u.1+t • (v.1-u.1) +
    ((r*(u.2.1+t*(v.2.1-u.2.1))+s*(u.2.2+t*(v.2.2-u.2.2)))/d) • N = _
  unfold F
  simp only [div_eq_mul_inv]
  module

lemma base_wire {u v : E3 × ℝ × ℝ} {x : E3 × ℝ × ℝ} (A : E3)
    (h : x ∈ segment ℝ u v) :
    x.1+x.2.1 • A ∈ segment ℝ (u.1+u.2.1 • A) (v.1+v.2.1 • A) := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨t,ht,?_⟩
  change _ = u.1 + t • (v.1-u.1) + (u.2.1+t*(v.2.1-u.2.1)) • A
  module

lemma base_inj {u v : E3 × ℝ × ℝ} {x : E3 × ℝ × ℝ}
    (h : x ∈ segment ℝ u v)
    (ne : u.1+u.2.1 • A ≠ v.1+v.2.1 • A)
    (e : x.1+x.2.1 • A = u.1+u.2.1 • A) : x = u := by
  rw [segment_eq_image'] at h
  obtain ⟨t,ht,rfl⟩ := h
  have g : u.1+u.2.1 • A + t • ((v.1+v.2.1 • A) - (u.1+u.2.1 • A)) =
      u.1+u.2.1 • A := by
    refine Eq.trans ?_ e
    change _ = u.1 + t • (v.1-u.1) + (u.2.1+t*(v.2.1-u.2.1)) • A
    module
  have z := (smul_eq_zero.mp (add_eq_left.mp g)).resolve_right (sub_ne_zero.mpr (Ne.symm ne))
  simp [z]

lemma base_perp {u v x : E3 × ℝ × ℝ} (h : x ∈ segment ℝ u v)
    (a : ⟪u.1,n⟫ = 0) (b : ⟪v.1,n⟫ = 0) : ⟪x.1,n⟫ = 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨t,_,rfl⟩ := h
  change ⟪u.1 + t • (v.1-u.1),n⟫ = 0
  rw [inner_add_left,real_inner_smul_left,inner_sub_left,a,b]
  ring

lemma fibre_order {p q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r*p+s*q = 0) (e : 0 ≤ p*q) : p = 0 ∧ q = 0 := by
  have a : r*p^2+s*(p*q) = 0 := by linear_combination p*h
  have z : p=0 := by
    by_contra t
    exact (add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero t))
      (mul_nonneg hs.le e)).ne' a
  rw [z,mul_zero,zero_add] at h
  exact ⟨z,(mul_eq_zero.mp h).resolve_left hs.ne'⟩

lemma line_inj (hn : 0 < ⟪N,n⟫) (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    {x y : E3 × ℝ × ℝ} (hx : ⟪x.1,n⟫ = 0) (hy : ⟪y.1,n⟫ = 0)
    (eq : x.1 + ((r*x.2.1+s*x.2.2)/d) • N = y.1 + ((r*y.2.1+s*y.2.2)/d) • N)
    (clean : x.1 = y.1 → 0 ≤ (x.2.1-y.2.1)*(x.2.2-y.2.2)) :
    x = y := by
  have e := congrArg (fun v => inner ℝ v n) eq
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hx,hy,
    zero_add,zero_add] at e
  have f := mul_right_cancel₀ hn.ne' e
  rw [f] at eq
  have a := add_right_cancel eq
  have g := (div_left_inj' hd.ne').mp f
  obtain ⟨b,c⟩ := fibre_order hr hs (by linarith only [g] :
    r*(x.2.1-y.2.1)+s*(x.2.2-y.2.2) = 0) (clean a)
  exact Prod.ext a (Prod.ext (sub_eq_zero.mp b) (sub_eq_zero.mp c))
end

section
variable {m : ℕ} {l a : Fin m → ℝ} {A B n N : E3} {t r s d : ℝ}

/-- Two preimages at a genuine interior time give the same label. -/
lemma contact (X : Fin m → E3) (p q : Fin m → ℝ)
    (xn : ∀ i, ⟪X i,n⟫ = 0) (hn : 0 < ⟪N,n⟫)
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (i j : Fin m) (z : E3) :
    let D := fun k => (X k,p k,q k)
    let L := fun k => segment ℝ (D k) (D (finRotate m k))
    let F := fun x : E3 × ℝ × ℝ => x.1 + ((r*x.2.1+s*x.2.2)/d) • N
    let v := fun k => F (D k)
    (∀ u ∈ L i, ∀ w ∈ L j, u.1 = w.1 → 0 ≤ (u.2.1-w.2.1)*(u.2.2-w.2.2)) →
    z ∈ edge v i → z ∈ edge v j → ∃ u ∈ L i, u ∈ L j ∧ F u = z := by
  intro D L F v order zi zj
  obtain ⟨x,hx,ex⟩ := lift_to_wire (D i) (D (finRotate m i)) N r s d z zi
  obtain ⟨y,hy,ey⟩ := lift_to_wire (D j) (D (finRotate m j)) N r s d z zj
  have ox := base_perp hx (xn i) (xn _)
  have oy := base_perp hy (xn j) (xn _)
  have e := line_inj hn hd hr hs ox oy (ex.trans ey.symm) (order x hx y hy)
  exact ⟨x,hx,e.symm ▸ hy,ex⟩

lemma no_cross (ml : ∀ i, 0 < l i) (X : Fin m → E3) (p q : Fin m → ℝ)
    (xn : ∀ i, ⟪X i,n⟫ = 0) (hn : 0 < ⟪N,n⟫)
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s) :
    let D := fun k => (X k,p k,q k)
    let L := fun k => segment ℝ (D k) (D (finRotate m k))
    let P := fun i => X i + p i • A
    let v := fun k => X k + ((r*p k+s*q k)/d) • N
    P ∈ configurations l a →
    (¬ ∃ i j, ∃ u ∈ L i, ∃ w ∈ L j, u.1 = w.1 ∧ (u.2.1-w.2.1)*(u.2.2-w.2.2) < 0) →
    (∀ i, dist (v i) (v (finRotate m i)) = l i) →
    (∀ i, dist (v ((finRotate m).symm i)) (v (finRotate m i)) =
      dist (P ((finRotate m).symm i)) (P (finRotate m i))) →
    v ∈ configurations l a := by
  intro D L P v start clean len diag
  have good (i j : Fin m) (u : E3 × ℝ × ℝ) (hu : u ∈ L i)
      (w : E3 × ℝ × ℝ) (hw : w ∈ L j) (e : u.1=w.1) :
      0 ≤ (u.2.1-w.2.1)*(u.2.2-w.2.2) :=
    le_of_not_gt fun g => clean ⟨i,j,u,hu,w,hw,e,g⟩
  have useLine (i : Fin m) (u : E3 × ℝ × ℝ) (hi : u ∈ L i) :
      u.1 + u.2.1 • A ∈ edge P i :=
    base_wire (u:=D i) (v:=D (finRotate m i)) (x:=u) A hi
  refine ⟨len,match_angles ml start len diag,?_,?_⟩
  · intro i j e z hz
    obtain ⟨u,hi,hj,g⟩ := contact X p q xn hn hd hr hs i j z (good i j) hz.1 hz.2
    have joint : u.1 + u.2.1 • A = P j :=
      start.2.2.1 i j e ⟨useLine i u hi,useLine j u hj⟩
    have nonzero : P j ≠ P (finRotate m j) :=
      dist_pos.mp (by rw [start.1 j];exact ml j)
    have h : u = D j := base_inj (A:=A) (u:=D j) (v:=D (finRotate m j)) (x:=u) hj nonzero joint
    rw [h] at g
    exact Set.mem_singleton_iff.mpr g.symm
  · intro i j n a b
    apply Set.disjoint_left.mpr
    intro z zi zj
    obtain ⟨u,hi,hj,_⟩ := contact X p q xn hn hd hr hs i j z (good i j) zi zj
    exact Set.disjoint_left.mp (start.2.2.2 i j n a b) (useLine i u hi) (useLine j u hj)
end

section
variable {m : ℕ} {l a : Fin m → ℝ}
variable {A B n : E3} {t : ℝ}

lemma rail_metric (X : Fin m → E3) (p q : Fin m → ℝ)
    (unit : ‖n‖ = 1) (ha : A ≠ 0) (hb : B ≠ 0)
    (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0) (xn : ∀ i, ⟪X i,n⟫ = 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : Fin m) :
    let P := fun i => X i + p i • A
    let Q := fun i => X i + q i • B
    let r := (1-t)*‖A‖^2
    let s := t*‖B‖^2
    let N := (1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n
    let v := fun k => X k + ((r*p k+s*q k)/(r+s)) • N
    (‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
      ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫) →
    dist (P i) (P j) = dist (Q i) (Q j) → dist (v i) (v j) = dist (P i) (P j) := by
  intro P Q r s N v bar e
  dsimp only [v,P,Q] at e ⊢
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm,add_sub_add_comm (X i) (q i • B),
    ← sub_smul,← sub_smul] at e
  have jn : ⟪X i-X j,n⟫=0 := by rw [inner_sub_left,xn,xn,sub_zero]
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm,add_sub_add_comm (X i) (p i • A),
    ← sub_smul, ← sub_smul]
  rw [show (r*p i+s*q i)/(r+s)-(r*p j+s*q j)/(r+s) =
      (r*(p i-p j)+s*(q i-q j))/(r+s) by ring]
  exact keep_length unit ha hb an bn jn e bar ht

lemma route (ml : ∀ i, 0 < l i) (X : Fin m → E3) (p q : Fin m → ℝ)
    (unit : ‖n‖ = 1) (ha : A ≠ 0) (hb : B ≠ 0) (ne : A ≠ B)
    (an : ⟪A,n⟫ = 0) (bn : ⟪B,n⟫ = 0) (xn : ∀ i, ⟪X i,n⟫ = 0) :
    let P := fun i => X i + p i • A
    let Q := fun i => X i + q i • B
    let bar := fun i j =>
      ‖A‖^2*(p i-p j) = ‖B‖^2*(q i-q j) ∨
      ‖A‖^2*(p i-p j) + 2*⟪X i-X j,A⟫ = ‖B‖^2*(q i-q j) + 2*⟪X i-X j,B⟫
    let d := fun i => (X i,p i,q i)
    let lines := fun i => segment ℝ (d i) (d (finRotate m i))
    P ∈ configurations l a → Q ∈ configurations l a →
    (∀ i, bar i (finRotate m i) ∧ bar ((finRotate m).symm i) (finRotate m i)) →
    (¬ ∃ i j, ∃ u ∈ lines i, ∃ v ∈ lines j, u.1 = v.1 ∧ (u.2.1-v.2.1)*(u.2.2-v.2.2) < 0) →
    JoinedIn (configurations l a) P Q := by
  intro P Q bar d lines start finish bars clean
  let r := fun t : ℝ => (1-t)*‖A‖^2
  let s := fun t : ℝ => t*‖B‖^2
  let N := fun t : ℝ => (1-t) • A + t • B + Real.sqrt (t*(1-t)*‖A-B‖^2) • n
  let v := fun (t : ℝ) k => X k + ((r t*p k+s t*q k)/(r t+s t)) • N t
  have a₀ := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have b₀ := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have e0 : v 0 = P := by
    funext i
    simp [v,r,s,N,P,mul_div_cancel_left₀ _ a₀.ne']
  have e1 : v 1 = Q := by
    funext i
    simp [v,r,s,N,Q,mul_div_cancel_left₀ _ b₀.ne']
  have pos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < r t+s t := by
    rcases ht.1.eq_or_lt with e|e
    · simpa [← e,r,s] using a₀
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) a₀.le) (mul_pos e b₀)
  apply JoinedIn.ofLine (f:=v) _ e0 e1
  · rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,e0]
      exact start
    rcases ht.2.eq_or_lt with k|k
    · rw [k,e1]
      exact finish
    have g : 0 < ⟪N t,n⟫ := by
      unfold N
      simp only [inner_add_left,real_inner_smul_left,an,bn,real_inner_self_eq_norm_sq,
        unit,one_pow,mul_zero,zero_add,mul_one]
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos e (sub_pos.mpr k))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))))
    have u := rail_metric X p q unit ha hb an bn xn ht
    have z : 0 < r t := mul_pos (sub_pos.mpr k) a₀
    have w : 0 < s t := mul_pos e b₀
    exact no_cross ml X p q xn g (pos t ht) z w start clean
      (fun i => (u _ _ (bars i).1 ((start.1 i).trans (finish.1 i).symm)).trans (start.1 i))
      (fun i => u _ _ (bars i).2 (chords_equal finish start i))
  · apply continuousOn_pi.mpr
    intro i
    have den : ∀ x ∈ unitInterval, r x + s x ≠ 0 := fun x h => (pos x h).ne'
    have ratio : ContinuousOn (fun t => (r t*p i + s t*q i)/(r t+s t)) unitInterval := by
      apply ContinuousOn.div _ _ den <;> unfold r s <;> fun_prop
    dsimp only [v,N]
    fun_prop
end

theorem main : H1 → H2 → type_of% @OMA.S_fixed_angle_ring_nonacute_flat_connected.main := by
  intro h1 h2 m l a hm ml ma v w hv hw fv fw
  by_contra bad
  have found := not_not.mp (mt (h1 m l a hm ml ma v w hv hw fv fw) bad)
  obtain ⟨n,A,B,X,p,q,unit,ha,hb,d,an,bn,xn,em,eq,bars⟩ := found
  let P := fun i => X i+p i • A
  let Q := fun i => X i+q i • B
  have j := congruent_path (w:=P) ml hv fv em
  have k := congruent_path (w:=Q) ml hw fw eq
  have u := j.target_mem
  have y := k.target_mem
  apply bad
  apply j.trans
  refine JoinedIn.trans ?_ k.symm
  by_contra hn
  have clean := mt (h2 m l a hm ml ma n A B X p q unit ha hb d an bn xn u y bars) hn
  exact hn (route ml X p q unit ha hb d an bn xn u y bars clean)

end OMA.R_fixed_angle_ring_nonacute_flat_connected_R1
