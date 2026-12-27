import SixFlat

-- Companion proof using the definitions in Chains.lean.
-- The reduction file uses type_of% for the project target.
-- Here the same target is written out verbatim.

-- Credit: @bigdog69-lab
-- Source: Aloupis et al., ISAAC 2002, Table 1, open chains.
-- https://erikdemaine.org/papers/Flat2Flat_ISAAC2002/paper.pdf
-- Original formal statement by @nlhoahiep.

/-!
# Sparse turn labels for flat states of open chains

Normalize the first edge in a horizontal drawing. The two end turns
are free. Keep a turn i only when the prefix and suffix length tests
both fail somewhere and there is no positive slope profile h reaching
the boundary D = 0 there. D is the squared area of the two adjacent
unit directions after projection along the vertical. Keep only relative
signs of nonconsecutive retained turns. Global reflection costs nothing.

H1 is the motion within a label. A construction is available using
small positive lifts, a common slope change at two neighboring turns,
and a tilt of a supported prefix or suffix. See project note 3236961
and its linked proof files for these tools.

H2 is a cut test on a finite set of labels. One pair of witnesses on
opposite sides of each nontrivial cut suffices. The witnesses can be
chosen freely, with any convenient end turns. No prescribed pair or
control inside a label is required. At six edges the sole possible
bit compares turns 1 and 3, with numbering from zero.

We prove the passage to a horizontal normal form through actual paths
of simple configurations, the small-size bound and the cut argument.
-/


namespace OMA.R_fixed_angle_chain_flat_state_connected_R1

open OMA.S_fixed_angle_chain_flat_state_connected
open Submodule
open scoped RealInnerProductSpace

section
variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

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

lemma move_all (hv : v ∈ configurations l a)
    (R : E3 ≃ₗᵢ[ℝ] E3) (p q : E3) :
    (fun i => R (v i-p)+q) ∈ configurations l a := by
  have k (i : Fin m) :
      dist (R (v i.castSucc-p)+q) (R (v i.succ-p)+q) = l i :=
    (distance_move _ _ _ _ _).trans (hv.1 i)
  have inj {x y : E3} (h : R (x-p)+q = R (y-p)+q) : x = y :=
    sub_left_inj.mp (R.injective (add_right_cancel h))
  refine ⟨k,?_,?_,?_⟩
  · intro i j e
    change InnerProductGeometry.angle
      (R (v i.castSucc-p)+q-(R (v i.succ-p)+q))
      (R (v j.succ-p)+q-(R (v i.succ-p)+q)) = _
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← map_sub,← map_sub,
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact (R.toLinearIsometry.angle_map _ _).trans (hv.2.1 i j e)
  · intro i j e z hz
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i.castSucc) (v i.succ) _ hz.1
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j.castSucc) (v j.succ) _ hz.2
    have r := inj (b.trans c.symm)
    subst y
    have ex : x = v i.succ := hv.2.2.1 i j e ⟨u,t⟩
    exact Set.mem_singleton_iff.mpr (by rw [← b,ex])
  · intro i j n
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,u,b⟩ := rigid_preimage R p q (v i.castSucc) (v i.succ) _ hz
    obtain ⟨y,t,c⟩ := rigid_preimage R p q (v j.castSucc) (v j.succ) _ hz'
    have r := inj (b.trans c.symm)
    subst y
    exact Set.disjoint_left.mp (hv.2.2.2 i j n) u t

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

lemma mirror_moves (hv : v ∈ configurations l a)
    {n : E3} (hn : n ≠ 0) (perp : ∀ i j, ⟪v i-v j,n⟫ = 0)
    (i : Fin (m+1)) {d : E3} (hd : d ≠ 0) (q : E3) :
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
  exact ⟨⟨⟨path,cont⟩,a0,a1⟩,fun _ => move_all hv _ _ _⟩
end

section
variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

/-- Composing reflections is enough. Fix a prescribed list of vertices
one at a time, moving the whole chain by an isometry at every instant. -/
lemma placements (hv : v ∈ configurations l a)
    (flat : ∃ n : E3, n ≠ 0 ∧ ∀ i j, ⟪v i-v j,n⟫ = 0)
    (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) (S : Finset (Fin (m+1))) :
    ∃ (u : Fin (m+1) → E3) (n : E3), JoinedIn (configurations l a) v u ∧
      n ≠ 0 ∧ (∀ i j, ⟪u i-u j,n⟫ = 0) ∧ (∀ i j, dist (u i) (u j) = dist (w i) (w j)) ∧
      ∀ i ∈ S, u i = w i := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨n,hn,t⟩ := flat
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
      mirror_moves j.target_mem hn perp i hd (w i)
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

theorem congruent_normal (hv : v ∈ configurations l a)
    (flat : ∃ n : E3, n ≠ 0 ∧ ∀ i j, ⟪v i-v j,n⟫ = 0) (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    JoinedIn (configurations l a) v w := by
  obtain ⟨u,_,j,_,_,_,e⟩ := placements hv flat eq Finset.univ
  rw [← show u = w from funext fun i => e i (Finset.mem_univ i)]
  exact j

theorem congruent_path (hv : v ∈ configurations l a)
    (flat : IsFlat v) (eq : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    JoinedIn (configurations l a) v w := congruent_normal hv (get_normal flat) eq
end

section
variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}

lemma dot_xyz (x y : E3) :
    ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

@[simp] lemma xDot (x : E3) : ⟪x,(!₂[1,0,0] : E3)⟫ = x 0 := by
  rw [dot_xyz]
  change x 0*1+x 1*0+x 2*0 = _
  ring

@[simp] lemma zDot (x : E3) : ⟪x,(!₂[0,0,1] : E3)⟫ = x 2 := by
  rw [dot_xyz]
  change x 0*0+x 1*0+x 2*1 = _
  ring

lemma xUnit : ‖(!₂[1,0,0] : E3)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,xDot,one_pow]
  rfl

lemma zUnit : ‖(!₂[0,0,1] : E3)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,zDot,one_pow]
  rfl

lemma flatten (hv : v ∈ configurations l a) (flat : IsFlat v) :
    ∃ w, JoinedIn (configurations l a) v w ∧ w 0 = 0 ∧ ∀ i, w i 2 = 0 := by
  obtain ⟨n,hn,h⟩ := get_normal flat
  let N := ‖n‖⁻¹ • n
  have hu : ‖N‖ = ‖(!₂[0,0,1] : E3)‖ := by
    rw [zUnit]
    exact norm_smul_inv_norm hn
  let R := (ℝ ∙ (N-(!₂[0,0,1] : E3)))ᗮ.reflection
  have k : R N = (!₂[0,0,1] : E3) := reflection_sub hu
  let w := fun i => R (v i - v 0)
  refine ⟨w,congruent_path hv flat ?_,by simp [w],?_⟩
  · intro i j
    exact ((R.isometry.dist_eq (v i-v 0) (v j-v 0)).trans (dist_sub_right _ _ _)).symm
  intro i
  unfold w
  rw [← zDot,← k,R.inner_map_map]
  unfold N
  rw [inner_smul_right,h,mul_zero]

lemma adjust (hv : v ∈ configurations l a) (z : ∀ i, v i 2 = 0)
    (R : E3 ≃ₗᵢ[ℝ] E3) (r : R (!₂[0,0,1] : E3) = (!₂[0,0,1] : E3)) :
    JoinedIn (configurations l a) v (fun i => R (v i)) ∧ ∀ i, R (v i) 2 = 0 := by
  have h (i j) : ⟪v i-v j,(!₂[0,0,1] : E3)⟫ = 0 := by
    rw [inner_sub_left,zDot,zDot,z,z,sub_zero]
  have ne : (!₂[0,0,1] : E3) ≠ 0 := norm_ne_zero_iff.mp (by rw [zUnit]; exact one_ne_zero)
  have eq (i j) : dist (v i) (v j) = dist (R (v i)) (R (v j)) := (R.isometry.dist_eq _ _).symm
  refine ⟨congruent_normal hv ⟨(!₂[0,0,1] : E3),ne,h⟩ eq,fun i => ?_⟩
  rw [← zDot,← r,R.inner_map_map,zDot,z]

lemma standard (ml : ∀ i, 0 < l i) (hv : v ∈ configurations l a) (flat : IsFlat v) :
    ∃ w, JoinedIn (configurations l a) v w ∧ w 0 = 0 ∧ (∀ i, w i 2 = 0) ∧
      ∀ i : Fin m, i.val = 0 → w i.succ - w i.castSucc = l i • (!₂[1,0,0] : E3) := by
  obtain ⟨u,j,o,z⟩ := flatten hv flat
  by_cases hm : 0 < m
  · let e : Fin m := ⟨0,hm⟩
    let x := u e.succ - u e.castSucc
    let d := x - l e • (!₂[1,0,0] : E3)
    let R := (ℝ ∙ d)ᗮ.reflection
    have q : R (!₂[0,0,1] : E3) = (!₂[0,0,1] : E3) := by
      apply (reflection_eq_self_iff _).mpr
      apply mem_orthogonal_singleton_iff_inner_left.mpr
      rw [real_inner_comm,zDot]
      simp only [d,x,PiLp.sub_apply,PiLp.smul_apply,z]
      change (0:ℝ)-0-l e*0 = 0
      ring
    have b : ‖x‖ = ‖l e • (!₂[1,0,0] : E3)‖ := by
      rw [norm_smul,xUnit,mul_one,Real.norm_eq_abs,abs_of_pos (ml e)]
      rw [← j.target_mem.1 e,dist_comm,dist_eq_norm]
    obtain ⟨go,k⟩ := adjust j.target_mem z R q
    refine ⟨_,j.trans go,by rw [o,map_zero],k,?_⟩
    intro i h
    have hi : i = e := Fin.ext h
    rw [hi,← map_sub]
    exact reflection_sub b
  refine ⟨u,j,o,z,?_⟩
  intro i _
  omega
end

def H1 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ i, 0 < l i) →
    (∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    let d (v : Fin (m+1) → E3) (i : Fin m) := v i.succ - v i.castSucc
    let ok (v : Fin (m+1) → E3) := v ∈ configurations l a ∧ v 0 = 0 ∧
      (∀ k, v k 2 = 0) ∧ ∀ i : Fin m, i.val = 0 → d v i = l i • !₂[1,0,0]
    let c (i : Fin m) := -Real.cos (a i.val)
    let D (i : Fin m) (x y : ℝ) := 1-(c i)^2-x^2-y^2+2*c i*x*y
    let keep (i : Fin m) := 0 < i.val ∧ i.val+2 < m ∧
      (∃ k j : Fin m, k < i ∧ j.val = k.val+1 ∧ ¬(c k ≤ 0 ∧ 0 < l j+l k*c k)) ∧
      (∃ k j : Fin m, i < k ∧ j.val = k.val+1 ∧ ¬(c k ≤ 0 ∧ 0 < l k+l j*c k)) ∧
      ¬∃ h : Fin m → ℝ, (∀ k, 0 < h k ∧ 0 < 1-(h k)^2) ∧
        (∀ k j : Fin m, j.val = k.val+1 → 0 ≤ D k (h k) (h j)) ∧
        (∀ j : Fin m, j.val = i.val+1 → D i (h i) (h j) = 0)
    let left (v : Fin (m+1) → E3) (i : Fin m) := ∃ j : Fin m, j.val = i.val+1 ∧
      0 < d v i 0*d v j 1-d v i 1*d v j 0
    let label (v : Fin (m+1) → E3) (i j : Fin m) :=
      keep i ∧ keep j ∧ i.val+1 < j.val ∧ (left v i ↔ left v j)
    ∀ v w, ok v → ok w → label v = label w → JoinedIn (configurations l a) v w

def H2 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ i, 0 < l i) →
    (∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi) → 6 ≤ m →
    let d (v : Fin (m+1) → E3) (i : Fin m) := v i.succ - v i.castSucc
    let ok (v : Fin (m+1) → E3) := v ∈ configurations l a ∧ v 0 = 0 ∧
      (∀ k, v k 2 = 0) ∧ ∀ i : Fin m, i.val = 0 → d v i = l i • !₂[1,0,0]
    let c (i : Fin m) := -Real.cos (a i.val)
    let D (i : Fin m) (x y : ℝ) := 1-(c i)^2-x^2-y^2+2*c i*x*y
    let keep (i : Fin m) := 0 < i.val ∧ i.val+2 < m ∧
      (∃ k j : Fin m, k < i ∧ j.val = k.val+1 ∧ ¬(c k ≤ 0 ∧ 0 < l j+l k*c k)) ∧
      (∃ k j : Fin m, i < k ∧ j.val = k.val+1 ∧ ¬(c k ≤ 0 ∧ 0 < l k+l j*c k)) ∧
      ¬∃ h : Fin m → ℝ, (∀ k, 0 < h k ∧ 0 < 1-(h k)^2) ∧
        (∀ k j : Fin m, j.val = k.val+1 → 0 ≤ D k (h k) (h j)) ∧
        (∀ j : Fin m, j.val = i.val+1 → D i (h i) (h j) = 0)
    let left (v : Fin (m+1) → E3) (i : Fin m) := ∃ j : Fin m, j.val = i.val+1 ∧
      0 < d v i 0*d v j 1-d v i 1*d v j 0
    let label (v : Fin (m+1) → E3) (i j : Fin m) :=
      keep i ∧ keep j ∧ i.val+1 < j.val ∧ (left v i ↔ left v j)
    ∀ f : (Fin m → Fin m → Prop) → Prop,
      (∃ v, ok v ∧ f (label v)) → (∃ w, ok w ∧ ¬f (label w)) →
      ∃ v w, ok v ∧ ok w ∧ f (label v) ∧ ¬f (label w) ∧ JoinedIn (configurations l a) v w

lemma connect_by_cuts {X B : Type} [TopologicalSpace X] {S : Set X}
    {ok : X → Prop} {tag : X → B}
    (same : ∀ v w, ok v → ok w → tag v = tag w → JoinedIn S v w)
    (across : ∀ f : B → Prop, (∃ v, ok v ∧ f (tag v)) → (∃ w, ok w ∧ ¬f (tag w)) →
      ∃ v w, ok v ∧ ok w ∧ f (tag v) ∧ ¬f (tag w) ∧ JoinedIn S v w)
    (v w : X) (hv : ok v) (hw : ok w) : JoinedIn S v w := by
  let f (b : B) := ∃ x, ok x ∧ tag x = b ∧ JoinedIn S v x
  by_contra no
  have pos : f (tag v) := ⟨v,hv,rfl,same v v hv hv rfl⟩
  have neg : ¬f (tag w) := by
    rintro ⟨x,k,e,j⟩
    exact no (j.trans (same x w k hw e))
  obtain ⟨x,y,hx,hy,⟨z,hz,eq,r⟩,out,j⟩ := across f ⟨v,hv,pos⟩ ⟨w,hw,neg⟩
  exact out ⟨y,hy,rfl,r.trans ((same z x hz hx eq).trans j)⟩

theorem main : H1 → H2 → (∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ e, 0 < l e) →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w) := by
  intro same across m l a ml p v w hv hw fv fw
  obtain ⟨u,go,ou,zu,xu⟩ := standard ml hv fv
  obtain ⟨t,back,ot,zt,xt⟩ := standard ml hw fw
  apply go.trans
  refine JoinedIn.trans ?_ back.symm
  by_cases h : 6 ≤ m
  · exact connect_by_cuts (same m l a ml p) (across m l a ml p h) u t
      ⟨go.target_mem,ou,zu,xu⟩ ⟨back.target_mem,ot,zt,xt⟩
  apply same m l a ml p u t ⟨go.target_mem,ou,zu,xu⟩ ⟨back.target_mem,ot,zt,xt⟩
  funext i j
  apply propext
  constructor <;> rintro ⟨⟨first,_⟩,⟨_,last,_⟩,gap,_⟩ <;> omega

end OMA.R_fixed_angle_chain_flat_state_connected_R1

namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped ComplexConjugate
open OMA.R_fixed_angle_chain_flat_state_connected_R1
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}
    {i j : Fin m} {s r : Fin m → Bool}

def retained (l : Fin m → ℝ) (a : ℕ → ℝ) (i : Fin m) :=
  0 < i.val ∧ i.val+2 < m ∧
  (∃ k j : Fin m, k < i ∧ j.val = k.val+1 ∧ ¬forwardAt l a k j) ∧
  (∃ k j : Fin m, i < k ∧ j.val = k.val+1 ∧ ¬backwardAt l a k j) ∧
  ¬∃ h : Fin m → ℝ, (∀ k, 0 < h k ∧ 0 < 1-(h k)^2) ∧
    (∀ k j : Fin m, j.val = k.val+1 → 0 ≤ disk (dotAt a k) (h k) (h j)) ∧
    (∀ j : Fin m, j.val = i.val+1 → disk (dotAt a i) (h i) (h j) = 0)

def leftTurn (v : Fin (m+1) → E3) (i : Fin m) :=
  ∃ j : Fin m, j.val = i.val+1 ∧
    0 < side v i 0*side v j 1-side v i 1*side v j 0

def turnLabel (l : Fin m → ℝ) (a : ℕ → ℝ) (v : Fin (m+1) → E3) (i j : Fin m) :=
  retained l a i ∧ retained l a j ∧ i.val+1 < j.val ∧ (leftTurn v i ↔ leftTurn v j)

lemma retained_of_blocked (ml : ∀ k, 0 < l k) (p : proper m a) (b : ¬switches l a i) :
    retained l a i := by
  obtain ⟨x,y⟩ := blockers ml p b
  have h : 0 < i.val ∧ i.val+2 < m := by
    obtain ⟨k,u,lo,d,_⟩ := x
    obtain ⟨r,v,hi,e,_⟩ := y
    omega
  refine ⟨h.1,h.2,x,y,?_⟩
  rintro ⟨f,sm,r,e⟩
  exact b (switch_gate ml p ⟨f,⟨⟨fun k => (sm k).2,r⟩,free_positive ml (fun k => (sm k).1)⟩,e⟩)

lemma im_turn (ml : ∀ k, 0 < l k) (v : Fin (m+1) → E3) (i j : Fin m) :
    0 < (conj (az l v i)*az l v j).im ↔
       0 < side v i 0*side v j 1-side v i 1*side v j 0 := by
  have eq : (conj (az l v i)*az l v j).im =
      ((l i)⁻¹*(l j)⁻¹)*(side v i 0*side v j 1-side v i 1*side v j 0) := by
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,az,lineDir,
      PiLp.smul_apply,smul_eq_mul]
    ring
  rw [eq,mul_pos_iff_of_pos_left (mul_pos (inv_pos.mpr (ml i)) (inv_pos.mpr (ml j)))]

lemma left_of_blocked (ml : ∀ k, 0 < l k) (p : proper m a)
    (b : ¬switches l a i)
    (k : ∀ i j : Fin m, j.val = i.val+1 → turn a 0 s i = conj (az l v i)*az l v j) :
    leftTurn v i ↔ s i = true := by
  have u := (retained_of_blocked ml p b).2.1
  let j : Fin m := ⟨i.val+1,by omega⟩
  have e : j.val = i.val+1 := rfl
  have left : leftTurn v i ↔ 0 < (turn a 0 s i).im := by
    rw [k i j e,im_turn ml]
    constructor
    · rintro ⟨t,d,r⟩
      rwa [show j = t from Fin.ext (e.trans d.symm)]
    exact fun t => ⟨j,e,t⟩
  have ne : dotAt a i ≠ 1 := fun he => b (switch_gate ml p (gate_straight ml p he))
  have hi : 0 < 1-(dotAt a i)^2 := by
    have h := dot_gt p i (show i.val+1 < m by omega)
    have lt := (dot_le a i).lt_of_ne ne
    nlinarith only [mul_pos (sub_pos.mpr lt) (by linarith : 0 < 1+dotAt a i)]
  have q := Real.sqrt_pos.mpr hi
  rw [left,turn_next s e,Pi.zero_apply,Pi.zero_apply,twist_zero]
  change (0 < sided (s i) _ ↔ _)
  cases s i <;> simp [sided,q,not_lt.mpr (neg_nonpos.mpr q.le)]

end
end ChainLift

namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped ComplexConjugate
open OMA.R_fixed_angle_chain_flat_state_connected_R1
noncomputable section

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}
    {i j : Fin m} {s r : Fin m → Bool}

lemma bool_same (x y : Bool) : (x = true ↔ y = true) ↔ x = y := by
  cases x <;> cases y <;> simp

lemma relative_turn (ml : ∀ k, 0 < l k) (p : proper m a)
    (d : i < j) (b : ¬switches l a i) (t : ¬switches l a j)
    (k : ∀ i j : Fin m, j.val = i.val+1 → turn a 0 s i = conj (az l v i)*az l v j) :
    turnLabel l a v i j ↔ s i = s j := by
  have e := not_adjacent ml p b t d
  rw [turnLabel, and_iff_right (retained_of_blocked ml p b),
    and_iff_right (retained_of_blocked ml p t), and_iff_right (show i.val+1<j.val by omega),
    left_of_blocked ml p b k,left_of_blocked ml p t k,bool_same]

lemma as_code (ml : ∀ k, 0 < l k) (hv : v ∈ configurations l a) (o : v 0 = 0)
    (z : ∀ k, v k 2 = 0) (x : ∀ i : Fin m, i.val = 0 → side v i = l i • axisX) :
    ∃ s, draw l a 0 s = v ∧
      ∀ i j : Fin m, j.val = i.val+1 → turn a 0 s i = conj (az l v i)*az l v j := by
  obtain ⟨s,k⟩ := choose_signs ml hv z
  refine ⟨s,?_,k⟩
  apply same_sides
  · simp [draw,integral,o]
  intro i
  unfold side
  rw [step_draw,direction,readback ml hv z x k _ i rfl]
  exact az_back ml z i

lemma flip_choose (x y z u : Bool) (e : x ≠ z) (q : x = y ↔ z = u) : y = !u := by
  cases x <;> cases y <;> cases z <;> cases u <;> simp_all

lemma join_relative (ml : ∀ k, 0 < l k) (p : proper m a)
    (hv : draw l a 0 s ∈ configurations l a)
    (hw : draw l a 0 r ∈ configurations l a)
    (q : ∀ i j, i < j → ¬switches l a i → ¬switches l a j → (s i = s j ↔ r i = r j)) :
    JoinedIn (configurations l a) (draw l a 0 s) (draw l a 0 r) := by
  obtain ⟨g,u⟩ := get_safe ml p
  have first := walk ml p (feasible_zero a) (Or.inr rfl) u s hv
  have go (t : Fin m → Bool) (ht : JoinedIn (configurations l a) (draw l a 0 r) (draw l a 0 t))
      (h : ∀ j, s j ≠ t j → switches l a j) :
      JoinedIn (configurations l a) (draw l a 0 s) (draw l a 0 r) := by
    have last := walk ml p (feasible_zero a) (Or.inr rfl) u t ht.target_mem
    exact first.trans ((switches_away ml p u h).trans (ht.trans last).symm)
  by_cases h : ∀ j, s j ≠ r j → switches l a j
  · exact go r (JoinedIn.refl hw) h
  push Not at h
  obtain ⟨i,e,b⟩ := h
  apply go (mirror r) (mirror_move hw)
  intro j ne
  by_contra t
  apply ne
  apply flip_choose (s i) _ (r i) _ e
  rcases lt_trichotomy i j with z|z|z
  · exact q i j z b t
  · rw [z]
    simp
  exact (eq_comm (a:=s i)).trans ((q j i z t b).trans eq_comm)

theorem within_label : H1 := by
  intro m l a ml p d ok c D keep left label v w hv hw eq
  obtain ⟨s,u,h⟩ := as_code ml hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  obtain ⟨r,t,k⟩ := as_code ml hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have x : draw l a 0 s ∈ configurations l a := u.symm ▸ hv.1
  have y : draw l a 0 r ∈ configurations l a := t.symm ▸ hw.1
  rw [← u,← t]
  apply join_relative ml p x y
  intro i j ij b g
  change turnLabel l a v = turnLabel l a w at eq
  rw [← relative_turn ml p ij b g h,← relative_turn ml p ij b g k,eq]

end
end ChainLift

namespace OMA.R_fixed_angle_chain_flat_state_connected_R1

open OMA.S_fixed_angle_chain_flat_state_connected
open ChainLift

def LargeCuts : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ i, 0 < l i) →
    (∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi) → 7 ≤ m →
    let d (v : Fin (m+1) → E3) (i : Fin m) := v i.succ - v i.castSucc
    let ok (v : Fin (m+1) → E3) := v ∈ configurations l a ∧ v 0 = 0 ∧
      (∀ k, v k 2 = 0) ∧ ∀ i : Fin m, i.val = 0 → d v i = l i • !₂[1,0,0]
    let c (i : Fin m) := -Real.cos (a i.val)
    let D (i : Fin m) (x y : ℝ) := 1-(c i)^2-x^2-y^2+2*c i*x*y
    let keep (i : Fin m) := 0 < i.val ∧ i.val+2 < m ∧
      (∃ k j : Fin m, k < i ∧ j.val = k.val+1 ∧ ¬(c k ≤ 0 ∧ 0 < l j+l k*c k)) ∧
      (∃ k j : Fin m, i < k ∧ j.val = k.val+1 ∧ ¬(c k ≤ 0 ∧ 0 < l k+l j*c k)) ∧
      ¬∃ h : Fin m → ℝ, (∀ k, 0 < h k ∧ 0 < 1-(h k)^2) ∧
        (∀ k j : Fin m, j.val = k.val+1 → 0 ≤ D k (h k) (h j)) ∧
        (∀ j : Fin m, j.val = i.val+1 → D i (h i) (h j) = 0)
    let left (v : Fin (m+1) → E3) (i : Fin m) := ∃ j : Fin m, j.val = i.val+1 ∧
      0 < d v i 0*d v j 1-d v i 1*d v j 0
    let label (v : Fin (m+1) → E3) (i j : Fin m) :=
      keep i ∧ keep j ∧ i.val+1 < j.val ∧ (left v i ↔ left v j)
    ∀ f : (Fin m → Fin m → Prop) → Prop,
      (∃ v, ok v ∧ f (label v)) → (∃ w, ok w ∧ ¬f (label w)) →
      ∃ v w, ok v ∧ ok w ∧ f (label v) ∧ ¬f (label w) ∧ JoinedIn (configurations l a) v w

/-- Only cuts on seven or more edges remain. -/
theorem reduce_large (across : LargeCuts) : H2 := by
  intro m l a ml p h
  by_cases big : 7 ≤ m
  · exact across m l a ml p big
  obtain rfl : m = 6 := by omega
  intro d ok c D keep left label f x y
  obtain ⟨v,hv,hx⟩ := x
  obtain ⟨w,hw,hy⟩ := y
  exact ⟨v,w,hv,hw,hx,hy,Plane.six_flat ml p v w hv.1 hw.1
    (Fold.drawn_flat hv.2.2.1) (Fold.drawn_flat hw.2.2.1)⟩

theorem from_cuts : LargeCuts → (∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ e, 0 < l e) →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w) :=
  fun h => main within_label (reduce_large h)

end OMA.R_fixed_angle_chain_flat_state_connected_R1

#print axioms OMA.R_fixed_angle_chain_flat_state_connected_R1.connect_by_cuts
#print axioms OMA.R_fixed_angle_chain_flat_state_connected_R1.main
#print axioms ChainLift.within_label
#print axioms OMA.R_fixed_angle_chain_flat_state_connected_R1.reduce_large
#print axioms OMA.R_fixed_angle_chain_flat_state_connected_R1.from_cuts
